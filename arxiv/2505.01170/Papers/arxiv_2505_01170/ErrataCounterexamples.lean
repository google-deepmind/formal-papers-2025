module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Hua, Chenghong Bian, Haotian Wu, Deniz
   Gündüz, "Realizing Fully-Connected Layers Over the Air via Reconfigurable Intelligent
   Surfaces", arXiv:2505.01170 (v2), https://arxiv.org/abs/2505.01170. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Nonconvex.MajorizationMinimization.TorusQuadraticMM
public import Papers.arxiv_2505_01170.ChannelModel
public import Papers.arxiv_2505_01170.CombinerAndRIS
public import Papers.arxiv_2505_01170.ProblemFormulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Statement Discrepancies

Formalization in Lean under standard Lean axioms of concrete, non-degenerate counterexamples on
`MultiRISSystem` and complex matrix carriers documenting four mathematical statement discrepancies
in `arXiv:2505.01170v2`:

1. **Single-RIS rank-one LoS disjoint element support (`erratum_singleRIS_los_disjoint_support`)**:
   Rank-one outer-product channels $H_1 = b v^H$ and $H_2 = u a^H$ in $\mathbb{C}^{2 \times 2}$
   with disjoint reflecting-element supports satisfy $\mathrm{rank}(H_1) = \mathrm{rank}(H_2) = 1$,
   yet $H_2 \mathrm{diag}(\theta) H_1 = 0$ (hence rank $0 \ne 1$) for every unit-modulus phase
   configuration $\theta$, showing that overlapping active RIS element support is required in
   `exists_unitModulus_singleRIS_rank_eq_one`.
2. **Multi-RIS summed-channel rank vs. effective channel rank
   (`erratum_multiRIS_sum_rank_lt_effective_rank`)**:
   A two-antenna, two-surface system `MultiRISSystem 2 2 (equalPartitionElements 2 1)` satisfying
   `IsRankOneLoSChannel` with linearly independent steering vectors $u, v$ and unit-modulus phases
   $\theta$ has $\mathrm{rank}(\hat{H}_i) = \mathrm{rank}(\bar{H}_i) = 1$ for each surface $i$,
   summed-matrix ranks $\mathrm{rank}(\sum_i \hat{H}_i) = \mathrm{rank}(\sum_i \bar{H}_i) = 1 < 2$,
   and effective channel rank $\mathrm{rank}(H(\theta)) = 2$, so
   $\min(\mathrm{rank}(\sum_i \hat{H}_i), \mathrm{rank}(\sum_i \bar{H}_i)) <
   \mathrm{rank}(H(\theta))$, confirming that the multi-RIS rank bound holds for the
   block-concatenated matrices $\hat{H}$ and $\bar{H}$ (`effectiveChannel_rank_le_min_agg`) rather
   than elementwise matrix sums.
3. **Receive combiner matrix factor order (`erratum_combiner_order_strictly_suboptimal`)**:
   On a feasible `MultiRISSystem 2 1 (equalPartitionElements 1 2)` instance with $P_{\max} = 2 > 0$,
   $\sigma^2 = 1 > 0$, $F_1 = I_2$, unit-modulus $\theta$, and symmetric target weight matrix $W$,
   the left-multiplied expression
   $F_2^{\mathrm{lit}} = (\bar{\Upsilon}\bar{\Upsilon}^H + \sigma^2 I_2)^{-1} W \bar{\Upsilon}^H$
   differs from `combinerOpt` and achieves strictly larger imitation objective `airFCObj` ($2$ vs.
   $3/2$), hence is not a global minimizer on `Set.univ`.
4. **RIS majorizer linear-term sign (`erratum_ris_phase_sign_strictly_suboptimal`)**:
   On a feasible `MultiRISSystem 2 1 (equalPartitionElements 1 2)` instance with $P_{\max} = 4 > 0$,
   $\sigma^2 = 1 > 0$, and unit-modulus initial phases $\theta_0$, replacing $+\,\varphi^*$ by
   $-\,\varphi^*$ in the phase alignment update globally maximizes `risMajorizer` over
   `{θ | IsUnitModulusRIS θ}` (failing `IsMinOn`) and strictly increases `airFCObj` from $4$ to
   $10$, whereas `risPhaseOpt` strictly decreases `airFCObj` from $4$ to $2$.

## Main declarations

- `erratum_singleRIS_los_disjoint_support`
- `erratum_multiRIS_sum_rank_lt_effective_rank`
- `erratum_combiner_order_strictly_suboptimal`
- `erratum_ris_phase_sign_strictly_suboptimal`

## Source correspondence

- `AirFC_Conference.tex` (`arXiv:2505.01170v2`):
  - Section II.B, Eq. (2): `erratum_singleRIS_los_disjoint_support`.
  - Section II.B, Eqs. (4)–(5): `erratum_multiRIS_sum_rank_lt_effective_rank`.
  - Section III.2, Eq. (18):
    `erratum_combiner_order_strictly_suboptimal`.
  - Section III.3, Eqs. (26)–(27):
    `erratum_ris_phase_sign_strictly_suboptimal`.

## Formalization Notes

- Provides self-contained counterexamples corresponding to the repaired statements in
  `ChannelModel` and `CombinerAndRIS` (`arXiv:2505.01170v2`).
-/

public section

namespace Papers.arxiv_2505_01170

open Matrix PaperLib
open scoped ComplexOrder InnerProductSpace Matrix.Norms.Frobenius

section Helpers

private lemma rank_vecMulVec_star_eq_one {N M : ℕ} {w : Fin N → ℂ} {z : Fin M → ℂ}
    (hw : w ≠ 0) (hz : z ≠ 0) :
    (Matrix.vecMulVec w (star z)).rank = 1 := by
  let A : Matrix (Fin N) (Fin M) ℂ := Matrix.vecMulVec w (star z)
  have hcol : ∀ k : Fin M, A.col k = star (z k) • w := by
    intro k
    ext r
    simp [A, Matrix.col_apply, Matrix.vecMulVec_apply, mul_comm]
  rw [Matrix.rank_eq_finrank_span_cols]
  have hspan : Submodule.span ℂ (Set.range A.col) = Submodule.span ℂ {w} := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨k, rfl⟩
      rw [hcol k]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · intro x hx
      rw [Set.mem_singleton_iff.mp hx]
      obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hz
      have hzk₀ : star (z k₀) ≠ 0 := mt star_eq_zero.mp hk₀
      have hmem : A.col k₀ ∈ Submodule.span ℂ (Set.range A.col) :=
        Submodule.subset_span ⟨k₀, rfl⟩
      rw [hcol k₀] at hmem
      have hw_eq : w = (star (z k₀))⁻¹ • (star (z k₀) • w) := by
        rw [inv_smul_smul₀ hzk₀]
      rw [hw_eq]
      exact Submodule.smul_mem _ _ hmem
  rw [hspan]
  exact finrank_span_singleton hw

private lemma finTwo_norm_sq (a b c d : ℂ) :
    ‖Matrix.of ![![a, b], ![c, d]]‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Complex.normSq_eq_norm_sq, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma finTwo_conjTranspose (a b c d : ℂ) :
    (Matrix.of ![![a, b], ![c, d]])ᴴ = Matrix.of ![![star a, star c], ![star b, star d]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma finTwo_mul (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] * Matrix.of ![![a₂, b₂], ![c₂, d₂]] =
      Matrix.of ![![a₁ * a₂ + b₁ * c₂, a₁ * b₂ + b₁ * d₂],
        ![c₁ * a₂ + d₁ * c₂, c₁ * b₂ + d₁ * d₂]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma finTwo_sub_norm_sq (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    ‖Matrix.of ![![a₁, b₁], ![c₁, d₁]] - Matrix.of ![![a₂, b₂], ![c₂, d₂]]‖ ^ 2 =
      ‖a₁ - a₂‖ ^ 2 + ‖b₁ - b₂‖ ^ 2 + ‖c₁ - c₂‖ ^ 2 + ‖d₁ - d₂‖ ^ 2 := by
  have hsub :
      Matrix.of ![![a₁, b₁], ![c₁, d₁]] - Matrix.of ![![a₂, b₂], ![c₂, d₂]] =
        Matrix.of ![![a₁ - a₂, b₁ - b₂], ![c₁ - c₂, d₁ - d₂]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hsub, finTwo_norm_sq]

private lemma finTwo_eq {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (h00 : a₁ = a₂) (h01 : b₁ = b₂) (h10 : c₁ = c₂) (h11 : d₁ = d₂) :
    Matrix.of ![![a₁, b₁], ![c₁, d₁]] = Matrix.of ![![a₂, b₂], ![c₂, d₂]] := by
  subst h00 h01 h10 h11
  rfl

private lemma finTwo_diag_add_smul_inv (d₀ d₁ r : ℝ) (hd₀ : d₀ + r ≠ 0) (hd₁ : d₁ + r ≠ 0) :
    (Matrix.of ![![(d₀ : ℂ), 0], ![0, (d₁ : ℂ)]] +
        (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
      Matrix.of ![![(((d₀ + r)⁻¹ : ℝ) : ℂ), 0], ![0, (((d₁ + r)⁻¹ : ℝ) : ℂ)]] := by
  have hmat :
      Matrix.of ![![(d₀ : ℂ), 0], ![0, (d₁ : ℂ)]] +
          (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.of ![![((d₀ + r : ℝ) : ℂ), 0], ![0, ((d₁ + r : ℝ) : ℂ)]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ofReal_add]
  rw [hmat]
  refine Matrix.inv_eq_right_inv ?_
  rw [finTwo_mul, Matrix.one_fin_two]
  refine finTwo_eq ?_ (by simp) (by simp) ?_
  · simp only [mul_zero, add_zero, Complex.ofReal_inv]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd₀)
  · simp only [mul_zero, zero_add, Complex.ofReal_inv]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hd₁)

private lemma maxEigenvalueBound_one {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M] :
    Optimization.maxEigenvalueBound (1 : Matrix M M ℂ) = 1 := by
  have h1 : (1 : Matrix M M ℂ).IsHermitian := Matrix.isHermitian_one
  have heig : ∀ p : M, h1.eigenvalues p = 1 := by
    intro p
    have hconj := h1.conjStarAlgAut_star_eigenvectorUnitary
    rw [map_one] at hconj
    have hp := congrArg (fun A : Matrix M M ℂ => A p p) hconj
    simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Function.comp_apply] at hp
    exact Complex.ofReal_injective hp.symm
  rw [Optimization.maxEigenvalueBound_of_isHermitian h1]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun p _ => (heig p).le) ?_
  obtain ⟨p₀⟩ := ‹Nonempty M›
  calc (1 : ℝ) = h1.eigenvalues p₀ := (heig p₀).symm
    _ ≤ Finset.univ.sup' Finset.univ_nonempty h1.eigenvalues :=
      Finset.le_sup' h1.eigenvalues (Finset.mem_univ p₀)

end Helpers

section RankCounterexamples

/-- Rank-one LoS single-RIS channels $H_1 = b v^H$ and $H_2 = u a^H$ in $\mathbb{C}^{2 \times 2}$
with disjoint active RIS element supports satisfy $\mathrm{rank}(H_1) = \mathrm{rank}(H_2) = 1$,
yet for every unit-modulus RIS phase vector $\theta$ the cascaded channel
$H_2 \mathrm{diag}(\theta) H_1$ vanishes and has rank $0 \ne 1$. -/
theorem erratum_singleRIS_los_disjoint_support :
    let u : Fin 2 → ℂ := ![1, 0]
    let v : Fin 2 → ℂ := ![0, 1]
    let a : Fin 2 → ℂ := ![1, 0]
    let b : Fin 2 → ℂ := ![0, 1]
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec b (star v)
    let H₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.vecMulVec u (star a)
    H₁ = Matrix.of ![![0, 0], ![0, 1]] ∧
      H₂ = Matrix.of ![![1, 0], ![0, 0]] ∧
      H₁.rank = 1 ∧ H₂.rank = 1 ∧
      (¬ ∃ k : Fin 2, H₂.col k ≠ 0 ∧ H₁.row k ≠ 0) ∧
      ∀ θ : Fin 2 → ℂ, (∀ k, ‖θ k‖ = 1) →
        H₂ * Matrix.diagonal θ * H₁ = 0 ∧
          (H₂ * Matrix.diagonal θ * H₁).rank = 0 ∧
          (H₂ * Matrix.diagonal θ * H₁).rank ≠ 1 := by
  intro u v a b H₁ H₂
  have hb_ne : b ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [b] at h1
  have hv_ne : v ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [v] at h1
  have hu_ne : u ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [u] at h0
  have ha_ne : a ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    simp [a] at h0
  have hH₁_mat : H₁ = Matrix.of ![![0, 0], ![0, 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H₁, b, v]
  have hH₂_mat : H₂ = Matrix.of ![![1, 0], ![0, 0]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [H₂, u, a]
  have hsupp : ¬ ∃ k : Fin 2, H₂.col k ≠ 0 ∧ H₁.row k ≠ 0 := by
    rintro ⟨k, hk₂, hk₁⟩
    fin_cases k
    · apply hk₁
      ext j
      fin_cases j <;> simp [hH₁_mat, Matrix.row_apply]
    · apply hk₂
      ext i
      fin_cases i <;> simp [hH₂_mat, Matrix.col_apply]
  refine ⟨hH₁_mat, hH₂_mat, rank_vecMulVec_star_eq_one hb_ne hv_ne,
    rank_vecMulVec_star_eq_one hu_ne ha_ne, hsupp, ?_⟩
  intro θ _
  have hdiag : Matrix.diagonal θ = Matrix.of ![![θ 0, 0], ![0, θ 1]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hprod : H₂ * Matrix.diagonal θ * H₁ = 0 := by
    rw [hH₂_mat, hdiag, hH₁_mat, finTwo_mul, finTwo_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hprod]
  exact ⟨rfl, Matrix.rank_zero, by simp⟩

/-- Two-RIS rank-one LoS system `MultiRISSystem 2 2 (equalPartitionElements 2 1)` with linearly
independent steering vectors $u, v$ and unit-modulus RIS configuration $\theta$ satisfying
$\mathrm{rank}(\hat{H}_i) = \mathrm{rank}(\bar{H}_i) = 1$ for every surface $i$ and
$\mathrm{rank}(\hat{H}) = \mathrm{rank}(\bar{H}) = 2$, while
$\mathrm{rank}(\sum_i \hat{H}_i) = \mathrm{rank}(\sum_i \bar{H}_i) = 1 < 2 =
\mathrm{rank}(H(\theta))$, so
$\min(\mathrm{rank}(\sum_i \hat{H}_i), \mathrm{rank}(\sum_i \bar{H}_i)) <
\mathrm{rank}(H(\theta))$. -/
theorem erratum_multiRIS_sum_rank_lt_effective_rank :
    let u : Fin 2 → Fin 2 → ℂ := ![![1, 1], ![1, -1]]
    let v : Fin 2 → Fin 2 → ℂ := ![![1, 1], ![1, -1]]
    let a : ∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ := fun _ _ => 1
    let b : ∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ := fun _ _ => 1
    let sys : MultiRISSystem 2 2 (equalPartitionElements 2 1) :=
      { Hbar := fun i => Matrix.vecMulVec (b i) (star (v i))
        Hhat := fun i => Matrix.vecMulVec (u i) (star (a i)) }
    let θ : ∀ i : Fin 2, Fin (equalPartitionElements 2 1 i) → ℂ := fun _ _ => 1
    let HhatSum : Matrix (Fin 2) (Fin 1) ℂ :=
      ∑ i : Fin 2, (sys.Hhat i).submatrix id (Fin.cast (equalPartitionElements_apply 2 1 i).symm)
    let HbarSum : Matrix (Fin 1) (Fin 2) ℂ :=
      ∑ i : Fin 2, (sys.Hbar i).submatrix (Fin.cast (equalPartitionElements_apply 2 1 i).symm) id
    IsRankOneLoSChannel sys u v a b ∧
      LinearIndependent ℂ u ∧ LinearIndependent ℂ v ∧
      (∀ i, (sys.Hhat i).rank = 1) ∧ (∀ i, (sys.Hbar i).rank = 1) ∧
      IsUnitModulusRIS θ ∧
      sys.aggRxChannel.rank = 2 ∧ sys.aggTxChannel.rank = 2 ∧
      HhatSum.rank = 1 ∧ HbarSum.rank = 1 ∧
      (sys.effectiveChannel θ).rank = 2 ∧
      min HhatSum.rank HbarSum.rank < (sys.effectiveChannel θ).rank := by
  intro u v a b sys θ HhatSum HbarSum
  have hlos : IsRankOneLoSChannel sys u v a b := by
    rw [isRankOneLoSChannel_iff]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  have hlin : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h0 : c 0 + c 1 = 0 := by
      simpa [u, Fin.sum_univ_two] using congrFun hc 0
    have h1 : c 0 - c 1 = 0 := by
      simpa [u, Fin.sum_univ_two, sub_eq_add_neg] using congrFun hc 1
    have hc0 : c 0 = 0 := by
      have h2 : (2 : ℂ) * c 0 = 0 := by linear_combination h0 + h1
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hc1 : c 1 = 0 := by linear_combination h0 - hc0
    fin_cases i
    · exact hc0
    · exact hc1
  have hu_ne : ∀ i : Fin 2, u i ≠ 0 := by
    intro i h
    have h0 := congrFun h 0
    fin_cases i <;> simp [u] at h0
  have ha_ne : ∀ i : Fin 2, a i ≠ 0 := by
    intro i h
    have h0 := congrFun h ⟨0, by simp [equalPartitionElements_apply]⟩
    dsimp [a] at h0
    exact one_ne_zero h0
  have hhat_rank : ∀ i : Fin 2, (sys.Hhat i).rank = 1 :=
    fun i => rank_vecMulVec_star_eq_one (hu_ne i) (ha_ne i)
  have hbar_rank : ∀ i : Fin 2, (sys.Hbar i).rank = 1 :=
    fun i => rank_vecMulVec_star_eq_one (ha_ne i) (hu_ne i)
  have hsum_hat : HhatSum = Matrix.vecMulVec ![2, 0] (star ![1]) := by
    dsimp only [HhatSum]
    rw [Fin.sum_univ_two]
    ext r k
    simp only [Matrix.add_apply, Matrix.submatrix_apply, sys, Matrix.vecMulVec_apply, a,
      Pi.star_apply, star_one, mul_one, id_eq]
    fin_cases k
    fin_cases r
    · simp [u]
      norm_num
    · simp [u]
  have hsum_bar : HbarSum = Matrix.vecMulVec ![1] (star ![2, 0]) := by
    dsimp only [HbarSum]
    rw [Fin.sum_univ_two]
    ext k c
    simp only [Matrix.add_apply, Matrix.submatrix_apply, sys, Matrix.vecMulVec_apply, b,
      one_mul, id_eq]
    fin_cases k
    fin_cases c
    · simp [v]
      norm_num
    · simp [v]
  have h20_ne : (![(2 : ℂ), 0] : Fin 2 → ℂ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have h1_ne : (![(1 : ℂ)] : Fin 1 → ℂ) ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have hsum_hat_rank : HhatSum.rank = 1 := by
    rw [hsum_hat]
    exact rank_vecMulVec_star_eq_one h20_ne h1_ne
  have hsum_bar_rank : HbarSum.rank = 1 := by
    rw [hsum_bar]
    exact rank_vecMulVec_star_eq_one h1_ne h20_ne
  have heff_mat : sys.effectiveChannel θ = Matrix.of ![![(2 : ℂ), 0], ![0, (2 : ℂ)]] := by
    rw [MultiRISSystem.effectiveChannel_def, Fin.sum_univ_two]
    ext r c
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, sys, θ, a, b, Matrix.vecMulVec_apply, Pi.star_apply,
      star_one, mul_one, one_mul]
    rw [equalPartitionElements_apply, equalPartitionElements_apply, Fin.sum_univ_one,
      Fin.sum_univ_one]
    fin_cases r <;> fin_cases c <;> simp [u, v] <;> norm_num
  have heff_le : (sys.effectiveChannel θ).rank ≤ 2 :=
    effectiveChannel_rank_le_of_los sys u v a b hlos hlin hlin ha_ne ha_ne θ
  have heff_ge : 2 ≤ (sys.effectiveChannel θ).rank := by
    let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(2 : ℂ)⁻¹, 0], ![0, (2 : ℂ)⁻¹]]
    have hmul : sys.effectiveChannel θ * G = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [heff_mat]
      dsimp only [G]
      rw [finTwo_mul, Matrix.one_fin_two]
      exact finTwo_eq (by norm_num) (by simp) (by simp) (by norm_num)
    have hrank_one : (1 : Matrix (Fin 2) (Fin 2) ℂ).rank = 2 := by
      simp [Matrix.rank_one]
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℂ).rank := hrank_one.symm
      _ = (sys.effectiveChannel θ * G).rank := by rw [hmul]
      _ ≤ (sys.effectiveChannel θ).rank := Matrix.rank_mul_le_left _ G
  have heff_rank : (sys.effectiveChannel θ).rank = 2 := le_antisymm heff_le heff_ge
  refine ⟨hlos, hlin, hlin, hhat_rank, hbar_rank, isUnitModulusRIS_one,
    aggRxChannel_rank_eq_of_los sys u a hlos.1 hlin ha_ne,
    aggTxChannel_rank_eq_of_los sys v b hlos.2 hlin ha_ne,
    hsum_hat_rank, hsum_bar_rank, heff_rank, ?_⟩
  rw [hsum_hat_rank, hsum_bar_rank, heff_rank]
  norm_num

end RankCounterexamples

section SubproblemCounterexamples

/-- On a feasible `MultiRISSystem 2 1 (equalPartitionElements 1 2)` instance with
$P_{\max} = 2 > 0$, $\sigma^2 = 1 > 0$, $F_1 = I_2$, unit-modulus RIS configuration $\theta$, and
swap target matrix $W$, the left-multiplied matrix
$F_2^{\mathrm{lit}} = (\bar{\Upsilon}\bar{\Upsilon}^H + \sigma^2 I_2)^{-1} W \bar{\Upsilon}^H$
differs from `combinerOpt sys W σSq F₁ θ`, yields strictly larger `airFCObj` ($2$ vs. $3/2$), and
is not a global minimizer of the receive combiner subproblem on `Set.univ`. -/
theorem erratum_combiner_order_strictly_suboptimal :
    let sys : MultiRISSystem 2 1 (equalPartitionElements 1 2) :=
      { Hbar := fun _ => Matrix.of fun k c => if (k : ℕ) = (c : ℕ) then 1 else 0
        Hhat := fun _ => Matrix.of fun r k => if (r : ℕ) = 0 ∧ (k : ℕ) = 0 then 1 else 0 }
    let Pmax : ℝ := 2
    let σSq : ℝ := 1
    let F₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let θ : ∀ i : Fin 1, Fin (equalPartitionElements 1 2 i) → ℂ := fun _ _ => 1
    let W : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
    let Υbar : Matrix (Fin 2) (Fin 2) ℂ := combinerUpsilonBar sys F₁ θ
    let F₂_paper : Matrix (Fin 2) (Fin 2) ℂ :=
      (Υbar * Υbarᴴ + (σSq : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ * W * Υbarᴴ
    0 < Pmax ∧ 0 < σSq ∧ AirFCFeasible Pmax F₁ θ ∧
      F₂_paper ≠ combinerOpt sys W σSq F₁ θ ∧
      airFCObj sys W σSq F₁ (combinerOpt sys W σSq F₁ θ) θ <
        airFCObj sys W σSq F₁ F₂_paper θ ∧
      ¬ IsMinOn (fun F₂ => airFCObj sys W σSq F₁ F₂ θ) Set.univ F₂_paper := by
  intro sys Pmax σSq F₁ θ W Υbar F₂_paper
  have hfeas : AirFCFeasible Pmax F₁ θ := by
    rw [airFCFeasible_iff]
    refine ⟨?_, isUnitModulusRIS_one⟩
    have hF₁ : F₁ = Matrix.of ![![1, 0], ![0, 1]] := Matrix.one_fin_two
    rw [hF₁, finTwo_norm_sq]
    norm_num [Pmax]
  have hΥ : Υbar = Matrix.of ![![1, 0], ![0, 0]] := by
    dsimp only [Υbar, F₁]
    rw [combinerUpsilonBar_def, Matrix.mul_one, MultiRISSystem.effectiveChannel_def,
      Fin.sum_univ_one]
    ext r c
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, sys, θ, Matrix.of_apply]
    rw [equalPartitionElements_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp
  have hgram : Υbar * Υbarᴴ = Matrix.of ![![((1 : ℝ) : ℂ), 0], ![0, ((0 : ℝ) : ℂ)]] := by
    rw [hΥ, finTwo_conjTranspose, finTwo_mul]
    exact finTwo_eq (by norm_num) (by simp) (by simp) (by simp)
  have hinv :
      (Υbar * Υbarᴴ + (σSq : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ =
        Matrix.of ![![((2⁻¹ : ℝ) : ℂ), 0], ![0, 1]] := by
    dsimp only [σSq]
    rw [hgram, finTwo_diag_add_smul_inv 1 0 1 (by norm_num) (by norm_num)]
    exact finTwo_eq (by norm_num) (by simp) (by simp) (by norm_num)
  have hpaper : F₂_paper = Matrix.of ![![0, 0], ![1, 0]] := by
    dsimp only [F₂_paper, W]
    rw [hinv, hΥ, finTwo_conjTranspose, finTwo_mul, finTwo_mul]
    exact finTwo_eq (by simp) (by simp) (by norm_num) (by simp)
  have hopt :
      combinerOpt sys W σSq F₁ θ = Matrix.of ![![0, 0], ![((2⁻¹ : ℝ) : ℂ), 0]] := by
    rw [combinerOpt_eq]
    change W * Υbarᴴ * (Υbar * Υbarᴴ + (σSq : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = _
    dsimp only [W]
    rw [hinv, hΥ, finTwo_conjTranspose, finTwo_mul, finTwo_mul]
    exact finTwo_eq (by simp) (by simp) (by norm_num) (by simp)
  have hne : F₂_paper ≠ combinerOpt sys W σSq F₁ θ := by
    intro heq
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) heq
    rw [hpaper, hopt] at h10
    norm_num at h10
  have heff : sys.effectiveChannel θ * F₁ = Matrix.of ![![1, 0], ![0, 0]] := by
    rw [← combinerUpsilonBar_def]
    exact hΥ
  have hval_opt : airFCObj sys W σSq F₁ (combinerOpt sys W σSq F₁ θ) θ = 3 / 2 := by
    rw [airFCObj_def, Matrix.mul_assoc, heff, hopt]
    dsimp only [W, σSq]
    rw [finTwo_mul, finTwo_sub_norm_sq, finTwo_norm_sq]
    norm_num
  have hval_paper : airFCObj sys W σSq F₁ F₂_paper θ = 2 := by
    rw [airFCObj_def, Matrix.mul_assoc, heff, hpaper]
    dsimp only [W, σSq]
    rw [finTwo_mul, finTwo_sub_norm_sq, finTwo_norm_sq]
    norm_num
  have hlt :
      airFCObj sys W σSq F₁ (combinerOpt sys W σSq F₁ θ) θ <
        airFCObj sys W σSq F₁ F₂_paper θ := by
    linarith
  have hnot_min : ¬ IsMinOn (fun F₂ => airFCObj sys W σSq F₁ F₂ θ) Set.univ F₂_paper := by
    intro hmin
    have hle :
        airFCObj sys W σSq F₁ F₂_paper θ ≤
          airFCObj sys W σSq F₁ (combinerOpt sys W σSq F₁ θ) θ :=
      hmin (Set.mem_univ _)
    linarith
  exact ⟨by norm_num [Pmax], by norm_num [σSq], hfeas, hne, hlt, hnot_min⟩

/-- On a feasible `MultiRISSystem 2 1 (equalPartitionElements 1 2)` instance with
$P_{\max} = 4 > 0$, $\sigma^2 = 1 > 0$, and unit-modulus initial phases $\theta_0 = (1, i)$, the
phase update formed with $-\,\varphi^*$ globally maximizes `risMajorizer` over
`{θ | IsUnitModulusRIS θ}` (failing `IsMinOn`) and strictly increases `airFCObj` relative to both
$\theta_0$ and `risPhaseOpt`, whereas `risPhaseOpt` strictly decreases `airFCObj`. -/
theorem erratum_ris_phase_sign_strictly_suboptimal :
    let sys : MultiRISSystem 2 1 (equalPartitionElements 1 2) :=
      { Hbar := fun _ => Matrix.of fun k c => if (k : ℕ) = (c : ℕ) then 1 else 0
        Hhat := fun _ => Matrix.of fun r k => if (r : ℕ) = (k : ℕ) then 1 else 0 }
    let Pmax : ℝ := 4
    let σSq : ℝ := 1
    let F₁ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let F₂ : Matrix (Fin 2) (Fin 2) ℂ := 1
    let W : Matrix (Fin 2) (Fin 2) ℂ := 1
    let θ₀ : ∀ i : Fin 1, Fin (equalPartitionElements 1 2 i) → ℂ :=
      fun _ k => if (k : ℕ) = 0 then 1 else Complex.I
    let lam : ℝ := risCurvatureBound sys F₁ F₂
    let θ_opt : ∀ i : Fin 1, Fin (equalPartitionElements 1 2 i) → ℂ :=
      risPhaseOpt sys W F₁ F₂ lam θ₀
    let θ_paper : ∀ i : Fin 1, Fin (equalPartitionElements 1 2 i) → ℂ :=
      unflattenPhase
        (Optimization.unitPhaseAlign
          (((lam : ℂ) •
              (1 : Matrix ((i : Fin 1) × Fin (equalPartitionElements 1 2 i))
                ((i : Fin 1) × Fin (equalPartitionElements 1 2 i)) ℂ) -
              risQuadMatrix sys F₁ F₂) *ᵥ flatPhase θ₀ -
            star (risLinearVec sys W F₁ F₂)))
    0 < Pmax ∧ 0 < σSq ∧ AirFCFeasible Pmax F₁ θ₀ ∧ IsUnitModulusRIS θ_paper ∧
      airFCObj sys W σSq F₁ F₂ θ_opt < airFCObj sys W σSq F₁ F₂ θ₀ ∧
      airFCObj sys W σSq F₁ F₂ θ₀ < airFCObj sys W σSq F₁ F₂ θ_paper ∧
      IsMaxOn (risMajorizer sys W F₁ F₂ lam θ₀) {θ | IsUnitModulusRIS θ} θ_paper ∧
      ¬ IsMinOn (risMajorizer sys W F₁ F₂ lam θ₀) {θ | IsUnitModulusRIS θ} θ_paper := by
  intro sys Pmax σSq F₁ F₂ W θ₀ lam θ_opt θ_paper
  let M := (i : Fin 1) × Fin (equalPartitionElements 1 2 i)
  have hM : Nonempty M := ⟨⟨0, ⟨0, by simp [equalPartitionElements_apply]⟩⟩⟩
  have hθ₀_unit : IsUnitModulusRIS θ₀ := by
    rw [isUnitModulusRIS_iff]
    intro _ k
    dsimp only [θ₀]
    split_ifs <;> simp
  have hfeas : AirFCFeasible Pmax F₁ θ₀ := by
    rw [airFCFeasible_iff]
    refine ⟨?_, hθ₀_unit⟩
    have hF₁ : F₁ = Matrix.of ![![1, 0], ![0, 1]] := Matrix.one_fin_two
    rw [hF₁, finTwo_norm_sq]
    norm_num [Pmax]
  have hpaper_unit : IsUnitModulusRIS θ_paper := by
    rw [← flatPhase_mem_unitTorus_iff]
    dsimp only [θ_paper]
    rw [flatPhase_unflattenPhase]
    exact Optimization.unitPhaseAlign_mem_unitTorus _
  have hrx_gram : sys.aggRxChannelᴴ * sys.aggRxChannel = (1 : Matrix M M ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, MultiRISSystem.aggRxChannel_apply, sys, Matrix.of_apply]
    have ha : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by
      have hlt : (a : ℕ) < 2 := a.isLt.trans_eq (equalPartitionElements_apply 1 2 _)
      omega
    have hb : (b : ℕ) = 0 ∨ (b : ℕ) = 1 := by
      have hlt : (b : ℕ) < 2 := b.isLt.trans_eq (equalPartitionElements_apply 1 2 _)
      omega
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq]
      rcases ha with ha | ha <;> simp [ha]
    · have hne : (⟨0, a⟩ : M) ≠ ⟨0, b⟩ :=
        fun h => hab (Fin.ext (congrArg (fun p : M => (p.2 : ℕ)) h))
      rw [Matrix.one_apply_ne hne]
      have hval : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at hval ⊢
  have htx_gram : sys.aggTxChannel * sys.aggTxChannelᴴ = (1 : Matrix M M ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp only [Matrix.conjTranspose_apply, MultiRISSystem.aggTxChannel_apply, sys, Matrix.of_apply]
    have ha : (a : ℕ) = 0 ∨ (a : ℕ) = 1 := by
      have hlt : (a : ℕ) < 2 := a.isLt.trans_eq (equalPartitionElements_apply 1 2 _)
      omega
    have hb : (b : ℕ) = 0 ∨ (b : ℕ) = 1 := by
      have hlt : (b : ℕ) < 2 := b.isLt.trans_eq (equalPartitionElements_apply 1 2 _)
      omega
    by_cases hab : a = b
    · subst hab
      rw [Matrix.one_apply_eq]
      rcases ha with ha | ha <;> simp [ha]
    · have hne : (⟨0, a⟩ : M) ≠ ⟨0, b⟩ :=
        fun h => hab (Fin.ext (congrArg (fun p : M => (p.2 : ℕ)) h))
      rw [Matrix.one_apply_ne hne]
      have hval : (a : ℕ) ≠ (b : ℕ) := fun h => hab (Fin.ext h)
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb] at hval ⊢
  have hquad : risQuadMatrix sys F₁ F₂ = (1 : Matrix M M ℂ) := by
    rw [risQuadMatrix_def]
    dsimp only [F₁, F₂]
    rw [Matrix.one_mul, Matrix.mul_one, hrx_gram, htx_gram, Matrix.transpose_one]
    ext p q
    rw [Matrix.hadamard_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [Matrix.one_apply_eq, mul_one]
    · rw [Matrix.one_apply_ne hpq, zero_mul]
  have hlam : lam = 1 := by
    dsimp only [lam]
    rw [risCurvatureBound_def, Optimization.unitTorusSpectralBound_def, hquad]
    exact maxEigenvalueBound_one
  have hdiff_zero :
      ((lam : ℂ) • (1 : Matrix M M ℂ) - risQuadMatrix sys F₁ F₂) = 0 := by
    rw [hlam, hquad, Complex.ofReal_one, one_smul, sub_self]
  have hphi : risLinearVec sys W F₁ F₂ = fun _ : M => (1 : ℂ) := by
    rw [risLinearVec_def]
    dsimp only [W, F₁, F₂]
    rw [Matrix.mul_one, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.mul_one]
    ext ⟨i, k⟩
    rw [Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    simp only [MultiRISSystem.aggTxChannel_apply, MultiRISSystem.aggRxChannel_apply, sys,
      Matrix.of_apply]
    have hk : (k : ℕ) = 0 ∨ (k : ℕ) = 1 := by
      have hlt : (k : ℕ) < 2 := k.isLt.trans_eq (equalPartitionElements_apply 1 2 _)
      omega
    rcases hk with hk | hk <;> simp [hk]
  have hopt_eq : θ_opt = fun _ _ => (1 : ℂ) := by
    ext i k
    dsimp only [θ_opt]
    rw [risPhaseOpt_apply, Optimization.unitTorusQuadMMStep_def, hdiff_zero, Matrix.zero_mulVec,
      zero_add, hphi]
    have hc : (star (fun _ : M => (1 : ℂ))) ⟨i, k⟩ = 1 := star_one ℂ
    have hne : (star (fun _ : M => (1 : ℂ))) ⟨i, k⟩ ≠ 0 := by
      rw [hc]
      exact one_ne_zero
    rw [Optimization.unitPhaseAlign_apply_eq_div_norm hne, hc]
    simp
  have hpaper_eq : θ_paper = fun _ _ => (-1 : ℂ) := by
    ext i k
    dsimp only [θ_paper]
    rw [unflattenPhase_apply, hdiff_zero, Matrix.zero_mulVec, zero_sub, hphi]
    have hc : (-star (fun _ : M => (1 : ℂ))) ⟨i, k⟩ = -1 := congrArg Neg.neg (star_one ℂ)
    have hne : (-star (fun _ : M => (1 : ℂ))) ⟨i, k⟩ ≠ 0 := by
      rw [hc]
      norm_num
    rw [Optimization.unitPhaseAlign_apply_eq_div_norm hne, hc]
    simp
  have hF₂_norm : ‖F₂‖ ^ 2 = 2 := by
    have hF₂ : F₂ = Matrix.of ![![1, 0], ![0, 1]] := Matrix.one_fin_two
    rw [hF₂, finTwo_norm_sq]
    norm_num
  have heff_opt :
      F₂ * sys.effectiveChannel θ_opt * F₁ - W = Matrix.of ![![0, 0], ![0, 0]] := by
    dsimp only [F₁, F₂, W]
    rw [Matrix.one_mul, Matrix.mul_one, hopt_eq, MultiRISSystem.effectiveChannel_def,
      Fin.sum_univ_one]
    ext r c
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, sys, Matrix.of_apply, Matrix.one_apply]
    rw [equalPartitionElements_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp
  have heff_init :
      F₂ * sys.effectiveChannel θ₀ * F₁ - W = Matrix.of ![![0, 0], ![0, Complex.I - 1]] := by
    dsimp only [F₁, F₂, W]
    rw [Matrix.one_mul, Matrix.mul_one, MultiRISSystem.effectiveChannel_def, Fin.sum_univ_one]
    ext r c
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, sys, θ₀, Matrix.of_apply, Matrix.one_apply]
    rw [equalPartitionElements_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp
  have heff_paper :
      F₂ * sys.effectiveChannel θ_paper * F₁ - W = Matrix.of ![![-2, 0], ![0, -2]] := by
    dsimp only [F₁, F₂, W]
    rw [Matrix.one_mul, Matrix.mul_one, hpaper_eq, MultiRISSystem.effectiveChannel_def,
      Fin.sum_univ_one]
    ext r c
    rw [Matrix.sub_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, sys, Matrix.of_apply, Matrix.one_apply]
    rw [equalPartitionElements_apply, Fin.sum_univ_two]
    fin_cases r <;> fin_cases c <;> simp <;> norm_num
  have hnorm_I_sub : ‖Complex.I - 1‖ ^ 2 = 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    norm_num
  have hobj_opt : airFCObj sys W σSq F₁ F₂ θ_opt = 2 := by
    rw [airFCObj_def, heff_opt, finTwo_norm_sq, hF₂_norm]
    norm_num [σSq]
  have hobj_init : airFCObj sys W σSq F₁ F₂ θ₀ = 4 := by
    rw [airFCObj_def, heff_init, finTwo_norm_sq, hnorm_I_sub, hF₂_norm]
    norm_num [σSq]
  have hobj_paper : airFCObj sys W σSq F₁ F₂ θ_paper = 10 := by
    rw [airFCObj_def, heff_paper, finTwo_norm_sq, hF₂_norm]
    norm_num [σSq]
  have hmax_maj :
      IsMaxOn (risMajorizer sys W F₁ F₂ lam θ₀) {θ | IsUnitModulusRIS θ} θ_paper := by
    intro θ hθ
    change risMajorizer sys W F₁ F₂ lam θ₀ θ ≤ risMajorizer sys W F₁ F₂ lam θ₀ θ_paper
    rw [risMajorizer_def, risMajorizer_def]
    refine add_le_add_left ?_ (‖W‖ ^ 2)
    have hflat_paper :
        flatPhase θ_paper =
          Optimization.unitPhaseAlign
            (-(((lam : ℂ) • (1 : Matrix M M ℂ) - risQuadMatrix sys F₁ F₂) *ᵥ flatPhase θ₀ +
              star (risLinearVec sys W F₁ F₂))) := by
      dsimp only [θ_paper]
      rw [flatPhase_unflattenPhase, hdiff_zero, Matrix.zero_mulVec, zero_sub, zero_add]
    rw [hflat_paper]
    exact Optimization.isMaxOn_unitTorusQuadMajorizer_neg_sign
      (risQuadMatrix sys F₁ F₂) (risLinearVec sys W F₁ F₂) lam (flatPhase θ₀)
      ((flatPhase_mem_unitTorus_iff θ).mpr hθ)
  have hnot_min_maj :
      ¬ IsMinOn (risMajorizer sys W F₁ F₂ lam θ₀) {θ | IsUnitModulusRIS θ} θ_paper := by
    intro hmin
    have hopt_mem : θ_opt ∈ {θ | IsUnitModulusRIS θ} :=
      risPhaseOpt_isUnitModulusRIS sys W F₁ F₂ lam θ₀
    have hle :
        risMajorizer sys W F₁ F₂ lam θ₀ θ_paper ≤
          risMajorizer sys W F₁ F₂ lam θ₀ θ_opt :=
      hmin hopt_mem
    have hmaj_eq : ∀ {θ : ∀ i : Fin 1, Fin (equalPartitionElements 1 2 i) → ℂ},
        IsUnitModulusRIS θ →
        risMajorizer sys W F₁ F₂ lam θ₀ θ = ‖F₂ * sys.effectiveChannel θ * F₁ - W‖ ^ 2 := by
      intro θ hθ
      have hgap := risMajorizer_sub_subproblemObj_eq sys W F₁ F₂ lam θ₀ hθ
      rw [hdiff_zero, Matrix.zero_mulVec, dotProduct_zero, map_zero, sub_eq_zero] at hgap
      exact hgap
    rw [hmaj_eq hpaper_unit, hmaj_eq hopt_mem, heff_paper, heff_opt, finTwo_norm_sq,
      finTwo_norm_sq] at hle
    norm_num at hle
  exact ⟨by norm_num [Pmax], by norm_num [σSq], hfeas, hpaper_unit,
    by linarith, by linarith, hmax_maj, hnot_min_maj⟩

end SubproblemCounterexamples

end Papers.arxiv_2505_01170
