module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DiagDominant
public import Papers.arxiv_2509_09122.Defs

/-!
# Steady-State Binomial Moment Hierarchy, Varah Bound, and Layer Solver

Formalization of Sections 3.1–3.2, Theorem 1, Algorithm S.1,
and Figure 2 of Yuntao Lu and Yunxin Zhang, *Approximation Error of the Burst Approximation for a
Stochastic Gene Expression Model* (`arXiv:2509.09122v3`), proved under standard Lean axioms:

1. **Steady-state recurrence (`bmHierarchyEquation`, `SatisfiesSteadyStateHierarchy`)**: the
   coupled steady-state linear system `\eqref{BM_hierachy}` for matrix-valued binomial moments
   `𝓑_{p,q}` with `𝓑_{0,0} = I_N`.
2. **Boundary `(0, 0)` source discrepancy and stationary rank-one repair
   (`bmHierarchyEquation_zero_zero_ne_zero_of_B00_eq_one`, `stationaryProjMatrix`)**: refutation of
   Eq. `\eqref{BM_hierachy}` at `(p, q) = (0, 0)` when `𝓑_{0,0} = I_N` and `D ≠ 0` (including
   `figOneRates`), together with the rank-one stationary projection `Π * 𝓑_{p,q}` (`Π i j = π j`)
   solving `\eqref{BM_hierachy}` for all `(p, q) ∈ ℕ × ℕ` while preserving coarse-grained moments.
3. **Theorem 1 / Levy–Desplanques / Varah `ℓ_∞` inverse bound (`minRowDomMargin`,
   `linfty_opNorm_inv_le_minRowDomMargin`, `linfty_opNorm_inv_smul_one_sub_generator_le`)**:
   invertibility and `‖C⁻¹‖_∞ ≤ Θ⁻¹` where `Θ = min_i (|c_{i,i}| - ∑_{j ≠ i} |c_{i,j}|)`, and
   `‖(γ I - D)⁻¹‖_∞ ≤ γ⁻¹` for `γ > 0`.
4. **Algorithm S.1 and constructive hierarchical solver (`solveRight`, `algorithmS1`,
   `hierarchicalSolver`, `hierarchicalSolver_solves`, `hierarchicalSolver_unique`,
   `hierarchicalSolver_figOneRates_witness`)**: explicit layer-by-layer (`L = p + q` upward)
   right-to-left (`p = L` down to `0`) solver and Figure 2 witness.

## Main declarations

* `Papers.arxiv_2509_09122.bmHierarchyEquation`,
  `Papers.arxiv_2509_09122.SatisfiesSteadyStateHierarchy`: steady-state moment system.
* `Papers.arxiv_2509_09122.figOneRates_bmHierarchyEquation_zero_zero_ne_zero`,
  `Papers.arxiv_2509_09122.stationaryProjMatrix`,
  `Papers.arxiv_2509_09122.stationaryProjMatrix_mul_hierarchicalSolver_solves_all`: `(0, 0)`
  boundary discrepancy disproof and stationary rank-one projection repair.
* `Papers.arxiv_2509_09122.minRowDomMargin`,
  `Papers.arxiv_2509_09122.linfty_opNorm_inv_le_minRowDomMargin`,
  `Papers.arxiv_2509_09122.linfty_opNorm_inv_smul_one_sub_generator_le`: Theorem 1 and Varah
  resolvent bound.
* `Papers.arxiv_2509_09122.solveRight`, `Papers.arxiv_2509_09122.algorithmS1`,
  `Papers.arxiv_2509_09122.algorithmS1_eq_hierarchicalSolver`,
  `Papers.arxiv_2509_09122.hierarchicalSolver`,
  `Papers.arxiv_2509_09122.hierarchicalSolver_figOneRates_witness`: Algorithm S.1, existence,
  uniqueness, and Figure 2 witness.

## Formalization notes

* `main.tex` (`arXiv:2509.09122v3`, lines 136–141, Eq.
  `\eqref{BM_hierachy}`): setting `𝓑_{0,0} = I_N` makes the `(p, q) = (0, 0)` equation read
  `I_N D = D = 0`, which fails whenever `D ≠ 0` (see
  `figOneRates_bmHierarchyEquation_zero_zero_ne_zero`). Restricting Eq. `\eqref{BM_hierachy}` to
  `p + q > 0` (matching Algorithm S.1) or replacing `𝓑_{0,0}` by the rank-1 stationary projection
  `Π` (`Π_{i,j} = π_j`, `πᵀ D = 0`) resolves the `(0, 0)` equation for all `(p, q) ∈ ℕ × ℕ` and
  yields identical coarse-grained moments `πᵀ (Π 𝓑_{p,q}) 1 = πᵀ 𝓑_{p,q} 1`.
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2509_09122

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Steady-state binomial moment recurrence and `(0, 0)` boundary discrepancy -/

/-- Left-hand side of the steady-state binomial moment recurrence Eq. `\eqref{BM_hierachy}`:
`B_{p,q}(D - (u p + δ q) I) + B_{p-1,q} D₁ + v p B_{p,q-1} + v (p + 1) B_{p+1,q-1}`. -/
def bmHierarchyEquation (R : GeneExpressionRates S)
    (B : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ) : Matrix S S ℝ :=
  B p q * (R.D - ((p : ℝ) * R.u + (q : ℝ) * R.δ) • 1) +
    (if 0 < p then B (p - 1) q * R.D₁ else 0) +
    (if 0 < q then
      ((p : ℝ) * R.v) • B p (q - 1) +
      (((p + 1 : ℕ) : ℝ) * R.v) • B (p + 1) (q - 1)
    else 0)

/-- Unfolding lemma for `bmHierarchyEquation`. -/
theorem bmHierarchyEquation_def (R : GeneExpressionRates S)
    (B : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ) :
    bmHierarchyEquation R B p q =
      B p q * (R.D - ((p : ℝ) * R.u + (q : ℝ) * R.δ) • 1) +
        (if 0 < p then B (p - 1) q * R.D₁ else 0) +
        (if 0 < q then
          ((p : ℝ) * R.v) • B p (q - 1) +
          (((p + 1 : ℕ) : ℝ) * R.v) • B (p + 1) (q - 1)
        else 0) := rfl

/-- Steady-state recurrence system for the matrix-valued binomial moments `B p q` (`p, q ∈ ℕ`):
`B 0 0 = 1` and for `p + q > 0`, `bmHierarchyEquation R B p q = 0`. -/
def SatisfiesSteadyStateHierarchy (R : GeneExpressionRates S)
    (B : ℕ → ℕ → Matrix S S ℝ) : Prop :=
  B 0 0 = 1 ∧ ∀ p q : ℕ, 0 < p + q → bmHierarchyEquation R B p q = 0

/-- Unfolding lemma for `SatisfiesSteadyStateHierarchy`. -/
theorem satisfiesSteadyStateHierarchy_def (R : GeneExpressionRates S)
    (B : ℕ → ℕ → Matrix S S ℝ) :
    SatisfiesSteadyStateHierarchy R B ↔
      B 0 0 = 1 ∧
        ∀ p q : ℕ, 0 < p + q →
          B p q * (R.D - ((p : ℝ) * R.u + (q : ℝ) * R.δ) • 1) +
            (if 0 < p then B (p - 1) q * R.D₁ else 0) +
            (if 0 < q then
              ((p : ℝ) * R.v) • B p (q - 1) +
              (((p + 1 : ℕ) : ℝ) * R.v) • B (p + 1) (q - 1)
            else 0) = 0 := Iff.rfl

/-- At `(p, q) = (0, 0)`, imposing `B 0 0 = 1` reduces Eq. `\eqref{BM_hierachy}` to `R.D`. -/
theorem bmHierarchyEquation_zero_zero_of_B00_eq_one (R : GeneExpressionRates S)
    {B : ℕ → ℕ → Matrix S S ℝ} (hB00 : B 0 0 = 1) :
    bmHierarchyEquation R B 0 0 = R.D := by
  simp [bmHierarchyEquation, hB00]

/-- **Boundary Discrepancy Disproof at `(0, 0)`**: whenever `R.D ≠ 0`, any family `B` with
`B 0 0 = 1` violates Eq. `\eqref{BM_hierachy}` at `(p, q) = (0, 0)`. -/
theorem bmHierarchyEquation_zero_zero_ne_zero_of_B00_eq_one (R : GeneExpressionRates S)
    {B : ℕ → ℕ → Matrix S S ℝ} (hB00 : B 0 0 = 1) (hD : R.D ≠ 0) :
    bmHierarchyEquation R B 0 0 ≠ 0 := by
  rw [bmHierarchyEquation_zero_zero_of_B00_eq_one R hB00]
  exact hD

/-- Rank-one stationary projection matrix `Π_{i,j} = π_j` with every row equal to `π`. -/
def stationaryProjMatrix {S : Type*} (π : S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun _ j ↦ π j

/-- Entrywise evaluation of `stationaryProjMatrix`. -/
@[simp]
lemma stationaryProjMatrix_apply {S : Type*} (π : S → ℝ) (i j : S) :
    stationaryProjMatrix π i j = π j := rfl

/-- Left multiplication by `stationaryProjMatrix π` annihilates `R.D` whenever `π ᵥ* R.D = 0`. -/
theorem stationaryProjMatrix_mul_generator_eq_zero (R : GeneExpressionRates S)
    {π : S → ℝ} (hπ : π ᵥ* R.D = 0) :
    stationaryProjMatrix π * R.D = 0 := by
  ext i j
  simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct] using congr_fun hπ j

omit [DecidableEq S] in
/-- `stationaryProjMatrix π` preserves the all-ones vector when `∑ j, π j = 1`. -/
theorem stationaryProjMatrix_mulVec_ones (π : S → ℝ) (hπ : ∑ j : S, π j = 1) :
    stationaryProjMatrix π *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ (1 : ℝ) := by
  ext i; simp [Matrix.mulVec, dotProduct, hπ]

omit [DecidableEq S] in
/-- Left multiplication of `stationaryProjMatrix π` by `π` yields `π` when `∑ i, π i = 1`. -/
theorem vecMul_stationaryProjMatrix (π : S → ℝ) (hπ : ∑ i : S, π i = 1) :
    π ᵥ* stationaryProjMatrix π = π := by
  ext j; simp [Matrix.vecMul, dotProduct, ← Finset.sum_mul, hπ]

/-- `bmHierarchyEquation` commutes with left multiplication by `stationaryProjMatrix π`. -/
theorem bmHierarchyEquation_stationaryProjMatrix_mul (R : GeneExpressionRates S)
    (π : S → ℝ) (B : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ) :
    bmHierarchyEquation R (fun a b ↦ stationaryProjMatrix π * B a b) p q =
      stationaryProjMatrix π * bmHierarchyEquation R B p q := by
  simp only [bmHierarchyEquation, Matrix.mul_assoc, Matrix.mul_add]
  congr 1
  · congr 1; split_ifs <;> simp
  · split_ifs <;> simp [Matrix.mul_add]

/-! ### Theorem 1 and Levy–Desplanques / Varah `ℓ_∞` inverse bound -/

/-- Under `Matrix.Norms.Operator`, the matrix infinity norm `‖C‖` equals the maximum absolute row
sum `max_i ∑_j |C i j|`. -/
theorem linfty_opNorm_eq_sup_row_abs_sum {m n : Type*} [Fintype m] [Fintype n] [Nonempty m]
    (C : Matrix m n ℝ) :
    ‖C‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : n, |C i j|) := by
  rw [Matrix.linfty_opNorm_def]
  set f : m → NNReal := fun i ↦ ∑ j : n, ‖C i j‖₊
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ j : n, |C i j|)
  have hM : 0 ≤ M := le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    (Finset.le_sup' (fun i ↦ ∑ j : n, |C i j|) (Finset.mem_univ (Classical.arbitrary m)))
  let M' : NNReal := ⟨M, hM⟩
  have hM_coe : (M' : ℝ) = M := rfl
  have hf_coe : ∀ i : m, (f i : ℝ) = ∑ j : n, |C i j| := fun i ↦ by
    simp [f, NNReal.coe_sum, coe_nnNorm, Real.norm_eq_abs]
  apply le_antisymm
  · rw [← hM_coe]
    refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i _ ↦ ?_)
    refine NNReal.coe_le_coe.mp ?_
    rw [hf_coe i, hM_coe]
    exact Finset.le_sup' (fun k ↦ ∑ j : n, |C k j|) (Finset.mem_univ i)
  · refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [← hf_coe i]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := f) (Finset.mem_univ i))

/-- Minimum row diagonal-dominance margin
`Θ := min_i (|c_{i,i}| - ∑_{j ≠ i} |c_{i,j}|)` of a nonempty square matrix `C`. -/
noncomputable def minRowDomMargin {n R : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [SeminormedAddCommGroup R] (C : Matrix n n R) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty C.rowDomMargin

/-- Unfolding lemma for `minRowDomMargin`. -/
theorem minRowDomMargin_def {n R : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [SeminormedAddCommGroup R] (C : Matrix n n R) :
    minRowDomMargin C = Finset.univ.inf' Finset.univ_nonempty C.rowDomMargin := rfl

/-- Every row dominance margin is bounded below by `minRowDomMargin C`. -/
theorem minRowDomMargin_le {n R : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    [SeminormedAddCommGroup R] (C : Matrix n n R) (i : n) :
    minRowDomMargin C ≤ C.rowDomMargin i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- Every strictly row diagonally dominant matrix on a nonempty index type has
`0 < minRowDomMargin C`. -/
theorem minRowDomMargin_pos_of_isStrictlyRowDiagDominant {n K : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] [NormedField K] {C : Matrix n n K} (hC : C.IsStrictlyRowDiagDominant) :
    0 < minRowDomMargin C :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦
    Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mp hC i

/-- **Levy–Desplanques / Varah `ℓ_∞` inverse norm bound**: if every row diagonal-dominance margin
of `C : Matrix S S ℝ` is bounded below by `Θ > 0`, then `‖C⁻¹‖_∞ ≤ Θ⁻¹`. -/
theorem linfty_opNorm_inv_le_of_le_rowDomMargin {C : Matrix S S ℝ} {Θ : ℝ} (hΘ : 0 < Θ)
    (hdom : ∀ i, Θ ≤ C.rowDomMargin i) : ‖C⁻¹‖ ≤ Θ⁻¹ := by
  rw [Matrix.linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hΘ.le)
    (Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin hΘ hdom)

/-- **Theorem 1**: for any strictly row diagonally dominant matrix `C` with
`Θ = min_i (|c_{i,i}| - ∑_{j ≠ i} |c_{i,j}|)`, `‖C⁻¹‖_∞ ≤ Θ⁻¹`. -/
theorem linfty_opNorm_inv_le_minRowDomMargin [Nonempty S] {C : Matrix S S ℝ}
    (hC : C.IsStrictlyRowDiagDominant) :
    ‖C⁻¹‖ ≤ (minRowDomMargin C)⁻¹ :=
  linfty_opNorm_inv_le_of_le_rowDomMargin
    (minRowDomMargin_pos_of_isStrictlyRowDiagDominant hC) (minRowDomMargin_le C)

/-- For any Markov generator `R.D` and scalar `γ`, the `i`-th row dominance margin of
`γ • 1 - R.D` equals `|γ - R.D i i| + R.D i i`. -/
lemma rowDomMargin_smul_one_sub_generator (R : GeneExpressionRates S) (γ : ℝ) (i : S) :
    (γ • (1 : Matrix S S ℝ) - R.D).rowDomMargin i = |γ - R.D i i| + R.D i i := by
  rw [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
    Real.norm_eq_abs]
  have hoff : (∑ j ∈ Finset.univ.erase i, |γ * (1 : Matrix S S ℝ) i j - R.D i j|) =
      -R.D i i := by
    have h1 : (∑ j ∈ Finset.univ.erase i, |γ * (1 : Matrix S S ℝ) i j - R.D i j|) =
        ∑ j ∈ Finset.univ.erase i, R.D i j := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
      rw [Matrix.one_apply_ne hij, mul_zero, zero_sub, abs_neg, abs_of_nonneg]
      rw [R.D_apply_ne hij]
      exact add_nonneg (R.a_nonneg i j hij) (R.b_nonneg i j)
    rw [h1]
    have hrow := R.D_row_sum i
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ R.D i j) (Finset.mem_univ i)] at hrow
    linarith
  rw [hoff]; ring

/-- For `γ ≥ 0`, every row dominance margin of `γ • 1 - R.D` equals `γ`. -/
lemma rowDomMargin_smul_one_sub_generator_of_nonneg (R : GeneExpressionRates S) {γ : ℝ}
    (hγ : 0 ≤ γ) (i : S) :
    (γ • (1 : Matrix S S ℝ) - R.D).rowDomMargin i = γ := by
  rw [rowDomMargin_smul_one_sub_generator]
  have hdiag : R.D i i ≤ 0 := by
    rw [R.D_apply_self]
    have ha : 0 ≤ ∑ k ∈ Finset.univ.erase i, R.a i k :=
      Finset.sum_nonneg fun k hk ↦ R.a_nonneg i k (Finset.ne_of_mem_erase hk).symm
    have hb : 0 ≤ ∑ k ∈ Finset.univ.erase i, R.b i k :=
      Finset.sum_nonneg fun k _ ↦ R.b_nonneg i k
    linarith
  rw [abs_of_nonneg (by linarith)]; ring

/-- For `γ > 0`, `γ • 1 - R.D` is strictly row diagonally dominant. -/
lemma isStrictlyRowDiagDominant_smul_one_sub_generator (R : GeneExpressionRates S) {γ : ℝ}
    (hγ : 0 < γ) : (γ • (1 : Matrix S S ℝ) - R.D).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_iff_rowDomMargin_pos.mpr fun i ↦ by
    rw [rowDomMargin_smul_one_sub_generator_of_nonneg R hγ.le i]; exact hγ

/-- For `γ > 0`, `γ • 1 - R.D` is nonsingular (`IsUnit`). -/
theorem isUnit_smul_one_sub_generator (R : GeneExpressionRates S) {γ : ℝ} (hγ : 0 < γ) :
    IsUnit (γ • (1 : Matrix S S ℝ) - R.D) :=
  (isStrictlyRowDiagDominant_smul_one_sub_generator R hγ).isUnit

/-- For `γ > 0`, `‖(γ • 1 - R.D)⁻¹‖_∞ ≤ γ⁻¹`. -/
theorem linfty_opNorm_inv_smul_one_sub_generator_le (R : GeneExpressionRates S) {γ : ℝ}
    (hγ : 0 < γ) : ‖(γ • (1 : Matrix S S ℝ) - R.D)⁻¹‖ ≤ γ⁻¹ :=
  linfty_opNorm_inv_le_of_le_rowDomMargin hγ fun i ↦
    (rowDomMargin_smul_one_sub_generator_of_nonneg R hγ.le i).ge

/-! ### Layer-by-layer hierarchical solver and Algorithm S.1 -/

/-- **Hierarchical Layer Solver**: computes the steady-state binomial moments `𝓑_{p,q}`
layer-by-layer (`L = p + q` from `0` upward) and right-to-left within each layer
(`p = L` down to `0`, i.e. `q = 0` up to `L`) by solving
`𝓑_{p,q} ((u p + δ q) I - D) = 𝓑_{p-1,q} D₁ + v p 𝓑_{p,q-1} + v (p + 1) 𝓑_{p+1,q-1}`. -/
noncomputable def hierarchicalSolver (R : GeneExpressionRates S) (p q : ℕ) : Matrix S S ℝ :=
  if 0 < p + q then
    let prev : Matrix S S ℝ :=
      (if 0 < p then hierarchicalSolver R (p - 1) q * R.D₁ else 0) +
      (if 0 < q then
        ((p : ℝ) * R.v) • hierarchicalSolver R p (q - 1) +
        (((p + 1 : ℕ) : ℝ) * R.v) • hierarchicalSolver R (p + 1) (q - 1)
      else 0)
    prev * (((p : ℝ) * R.u + (q : ℝ) * R.δ) • (1 : Matrix S S ℝ) - R.D)⁻¹
  else
    1
termination_by (p + q, q)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · have hfst : p + 1 + (q - 1) = p + q := by omega
    rw [hfst]; exact Prod.Lex.right _ (by omega)

/-- Base layer `L = 0` of `hierarchicalSolver`: `𝓑_{0,0} = I`. -/
theorem hierarchicalSolver_zero_zero (R : GeneExpressionRates S) :
    hierarchicalSolver R 0 0 = 1 := by
  simp [hierarchicalSolver]

/-- Recurrence step of `hierarchicalSolver` for `0 < p + q`. -/
theorem hierarchicalSolver_eq (R : GeneExpressionRates S) {p q : ℕ} (hpq : 0 < p + q) :
    hierarchicalSolver R p q =
      ((if 0 < p then hierarchicalSolver R (p - 1) q * R.D₁ else 0) +
        (if 0 < q then
          ((p : ℝ) * R.v) • hierarchicalSolver R p (q - 1) +
          (((p + 1 : ℕ) : ℝ) * R.v) • hierarchicalSolver R (p + 1) (q - 1)
        else 0)) *
        (((p : ℝ) * R.u + (q : ℝ) * R.δ) • (1 : Matrix S S ℝ) - R.D)⁻¹ := by
  rw [hierarchicalSolver]; simp only [hpq, ↓reduceIte]

omit [Fintype S] [DecidableEq S] in
private lemma rate_shift_pos (R : GeneExpressionRates S) {p q : ℕ} (hpq : 0 < p + q) :
    0 < (p : ℝ) * R.u + (q : ℝ) * R.δ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hq_real : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have := mul_pos hq_real R.δ_pos
    simp only [Nat.cast_zero, zero_mul, zero_add]; linarith
  · have hp_real : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    have := mul_pos hp_real R.u_pos
    have hq_nonneg : 0 ≤ (q : ℝ) * R.δ := mul_nonneg (Nat.cast_nonneg q) R.δ_pos.le
    linarith

/-- **Existence / Soundness of Hierarchical Solver**: `hierarchicalSolver R` solves the
steady-state binomial moment hierarchy for every parameter set `R`. -/
theorem hierarchicalSolver_solves (R : GeneExpressionRates S) :
    SatisfiesSteadyStateHierarchy R (hierarchicalSolver R) := by
  refine ⟨hierarchicalSolver_zero_zero R, fun p q hpq ↦ ?_⟩
  rw [bmHierarchyEquation, hierarchicalSolver_eq R hpq]
  set γ : ℝ := (p : ℝ) * R.u + (q : ℝ) * R.δ
  set M : Matrix S S ℝ := γ • (1 : Matrix S S ℝ) - R.D
  set prev : Matrix S S ℝ :=
    (if 0 < p then hierarchicalSolver R (p - 1) q * R.D₁ else 0) +
    (if 0 < q then
      ((p : ℝ) * R.v) • hierarchicalSolver R p (q - 1) +
      (((p + 1 : ℕ) : ℝ) * R.v) • hierarchicalSolver R (p + 1) (q - 1)
    else 0)
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_smul_one_sub_generator R (rate_shift_pos R hpq))
  have hRD : R.D - γ • (1 : Matrix S S ℝ) = -M := by simp [M]
  rw [hRD, Matrix.mul_neg, Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet, Matrix.mul_one,
    add_assoc]
  exact neg_add_cancel prev

/-- **Stationary Projection Repair**: multiplying `hierarchicalSolver R` on the left by
`stationaryProjMatrix π` (`π ᵥ* R.D = 0`) solves Eq. `\eqref{BM_hierachy}` for all
`(p, q) ∈ ℕ × ℕ` including `(0, 0)`. -/
theorem stationaryProjMatrix_mul_hierarchicalSolver_solves_all (R : GeneExpressionRates S)
    {π : S → ℝ} (hπ : π ᵥ* R.D = 0) (p q : ℕ) :
    bmHierarchyEquation R (fun a b ↦ stationaryProjMatrix π * hierarchicalSolver R a b) p q =
      0 := by
  rw [bmHierarchyEquation_stationaryProjMatrix_mul]
  rcases Nat.eq_zero_or_pos (p + q) with hpq0 | hpq
  · have hp0 : p = 0 := by omega
    have hq0 : q = 0 := by omega
    subst hp0; subst hq0
    rw [bmHierarchyEquation_zero_zero_of_B00_eq_one R (hierarchicalSolver_zero_zero R)]
    exact stationaryProjMatrix_mul_generator_eq_zero R hπ
  · rw [(hierarchicalSolver_solves R).2 p q hpq, Matrix.mul_zero]

/-- **Coarse-Grained Invariance under Stationary Projection Repair**: replacing `𝓑_{p,q}` with
`Π 𝓑_{p,q}` leaves every coarse-grained moment `πᵀ 𝓑_{p,q} 1` unchanged. -/
theorem stationaryProjMatrix_mul_coarse_moment_eq (R : GeneExpressionRates S)
    {π : S → ℝ} (hπ : ∑ i : S, π i = 1) (p q : ℕ) :
    π ⬝ᵥ ((stationaryProjMatrix π * hierarchicalSolver R p q) *ᵥ fun _ ↦ (1 : ℝ)) =
      π ⬝ᵥ (hierarchicalSolver R p q *ᵥ fun _ ↦ (1 : ℝ)) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, vecMul_stationaryProjMatrix π hπ]

/-- **Uniqueness of Steady-State Binomial Moments**: any solution `B` to
`SatisfiesSteadyStateHierarchy R B` coincides identically with `hierarchicalSolver R`. -/
theorem hierarchicalSolver_unique (R : GeneExpressionRates S)
    {B : ℕ → ℕ → Matrix S S ℝ} (hB : SatisfiesSteadyStateHierarchy R B) (p q : ℕ) :
    B p q = hierarchicalSolver R p q := by
  suffices h : ∀ L q p : ℕ, p + q = L → B p q = hierarchicalSolver R p q from h (p + q) q p rfl
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ihL =>
    intro q
    induction q using Nat.strong_induction_on with
    | ind q ihq =>
      intro p hpL
      rcases Nat.eq_zero_or_pos L with rfl | hL
      · have hp0 : p = 0 := by omega
        have hq0 : q = 0 := by omega
        subst hp0; subst hq0; rw [hB.1, hierarchicalSolver_zero_zero]
      · have hpq : 0 < p + q := by omega
        have h_prev1 : (if 0 < p then B (p - 1) q * R.D₁ else 0) =
            if 0 < p then hierarchicalSolver R (p - 1) q * R.D₁ else 0 := by
          split_ifs with hp
          · rw [ihL ((p - 1) + q) (by omega) q (p - 1) rfl]
          · rfl
        have h_prev2 : (if 0 < q then
              ((p : ℝ) * R.v) • B p (q - 1) +
              (((p + 1 : ℕ) : ℝ) * R.v) • B (p + 1) (q - 1)
            else 0) =
            if 0 < q then
              ((p : ℝ) * R.v) • hierarchicalSolver R p (q - 1) +
              (((p + 1 : ℕ) : ℝ) * R.v) • hierarchicalSolver R (p + 1) (q - 1)
            else 0 := by
          split_ifs with hq
          · rw [ihL (p + (q - 1)) (by omega) (q - 1) p rfl,
              ihq (q - 1) (by omega) (p + 1) (by omega)]
          · rfl
        set γ : ℝ := (p : ℝ) * R.u + (q : ℝ) * R.δ
        set M : Matrix S S ℝ := γ • (1 : Matrix S S ℝ) - R.D
        have hdet : IsUnit M.det :=
          (Matrix.isUnit_iff_isUnit_det M).mp
            (isUnit_smul_one_sub_generator R (rate_shift_pos R hpq))
        have heq := hB.2 p q hpq
        rw [bmHierarchyEquation] at heq
        have hRD : R.D - γ • (1 : Matrix S S ℝ) = -M := by simp [M]
        rw [hRD, Matrix.mul_neg, add_assoc] at heq
        have hBM : B p q * M =
            (if 0 < p then B (p - 1) q * R.D₁ else 0) +
            (if 0 < q then
              ((p : ℝ) * R.v) • B p (q - 1) +
              (((p + 1 : ℕ) : ℝ) * R.v) • B (p + 1) (q - 1)
            else 0) :=
          neg_add_eq_zero.mp heq
        calc B p q = B p q * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M hdet, Matrix.mul_one]
          _ = (B p q * M) * M⁻¹ := (Matrix.mul_assoc _ _ _).symm
          _ = ((if 0 < p then hierarchicalSolver R (p - 1) q * R.D₁ else 0) +
                (if 0 < q then
                  ((p : ℝ) * R.v) • hierarchicalSolver R p (q - 1) +
                  (((p + 1 : ℕ) : ℝ) * R.v) • hierarchicalSolver R (p + 1) (q - 1)
                else 0)) * M⁻¹ := by rw [hBM, h_prev1, h_prev2]
          _ = hierarchicalSolver R p q := (hierarchicalSolver_eq R hpq).symm

/-- Right linear-system solver `SolveRight(M, Y) = Y * M⁻¹` solving `X * M = Y`
(Algorithm S.1, lines 618–622). -/
noncomputable def solveRight (M Y : Matrix S S ℝ) : Matrix S S ℝ :=
  Y * M⁻¹

/-- Unfolding lemma for `solveRight`. -/
theorem solveRight_def (M Y : Matrix S S ℝ) :
    solveRight M Y = Y * M⁻¹ := rfl

/-- Correctness of `solveRight`: when `M` is a unit, `solveRight M Y * M = Y`. -/
theorem solveRight_mul_self {M : Matrix S S ℝ} (hM : IsUnit M) (Y : Matrix S S ℝ) :
    solveRight M Y * M = Y := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  rw [solveRight, Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet, Matrix.mul_one]

private lemma matrix_inv_neg (M : Matrix S S ℝ) : (-M)⁻¹ = -M⁻¹ := by
  by_cases hS : IsEmpty S
  · exact Subsingleton.elim _ _
  · have hpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hS)
    rw [Matrix.inv_def, Matrix.inv_def, Matrix.det_neg, ← neg_one_smul ℝ M,
      Matrix.adjugate_smul, Ring.inverse_eq_inv, Ring.inverse_eq_inv, mul_inv,
      ← inv_pow, inv_neg, inv_one, smul_smul, ← neg_one_smul ℝ (M.det⁻¹ • M.adjugate),
      smul_smul]
    congr 1
    rw [mul_right_comm, ← pow_add,
      show Fintype.card S + (Fintype.card S - 1) = 2 * (Fintype.card S - 1) + 1 by omega,
      pow_add, pow_mul]
    norm_num

/-- Negating both arguments leaves `solveRight` unchanged: `SolveRight(-M, -Y) = SolveRight(M, Y)`,
reconciling the Algorithm S.1 block `M_p = D - (u p + δ q) I` and negated RHS with
`((u p + δ q) I - D)`. -/
theorem solveRight_neg_neg (M Y : Matrix S S ℝ) :
    solveRight (-M) (-Y) = solveRight M Y := by
  rw [solveRight, solveRight, matrix_inv_neg, neg_mul_neg]

/-- Sign-convention bridge for Algorithm S.1:
`solveRight (R.D - γ • 1) (-Y) = solveRight (γ • 1 - R.D) Y`. -/
theorem solveRight_generator_sub_smul_neg (R : GeneExpressionRates S) (γ : ℝ)
    (Y : Matrix S S ℝ) :
    solveRight (R.D - γ • (1 : Matrix S S ℝ)) (-Y) =
      solveRight (γ • (1 : Matrix S S ℝ) - R.D) Y := by
  rw [← neg_sub (γ • (1 : Matrix S S ℝ)) R.D, solveRight_neg_neg]

/-- Right-to-left back-substitution pass within layer `L` of Algorithm S.1 (`\label{layer}`,
lines 628–633), computing `Z_{L - r} = 𝓑_{L - r, r}` for `r = 0, …, L` from the previous layer
table `Y : ℕ → Matrix S S ℝ`. -/
noncomputable def algorithmS1Step (R : GeneExpressionRates S) (L : ℕ)
    (Y : ℕ → Matrix S S ℝ) : ℕ → Matrix S S ℝ
  | 0 =>
    let M_L : Matrix S S ℝ := ((L : ℝ) * R.u) • (1 : Matrix S S ℝ) - R.D
    let rhs : Matrix S S ℝ := if 0 < L then Y (L - 1) * R.D₁ else 0
    solveRight M_L rhs
  | r + 1 =>
    let p : ℕ := L - (r + 1)
    let q : ℕ := r + 1
    let M_p : Matrix S S ℝ :=
      ((p : ℝ) * R.u + (q : ℝ) * R.δ) • (1 : Matrix S S ℝ) - R.D
    let rhs : Matrix S S ℝ :=
      (if 0 < p then Y (p - 1) * R.D₁ else 0) +
      ((p : ℝ) * R.v) • Y p +
      (((p + 1 : ℕ) : ℝ) * R.v) • algorithmS1Step R L Y r
    solveRight M_p rhs

/-- Layer-by-layer table produced by Algorithm S.1 (`\label{layer}`, lines 623–636):
`algorithmS1Layer R L p` stores `𝓑_{p, L - p}` for `p ≤ L` (and `0` otherwise). -/
noncomputable def algorithmS1Layer (R : GeneExpressionRates S) : ℕ → ℕ → Matrix S S ℝ
  | 0 => fun p ↦ if p = 0 then 1 else 0
  | L + 1 => fun p ↦
    if p ≤ L + 1 then algorithmS1Step R (L + 1) (algorithmS1Layer R L) (L + 1 - p) else 0

/-- **Algorithm S.1**: explicit layer-by-layer solver up to maximum order
`Lmax`, returning `𝓑_{p,q}` for `p + q ≤ Lmax`. -/
noncomputable def algorithmS1 (R : GeneExpressionRates S) (Lmax p q : ℕ) : Matrix S S ℝ :=
  if p + q ≤ Lmax then algorithmS1Layer R (p + q) p else 0

/-- Correctness of `algorithmS1Layer`: for every layer `L` and `p ≤ L`,
`algorithmS1Layer R L p = hierarchicalSolver R p (L - p)`. -/
theorem algorithmS1Layer_eq_hierarchicalSolver (R : GeneExpressionRates S) (L : ℕ) :
    ∀ p : ℕ, p ≤ L → algorithmS1Layer R L p = hierarchicalSolver R p (L - p) := by
  induction L with
  | zero =>
    intro p hp
    have hp0 : p = 0 := by omega
    subst hp0; simp [algorithmS1Layer, hierarchicalSolver_zero_zero]
  | succ L ihL =>
    have hstep : ∀ r : ℕ, r ≤ L + 1 →
        algorithmS1Step R (L + 1) (algorithmS1Layer R L) r =
          hierarchicalSolver R (L + 1 - r) r := by
      intro r
      induction r with
      | zero =>
        intro _
        have hpos0 : 0 < (L + 1 - 0) + 0 := Nat.succ_pos L
        rw [hierarchicalSolver_eq R hpos0]
        simp [algorithmS1Step, solveRight, ihL L le_rfl]
      | succ r ihr =>
        intro hr
        have hr_le : r ≤ L + 1 := Nat.le_of_succ_le hr
        have hp_le : L + 1 - (r + 1) ≤ L := by omega
        have hpr : L + 1 - r = L + 1 - (r + 1) + 1 := by omega
        have hLr : L - (L + 1 - (r + 1)) = r := by omega
        have hpq : 0 < (L + 1 - (r + 1)) + (r + 1) := Nat.add_pos_right _ (Nat.succ_pos r)
        simp only [algorithmS1Step, solveRight]
        rw [ihr hr_le, hpr, ihL _ hp_le, hLr, hierarchicalSolver_eq R hpq]
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
        have hp_term :
            (if 0 < L + 1 - (r + 1) then algorithmS1Layer R L (L + 1 - (r + 1) - 1) * R.D₁
              else 0) =
            if 0 < L + 1 - (r + 1) then
              hierarchicalSolver R (L + 1 - (r + 1) - 1) (r + 1) * R.D₁ else 0 := by
          split_ifs with hp
          · rw [ihL _ (by omega), show L - (L + 1 - (r + 1) - 1) = r + 1 by omega]
          · rfl
        rw [hp_term, add_assoc]
    intro p hp
    simp only [algorithmS1Layer, hp, ↓reduceIte]
    rw [hstep (L + 1 - p) (Nat.sub_le _ _), Nat.sub_sub_self hp]

/-- **Equivalence of Algorithm S.1 and `hierarchicalSolver`**: for all `p + q ≤ Lmax`,
`algorithmS1 R Lmax p q = hierarchicalSolver R p q`. -/
theorem algorithmS1_eq_hierarchicalSolver (R : GeneExpressionRates S) {Lmax p q : ℕ}
    (hpq : p + q ≤ Lmax) :
    algorithmS1 R Lmax p q = hierarchicalSolver R p q := by
  simp only [algorithmS1, hpq, ↓reduceIte]
  rw [algorithmS1Layer_eq_hierarchicalSolver R (p + q) p (Nat.le_add_right p q),
    Nat.add_sub_cancel_left]

/-! ### Figure 2 witness and `(0, 0)` boundary discrepancy check on `figOneRates` -/

section Witness

/-- Concrete `(0, 0)` boundary discrepancy witness on Figure 1/2 parameters (`figOneRates`):
`bmHierarchyEquation figOneRates (hierarchicalSolver figOneRates) 0 0 ≠ 0`. -/
theorem figOneRates_bmHierarchyEquation_zero_zero_ne_zero :
    bmHierarchyEquation figOneRates (hierarchicalSolver figOneRates) 0 0 ≠ 0 := by
  refine bmHierarchyEquation_zero_zero_ne_zero_of_B00_eq_one figOneRates
    (hierarchicalSolver_zero_zero figOneRates) ?_
  intro hD
  have h01 : figOneRates.D 0 1 = 0 := by rw [hD]; rfl
  rw [figOneRates.D_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h01
  have ha01 : figOneRates.a 0 1 = 0.01 := rfl
  have hb01 : figOneRates.b 0 1 = 0 := rfl
  rw [ha01, hb01] at h01
  norm_num at h01

/-- Non-vacuity and explicit low-order verification of Algorithm S.1 and `hierarchicalSolver` on the
3-state Figure 1/2 model `figOneRates` (`L = 0` and `L = 1` layers, plus nontriviality). -/
theorem hierarchicalSolver_figOneRates_witness :
    SatisfiesSteadyStateHierarchy figOneRates (hierarchicalSolver figOneRates) ∧
      algorithmS1 figOneRates 2 0 0 = 1 ∧
      algorithmS1 figOneRates 2 1 0 =
        figOneRates.D₁ * ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - figOneRates.D)⁻¹ ∧
      algorithmS1 figOneRates 2 0 1 =
        (2 : ℝ) • (figOneRates.D₁ *
          ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - figOneRates.D)⁻¹ *
          ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - figOneRates.D)⁻¹) ∧
      hierarchicalSolver figOneRates 1 0 ≠ 0 ∧
      hierarchicalSolver figOneRates 0 1 ≠ 0 := by
  have h10 : hierarchicalSolver figOneRates 1 0 =
      figOneRates.D₁ * ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - figOneRates.D)⁻¹ := by
    rw [hierarchicalSolver_eq figOneRates (by omega)]
    simp [hierarchicalSolver_zero_zero]
  have h01 : hierarchicalSolver figOneRates 0 1 =
      (2 : ℝ) • (figOneRates.D₁ *
        ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - figOneRates.D)⁻¹ *
        ((1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - figOneRates.D)⁻¹) := by
    rw [hierarchicalSolver_eq figOneRates (by omega), h10]
    simp
  have h10_ne : hierarchicalSolver figOneRates 1 0 ≠ 0 := by
    intro hzero
    set M₃ : Matrix (Fin 3) (Fin 3) ℝ :=
      (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - figOneRates.D
    have hdet : IsUnit M₃.det :=
      (Matrix.isUnit_iff_isUnit_det M₃).mp (isUnit_smul_one_sub_generator figOneRates (by norm_num))
    have hD1 : figOneRates.D₁ = 0 := by
      calc figOneRates.D₁ = figOneRates.D₁ * (M₃⁻¹ * M₃) := by
            rw [Matrix.nonsing_inv_mul M₃ hdet, Matrix.mul_one]
        _ = hierarchicalSolver figOneRates 1 0 * M₃ := by rw [← Matrix.mul_assoc, h10]
        _ = 0 := by rw [hzero, Matrix.zero_mul]
    have h00 : figOneRates.D₁ 0 0 = 0 := by rw [hD1]; rfl
    have hb00 : figOneRates.D₁ 0 0 = 1 := rfl
    rw [hb00] at h00; norm_num at h00
  have h01_ne : hierarchicalSolver figOneRates 0 1 ≠ 0 := by
    intro hzero
    set M₁ : Matrix (Fin 3) (Fin 3) ℝ :=
      (1 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - figOneRates.D
    have hdet : IsUnit M₁.det :=
      (Matrix.isUnit_iff_isUnit_det M₁).mp (isUnit_smul_one_sub_generator figOneRates (by norm_num))
    have h2_10 : (2 : ℝ) • hierarchicalSolver figOneRates 1 0 = 0 := by
      calc (2 : ℝ) • hierarchicalSolver figOneRates 1 0
          = ((2 : ℝ) • hierarchicalSolver figOneRates 1 0) * (M₁⁻¹ * M₁) := by
            rw [Matrix.nonsing_inv_mul M₁ hdet, Matrix.mul_one]
        _ = hierarchicalSolver figOneRates 0 1 * M₁ := by
            rw [h01, h10, smul_mul_assoc, smul_mul_assoc, ← Matrix.mul_assoc]
        _ = 0 := by rw [hzero, Matrix.zero_mul]
    exact h10_ne ((smul_eq_zero.mp h2_10).resolve_left (by norm_num))
  refine ⟨hierarchicalSolver_solves figOneRates, ?_, ?_, ?_, h10_ne, h01_ne⟩
  · rw [algorithmS1_eq_hierarchicalSolver figOneRates (by omega), hierarchicalSolver_zero_zero]
  · rw [algorithmS1_eq_hierarchicalSolver figOneRates (by omega), h10]
  · rw [algorithmS1_eq_hierarchicalSolver figOneRates (by omega), h01]

end Witness

end Papers.arxiv_2509_09122
