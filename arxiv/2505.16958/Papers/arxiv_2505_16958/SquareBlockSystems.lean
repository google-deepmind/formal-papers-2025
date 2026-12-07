module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Pedroso Kowacs, "Global
   hypoellipticity of systems of Fourier multipliers on compact Lie groups", arXiv:2505.16958,
   https://arxiv.org/abs/2505.16958. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16958.GlobalHypoellipticity

import Papers.arxiv_2505_16958.WeylCounting

/-!
# Square Block Systems, Block Diagonal Dominance, and Overdetermined Systems (Section 3)

This module formalizes the remaining general compact-Lie-group results in Section 3 of
`main.tex`:

1. **Symbol class order and ellipticity** (`main.tex:645–649, 907–910`):
   `HasScalarSymbolOrder` ($\mathscr{S}^{\tau}_{0,0}(G \times \widehat{G})$),
   `exists_hasScalarSymbolOrder`, `IsScalarEllipticOfOrder`, and
   `IsScalarEllipticOfOrder.minSingularValue_ge`.
2. **Determinant / Hilbert–Schmidt bound, Theorem 3.5, and Corollary 3.6**
   (`main.tex:632–715`): `det_hs_le_minSingularValue_opBlockSymbol`,
   `theo_square_det_sufficient`, `theo_square_det_sufficient_zero`, and
   `coro_scalar_det_sufficient`.
3. **Diagonal systems and Remark 1** (`main.tex:757, 894–900`):
   `isSystemGloballyHypoelliptic_diag_iff` and `remark_diag_symbol_bound`.
4. **Block diagonal dominance, Theorem 3.8, and Example 3.1** (`main.tex:856–863, 905–920`):
   `theo_diagonal_op`, `theo_diagonal_of_order_gap`,
   `example_elliptic_diagonal_dominant_system`, and a concrete $2 \times 2$ instantiation
   built from $I + \Delta_G$ and $I$ on $C^\infty(G)$.
5. **Overdetermined ($n = 1$) systems on $G$** (`main.tex:948–998`):
   `overdetSystem`, `isOverdetSystemGloballyHypoelliptic_iff` (`\label{system2}`),
   `minSingularValue_overdetSystem_eq_sInf`, `sup_minSingularValue_le_overdetSystem`, and
   `overdetSystem_globallyHypoelliptic_of_sup_bound`.

## Main declarations

* `Papers.«arxiv-2505.16958».HasScalarSymbolOrder`,
  `Papers.«arxiv-2505.16958».exists_hasScalarSymbolOrder`,
  `Papers.«arxiv-2505.16958».IsScalarEllipticOfOrder`,
  `Papers.«arxiv-2505.16958».IsScalarEllipticOfOrder.minSingularValue_ge`.
* `Papers.«arxiv-2505.16958».det_hs_le_minSingularValue_opBlockSymbol`,
  `Papers.«arxiv-2505.16958».theo_square_det_sufficient`,
  `Papers.«arxiv-2505.16958».coro_scalar_det_sufficient`.
* `Papers.«arxiv-2505.16958».isSystemGloballyHypoelliptic_diag_iff`,
  `Papers.«arxiv-2505.16958».remark_diag_symbol_bound`.
* `Papers.«arxiv-2505.16958».theo_diagonal_op`,
  `Papers.«arxiv-2505.16958».theo_diagonal_of_order_gap`,
  `Papers.«arxiv-2505.16958».example_elliptic_diagonal_dominant_system`,
  `Papers.«arxiv-2505.16958».isOpBlockDiagDominant_twoByTwo_id_add_laplace`,
  `Papers.«arxiv-2505.16958».isSystemGloballyHypoelliptic_twoByTwo_id_add_laplace`.
* `Papers.«arxiv-2505.16958».overdetSystem`,
  `Papers.«arxiv-2505.16958».isOverdetSystemGloballyHypoelliptic_iff`,
  `Papers.«arxiv-2505.16958».minSingularValue_overdetSystem_eq_sInf`,
  `Papers.«arxiv-2505.16958».sup_minSingularValue_le_overdetSystem`,
  `Papers.«arxiv-2505.16958».overdetSystem_globallyHypoelliptic_of_sup_bound`.

## Source correspondence

* `main.tex`, Section 3 (lines 630–715, 757–863, 894–920,
  948–998): `\label{ineq-symbol-class}`, Theorem 3.5, Corollary 3.6, Theorem 3.8
  (`\label{thoerem_diagonal}`), Remark 1, Example 3.1, and `\label{system2}`.

## Formalization notes

* In `main.tex` (arXiv:2505.16958v3, lines 760–774 and 856–863),
  Theorem 3.8 states block diagonal dominance `\label{block_dominant}` in the entrywise maximum
  norm `‖·‖_{\max}`, which fails to control the smallest singular value (see
  `hadamardBlockCounterexample_minSingularValue_lt_sqrt_margins` in `MatrixSingularBounds.lean`).
  Moreover, the off-diagonal symbol order bounds with $k_\ell > \tau_\ell$ already force
  cofinal block diagonal dominance in the Euclidean operator norm `IsOpBlockDiagDominant`, as
  proved in `theo_diagonal_of_order_gap`, so `theo_diagonal_op` omits the redundant block
  diagonal dominance assumption and concludes global hypoellipticity directly.
-/

public section

namespace Papers.arxiv_2505_16958

open Filter Finset Function Manifold MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Matrix.Norms.Frobenius
  TauCeti.ManifoldWeakWhitney

section SquareBlockSystems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-! ### 1. Symbol Class Order and Ellipticity Definitions -/

/-- Membership of a scalar operator $D_0 : C^\infty(G) \to C^\infty(G)$ in the global symbol
class $\mathscr{S}^\tau_{0,0}(G \times \widehat{G})$ (`\label{ineq-symbol-class}`,
`main.tex:645–649`): $\|\sigma_{D_0}(1, \xi)\|_{\mathrm{op}} \le C \langle\xi\rangle^\tau$ for all
$[\xi] \in \widehat{G}$. -/
def HasScalarSymbolOrder (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (τ : ℝ) : Prop :=
  ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
    ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ) (scalarOpMatrixSymbol D₀ 1 ξ)‖ ≤
      C * japaneseBracket (E := E) ξ ^ τ

omit [MeasurableSpace G] [BorelSpace G] in
theorem hasScalarSymbolOrder_def (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (τ : ℝ) :
    HasScalarSymbolOrder D₀ τ ↔
      ∃ C > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
        ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ) (scalarOpMatrixSymbol D₀ 1 ξ)‖ ≤
          C * japaneseBracket (E := E) ξ ^ τ := by
  exact Iff.rfl

omit [MeasurableSpace G] [BorelSpace G] in
theorem HasScalarSymbolOrder.mono {D₀ : SmoothFun E G →L[ℂ] SmoothFun E G} {τ τ' : ℝ}
    (h : HasScalarSymbolOrder D₀ τ) (hτ : τ ≤ τ') : HasScalarSymbolOrder D₀ τ' := by
  obtain ⟨C, hC, hbound⟩ := h
  refine ⟨C, hC, fun ξ ↦ (hbound ξ).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) hτ) hC.le

/-- Every continuous linear scalar operator $D_0 : C^\infty(G) \to C^\infty(G)$ belongs to
$\mathscr{S}^\tau_{0,0}(G \times \widehat{G})$ for some $\tau \in \mathbb{R}$
(`main.tex:645–648`). -/
theorem exists_hasScalarSymbolOrder (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) :
    ∃ τ : ℝ, HasScalarSymbolOrder D₀ τ := by
  obtain ⟨C, hC, τ, hbound⟩ := exists_opMatrixSymbol_poly_growth (scalarToVecOne D₀) 0 0
  exact ⟨τ, C, hC, hbound⟩

/-- Global ellipticity of order $k \in \mathbb{R}$ for a scalar operator $D_0 : C^\infty(G) \to
C^\infty(G)$ (`main.tex:907–910`): $\sigma_{D_0}(1, \xi)$ is invertible and
$\|\sigma_{D_0}(1, \xi)^{-1}\|_{\mathrm{op}} \le C \langle\xi\rangle^{-k}$ for all but finitely
many $[\xi] \in \widehat{G}$. -/
def IsScalarEllipticOfOrder (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (k : ℝ) : Prop :=
  ∃ (C : ℝ) (V : Finset (TauCeti.IrrepClass ℂ G)),
    0 < C ∧ ∀ ξ ∉ V,
      IsUnit (scalarOpMatrixSymbol D₀ 1 ξ) ∧
        ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
          (scalarOpMatrixSymbol D₀ 1 ξ)⁻¹‖ ≤ C * japaneseBracket (E := E) ξ ^ (-k)

omit [MeasurableSpace G] [BorelSpace G] in
theorem isScalarEllipticOfOrder_def (D₀ : SmoothFun E G →L[ℂ] SmoothFun E G) (k : ℝ) :
    IsScalarEllipticOfOrder D₀ k ↔
      ∃ (C : ℝ) (V : Finset (TauCeti.IrrepClass ℂ G)),
        0 < C ∧ ∀ ξ ∉ V,
          IsUnit (scalarOpMatrixSymbol D₀ 1 ξ) ∧
            ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
              (scalarOpMatrixSymbol D₀ 1 ξ)⁻¹‖ ≤ C * japaneseBracket (E := E) ξ ^ (-k) := by
  exact Iff.rfl

omit [MeasurableSpace G] [BorelSpace G] in
/-- An elliptic scalar operator of order $k$ satisfies
$\lambda_{\min}[\sigma_{D_0}(1, \xi)] \ge C^{-1} \langle\xi\rangle^k$ cofinally
(`main.tex:911–918`). -/
theorem IsScalarEllipticOfOrder.minSingularValue_ge
    {D₀ : SmoothFun E G →L[ℂ] SmoothFun E G} {k : ℝ} (h : IsScalarEllipticOfOrder D₀ k) :
    ∃ (C : ℝ) (V : Finset (TauCeti.IrrepClass ℂ G)),
      0 < C ∧ ∀ ξ ∉ V,
        C⁻¹ * japaneseBracket (E := E) ξ ^ k ≤
          Matrix.minSingularValue (scalarOpMatrixSymbol D₀ 1 ξ) := by
  obtain ⟨C, V, hC, hbound⟩ := h
  refine ⟨C, V, hC, fun ξ hξ ↦ ?_⟩
  obtain ⟨hunit, hinv_le⟩ := hbound ξ hξ
  let _ : Nonempty (Fin ξ.model.dim) := ⟨⟨0, ξ.model.dim_pos⟩⟩
  set A := scalarOpMatrixSymbol D₀ 1 ξ
  have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
  have hTinv_pos : 0 < ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ) A⁻¹‖ := by
    by_contra hle; push Not at hle
    have hzero : ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ) A⁻¹‖ = 0 :=
      le_antisymm hle (norm_nonneg _)
    have hmin0 : Matrix.minSingularValue A = 0 := by
      rw [← inv_l2OpNorm_inv_eq_minSingularValue A hunit, hzero, inv_zero]
    have hnot : ¬ IsUnit A := fun hu ↦ by
      have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hu
      have hmul := Matrix.mul_nonsing_inv A hdet
      have hT0 : Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ) A⁻¹ = 0 :=
        norm_eq_zero.mp hzero
      have h1 : Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ) (1 : Matrix _ _ ℂ) = 0 := by
        rw [← hmul, map_mul, hT0, mul_zero]
      have he0 : (PiLp.single 2 (⟨0, ξ.model.dim_pos⟩ : Fin ξ.model.dim) (1 : ℂ) :
          EuclideanSpace ℂ (Fin ξ.model.dim)) ≠ 0 := by
        intro h0
        exact one_ne_zero (α := ℂ) (by
          simpa using congrArg
            (fun v : EuclideanSpace ℂ (Fin ξ.model.dim) ↦ v.ofLp ⟨0, ξ.model.dim_pos⟩) h0)
      exact he0 (by
        simpa using congrArg
          (fun T : EuclideanSpace ℂ (Fin ξ.model.dim) →L[ℂ]
              EuclideanSpace ℂ (Fin ξ.model.dim) ↦
            T (PiLp.single 2 ⟨0, ξ.model.dim_pos⟩ 1))
          h1)
    exact hnot hunit
  have hinv_ge : (C * japaneseBracket (E := E) ξ ^ (-k))⁻¹ ≤ Matrix.minSingularValue A := by
    rw [← inv_l2OpNorm_inv_eq_minSingularValue A hunit]
    exact inv_anti₀ hTinv_pos hinv_le
  have hrhs_eq : (C * japaneseBracket (E := E) ξ ^ (-k))⁻¹ =
      C⁻¹ * japaneseBracket (E := E) ξ ^ k := by
    rw [mul_inv, Real.rpow_neg hj_pos.le, inv_inv]
  rwa [hrhs_eq] at hinv_ge

/-! ### 2. Determinant / Hilbert–Schmidt Bound, Theorem 3.5, and Corollary 3.6 -/

omit [MeasurableSpace G] [BorelSpace G] in
/-- Determinant / Hilbert–Schmidt lower bound on the smallest singular value of the block symbol
of an $m \times m$ system (`main.tex:637–640`). -/
theorem det_hs_le_minSingularValue_opBlockSymbol {m : ℕ} (hm : 1 ≤ m)
    (P : Fin m → Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G))
    (ξ : TauCeti.IrrepClass ℂ G) :
    Real.exp (-1 / (2 * Real.exp 1)) *
        ‖(blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ).det‖ *
        (∑ j : Fin m, ∑ i : Fin m,
          ‖scalarOpMatrixSymbol (P j i) 1 ξ‖ ^ 2) ^
          (-((((m : ℝ) * (ξ.model.dim : ℝ)) - 1) / 2)) ≤
      Matrix.minSingularValue (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) := by
  let _ : Nonempty (Fin m × Fin ξ.model.dim) := ⟨⟨⟨0, hm⟩, ⟨0, ξ.model.dim_pos⟩⟩⟩
  have hcard : (Fintype.card (Fin m × Fin ξ.model.dim) : ℝ) = (m : ℝ) * (ξ.model.dim : ℝ) := by
    simp
  have hbound := exp_mul_norm_det_mul_rpow_le_minSingularValue
    (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ)
  rwa [hcard, frobenius_norm_sq_blockMatrix] at hbound

/-- Vacuous $m = 0$ case of Theorem 3.5 (`main.tex:699`). -/
theorem theo_square_det_sufficient_zero
    (P : Fin 0 → Fin 0 → (SmoothFun E G →L[ℂ] SmoothFun E G)) :
    IsSystemGloballyHypoelliptic P := by
  rw [isSystemGloballyHypoelliptic_def]
  exact ⟨fun j ↦ Fin.elim0 j, fun _ _ _ i ↦ Fin.elim0 i⟩

omit [MeasurableSpace G] [BorelSpace G] in
private lemma exists_uniform_block_order {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (τ : Fin m → Fin m → ℝ)
    (hord : ∀ j i : Fin m, HasScalarSymbolOrder (P j i) (τ j i)) :
    ∃ C_P : ℝ, 0 < C_P ∧
      ∀ (j i : Fin m) (ξ : TauCeti.IrrepClass ℂ G),
        ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
          (scalarOpMatrixSymbol (P j i) 1 ξ)‖ ≤
          C_P * japaneseBracket (E := E) ξ ^
            (Finset.univ.sup' ⟨(⟨0, hm⟩, ⟨0, hm⟩), Finset.mem_univ _⟩
              (fun p : Fin m × Fin m ↦ τ p.1 p.2)) := by
  let p₀ : Fin m × Fin m := (⟨0, hm⟩, ⟨0, hm⟩)
  have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
  let C_fn : Fin m × Fin m → ℝ := fun p ↦ Classical.choose (hord p.1 p.2)
  let τ_P : ℝ := Finset.univ.sup' hne (fun p : Fin m × Fin m ↦ τ p.1 p.2)
  let C_P : ℝ := Finset.univ.sup' hne C_fn
  have hC_pos : 0 < C_P := lt_of_lt_of_le
    (Classical.choose_spec (hord p₀.1 p₀.2)).1
    (Finset.le_sup' C_fn (Finset.mem_univ p₀))
  refine ⟨C_P, hC_pos, fun j i ξ ↦ ?_⟩
  have hspec := Classical.choose_spec (hord j i)
  have hj1 : 1 ≤ japaneseBracket (E := E) ξ := one_le_japaneseBracket ξ
  have hτ_le : τ j i ≤ τ_P :=
    Finset.le_sup' (fun p : Fin m × Fin m ↦ τ p.1 p.2) (Finset.mem_univ (j, i))
  have hC_le : C_fn (j, i) ≤ C_P := Finset.le_sup' C_fn (Finset.mem_univ (j, i))
  calc ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
          (scalarOpMatrixSymbol (P j i) 1 ξ)‖
      ≤ C_fn (j, i) * japaneseBracket (E := E) ξ ^ τ j i := hspec.2 ξ
    _ ≤ C_P * japaneseBracket (E := E) ξ ^ τ_P := mul_le_mul hC_le
        (Real.rpow_le_rpow_of_exponent_le hj1 hτ_le)
        (Real.rpow_nonneg (japaneseBracket_pos ξ).le _) hC_pos.le

/-- **Theorem 3.5** (`main.tex:699–707`): an $m \times m$ ($m \ge 1$) square system $(P_{ji})$ of
left-invariant continuous linear operators is globally hypoelliptic if
$|\det \sigma_P(\xi)| \ge C \langle\xi\rangle^k$ cofinally and either every $P_{ji}$ has symbol
order $< -\dim(G)/4$ or $\sup_{[\xi] \in \widehat{G}} d_\xi < \infty$. -/
theorem theo_square_det_sufficient {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (hP : ∀ j i : Fin m, IsScalarLeftInvariant (P j i))
    (hdet : ∃ (C : ℝ) (k : ℝ) (V : Finset (TauCeti.IrrepClass ℂ G)),
      0 < C ∧ ∀ ξ ∉ V,
        C * japaneseBracket (E := E) ξ ^ k ≤
          ‖(blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ).det‖)
    (hord_or_dim :
      (∀ j i : Fin m, ∃ τ < -(Module.finrank ℝ E : ℝ) / 4, HasScalarSymbolOrder (P j i) τ) ∨
        (∃ K : ℕ, ∀ ξ : TauCeti.IrrepClass ℂ G, ξ.model.dim ≤ K)) :
    IsSystemGloballyHypoelliptic P := by
  classical
  rw [theo_systems (Nat.pos_of_ne_zero (by omega)) hP]
  obtain ⟨C, k, V, hC, hdet_bound⟩ := hdet
  have hexp_pos : 0 < Real.exp (-1 / (2 * Real.exp 1)) := Real.exp_pos _
  have hS_pos_of_not_mem : ∀ ξ ∉ V,
      0 < ∑ j : Fin m, ∑ i : Fin m, ‖scalarOpMatrixSymbol (P j i) 1 ξ‖ ^ 2 := by
    intro ξ hξ
    let _ : Nonempty (Fin m × Fin ξ.model.dim) := ⟨⟨⟨0, hm⟩, ⟨0, ξ.model.dim_pos⟩⟩⟩
    set Bξ := blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ
    have hdet_pos : 0 < ‖Bξ.det‖ :=
      lt_of_lt_of_le (mul_pos hC (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) k)) (hdet_bound ξ hξ)
    have hB_ne : Bξ ≠ 0 := fun h0 ↦ by
      have : Bξ.det = 0 := by rw [h0, Matrix.det_zero]
      simp [this] at hdet_pos
    rw [← frobenius_norm_sq_blockMatrix]
    exact sq_pos_of_pos (norm_pos_iff.mpr hB_ne)
  rcases hord_or_dim with hord_lt | ⟨K, hdim_le⟩
  · -- Case 1: every $P_{ji}$ has order $< -\dim(G)/4$ (`main.tex:659–664`)
    choose τ hτ_lt_each hτ_ord using hord_lt
    obtain ⟨C_P, hCP_pos, hsym_ub⟩ := exists_uniform_block_order hm τ hτ_ord
    let p₀ : Fin m × Fin m := (⟨0, hm⟩, ⟨0, hm⟩)
    have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
    let τ_P : ℝ := Finset.univ.sup' hne (fun p : Fin m × Fin m ↦ τ p.1 p.2)
    have hτ_lt : τ_P < -(Module.finrank ℝ E : ℝ) / 4 := by
      rw [Finset.sup'_lt_iff]; intro p _; exact hτ_lt_each p.1 p.2
    obtain ⟨C_G, hCG_pos, hCG⟩ := exists_dim_le_japaneseBracket_rpow (E := E) (G := G)
    let δ : ℝ := -((Module.finrank ℝ E : ℝ) / 2 + 2 * τ_P)
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let M : ℝ := (m : ℝ) ^ 2 * C_G * C_P ^ 2
    have hM_pos : 0 < M := by positivity
    let R₀ : ℝ := M ^ (1 / δ)
    have hW_fin : {ξ : TauCeti.IrrepClass ℂ G | japaneseBracket (E := E) ξ ≤ R₀}.Finite :=
      finite_japaneseBracket_le R₀
    refine ⟨k, Real.exp (-1 / (2 * Real.exp 1)) * C, V ∪ hW_fin.toFinset, mul_pos hexp_pos hC, ?_⟩
    intro ξ hξ
    rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hξ
    rcases hξ with ⟨hξV, hR₀_lt⟩
    have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
    set S_HS := ∑ j : Fin m, ∑ i : Fin m, ‖scalarOpMatrixSymbol (P j i) 1 ξ‖ ^ 2
    have hS_pos : 0 < S_HS := hS_pos_of_not_mem ξ hξV
    have hS_ub : S_HS ≤ M * japaneseBracket (E := E) ξ ^ (-δ) := by
      have hentry : ∀ j i : Fin m, ‖scalarOpMatrixSymbol (P j i) 1 ξ‖ ^ 2 ≤
          (ξ.model.dim : ℝ) * (C_P * japaneseBracket (E := E) ξ ^ τ_P) ^ 2 := fun j i ↦ by
        have h1 := frobenius_norm_sq_le_card_mul_l2OpNorm_sq (scalarOpMatrixSymbol (P j i) 1 ξ)
        rw [Fintype.card_fin] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hsym_ub j i ξ) 2) (Nat.cast_nonneg _))
      calc S_HS ≤ ∑ _j : Fin m, ∑ _i : Fin m,
              (ξ.model.dim : ℝ) * (C_P * japaneseBracket (E := E) ξ ^ τ_P) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hentry j i
        _ = (m : ℝ) ^ 2 * (ξ.model.dim : ℝ) * (C_P * japaneseBracket (E := E) ξ ^ τ_P) ^ 2 := by
            simp; ring
        _ ≤ (m : ℝ) ^ 2 * (C_G * japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2)) *
              (C_P * japaneseBracket (E := E) ξ ^ τ_P) ^ 2 := by gcongr; exact hCG ξ
        _ = M * (japaneseBracket (E := E) ξ ^ ((Module.finrank ℝ E : ℝ) / 2) *
              (japaneseBracket (E := E) ξ ^ τ_P) ^ 2) := by dsimp [M]; ring
        _ = M * japaneseBracket (E := E) ξ ^ (-δ) := by
            congr 1
            rw [← Real.rpow_natCast (japaneseBracket (E := E) ξ ^ τ_P) 2,
              ← Real.rpow_mul hj_pos.le, ← Real.rpow_add hj_pos]
            congr 1; dsimp [δ]; ring
    have hS_le_one : S_HS ≤ 1 := by
      have hM_le : M ≤ japaneseBracket (E := E) ξ ^ δ := by
        have hpow := Real.rpow_le_rpow (by positivity) hR₀_lt.le hδ_pos.le
        have hR₀_pow : R₀ ^ δ = M := by
          dsimp [R₀]; rw [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one]
        rwa [hR₀_pow] at hpow
      calc S_HS ≤ M * japaneseBracket (E := E) ξ ^ (-δ) := hS_ub
        _ ≤ japaneseBracket (E := E) ξ ^ δ * japaneseBracket (E := E) ξ ^ (-δ) :=
            mul_le_mul_of_nonneg_right hM_le (Real.rpow_nonneg hj_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hj_pos, add_neg_cancel, Real.rpow_zero]
    have hα_nonneg : 0 ≤ (((m : ℝ) * (ξ.model.dim : ℝ)) - 1) / 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hd1 : (1 : ℝ) ≤ (ξ.model.dim : ℝ) := by exact_mod_cast ξ.model.dim_pos
      nlinarith
    have hrpow_ge_one : (1 : ℝ) ≤ S_HS ^ (-((((m : ℝ) * (ξ.model.dim : ℝ)) - 1) / 2)) := by
      simpa using Real.rpow_le_rpow_of_nonpos hS_pos hS_le_one (neg_nonpos.mpr hα_nonneg)
    calc Real.exp (-1 / (2 * Real.exp 1)) * C * japaneseBracket (E := E) ξ ^ k
        = Real.exp (-1 / (2 * Real.exp 1)) * (C * japaneseBracket (E := E) ξ ^ k) * 1 := by ring
      _ ≤ Real.exp (-1 / (2 * Real.exp 1)) *
            ‖(blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ).det‖ *
            S_HS ^ (-((((m : ℝ) * (ξ.model.dim : ℝ)) - 1) / 2)) := by
          gcongr; exact hdet_bound ξ hξV
      _ ≤ Matrix.minSingularValue (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) :=
          det_hs_le_minSingularValue_opBlockSymbol hm P ξ
  · -- Case 2: $d_\xi \le K$ uniformly (`main.tex:666–689`)
    choose τ hτ_ord using fun j i ↦ exists_hasScalarSymbolOrder (P j i)
    obtain ⟨C_P, hCP_pos, hsym_ub⟩ := exists_uniform_block_order hm τ hτ_ord
    let p₀ : Fin m × Fin m := (⟨0, hm⟩, ⟨0, hm⟩)
    have hne : (Finset.univ : Finset (Fin m × Fin m)).Nonempty := ⟨p₀, Finset.mem_univ p₀⟩
    let τ_P : ℝ := Finset.univ.sup' hne (fun p : Fin m × Fin m ↦ τ p.1 p.2)
    let K₁ : ℕ := max K 1
    have hK₁_ge : 1 ≤ K₁ := le_max_right K 1
    let M₁ : ℝ := (m : ℝ) ^ 2 * (K₁ : ℝ) * C_P ^ 2
    have hM₁_pos : 0 < M₁ := by positivity
    let β : ℝ := (((m : ℝ) * (K₁ : ℝ)) - 1) / 2
    have hβ_nonneg : 0 ≤ β := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hK1 : (1 : ℝ) ≤ (K₁ : ℝ) := by exact_mod_cast hK₁_ge
      dsimp [β]; nlinarith
    let c₂ : ℝ := min 1 (M₁ ^ (-β))
    have hc₂_pos : 0 < c₂ := lt_min zero_lt_one (Real.rpow_pos_of_pos hM₁_pos _)
    let γ : ℝ := min 0 (-2 * τ_P * β)
    refine ⟨k + γ, Real.exp (-1 / (2 * Real.exp 1)) * C * c₂, V,
      mul_pos (mul_pos hexp_pos hC) hc₂_pos, ?_⟩
    intro ξ hξV
    have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
    have hj1 : 1 ≤ japaneseBracket (E := E) ξ := one_le_japaneseBracket ξ
    set S_HS := ∑ j : Fin m, ∑ i : Fin m, ‖scalarOpMatrixSymbol (P j i) 1 ξ‖ ^ 2
    have hS_pos : 0 < S_HS := hS_pos_of_not_mem ξ hξV
    set U_ξ : ℝ := M₁ * japaneseBracket (E := E) ξ ^ (2 * τ_P)
    have hU_pos : 0 < U_ξ := mul_pos hM₁_pos (Real.rpow_pos_of_pos hj_pos _)
    have hS_le_U : S_HS ≤ U_ξ := by
      have hentry : ∀ j i : Fin m, ‖scalarOpMatrixSymbol (P j i) 1 ξ‖ ^ 2 ≤
          (K₁ : ℝ) * (C_P * japaneseBracket (E := E) ξ ^ τ_P) ^ 2 := fun j i ↦ by
        have h1 := frobenius_norm_sq_le_card_mul_l2OpNorm_sq (scalarOpMatrixSymbol (P j i) 1 ξ)
        rw [Fintype.card_fin] at h1
        have hdK : (ξ.model.dim : ℝ) ≤ (K₁ : ℝ) := by
          exact_mod_cast (hdim_le ξ).trans (le_max_left K 1)
        exact h1.trans (mul_le_mul hdK
          (pow_le_pow_left₀ (norm_nonneg _) (hsym_ub j i ξ) 2)
          (sq_nonneg _) (Nat.cast_nonneg _))
      calc S_HS ≤ ∑ _j : Fin m, ∑ _i : Fin m,
              (K₁ : ℝ) * (C_P * japaneseBracket (E := E) ξ ^ τ_P) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hentry j i
        _ = M₁ * (japaneseBracket (E := E) ξ ^ τ_P) ^ 2 := by dsimp [M₁]; simp; ring
        _ = U_ξ := by
            dsimp [U_ξ]; congr 1
            rw [← Real.rpow_natCast (japaneseBracket (E := E) ξ ^ τ_P) 2,
              ← Real.rpow_mul hj_pos.le]; congr 1; ring
    set αξ : ℝ := (((m : ℝ) * (ξ.model.dim : ℝ)) - 1) / 2
    have hα_nonneg : 0 ≤ αξ := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hd1 : (1 : ℝ) ≤ (ξ.model.dim : ℝ) := by exact_mod_cast ξ.model.dim_pos
      dsimp [αξ]; nlinarith
    have hα_le_β : αξ ≤ β := by
      have hdK : (ξ.model.dim : ℝ) ≤ (K₁ : ℝ) := by
        exact_mod_cast (hdim_le ξ).trans (le_max_left K 1)
      dsimp [αξ, β]; gcongr
    have hS_rpow_ge : min 1 (U_ξ ^ (-β)) ≤ S_HS ^ (-αξ) := by
      have hSU : U_ξ ^ (-αξ) ≤ S_HS ^ (-αξ) :=
        Real.rpow_le_rpow_of_nonpos hS_pos hS_le_U (neg_nonpos.mpr hα_nonneg)
      rcases le_or_gt U_ξ 1 with hU1 | hU1
      · have h1 : (1 : ℝ) ≤ U_ξ ^ (-αξ) := by
          simpa using Real.rpow_le_rpow_of_nonpos hU_pos hU1 (neg_nonpos.mpr hα_nonneg)
        exact (min_le_left _ _).trans (h1.trans hSU)
      · have h2 : U_ξ ^ (-β) ≤ U_ξ ^ (-αξ) :=
          Real.rpow_le_rpow_of_exponent_le hU1.le (neg_le_neg hα_le_β)
        exact (min_le_right _ _).trans (h2.trans hSU)
    have hc₂_le_min : c₂ * japaneseBracket (E := E) ξ ^ γ ≤ min 1 (U_ξ ^ (-β)) := by
      refine le_min ?_ ?_
      · calc c₂ * japaneseBracket (E := E) ξ ^ γ
            ≤ 1 * japaneseBracket (E := E) ξ ^ (0 : ℝ) := mul_le_mul (min_le_left _ _)
              (Real.rpow_le_rpow_of_exponent_le hj1 (min_le_left _ _))
              (Real.rpow_nonneg hj_pos.le _) zero_le_one
          _ = 1 := by simp
      · have hU_pow : U_ξ ^ (-β) = M₁ ^ (-β) * japaneseBracket (E := E) ξ ^ (-2 * τ_P * β) := by
          dsimp [U_ξ]
          rw [Real.mul_rpow hM₁_pos.le (Real.rpow_nonneg hj_pos.le _),
            ← Real.rpow_mul hj_pos.le]
          congr 2; ring
        rw [hU_pow]
        exact mul_le_mul (min_le_right _ _)
          (Real.rpow_le_rpow_of_exponent_le hj1 (min_le_right _ _))
          (Real.rpow_nonneg hj_pos.le _) (Real.rpow_nonneg hM₁_pos.le _)
    calc Real.exp (-1 / (2 * Real.exp 1)) * C * c₂ * japaneseBracket (E := E) ξ ^ (k + γ)
        = Real.exp (-1 / (2 * Real.exp 1)) * (C * japaneseBracket (E := E) ξ ^ k) *
            (c₂ * japaneseBracket (E := E) ξ ^ γ) := by
          rw [Real.rpow_add hj_pos]; ring
      _ ≤ Real.exp (-1 / (2 * Real.exp 1)) *
            ‖(blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ).det‖ * S_HS ^ (-αξ) := by
          gcongr
          · exact hdet_bound ξ hξV
          · exact hc₂_le_min.trans hS_rpow_ge
      _ ≤ Matrix.minSingularValue (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) :=
          det_hs_le_minSingularValue_opBlockSymbol hm P ξ

private def finOneProdEquiv (d : ℕ) : Fin 1 × Fin d ≃ Fin d where
  toFun p := p.2
  invFun α := (0, α)
  left_inv p := by rcases p with ⟨i, α⟩; fin_cases i; rfl
  right_inv _ := rfl

private lemma blockMatrix_fin_one_submatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    (blockMatrix fun _ _ : Fin 1 ↦ A).submatrix (finOneProdEquiv d).symm (finOneProdEquiv d).symm =
      A := by
  ext α β; simp [finOneProdEquiv]

/-- Global hypoellipticity of a scalar operator $P$ is equivalent to global hypoellipticity of the
$1 \times 1$ system $(P)$. -/
theorem isScalarGloballyHypoelliptic_iff_isSystemGloballyHypoelliptic_one
    (P : SmoothFun E G →L[ℂ] SmoothFun E G) :
    IsScalarGloballyHypoelliptic P ↔ IsSystemGloballyHypoelliptic (fun _ _ : Fin 1 ↦ P) := by
  rw [isScalarGloballyHypoelliptic_def, isSystemGloballyHypoelliptic_def]
  refine ⟨fun ⟨hPt, h⟩ ↦ ⟨fun _ _ ↦ hPt, fun u f hsys i ↦ ?_⟩,
    fun ⟨hPt, h⟩ ↦ ⟨hPt 0 0, fun u f hu ↦ ?_⟩⟩
  · fin_cases i
    have h0 : scalarDistribExtension P hPt (u 0) = smoothToDistrib (f 0) := by
      simpa [Fin.sum_univ_one] using hsys 0
    exact h (u 0) (f 0) h0
  · exact h (fun _ : Fin 1 ↦ u) (fun _ : Fin 1 ↦ f)
      (fun j ↦ by fin_cases j; simpa [Fin.sum_univ_one] using hu) 0

/-- **Corollary 3.6** (`main.tex:708–715`): a scalar left-invariant continuous linear operator
$P : C^\infty(G) \to C^\infty(G)$ is globally hypoelliptic if
$|\det \sigma_P(\xi)| \ge C \langle\xi\rangle^k$ cofinally and either $P$ has symbol order
$< -\dim(G)/4$ or $\sup_{[\xi] \in \widehat{G}} d_\xi < \infty$. -/
theorem coro_scalar_det_sufficient
    {P : SmoothFun E G →L[ℂ] SmoothFun E G} (hP : IsScalarLeftInvariant P)
    (hdet : ∃ (C : ℝ) (k : ℝ) (V : Finset (TauCeti.IrrepClass ℂ G)),
      0 < C ∧ ∀ ξ ∉ V,
        C * japaneseBracket (E := E) ξ ^ k ≤ ‖(scalarOpMatrixSymbol P 1 ξ).det‖)
    (hord_or_dim :
      (∃ τ < -(Module.finrank ℝ E : ℝ) / 4, HasScalarSymbolOrder P τ) ∨
        (∃ K : ℕ, ∀ ξ : TauCeti.IrrepClass ℂ G, ξ.model.dim ≤ K)) :
    IsScalarGloballyHypoelliptic P := by
  rw [isScalarGloballyHypoelliptic_iff_isSystemGloballyHypoelliptic_one]
  refine theo_square_det_sufficient (le_rfl : 1 ≤ 1) (fun _ _ ↦ hP) ?_ ?_
  · obtain ⟨C, k, V, hC, hbound⟩ := hdet
    refine ⟨C, k, V, hC, fun ξ hξ ↦ ?_⟩
    have hsub : (blockMatrix fun _ _ : Fin 1 ↦ scalarOpMatrixSymbol P 1 ξ).submatrix
        (finOneProdEquiv ξ.model.dim).symm (finOneProdEquiv ξ.model.dim).symm =
        scalarOpMatrixSymbol P 1 ξ :=
      blockMatrix_fin_one_submatrix _
    have hdet_eq : (blockMatrix fun _ _ : Fin 1 ↦ scalarOpMatrixSymbol P 1 ξ).det =
        (scalarOpMatrixSymbol P 1 ξ).det := by
      conv_rhs => rw [← hsub, Matrix.det_submatrix_equiv_self]
    rw [hdet_eq]
    exact hbound ξ hξ
  · rcases hord_or_dim with hord | hdim
    · exact Or.inl fun _ _ ↦ hord
    · exact Or.inr hdim

/-! ### 3. Diagonal Systems and Remark 1 -/

private lemma scalarDistribExtension_eq_zero_of_op_eq_zero
    {D₀ : SmoothFun E G →L[ℂ] SmoothFun E G} (hD₀ : D₀ = 0)
    (hDt₀ : HasScalarFormalTranspose D₀) (u : StrongDual ℂ (SmoothFun E G)) :
    scalarDistribExtension D₀ hDt₀ u = 0 := by
  subst hD₀
  exact scalarDistribExtension_zero_op hDt₀ u

/-- Global hypoellipticity of a diagonal $m \times m$ system (`main.tex:757, 895`). -/
theorem isSystemGloballyHypoelliptic_diag_iff {m : ℕ}
    {P : Fin m → Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (hdiag : ∀ j i : Fin m, j ≠ i → P j i = 0) :
    IsSystemGloballyHypoelliptic P ↔ ∀ ℓ : Fin m, IsScalarGloballyHypoelliptic (P ℓ ℓ) := by
  rw [isSystemGloballyHypoelliptic_def]
  simp_rw [isScalarGloballyHypoelliptic_def]
  have hrow_eq : ∀ (hPt : ∀ j i : Fin m, HasScalarFormalTranspose (P j i))
      (u : Fin m → StrongDual ℂ (SmoothFun E G)) (j : Fin m),
      ∑ i : Fin m, scalarDistribExtension (P j i) (hPt j i) (u i) =
        scalarDistribExtension (P j j) (hPt j j) (u j) := fun hPt u j ↦
    Finset.sum_eq_single j
      (fun i _ hij ↦ scalarDistribExtension_eq_zero_of_op_eq_zero (hdiag j i hij.symm) _ _)
      (fun h ↦ absurd (Finset.mem_univ j) h)
  refine ⟨fun ⟨hPt, hsys⟩ ℓ ↦ ⟨hPt ℓ ℓ, fun u₀ f₀ hu₀ ↦ ?_⟩, fun hall ↦ ?_⟩
  · classical
    let u : Fin m → StrongDual ℂ (SmoothFun E G) := fun i ↦ if i = ℓ then u₀ else 0
    let f : Fin m → SmoothFun E G := fun j ↦ if j = ℓ then f₀ else 0
    have hsys' : ∀ j : Fin m,
        ∑ i : Fin m, scalarDistribExtension (P j i) (hPt j i) (u i) =
          smoothToDistrib (f j) := fun j ↦ by
      rw [hrow_eq hPt]
      by_cases hj : j = ℓ
      · subst hj; simpa [u, f] using hu₀
      · have hu0 : u j = 0 := ite_eq_right hj
        have hf0 : f j = 0 := ite_eq_right hj
        rw [hu0, hf0]
        ext φ
        simp [scalarDistribExtension_apply]
    obtain ⟨g, hg⟩ := hsys u f hsys' ℓ
    exact ⟨g, by simpa [u] using hg⟩
  · classical
    choose hPt_diag h_diag using hall
    have hPt : ∀ j i : Fin m, HasScalarFormalTranspose (P j i) := fun j i ↦ by
      by_cases hji : j = i
      · subst hji; exact hPt_diag j
      · rw [hdiag j i hji]; exact hasScalarFormalTranspose_zero
    refine ⟨hPt, fun u f hsys ℓ ↦ ?_⟩
    have hℓ : scalarDistribExtension (P ℓ ℓ) (hPt ℓ ℓ) (u ℓ) = smoothToDistrib (f ℓ) := by
      rw [← hrow_eq hPt u ℓ]; exact hsys ℓ
    exact h_diag ℓ (u ℓ) (f ℓ) hℓ

/-- Symbol singular-value characterization of scalar global hypoellipticity. -/
theorem isScalarGloballyHypoelliptic_iff_minSingularValue
    {D₀ : SmoothFun E G →L[ℂ] SmoothFun E G} (hD₀ : IsScalarLeftInvariant D₀) :
    IsScalarGloballyHypoelliptic D₀ ↔
      ∃ (C : ℝ) (k : ℝ) (V : Finset (TauCeti.IrrepClass ℂ G)),
        0 < C ∧ ∀ ξ ∉ V,
          C * japaneseBracket (E := E) ξ ^ k ≤
            Matrix.minSingularValue (scalarOpMatrixSymbol D₀ 1 ξ) := by
  rw [isScalarGloballyHypoelliptic_iff_isGloballyHypoelliptic,
    theo_vector zero_lt_one (isLeftInvariant_scalarToVecOne hD₀)]
  have hmin_eq : ∀ ξ : TauCeti.IrrepClass ℂ G,
      Matrix.minSingularValue (opBlockSymbol (scalarToVecOne D₀) 1 ξ) =
        Matrix.minSingularValue (scalarOpMatrixSymbol D₀ 1 ξ) := fun ξ ↦ by
    have hop_eq : opBlockSymbol (scalarToVecOne D₀) 1 ξ =
        blockMatrix fun _ _ : Fin 1 ↦ scalarOpMatrixSymbol D₀ 1 ξ := by
      ext ⟨j, α⟩ ⟨i, β⟩; fin_cases j; fin_cases i
      simp [opBlockSymbol_apply, blockMatrix_apply, scalarOpMatrixSymbol_def]
    rw [hop_eq, ← minSingularValue_submatrix_equiv (finOneProdEquiv ξ.model.dim).symm
      (finOneProdEquiv ξ.model.dim).symm, blockMatrix_fin_one_submatrix]
  simp_rw [hmin_eq]
  exact ⟨fun ⟨k, C, V, hC, hbound⟩ ↦ ⟨C, k, V, hC, hbound⟩,
    fun ⟨C, k, V, hC, hbound⟩ ↦ ⟨k, C, V, hC, hbound⟩⟩

/-- **Remark 1** (`main.tex:894–900`): a left-invariant diagonal $m \times m$ system $(P_{ji})$ is
globally hypoelliptic if and only if each diagonal entry $P_{\ell\ell}$ satisfies
$\lambda_{\min}[\sigma_{P_{\ell\ell}}(\xi)] \ge C_\ell \langle\xi\rangle^{k_\ell}$ cofinally. -/
theorem remark_diag_symbol_bound {m : ℕ}
    {P : Fin m → Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (hP : ∀ j i : Fin m, IsScalarLeftInvariant (P j i))
    (hdiag : ∀ j i : Fin m, j ≠ i → P j i = 0) :
    IsSystemGloballyHypoelliptic P ↔
      ∀ ℓ : Fin m, ∃ (C : ℝ) (k : ℝ) (V : Finset (TauCeti.IrrepClass ℂ G)),
        0 < C ∧ ∀ ξ ∉ V,
          C * japaneseBracket (E := E) ξ ^ k ≤
            Matrix.minSingularValue (scalarOpMatrixSymbol (P ℓ ℓ) 1 ξ) := by
  rw [isSystemGloballyHypoelliptic_diag_iff hdiag]
  exact forall_congr' fun ℓ ↦ isScalarGloballyHypoelliptic_iff_minSingularValue (hP ℓ ℓ)

/-! ### 4. Block Diagonal Dominance, Theorem 3.8, and Example 3.1 -/

private lemma exists_isOpBlockDiagDominant_and_margin_of_order_gap {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (hoff_diag : ∀ ℓ : Fin m, ∃ τ_ℓ : ℝ,
      (∀ i : Fin m, i ≠ ℓ → HasScalarSymbolOrder (P ℓ i) τ_ℓ) ∧
      (∀ j : Fin m, j ≠ ℓ → HasScalarSymbolOrder (P j ℓ) τ_ℓ) ∧
      ∃ (C_ℓ : ℝ) (k_ℓ : ℝ) (V_ℓ : Finset (TauCeti.IrrepClass ℂ G)),
        0 < C_ℓ ∧ τ_ℓ < k_ℓ ∧ ∀ ξ ∉ V_ℓ,
          C_ℓ * japaneseBracket (E := E) ξ ^ k_ℓ ≤
            Matrix.minSingularValue (scalarOpMatrixSymbol (P ℓ ℓ) 1 ξ)) :
    ∃ (C_min : ℝ) (k_min : ℝ) (V_gap : Finset (TauCeti.IrrepClass ℂ G)),
      0 < C_min ∧ ∀ ξ ∉ V_gap,
        IsOpBlockDiagDominant (fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) ∧
          (1 / 2 : ℝ) * C_min * japaneseBracket (E := E) ξ ^ k_min ≤
            opBlockRowMargin hm (fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) ∧
          (1 / 2 : ℝ) * C_min * japaneseBracket (E := E) ξ ^ k_min ≤
            opBlockColMargin hm (fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) := by
  classical
  choose τ hrow_ord hcol_ord C k V hC_pos hgap hdiag_lb using hoff_diag
  have hoff_sum : ∀ ℓ : Fin m, ∃ C' > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
      (∑ i ∈ Finset.univ.erase ℓ,
        ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
          (scalarOpMatrixSymbol (P ℓ i) 1 ξ)‖ ≤ C' * japaneseBracket (E := E) ξ ^ τ ℓ) ∧
      (∑ j ∈ Finset.univ.erase ℓ,
        ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
          (scalarOpMatrixSymbol (P j ℓ) 1 ξ)‖ ≤ C' * japaneseBracket (E := E) ξ ^ τ ℓ) :=
    fun ℓ ↦ by
      have hr : ∀ i : Fin m, i ≠ ℓ → ∃ Cr > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
          ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
            (scalarOpMatrixSymbol (P ℓ i) 1 ξ)‖ ≤ Cr * japaneseBracket (E := E) ξ ^ τ ℓ :=
        fun i hi ↦ hrow_ord ℓ i hi
      have hc : ∀ j : Fin m, j ≠ ℓ → ∃ Cc > 0, ∀ ξ : TauCeti.IrrepClass ℂ G,
          ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
            (scalarOpMatrixSymbol (P j ℓ) 1 ξ)‖ ≤ Cc * japaneseBracket (E := E) ξ ^ τ ℓ :=
        fun j hj ↦ hcol_ord ℓ j hj
      choose! Cr hCr_pos hCr using hr
      choose! Cc hCc_pos hCc using hc
      let C' : ℝ := 1 + ∑ i ∈ Finset.univ.erase ℓ, Cr i + ∑ j ∈ Finset.univ.erase ℓ, Cc j
      have hC'_pos : 0 < C' := by
        have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase ℓ, Cr i :=
          Finset.sum_nonneg fun i hi ↦ (hCr_pos i (Finset.ne_of_mem_erase hi)).le
        have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase ℓ, Cc j :=
          Finset.sum_nonneg fun j hj ↦ (hCc_pos j (Finset.ne_of_mem_erase hj)).le
        dsimp [C']; linarith
      refine ⟨C', hC'_pos, fun ξ ↦ ⟨?_, ?_⟩⟩
      · calc ∑ i ∈ Finset.univ.erase ℓ,
              ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
                (scalarOpMatrixSymbol (P ℓ i) 1 ξ)‖
            ≤ ∑ i ∈ Finset.univ.erase ℓ, Cr i * japaneseBracket (E := E) ξ ^ τ ℓ :=
              Finset.sum_le_sum fun i hi ↦ hCr i (Finset.ne_of_mem_erase hi) ξ
          _ = (∑ i ∈ Finset.univ.erase ℓ, Cr i) * japaneseBracket (E := E) ξ ^ τ ℓ :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ C' * japaneseBracket (E := E) ξ ^ τ ℓ := by
              have h2 : 0 ≤ ∑ j ∈ Finset.univ.erase ℓ, Cc j :=
                Finset.sum_nonneg fun j hj ↦ (hCc_pos j (Finset.ne_of_mem_erase hj)).le
              exact mul_le_mul_of_nonneg_right (by dsimp [C']; linarith)
                (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
      · calc ∑ j ∈ Finset.univ.erase ℓ,
              ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
                (scalarOpMatrixSymbol (P j ℓ) 1 ξ)‖
            ≤ ∑ j ∈ Finset.univ.erase ℓ, Cc j * japaneseBracket (E := E) ξ ^ τ ℓ :=
              Finset.sum_le_sum fun j hj ↦ hCc j (Finset.ne_of_mem_erase hj) ξ
          _ = (∑ j ∈ Finset.univ.erase ℓ, Cc j) * japaneseBracket (E := E) ξ ^ τ ℓ :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ C' * japaneseBracket (E := E) ξ ^ τ ℓ := by
              have h1 : 0 ≤ ∑ i ∈ Finset.univ.erase ℓ, Cr i :=
                Finset.sum_nonneg fun i hi ↦ (hCr_pos i (Finset.ne_of_mem_erase hi)).le
              exact mul_le_mul_of_nonneg_right (by dsimp [C']; linarith)
                (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)
  choose C' hC'_pos hC' using hoff_sum
  have hℓ_bound : ∀ ℓ : Fin m, ∃ W_ℓ : Finset (TauCeti.IrrepClass ℂ G), ∀ ξ ∉ V ℓ ∪ W_ℓ,
      (1 / 2 : ℝ) * C ℓ * japaneseBracket (E := E) ξ ^ k ℓ ≤
        Matrix.minSingularValue (scalarOpMatrixSymbol (P ℓ ℓ) 1 ξ) -
          ∑ i ∈ Finset.univ.erase ℓ,
            ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
              (scalarOpMatrixSymbol (P ℓ i) 1 ξ)‖ ∧
      (1 / 2 : ℝ) * C ℓ * japaneseBracket (E := E) ξ ^ k ℓ ≤
        Matrix.minSingularValue (scalarOpMatrixSymbol (P ℓ ℓ) 1 ξ) -
          ∑ j ∈ Finset.univ.erase ℓ,
            ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
              (scalarOpMatrixSymbol (P j ℓ) 1 ξ)‖ :=
    fun ℓ ↦ by
      let M_ℓ : ℝ := 2 * (C ℓ)⁻¹ * C' ℓ + 1
      have hM_pos : 0 < M_ℓ := by have := hC_pos ℓ; have := hC'_pos ℓ; positivity
      have hdiff_pos : 0 < k ℓ - τ ℓ := sub_pos.mpr (hgap ℓ)
      let R_ℓ : ℝ := M_ℓ ^ (k ℓ - τ ℓ)⁻¹
      have hW_fin : {ξ : TauCeti.IrrepClass ℂ G | japaneseBracket (E := E) ξ ≤ R_ℓ}.Finite :=
        finite_japaneseBracket_le R_ℓ
      refine ⟨hW_fin.toFinset, fun ξ hξ ↦ ?_⟩
      rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hξ
      rcases hξ with ⟨hξV, hR_lt⟩
      have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
      have hpow_ge : M_ℓ ≤ japaneseBracket (E := E) ξ ^ (k ℓ - τ ℓ) := by
        have h1 := Real.rpow_le_rpow (by positivity) hR_lt.le hdiff_pos.le
        have hR_pow : R_ℓ ^ (k ℓ - τ ℓ) = M_ℓ := by
          dsimp [R_ℓ]; rw [← Real.rpow_mul hM_pos.le, inv_mul_cancel₀ hdiff_pos.ne', Real.rpow_one]
        rwa [hR_pow] at h1
      have hoff_le_half : C' ℓ * japaneseBracket (E := E) ξ ^ τ ℓ ≤
          (1 / 2 : ℝ) * C ℓ * japaneseBracket (E := E) ξ ^ k ℓ := by
        have hratio : C' ℓ ≤ (1 / 2 : ℝ) * C ℓ * japaneseBracket (E := E) ξ ^ (k ℓ - τ ℓ) := by
          have hCℓ := hC_pos ℓ
          have hmul : C' ℓ * 2 * (C ℓ)⁻¹ ≤ M_ℓ := by dsimp [M_ℓ]; linarith
          calc C' ℓ = (1 / 2 : ℝ) * C ℓ * (C' ℓ * 2 * (C ℓ)⁻¹) := by field_simp [hCℓ.ne']
            _ ≤ (1 / 2 : ℝ) * C ℓ * japaneseBracket (E := E) ξ ^ (k ℓ - τ ℓ) :=
                mul_le_mul_of_nonneg_left (hmul.trans hpow_ge) (by positivity)
        calc C' ℓ * japaneseBracket (E := E) ξ ^ τ ℓ
            ≤ ((1 / 2 : ℝ) * C ℓ * japaneseBracket (E := E) ξ ^ (k ℓ - τ ℓ)) *
                japaneseBracket (E := E) ξ ^ τ ℓ :=
              mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hj_pos.le _)
          _ = (1 / 2 : ℝ) * C ℓ *
                (japaneseBracket (E := E) ξ ^ (k ℓ - τ ℓ) * japaneseBracket (E := E) ξ ^ τ ℓ) := by
              ring
          _ = (1 / 2 : ℝ) * C ℓ * japaneseBracket (E := E) ξ ^ k ℓ := by
              rw [← Real.rpow_add hj_pos, sub_add_cancel]
      have hdiag := hdiag_lb ℓ ξ hξV
      exact ⟨by linarith [(hC' ℓ ξ).1], by linarith [(hC' ℓ ξ).2]⟩
  choose W hW using hℓ_bound
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  let C_min : ℝ := Finset.univ.inf' hne C
  let k_min : ℝ := Finset.univ.inf' hne k
  have hCmin_pos : 0 < C_min := (Finset.lt_inf'_iff hne).mpr fun ℓ _ ↦ hC_pos ℓ
  let V_gap : Finset (TauCeti.IrrepClass ℂ G) := Finset.univ.biUnion fun ℓ ↦ V ℓ ∪ W ℓ
  refine ⟨C_min, k_min, V_gap, hCmin_pos, fun ξ hξ ↦ ?_⟩
  have hξ_all : ∀ ℓ : Fin m, ξ ∉ V ℓ ∪ W ℓ := fun ℓ hmem ↦
    hξ (Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_univ ℓ, hmem⟩)
  have hj_pos : 0 < japaneseBracket (E := E) ξ := japaneseBracket_pos ξ
  have hj1 : 1 ≤ japaneseBracket (E := E) ξ := one_le_japaneseBracket ξ
  have hℓ_min : ∀ ℓ : Fin m,
      (1 / 2 : ℝ) * C_min * japaneseBracket (E := E) ξ ^ k_min ≤
        (1 / 2 : ℝ) * C ℓ * japaneseBracket (E := E) ξ ^ k ℓ := fun ℓ ↦
    mul_le_mul (mul_le_mul_of_nonneg_left (Finset.inf'_le C (Finset.mem_univ ℓ)) (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hj1 (Finset.inf'_le k (Finset.mem_univ ℓ)))
      (Real.rpow_nonneg hj_pos.le _) (mul_nonneg (by norm_num) (hC_pos ℓ).le)
  have hrow_m : (1 / 2 : ℝ) * C_min * japaneseBracket (E := E) ξ ^ k_min ≤
      opBlockRowMargin hm (fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) := by
    rw [opBlockRowMargin_def, Finset.le_inf'_iff]
    exact fun ℓ _ ↦ (hℓ_min ℓ).trans (hW ℓ ξ (hξ_all ℓ)).1
  have hcol_m : (1 / 2 : ℝ) * C_min * japaneseBracket (E := E) ξ ^ k_min ≤
      opBlockColMargin hm (fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) := by
    rw [opBlockColMargin_def, Finset.le_inf'_iff]
    exact fun ℓ _ ↦ (hℓ_min ℓ).trans (hW ℓ ξ (hξ_all ℓ)).2
  have hdom_ξ : IsOpBlockDiagDominant (fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) := by
    let _ : Nonempty (Fin ξ.model.dim) := ⟨⟨0, ξ.model.dim_pos⟩⟩
    have hpos_m : 0 < (1 / 2 : ℝ) * C_min * japaneseBracket (E := E) ξ ^ k_min := by positivity
    have hunit : ∀ ℓ : Fin m, IsUnit (scalarOpMatrixSymbol (P ℓ ℓ) 1 ξ) := fun ℓ ↦ by
      refine isUnit_of_minSingularValue_pos ?_
      have h1 := (hℓ_min ℓ).trans (hW ℓ ξ (hξ_all ℓ)).1
      have h2 : 0 ≤ ∑ i ∈ Finset.univ.erase ℓ,
          ‖Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
            (scalarOpMatrixSymbol (P ℓ i) 1 ξ)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    rw [isOpBlockDiagDominant_def]
    refine ⟨hunit, fun ℓ ↦ ?_⟩
    rw [inv_l2OpNorm_inv_eq_minSingularValue (scalarOpMatrixSymbol (P ℓ ℓ) 1 ξ) (hunit ℓ)]
    have h1 := lt_of_lt_of_le hpos_m ((hℓ_min ℓ).trans (hW ℓ ξ (hξ_all ℓ)).1)
    have h2 := lt_of_lt_of_le hpos_m ((hℓ_min ℓ).trans (hW ℓ ξ (hξ_all ℓ)).2)
    exact ⟨by linarith, by linarith⟩
  exact ⟨hdom_ξ, hrow_m, hcol_m⟩

/-- **Theorem 3.8** (repaired operator-norm version, `\label{thoerem_diagonal}`,
`main.tex:856–863`): if $P_{\ell i}, P_{j\ell}$ have symbol order $\le \tau_\ell$ for
$i, j \ne \ell$, and
$\lambda_{\min}[\sigma_{P_{\ell\ell}}(\xi)] \ge C_\ell \langle\xi\rangle^{k_\ell}$ cofinally with
$k_\ell > \tau_\ell$ (which automatically forces cofinal Euclidean operator-norm block diagonal
dominance `IsOpBlockDiagDominant`, see `theo_diagonal_of_order_gap`), then $(P_{ji})$ is globally
hypoelliptic. -/
theorem theo_diagonal_op {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (hP : ∀ j i : Fin m, IsScalarLeftInvariant (P j i))
    (hoff_diag : ∀ ℓ : Fin m, ∃ τ_ℓ : ℝ,
      (∀ i : Fin m, i ≠ ℓ → HasScalarSymbolOrder (P ℓ i) τ_ℓ) ∧
      (∀ j : Fin m, j ≠ ℓ → HasScalarSymbolOrder (P j ℓ) τ_ℓ) ∧
      ∃ (C_ℓ : ℝ) (k_ℓ : ℝ) (V_ℓ : Finset (TauCeti.IrrepClass ℂ G)),
        0 < C_ℓ ∧ τ_ℓ < k_ℓ ∧ ∀ ξ ∉ V_ℓ,
          C_ℓ * japaneseBracket (E := E) ξ ^ k_ℓ ≤
            Matrix.minSingularValue (scalarOpMatrixSymbol (P ℓ ℓ) 1 ξ)) :
    IsSystemGloballyHypoelliptic P := by
  rw [theo_systems (Nat.pos_of_ne_zero (by omega)) hP]
  obtain ⟨C_min, k_min, V_gap, hCmin_pos, hgap⟩ :=
    exists_isOpBlockDiagDominant_and_margin_of_order_gap hm hoff_diag
  refine ⟨k_min, (1 / 2 : ℝ) * C_min, V_gap, by positivity, fun ξ hξ ↦ ?_⟩
  obtain ⟨_, hrow, hcol⟩ := hgap ξ hξ
  have hpos : 0 ≤ (1 / 2 : ℝ) * C_min * japaneseBracket (E := E) ξ ^ k_min := by
    have := japaneseBracket_pos (E := E) ξ; positivity
  calc (1 / 2 : ℝ) * C_min * japaneseBracket (E := E) ξ ^ k_min
      = Real.sqrt (((1 / 2 : ℝ) * C_min * japaneseBracket (E := E) ξ ^ k_min) *
          ((1 / 2 : ℝ) * C_min * japaneseBracket (E := E) ξ ^ k_min)) :=
        (Real.sqrt_mul_self hpos).symm
    _ ≤ Real.sqrt (opBlockRowMargin hm (fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) *
          opBlockColMargin hm (fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ)) :=
        Real.sqrt_le_sqrt (mul_le_mul hrow hcol hpos (hpos.trans hrow))
    _ ≤ Matrix.minSingularValue (blockMatrix fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ) :=
        sqrt_opBlockMargins_le_minSingularValue_blockMatrix hm ξ.model.dim_pos _
          (hpos.trans hrow) (hpos.trans hcol)

/-- Order-gap corollary to Theorem 3.8: the off-diagonal symbol order bounds together with the
strict order gap $k_\ell > \tau_\ell$ already force $\sigma_P(\xi)$ to be operator-norm block
diagonally dominant cofinally, and hence imply global hypoellipticity of $(P_{ji})$. -/
theorem theo_diagonal_of_order_gap {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (hP : ∀ j i : Fin m, IsScalarLeftInvariant (P j i))
    (hoff_diag : ∀ ℓ : Fin m, ∃ τ_ℓ : ℝ,
      (∀ i : Fin m, i ≠ ℓ → HasScalarSymbolOrder (P ℓ i) τ_ℓ) ∧
      (∀ j : Fin m, j ≠ ℓ → HasScalarSymbolOrder (P j ℓ) τ_ℓ) ∧
      ∃ (C_ℓ : ℝ) (k_ℓ : ℝ) (V_ℓ : Finset (TauCeti.IrrepClass ℂ G)),
        0 < C_ℓ ∧ τ_ℓ < k_ℓ ∧ ∀ ξ ∉ V_ℓ,
          C_ℓ * japaneseBracket (E := E) ξ ^ k_ℓ ≤
            Matrix.minSingularValue (scalarOpMatrixSymbol (P ℓ ℓ) 1 ξ)) :
    (∃ V₀ : Finset (TauCeti.IrrepClass ℂ G), ∀ ξ ∉ V₀,
        IsOpBlockDiagDominant (fun j i ↦ scalarOpMatrixSymbol (P j i) 1 ξ)) ∧
      IsSystemGloballyHypoelliptic P := by
  obtain ⟨C_min, k_min, V_gap, hCmin_pos, hgap⟩ :=
    exists_isOpBlockDiagDominant_and_margin_of_order_gap hm hoff_diag
  refine ⟨⟨V_gap, fun ξ hξ ↦ (hgap ξ hξ).1⟩, theo_diagonal_op hm hP hoff_diag⟩

/-- **Example 3.1** (`main.tex:905–920`): an $m \times m$ ($m \ge 1$) system $(P_{ji})$ of
left-invariant continuous linear operators whose diagonal entries $P_{\ell\ell}$ are elliptic of
order $k_\ell$ and whose off-diagonal entries $P_{\ell i}, P_{i\ell}$ ($i \ne \ell$) have order
strictly less than $k_\ell$ is globally hypoelliptic. -/
theorem example_elliptic_diagonal_dominant_system {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (k : Fin m → ℝ)
    (hP : ∀ j i : Fin m, IsScalarLeftInvariant (P j i))
    (hellip : ∀ ℓ : Fin m, IsScalarEllipticOfOrder (P ℓ ℓ) (k ℓ))
    (hoff : ∀ (ℓ i : Fin m), i ≠ ℓ →
      ∃ τ < k ℓ, HasScalarSymbolOrder (P ℓ i) τ ∧ HasScalarSymbolOrder (P i ℓ) τ) :
    IsSystemGloballyHypoelliptic P := by
  refine (theo_diagonal_of_order_gap hm hP fun ℓ ↦ ?_).2
  obtain ⟨C_ℓ, V_ℓ, hC_ℓ, hmin_ℓ⟩ := (hellip ℓ).minSingularValue_ge
  rcases eq_or_lt_of_le hm with rfl | hm2
  · refine ⟨k ℓ - 1, fun i hi ↦ ?_, fun j hj ↦ ?_,
        C_ℓ⁻¹, k ℓ, V_ℓ, inv_pos.mpr hC_ℓ, by linarith, hmin_ℓ⟩
    · exact absurd (Subsingleton.elim i ℓ) hi
    · exact absurd (Subsingleton.elim j ℓ) hj
  · have hne : ((Finset.univ : Finset (Fin m)).erase ℓ).Nonempty := by
      by_cases h0 : ℓ = ⟨0, hm⟩
      · exact ⟨⟨1, hm2⟩, Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val (h.trans h0); simp at this, Finset.mem_univ _⟩⟩
      · exact ⟨⟨0, hm⟩, Finset.mem_erase.mpr ⟨Ne.symm h0, Finset.mem_univ _⟩⟩
    choose! τ_fn hτ_lt hτ_row hτ_col using hoff ℓ
    let τ_ℓ : ℝ := ((Finset.univ : Finset (Fin m)).erase ℓ).sup' hne τ_fn
    have hτ_ℓ_lt : τ_ℓ < k ℓ := (Finset.sup'_lt_iff hne).mpr fun i hi ↦
      hτ_lt i (Finset.ne_of_mem_erase hi)
    refine ⟨τ_ℓ, fun i hi ↦ ?_, fun j hj ↦ ?_,
        C_ℓ⁻¹, k ℓ, V_ℓ, inv_pos.mpr hC_ℓ, hτ_ℓ_lt, hmin_ℓ⟩
    · exact (hτ_row i hi).mono
        (Finset.le_sup' τ_fn (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩))
    · exact (hτ_col j hj).mono
        (Finset.le_sup' τ_fn (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))

omit [FiniteDimensional ℝ E] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma isScalarLeftInvariant_id :
    IsScalarLeftInvariant (ContinuousLinearMap.id ℂ (SmoothFun E G)) := by
  rw [isScalarLeftInvariant_def]
  intro _ _ _ _
  rfl

omit [MeasurableSpace G] [BorelSpace G] in
private lemma isScalarLeftInvariant_posLaplaceBeltrami :
    IsScalarLeftInvariant (posLaplaceBeltrami (E := E) (G := G)) := by
  rw [isScalarLeftInvariant_def]
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  intro _ y φ x
  have hcomp : (⟨fun z ↦ φ (y * z), φ.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩ :
      SmoothFun E G) = φ.comp (smoothLeftMul 𝓘(ℝ, E) y) := by
    ext z; rfl
  rw [hcomp, posLaplaceBeltrami_comp_smoothLeftMul]; rfl

omit [FiniteDimensional ℝ E] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
private lemma isScalarLeftInvariant_add
    {D₁ D₂ : SmoothFun E G →L[ℂ] SmoothFun E G}
    (h₁ : IsScalarLeftInvariant D₁) (h₂ : IsScalarLeftInvariant D₂) :
    IsScalarLeftInvariant (D₁ + D₂) := by
  rw [isScalarLeftInvariant_def] at h₁ h₂ ⊢
  intro _ y φ x
  let φy : SmoothFun E G :=
    ⟨fun z ↦ φ (y * z), φ.contMDiff.comp (contMDiff_const.mul contMDiff_id)⟩
  change (D₁ + D₂) φy x = D₁ φ (y * x) + D₂ φ (y * x)
  simp only [add_apply, ContMDiffMap.coe_add, Pi.add_apply]
  rw [show D₁ φy x = D₁ φ (y * x) from h₁ y φ x,
    show D₂ φy x = D₂ φ (y * x) from h₂ y φ x]

omit [MeasurableSpace G] [BorelSpace G] in
private lemma scalarOpMatrixSymbol_id (ξ : TauCeti.IrrepClass ℂ G) :
    scalarOpMatrixSymbol (ContinuousLinearMap.id ℂ (SmoothFun E G)) 1 ξ = 1 := by
  ext α β
  simp only [scalarOpMatrixSymbol_apply, ContinuousLinearMap.id_apply, repEntrySmooth_apply,
    repMatrix_apply, map_one, one_apply_eq_self, Matrix.one_apply]
  have horth : ∀ a b : Fin ξ.model.dim,
      ⟪ξ.model.basis a, ξ.model.basis b⟫_ℂ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp ξ.model.basis.orthonormal
  simp_rw [horth]
  rw [Finset.sum_eq_single α]
  · simp
  · intro γ _ hγα; simp [hγα]
  · intro h; exact absurd (Finset.mem_univ α) h

omit [MeasurableSpace G] [BorelSpace G] in
private lemma scalarOpMatrixSymbol_id_add_posLaplaceBeltrami (ξ : TauCeti.IrrepClass ℂ G) :
    scalarOpMatrixSymbol
        (ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami (E := E) (G := G)) 1 ξ =
      ((japaneseBracket (E := E) ξ ^ 2 : ℝ) : ℂ) •
        (1 : Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) := by
  ext α β
  simp only [scalarOpMatrixSymbol_apply, add_apply,
    ContinuousLinearMap.id_apply, ContMDiffMap.coe_add, Pi.add_apply,
    posLaplaceBeltrami_repEntrySmooth, complex_smul_apply, smul_eq_mul, repEntrySmooth_apply,
    repMatrix_apply, map_one, one_apply_eq_self, Matrix.smul_apply, Matrix.one_apply]
  have horth : ∀ a b : Fin ξ.model.dim,
      ⟪ξ.model.basis a, ξ.model.basis b⟫_ℂ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp ξ.model.basis.orthonormal
  simp_rw [horth]
  rw [Finset.sum_eq_single α]
  · by_cases hαβ : α = β
    · subst hαβ; simp [sq_japaneseBracket]
    · simp [hαβ]
  · intro γ _ hγα; simp [hγα]
  · intro h; exact absurd (Finset.mem_univ α) h

omit [MeasurableSpace G] [BorelSpace G] in
private lemma hasScalarSymbolOrder_id :
    HasScalarSymbolOrder (ContinuousLinearMap.id ℂ (SmoothFun E G)) 0 := by
  refine ⟨1, zero_lt_one, fun ξ ↦ ?_⟩
  rw [scalarOpMatrixSymbol_id, Real.rpow_zero, mul_one]
  have hid : Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ)
      (1 : Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ξ.model.dim)) := by
    ext v i; simp
  rw [hid]
  exact ContinuousLinearMap.norm_id_le

omit [MeasurableSpace G] [BorelSpace G] in
private lemma isScalarEllipticOfOrder_id_add_posLaplaceBeltrami :
    IsScalarEllipticOfOrder
      (ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami (E := E) (G := G)) 2 := by
  refine ⟨1, ∅, zero_lt_one, fun ξ _ ↦ ?_⟩
  set c : ℝ := japaneseBracket (E := E) ξ ^ 2
  have hc_pos : 0 < c := sq_pos_of_pos (japaneseBracket_pos ξ)
  have hc_mul : japaneseBracket (E := E) ξ ^ 2 * c⁻¹ = 1 := by
    dsimp [c]; exact mul_inv_cancel₀ hc_pos.ne'
  have hc_mul' : c⁻¹ * japaneseBracket (E := E) ξ ^ 2 = 1 := by
    dsimp [c]; exact inv_mul_cancel₀ hc_pos.ne'
  set invM : Matrix (Fin ξ.model.dim) (Fin ξ.model.dim) ℂ := ((c⁻¹ : ℝ) : ℂ) • 1
  have hmul_r : scalarOpMatrixSymbol
      (ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami (E := E) (G := G)) 1 ξ *
      invM = 1 := by
    rw [scalarOpMatrixSymbol_id_add_posLaplaceBeltrami]
    dsimp [invM]
    rw [smul_mul_smul, mul_one, hc_mul]; simp
  have hmul_l : invM * scalarOpMatrixSymbol
      (ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami (E := E) (G := G)) 1 ξ =
      1 := by
    rw [scalarOpMatrixSymbol_id_add_posLaplaceBeltrami]
    dsimp [invM]
    rw [smul_mul_smul, mul_one, hc_mul']; simp
  have hunit : IsUnit (scalarOpMatrixSymbol
      (ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami (E := E) (G := G)) 1 ξ) :=
    ⟨⟨_, invM, hmul_r, hmul_l⟩, rfl⟩
  have hinv_eq : (scalarOpMatrixSymbol
      (ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami (E := E) (G := G)) 1 ξ)⁻¹ =
      invM :=
    Matrix.inv_eq_right_inv hmul_r
  refine ⟨hunit, ?_⟩
  rw [hinv_eq]
  have hT : Matrix.toEuclideanCLM (n := Fin ξ.model.dim) (𝕜 := ℂ) invM =
      ((c⁻¹ : ℝ) : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ξ.model.dim)) := by
    ext v i
    simp [invM, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hT, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
  calc c⁻¹ * ‖ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin ξ.model.dim))‖
      ≤ c⁻¹ * 1 := mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le
        (inv_nonneg.mpr hc_pos.le)
    _ = 1 * japaneseBracket (E := E) ξ ^ (-(2 : ℝ)) := by
        dsimp [c]; rw [mul_one, one_mul, Real.rpow_neg (japaneseBracket_pos ξ).le]; norm_cast

/-- Concrete non-vacuous instantiation of `IsOpBlockDiagDominant` cofinally on a $2 \times 2$
system on an arbitrary compact Lie group $G$ (`I + Δ_G` on the diagonal and `I` off-diagonal). -/
theorem isOpBlockDiagDominant_twoByTwo_id_add_laplace :
    ∃ V₀ : Finset (TauCeti.IrrepClass ℂ G), ∀ ξ ∉ V₀,
      IsOpBlockDiagDominant (fun j i : Fin 2 ↦
        scalarOpMatrixSymbol
          (if j = i then
            ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami (E := E) (G := G)
          else
            ContinuousLinearMap.id ℂ (SmoothFun E G)) 1 ξ) := by
  refine (theo_diagonal_of_order_gap (by decide : 1 ≤ 2)
    (P := fun j i : Fin 2 ↦
      if j = i then
        ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami (E := E) (G := G)
      else
        ContinuousLinearMap.id ℂ (SmoothFun E G)) ?_ fun _ ↦ ?_).1
  · intro j i; split_ifs
    · exact isScalarLeftInvariant_add isScalarLeftInvariant_id
        isScalarLeftInvariant_posLaplaceBeltrami
    · exact isScalarLeftInvariant_id
  · obtain ⟨C_ℓ, V_ℓ, hC_ℓ, hmin_ℓ⟩ :=
      (isScalarEllipticOfOrder_id_add_posLaplaceBeltrami (E := E) (G := G)).minSingularValue_ge
    refine ⟨0, fun i hi ↦ ?_, fun j hj ↦ ?_, C_ℓ⁻¹, 2, V_ℓ, inv_pos.mpr hC_ℓ, by norm_num, ?_⟩
    · simp only [hi.symm, ↓reduceIte]; exact hasScalarSymbolOrder_id
    · simp only [hj, ↓reduceIte]; exact hasScalarSymbolOrder_id
    · simpa only [↓reduceIte] using hmin_ℓ

/-- Concrete non-vacuous instantiation of Example 3.1 on an arbitrary compact Lie group $G$: the
$2 \times 2$ system with diagonal entries $I + \Delta_G$ (elliptic of order $2$) and off-diagonal
entries $I$ (order $0$) is globally hypoelliptic. -/
theorem isSystemGloballyHypoelliptic_twoByTwo_id_add_laplace :
    IsSystemGloballyHypoelliptic
      (fun j i : Fin 2 ↦
        if j = i then
          ContinuousLinearMap.id ℂ (SmoothFun E G) + posLaplaceBeltrami (E := E) (G := G)
        else
          ContinuousLinearMap.id ℂ (SmoothFun E G)) := by
  refine example_elliptic_diagonal_dominant_system (by decide : 1 ≤ 2)
    (fun _ : Fin 2 ↦ (2 : ℝ)) ?_ ?_ ?_
  · intro j i; split_ifs
    · exact isScalarLeftInvariant_add isScalarLeftInvariant_id
        isScalarLeftInvariant_posLaplaceBeltrami
    · exact isScalarLeftInvariant_id
  · intro ℓ; simp only [↓reduceIte]; exact isScalarEllipticOfOrder_id_add_posLaplaceBeltrami
  · intro ℓ i hi
    refine ⟨0, by norm_num, ?_, ?_⟩
    · simp only [hi.symm, ↓reduceIte]; exact hasScalarSymbolOrder_id
    · simp only [hi, ↓reduceIte]; exact hasScalarSymbolOrder_id

/-! ### 5. Overdetermined ($n = 1$) Systems on $G$ -/

/-- Overdetermined $m \times 1$ system associated to a family of $m$ scalar operators
$P_1, \dots, P_m : C^\infty(G) \to C^\infty(G)$ (`\label{system2}`, `main.tex:948–976`). -/
def overdetSystem {m : ℕ}
    (P : Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)) :
    Fin m → Fin 1 → (SmoothFun E G →L[ℂ] SmoothFun E G) :=
  fun j _ ↦ P j

omit [FiniteDimensional ℝ E] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem overdetSystem_def {m : ℕ}
    (P : Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)) :
    overdetSystem P = fun j _ ↦ P j := by
  rfl

omit [FiniteDimensional ℝ E] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
@[simp, grind =]
theorem overdetSystem_apply {m : ℕ}
    (P : Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)) (j : Fin m) (i : Fin 1) :
    overdetSystem P j i = P j := by
  rfl

/-- Characterization of global hypoellipticity for an overdetermined $m \times 1$ system
(`main.tex:949–959`, `\label{system2}`). -/
theorem isOverdetSystemGloballyHypoelliptic_iff {m : ℕ}
    (P : Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)) :
    IsSystemGloballyHypoelliptic (overdetSystem P) ↔
      ∃ hPt : ∀ j : Fin m, HasScalarFormalTranspose (P j),
        ∀ (u : StrongDual ℂ (SmoothFun E G)) (f : Fin m → SmoothFun E G),
          (∀ j : Fin m, scalarDistribExtension (P j) (hPt j) u = smoothToDistrib (f j)) →
            ∃ g : SmoothFun E G, smoothToDistrib g = u := by
  rw [isSystemGloballyHypoelliptic_def]
  refine ⟨fun ⟨hPt, hsys⟩ ↦ ⟨fun j ↦ hPt j 0, fun u f heq ↦ ?_⟩,
    fun ⟨hPt, h⟩ ↦ ⟨fun j _ ↦ hPt j, fun u f hsys i ↦ ?_⟩⟩
  · exact hsys (fun _ : Fin 1 ↦ u) f
      (fun j ↦ by simpa only [Fin.sum_univ_one, overdetSystem_apply] using heq j) 0
  · fin_cases i
    exact h (u 0) f (fun j ↦ by simpa only [Fin.sum_univ_one, overdetSystem_apply] using hsys j)

omit [MeasurableSpace G] [BorelSpace G] in
/-- Variational singular-value formula for an overdetermined $m \times 1$ system
(`main.tex:978–984`). -/
theorem minSingularValue_overdetSystem_eq_sInf {m : ℕ}
    (P : Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G))
    (ξ : TauCeti.IrrepClass ℂ G) :
    Matrix.minSingularValue
        (blockMatrix fun j i ↦ scalarOpMatrixSymbol (overdetSystem P j i) 1 ξ) =
      sInf ((fun v : EuclideanSpace ℂ (Fin ξ.model.dim) ↦
        Real.sqrt (∑ j : Fin m,
          ‖Matrix.toEuclideanLin (scalarOpMatrixSymbol (P j) 1 ξ) v‖ ^ 2)) ''
        {v | ‖v‖ = 1}) := by
  rw [minSingularValue_blockMatrix_eq_sInf le_rfl ξ.model.dim_pos]
  congr 1; ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Fin.sum_univ_one, overdetSystem_apply]
  refine ⟨fun ⟨v, hv, hy⟩ ↦ ⟨v 0, (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hv),
      hy⟩, fun ⟨w, hw, hy⟩ ↦ ⟨fun _ : Fin 1 ↦ w, by simp [hw], hy⟩⟩

omit [MeasurableSpace G] [BorelSpace G] in
/-- Block-column lower bound $\max_{1 \le j \le m} \lambda_{\min}[\sigma_{P_j}(\xi)] \le
\lambda_{\min}[\sigma_P(\xi)]$ (`main.tex:988–992`). -/
theorem sup_minSingularValue_le_overdetSystem {m : ℕ} (hm : 1 ≤ m)
    (P : Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G))
    (ξ : TauCeti.IrrepClass ℂ G) :
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
        (fun j ↦ Matrix.minSingularValue (scalarOpMatrixSymbol (P j) 1 ξ)) ≤
      Matrix.minSingularValue
        (blockMatrix fun j i ↦ scalarOpMatrixSymbol (overdetSystem P j i) 1 ξ) :=
  sup_minSingularValue_le_blockMatrix_col hm
    (fun j i ↦ scalarOpMatrixSymbol (overdetSystem P j i) 1 ξ)

/-- Sufficient condition for global hypoellipticity of an overdetermined $m \times 1$ system
(`main.tex:994–998`):
$\max_{1 \le j \le m} \lambda_{\min}[\sigma_{P_j}(\xi)] \ge C \langle\xi\rangle^k$ cofinally
implies global hypoellipticity of $(P_1, \dots, P_m)$. -/
theorem overdetSystem_globallyHypoelliptic_of_sup_bound {m : ℕ} (hm : 1 ≤ m)
    {P : Fin m → (SmoothFun E G →L[ℂ] SmoothFun E G)}
    (hP : ∀ j : Fin m, IsScalarLeftInvariant (P j))
    (hbound : ∃ (C : ℝ) (k : ℝ) (V : Finset (TauCeti.IrrepClass ℂ G)),
      0 < C ∧ ∀ ξ ∉ V,
        C * japaneseBracket (E := E) ξ ^ k ≤
          Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
            (fun j ↦ Matrix.minSingularValue (scalarOpMatrixSymbol (P j) 1 ξ))) :
    IsSystemGloballyHypoelliptic (overdetSystem P) := by
  rw [show overdetSystem P = fun j (_ : Fin 1) ↦ P j from rfl,
    theo_systems zero_lt_one (fun j _ ↦ hP j)]
  obtain ⟨C, k, V, hC, hb⟩ := hbound
  exact ⟨k, C, V, hC, fun ξ hξ ↦ (hb ξ hξ).trans <| by
    simpa only [overdetSystem_apply] using sup_minSingularValue_le_overdetSystem hm P ξ⟩

end SquareBlockSystems

end Papers.arxiv_2505_16958
