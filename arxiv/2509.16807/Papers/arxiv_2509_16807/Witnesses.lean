module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beata Deregowska, Simon Foucart, Barbara
   Lewandowska, "When is a subspace of $\ell_\infty^N$ isometrically isomorphic to
   $\ell_\infty^n$?", arXiv:2509.16807, https://arxiv.org/abs/2509.16807. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16807.LowCodimension

/-!
# Intended-Domain Witnesses and Source-Statement Discrepancy Counterexamples

This module provides concrete, nontrivial (`Nontrivial V`, $n \ge 1$) intended-domain witnesses,
compiling counterexamples for source-statement discrepancies, and boundary/totalization witnesses
for B. Deręgowska, S. Foucart, and B. Lewandowska,
*"When is a subspace of $\ell_\infty^N$ isometrically isomorphic to $\ell_\infty^n$?"*
(`arXiv:2509.16807`, `Codim_v3.tex`):

1. **Positive and negative hyperplane witnesses ($m = 1, N = 3, n = 2$)**:
   - `witness_hyperplane_pos`: `f = ![2, 1, 1]` cuts out a $2$-dimensional subspace of
     $\ell_\infty^3$ satisfying `‖f‖₁ = 4 ≤ 4 = 2 * ‖f‖_∞`, hence isometrically isomorphic to
     $\ell_\infty^2$ with Banach–Mazur distance $1$ and projection constant $1$.
   - `witness_hyperplane_neg`: `f = ![1, 1, 1]` cuts out the $2$-dimensional zero-sum hyperplane in
     $\ell_\infty^3$ with `‖f‖₁ = 3 > 2 = 2 * ‖f‖_∞`, hence not isometrically isomorphic to
     $\ell_\infty^2$, with Banach–Mazur distance $> 1$ and projection constant $> 1$.
2. **Positive codimension-two witness ($m = 2, N = 4, n = 2$)**:
   - `witness_codimTwo_pos`: `f = ![2, 0, 1, 1]` and `g = ![0, 2, 1, -1]` span the orthogonal
     complement of a $2$-dimensional subspace of $\ell_\infty^4$ satisfying both the
     Baronti–Papini bounds and the $\Delta^k_\ell$ criterion at $(k, \ell) = (0, 1)$, hence
     isometrically isomorphic to $\ell_\infty^2$ with $d(V, \ell_\infty^2) = 1$ and
     $\lambda(V) = 1$.
3. **Source discrepancy and guard counterexamples**:
   - `counterexample_deltaVec_missing_nondegeneracy` (`Codim_v3.tex`, lines 345--353):
     `f = ![0, 0, 1, 1, 1, 1]` and `g = ![0, 0, 0, 1, 3, 7]` in $\mathbb{R}^6$ are linearly
     independent and define a $4$-dimensional subspace $V \subseteq \ell_\infty^6$ satisfying
     $\max\{\|\Delta^0\|_1, \|\Delta^1\|_1\} \le 2|\Delta^0_1|$ trivially (both sides vanish), yet
     $V \not\cong \ell_\infty^4$, $d(V, \ell_\infty^4) > 1$, and $\lambda(V) > 1$.
   - `counterexample_laplace_ambient_index_sign` (`Codim_v3.tex`, line 455):
     for $N = 3, m = 2$, $F = [e_0, e_2]$ and $S = \{0, 2\}$ satisfy $\det(F_S) = 1 \ne 0$, yet the
     ambient-index Laplace formula with $(-1)^{k+j}$ (in either 0-based or 1-based indexing) gives
     $-1 \ne 1 = h(S)^2_2$, demonstrating the need for the positional index
     `rowIndexPos S hS k hk`.
   - `witness_n_zero_degenerate` (`Codim_v3.tex`, lines 474--486):
     for $N = 1, m = 1, n = 0$, $F = [1]$ cuts out $V = \{0\} \subseteq \ell_\infty^1$, where
     item `(i)` and $V \simeq_{\ell_i} \ell_\infty^0$ hold, yet $d(V, \ell_\infty^0) = 0$ and
     $\lambda(V) = 0$, explaining the `1 ≤ n` hypothesis in the 4-way TFAE statements.
   - `counterexample_det_totalization_guard` (`Codim_v3.tex`, lines 479--480):
     for `F = twoColMatrix errataDeltaVec₁ errataDeltaVec₂` and $S = \{0, 1\}$,
     $\det(F_S) = 0$ yields `‖h(S)^k‖₁ = 0 ≤ 2` for all $k \in S$ via Lean's `div_zero`, even
     though $V \not\cong \ell_\infty^4$, explaining why item `(i)` explicitly requires
     `(rowSubmatrix F S hS).det ≠ 0`.

## Main declarations

- `Papers.arxiv_2509_16807.witness_hyperplane_pos`
- `Papers.arxiv_2509_16807.witness_hyperplane_neg`
- `Papers.arxiv_2509_16807.witness_codimTwo_pos`
- `Papers.arxiv_2509_16807.counterexample_deltaVec_missing_nondegeneracy`
- `Papers.arxiv_2509_16807.counterexample_laplace_ambient_index_sign`
- `Papers.arxiv_2509_16807.witness_n_zero_degenerate`
- `Papers.arxiv_2509_16807.counterexample_det_totalization_guard`

## Source correspondence

- `Codim_v3.tex`:
  - Prelude $m = 1$ and $m = 2$ non-vacuity checks (lines 332--358):
    `witness_hyperplane_pos`, `witness_hyperplane_neg`, `witness_codimTwo_pos`.
  - Prelude $m = 2$ discrepancy (lines 345--353):
    `counterexample_deltaVec_missing_nondegeneracy`.
  - Main-result Laplace sign discrepancy (line 455):
    `counterexample_laplace_ambient_index_sign`.
  - Theorem 1 `1 ≤ n` and `det(F_S) ≠ 0` guard checks (lines 474--486):
    `witness_n_zero_degenerate`, `counterexample_det_totalization_guard`.

## Formalization Notes

See `Papers.arxiv_2509_16807.counterexample_deltaVec_missing_nondegeneracy`,
`Papers.arxiv_2509_16807.counterexample_laplace_ambient_index_sign`,
`Papers.arxiv_2509_16807.witness_n_zero_degenerate`, and
`Papers.arxiv_2509_16807.counterexample_det_totalization_guard`, together with
`README.md#formalization-notes`.
-/

public section

open Matrix NormedSpace TauCeti
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_16807

section HyperplaneWitnesses

/-- Positive hyperplane witness vector `![2, 1, 1] : Fin 3 → ℝ`. -/
@[expose] def witnessHyperplanePosVec : Fin 3 → ℝ := ![2, 1, 1]

/-- Definitional formula for `witnessHyperplanePosVec`. -/
theorem witnessHyperplanePosVec_def : witnessHyperplanePosVec = ![2, 1, 1] := rfl

private lemma witnessHyperplanePosVec_linf : linfNorm witnessHyperplanePosVec = 2 := by
  refine le_antisymm ?_ ?_
  · refine (linfNorm_le_iff (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> norm_num [witnessHyperplanePosVec_def]
  · simpa [witnessHyperplanePosVec_def] using abs_apply_le_linfNorm witnessHyperplanePosVec 0

/-- Positive intended-domain witness (`m = 1, N = 3, n = 2`): `V = {![2, 1, 1]}^\perp` in
`ℓ_∞^3` is `2`-dimensional (`Nontrivial`), satisfies `‖f‖₁ ≤ 2 * ‖f‖_∞`, and therefore
satisfies `V ≃ₗᵢ ℓ_∞^2`, `d(V, ℓ_∞^2) = 1`, and `λ(V) = 1`. -/
theorem witness_hyperplane_pos :
    let V := subspaceOfCols (colMatrix witnessHyperplanePosVec)
    witnessHyperplanePosVec ≠ 0 ∧
      l1Norm witnessHyperplanePosVec ≤ 2 * linfNorm witnessHyperplanePosVec ∧
      1 + Module.finrank ℝ V = 3 ∧
      Nontrivial V ∧
      Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) ∧
      TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) = 1 ∧
      NormedSpace.projectionConstant ℝ V = 1 := by
  dsimp only
  let V := subspaceOfCols (colMatrix witnessHyperplanePosVec)
  have hf_ne : witnessHyperplanePosVec ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [witnessHyperplanePosVec_def] at h
  have hl1 : l1Norm witnessHyperplanePosVec = 4 := by
    norm_num [l1Norm_def, Fin.sum_univ_three, witnessHyperplanePosVec_def]
  have hlinf : linfNorm witnessHyperplanePosVec = 2 := witnessHyperplanePosVec_linf
  have hbound : l1Norm witnessHyperplanePosVec ≤ 2 * linfNorm witnessHyperplanePosVec := by
    linarith
  have hli : LinearIndependent ℝ (fun j i ↦ colMatrix witnessHyperplanePosVec i j) :=
    (linearIndependent_colMatrix_iff witnessHyperplanePosVec).mpr hf_ne
  have hcodim : 1 + Module.finrank ℝ V = 3 := finrank_subspaceOfCols_add_eq hli
  have _ : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
  have hdim_pos : 0 < Module.finrank ℝ V := by omega
  have hnt : Nontrivial V := Module.finrank_pos_iff.mp hdim_pos
  have hf_mem : witnessHyperplanePosVec ∈ orthoComplement V := by
    rw [orthoComplement_subspaceOfCols_eq_span]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hiso : Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
    (hyperplane_isometricallyIsomorphic_linfty_iff V hcodim hf_mem hf_ne).mpr hbound
  have htfae := isometricallyIsomorphic_linfty_tfae (N := 3) (m := 1) (n := 2)
    (by decide) (by decide) V hcodim
  have hbm : TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) = 1 :=
    (htfae.out 2 3).mp hiso
  have hlam : NormedSpace.projectionConstant ℝ V = 1 :=
    (htfae.out 2 4).mp hiso
  exact ⟨hf_ne, hbound, hcodim, hnt, hiso, hbm, hlam⟩

/-- Negative hyperplane witness vector `![1, 1, 1] : Fin 3 → ℝ`. -/
@[expose] def witnessHyperplaneNegVec : Fin 3 → ℝ := ![1, 1, 1]

/-- Definitional formula for `witnessHyperplaneNegVec`. -/
theorem witnessHyperplaneNegVec_def : witnessHyperplaneNegVec = ![1, 1, 1] := rfl

private lemma witnessHyperplaneNegVec_linf : linfNorm witnessHyperplaneNegVec = 1 := by
  refine le_antisymm ?_ ?_
  · refine (linfNorm_le_iff (by norm_num)).mpr fun i ↦ ?_
    fin_cases i <;> norm_num [witnessHyperplaneNegVec_def]
  · simpa [witnessHyperplaneNegVec_def] using abs_apply_le_linfNorm witnessHyperplaneNegVec 0

/-- Negative intended-domain witness (`m = 1, N = 3, n = 2`): `V = {![1, 1, 1]}^\perp` in
`ℓ_∞^3` is `2`-dimensional (`Nontrivial`) with `‖f‖₁ = 3 > 2 = 2 * ‖f‖_∞`, so
`¬ Nonempty (V ≃ₗᵢ ℓ_∞^2)`, `1 < d(V, ℓ_∞^2)`, and `1 < λ(V)`. -/
theorem witness_hyperplane_neg :
    let V := subspaceOfCols (colMatrix witnessHyperplaneNegVec)
    witnessHyperplaneNegVec ≠ 0 ∧
      ¬ l1Norm witnessHyperplaneNegVec ≤ 2 * linfNorm witnessHyperplaneNegVec ∧
      1 + Module.finrank ℝ V = 3 ∧
      Nontrivial V ∧
      ¬ Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) ∧
      1 < TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) ∧
      1 < NormedSpace.projectionConstant ℝ V := by
  dsimp only
  let V := subspaceOfCols (colMatrix witnessHyperplaneNegVec)
  have hf_ne : witnessHyperplaneNegVec ≠ 0 := by
    intro h0
    have h := congrFun h0 0
    norm_num [witnessHyperplaneNegVec_def] at h
  have hl1 : l1Norm witnessHyperplaneNegVec = 3 := by
    norm_num [l1Norm_def, Fin.sum_univ_three, witnessHyperplaneNegVec_def]
  have hlinf : linfNorm witnessHyperplaneNegVec = 1 := witnessHyperplaneNegVec_linf
  have hnot_bound : ¬ l1Norm witnessHyperplaneNegVec ≤ 2 * linfNorm witnessHyperplaneNegVec := by
    linarith
  have hli : LinearIndependent ℝ (fun j i ↦ colMatrix witnessHyperplaneNegVec i j) :=
    (linearIndependent_colMatrix_iff witnessHyperplaneNegVec).mpr hf_ne
  have hcodim : 1 + Module.finrank ℝ V = 3 := finrank_subspaceOfCols_add_eq hli
  have _ : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
  have hdim_V : Module.finrank ℝ V = 2 := by omega
  have hdim_pos : 0 < Module.finrank ℝ V := by omega
  have hnt : Nontrivial V := Module.finrank_pos_iff.mp hdim_pos
  have hf_mem : witnessHyperplaneNegVec ∈ orthoComplement V := by
    rw [orthoComplement_subspaceOfCols_eq_span]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hnot_iso : ¬ Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) := by
    rw [hyperplane_isometricallyIsomorphic_linfty_iff V hcodim hf_mem hf_ne]
    exact hnot_bound
  have htfae := isometricallyIsomorphic_linfty_tfae (N := 3) (m := 1) (n := 2)
    (by decide) (by decide) V hcodim
  have hbm_ne : TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) ≠ 1 := by
    intro h1
    exact hnot_iso ((htfae.out 2 3).mpr h1)
  have _ : FiniteDimensional ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
    (PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toLinearEquiv.finiteDimensional
  have hdim_2 : Module.finrank ℝ (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) = 2 := by
    rw [(PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin 2 ↦ ℝ)).toLinearEquiv.finrank_eq,
      Module.finrank_fin_fun]
  have hcle : Nonempty (V ≃L[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr (hdim_V.trans hdim_2.symm)
  have hbm_gt : 1 < TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
    lt_of_le_of_ne (TauCeti.one_le_banachMazurDist hcle) hbm_ne.symm
  have hlam_ne : NormedSpace.projectionConstant ℝ V ≠ 1 := by
    intro h1
    exact hnot_iso ((htfae.out 2 4).mpr h1)
  have hlam_gt : 1 < NormedSpace.projectionConstant ℝ V :=
    lt_of_le_of_ne NormedSpace.one_le_projectionConstant hlam_ne.symm
  exact ⟨hf_ne, hnot_bound, hcodim, hnt, hnot_iso, hbm_gt, hlam_gt⟩

end HyperplaneWitnesses

section CodimensionTwoWitness

/-- First orthogonal complement vector `![2, 0, 1, 1] : Fin 4 → ℝ` for the positive `m = 2`
witness. -/
@[expose] def witnessCodimTwoPosVec₁ : Fin 4 → ℝ := ![2, 0, 1, 1]

/-- Second orthogonal complement vector `![0, 2, 1, -1] : Fin 4 → ℝ` for the positive `m = 2`
witness. -/
@[expose] def witnessCodimTwoPosVec₂ : Fin 4 → ℝ := ![0, 2, 1, -1]

/-- Definitional formula for `witnessCodimTwoPosVec₁`. -/
@[grind =]
theorem witnessCodimTwoPosVec₁_def : witnessCodimTwoPosVec₁ = ![2, 0, 1, 1] := rfl

/-- Definitional formula for `witnessCodimTwoPosVec₂`. -/
@[grind =]
theorem witnessCodimTwoPosVec₂_def : witnessCodimTwoPosVec₂ = ![0, 2, 1, -1] := rfl

/-- Positive intended-domain witness (`m = 2, N = 4, n = 2`):
`V = {![2, 0, 1, 1], ![0, 2, 1, -1]}^\perp` in `ℓ_∞^4` is `2`-dimensional (`Nontrivial`),
satisfies both the repaired `Δ^k_ℓ` criterion at `(0, 1)` and the Baronti–Papini bounds, and
satisfies `V ≃ₗᵢ ℓ_∞^2`, `d(V, ℓ_∞^2) = 1`, and `λ(V) = 1`. -/
theorem witness_codimTwo_pos :
    let V := subspaceOfCols (twoColMatrix witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂)
    LinearIndependent ℝ ![witnessCodimTwoPosVec₁, witnessCodimTwoPosVec₂] ∧
      2 + Module.finrank ℝ V = 4 ∧
      Nontrivial V ∧
      (0 : Fin 4) ≠ 1 ∧
      deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 0 1 ≠ 0 ∧
      max (l1Norm (deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 0))
          (l1Norm (deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 1)) ≤
        2 * |deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 0 1| ∧
      l1Norm witnessCodimTwoPosVec₁ ≤ 2 * |witnessCodimTwoPosVec₁ 0| ∧
      l1Norm witnessCodimTwoPosVec₂ ≤ 2 * |witnessCodimTwoPosVec₂ 1| ∧
      Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) ∧
      TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) = 1 ∧
      NormedSpace.projectionConstant ℝ V = 1 := by
  dsimp only
  let V := subspaceOfCols (twoColMatrix witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂)
  have hli : LinearIndependent ℝ ![witnessCodimTwoPosVec₁, witnessCodimTwoPosVec₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc0 := congrFun hc 0
    have hc1 := congrFun hc 1
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, witnessCodimTwoPosVec₁_def,
      witnessCodimTwoPosVec₂_def] at hc0 hc1
    norm_num at hc0 hc1
    have h0 : c 0 = 0 := by linarith
    have h1 : c 1 = 0 := by linarith
    fin_cases j <;> simp [h0, h1]
  have hli_cols : LinearIndependent ℝ
      (fun j i ↦ twoColMatrix witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ i j) :=
    (linearIndependent_twoColMatrix_iff _ _).mpr hli
  have hcodim : 2 + Module.finrank ℝ V = 4 := finrank_subspaceOfCols_add_eq hli_cols
  have _ : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
  have hdim_pos : 0 < Module.finrank ℝ V := by omega
  have hnt : Nontrivial V := Module.finrank_pos_iff.mp hdim_pos
  have hne01 : (0 : Fin 4) ≠ 1 := by decide
  have hd01 : deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 0 1 = 4 := by
    norm_num [deltaVec_apply, witnessCodimTwoPosVec₁_def, witnessCodimTwoPosVec₂_def]
  have hd01_ne : deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 0 1 ≠ 0 := by
    rw [hd01]
    norm_num
  have hdl0 : l1Norm (deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 0) = 8 := by
    norm_num [l1Norm_def, Fin.sum_univ_four, deltaVec_apply, witnessCodimTwoPosVec₁_def,
      witnessCodimTwoPosVec₂_def]
  have hdl1 : l1Norm (deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 1) = 8 := by
    norm_num [l1Norm_def, Fin.sum_univ_four, deltaVec_apply, witnessCodimTwoPosVec₁_def,
      witnessCodimTwoPosVec₂_def]
  have hmax :
      max (l1Norm (deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 0))
          (l1Norm (deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 1)) ≤
        2 * |deltaVec witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ 0 1| := by
    rw [hdl0, hdl1, hd01]
    norm_num
  have hbp1 : l1Norm witnessCodimTwoPosVec₁ ≤ 2 * |witnessCodimTwoPosVec₁ 0| := by
    norm_num [l1Norm_def, Fin.sum_univ_four, witnessCodimTwoPosVec₁_def]
  have hbp2 : l1Norm witnessCodimTwoPosVec₂ ≤ 2 * |witnessCodimTwoPosVec₂ 1| := by
    norm_num [l1Norm_def, Fin.sum_univ_four, witnessCodimTwoPosVec₂_def]
  have hiso : Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) :=
    (twoColMatrix_isometricallyIsomorphic_linfty_iff
      witnessCodimTwoPosVec₁ witnessCodimTwoPosVec₂ hli).mpr
      ⟨0, 1, hne01, hd01_ne, hmax⟩
  have htfae := isometricallyIsomorphic_linfty_tfae (N := 4) (m := 2) (n := 2)
    (by decide) (by decide) V hcodim
  have hbm : TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 2 ↦ ℝ)) = 1 :=
    (htfae.out 2 3).mp hiso
  have hlam : NormedSpace.projectionConstant ℝ V = 1 :=
    (htfae.out 2 4).mp hiso
  exact ⟨hli, hcodim, hnt, hne01, hd01_ne, hmax, hbp1, hbp2, hiso, hbm, hlam⟩

end CodimensionTwoWitness

section ErrataCounterexamples

/-- First vector `![0, 0, 1, 1, 1, 1] : Fin 6 → ℝ` of the minimal `m = 2` counterexample showing
that the `Δ^k_ℓ ≠ 0` nondegeneracy hypothesis cannot be omitted in `Codim_v3.tex:345--353`. -/
@[expose] def errataDeltaVec₁ : Fin 6 → ℝ := ![0, 0, 1, 1, 1, 1]

/-- Second vector `![0, 0, 0, 1, 3, 7] : Fin 6 → ℝ` of the minimal `m = 2` counterexample showing
that the `Δ^k_ℓ ≠ 0` nondegeneracy hypothesis cannot be omitted in `Codim_v3.tex:345--353`. -/
@[expose] def errataDeltaVec₂ : Fin 6 → ℝ := ![0, 0, 0, 1, 3, 7]

/-- Definitional formula for `errataDeltaVec₁`. -/
@[grind =]
theorem errataDeltaVec₁_def : errataDeltaVec₁ = ![0, 0, 1, 1, 1, 1] := rfl

/-- Definitional formula for `errataDeltaVec₂`. -/
@[grind =]
theorem errataDeltaVec₂_def : errataDeltaVec₂ = ![0, 0, 0, 1, 3, 7] := rfl

private lemma fin6_cases (x : Fin 6) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  fin_cases x <;> simp

/-- Counterexample to `Codim_v3.tex`, lines 345--353 (without `Δ^k_ℓ ≠ 0`):
for the `4`-dimensional subspace `V = {errataDeltaVec₁, errataDeltaVec₂}^\perp ⊆ ℓ_∞^6`,
`errataDeltaVec₁, errataDeltaVec₂ ∈ V^\perp` are linearly independent, and `(k, l) = (0, 1)` gives
`k ≠ l` and `max ‖Δ^0‖₁ ‖Δ^1‖₁ ≤ 2 |Δ^0_1|` (both equal `0`), yet `V ≇ ℓ_∞^4`,
`1 < d(V, ℓ_∞^4)`, and `1 < λ(V)`. -/
theorem counterexample_deltaVec_missing_nondegeneracy :
    let V := subspaceOfCols (twoColMatrix errataDeltaVec₁ errataDeltaVec₂)
    LinearIndependent ℝ ![errataDeltaVec₁, errataDeltaVec₂] ∧
      2 + Module.finrank ℝ V = 6 ∧
      Nontrivial V ∧
      errataDeltaVec₁ ∈ orthoComplement V ∧
      errataDeltaVec₂ ∈ orthoComplement V ∧
      (∃ k l : Fin 6, k ≠ l ∧
        max (l1Norm (deltaVec errataDeltaVec₁ errataDeltaVec₂ k))
            (l1Norm (deltaVec errataDeltaVec₁ errataDeltaVec₂ l)) ≤
          2 * |deltaVec errataDeltaVec₁ errataDeltaVec₂ k l|) ∧
      ¬ Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) ∧
      1 < TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) ∧
      1 < NormedSpace.projectionConstant ℝ V := by
  dsimp only
  let V := subspaceOfCols (twoColMatrix errataDeltaVec₁ errataDeltaVec₂)
  have hli : LinearIndependent ℝ ![errataDeltaVec₁, errataDeltaVec₂] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc2 := congrFun hc 2
    have hc3 := congrFun hc 3
    simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, errataDeltaVec₁_def,
      errataDeltaVec₂_def] at hc2 hc3
    norm_num at hc2 hc3
    have h0 : c 0 = 0 := by linarith
    have h1 : c 1 = 0 := by linarith
    fin_cases j <;> simp [h0, h1]
  have hli_cols :
      LinearIndependent ℝ (fun j i ↦ twoColMatrix errataDeltaVec₁ errataDeltaVec₂ i j) :=
    (linearIndependent_twoColMatrix_iff _ _).mpr hli
  have hcodim : 2 + Module.finrank ℝ V = 6 := finrank_subspaceOfCols_add_eq hli_cols
  have _ : FiniteDimensional ℝ V := Submodule.finiteDimensional_of_le (le_top : V ≤ ⊤)
  have hdim_V : Module.finrank ℝ V = 4 := by omega
  have hdim_pos : 0 < Module.finrank ℝ V := by omega
  have hnt : Nontrivial V := Module.finrank_pos_iff.mp hdim_pos
  have hmem1 : errataDeltaVec₁ ∈ orthoComplement V := by
    rw [orthoComplement_subspaceOfCols_eq_span, cols_twoColMatrix_eq]
    exact Submodule.subset_span ⟨0, rfl⟩
  have hmem2 : errataDeltaVec₂ ∈ orthoComplement V := by
    rw [orthoComplement_subspaceOfCols_eq_span, cols_twoColMatrix_eq]
    exact Submodule.subset_span ⟨1, rfl⟩
  have hnaive : ∃ k l : Fin 6, k ≠ l ∧
      max (l1Norm (deltaVec errataDeltaVec₁ errataDeltaVec₂ k))
          (l1Norm (deltaVec errataDeltaVec₁ errataDeltaVec₂ l)) ≤
        2 * |deltaVec errataDeltaVec₁ errataDeltaVec₂ k l| := by
    refine ⟨0, 1, by decide, ?_⟩
    norm_num [l1Norm_def, Fin.sum_univ_six, deltaVec_apply, errataDeltaVec₁_def,
      errataDeltaVec₂_def]
  have hl2 : l1Norm (deltaVec errataDeltaVec₁ errataDeltaVec₂ 2) = 11 := by
    norm_num [l1Norm_def, Fin.sum_univ_six, deltaVec_apply, errataDeltaVec₁_def,
      errataDeltaVec₂_def]
  have hl3 : l1Norm (deltaVec errataDeltaVec₁ errataDeltaVec₂ 3) = 9 := by
    norm_num [l1Norm_def, Fin.sum_univ_six, deltaVec_apply, errataDeltaVec₁_def,
      errataDeltaVec₂_def]
  have hl4 : l1Norm (deltaVec errataDeltaVec₁ errataDeltaVec₂ 4) = 9 := by
    norm_num [l1Norm_def, Fin.sum_univ_six, deltaVec_apply, errataDeltaVec₁_def,
      errataDeltaVec₂_def]
  have hl5 : l1Norm (deltaVec errataDeltaVec₁ errataDeltaVec₂ 5) = 17 := by
    norm_num [l1Norm_def, Fin.sum_univ_six, deltaVec_apply, errataDeltaVec₁_def,
      errataDeltaVec₂_def]
  have hnot_repaired : ¬ ∃ k l : Fin 6, k ≠ l ∧
      deltaVec errataDeltaVec₁ errataDeltaVec₂ k l ≠ 0 ∧
      max (l1Norm (deltaVec errataDeltaVec₁ errataDeltaVec₂ k))
          (l1Norm (deltaVec errataDeltaVec₁ errataDeltaVec₂ l)) ≤
        2 * |deltaVec errataDeltaVec₁ errataDeltaVec₂ k l| := by
    rintro ⟨k, l, hkl, hne, hmax⟩
    rcases fin6_cases k with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases fin6_cases l with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first
      | exact hkl rfl
      | (apply hne; norm_num [deltaVec_apply, errataDeltaVec₁_def, errataDeltaVec₂_def]; done)
      | (simp only [hl2, hl3, hl4, hl5, max_le_iff] at hmax
         rcases hmax with ⟨hmax1, hmax2⟩
         first
         | (norm_num [deltaVec_apply, errataDeltaVec₁_def, errataDeltaVec₂_def] at hmax1; done)
         | norm_num [deltaVec_apply, errataDeltaVec₁_def, errataDeltaVec₂_def] at hmax2)
  have hnot_iso : ¬ Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) := by
    rw [twoColMatrix_isometricallyIsomorphic_linfty_iff errataDeltaVec₁ errataDeltaVec₂ hli]
    exact hnot_repaired
  have htfae := isometricallyIsomorphic_linfty_tfae (N := 6) (m := 2) (n := 4)
    (by decide) (by decide) V hcodim
  have hbm_ne : TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) ≠ 1 := by
    intro h1
    exact hnot_iso ((htfae.out 2 3).mpr h1)
  have _ : FiniteDimensional ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) :=
    (PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin 4 ↦ ℝ)).symm.toLinearEquiv.finiteDimensional
  have hdim_4 : Module.finrank ℝ (PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) = 4 := by
    rw [(PiLp.continuousLinearEquiv ∞ ℝ (fun _ : Fin 4 ↦ ℝ)).toLinearEquiv.finrank_eq,
      Module.finrank_fin_fun]
  have hcle : Nonempty (V ≃L[ℝ] PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_iff_finrank_eq.mpr (hdim_V.trans hdim_4.symm)
  have hbm_gt : 1 < TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) :=
    lt_of_le_of_ne (TauCeti.one_le_banachMazurDist hcle) hbm_ne.symm
  have hlam_ne : NormedSpace.projectionConstant ℝ V ≠ 1 := by
    intro h1
    exact hnot_iso ((htfae.out 2 4).mpr h1)
  have hlam_gt : 1 < NormedSpace.projectionConstant ℝ V :=
    lt_of_le_of_ne NormedSpace.one_le_projectionConstant hlam_ne.symm
  exact ⟨hli, hcodim, hnt, hmem1, hmem2, hnaive, hnot_iso, hbm_gt, hlam_gt⟩

/-- The `3 × 2` matrix `[e_0, e_2]` exhibiting the sign mismatch of the ambient-index Laplace
formula on `Codim_v3.tex`, line 455. -/
@[expose] def errataLaplaceMatrix : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

/-- Definitional formula for `errataLaplaceMatrix`. -/
theorem errataLaplaceMatrix_def :
    errataLaplaceMatrix = Matrix.of fun (i : Fin 3) (j : Fin 2) ↦
      match i, j with
      | 0, 0 => 1
      | 2, 1 => 1
      | _, _ => 0 := rfl

@[simp]
theorem errataLaplaceMatrix_apply (i : Fin 3) (j : Fin 2) :
    errataLaplaceMatrix i j =
      match i, j with
      | 0, 0 => 1
      | 2, 1 => 1
      | _, _ => 0 := rfl

/-- The `2`-element subset `{0, 2} ⊆ Fin 3` for the Laplace sign counterexample. -/
@[expose] def errataLaplaceSet : Finset (Fin 3) := {0, 2}

/-- Cardinality of `errataLaplaceSet`. -/
theorem errataLaplaceSet_card : errataLaplaceSet.card = 2 := by decide

private lemma errataLaplaceSet_orderEmb_zero :
    errataLaplaceSet.orderEmbOfFin errataLaplaceSet_card 0 = 0 := by
  have hmem0 := errataLaplaceSet.orderEmbOfFin_mem errataLaplaceSet_card 0
  have hmem1 := errataLaplaceSet.orderEmbOfFin_mem errataLaplaceSet_card 1
  have hlt := (errataLaplaceSet.orderEmbOfFin errataLaplaceSet_card).strictMono
    (by decide : (0 : Fin 2) < 1)
  have hy : ∀ y ∈ errataLaplaceSet, y = 0 ∨ y = 2 := by decide
  rcases hy _ hmem0 with h0 | h0
  · exact h0
  · rcases hy _ hmem1 with h1 | h1 <;> rw [h0, h1] at hlt <;> exact absurd hlt (by decide)

private lemma errataLaplaceSet_orderEmb_one :
    errataLaplaceSet.orderEmbOfFin errataLaplaceSet_card 1 = 2 := by
  have hmem1 := errataLaplaceSet.orderEmbOfFin_mem errataLaplaceSet_card 1
  have hlt := (errataLaplaceSet.orderEmbOfFin errataLaplaceSet_card).strictMono
    (by decide : (0 : Fin 2) < 1)
  rw [errataLaplaceSet_orderEmb_zero] at hlt
  have hy : ∀ y ∈ errataLaplaceSet, y = 0 ∨ y = 2 := by decide
  rcases hy _ hmem1 with h1 | h1
  · rw [h1] at hlt
    exact absurd hlt (by decide)
  · exact h1

/-- Counterexample to `Codim_v3.tex`, line 455 (`(-1)^{k+j}` ambient-index Laplace sign):
for `F = errataLaplaceMatrix = [e_0, e_2]` and `S = {0, 2}`, the minor `F_S = I_2` has
`det(F_S) = 1 ≠ 0` and `h(S)^2_2 = 1`, whereas the ambient-index Laplace expression (whether
computed with 0-based `(-1)^{2+j}` or 1-based `(-1)^{(2+1)+(j+1)}`) evaluates to `-1 ≠ 1`. -/
theorem counterexample_laplace_ambient_index_sign :
    LinearIndependent ℝ (fun j i ↦ errataLaplaceMatrix i j) ∧
      (rowSubmatrix errataLaplaceMatrix errataLaplaceSet errataLaplaceSet_card).det = 1 ∧
      intrinsicBasisVec errataLaplaceMatrix errataLaplaceSet errataLaplaceSet_card 2 2 = 1 ∧
      ((rowSubmatrix errataLaplaceMatrix errataLaplaceSet errataLaplaceSet_card).det)⁻¹ *
        ∑ j : Fin 2, (-1 : ℝ) ^ (((2 : Fin 3) : ℕ) + (j : ℕ)) *
          errataLaplaceMatrix 2 j *
          (errataLaplaceMatrix.submatrix
            ((errataLaplaceSet.erase 2).orderEmbOfFin (by decide))
            ((Finset.univ.erase j).orderEmbOfFin (k := 1)
              (by simp [Finset.card_erase_of_mem]))).det = -1 ∧
      ((rowSubmatrix errataLaplaceMatrix errataLaplaceSet errataLaplaceSet_card).det)⁻¹ *
        ∑ j : Fin 2, (-1 : ℝ) ^ ((((2 : Fin 3) : ℕ) + 1) + ((j : ℕ) + 1)) *
          errataLaplaceMatrix 2 j *
          (errataLaplaceMatrix.submatrix
            ((errataLaplaceSet.erase 2).orderEmbOfFin (by decide))
            ((Finset.univ.erase j).orderEmbOfFin (k := 1)
              (by simp [Finset.card_erase_of_mem]))).det = -1 := by
  have hdet :
      (rowSubmatrix errataLaplaceMatrix errataLaplaceSet errataLaplaceSet_card).det = 1 := by
    simp only [Matrix.det_fin_two, rowSubmatrix_apply, errataLaplaceSet_orderEmb_zero,
      errataLaplaceSet_orderEmb_one, errataLaplaceMatrix_apply]
    norm_num
  have hli : LinearIndependent ℝ (fun j i ↦ errataLaplaceMatrix i j) :=
    linearIndependent_cols_of_det_rowSubmatrix_ne_zero (by rw [hdet]; norm_num)
  have hk2 : (2 : Fin 3) ∈ errataLaplaceSet := by decide
  have hval :
      intrinsicBasisVec errataLaplaceMatrix errataLaplaceSet errataLaplaceSet_card 2 2 = 1 := by
    rw [intrinsicBasisVec_apply_mem_eq_ite errataLaplaceMatrix errataLaplaceSet
      errataLaplaceSet_card (by rw [hdet]; norm_num) hk2 hk2]
    simp
  have hSk : (errataLaplaceSet.erase (2 : Fin 3)).card = 1 := by decide
  have he_row : (errataLaplaceSet.erase 2).orderEmbOfFin hSk 0 = 0 := by
    have hall : ∀ y ∈ errataLaplaceSet.erase (2 : Fin 3), y = 0 := by decide
    exact hall _ ((errataLaplaceSet.erase 2).orderEmbOfFin_mem hSk 0)
  have hSc1 : (Finset.univ.erase (1 : Fin 2)).card = 1 := by decide
  have he_col1 : (Finset.univ.erase (1 : Fin 2)).orderEmbOfFin hSc1 0 = 0 := by
    have hall : ∀ y ∈ Finset.univ.erase (1 : Fin 2), y = 0 := by decide
    exact hall _ ((Finset.univ.erase (1 : Fin 2)).orderEmbOfFin_mem hSc1 0)
  have h0based :
      ((rowSubmatrix errataLaplaceMatrix errataLaplaceSet errataLaplaceSet_card).det)⁻¹ *
        ∑ j : Fin 2, (-1 : ℝ) ^ (((2 : Fin 3) : ℕ) + (j : ℕ)) *
          errataLaplaceMatrix 2 j *
          (errataLaplaceMatrix.submatrix
            ((errataLaplaceSet.erase 2).orderEmbOfFin (by decide))
            ((Finset.univ.erase j).orderEmbOfFin (k := 1)
              (by simp [Finset.card_erase_of_mem]))).det = -1 := by
    rw [hdet, inv_one, one_mul, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Matrix.det_fin_one, Matrix.submatrix_apply, he_row,
      he_col1, errataLaplaceMatrix_apply]
    norm_num
  have h1based :
      ((rowSubmatrix errataLaplaceMatrix errataLaplaceSet errataLaplaceSet_card).det)⁻¹ *
        ∑ j : Fin 2, (-1 : ℝ) ^ ((((2 : Fin 3) : ℕ) + 1) + ((j : ℕ) + 1)) *
          errataLaplaceMatrix 2 j *
          (errataLaplaceMatrix.submatrix
            ((errataLaplaceSet.erase 2).orderEmbOfFin (by decide))
            ((Finset.univ.erase j).orderEmbOfFin (k := 1)
              (by simp [Finset.card_erase_of_mem]))).det = -1 := by
    rw [hdet, inv_one, one_mul, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Matrix.det_fin_one, Matrix.submatrix_apply, he_row,
      he_col1, errataLaplaceMatrix_apply]
    norm_num
  exact ⟨hli, hdet, hval, h0based, h1based⟩

/-- Degenerate `n = 0` boundary witness (`Codim_v3.tex`, lines 474--486): for `N = 1, m = 1, n = 0`,
`F = colMatrix ![1]` cuts out `V = {0} ⊆ ℓ_∞^1`. Item `(i)` and `V ≃ₗᵢ ℓ_∞^0` hold, while
`d(V, ℓ_∞^0) = 0 ≠ 1` and `λ(V) = 0 ≠ 1`, confirming that `1 ≤ n` cannot be omitted from the
4-way TFAE statements `isometricallyIsomorphic_linfty_tfae_of_cols` and
`isometricallyIsomorphic_linfty_tfae`. -/
theorem witness_n_zero_degenerate :
    let F := colMatrix (![1] : Fin 1 → ℝ)
    let V := subspaceOfCols F
    let S : Finset (Fin 1) := {0}
    let hS : S.card = 1 := Finset.card_singleton 0
    Subsingleton V ∧
      Module.finrank ℝ V = 0 ∧
      (rowSubmatrix F S hS).det ≠ 0 ∧
      (∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2) ∧
      Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 0 ↦ ℝ)) ∧
      TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 0 ↦ ℝ)) = 0 ∧
      NormedSpace.projectionConstant ℝ V = 0 := by
  dsimp only
  let F := colMatrix (![1] : Fin 1 → ℝ)
  let V := subspaceOfCols F
  let S : Finset (Fin 1) := {0}
  have hS : S.card = 1 := Finset.card_singleton 0
  have hli : LinearIndependent ℝ (fun j i ↦ F i j) :=
    (linearIndependent_colMatrix_iff (![1] : Fin 1 → ℝ)).mpr (by
      intro h0
      have := congrFun h0 0
      norm_num at this)
  have hcodim : 1 + Module.finrank ℝ V = 1 := finrank_subspaceOfCols_add_eq hli
  have hdim : Module.finrank ℝ V = 0 := by omega
  have hsub : Subsingleton V := Module.finrank_zero_iff.mp hdim
  have hdet : (rowSubmatrix F S hS).det ≠ 0 := by
    have h0 : S.orderEmbOfFin hS 0 = 0 := by
      exact Finset.mem_singleton.mp (S.orderEmbOfFin_mem hS 0)
    rw [Matrix.det_fin_one, rowSubmatrix_apply, h0]
    dsimp only [F]
    rw [colMatrix_apply]
    norm_num
  have hnorm : ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2 := by
    intro k hk
    obtain rfl : k = 0 := Finset.mem_singleton.mp hk
    rw [intrinsicBasisVec_colMatrix]
    norm_num [l1Norm_def]
  have hiso : Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 0 ↦ ℝ)) :=
    ⟨{ toFun := fun _ ↦ 0
       invFun := fun _ ↦ 0
       map_add' := fun _ _ ↦ (add_zero 0).symm
       map_smul' := fun _ _ ↦ (smul_zero _).symm
       left_inv := fun _ ↦ Subsingleton.elim _ _
       right_inv := fun _ ↦ Subsingleton.elim _ _
       norm_map' := fun v ↦ by
         rw [Subsingleton.elim v 0]
         simp }⟩
  let T : V ≃L[ℝ] PiLp ∞ (fun _ : Fin 0 ↦ ℝ) := hiso.some.toContinuousLinearEquiv
  have hT0 : (T : V →L[ℝ] PiLp ∞ (fun _ : Fin 0 ↦ ℝ)) = 0 := by
    ext v
    simp [Subsingleton.elim v 0]
  have hbm_le : TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 0 ↦ ℝ)) ≤ 0 := by
    calc TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 0 ↦ ℝ))
        ≤ ‖(T : V →L[ℝ] PiLp ∞ (fun _ : Fin 0 ↦ ℝ))‖ *
            ‖(T.symm : PiLp ∞ (fun _ : Fin 0 ↦ ℝ) →L[ℝ] V)‖ :=
          TauCeti.banachMazurDist_le T
      _ = 0 := by rw [hT0, norm_zero, zero_mul]
  have hbm0 : TauCeti.banachMazurDist ℝ V (PiLp ∞ (fun _ : Fin 0 ↦ ℝ)) = 0 :=
    le_antisymm hbm_le TauCeti.banachMazurDist_nonneg
  have hlam0 : NormedSpace.projectionConstant ℝ V = 0 :=
    NormedSpace.projectionConstant_subsingleton (𝕜 := ℝ) (E := V)
  exact ⟨hsub, hdim, hdet, hnorm, hiso, hbm0, hlam0⟩

/-- Totalization guard witness for `(rowSubmatrix F S hS).det ≠ 0` in item `(i)` of Theorem 1
(`Codim_v3.tex`, lines 479--480): for `F = twoColMatrix errataDeltaVec₁ errataDeltaVec₂` and
`S = {0, 1}`, `det(F_S) = 0` causes `intrinsicBasisVec F S hS k = 0` by `div_zero`, so
`∀ k ∈ S, ‖h(S)^k‖₁ ≤ 2` holds vacuously even though `V ≇ ℓ_∞^4`. -/
theorem counterexample_det_totalization_guard :
    let F := twoColMatrix errataDeltaVec₁ errataDeltaVec₂
    let V := subspaceOfCols F
    let S : Finset (Fin 6) := {0, 1}
    let hS : S.card = 2 := by decide
    LinearIndependent ℝ (fun j i ↦ F i j) ∧
      (rowSubmatrix F S hS).det = 0 ∧
      (∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2) ∧
      ¬ Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin 4 ↦ ℝ)) := by
  dsimp only
  let F := twoColMatrix errataDeltaVec₁ errataDeltaVec₂
  let V := subspaceOfCols F
  let S : Finset (Fin 6) := {0, 1}
  have hS : S.card = 2 := by decide
  obtain ⟨hli_pair, -, -, -, -, -, hnot_iso, -, -⟩ := counterexample_deltaVec_missing_nondegeneracy
  have hli : LinearIndependent ℝ (fun j i ↦ F i j) :=
    (linearIndependent_twoColMatrix_iff _ _).mpr hli_pair
  have hdet0 : (rowSubmatrix F S hS).det = 0 := by
    have hdet_eq := det_rowSubmatrix_twoColMatrix_pair errataDeltaVec₁ errataDeltaVec₂
      (by decide : (0 : Fin 6) ≠ 1) hS
    simpa [F, S, deltaVec_apply, errataDeltaVec₁_def, errataDeltaVec₂_def] using hdet_eq
  have hnorm : ∀ k ∈ S, l1Norm (intrinsicBasisVec F S hS k) ≤ 2 := by
    intro k hk
    have hvec0 : intrinsicBasisVec F S hS k = 0 := by
      ext i
      rw [intrinsicBasisVec_apply F S hS hk i, hdet0, div_zero, Pi.zero_apply]
    rw [hvec0, l1Norm_zero]
    norm_num
  exact ⟨hli, hdet0, hnorm, hnot_iso⟩

end ErrataCounterexamples

end Papers.arxiv_2509_16807
