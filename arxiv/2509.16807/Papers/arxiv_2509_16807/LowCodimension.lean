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

public import Papers.arxiv_2509_16807.MainResults

/-!
# Low-Codimension Characterizations ($m = 1$ and $m = 2$)

This module specializes the main characterization in `Papers.arxiv_2509_16807.MainResults` to
codimensions $m = 1$ and $m = 2$, formalizing the results of the Prelude and `The main result`
sections of B. Deręgowska, S. Foucart, and B. Lewandowska,
*"When is a subspace of $\ell_\infty^N$ isometrically isomorphic to $\ell_\infty^n$?"*
(`arXiv:2509.16807`, `Codim_v3.tex`, lines 332--358 and 457--459):

- **Codimension $m = 1$ (`colMatrix`,
  `subspaceOfCols_colMatrix_isometricallyIsomorphic_linfty_iff`,
  `hyperplane_isometricallyIsomorphic_linfty_iff`)**: for any nonzero $f \in \mathbb{R}^N$, the
  hyperplane $V = \{f\}^\perp \subseteq \ell_\infty^N$ is isometrically isomorphic to
  $\ell_\infty^{N-1}$ if and only if $\|f\|_1 \le 2 \|f\|_\infty$.
- **Codimension $m = 2$ intrinsic vectors (`twoColMatrix`, `deltaVec`,
  `deltaVec_linear_comb_eq_det_mul`, `intrinsicBasisVec_twoColMatrix_eq_deltaVec_div`): defining
  $\Delta^k = f_k g - g_k f$, we prove $h(S)^k = \Delta^\ell / \Delta^\ell_k$ for $S = \{k, \ell\}$
  ($k \ne \ell$) as well as change-of-basis scaling $\Delta'^k = \det(M)\,\Delta^k$.
- **Codimension $m = 2$ characterizations (`twoColMatrix_isometricallyIsomorphic_linfty_iff`,
  `isometricallyIsomorphic_linfty_fin_two_iff`, `deltaVec_condition_basis_independent`,
  `isometricallyIsomorphic_linfty_fin_two_baronti_papini`)**: the repaired $\Delta^k_\ell$
  criterion requiring $\Delta^k_\ell \ne 0$, its invariance under basis changes of $V^\perp$, and
  an elementary direct proof of the unconditional Baronti–Papini characterization.

## Main declarations

- `Papers.arxiv_2509_16807.colMatrix`
- `Papers.arxiv_2509_16807.subspaceOfCols_colMatrix_isometricallyIsomorphic_linfty_iff`
- `Papers.arxiv_2509_16807.hyperplane_isometricallyIsomorphic_linfty_iff`
- `Papers.arxiv_2509_16807.twoColMatrix`, `Papers.arxiv_2509_16807.deltaVec`
- `Papers.arxiv_2509_16807.deltaVec_linear_comb_eq_det_mul`
- `Papers.arxiv_2509_16807.intrinsicBasisVec_twoColMatrix_eq_deltaVec_div`
- `Papers.arxiv_2509_16807.twoColMatrix_isometricallyIsomorphic_linfty_iff`
- `Papers.arxiv_2509_16807.isometricallyIsomorphic_linfty_fin_two_iff`
- `Papers.arxiv_2509_16807.deltaVec_condition_basis_independent`
- `Papers.arxiv_2509_16807.isometricallyIsomorphic_linfty_fin_two_baronti_papini`

## Source correspondence

- `Codim_v3.tex`:
  - Prelude $m = 1$ (lines 332--335):
    `subspaceOfCols_colMatrix_isometricallyIsomorphic_linfty_iff`,
    `hyperplane_isometricallyIsomorphic_linfty_iff`.
  - Prelude $m = 2$ Baronti–Papini (lines 340--342):
    `isometricallyIsomorphic_linfty_fin_two_baronti_papini`.
  - Prelude $m = 2$ $\Delta^k$ condition and basis independence (lines 345--358): `deltaVec`,
    `deltaVec_linear_comb_eq_det_mul`, `twoColMatrix_isometricallyIsomorphic_linfty_iff`,
    `isometricallyIsomorphic_linfty_fin_two_iff`, `deltaVec_condition_basis_independent`.
  - Main-result $m = 2$ specialization $h(S)^k = \Delta^\ell / \Delta^\ell_k$ (lines 457--459):
    `intrinsicBasisVec_twoColMatrix_eq_deltaVec_div`.

## Formalization Notes

- `Codim_v3.tex`, lines 345--353: the stated equivalence for $m = 2$ omits the nondegeneracy
  condition $\Delta^k_\ell \ne 0$ (equivalently $\det(F_{\{k, \ell\}}) \ne 0$). Without
  $\Delta^k_\ell \ne 0$, any pair of indices $(k, \ell)$ where $f_k = g_k = f_\ell = g_\ell = 0$
  satisfies $\Delta^k = \Delta^\ell = 0$ and hence $\max\{\|\Delta^k\|_1, \|\Delta^\ell\|_1\}
  \le 2|\Delta^k_\ell|$ trivially even when $V \not\cong \ell_\infty^{N-2}$ (counterexample in
  `Papers.arxiv_2509_16807.Witnesses`). The repaired statements
  `twoColMatrix_isometricallyIsomorphic_linfty_iff` and
  `isometricallyIsomorphic_linfty_fin_two_iff` explicitly require `deltaVec f g k l ≠ 0`.
-/

public section

open Matrix
open scoped BigOperators ENNReal

namespace Papers.arxiv_2509_16807

/-! ### 1. Hyperplanes in $\ell_\infty^N$ ($m = 1$) -/

section CodimensionOne

/-- The `N × 1` column matrix whose single column is `f : Fin N → ℝ`. -/
@[expose] def colMatrix {N : ℕ} (f : Fin N → ℝ) : Matrix (Fin N) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ f i

/-- Definitional formula for `colMatrix`. -/
theorem colMatrix_def {N : ℕ} (f : Fin N → ℝ) :
    colMatrix f = Matrix.of fun i _ ↦ f i := rfl

@[simp, grind =]
theorem colMatrix_apply {N : ℕ} (f : Fin N → ℝ) (i : Fin N) (j : Fin 1) :
    colMatrix f i j = f i := rfl

/-- The single column of `colMatrix f` is linearly independent iff `f ≠ 0`. -/
theorem linearIndependent_colMatrix_iff {N : ℕ} (f : Fin N → ℝ) :
    LinearIndependent ℝ (fun j i ↦ colMatrix f i j) ↔ f ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h h0
    have h1 := h (fun _ ↦ 1) (by ext i; simp [colMatrix_apply, h0]) 0
    exact one_ne_zero h1
  · intro hf c hc j
    fin_cases j
    simp only [Fin.sum_univ_one, colMatrix_apply] at hc
    exact (smul_eq_zero.mp hc).resolve_right hf

/-- Membership in `subspaceOfCols (colMatrix f)` is orthogonality to `f`. -/
@[grind =]
theorem mem_subspaceOfCols_colMatrix_iff {N : ℕ} (f : Fin N → ℝ)
    (x : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    x ∈ subspaceOfCols (colMatrix f) ↔ f ⬝ᵥ x.ofLp = 0 := by
  rw [mem_subspaceOfCols_iff]
  constructor
  · intro h
    simpa [colMatrix_apply] using h 0
  · intro h j
    fin_cases j
    simpa [colMatrix_apply] using h

/-- For a singleton `S = {k}`, the unique intrinsic basis vector for `colMatrix f` is
`(f k)⁻¹ • f`. -/
theorem intrinsicBasisVec_colMatrix {N : ℕ} (f : Fin N → ℝ) (k : Fin N) :
    intrinsicBasisVec (colMatrix f) {k} (Finset.card_singleton k) k = (f k)⁻¹ • f := by
  ext i
  have hk : k ∈ ({k} : Finset (Fin N)) := Finset.mem_singleton_self k
  have hk_emb : ({k} : Finset (Fin N)).orderEmbOfFin (Finset.card_singleton k) 0 = k :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {k} (Finset.card_singleton k) 0)
  have hpos : rowIndexPos ({k} : Finset (Fin N)) (Finset.card_singleton k) k hk = 0 :=
    Fin.eq_zero _
  have hdet_sub : (rowSubmatrix (colMatrix f) {k} (Finset.card_singleton k)).det = f k := by
    rw [Matrix.det_fin_one, rowSubmatrix_apply, hk_emb, colMatrix_apply]
  have hdet_upd :
      ((rowSubmatrix (colMatrix f) {k} (Finset.card_singleton k)).updateRow 0
        (colMatrix f i)).det = f i := by
    rw [Matrix.det_fin_one, Matrix.updateRow_self, colMatrix_apply]
  rw [intrinsicBasisVec_apply (colMatrix f) {k} (Finset.card_singleton k) hk i, hpos, hdet_sub,
    hdet_upd, div_eq_inv_mul, Pi.smul_apply, smul_eq_mul]

/-- Hyperplane characterization (`Codim_v3.tex`, lines 332--335): for any nonzero
`f : Fin N → ℝ`, `subspaceOfCols (colMatrix f)` is isometrically isomorphic to `ℓ_∞^{N - 1}`
if and only if `‖f‖₁ ≤ 2 * ‖f‖_∞`. -/
theorem subspaceOfCols_colMatrix_isometricallyIsomorphic_linfty_iff {N : ℕ} (f : Fin N → ℝ)
    (hf : f ≠ 0) :
    Nonempty (subspaceOfCols (colMatrix f) ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin (N - 1) ↦ ℝ)) ↔
      l1Norm f ≤ 2 * linfNorm f := by
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    exact hf (Subsingleton.elim _ _)
  have hli := (linearIndependent_colMatrix_iff f).mpr hf
  rw [isometricallyIsomorphic_linfty_iff_of_cols (N := N) (m := 1) (n := N - 1) (by omega)
    (colMatrix f) hli]
  constructor
  · rintro ⟨S, hS, hdet, hnorm⟩
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hS
    have hk : k ∈ ({k} : Finset (Fin N)) := Finset.mem_singleton_self k
    have hk_emb : ({k} : Finset (Fin N)).orderEmbOfFin hS 0 = k :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {k} hS 0)
    have hfk : f k ≠ 0 := by
      rwa [Matrix.det_fin_one, rowSubmatrix_apply, hk_emb, colMatrix_apply] at hdet
    have hvec : intrinsicBasisVec (colMatrix f) {k} hS k = (f k)⁻¹ • f :=
      intrinsicBasisVec_colMatrix f k
    have h1 : l1Norm ((f k)⁻¹ • f) ≤ 2 := by
      simpa [hvec] using hnorm k hk
    rw [l1Norm_smul, abs_inv] at h1
    have hpos : 0 < |f k| := abs_pos.mpr hfk
    have hl1_le : l1Norm f ≤ 2 * |f k| := by
      calc l1Norm f = |f k| * (|f k|⁻¹ * l1Norm f) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        _ ≤ |f k| * 2 := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = 2 * |f k| := mul_comm _ _
    exact hl1_le.trans (mul_le_mul_of_nonneg_left (abs_apply_le_linfNorm f k) (by norm_num))
  · intro hbound
    have hneN : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
    obtain ⟨k, -, hk_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin N ↦ |f i|) Finset.univ_nonempty
    have hlinf_eq : linfNorm f = |f k| := by
      refine le_antisymm ?_ (abs_apply_le_linfNorm f k)
      exact (linfNorm_le_iff (abs_nonneg _)).mpr fun i ↦ hk_max i (Finset.mem_univ i)
    have hfk : f k ≠ 0 := by
      intro h0
      rw [h0, abs_zero, linfNorm_eq_zero_iff] at hlinf_eq
      exact hf hlinf_eq
    have hk_emb : ({k} : Finset (Fin N)).orderEmbOfFin (Finset.card_singleton k) 0 = k :=
      Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {k} (Finset.card_singleton k) 0)
    refine ⟨{k}, Finset.card_singleton k, ?_, fun x hx ↦ ?_⟩
    · rw [Matrix.det_fin_one, rowSubmatrix_apply, hk_emb, colMatrix_apply]
      exact hfk
    · rw [Finset.mem_singleton.mp hx, intrinsicBasisVec_colMatrix, l1Norm_smul, abs_inv,
        ← hlinf_eq]
      have hpos : 0 < linfNorm f := by
        rw [hlinf_eq]
        exact abs_pos.mpr hfk
      calc (linfNorm f)⁻¹ * l1Norm f ≤ (linfNorm f)⁻¹ * (2 * linfNorm f) :=
            mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hpos.le)
        _ = 2 := by field_simp [hpos.ne']

/-- Hyperplane characterization (`Codim_v3.tex`, lines 332--335) for any `1`-codimensional
subspace `V ⊆ ℓ_∞^N` and any nonzero `f ∈ V^\perp`. -/
theorem hyperplane_isometricallyIsomorphic_linfty_iff {N : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hcodim : 1 + Module.finrank ℝ V = N)
    {f : Fin N → ℝ} (hf_mem : f ∈ orthoComplement V) (hf_ne : f ≠ 0) :
    Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin (N - 1) ↦ ℝ)) ↔ l1Norm f ≤ 2 * linfNorm f := by
  have hli : LinearIndependent ℝ (fun j i ↦ colMatrix f i j) :=
    (linearIndependent_colMatrix_iff f).mpr hf_ne
  have hle : Submodule.span ℝ (Set.range fun j i ↦ colMatrix f i j) ≤ orthoComplement V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    exact hf_mem
  have hdim_sum := finrank_orthoComplement_add_finrank V
  have hdim_orth : Module.finrank ℝ (orthoComplement V) = 1 := by omega
  have hdim_span :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j i ↦ colMatrix f i j)) = 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hspan : Submodule.span ℝ (Set.range fun j i ↦ colMatrix f i j) = orthoComplement V :=
    Submodule.eq_of_le_of_finrank_eq hle (hdim_span.trans hdim_orth.symm)
  have hV : subspaceOfCols (colMatrix f) = V := subspaceOfCols_eq_of_span_cols hspan
  rw [← hV]
  exact subspaceOfCols_colMatrix_isometricallyIsomorphic_linfty_iff f hf_ne

end CodimensionOne

/-! ### 2. Codimension $m = 2$: $\Delta^k$ vectors and intrinsic basis formula -/

section CodimensionTwoAlgebra

/-- The `N × 2` matrix whose columns are `f, g : Fin N → ℝ`. -/
@[expose] def twoColMatrix {N : ℕ} (f g : Fin N → ℝ) : Matrix (Fin N) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j = 0 then f i else g i

/-- Definitional formula for `twoColMatrix`. -/
theorem twoColMatrix_def {N : ℕ} (f g : Fin N → ℝ) :
    twoColMatrix f g = Matrix.of fun i j ↦ if j = 0 then f i else g i := rfl

@[simp, grind =]
theorem twoColMatrix_apply_zero {N : ℕ} (f g : Fin N → ℝ) (i : Fin N) :
    twoColMatrix f g i 0 = f i := rfl

@[simp, grind =]
theorem twoColMatrix_apply_one {N : ℕ} (f g : Fin N → ℝ) (i : Fin N) :
    twoColMatrix f g i 1 = g i := rfl

/-- The columns of `twoColMatrix f g` agree with the pair `![f, g]`. -/
theorem cols_twoColMatrix_eq {N : ℕ} (f g : Fin N → ℝ) :
    (fun j i ↦ twoColMatrix f g i j) = ![f, g] := by
  ext j i
  fin_cases j <;> rfl

/-- The columns of `twoColMatrix f g` are linearly independent iff `![f, g]` is. -/
theorem linearIndependent_twoColMatrix_iff {N : ℕ} (f g : Fin N → ℝ) :
    LinearIndependent ℝ (fun j i ↦ twoColMatrix f g i j) ↔ LinearIndependent ℝ ![f, g] := by
  rw [cols_twoColMatrix_eq]

/-- Membership in `subspaceOfCols (twoColMatrix f g)` is orthogonality to `f` and `g`. -/
@[grind =]
theorem mem_subspaceOfCols_twoColMatrix_iff {N : ℕ} (f g : Fin N → ℝ)
    (x : PiLp ∞ (fun _ : Fin N ↦ ℝ)) :
    x ∈ subspaceOfCols (twoColMatrix f g) ↔ f ⬝ᵥ x.ofLp = 0 ∧ g ⬝ᵥ x.ofLp = 0 := by
  rw [mem_subspaceOfCols_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa [twoColMatrix_apply_zero] using h 0
    · simpa [twoColMatrix_apply_one] using h 1
  · rintro ⟨hf, hg⟩ j
    fin_cases j
    · simpa [twoColMatrix_apply_zero] using hf
    · simpa [twoColMatrix_apply_one] using hg

/-- The `2 × 2` determinantal vectors `Δ^k = f_k • g - g_k • f` (`Codim_v3.tex`, line 346). -/
@[expose] def deltaVec {N : ℕ} (f g : Fin N → ℝ) (k : Fin N) : Fin N → ℝ :=
  f k • g - g k • f

/-- Definitional formula for `deltaVec`. -/
theorem deltaVec_def {N : ℕ} (f g : Fin N → ℝ) (k : Fin N) :
    deltaVec f g k = f k • g - g k • f := rfl

@[simp, grind =]
theorem deltaVec_apply {N : ℕ} (f g : Fin N → ℝ) (k i : Fin N) :
    deltaVec f g k i = f k * g i - g k * f i := rfl

/-- Diagonal vanishings `Δ^k_k = 0`. -/
@[grind =]
theorem deltaVec_self {N : ℕ} (f g : Fin N → ℝ) (k : Fin N) :
    deltaVec f g k k = 0 := by
  simp [deltaVec_apply, mul_comm]

/-- Skew-symmetry `Δ^k_l = -Δ^l_k`. -/
theorem deltaVec_skew {N : ℕ} (f g : Fin N → ℝ) (k l : Fin N) :
    deltaVec f g k l = -deltaVec f g l k := by
  simp only [deltaVec_apply]
  ring

/-- Symmetry of entry magnitudes `|Δ^k_l| = |Δ^l_k|`. -/
theorem abs_deltaVec_comm {N : ℕ} (f g : Fin N → ℝ) (k l : Fin N) :
    |deltaVec f g k l| = |deltaVec f g l k| := by
  rw [deltaVec_skew, abs_neg]

/-- Right multiplication of `twoColMatrix f g` by a `2 × 2` matrix `M` gives `twoColMatrix` of the
column linear combinations. -/
theorem twoColMatrix_mul_eq {N : ℕ} (f g : Fin N → ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) :
    twoColMatrix f g * M =
      twoColMatrix (M 0 0 • f + M 1 0 • g) (M 0 1 • f + M 1 1 • g) := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

/-- Change-of-basis law for `deltaVec` (`Codim_v3.tex`, lines 356--358): transforming `(f, g)` by a
`2 × 2` matrix `M` multiplies every `Δ^k` by `M.det`. -/
theorem deltaVec_linear_comb_eq_det_mul {N : ℕ} (f g : Fin N → ℝ)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (k : Fin N) :
    deltaVec (M 0 0 • f + M 1 0 • g) (M 0 1 • f + M 1 1 • g) k = M.det • deltaVec f g k := by
  ext i
  simp only [deltaVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.det_fin_two]
  ring

/-- Particular replacement `(f, g) ↦ (c • f + d • g, g)` multiplies every `Δ^k` by `c`
(`Codim_v3.tex`, line 358). -/
theorem deltaVec_replace_fst {N : ℕ} (c d : ℝ) (f g : Fin N → ℝ) (k : Fin N) :
    deltaVec (c • f + d • g) g k = c • deltaVec f g k := by
  ext i
  simp only [deltaVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma pair_orderEmbOfFin_lt {N : ℕ} {k l : Fin N} (hkl : k < l)
    (hS : ({k, l} : Finset (Fin N)).card = 2) :
    ({k, l} : Finset (Fin N)).orderEmbOfFin hS 0 = k ∧
      ({k, l} : Finset (Fin N)).orderEmbOfFin hS 1 = l := by
  let S : Finset (Fin N) := {k, l}
  have hmem0 : S.orderEmbOfFin hS 0 ∈ S := S.orderEmbOfFin_mem hS 0
  have hmem1 : S.orderEmbOfFin hS 1 ∈ S := S.orderEmbOfFin_mem hS 1
  have hlt : S.orderEmbOfFin hS 0 < S.orderEmbOfFin hS 1 :=
    (S.orderEmbOfFin hS).strictMono (by decide : (0 : Fin 2) < 1)
  rcases Finset.mem_insert.mp hmem0 with h0k | h0l
  · rcases Finset.mem_insert.mp hmem1 with h1k | h1l
    · rw [h0k, h1k] at hlt
      exact False.elim (lt_irrefl _ hlt)
    · exact ⟨h0k, Finset.mem_singleton.mp h1l⟩
  · have h0l' : S.orderEmbOfFin hS 0 = l := Finset.mem_singleton.mp h0l
    rcases Finset.mem_insert.mp hmem1 with h1k | h1l
    · rw [h0l', h1k] at hlt
      exact False.elim (lt_asymm hkl hlt)
    · rw [h0l', Finset.mem_singleton.mp h1l] at hlt
      exact False.elim (lt_irrefl _ hlt)

/-- Determinant of the `2 × 2` row submatrix of `twoColMatrix f g` on `{k, l}` (`k ≠ l`). -/
theorem det_rowSubmatrix_twoColMatrix_pair {N : ℕ} (f g : Fin N → ℝ) {k l : Fin N} (hkl : k ≠ l)
    (hS : ({k, l} : Finset (Fin N)).card = 2) :
    (rowSubmatrix (twoColMatrix f g) {k, l} hS).det =
      if k < l then deltaVec f g k l else deltaVec f g l k := by
  split_ifs with hlt
  · obtain ⟨h0, h1⟩ := pair_orderEmbOfFin_lt hlt hS
    simp only [Matrix.det_fin_two, rowSubmatrix_apply, h0, h1, twoColMatrix_apply_zero,
      twoColMatrix_apply_one, deltaVec_apply]
  · have hlt' : l < k := lt_of_le_of_ne (not_lt.mp hlt) hkl.symm
    have hS' : ({l, k} : Finset (Fin N)).card = 2 := by rwa [Finset.pair_comm]
    obtain ⟨h0, h1⟩ := pair_orderEmbOfFin_lt hlt' hS'
    have he0 : ({k, l} : Finset (Fin N)).orderEmbOfFin hS 0 = l := by
      simpa [Finset.pair_comm] using h0
    have he1 : ({k, l} : Finset (Fin N)).orderEmbOfFin hS 1 = k := by
      simpa [Finset.pair_comm] using h1
    simp only [Matrix.det_fin_two, rowSubmatrix_apply, he0, he1, twoColMatrix_apply_zero,
      twoColMatrix_apply_one, deltaVec_apply]

/-- Explicit `m = 2` intrinsic basis formula (`Codim_v3.tex`, line 458): for `S = {k, l}` with
`k ≠ l`, `h(S)^k = (Δ^l_k)⁻¹ • Δ^l`. -/
theorem intrinsicBasisVec_twoColMatrix_eq_deltaVec_div {N : ℕ} (f g : Fin N → ℝ)
    {k l : Fin N} (hkl : k ≠ l) (hS : ({k, l} : Finset (Fin N)).card = 2) :
    intrinsicBasisVec (twoColMatrix f g) {k, l} hS k =
      (deltaVec f g l k)⁻¹ • deltaVec f g l := by
  ext i
  have hk : k ∈ ({k, l} : Finset (Fin N)) := Finset.mem_insert_self k _
  rw [intrinsicBasisVec_apply (twoColMatrix f g) {k, l} hS hk i,
    det_rowSubmatrix_twoColMatrix_pair f g hkl hS]
  rcases lt_trichotomy k l with hlt | heq | hgt
  · obtain ⟨h0, h1⟩ := pair_orderEmbOfFin_lt hlt hS
    have hpos : rowIndexPos ({k, l} : Finset (Fin N)) hS k hk = 0 := by
      apply (({k, l} : Finset (Fin N)).orderEmbOfFin hS).injective
      rw [orderEmbOfFin_rowIndexPos, h0]
    have hdet_upd :
        ((rowSubmatrix (twoColMatrix f g) {k, l} hS).updateRow 0
          (twoColMatrix f g i)).det = -deltaVec f g l i := by
      have hne : (1 : Fin 2) ≠ 0 := by decide
      simp only [Matrix.det_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne hne,
        rowSubmatrix_apply, h1, twoColMatrix_apply_zero, twoColMatrix_apply_one, deltaVec_apply]
      ring
    simp only [hlt, ↓reduceIte]
    rw [hpos, hdet_upd, deltaVec_skew f g l k, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    simp only [inv_neg, neg_mul, mul_neg]
  · exact (hkl heq).elim
  · have hS' : ({l, k} : Finset (Fin N)).card = 2 := by rwa [Finset.pair_comm]
    obtain ⟨h0, h1⟩ := pair_orderEmbOfFin_lt hgt hS'
    have he0 : ({k, l} : Finset (Fin N)).orderEmbOfFin hS 0 = l := by
      simpa [Finset.pair_comm] using h0
    have he1 : ({k, l} : Finset (Fin N)).orderEmbOfFin hS 1 = k := by
      simpa [Finset.pair_comm] using h1
    have hpos : rowIndexPos ({k, l} : Finset (Fin N)) hS k hk = 1 := by
      apply (({k, l} : Finset (Fin N)).orderEmbOfFin hS).injective
      rw [orderEmbOfFin_rowIndexPos, he1]
    have hlt_false : ¬ (k < l) := not_lt.mpr hgt.le
    have hdet_upd :
        ((rowSubmatrix (twoColMatrix f g) {k, l} hS).updateRow 1
          (twoColMatrix f g i)).det = deltaVec f g l i := by
      have hne : (0 : Fin 2) ≠ 1 := by decide
      simp only [Matrix.det_fin_two, Matrix.updateRow_self, Matrix.updateRow_ne hne,
        rowSubmatrix_apply, he0, twoColMatrix_apply_zero, twoColMatrix_apply_one, deltaVec_apply]
    simp only [hlt_false, ↓reduceIte]
    rw [hpos, hdet_upd, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, mul_comm]

private lemma intrinsicBasisVec_pair_snd {N : ℕ} (f g : Fin N → ℝ)
    {k l : Fin N} (hkl : k ≠ l) (hS : ({k, l} : Finset (Fin N)).card = 2) :
    intrinsicBasisVec (twoColMatrix f g) {k, l} hS l =
      (deltaVec f g k l)⁻¹ • deltaVec f g k := by
  have hS' : ({l, k} : Finset (Fin N)).card = 2 := by rwa [Finset.pair_comm]
  have h := intrinsicBasisVec_twoColMatrix_eq_deltaVec_div f g hkl.symm hS'
  have hcong : ∀ (S T : Finset (Fin N)), S = T → ∀ (hSS : S.card = 2) (hTT : T.card = 2),
      intrinsicBasisVec (twoColMatrix f g) S hSS l =
        intrinsicBasisVec (twoColMatrix f g) T hTT l := by
    rintro S _ rfl _ _
    rfl
  exact (hcong {k, l} {l, k} (Finset.pair_comm k l) hS hS').trans h

end CodimensionTwoAlgebra

/-! ### 3. Repaired $\Delta^k_\ell$ and Baronti–Papini characterizations ($m = 2$) -/

section CodimensionTwoTheorems

/-- Repaired $m = 2$ characterization (`Codim_v3.tex`, lines 345--353) for `subspaceOfCols` of two
linearly independent vectors `f, g : Fin N → ℝ`: `subspaceOfCols (twoColMatrix f g) ≃ₗᵢ ℓ_∞^{N-2}`
iff there exist `k ≠ l` with `deltaVec f g k l ≠ 0` and
`max ‖Δ^k‖₁ ‖Δ^l‖₁ ≤ 2 |Δ^k_l|`. -/
theorem twoColMatrix_isometricallyIsomorphic_linfty_iff {N : ℕ} (f g : Fin N → ℝ)
    (hli : LinearIndependent ℝ ![f, g]) :
    Nonempty (subspaceOfCols (twoColMatrix f g) ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin (N - 2) ↦ ℝ)) ↔
      ∃ k l : Fin N, k ≠ l ∧ deltaVec f g k l ≠ 0 ∧
        max (l1Norm (deltaVec f g k)) (l1Norm (deltaVec f g l)) ≤ 2 * |deltaVec f g k l| := by
  have h2_le_N : 2 ≤ N := by
    have hrank := hli.fintype_card_le_finrank
    rwa [Fintype.card_fin, Module.finrank_fin_fun] at hrank
  have hli_cols : LinearIndependent ℝ (fun j i ↦ twoColMatrix f g i j) :=
    (linearIndependent_twoColMatrix_iff f g).mpr hli
  rw [isometricallyIsomorphic_linfty_iff_of_cols (N := N) (m := 2) (n := N - 2) (by omega)
    (twoColMatrix f g) hli_cols]
  constructor
  · rintro ⟨S, hS, hdet, hnorm⟩
    obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.mp hS
    have hdet_d : deltaVec f g k l ≠ 0 := by
      rw [det_rowSubmatrix_twoColMatrix_pair f g hkl hS] at hdet
      split_ifs at hdet
      · exact hdet
      · intro h0
        apply hdet
        rw [deltaVec_skew, h0, neg_zero]
    have hdlk : deltaVec f g l k ≠ 0 := by
      rw [deltaVec_skew]
      exact neg_ne_zero.mpr hdet_d
    have hk_norm : l1Norm (deltaVec f g k) ≤ 2 * |deltaVec f g k l| := by
      have hl1 : l1Norm (intrinsicBasisVec (twoColMatrix f g) {k, l} hS l) ≤ 2 :=
        hnorm l (Finset.mem_insert_of_mem (Finset.mem_singleton_self l))
      rw [intrinsicBasisVec_pair_snd f g hkl hS, l1Norm_smul, abs_inv] at hl1
      have hpos : 0 < |deltaVec f g k l| := abs_pos.mpr hdet_d
      calc l1Norm (deltaVec f g k)
          = |deltaVec f g k l| * (|deltaVec f g k l|⁻¹ * l1Norm (deltaVec f g k)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        _ ≤ |deltaVec f g k l| * 2 := mul_le_mul_of_nonneg_left hl1 hpos.le
        _ = 2 * |deltaVec f g k l| := mul_comm _ _
    have hl_norm : l1Norm (deltaVec f g l) ≤ 2 * |deltaVec f g k l| := by
      have hk1 : l1Norm (intrinsicBasisVec (twoColMatrix f g) {k, l} hS k) ≤ 2 :=
        hnorm k (Finset.mem_insert_self k _)
      rw [intrinsicBasisVec_twoColMatrix_eq_deltaVec_div f g hkl hS, l1Norm_smul, abs_inv,
        abs_deltaVec_comm] at hk1
      have hpos : 0 < |deltaVec f g k l| := abs_pos.mpr hdet_d
      calc l1Norm (deltaVec f g l)
          = |deltaVec f g k l| * (|deltaVec f g k l|⁻¹ * l1Norm (deltaVec f g l)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
        _ ≤ |deltaVec f g k l| * 2 := mul_le_mul_of_nonneg_left hk1 hpos.le
        _ = 2 * |deltaVec f g k l| := mul_comm _ _
    exact ⟨k, l, hkl, hdet_d, max_le hk_norm hl_norm⟩
  · rintro ⟨k, l, hkl, hne, hmax⟩
    have hS : ({k, l} : Finset (Fin N)).card = 2 := Finset.card_pair hkl
    have hdlk : deltaVec f g l k ≠ 0 := by
      rw [deltaVec_skew]
      exact neg_ne_zero.mpr hne
    refine ⟨{k, l}, hS, ?_, fun x hx ↦ ?_⟩
    · rw [det_rowSubmatrix_twoColMatrix_pair f g hkl hS]
      split_ifs <;> assumption
    · rcases Finset.mem_insert.mp hx with hxk | hxl
      · rw [hxk, intrinsicBasisVec_twoColMatrix_eq_deltaVec_div f g hkl hS, l1Norm_smul, abs_inv,
          abs_deltaVec_comm]
        have hpos : 0 < |deltaVec f g k l| := abs_pos.mpr hne
        have hle : l1Norm (deltaVec f g l) ≤ 2 * |deltaVec f g k l| := (max_le_iff.mp hmax).2
        calc |deltaVec f g k l|⁻¹ * l1Norm (deltaVec f g l)
            ≤ |deltaVec f g k l|⁻¹ * (2 * |deltaVec f g k l|) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          _ = 2 := by field_simp [hpos.ne']
      · have hxl' : x = l := Finset.mem_singleton.mp hxl
        rw [hxl', intrinsicBasisVec_pair_snd f g hkl hS, l1Norm_smul, abs_inv]
        have hpos : 0 < |deltaVec f g k l| := abs_pos.mpr hne
        have hle : l1Norm (deltaVec f g k) ≤ 2 * |deltaVec f g k l| := (max_le_iff.mp hmax).1
        calc |deltaVec f g k l|⁻¹ * l1Norm (deltaVec f g k)
            ≤ |deltaVec f g k l|⁻¹ * (2 * |deltaVec f g k l|) :=
              mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
          _ = 2 := by field_simp [hpos.ne']

private lemma twoColMatrix_span_eq_orthoComplement {N : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hcodim : 2 + Module.finrank ℝ V = N)
    {f g : Fin N → ℝ} (hf : f ∈ orthoComplement V) (hg : g ∈ orthoComplement V)
    (hli : LinearIndependent ℝ ![f, g]) :
    subspaceOfCols (twoColMatrix f g) = V := by
  have hli_cols : LinearIndependent ℝ (fun j i ↦ twoColMatrix f g i j) :=
    (linearIndependent_twoColMatrix_iff f g).mpr hli
  have hle : Submodule.span ℝ (Set.range fun j i ↦ twoColMatrix f g i j) ≤ orthoComplement V := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hf
    · exact hg
  have hdim_sum := finrank_orthoComplement_add_finrank V
  have hdim_orth : Module.finrank ℝ (orthoComplement V) = 2 := by omega
  have hdim_span :
      Module.finrank ℝ (Submodule.span ℝ (Set.range fun j i ↦ twoColMatrix f g i j)) = 2 := by
    rw [finrank_span_eq_card hli_cols, Fintype.card_fin]
  have hspan : Submodule.span ℝ (Set.range fun j i ↦ twoColMatrix f g i j) = orthoComplement V :=
    Submodule.eq_of_le_of_finrank_eq hle (hdim_span.trans hdim_orth.symm)
  exact subspaceOfCols_eq_of_span_cols hspan

/-- Repaired $m = 2$ characterization (`Codim_v3.tex`, lines 345--353) for any `2`-codimensional
subspace `V ⊆ ℓ_∞^N` and any pair of linearly independent vectors `f, g ∈ V^\perp`. -/
theorem isometricallyIsomorphic_linfty_fin_two_iff {N : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hcodim : 2 + Module.finrank ℝ V = N)
    {f g : Fin N → ℝ} (hf : f ∈ orthoComplement V) (hg : g ∈ orthoComplement V)
    (hli : LinearIndependent ℝ ![f, g]) :
    Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin (N - 2) ↦ ℝ)) ↔
      ∃ k l : Fin N, k ≠ l ∧ deltaVec f g k l ≠ 0 ∧
        max (l1Norm (deltaVec f g k)) (l1Norm (deltaVec f g l)) ≤ 2 * |deltaVec f g k l| := by
  rw [← twoColMatrix_span_eq_orthoComplement V hcodim hf hg hli]
  exact twoColMatrix_isometricallyIsomorphic_linfty_iff f g hli

/-- Basis independence of the repaired $m = 2$ determinantal criterion (`Codim_v3.tex`, lines
356--358): the existence of `k ≠ l` with `Δ^k_l ≠ 0` and `max ‖Δ^k‖₁ ‖Δ^l‖₁ ≤ 2 |Δ^k_l|` is
independent of the choice of linearly independent pair `f, g ∈ V^\perp`. -/
theorem deltaVec_condition_basis_independent {N : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hcodim : 2 + Module.finrank ℝ V = N)
    {f₁ g₁ f₂ g₂ : Fin N → ℝ} (hf₁ : f₁ ∈ orthoComplement V) (hg₁ : g₁ ∈ orthoComplement V)
    (hli₁ : LinearIndependent ℝ ![f₁, g₁]) (hf₂ : f₂ ∈ orthoComplement V)
    (hg₂ : g₂ ∈ orthoComplement V) (hli₂ : LinearIndependent ℝ ![f₂, g₂]) :
    (∃ k l : Fin N, k ≠ l ∧ deltaVec f₁ g₁ k l ≠ 0 ∧
      max (l1Norm (deltaVec f₁ g₁ k)) (l1Norm (deltaVec f₁ g₁ l)) ≤ 2 * |deltaVec f₁ g₁ k l|) ↔
    (∃ k l : Fin N, k ≠ l ∧ deltaVec f₂ g₂ k l ≠ 0 ∧
      max (l1Norm (deltaVec f₂ g₂ k)) (l1Norm (deltaVec f₂ g₂ l)) ≤ 2 * |deltaVec f₂ g₂ k l|) := by
  rw [← isometricallyIsomorphic_linfty_fin_two_iff V hcodim hf₁ hg₁ hli₁,
    ← isometricallyIsomorphic_linfty_fin_two_iff V hcodim hf₂ hg₂ hli₂]

private lemma deltaVec_ne_zero_and_bound_of_baronti_papini {N : ℕ} {f g : Fin N → ℝ}
    (hli : LinearIndependent ℝ ![f, g]) {k l : Fin N} (hkl : k ≠ l)
    (hf : l1Norm f ≤ 2 * |f k|) (hg : l1Norm g ≤ 2 * |g l|) :
    deltaVec f g k l ≠ 0 ∧
      max (l1Norm (deltaVec f g k)) (l1Norm (deltaVec f g l)) ≤ 2 * |deltaVec f g k l| := by
  have hfk_ne : f k ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hf
    have hf0 : f = 0 := (l1Norm_eq_zero_iff f).mp (le_antisymm hf (l1Norm_nonneg f))
    exact (hli.ne_zero 0) (by simpa using hf0)
  have hgl_ne : g l ≠ 0 := by
    intro h0
    rw [h0, abs_zero, mul_zero] at hg
    have hg0 : g = 0 := (l1Norm_eq_zero_iff g).mp (le_antisymm hg (l1Norm_nonneg g))
    exact (hli.ne_zero 1) (by simpa using hg0)
  let u : Fin N → ℝ := (f k)⁻¹ • f
  let v : Fin N → ℝ := (g l)⁻¹ • g
  have huk : u k = 1 := by simp [u, inv_mul_cancel₀ hfk_ne]
  have hvl : v l = 1 := by simp [v, inv_mul_cancel₀ hgl_ne]
  have hu_l1 : l1Norm u ≤ 2 := by
    rw [l1Norm_smul, abs_inv]
    have hpos : 0 < |f k| := abs_pos.mpr hfk_ne
    calc |f k|⁻¹ * l1Norm f ≤ |f k|⁻¹ * (2 * |f k|) :=
          mul_le_mul_of_nonneg_left hf (inv_nonneg.mpr hpos.le)
      _ = 2 := by field_simp [hpos.ne']
  have hv_l1 : l1Norm v ≤ 2 := by
    rw [l1Norm_smul, abs_inv]
    have hpos : 0 < |g l| := abs_pos.mpr hgl_ne
    calc |g l|⁻¹ * l1Norm g ≤ |g l|⁻¹ * (2 * |g l|) :=
          mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hpos.le)
      _ = 2 := by field_simp [hpos.ne']
  let S : Finset (Fin N) := {k, l}
  have hu_split : |u k| + |u l| + ∑ i ∈ Sᶜ, |u i| = l1Norm u := by
    rw [l1Norm_eq_sum_add_sum_compl u S]
    have hS : ∑ i ∈ S, |u i| = |u k| + |u l| := by
      simp [S, Finset.sum_pair hkl]
    rw [hS]
  have hv_split : |v l| + |v k| + ∑ i ∈ Sᶜ, |v i| = l1Norm v := by
    rw [l1Norm_eq_sum_add_sum_compl v S]
    have hS : ∑ i ∈ S, |v i| = |v l| + |v k| := by
      rw [Finset.sum_pair hkl, add_comm]
    rw [hS]
  have hu_compl_le : ∑ i ∈ Sᶜ, |u i| ≤ 1 - |u l| := by
    rw [huk, abs_one] at hu_split
    linarith
  have hv_compl_le : ∑ i ∈ Sᶜ, |v i| ≤ 1 - |v k| := by
    rw [hvl, abs_one] at hv_split
    linarith
  have hu_compl_nn : 0 ≤ ∑ i ∈ Sᶜ, |u i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hv_compl_nn : 0 ≤ ∑ i ∈ Sᶜ, |v i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hul_le : |u l| ≤ 1 := by linarith
  have hvk_le : |v k| ≤ 1 := by linarith
  have hdet_uv : 1 - u l * v k ≠ 0 := by
    intro h0
    have hul_vk_1 : u l * v k = 1 := by linarith
    have habs_mul : |u l| * |v k| = 1 := by
      rw [← abs_mul, hul_vk_1, abs_one]
    have hul_1 : |u l| = 1 := by nlinarith [abs_nonneg (u l), abs_nonneg (v k)]
    have hvk_1 : |v k| = 1 := by nlinarith [abs_nonneg (u l), abs_nonneg (v k)]
    have hu_Sc0 : ∑ i ∈ Sᶜ, |u i| = 0 := by linarith
    have hv_Sc0 : ∑ i ∈ Sᶜ, |v i| = 0 := by linarith
    have hdep : u - u l • v = 0 := by
      ext i
      by_cases hik : i = k
      · subst hik
        simp [huk, hul_vk_1]
      · by_cases hil : i = l
        · subst hil
          simp [hvl]
        · have hiSc : i ∈ Sᶜ := by simp [S, hik, hil]
          have hui : u i = 0 := by
            have hle := Finset.single_le_sum (fun x _ ↦ abs_nonneg (u x)) hiSc
            have : |u i| ≤ 0 := hle.trans_eq hu_Sc0
            exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
          have hvi : v i = 0 := by
            have hle := Finset.single_le_sum (fun x _ ↦ abs_nonneg (v x)) hiSc
            have : |v i| ≤ 0 := hle.trans_eq hv_Sc0
            exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
          simp [hui, hvi]
    have hlin : (f k)⁻¹ • (![f, g] 0) + (-(u l * (g l)⁻¹)) • (![f, g] 1) = 0 := by
      ext i
      have hi := congrFun hdep i
      simpa [u, v, mul_smul, neg_smul, sub_eq_add_neg] using hi
    have hcoeff := (Fintype.linearIndependent_iff.mp hli) ![(f k)⁻¹, -(u l * (g l)⁻¹)]
      (by simpa [Fin.sum_univ_two] using hlin) 0
    exact inv_ne_zero hfk_ne hcoeff
  have hdelta_eq : deltaVec f g k l = (f k * g l) * (1 - u l * v k) := by
    simp only [deltaVec_apply, u, v, Pi.smul_apply, smul_eq_mul]
    field_simp [hfk_ne, hgl_ne]
  have hdelta_ne : deltaVec f g k l ≠ 0 := by
    rw [hdelta_eq]
    exact mul_ne_zero (mul_ne_zero hfk_ne hgl_ne) hdet_uv
  have hk_bound_aux : l1Norm (v k • u - v) ≤ 2 * |1 - u l * v k| := by
    rw [l1Norm_eq_sum_add_sum_compl (v k • u - v) S, Finset.sum_pair hkl]
    have hterm_k : |(v k • u - v) k| = 0 := by simp [huk]
    have hterm_l : |(v k • u - v) l| = |1 - u l * v k| := by
      simp [hvl, mul_comm, abs_sub_comm]
    have hcompl_le : ∑ i ∈ Sᶜ, |(v k • u - v) i| ≤ |1 - u l * v k| := by
      calc ∑ i ∈ Sᶜ, |(v k • u - v) i|
          = ∑ i ∈ Sᶜ, |v k * u i - v i| := by rfl
        _ ≤ ∑ i ∈ Sᶜ, (|v k| * |u i| + |v i|) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc |v k * u i - v i| ≤ |v k * u i| + |v i| := abs_sub _ _
              _ = |v k| * |u i| + |v i| := by rw [abs_mul]
        _ = |v k| * (∑ i ∈ Sᶜ, |u i|) + ∑ i ∈ Sᶜ, |v i| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ |v k| * (1 - |u l|) + (1 - |v k|) := by
            gcongr
        _ = 1 - |u l| * |v k| := by ring
        _ = 1 - |u l * v k| := by rw [abs_mul]
        _ ≤ |1 - u l * v k| := by
            have := abs_sub_abs_le_abs_sub (1 : ℝ) (u l * v k)
            simpa using this
    linarith
  have hl_bound_aux : l1Norm (u l • v - u) ≤ 2 * |1 - u l * v k| := by
    rw [l1Norm_eq_sum_add_sum_compl (u l • v - u) S, Finset.sum_pair hkl]
    have hterm_k : |(u l • v - u) k| = |1 - u l * v k| := by
      simp [huk, abs_sub_comm]
    have hterm_l : |(u l • v - u) l| = 0 := by simp [hvl]
    have hcompl_le : ∑ i ∈ Sᶜ, |(u l • v - u) i| ≤ |1 - u l * v k| := by
      calc ∑ i ∈ Sᶜ, |(u l • v - u) i|
          = ∑ i ∈ Sᶜ, |u l * v i - u i| := by rfl
        _ ≤ ∑ i ∈ Sᶜ, (|u l| * |v i| + |u i|) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc |u l * v i - u i| ≤ |u l * v i| + |u i| := abs_sub _ _
              _ = |u l| * |v i| + |u i| := by rw [abs_mul]
        _ = |u l| * (∑ i ∈ Sᶜ, |v i|) + ∑ i ∈ Sᶜ, |u i| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ |u l| * (1 - |v k|) + (1 - |u l|) := by
            gcongr
        _ = 1 - |u l| * |v k| := by ring
        _ = 1 - |u l * v k| := by rw [abs_mul]
        _ ≤ |1 - u l * v k| := by
            have := abs_sub_abs_le_abs_sub (1 : ℝ) (u l * v k)
            simpa using this
    linarith
  have hdk_vec : deltaVec f g k = (-(f k * g l)) • (v k • u - v) := by
    ext i
    simp only [deltaVec_apply, u, v, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hfk_ne, hgl_ne]
    ring
  have hdl_vec : deltaVec f g l = (f k * g l) • (u l • v - u) := by
    ext i
    simp only [deltaVec_apply, u, v, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp [hfk_ne, hgl_ne]
  have hdk_le : l1Norm (deltaVec f g k) ≤ 2 * |deltaVec f g k l| := by
    rw [hdelta_eq, abs_mul]
    nth_rw 1 [hdk_vec]
    rw [l1Norm_smul, abs_neg]
    calc |f k * g l| * l1Norm (v k • u - v) ≤ |f k * g l| * (2 * |1 - u l * v k|) :=
          mul_le_mul_of_nonneg_left hk_bound_aux (abs_nonneg _)
      _ = 2 * (|f k * g l| * |1 - u l * v k|) := by ring
  have hdl_le : l1Norm (deltaVec f g l) ≤ 2 * |deltaVec f g k l| := by
    rw [hdelta_eq, abs_mul]
    nth_rw 1 [hdl_vec]
    rw [l1Norm_smul]
    calc |f k * g l| * l1Norm (u l • v - u) ≤ |f k * g l| * (2 * |1 - u l * v k|) :=
          mul_le_mul_of_nonneg_left hl_bound_aux (abs_nonneg _)
      _ = 2 * (|f k * g l| * |1 - u l * v k|) := by ring
  exact ⟨hdelta_ne, max_le hdk_le hdl_le⟩

/-- Unconditional Baronti–Papini characterization (`Codim_v3.tex`, line 342) for any
`2`-codimensional subspace `V ⊆ ℓ_∞^N`: `V ≃ₗᵢ ℓ_∞^{N - 2}` if and only if there exist linearly
independent `f, g ∈ V^\perp` and distinct indices `k ≠ l` with `‖f‖₁ ≤ 2 |f_k|` and
`‖g‖₁ ≤ 2 |g_l|`. -/
theorem isometricallyIsomorphic_linfty_fin_two_baronti_papini {N : ℕ}
    (V : Submodule ℝ (PiLp ∞ (fun _ : Fin N ↦ ℝ))) (hcodim : 2 + Module.finrank ℝ V = N) :
    Nonempty (V ≃ₗᵢ[ℝ] PiLp ∞ (fun _ : Fin (N - 2) ↦ ℝ)) ↔
      ∃ (f g : Fin N → ℝ), f ∈ orthoComplement V ∧ g ∈ orthoComplement V ∧
        LinearIndependent ℝ ![f, g] ∧
        ∃ k l : Fin N, k ≠ l ∧ l1Norm f ≤ 2 * |f k| ∧ l1Norm g ≤ 2 * |g l| := by
  constructor
  · intro hiso
    obtain ⟨F, hFli, -, hFV⟩ := exists_basisMatrix_of_finrank_add_eq V hcodim
    have hiff := isometricallyIsomorphic_linfty_iff_of_cols (N := N) (m := 2) (n := N - 2)
      (by omega) F hFli
    rw [hFV] at hiff
    obtain ⟨S, hS, hFdet, hnorm⟩ := hiff.mp hiso
    obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.mp hS
    have hk_mem : k ∈ ({k, l} : Finset (Fin N)) := Finset.mem_insert_self k _
    have hl_mem : l ∈ ({k, l} : Finset (Fin N)) :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self l)
    let f : Fin N → ℝ := intrinsicBasisVec F {k, l} hS k
    let g : Fin N → ℝ := intrinsicBasisVec F {k, l} hS l
    have hf_orth : f ∈ orthoComplement V := by
      rw [← hFV]
      exact intrinsicBasisVec_mem_orthoComplement F {k, l} hS hFdet hk_mem
    have hg_orth : g ∈ orthoComplement V := by
      rw [← hFV]
      exact intrinsicBasisVec_mem_orthoComplement F {k, l} hS hFdet hl_mem
    have hfk : f k = 1 := by
      dsimp only [f]
      rw [intrinsicBasisVec_apply_mem_eq_ite F {k, l} hS hFdet hk_mem hk_mem]
      simp
    have hfl : f l = 0 := by
      dsimp only [f]
      rw [intrinsicBasisVec_apply_mem_eq_ite F {k, l} hS hFdet hk_mem hl_mem]
      simp [hkl.symm]
    have hgk : g k = 0 := by
      dsimp only [g]
      rw [intrinsicBasisVec_apply_mem_eq_ite F {k, l} hS hFdet hl_mem hk_mem]
      simp [hkl]
    have hgl : g l = 1 := by
      dsimp only [g]
      rw [intrinsicBasisVec_apply_mem_eq_ite F {k, l} hS hFdet hl_mem hl_mem]
      simp
    have hli : LinearIndependent ℝ ![f, g] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc j
      have hsum_k := congrFun hc k
      have hsum_l := congrFun hc l
      simp only [Finset.sum_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hfk, hgk, hfl, hgl, mul_one, mul_zero,
        add_zero, zero_add] at hsum_k hsum_l
      fin_cases j <;> assumption
    refine ⟨f, g, hf_orth, hg_orth, hli, k, l, hkl, ?_, ?_⟩
    · simpa [hfk] using hnorm k hk_mem
    · simpa [hgl] using hnorm l hl_mem
  · rintro ⟨f, g, hf, hg, hli, k, l, hkl, hfnorm, hgnorm⟩
    obtain ⟨hne, hmax⟩ := deltaVec_ne_zero_and_bound_of_baronti_papini hli hkl hfnorm hgnorm
    exact (isometricallyIsomorphic_linfty_fin_two_iff V hcodim hf hg hli).mpr
      ⟨k, l, hkl, hne, hmax⟩

end CodimensionTwoTheorems

end Papers.arxiv_2509_16807
