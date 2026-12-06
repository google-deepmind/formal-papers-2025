module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Sorci, "Analyzing and improving a
   classical Betti number estimation algorithm", arXiv:2509.16171v1,
   https://arxiv.org/abs/2509.16171. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16171.Laplacian

import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Monte Carlo Trace Identity and Markov Chain Properties (Theorem 4)

Formalization of the path-integral trace identity and Theorem 4 of
`arXiv:2509.16171v1`:

- `matrix_pow_apply_eq_sum_paths`, `expectation_pathEstimator_eq_normalizedTrace`,
  `expectation_pathEstimator_mem_Icc`: `\mathbb{E}[f_k(\overline{\bm{\sigma}})] =
  \frac{1}{|S_k|} \tr(H^\ell) \in [0, 1]` (`main.tex:149-168, 214`).
- `colOneNormH_eq`, `transitionMatrix_eq`, `transitionMatrix_literal_formula_counterexample`,
  `simplexDeg_le_general`, `maxSimplexDeg_le_general`, `simplexDeg_le_cliqueComplex`,
  `maxSimplexDeg_le_cliqueComplex`: Theorem 4 (`main.tex:230-269`),
  including a compiling counterexample to the literal `\sigma = \tau` numerator
  `n - d_{\mathrm{up}}(\sigma) - k` at `main.tex:242` and the repaired formula matching the proof
  at `main.tex:264`.
- `colOneNormH_le_k_add_two`, `colOneNormH_le_n`, `colOneNormH_cliqueComplex_le`,
  `colOneNormH_cliqueComplex_le_two`: general and clique-complex `\ell_1`-norm upper bounds.
-/

public section

namespace Papers.arxiv_2509_16171

open MeasureTheory Finset

/-! ### Monte Carlo Trace Identity -/

/-- Matrix power entry expansion as a sum over length-`ℓ` paths. -/
theorem matrix_pow_apply_eq_sum_paths {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℝ) :
    ∀ (ℓ : ℕ) (a b : α),
      (A ^ ℓ) b a =
        ∑ ω : {ω : Fin (ℓ + 1) → α // ω 0 = a ∧ ω (Fin.last ℓ) = b},
          ∏ i : Fin ℓ, A (ω.1 i.succ) (ω.1 i.castSucc) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro a b
    rw [pow_zero, Matrix.one_apply]
    by_cases h : b = a
    · subst h
      simp only [↓reduceIte, Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard : Fintype.card {ω : Fin 1 → α // ω 0 = b ∧ ω (Fin.last 0) = b} = 1 := by
        refine Fintype.card_eq_one_iff.mpr ⟨⟨fun _ ↦ b, rfl, rfl⟩, fun ⟨ω, hω, _⟩ ↦ ?_⟩
        apply Subtype.ext
        funext i
        change ω i = b
        rw [Fin.eq_zero i, hω]
      rw [hcard]
      norm_num
    · simp only [h, ↓reduceIte]
      have : IsEmpty {ω : Fin 1 → α // ω 0 = a ∧ ω (Fin.last 0) = b} :=
        ⟨fun ⟨ω, h1, h2⟩ ↦ h (by rw [← h2, ← h1]; rfl)⟩
      rw [Fintype.sum_empty]
  | succ m ih =>
    intro a b
    rw [pow_succ, Matrix.mul_apply]
    have hsplit : ∀ c : α,
        (A ^ m) b c * A c a =
          ∑ ω' : {ω' : Fin (m + 1) → α // ω' 0 = c ∧ ω' (Fin.last m) = b},
            A c a * ∏ i : Fin m, A (ω'.1 i.succ) (ω'.1 i.castSucc) := by
      intro c
      rw [ih c b, mul_comm, Finset.mul_sum]
    simp_rw [hsplit]
    let e : {ω : Fin (m + 2) → α // ω 0 = a ∧ ω (Fin.last (m + 1)) = b} ≃
        Σ c : α, {ω' : Fin (m + 1) → α // ω' 0 = c ∧ ω' (Fin.last m) = b} :=
      { toFun := fun ⟨ω, _, hlast⟩ ↦
          ⟨ω 1, ⟨fun i ↦ ω i.succ, rfl, by simpa [Fin.succ_last] using hlast⟩⟩
        invFun := fun ⟨_, ⟨ω', _, hlast⟩⟩ ↦
          ⟨Fin.cons a ω', by simp, by simpa [Fin.cons_succ] using hlast⟩
        left_inv := fun ⟨ω, h0, _⟩ ↦ by
          apply Subtype.ext
          funext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp [h0]
          · simp
        right_inv := fun ⟨c, ⟨ω', h0, hlast⟩⟩ ↦ by
          subst h0
          refine Sigma.ext (by simp) ?_
          apply heq_of_eq
          apply Subtype.ext
          funext j
          simp }
    symm
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    refine Finset.sum_congr rfl fun ⟨ω', h0, hlast⟩ _ ↦ ?_
    rw [Fin.prod_univ_succ]
    congr 1
    · simp [e, h0]

/-- Monte Carlo trace expectation identity (`main.tex:149, 167`):
`\mathbb{E}[f_k(\overline{\bm{\sigma}})] = \frac{1}{|S_k|} \tr(H^\ell)`. -/
theorem expectation_pathEstimator_eq_normalizedTrace {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) [Nonempty (KSimplex Γ k)] :
    ∫ ω, pathEstimator Γ k ℓ ω ∂(pathMeasure Γ k ℓ) =
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (matrixH Γ k ^ ℓ).trace := by
  rw [integral_pathMeasure]
  simp_rw [pathWeight_mul_pathEstimator, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have hterm : ∀ σ : KSimplex Γ k,
      (matrixH Γ k ^ ℓ) σ σ =
        ∑ ω : {ω : Fin (ℓ + 1) → KSimplex Γ k // ω 0 = σ ∧ ω (Fin.last ℓ) = σ},
          ∏ i : Fin ℓ, matrixH Γ k (ω.1 i.succ) (ω.1 i.castSucc) :=
    fun σ ↦ matrix_pow_apply_eq_sum_paths (matrixH Γ k) ℓ σ σ
  simp_rw [hterm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω (Fin.last ℓ) = ω 0)]
  have hz : ∑ ω ∈ Finset.univ.filter
      (fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω (Fin.last ℓ) ≠ ω 0),
      (if ω (Fin.last ℓ) = ω 0 then (1 : ℝ) else 0) *
        ∏ i : Fin ℓ, matrixH Γ k (ω i.succ) (ω i.castSucc) = 0 := by
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
    simp [hω]
  rw [hz, add_zero]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun ω : Fin (ℓ + 1) → KSimplex Γ k ↦ ω 0) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  refine Finset.sum_bij (fun ω hω ↦ ⟨ω, ?_, ?_⟩) ?_ ?_ ?_ ?_
  · exact (Finset.mem_filter.mp hω).2
  · have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
    have h2 := (Finset.mem_filter.mp hω).2
    rw [h1, h2]
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro ⟨ω, h0, hlast⟩ _
    exact ⟨ω, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      by rw [h0, hlast]⟩, h0⟩, rfl⟩
  · intro ω hω
    have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).1).2
    simp [h1]

/-- The expectation of `f_k(\overline{\bm{\sigma}})` lies in `[0, 1]` for every `k > 0`
(`main.tex:214`). -/
theorem expectation_pathEstimator_mem_Icc {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) (hk : 0 < k) [Nonempty (KSimplex Γ k)] :
    (∫ ω, pathEstimator Γ k ℓ ω ∂(pathMeasure Γ k ℓ)) ∈ Set.Icc (0 : ℝ) 1 := by
  rw [expectation_pathEstimator_eq_normalizedTrace]
  exact normalizedTrace_matrixH_pow_mem_Icc Γ hk

/-! ### Theorem 4: Properties of `H`, the Markov Chain `P`, and `G(S_k)` -/

/-- Theorem 4(a) (`main.tex:234-237`):
for `k > 0` and any `k`-simplex `σ`,
`\|H\ket{\sigma}\|_1 = 1 + \frac{1}{n}(\deg(\sigma) - d_{\mathrm{up}}(\sigma) - k - 1)`. -/
theorem colOneNormH_eq {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) (σ : KSimplex Γ k) :
    colOneNormH Γ k σ =
      1 + (n : ℝ)⁻¹ * ((simplexDeg Γ k σ : ℝ) - (upDegree Γ σ.val : ℝ) - k - 1) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hkn : k + 1 ≤ n := by
      have := σ.val.card_le_univ
      rw [σ.card_eq, Fintype.card_fin] at this
      exact this
    exact Nat.cast_pos.mpr (by omega)
  rw [colOneNormH_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ σ)]
  have hdiag : |matrixH Γ k σ σ| = 1 - (n : ℝ)⁻¹ * ((upDegree Γ σ.val : ℝ) + k + 1) := by
    have hentry : matrixH Γ k σ σ = 1 - (n : ℝ)⁻¹ * ((upDegree Γ σ.val : ℝ) + k + 1) := by
      rw [matrixH_apply, laplacianMatrix_apply_diag Γ hk σ]
      simp
    rw [hentry]
    apply abs_of_nonneg
    have hle := upDegree_add_succ_le Γ σ
    have hleR : (upDegree Γ σ.val : ℝ) + k + 1 ≤ (n : ℝ) := by
      exact_mod_cast (show upDegree Γ σ.val + k + 1 ≤ n by omega)
    have hmul : (n : ℝ)⁻¹ * ((upDegree Γ σ.val : ℝ) + k + 1) ≤ (n : ℝ)⁻¹ * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hleR (inv_nonneg.mpr hn_pos.le)
    rw [inv_mul_cancel₀ hn_pos.ne'] at hmul
    linarith
  have hoff :
      ∑ τ ∈ Finset.univ.erase σ, |matrixH Γ k τ σ| = (n : ℝ)⁻¹ * (simplexDeg Γ k σ : ℝ) := by
    have hterm : ∀ τ ∈ Finset.univ.erase σ,
        |matrixH Γ k τ σ| = if (simplexGraph Γ k).Adj σ τ then (n : ℝ)⁻¹ else 0 := by
      intro τ hτ
      have hne : τ ≠ σ := (Finset.mem_erase.mp hτ).1
      have hentry : matrixH Γ k τ σ = -((n : ℝ)⁻¹ * laplacianMatrix Γ k τ σ) := by
        rw [matrixH_apply]
        simp [hne]
      rw [hentry, abs_neg, abs_mul, abs_of_nonneg (inv_nonneg.mpr hn_pos.le)]
      by_cases hadj : (simplexGraph Γ k).Adj σ τ
      · simp only [hadj, ↓reduceIte, abs_laplacianMatrix_apply_adj Γ hk hadj.symm, mul_one]
      · simp only [hadj, ↓reduceIte,
          laplacianMatrix_apply_other Γ hk hne (fun h ↦ hadj h.symm), abs_zero, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 2
    rw [simplexDeg_eq_card_filter]
    congr 1
    ext τ
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(SimpleGraph.ne_of_adj _ h).symm, h⟩⟩
  rw [hdiag, hoff]
  ring

/-- `0 < colOneNormH Γ k σ` whenever `upDegree Γ σ.val + k + 1 < n` (for `k > 0`). -/
theorem colOneNormH_pos_of_upDegree_add_lt {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) (σ : KSimplex Γ k) (hlt : upDegree Γ σ.val + k + 1 < n) :
    0 < colOneNormH Γ k σ := by
  rw [colOneNormH_eq Γ hk σ]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hltR : (upDegree Γ σ.val : ℝ) + k + 1 < (n : ℝ) := by exact_mod_cast hlt
  have hdeg : (0 : ℝ) ≤ (simplexDeg Γ k σ : ℝ) := Nat.cast_nonneg _
  have hnum : 0 < (n : ℝ) + (simplexDeg Γ k σ : ℝ) - (upDegree Γ σ.val : ℝ) - k - 1 := by linarith
  have heq : 1 + (n : ℝ)⁻¹ * ((simplexDeg Γ k σ : ℝ) - (upDegree Γ σ.val : ℝ) - k - 1) =
      ((n : ℝ) + (simplexDeg Γ k σ : ℝ) - (upDegree Γ σ.val : ℝ) - k - 1) / (n : ℝ) := by
    field_simp [hn_pos.ne']
    ring
  rw [heq]
  exact div_pos hnum hn_pos

/-- Theorem 4(b) (`main.tex:238-245`, repaired):
exact transition probabilities of the Markov chain `P` (with the corrected `\sigma = \tau`
numerator `n - d_{\mathrm{up}}(\sigma) - k - 1` matching the proof at `main.tex:264`, valid
whenever `d_{\mathrm{up}}(\sigma) + k + 1 < n`). -/
theorem transitionMatrix_eq {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) {σ : KSimplex Γ k} (hlt : upDegree Γ σ.val + k + 1 < n) (τ : KSimplex Γ k) :
    ((simplexGraph Γ k).Adj σ τ →
      transitionMatrix Γ k σ τ =
        1 / ((n : ℝ) + simplexDeg Γ k σ - upDegree Γ σ.val - k - 1)) ∧
    (σ = τ →
      transitionMatrix Γ k σ τ =
        ((n : ℝ) - upDegree Γ σ.val - k - 1) /
          ((n : ℝ) + simplexDeg Γ k σ - upDegree Γ σ.val - k - 1)) ∧
    (σ ≠ τ → ¬ (simplexGraph Γ k).Adj σ τ → transitionMatrix Γ k σ τ = 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos := colOneNormH_pos_of_upDegree_add_lt Γ hk σ hlt
  have hden_eq :
      colOneNormH Γ k σ =
        ((n : ℝ) + simplexDeg Γ k σ - upDegree Γ σ.val - k - 1) / (n : ℝ) := by
    rw [colOneNormH_eq Γ hk σ]
    field_simp [hn_pos.ne']
    ring
  refine ⟨fun hadj ↦ ?_, fun heq ↦ ?_, fun hne hnadj ↦ ?_⟩
  · rw [transitionMatrix_apply_of_ne_zero Γ hpos.ne']
    have hne : τ ≠ σ := (SimpleGraph.ne_of_adj _ hadj).symm
    have hnum : |matrixH Γ k τ σ| = (n : ℝ)⁻¹ := by
      rw [matrixH_apply]
      simp only [hne, ↓reduceIte, zero_sub, abs_neg, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hn_pos.le),
        abs_laplacianMatrix_apply_adj Γ hk hadj.symm, mul_one]
    rw [hnum, hden_eq]
    field_simp [hn_pos.ne']
  · subst heq
    rw [transitionMatrix_apply_of_ne_zero Γ hpos.ne']
    have hleR : (upDegree Γ σ.val : ℝ) + k + 1 ≤ (n : ℝ) := by exact_mod_cast hlt.le
    have hnum : |matrixH Γ k σ σ| = ((n : ℝ) - upDegree Γ σ.val - k - 1) / (n : ℝ) := by
      have hm : matrixH Γ k σ σ = ((n : ℝ) - upDegree Γ σ.val - k - 1) / (n : ℝ) := by
        rw [matrixH_apply, laplacianMatrix_apply_diag Γ hk σ]
        simp only [↓reduceIte]
        field_simp [hn_pos.ne']
        ring
      rw [hm]
      exact abs_of_nonneg (div_nonneg (by linarith) hn_pos.le)
    rw [hnum, hden_eq]
    field_simp [hn_pos.ne']
  · rw [transitionMatrix_apply_of_ne_zero Γ hpos.ne']
    have hne' : τ ≠ σ := fun h ↦ hne h.symm
    have hnum : |matrixH Γ k τ σ| = 0 := by
      rw [matrixH_apply, laplacianMatrix_apply_other Γ hk hne' (fun h ↦ hnadj h.symm)]
      simp [hne']
    rw [hnum, zero_div]

/-- Counterexample to the literal `\sigma = \tau` numerator `n - d_{\mathrm{up}}(\sigma) - k`
printed in Theorem 4(b) (`main.tex:242`): on `n = 3, k = 1` with a single edge `{0, 1}`,
`P_{\sigma\sigma} = 1`, whereas the literal formula gives `(3 - 0 - 1) / (3 + 0 - 0 - 1 - 1) = 2`.
See `README.md` (`## Formalization Notes`). -/
theorem transitionMatrix_literal_formula_counterexample :
    ∃ (Γ : PreAbstractSimplicialComplex (Fin 3)) (σ : KSimplex Γ 1),
      upDegree Γ σ.val + 1 + 1 < 3 ∧
      transitionMatrix Γ 1 σ σ = 1 ∧
      ((3 : ℝ) - (upDegree Γ σ.val : ℝ) - 1) /
        ((3 : ℝ) + (simplexDeg Γ 1 σ : ℝ) - (upDegree Γ σ.val : ℝ) - 1 - 1) = 2 ∧
      transitionMatrix Γ 1 σ σ ≠
        ((3 : ℝ) - (upDegree Γ σ.val : ℝ) - 1) /
          ((3 : ℝ) + (simplexDeg Γ 1 σ : ℝ) - (upDegree Γ σ.val : ℝ) - 1 - 1) := by
  let e : Finset (Fin 3) := {0, 1}
  let Γ : PreAbstractSimplicialComplex (Fin 3) :=
    { faces := {s : Finset (Fin 3) | s.Nonempty ∧ s ⊆ e}
      isRelLowerSet_faces := fun _ hs ↦ ⟨hs.1, fun _ hts ht ↦ ⟨ht, hts.trans hs.2⟩⟩ }
  let σ : KSimplex Γ 1 := ⟨e, ⟨by simp [e], Finset.Subset.rfl⟩, by decide⟩
  have hup : upDegree Γ σ.val = 0 := by
    rw [upDegree_eq_zero_iff]
    intro v hv hmem
    have hsub : insert v e ⊆ e := hmem.2
    exact hv (hsub (Finset.mem_insert_self v e))
  have hdeg : simplexDeg Γ 1 σ = 0 := by
    classical
    rw [simplexDeg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro τ _ hadj
    have hsub : τ.val ⊆ e := τ.mem_faces.2
    have heq : τ.val = e := Finset.eq_of_subset_of_card_le hsub (by rw [τ.card_eq]; decide)
    exact (SimpleGraph.ne_of_adj _ hadj) (KSimplex.ext heq.symm)
  have hlt : upDegree Γ σ.val + 1 + 1 < 3 := by omega
  have hP : transitionMatrix Γ 1 σ σ = 1 := by
    rw [(transitionMatrix_eq Γ (by omega) hlt σ).2.1 rfl]
    simp [hup, hdeg]
    norm_num
  refine ⟨Γ, σ, hlt, hP, ?_, ?_⟩
  · simp [hup, hdeg]
    norm_num
  · rw [hP]
    simp [hup, hdeg]
    norm_num

/-- Theorem 4(c), general case (`main.tex:246`):
every `k`-simplex has degree at most `(n - k - 1)(k + 1)` in `G(S_k)`. -/
theorem simplexDeg_le_general {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (σ : KSimplex Γ k) :
    simplexDeg Γ k σ ≤ (n - k - 1) * (k + 1) := by
  classical
  rw [simplexDeg_eq_card_filter]
  let T := σ.valᶜ ×ˢ σ.val
  have hcardT : T.card = (n - k - 1) * (k + 1) := by
    rw [Finset.card_product, σ.card_eq]
    have hcompl : σ.valᶜ.card + σ.val.card = n := by simp [Fintype.card_fin]
    rw [σ.card_eq] at hcompl
    have : σ.valᶜ.card = n - k - 1 := by omega
    rw [this]
  rw [← hcardT]
  have h0 : 0 < n := by
    have := σ.val.card_le_univ
    rw [σ.card_eq, Fintype.card_fin] at this
    omega
  let f : KSimplex Γ k → Fin n × Fin n := fun τ ↦
    if h : (τ.val \ σ.val).Nonempty ∧ (σ.val \ τ.val).Nonempty then
      ((τ.val \ σ.val).min' h.1, (σ.val \ τ.val).min' h.2)
    else (⟨0, h0⟩, ⟨0, h0⟩)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      simplexGraph_adj_iff] at hτ
    have hc1 : (τ.val \ σ.val).card = 1 := by
      have := Finset.card_sdiff_add_card_inter τ.val σ.val
      rw [Finset.inter_comm, hτ.1, τ.card_eq] at this
      omega
    have hc2 : (σ.val \ τ.val).card = 1 := by
      have := Finset.card_sdiff_add_card_inter σ.val τ.val
      rw [hτ.1, σ.card_eq] at this
      omega
    have hne1 : (τ.val \ σ.val).Nonempty := Finset.card_pos.mp (by omega)
    have hne2 : (σ.val \ τ.val).Nonempty := Finset.card_pos.mp (by omega)
    simp only [f, hne1, hne2, and_self, ↓reduceDIte, Finset.mem_coe, T, Finset.mem_product,
      Finset.mem_compl]
    exact ⟨(Finset.mem_sdiff.mp (Finset.min'_mem _ hne1)).2,
      (Finset.mem_sdiff.mp (Finset.min'_mem _ hne2)).1⟩
  · intro τ₁ hτ₁ τ₂ hτ₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
    have getPair : ∀ τ : KSimplex Γ k, (simplexGraph Γ k).Adj σ τ →
        ∃ (v u : Fin n), τ.val \ σ.val = {v} ∧ σ.val \ τ.val = {u} ∧
          τ.val = insert v (σ.val.erase u) := by
      intro τ hτ
      rw [simplexGraph_adj_iff] at hτ
      have hc1 : (τ.val \ σ.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter τ.val σ.val
        rw [Finset.inter_comm, hτ.1, τ.card_eq] at this; omega
      have hc2 : (σ.val \ τ.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter σ.val τ.val
        rw [hτ.1, σ.card_eq] at this; omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc2
      have hvmem : v ∈ τ.val \ σ.val := by rw [hv]; simp
      have humem : u ∈ σ.val \ τ.val := by rw [hu]; simp
      refine ⟨v, u, hv, hu, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hxτ
        by_cases hxσ : x ∈ σ.val
        · right
          exact ⟨fun hxu ↦ (Finset.mem_sdiff.mp humem).2 (hxu ▸ hxτ), hxσ⟩
        · left
          have : x ∈ τ.val \ σ.val := Finset.mem_sdiff.mpr ⟨hxτ, hxσ⟩
          rw [hv, Finset.mem_singleton] at this
          exact this
      · intro hx
        rcases hx with hxv | ⟨hxu, hxσ⟩
        · rw [hxv]
          exact (Finset.mem_sdiff.mp hvmem).1
        · by_contra hxτ
          have : x ∈ σ.val \ τ.val := Finset.mem_sdiff.mpr ⟨hxσ, hxτ⟩
          rw [hu, Finset.mem_singleton] at this
          exact hxu this
    obtain ⟨v₁, u₁, hv₁, hu₁, heq₁⟩ := getPair τ₁ hτ₁
    obtain ⟨v₂, u₂, hv₂, hu₂, heq₂⟩ := getPair τ₂ hτ₂
    have hne1 : (τ₁.val \ σ.val).Nonempty ∧ (σ.val \ τ₁.val).Nonempty := by
      rw [hv₁, hu₁]; exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _⟩
    have hne2 : (τ₂.val \ σ.val).Nonempty ∧ (σ.val \ τ₂.val).Nonempty := by
      rw [hv₂, hu₂]; exact ⟨Finset.singleton_nonempty _, Finset.singleton_nonempty _⟩
    simp only [f, hne1.1, hne1.2, hne2.1, hne2.2, and_self, ↓reduceDIte, Prod.mk.injEq] at hfeq
    have hv : v₁ = v₂ := by simpa [hv₁, hv₂] using hfeq.1
    have hu : u₁ = u₂ := by simpa [hu₁, hu₂] using hfeq.2
    exact KSimplex.ext (by rw [heq₁, heq₂, hv, hu])

/-- Theorem 4(c), general maximum degree bound (`main.tex:246`). -/
theorem maxSimplexDeg_le_general {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    maxSimplexDeg Γ k ≤ (n - k - 1) * (k + 1) :=
  maxSimplexDeg_le_of_forall Γ fun σ ↦ simplexDeg_le_general Γ σ

/-- Theorem 4(c), clique complex case (`main.tex:246`):
for the clique complex of a graph `G` on `n` vertices, every `k`-simplex has degree at most
`n - k - 1` in `G(S_k)`. -/
theorem simplexDeg_le_cliqueComplex {n k : ℕ} (G : SimpleGraph (Fin n))
    (σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k) :
    simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ ≤ n - k - 1 := by
  classical
  let Γ := (cliqueComplex G).toPreAbstractSimplicialComplex
  rw [simplexDeg_eq_card_filter]
  have hcompl : σ.valᶜ.card = n - k - 1 := by
    have h := Finset.card_compl_add_card σ.val
    rw [Fintype.card_fin, σ.card_eq] at h
    omega
  rw [← hcompl]
  have h0 : 0 < n := by
    have := σ.val.card_le_univ
    rw [σ.card_eq, Fintype.card_fin] at this
    omega
  let f : KSimplex Γ k → Fin n := fun τ ↦
    if h : (τ.val \ σ.val).Nonempty then (τ.val \ σ.val).min' h else ⟨0, h0⟩
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      simplexGraph_adj_iff] at hτ
    have hc1 : (τ.val \ σ.val).card = 1 := by
      have := Finset.card_sdiff_add_card_inter τ.val σ.val
      rw [Finset.inter_comm, hτ.1, τ.card_eq] at this; omega
    have hne1 : (τ.val \ σ.val).Nonempty := Finset.card_pos.mp (by omega)
    simp only [f, hne1, ↓reduceDIte, Finset.mem_coe, Finset.mem_compl]
    exact (Finset.mem_sdiff.mp (Finset.min'_mem _ hne1)).2
  · intro τ₁ hτ₁ τ₂ hτ₂ hfeq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hτ₁ hτ₂
    have getV : ∀ τ : KSimplex Γ k, (simplexGraph Γ k).Adj σ τ →
        ∃ (v u : Fin n), v ∉ σ.val ∧ u ∈ σ.val ∧ τ.val \ σ.val = {v} ∧
          σ.val \ τ.val = {u} ∧ τ.val = insert v (σ.val.erase u) := by
      intro τ hτ
      rw [simplexGraph_adj_iff] at hτ
      have hc1 : (τ.val \ σ.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter τ.val σ.val
        rw [Finset.inter_comm, hτ.1, τ.card_eq] at this; omega
      have hc2 : (σ.val \ τ.val).card = 1 := by
        have := Finset.card_sdiff_add_card_inter σ.val τ.val
        rw [hτ.1, σ.card_eq] at this; omega
      obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hc2
      have hvmem : v ∈ τ.val \ σ.val := by rw [hv]; simp
      have humem : u ∈ σ.val \ τ.val := by rw [hu]; simp
      refine ⟨v, u, (Finset.mem_sdiff.mp hvmem).2, (Finset.mem_sdiff.mp humem).1, hv, hu, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_erase]
      constructor
      · intro hxτ
        by_cases hxσ : x ∈ σ.val
        · right
          exact ⟨fun hxu ↦ (Finset.mem_sdiff.mp humem).2 (hxu ▸ hxτ), hxσ⟩
        · left
          have : x ∈ τ.val \ σ.val := Finset.mem_sdiff.mpr ⟨hxτ, hxσ⟩
          rw [hv, Finset.mem_singleton] at this
          exact this
      · intro hx
        rcases hx with hxv | ⟨hxu, hxσ⟩
        · rw [hxv]
          exact (Finset.mem_sdiff.mp hvmem).1
        · by_contra hxτ
          have : x ∈ σ.val \ τ.val := Finset.mem_sdiff.mpr ⟨hxσ, hxτ⟩
          rw [hu, Finset.mem_singleton] at this
          exact hxu this
    obtain ⟨v₁, u₁, hv₁σ, hu₁σ, hsd₁, _, heq₁⟩ := getV τ₁ hτ₁
    obtain ⟨v₂, u₂, _, hu₂σ, hsd₂, _, heq₂⟩ := getV τ₂ hτ₂
    have hne1 : (τ₁.val \ σ.val).Nonempty := by rw [hsd₁]; exact Finset.singleton_nonempty _
    have hne2 : (τ₂.val \ σ.val).Nonempty := by rw [hsd₂]; exact Finset.singleton_nonempty _
    simp only [f, hne1, hne2, ↓reduceDIte] at hfeq
    have hv : v₁ = v₂ := by simpa [hsd₁, hsd₂] using hfeq
    subst hv
    by_contra hne_τ
    have hu_ne : u₁ ≠ u₂ := fun hu ↦ hne_τ (KSimplex.ext (by rw [heq₁, heq₂, hu]))
    have hcl1 : G.IsClique (τ₁.val : Set (Fin n)) :=
      (mem_cliqueComplex_toPre_iff G τ₁.val).mp τ₁.mem_faces |>.2
    have hcl2 : G.IsClique (τ₂.val : Set (Fin n)) :=
      (mem_cliqueComplex_toPre_iff G τ₂.val).mp τ₂.mem_faces |>.2
    have hclσ : G.IsClique (σ.val : Set (Fin n)) :=
      (mem_cliqueComplex_toPre_iff G σ.val).mp σ.mem_faces |>.2
    have hadj_all : ∀ w ∈ σ.val, G.Adj v₁ w := by
      intro w hw
      by_cases hwu : w = u₁
      · subst hwu
        have hw2 : w ∈ τ₂.val := by
          rw [heq₂]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hu_ne, hu₁σ⟩)
        have hv2 : v₁ ∈ τ₂.val := by rw [heq₂]; exact Finset.mem_insert_self _ _
        exact hcl2 hv2 hw2 (fun h ↦ hv₁σ (h ▸ hu₁σ))
      · have hw1 : w ∈ τ₁.val := by
          rw [heq₁]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hwu, hw⟩)
        have hv1 : v₁ ∈ τ₁.val := by rw [heq₁]; exact Finset.mem_insert_self _ _
        exact hcl1 hv1 hw1 (fun h ↦ hv₁σ (h ▸ hw))
    have hunion_eq : σ.val ∪ τ₁.val = insert v₁ σ.val := by
      ext x
      simp only [Finset.mem_union, Finset.mem_insert, heq₁, Finset.mem_erase]
      tauto
    have hunion_cl : G.IsClique ((σ.val ∪ τ₁.val : Finset (Fin n)) : Set (Fin n)) := by
      rw [hunion_eq, Finset.coe_insert]
      exact hclσ.insert fun w hw _ ↦ hadj_all w hw
    rw [simplexGraph_adj_iff] at hτ₁
    exact hτ₁.2 ((mem_cliqueComplex_toPre_iff G _).mpr
      ⟨σ.nonempty.mono Finset.subset_union_left, hunion_cl⟩)

/-- Theorem 4(c), clique complex maximum degree bound (`main.tex:246`). -/
theorem maxSimplexDeg_le_cliqueComplex {n k : ℕ} (G : SimpleGraph (Fin n)) :
    maxSimplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k ≤ n - k - 1 :=
  maxSimplexDeg_le_of_forall _ fun σ ↦ simplexDeg_le_cliqueComplex G σ

/-! ### Column `1`-Norm Upper Bounds -/

/-- General simplicial complex column `1`-norm bound: `\|H\ket{\sigma}\|_1 \le k + 2`
(`main.tex:360`). -/
theorem colOneNormH_le_k_add_two {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) (σ : KSimplex Γ k) :
    colOneNormH Γ k σ ≤ (k : ℝ) + 2 := by
  have hkn : k + 1 ≤ n := by
    have := σ.val.card_le_univ
    rw [σ.card_eq, Fintype.card_fin] at this
    exact this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [colOneNormH_eq Γ hk σ]
  have hdeg : (simplexDeg Γ k σ : ℝ) ≤ ((n : ℝ) - k - 1) * ((k : ℝ) + 1) := by
    have h := simplexDeg_le_general Γ σ
    have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : (simplexDeg Γ k σ : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [hcast, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hup : (0 : ℝ) ≤ (upDegree Γ σ.val : ℝ) := Nat.cast_nonneg _
  have hnum : (simplexDeg Γ k σ : ℝ) - (upDegree Γ σ.val : ℝ) - k - 1 ≤
      (n : ℝ) * ((k : ℝ) + 1) := by nlinarith
  have hmul : (n : ℝ)⁻¹ * ((simplexDeg Γ k σ : ℝ) - (upDegree Γ σ.val : ℝ) - k - 1) ≤
      (n : ℝ)⁻¹ * ((n : ℝ) * ((k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hn_pos.le)
  have hsimp : 1 + (n : ℝ)⁻¹ * ((n : ℝ) * ((k : ℝ) + 1)) = (k : ℝ) + 2 := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- General simplicial complex column `1`-norm bound `\|H\ket{\sigma}\|_1 \le n`
(`main.tex:175, 458`). -/
theorem colOneNormH_le_n {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) (σ : KSimplex Γ k) :
    colOneNormH Γ k σ ≤ (n : ℝ) := by
  have hkn : k + 1 ≤ n := by
    have := σ.val.card_le_univ
    rw [σ.card_eq, Fintype.card_fin] at this
    exact this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [colOneNormH_eq Γ hk σ]
  have hdeg : (simplexDeg Γ k σ : ℝ) ≤ ((n : ℝ) - k - 1) * ((k : ℝ) + 1) := by
    have h := simplexDeg_le_general Γ σ
    have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : (simplexDeg Γ k σ : ℝ) ≤ ((n - k - 1 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    rw [hcast, Nat.cast_add, Nat.cast_one] at h1
    exact h1
  have hup : (0 : ℝ) ≤ (upDegree Γ σ.val : ℝ) := Nat.cast_nonneg _
  have hknR : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hkn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hquad : ((n : ℝ) - k - 1) * ((k : ℝ) + 1) - k - 1 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    nlinarith [sq_nonneg ((n : ℝ) - 2 * ((k : ℝ) + 1)), sq_nonneg ((n : ℝ) - 1)]
  have hnum : (simplexDeg Γ k σ : ℝ) - (upDegree Γ σ.val : ℝ) - k - 1 ≤
      (n : ℝ) * ((n : ℝ) - 1) := by linarith
  have hmul : (n : ℝ)⁻¹ * ((simplexDeg Γ k σ : ℝ) - (upDegree Γ σ.val : ℝ) - k - 1) ≤
      (n : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ) - 1)) :=
    mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hn_pos.le)
  have hsimp : 1 + (n : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ) - 1)) = (n : ℝ) := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- Clique complex column `1`-norm bound: `\|H\ket{\sigma}\|_1 \le 2(1 - \frac{k+1}{n})`
(`main.tex:364`). -/
theorem colOneNormH_cliqueComplex_le {n k : ℕ} (G : SimpleGraph (Fin n))
    (hk : 0 < k) (σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k) :
    colOneNormH (cliqueComplex G).toPreAbstractSimplicialComplex k σ ≤
      2 * (1 - ((k : ℝ) + 1) / (n : ℝ)) := by
  have hkn : k + 1 ≤ n := by
    have := σ.val.card_le_univ
    rw [σ.card_eq, Fintype.card_fin] at this
    exact this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [colOneNormH_eq _ hk σ]
  have hdeg : (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤
      (n : ℝ) - k - 1 := by
    have h := simplexDeg_le_cliqueComplex G σ
    have hcast : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) ≤
        ((n - k - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rwa [hcast] at h1
  have hup : (0 : ℝ) ≤ (upDegree (cliqueComplex G).toPreAbstractSimplicialComplex σ.val : ℝ) :=
    Nat.cast_nonneg _
  have hnum : (simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) -
      (upDegree (cliqueComplex G).toPreAbstractSimplicialComplex σ.val : ℝ) - k - 1 ≤
      (n : ℝ) - 2 * ((k : ℝ) + 1) := by linarith
  have hmul : (n : ℝ)⁻¹ *
      ((simplexDeg (cliqueComplex G).toPreAbstractSimplicialComplex k σ : ℝ) -
        (upDegree (cliqueComplex G).toPreAbstractSimplicialComplex σ.val : ℝ) - k - 1) ≤
      (n : ℝ)⁻¹ * ((n : ℝ) - 2 * ((k : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hn_pos.le)
  have hsimp : 1 + (n : ℝ)⁻¹ * ((n : ℝ) - 2 * ((k : ℝ) + 1)) =
      2 * (1 - ((k : ℝ) + 1) / (n : ℝ)) := by
    field_simp [hn_pos.ne']; ring
  linarith

/-- Clique complex column `1`-norm bound `\|H\ket{\sigma}\|_1 \le 2` (`main.tex:175, 458`). -/
theorem colOneNormH_cliqueComplex_le_two {n k : ℕ} (G : SimpleGraph (Fin n))
    (hk : 0 < k) (σ : KSimplex (cliqueComplex G).toPreAbstractSimplicialComplex k) :
    colOneNormH (cliqueComplex G).toPreAbstractSimplicialComplex k σ ≤ 2 := by
  have h := colOneNormH_cliqueComplex_le G hk σ
  have hnn : (0 : ℝ) ≤ ((k : ℝ) + 1) / (n : ℝ) := div_nonneg (by positivity) (Nat.cast_nonneg n)
  linarith

end Papers.arxiv_2509_16171
