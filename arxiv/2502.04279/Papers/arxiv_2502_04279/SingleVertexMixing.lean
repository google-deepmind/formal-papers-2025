module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas C. Hull, Marcus Michelen, Corrine
   Yap, "On random locally flat-foldable origami", arXiv:2502.04279,
   https://arxiv.org/abs/2502.04279. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrigamiFlatFold.Basic
public import PaperLib.Combinatorics.OrigamiFlatFold.FaceFlip
public import PaperLib.Probability.MarkovChain.DirichletComparison
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import PaperLib.Probability.MarkovChain.HittingTimeMixing
public import Papers.arxiv_2502_04279.Prelims
public import Papers.arxiv_2502_04279.SingleVertexChain
public import Papers.arxiv_2502_04279.SingleVertexSampler

import PaperLib.Probability.MarkovChain.DisjointDecomposition
import PaperLib.Probability.MarkovChain.RelaxationTime
import PaperLib.Probability.MarkovProcess.IntertwiningDuality
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixing Time of the Face-Flip Markov Chain on $C_{2n}$

Formalizes the Dirichlet comparison, Peres--Sousi hitting-time transfer, and `O(n^5 log n)`
mixing bound of Section 4.2 (`\label{prop:single-vertex-MC}`, `main.tex:567-623`) of Hull,
Michelen, and Yap (`arXiv:2502.04279v1`), building on `Papers.arxiv_2502_04279.SingleVertexChain`:

- **Induced chain on $\Omega_M$ and Dirichlet comparison**: defines `c2nInducedMatrix` on
  `↥(omegaMFinset n)` and its pullback `c2nInducedMatrixOmega` on `OmegaM n`, proves
  `c2nLazyLumpMatrix hn x y ≤ 2 * c2nInducedMatrixOmega n x y` for `x ≠ y`, establishes
  primitivity and `1 / P_M.spectralGap ≤ O(n^3 log n)` via `dirichlet_spectralGap_comparison`
  (`α = 2`), and deduces `P_M.mixingTime (1 / 16) ≤ O(n^4 log n)`.
- **Irreducibility and hitting-time transfer on $C_{2n}$**: proves irreducibility of
  `faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)` for `1 ≤ n`, bounds hitting times into
  subsets of `Ω_M` via `Matrix.toReal_meanSetHittingTime_le_inducedChain` (`p₀ = 1 / (2 * n)`),
  extends to subsets of `Ω_V` via `c2nFlip` symmetry and superharmonic comparison, and bounds
  `(PaperLib.Probability.MarkovChain.maxHittingTime P hP (uniformDist _) (1 / 4)).toReal ≤`
  `O(n^5 log n)`.
- **Main theorems**: `prop_single_vertex_MC` (`2 ≤ n`, `O(n^5 log n)` mixing via
  `PaperLib.Probability.MarkovChain.exists_const_mixingTime_quarter_le_maxHittingTime`) and
  `singleVertex_mixingTime_one` (`mixingTime = 1` at `n = 1` via equivalence with
  `swapMatrixFinTwo.lazyChain`).

## Main declarations

- `Papers.arxiv_2502_04279.c2nInducedMatrix`,
  `Papers.arxiv_2502_04279.c2nInducedMatrixOmega`.
- `Papers.arxiv_2502_04279.offdiag_c2nLazyLump_le_two_mul_induced`,
  `Papers.arxiv_2502_04279.isPrimitive_c2nInducedMatrixOmega`,
  `Papers.arxiv_2502_04279.isIrreducible_faceFlipMatrix_c2n`.
- `Papers.arxiv_2502_04279.prop_single_vertex_MC`,
  `Papers.arxiv_2502_04279.singleVertex_mixingTime_one`.

## Source correspondence

- `\label{prop:single-vertex-MC}`: `prop_single_vertex_MC` (`2 ≤ n`),
  `singleVertex_mixingTime_one` (`n = 1`).

## Formalization notes

- See `Papers.arxiv_2502_04279.SingleVertexChain` for the sharp `1 / (2 * n)` entry bound
  (`main.tex:613`, `exit_prob_one_div_n_counterexample`).
- Our comparison step uses `c2nLazyLumpMatrix` (`lazyAdjTranspositionMatrix (2 * n)` lumped onto
  `OmegaM n`) with factor `α = 2`, since `1 / (2 * (2 * n - 1)) ≤ 2 * (1 / (4 * n))` for `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2502_04279

open Finset Matrix OrigamiFlatFold ProbabilityTheory
open scoped BigOperators

/-! ### 4.2.3 Induced chain on $\Omega_M$, Dirichlet comparison, and spectral bounds -/

/-- Induced Markov chain `P_M` of the `C_{2n}` face-flip chain on `↥(omegaMFinset n)`. -/
noncomputable def c2nInducedMatrix (n : ℕ) :
    Matrix ↥(omegaMFinset n) ↥(omegaMFinset n) ℝ :=
  (faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)).inducedChain (omegaMFinset n)

lemma c2nInducedMatrix_def (n : ℕ) :
    c2nInducedMatrix n =
      (faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)).inducedChain (omegaMFinset n) := by
  rfl

/-- Pullback of `c2nInducedMatrix n` onto `OmegaM n` along `omegaMEquivFinset n`. -/
noncomputable def c2nInducedMatrixOmega (n : ℕ) : Matrix (OmegaM n) (OmegaM n) ℝ :=
  Matrix.of fun x y ↦ c2nInducedMatrix n (omegaMEquivFinset n x) (omegaMEquivFinset n y)

lemma c2nInducedMatrixOmega_apply (n : ℕ) (x y : OmegaM n) :
    c2nInducedMatrixOmega n x y =
      c2nInducedMatrix n (omegaMEquivFinset n x) (omegaMEquivFinset n y) := by rfl

theorem isStochasticMatrix_c2nInducedMatrix {n : ℕ} (hn : 1 ≤ n) :
    IsStochasticMatrix (c2nInducedMatrix n) := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  rw [c2nInducedMatrix_def]
  exact Matrix.isStochasticMatrix_inducedChain
    (isStochasticMatrix_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n))
    (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))
    (fun z _ ↦ one_div_two_mul_le_sum_omegaMFinset_faceFlipMatrix hn z)

theorem isStochasticMatrix_c2nInducedMatrixOmega {n : ℕ} (hn : 1 ≤ n) :
    IsStochasticMatrix (c2nInducedMatrixOmega n) :=
  isStochasticMatrix_of_equiv (omegaMEquivFinset n).symm (Q := c2nInducedMatrixOmega n)
    (fun x y ↦ by
      rw [c2nInducedMatrixOmega_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    (isStochasticMatrix_c2nInducedMatrix hn)

theorem half_le_diag_c2nInducedMatrix {n : ℕ} (hn : 1 ≤ n) (x : ↥(omegaMFinset n)) :
    (1 / 2 : ℝ) ≤ c2nInducedMatrix n x x := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  rw [c2nInducedMatrix_def]
  exact Matrix.half_le_diag_inducedChain
    (isStochasticMatrix_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n))
    (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))
    (fun z _ ↦ one_div_two_mul_le_sum_omegaMFinset_faceFlipMatrix hn z)
    (fun z _ ↦ half_le_diag_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) z) x

theorem half_le_diag_c2nInducedMatrixOmega {n : ℕ} (hn : 1 ≤ n) (x : OmegaM n) :
    (1 / 2 : ℝ) ≤ c2nInducedMatrixOmega n x x := by
  rw [c2nInducedMatrixOmega_apply]
  exact half_le_diag_c2nInducedMatrix hn _

private lemma uniformDist_omegaMFinset_eq {n : ℕ} (hn : 1 ≤ n) (x : ↥(omegaMFinset n)) :
    uniformDist (Subtype (C2nValid n)) x.1 /
        ∑ y ∈ omegaMFinset n, uniformDist (Subtype (C2nValid n)) y =
      uniformDist ↥(omegaMFinset n) x := by
  rw [sum_omegaMFinset_uniformDist hn, uniformDist_apply, uniformDist_apply, Fintype.card_coe,
    ← two_mul_card_omegaMFinset hn]
  have hpos : ((omegaMFinset n).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (omegaMFinset_nonempty hn).card_pos.ne'
  push_cast
  field_simp

theorem isReversibleMeasure_c2nInducedMatrix {n : ℕ} (hn : 1 ≤ n) :
    IsReversibleMeasure (c2nInducedMatrix n) (uniformDist ↥(omegaMFinset n)) := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  have hrev := Matrix.isReversibleMeasure_inducedChain
    (isStochasticMatrix_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n))
    (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))
    (fun z _ ↦ one_div_two_mul_le_sum_omegaMFinset_faceFlipMatrix hn z)
    (isReversibleMeasure_faceFlipMatrix_uniformDist (C2nValid n) (c2nFaceBoundary n))
    (by rw [sum_omegaMFinset_uniformDist hn]; norm_num)
  intro x y
  have hxy := hrev x y
  dsimp only at hxy
  rw [← c2nInducedMatrix_def, uniformDist_omegaMFinset_eq hn x,
    uniformDist_omegaMFinset_eq hn y] at hxy
  exact hxy

theorem isReversibleMeasure_c2nInducedMatrixOmega {n : ℕ} (hn : 1 ≤ n) :
    IsReversibleMeasure (c2nInducedMatrixOmega n) (uniformDist (OmegaM n)) := by
  have hrev := isReversibleMeasure_of_equiv (omegaMEquivFinset n).symm
    (Q := c2nInducedMatrixOmega n)
    (fun x y ↦ by
      rw [c2nInducedMatrixOmega_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    (isReversibleMeasure_c2nInducedMatrix hn)
  have hdist : uniformDist ↥(omegaMFinset n) ∘ ⇑(omegaMEquivFinset n).symm.symm =
      uniformDist (OmegaM n) := by
    ext x
    simp only [Function.comp_apply, Equiv.symm_symm, uniformDist_apply,
      Fintype.card_congr (omegaMEquivFinset n)]
  rw [hdist] at hrev
  exact hrev

private lemma creaseSign_flip_eq_of_ne {a b : CreaseSign} (h : a ≠ b) : a.flip = b :=
  (CreaseSign.eq_flip_of_ne h.symm).symm

theorem offdiag_c2nLazyLump_le_two_mul_induced {n : ℕ} (hn : 1 ≤ n)
    {x y : OmegaM n} (hxy : x ≠ y) :
    c2nLazyLumpMatrix hn x y ≤ 2 * c2nInducedMatrixOmega n x y := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  rw [c2nLazyLumpMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy), zero_add,
    c2nAdjLumpMatrix_apply]
  let S := Finset.univ.filter fun i : Fin (2 * n - 1) ↦ c2nAdjSwap hn x i = y
  by_cases hS : S.Nonempty
  · obtain ⟨i₀, hi₀⟩ := hS
    have hi₀_eq : c2nAdjSwap hn x i₀ = y := (Finset.mem_filter.mp hi₀).2
    have huniq : ∀ i ∈ S, i = i₀ := by
      intro i hi
      have hi_eq : c2nAdjSwap hn x i = y := (Finset.mem_filter.mp hi).2
      have hdiff : ∀ k ∈ S, x.1.1 ⟨k.1, by omega⟩ ≠ x.1.1 ⟨k.1 + 1, by omega⟩ := by
        intro k hk heq
        have hk_eq : c2nAdjSwap hn x k = y := (Finset.mem_filter.mp hk).2
        apply hxy
        rw [← hk_eq]
        refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
        rw [c2nAdjSwap_apply]
        by_cases hj1 : j = ⟨k.1, by omega⟩
        · subst hj1; simp [heq]
        · by_cases hj2 : j = ⟨k.1 + 1, by omega⟩
          · subst hj2; simp [heq]
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      rcases lt_trichotomy i.1 i₀.1 with hlt | heq | hgt
      · exfalso
        have hne_i : x.1.1 ⟨i.1, by omega⟩ ≠ x.1.1 ⟨i.1 + 1, by omega⟩ := hdiff i hi
        have h1 : y.1.1 ⟨i.1, by omega⟩ = x.1.1 ⟨i.1 + 1, by omega⟩ := by
          rw [← hi_eq, c2nAdjSwap_apply, Equiv.swap_apply_left]
        have hne1 : (⟨i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨i₀.1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨i.1, by omega⟩ : Fin (2 * n)) ≠ ⟨i₀.1 + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have h2 : y.1.1 ⟨i.1, by omega⟩ = x.1.1 ⟨i.1, by omega⟩ := by
          rw [← hi₀_eq, c2nAdjSwap_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact hne_i (h2.symm.trans h1)
      · exact Fin.ext heq
      · exfalso
        have hne_i0 : x.1.1 ⟨i₀.1, by omega⟩ ≠ x.1.1 ⟨i₀.1 + 1, by omega⟩ := hdiff i₀ hi₀
        have h1 : y.1.1 ⟨i₀.1, by omega⟩ = x.1.1 ⟨i₀.1 + 1, by omega⟩ := by
          rw [← hi₀_eq, c2nAdjSwap_apply, Equiv.swap_apply_left]
        have hne1 : (⟨i₀.1, by omega⟩ : Fin (2 * n)) ≠ ⟨i.1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨i₀.1, by omega⟩ : Fin (2 * n)) ≠ ⟨i.1 + 1, by omega⟩ :=
          Fin.ne_of_val_ne (by dsimp; omega)
        have h2 : y.1.1 ⟨i₀.1, by omega⟩ = x.1.1 ⟨i₀.1, by omega⟩ := by
          rw [← hi_eq, c2nAdjSwap_apply, Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        exact hne_i0 (h2.symm.trans h1)
    have hcard : S.card = 1 := Finset.card_eq_one.mpr ⟨i₀, Finset.ext fun i ↦
      ⟨fun hi ↦ Finset.mem_singleton.mpr (huniq i hi),
       fun hi ↦ (Finset.mem_singleton.mp hi) ▸ hi₀⟩⟩
    change (1 / 2 : ℝ) * ((1 / ((2 * n - 1 : ℕ) : ℝ)) * (S.card : ℝ)) ≤
      2 * c2nInducedMatrixOmega n x y
    rw [hcard, Nat.cast_one, mul_one]
    have hne_sub : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hle_ind : faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) x.1 y.1 ≤
        c2nInducedMatrixOmega n x y := by
      rw [c2nInducedMatrixOmega_apply, c2nInducedMatrix_def,
        ← omegaMEquivFinset_val x, ← omegaMEquivFinset_val y]
      exact Matrix.le_inducedChain
        (isStochasticMatrix_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n))
        (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))
        (fun z _ ↦ one_div_two_mul_le_sum_omegaMFinset_faceFlipMatrix hn z)
        (omegaMEquivFinset n x) (omegaMEquivFinset n y)
    have hm : 0 < 2 * n := by omega
    let f₀ : Fin (2 * n) := ⟨i₀.1, by omega⟩
    let f₁ : Fin (2 * n) := ⟨i₀.1 + 1, by omega⟩
    have hsucc : cyclicSucc hm f₀ = f₁ := by
      apply Fin.ext
      rw [cyclicSucc_val]
      exact Nat.mod_eq_of_lt (by dsimp [f₀]; omega)
    have hflip : faceFlip (c2nFaceBoundary n) f₀ x.1.1 = y.1.1 := by
      have hdiff0 : x.1.1 f₀ ≠ x.1.1 f₁ := by
        intro heq
        apply hxy
        rw [← hi₀_eq]
        refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
        rw [c2nAdjSwap_apply]
        by_cases hj1 : j = f₀
        · subst hj1; simp [f₀, f₁, heq]
        · by_cases hj2 : j = f₁
          · subst hj2; simp [f₀, f₁, heq]
          · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
      ext j
      rw [← hi₀_eq, c2nAdjSwap_apply]
      by_cases hj1 : j = f₀
      · subst hj1
        rw [faceFlip_apply_mem _ _ _ ((mem_c2nFaceBoundary hm f₀ f₀).mpr (Or.inl rfl)),
          Equiv.swap_apply_left]
        exact creaseSign_flip_eq_of_ne hdiff0
      · by_cases hj2 : j = f₁
        · subst hj2
          rw [faceFlip_apply_mem _ _ _ ((mem_c2nFaceBoundary hm f₀ f₁).mpr (Or.inr hsucc.symm)),
            Equiv.swap_apply_right]
          exact creaseSign_flip_eq_of_ne hdiff0.symm
        · have hnot : j ∉ c2nFaceBoundary n f₀ := by
            rw [mem_c2nFaceBoundary hm, hsucc]
            exact fun h ↦ h.elim hj1 hj2
          rw [faceFlip_apply_notMem _ _ _ hnot, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    have hP : (1 : ℝ) / (4 * (n : ℝ)) ≤
        faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) x.1 y.1 := by
      rw [faceFlipMatrix_apply_of_ne _ _ hne_sub, Fintype.card_fin]
      have hpos : (1 : ℝ) ≤ ((Finset.univ.filter fun f : Fin (2 * n) ↦
          faceFlip (c2nFaceBoundary n) f x.1.1 = y.1.1).card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip⟩⟩
      calc (1 : ℝ) / (4 * (n : ℝ))
          = (1 / (2 * ((2 * n : ℕ) : ℝ))) * 1 := by push_cast; ring
        _ ≤ (1 / (2 * ((2 * n : ℕ) : ℝ))) * _ := mul_le_mul_of_nonneg_left hpos (by positivity)
    have hnum : (1 / 2 : ℝ) * (1 / ((2 * n - 1 : ℕ) : ℝ)) ≤ 2 * (1 / (4 * (n : ℝ))) := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hsub : ((2 * n - 1 : ℕ) : ℝ) = 2 * (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [hsub]
      have hpos1 : (0 : ℝ) < 2 * (n : ℝ) - 1 := by linarith
      have hpos2 : (0 : ℝ) < n := by linarith
      field_simp
      linarith
    linarith [hP, hle_ind]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    change (1 / 2 : ℝ) * ((1 / ((2 * n - 1 : ℕ) : ℝ)) * (S.card : ℝ)) ≤
      2 * c2nInducedMatrixOmega n x y
    rw [hS, Finset.card_empty, Nat.cast_zero, mul_zero, mul_zero]
    exact mul_nonneg (by norm_num) ((isStochasticMatrix_c2nInducedMatrixOmega hn).nonneg x y)

private lemma half_mul_c2nLazyLump_le_induced {n : ℕ} (hn : 1 ≤ n) (x y : OmegaM n) :
    (1 / 2 : ℝ) * c2nLazyLumpMatrix hn x y ≤ c2nInducedMatrixOmega n x y := by
  by_cases hxy : x = y
  · subst hxy
    have hle1 : c2nLazyLumpMatrix hn x x ≤ 1 := by
      have h := (isStochasticMatrix_c2nLazyLump hn).row_sum x
      rw [← h]
      exact Finset.single_le_sum (fun z _ ↦ (isStochasticMatrix_c2nLazyLump hn).nonneg x z)
        (Finset.mem_univ x)
    linarith [half_le_diag_c2nInducedMatrixOmega hn x]
  · linarith [offdiag_c2nLazyLump_le_two_mul_induced hn hxy]

private lemma half_pow_mul_c2nLazyLump_pow_le_induced {n : ℕ} (hn : 1 ≤ n) :
    ∀ (t : ℕ) (x y : OmegaM n),
      ((1 / 2 : ℝ) ^ t) * (c2nLazyLumpMatrix hn ^ t) x y ≤
        (c2nInducedMatrixOmega n ^ t) x y
  | 0, x, y => by
    simp only [pow_zero, Matrix.one_apply]
    split_ifs <;> simp
  | t + 1, x, y => by
    rw [pow_succ, pow_succ (c2nLazyLumpMatrix hn), pow_succ (c2nInducedMatrixOmega n),
      Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    have h1 : 0 ≤ (c2nLazyLumpMatrix hn ^ t) x z :=
      ((isStochasticMatrix_c2nLazyLump hn).pow t).nonneg x z
    have h2 : 0 ≤ c2nLazyLumpMatrix hn z y := (isStochasticMatrix_c2nLazyLump hn).nonneg z y
    have ih := half_pow_mul_c2nLazyLump_pow_le_induced hn t x z
    have hstep := half_mul_c2nLazyLump_le_induced hn z y
    calc (1 / 2 : ℝ) ^ t * (1 / 2 : ℝ) * ((c2nLazyLumpMatrix hn ^ t) x z *
          c2nLazyLumpMatrix hn z y)
        = ((1 / 2 : ℝ) ^ t * (c2nLazyLumpMatrix hn ^ t) x z) *
            ((1 / 2 : ℝ) * c2nLazyLumpMatrix hn z y) := by ring
      _ ≤ (c2nInducedMatrixOmega n ^ t) x z * c2nInducedMatrixOmega n z y :=
          mul_le_mul ih hstep (by positivity)
            (((isStochasticMatrix_c2nInducedMatrixOmega hn).pow t).nonneg x z)

theorem isPrimitive_c2nInducedMatrixOmega {n : ℕ} (hn : 1 ≤ n) :
    (c2nInducedMatrixOmega n).IsPrimitive := by
  obtain ⟨_, k, hk0, hk⟩ := isPrimitive_c2nLazyLump hn
  refine ⟨(isStochasticMatrix_c2nInducedMatrixOmega hn).nonneg, k, hk0, fun x y ↦ ?_⟩
  have hpos : 0 < ((1 / 2 : ℝ) ^ k) * (c2nLazyLumpMatrix hn ^ k) x y :=
    mul_pos (by positivity) (hk x y)
  exact lt_of_lt_of_le hpos (half_pow_mul_c2nLazyLump_pow_le_induced hn k x y)

theorem isPrimitive_c2nInducedMatrix {n : ℕ} (hn : 1 ≤ n) :
    (c2nInducedMatrix n).IsPrimitive :=
  Matrix.isPrimitive_of_equiv (omegaMEquivFinset n)
    (fun x y ↦ by rw [c2nInducedMatrixOmega_apply])
    (isPrimitive_c2nInducedMatrixOmega hn)

private lemma log_two_le_one : Real.log 2 ≤ 1 :=
  (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])

private lemma inv_spectralGap_c2nLazyLump_le :
    ∃ C > 0, ∀ {n : ℕ} (hn : 1 ≤ n), 2 ≤ n →
      1 / (c2nLazyLumpMatrix hn).spectralGap ≤ C * (n : ℝ) ^ 3 * Real.log n := by
  obtain ⟨C₀, hC₀, hmix⟩ := exists_const_mixingTime_c2nLazyLump_le
  refine ⟨1 + 32 * C₀, by positivity, fun {n} hn hn2 ↦ ?_⟩
  have : Nonempty (OmegaM n) := nonempty_omegaM hn
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := ProbabilityTheory.half_le_log_two
  have hlogn_ge : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by norm_num) (hlog2.trans hlogn_ge)
  have hspec := (mixingTime_spectral_bounds (isStochasticMatrix_c2nLazyLump hn)
    (isIrreducible_c2nLazyLump hn) (half_le_diag_c2nLazyLump hn)
    (isReversibleMeasure_c2nLazyLump hn) (isProbDist_uniformDist (OmegaM n))
    (ε := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).1
  rw [show (1 : ℝ) / (2 * (1 / 4 : ℝ)) = 2 by norm_num] at hspec
  have hinv_le : 1 / (c2nLazyLumpMatrix hn).spectralGap ≤
      1 + 2 * ((c2nLazyLumpMatrix hn).mixingTime (uniformDist (OmegaM n)) (1 / 4) : ℝ) := by
    by_cases h1 : 1 / (c2nLazyLumpMatrix hn).spectralGap ≤ 1
    · have : (0 : ℝ) ≤
          ((c2nLazyLumpMatrix hn).mixingTime (uniformDist (OmegaM n)) (1 / 4) : ℝ) :=
        Nat.cast_nonneg _
      linarith
    · push Not at h1
      have h1_nonneg : 0 ≤ 1 / (c2nLazyLumpMatrix hn).spectralGap - 1 := by linarith
      have hhalf : (1 / 2 : ℝ) * (1 / (c2nLazyLumpMatrix hn).spectralGap - 1) ≤
          (1 / (c2nLazyLumpMatrix hn).spectralGap - 1) * Real.log 2 := by
        nlinarith
      linarith
  have hlog2n : Real.log ((2 * n : ℕ) : ℝ) ≤ 2 * Real.log n := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) (by linarith)]
    linarith
  have hmix_bound : ((c2nLazyLumpMatrix hn).mixingTime (uniformDist (OmegaM n)) (1 / 4) : ℝ) ≤
      16 * C₀ * (n : ℝ) ^ 3 * Real.log n := by
    calc ((c2nLazyLumpMatrix hn).mixingTime (uniformDist (OmegaM n)) (1 / 4) : ℝ)
        ≤ C₀ * ((2 * n : ℕ) : ℝ) ^ 3 * Real.log ((2 * n : ℕ) : ℝ) := hmix hn
      _ = C₀ * (8 * (n : ℝ) ^ 3) * Real.log ((2 * n : ℕ) : ℝ) := by push_cast; ring
      _ ≤ C₀ * (8 * (n : ℝ) ^ 3) * (2 * Real.log n) :=
          mul_le_mul_of_nonneg_left hlog2n (by positivity)
      _ = 16 * C₀ * (n : ℝ) ^ 3 * Real.log n := by ring
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 3 * Real.log n := by
    have hn2sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 := by nlinarith
    have hlog_half : (1 / 2 : ℝ) ≤ Real.log n := hlog2.trans hlogn_ge
    nlinarith
  calc 1 / (c2nLazyLumpMatrix hn).spectralGap
      ≤ 1 + 2 * (16 * C₀ * (n : ℝ) ^ 3 * Real.log n) := by linarith
    _ ≤ (n : ℝ) ^ 3 * Real.log n + 32 * C₀ * (n : ℝ) ^ 3 * Real.log n := by linarith
    _ = (1 + 32 * C₀) * (n : ℝ) ^ 3 * Real.log n := by ring

private lemma inv_spectralGap_c2nInducedOmega_le :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → 2 ≤ n →
      1 / (c2nInducedMatrixOmega n).spectralGap ≤ C * (n : ℝ) ^ 3 * Real.log n := by
  obtain ⟨C₁, hC₁, hlazy⟩ := inv_spectralGap_c2nLazyLump_le
  refine ⟨2 * C₁, by positivity, fun {n} hn hn2 ↦ ?_⟩
  have : Nontrivial (OmegaM n) := nontrivial_omegaM hn2
  have hQ_prob : IsProbDist (uniformDist (OmegaM n)) := isProbDist_uniformDist (OmegaM n)
  have hQ_pos : ∀ x : OmegaM n, 0 < uniformDist (OmegaM n) x := fun x ↦ by
    rw [uniformDist_apply]
    exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hdir : ∀ f : OmegaM n → ℝ,
      (c2nLazyLumpMatrix hn).dirichletEnergy (uniformDist (OmegaM n)) f ≤
        2 * (c2nInducedMatrixOmega n).dirichletEnergy (uniformDist (OmegaM n)) f := by
    intro f
    have hhalf := Matrix.dirichletEnergy_le_of_offDiag_le (c := 1 / 2)
      (isStochasticMatrix_c2nInducedMatrixOmega hn)
      ((isReversibleMeasure_c2nInducedMatrixOmega hn).isStationaryMeasure
        (isStochasticMatrix_c2nInducedMatrixOmega hn))
      (isStochasticMatrix_c2nLazyLump hn)
      ((isReversibleMeasure_c2nLazyLump hn).isStationaryMeasure (isStochasticMatrix_c2nLazyLump hn))
      (fun x ↦ (hQ_pos x).le)
      (fun x y hxy ↦ by linarith [offdiag_c2nLazyLump_le_two_mul_induced hn hxy]) f
    linarith
  have hcomp := dirichlet_spectralGap_comparison (α := 2) (by norm_num)
    (isStochasticMatrix_c2nInducedMatrixOmega hn) (isReversibleMeasure_c2nInducedMatrixOmega hn)
    hQ_prob hQ_pos (isStochasticMatrix_c2nLazyLump hn) (isReversibleMeasure_c2nLazyLump hn)
    hQ_prob hQ_pos hdir
  have hsup : (Finset.univ.sup' Finset.univ_nonempty
      fun x : OmegaM n ↦ uniformDist (OmegaM n) x / uniformDist (OmegaM n) x) = 1 := by
    have hfun : (fun x : OmegaM n ↦ uniformDist (OmegaM n) x / uniformDist (OmegaM n) x) =
        fun _ ↦ (1 : ℝ) := by
      ext x; exact div_self (hQ_pos x).ne'
    rw [hfun]
    exact Finset.sup'_const Finset.univ_nonempty 1
  rw [hsup, one_mul] at hcomp
  have hgap_Q : 0 < (c2nLazyLumpMatrix hn).spectralGap :=
    Matrix.spectralGap_pos_of_isPrimitive (isStochasticMatrix_c2nLazyLump hn)
      (isPrimitive_c2nLazyLump hn)
  have hinv_comp : 1 / (c2nInducedMatrixOmega n).spectralGap ≤
      2 * (1 / (c2nLazyLumpMatrix hn).spectralGap) := by
    rw [one_div, one_div, show 2 * (c2nLazyLumpMatrix hn).spectralGap⁻¹ =
      ((1 / 2 : ℝ) * (c2nLazyLumpMatrix hn).spectralGap)⁻¹ by
      field_simp]
    exact inv_anti₀ (mul_pos (by norm_num) hgap_Q) (by linarith)
  exact hinv_comp.trans (by nlinarith [hlazy hn hn2])

private lemma inf'_uniformDist {S : Type*} [Fintype S] [Nonempty S] :
    Finset.univ.inf' Finset.univ_nonempty (uniformDist S) = (Fintype.card S : ℝ)⁻¹ := by
  have hfun : uniformDist S = fun _ ↦ (Fintype.card S : ℝ)⁻¹ := by
    ext x; rw [uniformDist_apply]
  rw [hfun]
  exact Finset.inf'_const Finset.univ_nonempty _

private lemma mixingTime_c2nInduced_le :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → 2 ≤ n →
      ((c2nInducedMatrix n).mixingTime (uniformDist ↥(omegaMFinset n)) (1 / 16) : ℝ) ≤
        C * (n : ℝ) ^ 4 * Real.log n := by
  obtain ⟨C₁, hC₁, hgap⟩ := inv_spectralGap_c2nInducedOmega_le
  refine ⟨4 * C₁, by positivity, fun {n} hn hn2 ↦ ?_⟩
  have : Nonempty (OmegaM n) := nonempty_omegaM hn
  have hIrr : (c2nInducedMatrixOmega n).IsIrreducible :=
    ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp
      (isPrimitive_c2nInducedMatrixOmega hn)).1
  have hbound := (mixingTime_spectral_bounds (isStochasticMatrix_c2nInducedMatrixOmega hn)
    hIrr (half_le_diag_c2nInducedMatrixOmega hn) (isReversibleMeasure_c2nInducedMatrixOmega hn)
    (isProbDist_uniformDist (OmegaM n)) (ε := (1 / 16 : ℝ)) (by norm_num) (by norm_num)).2
  have hcard_le : Fintype.card (OmegaM n) ≤ 2 ^ (2 * n) := by
    rw [card_omegaM hn]
    exact Nat.choose_le_two_pow (2 * n) (n + 1)
  have hlog_bound : Real.log (1 / ((1 / 16 : ℝ) *
      Finset.univ.inf' Finset.univ_nonempty (uniformDist (OmegaM n)))) ≤ 4 * (n : ℝ) := by
    rw [inf'_uniformDist]
    have hcard_pos : (0 : ℝ) < Fintype.card (OmegaM n) := Nat.cast_pos.mpr Fintype.card_pos
    have h1 : 1 / ((1 / 16 : ℝ) * (Fintype.card (OmegaM n) : ℝ)⁻¹) =
        16 * (Fintype.card (OmegaM n) : ℝ) := by
      field_simp
    have h2 : 16 * (Fintype.card (OmegaM n) : ℝ) ≤ (2 : ℝ) ^ (2 * n + 4) := by
      have hcardR : (Fintype.card (OmegaM n) : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by exact_mod_cast hcard_le
      calc 16 * (Fintype.card (OmegaM n) : ℝ)
          ≤ 16 * (2 : ℝ) ^ (2 * n) := mul_le_mul_of_nonneg_left hcardR (by norm_num)
        _ = (2 : ℝ) ^ (2 * n + 4) := by rw [pow_add]; norm_num; ring
    rw [h1]
    calc Real.log (16 * (Fintype.card (OmegaM n) : ℝ))
        ≤ Real.log ((2 : ℝ) ^ (2 * n + 4)) := Real.log_le_log (by positivity) h2
      _ = ((2 * n + 4 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
      _ ≤ ((2 * n + 4 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left log_two_le_one (Nat.cast_nonneg _)
      _ ≤ 4 * (n : ℝ) := by
          have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
          push_cast
          linarith
  have heq : (c2nInducedMatrix n).mixingTime (uniformDist ↥(omegaMFinset n)) (1 / 16) =
      (c2nInducedMatrixOmega n).mixingTime (uniformDist (OmegaM n)) (1 / 16) := by
    have hm := Matrix.mixingTime_eq_of_equiv (omegaMEquivFinset n)
      (P := c2nInducedMatrixOmega n) (Q := c2nInducedMatrix n)
      (fun x y ↦ (c2nInducedMatrixOmega_apply n x y).symm) (uniformDist (OmegaM n)) (1 / 16)
    have hdist : uniformDist (OmegaM n) ∘ ⇑(omegaMEquivFinset n).symm =
        uniformDist ↥(omegaMFinset n) := by
      ext x
      simp only [Function.comp_apply, uniformDist_apply, Fintype.card_congr (omegaMEquivFinset n)]
    rw [hdist] at hm
    exact hm
  rw [heq]
  have hgap_nn : 0 ≤ 1 / (c2nInducedMatrixOmega n).spectralGap :=
    one_div_nonneg.mpr (Matrix.spectralGap_nonneg (isStochasticMatrix_c2nInducedMatrixOmega hn))
  calc ((c2nInducedMatrixOmega n).mixingTime (uniformDist (OmegaM n)) (1 / 16) : ℝ)
      ≤ (1 / (c2nInducedMatrixOmega n).spectralGap) * Real.log (1 / ((1 / 16 : ℝ) *
          Finset.univ.inf' Finset.univ_nonempty (uniformDist (OmegaM n)))) := hbound
    _ ≤ (1 / (c2nInducedMatrixOmega n).spectralGap) * (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_bound hgap_nn
    _ ≤ (C₁ * (n : ℝ) ^ 3 * Real.log n) * (4 * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (hgap hn hn2) (by positivity)
    _ = 4 * C₁ * (n : ℝ) ^ 4 * Real.log n := by ring

/-! ### 4.2.4 Irreducibility, hitting-time transfer, and `prop_single_vertex_MC` -/

private lemma c2nLazyLump_pos_implies_faceFlip {n : ℕ} (hn : 1 ≤ n)
    {x y : OmegaM n} (hpos : 0 < c2nLazyLumpMatrix hn x y) :
    0 < faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) x.1 y.1 := by
  by_cases hxy : x = y
  · subst hxy
    exact lt_of_lt_of_le (by norm_num)
      (half_le_diag_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) x.1)
  · rw [c2nLazyLumpMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy), zero_add,
      c2nAdjLumpMatrix_apply] at hpos
    have hcard_pos : 0 < (Finset.univ.filter fun i : Fin (2 * n - 1) ↦
        c2nAdjSwap hn x i = y).card := by
      by_contra h0
      have h0' : ((Finset.univ.filter fun i : Fin (2 * n - 1) ↦
          c2nAdjSwap hn x i = y).card : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos h0
      rw [h0', mul_zero, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hcard_pos
    have hi₀_eq : c2nAdjSwap hn x i₀ = y := (Finset.mem_filter.mp hi₀).2
    have hne_sub : x.1 ≠ y.1 := fun h ↦ hxy (Subtype.ext h)
    have hm : 0 < 2 * n := by omega
    let f₀ : Fin (2 * n) := ⟨i₀.1, by omega⟩
    let f₁ : Fin (2 * n) := ⟨i₀.1 + 1, by omega⟩
    have hsucc : cyclicSucc hm f₀ = f₁ := by
      apply Fin.ext; rw [cyclicSucc_val]; exact Nat.mod_eq_of_lt (by dsimp [f₀]; omega)
    have hdiff0 : x.1.1 f₀ ≠ x.1.1 f₁ := by
      intro heq
      apply hxy
      rw [← hi₀_eq]
      refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
      rw [c2nAdjSwap_apply]
      by_cases hj1 : j = f₀
      · subst hj1; simp [f₀, f₁, heq]
      · by_cases hj2 : j = f₁
        · subst hj2; simp [f₀, f₁, heq]
        · rw [Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    have hflip : faceFlip (c2nFaceBoundary n) f₀ x.1.1 = y.1.1 := by
      ext j
      rw [← hi₀_eq, c2nAdjSwap_apply]
      by_cases hj1 : j = f₀
      · subst hj1
        rw [faceFlip_apply_mem _ _ _ ((mem_c2nFaceBoundary hm f₀ f₀).mpr (Or.inl rfl)),
          Equiv.swap_apply_left]
        exact creaseSign_flip_eq_of_ne hdiff0
      · by_cases hj2 : j = f₁
        · subst hj2
          rw [faceFlip_apply_mem _ _ _ ((mem_c2nFaceBoundary hm f₀ f₁).mpr (Or.inr hsucc.symm)),
            Equiv.swap_apply_right]
          exact creaseSign_flip_eq_of_ne hdiff0.symm
        · have hnot : j ∉ c2nFaceBoundary n f₀ := by
            rw [mem_c2nFaceBoundary hm, hsucc]; exact fun h ↦ h.elim hj1 hj2
          rw [faceFlip_apply_notMem _ _ _ hnot, Equiv.swap_apply_of_ne_of_ne hj1 hj2]
    rw [faceFlipMatrix_apply_of_ne _ _ hne_sub, Fintype.card_fin]
    have hfc : 0 < (Finset.univ.filter fun f : Fin (2 * n) ↦
        faceFlip (c2nFaceBoundary n) f x.1.1 = y.1.1).card :=
      Finset.card_pos.mpr ⟨f₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip⟩⟩
    exact mul_pos (by positivity) (Nat.cast_pos.mpr hfc)

private lemma c2nLazyLump_pow_pos_implies_faceFlip {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) {x y : OmegaM n},
      0 < (c2nLazyLumpMatrix hn ^ k) x y →
      0 < (faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) ^ k) x.1 y.1
  | 0, x, y, h => by
    rw [pow_zero, Matrix.one_apply] at h ⊢
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy] at h
  | k + 1, x, y, h => by
    have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
    rw [pow_succ, Matrix.mul_apply] at h ⊢
    have hpos : ∃ z : OmegaM n,
        0 < (c2nLazyLumpMatrix hn ^ k) x z * c2nLazyLumpMatrix hn z y := by
      by_contra hall
      push Not at hall
      have hle : ∑ z : OmegaM n, (c2nLazyLumpMatrix hn ^ k) x z * c2nLazyLumpMatrix hn z y ≤ 0 :=
        Finset.sum_nonpos fun z _ ↦ hall z
      exact absurd h (not_lt.mpr hle)
    obtain ⟨z, hz⟩ := hpos
    have h1_nn : 0 ≤ (c2nLazyLumpMatrix hn ^ k) x z :=
      ((isStochasticMatrix_c2nLazyLump hn).pow k).nonneg x z
    have h2_nn : 0 ≤ c2nLazyLumpMatrix hn z y := (isStochasticMatrix_c2nLazyLump hn).nonneg z y
    have h1_pos : 0 < (c2nLazyLumpMatrix hn ^ k) x z := by
      by_contra h0
      have h0' : (c2nLazyLumpMatrix hn ^ k) x z = 0 := le_antisymm (not_lt.mp h0) h1_nn
      rw [h0', zero_mul] at hz
      exact lt_irrefl 0 hz
    have h2_pos : 0 < c2nLazyLumpMatrix hn z y := by
      by_contra h0
      have h0' : c2nLazyLumpMatrix hn z y = 0 := le_antisymm (not_lt.mp h0) h2_nn
      rw [h0', mul_zero] at hz
      exact lt_irrefl 0 hz
    have ih := c2nLazyLump_pow_pos_implies_faceFlip hn k h1_pos
    have hstep := c2nLazyLump_pos_implies_faceFlip hn h2_pos
    have hP := isStochasticMatrix_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)
    have hterm : 0 < (faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) ^ k) x.1 z.1 *
        faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) z.1 y.1 := mul_pos ih hstep
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun w _ ↦
      mul_nonneg ((hP.pow k).nonneg x.1 w) (hP.nonneg w y.1)) (Finset.mem_univ z.1))

private lemma exists_pos_in_omegaM {n : ℕ} (hn : 1 ≤ n) (a : Subtype (C2nValid n)) :
    ∃ y ∈ omegaMFinset n, 0 < faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) a y := by
  have hsum : (0 : ℝ) < ∑ y ∈ omegaMFinset n,
      faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) a y :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))
      (one_div_two_mul_le_sum_omegaMFinset_faceFlipMatrix hn a)
  by_contra hall
  push Not at hall
  have hle : ∑ y ∈ omegaMFinset n, faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) a y ≤ 0 :=
    Finset.sum_nonpos hall
  exact absurd hsum (not_lt.mpr hle)

theorem isIrreducible_faceFlipMatrix_c2n {n : ℕ} (hn : 1 ≤ n) :
    (faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)).IsIrreducible := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  let P := faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)
  have hP : IsStochasticMatrix P :=
    isStochasticMatrix_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)
  have : Nonempty (Subtype (C2nValid n)) := nonempty_c2nValid hn
  rw [Matrix.isIrreducible_iff_exists_pow_pos hP.nonneg]
  obtain ⟨_, k, hk0, hk⟩ := isPrimitive_c2nLazyLump hn
  intro a b
  obtain ⟨ya, hyaM, hya_pos⟩ := exists_pos_in_omegaM hn a
  obtain ⟨yb, hybM, hyb_pos⟩ := exists_pos_in_omegaM hn b
  have hyb_symm : 0 < P yb b := by
    have hs : P yb b = P b yb :=
      congrFun (congrFun (isSymm_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)) b) yb
    rw [hs]
    exact hyb_pos
  let xa : OmegaM n := (omegaMEquivFinset n).symm ⟨ya, hyaM⟩
  let xb : OmegaM n := (omegaMEquivFinset n).symm ⟨yb, hybM⟩
  have hmid : 0 < (P ^ k) ya yb := by
    have hmid0 := c2nLazyLump_pow_pos_implies_faceFlip hn k (hk xa xb)
    have hxa : xa.1 = ya := omegaMEquivFinset_symm_val ⟨ya, hyaM⟩
    have hxb : xb.1 = yb := omegaMEquivFinset_symm_val ⟨yb, hybM⟩
    rwa [hxa, hxb] at hmid0
  refine ⟨1 + k + 1, by omega, ?_⟩
  rw [pow_add, pow_one, pow_add, pow_one, Matrix.mul_apply]
  have hmid2 : 0 < (P * P ^ k) a yb := by
    rw [Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hya_pos hmid) (Finset.single_le_sum
      (fun z _ ↦ mul_nonneg (hP.nonneg a z) ((hP.pow k).nonneg z yb)) (Finset.mem_univ ya))
  exact lt_of_lt_of_le (mul_pos hmid2 hyb_symm) (Finset.single_le_sum
    (fun z _ ↦ mul_nonneg ((hP.mul (hP.pow k)).nonneg a z) (hP.nonneg z b)) (Finset.mem_univ yb))

private lemma meanSetHittingTime_omegaM_subset_le :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → 2 ≤ n →
      ∀ (hP : IsStochasticMatrix (faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)))
        {B : Set (Subtype (C2nValid n))},
        (1 / 8 : ℝ) ≤ ∑ y ∈ omegaMFinset n, B.indicator (uniformDist _) y →
        ∀ a : Subtype (C2nValid n),
        (faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)).meanSetHittingTime hP B a ≠ ⊤ ∧
        ((faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)).meanSetHittingTime hP B a).toReal ≤
          C * (n : ℝ) ^ 5 * Real.log n := by
  obtain ⟨C₂, hC₂, hmix⟩ := mixingTime_c2nInduced_le
  refine ⟨2 + 48 * max C₂ 1, by positivity, fun {n} hn hn2 hP {B} hB a ↦ ?_⟩
  let P := faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)
  let PM := c2nInducedMatrix n
  let hPM := isStochasticMatrix_c2nInducedMatrix hn
  let πM := uniformDist ↥(omegaMFinset n)
  let BM : Set ↥(omegaMFinset n) := {y | y.1 ∈ B}
  have hBM_mass : (1 / 8 : ℝ) ≤ ∑ y : ↥(omegaMFinset n), BM.indicator πM y := by
    have hsum : ∑ y ∈ omegaMFinset n, B.indicator (uniformDist (Subtype (C2nValid n))) y =
        (1 / 2 : ℝ) * ∑ y : ↥(omegaMFinset n), BM.indicator πM y := by
      rw [Finset.mul_sum, ← Finset.sum_coe_sort (omegaMFinset n)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y.1 ∈ B
      · have hy' : y ∈ BM := hy
        dsimp only [πM]
        rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', uniformDist_apply,
          uniformDist_apply, Fintype.card_coe, ← two_mul_card_omegaMFinset hn]
        push_cast; ring
      · have hy' : y ∉ BM := hy
        rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy', mul_zero]
    linarith
  have hPrim := isPrimitive_c2nInducedMatrix hn
  have hStat : IsStationaryMeasure PM πM :=
    (isReversibleMeasure_c2nInducedMatrix hn).isStationaryMeasure hPM
  have : Nonempty ↥(omegaMFinset n) := (omegaMFinset_nonempty hn).to_subtype
  have hProb : IsProbDist πM := isProbDist_uniformDist _
  let t := PM.mixingTime πM (1 / 16)
  have ht : PM.maxTvDist πM t ≤ (1 / 8 : ℝ) / 2 := by
    have ht0 := hPrim.maxTvDist_mixingTime_le hPM hStat hProb (ε := (1 / 16 : ℝ)) (by norm_num)
    linarith
  have hhitM := fun y ↦ Matrix.meanSetHittingTime_le_of_maxTvDist hPM hStat hProb
    (α := (1 / 8 : ℝ)) (by norm_num) hBM_mass ht y
  have hfinM : ∀ y : ↥(omegaMFinset n), PM.meanSetHittingTime hPM BM y ≠ ⊤ :=
    fun y ↦ (hhitM y).1
  have hind := Matrix.toReal_meanSetHittingTime_le_inducedChain hP (omegaMFinset_nonempty hn)
    (by positivity : (0 : ℝ) < 1 / (2 * (n : ℝ)))
    (fun z _ ↦ one_div_two_mul_le_sum_omegaMFinset_faceFlipMatrix hn z) hfinM a
  let B_lift : Set (Subtype (C2nValid n)) := {x | ∃ (h : x ∈ omegaMFinset n), ⟨x, h⟩ ∈ BM}
  have hsub : B_lift ⊆ B := fun x ⟨_, hx⟩ ↦ hx
  have hker : P.meanSetHittingTime hP B a ≤ P.meanSetHittingTime hP B_lift a := by
    refine Matrix.meanSetHittingTime_le_of_superharmonic hP (fun x hxB ↦ ?_) a
    have hxBl : x ∉ B_lift := fun hx ↦ hxB (hsub hx)
    rw [Matrix.meanSetHittingTime_eq_one_add_sum hP hxBl]
  have hne_top : P.meanSetHittingTime hP B a ≠ ⊤ := ne_top_of_le_ne_top hind.1 hker
  have htoReal : (P.meanSetHittingTime hP B a).toReal ≤ (P.meanSetHittingTime hP B_lift a).toReal :=
    ENNReal.toReal_mono hind.1 hker
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log n :=
    ProbabilityTheory.half_le_log_two.trans (Real.log_le_log (by norm_num) hnR)
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by norm_num) hlog_ge
  have hn4log : (1 : ℝ) ≤ (n : ℝ) ^ 4 * Real.log n := by
    have hn2sq : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn4 : (16 : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith
    nlinarith
  have ht_bound : (max t 1 : ℝ) ≤ max C₂ 1 * (n : ℝ) ^ 4 * Real.log n := by
    have ht1 : (t : ℝ) ≤ max C₂ 1 * (n : ℝ) ^ 4 * Real.log n :=
      (hmix hn hn2).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (by positivity)) hlog_pos.le)
    have h1_le : (1 : ℝ) ≤ max C₂ 1 * (n : ℝ) ^ 4 * Real.log n := by
      have hmax1 : (1 : ℝ) ≤ max C₂ 1 := le_max_right _ _
      calc (1 : ℝ) ≤ (n : ℝ) ^ 4 * Real.log n := hn4log
        _ = 1 * ((n : ℝ) ^ 4 * Real.log n) := (one_mul _).symm
        _ ≤ max C₂ 1 * ((n : ℝ) ^ 4 * Real.log n) :=
            mul_le_mul_of_nonneg_right hmax1 (by positivity)
        _ = max C₂ 1 * (n : ℝ) ^ 4 * Real.log n := by ring
    exact_mod_cast max_le ht1 h1_le
  have hsupM : Finset.univ.sup' Finset.univ_nonempty
      (fun y : ↥(omegaMFinset n) ↦ (PM.meanSetHittingTime hPM BM y).toReal) ≤
      16 * max C₂ 1 * (n : ℝ) ^ 4 * Real.log n := by
    refine Finset.sup'_le Finset.univ_nonempty
      (fun y : ↥(omegaMFinset n) ↦ (PM.meanSetHittingTime hPM BM y).toReal) fun y _ ↦ ?_
    have hy := (hhitM y).2
    rw [Nat.cast_max, Nat.cast_one] at hy
    rw [show (2 : ℝ) * max (t : ℝ) 1 / (1 / 8 : ℝ) = 16 * max (t : ℝ) 1 by ring] at hy
    exact hy.trans (by nlinarith)
  have h1p : (1 : ℝ) / (1 / (2 * (n : ℝ))) = 2 * (n : ℝ) := by
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    field_simp
  have hfin_bound : (P.meanSetHittingTime hP B a).toReal ≤
      (2 + 48 * max C₂ 1) * (n : ℝ) ^ 5 * Real.log n := by
    have hind2 := hind.2
    rw [h1p] at hind2
    have hind2' : (P.meanSetHittingTime hP B_lift a).toReal ≤
        2 * (n : ℝ) + (1 + 2 * (n : ℝ)) * Finset.univ.sup' Finset.univ_nonempty
          (fun y : ↥(omegaMFinset n) ↦ (PM.meanSetHittingTime hPM BM y).toReal) :=
      hind2
    have h2n_le : 2 * (n : ℝ) ≤ 2 * (n : ℝ) ^ 5 * Real.log n := by nlinarith
    have h3n : (1 : ℝ) + 2 * (n : ℝ) ≤ 3 * (n : ℝ) := by linarith
    have hmul : (1 + 2 * (n : ℝ)) * Finset.univ.sup' Finset.univ_nonempty
        (fun y : ↥(omegaMFinset n) ↦ (PM.meanSetHittingTime hPM BM y).toReal) ≤
        (3 * (n : ℝ)) * (16 * max C₂ 1 * (n : ℝ) ^ 4 * Real.log n) :=
      mul_le_mul h3n hsupM
        (Finset.le_sup'_of_le _
          (Finset.mem_univ ⟨_, (omegaMFinset_nonempty hn).choose_spec⟩)
          ENNReal.toReal_nonneg)
        (by positivity)
    calc (P.meanSetHittingTime hP B a).toReal
        ≤ (P.meanSetHittingTime hP B_lift a).toReal := htoReal
      _ ≤ 2 * (n : ℝ) + (1 + 2 * (n : ℝ)) * Finset.univ.sup' Finset.univ_nonempty
            (fun y : ↥(omegaMFinset n) ↦ (PM.meanSetHittingTime hPM BM y).toReal) := hind2'
      _ ≤ 2 * (n : ℝ) ^ 5 * Real.log n +
            (3 * (n : ℝ)) * (16 * max C₂ 1 * (n : ℝ) ^ 4 * Real.log n) := by
          linarith [h2n_le, hmul]
      _ = (2 + 48 * max C₂ 1) * (n : ℝ) ^ 5 * Real.log n := by ring
  exact ⟨hne_top, hfin_bound⟩

private lemma meanSetHittingTime_faceFlip_le :
    ∃ C > 0, ∀ {n : ℕ}, 1 ≤ n → 2 ≤ n →
      ∀ (hP : IsStochasticMatrix (faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)))
        {A : Set (Subtype (C2nValid n))},
        (1 / 4 : ℝ) ≤ ∑ y : Subtype (C2nValid n), A.indicator (uniformDist _) y →
        ∀ a : Subtype (C2nValid n),
        (faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)).meanSetHittingTime hP A a ≠ ⊤ ∧
        ((faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)).meanSetHittingTime hP A a).toReal ≤
          C * (n : ℝ) ^ 5 * Real.log n := by
  obtain ⟨C₄, hC₄, hM⟩ := meanSetHittingTime_omegaM_subset_le
  refine ⟨C₄, hC₄, fun {n} hn hn2 hP {A} hA a ↦ ?_⟩
  let P := faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)
  let π := uniformDist (Subtype (C2nValid n))
  have hsplit : ∑ y : Subtype (C2nValid n), A.indicator π y =
      (∑ y ∈ omegaMFinset n, A.indicator π y) + (∑ y ∈ omegaVFinset n, A.indicator π y) := by
    rw [← Finset.sum_union (omegaMFinset_disjoint_omegaVFinset hn),
      omegaMFinset_union_omegaVFinset hn]
  have hcases : (1 / 8 : ℝ) ≤ ∑ y ∈ omegaMFinset n, A.indicator π y ∨
      (1 / 8 : ℝ) ≤ ∑ y ∈ omegaVFinset n, A.indicator π y := by
    by_contra h
    push Not at h
    linarith
  rcases hcases with hAM | hAV
  · exact hM hn hn2 hP hAM a
  · let B : Set (Subtype (C2nValid n)) := {y | c2nFlip n y ∈ A}
    have hBM : (1 / 8 : ℝ) ≤ ∑ y ∈ omegaMFinset n, B.indicator π y := by
      have hsum_eq : ∑ y ∈ omegaMFinset n, B.indicator π y =
          ∑ z ∈ omegaVFinset n, A.indicator π z := by
        refine Finset.sum_bij (fun y _ ↦ c2nFlip n y) ?_ ?_ ?_ ?_
        · intro y hy
          have hff : c2nFlip n (c2nFlip n y) = y := by
            simp only [Subtype.ext_iff, c2nFlip_apply_val, MVAssignment.flip_flip]
          exact (c2nFlip_mem_omegaMFinset_iff hn (c2nFlip n y)).mp (hff.symm ▸ hy)
        · intro y₁ _ y₂ _ h; exact (c2nFlip n).injective h
        · intro z hz
          refine ⟨c2nFlip n z, (c2nFlip_mem_omegaMFinset_iff hn z).mpr hz, ?_⟩
          simp only [Subtype.ext_iff, c2nFlip_apply_val, MVAssignment.flip_flip]
        · intro y _
          dsimp only [π]
          by_cases hy : y ∈ B
          · have hy' : c2nFlip n y ∈ A := hy
            rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy', uniformDist_apply,
              uniformDist_apply]
          · have hy' : c2nFlip n y ∉ A := hy
            rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
      linarith
    let g : Subtype (C2nValid n) → ℝ := fun x ↦ (P.meanSetHittingTime hP B (c2nFlip n x)).toReal
    have hg_nn : ∀ x, 0 ≤ g x := fun _ ↦ ENNReal.toReal_nonneg
    have hstep : ∀ x ∉ A, 1 + ∑ y, P x y * g y ≤ g x := by
      intro x hx
      have hx' : c2nFlip n x ∉ B := by
        intro hb
        apply hx
        have hmem : c2nFlip n (c2nFlip n x) ∈ A := hb
        have hff : c2nFlip n (c2nFlip n x) = x := by
          simp only [Subtype.ext_iff, c2nFlip_apply_val, MVAssignment.flip_flip]
        rwa [hff] at hmem
      have heq := Matrix.meanSetHittingTime_eq_one_add_sum hP hx'
      have hre : ∑ z : Subtype (C2nValid n),
          ENNReal.ofReal (P (c2nFlip n x) z) * P.meanSetHittingTime hP B z =
          ∑ y : Subtype (C2nValid n),
          ENNReal.ofReal (P x y) * P.meanSetHittingTime hP B (c2nFlip n y) := by
        refine Equiv.sum_comp (c2nFlip n) (fun z ↦ ENNReal.ofReal (P (c2nFlip n x) z) *
          P.meanSetHittingTime hP B z) |>.symm.trans ?_
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        dsimp only [P]
        rw [faceFlipMatrix_c2nFlip]
      rw [hre] at heq
      have hfin_y : ∀ y : Subtype (C2nValid n),
          ENNReal.ofReal (P x y) * P.meanSetHittingTime hP B (c2nFlip n y) ≠ ⊤ := fun y ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hM hn hn2 hP hBM (c2nFlip n y)).1
      have htoReal : g x = (1 : ℝ) + ∑ y, P x y * g y := by
        dsimp only [g]
        rw [heq, ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.sum_ne_top.mpr fun y _ ↦ hfin_y y),
          ENNReal.toReal_one, ENNReal.toReal_sum (fun y _ ↦ hfin_y y)]
        congr 1
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP.nonneg x y)]
      linarith
    have hsup := Matrix.toReal_meanSetHittingTime_le_of_superharmonic hP hg_nn hstep a
    exact ⟨hsup.1, hsup.2.trans (hM hn hn2 hP hBM (c2nFlip n a)).2⟩

/-- **Theorem 26** (`main.tex:571-573`): the lazy face-flip Markov chain on valid
mountain-valley assignments of `C_{2n}` mixes in `O(n^5 log n)` steps (`2 ≤ n`). -/
theorem prop_single_vertex_MC :
    ∃ C > 0, ∀ {n : ℕ}, 2 ≤ n →
      ((faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)).mixingTime
        (uniformDist (Subtype (C2nValid n))) (1 / 4) : ℝ) ≤
        C * (n : ℝ) ^ 5 * Real.log n := by
  obtain ⟨C₄, hC₄, hhit⟩ := meanSetHittingTime_faceFlip_le
  obtain ⟨Cps, hCps, hps⟩ :=
    PaperLib.Probability.MarkovChain.exists_const_mixingTime_quarter_le_maxHittingTime.{0}
      (α := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨Cps * C₄, mul_pos hCps hC₄, fun {n} hn2 ↦ ?_⟩
  have hn : 1 ≤ n := by omega
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  let P := faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)
  let hP := isStochasticMatrix_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)
  let π := uniformDist (Subtype (C2nValid n))
  have hIrr := isIrreducible_faceFlipMatrix_c2n hn
  have hLazy := half_le_diag_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)
  have hRev := isReversibleMeasure_faceFlipMatrix_uniformDist (C2nValid n) (c2nFaceBoundary n)
  have : Nonempty (Subtype (C2nValid n)) := nonempty_c2nValid hn
  have hProb : IsProbDist π := isProbDist_uniformDist _
  have hmix_le :
      (P.mixingTime π (1 / 4) : ℝ) ≤
        Cps * (PaperLib.Probability.MarkovChain.maxHittingTime P hP π (1 / 4)).toReal :=
    hps hP hIrr hLazy hRev hProb
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hmax_le :
      (PaperLib.Probability.MarkovChain.maxHittingTime P hP π (1 / 4)).toReal ≤
        C₄ * (n : ℝ) ^ 5 * Real.log n := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [PaperLib.Probability.MarkovChain.maxHittingTime_def]
    refine iSup₂_le fun x A ↦ iSup_le fun hA ↦ ?_
    obtain ⟨hfin, hle⟩ := hhit hn hn2 hP hA x
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hle
  calc (P.mixingTime π (1 / 4) : ℝ)
      ≤ Cps * (PaperLib.Probability.MarkovChain.maxHittingTime P hP π (1 / 4)).toReal := hmix_le
    _ ≤ Cps * (C₄ * (n : ℝ) ^ 5 * Real.log n) :=
        mul_le_mul_of_nonneg_left hmax_le hCps.le
    _ = (Cps * C₄) * (n : ℝ) ^ 5 * Real.log n := by ring

/-- Exact `n = 1` mixing time: on `C_2`, the two valid states (`MM` and `VV`) form the lazy
two-state swap chain, which mixes in `1` step (`Real.log 1 = 0`, explaining `2 ≤ n` in
`prop_single_vertex_MC`). -/
theorem singleVertex_mixingTime_one :
    (faceFlipMatrix (C2nValid 1) (c2nFaceBoundary 1)).mixingTime
      (uniformDist (Subtype (C2nValid 1))) (1 / 4) = 1 := by
  let σM_raw : MVAssignment (Fin (2 * 1)) := fun _ ↦ .mountain
  let σV_raw : MVAssignment (Fin (2 * 1)) := fun _ ↦ .valley
  have hM_cnt : σM_raw.mountainCount = 2 := by
    rw [MVAssignment.mountainCount_def, MVAssignment.mountainCountOn_def,
      MVAssignment.mountainFinset_def]
    have hfil : Finset.univ.filter (fun j : Fin 2 ↦ σM_raw j = .mountain) = Finset.univ := by
      ext j; simp [σM_raw]
    rw [hfil, Finset.card_univ, Fintype.card_fin]
  have hV_cnt : σV_raw.mountainCount = 0 := by
    rw [MVAssignment.mountainCount_def, MVAssignment.mountainCountOn_def,
      MVAssignment.mountainFinset_def]
    have hfil : Finset.univ.filter (fun j : Fin 2 ↦ σV_raw j = .mountain) = ∅ := by
      ext j; simp [σV_raw]
    rw [hfil, Finset.card_empty]
  let σM : Subtype (C2nValid 1) :=
    ⟨σM_raw, (c2nValid_iff_mountainCount_eq le_rfl σM_raw).mpr (Or.inl hM_cnt)⟩
  let σV : Subtype (C2nValid 1) :=
    ⟨σV_raw, (c2nValid_iff_mountainCount_eq le_rfl σV_raw).mpr (Or.inr hV_cnt)⟩
  have hne_MV : σM ≠ σV := by
    intro h
    have h0 := congrArg (fun u : Subtype (C2nValid 1) ↦ u.1 0) h
    simp [σM, σV, σM_raw, σV_raw] at h0
  have hcases : ∀ σ : Subtype (C2nValid 1), σ = σM ∨ σ = σV := by
    intro σ
    rcases (c2nValid_iff_mountainCount_eq le_rfl σ.1).mp σ.2 with h2 | h0
    · left
      refine Subtype.ext (funext fun j ↦ ?_)
      have hcard : (Finset.univ.filter fun k : Fin 2 ↦ σ.1 k = .mountain).card = 2 := h2
      have huniv : Finset.univ.filter (fun k : Fin 2 ↦ σ.1 k = .mountain) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa)
      have hj : j ∈ Finset.univ.filter (fun k : Fin 2 ↦ σ.1 k = .mountain) := by
        rw [huniv]
        exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    · right
      refine Subtype.ext (funext fun j ↦ ?_)
      have hcard : (Finset.univ.filter fun k : Fin 2 ↦ σ.1 k = .mountain).card = 0 := h0
      have hemp : Finset.univ.filter (fun k : Fin 2 ↦ σ.1 k = .mountain) = ∅ :=
        Finset.card_eq_zero.mp hcard
      have hnot : σ.1 j ≠ .mountain := fun hm ↦
        (Finset.eq_empty_iff_forall_notMem.mp hemp j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      cases hs : σ.1 j
      · exact absurd hs hnot
      · rfl
  let e : Fin 2 ≃ Subtype (C2nValid 1) :=
    { toFun := fun i ↦ if i = 0 then σM else σV
      invFun := fun σ ↦ if σ = σM then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hne_MV.symm]
      right_inv := fun σ ↦ by
        rcases hcases σ with rfl | rfl <;> simp [hne_MV.symm] }
  have he0 : e 0 = σM := rfl
  have he1 : e 1 = σV := rfl
  have hflip_all : ∀ f : Fin 2, c2nFaceBoundary 1 f = Finset.univ := by
    intro f
    ext e'
    rw [mem_c2nFaceBoundary (by omega : 0 < 2 * 1)]
    fin_cases f <;> fin_cases e' <;> simp [Fin.ext_iff, cyclicSucc_val]
  have hPQ : ∀ i j : Fin 2,
      faceFlipMatrix (C2nValid 1) (c2nFaceBoundary 1) (e i) (e j) =
        swapMatrixFinTwo.lazyChain i j := by
    intro i j
    rw [Matrix.lazyChain_apply, ProbabilityTheory.swapMatrixFinTwo_apply]
    have hrhs : (1 / 2 : ℝ) * ((if i = j then (1 : ℝ) else 0) + if i ≠ j then 1 else 0) =
        1 / 2 := by
      by_cases hij : i = j <;> simp [hij]
    rw [hrhs]
    have hflip_M : ∀ f : Fin 2, faceFlip (c2nFaceBoundary 1) f σM.1 = σV.1 := by
      intro f; ext k
      rw [faceFlip_apply_mem _ _ _ (hflip_all f ▸ Finset.mem_univ k)]
      rfl
    have hflip_V : ∀ f : Fin 2, faceFlip (c2nFaceBoundary 1) f σV.1 = σM.1 := by
      intro f; ext k
      rw [faceFlip_apply_mem _ _ _ (hflip_all f ▸ Finset.mem_univ k)]
      rfl
    have hstep_M : ∀ f : Fin 2,
        faceFlipStep (C2nValid 1) (c2nFaceBoundary 1) σM f = σV := fun f ↦ by
      rw [faceFlipStep_apply_of_pos _ _ _ _ (by rw [hflip_M f]; exact σV.2)]
      exact Subtype.ext (hflip_M f)
    have hstep_V : ∀ f : Fin 2,
        faceFlipStep (C2nValid 1) (c2nFaceBoundary 1) σV f = σM := fun f ↦ by
      rw [faceFlipStep_apply_of_pos _ _ _ _ (by rw [hflip_V f]; exact σM.2)]
      exact Subtype.ext (hflip_V f)
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, he0, he1]
    · rw [faceFlipMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Fintype.card_fin]
      have hemp : Finset.univ.filter (fun f : Fin 2 ↦
          faceFlipStep (C2nValid 1) (c2nFaceBoundary 1) σM f = σM) = ∅ := by
        ext f; simp [hstep_M f, hne_MV.symm]
      rw [hemp, Finset.card_empty]; norm_num
    · rw [faceFlipMatrix_apply_of_ne _ _ hne_MV, Fintype.card_fin]
      have huniv : Finset.univ.filter (fun f : Fin 2 ↦
          faceFlip (c2nFaceBoundary 1) f σM.1 = σV.1) = Finset.univ := by
        ext f; simp [hflip_M f]
      rw [huniv, Finset.card_univ, Fintype.card_fin]; norm_num
    · rw [faceFlipMatrix_apply_of_ne _ _ hne_MV.symm, Fintype.card_fin]
      have huniv : Finset.univ.filter (fun f : Fin 2 ↦
          faceFlip (c2nFaceBoundary 1) f σV.1 = σM.1) = Finset.univ := by
        ext f; simp [hflip_V f]
      rw [huniv, Finset.card_univ, Fintype.card_fin]; norm_num
    · rw [faceFlipMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Fintype.card_fin]
      have hemp : Finset.univ.filter (fun f : Fin 2 ↦
          faceFlipStep (C2nValid 1) (c2nFaceBoundary 1) σV f = σV) = ∅ := by
        ext f; simp [hstep_V f, hne_MV]
      rw [hemp, Finset.card_empty]; norm_num
  have hmix := Matrix.mixingTime_eq_of_equiv e hPQ (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4)
  have hdist : (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∘ ⇑e.symm = uniformDist (Subtype (C2nValid 1)) := by
    ext σ
    simp only [Function.comp_apply, uniformDist_apply, card_c2nValid le_rfl]
    norm_num
  rw [hdist] at hmix
  rw [hmix, Matrix.mixingTime_lazyChain_swapMatrixFinTwo_quarter]

end Papers.arxiv_2502_04279
