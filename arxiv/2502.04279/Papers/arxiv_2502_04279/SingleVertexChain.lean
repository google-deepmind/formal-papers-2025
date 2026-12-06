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
public import PaperLib.Probability.MarkovChain.AdjacentTransposition
public import PaperLib.Probability.MarkovChain.DirichletComparison
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import Papers.arxiv_2502_04279.SingleVertexSampler

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Face-Flip Partition and Adjacent-Transposition Lumping on $C_{2n}$

Supporting structures and auxiliary chain analysis for Section 4.2 (`\label{prop:single-vertex-MC}`,
`main.tex:567-623`) of Hull, Michelen, and Yap (`arXiv:2502.04279v1`):

- **Face-type partition and entry bound**: `c2nFaceBoundary`, the half-space partition
  `OmegaM` (`n + 1` mountains) and `OmegaV` (`n - 1` mountains), the algebraic face count
  `n_MM - n_VV = ∑ i, (σ i).toInt`, transition effects of `MM`, `VV`, and mixed face flips, and
  the uniform entry bound `1 / (2 * n) ≤ ∑_{y ∈ Ω_M} P(z, y)` for `1 ≤ n`.
- **Adjacent-transposition lumping on $\Omega_M$**: the surjective equivariant map
  `c2nTranspositionLump` pushing `uniformDist (Equiv.Perm (Fin (2 * n)))` forward to
  `uniformDist (OmegaM n)`, and the lumped chain `c2nLazyLumpMatrix` inheriting `O(n^3 log n)`
  mixing from `ProbabilityTheory.lazy_adjTransposition_mixing`.

## Main declarations

- `Papers.arxiv_2502_04279.c2nFaceBoundary`, `Papers.arxiv_2502_04279.OmegaM`,
  `Papers.arxiv_2502_04279.OmegaV`, `Papers.arxiv_2502_04279.omegaMSet`,
  `Papers.arxiv_2502_04279.omegaMFinset`, `Papers.arxiv_2502_04279.omegaVFinset`,
  `Papers.arxiv_2502_04279.omegaMEquivFinset`, `Papers.arxiv_2502_04279.c2nFlip`.
- `Papers.arxiv_2502_04279.mmFaceCount`, `Papers.arxiv_2502_04279.vvFaceCount`,
  `Papers.arxiv_2502_04279.mmFaceCount_sub_vvFaceCount_eq_sum_toInt`,
  `Papers.arxiv_2502_04279.one_div_two_mul_le_sum_omegaMFinset_faceFlipMatrix`,
  `Papers.arxiv_2502_04279.exit_prob_one_div_n_counterexample`.
- `Papers.arxiv_2502_04279.c2nTranspositionLump`,
  `Papers.arxiv_2502_04279.c2nAdjSwap`,
  `Papers.arxiv_2502_04279.c2nLazyLumpMatrix`,
  `Papers.arxiv_2502_04279.exists_const_mixingTime_c2nLazyLump_le`.

## Source correspondence

- `\label{lem:adj-transposition}`: `lem_adj_transposition`
- `\label{prop:single-vertex-MC}` (supporting $\Omega_M/\Omega_V$ partition, entry bound, and
  lumped auxiliary chain; main mixing bound in `Papers.arxiv_2502_04279.SingleVertexMixing`).

## Formalization notes

- In `main.tex:613`, the lower bound on `P(X_{t+1} ∈ Ω_M | X_t = σ)` is stated as `≥ 1 / n`;
  because the face-flip Markov chain is lazy with holding probability `1 / 2` and each state in
  `Ω_V` has at least two `VV` faces, the sharp entry bound is `1 / (2 * n)`
  (`one_div_two_mul_le_sum_omegaMFinset_faceFlipMatrix`), and `1 / n` fails at `n = 1` (`1 / 2`)
  and `n = 2` (`1 / 4 < 1 / 2`, `exit_prob_one_div_n_counterexample`).
-/

public section

namespace Papers.arxiv_2502_04279

open Finset Matrix OrigamiFlatFold ProbabilityTheory
open scoped BigOperators

/-! ### 4.2.1 Face boundaries, $\Omega_M / \Omega_V$ partition, and the $\Omega_M$ entry bound -/

/-- Boundary crease set `{i, cyclicSucc _ i}` of the `i`-th face of `C_{2n}`. -/
@[expose] def c2nFaceBoundary (n : ℕ) (i : Fin (2 * n)) : Finset (Fin (2 * n)) :=
  {i, cyclicSucc (Nat.zero_lt_of_lt i.isLt) i}

lemma c2nFaceBoundary_def (n : ℕ) (i : Fin (2 * n)) :
    c2nFaceBoundary n i = {i, cyclicSucc (Nat.zero_lt_of_lt i.isLt) i} := by rfl

@[simp, grind =]
lemma mem_c2nFaceBoundary {n : ℕ} (hn : 0 < 2 * n) (i e : Fin (2 * n)) :
    e ∈ c2nFaceBoundary n i ↔ e = i ∨ e = cyclicSucc hn i := by
  simp [c2nFaceBoundary_def]

lemma c2nFaceBoundary_eq_pair {n : ℕ} (hn : 0 < 2 * n) (i : Fin (2 * n)) :
    c2nFaceBoundary n i = {i, cyclicSucc hn i} := by rfl

lemma ne_cyclicSucc_of_one_le {n : ℕ} (hn : 1 ≤ n) (i : Fin (2 * n)) :
    i ≠ cyclicSucc (by omega : 0 < 2 * n) i := by
  intro h
  have hv := congrArg Fin.val h
  rw [cyclicSucc_val] at hv
  by_cases hlt : i.1 + 1 < 2 * n
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · have heq : i.1 + 1 = 2 * n := by omega
    rw [heq, Nat.mod_self] at hv; omega

lemma c2nFaceBoundary_injective {n : ℕ} (hn2 : 2 ≤ n) :
    Function.Injective (c2nFaceBoundary n) := by
  have hm : 0 < 2 * n := by omega
  intro i j hij
  have hi_mem : i ∈ c2nFaceBoundary n j := hij ▸ (mem_c2nFaceBoundary hm i i).mpr (Or.inl rfl)
  have his_mem : cyclicSucc hm i ∈ c2nFaceBoundary n j :=
    hij ▸ (mem_c2nFaceBoundary hm i _).mpr (Or.inr rfl)
  rw [mem_c2nFaceBoundary hm j i] at hi_mem
  rw [mem_c2nFaceBoundary hm j (cyclicSucc hm i)] at his_mem
  rcases hi_mem with rfl | hi_eq
  · rfl
  · rcases his_mem with his_eq | his_eq
    · have h1 := congrArg Fin.val hi_eq
      have h2 := congrArg Fin.val his_eq
      rw [cyclicSucc_val] at h1 h2
      have hmod : j.1 = (j.1 + 2) % (2 * n) := by
        calc j.1 = ((j.1 + 1) % (2 * n) + 1) % (2 * n) := by rw [← h1]; exact h2.symm
          _ = (j.1 + 1 + 1) % (2 * n) := Nat.mod_add_mod (j.1 + 1) (2 * n) 1
          _ = (j.1 + 2) % (2 * n) := rfl
      by_cases hlt : j.1 + 2 < 2 * n
      · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
    · exact (cyclicSuccEquiv hm).injective his_eq

/-- Valid MV configurations on `C_{2n}` with `n + 1` mountain creases. -/
@[expose] def OmegaM (n : ℕ) : Type :=
  {σ : Subtype (C2nValid n) // σ.1.mountainCount = n + 1}

/-- Valid MV configurations on `C_{2n}` with `n - 1` mountain creases. -/
@[expose] def OmegaV (n : ℕ) : Type :=
  {σ : Subtype (C2nValid n) // σ.1.mountainCount = n - 1}

/-- Subset of `Subtype (C2nValid n)` with `n + 1` mountain creases. -/
@[expose] def omegaMSet (n : ℕ) : Set (Subtype (C2nValid n)) :=
  {σ : Subtype (C2nValid n) | σ.1.mountainCount = n + 1}

/-- Finset of valid configurations on `C_{2n}` with `n + 1` mountain creases. -/
@[expose] def omegaMFinset (n : ℕ) : Finset (Subtype (C2nValid n)) :=
  Finset.univ.filter fun σ : Subtype (C2nValid n) ↦ σ.1.mountainCount = n + 1

/-- Finset of valid configurations on `C_{2n}` with `n - 1` mountain creases. -/
@[expose] def omegaVFinset (n : ℕ) : Finset (Subtype (C2nValid n)) :=
  Finset.univ.filter fun σ : Subtype (C2nValid n) ↦ σ.1.mountainCount = n - 1

instance instFintypeOmegaM (n : ℕ) : Fintype (OmegaM n) :=
  inferInstanceAs (Fintype {σ : Subtype (C2nValid n) // σ.1.mountainCount = n + 1})

instance instDecidableEqOmegaM (n : ℕ) : DecidableEq (OmegaM n) :=
  inferInstanceAs (DecidableEq {σ : Subtype (C2nValid n) // σ.1.mountainCount = n + 1})

instance instFintypeOmegaV (n : ℕ) : Fintype (OmegaV n) :=
  inferInstanceAs (Fintype {σ : Subtype (C2nValid n) // σ.1.mountainCount = n - 1})

instance instDecidableEqOmegaV (n : ℕ) : DecidableEq (OmegaV n) :=
  inferInstanceAs (DecidableEq {σ : Subtype (C2nValid n) // σ.1.mountainCount = n - 1})

@[simp, grind =]
lemma mem_omegaMSet {n : ℕ} (σ : Subtype (C2nValid n)) :
    σ ∈ omegaMSet n ↔ σ.1.mountainCount = n + 1 := Iff.rfl

@[simp, grind =]
lemma mem_omegaMFinset {n : ℕ} (σ : Subtype (C2nValid n)) :
    σ ∈ omegaMFinset n ↔ σ.1.mountainCount = n + 1 := by
  simp [omegaMFinset]

@[simp, grind =]
lemma mem_omegaVFinset {n : ℕ} (σ : Subtype (C2nValid n)) :
    σ ∈ omegaVFinset n ↔ σ.1.mountainCount = n - 1 := by
  simp [omegaVFinset]

lemma coe_omegaMFinset {n : ℕ} : (omegaMFinset n : Set (Subtype (C2nValid n))) = omegaMSet n := by
  ext σ; simp

/-- Equivalence between `OmegaM n` and `↥(omegaMFinset n)`. -/
def omegaMEquivFinset (n : ℕ) : OmegaM n ≃ ↥(omegaMFinset n) where
  toFun x := ⟨x.1, (mem_omegaMFinset x.1).mpr x.2⟩
  invFun x := ⟨x.1, (mem_omegaMFinset x.1).mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma omegaMEquivFinset_val {n : ℕ} (x : OmegaM n) :
    ((omegaMEquivFinset n x : ↥(omegaMFinset n)) : Subtype (C2nValid n)) = x.1 := by rfl

@[simp]
lemma omegaMEquivFinset_symm_val {n : ℕ} (x : ↥(omegaMFinset n)) :
    ((omegaMEquivFinset n).symm x).1 = x.1 := by rfl

/-- Global mountain-valley flip involution on `Subtype (C2nValid n)`. -/
def c2nFlip (n : ℕ) : Subtype (C2nValid n) ≃ Subtype (C2nValid n) where
  toFun σ := ⟨MVAssignment.flip σ.1, by
    rw [c2nValid_iff, MVAssignment.satisfiesMaekawa_iff, MVAssignment.mvDiff_flip]
    rcases (MVAssignment.satisfiesMaekawa_iff _).mp σ.2 with h | h <;> simp [h]⟩
  invFun σ := ⟨MVAssignment.flip σ.1, by
    rw [c2nValid_iff, MVAssignment.satisfiesMaekawa_iff, MVAssignment.mvDiff_flip]
    rcases (MVAssignment.satisfiesMaekawa_iff _).mp σ.2 with h | h <;> simp [h]⟩
  left_inv σ := Subtype.ext (MVAssignment.flip_flip σ.1)
  right_inv σ := Subtype.ext (MVAssignment.flip_flip σ.1)

@[simp]
lemma c2nFlip_apply_val {n : ℕ} (σ : Subtype (C2nValid n)) :
    (c2nFlip n σ).1 = MVAssignment.flip σ.1 := by rfl

@[simp]
lemma c2nFlip_symm {n : ℕ} : (c2nFlip n).symm = c2nFlip n := by rfl

lemma c2nFlip_mem_omegaMFinset_iff {n : ℕ} (hn : 1 ≤ n) (σ : Subtype (C2nValid n)) :
    c2nFlip n σ ∈ omegaMFinset n ↔ σ ∈ omegaVFinset n := by
  have hsum := MVAssignment.mountainCount_add_valleyCount σ.1
  rw [Fintype.card_fin] at hsum
  simp only [mem_omegaMFinset, mem_omegaVFinset, c2nFlip_apply_val,
    MVAssignment.mountainCount_flip]
  omega

private lemma faceFlipStep_c2nFlip (n : ℕ) (x : Subtype (C2nValid n)) (i : Fin (2 * n)) :
    faceFlipStep (C2nValid n) (c2nFaceBoundary n) (c2nFlip n x) i =
      c2nFlip n (faceFlipStep (C2nValid n) (c2nFaceBoundary n) x i) := by
  by_cases h : C2nValid n (faceFlip (c2nFaceBoundary n) i x.1)
  · have h' : C2nValid n (faceFlip (c2nFaceBoundary n) i (c2nFlip n x).1) := by
      rw [c2nFlip_apply_val, faceFlip_flip, c2nValid_iff, MVAssignment.satisfiesMaekawa_iff,
        MVAssignment.mvDiff_flip]
      rcases (MVAssignment.satisfiesMaekawa_iff _).mp ((c2nValid_iff _).mp h) with h2 | h2 <;>
        simp [h2]
    rw [faceFlipStep_apply_of_pos _ _ _ _ h, faceFlipStep_apply_of_pos _ _ _ _ h']
    exact Subtype.ext (by simp [faceFlip_flip])
  · have h' : ¬ C2nValid n (faceFlip (c2nFaceBoundary n) i (c2nFlip n x).1) := by
      intro hpos
      apply h
      rw [c2nFlip_apply_val, faceFlip_flip, c2nValid_iff, MVAssignment.satisfiesMaekawa_iff,
        MVAssignment.mvDiff_flip] at hpos
      rw [c2nValid_iff, MVAssignment.satisfiesMaekawa_iff]
      rcases hpos with h2 | h2
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    rw [faceFlipStep_apply_of_neg _ _ _ _ h, faceFlipStep_apply_of_neg _ _ _ _ h']

lemma faceFlipMatrix_c2nFlip (n : ℕ) (x y : Subtype (C2nValid n)) :
    faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) (c2nFlip n x) (c2nFlip n y) =
      faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) x y := by
  rw [faceFlipMatrix_apply, faceFlipMatrix_apply]
  have hdiag : (if c2nFlip n x = c2nFlip n y then (1 : ℝ) else 0) = if x = y then 1 else 0 := by
    simp [(c2nFlip n).injective.eq_iff]
  have hcard : (Finset.univ.filter fun f : Fin (2 * n) ↦
        faceFlipStep (C2nValid n) (c2nFaceBoundary n) (c2nFlip n x) f = c2nFlip n y).card =
      (Finset.univ.filter fun f : Fin (2 * n) ↦
        faceFlipStep (C2nValid n) (c2nFaceBoundary n) x f = y).card := by
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, faceFlipStep_c2nFlip,
      (c2nFlip n).injective.eq_iff]
  rw [hdiag, hcard]

theorem card_omegaMFinset {n : ℕ} (hn : 1 ≤ n) :
    (omegaMFinset n).card = Nat.choose (2 * n) (n + 1) := by
  have hcnt_all := MVAssignment.card_mvAssignment_mountainCount_eq (E := Fin (2 * n)) (n + 1)
  rw [Fintype.card_fin] at hcnt_all
  rw [← hcnt_all]
  refine Finset.card_bij (fun σ _ ↦ σ.1) ?_ ?_ ?_
  · intro σ hσ
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_omegaMFinset σ).mp hσ⟩
  · intro σ₁ _ σ₂ _ h
    exact Subtype.ext h
  · intro σ hσ
    have hcnt : σ.mountainCount = n + 1 := (Finset.mem_filter.mp hσ).2
    have hv : C2nValid n σ := (c2nValid_iff_mountainCount_eq hn σ).mpr (Or.inl hcnt)
    exact ⟨⟨σ, hv⟩, (mem_omegaMFinset _).mpr hcnt, rfl⟩

theorem card_omegaM {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (OmegaM n) = Nat.choose (2 * n) (n + 1) := by
  rw [Fintype.card_congr (omegaMEquivFinset n), Fintype.card_coe, card_omegaMFinset hn]

theorem card_omegaVFinset {n : ℕ} (hn : 1 ≤ n) :
    (omegaVFinset n).card = Nat.choose (2 * n) (n + 1) := by
  rw [← card_omegaMFinset hn]
  refine Finset.card_bij (fun σ _ ↦ c2nFlip n σ) ?_ ?_ ?_
  · intro σ hσ
    exact (c2nFlip_mem_omegaMFinset_iff hn σ).mpr hσ
  · intro σ₁ _ σ₂ _ h
    exact (c2nFlip n).injective h
  · intro τ hτ
    have hflip : c2nFlip n (c2nFlip n τ) = τ := Subtype.ext (MVAssignment.flip_flip τ.1)
    refine ⟨c2nFlip n τ, ?_, hflip⟩
    rw [← c2nFlip_mem_omegaMFinset_iff hn, hflip]
    exact hτ

lemma two_mul_card_omegaMFinset {n : ℕ} (hn : 1 ≤ n) :
    2 * (omegaMFinset n).card = Fintype.card (Subtype (C2nValid n)) := by
  rw [card_omegaMFinset hn, card_c2nValid hn]

lemma omegaMFinset_nonempty {n : ℕ} (hn : 1 ≤ n) : (omegaMFinset n).Nonempty := by
  rw [← Finset.card_pos, card_omegaMFinset hn]
  exact Nat.choose_pos (by omega)

lemma nonempty_omegaM {n : ℕ} (hn : 1 ≤ n) : Nonempty (OmegaM n) :=
  ⟨(omegaMEquivFinset n).symm (omegaMFinset_nonempty hn).to_subtype.some⟩

lemma nontrivial_omegaM {n : ℕ} (hn2 : 2 ≤ n) : Nontrivial (OmegaM n) := by
  have hn : 1 ≤ n := by omega
  let σ₀ : MVAssignment (Fin (2 * n)) := fun j ↦ if (j : ℕ) < n + 1 then .mountain else .valley
  let σ₁ : MVAssignment (Fin (2 * n)) :=
    fun j ↦ if 0 < (j : ℕ) ∧ (j : ℕ) < n + 2 then .mountain else .valley
  have h0_cnt : σ₀.mountainCount = n + 1 := by
    rw [MVAssignment.mountainCount_def, MVAssignment.mountainCountOn_def,
      MVAssignment.mountainFinset_def]
    have hset : Finset.univ.filter (fun j : Fin (2 * n) ↦ σ₀ j = .mountain) =
        Finset.univ.image (Fin.castLE (by omega : n + 1 ≤ 2 * n)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, σ₀]
      constructor
      · intro hj
        split_ifs at hj with h
        exact ⟨⟨j.1, h⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        simp [k.isLt]
    rw [hset, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]
  have h1_cnt : σ₁.mountainCount = n + 1 := by
    rw [MVAssignment.mountainCount_def, MVAssignment.mountainCountOn_def,
      MVAssignment.mountainFinset_def]
    let f : Fin (n + 1) → Fin (2 * n) := fun k ↦ ⟨k.1 + 1, by omega⟩
    have hf_inj : Function.Injective f := fun a b hab ↦ Fin.ext (by
      have := congrArg Fin.val hab; dsimp [f] at this; omega)
    have hset : Finset.univ.filter (fun j : Fin (2 * n) ↦ σ₁ j = .mountain) =
        Finset.univ.image f := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, σ₁]
      constructor
      · intro hj
        split_ifs at hj with h
        exact ⟨⟨j.1 - 1, by omega⟩, Fin.ext (by dsimp [f]; omega)⟩
      · rintro ⟨k, rfl⟩
        have hk : 0 < (f k : ℕ) ∧ (f k : ℕ) < n + 2 := by dsimp [f]; omega
        simp [hk]
    rw [hset, Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
  have h0v : C2nValid n σ₀ := (c2nValid_iff_mountainCount_eq hn σ₀).mpr (Or.inl h0_cnt)
  have h1v : C2nValid n σ₁ := (c2nValid_iff_mountainCount_eq hn σ₁).mpr (Or.inl h1_cnt)
  refine ⟨⟨⟨⟨σ₀, h0v⟩, h0_cnt⟩, ⟨⟨σ₁, h1v⟩, h1_cnt⟩, ?_⟩⟩
  intro heq
  have hval := congrArg (fun x : OmegaM n ↦ x.1.1 ⟨0, by omega⟩) heq
  simp [σ₀, σ₁] at hval

lemma omegaMFinset_disjoint_omegaVFinset {n : ℕ} (hn : 1 ≤ n) :
    Disjoint (omegaMFinset n) (omegaVFinset n) := by
  rw [Finset.disjoint_left]
  intro σ hM hV
  rw [mem_omegaMFinset] at hM
  rw [mem_omegaVFinset] at hV
  omega

lemma omegaMFinset_union_omegaVFinset {n : ℕ} (hn : 1 ≤ n) :
    omegaMFinset n ∪ omegaVFinset n = Finset.univ := by
  ext σ
  simp only [Finset.mem_union, mem_omegaMFinset, mem_omegaVFinset, Finset.mem_univ, iff_true]
  exact (c2nValid_iff_mountainCount_eq hn σ.1).mp σ.2

lemma sum_omegaMFinset_uniformDist {n : ℕ} (hn : 1 ≤ n) :
    ∑ y ∈ omegaMFinset n, uniformDist (Subtype (C2nValid n)) y = 1 / 2 := by
  simp only [uniformDist_apply, Finset.sum_const, nsmul_eq_mul, ← two_mul_card_omegaMFinset hn]
  have hpos : (omegaMFinset n).card ≠ 0 := (omegaMFinset_nonempty hn).card_pos.ne'
  push_cast
  field_simp

lemma sum_omegaVFinset_uniformDist {n : ℕ} (hn : 1 ≤ n) :
    ∑ y ∈ omegaVFinset n, uniformDist (Subtype (C2nValid n)) y = 1 / 2 := by
  simp only [uniformDist_apply, Finset.sum_const, nsmul_eq_mul, card_omegaVFinset hn,
    card_c2nValid hn]
  have hpos : (Nat.choose (2 * n) (n + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  push_cast
  field_simp

/-- Number of `MM` faces (`σ i = .mountain ∧ σ (cyclicSucc hm i) = .mountain`) in `C_{2n}`. -/
def mmFaceCount {n : ℕ} (hm : 0 < 2 * n) (σ : MVAssignment (Fin (2 * n))) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦
    σ i = .mountain ∧ σ (cyclicSucc hm i) = .mountain).card

/-- Number of `VV` faces (`σ i = .valley ∧ σ (cyclicSucc hm i) = .valley`) in `C_{2n}`. -/
def vvFaceCount {n : ℕ} (hm : 0 < 2 * n) (σ : MVAssignment (Fin (2 * n))) : ℕ :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦
    σ i = .valley ∧ σ (cyclicSucc hm i) = .valley).card

lemma mmFaceCount_def {n : ℕ} (hm : 0 < 2 * n) (σ : MVAssignment (Fin (2 * n))) :
    mmFaceCount hm σ = (Finset.univ.filter fun i : Fin (2 * n) ↦
      σ i = .mountain ∧ σ (cyclicSucc hm i) = .mountain).card := by rfl

lemma vvFaceCount_def {n : ℕ} (hm : 0 < 2 * n) (σ : MVAssignment (Fin (2 * n))) :
    vvFaceCount hm σ = (Finset.univ.filter fun i : Fin (2 * n) ↦
      σ i = .valley ∧ σ (cyclicSucc hm i) = .valley).card := by rfl

/-- Exact algebraic count: `n_MM - n_VV = ∑ i, (σ i).toInt`. -/
theorem mmFaceCount_sub_vvFaceCount_eq_sum_toInt {n : ℕ} (hm : 0 < 2 * n)
    (σ : MVAssignment (Fin (2 * n))) :
    (mmFaceCount hm σ : ℤ) - (vvFaceCount hm σ : ℤ) = ∑ i : Fin (2 * n), (σ i).toInt := by
  have hpt : ∀ i : Fin (2 * n),
      (σ i).toInt + (σ (cyclicSucc hm i)).toInt =
        2 * (if σ i = .mountain ∧ σ (cyclicSucc hm i) = .mountain then (1 : ℤ) else 0) -
          2 * (if σ i = .valley ∧ σ (cyclicSucc hm i) = .valley then (1 : ℤ) else 0) := by
    intro i
    cases σ i <;> cases σ (cyclicSucc hm i) <;> simp
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) ↦ hpt i
  have hshift : ∑ i : Fin (2 * n), (σ (cyclicSucc hm i)).toInt = ∑ i : Fin (2 * n), (σ i).toInt :=
    Equiv.sum_comp (cyclicSuccEquiv hm) (fun j ↦ (σ j).toInt)
  rw [Finset.sum_add_distrib, hshift, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    at hsum
  have hmm : ∑ i : Fin (2 * n),
      (if σ i = .mountain ∧ σ (cyclicSucc hm i) = .mountain then (1 : ℤ) else 0) =
      (mmFaceCount hm σ : ℤ) := by
    rw [mmFaceCount_def, Finset.sum_boole]
  have hvv : ∑ i : Fin (2 * n),
      (if σ i = .valley ∧ σ (cyclicSucc hm i) = .valley then (1 : ℤ) else 0) =
      (vvFaceCount hm σ : ℤ) := by
    rw [vvFaceCount_def, Finset.sum_boole]
  rw [hmm, hvv] at hsum
  omega

lemma two_le_mmFaceCount_of_mem_omegaM {n : ℕ} (hn : 1 ≤ n) (σ : Subtype (C2nValid n))
    (hσ : σ ∈ omegaMFinset n) :
    2 ≤ mmFaceCount (by omega : 0 < 2 * n) σ.1 := by
  have hm : 0 < 2 * n := by omega
  have hdiff := mmFaceCount_sub_vvFaceCount_eq_sum_toInt hm σ.1
  rw [← MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
    Fintype.card_fin, (mem_omegaMFinset σ).mp hσ] at hdiff
  omega

lemma two_le_vvFaceCount_of_mem_omegaV {n : ℕ} (hn : 1 ≤ n) (σ : Subtype (C2nValid n))
    (hσ : σ ∈ omegaVFinset n) :
    2 ≤ vvFaceCount (by omega : 0 < 2 * n) σ.1 := by
  have hm : 0 < 2 * n := by omega
  have hdiff := mmFaceCount_sub_vvFaceCount_eq_sum_toInt hm σ.1
  rw [← MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
    Fintype.card_fin, (mem_omegaVFinset σ).mp hσ] at hdiff
  omega

private lemma faceFlip_c2nFaceBoundary_sum_toInt {n : ℕ} (hn : 1 ≤ n)
    (σ : MVAssignment (Fin (2 * n))) (i : Fin (2 * n)) :
    ∑ e : Fin (2 * n), (faceFlip (c2nFaceBoundary n) i σ e).toInt =
      (∑ e : Fin (2 * n), (σ e).toInt) -
        2 * ((σ i).toInt + (σ (cyclicSucc (by omega : 0 < 2 * n) i)).toInt) := by
  have hm : 0 < 2 * n := by omega
  have hne : i ≠ cyclicSucc hm i := ne_cyclicSucc_of_one_le hn i
  have hdiff : ∑ e : Fin (2 * n),
      ((faceFlip (c2nFaceBoundary n) i σ e).toInt - (σ e).toInt) =
      -2 * ((σ i).toInt + (σ (cyclicSucc hm i)).toInt) := by
    have hother : ∀ e ∈ Finset.univ.filter (fun e ↦ e ∉ c2nFaceBoundary n i),
        (faceFlip (c2nFaceBoundary n) i σ e).toInt - (σ e).toInt = 0 := by
      intro e he
      rw [faceFlip_apply_notMem _ _ _ (Finset.mem_filter.mp he).2, sub_self]
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun e : Fin (2 * n) ↦ e ∈ c2nFaceBoundary n i)
      (fun e ↦ (faceFlip (c2nFaceBoundary n) i σ e).toInt - (σ e).toInt)
    rw [Finset.sum_eq_zero hother, add_zero] at hsplit
    have hfil : Finset.univ.filter (fun e : Fin (2 * n) ↦ e ∈ c2nFaceBoundary n i) =
        {i, cyclicSucc hm i} := by
      ext e
      simp [mem_c2nFaceBoundary hm]
    rw [← hsplit, hfil, Finset.sum_pair hne,
      faceFlip_apply_mem _ _ _ ((mem_c2nFaceBoundary hm i i).mpr (Or.inl rfl)),
      faceFlip_apply_mem _ _ _ ((mem_c2nFaceBoundary hm i _).mpr (Or.inr rfl)),
      CreaseSign.toInt_flip, CreaseSign.toInt_flip]
    ring
  rw [Finset.sum_sub_distrib] at hdiff
  omega

theorem faceFlip_mm_mem_omegaV {n : ℕ} (hn : 1 ≤ n) (σ : Subtype (C2nValid n))
    (hσ : σ ∈ omegaMFinset n) {i : Fin (2 * n)}
    (hmm : σ.1 i = .mountain ∧ σ.1 (cyclicSucc (by omega : 0 < 2 * n) i) = .mountain) :
    let τ := faceFlip (c2nFaceBoundary n) i σ.1
    C2nValid n τ ∧ τ.mountainCount = n - 1 := by
  intro τ
  have hm : 0 < 2 * n := by omega
  have hsum := faceFlip_c2nFaceBoundary_sum_toInt hn σ.1 i
  rw [← MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
    Fintype.card_fin] at hsum
  rw [← MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
    Fintype.card_fin, (mem_omegaMFinset σ).mp hσ] at hsum
  rw [hmm.1, hmm.2, CreaseSign.toInt_mountain] at hsum
  have hcnt : τ.mountainCount = n - 1 := by change (faceFlip _ i σ.1).mountainCount = n - 1; omega
  exact ⟨(c2nValid_iff_mountainCount_eq hn τ).mpr (Or.inr hcnt), hcnt⟩

theorem faceFlip_vv_mem_omegaM {n : ℕ} (hn : 1 ≤ n) (σ : Subtype (C2nValid n))
    (hσ : σ ∈ omegaVFinset n) {i : Fin (2 * n)}
    (hvv : σ.1 i = .valley ∧ σ.1 (cyclicSucc (by omega : 0 < 2 * n) i) = .valley) :
    let τ := faceFlip (c2nFaceBoundary n) i σ.1
    C2nValid n τ ∧ τ.mountainCount = n + 1 := by
  intro τ
  have hm : 0 < 2 * n := by omega
  have hsum := faceFlip_c2nFaceBoundary_sum_toInt hn σ.1 i
  rw [← MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
    Fintype.card_fin] at hsum
  rw [← MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
    Fintype.card_fin, (mem_omegaVFinset σ).mp hσ] at hsum
  rw [hvv.1, hvv.2, CreaseSign.toInt_valley] at hsum
  have hcnt : τ.mountainCount = n + 1 := by change (faceFlip _ i σ.1).mountainCount = n + 1; omega
  exact ⟨(c2nValid_iff_mountainCount_eq hn τ).mpr (Or.inl hcnt), hcnt⟩

theorem faceFlip_mixed_mountainCount {n : ℕ} (hn : 1 ≤ n) (σ : MVAssignment (Fin (2 * n)))
    {i : Fin (2 * n)} (hmix : σ i ≠ σ (cyclicSucc (by omega : 0 < 2 * n) i)) :
    (faceFlip (c2nFaceBoundary n) i σ).mountainCount = σ.mountainCount := by
  have hm : 0 < 2 * n := by omega
  have hsum := faceFlip_c2nFaceBoundary_sum_toInt hn σ i
  rw [← MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
    Fintype.card_fin] at hsum
  rw [← MVAssignment.mvDiff_eq_sum_toInt, MVAssignment.mvDiff_eq_two_mul_mountainCount_sub_card,
    Fintype.card_fin] at hsum
  have h0 : (σ i).toInt + (σ (cyclicSucc hm i)).toInt = 0 :=
    CreaseSign.toInt_add_toInt_eq_zero_of_ne hmix
  omega

/-- Uniform entry lower bound into `omegaMFinset n` from every state in `Subtype (C2nValid n)` for
`1 ≤ n`: `1 / (2 * n) ≤ ∑ y ∈ omegaMFinset n, faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) z y`.
-/
theorem one_div_two_mul_le_sum_omegaMFinset_faceFlipMatrix {n : ℕ} (hn : 1 ≤ n)
    (z : Subtype (C2nValid n)) :
    (1 : ℝ) / (2 * (n : ℝ)) ≤
      ∑ y ∈ omegaMFinset n, faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) z y := by
  classical
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  let P := faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)
  have hP : IsStochasticMatrix P :=
    isStochasticMatrix_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n)
  by_cases hz : z ∈ omegaMFinset n
  · have hdiag : (1 / 2 : ℝ) ≤ P z z :=
      half_le_diag_faceFlipMatrix (C2nValid n) (c2nFaceBoundary n) z
    have hle : (1 : ℝ) / (2 * (n : ℝ)) ≤ 1 / 2 := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hmem : P z z ≤ ∑ y ∈ omegaMFinset n, P z y :=
      Finset.single_le_sum (fun y _ ↦ hP.nonneg z y) hz
    exact hle.trans (hdiag.trans hmem)
  · have hzV : z ∈ omegaVFinset n := by
      have hu := Finset.mem_univ z
      rw [← omegaMFinset_union_omegaVFinset hn, Finset.mem_union] at hu
      exact hu.resolve_left hz
    have hm : 0 < 2 * n := by omega
    have hvv : 2 ≤ vvFaceCount hm z.1 := two_le_vvFaceCount_of_mem_omegaV hn z hzV
    let S_vv := Finset.univ.filter fun i : Fin (2 * n) ↦
      z.1 i = .valley ∧ z.1 (cyclicSucc hm i) = .valley
    have hS_vv : 2 ≤ S_vv.card := hvv
    obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < S_vv.card)
    have hi₁_vv : z.1 i₁ = .valley ∧ z.1 (cyclicSucc hm i₁) = .valley :=
      (Finset.mem_filter.mp hi₁).2
    have hi₂_vv : z.1 i₂ = .valley ∧ z.1 (cyclicSucc hm i₂) = .valley :=
      (Finset.mem_filter.mp hi₂).2
    rcases eq_or_lt_of_le hn with rfl | hn2
    · let y₁ : Subtype (C2nValid 1) :=
        ⟨faceFlip (c2nFaceBoundary 1) i₁ z.1, (faceFlip_vv_mem_omegaM le_rfl z hzV hi₁_vv).1⟩
      have hy₁M : y₁ ∈ omegaMFinset 1 :=
        (mem_omegaMFinset y₁).mpr (faceFlip_vv_mem_omegaM le_rfl z hzV hi₁_vv).2
      have hne : z ≠ y₁ := by
        intro heq
        have h1 := congrArg (fun u : Subtype (C2nValid 1) ↦ u.1.mountainCount) heq
        rw [(mem_omegaVFinset z).mp hzV, (mem_omegaMFinset y₁).mp hy₁M] at h1
        omega
      have hy₁_eq : ∀ i : Fin (2 * 1), faceFlip (c2nFaceBoundary 1) i z.1 = y₁.1 := by
        intro i
        have hi_mem : i ∈ S_vv := by
          have : S_vv.card = 2 := le_antisymm
            ((Finset.card_filter_le _ _).trans (by simp)) hS_vv
          have hsub : S_vv = Finset.univ := Finset.eq_univ_of_card _ (by simpa)
          rw [hsub]; exact Finset.mem_univ i
        have hivv := (Finset.mem_filter.mp hi_mem).2
        ext e
        have hm1 : 0 < 2 * 1 := by omega
        have he_mem : e ∈ c2nFaceBoundary 1 i := by
          rw [mem_c2nFaceBoundary hm1]
          fin_cases i <;> fin_cases e <;> simp [Fin.ext_iff, cyclicSucc_val]
        have he_mem₁ : e ∈ c2nFaceBoundary 1 i₁ := by
          rw [mem_c2nFaceBoundary hm1]
          fin_cases i₁ <;> fin_cases e <;> simp [Fin.ext_iff, cyclicSucc_val]
        rw [faceFlip_apply_mem _ _ _ he_mem]
        change _ = faceFlip (c2nFaceBoundary 1) i₁ z.1 e
        rw [faceFlip_apply_mem _ _ _ he_mem₁]
      have hPzy₁ : P z y₁ = 1 / 2 := by
        dsimp only [P]
        rw [faceFlipMatrix_apply_of_ne _ _ hne]
        have hfil : Finset.univ.filter (fun i : Fin (2 * 1) ↦
            faceFlip (c2nFaceBoundary 1) i z.1 = y₁.1) = Finset.univ := by
          ext i; simp [hy₁_eq i]
        rw [hfil, Finset.card_univ, Fintype.card_fin]
        norm_num
      have hmem : P z y₁ ≤ ∑ y ∈ omegaMFinset 1, P z y :=
        Finset.single_le_sum (fun y _ ↦ hP.nonneg z y) hy₁M
      linarith [show (1 : ℝ) / (2 * ((1 : ℕ) : ℝ)) = 1 / 2 by norm_num]
    · let y₁ : Subtype (C2nValid n) :=
        ⟨faceFlip (c2nFaceBoundary n) i₁ z.1, (faceFlip_vv_mem_omegaM hn z hzV hi₁_vv).1⟩
      let y₂ : Subtype (C2nValid n) :=
        ⟨faceFlip (c2nFaceBoundary n) i₂ z.1, (faceFlip_vv_mem_omegaM hn z hzV hi₂_vv).1⟩
      have hy₁M : y₁ ∈ omegaMFinset n :=
        (mem_omegaMFinset y₁).mpr (faceFlip_vv_mem_omegaM hn z hzV hi₁_vv).2
      have hy₂M : y₂ ∈ omegaMFinset n :=
        (mem_omegaMFinset y₂).mpr (faceFlip_vv_mem_omegaM hn z hzV hi₂_vv).2
      have hne₁ : z ≠ y₁ := fun heq ↦ by
        have h1 := congrArg (fun u : Subtype (C2nValid n) ↦ u.1.mountainCount) heq
        rw [(mem_omegaVFinset z).mp hzV, (mem_omegaMFinset y₁).mp hy₁M] at h1
        omega
      have hne₂ : z ≠ y₂ := fun heq ↦ by
        have h1 := congrArg (fun u : Subtype (C2nValid n) ↦ u.1.mountainCount) heq
        rw [(mem_omegaVFinset z).mp hzV, (mem_omegaMFinset y₂).mp hy₂M] at h1
        omega
      have hy₁₂ : y₁ ≠ y₂ := by
        intro heq
        have hbnd : c2nFaceBoundary n i₁ = c2nFaceBoundary n i₂ := by
          ext e
          have he₁ := congrArg (fun u : Subtype (C2nValid n) ↦ u.1 e) heq
          dsimp only [y₁, y₂] at he₁
          by_cases h1 : e ∈ c2nFaceBoundary n i₁ <;> by_cases h2 : e ∈ c2nFaceBoundary n i₂
          · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
          · rw [faceFlip_apply_mem _ _ _ h1, faceFlip_apply_notMem _ _ _ h2] at he₁
            exact absurd he₁ (CreaseSign.flip_ne_self _)
          · rw [faceFlip_apply_notMem _ _ _ h1, faceFlip_apply_mem _ _ _ h2] at he₁
            exact absurd he₁.symm (CreaseSign.flip_ne_self _)
          · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
        exact hi₁₂ (c2nFaceBoundary_injective hn2 hbnd)
      have hP1 : (1 : ℝ) / (4 * (n : ℝ)) ≤ P z y₁ := by
        dsimp only [P]
        rw [faceFlipMatrix_apply_of_ne _ _ hne₁, Fintype.card_fin]
        have hpos : 1 ≤ (Finset.univ.filter fun f : Fin (2 * n) ↦
            faceFlip (c2nFaceBoundary n) f z.1 = y₁.1).card :=
          Finset.card_pos.mpr ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hposR : (1 : ℝ) ≤ ((Finset.univ.filter fun f : Fin (2 * n) ↦
            faceFlip (c2nFaceBoundary n) f z.1 = y₁.1).card : ℝ) := by exact_mod_cast hpos
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        calc (1 : ℝ) / (4 * (n : ℝ))
            = (1 : ℝ) / (2 * ((2 * n : ℕ) : ℝ)) * 1 := by push_cast; ring
          _ ≤ (1 : ℝ) / (2 * ((2 * n : ℕ) : ℝ)) * _ :=
              mul_le_mul_of_nonneg_left hposR (by positivity)
      have hP2 : (1 : ℝ) / (4 * (n : ℝ)) ≤ P z y₂ := by
        dsimp only [P]
        rw [faceFlipMatrix_apply_of_ne _ _ hne₂, Fintype.card_fin]
        have hpos : 1 ≤ (Finset.univ.filter fun f : Fin (2 * n) ↦
            faceFlip (c2nFaceBoundary n) f z.1 = y₂.1).card :=
          Finset.card_pos.mpr ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hposR : (1 : ℝ) ≤ ((Finset.univ.filter fun f : Fin (2 * n) ↦
            faceFlip (c2nFaceBoundary n) f z.1 = y₂.1).card : ℝ) := by exact_mod_cast hpos
        have hnR : (0 : ℝ) < n := by exact_mod_cast hn
        calc (1 : ℝ) / (4 * (n : ℝ))
            = (1 : ℝ) / (2 * ((2 * n : ℕ) : ℝ)) * 1 := by push_cast; ring
          _ ≤ (1 : ℝ) / (2 * ((2 * n : ℕ) : ℝ)) * _ :=
              mul_le_mul_of_nonneg_left hposR (by positivity)
      have hpair : P z y₁ + P z y₂ ≤ ∑ y ∈ omegaMFinset n, P z y := by
        have hsub : {y₁, y₂} ⊆ omegaMFinset n := by
          intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu2
          · exact hy₁M
          · rw [Finset.mem_singleton.mp hu2]; exact hy₂M
        calc P z y₁ + P z y₂
            = ∑ y ∈ ({y₁, y₂} : Finset (Subtype (C2nValid n))), P z y :=
              (Finset.sum_pair hy₁₂).symm
          _ ≤ ∑ y ∈ omegaMFinset n, P z y :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun y _ _ ↦ hP.nonneg z y
      linarith [show (1 : ℝ) / (2 * (n : ℝ)) =
        (1 : ℝ) / (4 * (n : ℝ)) + (1 : ℝ) / (4 * (n : ℝ)) by ring]

/-- Counterexample to the literal `1 / n` lower bound printed in `main.tex:613`: for `n = 2` and
`z = (V, V, V, M) ∈ Ω_V`, the exact transition probability into `Ω_M` is `1 / 4 < 1 / 2 = 1 / n`. -/
theorem exit_prob_one_div_n_counterexample :
    ∃ z : Subtype (C2nValid 2),
      ∑ y ∈ omegaMFinset 2, faceFlipMatrix (C2nValid 2) (c2nFaceBoundary 2) z y < 1 / (2 : ℝ) := by
  let z0 : MVAssignment (Fin (2 * 2)) := fun j ↦ if j = 3 then .mountain else .valley
  have hz0_cnt : z0.mountainCount = 1 := by
    rw [MVAssignment.mountainCount_def, MVAssignment.mountainCountOn_def,
      MVAssignment.mountainFinset_def]
    have hfil : Finset.univ.filter (fun j : Fin 4 ↦ z0 j = .mountain) = {3} := by
      ext j; fin_cases j <;> simp [z0]
    rw [hfil, Finset.card_singleton]
  have hz0_v : C2nValid 2 z0 := (c2nValid_iff_mountainCount_eq (by omega) z0).mpr (Or.inr hz0_cnt)
  let z : Subtype (C2nValid 2) := ⟨z0, hz0_v⟩
  refine ⟨z, ?_⟩
  have hbound : ∑ y ∈ omegaMFinset 2,
      faceFlipMatrix (C2nValid 2) (c2nFaceBoundary 2) z y ≤
      (1 / (2 * ((4 : ℕ) : ℝ))) * ∑ i : Fin 4,
        if (faceFlip (c2nFaceBoundary 2) i z.1).mountainCount = 3 then (1 : ℝ) else 0 := by
    have hpt : ∀ y ∈ omegaMFinset 2,
        faceFlipMatrix (C2nValid 2) (c2nFaceBoundary 2) z y =
        (1 / (2 * ((4 : ℕ) : ℝ))) * ((Finset.univ.filter fun i : Fin 4 ↦
          faceFlip (c2nFaceBoundary 2) i z.1 = y.1).card : ℝ) := by
      intro y hy
      have hne : z ≠ y := fun heq ↦ by
        have h1 := congrArg (fun u : Subtype (C2nValid 2) ↦ u.1.mountainCount) heq
        rw [hz0_cnt, (mem_omegaMFinset y).mp hy] at h1
        omega
      rw [faceFlipMatrix_apply_of_ne _ _ hne, Fintype.card_fin]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcast : ∑ y ∈ omegaMFinset 2,
        ((Finset.univ.filter fun i : Fin 4 ↦ faceFlip (c2nFaceBoundary 2) i z.1 = y.1).card : ℝ) =
        ∑ y ∈ omegaMFinset 2, ∑ i : Fin 4,
          if faceFlip (c2nFaceBoundary 2) i z.1 = y.1 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_boole]
    rw [hcast, Finset.sum_comm]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : (faceFlip (c2nFaceBoundary 2) i z.1).mountainCount = 3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      let τ := faceFlip (c2nFaceBoundary 2) i z.1
      have hτv : C2nValid 2 τ := (c2nValid_iff_mountainCount_eq (by omega) τ).mpr (Or.inl hi)
      have hτM : (⟨τ, hτv⟩ : Subtype (C2nValid 2)) ∈ omegaMFinset 2 :=
        (mem_omegaMFinset _).mpr hi
      rw [Finset.sum_eq_single ⟨τ, hτv⟩]
      · simp [τ]
      · intro y _ hy
        have hne : τ ≠ y.1 := fun h ↦ hy (Subtype.ext h.symm)
        simp [τ, hne]
      · intro hmem; exact absurd hτM hmem
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi]
      have h0 : ∑ y ∈ omegaMFinset 2,
          (if faceFlip (c2nFaceBoundary 2) i z.1 = y.1 then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun y hy ↦ ?_
        refine ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ (mem_omegaMFinset y).mp hy) hi
      linarith
  have hzV : z ∈ omegaVFinset 2 := (mem_omegaVFinset z).mpr hz0_cnt
  have hval : ∑ i : Fin 4,
      (if (faceFlip (c2nFaceBoundary 2) i z.1).mountainCount = 3 then (1 : ℝ) else 0) = 2 := by
    have hi0 : (faceFlip (c2nFaceBoundary 2) 0 z.1).mountainCount = 3 := by
      refine (faceFlip_vv_mem_omegaM (by omega) z hzV ?_).2
      have hcs : cyclicSucc (by omega : 0 < 2 * 2) (0 : Fin 4) = 1 := by
        apply Fin.ext; rw [cyclicSucc_val]; rfl
      rw [hcs]; simp [z, z0]
    have hi1 : (faceFlip (c2nFaceBoundary 2) 1 z.1).mountainCount = 3 := by
      refine (faceFlip_vv_mem_omegaM (by omega) z hzV ?_).2
      have hcs : cyclicSucc (by omega : 0 < 2 * 2) (1 : Fin 4) = 2 := by
        apply Fin.ext; rw [cyclicSucc_val]; rfl
      rw [hcs]; simp [z, z0]
    have hi2 : (faceFlip (c2nFaceBoundary 2) 2 z.1).mountainCount ≠ 3 := by
      have hcs : cyclicSucc (by omega : 0 < 2 * 2) (2 : Fin 4) = 3 := by
        apply Fin.ext; rw [cyclicSucc_val]; rfl
      have hmix : z.1 2 ≠ z.1 (cyclicSucc (by omega : 0 < 2 * 2) 2) := by
        rw [hcs]; simp [z, z0]
      rw [faceFlip_mixed_mountainCount (by omega) z.1 hmix, hz0_cnt]; omega
    have hi3 : (faceFlip (c2nFaceBoundary 2) 3 z.1).mountainCount ≠ 3 := by
      have hcs : cyclicSucc (by omega : 0 < 2 * 2) (3 : Fin 4) = 0 := by
        apply Fin.ext; rw [cyclicSucc_val]; rfl
      have hmix : z.1 3 ≠ z.1 (cyclicSucc (by omega : 0 < 2 * 2) 3) := by
        rw [hcs]; simp [z, z0]
      rw [faceFlip_mixed_mountainCount (by omega) z.1 hmix, hz0_cnt]; omega
    rw [Fin.sum_univ_four]
    simp [hi0, hi1, hi2, hi3]
    norm_num
  rw [hval] at hbound
  linarith

/-! ### 4.2.2 Adjacent-transposition lumping on $\Omega_M$ -/

/-- Canonical reference configuration on `Fin (2 * n)` with `n + 1` mountains on `< n + 1` and
`n - 1` valleys on `≥ n + 1`. -/
def c2nBaseConfig (n : ℕ) : MVAssignment (Fin (2 * n)) :=
  fun j ↦ if (j : ℕ) < n + 1 then .mountain else .valley

lemma c2nBaseConfig_apply (n : ℕ) (j : Fin (2 * n)) :
    c2nBaseConfig n j = if (j : ℕ) < n + 1 then .mountain else .valley := by rfl

lemma c2nBaseConfig_mountainCount {n : ℕ} (hn : 1 ≤ n) :
    (c2nBaseConfig n).mountainCount = n + 1 := by
  rw [MVAssignment.mountainCount_def, MVAssignment.mountainCountOn_def,
    MVAssignment.mountainFinset_def]
  have hset : Finset.univ.filter (fun j : Fin (2 * n) ↦ c2nBaseConfig n j = .mountain) =
      Finset.univ.image (Fin.castLE (by omega : n + 1 ≤ 2 * n)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, c2nBaseConfig_apply]
    constructor
    · intro hj
      split_ifs at hj with h
      exact ⟨⟨j.1, h⟩, rfl⟩
    · rintro ⟨k, rfl⟩
      simp [k.isLt]
  rw [hset, Finset.card_image_of_injective _ (Fin.castLE_injective _), Finset.card_fin]

lemma c2nBaseConfig_comp_perm_mountainCount {n : ℕ} (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) :
    MVAssignment.mountainCount (fun j : Fin (2 * n) ↦ c2nBaseConfig n (π j)) = n + 1 := by
  rw [← c2nBaseConfig_mountainCount hn, MVAssignment.mountainCount_def,
    MVAssignment.mountainCountOn_def, MVAssignment.mountainFinset_def,
    MVAssignment.mountainCount_def, MVAssignment.mountainCountOn_def,
    MVAssignment.mountainFinset_def]
  refine Finset.card_bij (fun j _ ↦ π j) ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ (π j), (Finset.mem_filter.mp hj).2⟩
  · intro j₁ _ j₂ _ h
    exact π.injective h
  · intro k hk
    exact ⟨π.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ (π.symm k), by
      simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩

/-- Surjective lumping map `Equiv.Perm (Fin (2 * n)) → OmegaM n` sending `π` to
`fun j ↦ c2nBaseConfig n (π j)`. -/
def c2nTranspositionLump {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin (2 * n))) : OmegaM n :=
  ⟨⟨fun j ↦ c2nBaseConfig n (π j),
      (c2nValid_iff_mountainCount_eq hn _).mpr
        (Or.inl (c2nBaseConfig_comp_perm_mountainCount hn π))⟩,
    c2nBaseConfig_comp_perm_mountainCount hn π⟩

lemma c2nTranspositionLump_apply {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin (2 * n)))
    (j : Fin (2 * n)) :
    (c2nTranspositionLump hn π).1.1 j = c2nBaseConfig n (π j) := by rfl

theorem c2nTranspositionLump_surjective {n : ℕ} (hn : 1 ≤ n) :
    Function.Surjective (c2nTranspositionLump hn) := by
  intro x
  let Mx := Finset.univ.filter fun j : Fin (2 * n) ↦ x.1.1 j = .mountain
  let M0 := Finset.univ.filter fun k : Fin (2 * n) ↦ c2nBaseConfig n k = .mountain
  have hMx_card : Mx.card = n + 1 := by
    have hx := x.2
    rw [MVAssignment.mountainCount_def, MVAssignment.mountainCountOn_def,
      MVAssignment.mountainFinset_def] at hx
    exact hx
  have hM0_card : M0.card = n + 1 := by
    have h0 := c2nBaseConfig_mountainCount hn
    rw [MVAssignment.mountainCount_def, MVAssignment.mountainCountOn_def,
      MVAssignment.mountainFinset_def] at h0
    exact h0
  have hMxc_card : Mxᶜ.card = n - 1 := by
    have := Finset.card_compl Mx
    rw [Fintype.card_fin, hMx_card] at this
    omega
  have hM0c_card : M0ᶜ.card = n - 1 := by
    have := Finset.card_compl M0
    rw [Fintype.card_fin, hM0_card] at this
    omega
  let e1 : ↥Mx ≃ ↥M0 := Fintype.equivOfCardEq (by simp [hMx_card, hM0_card])
  let e2 : ↥(Mxᶜ) ≃ ↥(M0ᶜ) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hMxc_card, hM0c_card])
  let π : Equiv.Perm (Fin (2 * n)) :=
    { toFun := fun j ↦ if hj : j ∈ Mx then (e1 ⟨j, hj⟩).1 else (e2 ⟨j, by simp [hj]⟩).1
      invFun := fun k ↦ if hk : k ∈ M0 then (e1.symm ⟨k, hk⟩).1 else (e2.symm ⟨k, by simp [hk]⟩).1
      left_inv := fun j ↦ by
        by_cases hj : j ∈ Mx
        · have hmem : (e1 ⟨j, hj⟩).1 ∈ M0 := (e1 ⟨j, hj⟩).2
          simp [hj, hmem]
        · have hnot : (e2 ⟨j, by simp [hj]⟩).1 ∉ M0 :=
            Finset.mem_compl.mp (e2 ⟨j, by simp [hj]⟩).2
          simp [hj, hnot]
      right_inv := fun k ↦ by
        by_cases hk : k ∈ M0
        · have hmem : (e1.symm ⟨k, hk⟩).1 ∈ Mx := (e1.symm ⟨k, hk⟩).2
          simp [hk, hmem]
        · have hnot : (e2.symm ⟨k, by simp [hk]⟩).1 ∉ Mx :=
            Finset.mem_compl.mp (e2.symm ⟨k, by simp [hk]⟩).2
          simp [hk, hnot] }
  refine ⟨π, Subtype.ext (Subtype.ext (funext fun j ↦ ?_))⟩
  rw [c2nTranspositionLump_apply]
  by_cases hj : j ∈ Mx
  · have hxj : x.1.1 j = .mountain := (Finset.mem_filter.mp hj).2
    have hπj : π j ∈ M0 := by
      dsimp [π]; simp [hj, (e1 ⟨j, hj⟩).2]
    have hb : c2nBaseConfig n (π j) = .mountain := (Finset.mem_filter.mp hπj).2
    rw [hb, hxj]
  · have hxj : x.1.1 j = .valley := by
      cases hx : x.1.1 j
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩) hj
      · rfl
    have hπj : π j ∉ M0 := by
      dsimp [π]; simp only [hj, ↓reduceDIte]
      exact Finset.mem_compl.mp (e2 ⟨j, by simp [hj]⟩).2
    have hb : c2nBaseConfig n (π j) = .valley := by
      cases hbk : c2nBaseConfig n (π j)
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (π j), hbk⟩) hπj
      · rfl
    rw [hb, hxj]

theorem pushforwardDist_c2nTranspositionLump_uniformDist {n : ℕ} (hn : 1 ≤ n) :
    pushforwardDist (c2nTranspositionLump hn) (uniformDist (Equiv.Perm (Fin (2 * n)))) =
      uniformDist (OmegaM n) := by
  let L := c2nTranspositionLump hn
  let x₀ := L 1
  have hfiber : ∀ x : OmegaM n,
      (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * n)) ↦ L π = x).card =
        (Finset.univ.filter fun ρ : Equiv.Perm (Fin (2 * n)) ↦ L ρ = x₀).card := by
    intro x
    obtain ⟨πx, rfl⟩ := c2nTranspositionLump_surjective hn x
    refine Finset.card_bij (fun π _ ↦ π * πx⁻¹) ?_ ?_ ?_
    · intro π hπ
      have hL : L π = L πx := (Finset.mem_filter.mp hπ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.ext (Subtype.ext (funext fun k ↦ ?_))⟩
      have hk := congrArg (fun u : OmegaM n ↦ u.1.1 (πx⁻¹ k)) hL
      simpa [L, c2nTranspositionLump_apply, x₀, Equiv.Perm.mul_apply] using hk
    · intro π₁ _ π₂ _ h
      exact mul_right_cancel h
    · intro ρ hρ
      have hL : L ρ = x₀ := (Finset.mem_filter.mp hρ).2
      refine ⟨ρ * πx, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Subtype.ext (Subtype.ext (funext fun j ↦ ?_))⟩, by simp⟩
      have hj := congrArg (fun u : OmegaM n ↦ u.1.1 (πx j)) hL
      simpa [L, c2nTranspositionLump_apply, x₀, Equiv.Perm.mul_apply] using hj
  let F₀ : ℕ := (Finset.univ.filter fun ρ : Equiv.Perm (Fin (2 * n)) ↦ L ρ = x₀).card
  have hprod : Fintype.card (OmegaM n) * F₀ = Fintype.card (Equiv.Perm (Fin (2 * n))) := by
    have hsum : ∑ x : OmegaM n,
        (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * n)) ↦ L π = x).card =
        Fintype.card (Equiv.Perm (Fin (2 * n))) := by
      have hcard := Finset.card_eq_sum_card_fiberwise (f := L)
        (s := (Finset.univ : Finset (Equiv.Perm (Fin (2 * n)))))
        (t := (Finset.univ : Finset (OmegaM n))) (fun _ _ ↦ Finset.mem_univ _)
      simpa [Finset.card_univ] using hcard.symm
    calc Fintype.card (OmegaM n) * F₀
        = ∑ _x : OmegaM n, F₀ := by simp [Finset.sum_const]
      _ = ∑ x : OmegaM n,
          (Finset.univ.filter fun π : Equiv.Perm (Fin (2 * n)) ↦ L π = x).card :=
          Finset.sum_congr rfl fun x _ ↦ (hfiber x).symm
      _ = Fintype.card (Equiv.Perm (Fin (2 * n))) := hsum
  ext x
  rw [pushforwardDist_apply, uniformDist_apply]
  have hsum : ∑ π : Equiv.Perm (Fin (2 * n)),
      (if L π = x then uniformDist (Equiv.Perm (Fin (2 * n))) π else 0) =
      ((Finset.univ.filter fun π : Equiv.Perm (Fin (2 * n)) ↦ L π = x).card : ℝ) *
        (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ := by
    rw [← Finset.sum_filter]
    simp [uniformDist_apply, Finset.sum_const, nsmul_eq_mul]
  rw [hsum, hfiber x]
  change (F₀ : ℝ) * (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ)⁻¹ =
    (Fintype.card (OmegaM n) : ℝ)⁻¹
  have : Nonempty (OmegaM n) := nonempty_omegaM hn
  have hM_ne : (Fintype.card (OmegaM n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hP_ne : (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hprodR : (Fintype.card (OmegaM n) : ℝ) * (F₀ : ℝ) =
      (Fintype.card (Equiv.Perm (Fin (2 * n))) : ℝ) := by exact_mod_cast hprod
  have hF0_ne : (F₀ : ℝ) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprodR
    exact hP_ne hprodR.symm
  rw [← hprodR]
  field_simp

/-- Swapping adjacent coordinates `i` and `i + 1` in `x : OmegaM n`. -/
def c2nAdjSwap {n : ℕ} (hn : 1 ≤ n) (x : OmegaM n) (i : Fin (2 * n - 1)) : OmegaM n :=
  let s := Equiv.swap (⟨i.1, by omega⟩ : Fin (2 * n)) ⟨i.1 + 1, by omega⟩
  have hcnt : MVAssignment.mountainCount (fun j : Fin (2 * n) ↦ x.1.1 (s j)) = n + 1 := by
    calc MVAssignment.mountainCount (fun j : Fin (2 * n) ↦ x.1.1 (s j))
        = x.1.1.mountainCount := by
          rw [MVAssignment.mountainCount_def, MVAssignment.mountainCountOn_def,
            MVAssignment.mountainFinset_def, MVAssignment.mountainCount_def,
            MVAssignment.mountainCountOn_def, MVAssignment.mountainFinset_def]
          refine Finset.card_bij (fun j _ ↦ s j) ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ (s j), (Finset.mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ h; exact s.injective h
          · intro k hk
            exact ⟨s.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ (s.symm k), by
              simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩
      _ = n + 1 := x.2
  ⟨⟨fun j ↦ x.1.1 (s j), (c2nValid_iff_mountainCount_eq hn _).mpr (Or.inl hcnt)⟩, hcnt⟩

lemma c2nAdjSwap_apply {n : ℕ} (hn : 1 ≤ n) (x : OmegaM n) (i : Fin (2 * n - 1))
    (j : Fin (2 * n)) :
    (c2nAdjSwap hn x i).1.1 j =
      x.1.1 (Equiv.swap (⟨i.1, by omega⟩ : Fin (2 * n)) ⟨i.1 + 1, by omega⟩ j) := by rfl

lemma c2nAdjSwap_c2nAdjSwap {n : ℕ} (hn : 1 ≤ n) (x : OmegaM n) (i : Fin (2 * n - 1)) :
    c2nAdjSwap hn (c2nAdjSwap hn x i) i = x := by
  refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
  simp [c2nAdjSwap_apply]

lemma c2nAdjSwap_eq_iff {n : ℕ} (hn : 1 ≤ n) (x y : OmegaM n) (i : Fin (2 * n - 1)) :
    c2nAdjSwap hn x i = y ↔ c2nAdjSwap hn y i = x :=
  ⟨fun h ↦ h ▸ c2nAdjSwap_c2nAdjSwap hn x i, fun h ↦ h ▸ c2nAdjSwap_c2nAdjSwap hn y i⟩

lemma c2nTranspositionLump_mul_swap {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin (2 * n)))
    (i : Fin (2 * n - 1)) :
    c2nTranspositionLump hn
        (π * Equiv.swap (⟨i.1, by omega⟩ : Fin (2 * n)) ⟨i.1 + 1, by omega⟩) =
      c2nAdjSwap hn (c2nTranspositionLump hn π) i := by
  refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
  simp [c2nTranspositionLump_apply, c2nAdjSwap_apply, Equiv.Perm.mul_apply]

/-- Unlazy lumped adjacent-transposition transition matrix on `OmegaM n`. -/
noncomputable def c2nAdjLumpMatrix {n : ℕ} (hn : 1 ≤ n) : Matrix (OmegaM n) (OmegaM n) ℝ :=
  Matrix.of fun x y ↦
    (1 / ((2 * n - 1 : ℕ) : ℝ)) *
      ((Finset.univ.filter fun i : Fin (2 * n - 1) ↦ c2nAdjSwap hn x i = y).card : ℝ)

lemma c2nAdjLumpMatrix_apply {n : ℕ} (hn : 1 ≤ n) (x y : OmegaM n) :
    c2nAdjLumpMatrix hn x y =
      (1 / ((2 * n - 1 : ℕ) : ℝ)) *
        ((Finset.univ.filter fun i : Fin (2 * n - 1) ↦ c2nAdjSwap hn x i = y).card : ℝ) := by rfl

/-- Lazy lumped adjacent-transposition transition matrix `Q̃_M` on `OmegaM n`. -/
noncomputable def c2nLazyLumpMatrix {n : ℕ} (hn : 1 ≤ n) : Matrix (OmegaM n) (OmegaM n) ℝ :=
  (c2nAdjLumpMatrix hn).lazyChain

lemma c2nLazyLumpMatrix_def {n : ℕ} (hn : 1 ≤ n) :
    c2nLazyLumpMatrix hn = (c2nAdjLumpMatrix hn).lazyChain := by rfl

lemma c2nLazyLumpMatrix_apply {n : ℕ} (hn : 1 ≤ n) (x y : OmegaM n) :
    c2nLazyLumpMatrix hn x y =
      (1 / 2 : ℝ) * ((if x = y then 1 else 0) + c2nAdjLumpMatrix hn x y) := by
  rw [c2nLazyLumpMatrix_def, Matrix.lazyChain_apply]

theorem isStochasticMatrix_c2nAdjLump {n : ℕ} (hn : 1 ≤ n) :
    IsStochasticMatrix (c2nAdjLumpMatrix hn) := by
  refine ⟨fun x y ↦ by rw [c2nAdjLumpMatrix_apply]; positivity, fun x ↦ ?_⟩
  simp only [c2nAdjLumpMatrix_apply, ← Finset.mul_sum]
  have hsum : ∑ y : OmegaM n,
      ((Finset.univ.filter fun i : Fin (2 * n - 1) ↦ c2nAdjSwap hn x i = y).card : ℝ) =
      ((2 * n - 1 : ℕ) : ℝ) := by
    have hcast : ∑ y : OmegaM n,
        ((Finset.univ.filter fun i : Fin (2 * n - 1) ↦ c2nAdjSwap hn x i = y).card : ℝ) =
        ∑ y : OmegaM n, ∑ i : Fin (2 * n - 1),
          if c2nAdjSwap hn x i = y then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_; rw [Finset.sum_boole]
    rw [hcast, Finset.sum_comm]
    simp
  rw [hsum]
  have hpos : ((2 * n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

theorem isStochasticMatrix_c2nLazyLump {n : ℕ} (hn : 1 ≤ n) :
    IsStochasticMatrix (c2nLazyLumpMatrix hn) :=
  isStochasticMatrix_lazyChain (isStochasticMatrix_c2nAdjLump hn)

theorem isSymm_c2nLazyLump {n : ℕ} (hn : 1 ≤ n) :
    (c2nLazyLumpMatrix hn).IsSymm := by
  ext x y
  simp only [Matrix.transpose_apply, c2nLazyLumpMatrix_apply, c2nAdjLumpMatrix_apply]
  have hdiag : (if y = x then (1 : ℝ) else 0) = if x = y then 1 else 0 := by
    by_cases hxy : x = y <;> simp [hxy, eq_comm]
  rw [hdiag]
  congr 2
  congr 1
  exact_mod_cast congrArg Finset.card (by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact c2nAdjSwap_eq_iff hn y x i)

theorem isReversibleMeasure_c2nLazyLump {n : ℕ} (hn : 1 ≤ n) :
    IsReversibleMeasure (c2nLazyLumpMatrix hn) (uniformDist (OmegaM n)) := by
  intro x y
  simp only [uniformDist_apply]
  have hsymm := congrFun (congrFun (isSymm_c2nLazyLump hn) y) x
  dsimp at hsymm
  rw [hsymm]

theorem half_le_diag_c2nLazyLump {n : ℕ} (hn : 1 ≤ n) (x : OmegaM n) :
    (1 / 2 : ℝ) ≤ c2nLazyLumpMatrix hn x x := by
  rw [c2nLazyLumpMatrix_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  have hnn := (isStochasticMatrix_c2nAdjLump hn).nonneg x x
  linarith

theorem isMarkovLumping_lazyAdjTransposition_c2nLazyLump {n : ℕ} (hn : 1 ≤ n) :
    IsMarkovLumping (lazyAdjTranspositionMatrix (2 * n)) (c2nLazyLumpMatrix hn)
      (c2nTranspositionLump hn) := by
  intro π y
  simp only [lazyAdjTranspositionMatrix_apply, c2nLazyLumpMatrix_apply]
  have hsplit : ∑ τ : Equiv.Perm (Fin (2 * n)),
      (if c2nTranspositionLump hn τ = y then
        (1 / 2 : ℝ) * ((if π = τ then 1 else 0) + adjTranspositionMatrix (2 * n) π τ) else 0) =
      (1 / 2 : ℝ) * (∑ τ : Equiv.Perm (Fin (2 * n)),
        if c2nTranspositionLump hn τ = y then (if π = τ then 1 else 0) else 0) +
      (1 / 2 : ℝ) * (∑ τ : Equiv.Perm (Fin (2 * n)),
        if c2nTranspositionLump hn τ = y then adjTranspositionMatrix (2 * n) π τ else 0) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  have h1 : ∑ τ : Equiv.Perm (Fin (2 * n)),
      (if c2nTranspositionLump hn τ = y then (if π = τ then (1 : ℝ) else 0) else 0) =
      if c2nTranspositionLump hn π = y then 1 else 0 := by
    rw [Finset.sum_eq_single π]
    · simp
    · intro τ _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ π) hmem
  have h2 : ∑ τ : Equiv.Perm (Fin (2 * n)),
      (if c2nTranspositionLump hn τ = y then adjTranspositionMatrix (2 * n) π τ else 0) =
      c2nAdjLumpMatrix hn (c2nTranspositionLump hn π) y := by
    simp only [adjTranspositionMatrix_apply, c2nAdjLumpMatrix_apply]
    have hmul : ∑ τ : Equiv.Perm (Fin (2 * n)),
        (if c2nTranspositionLump hn τ = y then
          (1 / ((2 * n - 1 : ℕ) : ℝ)) *
            ((Finset.univ.filter fun i : Fin (2 * n - 1) ↦
              π * Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = τ).card : ℝ) else 0) =
        (1 / ((2 * n - 1 : ℕ) : ℝ)) * ∑ τ : Equiv.Perm (Fin (2 * n)),
          ∑ i : Fin (2 * n - 1),
            if c2nTranspositionLump hn τ = y then
              (if π * Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = τ then (1 : ℝ) else 0)
            else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      split_ifs with hτ
      · rw [Finset.sum_boole]
      · simp
    rw [hmul, Finset.sum_comm]
    congr 1
    have hinner : ∀ i : Fin (2 * n - 1),
        ∑ τ : Equiv.Perm (Fin (2 * n)),
          (if c2nTranspositionLump hn τ = y then
            (if π * Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ = τ then (1 : ℝ) else 0)
          else 0) =
        if c2nAdjSwap hn (c2nTranspositionLump hn π) i = y then (1 : ℝ) else 0 := by
      intro i
      let τ₀ := π * Equiv.swap (⟨i.1, by omega⟩ : Fin (2 * n)) ⟨i.1 + 1, by omega⟩
      rw [Finset.sum_eq_single τ₀]
      · simp [τ₀, c2nTranspositionLump_mul_swap]
      · intro τ _ hne; simp [τ₀, hne.symm]
      · intro hmem; exact absurd (Finset.mem_univ τ₀) hmem
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_boole]
  rw [h1, h2]
  ring

theorem isPrimitive_c2nLazyLump {n : ℕ} (hn : 1 ≤ n) :
    (c2nLazyLumpMatrix hn).IsPrimitive := by
  have hP := isPrimitive_lazyAdjTranspositionMatrix (by omega : 2 ≤ 2 * n)
  obtain ⟨_, k, hk0, hk⟩ := hP
  refine ⟨(isStochasticMatrix_c2nLazyLump hn).nonneg, k, hk0, fun x y ↦ ?_⟩
  obtain ⟨π₁, rfl⟩ := c2nTranspositionLump_surjective hn x
  obtain ⟨π₂, rfl⟩ := c2nTranspositionLump_surjective hn y
  have hlump := (isMarkovLumping_lazyAdjTransposition_c2nLazyLump hn).pow k
  rw [← hlump π₁ (c2nTranspositionLump hn π₂)]
  have hnn := ((isStochasticMatrix_lazyAdjTranspositionMatrix (by omega : 2 ≤ 2 * n)).pow k).nonneg
  have hsingle : (lazyAdjTranspositionMatrix (2 * n) ^ k) π₁ π₂ ≤
      ∑ τ : Equiv.Perm (Fin (2 * n)),
        if c2nTranspositionLump hn τ = c2nTranspositionLump hn π₂ then
          (lazyAdjTranspositionMatrix (2 * n) ^ k) π₁ τ else 0 := by
    have hmem : (lazyAdjTranspositionMatrix (2 * n) ^ k) π₁ π₂ =
        if c2nTranspositionLump hn π₂ = c2nTranspositionLump hn π₂ then
          (lazyAdjTranspositionMatrix (2 * n) ^ k) π₁ π₂ else 0 := by simp
    rw [hmem]
    refine Finset.single_le_sum (f := fun τ : Equiv.Perm (Fin (2 * n)) ↦
      if c2nTranspositionLump hn τ = c2nTranspositionLump hn π₂ then
        (lazyAdjTranspositionMatrix (2 * n) ^ k) π₁ τ else 0) (fun τ _ ↦ ?_)
      (Finset.mem_univ π₂)
    split_ifs
    · exact hnn π₁ τ
    · exact le_rfl
  exact lt_of_lt_of_le (hk π₁ π₂) hsingle

theorem isIrreducible_c2nLazyLump {n : ℕ} (hn : 1 ≤ n) :
    (c2nLazyLumpMatrix hn).IsIrreducible :=
  ((Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic _).mp (isPrimitive_c2nLazyLump hn)).1

/-- **Mixing time of the lazy adjacent transposition shuffle** (`\label{lem:adj-transposition}`,
Wilson 2004): the lazy adjacent transposition Markov chain on `Equiv.Perm (Fin n)` (`2 ≤ n`) has
`1 / 4`-mixing time `O(n^3 log n)`. -/
theorem lem_adj_transposition :
    ∃ C > 0, ∀ {n : ℕ}, 2 ≤ n →
      ((lazyAdjTranspositionMatrix n).mixingTime
        (uniformDist (Equiv.Perm (Fin n))) (1 / 4) : ℝ) ≤
        C * (n : ℝ) ^ 3 * Real.log n :=
  ProbabilityTheory.lazy_adjTransposition_mixing

theorem exists_const_mixingTime_c2nLazyLump_le :
    ∃ C > 0, ∀ {n : ℕ} (hn : 1 ≤ n),
      ((c2nLazyLumpMatrix hn).mixingTime (uniformDist (OmegaM n)) (1 / 4) : ℝ) ≤
        C * ((2 * n : ℕ) : ℝ) ^ 3 * Real.log ((2 * n : ℕ) : ℝ) := by
  obtain ⟨C, hC, hmix⟩ := lem_adj_transposition
  refine ⟨C, hC, fun {n} hn ↦ ?_⟩
  have hn2 : 2 ≤ 2 * n := by omega
  have hPrim := isPrimitive_lazyAdjTranspositionMatrix hn2
  have hStoch := isStochasticMatrix_lazyAdjTranspositionMatrix hn2
  have hStat := isStationaryMeasure_lazyAdjTranspositionMatrix_uniformDist hn2
  have hProb := isProbDist_uniformDist (Equiv.Perm (Fin (2 * n)))
  have hex : ∃ t : ℕ, (lazyAdjTranspositionMatrix (2 * n)).maxTvDist
      (uniformDist (Equiv.Perm (Fin (2 * n)))) t ≤ 1 / 4 :=
    ⟨_, hPrim.maxTvDist_mixingTime_le hStoch hStat hProb (by norm_num)⟩
  have hle := (isMarkovLumping_lazyAdjTransposition_c2nLazyLump hn).mixingTime_le
    (c2nTranspositionLump_surjective hn) (uniformDist (Equiv.Perm (Fin (2 * n)))) hex
  rw [pushforwardDist_c2nTranspositionLump_uniformDist hn] at hle
  have hleR : ((c2nLazyLumpMatrix hn).mixingTime (uniformDist (OmegaM n)) (1 / 4) : ℝ) ≤
      ((lazyAdjTranspositionMatrix (2 * n)).mixingTime
        (uniformDist (Equiv.Perm (Fin (2 * n)))) (1 / 4) : ℝ) := by exact_mod_cast hle
  exact hleR.trans (hmix hn2)

end Papers.arxiv_2502_04279
