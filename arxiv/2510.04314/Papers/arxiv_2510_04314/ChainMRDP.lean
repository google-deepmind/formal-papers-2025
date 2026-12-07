module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny, "Relative Divergence
   and Maximum Relative Divergence Principle for Grading Functions on Partially Ordered Sets",
   arXiv:2510.04314 (v1), https://arxiv.org/abs/2510.04314. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04314.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Maximum Relative Divergence Principle on Chains and Conditional Probability

Formalization of Sections 2.1 and 2.2 of Dukhovny (`arXiv:2510.04314v1`):
piecewise-linear maximization of General Entropy along a finite chain with
fixed knot values (`Proposition 2.1.1`) and derivation of the conditional
probability formula $P(B \mid A) = P(A \cap B) / P(A)$ via the Maximum
Relative Divergence Principle (`MRDP`) on a three-element event chain.

## Main declarations

- `blockStepN`, `blockStepM`, `idx_lt_succ`: index and value block increments
  $\Delta_k n$ and $\Delta_k m$ between consecutive knots, and knot-index
  bounds.
- `piecewiseLinearChainGF`: piecewise-linear grading function interpolating
  prescribed values `val` at knots `idx`.
- `piecewiseLinearChainGF_isGrading`, `piecewiseLinearChainGF_at_knot`: strict
  monotonicity and knot-interpolation properties of `piecewiseLinearChainGF`.
- `prop_2_1_1_upper_bound`, `prop_2_1_1_attained`, `prop_2_1_1_unique_maximizer`:
  Proposition 2.1.1 (maximum General Entropy under fixed knot values and uniqueness
  of the piecewise-linear maximizer).
- `condProbNullGF`, `condProbTrialGF`, `condProbObj`: null and trial grading
  functions and Relative Divergence objective for conditional probability.
- `hasDerivAt_condProbObj`, `hasDerivAt_condProbObj_deriv`,
  `strictConcaveOn_condProbObj`, `condProb_mrdp_unique_max`: strict concavity and
  unique interior maximum at $x = p_1 / p_2$.

## Source correspondence

- Section 2.1, Proposition 2.1.1, Equation `(3)`, and Section 2.2 in
  `MRDP_for_GFs_on_Posets.tex` (lines 118--158).
-/

namespace Papers.arxiv_2510_04314

open Finset Real Set

public section

/-! ### Proposition 2.1.1: Piecewise-linear maximization of General Entropy -/

/-- Index increment $\Delta_k n = n_{k+1} - n_k$ on block `k : Fin K`. -/
@[expose] def blockStepN {K : ℕ} (idx : Fin (K + 1) → ℕ) (k : Fin K) : ℕ :=
  idx k.succ - idx k.castSucc

@[simp]
theorem blockStepN_apply {K : ℕ} (idx : Fin (K + 1) → ℕ) (k : Fin K) :
    blockStepN idx k = idx k.succ - idx k.castSucc :=
  rfl

/-- Value increment $\Delta_k m = m_{k+1} - m_k$ on block `k : Fin K`. -/
@[expose] def blockStepM {K : ℕ} (val : Fin (K + 1) → ℝ) (k : Fin K) : ℝ :=
  val k.succ - val k.castSucc

@[simp]
theorem blockStepM_apply {K : ℕ} (val : Fin (K + 1) → ℝ) (k : Fin K) :
    blockStepM val k = val k.succ - val k.castSucc :=
  rfl

/-- Strict monotonicity of `idx` implies `0 < blockStepN idx k`. -/
theorem blockStepN_pos {K : ℕ} {idx : Fin (K + 1) → ℕ}
    (hidx : StrictMono idx) (k : Fin K) :
    0 < blockStepN idx k :=
  Nat.sub_pos_of_lt (hidx Fin.castSucc_lt_succ)

/-- Strict monotonicity of `val` implies `0 < blockStepM val k`. -/
theorem blockStepM_pos {K : ℕ} {val : Fin (K + 1) → ℝ}
    (hval : StrictMono val) (k : Fin K) :
    0 < blockStepM val k :=
  sub_pos.mpr (hval Fin.castSucc_lt_succ)

/-- Every knot index `idx k` is strictly below `n + 1` when `idx` is strictly
monotone and `idx (Fin.last K) = n`. -/
theorem idx_lt_succ {K n : ℕ} {idx : Fin (K + 1) → ℕ}
    (hidx_mono : StrictMono idx) (hidx_last : idx (Fin.last K) = n) (k : Fin (K + 1)) :
    idx k < n + 1 :=
  Nat.lt_succ_of_le (hidx_last ▸ hidx_mono.monotone (Fin.le_last k))

private lemma exists_block_of_pos {K n : ℕ} {idx : Fin (K + 1) → ℕ}
    (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n)
    {m : ℕ} (hm0 : 0 < m) (hmn : m ≤ n) :
    ∃ k : Fin K, idx k.castSucc < m ∧ m ≤ idx k.succ := by
  let S : Finset (Fin (K + 1)) := Finset.univ.filter (fun j : Fin (K + 1) ↦ m ≤ idx j)
  have hlast_mem : Fin.last K ∈ S := by
    simp [S, hidx_last, hmn]
  have hS_ne : S.Nonempty := ⟨Fin.last K, hlast_mem⟩
  let j₀ := S.min' hS_ne
  have hj₀_mem : j₀ ∈ S := Finset.min'_mem S hS_ne
  have hm_le_j₀ : m ≤ idx j₀ := (Finset.mem_filter.mp hj₀_mem).2
  have hj₀_ne_zero : j₀ ≠ 0 := by
    intro h0
    rw [h0, hidx_zero] at hm_le_j₀
    omega
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq.mpr hj₀_ne_zero
  refine ⟨k, ?_, by rwa [hk]⟩
  by_contra hnot
  push Not at hnot
  have hcast_mem : k.castSucc ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
  have hle : j₀ ≤ k.castSucc := Finset.min'_le S k.castSucc hcast_mem
  rw [← hk] at hle
  exact not_lt_of_ge hle Fin.castSucc_lt_succ

private lemma block_unique {K : ℕ} {idx : Fin (K + 1) → ℕ}
    (hidx_mono : StrictMono idx) {m : ℕ} {k₁ k₂ : Fin K}
    (h1_lo : idx k₁.castSucc < m) (h1_hi : m ≤ idx k₁.succ)
    (h2_lo : idx k₂.castSucc < m) (h2_hi : m ≤ idx k₂.succ) :
    k₁ = k₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : k₁.succ ≤ k₂.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    have hidx_le : idx k₁.succ ≤ idx k₂.castSucc := hidx_mono.monotone hle
    omega
  · have hle : k₂.succ ≤ k₁.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    have hidx_le : idx k₂.succ ≤ idx k₁.castSucc := hidx_mono.monotone hle
    omega

/-- Piecewise-linear grading function on `Fin (n + 1)` taking `val 0` at `0` and
`a_k + b_k * i` on each block `(idx k.castSucc, idx k.succ]`, with slope
`b_k = blockStepM val k / blockStepN idx k` and intercept
`a_k = val k.succ - b_k * idx k.succ`. -/
noncomputable def piecewiseLinearChainGF {K n : ℕ}
    (idx : Fin (K + 1) → ℕ) (val : Fin (K + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if (i : ℕ) = 0 then val 0
  else
    match (Finset.univ.filter (fun k : Fin K ↦
      idx k.castSucc < (i : ℕ) ∧ (i : ℕ) ≤ idx k.succ)).min with
    | some k =>
        let b := blockStepM val k / (blockStepN idx k : ℝ)
        let a := val k.succ - b * (idx k.succ : ℝ)
        a + b * (i : ℝ)
    | none => val 0

/-- At `i = 0`, `piecewiseLinearChainGF idx val 0 = val 0`. -/
@[simp]
theorem piecewiseLinearChainGF_zero {K : ℕ} (n : ℕ)
    (idx : Fin (K + 1) → ℕ) (val : Fin (K + 1) → ℝ) :
    piecewiseLinearChainGF (n := n) idx val 0 = val 0 := by
  simp [piecewiseLinearChainGF]

/-- Formula for `piecewiseLinearChainGF idx val i` when `i` lies in block `k`,
i.e., `idx k.castSucc < i ∧ i ≤ idx k.succ`. -/
theorem piecewiseLinearChainGF_apply_of_mem_block {K n : ℕ}
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (val : Fin (K + 1) → ℝ) (i : Fin (n + 1)) (k : Fin K)
    (hi_lo : idx k.castSucc < (i : ℕ)) (hi_hi : (i : ℕ) ≤ idx k.succ) :
    piecewiseLinearChainGF idx val i =
      (val k.succ - (blockStepM val k / (blockStepN idx k : ℝ)) * (idx k.succ : ℝ)) +
        (blockStepM val k / (blockStepN idx k : ℝ)) * (i : ℝ) := by
  have hi_ne : (i : ℕ) ≠ 0 := by omega
  let S : Finset (Fin K) :=
    Finset.univ.filter (fun j : Fin K ↦ idx j.castSucc < (i : ℕ) ∧ (i : ℕ) ≤ idx j.succ)
  have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi_lo, hi_hi⟩
  have hS_min : S.min = some k := by
    apply le_antisymm
    · exact Finset.min_le hk_mem
    · refine Finset.le_min fun j hj ↦ ?_
      obtain ⟨hj_lo, hj_hi⟩ := (Finset.mem_filter.mp hj).2
      have hjk : j = k := block_unique hidx_mono hj_lo hj_hi hi_lo hi_hi
      rw [hjk]
      exact le_rfl
  unfold piecewiseLinearChainGF
  change (if (i : ℕ) = 0 then val 0
    else match S.min with
      | some k =>
          let b := blockStepM val k / (blockStepN idx k : ℝ)
          let a := val k.succ - b * (idx k.succ : ℝ)
          a + b * (i : ℝ)
      | none => val 0) = _
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi_ne), hS_min]

/-- `piecewiseLinearChainGF idx val` interpolates the prescribed values `val k`
at every knot `idx k`. -/
theorem piecewiseLinearChainGF_at_knot {K n : ℕ}
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n)
    (val : Fin (K + 1) → ℝ) (k : Fin (K + 1)) :
    piecewiseLinearChainGF idx val ⟨idx k, idx_lt_succ hidx_mono hidx_last k⟩ = val k := by
  refine Fin.cases ?_ ?_ k
  · have h0 : (⟨idx 0, idx_lt_succ hidx_mono hidx_last 0⟩ : Fin (n + 1)) = 0 := by
      ext
      exact hidx_zero
    rw [h0, piecewiseLinearChainGF_zero]
  · intro j
    have hj_lo : idx j.castSucc < idx j.succ := hidx_mono Fin.castSucc_lt_succ
    rw [piecewiseLinearChainGF_apply_of_mem_block hidx_mono val _ j hj_lo le_rfl]
    dsimp only
    ring

private lemma piecewiseLinearChainGF_step_eq {K n : ℕ}
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n)
    (val : Fin (K + 1) → ℝ) (i : Fin n) (k : Fin K)
    (hi_lo : idx k.castSucc ≤ (i : ℕ)) (hi_hi : (i : ℕ) < idx k.succ) :
    chainIncrement (piecewiseLinearChainGF idx val) (RelEmbedding.refl (· ≤ ·)) i =
      blockStepM val k / (blockStepN idx k : ℝ) := by
  have hsucc_lo : idx k.castSucc < (i.succ : ℕ) := by
    simp only [Fin.val_succ]
    omega
  have hsucc_hi : (i.succ : ℕ) ≤ idx k.succ := by
    simp only [Fin.val_succ]
    omega
  rw [chainIncrement_apply, RelEmbedding.refl_apply, RelEmbedding.refl_apply]
  rw [piecewiseLinearChainGF_apply_of_mem_block hidx_mono val i.succ k hsucc_lo hsucc_hi]
  rcases eq_or_lt_of_le hi_lo with heq | hlt
  · have hknot_eq : i.castSucc = ⟨idx k.castSucc, idx_lt_succ hidx_mono hidx_last k.castSucc⟩ := by
      ext
      exact heq.symm
    rw [hknot_eq, piecewiseLinearChainGF_at_knot hidx_mono hidx_zero hidx_last val k.castSucc]
    have hN_pos : (0 : ℝ) < (blockStepN idx k : ℝ) :=
      Nat.cast_pos.mpr (blockStepN_pos hidx_mono k)
    have hidx_cast :
        (idx k.succ : ℝ) - (idx k.castSucc : ℝ) = (blockStepN idx k : ℝ) := by
      rw [blockStepN_apply, Nat.cast_sub (hidx_mono.monotone (Fin.castSucc_le_succ k))]
    have hslope :
        (blockStepM val k / (blockStepN idx k : ℝ)) * (blockStepN idx k : ℝ) =
          blockStepM val k :=
      div_mul_cancel₀ _ hN_pos.ne'
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one, ← heq]
    calc
      val k.succ - blockStepM val k / ↑(blockStepN idx k) * ↑(idx k.succ) +
          blockStepM val k / ↑(blockStepN idx k) * (↑(idx k.castSucc) + 1) -
          val k.castSucc
          = (val k.succ - val k.castSucc) -
              (blockStepM val k / ↑(blockStepN idx k)) *
                (↑(idx k.succ) - ↑(idx k.castSucc)) +
              blockStepM val k / ↑(blockStepN idx k) := by ring
      _ = blockStepM val k - blockStepM val k + blockStepM val k / ↑(blockStepN idx k) := by
          rw [← blockStepM_apply, hidx_cast, hslope]
      _ = blockStepM val k / ↑(blockStepN idx k) := by ring
  · rw [piecewiseLinearChainGF_apply_of_mem_block hidx_mono val i.castSucc k hlt (le_of_lt hi_hi)]
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring

private def findBlock {K n : ℕ} (idx : Fin (K + 1) → ℕ)
    (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n) (i : Fin n) : Fin K :=
  (Finset.univ.filter (fun k : Fin K ↦
    idx k.castSucc < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ idx k.succ)).min.getD
    ⟨0, Nat.pos_of_ne_zero fun hK ↦ by
      subst hK
      have hi : (i : ℕ) < n := i.isLt
      simp [hidx_zero] at hidx_last
      omega⟩

private lemma findBlock_eq_of_mem {K n : ℕ} {idx : Fin (K + 1) → ℕ}
    (hidx_mono : StrictMono idx) (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n)
    (i : Fin n) (k : Fin K)
    (hi_lo : idx k.castSucc ≤ (i : ℕ)) (hi_hi : (i : ℕ) < idx k.succ) :
    findBlock idx hidx_zero hidx_last i = k := by
  let S : Finset (Fin K) := Finset.univ.filter (fun j : Fin K ↦
    idx j.castSucc < (i : ℕ) + 1 ∧ (i : ℕ) + 1 ≤ idx j.succ)
  have hk_mem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, by omega, by omega⟩
  have hS_min : S.min = some k := by
    apply le_antisymm
    · exact Finset.min_le hk_mem
    · refine Finset.le_min fun j hj ↦ ?_
      obtain ⟨hj1, hj2⟩ := (Finset.mem_filter.mp hj).2
      have hjk : j = k := block_unique hidx_mono hj1 hj2 (by omega) (by omega)
      rw [hjk]
      exact le_rfl
  unfold findBlock
  change S.min.getD _ = k
  rw [hS_min]
  rfl

private lemma findBlock_spec {K n : ℕ} {idx : Fin (K + 1) → ℕ}
    (hidx_mono : StrictMono idx) (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n)
    (i : Fin n) :
    idx (findBlock idx hidx_zero hidx_last i).castSucc ≤ (i : ℕ) ∧
      (i : ℕ) < idx (findBlock idx hidx_zero hidx_last i).succ := by
  obtain ⟨k, hk1, hk2⟩ := exists_block_of_pos hidx_zero hidx_last (m := (i : ℕ) + 1)
    (Nat.succ_pos _) (Nat.succ_le_of_lt i.isLt)
  have hfk : findBlock idx hidx_zero hidx_last i = k :=
    findBlock_eq_of_mem hidx_mono hidx_zero hidx_last i k (by omega) (by omega)
  rw [hfk]
  omega

private lemma sigma_fin_eq {K : ℕ} {idx : Fin (K + 1) → ℕ}
    {k₁ k₂ : Fin K} (hk : k₁ = k₂)
    {r₁ : Fin (blockStepN idx k₁)} {r₂ : Fin (blockStepN idx k₂)}
    (hr : (r₁ : ℕ) = (r₂ : ℕ)) :
    (⟨k₁, r₁⟩ : Σ k : Fin K, Fin (blockStepN idx k)) = ⟨k₂, r₂⟩ := by
  subst hk
  congr 1
  exact Fin.ext hr

private def blockStepEquiv {K n : ℕ} {idx : Fin (K + 1) → ℕ}
    (hidx_mono : StrictMono idx) (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n) :
    (Σ k : Fin K, Fin (blockStepN idx k)) ≃ Fin n where
  toFun p :=
    ⟨idx p.1.castSucc + (p.2 : ℕ), by
      have hr : (p.2 : ℕ) < idx p.1.succ - idx p.1.castSucc := p.2.isLt
      have hle : idx p.1.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last p.1.succ)
      omega⟩
  invFun i :=
    let k := findBlock idx hidx_zero hidx_last i
    ⟨k, ⟨(i : ℕ) - idx k.castSucc, by
      obtain ⟨h1, h2⟩ := findBlock_spec hidx_mono hidx_zero hidx_last i
      rw [blockStepN_apply]
      dsimp only [k]
      omega⟩⟩
  left_inv p := by
    rcases p with ⟨k, r⟩
    have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
    have hkk' : findBlock idx hidx_zero hidx_last
        ⟨idx k.castSucc + (r : ℕ), by
          have hle : idx k.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last k.succ)
          omega⟩ = k :=
      findBlock_eq_of_mem hidx_mono hidx_zero hidx_last _ k
        (by dsimp only; omega) (by dsimp only; omega)
    refine sigma_fin_eq hkk' ?_
    simp only [hkk']
    omega
  right_inv i := by
    obtain ⟨h1, _⟩ := findBlock_spec hidx_mono hidx_zero hidx_last i
    ext
    dsimp only
    omega

/-- `piecewiseLinearChainGF idx val` is a grading function whenever `idx` and `val`
are strictly increasing. -/
theorem piecewiseLinearChainGF_isGrading {K : ℕ} (n : ℕ)
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n)
    {val : Fin (K + 1) → ℝ} (hval_mono : StrictMono val) :
    IsGradingFunction (piecewiseLinearChainGF (n := n) idx val) := by
  have hstep_pos : ∀ i : Fin n,
      piecewiseLinearChainGF (n := n) idx val i.castSucc <
        piecewiseLinearChainGF (n := n) idx val i.succ := by
    intro i
    obtain ⟨⟨k, r⟩, hkr⟩ := (blockStepEquiv hidx_mono hidx_zero hidx_last).surjective i
    have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
    have hval : (i : ℕ) = idx k.castSucc + (r : ℕ) := congrArg Fin.val hkr.symm
    have hi_lo : idx k.castSucc ≤ (i : ℕ) := by omega
    have hi_hi : (i : ℕ) < idx k.succ := by omega
    have hinc := piecewiseLinearChainGF_step_eq hidx_mono hidx_zero hidx_last val i k hi_lo hi_hi
    have hpos : 0 < blockStepM val k / (blockStepN idx k : ℝ) :=
      div_pos (blockStepM_pos hval_mono k) (Nat.cast_pos.mpr (blockStepN_pos hidx_mono k))
    rw [chainIncrement_apply, RelEmbedding.refl_apply, RelEmbedding.refl_apply] at hinc
    linarith
  intro a b hab
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  change a < b at hab
  induction b with
  | zero => omega
  | succ b ih =>
      have hb_lt : b < n := Nat.succ_lt_succ_iff.mp hb
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
      · exact (ih (Nat.lt_succ_of_lt hb_lt) hlt).trans (hstep_pos ⟨b, hb_lt⟩)
      · exact hstep_pos ⟨a, hb_lt⟩

private lemma sum_block_increments {K n : ℕ}
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_last : idx (Fin.last K) = n)
    {val : Fin (K + 1) → ℝ}
    {F : Fin (n + 1) → ℝ}
    (hF_knots : ∀ k : Fin (K + 1), F ⟨idx k, idx_lt_succ hidx_mono hidx_last k⟩ = val k)
    (k : Fin K) :
    (∑ r : Fin (blockStepN idx k),
      chainIncrement F (RelEmbedding.refl (· ≤ ·))
        ⟨idx k.castSucc + (r : ℕ), by
          have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
          have hle : idx k.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last k.succ)
          omega⟩) =
      blockStepM val k := by
  let N := blockStepN idx k
  have hle_cast : idx k.castSucc ≤ idx k.succ := hidx_mono.monotone (Fin.castSucc_le_succ k)
  have hle_n : idx k.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last k.succ)
  let g : Fin (N + 1) → ℝ := fun s ↦
    F ⟨idx k.castSucc + (s : ℕ), by
      have hs : (s : ℕ) ≤ idx k.succ - idx k.castSucc := Nat.le_of_lt_succ s.isLt
      omega⟩
  have hterm : ∀ r : Fin N,
      chainIncrement F (RelEmbedding.refl (· ≤ ·))
        ⟨idx k.castSucc + (r : ℕ), by
          have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
          omega⟩ =
        g r.succ - g r.castSucc := by
    intro r
    simp only [chainIncrement_apply, RelEmbedding.refl_apply, g, Fin.val_succ, Fin.val_castSucc]
    congr 2
  simp_rw [hterm]
  rw [sum_fin_sub N g]
  have hlast_idx :
      (⟨idx k.castSucc + (Fin.last N : ℕ), by
        have hs : (Fin.last N : ℕ) ≤ idx k.succ - idx k.castSucc :=
          Nat.le_of_lt_succ (Fin.last N).isLt
        omega⟩ : Fin (n + 1)) =
        ⟨idx k.succ, idx_lt_succ hidx_mono hidx_last k.succ⟩ := by
    ext
    simp only [Fin.val_last, N, blockStepN_apply]
    exact Nat.add_sub_of_le hle_cast
  have hzero_idx :
      (⟨idx k.castSucc + ((0 : Fin (N + 1)) : ℕ), by
        have hs : ((0 : Fin (N + 1)) : ℕ) ≤ idx k.succ - idx k.castSucc :=
          Nat.le_of_lt_succ (0 : Fin (N + 1)).isLt
        omega⟩ : Fin (n + 1)) =
        ⟨idx k.castSucc, idx_lt_succ hidx_mono hidx_last k.castSucc⟩ := by
    ext
    simp
  simp only [g, hlast_idx, hzero_idx, hF_knots, blockStepM_apply]

private lemma block_entropy_le {K n : ℕ}
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_last : idx (Fin.last K) = n)
    {val : Fin (K + 1) → ℝ} (hval_mono : StrictMono val)
    {F : Fin (n + 1) → ℝ} (hF_gf : IsGradingFunction F)
    (hF_knots : ∀ k : Fin (K + 1), F ⟨idx k, idx_lt_succ hidx_mono hidx_last k⟩ = val k)
    (k : Fin K) :
    (- ∑ r : Fin (blockStepN idx k),
      let i : Fin n := ⟨idx k.castSucc + (r : ℕ), by
        have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
        have hle : idx k.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last k.succ)
        omega⟩
      chainIncrement F (RelEmbedding.refl (· ≤ ·)) i *
        Real.log (chainIncrement F (RelEmbedding.refl (· ≤ ·)) i)) ≤
      blockStepM val k * Real.log (blockStepN idx k : ℝ) -
        blockStepM val k * Real.log (blockStepM val k) := by
  let N := blockStepN idx k
  let M := blockStepM val k
  have hN_pos : 0 < N := blockStepN_pos hidx_mono k
  have hN_rpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hM_pos : 0 < M := blockStepM_pos hval_mono k
  let f : Fin N → ℝ := fun r ↦
    chainIncrement F (RelEmbedding.refl (· ≤ ·))
      ⟨idx k.castSucc + (r : ℕ), by
        have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
        have hle : idx k.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last k.succ)
        omega⟩
  have hf_pos : ∀ r : Fin N, 0 < f r := fun r ↦ chainIncrement_pos hF_gf _ _
  have hf_sum : ∑ r : Fin N, f r = M := sum_block_increments hidx_mono hidx_last hF_knots k
  let p : Fin N → ℝ := fun r ↦ f r / M
  have hp_nonneg : ∀ r : Fin N, 0 ≤ p r := fun r ↦ div_nonneg (hf_pos r).le hM_pos.le
  have hp_sum : ∑ r : Fin N, p r = 1 := by
    simp only [p, div_eq_mul_inv, ← Finset.sum_mul, hf_sum, mul_inv_cancel₀ hM_pos.ne']
  have hlem1 := shannonEntropy_le_log hN_pos hp_nonneg hp_sum
  have hlog_rel : ∀ r : Fin N,
      f r * Real.log (f r) = M * (p r * Real.log (p r)) + f r * Real.log M := by
    intro r
    have hfr_eq : f r = M * p r := (mul_div_cancel₀ (f r) hM_pos.ne').symm
    have hpr_pos : 0 < p r := div_pos (hf_pos r) hM_pos
    calc
      f r * Real.log (f r)
          = (M * p r) * Real.log (M * p r) := by rw [hfr_eq]
      _ = (M * p r) * (Real.log M + Real.log (p r)) := by
          rw [Real.log_mul hM_pos.ne' hpr_pos.ne']
      _ = M * (p r * Real.log (p r)) + (M * p r) * Real.log M := by ring
      _ = M * (p r * Real.log (p r)) + f r * Real.log M := by rw [← hfr_eq]
  have hsum_rel :
      - ∑ r : Fin N, f r * Real.log (f r) =
        M * (- ∑ r : Fin N, p r * Real.log (p r)) - M * Real.log M := by
    simp_rw [hlog_rel]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hf_sum]
    ring
  change - ∑ r : Fin N, f r * Real.log (f r) ≤ M * Real.log N - M * Real.log M
  rw [hsum_rel]
  nlinarith

private lemma block_entropy_eq_iff {K n : ℕ}
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_last : idx (Fin.last K) = n)
    {val : Fin (K + 1) → ℝ} (hval_mono : StrictMono val)
    {F : Fin (n + 1) → ℝ} (hF_gf : IsGradingFunction F)
    (hF_knots : ∀ k : Fin (K + 1), F ⟨idx k, idx_lt_succ hidx_mono hidx_last k⟩ = val k)
    (k : Fin K) :
    ((- ∑ r : Fin (blockStepN idx k),
      let i : Fin n := ⟨idx k.castSucc + (r : ℕ), by
        have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
        have hle : idx k.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last k.succ)
        omega⟩
      chainIncrement F (RelEmbedding.refl (· ≤ ·)) i *
        Real.log (chainIncrement F (RelEmbedding.refl (· ≤ ·)) i)) =
      blockStepM val k * Real.log (blockStepN idx k : ℝ) -
        blockStepM val k * Real.log (blockStepM val k)) ↔
      ∀ r : Fin (blockStepN idx k),
        chainIncrement F (RelEmbedding.refl (· ≤ ·))
          ⟨idx k.castSucc + (r : ℕ), by
            have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
            have hle : idx k.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last k.succ)
            omega⟩ =
          blockStepM val k / (blockStepN idx k : ℝ) := by
  let N := blockStepN idx k
  let M := blockStepM val k
  have hN_pos : 0 < N := blockStepN_pos hidx_mono k
  have hM_pos : 0 < M := blockStepM_pos hval_mono k
  let f : Fin N → ℝ := fun r ↦
    chainIncrement F (RelEmbedding.refl (· ≤ ·))
      ⟨idx k.castSucc + (r : ℕ), by
        have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
        have hle : idx k.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last k.succ)
        omega⟩
  have hf_pos : ∀ r : Fin N, 0 < f r := fun r ↦ chainIncrement_pos hF_gf _ _
  have hf_sum : ∑ r : Fin N, f r = M := sum_block_increments hidx_mono hidx_last hF_knots k
  let p : Fin N → ℝ := fun r ↦ f r / M
  have hp_nonneg : ∀ r : Fin N, 0 ≤ p r := fun r ↦ div_nonneg (hf_pos r).le hM_pos.le
  have hp_sum : ∑ r : Fin N, p r = 1 := by
    simp only [p, div_eq_mul_inv, ← Finset.sum_mul, hf_sum, mul_inv_cancel₀ hM_pos.ne']
  have hlog_rel : ∀ r : Fin N,
      f r * Real.log (f r) = M * (p r * Real.log (p r)) + f r * Real.log M := by
    intro r
    have hfr_eq : f r = M * p r := (mul_div_cancel₀ (f r) hM_pos.ne').symm
    have hpr_pos : 0 < p r := div_pos (hf_pos r) hM_pos
    calc
      f r * Real.log (f r)
          = (M * p r) * Real.log (M * p r) := by rw [hfr_eq]
      _ = (M * p r) * (Real.log M + Real.log (p r)) := by
          rw [Real.log_mul hM_pos.ne' hpr_pos.ne']
      _ = M * (p r * Real.log (p r)) + (M * p r) * Real.log M := by ring
      _ = M * (p r * Real.log (p r)) + f r * Real.log M := by rw [← hfr_eq]
  have hsum_rel :
      - ∑ r : Fin N, f r * Real.log (f r) =
        M * (- ∑ r : Fin N, p r * Real.log (p r)) - M * Real.log M := by
    simp_rw [hlog_rel]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hf_sum]
    ring
  change (- ∑ r : Fin N, f r * Real.log (f r) = M * Real.log N - M * Real.log M) ↔
    ∀ r : Fin N, f r = M / (N : ℝ)
  rw [hsum_rel]
  have hcancel :
      (M * (- ∑ r : Fin N, p r * Real.log (p r)) - M * Real.log M =
        M * Real.log N - M * Real.log M) ↔
        (- ∑ r : Fin N, p r * Real.log (p r) = Real.log N) := by
    constructor
    · intro h
      have hmul : M * (- ∑ r : Fin N, p r * Real.log (p r)) = M * Real.log N := by linarith
      exact mul_left_cancel₀ hM_pos.ne' hmul
    · intro h
      rw [h]
  rw [hcancel, shannonEntropy_eq_log_iff hN_pos hp_nonneg hp_sum]
  refine forall_congr' fun r ↦ ?_
  simp only [p]
  rw [div_eq_iff hM_pos.ne', one_div, inv_mul_eq_div]

private lemma chainGeneralEntropy_split_blocks {K n : ℕ}
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n)
    (F : Fin (n + 1) → ℝ) :
    chainGeneralEntropy F (RelEmbedding.refl (· ≤ ·)) =
      ∑ k : Fin K,
        (- ∑ r : Fin (blockStepN idx k),
          let i : Fin n := ⟨idx k.castSucc + (r : ℕ), by
            have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
            have hle : idx k.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last k.succ)
            omega⟩
          chainIncrement F (RelEmbedding.refl (· ≤ ·)) i *
            Real.log (chainIncrement F (RelEmbedding.refl (· ≤ ·)) i)) := by
  rw [chainGeneralEntropy_def]
  rw [← Equiv.sum_comp (blockStepEquiv hidx_mono hidx_zero hidx_last)]
  rw [← Finset.univ_sigma_univ, Finset.sum_sigma, ← Finset.sum_neg_distrib]
  rfl

/-- **Proposition 2.1.1 (upper bound)**: for every grading function `F` on
`Fin (n + 1)` attaining `val k` at each knot `idx k`, General Entropy satisfies
$\mathcal{H}(F) \le \sum_{k=1}^K (\Delta_k m \ln \Delta_k n - \Delta_k m \ln \Delta_k m)$. -/
theorem prop_2_1_1_upper_bound {K n : ℕ}
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n)
    {val : Fin (K + 1) → ℝ} (hval_mono : StrictMono val)
    {F : Fin (n + 1) → ℝ} (hF_gf : IsGradingFunction F)
    (hF_knots : ∀ k : Fin (K + 1), F ⟨idx k, idx_lt_succ hidx_mono hidx_last k⟩ = val k) :
    chainGeneralEntropy F (RelEmbedding.refl (· ≤ ·)) ≤
      ∑ k : Fin K,
        (blockStepM val k * Real.log (blockStepN idx k : ℝ) -
          blockStepM val k * Real.log (blockStepM val k)) := by
  rw [chainGeneralEntropy_split_blocks hidx_mono hidx_zero hidx_last F]
  exact Finset.sum_le_sum fun k _ ↦
    block_entropy_le hidx_mono hidx_last hval_mono hF_gf hF_knots k

/-- **Proposition 2.1.1 (attainment)**: `piecewiseLinearChainGF idx val` attains
the exact General Entropy upper bound. -/
theorem prop_2_1_1_attained {K : ℕ} (n : ℕ)
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n)
    {val : Fin (K + 1) → ℝ} (hval_mono : StrictMono val) :
    chainGeneralEntropy (piecewiseLinearChainGF (n := n) idx val) (RelEmbedding.refl (· ≤ ·)) =
      ∑ k : Fin K,
        (blockStepM val k * Real.log (blockStepN idx k : ℝ) -
          blockStepM val k * Real.log (blockStepM val k)) := by
  have hgf := piecewiseLinearChainGF_isGrading n hidx_mono hidx_zero hidx_last hval_mono
  have hknots : ∀ k : Fin (K + 1),
      piecewiseLinearChainGF (n := n) idx val ⟨idx k, idx_lt_succ hidx_mono hidx_last k⟩ = val k :=
    piecewiseLinearChainGF_at_knot hidx_mono hidx_zero hidx_last val
  rw [chainGeneralEntropy_split_blocks hidx_mono hidx_zero hidx_last]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine (block_entropy_eq_iff hidx_mono hidx_last hval_mono hgf hknots k).mpr fun r ↦ ?_
  have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
  refine piecewiseLinearChainGF_step_eq hidx_mono hidx_zero hidx_last val _ k ?_ ?_ <;>
    dsimp only <;> omega

/-- **Proposition 2.1.1 (uniqueness)**: equality in the General Entropy bound
holds if and only if `F = piecewiseLinearChainGF idx val`. -/
theorem prop_2_1_1_unique_maximizer {K n : ℕ}
    {idx : Fin (K + 1) → ℕ} (hidx_mono : StrictMono idx)
    (hidx_zero : idx 0 = 0) (hidx_last : idx (Fin.last K) = n)
    {val : Fin (K + 1) → ℝ} (hval_mono : StrictMono val)
    {F : Fin (n + 1) → ℝ} (hF_gf : IsGradingFunction F)
    (hF_knots : ∀ k : Fin (K + 1), F ⟨idx k, idx_lt_succ hidx_mono hidx_last k⟩ = val k) :
    (chainGeneralEntropy F (RelEmbedding.refl (· ≤ ·)) =
      ∑ k : Fin K,
        (blockStepM val k * Real.log (blockStepN idx k : ℝ) -
          blockStepM val k * Real.log (blockStepM val k))) ↔
      F = piecewiseLinearChainGF idx val := by
  constructor
  · intro heq
    rw [chainGeneralEntropy_split_blocks hidx_mono hidx_zero hidx_last F] at heq
    have hblocks : ∀ k ∈ (Finset.univ : Finset (Fin K)),
        (- ∑ r : Fin (blockStepN idx k),
          let i : Fin n := ⟨idx k.castSucc + (r : ℕ), by
            have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
            have hle : idx k.succ ≤ n := hidx_last ▸ hidx_mono.monotone (Fin.le_last k.succ)
            omega⟩
          chainIncrement F (RelEmbedding.refl (· ≤ ·)) i *
            Real.log (chainIncrement F (RelEmbedding.refl (· ≤ ·)) i)) =
          blockStepM val k * Real.log (blockStepN idx k : ℝ) -
            blockStepM val k * Real.log (blockStepM val k) :=
      (Finset.sum_eq_sum_iff_of_le fun k _ ↦
        block_entropy_le hidx_mono hidx_last hval_mono hF_gf hF_knots k).mp heq
    have hsteps : ∀ i : Fin n,
        F i.succ - F i.castSucc =
          piecewiseLinearChainGF idx val i.succ - piecewiseLinearChainGF idx val i.castSucc := by
      intro i
      obtain ⟨⟨k, r⟩, hkr⟩ := (blockStepEquiv hidx_mono hidx_zero hidx_last).surjective i
      have hF_inc :=
        (block_entropy_eq_iff hidx_mono hidx_last hval_mono hF_gf hF_knots k).mp
          (hblocks k (Finset.mem_univ k)) r
      change chainIncrement F (RelEmbedding.refl (· ≤ ·))
        ((blockStepEquiv hidx_mono hidx_zero hidx_last) ⟨k, r⟩) =
        blockStepM val k / ↑(blockStepN idx k) at hF_inc
      rw [hkr] at hF_inc
      have hr : (r : ℕ) < idx k.succ - idx k.castSucc := r.isLt
      have hval : (i : ℕ) = idx k.castSucc + (r : ℕ) := congrArg Fin.val hkr.symm
      have hP_inc :=
        piecewiseLinearChainGF_step_eq hidx_mono hidx_zero hidx_last val i k
          (by omega) (by omega)
      rw [chainIncrement_apply, RelEmbedding.refl_apply, RelEmbedding.refl_apply] at hF_inc hP_inc
      linarith
    have h0_eq : F 0 = piecewiseLinearChainGF (n := n) idx val 0 := by
      have hknot0 : (⟨idx 0, idx_lt_succ hidx_mono hidx_last 0⟩ : Fin (n + 1)) = 0 := by
        ext
        exact hidx_zero
      have hF0 := hF_knots 0
      rw [hknot0] at hF0
      rw [hF0, piecewiseLinearChainGF_zero]
    ext ⟨m, hm⟩
    induction m with
    | zero => exact h0_eq
    | succ m ih =>
        have hm_lt : m < n := Nat.succ_lt_succ_iff.mp hm
        have hstep := hsteps ⟨m, hm_lt⟩
        have ih' := ih (Nat.lt_succ_of_lt hm_lt)
        change F ⟨m + 1, hm⟩ - F ⟨m, Nat.lt_succ_of_lt hm_lt⟩ =
          piecewiseLinearChainGF idx val ⟨m + 1, hm⟩ -
            piecewiseLinearChainGF idx val ⟨m, Nat.lt_succ_of_lt hm_lt⟩ at hstep
        linarith
  · rintro rfl
    exact prop_2_1_1_attained n hidx_mono hidx_zero hidx_last hval_mono

/-! ### Section 2.2: Conditional probability formula via MRDP -/

/-- Null grading function `![0, p₁, p₂]` on the three-element event chain
$\{\emptyset, A \cap B, A\}$, encoding $p_1 = P(A \cap B)$ and $p_2 = P(A)$. -/
@[expose] def condProbNullGF (p₁ p₂ : ℝ) : Fin 3 → ℝ :=
  ![0, p₁, p₂]

theorem condProbNullGF_def (p₁ p₂ : ℝ) :
    condProbNullGF p₁ p₂ = ![0, p₁, p₂] :=
  rfl

@[simp]
theorem condProbNullGF_zero (p₁ p₂ : ℝ) : condProbNullGF p₁ p₂ 0 = 0 :=
  rfl

@[simp]
theorem condProbNullGF_one (p₁ p₂ : ℝ) : condProbNullGF p₁ p₂ 1 = p₁ :=
  rfl

@[simp]
theorem condProbNullGF_two (p₁ p₂ : ℝ) : condProbNullGF p₁ p₂ 2 = p₂ :=
  rfl

/-- Trial grading function `![0, x, 1]` on the three-element event chain,
parameterized by the candidate conditional probability $x = P(B \mid A) \in (0, 1)$. -/
@[expose] def condProbTrialGF (x : ℝ) : Fin 3 → ℝ :=
  ![0, x, 1]

theorem condProbTrialGF_def (x : ℝ) :
    condProbTrialGF x = ![0, x, 1] :=
  rfl

@[simp]
theorem condProbTrialGF_zero (x : ℝ) : condProbTrialGF x 0 = 0 :=
  rfl

@[simp]
theorem condProbTrialGF_one (x : ℝ) : condProbTrialGF x 1 = x :=
  rfl

@[simp]
theorem condProbTrialGF_two (x : ℝ) : condProbTrialGF x 2 = 1 :=
  rfl

/-- `condProbNullGF p₁ p₂` is a grading function whenever `0 < p₁ < p₂`. -/
theorem isGradingFunction_condProbNullGF {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) :
    IsGradingFunction (condProbNullGF p₁ p₂) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- `condProbTrialGF x` is a grading function for every `x ∈ (0, 1)`. -/
theorem isGradingFunction_condProbTrialGF {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    IsGradingFunction (condProbTrialGF x) := by
  rcases hx with ⟨hx0, hx1⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- Relative Divergence objective $q(x) = \mathcal{D}(F_x \Vert G)\vert_W$
for the conditional probability MRDP problem. -/
@[expose] noncomputable def condProbObj (p₁ p₂ x : ℝ) : ℝ :=
  chainRelDiv (condProbTrialGF x) (condProbNullGF p₁ p₂) (RelEmbedding.refl (· ≤ ·))

theorem condProbObj_def (p₁ p₂ x : ℝ) :
    condProbObj p₁ p₂ x =
      chainRelDiv (condProbTrialGF x) (condProbNullGF p₁ p₂) (RelEmbedding.refl (· ≤ ·)) :=
  rfl

/-- Explicit formula
$q(x) = -x \ln(x / p_1) - (1 - x) \ln((1 - x)/(p_2 - p_1))$. -/
theorem condProbObj_eq (p₁ p₂ x : ℝ) :
    condProbObj p₁ p₂ x =
      - (x * Real.log (x / p₁)) - ((1 - x) * Real.log ((1 - x) / (p₂ - p₁))) := by
  have hs0 : ((0 : Fin 2).succ : Fin 3) = 1 := rfl
  have hs1 : ((1 : Fin 2).succ : Fin 3) = 2 := rfl
  have hc0 : ((0 : Fin 2).castSucc : Fin 3) = 0 := rfl
  have hc1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
  simp only [condProbObj_def, chainRelDiv_def, Fin.sum_univ_two, chainIncrement_apply,
    RelEmbedding.refl_apply, hc0, hs0, hc1, hs1,
    condProbTrialGF_zero, condProbTrialGF_one, condProbTrialGF_two,
    condProbNullGF_zero, condProbNullGF_one, condProbNullGF_two,
    sub_zero, div_eq_mul_inv]
  ring

/-- First derivative $q'(x) = \ln(1 - x) - \ln x + \ln p_1 - \ln(p_2 - p_1)$
on $(0, 1)$. -/
theorem hasDerivAt_condProbObj {p₁ p₂ x : ℝ}
    (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt (condProbObj p₁ p₂)
      (Real.log (1 - x) - Real.log x + Real.log p₁ - Real.log (p₂ - p₁)) x := by
  rcases hx with ⟨hx0, hx1⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hp21 : 0 < p₂ - p₁ := sub_pos.mpr hp₁₂
  have hfun : condProbObj p₁ p₂ = fun t ↦
      - (t * Real.log (t / p₁)) - ((1 - t) * Real.log ((1 - t) / (p₂ - p₁))) :=
    funext (condProbObj_eq p₁ p₂)
  rw [hfun]
  have hd_div1 : HasDerivAt (fun t ↦ t / p₁) (1 / p₁) x :=
    (hasDerivAt_id x).div_const p₁
  have hd_log1 : HasDerivAt (fun t ↦ Real.log (t / p₁)) ((1 / p₁) / (x / p₁)) x :=
    hd_div1.log (div_ne_zero hx0.ne' hp₁.ne')
  have hd_term1 : HasDerivAt (fun t ↦ t * Real.log (t / p₁))
      (1 * Real.log (x / p₁) + x * ((1 / p₁) / (x / p₁))) x :=
    (hasDerivAt_id x).mul hd_log1
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    have hsub_fn : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun t : ℝ ↦ 1 - t := by
      ext t
      rfl
    have hsub_val : (0 : ℝ) - 1 = -1 := by ring
    rw [← hsub_fn, ← hsub_val]
    exact (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hd_div2 : HasDerivAt (fun t ↦ (1 - t) / (p₂ - p₁)) ((-1) / (p₂ - p₁)) x :=
    hd_sub.div_const (p₂ - p₁)
  have hd_log2 : HasDerivAt (fun t ↦ Real.log ((1 - t) / (p₂ - p₁)))
      (((-1) / (p₂ - p₁)) / ((1 - x) / (p₂ - p₁))) x :=
    hd_div2.log (div_ne_zero h1x.ne' hp21.ne')
  have hd_term2 : HasDerivAt (fun t ↦ (1 - t) * Real.log ((1 - t) / (p₂ - p₁)))
      ((-1) * Real.log ((1 - x) / (p₂ - p₁)) +
        (1 - x) * (((-1) / (p₂ - p₁)) / ((1 - x) / (p₂ - p₁)))) x :=
    hd_sub.mul hd_log2
  convert hd_term1.neg.sub hd_term2 using 1
  rw [Real.log_div hx0.ne' hp₁.ne', Real.log_div h1x.ne' hp21.ne']
  have h1 : x * ((1 / p₁) / (x / p₁)) = 1 := by
    field_simp [hx0.ne', hp₁.ne']
  have h2 : (1 - x) * (((-1) / (p₂ - p₁)) / ((1 - x) / (p₂ - p₁))) = -1 := by
    field_simp [h1x.ne', hp21.ne']
  rw [h1, h2]
  ring

/-- Second derivative $q''(x) = -[(1 - x)x]^{-1}$ on $(0, 1)$. -/
theorem hasDerivAt_condProbObj_deriv (p₁ p₂ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    HasDerivAt
      (fun t ↦ Real.log (1 - t) - Real.log t + Real.log p₁ - Real.log (p₂ - p₁))
      (- (((1 - x) * x)⁻¹)) x := by
  rcases hx with ⟨hx0, hx1⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hd_sub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    have hsub_fn : ((fun _ : ℝ ↦ (1 : ℝ)) - id) = fun t : ℝ ↦ 1 - t := by
      ext t
      rfl
    have hsub_val : (0 : ℝ) - 1 = -1 := by ring
    rw [← hsub_fn, ← hsub_val]
    exact (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
  have hd1 : HasDerivAt (fun t ↦ Real.log (1 - t)) ((-1) / (1 - x)) x :=
    hd_sub.log h1x.ne'
  have hd2 : HasDerivAt Real.log x⁻¹ x :=
    Real.hasDerivAt_log hx0.ne'
  have hd3 := (hd1.sub hd2).add (hasDerivAt_const x (Real.log p₁))
  convert hd3.sub (hasDerivAt_const x (Real.log (p₂ - p₁))) using 1
  field_simp [h1x.ne', hx0.ne']
  ring

/-- The second derivative $q''(x) = -[(1 - x)x]^{-1}$ is strictly negative on $(0, 1)$. -/
theorem condProbObj_second_deriv_neg {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    - (((1 - x) * x)⁻¹) < 0 := by
  rcases hx with ⟨hx0, hx1⟩
  have hpos : 0 < (1 - x) * x := mul_pos (sub_pos.mpr hx1) hx0
  exact neg_lt_zero.mpr (inv_pos.mpr hpos)

private lemma condProbObj_deriv_strictAntiOn (p₁ p₂ : ℝ) :
    StrictAntiOn
      (fun t ↦ Real.log (1 - t) - Real.log t + Real.log p₁ - Real.log (p₂ - p₁))
      (Set.Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_condProbObj_deriv p₁ p₂ hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    rw [(hasDerivAt_condProbObj_deriv p₁ p₂ hx).deriv]
    exact condProbObj_second_deriv_neg hx

/-- `condProbObj p₁ p₂` is strictly concave on `(0, 1)`. -/
theorem strictConcaveOn_condProbObj {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) :
    StrictConcaveOn ℝ (Set.Ioo 0 1) (condProbObj p₁ p₂) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) - Real.log t + Real.log p₁ - Real.log (p₂ - p₁)
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioo 0 1) ?_ ?_
  · intro x hx
    exact (hasDerivAt_condProbObj hp₁ hp₁₂ hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioo.interior_eq]
    have heq : Set.EqOn (deriv (condProbObj p₁ p₂)) g (Set.Ioo 0 1) := fun x hx ↦
      (hasDerivAt_condProbObj hp₁ hp₁₂ hx).deriv
    exact (condProbObj_deriv_strictAntiOn p₁ p₂).congr heq.symm

/-- **Section 2.2 (Conditional Probability via MRDP)**: for `0 < p₁ < p₂`,
`p₁ / p₂ ∈ (0, 1)` is the unique maximizer of `condProbObj p₁ p₂` on `(0, 1)`,
recovering $P(B \mid A) = P(A \cap B) / P(A)$. -/
theorem condProb_mrdp_unique_max {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₁₂ : p₁ < p₂) :
    p₁ / p₂ ∈ Set.Ioo 0 1 ∧
      ∀ x ∈ Set.Ioo 0 1,
        condProbObj p₁ p₂ x ≤ condProbObj p₁ p₂ (p₁ / p₂) ∧
          (condProbObj p₁ p₂ x = condProbObj p₁ p₂ (p₁ / p₂) ↔ x = p₁ / p₂) := by
  have hp₂ : 0 < p₂ := lt_trans hp₁ hp₁₂
  have hp21 : 0 < p₂ - p₁ := sub_pos.mpr hp₁₂
  have hx0_mem : p₁ / p₂ ∈ Set.Ioo 0 1 := ⟨div_pos hp₁ hp₂, (div_lt_one hp₂).mpr hp₁₂⟩
  let g : ℝ → ℝ := fun t ↦ Real.log (1 - t) - Real.log t + Real.log p₁ - Real.log (p₂ - p₁)
  have hg_zero : g (p₁ / p₂) = 0 := by
    have hsub : 1 - p₁ / p₂ = (p₂ - p₁) / p₂ := by
      field_simp [hp₂.ne']
    simp only [g, hsub]
    rw [Real.log_div hp21.ne' hp₂.ne', Real.log_div hp₁.ne' hp₂.ne']
    ring
  have hg_anti : StrictAntiOn g (Set.Ioo 0 1) := condProbObj_deriv_strictAntiOn p₁ p₂
  have hlt_max : ∀ x ∈ Set.Ioo 0 1, x ≠ p₁ / p₂ →
      condProbObj p₁ p₂ x < condProbObj p₁ p₂ (p₁ / p₂) := by
    intro x hx hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub_Icc : Set.Icc x (p₁ / p₂) ⊆ Set.Ioo 0 1 :=
        (convex_Ioo 0 1).ordConnected.out hx hx0_mem
      have hmono : StrictMonoOn (condProbObj p₁ p₂) (Set.Icc x (p₁ / p₂)) := by
        refine strictMonoOn_of_deriv_pos (convex_Icc x (p₁ / p₂)) ?_ ?_
        · intro z hz
          exact (hasDerivAt_condProbObj hp₁ hp₁₂ (hsub_Icc hz)).continuousAt.continuousWithinAt
        · intro z hz
          have hz_mem : z ∈ Set.Ioo 0 1 := hsub_Icc (interior_subset hz)
          have hz_lt : z < p₁ / p₂ := (interior_Icc (a := x) (b := p₁ / p₂) ▸ hz).2
          rw [(hasDerivAt_condProbObj hp₁ hp₁₂ hz_mem).deriv]
          have hgz := hg_anti hz_mem hx0_mem hz_lt
          linarith
      exact hmono (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le) hlt
    · have hsub_Icc : Set.Icc (p₁ / p₂) x ⊆ Set.Ioo 0 1 :=
        (convex_Ioo 0 1).ordConnected.out hx0_mem hx
      have hanti : StrictAntiOn (condProbObj p₁ p₂) (Set.Icc (p₁ / p₂) x) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc (p₁ / p₂) x) ?_ ?_
        · intro z hz
          exact (hasDerivAt_condProbObj hp₁ hp₁₂ (hsub_Icc hz)).continuousAt.continuousWithinAt
        · intro z hz
          have hz_mem : z ∈ Set.Ioo 0 1 := hsub_Icc (interior_subset hz)
          have hz_gt : p₁ / p₂ < z := (interior_Icc (a := p₁ / p₂) (b := x) ▸ hz).1
          rw [(hasDerivAt_condProbObj hp₁ hp₁₂ hz_mem).deriv]
          have hgz := hg_anti hx0_mem hz_mem hz_gt
          linarith
      exact hanti (Set.left_mem_Icc.mpr hgt.le) (Set.right_mem_Icc.mpr hgt.le) hgt
  refine ⟨hx0_mem, fun x hx ↦ ?_⟩
  by_cases hxeq : x = p₁ / p₂
  · subst hxeq
    exact ⟨le_rfl, ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  · have hlt := hlt_max x hx hxeq
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h ↦ absurd h hxeq⟩⟩

end

end Papers.arxiv_2510_04314
