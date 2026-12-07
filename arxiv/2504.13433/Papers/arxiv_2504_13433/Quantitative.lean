module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Cook, "A Recursive Block Pillar
   Structure in the Kolakoski Sequence K(1,3)", arXiv:2504.13433 (v2),
   https://arxiv.org/abs/2504.13433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_13433.MainTheorem
public import TauCeti.NumberTheory.Pisot.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Quantitative Analysis of Block–Pillar Recurrences, Density, and Pisot Growth Rate

This module formalizes Section 5 of `arXiv:2504.13433v2`:
- exact recurrences for block/pillar lengths `(L_n, m_n)` and symbol counts `(c_n, o_n)`;
- the fundamental identity `m_n = L_n - 2 c_n = N_3(B_n) - N_1(B_n)`;
- exponential growth of `L_n` and `m_n`;
- the symbol density recurrence and equality of limiting block and pillar densities `δ = d`;
- the Pisot root `α` of `x^3 - 2x^2 - 1 = 0`, the linear transition system `X_{n+1} = M_n X_n`,
  and the asymptotic block-length growth rate `lim_{n → ∞} L_{n+1} / L_n = α`.

## Main declarations

- `Papers.arxiv_2504_13433.blockLen_succ`, `Papers.arxiv_2504_13433.pillarLen_succ_nat`,
  `Papers.arxiv_2504_13433.blockOneCount_succ`, `Papers.arxiv_2504_13433.pillarOneCount_succ`:
  length and symbol-count recurrences (Section 5.1).
- `Papers.arxiv_2504_13433.fundamental_identity_int` and
  `Papers.arxiv_2504_13433.fundamental_identity_counts_int`: Proposition 5.1 (`prop:identity`).
- `Papers.arxiv_2504_13433.blockLen_ge_eleven_mul_two_pow` and
  `Papers.arxiv_2504_13433.pillarLen_exponential_growth`: Proposition 5.2 (`prop:growth`).
- `Papers.arxiv_2504_13433.blockDensity_succ`, `Papers.arxiv_2504_13433.blockDensity_succ_sub`,
  and `Papers.arxiv_2504_13433.tendsto_pillarDensity_of_tendsto_blockDensity`: Section 5.3–5.4
  and Theorem 5.3 (`thm:density_limit`).
- `Papers.arxiv_2504_13433.pisotAlpha`, `Papers.arxiv_2504_13433.isPisot_pisotAlpha`,
  `Papers.arxiv_2504_13433.stepMatrix_mulVec_stateVec`,
  `Papers.arxiv_2504_13433.limitMatrix_charpoly`, and
  `Papers.arxiv_2504_13433.tendsto_blockLen_ratio_of_tendsto_blockDensity`: Section 5.5
  (`sec:growth_rate`).

## Source correspondence

- `blockLen_succ`, `pillarLen_succ_nat`, `blockOneCount_succ`, `pillarOneCount_succ`: Section 5.1
  (`sec:recurrences`, `main.tex:229-245`).
- `fundamental_identity_nat`, `fundamental_identity_int`, `fundamental_identity_counts_int`:
  Proposition 5.1 (`prop:identity`, `main.tex:261-263`).
- `blockLen_ge_eleven_mul_two_pow`, `pillarLen_exponential_growth`: Proposition 5.2
  (`prop:growth`, `main.tex:270-272`).
- `blockDensity_succ`, `blockDensity_succ_sub`, `tendsto_pillarDensity_of_tendsto_blockDensity`:
  Sections 5.3–5.4 and Theorem 5.3 (`thm:density_limit`, `main.tex:286-334`).
- `pisotAlpha`, `isPisot_pisotAlpha`, `stepMatrix_mulVec_stateVec`, `limitMatrix_charpoly`,
  `tendsto_blockLen_ratio_of_tendsto_blockDensity`: Section 5.5 (`sec:growth_rate`,
  `main.tex:338-383`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_13433

/-! ### Length and Symbol-Count Recurrences (Section 5.1) -/

/-- Initial length and symbol-count values at `n = 1`:
`L_1 = 11`, `c_1 = 5`, `m_1 = 1`, `o_1 = 0`. -/
theorem initial_counts_one :
    blockLen 1 = 11 ∧ blockOneCount 1 = 5 ∧ pillarLen 1 = 1 ∧ pillarOneCount 1 = 0 := by
  decide

/-- Block length recurrence `L_{n+1} = 2 L_n + m_n` for all `n ≥ 1`. -/
theorem blockLen_succ {n : ℕ} (hn : 1 ≤ n) :
    blockLen (n + 1) = 2 * blockLen n + pillarLen n := by
  rw [blockLen_def, block_succ_of_one_le hn, List.length_append, List.length_append,
    blockLen_def, pillarLen_def]
  omega

/-- Pillar length recurrence `m_{n+1} + 2 o_n = 3 m_n` in `ℕ` for all `n ≥ 1`. -/
theorem pillarLen_succ_nat {n : ℕ} (hn : 1 ≤ n) :
    pillarLen (n + 1) + 2 * pillarOneCount n = 3 * pillarLen n := by
  have hsum := sum_pillar_eq n
  have hpart := pillarOneCount_add_pillarThreeCount n
  rw [pillarLen_def, pillar_succ_of_one_le hn, genOp_length]
  omega

/-- Pillar length recurrence `m_{n+1} = 3 m_n - 2 o_n` in `ℤ` for all `n ≥ 1`. -/
theorem pillarLen_succ_int {n : ℕ} (hn : 1 ≤ n) :
    (pillarLen (n + 1) : ℤ) = 3 * (pillarLen n : ℤ) - 2 * (pillarOneCount n : ℤ) := by
  have h := pillarLen_succ_nat hn
  omega

/-- Block `1`-count recurrence `c_{n+1} = 2 c_n + o_n` for all `n ≥ 1`. -/
theorem blockOneCount_succ {n : ℕ} (hn : 1 ≤ n) :
    blockOneCount (n + 1) = 2 * blockOneCount n + pillarOneCount n := by
  rw [blockOneCount_def, block_succ_of_one_le hn, List.count_append, List.count_append,
    blockOneCount_def, pillarOneCount_def]
  omega

/-- Pillar `1`-count recurrence `o_{n+1} = ∑_{i odd} (P_n)_i` (zero-based odd indices correspond
to one-based even indices) for all `n ≥ 1`. -/
theorem pillarOneCount_succ {n : ℕ} (hn : 1 ≤ n) :
    pillarOneCount (n + 1) = ∑ t : Fin (pillarLen n) with Odd t.1, (pillar n)[t.1] := by
  rw [pillarOneCount_def, pillar_succ_of_one_le hn]
  exact count_genOp_three_one (pillar n)

private def altOddSum : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | _ :: b :: t => b + altOddSum t

private theorem count_genOp_three_one_eq_altOddSum (R : List ℕ) :
    (genOp R 3).count 1 = altOddSum R := by
  induction R using List.twoStepInduction with
  | nil => rfl
  | singleton a => simp [genOp_cons, genOp_nil, altOddSum, List.count_replicate]
  | cons_cons a b t ih _ =>
    simp [genOp_cons, altOddSum, List.count_append, List.count_replicate, ih]

/-- Numerical values of `(L_n, c_n, m_n, o_n)` for `n = 1, 2, 3, 4, 5, 6` (Section 5.4). -/
theorem numerical_counts_one_to_six :
    (blockLen 1, blockOneCount 1, pillarLen 1, pillarOneCount 1) = (11, 5, 1, 0) ∧
    (blockLen 2, blockOneCount 2, pillarLen 2, pillarOneCount 2) = (23, 10, 3, 0) ∧
    (blockLen 3, blockOneCount 3, pillarLen 3, pillarOneCount 3) = (49, 20, 9, 3) ∧
    (blockLen 4, blockOneCount 4, pillarLen 4, pillarOneCount 4) = (107, 43, 21, 8) ∧
    (blockLen 5, blockOneCount 5, pillarLen 5, pillarOneCount 5) = (235, 94, 47, 18) ∧
    (blockLen 6, blockOneCount 6, pillarLen 6, pillarOneCount 6) = (517, 206, 105, 41) := by
  have h14 :
      (blockLen 1, blockOneCount 1, pillarLen 1, pillarOneCount 1) = (11, 5, 1, 0) ∧
      (blockLen 2, blockOneCount 2, pillarLen 2, pillarOneCount 2) = (23, 10, 3, 0) ∧
      (blockLen 3, blockOneCount 3, pillarLen 3, pillarOneCount 3) = (49, 20, 9, 3) ∧
      (blockLen 4, blockOneCount 4, pillarLen 4, pillarOneCount 4) = (107, 43, 21, 8) := by
    decide
  have hp5_1 : (pillar 5).take 6 = [3, 3, 3, 1, 1, 1] := by decide
  have hp5_2 : ((pillar 5).drop 6).take 6 = [3, 3, 3, 1, 3, 1] := by decide
  have hp5_3 : ((pillar 5).drop 12).take 6 = [3, 3, 3, 1, 1, 1] := by decide
  have hp5_4 : ((pillar 5).drop 18).take 6 = [3, 3, 3, 1, 3, 3] := by decide
  have hp5_5 : ((pillar 5).drop 24).take 6 = [3, 1, 3, 3, 3, 1] := by decide
  have hp5_6 : ((pillar 5).drop 30).take 6 = [1, 1, 3, 3, 3, 1] := by decide
  have hp5_7 : ((pillar 5).drop 36).take 6 = [3, 1, 3, 3, 3, 1] := by decide
  have hp5_8 : (pillar 5).drop 42 = [1, 1, 3, 3, 3] := by decide
  have hp5 : pillar 5 = (pillar 5).take 6 ++ (((pillar 5).drop 6).take 6 ++
      (((pillar 5).drop 12).take 6 ++ (((pillar 5).drop 18).take 6 ++
      (((pillar 5).drop 24).take 6 ++ (((pillar 5).drop 30).take 6 ++
      (((pillar 5).drop 36).take 6 ++ (pillar 5).drop 42)))))) := by
    have hd1 : (pillar 5).drop 12 = ((pillar 5).drop 6).drop 6 := by simp
    have hd2 : (pillar 5).drop 18 = ((pillar 5).drop 12).drop 6 := by simp
    have hd3 : (pillar 5).drop 24 = ((pillar 5).drop 18).drop 6 := by simp
    have hd4 : (pillar 5).drop 30 = ((pillar 5).drop 24).drop 6 := by simp
    have hd5 : (pillar 5).drop 36 = ((pillar 5).drop 30).drop 6 := by simp
    have hd6 : (pillar 5).drop 42 = ((pillar 5).drop 36).drop 6 := by simp
    rw [hd6, List.take_append_drop, hd5, List.take_append_drop, hd4, List.take_append_drop,
      hd3, List.take_append_drop, hd2, List.take_append_drop, hd1, List.take_append_drop,
      List.take_append_drop]
  have ho5 : pillarOneCount 5 = 18 := by
    rw [pillarOneCount_def, hp5]
    simp only [List.count_append, hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8]
    decide
  have ho6 : pillarOneCount 6 = 41 := by
    rw [pillarOneCount_def, pillar_succ_of_one_le (by omega : 1 ≤ 5),
      count_genOp_three_one_eq_altOddSum, hp5]
    simp only [hp5_1, hp5_2, hp5_3, hp5_4, hp5_5, hp5_6, hp5_7, hp5_8, List.cons_append,
      List.nil_append, altOddSum]
  rcases h14 with ⟨h1, h2, h3, h4⟩
  have hL4 : blockLen 4 = 107 := by decide
  have hc4 : blockOneCount 4 = 43 := by decide
  have hm4 : pillarLen 4 = 21 := by decide
  have ho4 : pillarOneCount 4 = 8 := by decide
  have hL5 : blockLen 5 = 235 := by
    have h := blockLen_succ (by omega : 1 ≤ 4)
    change blockLen 5 = 2 * blockLen 4 + pillarLen 4 at h
    omega
  have hc5 : blockOneCount 5 = 94 := by
    have h := blockOneCount_succ (by omega : 1 ≤ 4)
    change blockOneCount 5 = 2 * blockOneCount 4 + pillarOneCount 4 at h
    omega
  have hm5 : pillarLen 5 = 47 := by
    have h := pillarLen_succ_nat (by omega : 1 ≤ 4)
    change pillarLen 5 + 2 * pillarOneCount 4 = 3 * pillarLen 4 at h
    omega
  have hL6 : blockLen 6 = 517 := by
    have h := blockLen_succ (by omega : 1 ≤ 5)
    change blockLen 6 = 2 * blockLen 5 + pillarLen 5 at h
    omega
  have hc6 : blockOneCount 6 = 206 := by
    have h := blockOneCount_succ (by omega : 1 ≤ 5)
    change blockOneCount 6 = 2 * blockOneCount 5 + pillarOneCount 5 at h
    omega
  have hm6 : pillarLen 6 = 105 := by
    have h := pillarLen_succ_nat (by omega : 1 ≤ 5)
    change pillarLen 6 + 2 * pillarOneCount 5 = 3 * pillarLen 5 at h
    omega
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · simp [hL5, hc5, hm5, ho5]
  · simp [hL6, hc6, hm6, ho6]

/-! ### Fundamental Identity (Proposition 5.1) -/

/-- Alternative expression `L_{n+1} + 2 c_n = 3 L_n` derived from `B_{n+1} = 𝒢(R(B_n), 1)`. -/
theorem blockLen_succ_add_two_blockOneCount {n : ℕ} (hn : 1 ≤ n) :
    blockLen (n + 1) + 2 * blockOneCount n = 3 * blockLen n := by
  have hsum := sum_block_eq n
  have hpart := blockOneCount_add_blockThreeCount n
  rw [blockLen_def, block_succ_eq_genOp hn, genOp_length]
  omega

/-- **Proposition 5.1 (Fundamental Identity, natural form)**: For all `n ≥ 1`,
`2 c_n + m_n = L_n`. -/
theorem fundamental_identity_nat {n : ℕ} (hn : 1 ≤ n) :
    2 * blockOneCount n + pillarLen n = blockLen n := by
  have h1 := blockLen_succ hn
  have h2 := blockLen_succ_add_two_blockOneCount hn
  omega

/-- **Proposition 5.1 (Fundamental Identity, integer form)**: For all `n ≥ 1`,
`m_n = L_n - 2 c_n`. -/
theorem fundamental_identity_int {n : ℕ} (hn : 1 ≤ n) :
    (pillarLen n : ℤ) = (blockLen n : ℤ) - 2 * (blockOneCount n : ℤ) := by
  have h := fundamental_identity_nat hn
  omega

/-- **Proposition 5.1 (Fundamental Identity in symbol counts, natural form)**: For all `n ≥ 1`,
`N_1(B_n) + m_n = N_3(B_n)`. -/
theorem fundamental_identity_counts_nat {n : ℕ} (hn : 1 ≤ n) :
    blockOneCount n + pillarLen n = blockThreeCount n := by
  have h1 := fundamental_identity_nat hn
  have h2 := blockOneCount_add_blockThreeCount n
  omega

/-- **Proposition 5.1 (Fundamental Identity in symbol counts, integer form)**: For all `n ≥ 1`,
`m_n = N_3(B_n) - N_1(B_n)`. -/
theorem fundamental_identity_counts_int {n : ℕ} (hn : 1 ≤ n) :
    (pillarLen n : ℤ) = (blockThreeCount n : ℤ) - (blockOneCount n : ℤ) := by
  have h := fundamental_identity_counts_nat hn
  omega

/-! ### Symbol Densities and Convergence Theorem (Sections 5.3–5.4, Theorem 5.3) -/

/-- Density `d_n = c_n / L_n` of symbol `1` in block `B_n`. -/
@[expose] noncomputable def blockDensity (n : ℕ) : ℝ :=
  (blockOneCount n : ℝ) / (blockLen n : ℝ)

/-- Density `δ_n = o_n / m_n` of symbol `1` in pillar `P_n`. -/
@[expose] noncomputable def pillarDensity (n : ℕ) : ℝ :=
  (pillarOneCount n : ℝ) / (pillarLen n : ℝ)

/-- Ratio `λ_n = m_n / L_n` of pillar length to block length. -/
@[expose] noncomputable def pillarBlockRatio (n : ℕ) : ℝ :=
  (pillarLen n : ℝ) / (blockLen n : ℝ)

/-- Definitional unfolding of `blockDensity`. -/
theorem blockDensity_def (n : ℕ) :
    blockDensity n = (blockOneCount n : ℝ) / (blockLen n : ℝ) := rfl

/-- Definitional unfolding of `pillarDensity`. -/
theorem pillarDensity_def (n : ℕ) :
    pillarDensity n = (pillarOneCount n : ℝ) / (pillarLen n : ℝ) := rfl

/-- Definitional unfolding of `pillarBlockRatio`. -/
theorem pillarBlockRatio_def (n : ℕ) :
    pillarBlockRatio n = (pillarLen n : ℝ) / (blockLen n : ℝ) := rfl

/-- For every `n ≥ 1`, `0 < (blockLen n : ℝ)`. -/
theorem blockLen_pos_real {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (blockLen n : ℝ) := by
  have h : 11 ≤ blockLen n := eleven_le_blockLen hn
  exact_mod_cast (by omega : 0 < blockLen n)

/-- For every `n ≥ 1`, `0 < (pillarLen n : ℝ)`. -/
theorem pillarLen_pos_real {n : ℕ} (hn : 1 ≤ n) : (0 : ℝ) < (pillarLen n : ℝ) := by
  have h : 1 ≤ pillarLen n := one_le_pillarLen hn
  exact_mod_cast (by omega : 0 < pillarLen n)

/-- Bounds `0 ≤ d_n` and `d_n < 1 / 2` for all `n ≥ 1`. -/
theorem blockDensity_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ blockDensity n ∧ blockDensity n < 1 / 2 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt (blockLen_pos_real hn)), ?_⟩
  rw [blockDensity_def, div_lt_div_iff₀ (blockLen_pos_real hn) (by norm_num : (0 : ℝ) < 2)]
  have hid := fundamental_identity_nat hn
  have hm := one_le_pillarLen hn
  exact_mod_cast (by omega : blockOneCount n * 2 < 1 * blockLen n)

/-- Bounds `0 ≤ δ_n` and `δ_n ≤ 1` for all `n ≥ 1`. -/
theorem pillarDensity_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ pillarDensity n ∧ pillarDensity n ≤ 1 := by
  refine ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt (pillarLen_pos_real hn)), ?_⟩
  rw [pillarDensity_def, div_le_one (pillarLen_pos_real hn)]
  have hpart := pillarOneCount_add_pillarThreeCount n
  exact_mod_cast (by omega : pillarOneCount n ≤ pillarLen n)

/-- Ratio identity `λ_n = m_n / L_n = 1 - 2 d_n` for all `n ≥ 1`. -/
theorem pillarBlockRatio_eq {n : ℕ} (hn : 1 ≤ n) :
    pillarBlockRatio n = 1 - 2 * blockDensity n := by
  have hL : (blockLen n : ℝ) ≠ 0 := ne_of_gt (blockLen_pos_real hn)
  have hm : (pillarLen n : ℝ) = (blockLen n : ℝ) - 2 * (blockOneCount n : ℝ) := by
    exact_mod_cast fundamental_identity_int hn
  rw [pillarBlockRatio_def, blockDensity_def, hm]
  field_simp

/-- **Symbol Density Recurrence (Section 5.3, Eq. (1))**: For all `n ≥ 1`,
`d_{n+1} = (2 d_n + δ_n (1 - 2 d_n)) / (3 - 2 d_n)`. -/
theorem blockDensity_succ {n : ℕ} (hn : 1 ≤ n) :
    blockDensity (n + 1) =
      (2 * blockDensity n + pillarDensity n * (1 - 2 * blockDensity n)) /
        (3 - 2 * blockDensity n) := by
  have hLn : (blockLen n : ℝ) ≠ 0 := ne_of_gt (blockLen_pos_real hn)
  have hmn : (pillarLen n : ℝ) ≠ 0 := ne_of_gt (pillarLen_pos_real hn)
  have hLsucc : (blockLen (n + 1) : ℝ) = 2 * (blockLen n : ℝ) + (pillarLen n : ℝ) := by
    exact_mod_cast blockLen_succ hn
  have hcsucc : (blockOneCount (n + 1) : ℝ) =
      2 * (blockOneCount n : ℝ) + (pillarOneCount n : ℝ) := by
    exact_mod_cast blockOneCount_succ hn
  have hmid : (pillarLen n : ℝ) = (blockLen n : ℝ) - 2 * (blockOneCount n : ℝ) := by
    exact_mod_cast fundamental_identity_int hn
  have hmne : (blockLen n : ℝ) - 2 * (blockOneCount n : ℝ) ≠ 0 := by
    rw [← hmid]
    exact hmn
  have hbnd := blockDensity_bounds hn
  have hden1 : (3 - 2 * blockDensity n) ≠ 0 := by linarith
  have hden2 : 2 * (blockLen n : ℝ) + (pillarLen n : ℝ) ≠ 0 := by
    linarith [blockLen_pos_real hn, pillarLen_pos_real hn]
  simp only [blockDensity_def, pillarDensity_def] at hden1 ⊢
  rw [hLsucc, hcsucc, div_eq_div_iff hden2 hden1, hmid]
  field_simp
  ring

/-- **Density Difference Identity (Section 5.4, Eq. (*))**: For all `n ≥ 1`,
`d_{n+1} - d_n = (δ_n - d_n)(1 - 2 d_n) / (3 - 2 d_n)`. -/
theorem blockDensity_succ_sub {n : ℕ} (hn : 1 ≤ n) :
    blockDensity (n + 1) - blockDensity n =
      (pillarDensity n - blockDensity n) * (1 - 2 * blockDensity n) /
        (3 - 2 * blockDensity n) := by
  have hbnd := blockDensity_bounds hn
  have hden : 3 - 2 * blockDensity n ≠ 0 := by linarith
  rw [blockDensity_succ hn]
  field_simp
  ring

/-- **Theorem 5.3 (`thm:density_limit`)**: If the block `1`-density `d_n = c_n / L_n` converges to
`d` and `d ≠ 1 / 2`, then the pillar `1`-density `δ_n = o_n / m_n` also converges to `d`. -/
theorem tendsto_pillarDensity_of_tendsto_blockDensity {d : ℝ}
    (hd : Filter.Tendsto blockDensity Filter.atTop (nhds d)) (hd_ne : d ≠ 1 / 2) :
    Filter.Tendsto pillarDensity Filter.atTop (nhds d) := by
  have h1 : 1 - 2 * d ≠ 0 := by
    intro h
    apply hd_ne
    linarith
  have hshift : Filter.Tendsto (fun n ↦ blockDensity (n + 1)) Filter.atTop (nhds d) :=
    hd.comp (Filter.tendsto_add_atTop_nat 1)
  have hdiff : Filter.Tendsto (fun n ↦ blockDensity (n + 1) - blockDensity n)
      Filter.atTop (nhds 0) := by
    simpa using hshift.sub hd
  have hnum : Filter.Tendsto
      (fun n ↦ (blockDensity (n + 1) - blockDensity n) * (3 - 2 * blockDensity n))
      Filter.atTop (nhds 0) := by
    simpa using hdiff.mul (tendsto_const_nhds.sub (tendsto_const_nhds.mul hd))
  have hden : Filter.Tendsto (fun n ↦ 1 - 2 * blockDensity n)
      Filter.atTop (nhds (1 - 2 * d)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hd)
  have hquot : Filter.Tendsto
      (fun n ↦ (blockDensity (n + 1) - blockDensity n) * (3 - 2 * blockDensity n) /
        (1 - 2 * blockDensity n))
      Filter.atTop (nhds 0) := by
    rw [← zero_div (1 - 2 * d)]
    exact hnum.div hden h1
  have hev : ∀ᶠ n in Filter.atTop,
      pillarDensity n - blockDensity n =
        (blockDensity (n + 1) - blockDensity n) * (3 - 2 * blockDensity n) /
          (1 - 2 * blockDensity n) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hbnd := blockDensity_bounds hn
    have h3n : 3 - 2 * blockDensity n ≠ 0 := by linarith
    have h1n : 1 - 2 * blockDensity n ≠ 0 := by linarith
    rw [blockDensity_succ_sub hn, div_mul_cancel₀ _ h3n, mul_div_cancel_right₀ _ h1n]
  have hsub : Filter.Tendsto (fun n ↦ pillarDensity n - blockDensity n)
      Filter.atTop (nhds 0) :=
    hquot.congr' (hev.mono fun _ h ↦ h.symm)
  simpa using hd.add hsub

/-! ### Exponential Growth (Proposition 5.2) -/

/-- **Proposition 5.2 (Part 1)**: For every `n ≥ 1`, `L_n ≥ 11 · 2^{n - 1}`. -/
theorem blockLen_ge_eleven_mul_two_pow {n : ℕ} (hn : 1 ≤ n) :
    11 * 2 ^ (n - 1) ≤ blockLen n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' := ih (by omega)
    have hL := blockLen_succ (by omega : 1 ≤ k + 1)
    have hm := one_le_pillarLen (by omega : 1 ≤ k + 1)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    simp only [Nat.add_sub_cancel] at ih' ⊢
    omega

/-- **Proposition 5.2 (Part 2)**: If the pillar `1`-density `δ_n` converges to `d < 1 / 2`, then
there exist `c > 2` and `N ≥ 1` such that `m_{n+1} > c m_n` and `m_n ≥ m_N c^{n - N}` for all
`n ≥ N`. -/
theorem pillarLen_exponential_growth {d : ℝ}
    (hδ : Filter.Tendsto pillarDensity Filter.atTop (nhds d)) (hd : d < 1 / 2) :
    ∃ c > 2, ∃ N ≥ 1, ∀ n ≥ N,
      c * (pillarLen n : ℝ) < (pillarLen (n + 1) : ℝ) ∧
        (pillarLen N : ℝ) * c ^ (n - N) ≤ (pillarLen n : ℝ) := by
  set d' : ℝ := (d + 1 / 2) / 2
  have hd_lt_d' : d < d' := by dsimp [d']; linarith
  have hd'_lt_half : d' < 1 / 2 := by dsimp [d']; linarith
  set c : ℝ := 3 - 2 * d'
  have hc_gt_two : 2 < c := by dsimp [c]; linarith
  have hc_nonneg : 0 ≤ c := by linarith
  have hev : ∀ᶠ n in Filter.atTop, pillarDensity n < d' :=
    hδ.eventually (gt_mem_nhds hd_lt_d')
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨c, hc_gt_two, max N₀ 1, le_max_right N₀ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hδn : pillarDensity n < d' := hN₀ n (le_trans (le_max_left N₀ 1) hn)
  have hm_pos : (0 : ℝ) < (pillarLen n : ℝ) := pillarLen_pos_real hn1
  have hm_succ : (pillarLen (n + 1) : ℝ) =
      3 * (pillarLen n : ℝ) - 2 * (pillarOneCount n : ℝ) := by
    exact_mod_cast pillarLen_succ_int hn1
  have ho_eq : (pillarOneCount n : ℝ) = pillarDensity n * (pillarLen n : ℝ) := by
    rw [pillarDensity_def, div_mul_cancel₀ _ (ne_of_gt hm_pos)]
  have hstep : c * (pillarLen n : ℝ) < (pillarLen (n + 1) : ℝ) := by
    rw [hm_succ, ho_eq]
    dsimp [c]
    nlinarith
  refine ⟨hstep, ?_⟩
  set N := max N₀ 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  clear hn hstep hm_pos hm_succ ho_eq hδn hn1
  induction k with
  | zero => simp
  | succ k ih =>
    have hnk1 : 1 ≤ N + k := by omega
    have hnk_δ : pillarDensity (N + k) < d' := hN₀ (N + k) (by omega)
    have hnk_pos : (0 : ℝ) < (pillarLen (N + k) : ℝ) := pillarLen_pos_real hnk1
    have hnk_succ : (pillarLen (N + k + 1) : ℝ) =
        3 * (pillarLen (N + k) : ℝ) - 2 * (pillarOneCount (N + k) : ℝ) := by
      exact_mod_cast pillarLen_succ_int hnk1
    have hnk_o : (pillarOneCount (N + k) : ℝ) =
        pillarDensity (N + k) * (pillarLen (N + k) : ℝ) := by
      rw [pillarDensity_def, div_mul_cancel₀ _ (ne_of_gt hnk_pos)]
    have hstep_k : c * (pillarLen (N + k) : ℝ) ≤ (pillarLen (N + k + 1) : ℝ) := by
      rw [hnk_succ, hnk_o]
      dsimp [c]
      nlinarith
    have hsub : N + (k + 1) - N = (N + k - N) + 1 := by omega
    rw [hsub, pow_succ, ← mul_assoc]
    have hmul : (pillarLen N : ℝ) * c ^ (N + k - N) * c ≤ c * (pillarLen (N + k) : ℝ) := by
      rw [mul_comm c]
      exact mul_le_mul_of_nonneg_right ih hc_nonneg
    exact le_trans hmul hstep_k

/-- Exponential growth of `m_n` deduced directly from convergence of block `1`-density `d_n → d`
with `d < 1 / 2` via Theorem 5.3. -/
theorem pillarLen_exponential_growth_of_tendsto_blockDensity {d : ℝ}
    (hd_lim : Filter.Tendsto blockDensity Filter.atTop (nhds d)) (hd : d < 1 / 2) :
    ∃ c > 2, ∃ N ≥ 1, ∀ n ≥ N,
      c * (pillarLen n : ℝ) < (pillarLen (n + 1) : ℝ) ∧
        (pillarLen N : ℝ) * c ^ (n - N) ≤ (pillarLen n : ℝ) :=
  pillarLen_exponential_growth
    (tendsto_pillarDensity_of_tendsto_blockDensity hd_lim (ne_of_lt hd)) hd

/-! ### Pisot Root, Transition System, and Asymptotic Growth Rate (Section 5.5) -/

private noncomputable def pisotAlphaAux : {α : ℝ // 2 < α ∧ α < 3 ∧ α ^ 3 - 2 * α ^ 2 - 1 = 0} := by
  have hcont : ContinuousOn (fun x : ℝ ↦ x ^ 3 - 2 * x ^ 2 - 1) (Set.Icc 2 3) := by
    fun_prop
  have h2 : ((2 : ℝ) ^ 3 - 2 * (2 : ℝ) ^ 2 - 1) ≤ 0 := by norm_num
  have h3 : (0 : ℝ) ≤ ((3 : ℝ) ^ 3 - 2 * (3 : ℝ) ^ 2 - 1) := by norm_num
  have hivt := intermediate_value_Icc (by norm_num : (2 : ℝ) ≤ 3) hcont ⟨h2, h3⟩
  let α : ℝ := Classical.choose hivt
  have hα := Classical.choose_spec hivt
  have hα2 : α ≠ 2 := by
    intro h
    have : α ^ 3 - 2 * α ^ 2 - 1 = -1 := by rw [h]; norm_num
    linarith [hα.2]
  have hα3 : α ≠ 3 := by
    intro h
    have : α ^ 3 - 2 * α ^ 2 - 1 = 8 := by rw [h]; norm_num
    linarith [hα.2]
  exact ⟨α, lt_of_le_of_ne hα.1.1 hα2.symm, lt_of_le_of_ne hα.1.2 hα3, hα.2⟩

/-- The Pisot root `α ≈ 2.20557` of `x^3 - 2 x^2 - 1 = 0`. -/
noncomputable def pisotAlpha : ℝ := pisotAlphaAux.1

/-- `2 < pisotAlpha`. -/
theorem two_lt_pisotAlpha : 2 < pisotAlpha := pisotAlphaAux.2.1

/-- `pisotAlpha < 3`. -/
theorem pisotAlpha_lt_three : pisotAlpha < 3 := pisotAlphaAux.2.2.1

/-- `pisotAlpha` satisfies `α^3 - 2 α^2 - 1 = 0`. -/
theorem pisotAlpha_cube : pisotAlpha ^ 3 - 2 * pisotAlpha ^ 2 - 1 = 0 := pisotAlphaAux.2.2.2

/-- Uniqueness of `pisotAlpha` among all real roots of `x^3 - 2 x^2 - 1 = 0`. -/
theorem pisotAlpha_eq_of_cube {x : ℝ} (hx : x ^ 3 - 2 * x ^ 2 - 1 = 0) : x = pisotAlpha := by
  by_cases hx2 : x ≤ 2
  · exfalso
    have hneg : x ^ 3 - 2 * x ^ 2 - 1 < 0 := by
      have : x ^ 2 * (x - 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith)
      linarith
    linarith
  · push Not at hx2
    have hdiff : x ^ 3 - 2 * x ^ 2 - 1 - (pisotAlpha ^ 3 - 2 * pisotAlpha ^ 2 - 1) =
        (x - pisotAlpha) * (x ^ 2 + x * pisotAlpha + pisotAlpha ^ 2 - 2 * x - 2 * pisotAlpha) := by
      ring
    rw [hx, pisotAlpha_cube, sub_self] at hdiff
    have hpos : 0 < x ^ 2 + x * pisotAlpha + pisotAlpha ^ 2 - 2 * x - 2 * pisotAlpha := by
      have hα := two_lt_pisotAlpha
      nlinarith
    rcases mul_eq_zero.mp hdiff.symm with h0 | h0
    · linarith
    · linarith

/-- `pisotAlpha` is a Pisot number (`TauCeti.IsPisot pisotAlpha`). -/
theorem isPisot_pisotAlpha : TauCeti.IsPisot pisotAlpha := by
  open Polynomial in
  refine TauCeti.IsPisot.of_monic (P := X ^ 3 - 2 * X ^ 2 - 1) ?_ ?_
    (by linarith [two_lt_pisotAlpha]) ?_
  · monicity!
  · simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X]
    exact pisotAlpha_cube
  · intro z hz hzne
    rw [mem_aroots] at hz
    rcases hz with ⟨_, hroot⟩
    simp only [map_sub, map_mul, map_pow, map_ofNat, map_one, aeval_X] at hroot
    set a : ℂ := (pisotAlpha : ℂ)
    have hacube : a ^ 3 - 2 * a ^ 2 - 1 = 0 := by
      calc
        a ^ 3 - 2 * a ^ 2 - 1 = ((pisotAlpha ^ 3 - 2 * pisotAlpha ^ 2 - 1 : ℝ) : ℂ) := by
          push_cast; rfl
        _ = 0 := by rw [pisotAlpha_cube, Complex.ofReal_zero]
    have hfac : z ^ 3 - 2 * z ^ 2 - 1 - (a ^ 3 - 2 * a ^ 2 - 1) =
        (z - a) * (z ^ 2 + (a - 2) * z + a * (a - 2)) := by
      ring
    rw [hroot, hacube, sub_self] at hfac
    have hquad : z ^ 2 + (a - 2) * z + a * (a - 2) = 0 :=
      (mul_eq_zero.mp hfac.symm).resolve_left (sub_ne_zero.mpr hzne)
    have hre_eq0 : z.re ^ 2 - z.im ^ 2 + (pisotAlpha - 2) * z.re +
        pisotAlpha * (pisotAlpha - 2) = 0 := by
      have hre := congrArg Complex.re hquad
      simp only [a, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.zero_re, sub_zero, sq] at hre
      linarith
    have him_eq0 : 2 * z.re * z.im + (pisotAlpha - 2) * z.im = 0 := by
      have him := congrArg Complex.im hquad
      simp only [a, Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.zero_im, sub_zero, sq] at him
      linarith
    have him_ne : z.im ≠ 0 := by
      intro him0
      have hquad_re : z.re ^ 2 + (pisotAlpha - 2) * z.re + pisotAlpha * (pisotAlpha - 2) = 0 := by
        rw [him0] at hre_eq0
        linarith
      have hreal : z.re ^ 3 - 2 * z.re ^ 2 - 1 = 0 := by
        have h2 : (z.re - pisotAlpha) *
            (z.re ^ 2 + (pisotAlpha - 2) * z.re + pisotAlpha * (pisotAlpha - 2)) =
            z.re ^ 3 - 2 * z.re ^ 2 - 1 - (pisotAlpha ^ 3 - 2 * pisotAlpha ^ 2 - 1) := by ring
        rw [hquad_re, mul_zero, pisotAlpha_cube, sub_zero] at h2
        linarith
      apply hzne
      apply Complex.ext
      · simp [a, pisotAlpha_eq_of_cube hreal]
      · simp [a, him0]
    have hre_eq : z.re = -(pisotAlpha - 2) / 2 := by
      have : (2 * z.re + (pisotAlpha - 2)) * z.im = 0 := by linarith
      have h2re := (mul_eq_zero.mp this).resolve_right him_ne
      linarith
    have hnorm_sq : Complex.normSq z = pisotAlpha * (pisotAlpha - 2) := by
      rw [Complex.normSq_apply]
      nlinarith [sq_nonneg (z.re + (pisotAlpha - 2) / 2)]
    have hprod_lt_one : pisotAlpha * (pisotAlpha - 2) < 1 := by
      have hcube := pisotAlpha_cube
      have hα := two_lt_pisotAlpha
      nlinarith
    rw [← sq_lt_one_iff₀ (norm_nonneg z), ← Complex.normSq_eq_norm_sq, hnorm_sq]
    exact hprod_lt_one

/-- Limiting density `d = (3 - α) / 2 ≈ 0.397215` of symbol `1` in `K(1,3)`. -/
@[expose] noncomputable def limitOneDensity : ℝ := (3 - pisotAlpha) / 2

/-- `0 < limitOneDensity`. -/
theorem zero_lt_limitOneDensity : 0 < limitOneDensity := by
  dsimp [limitOneDensity]
  linarith [pisotAlpha_lt_three]

/-- `limitOneDensity < 1 / 2`. -/
theorem limitOneDensity_lt_half : limitOneDensity < 1 / 2 := by
  dsimp [limitOneDensity]
  linarith [two_lt_pisotAlpha]

/-- `limitOneDensity ≠ 1 / 2`. -/
theorem limitOneDensity_ne_half : limitOneDensity ≠ 1 / 2 :=
  ne_of_lt limitOneDensity_lt_half

/-- State vector `X_n = (L_n, c_n)^T` in `ℝ^2` (Section 5.5). -/
@[expose] def stateVec (n : ℕ) : Fin 2 → ℝ :=
  ![(blockLen n : ℝ), (blockOneCount n : ℝ)]

/-- Definitional unfolding of `stateVec`. -/
theorem stateVec_def (n : ℕ) : stateVec n = ![(blockLen n : ℝ), (blockOneCount n : ℝ)] := rfl

/-- Time-varying transition matrix `M_n = [[3, -2], [δ_n, 2 - 2 δ_n]]` (Section 5.5). -/
@[expose] noncomputable def stepMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3
    | 0, 1 => -2
    | 1, 0 => pillarDensity n
    | 1, 1 => 2 - 2 * pillarDensity n

/-- Definitional unfolding of `stepMatrix`. -/
theorem stepMatrix_def (n : ℕ) :
    stepMatrix n = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 3
      | 0, 1 => -2
      | 1, 0 => pillarDensity n
      | 1, 1 => 2 - 2 * pillarDensity n := rfl

/-- Constant limit transition matrix `M = [[3, -2], [d, 2 - 2 d]]` with `d = (3 - α) / 2`. -/
@[expose] noncomputable def limitMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 3
    | 0, 1 => -2
    | 1, 0 => limitOneDensity
    | 1, 1 => 2 - 2 * limitOneDensity

/-- Definitional unfolding of `limitMatrix`. -/
theorem limitMatrix_def :
    limitMatrix = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 3
      | 0, 1 => -2
      | 1, 0 => limitOneDensity
      | 1, 1 => 2 - 2 * limitOneDensity := rfl

/-- **Linear System Evolution (Section 5.5)**: For every `n ≥ 1`, `M_n X_n = X_{n+1}`. -/
theorem stepMatrix_mulVec_stateVec {n : ℕ} (hn : 1 ≤ n) :
    Matrix.mulVec (stepMatrix n) (stateVec n) = stateVec (n + 1) := by
  ext i
  fin_cases i
  · change Matrix.mulVec (stepMatrix n) (stateVec n) 0 = stateVec (n + 1) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stepMatrix, stateVec, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hL : (blockLen (n + 1) : ℝ) = 2 * (blockLen n : ℝ) + (pillarLen n : ℝ) := by
      exact_mod_cast blockLen_succ hn
    have hm : (pillarLen n : ℝ) = (blockLen n : ℝ) - 2 * (blockOneCount n : ℝ) := by
      exact_mod_cast fundamental_identity_int hn
    linarith
  · change Matrix.mulVec (stepMatrix n) (stateVec n) 1 = stateVec (n + 1) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, stepMatrix, stateVec, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc : (blockOneCount (n + 1) : ℝ) =
        2 * (blockOneCount n : ℝ) + (pillarOneCount n : ℝ) := by
      exact_mod_cast blockOneCount_succ hn
    have hm : (pillarLen n : ℝ) = (blockLen n : ℝ) - 2 * (blockOneCount n : ℝ) := by
      exact_mod_cast fundamental_identity_int hn
    have ho : (pillarOneCount n : ℝ) = pillarDensity n * (pillarLen n : ℝ) := by
      rw [pillarDensity_def, div_mul_cancel₀ _ (ne_of_gt (pillarLen_pos_real hn))]
    rw [hc, ho, hm]
    ring

/-- Entrywise convergence `M_n → M` as `δ_n → d`. -/
theorem tendsto_stepMatrix
    (hδ : Filter.Tendsto pillarDensity Filter.atTop (nhds limitOneDensity)) (i j : Fin 2) :
    Filter.Tendsto (fun n ↦ stepMatrix n i j) Filter.atTop (nhds (limitMatrix i j)) := by
  fin_cases i <;> fin_cases j
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact hδ
  · exact tendsto_const_nhds.sub (tendsto_const_nhds.mul hδ)

/-- **Characteristic Polynomial of the Limit Matrix (Section 5.5)**:
`det(λ I - M) = (λ - α)(λ - 2)`. -/
theorem limitMatrix_charpoly (lam : ℝ) :
    Matrix.det (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - limitMatrix) =
      (lam - pisotAlpha) * (lam - 2) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, limitMatrix,
    Matrix.of_apply, ↓reduceIte, mul_one, zero_ne_one, mul_zero, one_ne_zero]
  dsimp [limitOneDensity]
  ring

/-- The two eigenvalues `α` and `2` of `M` have strictly distinct moduli `‖2‖ < ‖α‖`. -/
theorem limitMatrix_eigenvalue_moduli : ‖(2 : ℂ)‖ < ‖(pisotAlpha : ℂ)‖ := by
  rw [Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (by linarith [two_lt_pisotAlpha])]
  exact two_lt_pisotAlpha

/-- **Asymptotic Growth Rate (Section 5.5)**: Assuming `d_n = c_n / L_n → (3 - α) / 2`, the
block-length ratio converges to the Pisot number `α`: `lim_{n → ∞} L_{n+1} / L_n = α`. -/
theorem tendsto_blockLen_ratio_of_tendsto_blockDensity
    (hd : Filter.Tendsto blockDensity Filter.atTop (nhds limitOneDensity)) :
    Filter.Tendsto (fun n ↦ (blockLen (n + 1) : ℝ) / (blockLen n : ℝ))
      Filter.atTop (nhds pisotAlpha) := by
  have hev : ∀ᶠ n in Filter.atTop,
      (blockLen (n + 1) : ℝ) / (blockLen n : ℝ) = 3 - 2 * blockDensity n := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hL : (blockLen (n + 1) : ℝ) = 2 * (blockLen n : ℝ) + (pillarLen n : ℝ) := by
      exact_mod_cast blockLen_succ hn
    have hm : (pillarLen n : ℝ) = (blockLen n : ℝ) - 2 * (blockOneCount n : ℝ) := by
      exact_mod_cast fundamental_identity_int hn
    have hLpos : (blockLen n : ℝ) ≠ 0 := ne_of_gt (blockLen_pos_real hn)
    rw [blockDensity_def, hL, hm]
    field_simp
    ring
  have hlim : Filter.Tendsto (fun n ↦ 3 - 2 * blockDensity n)
      Filter.atTop (nhds (3 - 2 * limitOneDensity)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hd)
  have hval : 3 - 2 * limitOneDensity = pisotAlpha := by
    dsimp [limitOneDensity]
    ring
  rw [hval] at hlim
  exact hlim.congr' (hev.mono fun _ h ↦ h.symm)

end Papers.arxiv_2504_13433
