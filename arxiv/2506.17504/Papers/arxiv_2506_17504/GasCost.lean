module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hinata Nishino, Kazumasa Omote, Keita
   Emura, "A Smart Contract-based Non-Transferable Signature Verification System using
   Nominative Signatures", arXiv:2506.17504, https://arxiv.org/abs/2506.17504. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Pairing Operation Count and EVM Gas Cost Evaluation

Formalization of the pairing-count invariance (`main.tex:175, 444, 553`), expected elliptic-curve
addition count (`main.tex:358`), and EVM precompiled-contract gas cost analysis
(Section 6, Table 1, `main.tex:528-560`) of Nishino, Omote, and Emura (`arXiv:2506.17504`).

## Main definitions

* `Papers.arxiv_2506_17504.pairingGasCost`, `ecAddGasCost`, `ecRecoverGasCost`: EVM bn128
  precompile gas cost constants from Table 1 (`main.tex:541-556`).
* `Papers.arxiv_2506_17504.symTkVerifyPairingCount`, `asymTkVerifyPairingCount`: pairing
  evaluation counts in the original symmetric and modified asymmetric `TkVerify` equations
  (`main.tex:406-409, 493-496`).
* `Papers.arxiv_2506_17504.watersHashAddCount` and `expectedWatersHashAddCount`: exact
  Hamming-weight elliptic-curve addition count for Waters hash evaluation (`main.tex:358`).
* `Papers.arxiv_2506_17504.tkVerifyEstimatedGas`: estimated gas cost for running `TkVerify`
  on-chain (`main.tex:555`).

## Main results

* `Papers.arxiv_2506_17504.tkVerify_pairing_count_unchanged`: the asymmetric transformation
  preserves the pairing count (`8 = 8`, `main.tex:175, 444, 553`).
* `Papers.arxiv_2506_17504.two_mul_sum_watersHashAddCount` and
  `expectedWatersHashAddCount_eq`: the expected number of elliptic-curve additions for a
  uniformly random `ℓ`-bit input to `F_S` or `F_N` is `ℓ / 2` (`128` each and `256` combined
  for `ℓ = 256`, `main.tex:358`).
* `Papers.arxiv_2506_17504.tkVerify_estimated_gas_eq` and
  `Papers.arxiv_2506_17504.tkVerify_gas_ratio_bounds`: `317,000 + 150 * 256 = 355,400` gas
  units, strictly between `118` and `119` times the `3,000`-unit `ecRecover` cost
  (`main.tex:555-559`).
-/

public section

namespace Papers.arxiv_2506_17504

/-! ### EVM Precompiled Contract Gas Model (Table 1, `main.tex:541-556`) -/

/-- Gas cost for `n` bn128 pairing evaluations in the EVM Shanghai precompiled contract
(Table 1, `main.tex:547`): `45,000 + 34,000 * n`. -/
@[expose] def pairingGasCost (n : ℕ) : ℕ :=
  45000 + 34000 * n

/-- Gas cost per elliptic-curve point addition on bn128 (Table 1, `main.tex:548`). -/
@[expose] def ecAddGasCost : ℕ :=
  150

/-- Gas cost of the `ecRecover` precompiled contract in Ethereum (`main.tex:556`). -/
@[expose] def ecRecoverGasCost : ℕ :=
  3000

/-! ### Pairing Operation Count in `TkVerify` (`main.tex:406-409, 493-496, 553`) -/

/-- Number of pairing evaluations in the original symmetric Hanaoka–Schuldt `TkVerify`
(`main.tex:406-409`): 2 in `e(σ₁, g) = e(tk₁, x₁)`, 2 in `e(σ₂, g) = e(tk₂, x₂)`, and 4 in
`e(g, σ₃) = e(g_S, h_S) · e(g_N, h_N) · e(tk₁ tk₂, F_S(M_S) F_N(M_N))`. -/
@[expose] def symTkVerifyPairingCount : ℕ :=
  2 + 2 + 4

/-- Number of pairing evaluations in the modified asymmetric Hanaoka–Schuldt `TkVerify`
(`main.tex:493-496`): 2 in `e(σ₁, g₂) = e(tk₁, x₁)`, 2 in `e(σ₂, g₂) = e(tk₂, x₂)`, and 4 in
`e(g₁, σ₃) = e(g_S, h_S) · e(g_N, h_N) · e(tk₁ tk₂, F_S(M_S) F_N(M_N))`. -/
@[expose] def asymTkVerifyPairingCount : ℕ :=
  2 + 2 + 4

/-- The modified asymmetric scheme does not increase the number of pairing evaluations in
`TkVerify` (`main.tex:175, 444, 553`): both require exactly 8 pairings. -/
theorem tkVerify_pairing_count_unchanged :
    asymTkVerifyPairingCount = symTkVerifyPairingCount ∧ asymTkVerifyPairingCount = 8 := by
  exact ⟨rfl, rfl⟩

/-! ### Expected Elliptic-Curve Additions for Waters Hash (`main.tex:358`) -/

/-- Number of elliptic-curve additions (Hamming weight of `m`) used to accumulate
`u₀ + ∑_{i : m_i = 1} u_i` for an `ℓ`-bit message `m : Fin ℓ → Bool` (`main.tex:358`). -/
@[expose] def watersHashAddCount {ℓ : ℕ} (m : Fin ℓ → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin ℓ => m i = true).card

/-- Exact sum of Hamming weights over all `2^ℓ` bitstrings of length `ℓ`:
`2 * ∑ m, watersHashAddCount m = ℓ * 2^ℓ`. -/
theorem two_mul_sum_watersHashAddCount (ℓ : ℕ) :
    2 * ∑ m : Fin ℓ → Bool, watersHashAddCount m = ℓ * 2 ^ ℓ := by
  have hcard : ∀ i : Fin ℓ,
      2 * (Finset.univ.filter fun m : Fin ℓ → Bool => m i = true).card = 2 ^ ℓ := by
    intro i
    let flip : (Fin ℓ → Bool) → (Fin ℓ → Bool) := fun m => Function.update m i (!m i)
    have hbij : (Finset.univ.filter fun m : Fin ℓ → Bool => m i = true).card =
        (Finset.univ.filter fun m : Fin ℓ → Bool => m i = false).card := by
      refine Finset.card_bij (fun m _ => flip m) ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        simp [flip, hm]
      · intro m₁ _ m₂ _ hEq
        funext j
        by_cases hj : j = i
        · subst hj
          have h1 : flip m₁ j = flip m₂ j := congrFun hEq j
          simp only [flip, Function.update_self] at h1
          exact Bool.not_inj h1
        · have h1 : flip m₁ j = flip m₂ j := congrFun hEq j
          simpa [flip, Function.update_of_ne hj] using h1
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        refine ⟨flip m, ?_, ?_⟩
        · simp [flip, hm]
        · funext j
          by_cases hj : j = i
          · subst hj; simp [flip]
          · simp [flip, Function.update_of_ne hj]
    have hpart :
        (Finset.univ.filter fun m : Fin ℓ → Bool => m i = true).card +
        (Finset.univ.filter fun m : Fin ℓ → Bool => m i = false).card =
        Fintype.card (Fin ℓ → Bool) := by
      have hdisj : Disjoint
          (Finset.univ.filter fun m : Fin ℓ → Bool => m i = true)
          (Finset.univ.filter fun m : Fin ℓ → Bool => m i = false) := by
        rw [Finset.disjoint_filter]
        intro m _ ht hf
        rw [ht] at hf
        cases hf
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          (Finset.univ.filter fun m : Fin ℓ → Bool => m i = true) ∪
          (Finset.univ.filter fun m : Fin ℓ → Bool => m i = false) = Finset.univ := by
        ext m
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases m i <;> simp
      rw [hunion, Finset.card_univ]
    have hpow : Fintype.card (Fin ℓ → Bool) = 2 ^ ℓ := by
      simp [Fintype.card_pi, Fintype.card_bool]
    omega
  have hswap : ∑ m : Fin ℓ → Bool, watersHashAddCount m =
      ∑ i : Fin ℓ, (Finset.univ.filter fun m : Fin ℓ → Bool => m i = true).card := by
    simp only [watersHashAddCount, Finset.card_eq_sum_ones]
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hswap, Finset.mul_sum]
  simp_rw [hcard]
  simp

/-- Expected number of elliptic-curve additions for a uniformly random `ℓ`-bit input to `F_S`
or `F_N` (`main.tex:358`). -/
@[expose] def expectedWatersHashAddCount (ℓ : ℕ) : ℚ :=
  (∑ m : Fin ℓ → Bool, (watersHashAddCount m : ℚ)) / (2 ^ ℓ : ℚ)

/-- The exact expected elliptic-curve addition count over uniform `ℓ`-bit strings is `ℓ / 2`
(`main.tex:358`). -/
theorem expectedWatersHashAddCount_eq (ℓ : ℕ) :
    expectedWatersHashAddCount ℓ = (ℓ : ℚ) / 2 := by
  unfold expectedWatersHashAddCount
  have hsum : (2 : ℚ) * ∑ m : Fin ℓ → Bool, (watersHashAddCount m : ℚ) = (ℓ : ℚ) * (2 ^ ℓ : ℚ) := by
    have hnat := two_mul_sum_watersHashAddCount ℓ
    exact_mod_cast hnat
  have hne : (2 ^ ℓ : ℚ) ≠ 0 := by positivity
  rw [div_eq_iff hne]
  linarith

/-- For `ℓ = 256` (`main.tex:358`), `F_S(M_S)` and `F_N(M_N)` each take 128 elliptic-curve
additions on average, for a combined expected total of 256 additions. -/
theorem expectedWatersHashAddCount_256 :
    expectedWatersHashAddCount 256 = 128 ∧
    expectedWatersHashAddCount 256 + expectedWatersHashAddCount 256 = 256 := by
  rw [expectedWatersHashAddCount_eq]
  norm_num

/-! ### Total Gas Cost Estimation (`main.tex:553-559`) -/

/-- Estimated on-chain gas cost for executing `TkVerify` (`main.tex:555`): 8 pairing operations
plus 256 average elliptic-curve additions for `F_S(M_S)` and `F_N(M_N)`. -/
@[expose] def tkVerifyEstimatedGas : ℕ :=
  pairingGasCost asymTkVerifyPairingCount + ecAddGasCost * 256

/-- Gas cost of the 8 pairing evaluations in `TkVerify` is `317,000` units (`main.tex:555`). -/
theorem tkVerify_pairing_gas_eq :
    pairingGasCost asymTkVerifyPairingCount = 317000 := by
  rfl

/-- Total estimated gas cost for `TkVerify` is `355,400` units (`main.tex:555`). -/
theorem tkVerify_estimated_gas_eq :
    tkVerifyEstimatedGas = 355400 := by
  rfl

/-- Comparison against `ecRecover` (`3,000` units, `main.tex:556-559`): `tkVerifyEstimatedGas`
lies strictly between `118` and `119` times `ecRecoverGasCost` (specifically `355400 / 3000 =
1777 / 15 ≈ 118.47`, matching the paper's "about 120 times higher" summary). -/
theorem tkVerify_gas_ratio_bounds :
    118 * ecRecoverGasCost < tkVerifyEstimatedGas ∧
    tkVerifyEstimatedGas < 119 * ecRecoverGasCost := by
  dsimp only [tkVerifyEstimatedGas, pairingGasCost, asymTkVerifyPairingCount, ecAddGasCost,
    ecRecoverGasCost]
  omega

end Papers.arxiv_2506_17504
