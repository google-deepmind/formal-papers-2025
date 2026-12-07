module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Bergsträßer, Ryan Cotterell, Anthony
   W. Lin, "Transformers are Inherently Succinct", arXiv:2510.19315 (v3),
   https://arxiv.org/abs/2510.19315. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19315.Defs
import Papers.arxiv_2510_19315.BinaryCounterTiling
import Papers.arxiv_2510_19315.BRASPHardness
import Papers.arxiv_2510_19315.BRASPReduction
import Papers.arxiv_2510_19315.LTLSmallModel
import Papers.arxiv_2510_19315.RNNAndEquality
import Papers.arxiv_2510_19315.UHATHardness
import Papers.arxiv_2510_19315.UHATReduction
import Papers.arxiv_2510_19315.UHATReversal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Succinctness Separations and Non-Vacuity Witnesses (Section 5)

This module proves the three succinctness separations from Section 5 of `arXiv:2510.19315v3`,
together with unconditional non-degenerate joint-hypothesis witnesses for the paper's core
carriers and decision problems:

## Main definitions

* `SizedNFA`, `SizedDFA`, `SizedFixedPrecisionRNN`: finite-state `NFA`/`DFA` and fixed-precision
  `RealRNN` recognizer carriers bundled with their alphabet size and size parameters.

## Main results

* `uhat_expMoreSuccinct_ltl`: **Theorem 14 (`thm:ltl-succinct`)** — UHATs can be exponentially
  more succinct than LTL.
* `uhat_doubleExpMoreSuccinct_nfa`, `uhat_doubleExpMoreSuccinct_dfa`:
  **Theorem 16 (`thm:automata-succinct`)** — UHATs can be doubly exponentially more succinct than
  finite automata (both NFAs and DFAs).
* `uhat_expMoreSuccinct_rnn`: **Corollary 17** — UHATs can be exponentially more succinct than
  fixed-precision RNNs (with precision included in unary in the size measure).
* Unconditional non-degenerate witnesses (`witness_uhatNonEmpty`, `witness_braspNonEmpty`,
  `witness_expTilingProblem`, `witness_ltlFragments`, `witness_fixedPrecisionRNN`,
  `witness_uhatEquiv_nontrivial`).
-/

public section

namespace Papers.arxiv_2510_19315

/-! ### Finite Automaton and Fixed-Precision RNN Carriers -/

/-- A finite-state `NFA` over `Fin alphSize` with state space `Fin numStates`, measured by its
number of states `numStates`. -/
structure SizedNFA where
  /-- Alphabet size `|Σ|`. -/
  alphSize : ℕ
  /-- Number of states `|Q|`. -/
  numStates : ℕ
  /-- Underlying Mathlib `NFA` over `Fin alphSize` and `Fin numStates`. -/
  nfa : NFA (Fin alphSize) (Fin numStates)

/-- A finite-state `DFA` over `Fin alphSize` with state space `Fin numStates`, measured by its
number of states `numStates`. -/
structure SizedDFA where
  /-- Alphabet size `|Σ|`. -/
  alphSize : ℕ
  /-- Number of states `|Q|`. -/
  numStates : ℕ
  /-- Underlying Mathlib `DFA` over `Fin alphSize` and `Fin numStates`. -/
  dfa : DFA (Fin alphSize) (Fin numStates)

/-- A fixed-precision `RealRNN` over `Fin alphSize` with hidden state dimension `dim` and fixed
precision `prec` bits (Section 2.4–2.5 of `arXiv:2510.19315v3`). -/
structure SizedFixedPrecisionRNN where
  /-- Alphabet size `|Σ|`. -/
  alphSize : ℕ
  /-- Hidden state dimension `d`. -/
  dim : ℕ
  /-- Fixed bit precision `k` (included in unary in the RNN size measure per Section 2.5). -/
  prec : ℕ
  /-- Underlying `RealRNN` language acceptor over `ℝ^dim`. -/
  rnn : RealRNN (Fin alphSize) dim
  /-- Fixed-precision constraint: all reachable state coordinates are `prec`-bit representable. -/
  hasFixedPrecision : rnn.HasFixedPrecision prec

/-! ### Helper Bounds on `binaryCounterUHAT` Size -/

private theorem binaryCounterUHAT_linear_size :
    ∃ K : ℕ, 0 < K ∧ ∀ n : ℕ, 0 < n →
      n ≤ uhatSize (binaryCounterUHAT n) ∧ uhatSize (binaryCounterUHAT n) ≤ K * n := by
  obtain ⟨C, hC⟩ := uhatSize_binaryCounterUHAT_le
  refine ⟨2 * C + 2, by omega, fun n hn ↦ ⟨le_uhatSize_binaryCounterUHAT n hn, ?_⟩⟩
  have hle := hC n hn
  have h1 : C ≤ C * n := Nat.le_mul_of_pos_right C hn
  nlinarith

/-! ### Theorem 14 (`thm:ltl-succinct`): UHAT vs. LTL -/

/-- Shared asymptotic choice of counter bit-width `n ≥ 2` where a sub-exponential function `f`
satisfies `f (uhatSize (binaryCounterUHAT n)) ≤ 2 ^ (n / 2)`. -/
private theorem binaryCounterUHAT_subExp_bound {f : ℕ → ℕ} (hf : IsSubExpTwo f) :
    ∃ n : ℕ, 2 ≤ n ∧ (f (uhatSize (binaryCounterUHAT n)) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by
  obtain ⟨K, hKpos, hK⟩ := binaryCounterUHAT_linear_size
  have hKreal : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  let ε : ℝ := 1 / (2 * (K : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hf ε hε)
  let n : ℕ := max N₀ 2
  have hnPos : 0 < n := by dsimp only [n]; omega
  have hsz := hK n hnPos
  have hfm : (f (uhatSize (binaryCounterUHAT n)) : ℝ) ≤
      (2 : ℝ) ^ (ε * (uhatSize (binaryCounterUHAT n) : ℝ)) :=
    hN₀ _ ((le_max_left N₀ 2).trans hsz.1)
  have hexp : ε * (uhatSize (binaryCounterUHAT n) : ℝ) ≤ (n : ℝ) / 2 := by
    have hmLe : (uhatSize (binaryCounterUHAT n) : ℝ) ≤ (K : ℝ) * (n : ℝ) := by
      exact_mod_cast hsz.2
    calc ε * (uhatSize (binaryCounterUHAT n) : ℝ)
        ≤ ε * ((K : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left hmLe hε.le
      _ = (n : ℝ) / 2 := by dsimp only [ε]; field_simp
  exact ⟨n, le_max_right N₀ 2,
    hfm.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp)⟩

/-- **Theorem 14 (`thm:ltl-succinct`)**: UHATs can be exponentially more succinct than LTL. -/
theorem uhat_expMoreSuccinct_ltl :
    ExpMoreSuccinct UHAT.WellFormed (fun R : LTLRecognizer ↦ 0 < R.alphSize)
      uhatSize ltlSize UHAT.alphSize LTLRecognizer.alphSize
      UHAT.language LTLRecognizer.language := by
  intro f hf
  obtain ⟨n, hn2, hfm⟩ := binaryCounterUHAT_subExp_bound hf
  have hnPos : 0 < n := by omega
  refine ⟨binaryCounterUHAT n, wellFormed_tilingToUHAT true (binaryCounterTiling n), ?_⟩
  intro R hα _ hlang
  have hfmLt : f (uhatSize (binaryCounterUHAT n)) < 2 ^ n := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hltR : (f (uhatSize (binaryCounterUHAT n)) : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
      calc (f (uhatSize (binaryCounterUHAT n)) : ℝ)
          ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := hfm
        _ < (2 : ℝ) ^ (n : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by linarith)
        _ = ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    exact Nat.cast_lt.mp hltR
  -- `R.language` is non-empty, so `R` accepts a word of length `≤ 2 ^ R.formula.nodeCount`.
  obtain ⟨w₀, hw₀⟩ := binaryCounterUHAT_nonempty n hnPos
  have hRne : R.language.Nonempty := ⟨w₀.map (Fin.cast hα.symm), (hlang w₀).mp hw₀⟩
  obtain ⟨w₁, hw₁, hw₁Len⟩ := ltl_shortest_word_le_two_pow R hRne
  let w₂ : List (Fin (binaryCounterUHAT n).alphSize) := w₁.map (Fin.cast hα)
  have hw₂ : w₂ ∈ (binaryCounterUHAT n).language :=
    (hlang w₂).mpr (by simpa [w₂, List.map_map, Function.comp_def] using hw₁)
  have hge := binaryCounterUHAT_word_length_ge n hnPos w₂ hw₂
  have hpowLe : 2 ^ (2 ^ n) ≤ 2 ^ R.formula.nodeCount := by
    calc 2 ^ (2 ^ n) ≤ w₂.length := hge
      _ = w₁.length := List.length_map _
      _ ≤ 2 ^ R.formula.nodeCount := hw₁Len
  have hnodes : 2 ^ n ≤ R.formula.nodeCount :=
    (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpowLe
  exact lt_of_lt_of_le hfmLt (hnodes.trans (nodeCount_le_ltlSize R))

/-! ### Theorem 16 (`thm:automata-succinct`): UHAT vs. Finite Automata (NFA & DFA) -/

/-- **Theorem 16 (`thm:automata-succinct`), NFA form**: UHATs can be doubly exponentially more
succinct than nondeterministic finite automata. -/
theorem uhat_doubleExpMoreSuccinct_nfa :
    DoubleExpMoreSuccinct UHAT.WellFormed (fun _ : SizedNFA ↦ True)
      uhatSize SizedNFA.numStates UHAT.alphSize SizedNFA.alphSize
      UHAT.language (fun A ↦ A.nfa.accepts) := by
  intro f hf
  obtain ⟨K, hKpos, hK⟩ := binaryCounterUHAT_linear_size
  have hKreal : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hKpos
  let ε : ℝ := 1 / (2 * (K : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hf ε hε)
  let n : ℕ := max N₀ 2
  have hnPos : 0 < n := by dsimp only [n]; omega
  have hn2 : 2 ≤ n := le_max_right N₀ 2
  refine ⟨binaryCounterUHAT n, wellFormed_tilingToUHAT true (binaryCounterTiling n), ?_⟩
  intro A hα _ hlang
  have hsz := hK n hnPos
  have hmGe : N₀ ≤ uhatSize (binaryCounterUHAT n) := (le_max_left N₀ 2).trans hsz.1
  have hfm : (f (uhatSize (binaryCounterUHAT n)) : ℝ) ≤
      (2 : ℝ) ^ ((2 : ℝ) ^ (ε * (uhatSize (binaryCounterUHAT n) : ℝ))) :=
    hN₀ _ hmGe
  have hexp_lt : ε * (uhatSize (binaryCounterUHAT n) : ℝ) < (n : ℝ) := by
    have hmLe : (uhatSize (binaryCounterUHAT n) : ℝ) ≤ (K : ℝ) * (n : ℝ) := by
      exact_mod_cast hsz.2
    have h1 : ε * (uhatSize (binaryCounterUHAT n) : ℝ) ≤ (n : ℝ) / 2 := by
      calc ε * (uhatSize (binaryCounterUHAT n) : ℝ)
          ≤ ε * ((K : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left hmLe hε.le
        _ = (n : ℝ) / 2 := by dsimp only [ε]; field_simp
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hfmLt : f (uhatSize (binaryCounterUHAT n)) < 2 ^ (2 ^ n) := by
    have hinner : (2 : ℝ) ^ (ε * (uhatSize (binaryCounterUHAT n) : ℝ)) < ((2 ^ n : ℕ) : ℝ) := by
      calc (2 : ℝ) ^ (ε * (uhatSize (binaryCounterUHAT n) : ℝ))
          < (2 : ℝ) ^ (n : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp_lt
        _ = ((2 ^ n : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    have hltR : (f (uhatSize (binaryCounterUHAT n)) : ℝ) < ((2 ^ (2 ^ n) : ℕ) : ℝ) := by
      calc (f (uhatSize (binaryCounterUHAT n)) : ℝ)
          ≤ (2 : ℝ) ^ ((2 : ℝ) ^ (ε * (uhatSize (binaryCounterUHAT n) : ℝ))) := hfm
        _ < (2 : ℝ) ^ ((2 ^ n : ℕ) : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hinner
        _ = ((2 ^ (2 ^ n) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    exact Nat.cast_lt.mp hltR
  obtain ⟨w₀, hw₀⟩ := binaryCounterUHAT_nonempty n hnPos
  have hAne : A.nfa.accepts.Nonempty := ⟨w₀.map (Fin.cast hα.symm), (hlang w₀).mp hw₀⟩
  obtain ⟨w₁, hw₁, hw₁Len⟩ := nfa_shortest_accepted_word A.nfa hAne
  simp only [Fintype.card_fin] at hw₁Len
  let w₂ : List (Fin (binaryCounterUHAT n).alphSize) := w₁.map (Fin.cast hα)
  have hw₂ : w₂ ∈ (binaryCounterUHAT n).language :=
    (hlang w₂).mpr (by simpa [w₂, List.map_map, Function.comp_def] using hw₁)
  have hge := binaryCounterUHAT_word_length_ge n hnPos w₂ hw₂
  have hLenEq : w₂.length = w₁.length := List.length_map _
  omega

/-- **Theorem 16 (`thm:automata-succinct`), DFA form**: UHATs can be doubly exponentially more
succinct than deterministic finite automata. -/
theorem uhat_doubleExpMoreSuccinct_dfa :
    DoubleExpMoreSuccinct UHAT.WellFormed (fun _ : SizedDFA ↦ True)
      uhatSize SizedDFA.numStates UHAT.alphSize SizedDFA.alphSize
      UHAT.language (fun A ↦ A.dfa.accepts) := by
  intro f hf
  obtain ⟨T, hWF, hNFA⟩ := uhat_doubleExpMoreSuccinct_nfa f hf
  refine ⟨T, hWF, fun A hα _ hlang ↦ ?_⟩
  let B : SizedNFA := ⟨A.alphSize, A.numStates, A.dfa.toNFA⟩
  exact hNFA B hα trivial (fun w ↦ by simpa [B, A.dfa.toNFA_correct] using hlang w)

/-! ### Corollary 17 (L752–754): UHAT vs. Fixed-Precision RNNs -/

/-- **Corollary 17 (L752–754)**: UHATs can be exponentially more succinct than fixed-precision
RNNs (where precision `k` is included in unary as part of the RNN size measure `d + k`, per
Section 2.5). -/
theorem uhat_expMoreSuccinct_rnn :
    ExpMoreSuccinct UHAT.WellFormed (fun _ : SizedFixedPrecisionRNN ↦ True)
      uhatSize (fun M ↦ M.dim + M.prec)
      UHAT.alphSize SizedFixedPrecisionRNN.alphSize
      UHAT.language (fun M ↦ M.rnn.language) := by
  intro f hf
  obtain ⟨n, _, h1⟩ := binaryCounterUHAT_subExp_bound hf
  have hnPos : 0 < n := by omega
  refine ⟨binaryCounterUHAT n, wellFormed_tilingToUHAT true (binaryCounterTiling n), ?_⟩
  intro M hα _ hlang
  have hfmSqLe : f (uhatSize (binaryCounterUHAT n)) ^ 2 ≤ 2 ^ n := by
    have h2 : ((f (uhatSize (binaryCounterUHAT n)) : ℝ)) ^ 2 ≤
        ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
    have h3 : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = ((2 ^ n : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by norm_num
      rw [this, Real.rpow_natCast]
      norm_cast
    have h4 : ((f (uhatSize (binaryCounterUHAT n)) ^ 2 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      simpa [Nat.cast_pow] using h2.trans h3.le
    exact Nat.cast_le.mp h4
  -- By Proposition 3 (`realRNN_shortest_accepted_word`), `M` accepts a word of length `< 2^(k*d)`.
  obtain ⟨w₀, hw₀⟩ := binaryCounterUHAT_nonempty n hnPos
  have hMne : M.rnn.language.Nonempty := ⟨w₀.map (Fin.cast hα.symm), (hlang w₀).mp hw₀⟩
  obtain ⟨w₁, hw₁, hw₁Len⟩ := realRNN_shortest_accepted_word M.rnn M.hasFixedPrecision hMne
  let w₂ : List (Fin (binaryCounterUHAT n).alphSize) := w₁.map (Fin.cast hα)
  have hw₂ : w₂ ∈ (binaryCounterUHAT n).language :=
    (hlang w₂).mpr (by simpa [w₂, List.map_map, Function.comp_def] using hw₁)
  have hge := binaryCounterUHAT_word_length_ge n hnPos w₂ hw₂
  have hpowLt : 2 ^ (2 ^ n) < 2 ^ (M.prec * M.dim) := by
    calc 2 ^ (2 ^ n) ≤ w₂.length := hge
      _ = w₁.length := List.length_map _
      _ < 2 ^ (M.prec * M.dim) := hw₁Len
  have hkd : 2 ^ n < M.prec * M.dim :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpowLt
  have hprodLe : M.prec * M.dim ≤ (M.dim + M.prec) ^ 2 := by
    calc M.prec * M.dim
        ≤ (M.dim + M.prec) * (M.dim + M.prec) :=
          Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.le_add_right _ _)
      _ = (M.dim + M.prec) ^ 2 := by ring
  have hsqLt : f (uhatSize (binaryCounterUHAT n)) ^ 2 < (M.dim + M.prec) ^ 2 :=
    lt_of_le_of_lt hfmSqLe (lt_of_lt_of_le hkd hprodLe)
  by_contra hnot
  push Not at hnot
  have : (M.dim + M.prec) ^ 2 ≤ f (uhatSize (binaryCounterUHAT n)) ^ 2 :=
    Nat.pow_le_pow_left hnot 2
  omega

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Unconditional non-degenerate witness for `ExpTilingProblem`: a 15-tile instance at width
`2 ^ 2 = 4` admitting a valid tiling. -/
theorem witness_expTilingProblem :
    ∃ inst : ExpTilingInstance,
      inst ∈ ExpTilingProblem ∧ inst.n = 2 ∧ 2 ≤ inst.tiles.length := by
  have hfin : binaryCounterFinalTile ∈ binaryCounterTiles := binaryCounterFinalTile_mem_tiles
  obtain ⟨m, hm, R, hFin, hTB, hLR, _⟩ := binaryCounter_exists_strict (n := 2) (by decide)
  exact ⟨binaryCounterTiling 2, ⟨by decide, hfin, m, hm, R, hFin, hTB, hLR⟩, rfl, by decide⟩

/-- Unconditional non-degenerate witness for `UHATNonEmpty`, `StrictFutureRightmostUHATNonEmpty`,
and `StrictPastLeftmostUHATNonEmpty` (alphabet size `18 ≥ 2`, multi-layer well-formed UHATs). -/
theorem witness_uhatNonEmpty :
    ∃ T₁ T₂ : UHAT,
      T₁ ∈ StrictFutureRightmostUHATNonEmpty ∧
      T₂ ∈ StrictPastLeftmostUHATNonEmpty ∧
      2 ≤ T₁.alphSize ∧ 2 ≤ T₁.layers.length := by
  have hWF := wellFormed_tilingToUHAT true (binaryCounterTiling 2)
  have hMT := usesOnlyMaskTie_tilingToUHAT true (binaryCounterTiling 2)
  obtain ⟨w, hw⟩ := binaryCounterUHAT_nonempty 2 (by decide)
  have hw' : w ∈ (binaryCounterUHAT 2).language := hw
  have hRev : (binaryCounterUHAT 2).reverse ∈ StrictPastLeftmostUHATNonEmpty :=
    ⟨(binaryCounterUHAT 2).wellFormed_reverse hWF,
     (binaryCounterUHAT 2).usesOnlyMaskTie_reverse hMT,
     w.reverse, ((binaryCounterUHAT 2).mem_language_reverse w.reverse).mpr (by simpa using hw')⟩
  refine ⟨binaryCounterUHAT 2, (binaryCounterUHAT 2).reverse, ⟨hWF, hMT, w, hw⟩, hRev, ?_, ?_⟩
  · decide
  · decide

/-- Unconditional non-degenerate witness for `BRASPNonEmpty`: a well-formed B-RASP program over an
18-symbol alphabet recognizing a non-empty language. -/
theorem witness_braspNonEmpty :
    ∃ P : BRASPProgram, P ∈ BRASPNonEmpty ∧ 2 ≤ P.alphSize := by
  have hfin : binaryCounterFinalTile ∈ binaryCounterTiles := binaryCounterFinalTile_mem_tiles
  obtain ⟨m, hm, R, hFin, hTB, hLR, _⟩ := binaryCounter_exists_strict (n := 2) (by decide)
  have hTil : HasExpTiling (binaryCounterTiling 2) := ⟨by decide, hfin, m, hm, R, hFin, hTB, hLR⟩
  exact ⟨tilingToBRASP (binaryCounterTiling 2),
    ⟨wellFormed_tilingToBRASP _, (hasExpTiling_iff_tilingToBRASP_nonempty _).mp hTil⟩,
    by decide⟩

/-- Unconditional non-degenerate witnesses for `LTLNonEmpty`, `PastLTLNonEmpty`, and
`FutureLTLNonEmpty` over binary alphabet `Fin 2`. -/
theorem witness_ltlFragments :
    ({ alphSize := 2, formula := (LTLFormula.atom 0).since (LTLFormula.atom 1),
       outputPos := .last } : LTLRecognizer) ∈ LTLNonEmpty ∧
      ({ alphSize := 2, formula := (LTLFormula.atom 1).past,
         outputPos := .last } : LTLRecognizer) ∈ PastLTLNonEmpty ∧
      ({ alphSize := 2, formula := (LTLFormula.atom 1).future,
         outputPos := .first } : LTLRecognizer) ∈ FutureLTLNonEmpty := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ⟨rfl, trivial⟩, ?_⟩, ⟨by decide, ⟨rfl, trivial⟩, ?_⟩⟩
  · refine ⟨[⟨1, by decide⟩, ⟨0, by decide⟩], by decide, ?_⟩
    decide
  · refine ⟨[⟨1, by decide⟩, ⟨0, by decide⟩], by decide, ?_⟩
    decide
  · refine ⟨[⟨0, by decide⟩, ⟨1, by decide⟩], by decide, ?_⟩
    decide

/-- Unconditional non-degenerate witness for `RealRNN` with `HasFixedPrecision` (`dim = 2`,
`prec = 2`, binary alphabet `Fin 2`, separating an accepted word from a rejected word). -/
theorem witness_fixedPrecisionRNN :
    ∃ rnn : RealRNN (Fin 2) 2,
      rnn.HasFixedPrecision 2 ∧
      [⟨1, by decide⟩] ∈ rnn.language ∧ [⟨0, by decide⟩] ∉ rnn.language := by
  let repr : (Fin 2 → Bool) → ℝ := fun b ↦ if b 0 then 1 else 0
  let rnn : RealRNN (Fin 2) 2 :=
    { init := fun _ ↦ 0
      step := fun _ a _ ↦ if a.val = 1 then 1 else 0
      accept := fun x ↦ decide (x 0 = 1) }
  have hFP : rnn.HasFixedPrecision 2 := by
    refine ⟨repr, fun _ ↦ ⟨fun _ ↦ false, by simp [repr, rnn]⟩, fun _ a _ _ ↦ ?_⟩
    by_cases ha : a.val = 1
    · exact ⟨fun _ ↦ true, by simp [repr, rnn, ha]⟩
    · exact ⟨fun _ ↦ false, by simp [repr, rnn, ha]⟩
  refine ⟨rnn, hFP, ?_, ?_⟩
  · change rnn.accept ([⟨1, by decide⟩].foldl rnn.step rnn.init) = true
    simp [rnn]
  · change ¬(rnn.accept ([⟨0, by decide⟩].foldl rnn.step rnn.init) = true)
    simp [rnn]

/-- Unconditional non-degenerate witness for `UHATEquiv` on two distinct well-formed UHATs over a
binary alphabet `Fin 2`. -/
theorem witness_uhatEquiv_nontrivial :
    ∃ T₁ T₂ : UHAT, T₁ ≠ T₂ ∧ T₁.alphSize = 2 ∧ (T₁, T₂) ∈ UHATEquiv := by
  let T₁ : UHAT := emptyUHAT 2
  let T₂ : UHAT :=
    { alphSize := 2
      embDim := 2
      emb := [[0, 0], [0, 0]]
      layers := []
      accept := [1, 1]
      outputPos := .last }
  have hWF₁ : T₁.WellFormed := wellFormed_emptyUHAT (alphSize := 2) (by decide)
  have hWF₂ : T₂.WellFormed := by
    refine ⟨by decide, by decide, rfl, fun v hv ↦ ?_, trivial, rfl⟩
    simp only [T₂, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> rfl
  have hne : T₁ ≠ T₂ := by
    intro h
    have : T₁.embDim = T₂.embDim := congrArg UHAT.embDim h
    simp [T₁, T₂] at this
  have hT₂_empty : ∀ w : List (Fin 2), w ∉ T₂.language := by
    intro w ⟨hpos, hdot⟩
    have hlen : (T₂.eval w).length = w.length := T₂.length_eval w
    have hidx : (T₂.outputPos.index w.length hpos).val < (T₂.eval w).length := by
      rw [hlen]; exact (T₂.outputPos.index w.length hpos).isLt
    rw [getD_eq_getElem _ _ hidx] at hdot
    have hev : (T₂.eval w)[(T₂.outputPos.index w.length hpos).val]'hidx = [0, 0] := by
      simp only [UHAT.eval_of_layers_nil (show T₂.layers = [] from rfl), List.getElem_map]
      have ha : (w[(OutputPos.last.index w.length hpos).val]'(by
          exact (OutputPos.last.index w.length hpos).isLt)).val < 2 :=
        (w[(OutputPos.last.index w.length hpos).val]'(by
          exact (OutputPos.last.index w.length hpos).isLt)).isLt
      interval_cases (w[(OutputPos.last.index w.length hpos).val]'(by
          exact (OutputPos.last.index w.length hpos).isLt)).val <;> rfl
    rw [hev] at hdot
    norm_num [T₂] at hdot
  refine ⟨T₁, T₂, hne, rfl, hWF₁, hWF₂, rfl, fun w ↦ ?_⟩
  have h1 : w ∉ T₁.language := by
    change w ∉ (emptyUHAT 2).language
    rw [language_emptyUHAT 2]
    exact id
  have h2 : w.map (Fin.cast rfl) ∉ T₂.language := hT₂_empty _
  exact ⟨fun hw ↦ absurd hw h1, fun hw ↦ absurd hw h2⟩

end Papers.arxiv_2510_19315
