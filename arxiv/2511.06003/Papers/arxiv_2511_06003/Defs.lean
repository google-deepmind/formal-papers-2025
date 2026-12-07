module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Miki, Toshiyasu Matsushima,
   "Necessary and Sufficient Conditions for Capacity-Achieving Private Information Retrieval
   with Adversarial Servers", arXiv:2511.06003 (v4), https://arxiv.org/abs/2511.06003. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Tactic

/-!
# Notation, Problem Statement, and Correctness Conditions for Adversarial Linear PIR

Formalizes Sections 2, 3 (problem setup, capacity bounds, and download rate), and 5.1 (Theorem 1:
matrix conditions for linear PIR correctness) of Miki–Matsushima (`arXiv:2511.06003v4`).

## Main declarations

- `Papers.arxiv_2511_06003.intInterval`: integer interval $[i : j] = \{k \in \mathbb{Z} \mid
  i \le k \le j\}$ (`Finset.Icc i j`), empty when $i > j$.
- `Papers.arxiv_2511_06003.subvec`, `Papers.arxiv_2511_06003.rowSubmatrix`,
  `Papers.arxiv_2511_06003.submatrixSet`: sub-vector $\mathcal{V}[\mathbf{s}]$, row submatrix
  $\mathcal{M}_{\mathbf{t}}$, and row-column submatrix $\mathcal{M}_{\mathbf{t}}[\mathbf{u}]$.
- `Papers.arxiv_2511_06003.colludingCapacity`, `Papers.arxiv_2511_06003.robustCapacity`,
  `Papers.arxiv_2511_06003.byzantineCapacity`, `Papers.arxiv_2511_06003.downloadRate`:
  information-theoretic capacity upper bounds and download rate $\mathcal{R}$.
- `Papers.arxiv_2511_06003.LinearPIRQuery`: query family $Q_1^{(m)}, \dots, Q_S^{(m)}$ for an
  $S$-server, $M$-message linear PIR scheme with message length $L_w$ and per-server query row
  counts $\ell : \mathrm{Fin}\ S \to \mathbb{N}$.
- `Papers.arxiv_2511_06003.LinearPIRQuery.serverMatrix`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.stackedMatrix`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.subsetMatrix`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.serverSubmatrix`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.subsetSubmatrix`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.stackedSubmatrix`: full and message-subset restricted
  query matrices $Q_j^{(m)}[\mathcal{I}]$, $Q_{\mathcal{T}}^{(m)}[\mathcal{I}]$, and
  $Q_{1:S}^{(m)}[\mathcal{I}]$.
- `Papers.arxiv_2511_06003.LinearPIRQuery.serverResponse`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.subsetResponse`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.stackedResponse`: linear server responses
  $X_j^{(m)} = Q_j^{(m)} W_{1:M}$, $X_{\mathcal{T}}^{(m)} = Q_{\mathcal{T}}^{(m)} W_{1:M}$, and
  $X_{1:S}^{(m)} = Q_{1:S}^{(m)} W_{1:M}$.
- `Papers.arxiv_2511_06003.targetBlockMatrix`: target block projection matrix
  $(\mathbf{O}_{(m-1)L_w \times L_w}^\top, \mathbf{E}_{L_w}, \mathbf{O}_{(M-m)L_w \times L_w}^\top)$
  appearing on the right-hand side of Eq. (31).
- `Papers.arxiv_2511_06003.LinearPIRQuery.IsCorrectDecoder`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.SatisfiesCorrectnessCondition`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.isCorrectDecoder_iff_mul_stackedMatrix_eq`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.exists_correctDecoder_iff`:
  Theorem 1 (Conditions for Correctness, Eq. (31)).
- `Papers.arxiv_2511_06003.LinearPIRQuery.rank_stackedSubmatrix_singleton_eq`,
  `Papers.arxiv_2511_06003.LinearPIRQuery.rank_stackedSubmatrix_insert_eq_add`:
  exact rank decomposition $\mathrm{rank}\ Q_{1:S}^{(m)}[\{m\} \cup \mathcal{J}] =
  L_w + \mathrm{rank}\ Q_{1:S}^{(m)}[\mathcal{J}]$ induced by linear correctness.

## Source correspondence

- Section 2: `intInterval`, `intInterval_eq_empty_of_gt`, `subvec`, `rowSubmatrix`, `submatrixSet`.
- Section 3: `downloadRate` (Eq. (6)), `colludingCapacity` (Eq. (7)), `robustCapacity` (Eq. (10)),
  `byzantineCapacity` (Eq. (11)).
- Section 5.1 (Theorem 1, Eq. (31)): `targetBlockMatrix`, `LinearPIRQuery.IsCorrectDecoder`,
  `LinearPIRQuery.SatisfiesCorrectnessCondition`,
  `LinearPIRQuery.isCorrectDecoder_iff_mul_stackedMatrix_eq`,
  `LinearPIRQuery.exists_correctDecoder_iff`.
-/

public section

noncomputable section

open scoped BigOperators Matrix
open Matrix

namespace Papers.arxiv_2511_06003

/-! ### Section 2: Notation -/

/-- For $i, j \in \mathbb{Z}$, the integer interval $[i : j] := \{i, i + 1, \dots, j\}$. -/
@[expose] def intInterval (i j : ℤ) : Finset ℤ :=
  Finset.Icc i j

theorem intInterval_def (i j : ℤ) : intInterval i j = Finset.Icc i j := rfl

@[simp]
theorem mem_intInterval_iff {i j k : ℤ} : k ∈ intInterval i j ↔ i ≤ k ∧ k ≤ j :=
  Finset.mem_Icc

/-- If $i > j$, then $[i : j] = \emptyset$ (Section 2, line 103). -/
@[simp]
theorem intInterval_eq_empty_of_gt {i j : ℤ} (h : j < i) : intInterval i j = ∅ :=
  Finset.Icc_eq_empty_of_lt h

@[simp]
theorem intInterval_eq_empty_iff {i j : ℤ} : intInterval i j = ∅ ↔ j < i := by
  rw [intInterval, Finset.Icc_eq_empty_iff, not_le]

/-- For a vector $v : \iota \to \alpha$ and a subset $s : \mathrm{Finset}\ \iota$,
$\mathcal{V}[\mathbf{s}]$ restricts $v$ to indices in $s$ (Section 2, line 104). -/
@[expose] def subvec {ι α : Type*} (v : ι → α) (s : Finset ι) : s → α :=
  fun i ↦ v i.1

@[simp]
theorem subvec_apply {ι α : Type*} (v : ι → α) (s : Finset ι) (i : s) :
    subvec v s i = v i.1 := rfl

/-- For a matrix $\mathcal{M}$ and a row index subset $t : \mathrm{Finset}\ \rho$,
$\mathcal{M}_{\mathbf{t}}$ is the row submatrix with rows in $t$ (Section 2, lines 107–112). -/
@[expose] def rowSubmatrix {ρ κ α : Type*} (M : Matrix ρ κ α) (t : Finset ρ) : Matrix t κ α :=
  M.submatrix Subtype.val id

@[simp]
theorem rowSubmatrix_apply {ρ κ α : Type*} (M : Matrix ρ κ α) (t : Finset ρ) (i : t) (j : κ) :
    rowSubmatrix M t i j = M i.1 j := rfl

/-- For a matrix $\mathcal{M}$, row subset $t : \mathrm{Finset}\ \rho$, and column subset
$u : \mathrm{Finset}\ \kappa$, $\mathcal{M}_{\mathbf{t}}[\mathbf{u}]$ is the restricted
submatrix (Section 2, lines 114–119). -/
@[expose] def submatrixSet {ρ κ α : Type*} (M : Matrix ρ κ α) (t : Finset ρ) (u : Finset κ) :
    Matrix t u α :=
  M.submatrix Subtype.val Subtype.val

@[simp]
theorem submatrixSet_apply {ρ κ α : Type*} (M : Matrix ρ κ α) (t : Finset ρ) (u : Finset κ)
    (i : t) (j : u) : submatrixSet M t u i j = M i.1 j.1 := rfl

@[simp]
theorem rowSubmatrix_submatrix_val {ρ κ α : Type*} (M : Matrix ρ κ α) (t : Finset ρ)
    (u : Finset κ) : (rowSubmatrix M t).submatrix id Subtype.val = submatrixSet M t u := rfl

/-! ### Section 3: Capacity Bounds and Download Rate -/

/-- The download rate $\mathcal{R} = \frac{H(\mathcal{W}_m)}{\sum_{i=1}^S \mathbb{E}[L(X_i^{(m)})]}$
(Section 3, Eq. (6), `arxiv.tex:172`). -/
@[expose] def downloadRate (messageEntropy : ℝ) {S : ℕ} (expectedResponseLength : Fin S → ℝ) : ℝ :=
  messageEntropy / ∑ i : Fin S, expectedResponseLength i

theorem downloadRate_def (messageEntropy : ℝ) {S : ℕ} (expectedResponseLength : Fin S → ℝ) :
    downloadRate messageEntropy expectedResponseLength =
      messageEntropy / ∑ i : Fin S, expectedResponseLength i := rfl

/-- The capacity of colluding PIR with $S$ servers, $T$ colluding servers, and $M$ messages:
$C_{\mathrm{colluding}}(S, T, M) = \frac{1 - T/S}{1 - (T/S)^M}$
(Section 3, Eq. (7), `arxiv.tex:176`). -/
@[expose] def colludingCapacity (S T M : ℕ) : ℝ :=
  (1 - (T : ℝ) / (S : ℝ)) / (1 - ((T : ℝ) / (S : ℝ)) ^ M)

theorem colludingCapacity_def (S T M : ℕ) :
    colludingCapacity S T M = (1 - (T : ℝ) / (S : ℝ)) / (1 - ((T : ℝ) / (S : ℝ)) ^ M) := rfl

/-- The capacity of robust PIR with $S$ responsive threshold servers and $M$ messages:
$C_{\mathrm{robust}}(S, M) = \frac{1 - 1/S}{1 - (1/S)^M}$ (Section 3, Eq. (10), `arxiv.tex:191`). -/
@[expose] def robustCapacity (S M : ℕ) : ℝ :=
  (1 - 1 / (S : ℝ)) / (1 - (1 / (S : ℝ)) ^ M)

theorem robustCapacity_def (S M : ℕ) :
    robustCapacity S M = (1 - 1 / (S : ℝ)) / (1 - (1 / (S : ℝ)) ^ M) := rfl

/-- Robust PIR capacity equals colluding PIR capacity at $T = 1$. -/
@[simp]
theorem colludingCapacity_one (S M : ℕ) : colludingCapacity S 1 M = robustCapacity S M := by
  simp [colludingCapacity, robustCapacity]

/-- The capacity of Byzantine PIR with $S + 2B$ servers ($B$ Byzantine) and $M$ messages:
$C_{\mathrm{Byzantine}}(S, B, M) = \frac{S}{S + 2B} \frac{1 - 1/S}{1 - (1/S)^M}$
(Section 3, Eq. (11), `arxiv.tex:192`). -/
@[expose] def byzantineCapacity (S B M : ℕ) : ℝ :=
  ((S : ℝ) / ((S : ℝ) + 2 * (B : ℝ))) * robustCapacity S M

theorem byzantineCapacity_def (S B M : ℕ) :
    byzantineCapacity S B M = ((S : ℝ) / ((S : ℝ) + 2 * (B : ℝ))) * robustCapacity S M := rfl

@[simp]
theorem byzantineCapacity_zero (S M : ℕ) (hS : S ≠ 0) :
    byzantineCapacity S 0 M = robustCapacity S M := by
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
  simp [byzantineCapacity, hSr]

/-- Algebraic rewrite of `colludingCapacity`:
$\frac{1 - T/S}{1 - (T/S)^M} = \frac{S^{M-1}(S - T)}{S^M - T^M}$ for $S \neq 0$. -/
theorem colludingCapacity_eq_pow_div {S T M : ℕ} (hS : S ≠ 0) (hM : 1 ≤ M) :
    colludingCapacity S T M =
      ((S : ℝ) ^ (M - 1) * ((S : ℝ) - (T : ℝ))) / ((S : ℝ) ^ M - (T : ℝ) ^ M) := by
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
  have hSM : (S : ℝ) ^ M ≠ 0 := pow_ne_zero M hSr
  have hpow : (S : ℝ) ^ M = (S : ℝ) ^ (M - 1) * (S : ℝ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, pow_succ]
  rw [colludingCapacity, div_pow, one_sub_div hSr, one_sub_div hSM, div_div_div_eq, hpow]
  rw [show ((S : ℝ) - (T : ℝ)) * ((S : ℝ) ^ (M - 1) * (S : ℝ)) =
      ((S : ℝ) ^ (M - 1) * ((S : ℝ) - (T : ℝ))) * (S : ℝ) by ring,
    mul_comm (S : ℝ) ((S : ℝ) ^ (M - 1) * (S : ℝ) - (T : ℝ) ^ M),
    mul_div_mul_right _ _ hSr]

/-- Positivity of `colludingCapacity S T M` whenever $0 < T < S$ and $1 \le M$. -/
theorem colludingCapacity_pos {S T M : ℕ} (hTS : T < S) (hM : 1 ≤ M) :
    0 < colludingCapacity S T M := by
  have hS0 : 0 < (S : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hTS)
  have hTSr : (T : ℝ) < (S : ℝ) := Nat.cast_lt.mpr hTS
  have hdiv_lt : (T : ℝ) / (S : ℝ) < 1 := (div_lt_one hS0).mpr hTSr
  have hdiv_nonneg : 0 ≤ (T : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg T) hS0.le
  have hpow_lt : ((T : ℝ) / (S : ℝ)) ^ M < 1 :=
    pow_lt_one₀ hdiv_nonneg hdiv_lt (Nat.ne_of_gt hM)
  exact div_pos (sub_pos.mpr hdiv_lt) (sub_pos.mpr hpow_lt)

/-! ### Section 5.1: Linear PIR Queries, Responses, and Theorem 1 (Correctness) -/

/-- A linear PIR query family $Q_1^{(m)}, \dots, Q_S^{(m)}$ for a fixed desired message index
$m \in [1:M]$ over a coefficient ring $R$: for each server $j \in \mathrm{Fin}\ S$ and message
index $k \in \mathrm{Fin}\ M$, `block j k` is the $\ell_j \times L_w$ query submatrix
$Q_j^{(m)}[k]$ (Section 5.1, `arxiv.tex:446`). -/
@[ext]
structure LinearPIRQuery (S M Lw : ℕ) (ℓ : Fin S → ℕ) (R : Type*) where
  /-- The query submatrix $Q_j^{(m)}[k]$ of size $\ell_j \times L_w$ sent to server $j$ for
  message $k$. -/
  block : ∀ j : Fin S, Fin M → Matrix (Fin (ℓ j)) (Fin Lw) R

namespace LinearPIRQuery

variable {S M Lw : ℕ} {ℓ : Fin S → ℕ} {R : Type*}

/-- The row index type $\Sigma j : \mathrm{Fin}\ S, \mathrm{Fin}\ (\ell\ j)$ of the stacked query
matrix $Q_{1:S}^{(m)}$. -/
abbrev StackedRow (S : ℕ) (ℓ : Fin S → ℕ) : Type :=
  Σ j : Fin S, Fin (ℓ j)

/-- The row index type $\Sigma j : \mathcal{T}, \mathrm{Fin}\ (\ell\ j)$ of a server-subset query
matrix $Q_{\mathcal{T}}^{(m)}$ for $\mathcal{T} : \mathrm{Finset}\ (\mathrm{Fin}\ S)$. -/
abbrev SubsetRow {S : ℕ} (ℓ : Fin S → ℕ) (T : Finset (Fin S)) : Type :=
  Σ j : T, Fin (ℓ j.1)

/-- The column index type $\mathrm{Fin}\ M \times \mathrm{Fin}\ L_w$ of a full $M$-message query
matrix. -/
abbrev MessageCol (M Lw : ℕ) : Type :=
  Fin M × Fin Lw

/-- The column index type $\mathcal{I} \times \mathrm{Fin}\ L_w$ of a query submatrix restricted
to a message subset $\mathcal{I} : \mathrm{Finset}\ (\mathrm{Fin}\ M)$. -/
abbrev SubsetCol {M : ℕ} (I : Finset (Fin M)) (Lw : ℕ) : Type :=
  I × Fin Lw

/-- The full query matrix $Q_j^{(m)} = (Q_j^{(m)}[1], \dots, Q_j^{(m)}[M])$ sent to server $j$
(Section 5.1, line 446). -/
@[expose] def serverMatrix (Q : LinearPIRQuery S M Lw ℓ R) (j : Fin S) :
    Matrix (Fin (ℓ j)) (MessageCol M Lw) R :=
  Matrix.of fun r (k, c) ↦ Q.block j k r c

@[simp]
theorem serverMatrix_apply (Q : LinearPIRQuery S M Lw ℓ R) (j : Fin S) (r : Fin (ℓ j))
    (kc : MessageCol M Lw) : Q.serverMatrix j r kc = Q.block j kc.1 r kc.2 := rfl

/-- The query submatrix $Q_j^{(m)}[\mathcal{I}]$ of server $j$ restricted to message indices
in $\mathcal{I} \subseteq [1:M]$ (Section 2 & Section 5.3, line 621). -/
@[expose] def serverSubmatrix (Q : LinearPIRQuery S M Lw ℓ R) (j : Fin S) (I : Finset (Fin M)) :
    Matrix (Fin (ℓ j)) (SubsetCol I Lw) R :=
  Matrix.of fun r (k, c) ↦ Q.block j k.1 r c

@[simp]
theorem serverSubmatrix_apply (Q : LinearPIRQuery S M Lw ℓ R) (j : Fin S) (I : Finset (Fin M))
    (r : Fin (ℓ j)) (kc : SubsetCol I Lw) :
    Q.serverSubmatrix j I r kc = Q.block j kc.1.1 r kc.2 := rfl

/-- The stacked query matrix $Q_{1:S}^{(m)} = (Q_1^{(m)\top}, \dots, Q_S^{(m)\top})^\top$ across all
$S$ servers (Section 5.1, lines 453–457). -/
@[expose] def stackedMatrix (Q : LinearPIRQuery S M Lw ℓ R) :
    Matrix (StackedRow S ℓ) (MessageCol M Lw) R :=
  Matrix.of fun ⟨j, r⟩ (k, c) ↦ Q.block j k r c

@[simp]
theorem stackedMatrix_apply (Q : LinearPIRQuery S M Lw ℓ R) (jr : StackedRow S ℓ)
    (kc : MessageCol M Lw) : Q.stackedMatrix jr kc = Q.block jr.1 kc.1 jr.2 kc.2 := rfl

/-- The stacked query submatrix $Q_{1:S}^{(m)}[\mathcal{I}]$ restricted to message indices in
$\mathcal{I} \subseteq [1:M]$ (Section 5.3, line 621). -/
@[expose] def stackedSubmatrix (Q : LinearPIRQuery S M Lw ℓ R) (I : Finset (Fin M)) :
    Matrix (StackedRow S ℓ) (SubsetCol I Lw) R :=
  Matrix.of fun ⟨j, r⟩ (k, c) ↦ Q.block j k.1 r c

@[simp]
theorem stackedSubmatrix_apply (Q : LinearPIRQuery S M Lw ℓ R) (I : Finset (Fin M))
    (jr : StackedRow S ℓ) (kc : SubsetCol I Lw) :
    Q.stackedSubmatrix I jr kc = Q.block jr.1 kc.1.1 jr.2 kc.2 := rfl

/-- The stacked single-message block $Q_{1:S}^{(m)}[k]$ of size $(\sum_j \ell_j) \times L_w$ for
a single message $k \in \mathrm{Fin}\ M$. -/
@[expose] def stackedBlock (Q : LinearPIRQuery S M Lw ℓ R) (k : Fin M) :
    Matrix (StackedRow S ℓ) (Fin Lw) R :=
  Matrix.of fun ⟨j, r⟩ c ↦ Q.block j k r c

@[simp]
theorem stackedBlock_apply (Q : LinearPIRQuery S M Lw ℓ R) (k : Fin M) (jr : StackedRow S ℓ)
    (c : Fin Lw) : Q.stackedBlock k jr c = Q.block jr.1 k jr.2 c := rfl

/-- The stacked query matrix $Q_{\mathcal{T}}^{(m)}$ for a subset of servers
$\mathcal{T} \subseteq [1:S]$ (Section 2, line 120 & Section 5.3, line 686). -/
@[expose] def subsetMatrix (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S)) :
    Matrix (SubsetRow ℓ T) (MessageCol M Lw) R :=
  Matrix.of fun ⟨j, r⟩ (k, c) ↦ Q.block j.1 k r c

@[simp]
theorem subsetMatrix_apply (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S))
    (jr : SubsetRow ℓ T) (kc : MessageCol M Lw) :
    Q.subsetMatrix T jr kc = Q.block jr.1.1 kc.1 jr.2 kc.2 := rfl

/-- The stacked query submatrix $Q_{\mathcal{T}}^{(m)}[\mathcal{I}]$ for a server subset
$\mathcal{T} \subseteq [1:S]$ and message subset $\mathcal{I} \subseteq [1:M]$
(Section 5.3, line 686 & Section 5.5, line 864). -/
@[expose] def subsetSubmatrix (Q : LinearPIRQuery S M Lw ℓ R)
    (T : Finset (Fin S)) (I : Finset (Fin M)) :
    Matrix (SubsetRow ℓ T) (SubsetCol I Lw) R :=
  Matrix.of fun ⟨j, r⟩ (k, c) ↦ Q.block j.1 k.1 r c

@[simp]
theorem subsetSubmatrix_apply (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S))
    (I : Finset (Fin M)) (jr : SubsetRow ℓ T) (kc : SubsetCol I Lw) :
    Q.subsetSubmatrix T I jr kc = Q.block jr.1.1 kc.1.1 jr.2 kc.2 := rfl

/-- The single-message block $Q_{\mathcal{T}}^{(m)}[k]$ for a server subset
$\mathcal{T} \subseteq [1:S]$ and message $k \in \mathrm{Fin}\ M$. -/
@[expose] def subsetBlock (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S)) (k : Fin M) :
    Matrix (SubsetRow ℓ T) (Fin Lw) R :=
  Matrix.of fun ⟨j, r⟩ c ↦ Q.block j.1 k r c

@[simp]
theorem subsetBlock_apply (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S)) (k : Fin M)
    (jr : SubsetRow ℓ T) (c : Fin Lw) :
    Q.subsetBlock T k jr c = Q.block jr.1.1 k jr.2 c := rfl

/-- Flattens an $M$-tuple of messages $W : \mathrm{Fin}\ M \to (\mathrm{Fin}\ L_w \to R)$ into a
column vector $(W_1^\top, \dots, W_M^\top)^\top : \mathrm{MessageCol}\ M\ L_w \to R$. -/
@[expose] def flattenMessages (W : Fin M → Fin Lw → R) : MessageCol M Lw → R :=
  fun (k, c) ↦ W k c

@[simp]
theorem flattenMessages_apply (W : Fin M → Fin Lw → R) (kc : MessageCol M Lw) :
    flattenMessages W kc = W kc.1 kc.2 := rfl

/-- Flattens messages restricted to a subset $\mathcal{I} \subseteq [1:M]$ into a vector
$W_{\mathcal{I}} : \mathrm{SubsetCol}\ \mathcal{I}\ L_w \to R$. -/
@[expose] def flattenSubsetMessages (W : Fin M → Fin Lw → R) (I : Finset (Fin M)) :
    SubsetCol I Lw → R :=
  fun (k, c) ↦ W k.1 c

@[simp]
theorem flattenSubsetMessages_apply (W : Fin M → Fin Lw → R) (I : Finset (Fin M))
    (kc : SubsetCol I Lw) : flattenSubsetMessages W I kc = W kc.1.1 kc.2 := rfl

section Responses

variable [CommSemiring R]

/-- The response $X_j^{(m)} = Q_j^{(m)} W_{1:M} = \sum_{k=1}^M Q_j^{(m)}[k] W_k$ of server $j$
(Section 5.1, lines 449–460). -/
@[expose] def serverResponse (Q : LinearPIRQuery S M Lw ℓ R) (j : Fin S)
    (W : Fin M → Fin Lw → R) : Fin (ℓ j) → R :=
  Q.serverMatrix j *ᵥ flattenMessages W

theorem serverResponse_def (Q : LinearPIRQuery S M Lw ℓ R) (j : Fin S)
    (W : Fin M → Fin Lw → R) :
    Q.serverResponse j W = Q.serverMatrix j *ᵥ flattenMessages W := rfl

/-- Decomposition of $X_j^{(m)}$ as $\sum_{k=1}^M Q_j^{(m)}[k] W_k$. -/
theorem serverResponse_eq_sum_block_mulVec (Q : LinearPIRQuery S M Lw ℓ R) (j : Fin S)
    (W : Fin M → Fin Lw → R) :
    Q.serverResponse j W = ∑ k : Fin M, (Q.block j k *ᵥ W k) := by
  ext r
  simp only [serverResponse, mulVec, dotProduct, Fintype.sum_prod_type, serverMatrix_apply,
    flattenMessages_apply, Finset.sum_apply]

/-- Decomposition of $X_j^{(m)}$ across a complementary message partition
$(\bar{\mathcal{I}}, \mathcal{I})$:
$X_j^{(m)} = Q_j^{(m)}[\bar{\mathcal{I}}] W_{\bar{\mathcal{I}}} +
Q_j^{(m)}[\mathcal{I}] W_{\mathcal{I}}$ (Section 5.3, lines 660–661 and 668–669; Section 5.5,
lines 906–907). -/
theorem serverResponse_eq_add_compl (Q : LinearPIRQuery S M Lw ℓ R)
    (j : Fin S) (W : Fin M → Fin Lw → R) (Ibar : Finset (Fin M)) :
    Q.serverResponse j W =
      Q.serverSubmatrix j Ibar *ᵥ flattenSubsetMessages W Ibar +
        Q.serverSubmatrix j Ibarᶜ *ᵥ flattenSubsetMessages W Ibarᶜ := by
  ext r
  rw [serverResponse_eq_sum_block_mulVec, Pi.add_apply, Finset.sum_apply]
  let f : Fin M → R := fun k ↦ (Q.block j k *ᵥ W k) r
  have hsub (I : Finset (Fin M)) :
      (Q.serverSubmatrix j I *ᵥ flattenSubsetMessages W I) r = ∑ k ∈ I, f k := by
    change ∑ kc : SubsetCol I Lw, Q.serverSubmatrix j I r kc * flattenSubsetMessages W I kc =
      ∑ k ∈ I, f k
    rw [Fintype.sum_prod_type]
    simp only [serverSubmatrix_apply, flattenSubsetMessages_apply]
    exact Finset.sum_coe_sort I f
  rw [hsub Ibar, hsub Ibarᶜ, (Finset.sum_add_sum_compl Ibar f).symm]

/-- The stacked response $X_{1:S}^{(m)} = (X_1^{(m)\top}, \dots, X_S^{(m)\top})^\top =
Q_{1:S}^{(m)} W_{1:M}$ across all $S$ servers (Section 5.1, lines 449–460). -/
@[expose] def stackedResponse (Q : LinearPIRQuery S M Lw ℓ R) (W : Fin M → Fin Lw → R) :
    StackedRow S ℓ → R :=
  Q.stackedMatrix *ᵥ flattenMessages W

theorem stackedResponse_def (Q : LinearPIRQuery S M Lw ℓ R) (W : Fin M → Fin Lw → R) :
    Q.stackedResponse W = Q.stackedMatrix *ᵥ flattenMessages W := rfl

@[simp]
theorem stackedResponse_mk (Q : LinearPIRQuery S M Lw ℓ R) (W : Fin M → Fin Lw → R)
    (j : Fin S) (r : Fin (ℓ j)) :
    Q.stackedResponse W ⟨j, r⟩ = Q.serverResponse j W r := rfl

/-- Decomposition of $X_{1:S}^{(m)}$ as $Q_{1:S}^{(m)}[\bar{m}] W_{\bar{m}} +
Q_{1:S}^{(m)}[m] W_m$ (Section 5.5, Eq. (129), `arxiv.tex:924`). -/
theorem stackedResponse_eq_submatrix_compl_add_block
    (Q : LinearPIRQuery S M Lw ℓ R) (W : Fin M → Fin Lw → R) (m : Fin M) :
    Q.stackedResponse W =
      Q.stackedSubmatrix ({m}ᶜ) *ᵥ flattenSubsetMessages W ({m}ᶜ) +
        Q.stackedBlock m *ᵥ W m := by
  ext ⟨j, r⟩
  have h := congr_fun (Q.serverResponse_eq_add_compl j W ({m}ᶜ)) r
  rw [stackedResponse_mk, h, Pi.add_apply, Pi.add_apply]
  congr 1
  change ∑ kc : SubsetCol ({m}ᶜᶜ) Lw,
      Q.serverSubmatrix j ({m}ᶜᶜ) r kc * flattenSubsetMessages W ({m}ᶜᶜ) kc =
    ∑ c : Fin Lw, Q.block j m r c * W m c
  rw [Fintype.sum_prod_type]
  simp only [serverSubmatrix_apply, flattenSubsetMessages_apply]
  rw [Finset.sum_coe_sort ({m}ᶜᶜ) (fun k ↦ ∑ c : Fin Lw, Q.block j k r c * W k c),
    compl_compl, Finset.sum_singleton]

/-- The response vector $X_{\mathcal{T}}^{(m)} = Q_{\mathcal{T}}^{(m)} W_{1:M}$ from a subset
of servers $\mathcal{T} \subseteq [1:S]$ (Section 5.5, Eq. (128), `arxiv.tex:923`). -/
@[expose] def subsetResponse (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S))
    (W : Fin M → Fin Lw → R) : SubsetRow ℓ T → R :=
  Q.subsetMatrix T *ᵥ flattenMessages W

theorem subsetResponse_def (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S))
    (W : Fin M → Fin Lw → R) :
    Q.subsetResponse T W = Q.subsetMatrix T *ᵥ flattenMessages W := rfl

@[simp]
theorem subsetResponse_mk (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S))
    (W : Fin M → Fin Lw → R) (j : T) (r : Fin (ℓ j.1)) :
    Q.subsetResponse T W ⟨j, r⟩ = Q.serverResponse j.1 W r := rfl

/-- Decomposition of $X_{\mathcal{T}}^{(m)}$ as $Q_{\mathcal{T}}^{(m)}[\bar{m}] W_{\bar{m}} +
Q_{\mathcal{T}}^{(m)}[m] W_m$ (Section 5.5, Eq. (128), `arxiv.tex:923`). -/
theorem subsetResponse_eq_submatrix_compl_add_block
    (Q : LinearPIRQuery S M Lw ℓ R) (T : Finset (Fin S)) (W : Fin M → Fin Lw → R) (m : Fin M) :
    Q.subsetResponse T W =
      Q.subsetSubmatrix T ({m}ᶜ) *ᵥ flattenSubsetMessages W ({m}ᶜ) +
        Q.subsetBlock T m *ᵥ W m := by
  ext ⟨j, r⟩
  have h := congr_fun (Q.serverResponse_eq_add_compl j.1 W ({m}ᶜ)) r
  rw [subsetResponse_mk, h, Pi.add_apply, Pi.add_apply]
  congr 1
  change ∑ kc : SubsetCol ({m}ᶜᶜ) Lw,
      Q.serverSubmatrix j.1 ({m}ᶜᶜ) r kc * flattenSubsetMessages W ({m}ᶜᶜ) kc =
    ∑ c : Fin Lw, Q.block j.1 m r c * W m c
  rw [Fintype.sum_prod_type]
  simp only [serverSubmatrix_apply, flattenSubsetMessages_apply]
  rw [Finset.sum_coe_sort ({m}ᶜᶜ) (fun k ↦ ∑ c : Fin Lw, Q.block j.1 k r c * W k c),
    compl_compl, Finset.sum_singleton]

end Responses

end LinearPIRQuery

/-! ### Theorem 1: Matrix Condition for Correctness -/

section Correctness

variable {S M Lw : ℕ} {ℓ : Fin S → ℕ} {R : Type*} [CommSemiring R]

/-- The target block projection matrix
$\begin{pmatrix} \mathbf{O}_{(m-1)L_w \times L_w} \\ \mathbf{E}_{L_w} \\
\mathbf{O}_{(M-m)L_w \times L_w} \end{pmatrix}^\top$ of size $L_w \times (M L_w)$, whose $m$-th
$L_w \times L_w$ block is the identity matrix $\mathbf{E}_{L_w}$ and whose other blocks are zero
(Section 5.1, Theorem 1, Eq. (31), `arxiv.tex:480`). -/
@[expose] def targetBlockMatrix (m : Fin M) :
    Matrix (Fin Lw) (LinearPIRQuery.MessageCol M Lw) R :=
  Matrix.of fun r (k, c) ↦ if k = m then (1 : Matrix (Fin Lw) (Fin Lw) R) r c else 0

@[simp]
theorem targetBlockMatrix_apply (m : Fin M) (r : Fin Lw)
    (kc : LinearPIRQuery.MessageCol M Lw) :
    (targetBlockMatrix m : Matrix (Fin Lw) (LinearPIRQuery.MessageCol M Lw) R) r kc =
      if kc.1 = m then (1 : Matrix (Fin Lw) (Fin Lw) R) r kc.2 else 0 := rfl

/-- Multiplying `targetBlockMatrix m` by the flattened message vector
$(W_1^\top, \dots, W_M^\top)^\top$ extracts the desired message $W_m$. -/
@[simp]
theorem targetBlockMatrix_mulVec_flattenMessages (m : Fin M) (W : Fin M → Fin Lw → R) :
    (targetBlockMatrix m : Matrix (Fin Lw) (LinearPIRQuery.MessageCol M Lw) R) *ᵥ
      LinearPIRQuery.flattenMessages W = W m := by
  ext r
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, targetBlockMatrix_apply,
    LinearPIRQuery.flattenMessages_apply]
  rw [Finset.sum_eq_single m]
  · simp [Matrix.one_apply]
  · intro k _ hkm
    simp [hkm]
  · intro hm
    exact (hm (Finset.mem_univ m)).elim

namespace LinearPIRQuery

/-- A decoding matrix $D_m$ of size $L_w \times (\sum_{j=1}^S \ell_j)$ is a correct linear decoder
for desired message $m$ if $D_m X_{1:S}^{(m)} = W_m$ for all message realizations $W_{1:M}$
(Section 5.1, Eq. (30), `arxiv.tex:464–470`). -/
@[expose] def IsCorrectDecoder (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M)
    (Dm : Matrix (Fin Lw) (StackedRow S ℓ) R) : Prop :=
  ∀ W : Fin M → Fin Lw → R, Dm *ᵥ Q.stackedResponse W = W m

@[simp]
theorem isCorrectDecoder_iff (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M)
    (Dm : Matrix (Fin Lw) (StackedRow S ℓ) R) :
    Q.IsCorrectDecoder m Dm ↔
      ∀ W : Fin M → Fin Lw → R, Dm *ᵥ Q.stackedResponse W = W m := Iff.rfl

/-- The matrix correctness condition of Theorem 1 (Eq. (31), `arxiv.tex:474–481`): there exists a
decoding matrix $D_m$ such that $D_m Q_{1:S}^{(m)} = \mathrm{targetBlockMatrix}\ m$. -/
@[expose] def SatisfiesCorrectnessCondition (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) : Prop :=
  ∃ Dm : Matrix (Fin Lw) (StackedRow S ℓ) R, Dm * Q.stackedMatrix = targetBlockMatrix m

@[simp]
theorem satisfiesCorrectnessCondition_iff (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) :
    Q.SatisfiesCorrectnessCondition m ↔
      ∃ Dm : Matrix (Fin Lw) (StackedRow S ℓ) R,
        Dm * Q.stackedMatrix = targetBlockMatrix m := Iff.rfl

/-- **Theorem 1 (Decoder characterization, Section 5.1, Eq. (31), `arxiv.tex:474–481`)**: A matrix
$D_m$ decodes $W_m$ from $X_{1:S}^{(m)} = Q_{1:S}^{(m)} W_{1:M}$ for all message realizations
$W_{1:M}$ if and only if $D_m Q_{1:S}^{(m)} = \mathrm{targetBlockMatrix}\ m$. -/
theorem isCorrectDecoder_iff_mul_stackedMatrix_eq (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M)
    (Dm : Matrix (Fin Lw) (StackedRow S ℓ) R) :
    Q.IsCorrectDecoder m Dm ↔ Dm * Q.stackedMatrix = targetBlockMatrix m := by
  constructor
  · intro hdec
    ext r ⟨k, c⟩
    let W : Fin M → Fin Lw → R := fun k' c' ↦ if k' = k ∧ c' = c then 1 else 0
    have hW := congr_fun (hdec W) r
    rw [stackedResponse, mulVec_mulVec] at hW
    have hLHS : ((Dm * Q.stackedMatrix) *ᵥ flattenMessages W) r =
        (Dm * Q.stackedMatrix) r (k, c) := by
      simp only [mulVec, dotProduct, Fintype.sum_prod_type, flattenMessages_apply, W]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single c]
        · simp
        · intro c' _ hcc'
          simp [hcc']
        · intro hc
          exact (hc (Finset.mem_univ c)).elim
      · intro k' _ hkk'
        simp [hkk']
      · intro hk
        exact (hk (Finset.mem_univ k)).elim
    have hRHS : W m r = (targetBlockMatrix m : Matrix _ _ R) r (k, c) := by
      simp only [W, targetBlockMatrix_apply, Matrix.one_apply]
      by_cases hkm : k = m
      · subst hkm
        simp
      · have hmk : m ≠ k := Ne.symm hkm
        simp [hkm, hmk]
    exact hLHS.symm.trans (hW.trans hRHS)
  · intro hmat W
    rw [stackedResponse, mulVec_mulVec, hmat, targetBlockMatrix_mulVec_flattenMessages]

/-- **Theorem 1 (Conditions for Correctness, Section 5.1, `arxiv.tex:472–484`, Eq. (31))**:
There exists a linear decoder $D_m$ recovering $W_m$ from $X_{1:S}^{(m)}$ for all messages
$W_{1:M}$ if and only if $Q$ satisfies the matrix equation Eq. (31). -/
theorem exists_correctDecoder_iff (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M) :
    (∃ Dm : Matrix (Fin Lw) (StackedRow S ℓ) R, Q.IsCorrectDecoder m Dm) ↔
      Q.SatisfiesCorrectnessCondition m :=
  exists_congr fun Dm ↦ Q.isCorrectDecoder_iff_mul_stackedMatrix_eq m Dm

/-- Blockwise form of Eq. (31) (`arxiv.tex:474–481`):
$D_m Q_{1:S}^{(m)} = \mathrm{targetBlockMatrix}\ m$ holds if and only if
$D_m Q_{1:S}^{(m)}[m] = I_{L_w}$ and $D_m Q_{1:S}^{(m)}[k] = 0$ for all $k \neq m$. -/
theorem mul_stackedMatrix_eq_targetBlockMatrix_iff (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M)
    (Dm : Matrix (Fin Lw) (StackedRow S ℓ) R) :
    Dm * Q.stackedMatrix = targetBlockMatrix m ↔
      Dm * Q.stackedBlock m = 1 ∧ ∀ k : Fin M, k ≠ m → Dm * Q.stackedBlock k = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext r c
      have hrc := congr_fun (congr_fun h r) (m, c)
      simpa [Matrix.mul_apply, targetBlockMatrix_apply] using hrc
    · intro k hkm
      ext r c
      have hrc := congr_fun (congr_fun h r) (k, c)
      simpa [Matrix.mul_apply, targetBlockMatrix_apply, hkm] using hrc
  · rintro ⟨hm, hne⟩
    ext r ⟨k, c⟩
    by_cases hkm : k = m
    · subst hkm
      have hrc := congr_fun (congr_fun hm r) c
      simpa [Matrix.mul_apply, targetBlockMatrix_apply] using hrc
    · have hrc := congr_fun (congr_fun (hne k hkm) r) c
      simpa [Matrix.mul_apply, targetBlockMatrix_apply, hkm] using hrc

/-- If $D_m Q_{1:S}^{(m)} = \mathrm{targetBlockMatrix}\ m$, then for any message subset
$\mathcal{J} \subseteq [1:M]$ with $m \notin \mathcal{J}$, $D_m Q_{1:S}^{(m)}[\mathcal{J}] = 0$. -/
theorem mul_stackedSubmatrix_eq_zero_of_notMem (Q : LinearPIRQuery S M Lw ℓ R) (m : Fin M)
    (Dm : Matrix (Fin Lw) (StackedRow S ℓ) R) (hD : Dm * Q.stackedMatrix = targetBlockMatrix m)
    {J : Finset (Fin M)} (hmJ : m ∉ J) :
    Dm * Q.stackedSubmatrix J = 0 := by
  have hblocks := (Q.mul_stackedMatrix_eq_targetBlockMatrix_iff m Dm).mp hD
  ext r ⟨k, c⟩
  have hkm : k.1 ≠ m := fun h ↦ hmJ (h ▸ k.2)
  have hrc := congr_fun (congr_fun (hblocks.2 k.1 hkm) r) c
  simpa [Matrix.mul_apply] using hrc

end LinearPIRQuery

end Correctness

/-! ### Rank-Splitting Consequences of Linear Correctness -/

namespace LinearPIRQuery

section FieldRank

variable {S M Lw : ℕ} {ℓ : Fin S → ℕ} {K : Type*}

/-- Reindexing equivalence between the single-message block $Q_{1:S}^{(m)}[m]$ and the singleton
submatrix $Q_{1:S}^{(m)}[\{m\}]$. -/
@[expose]
def singletonColEquiv (m : Fin M) (Lw : ℕ) :
    SubsetCol ({m} : Finset (Fin M)) Lw ≃ Fin Lw where
  toFun kc := kc.2
  invFun c := (⟨m, Finset.mem_singleton_self m⟩, c)
  left_inv := by
    rintro ⟨⟨k, hk⟩, c⟩
    have hkm : k = m := Finset.mem_singleton.mp hk
    subst hkm
    rfl
  right_inv _ := rfl

@[simp]
theorem stackedSubmatrix_singleton_eq_submatrix (Q : LinearPIRQuery S M Lw ℓ K) (m : Fin M) :
    Q.stackedSubmatrix ({m} : Finset (Fin M)) =
      (Q.stackedBlock m).submatrix (Equiv.refl _) (singletonColEquiv m Lw) := by
  ext ⟨j, r⟩ ⟨⟨k, hk⟩, c⟩
  have hkm : k = m := Finset.mem_singleton.mp hk
  subst hkm
  rfl

variable [Field K]

/-- Under the correctness condition of Theorem 1, $\mathrm{rank}\ Q_{1:S}^{(m)}[m] = L_w$. -/
theorem rank_stackedBlock_eq_of_satisfiesCorrectnessCondition (Q : LinearPIRQuery S M Lw ℓ K)
    {m : Fin M} (hcorr : Q.SatisfiesCorrectnessCondition m) :
    (Q.stackedBlock m).rank = Lw := by
  rcases hcorr with ⟨Dm, hD⟩
  have hm : Dm * Q.stackedBlock m = 1 :=
    ((Q.mul_stackedMatrix_eq_targetBlockMatrix_iff m Dm).mp hD).1
  apply le_antisymm
  · simpa using (Q.stackedBlock m).rank_le_card_width
  · calc Lw = Fintype.card (Fin Lw) := (Fintype.card_fin Lw).symm
      _ = (1 : Matrix (Fin Lw) (Fin Lw) K).rank := Matrix.rank_one.symm
      _ = (Dm * Q.stackedBlock m).rank := by rw [hm]
      _ ≤ (Q.stackedBlock m).rank := Matrix.rank_mul_le_right Dm (Q.stackedBlock m)

/-- Under the correctness condition of Theorem 1, $\mathrm{rank}\ Q_{1:S}^{(m)}[\{m\}] = L_w$. -/
theorem rank_stackedSubmatrix_singleton_eq (Q : LinearPIRQuery S M Lw ℓ K)
    {m : Fin M} (hcorr : Q.SatisfiesCorrectnessCondition m) :
    (Q.stackedSubmatrix ({m} : Finset (Fin M))).rank = Lw := by
  rw [stackedSubmatrix_singleton_eq_submatrix,
    (Q.stackedBlock m).rank_submatrix (Equiv.refl _) (singletonColEquiv m Lw),
    Q.rank_stackedBlock_eq_of_satisfiesCorrectnessCondition hcorr]

/-- Under the correctness condition of Theorem 1, adding the desired message $m$ to any disjoint
message set $\mathcal{J} \subseteq [1:M] \setminus \{m\}$ increases the rank of the stacked query
submatrix by exactly $L_w$:
$\mathrm{rank}\ Q_{1:S}^{(m)}[\{m\} \cup \mathcal{J}] = L_w +
\mathrm{rank}\ Q_{1:S}^{(m)}[\mathcal{J}]$. -/
theorem rank_stackedSubmatrix_insert_eq_add (Q : LinearPIRQuery S M Lw ℓ K)
    {m : Fin M} (hcorr : Q.SatisfiesCorrectnessCondition m) {J : Finset (Fin M)} (hmJ : m ∉ J) :
    (Q.stackedSubmatrix (insert m J)).rank = Lw + (Q.stackedSubmatrix J).rank := by
  rcases hcorr with ⟨Dm, hD⟩
  have hblocks := (Q.mul_stackedMatrix_eq_targetBlockMatrix_iff m Dm).mp hD
  have hDm_m : Dm * Q.stackedBlock m = 1 := hblocks.1
  have hDm_J : Dm * Q.stackedSubmatrix J = 0 :=
    Q.mul_stackedSubmatrix_eq_zero_of_notMem m Dm hD hmJ
  let A := Q.stackedSubmatrix (insert m J)
  let B := Q.stackedBlock m
  let C := Q.stackedSubmatrix J
  let V := StackedRow S ℓ → K
  let fA := A.mulVecLin
  let fB := B.mulVecLin
  let fC := C.mulVecLin
  let fD := Dm.mulVecLin
  have hcomp_B : fD.comp fB = LinearMap.id := by
    rw [← mulVecLin_mul, hDm_m, mulVecLin_one]
  have hcomp_C : fD.comp fC = 0 := by
    rw [← mulVecLin_mul, hDm_J, mulVecLin_zero]
  have hrange_A : LinearMap.range fA = LinearMap.range fB ⊔ LinearMap.range fC := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_sup]
    constructor
    · rintro ⟨v, rfl⟩
      let vm : Fin Lw → K := fun c ↦ v (⟨m, Finset.mem_insert_self m J⟩, c)
      let vJ : SubsetCol J Lw → K := fun ⟨⟨k, hk⟩, c⟩ ↦
        v (⟨k, Finset.mem_insert_of_mem hk⟩, c)
      refine ⟨fB vm, ⟨vm, rfl⟩, fC vJ, ⟨vJ, rfl⟩, ?_⟩
      ext ⟨j, r⟩
      change (fB vm) ⟨j, r⟩ + (fC vJ) ⟨j, r⟩ = (fA v) ⟨j, r⟩
      let g : {k // k ∈ insert m J} → K := fun k ↦
        ∑ c : Fin Lw, Q.block j k.1 r c * v (k, c)
      have hA_eq : (fA v) ⟨j, r⟩ = ∑ k : {k // k ∈ insert m J}, g k := by
        change ∑ kc : SubsetCol (insert m J) Lw, A ⟨j, r⟩ kc * v kc = _
        rw [Fintype.sum_prod_type]
        rfl
      have hB_eq : (fB vm) ⟨j, r⟩ = g ⟨m, Finset.mem_insert_self m J⟩ := by
        change ∑ c : Fin Lw, B ⟨j, r⟩ c * vm c = _
        rfl
      have hC_eq : (fC vJ) ⟨j, r⟩ =
          ∑ k : {k // k ∈ J}, g ⟨k.1, Finset.mem_insert_of_mem k.2⟩ := by
        change ∑ kc : SubsetCol J Lw, C ⟨j, r⟩ kc * vJ kc = _
        rw [Fintype.sum_prod_type]
        rfl
      rw [hA_eq, hB_eq, hC_eq]
      symm
      rw [Finset.univ_eq_attach, Finset.attach_insert, Finset.sum_insert]
      · congr 1
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)),
          Finset.univ_eq_attach]
      · intro hmem
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨⟨k, hk⟩, _, hEq⟩
        exact hmJ (Subtype.mk.inj hEq ▸ hk)
    · rintro ⟨_, ⟨vm, rfl⟩, _, ⟨vJ, rfl⟩, rfl⟩
      let v : SubsetCol (insert m J) Lw → K := fun ⟨⟨k, hk⟩, c⟩ ↦
        if hkm : k = m then vm c
        else vJ (⟨k, (Finset.mem_insert.mp hk).resolve_left hkm⟩, c)
      refine ⟨v, ?_⟩
      ext ⟨j, r⟩
      change (fA v) ⟨j, r⟩ = (fB vm) ⟨j, r⟩ + (fC vJ) ⟨j, r⟩
      let g : {k // k ∈ insert m J} → K := fun k ↦
        ∑ c : Fin Lw, Q.block j k.1 r c * v (k, c)
      have hA_eq : (fA v) ⟨j, r⟩ = ∑ k : {k // k ∈ insert m J}, g k := by
        change ∑ kc : SubsetCol (insert m J) Lw, A ⟨j, r⟩ kc * v kc = _
        rw [Fintype.sum_prod_type]
        rfl
      rw [hA_eq, Finset.univ_eq_attach, Finset.attach_insert, Finset.sum_insert]
      · congr 1
        · change ∑ c : Fin Lw, Q.block j m r c * v (⟨m, Finset.mem_insert_self m J⟩, c) =
            ∑ c : Fin Lw, Q.stackedBlock m ⟨j, r⟩ c * vm c
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp [v]
        · rw [Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))]
          change ∑ k ∈ J.attach,
              (∑ c : Fin Lw, Q.block j k.1 r c *
                v (⟨k.1, Finset.mem_insert_of_mem k.2⟩, c)) =
            ∑ kc : SubsetCol J Lw, C ⟨j, r⟩ kc * vJ kc
          rw [Fintype.sum_prod_type, Finset.univ_eq_attach]
          refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦
            Finset.sum_congr rfl fun c _ ↦ ?_
          have hkm : k ≠ m := fun h ↦ hmJ (h ▸ hk)
          simp [C, v, hkm]
      · intro hmem
        rw [Finset.mem_image] at hmem
        rcases hmem with ⟨⟨k, hk⟩, _, hEq⟩
        exact hmJ (Subtype.mk.inj hEq ▸ hk)
  have hdisj : Disjoint (LinearMap.range fB) (LinearMap.range fC) := by
    rw [Submodule.disjoint_def]
    rintro y ⟨vm, rfl⟩ ⟨vJ, hyC⟩
    have h1 : fD (fB vm) = vm := congr_fun (congr_arg DFunLike.coe hcomp_B) vm
    have h2 : fD (fC vJ) = 0 := congr_fun (congr_arg DFunLike.coe hcomp_C) vJ
    have hvm : vm = 0 := by rw [← h1, ← hyC, h2]
    simp [hvm]
  have hfin : Module.finrank K (LinearMap.range fB ⊔ LinearMap.range fC : Submodule K V) +
      Module.finrank K (LinearMap.range fB ⊓ LinearMap.range fC : Submodule K V) =
      Module.finrank K (LinearMap.range fB) + Module.finrank K (LinearMap.range fC) :=
    Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range fB) (LinearMap.range fC)
  have hbot : Module.finrank K (LinearMap.range fB ⊓ LinearMap.range fC : Submodule K V) = 0 := by
    rw [hdisj.eq_bot, finrank_bot]
  have hsup : Module.finrank K (LinearMap.range fB ⊔ LinearMap.range fC : Submodule K V) =
      Module.finrank K (LinearMap.range fB) + Module.finrank K (LinearMap.range fC) := by
    omega
  have hB_rank : Module.finrank K (LinearMap.range fB) = Lw :=
    Q.rank_stackedBlock_eq_of_satisfiesCorrectnessCondition ⟨Dm, hD⟩
  have hC_rank : Module.finrank K (LinearMap.range fC) = (Q.stackedSubmatrix J).rank := rfl
  change Module.finrank K (LinearMap.range fA) = Lw + (Q.stackedSubmatrix J).rank
  rw [hrange_A, hsup, hB_rank, hC_rank]

end FieldRank

end LinearPIRQuery

end Papers.arxiv_2511_06003
