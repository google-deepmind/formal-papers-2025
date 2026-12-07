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

public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2511_06003.Capacity
public import Papers.arxiv_2511_06003.Defs
public import Papers.arxiv_2511_06003.Privacy

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Representative Adversarial PIR Schemes and Capacity Confirmation (Sections 4 and 6)

This module formalizes **Section 4 (Related Work / Representative Adversarial PIR Schemes)** and
**Section 6 (Confirmation)** of Miki and Matsushima, *"Necessary and Sufficient Conditions for
Capacity-Achieving Private Information Retrieval with Adversarial Servers"* (`arXiv:2511.06003v4`):

* **Sections 4.1–4.3 & Section 6.1 — Sun's Colluding/Robust PIR and Banawan's Byzantine PIR**:
  - `sunBlockRowCount` and `sum_sunBlockRowCount_mul_sub_eq`: the combinatorial query block row
    counts $\binom{M}{j} T^{M-j} (S-T)^{j-1}$ of Eq. (12) (`arxiv.tex:209–210`) sum to
    $\frac{S^M - T^M}{S - T}$.
  - `sunColludingDownloadRate_eq_colludingCapacity`, `sunRobustDownloadRate_eq_robustCapacity`,
    and `banawanByzantineDownloadRate_eq_byzantineCapacity`: Sun's colluding/robust PIR and
    Banawan's Byzantine PIR achieve $\mathcal{C}_{\mathrm{Col}}(S, T, M)$,
    $\mathcal{C}_{\mathrm{Rob}}(S, M)$, and $\mathcal{C}_{\mathrm{Byz}}(S, B, M)$.
  - `sunEncodedQuery`: block-diagonal right-encoding construction Eq. (14) (`arxiv.tex:225–236`)
    $Q_i^{(m)}[k] = \mathcal{M}_i^{(m)}[k] \mathbf{e}_k$.
  - `sunEncodedQuery_satisfiesCorrectnessCondition`: confirmation of Theorem 1 correctness
    (Eq. (15), `arxiv.tex:240–246`; Section 6.1, `arxiv.tex:1008, 1022–1023`) when
    $\mathbf{e}_m$ is full-rank.
  - `rank_sunEncodedQuery_serverSubmatrix_singleton_eq`,
    `rank_sunEncodedQuery_subsetSubmatrix_singleton_eq`,
    `rank_sunEncodedQuery_stackedSubmatrix_singleton_eq`, and
    `sunEncodedQuery_singleton_rank_additivity_iff`: confirmation that full-rank $\mathbf{e}_m$
    preserves single-server, $S$-subset, and stacked query ranks on $\{m\}$ (Section 6.1,
    `arxiv.tex:1015–1016, 1026–1027`).
  - `rank_stackedSubmatrix_eq_rank_subsetSubmatrix_of_mds_reconstruction`,
    `satisfiesUniformColludingInterferenceRankCondition_of_mds_reconstruction`,
    `sunMDS_exists_reconstruction_of_leftInverse`, `sunMDS_exists_reconstruction_of_isUnit_det`,
    and `sunMDS_subset_satisfiesCorrectnessCondition`: confirmation that MDS encoding with an
    invertible $T$-subset submatrix yields explicit linear reconstruction
    $Q_{1:N}[\bar{m}] = A Q_{\mathcal{T}}[\bar{m}]$, rank equality `arxiv.tex:868, 1019`, and
    $S$-subset erasure-correction correctness (Section 6.1, `arxiv.tex:1017–1030`).

* **Sections 4.4–4.5 & Section 6.2 — Wang's Colluding, Robust, and Byzantine PIR**:
  - `wangQuery` and `wangQueryRestrict`: concrete Vandermonde linear PIR query scheme
    Eq. (23) (Section 4.4, `arxiv.tex:307–328`; Section 4.5, `arxiv.tex:416–438`) and its
    restriction to any $(T + L_w)$-server subset.
  - `wangQuery_stackedResponse_eq_vandermonde_mulVec`: response transformation Eq. (26)
    (Section 4.4, `arxiv.tex:360–384`) expressing
    $X_{1:S}^{(m)} = V(z) (\beta^\top, W_m^\top)^\top$.
  - `wangQuery_satisfiesCorrectnessCondition` and `wangQuery_subset_satisfiesCorrectnessCondition`:
    confirmation of Theorem 1 correctness via Vandermonde inversion Eq. (27) on both
    $S = T + L_w$ servers and any $(T + L_w)$-server subset $\kappa$ of $N = S + \mu$ servers
    (Section 4.4, `arxiv.tex:388–410`; Section 4.5, `arxiv.tex:416–438`; Section 6.2,
    `arxiv.tex:1034, 1060`).
  - `card_feasibleFactors_wangQuery_eq_one`, `card_feasibleFactors_wangQuery_eq`,
    `card_feasibleFactorsSingle_wangQuery_eq_pow`, `card_feasibleFactorsSingle_wangQuery_eq`, and
    `singleQueryProb_wangQuery_eq_inv_pow`: confirmation of Theorem 4 Colluding Privacy and
    Theorem 2 Robust/Byzantine Privacy, plus exact uniform per-server marginal probability
    $\mathrm{Pr}\{\mathcal{Q}_j^{(m)} = q_j\} = |K|^{-M L_w}$ (Section 6.2,
    `arxiv.tex:1035–1061`).
  - `not_satisfiesColludingCapacityRankCondition_wangQuery_zero` and
    `not_satisfiesAdversarialCapacityRankCondition_wangQuery_zero`: confirmation that Wang's
    colluding and robust/Byzantine schemes fail Theorem 5 / Theorem 3 capacity rank conditions
    (`arxiv.tex:684–687, 867`) on $\mathcal{I} = \{m\}$ at $r = 0$ (Section 6.2,
    `arxiv.tex:1044–1048, 1060–1061`).
  - **Simultaneous $T$-Row Cancellation, Disproof of `≥ S - 1` Nonzero Rows, & Sharp Bound**
    (Section 6.2, `arxiv.tex:1045–1047`):
    `wangQuery_serverSubmatrix_eq_zero_on_subset_of_cancelRandom` proves that for any $T$-server
    subset $\mathcal{T}$ (even when $z_j \ne 0$ for all $j \in \mathcal{T}$), the valid random
    realization $\mathbf{r}^*[m] = -(V_{\mathcal{T}}[1:T])^{-1} V_{\mathcal{T}}[T+1:S]$ makes
    $Q_j^{(m)}[m] = 0$ for all $j \in \mathcal{T}$ simultaneously;
    `disproof_wang_sum_rank_ge_sub_one` disproves Section 6.2's universal claim that
    $\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[m] \ge S - 1$ for every $T \ge 2$ and $S > T$; while
    `le_sum_rank_wangQuery_serverSubmatrix_singleton` proves the sharp realization-uniform bound
    $\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[\{m\}] \ge S - T$.
  - `wangDownloadRate`, `wangDownloadRate_eq_div`, `wangDownloadRate_lt_colludingCapacity`,
    `wangExactDownloadRate`, `wangExactDownloadRate_eq_div`, `wangExactDownloadRate_two_one`,
    `wangExactDownloadRate_lt_colludingCapacity`, and `wangDownloadRate_lt_wangExactDownloadRate`:
    formalization of Wang's stated download rate equation (`arxiv.tex:1057`) and the exact
    expected download rate obtained by linearity of expectation from the uniform per-server
    zero-query probability $S^{-M(S-T)}$ (Section 6.2, `arxiv.tex:1050–1059`), proving strict
    discrepancy (`wangDownloadRate < wangExactDownloadRate`) whenever $T \ge 1, S > T, M \ge 1$,
    equality with $\mathcal{C}_{\mathrm{Rob}}(2, M)$ at $(S, T) = (2, 1)$, and strict
    sub-optimality whenever $T \ge 2$ or $S - T \ge 2$.
-/

public section

namespace Papers.arxiv_2511_06003

open Matrix
open scoped BigOperators

/-! ## Sections 4.1–4.3 & Section 6.1: Sun's Colluding/Robust PIR and Banawan's Byzantine PIR -/

section SunAndBanawanPIR

/-- Number of query row vectors $\binom{M}{j} T^{M-j} (S-T)^{j-1}$ in block
$\mathcal{M}_{i, j}^{(m)}[k]$ of Sun's colluding PIR scheme for level $j \in [1:M]$
(Section 4.1, lines 209–211, Eq. (12)). -/
@[expose]
def sunBlockRowCount (S T M j : ℕ) : ℕ :=
  Nat.choose M j * T ^ (M - j) * (S - T) ^ (j - 1)

/-- Binomial identity for the total per-server query row count in Sun's colluding PIR scheme
(Section 4.1, lines 202 and 209–211):
$$\left(\sum_{j=1}^M \binom{M}{j} T^{M-j} (S - T)^{j-1}\right) (S - T) = S^M - T^M$$
whenever $T \le S$. -/
theorem sum_sunBlockRowCount_mul_sub_eq
    {S T M : ℕ} (hTS : T ≤ S) :
    (∑ j ∈ Finset.Icc 1 M, sunBlockRowCount S T M j) * (S - T) = S ^ M - T ^ M := by
  rw [Finset.sum_mul]
  have hterm :
      (∑ j ∈ Finset.Icc 1 M, sunBlockRowCount S T M j * (S - T)) =
        ∑ j ∈ Finset.Icc 1 M, (S - T) ^ j * T ^ (M - j) * Nat.choose M j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    unfold sunBlockRowCount
    have hpow : (S - T) ^ (j - 1) * (S - T) = (S - T) ^ j := by
      rw [← pow_succ, Nat.sub_add_cancel hj1]
    calc Nat.choose M j * T ^ (M - j) * (S - T) ^ (j - 1) * (S - T)
        = Nat.choose M j * T ^ (M - j) * ((S - T) ^ (j - 1) * (S - T)) := by ring
      _ = Nat.choose M j * T ^ (M - j) * (S - T) ^ j := by rw [hpow]
      _ = (S - T) ^ j * T ^ (M - j) * Nat.choose M j := by ring
  rw [hterm]
  have hbinom := add_pow (S - T) T M
  rw [Nat.sub_add_cancel hTS] at hbinom
  have hrange : Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hnotMem : (0 : ℕ) ∉ Finset.Icc 1 M := by simp
  rw [hrange, Finset.sum_insert hnotMem] at hbinom
  simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Nat.cast_id, one_mul,
    mul_one] at hbinom
  rw [hbinom, Nat.add_sub_cancel_left]

/-- Per-server query row count $\frac{S^M - T^M}{S - T}$ in Sun's colluding PIR scheme for $n = 1$
(Section 4.1, `arxiv.tex:202`, where the paper's typographical $\frac{S^M - T}{S - T}$ corresponds
to $\sum_{j=1}^M \binom{M}{j} T^{M-j}(S-T)^{j-1} = \frac{S^M - T^M}{S - T}$). -/
@[expose]
noncomputable def sunPerServerRowCount (S T M : ℕ) : ℝ :=
  ((S : ℝ) ^ M - (T : ℝ) ^ M) / ((S : ℝ) - (T : ℝ))

/-- Sun's colluding PIR download rate equals the colluding PIR capacity
$\mathcal{C}_{\mathrm{Col}}(S, T, M) = \frac{1 - T/S}{1 - (T/S)^M}$
(Section 4.1, `arxiv.tex:200–203` & Section 6.1, `arxiv.tex:1007`). -/
theorem sunColludingDownloadRate_eq_colludingCapacity
    {S T M : ℕ} (hTS : T < S) (hM : 1 ≤ M) :
    downloadRate ((S : ℝ) ^ M) (fun _ : Fin S ↦ sunPerServerRowCount S T M) =
      colludingCapacity S T M := by
  have hS_ne : S ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hTS)
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne
  have hsub_ne : (S : ℝ) - (T : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hTS))
  have hpow : (S : ℝ) ^ M = (S : ℝ) * (S : ℝ) ^ (M - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, pow_succ']
  rw [downloadRate_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    sunPerServerRowCount, colludingCapacity_eq_pow_div hS_ne hM, hpow]
  field_simp

/-- Sun's non-colluding robust PIR download rate ($T = 1$, $S$ responsive servers used for
decoding) equals the robust PIR capacity $\mathcal{C}_{\mathrm{Rob}}(S, M)$
(Section 4.2, `arxiv.tex:277–280` & Section 6.1, `arxiv.tex:1021`). -/
theorem sunRobustDownloadRate_eq_robustCapacity
    {S M : ℕ} (hS : 1 < S) (hM : 1 ≤ M) :
    downloadRate ((S : ℝ) ^ M) (fun _ : Fin S ↦ sunPerServerRowCount S 1 M) =
      robustCapacity S M := by
  rw [sunColludingDownloadRate_eq_colludingCapacity hS hM, colludingCapacity_one]

/-- Banawan's non-colluding Byzantine PIR download rate ($T = 1$ across $S + 2B$ servers, each
returning $\frac{S^M - 1}{S - 1}$ symbols) equals the Byzantine PIR capacity
$\mathcal{C}_{\mathrm{Byz}}(S, B, M) = \frac{S}{S + 2B} \frac{1 - 1/S}{1 - (1/S)^M}$
(Section 4.3, `arxiv.tex:282–294`). -/
theorem banawanByzantineDownloadRate_eq_byzantineCapacity
    {S B M : ℕ} (hS : 1 < S) (hM : 1 ≤ M) :
    downloadRate ((S : ℝ) ^ M) (fun _ : Fin (S + 2 * B) ↦ sunPerServerRowCount S 1 M) =
      byzantineCapacity S B M := by
  have hS_pos : 0 < S := by omega
  have hrel := (byzantineRate_le_of_uniform_server_entropy (B := B) (Lw := S ^ M)
    (H₀ := sunPerServerRowCount S 1 M) hS_pos
    (by
      rw [Nat.cast_pow, sunRobustDownloadRate_eq_robustCapacity hS hM])).1
  rw [Nat.cast_pow] at hrel
  rw [hrel, sunRobustDownloadRate_eq_robustCapacity hS hM, byzantineCapacity_def]

/-! ### Algebraic Confirmation of Sun's Scheme (Section 4.1 & Section 6.1) -/

variable {N M Lw : ℕ} {ℓ : Fin N → ℕ} {K : Type*} [CommRing K]

/-- **Sun's Block-Diagonal Right-Encoded Query Construction (Section 4.1, Eq. (14),
`arxiv.tex:225–237`)**:
Given base query blocks $\mathcal{M}_1^{(m)}, \dots, \mathcal{M}_N^{(m)}$ and $L_w \times L_w$
per-message encoding matrices $\mathbf{e}_1, \dots, \mathbf{e}_M$, the encoded query sends
$Q_j^{(m)}[k] = \mathcal{M}_j^{(m)}[k] \mathbf{e}_k$ to server $j$ for message $k$. -/
@[expose]
def sunEncodedQuery
    (𝓜 : LinearPIRQuery N M Lw ℓ K)
    (e : Fin M → Matrix (Fin Lw) (Fin Lw) K) :
    LinearPIRQuery N M Lw ℓ K where
  block j k := 𝓜.block j k * e k

@[simp]
theorem sunEncodedQuery_block
    (𝓜 : LinearPIRQuery N M Lw ℓ K)
    (e : Fin M → Matrix (Fin Lw) (Fin Lw) K) (j : Fin N) (k : Fin M) :
    (sunEncodedQuery 𝓜 e).block j k = 𝓜.block j k * e k := rfl

/-- The stacked single-message block of `sunEncodedQuery 𝓜 e` for message $k$ factors as
$\mathcal{M}_{1:N}[k] \cdot \mathbf{e}_k$. -/
theorem sunEncodedQuery_stackedBlock
    (𝓜 : LinearPIRQuery N M Lw ℓ K)
    (e : Fin M → Matrix (Fin Lw) (Fin Lw) K) (k : Fin M) :
    (sunEncodedQuery 𝓜 e).stackedBlock k = 𝓜.stackedBlock k * e k := by
  ext ⟨j, r⟩ c
  simp [LinearPIRQuery.stackedBlock_apply, Matrix.mul_apply]

/-- The subset single-message block of `sunEncodedQuery 𝓜 e` for server subset $\kappa$ and
message $k$ factors as $\mathcal{M}_{\kappa}[k] \cdot \mathbf{e}_k$. -/
theorem sunEncodedQuery_subsetBlock
    (𝓜 : LinearPIRQuery N M Lw ℓ K)
    (e : Fin M → Matrix (Fin Lw) (Fin Lw) K) (κ : Finset (Fin N)) (k : Fin M) :
    (sunEncodedQuery 𝓜 e).subsetBlock κ k = 𝓜.subsetBlock κ k * e k := by
  ext ⟨j, r⟩ c
  simp [LinearPIRQuery.subsetBlock_apply, Matrix.mul_apply]

/-- **Sun's Correctness Confirmation (Section 4.1, Eq. (15), `arxiv.tex:240–246` & Section 6.1,
`arxiv.tex:1008, 1022–1023`)**:
If the base query $\mathcal{M}$ satisfies the Theorem 1 correctness condition for message $m$ and
the desired-message encoding matrix $\mathbf{e}_m$ is invertible (`IsUnit (e m).det`), then
`sunEncodedQuery 𝓜 e` satisfies the Theorem 1 correctness condition for message $m$. -/
theorem sunEncodedQuery_satisfiesCorrectnessCondition
    (𝓜 : LinearPIRQuery N M Lw ℓ K)
    (e : Fin M → Matrix (Fin Lw) (Fin Lw) K) (m : Fin M)
    (hcorr : 𝓜.SatisfiesCorrectnessCondition m) (hem : IsUnit (e m).det) :
    (sunEncodedQuery 𝓜 e).SatisfiesCorrectnessCondition m := by
  rcases hcorr with ⟨D₀, hD₀⟩
  have hblocks := (𝓜.mul_stackedMatrix_eq_targetBlockMatrix_iff m D₀).mp hD₀
  refine ⟨(e m)⁻¹ * D₀, ?_⟩
  rw [(sunEncodedQuery 𝓜 e).mul_stackedMatrix_eq_targetBlockMatrix_iff m ((e m)⁻¹ * D₀)]
  refine ⟨?_, fun k hkm ↦ ?_⟩
  · rw [sunEncodedQuery_stackedBlock, ← Matrix.mul_assoc, Matrix.mul_assoc (e m)⁻¹ D₀,
      hblocks.1, Matrix.mul_one, Matrix.nonsing_inv_mul _ hem]
  · rw [sunEncodedQuery_stackedBlock, ← Matrix.mul_assoc, Matrix.mul_assoc (e m)⁻¹ D₀,
      hblocks.2 k hkm, Matrix.mul_zero, Matrix.zero_mul]

omit [CommRing K] in
/-- Reindexing equivalence between the single-message block $Q_j[k]$ and the singleton submatrix
$Q_j[\{k\}]$. -/
theorem serverSubmatrix_singleton_eq_submatrix
    (Q : LinearPIRQuery N M Lw ℓ K) (j : Fin N) (k : Fin M) :
    Q.serverSubmatrix j ({k} : Finset (Fin M)) =
      (Q.block j k).submatrix (Equiv.refl _) (LinearPIRQuery.singletonColEquiv k Lw) := by
  ext r ⟨⟨k', hk'⟩, c⟩
  have hk : k' = k := Finset.mem_singleton.mp hk'
  subst hk
  rfl

omit [CommRing K] in
/-- Reindexing equivalence between the subset single-message block $Q_{\kappa}[k]$ and the
singleton submatrix $Q_{\kappa}[\{k\}]$. -/
theorem subsetSubmatrix_singleton_eq_submatrix
    (Q : LinearPIRQuery N M Lw ℓ K) (κ : Finset (Fin N)) (k : Fin M) :
    Q.subsetSubmatrix κ ({k} : Finset (Fin M)) =
      (Q.subsetBlock κ k).submatrix (Equiv.refl _) (LinearPIRQuery.singletonColEquiv k Lw) := by
  ext ⟨j, r⟩ ⟨⟨k', hk'⟩, c⟩
  have hk : k' = k := Finset.mem_singleton.mp hk'
  subst hk
  rfl

/-- **Sun's Full-Rank Encoding Preserves Single-Server Rank (Section 6.1, `arxiv.tex:1015–1016,
1026–1027`)**:
When $\mathbf{e}_k$ is invertible (`IsUnit (e k).det`), right-multiplying by $\mathbf{e}_k$
preserves the rank of $Q_j[\{k\}]$. -/
theorem rank_sunEncodedQuery_serverSubmatrix_singleton_eq
    (𝓜 : LinearPIRQuery N M Lw ℓ K)
    (e : Fin M → Matrix (Fin Lw) (Fin Lw) K) (j : Fin N) (k : Fin M)
    (hek : IsUnit (e k).det) :
    ((sunEncodedQuery 𝓜 e).serverSubmatrix j ({k} : Finset (Fin M))).rank =
      (𝓜.serverSubmatrix j ({k} : Finset (Fin M))).rank := by
  rw [serverSubmatrix_singleton_eq_submatrix, serverSubmatrix_singleton_eq_submatrix,
    Matrix.rank_submatrix, Matrix.rank_submatrix, sunEncodedQuery_block,
    Matrix.rank_mul_eq_left_of_isUnit_det (e k) (𝓜.block j k) hek]

/-- **Sun's Full-Rank Encoding Preserves Subset Rank (Section 6.1, `arxiv.tex:1026–1027`)**:
When $\mathbf{e}_k$ is invertible (`IsUnit (e k).det`), right-multiplying by $\mathbf{e}_k$
preserves the rank of $Q_{\kappa}[\{k\}]$. -/
theorem rank_sunEncodedQuery_subsetSubmatrix_singleton_eq
    (𝓜 : LinearPIRQuery N M Lw ℓ K)
    (e : Fin M → Matrix (Fin Lw) (Fin Lw) K) (κ : Finset (Fin N)) (k : Fin M)
    (hek : IsUnit (e k).det) :
    ((sunEncodedQuery 𝓜 e).subsetSubmatrix κ ({k} : Finset (Fin M))).rank =
      (𝓜.subsetSubmatrix κ ({k} : Finset (Fin M))).rank := by
  rw [subsetSubmatrix_singleton_eq_submatrix, subsetSubmatrix_singleton_eq_submatrix,
    Matrix.rank_submatrix, Matrix.rank_submatrix, sunEncodedQuery_subsetBlock,
    Matrix.rank_mul_eq_left_of_isUnit_det (e k) (𝓜.subsetBlock κ k) hek]

/-- **Sun's Full-Rank Encoding Preserves Stacked Rank (Section 6.1, `arxiv.tex:1015–1016`)**:
When $\mathbf{e}_k$ is invertible (`IsUnit (e k).det`), right-multiplying by $\mathbf{e}_k$
preserves the rank of $Q_{1:N}[\{k\}]$. -/
theorem rank_sunEncodedQuery_stackedSubmatrix_singleton_eq
    (𝓜 : LinearPIRQuery N M Lw ℓ K)
    (e : Fin M → Matrix (Fin Lw) (Fin Lw) K) (k : Fin M)
    (hek : IsUnit (e k).det) :
    ((sunEncodedQuery 𝓜 e).stackedSubmatrix ({k} : Finset (Fin M))).rank =
      (𝓜.stackedSubmatrix ({k} : Finset (Fin M))).rank := by
  rw [LinearPIRQuery.stackedSubmatrix_singleton_eq_submatrix,
    LinearPIRQuery.stackedSubmatrix_singleton_eq_submatrix,
    Matrix.rank_submatrix, Matrix.rank_submatrix, sunEncodedQuery_stackedBlock,
    Matrix.rank_mul_eq_left_of_isUnit_det (e k) (𝓜.stackedBlock k) hek]

/-- Consequently, when $\mathbf{e}_m$ is full-rank (`IsUnit (e m).det`), rank additivity on
$\mathcal{I} = \{m\}$ across any server subset $\kappa$ holds for `sunEncodedQuery 𝓜 e` if and
only if it holds for the base query $\mathcal{M}$ (Section 6.1, `arxiv.tex:1015–1016,
1026–1027`). -/
theorem sunEncodedQuery_singleton_rank_additivity_iff
    (𝓜 : LinearPIRQuery N M Lw ℓ K)
    (e : Fin M → Matrix (Fin Lw) (Fin Lw) K) (κ : Finset (Fin N)) (m : Fin M)
    (hem : IsUnit (e m).det) :
    ((sunEncodedQuery 𝓜 e).subsetSubmatrix κ ({m} : Finset (Fin M))).rank =
      (∑ j ∈ κ, ((sunEncodedQuery 𝓜 e).serverSubmatrix j ({m} : Finset (Fin M))).rank) ↔
      (𝓜.subsetSubmatrix κ ({m} : Finset (Fin M))).rank =
        ∑ j ∈ κ, (𝓜.serverSubmatrix j ({m} : Finset (Fin M))).rank := by
  rw [rank_sunEncodedQuery_subsetSubmatrix_singleton_eq 𝓜 e κ m hem]
  simp_rw [rank_sunEncodedQuery_serverSubmatrix_singleton_eq 𝓜 e _ m hem]

/-- **Sun's MDS Interference Reconstruction Implies Rank Equality (Section 6.1,
`arxiv.tex:1017–1020, 1028–1030`)**:
In Sun's scheme, for $k \in [1:M] \setminus \{m\}$, $\mathbf{e}_k$ is MDS-encoded by
$\mathcal{G}(S^M, T S^{M-1})$ (or $\mathcal{G}((S+U)S^{M-1}, S^{M-1})$ in robust PIR), so
"$Q_{\mathcal{T}}[\bar{m}]$ can represent $Q_{1:N}[\bar{m}]$" via a linear reconstruction matrix
$A$ satisfying $Q_{1:N}[\bar{m}] = A \cdot Q_{\mathcal{T}}[\bar{m}]$. Whenever such a
reconstruction matrix $A$ exists, $\mathrm{rank}\ Q_{1:N}[\bar{m}] =
\mathrm{rank}\ Q_{\mathcal{T}}[\bar{m}]$. -/
theorem rank_stackedSubmatrix_eq_rank_subsetSubmatrix_of_mds_reconstruction
    [StrongRankCondition K]
    (Q : LinearPIRQuery N M Lw ℓ K) (T_set : Finset (Fin N)) (I : Finset (Fin M))
    [Fintype (LinearPIRQuery.SubsetRow ℓ T_set)]
    (hrec : ∃ A : Matrix (LinearPIRQuery.StackedRow N ℓ)
      (LinearPIRQuery.SubsetRow ℓ T_set) K,
      Q.stackedSubmatrix I = A * Q.subsetSubmatrix T_set I) :
    (Q.stackedSubmatrix I).rank = (Q.subsetSubmatrix T_set I).rank := by
  rcases hrec with ⟨A, hA⟩
  apply le_antisymm
  · rw [hA]
    exact Matrix.rank_mul_le_right A (Q.subsetSubmatrix T_set I)
  · exact Q.rank_subsetSubmatrix_le_rank_stackedSubmatrix T_set I

/-- When MDS reconstruction $Q_{1:N}[\bar{m}] = A \cdot Q_{\mathcal{T}}[\bar{m}]$ holds for every
$T$-server subset $\mathcal{T} \subseteq [1:N]$, the query satisfies
`SatisfiesUniformColludingInterferenceRankCondition` (Section 6.1, `arxiv.tex:1018–1020`; see
`rank_stackedSubmatrix_eq_sup_of_mds_reconstruction` for the `max` condition, Theorem 5,
`arxiv.tex:868`). -/
theorem satisfiesUniformColludingInterferenceRankCondition_of_mds_reconstruction
    [StrongRankCondition K]
    {T : ℕ} (Q : LinearPIRQuery N M Lw ℓ K) (m : Fin M)
    (hrec : ∀ T_set : Finset (Fin N), T_set.card = T →
      ∃ A : Matrix (LinearPIRQuery.StackedRow N ℓ)
        (LinearPIRQuery.SubsetRow ℓ T_set) K,
        Q.stackedSubmatrix ({m}ᶜ) = A * Q.subsetSubmatrix T_set ({m}ᶜ)) :
    Q.SatisfiesUniformColludingInterferenceRankCondition T m := by
  intro T_set hT
  exact rank_stackedSubmatrix_eq_rank_subsetSubmatrix_of_mds_reconstruction
    Q T_set ({m}ᶜ) (hrec T_set hT)

/-- **Sun's MDS Matrix Reconstruction via Left Inverse (Sections 4.1–4.3 & Section 6.1,
`arxiv.tex:218–223, 272–278, 1017–1030`)**:
If $Q_{1:N}[\mathcal{I}] = G C$ factors through an MDS encoding matrix $G$ whose restriction
$G_{\mathcal{T}}$ to server subset $\mathcal{T}$ admits a left inverse $L$ ($L G_{\mathcal{T}} =
I$), then $A = G L$ reconstructs $Q_{1:N}[\mathcal{I}] = A Q_{\mathcal{T}}[\mathcal{I}]$ and hence
$\mathrm{rank}\ Q_{1:N}[\mathcal{I}] = \mathrm{rank}\ Q_{\mathcal{T}}[\mathcal{I}]$. -/
theorem sunMDS_exists_reconstruction_of_leftInverse
    [StrongRankCondition K]
    {α : Type*} [Fintype α] [DecidableEq α]
    (Q : LinearPIRQuery N M Lw ℓ K) (T_set : Finset (Fin N)) (I : Finset (Fin M))
    [Fintype (LinearPIRQuery.SubsetRow ℓ T_set)]
    (G : Matrix (LinearPIRQuery.StackedRow N ℓ) α K)
    (C : Matrix α (LinearPIRQuery.SubsetCol I Lw) K)
    (hfac : Q.stackedSubmatrix I = G * C)
    (L : Matrix α (LinearPIRQuery.SubsetRow ℓ T_set) K)
    (hL : L * G.submatrix (fun jr : LinearPIRQuery.SubsetRow ℓ T_set ↦ ⟨jr.1.1, jr.2⟩) id = 1) :
    (∃ A : Matrix (LinearPIRQuery.StackedRow N ℓ) (LinearPIRQuery.SubsetRow ℓ T_set) K,
      Q.stackedSubmatrix I = A * Q.subsetSubmatrix T_set I) ∧
      (Q.stackedSubmatrix I).rank = (Q.subsetSubmatrix T_set I).rank := by
  have hsub : Q.subsetSubmatrix T_set I =
      G.submatrix (fun jr : LinearPIRQuery.SubsetRow ℓ T_set ↦ ⟨jr.1.1, jr.2⟩) id * C := by
    rw [Q.subsetSubmatrix_eq_submatrix_stackedSubmatrix T_set I, hfac]
    ext jr kw
    simp [Matrix.submatrix_apply, Matrix.mul_apply]
  have hrec : ∃ A : Matrix (LinearPIRQuery.StackedRow N ℓ) (LinearPIRQuery.SubsetRow ℓ T_set) K,
      Q.stackedSubmatrix I = A * Q.subsetSubmatrix T_set I := by
    refine ⟨G * L, ?_⟩
    rw [hsub, hfac, Matrix.mul_assoc, ← Matrix.mul_assoc L, hL, Matrix.one_mul]
  exact ⟨hrec,
    rank_stackedSubmatrix_eq_rank_subsetSubmatrix_of_mds_reconstruction Q T_set I hrec⟩

/-- **Sun's MDS Matrix Reconstruction via Invertible Square Submatrix (Sections 4.1–4.3 &
Section 6.1, `arxiv.tex:218–223, 272–278, 1017–1030`)**:
When $Q_{1:N}[\mathcal{I}] = G C$ and the square restricted MDS submatrix $G_{\mathcal{T}}$
(indexed via $e : \alpha \simeq \mathrm{SubsetRow}\ \ell\ \mathcal{T}$) has unit determinant
`IsUnit G_T.det`, the inverse $G_{\mathcal{T}}^{-1}$ yields an explicit linear reconstruction
matrix $A$ with $Q_{1:N}[\mathcal{I}] = A Q_{\mathcal{T}}[\mathcal{I}]$ and
$\mathrm{rank}\ Q_{1:N}[\mathcal{I}] = \mathrm{rank}\ Q_{\mathcal{T}}[\mathcal{I}]$. -/
theorem sunMDS_exists_reconstruction_of_isUnit_det
    [StrongRankCondition K]
    {α : Type*} [Fintype α] [DecidableEq α]
    (Q : LinearPIRQuery N M Lw ℓ K) (T_set : Finset (Fin N)) (I : Finset (Fin M))
    [Fintype (LinearPIRQuery.SubsetRow ℓ T_set)]
    (G : Matrix (LinearPIRQuery.StackedRow N ℓ) α K)
    (C : Matrix α (LinearPIRQuery.SubsetCol I Lw) K)
    (hfac : Q.stackedSubmatrix I = G * C)
    (e : α ≃ LinearPIRQuery.SubsetRow ℓ T_set)
    (hdet : IsUnit (G.submatrix (fun a : α ↦ ⟨(e a).1.1, (e a).2⟩) id).det) :
    (∃ A : Matrix (LinearPIRQuery.StackedRow N ℓ) (LinearPIRQuery.SubsetRow ℓ T_set) K,
      Q.stackedSubmatrix I = A * Q.subsetSubmatrix T_set I) ∧
      (Q.stackedSubmatrix I).rank = (Q.subsetSubmatrix T_set I).rank := by
  let Gsq : Matrix α α K := G.submatrix (fun a : α ↦ ⟨(e a).1.1, (e a).2⟩) id
  let L : Matrix α (LinearPIRQuery.SubsetRow ℓ T_set) K := Gsq⁻¹.submatrix id e.symm
  refine sunMDS_exists_reconstruction_of_leftInverse Q T_set I G C hfac L ?_
  ext a b
  have hmul := congr_fun (congr_fun (Matrix.nonsing_inv_mul Gsq hdet) a) b
  simpa [L, Gsq, Matrix.mul_apply, Matrix.submatrix_apply, ← e.sum_comp] using hmul

/-- **Sun's Robust/Byzantine Subset Correctness Confirmation (Sections 4.2–4.3,
`arxiv.tex:272–293` & Section 6.1, `arxiv.tex:1022–1027`)**:
For any $S$-server subset $\kappa \subseteq [1:N]$ indexed by $e : \mathrm{Fin}\ S \simeq \kappa$,
if the restricted query $Q_{\kappa}$ factors as `sunEncodedQuery 𝓜_κ e_enc` with correct base
query $\mathcal{M}_{\kappa}$ and invertible $\mathbf{e}_m$, then $Q_{\kappa}$ satisfies Theorem 1
correctness for message $m$. -/
theorem sunMDS_subset_satisfiesCorrectnessCondition
    {S : ℕ} (Q : LinearPIRQuery N M Lw ℓ K) {κ : Finset (Fin N)} (e : Fin S ≃ κ)
    (𝓜_κ : LinearPIRQuery S M Lw (fun j ↦ ℓ (e j).1) K)
    (e_enc : Fin M → Matrix (Fin Lw) (Fin Lw) K) (m : Fin M)
    (hfac : (⟨fun j k ↦ Q.block (e j).1 k⟩ : LinearPIRQuery S M Lw (fun j ↦ ℓ (e j).1) K) =
      sunEncodedQuery 𝓜_κ e_enc)
    (hcorr : 𝓜_κ.SatisfiesCorrectnessCondition m) (hem : IsUnit (e_enc m).det) :
    (⟨fun j k ↦ Q.block (e j).1 k⟩ :
      LinearPIRQuery S M Lw (fun j ↦ ℓ (e j).1) K).SatisfiesCorrectnessCondition m := by
  rw [hfac]
  exact sunEncodedQuery_satisfiesCorrectnessCondition 𝓜_κ e_enc m hcorr hem

end SunAndBanawanPIR

/-! ## Sections 4.4–4.5 & Section 6.2: Wang's Colluding, Robust, and Byzantine PIR Schemes

In Wang's scheme (Section 4.4, `arxiv.tex:296–410`, Eqs. (23)–(27); Section 4.5,
`arxiv.tex:411–441`), let $T$ be the collusion threshold and $L_w = S - T$ be the message
sub-packetization length (so the decoding threshold is $S = T + L_w$, and queries are sent to $N$
servers where $N = S$ for colluding PIR, $N = S + U$ for robust PIR, and $N = S + 2B$ for
Byzantine PIR).

For distinct evaluation points $z : \mathrm{Fin}\ N \to K$ and random matrices
$r : \mathrm{Fin}\ M \to \mathrm{Matrix}\ (\mathrm{Fin}\ T)\ (\mathrm{Fin}\ L_w)\ K$, server $j$'s
query block for message $k \in \mathrm{Fin}\ M$ is the $1 \times L_w$ matrix:
- for $k \ne m$:
  $$Q_j^{(m)}[k]_{0, w} = \sum_{t=0}^{T-1} z_j^t \, \mathbf{r}[k]_{t, w},$$
- for $k = m$:
  $$Q_j^{(m)}[m]_{0, w} =
    \left(\sum_{t=0}^{T-1} z_j^t \, \mathbf{r}[m]_{t, w}\right) + z_j^{T + w}.$$ -/

section WangPIR

variable {N T Lw M : ℕ} {K : Type*} [CommRing K]

/-- The $N \times T$ lower-power Vandermonde matrix $V[1:T]_{j, t} = z_j^t$
(Section 4.4, Eq. (23), `arxiv.tex:321–326`). -/
@[expose]
def wangTopVandermonde (z : Fin N → K) (T : ℕ) : Matrix (Fin N) (Fin T) K :=
  Matrix.of fun j t ↦ (z j) ^ (t : ℕ)

/-- The $N \times L_w$ upper-power Vandermonde matrix $V[T+1:T+L_w]_{j, w} = z_j^{T+w}$
corresponding to the identity block $\mathbf{E}_{S-T}$ in $\mathcal{M}[m]$
(Section 4.4, `arxiv.tex:306–327`). -/
@[expose]
def wangBottomVandermonde (z : Fin N → K) (T Lw : ℕ) : Matrix (Fin N) (Fin Lw) K :=
  Matrix.of fun j w ↦ (z j) ^ (T + (w : ℕ))

/-- **Wang's Linear PIR Query Scheme (`wangQuery`, Section 4.4, `arxiv.tex:306–327`;
Section 4.5, `arxiv.tex:411–438`)**:
For $N$ servers ($N = T + L_w$ for colluding PIR, $N = T + L_w + \mu$ for robust/Byzantine PIR),
evaluation points $z : \mathrm{Fin}\ N \to K$, desired message index $m \in \mathrm{Fin}\ M$, and
random factor $r : \mathrm{Fin}\ M \to \mathrm{Matrix}\ (\mathrm{Fin}\ T)\ (\mathrm{Fin}\ L_w)\ K$,
each server $j$ receives a $1 \times L_w$ query block per message $k$. -/
@[expose]
def wangQuery
    (z : Fin N → K) (m : Fin M)
    (r : Fin M → Matrix (Fin T) (Fin Lw) K) :
    LinearPIRQuery N M Lw (fun _ ↦ 1) K where
  block j k := Matrix.of fun (_ : Fin 1) (w : Fin Lw) ↦
    (∑ t : Fin T, (z j) ^ (t : ℕ) * r k t w) +
      if k = m then (z j) ^ (T + (w : ℕ)) else 0

@[simp]
theorem wangQuery_block_apply
    (z : Fin N → K) (m : Fin M)
    (r : Fin M → Matrix (Fin T) (Fin Lw) K)
    (j : Fin N) (k : Fin M) (i : Fin 1) (w : Fin Lw) :
    (wangQuery z m r).block j k i w =
      (∑ t : Fin T, (z j) ^ (t : ℕ) * r k t w) +
        if k = m then (z j) ^ (T + (w : ℕ)) else 0 := rfl

/-- The random interference vector
$\beta = (\beta_1, \dots, \beta_T)^\top = \sum_{k \in [1:M]} \mathbf{r}[k] W_k$
in Wang's response transformation (Section 4.4, `arxiv.tex:360`). -/
@[expose]
def wangBeta
    (r : Fin M → Matrix (Fin T) (Fin Lw) K) (W : Fin M → Fin Lw → K) :
    Fin T → K :=
  ∑ k : Fin M, (r k *ᵥ W k)

/-- Combined vector $(\beta_1, \dots, \beta_T, w_{m, 1}, \dots, w_{m, S-T})^\top \in K^{T + L_w}$
in Eq. (26) and Eq. (27) (Section 4.4, `arxiv.tex:376–383, 393–400`). -/
@[expose]
def wangCombinedVector
    (m : Fin M) (r : Fin M → Matrix (Fin T) (Fin Lw) K) (W : Fin M → Fin Lw → K) :
    Fin (T + Lw) → K :=
  Fin.addCases (wangBeta r W) (W m)

/-- **Wang's Response Transformation (Section 4.4, Eq. (26), `arxiv.tex:360–384`)**:
For every server $j \in \mathrm{Fin}\ N$, server $j$'s response $X_j^{(m)}$ equals the $j$-th row
of the Vandermonde matrix multiplied by
$(\beta_1, \dots, \beta_T, w_{m, 1}, \dots, w_{m, L_w})^\top$:
$$X_j^{(m)} = \sum_{t=0}^{T-1} z_j^t \beta_t + \sum_{w=0}^{L_w-1} z_j^{T+w} W_{m, w}.$$ -/
theorem wangQuery_serverResponse_eq
    (z : Fin N → K) (m : Fin M)
    (r : Fin M → Matrix (Fin T) (Fin Lw) K) (W : Fin M → Fin Lw → K)
    (j : Fin N) (i : Fin 1) :
    (wangQuery z m r).serverResponse j W i =
      (∑ t : Fin T, (z j) ^ (t : ℕ) * wangBeta r W t) +
        ∑ w : Fin Lw, (z j) ^ (T + (w : ℕ)) * W m w := by
  rw [LinearPIRQuery.serverResponse_eq_sum_block_mulVec,
    Fintype.sum_apply i (fun k : Fin M ↦ (wangQuery z m r).block j k *ᵥ W k)]
  simp only [mulVec, dotProduct, wangQuery_block_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · calc (∑ k : Fin M, ∑ w : Fin Lw, (∑ t : Fin T, z j ^ (t : ℕ) * r k t w) * W k w)
        = ∑ k : Fin M, ∑ t : Fin T, ∑ w : Fin Lw, z j ^ (t : ℕ) * (r k t w * W k w) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = ∑ t : Fin T, ∑ k : Fin M, ∑ w : Fin Lw, z j ^ (t : ℕ) * (r k t w * W k w) :=
          Finset.sum_comm
      _ = ∑ t : Fin T, z j ^ (t : ℕ) * wangBeta r W t := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [wangBeta, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
  · rw [Finset.sum_eq_single m]
    · simp
    · intro k _ hkm
      simp [hkm]
    · intro hm
      exact (hm (Finset.mem_univ m)).elim

/-- Matrix form of **Eq. (26) (Section 4.4, `arxiv.tex:362–384`)** when $N = T + L_w$:
the $S$-server response vector $(X_1^{(m)}, \dots, X_S^{(m)})^\top$ equals
$\mathrm{vandermonde}(z) \cdot (\beta^\top, W_m^\top)^\top$. -/
theorem wangQuery_stackedResponse_eq_vandermonde_mulVec
    (z : Fin (T + Lw) → K) (m : Fin M)
    (r : Fin M → Matrix (Fin T) (Fin Lw) K) (W : Fin M → Fin Lw → K)
    (j : Fin (T + Lw)) (i : Fin 1) :
    (wangQuery z m r).stackedResponse W ⟨j, i⟩ =
      (Matrix.vandermonde z *ᵥ wangCombinedVector m r W) j := by
  rw [LinearPIRQuery.stackedResponse_mk, wangQuery_serverResponse_eq]
  simp only [mulVec, dotProduct, Matrix.vandermonde_apply, wangCombinedVector]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fin.addCases_left, Fin.val_castAdd]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Fin.addCases_right, Fin.val_natAdd]

/-- Equivalence between `StackedRow (T + Lw) (fun _ ↦ 1)` and `Fin (T + Lw)`. -/
@[expose]
def wangStackedRowEquiv (N : ℕ) :
    LinearPIRQuery.StackedRow N (fun _ ↦ 1) ≃ Fin N where
  toFun jr := jr.1
  invFun j := ⟨j, 0⟩
  left_inv := by
    rintro ⟨j, r⟩
    fin_cases r
    rfl
  right_inv _ := rfl

/-- The stacked single-message block $Q_{1:S}^{(m)}[k]$ of `wangQuery` reindexed to
$\mathrm{Fin}\ (T + L_w) \times \mathrm{Fin}\ L_w$ factors through $\mathrm{vandermonde}(z)$:
$$\mathrm{vandermonde}(z) \cdot
  \begin{pmatrix} \mathbf{r}[k] \\ \delta_{k, m} \mathbf{E}_{L_w} \end{pmatrix}.$$ -/
theorem wangQuery_stackedBlock_eq_vandermonde_mul
    (z : Fin (T + Lw) → K) (m : Fin M)
    (r : Fin M → Matrix (Fin T) (Fin Lw) K) (k : Fin M) :
    ((wangQuery z m r).stackedBlock k).submatrix (wangStackedRowEquiv (T + Lw)).symm id =
      Matrix.vandermonde z *
        Matrix.of (Fin.addCases (fun t w ↦ r k t w)
          (fun w₁ w₂ ↦ if k = m then (1 : Matrix (Fin Lw) (Fin Lw) K) w₁ w₂ else 0)) := by
  ext j w
  simp only [Matrix.submatrix_apply, wangStackedRowEquiv, Equiv.coe_fn_symm_mk, id_eq,
    LinearPIRQuery.stackedBlock_apply, wangQuery_block_apply, Matrix.mul_apply,
    Matrix.vandermonde_apply, Matrix.of_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Fin.addCases_left, Fin.val_castAdd]
  · by_cases hkm : k = m
    · subst hkm
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single w]
      · rw [Fin.addCases_right, Fin.val_natAdd, Matrix.one_apply_eq, mul_one]
      · intro w' _ hww'
        rw [Fin.addCases_right, Matrix.one_apply_ne hww', mul_zero]
      · intro hw
        exact (hw (Finset.mem_univ w)).elim
    · simp [hkm]

/-- Decoding matrix $D_m$ for Wang's scheme (Section 4.4, Eq. (27), `arxiv.tex:388–410`):
extracts the last $L_w = S - T$ rows of $(\mathrm{vandermonde}(z))^{-1}$. -/
noncomputable def wangDecoder
    (z : Fin (T + Lw) → K) :
    Matrix (Fin Lw) (LinearPIRQuery.StackedRow (T + Lw) (fun _ ↦ 1)) K :=
  Matrix.of fun (w : Fin Lw) (jr : LinearPIRQuery.StackedRow (T + Lw) (fun _ ↦ 1)) ↦
    (Matrix.vandermonde z)⁻¹ (Fin.natAdd T w) jr.1

/-- Query constructor $\psi_{\mathrm{Wang}}$ for Wang's scheme with parameters $(T, L_w, M)$ and
evaluation points $z : \mathrm{Fin}\ N \to K$. -/
@[expose]
def wangQueryConstructor (T Lw M : ℕ) (z : Fin N → K) :
    Fin M × (Fin M → Matrix (Fin T) (Fin Lw) K) →
      (Fin N → (Fin M → Matrix (Fin 1) (Fin Lw) K)) :=
  linearQueryConstructor (fun (m : Fin M) (r : Fin M → Matrix (Fin T) (Fin Lw) K) ↦
    wangQuery z m r)

@[simp]
theorem wangQueryConstructor_apply (T Lw M : ℕ) (z : Fin N → K)
    (mf : Fin M × (Fin M → Matrix (Fin T) (Fin Lw) K)) (j : Fin N) (k : Fin M) :
    wangQueryConstructor T Lw M z mf j k = (wangQuery z mf.1 mf.2).block j k := rfl

/-- The $T \times T$ Vandermonde submatrix $V_{\mathcal{T}}[1:T]$ on a $T$-element server subset
$\mathcal{T} \subseteq \mathrm{Fin}\ N$, indexed via $e : \mathrm{Fin}\ T \simeq \mathcal{T}$. -/
@[expose]
def wangSubsetTopVandermonde
    (z : Fin N → K) {T_set : Finset (Fin N)} (e : Fin T ≃ T_set) :
    Matrix (Fin T) (Fin T) K :=
  Matrix.vandermonde fun i : Fin T ↦ z (e i).1

/-- The $T \times L_w$ upper-power Vandermonde submatrix $V_{\mathcal{T}}[T+1:T+L_w]$ on a
$T$-element server subset $\mathcal{T} \subseteq \mathrm{Fin}\ N$, indexed via
$e : \mathrm{Fin}\ T \simeq \mathcal{T}$. -/
@[expose]
def wangSubsetBottomVandermonde
    (z : Fin N → K) (Lw : ℕ) {T_set : Finset (Fin N)} (e : Fin T ≃ T_set) :
    Matrix (Fin T) (Fin Lw) K :=
  Matrix.of fun (i : Fin T) (w : Fin Lw) ↦ (z (e i).1) ^ (T + (w : ℕ))

/-- Reindexing a colluding query realization
$q_{\mathcal{T}} : \mathcal{T} \to
(\mathrm{Fin}\ M \to \mathrm{Matrix}\ (\mathrm{Fin}\ 1)\ (\mathrm{Fin}\ L_w)\ K)$
along $e : \mathrm{Fin}\ T \simeq \mathcal{T}$ into an $M$-tuple of $T \times L_w$ matrices. -/
@[expose]
def wangReindexQueryRealization
    {T_set : Finset (Fin N)} (e : Fin T ≃ T_set)
    (qT : T_set → (Fin M → Matrix (Fin 1) (Fin Lw) K)) (k : Fin M) :
    Matrix (Fin T) (Fin Lw) K :=
  Matrix.of fun (i : Fin T) (w : Fin Lw) ↦ qT (e i) k 0 w

/-- Restriction of Wang's $N$-server query (`N = T + Lw + μ`, Section 4.5, `arxiv.tex:416–438`)
to any $(T + L_w)$-server subset $\kappa \subseteq \mathrm{Fin}\ N$ indexed by
$e : \mathrm{Fin}\ (T + L_w) \simeq \kappa$. -/
@[expose]
def wangQueryRestrict
    (z : Fin N → K) (m : Fin M) (r : Fin M → Matrix (Fin T) (Fin Lw) K)
    {κ : Finset (Fin N)} (e : Fin (T + Lw) ≃ κ) :
    LinearPIRQuery (T + Lw) M Lw (fun _ ↦ 1) K :=
  wangQuery (fun i ↦ z (e i).1) m r

theorem wangQueryRestrict_eq_wangQuery
    (z : Fin N → K) (m : Fin M) (r : Fin M → Matrix (Fin T) (Fin Lw) K)
    {κ : Finset (Fin N)} (e : Fin (T + Lw) ≃ κ) :
    wangQueryRestrict z m r e = wangQuery (fun i ↦ z (e i).1) m r := rfl

@[simp]
theorem wangQueryRestrict_block
    (z : Fin N → K) (m : Fin M) (r : Fin M → Matrix (Fin T) (Fin Lw) K)
    {κ : Finset (Fin N)} (e : Fin (T + Lw) ≃ κ) (i : Fin (T + Lw)) (k : Fin M) :
    (wangQueryRestrict z m r e).block i k = (wangQuery z m r).block (e i).1 k := rfl

end WangPIR

section WangPIRField

variable {N T Lw M : ℕ}

/-- **Wang's Correctness Confirmation (Section 4.4, Eq. (27), `arxiv.tex:388–410`;
Section 6.2, `arxiv.tex:1034`)**:
Whenever the evaluation points $z : \mathrm{Fin}\ (T + L_w) \to K$ over an integral domain / field
$K$ are distinct (`Function.Injective z`), the Vandermonde matrix is invertible and `wangDecoder z`
satisfies $D_m Q_{1:S}^{(m)} = E_m$, so `wangQuery z m r` satisfies the Theorem 1 correctness
condition for every random realization $r$. -/
theorem wangQuery_satisfiesCorrectnessCondition
    {K : Type*} [Field K]
    {z : Fin (T + Lw) → K} (hz : Function.Injective z)
    (m : Fin M) (r : Fin M → Matrix (Fin T) (Fin Lw) K) :
    (wangQuery z m r).SatisfiesCorrectnessCondition m := by
  have hdet_ne : (Matrix.vandermonde z).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr hz
  have hunit : IsUnit (Matrix.vandermonde z).det := isUnit_iff_ne_zero.mpr hdet_ne
  refine ⟨wangDecoder z, ?_⟩
  rw [(wangQuery z m r).mul_stackedMatrix_eq_targetBlockMatrix_iff m (wangDecoder z)]
  have hmul_block (k : Fin M) :
      wangDecoder z * (wangQuery z m r).stackedBlock k =
        if k = m then 1 else 0 := by
    let B : Matrix (Fin (T + Lw)) (Fin Lw) K :=
      Matrix.of (Fin.addCases (fun t w ↦ r k t w)
        (fun w₁ w₂ ↦ if k = m then (1 : Matrix (Fin Lw) (Fin Lw) K) w₁ w₂ else 0))
    have hblk := wangQuery_stackedBlock_eq_vandermonde_mul z m r k
    have hinv_mul :
        (Matrix.vandermonde z)⁻¹ *
          ((wangQuery z m r).stackedBlock k).submatrix
            (wangStackedRowEquiv (T + Lw)).symm id = B := by
      rw [hblk, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
    ext w₁ w₂
    have hentry := congr_fun (congr_fun hinv_mul (Fin.natAdd T w₁)) w₂
    have hLHS :
        ((Matrix.vandermonde z)⁻¹ *
          ((wangQuery z m r).stackedBlock k).submatrix (wangStackedRowEquiv (T + Lw)).symm id)
          (Fin.natAdd T w₁) w₂ =
        (wangDecoder z * (wangQuery z m r).stackedBlock k) w₁ w₂ := by
      simp only [Matrix.mul_apply, wangDecoder, Matrix.of_apply, Matrix.submatrix_apply,
        wangStackedRowEquiv, Equiv.coe_fn_symm_mk, id_eq]
      rw [← (wangStackedRowEquiv (T + Lw)).sum_comp]
      rfl
    rw [← hLHS, hentry]
    simp only [B, Matrix.of_apply, Fin.addCases_right]
    split_ifs <;> rfl
  refine ⟨?_, fun k hkm ↦ ?_⟩
  · simpa using hmul_block m
  · simpa [hkm] using hmul_block k

/-! ### Wang's Colluding Privacy Confirmation (Section 6.2, lines 1029–1036)

For any $T$-element subset $\mathcal{T} \subseteq \mathrm{Fin}\ N$ (`T_set.card = T`) and injective
evaluation points $z : \mathrm{Fin}\ N \to K$ over a field $K$, the $T \times T$ Vandermonde
submatrix $V_{\mathcal{T}}[1:T]$ is invertible. Consequently, for every desired message index
$m \in \mathrm{Fin}\ M$ and every colluding query realization
$q_{\mathcal{T}} : \mathcal{T} \to
(\mathrm{Fin}\ M \to \mathrm{Matrix}\ (\mathrm{Fin}\ 1)\ (\mathrm{Fin}\ L_w)\ K)$,
there is a **unique** random factor
$r : \mathrm{Fin}\ M \to \mathrm{Matrix}\ (\mathrm{Fin}\ T)\ (\mathrm{Fin}\ L_w)\ K$ such that
$\mathcal{Q}_{\mathcal{T}}^{(m)}(r) = q_{\mathcal{T}}$. Thus
$$|\{r \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}| = 1 =
  |\{r \mid \mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}}\}|$$
for all $m, m' \in [1:M]$, confirming Theorem 4 (and at $T = 1$, Theorem 2). -/

/-- When $z : \mathrm{Fin}\ N \to K$ is injective over a field $K$, the $T \times T$ Vandermonde
submatrix `wangSubsetTopVandermonde z e` has unit determinant and is invertible. -/
theorem isUnit_det_wangSubsetTopVandermonde
    {K : Type*} [Field K] {z : Fin N → K} (hz : Function.Injective z)
    {T_set : Finset (Fin N)} (e : Fin T ≃ T_set) :
    IsUnit (wangSubsetTopVandermonde z e).det := by
  rw [isUnit_iff_ne_zero, wangSubsetTopVandermonde, Matrix.det_vandermonde_ne_zero_iff]
  intro i₁ i₂ hEq
  exact e.injective (Subtype.ext (hz hEq))

/-- Explicit inverse map recovering the unique random factor
$r : \mathrm{Fin}\ M \to \mathrm{Matrix}\ (\mathrm{Fin}\ T)\ (\mathrm{Fin}\ L_w)\ K$ that produces
a colluding query realization $q_{\mathcal{T}}$ for desired message $m$:
$$\mathbf{r}[k] = (V_{\mathcal{T}}[1:T])^{-1} \left(\tilde{q}_{\mathcal{T}}[k] -
  \delta_{k, m} V_{\mathcal{T}}[T+1:T+L_w]\right).$$ -/
noncomputable def wangInverseRandomFactor
    {K : Type*} [Field K] (z : Fin N → K) (m : Fin M)
    {T_set : Finset (Fin N)} (e : Fin T ≃ T_set)
    (qT : T_set → (Fin M → Matrix (Fin 1) (Fin Lw) K)) (k : Fin M) :
    Matrix (Fin T) (Fin Lw) K :=
  (wangSubsetTopVandermonde z e)⁻¹ *
    (wangReindexQueryRealization e qT k -
      if k = m then wangSubsetBottomVandermonde z Lw e else 0)

/-- Bijection characterization for Wang's colluding queries:
`subsetQuery (wangQueryConstructor T Lw M z) m T_set r = qT` holds if and only if
$r = \mathrm{wangInverseRandomFactor}\ z\ m\ e\ q_{\mathcal{T}}$. -/
theorem subsetQuery_wangQuery_eq_iff
    {K : Type*} [Field K] {z : Fin N → K} (hz : Function.Injective z)
    (m : Fin M) {T_set : Finset (Fin N)} (e : Fin T ≃ T_set)
    (r : Fin M → Matrix (Fin T) (Fin Lw) K)
    (qT : T_set → (Fin M → Matrix (Fin 1) (Fin Lw) K)) :
    subsetQuery (wangQueryConstructor T Lw M z) m T_set r = qT ↔
      r = wangInverseRandomFactor z m e qT := by
  have hunit : IsUnit (wangSubsetTopVandermonde z e).det :=
    isUnit_det_wangSubsetTopVandermonde hz e
  have hrel :
      subsetQuery (wangQueryConstructor T Lw M z) m T_set r = qT ↔
        ∀ k : Fin M,
          wangSubsetTopVandermonde z e * r k +
            (if k = m then wangSubsetBottomVandermonde z Lw e else 0) =
            wangReindexQueryRealization e qT k := by
    constructor
    · intro hq k
      ext i w
      have hki := congr_fun (congr_fun (congr_fun (congr_fun hq (e i)) k) 0) w
      by_cases hkm : k = m <;>
        simpa [hkm, subsetQuery_apply, wangQueryConstructor, linearQueryConstructor_apply,
          wangSubsetTopVandermonde, wangSubsetBottomVandermonde, wangReindexQueryRealization,
          Matrix.mul_apply, Matrix.add_apply] using hki
    · intro hmat
      ext j k i w
      fin_cases i
      have hki := congr_fun (congr_fun (hmat k) (e.symm j)) w
      by_cases hkm : k = m <;>
        simpa [hkm, subsetQuery_apply, wangQueryConstructor, linearQueryConstructor_apply,
          wangSubsetTopVandermonde, wangSubsetBottomVandermonde, wangReindexQueryRealization,
          Matrix.mul_apply, Matrix.add_apply] using hki
  rw [hrel, funext_iff]
  refine forall_congr' fun k ↦ ?_
  constructor
  · intro hk
    have hsub :
        wangSubsetTopVandermonde z e * r k =
          wangReindexQueryRealization e qT k -
            (if k = m then wangSubsetBottomVandermonde z Lw e else 0) :=
      eq_sub_of_add_eq hk
    calc r k
        = (wangSubsetTopVandermonde z e)⁻¹ * (wangSubsetTopVandermonde z e * r k) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mul]
      _ = wangInverseRandomFactor z m e qT k := by
          rw [hsub, wangInverseRandomFactor]
  · intro hk
    rw [hk, wangInverseRandomFactor, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul, sub_add_cancel]

/-- **Wang's Colluding Privacy Fiber Count (Section 6.2, lines 1029–1036)**:
For every $T$-element server subset $\mathcal{T} \subseteq \mathrm{Fin}\ N$, desired index
$m \in \mathrm{Fin}\ M$, and query realization $q_{\mathcal{T}}$, the feasible random-factor set
has cardinality exactly $1$. -/
theorem card_feasibleFactors_wangQuery_eq_one
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {z : Fin N → K} (hz : Function.Injective z)
    (m : Fin M) {T_set : Finset (Fin N)} (hT : T_set.card = T)
    (qT : T_set → (Fin M → Matrix (Fin 1) (Fin Lw) K)) :
    (feasibleFactors (wangQueryConstructor T Lw M z) m T_set qT).card = 1 := by
  have hcard : Fintype.card T_set = Fintype.card (Fin T) := by
    rw [Fintype.card_coe, hT, Fintype.card_fin]
  let e : Fin T ≃ T_set := (Fintype.equivOfCardEq hcard).symm
  have hEq :
      feasibleFactors (wangQueryConstructor T Lw M z) m T_set qT =
        {wangInverseRandomFactor z m e qT} := by
    ext r
    rw [mem_feasibleFactors_iff, Finset.mem_singleton, subsetQuery_wangQuery_eq_iff hz m e r qT]
  rw [hEq, Finset.card_singleton]

/-- **Wang's Colluding Privacy Confirmation (Section 6.2, `arxiv.tex:1042–1043`,
Theorem 4, `arxiv.tex:786`)**:
For any $T$-element server subset $\mathcal{T} \subseteq \mathrm{Fin}\ N$, any desired message
indices $m, m' \in \mathrm{Fin}\ M$, and any query realization $q_{\mathcal{T}}$,
$$|\{r \mid \mathcal{Q}_{\mathcal{T}}^{(m)} = q_{\mathcal{T}}\}| =
  |\{r \mid \mathcal{Q}_{\mathcal{T}}^{(m')} = q_{\mathcal{T}}\}|.$$ -/
theorem card_feasibleFactors_wangQuery_eq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {z : Fin N → K} (hz : Function.Injective z)
    {T_set : Finset (Fin N)} (hT : T_set.card = T)
    (m m' : Fin M) (qT : T_set → (Fin M → Matrix (Fin 1) (Fin Lw) K)) :
    (feasibleFactors (wangQueryConstructor T Lw M z) m T_set qT).card =
      (feasibleFactors (wangQueryConstructor T Lw M z) m' T_set qT).card := by
  rw [card_feasibleFactors_wangQuery_eq_one hz m hT qT,
    card_feasibleFactors_wangQuery_eq_one hz m' hT qT]

/-! ### Wang's Capacity Condition Failure & Simultaneous $T$-Row Cancellation (Section 6.2)

In Section 6.2 (`arxiv.tex:1044–1048`):
- Since $Q_{1:S}^{(m)}[m]$ has size $S \times (S - T)$ and satisfies Correctness, its rank is
  $\mathrm{rank}\ Q_{1:S}^{(m)}[\{m\}] = L_w = S - T$ for every realization $r$
  (`rank_wangQuery_stackedSubmatrix_singleton_eq`).
- At the zero realization $r = 0$, $Q_j^{(m)}[m]$ is nonzero for every $j$ with $z_j \ne 0$
  (at least $S - 1$ servers), so $\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[\{m\}] \ge S - 1 > S - T$
  whenever $T \ge 2$, confirming that Wang's scheme fails Theorem 5 (`arxiv.tex:867`).
- **Simultaneous $T$-Row Cancellation & Refutation of `≥ S - 1` Nonzero Rows**: For general
  $\mathbf{r}[m]$, `arxiv.tex:1045–1047` claims at least $S - 1$ rows of $Q_{1:S}^{(m)}[m]$ are
  nonzero and $\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[m] \ge S - 1$. We prove that for **any**
  $T$-element subset $\mathcal{T}$ (even when $z_j \ne 0$ for all $j \in \mathcal{T}$),
  `wangCancelRandomFactor` makes $Q_j^{(m)}[m] = 0$ for all $T$ servers in $\mathcal{T}$
  simultaneously, refuting `∑ rank ≥ S - 1` (`disproof_wang_sum_rank_ge_sub_one`) while proving
  the sharp bound $\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[\{m\}] \ge S - T$. -/

/-- For every random realization $r$ and injective $z : \mathrm{Fin}\ (T + L_w) \to K$,
$\mathrm{rank}\ Q_{1:S}^{(m)}[\{m\}] = L_w$ (Section 6.2, `arxiv.tex:1044`). -/
theorem rank_wangQuery_stackedSubmatrix_singleton_eq
    {K : Type*} [Field K] {z : Fin (T + Lw) → K} (hz : Function.Injective z)
    (m : Fin M) (r : Fin M → Matrix (Fin T) (Fin Lw) K) :
    ((wangQuery z m r).stackedSubmatrix ({m} : Finset (Fin M))).rank = Lw :=
  (wangQuery z m r).rank_stackedSubmatrix_singleton_eq
    (wangQuery_satisfiesCorrectnessCondition hz m r)

/-- Any $1 \times n$ matrix $A$ over a field $K$ has rank $1$ if $A \ne 0$ and rank $0$ if
$A = 0$. -/
theorem rank_matrix_fin_one_eq_ite
    {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq K]
    (A : Matrix (Fin 1) n K) :
    A.rank = if A = 0 then 0 else 1 := by
  split_ifs with h0
  · rw [h0, Matrix.rank_zero]
  · apply le_antisymm
    · simpa using A.rank_le_card_height
    · have hex : ∃ c : n, A 0 c ≠ 0 := by
        by_contra hall
        push Not at hall
        exact h0 (by ext i c; fin_cases i; exact hall c)
      rcases hex with ⟨c₀, hc₀⟩
      have hsub := Matrix.rank_submatrix_le A id (fun _ : Fin 1 ↦ c₀)
      have hunit : IsUnit (A.submatrix id (fun _ : Fin 1 ↦ c₀)).det := by
        rw [Matrix.det_fin_one, isUnit_iff_ne_zero]; exact hc₀
      rw [Matrix.rank_of_isUnit _ (Matrix.isUnit_iff_isUnit_det _ |>.mpr hunit),
        Fintype.card_fin] at hsub
      exact hsub

/-- At the zero random realization $r = 0$, server $j$'s query block $Q_j^{(m)}[m]$ is nonzero
whenever $L_w \ge 1$ and $z_j \ne 0$. -/
theorem wangQuery_zero_serverSubmatrix_singleton_ne_zero
    {K : Type*} [Field K] (hLw : 0 < Lw)
    (z : Fin N → K) (m : Fin M) {j : Fin N} (hzj : z j ≠ 0) :
    (wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).serverSubmatrix
      j ({m} : Finset (Fin M)) ≠ 0 := by
  intro h0
  let w₀ : Fin Lw := ⟨0, hLw⟩
  let kw₀ : LinearPIRQuery.SubsetCol ({m} : Finset (Fin M)) Lw :=
    (⟨m, Finset.mem_singleton_self m⟩, w₀)
  have hval := congr_fun (congr_fun h0 0) kw₀
  simp only [LinearPIRQuery.serverSubmatrix_apply, wangQuery_block_apply, Pi.zero_apply,
    Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, ↓reduceIte, w₀, kw₀,
    add_zero] at hval
  exact pow_ne_zero T hzj hval

/-- At the zero random realization $r = 0$ with $L_w \ge 1$ and injective
$z : \mathrm{Fin}\ N \to K$, at least $N - 1$ servers have $\mathrm{rank}\ Q_j^{(m)}[\{m\}] = 1$,
so $\sum_{j=1}^N \mathrm{rank}\ Q_j^{(m)}[\{m\}] \ge N - 1$ (Section 6.2, `arxiv.tex:1045–1047`).
-/
theorem sub_one_le_sum_rank_wangQuery_zero_serverSubmatrix_singleton
    {K : Type*} [Field K] (hLw : 0 < Lw)
    {z : Fin N → K} (hz : Function.Injective z) (m : Fin M) :
    N - 1 ≤
      ∑ j : Fin N,
        ((wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).serverSubmatrix
          j ({m} : Finset (Fin M))).rank := by
  classical
  let S_nz : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ z j ≠ 0
  have hcard_z0 : (Finset.univ.filter fun j : Fin N ↦ z j = 0).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro j₁ j₂ hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hz (hj₁.trans hj₂.symm)
  have hcard_part := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun j : Fin N ↦ z j = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hcard_part
  have hcard_nz : N - 1 ≤ S_nz.card := by dsimp [S_nz]; omega
  calc N - 1
      ≤ S_nz.card := hcard_nz
    _ = ∑ _j ∈ S_nz, 1 := by simp
    _ ≤ ∑ j ∈ S_nz,
          ((wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).serverSubmatrix
            j ({m} : Finset (Fin M))).rank := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hne := wangQuery_zero_serverSubmatrix_singleton_ne_zero (T := T) hLw z m
          (Finset.mem_filter.mp hj).2
        rw [rank_matrix_fin_one_eq_ite]; simp [hne]
    _ ≤ ∑ j : Fin N,
          ((wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).serverSubmatrix
            j ({m} : Finset (Fin M))).rank :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

/-- **Wang's Scheme Fails the Theorem 5 Colluding Capacity Rank Condition (Section 6.2,
`arxiv.tex:1044–1048`)**:
When $T \ge 2$ and $L_w \ge 1$ ($S = T + L_w$), at the zero random realization $r = 0$,
$\mathrm{rank}\ Q_{1:S}^{(m)}[\{m\}] = L_w = S - T < S - 1 \le
\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[\{m\}]$, so `SatisfiesColludingCapacityRankCondition` does
not hold. -/
theorem not_satisfiesColludingCapacityRankCondition_wangQuery_zero
    {K : Type*} [Field K]
    (hT : 2 ≤ T) (hLw : 0 < Lw)
    {z : Fin (T + Lw) → K} (hz : Function.Injective z) (m : Fin M) :
    ¬(wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).SatisfiesColludingCapacityRankCondition
      T m := by
  rintro ⟨hadd, _⟩
  have h1 := hadd ({m}ᶜ) (Finset.Subset.refl _)
  rw [compl_compl, rank_wangQuery_stackedSubmatrix_singleton_eq hz m 0] at h1
  have h2 := sub_one_le_sum_rank_wangQuery_zero_serverSubmatrix_singleton (T := T) hLw hz m
  omega

/-- **Simultaneous $T$-Row Cancellation Realization (`wangCancelRandomFactor`, Section 6.2,
`arxiv.tex:1045–1047`)**:
For any $T$-element server subset $\mathcal{T} \subseteq \mathrm{Fin}\ N$ indexed by
$e : \mathrm{Fin}\ T \simeq \mathcal{T}$, define the random realization $r^*$ with
$$\mathbf{r}^*[m] = -(V_{\mathcal{T}}[1:T])^{-1} V_{\mathcal{T}}[T+1:T+L_w]$$
and $\mathbf{r}^*[k] = 0$ for $k \ne m$. -/
noncomputable def wangCancelRandomFactor
    {K : Type*} [Field K] (Lw : ℕ) (z : Fin N → K) (m : Fin M)
    {T_set : Finset (Fin N)} (e : Fin T ≃ T_set) (k : Fin M) :
    Matrix (Fin T) (Fin Lw) K :=
  if k = m then -((wangSubsetTopVandermonde z e)⁻¹ * wangSubsetBottomVandermonde z Lw e) else 0

/-- **Simultaneous $T$-Row Cancellation Counterexample Theorem (Section 6.2,
`arxiv.tex:1045–1047`)**:
Under the valid random realization `wangCancelRandomFactor Lw z m e`, for **every** server
$j \in \mathcal{T}$ (all $T$ servers in $\mathcal{T}$ simultaneously, even when $z_j \ne 0$ for all
$j \in \mathcal{T}$), the $j$-th server's query matrix $Q_j^{(m)}[\{m\}]$ is the zero matrix
(and in fact the entire query $Q_j^{(m)}$ sent to server $j$ is zero). -/
theorem wangQuery_serverSubmatrix_eq_zero_on_subset_of_cancelRandom
    {K : Type*} [Field K] (Lw : ℕ) {z : Fin N → K} (hz : Function.Injective z)
    (m : Fin M) {T_set : Finset (Fin N)} (e : Fin T ≃ T_set)
    {j : Fin N} (hj : j ∈ T_set) :
    (wangQuery z m (wangCancelRandomFactor Lw z m e)).serverSubmatrix
      j ({m} : Finset (Fin M)) = 0 := by
  have hunit : IsUnit (wangSubsetTopVandermonde z e).det :=
    isUnit_det_wangSubsetTopVandermonde hz e
  have hprod :
      wangSubsetTopVandermonde z e * wangCancelRandomFactor Lw z m e m +
        wangSubsetBottomVandermonde z Lw e = 0 := by
    simp only [wangCancelRandomFactor, ↓reduceIte]
    rw [Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mul,
      neg_add_cancel]
  ext i ⟨⟨k, hk⟩, w⟩
  fin_cases i
  have hkm : k = m := Finset.mem_singleton.mp hk
  subst hkm
  let i₀ : Fin T := e.symm ⟨j, hj⟩
  have hi₀ : (e i₀).1 = j := by simp [i₀]
  have hval := congr_fun (congr_fun hprod i₀) w
  simpa [LinearPIRQuery.serverSubmatrix_apply, wangQuery, wangSubsetTopVandermonde,
    wangSubsetBottomVandermonde, Matrix.mul_apply, Matrix.add_apply, hi₀] using hval

/-- Under `wangCancelRandomFactor Lw z m e` on $N = T + L_w$ servers, all $T$ servers in
$\mathcal{T}$ have rank $0$, so the sum of single-server ranks
$\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[\{m\}]$ is at most $S - T = L_w$ (and equals $S - T$,
strictly less than $S - 1$ whenever $T \ge 2$). -/
theorem sum_rank_wangQuery_serverSubmatrix_singleton_le_of_cancelRandom
    {K : Type*} [Field K]
    {z : Fin (T + Lw) → K} (hz : Function.Injective z)
    (m : Fin M) {T_set : Finset (Fin (T + Lw))} (hT : T_set.card = T) :
    ∃ r : Fin M → Matrix (Fin T) (Fin Lw) K,
      (∀ j ∈ T_set,
        ((wangQuery z m r).serverSubmatrix j ({m} : Finset (Fin M))).rank = 0) ∧
      (∑ j : Fin (T + Lw),
        ((wangQuery z m r).serverSubmatrix j ({m} : Finset (Fin M))).rank) ≤ Lw := by
  classical
  have hcard : Fintype.card T_set = Fintype.card (Fin T) := by
    rw [Fintype.card_coe, hT, Fintype.card_fin]
  let e : Fin T ≃ T_set := (Fintype.equivOfCardEq hcard).symm
  refine ⟨wangCancelRandomFactor Lw z m e, fun j hj ↦ ?_, ?_⟩
  · rw [wangQuery_serverSubmatrix_eq_zero_on_subset_of_cancelRandom Lw hz m e hj, Matrix.rank_zero]
  · have hsplit := (Finset.sum_add_sum_compl T_set
      (fun j : Fin (T + Lw) ↦
        ((wangQuery z m (wangCancelRandomFactor Lw z m e)).serverSubmatrix
          j ({m} : Finset (Fin M))).rank)).symm
    have hzero :
        (∑ j ∈ T_set,
          ((wangQuery z m (wangCancelRandomFactor Lw z m e)).serverSubmatrix
            j ({m} : Finset (Fin M))).rank) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [wangQuery_serverSubmatrix_eq_zero_on_subset_of_cancelRandom Lw hz m e hj,
        Matrix.rank_zero]
    rw [hsplit, hzero, zero_add]
    calc (∑ j ∈ T_setᶜ,
          ((wangQuery z m (wangCancelRandomFactor Lw z m e)).serverSubmatrix
            j ({m} : Finset (Fin M))).rank)
        ≤ ∑ _j ∈ T_setᶜ, 1 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [rank_matrix_fin_one_eq_ite]; split_ifs <;> omega
      _ = (T_setᶜ).card := by simp
      _ = Lw := by rw [Finset.card_compl, Fintype.card_fin, hT, Nat.add_sub_cancel_left]

/-- **Refutation of Section 6.2's Universal `≥ S - 1` Nonzero-Row Claim (`arxiv.tex:1045–1047`)**:
Section 6.2 asserts that at least $S - 1$ rows of $Q_{1:S}^{(m)}[m]$ are nonzero and hence
$\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[m] \ge S - 1$. Whenever $T \ge 2$, choosing any $T$-subset
$\mathcal{T}$ and `wangCancelRandomFactor` makes $T$ rows vanish simultaneously, yielding
$\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[\{m\}] \le S - T < S - 1$. -/
theorem disproof_wang_sum_rank_ge_sub_one
    {K : Type*} [Field K]
    (hT : 2 ≤ T) {z : Fin (T + Lw) → K} (hz : Function.Injective z) (m : Fin M) :
    ¬ (∀ r : Fin M → Matrix (Fin T) (Fin Lw) K,
        (T + Lw) - 1 ≤
          ∑ j : Fin (T + Lw),
            ((wangQuery z m r).serverSubmatrix j ({m} : Finset (Fin M))).rank) := by
  intro h
  obtain ⟨T_set, _, hT_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin (T + Lw))))
      (n := T) (by simp)
  obtain ⟨r, _, hsum⟩ :=
    sum_rank_wangQuery_serverSubmatrix_singleton_le_of_cancelRandom hz m hT_card
  have hge := h r
  omega

/-- **Sharp Realization-Uniform Lower Bound on $\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[\{m\}]$**:
For **every** random realization $r$, because $\mathrm{rank}\ Q_{1:S}^{(m)}[\{m\}] = L_w = S - T$
and each server has at most $1$ row, at least $L_w = S - T$ rows of $Q_{1:S}^{(m)}[m]$ are nonzero,
so $\sum_{j=1}^S \mathrm{rank}\ Q_j^{(m)}[\{m\}] \ge L_w = S - T$ (with equality attained by
`wangCancelRandomFactor`). -/
theorem le_sum_rank_wangQuery_serverSubmatrix_singleton
    {K : Type*} [Field K]
    {z : Fin (T + Lw) → K} (hz : Function.Injective z)
    (m : Fin M) (r : Fin M → Matrix (Fin T) (Fin Lw) K) :
    Lw ≤
      ∑ j : Fin (T + Lw),
        ((wangQuery z m r).serverSubmatrix j ({m} : Finset (Fin M))).rank := by
  classical
  let A := (wangQuery z m r).stackedSubmatrix ({m} : Finset (Fin M))
  let S_nz : Finset (LinearPIRQuery.StackedRow (T + Lw) (fun _ ↦ 1)) :=
    Finset.univ.filter fun jr ↦
      (wangQuery z m r).serverSubmatrix jr.1 ({m} : Finset (Fin M)) ≠ 0
  have hsupp : Function.support A.row ⊆ (S_nz : Set _) := by
    intro ⟨j, i⟩ hjr
    fin_cases i
    simp only [Function.mem_support, ne_eq] at hjr
    simp only [S_nz, Finset.coe_filter, Finset.mem_univ, true_and]
    intro h0; apply hjr; ext kw; exact congr_fun (congr_fun h0 0) kw
  have hrank_le : A.rank ≤ S_nz.card := A.rank_le_card_of_support_subset S_nz hsupp
  rw [rank_wangQuery_stackedSubmatrix_singleton_eq hz m r] at hrank_le
  let S_j : Finset (Fin (T + Lw)) :=
    Finset.univ.filter fun j : Fin (T + Lw) ↦
      (wangQuery z m r).serverSubmatrix j ({m} : Finset (Fin M)) ≠ 0
  have hbij : S_nz.card = S_j.card := by
    refine Finset.card_bij (fun jr _ ↦ jr.1)
      (fun ⟨j, i⟩ hjr ↦ by simpa [S_nz, S_j] using hjr)
      (fun ⟨j₁, i₁⟩ _ ⟨j₂, i₂⟩ _ hEq ↦ by fin_cases i₁; fin_cases i₂; simpa using hEq)
      (fun j hj ↦ ⟨⟨j, 0⟩, by simpa [S_nz, S_j] using hj, rfl⟩)
  have hsum_eq :
      S_j.card =
        ∑ j : Fin (T + Lw),
          ((wangQuery z m r).serverSubmatrix j ({m} : Finset (Fin M))).rank := by
    calc S_j.card
        = ∑ _j ∈ S_j, 1 := by simp
      _ = ∑ j ∈ S_j,
            ((wangQuery z m r).serverSubmatrix j ({m} : Finset (Fin M))).rank := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [rank_matrix_fin_one_eq_ite]; simp [(Finset.mem_filter.mp hj).2]
      _ = ∑ j : Fin (T + Lw),
            ((wangQuery z m r).serverSubmatrix j ({m} : Finset (Fin M))).rank := by
          refine Finset.sum_subset (Finset.subset_univ S_j) fun j _ hj ↦ ?_
          have h0 : (wangQuery z m r).serverSubmatrix j ({m} : Finset (Fin M)) = 0 := by
            simpa [S_j] using hj
          rw [h0, Matrix.rank_zero]
  exact hrank_le.trans_eq (hbij.trans hsum_eq)

/-! ### Wang's Download Rate (`arxiv.tex:1056–1058`) and Strict Sub-optimality (Section 6.2) -/

/-- Wang's expected download rate as stated in Section 6.2 (`arxiv.tex:1050–1058`), which accounts
for the probability $S^{-M(S-T)}$ only on a single server with $z_i = 0$:
$$\mathcal{R}_{\mathrm{Wang}}(S, T, M) =
  \frac{S - T}{S - 1 + \left(1 - \frac{1}{S^{M(S - T)}}\right)}.$$ -/
@[expose]
noncomputable def wangDownloadRate (S T M : ℕ) : ℝ :=
  ((S : ℝ) - (T : ℝ)) /
    ((S : ℝ) - 1 + (1 - 1 / (S : ℝ) ^ (M * (S - T))))

/-- **Algebraic Equivalence in Wang's Download Rate Equation (Section 6.2, `arxiv.tex:1057`)**:
$$\frac{S - T}{S - 1 + \left(1 - \frac{1}{S^{M(S-T)}}\right)} =
  \frac{1 - \frac{T}{S}}{1 - \frac{1}{S^{M(S-T)+1}}}$$
for $S \ne 0$. -/
theorem wangDownloadRate_eq_div
    {S T M : ℕ} (hS : S ≠ 0) :
    wangDownloadRate S T M =
      (1 - (T : ℝ) / (S : ℝ)) / (1 - 1 / (S : ℝ) ^ (M * (S - T) + 1)) := by
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
  have hpow : (S : ℝ) ^ (M * (S - T)) ≠ 0 := pow_ne_zero _ hSr
  unfold wangDownloadRate
  rw [pow_succ']
  field_simp
  ring

/-- **Strict Sub-optimality of Wang's Download Rate (Section 6.2, `arxiv.tex:1056–1059`)**:
For any $1 \le T < S$ and $M \ge 1$, Wang's download rate (`arxiv.tex:1057`) is strictly smaller
than the colluding PIR capacity:
$$\mathcal{R}_{\mathrm{Wang}}(S, T, M) < \mathcal{C}_{\mathrm{Col}}(S, T, M).$$ -/
theorem wangDownloadRate_lt_colludingCapacity
    {S T M : ℕ} (hT : 0 < T) (hTS : T < S) (hM : 1 ≤ M) :
    wangDownloadRate S T M < colludingCapacity S T M := by
  have hS_ne : S ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hTS)
  rw [wangDownloadRate_eq_div hS_ne, colludingCapacity_def]
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_gt_one : (1 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 1 < S)
  have hinv_pos : (0 : ℝ) < 1 / (S : ℝ) := div_pos one_pos hS_pos
  have hinv_lt_one : 1 / (S : ℝ) < 1 := (div_lt_one hS_pos).mpr hS_gt_one
  have hinv_le_q : 1 / (S : ℝ) ≤ (T : ℝ) / (S : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hT) hS_pos.le
  have hq_lt_one : (T : ℝ) / (S : ℝ) < 1 := (div_lt_one hS_pos).mpr (by exact_mod_cast hTS)
  have hexp_lt : M < M * (S - T) + 1 := by
    have hM_le : M ≤ M * (S - T) := Nat.le_mul_of_pos_right M (by omega)
    omega
  have hpow_lt : (1 / (S : ℝ)) ^ (M * (S - T) + 1) < ((T : ℝ) / (S : ℝ)) ^ M :=
    (pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt_one hexp_lt).trans_le
      (pow_le_pow_left₀ hinv_pos.le hinv_le_q M)
  have hrew : 1 / (S : ℝ) ^ (M * (S - T) + 1) = (1 / (S : ℝ)) ^ (M * (S - T) + 1) := by
    rw [_root_.one_div_pow]
  rw [hrew]
  have hnum_pos : 0 < 1 - (T : ℝ) / (S : ℝ) := sub_pos.mpr hq_lt_one
  have hdenom_cap_pos : 0 < 1 - ((T : ℝ) / (S : ℝ)) ^ M :=
    sub_pos.mpr (pow_lt_one₀ (div_nonneg (Nat.cast_nonneg T) hS_pos.le) hq_lt_one (by omega))
  exact div_lt_div_of_pos_left hnum_pos hdenom_cap_pos (sub_lt_sub_left hpow_lt 1)

/-! ### Wang's Robust & Byzantine PIR Confirmation and Exact Expected Download Rate -/

/-- **Wang's Robust/Byzantine Erasure-Correction Confirmation (Section 4.5, `arxiv.tex:411–441` &
Section 6.2, `arxiv.tex:1060–1061`)**:
For any $(T + L_w)$-server subset $\kappa \subseteq \mathrm{Fin}\ N$ indexed by
$e : \mathrm{Fin}\ (T + L_w) \simeq \kappa$, the restricted query `wangQueryRestrict z m r e`
(`= wangQuery (fun i ↦ z (e i).1) m r`) satisfies Theorem 1 correctness for message $m$. -/
theorem wangQuery_subset_satisfiesCorrectnessCondition
    {K : Type*} [Field K] {z : Fin N → K} (hz : Function.Injective z)
    {κ : Finset (Fin N)} (e : Fin (T + Lw) ≃ κ)
    (m : Fin M) (r : Fin M → Matrix (Fin T) (Fin Lw) K) :
    (wangQuery (fun i ↦ z (e i).1) m r).SatisfiesCorrectnessCondition m := by
  have hz' : Function.Injective (fun i : Fin (T + Lw) ↦ z (e i).1) :=
    fun i₁ i₂ hEq ↦ e.injective (Subtype.ext (hz hEq))
  exact wangQuery_satisfiesCorrectnessCondition hz' m r

/-- **Wang's Robust/Byzantine Scheme Fails the Theorem 3 Adversarial Capacity Rank Condition
(Section 4.5 & Section 6.2, `arxiv.tex:1060–1061`)**:
For $N \ge T + L_w$ servers with $T \ge 2$, $L_w \ge 1$, and injective $z : \mathrm{Fin}\ N \to K$,
at the zero random realization $r = 0$, any $(T + L_w)$-server subset $\kappa$ has
$\mathrm{rank}\ Q_{\kappa}^{(m)}[\{m\}] = L_w < T + L_w - 1 \le
\sum_{j \in \kappa} \mathrm{rank}\ Q_j^{(m)}[\{m\}]$, violating Theorem 3 subset rank additivity
(`arxiv.tex:684–687`). -/
theorem not_satisfiesAdversarialCapacityRankCondition_wangQuery_zero
    {K : Type*} [Field K]
    (hN : T + Lw ≤ N) (hT : 2 ≤ T) (hLw : 0 < Lw)
    {z : Fin N → K} (hz : Function.Injective z) (m : Fin M) :
    ¬LinearPIRQuery.SatisfiesAdversarialCapacityRankCondition (T + Lw)
      (wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)) m := by
  rintro ⟨_, hadd⟩
  obtain ⟨κ, _, hκ⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin N)))
    (by simpa using hN)
  let e : Fin (T + Lw) ≃ κ :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hκ, Fintype.card_fin])).symm
  have hz' : Function.Injective (fun i : Fin (T + Lw) ↦ z (e i).1) :=
    fun i₁ i₂ hEq ↦ e.injective (Subtype.ext (hz hEq))
  have h1 := hadd κ hκ ({m}ᶜ) (Finset.Subset.refl _)
  rw [compl_compl] at h1
  let rowE : LinearPIRQuery.SubsetRow (fun _ : Fin N ↦ 1) κ ≃
      LinearPIRQuery.StackedRow (T + Lw) (fun _ ↦ 1) :=
    ⟨fun jr ↦ ⟨e.symm jr.1, jr.2⟩, fun ir ↦ ⟨e ir.1, ir.2⟩,
      fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  have hsubMat :
      (wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).subsetSubmatrix κ {m} =
        ((wangQuery (fun i ↦ z (e i).1) m
            (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).stackedSubmatrix {m}).submatrix
          rowE (Equiv.refl _) := by
    ext ⟨j, r⟩ ⟨⟨k, hk⟩, w⟩
    have hkm : k = m := Finset.mem_singleton.mp hk; subst hkm
    simp [rowE, LinearPIRQuery.subsetSubmatrix_apply, wangQuery_block_apply]; rfl
  have hrank :
      ((wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).subsetSubmatrix κ {m}).rank =
        Lw := by
    rw [hsubMat, Matrix.rank_submatrix, rank_wangQuery_stackedSubmatrix_singleton_eq hz' m 0]
  have hsum :
      (∑ j ∈ κ, ((wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).serverSubmatrix
          j {m}).rank) =
        ∑ i : Fin (T + Lw),
          ((wangQuery (fun i ↦ z (e i).1) m
            (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).serverSubmatrix i {m}).rank := by
    rw [← Finset.sum_coe_sort κ]; exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
  rw [hrank, hsum] at h1
  have h2 := sub_one_le_sum_rank_wangQuery_zero_serverSubmatrix_singleton (T := T) hLw hz' m
  omega

/-- **Exact Single-Server Fiber Cardinality for Wang's Scheme (Section 6.2,
`arxiv.tex:1050–1059`)**:
For every $T \ge 1$, server $j \in \mathrm{Fin}\ N$, desired index $m \in \mathrm{Fin}\ M$, and
query realization $q_j$, fixing rows $t \in \{1, \dots, T-1\}$ of $\mathbf{r}[k]$ uniquely
determines row $t = 0$, giving $|\{r \mid \mathcal{Q}_j^{(m)} = q_j\}| = |K|^{M (T - 1) L_w}$. -/
theorem card_feasibleFactorsSingle_wangQuery_eq_pow
    {K : Type*} [CommRing K] [Fintype K] [DecidableEq K]
    (hT : 1 ≤ T) (z : Fin N → K) (m : Fin M) (j : Fin N)
    (qj : Fin M → Matrix (Fin 1) (Fin Lw) K) :
    (feasibleFactorsSingle (wangQueryConstructor T Lw M z) m j qj).card =
      (Fintype.card K) ^ (M * (T - 1) * Lw) := by
  let eT : Fin (T - 1 + 1) ≃ Fin T := finCongr (Nat.sub_add_cancel hT)
  have heT0 : (eT 0 : ℕ) = 0 := rfl
  have heTsucc (s : Fin (T - 1)) : (eT s.succ : ℕ) = (s : ℕ) + 1 := rfl
  let toFull : (Fin M → Matrix (Fin (T - 1)) (Fin Lw) K) →
      (Fin M → Matrix (Fin T) (Fin Lw) K) :=
    fun rhi k ↦ Matrix.of fun t w ↦
      if h0 : (t : ℕ) = 0 then
        qj k 0 w - (∑ s : Fin (T - 1), (z j) ^ ((s : ℕ) + 1) * rhi k s w) -
          (if k = m then (z j) ^ (T + (w : ℕ)) else 0)
      else rhi k ⟨(t : ℕ) - 1, by omega⟩ w
  have hsum_split (r : Fin M → Matrix (Fin T) (Fin Lw) K) (k : Fin M) (w : Fin Lw) :
      (∑ t : Fin T, (z j) ^ (t : ℕ) * r k t w) =
        r k (eT 0) w + ∑ s : Fin (T - 1), (z j) ^ ((s : ℕ) + 1) * r k (eT s.succ) w := by
    rw [← eT.sum_comp, Fin.sum_univ_succ, heT0, pow_zero, one_mul]; rfl
  have hmem (rhi : Fin M → Matrix (Fin (T - 1)) (Fin Lw) K) :
      toFull rhi ∈ feasibleFactorsSingle (wangQueryConstructor T Lw M z) m j qj := by
    rw [mem_feasibleFactorsSingle_iff]
    ext k i w; fin_cases i
    simp only [singleQuery_apply, wangQueryConstructor, linearQueryConstructor_apply,
      wangQuery_block_apply]
    rw [hsum_split (toFull rhi) k w]
    have h0 : toFull rhi k (eT 0) w =
        qj k 0 w - (∑ s : Fin (T - 1), (z j) ^ ((s : ℕ) + 1) * rhi k s w) -
          (if k = m then (z j) ^ (T + (w : ℕ)) else 0) := by simp [toFull, heT0]
    have hsucc :
        (∑ s : Fin (T - 1), (z j) ^ ((s : ℕ) + 1) * toFull rhi k (eT s.succ) w) =
          ∑ s : Fin (T - 1), (z j) ^ ((s : ℕ) + 1) * rhi k s w :=
      Finset.sum_congr rfl fun s _ ↦ by simp [toFull, heTsucc]
    rw [h0, hsucc]; change _ = qj k 0 w; ring
  let equivFiber :
      (Fin M → Matrix (Fin (T - 1)) (Fin Lw) K) ≃
        feasibleFactorsSingle (wangQueryConstructor T Lw M z) m j qj :=
    { toFun := fun rhi ↦ ⟨toFull rhi, hmem rhi⟩
      invFun := fun r k ↦ Matrix.of fun s w ↦ r.1 k (eT s.succ) w
      left_inv := fun rhi ↦ by ext k s w; simp [toFull, heTsucc]
      right_inv := fun r ↦ by
        apply Subtype.ext; ext k t w; dsimp only
        by_cases ht : (t : ℕ) = 0
        · have ht0 : t = eT 0 := Fin.ext (ht.trans heT0.symm)
          have hq := congr_fun (congr_fun (congr_fun
            ((mem_feasibleFactorsSingle_iff).mp r.2) k) 0) w
          simp only [singleQuery_apply, wangQueryConstructor, linearQueryConstructor_apply,
            wangQuery_block_apply] at hq
          rw [hsum_split r.1 k w] at hq
          have h0 : toFull (fun k ↦ Matrix.of fun s w ↦ r.1 k (eT s.succ) w) k t w =
              qj k 0 w - (∑ s : Fin (T - 1), (z j) ^ ((s : ℕ) + 1) * r.1 k (eT s.succ) w) -
                (if k = m then (z j) ^ (T + (w : ℕ)) else 0) := by simp [toFull, ht]
          rw [h0, ← hq, ht0]; ring
        · have hts : eT (Fin.succ ⟨(t : ℕ) - 1, by omega⟩) = t := by
            apply Fin.ext; rw [heTsucc]; dsimp; omega
          simp only [toFull, Matrix.of_apply, ht, ↓reduceDIte, hts] }
  rw [← Fintype.card_coe, ← Fintype.card_congr equivFiber]
  change Fintype.card (Fin M → Fin (T - 1) → Fin Lw → K) = _
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]; congr 1; ring

/-- **Wang's Non-Colluding Robust/Byzantine Privacy Confirmation (Section 4.5, `arxiv.tex:440` &
Section 6.2, `arxiv.tex:1060–1061`)**:
At $T = 1$, for every server $j \in \mathrm{Fin}\ N$, desired indices $m, m' \in \mathrm{Fin}\ M$,
and single-server query realization $q_j$,
$|\{r \mid \mathcal{Q}_j^{(m)} = q_j\}| = |\{r \mid \mathcal{Q}_j^{(m')} = q_j\}|$, confirming
Theorem 2 single-server privacy. -/
theorem card_feasibleFactorsSingle_wangQuery_eq
    {K : Type*} [CommRing K] [Fintype K] [DecidableEq K]
    (z : Fin N → K) (j : Fin N) (m m' : Fin M)
    (qj : Fin M → Matrix (Fin 1) (Fin Lw) K) :
    (feasibleFactorsSingle (wangQueryConstructor 1 Lw M z) m j qj).card =
      (feasibleFactorsSingle (wangQueryConstructor 1 Lw M z) m' j qj).card := by
  rw [card_feasibleFactorsSingle_wangQuery_eq_pow le_rfl z m j qj,
    card_feasibleFactorsSingle_wangQuery_eq_pow le_rfl z m' j qj]

/-- **Exact Uniform Per-Server Marginal Query Probability for Wang's Scheme (Section 6.2,
`arxiv.tex:1050–1059`)**:
For every $T \ge 1$, server $j \in \mathrm{Fin}\ N$, desired index $m \in \mathrm{Fin}\ M$, and
query realization $q_j$ (in particular $q_j = 0$),
$\mathrm{Pr}\{\mathcal{Q}_j^{(m)} = q_j\} = 1 / |K|^{M L_w}$. -/
theorem singleQueryProb_wangQuery_eq_inv_pow
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hT : 1 ≤ T) (z : Fin N → K) (m : Fin M) (j : Fin N)
    (qj : Fin M → Matrix (Fin 1) (Fin Lw) K) :
    singleQueryProb (wangQueryConstructor T Lw M z) m j qj =
      1 / ((Fintype.card K : ℝ) ^ (M * Lw)) := by
  rw [singleQueryProb_def, card_feasibleFactorsSingle_wangQuery_eq_pow hT z m j qj]
  have hcard :
      Fintype.card (Fin M → Matrix (Fin T) (Fin Lw) K) = (Fintype.card K) ^ (M * T * Lw) := by
    change Fintype.card (Fin M → Fin T → Fin Lw → K) = _
    simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul]; congr 1; ring
  have hK_ne : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexp : M * T * Lw = M * (T - 1) * Lw + M * Lw := by
    conv_lhs => rw [(Nat.sub_add_cancel hT).symm]
    ring
  rw [hcard, hexp, Nat.cast_pow, Nat.cast_pow, pow_add]
  have hpow_ne : (Fintype.card K : ℝ) ^ (M * (T - 1) * Lw) ≠ 0 := pow_ne_zero _ hK_ne
  rw [one_div, div_mul_eq_div_div, div_self hpow_ne, one_div]

/-- Exact expected download rate of Wang's scheme obtained by linearity of expectation from the
uniform per-server marginal zero-query probability $|K|^{-M L_w} = S^{-M(S - T)}$
(Section 6.2, `arxiv.tex:1050–1059`; linked to `wangQuery` in
`downloadRate_wangQuery_eq_wangExactDownloadRate`):
$\mathcal{R}_{\mathrm{Wang}}^{\mathrm{exact}}(S, T, M) =
\frac{S - T}{S (1 - 1 / S^{M(S - T)})}$. -/
@[expose]
noncomputable def wangExactDownloadRate (S T M : ℕ) : ℝ :=
  ((S : ℝ) - (T : ℝ)) / ((S : ℝ) * (1 - 1 / (S : ℝ) ^ (M * (S - T))))

theorem wangExactDownloadRate_def (S T M : ℕ) :
    wangExactDownloadRate S T M =
      ((S : ℝ) - (T : ℝ)) / ((S : ℝ) * (1 - 1 / (S : ℝ) ^ (M * (S - T)))) := rfl

/-- Algebraic form of `wangExactDownloadRate` for $S \ne 0$:
$\mathcal{R}_{\mathrm{Wang}}^{\mathrm{exact}}(S, T, M) =
(1 - T / S) / (1 - 1 / S^{M(S - T)})$. -/
theorem wangExactDownloadRate_eq_div
    {S T M : ℕ} (hS : S ≠ 0) :
    wangExactDownloadRate S T M =
      (1 - (T : ℝ) / (S : ℝ)) / (1 - 1 / (S : ℝ) ^ (M * (S - T))) := by
  have hSr : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS
  unfold wangExactDownloadRate
  field_simp

/-- At $S = 2, T = 1$, Wang's scheme over $\mathbb{F}_2$ coincides with 2-server CGKS and its
exact expected download rate achieves the robust PIR capacity $\mathcal{C}_{\mathrm{Rob}}(2, M)$. -/
theorem wangExactDownloadRate_two_one (M : ℕ) :
    wangExactDownloadRate 2 1 M = robustCapacity 2 M := by
  rw [wangExactDownloadRate_eq_div (by decide), robustCapacity_def]
  simp

/-- **Strict Sub-optimality of Wang's Exact Expected Download Rate**:
Whenever $1 \le T < S$, $M \ge 1$, and $(T \ge 2 \lor S - T \ge 2)$, the exact expected download
rate of Wang's scheme is strictly smaller than $\mathcal{C}_{\mathrm{Col}}(S, T, M)$. -/
theorem wangExactDownloadRate_lt_colludingCapacity
    {S T M : ℕ} (hT : 1 ≤ T) (hTS : T < S) (hM : 1 ≤ M) (hnd : 2 ≤ T ∨ 2 ≤ S - T) :
    wangExactDownloadRate S T M < colludingCapacity S T M := by
  have hS_ne : S ≠ 0 := by omega
  rw [wangExactDownloadRate_eq_div hS_ne, colludingCapacity_def]
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_lt_one : (T : ℝ) / (S : ℝ) < 1 := (div_lt_one hS_pos).mpr (by exact_mod_cast hTS)
  have hnum_pos : 0 < 1 - (T : ℝ) / (S : ℝ) := sub_pos.mpr hq_lt_one
  have hdenom_cap_pos : 0 < 1 - ((T : ℝ) / (S : ℝ)) ^ M :=
    sub_pos.mpr (pow_lt_one₀ (div_nonneg (Nat.cast_nonneg T) hS_pos.le) hq_lt_one (by omega))
  have hnat : 1 < T ^ M * S ^ (M * (S - T - 1)) := by
    rcases hnd with hT2 | hST2
    · have h1 : 1 < T ^ M := Nat.one_lt_pow (by omega) hT2
      have h2 : 1 ≤ S ^ (M * (S - T - 1)) := Nat.one_le_pow _ _ (by omega)
      nlinarith
    · have h1 : 1 ≤ T ^ M := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 < S ^ (M * (S - T - 1)) :=
        Nat.one_lt_pow (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
      nlinarith
  have hreal : (1 : ℝ) < (T : ℝ) ^ M * (S : ℝ) ^ (M * (S - T - 1)) := by exact_mod_cast hnat
  have hexp_eq : M * (S - T) = M + M * (S - T - 1) := by
    conv_lhs => rw [show S - T = 1 + (S - T - 1) by omega]
    ring
  have hpow_lt : 1 / (S : ℝ) ^ (M * (S - T)) < ((T : ℝ) / (S : ℝ)) ^ M := by
    have hdiv := div_lt_div_of_pos_right hreal (pow_pos hS_pos (M * (S - T)))
    have hRHS :
        (T : ℝ) ^ M * (S : ℝ) ^ (M * (S - T - 1)) / (S : ℝ) ^ (M * (S - T)) =
          ((T : ℝ) / (S : ℝ)) ^ M := by
      rw [hexp_eq, pow_add, mul_div_mul_right _ _ (pow_ne_zero _ hS_pos.ne'), div_pow]
    rwa [hRHS] at hdiv
  exact div_lt_div_of_pos_left hnum_pos hdenom_cap_pos (sub_lt_sub_left hpow_lt 1)

/-- **Strict Discrepancy Between Section 6.2's Stated Rate and the Exact Expected Download Rate**:
For all $1 \le T < S$ and $M \ge 1$, Section 6.2's formula (`wangDownloadRate`, `arxiv.tex:1057`)
is strictly smaller than Wang's exact expected download rate `wangExactDownloadRate`, because
every server (not only a unique server with $z_i = 0$) receives a zero query with probability
$S^{-M(S - T)}$. -/
theorem wangDownloadRate_lt_wangExactDownloadRate
    {S T M : ℕ} (hT : 1 ≤ T) (hTS : T < S) (hM : 1 ≤ M) :
    wangDownloadRate S T M < wangExactDownloadRate S T M := by
  have hS_ne : S ≠ 0 := by omega
  rw [wangDownloadRate_eq_div hS_ne, wangExactDownloadRate_eq_div hS_ne]
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_gt_one : (1 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 1 < S)
  have hinv_pos : (0 : ℝ) < 1 / (S : ℝ) := div_pos one_pos hS_pos
  have hinv_lt_one : 1 / (S : ℝ) < 1 := (div_lt_one hS_pos).mpr hS_gt_one
  have hnum_pos : 0 < 1 - (T : ℝ) / (S : ℝ) :=
    sub_pos.mpr ((div_lt_one hS_pos).mpr (by exact_mod_cast hTS))
  have hpow_lt :
      (1 / (S : ℝ)) ^ (M * (S - T) + 1) < (1 / (S : ℝ)) ^ (M * (S - T)) :=
    pow_lt_pow_right_of_lt_one₀ hinv_pos hinv_lt_one (Nat.lt_succ_self _)
  have hdenom_pos : 0 < 1 - (1 / (S : ℝ)) ^ (M * (S - T)) := by
    have hST : 1 ≤ M * (S - T) := Nat.mul_pos hM (Nat.sub_pos_of_lt hTS)
    exact sub_pos.mpr (pow_lt_one₀ hinv_pos.le hinv_lt_one (Nat.ne_of_gt hST))
  rw [show 1 / (S : ℝ) ^ (M * (S - T) + 1) = (1 / (S : ℝ)) ^ (M * (S - T) + 1) from
        (_root_.one_div_pow _ _).symm,
      show 1 / (S : ℝ) ^ (M * (S - T)) = (1 / (S : ℝ)) ^ (M * (S - T)) from
        (_root_.one_div_pow _ _).symm]
  exact div_lt_div_of_pos_left hnum_pos hdenom_pos (sub_lt_sub_left hpow_lt 1)

end WangPIRField

end Papers.arxiv_2511_06003
