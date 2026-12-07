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

public import Papers.arxiv_2511_06003.CapacityConverse
public import Papers.arxiv_2511_06003.Confirmation

import Mathlib.Tactic

/-!
# Additional Scheme Confirmation Results for Wang's and Sun's Adversarial PIR Schemes

This module complements `Papers.arxiv_2511_06003.Confirmation` with direct scheme-level
confirmations for Miki and Matsushima, *"Necessary and Sufficient Conditions for
Capacity-Achieving Private Information Retrieval with Adversarial Servers"* (`arXiv:2511.06003v4`),
under standard Lean axioms:

* **Wang's Non-Colluding ($T = 1$) Robust & Byzantine Capacity Failure**:
  - `not_satisfiesAdversarialCapacityRankCondition_wangQuery_zero_of_lt`: whenever
    $T + L_w < N$, $1 \le T$, and $0 < L_w$, selecting a $(T + L_w)$-server subset $\kappa$
    avoiding the unique zero evaluation point gives
    $\sum_{j \in \kappa} \mathrm{rank}\ Q_j^{(m)}[\{m\}] = T + L_w > L_w =
    \mathrm{rank}\ Q_{\kappa}^{(m)}[\{m\}]$ at $r = 0$.
  - `not_satisfiesRobustCapacityRankCondition_wangQuery_zero` and
    `not_satisfiesByzantineCapacityRankCondition_wangQuery_zero`: specializations at $T = 1$
    for robust ($N = (1 + L_w) + U$, $U > 0$) and Byzantine ($N = (1 + L_w) + 2B$, $B > 0$) PIR.
* **Wang's Exact Expected Download Rate Linked Directly to `wangQuery`**:
  - `expectedServerDownloadRank_wangQuery_eq`: for every $T \ge 1$, evaluation vector $z$, desired
    index $m$, and server $j$, the expected download rank of `wangQuery z` at server $j$ equals
    $1 - |K|^{-M L_w}$.
  - `downloadRate_wangQuery_eq_wangExactDownloadRate`: when $|K| = T + L_w$, the expected download
    rate `downloadRate Lw (expectedServerDownloadRank (wangQuery z) m)` equals
    `wangExactDownloadRate (T + Lw) T M`.
  - `downloadRate_wangQuery_ne_wangDownloadRate`: when $|K| = T + L_w$ with $1 \le T$,
    $0 < L_w$, and $1 \le M$, the expected download rate of `wangQuery z` differs strictly from
    Section 6.2's stated formula `wangDownloadRate (T + Lw) T M` (`arxiv.tex:1057`).
* **Sun's Privacy Confirmation, MDS `max` / $T = 1$ Interference Rank, and Subset Monotonicity**:
  - `rank_stackedSubmatrix_eq_sup_of_mds_reconstruction`: literal colluding `max` interference rank
    equality from MDS reconstruction across all $T$-subsets.
  - `rank_stackedSubmatrix_eq_server_of_mds_reconstruction` and
    `rank_stackedSubmatrix_eq_sup_server_of_mds_reconstruction`: single-server ($T = 1$) MDS
    interference rank equality and its `sup` form for robust and Byzantine PIR.
  - `card_feasibleFactors_sunEncodedQuery_eq_of_marginal_equiv` and
    `card_feasibleFactorsSingle_sunEncodedQuery_eq_of_marginal_equiv`: equal feasible random-factor
    cardinalities for `sunEncodedQuery` families under marginal-preserving bijections on $F$.
  - `card_feasibleFactors_of_subset` and `card_feasibleFactorsSingle_of_colluding`: subset privacy
    monotonicity from $T$-server subsets to all subsets of size at most $T$ (and single servers).
-/

public section

namespace Papers.arxiv_2511_06003

open Matrix
open scoped BigOperators

/-! ## Wang's Non-Colluding ($T = 1$) Robust and Byzantine Capacity Failure -/

section WangAdversarialFailure

/-- When $T + L_w < N$, $1 \le T$, $0 < L_w$, and the evaluation points $z : \mathrm{Fin}\ N \to K$
over a field $K$ are injective, at least $N - 1 \ge T + L_w$ servers satisfy $z_j \ne 0$. Picking a
$(T + L_w)$-server subset $\kappa$ of such servers makes every server block $Q_j^{(m)}[\{m\}]$
have rank $1$ at $r = 0$, giving $\sum_{j \in \kappa} \mathrm{rank}\ Q_j^{(m)}[\{m\}] = T + L_w >
L_w = \mathrm{rank}\ Q_{\kappa}^{(m)}[\{m\}]$. Hence `wangQuery z m 0` fails the adversarial
capacity rank condition for threshold $S = T + L_w$ (including $T = 1$). -/
theorem not_satisfiesAdversarialCapacityRankCondition_wangQuery_zero_of_lt
    {N T Lw M : ℕ} {K : Type*} [Field K]
    (hN : T + Lw < N) (hT : 1 ≤ T) (hLw : 0 < Lw)
    {z : Fin N → K} (hz : Function.Injective z) (m : Fin M) :
    ¬LinearPIRQuery.SatisfiesAdversarialCapacityRankCondition (T + Lw)
      (wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)) m := by
  classical
  rintro ⟨_, hadd⟩
  let S_nz : Finset (Fin N) := Finset.univ.filter fun j : Fin N ↦ z j ≠ 0
  have hcard_z0 : (Finset.univ.filter fun j : Fin N ↦ z j = 0).card ≤ 1 := by
    rw [Finset.card_le_one_iff]
    intro j₁ j₂ hj₁ hj₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
    exact hz (hj₁.trans hj₂.symm)
  have hcard_part := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin N)))
    (p := fun j : Fin N ↦ z j = 0)
  rw [Finset.card_univ, Fintype.card_fin] at hcard_part
  have hcard_nz : T + Lw ≤ S_nz.card := by
    have hS_eq : S_nz = Finset.univ.filter fun j : Fin N ↦ ¬z j = 0 := rfl
    rw [hS_eq]
    omega
  obtain ⟨κ, hκ_sub, hκ_card⟩ := Finset.exists_subset_card_eq hcard_nz
  let e : Fin (T + Lw) ≃ κ :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hκ_card, Fintype.card_fin])).symm
  have hz' : Function.Injective (fun i : Fin (T + Lw) ↦ z (e i).1) :=
    fun i₁ i₂ hEq ↦ e.injective (Subtype.ext (hz hEq))
  have h1 := hadd κ hκ_card ({m}ᶜ) (Finset.Subset.refl _)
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
    have hkm : k = m := Finset.mem_singleton.mp hk
    subst hkm
    simp [rowE, LinearPIRQuery.subsetSubmatrix_apply, wangQuery_block_apply]
    rfl
  have hrank :
      ((wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).subsetSubmatrix κ {m}).rank =
        Lw := by
    rw [hsubMat, Matrix.rank_submatrix, rank_wangQuery_stackedSubmatrix_singleton_eq hz' m 0]
  have hsum :
      (∑ j ∈ κ, ((wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).serverSubmatrix
          j {m}).rank) = T + Lw := by
    calc (∑ j ∈ κ, ((wangQuery z m (0 : Fin M → Matrix (Fin T) (Fin Lw) K)).serverSubmatrix
            j {m}).rank)
        = ∑ _j ∈ κ, 1 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hzj : z j ≠ 0 := (Finset.mem_filter.mp (hκ_sub hj)).2
          have hne := wangQuery_zero_serverSubmatrix_singleton_ne_zero (T := T) hLw z m hzj
          rw [rank_matrix_fin_one_eq_ite]
          simp [hne]
      _ = κ.card := by simp
      _ = T + Lw := hκ_card
  rw [hrank, hsum] at h1
  omega

/-- Specialization of Wang's adversarial capacity rank failure to non-colluding ($T = 1$) robust
PIR with $S = 1 + L_w$ responsive servers and $U > 0$ unresponsive servers: at $r = 0$, Wang's
scheme fails the robust capacity rank condition. -/
theorem not_satisfiesRobustCapacityRankCondition_wangQuery_zero
    {Lw U M : ℕ} {K : Type*} [Field K]
    (hU : 0 < U) (hLw : 0 < Lw)
    {z : Fin ((1 + Lw) + U) → K} (hz : Function.Injective z) (m : Fin M) :
    ¬(wangQuery (T := 1) z m
        (0 : Fin M → Matrix (Fin 1) (Fin Lw) K)).SatisfiesRobustCapacityRankCondition
      (S := 1 + Lw) (U := U) m :=
  not_satisfiesAdversarialCapacityRankCondition_wangQuery_zero_of_lt
    (by omega) le_rfl hLw hz m

/-- Specialization of Wang's adversarial capacity rank failure to non-colluding ($T = 1$) Byzantine
PIR with $S = 1 + L_w$ decoding threshold and $B > 0$ Byzantine servers ($N = (1 + L_w) + 2B$): at
$r = 0$, Wang's scheme fails the Byzantine capacity rank condition. -/
theorem not_satisfiesByzantineCapacityRankCondition_wangQuery_zero
    {Lw B M : ℕ} {K : Type*} [Field K]
    (hB : 0 < B) (hLw : 0 < Lw)
    {z : Fin ((1 + Lw) + 2 * B) → K} (hz : Function.Injective z) (m : Fin M) :
    ¬(wangQuery (T := 1) z m
        (0 : Fin M → Matrix (Fin 1) (Fin Lw) K)).SatisfiesByzantineCapacityRankCondition
      (S := 1 + Lw) (B := B) m :=
  not_satisfiesAdversarialCapacityRankCondition_wangQuery_zero_of_lt
    (by omega) le_rfl hLw hz m

end WangAdversarialFailure

/-! ## Wang's Exact Expected Download Rate Linked Directly to `wangQuery` -/

section WangExpectedDownloadRate

/-- Over a finite field $K$ with $T \ge 1$, server $j$'s query matrix in `wangQuery z m r` has
$1$ row, so its rank is $0$ when the full single-server query is zero (which occurs with uniform
marginal probability $|K|^{-M L_w}$) and $1$ otherwise. Consequently, its expected download rank
equals $1 - 1 / |K|^{M L_w}$. -/
theorem expectedServerDownloadRank_wangQuery_eq
    {N T Lw M : ℕ} {K : Type*} [Field K] [Fintype K]
    (hT : 1 ≤ T) (z : Fin N → K) (m : Fin M) (j : Fin N) :
    expectedServerDownloadRank (wangQuery (T := T) (Lw := Lw) (M := M) z) m j =
      1 - 1 / ((Fintype.card K : ℝ) ^ (M * Lw)) := by
  classical
  let F := Fin M → Matrix (Fin T) (Fin Lw) K
  let Z : Finset F := feasibleFactorsSingle (wangQueryConstructor T Lw M z) m j 0
  have hzero_iff (r : F) :
      (wangQuery z m r).serverSubmatrix j Finset.univ = 0 ↔ r ∈ Z := by
    rw [mem_feasibleFactorsSingle_iff]
    constructor
    · intro h0
      ext k i w
      have hval := congr_fun (congr_fun h0 i) (⟨k, Finset.mem_univ k⟩, w)
      simpa [singleQuery_apply, wangQueryConstructor_apply,
        LinearPIRQuery.serverSubmatrix_apply] using hval
    · intro h0
      ext i ⟨⟨k, _⟩, w⟩
      have hval := congr_fun (congr_fun (congr_fun h0 k) i) w
      simpa [singleQuery_apply, wangQueryConstructor_apply,
        LinearPIRQuery.serverSubmatrix_apply] using hval
  have hrank (r : F) :
      (((wangQuery z m r).serverSubmatrix j Finset.univ).rank : ℝ) =
        1 - if r ∈ Z then (1 : ℝ) else 0 := by
    rw [rank_matrix_fin_one_eq_ite]
    by_cases h0 : (wangQuery z m r).serverSubmatrix j Finset.univ = 0
    · simp [h0, (hzero_iff r).mp h0]
    · simp [h0, mt (hzero_iff r).mpr h0]
  have hF_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [expectedServerDownloadRank_def]
  simp_rw [hrank]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter, sub_div, div_self hF_ne]
  have hprob := singleQueryProb_wangQuery_eq_inv_pow (Lw := Lw) hT z m j 0
  rw [singleQueryProb_def] at hprob
  exact congrArg (fun x : ℝ ↦ 1 - x) hprob

/-- When the finite field cardinality satisfies $|K| = T + L_w$ and $T \ge 1$, the expected
download rate of `wangQuery z` across all $S = T + L_w$ servers equals `wangExactDownloadRate`. -/
theorem downloadRate_wangQuery_eq_wangExactDownloadRate
    {T Lw M : ℕ} {K : Type*} [Field K] [Fintype K]
    (hT : 1 ≤ T) (hK : Fintype.card K = T + Lw)
    (z : Fin (T + Lw) → K) (m : Fin M) :
    downloadRate (Lw : ℝ)
      (expectedServerDownloadRank (wangQuery (T := T) (Lw := Lw) (M := M) z) m) =
      wangExactDownloadRate (T + Lw) T M := by
  rw [downloadRate_def]
  simp_rw [expectedServerDownloadRank_wangQuery_eq hT z m]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hK,
    wangExactDownloadRate_def, Nat.add_sub_cancel_left]
  congr 1
  push_cast
  ring

/-- **Refutation of Section 6.2's Stated Download Rate Formula for `wangQuery`
(`arxiv.tex:1050–1058`)**:
When $|K| = S = T + L_w$ with $1 \le T$, $0 < L_w$, and $1 \le M$, the true expected download
rate of `wangQuery z` differs strictly from the Eq. (131) formula `wangDownloadRate` in
`arxiv.tex:1057` (because every server, not merely a unique server with $z_i = 0$, receives a zero
query with probability $S^{-M(S-T)}$). -/
theorem downloadRate_wangQuery_ne_wangDownloadRate
    {T Lw M : ℕ} {K : Type*} [Field K] [Fintype K]
    (hT : 1 ≤ T) (hLw : 0 < Lw) (hM : 1 ≤ M) (hK : Fintype.card K = T + Lw)
    (z : Fin (T + Lw) → K) (m : Fin M) :
    downloadRate (Lw : ℝ)
        (expectedServerDownloadRank (wangQuery (T := T) (Lw := Lw) (M := M) z) m) ≠
      wangDownloadRate (T + Lw) T M := by
  rw [downloadRate_wangQuery_eq_wangExactDownloadRate hT hK z m]
  exact (wangDownloadRate_lt_wangExactDownloadRate hT (by omega) hM).ne'

end WangExpectedDownloadRate

/-! ## Sun's Privacy Confirmation, MDS Interference Rank Corollaries, and Subset Monotonicity -/

section SunConfirmationAndMonotonicity

/-- When $T \le N$ and every $T$-server subset $\mathcal{T} \subseteq \mathrm{Fin}\ N$ admits a
linear MDS reconstruction matrix $A$ satisfying
$Q_{1:N}[\bar{m}] = A \cdot Q_{\mathcal{T}}[\bar{m}]$, the query satisfies the colluding `max`
interference rank equality
$\mathrm{rank}\ Q_{1:N}[\bar{m}] = \max_{|\mathcal{T}| = T} \mathrm{rank}\
Q_{\mathcal{T}}[\bar{m}]$.
-/
theorem rank_stackedSubmatrix_eq_sup_of_mds_reconstruction
    {N T M Lw : ℕ} {ℓ : Fin N → ℕ} {K : Type*} [CommRing K] [StrongRankCondition K]
    (hTN : T ≤ N) (Q : LinearPIRQuery N M Lw ℓ K) (m : Fin M)
    (hrec : ∀ T_set : Finset (Fin N), T_set.card = T →
      ∃ A : Matrix (LinearPIRQuery.StackedRow N ℓ)
        (LinearPIRQuery.SubsetRow ℓ T_set) K,
        Q.stackedSubmatrix ({m}ᶜ) = A * Q.subsetSubmatrix T_set ({m}ᶜ)) :
    (Q.stackedSubmatrix ({m}ᶜ)).rank =
      ((Finset.univ.filter fun T_set : Finset (Fin N) ↦ T_set.card = T).sup
        fun T_set ↦ (Q.subsetSubmatrix T_set ({m}ᶜ)).rank) :=
  Q.rank_stackedSubmatrix_eq_sup_of_uniformColludingInterferenceRankCondition hTN
    (satisfiesUniformColludingInterferenceRankCondition_of_mds_reconstruction Q m hrec)

/-- For non-colluding ($T = 1$) robust or Byzantine PIR, if every single server
$j \in \mathrm{Fin}\ N$ admits a linear MDS reconstruction matrix $A$ with
$Q_{1:N}[\bar{m}] = A \cdot Q_j[\bar{m}]$, then
$\mathrm{rank}\ Q_{1:N}[\bar{m}] = \mathrm{rank}\ Q_j[\bar{m}]$ for every server $j$. -/
theorem rank_stackedSubmatrix_eq_server_of_mds_reconstruction
    {N M Lw : ℕ} {ℓ : Fin N → ℕ} {K : Type*} [CommRing K] [StrongRankCondition K]
    (Q : LinearPIRQuery N M Lw ℓ K) (m : Fin M)
    (hrec : ∀ j : Fin N,
      ∃ A : Matrix (LinearPIRQuery.StackedRow N ℓ) (Fin (ℓ j)) K,
        Q.stackedSubmatrix ({m}ᶜ) = A * Q.serverSubmatrix j ({m}ᶜ)) :
    ∀ j : Fin N, (Q.stackedSubmatrix ({m}ᶜ)).rank = (Q.serverSubmatrix j ({m}ᶜ)).rank := by
  intro j
  rcases hrec j with ⟨A, hA⟩
  apply le_antisymm
  · rw [hA]
    exact Matrix.rank_mul_le_right A (Q.serverSubmatrix j ({m}ᶜ))
  · exact Q.rank_serverSubmatrix_le_rank_stackedSubmatrix j ({m}ᶜ)

/-- For non-colluding ($T = 1$) robust or Byzantine PIR, single-server MDS reconstruction
$Q_{1:N}[\bar{m}] = A \cdot Q_j[\bar{m}]$ for all $j \in \mathrm{Fin}\ N$ implies the `max`
interference rank equality
$\mathrm{rank}\ Q_{1:N}[\bar{m}] = \max_{j \in \mathrm{Fin}\ N} \mathrm{rank}\ Q_j[\bar{m}]$. -/
theorem rank_stackedSubmatrix_eq_sup_server_of_mds_reconstruction
    {N M Lw : ℕ} {ℓ : Fin N → ℕ} {K : Type*} [CommRing K] [StrongRankCondition K]
    (Q : LinearPIRQuery N M Lw ℓ K) (m : Fin M)
    (hrec : ∀ j : Fin N,
      ∃ A : Matrix (LinearPIRQuery.StackedRow N ℓ) (Fin (ℓ j)) K,
        Q.stackedSubmatrix ({m}ᶜ) = A * Q.serverSubmatrix j ({m}ᶜ)) :
    (Q.stackedSubmatrix ({m}ᶜ)).rank =
      (Finset.univ.sup fun j : Fin N ↦ (Q.serverSubmatrix j ({m}ᶜ)).rank) := by
  have hall := rank_stackedSubmatrix_eq_server_of_mds_reconstruction Q m hrec
  by_cases hN : N = 0
  · subst hN
    have hle := (Q.stackedSubmatrix ({m}ᶜ)).rank_le_card_height
    have hcard : Fintype.card (LinearPIRQuery.StackedRow 0 ℓ) = 0 := Fintype.card_eq_zero
    rw [show (Q.stackedSubmatrix ({m}ᶜ)).rank = 0 by omega, Finset.univ_eq_empty, Finset.sup_empty]
    rfl
  · let j₀ : Fin N := ⟨0, Nat.pos_of_ne_zero hN⟩
    exact le_antisymm
      (hall j₀ ▸ Finset.le_sup
        (f := fun j : Fin N ↦ (Q.serverSubmatrix j ({m}ᶜ)).rank) (Finset.mem_univ j₀))
      (Q.sup_rank_serverSubmatrix_le_rank_stackedSubmatrix ({m}ᶜ))

/-- **Colluding Privacy Confirmation for Sun's Encoded Query Family**:
If a bijection $e : F \simeq F$ on the random-factor space intertwines the $T$-subset marginal
queries of `fun m f ↦ sunEncodedQuery (𝓜 m) (E m f)` between desired message indices $m$ and $m'$,
then the feasible random-factor sets for $m$ and $m'$ have equal cardinality for every subset
query realization $q_{\mathcal{T}}$. -/
theorem card_feasibleFactors_sunEncodedQuery_eq_of_marginal_equiv
    {N M Lw Lq : ℕ} {F K : Type*} [CommRing K] [Fintype F] [DecidableEq K]
    (𝓜 : Fin M → LinearPIRQuery N M Lw (fun _ ↦ Lq) K)
    (E : Fin M → F → (Fin M → Matrix (Fin Lw) (Fin Lw) K))
    (T_set : Finset (Fin N)) (m m' : Fin M) (e : F ≃ F)
    (he : ∀ f : F,
      subsetQuery (linearQueryConstructor (fun m₀ f₀ ↦ sunEncodedQuery (𝓜 m₀) (E m₀ f₀)))
        m' T_set (e f) =
      subsetQuery (linearQueryConstructor (fun m₀ f₀ ↦ sunEncodedQuery (𝓜 m₀) (E m₀ f₀)))
        m T_set f)
    (qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) K)) :
    (feasibleFactors (linearQueryConstructor (fun m₀ f₀ ↦ sunEncodedQuery (𝓜 m₀) (E m₀ f₀)))
      m T_set qT).card =
    (feasibleFactors (linearQueryConstructor (fun m₀ f₀ ↦ sunEncodedQuery (𝓜 m₀) (E m₀ f₀)))
      m' T_set qT).card := by
  refine Finset.card_nbij' (fun f ↦ e f) (fun f ↦ e.symm f) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_coe, mem_feasibleFactors_iff] at hf ⊢
    rw [he f, hf]
  · intro f hf
    simp only [Finset.mem_coe, mem_feasibleFactors_iff] at hf ⊢
    have h := he (e.symm f)
    rw [e.apply_symm_apply] at h
    exact h.symm.trans hf
  · intro f _
    exact e.symm_apply_apply f
  · intro f _
    exact e.apply_symm_apply f

/-- **Single-Server Privacy Confirmation for Sun's Encoded Query Family**:
If a bijection $e : F \simeq F$ on the random-factor space intertwines the single-server marginal
queries of `fun m f ↦ sunEncodedQuery (𝓜 m) (E m f)` at server $j$ between desired message
indices $m$ and $m'$, then the feasible random-factor sets for $m$ and $m'$ have equal cardinality
for every single-server query realization $q_j$. -/
theorem card_feasibleFactorsSingle_sunEncodedQuery_eq_of_marginal_equiv
    {N M Lw Lq : ℕ} {F K : Type*} [CommRing K] [Fintype F] [DecidableEq K]
    (𝓜 : Fin M → LinearPIRQuery N M Lw (fun _ ↦ Lq) K)
    (E : Fin M → F → (Fin M → Matrix (Fin Lw) (Fin Lw) K))
    (j : Fin N) (m m' : Fin M) (e : F ≃ F)
    (he : ∀ f : F,
      singleQuery (linearQueryConstructor (fun m₀ f₀ ↦ sunEncodedQuery (𝓜 m₀) (E m₀ f₀)))
        m' j (e f) =
      singleQuery (linearQueryConstructor (fun m₀ f₀ ↦ sunEncodedQuery (𝓜 m₀) (E m₀ f₀)))
        m j f)
    (qj : Fin M → Matrix (Fin Lq) (Fin Lw) K) :
    (feasibleFactorsSingle
      (linearQueryConstructor (fun m₀ f₀ ↦ sunEncodedQuery (𝓜 m₀) (E m₀ f₀))) m j qj).card =
    (feasibleFactorsSingle
      (linearQueryConstructor (fun m₀ f₀ ↦ sunEncodedQuery (𝓜 m₀) (E m₀ f₀))) m' j qj).card := by
  refine Finset.card_nbij' (fun f ↦ e f) (fun f ↦ e.symm f) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [Finset.mem_coe, mem_feasibleFactorsSingle_iff] at hf ⊢
    rw [he f, hf]
  · intro f hf
    simp only [Finset.mem_coe, mem_feasibleFactorsSingle_iff] at hf ⊢
    have h := he (e.symm f)
    rw [e.apply_symm_apply] at h
    exact h.symm.trans hf
  · intro f _
    exact e.symm_apply_apply f
  · intro f _
    exact e.apply_symm_apply f

/-- **Subset Privacy Monotonicity**:
If a query constructor $\psi : \mathrm{Fin}\ M \times F \to (\mathrm{Fin}\ N \to Q)$ has equal
feasible random-factor cardinalities across desired message indices for every $T$-element server
subset $\mathcal{T}_0$ ($T \le N$), then it also has equal feasible random-factor cardinalities for
every server subset $A \subseteq \mathrm{Fin}\ N$ of cardinality $|A| \le T$. -/
theorem card_feasibleFactors_of_subset
    {M N T : ℕ} {F Q : Type*} [Fintype F] [DecidableEq Q]
    (hTN : T ≤ N)
    (ψ : Fin M × F → (Fin N → Q))
    (hT : ∀ T₀ : Finset (Fin N), T₀.card = T →
      ∀ (m m' : Fin M) (qT : T₀ → Q),
        (feasibleFactors ψ m T₀ qT).card = (feasibleFactors ψ m' T₀ qT).card)
    {A : Finset (Fin N)} (hA : A.card ≤ T)
    (m m' : Fin M) (qA : A → Q) :
    (feasibleFactors ψ m A qA).card = (feasibleFactors ψ m' A qA).card := by
  classical
  have hcomp : T - A.card ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hcomp
  let T₀ : Finset (Fin N) := A ∪ B
  have hdisj : Disjoint A B :=
    Finset.disjoint_left.mpr fun j hjA hjB ↦ (Finset.mem_sdiff.mp (hB_sub hjB)).2 hjA
  have hAT₀ : A ⊆ T₀ := Finset.subset_union_left
  have hT₀_card : T₀.card = T := by
    rw [Finset.card_union_of_disjoint hdisj, hB_card]
    omega
  let Img : Finset (T₀ → Q) :=
    (Finset.univ.image (subsetQuery ψ m T₀)) ∪ (Finset.univ.image (subsetQuery ψ m' T₀))
  let Ext : Finset (T₀ → Q) := Img.filter fun qT ↦ ∀ j : A, qT ⟨j.1, hAT₀ j.2⟩ = qA j
  have hdecomp : ∀ m₀ : Fin M,
      (∀ f : F, subsetQuery ψ m₀ T₀ f ∈ Img) →
      (feasibleFactors ψ m₀ A qA).card =
        ∑ qT ∈ Ext, (feasibleFactors ψ m₀ T₀ qT).card := by
    intro m₀ hm₀
    have hEq : feasibleFactors ψ m₀ A qA = Ext.biUnion (fun qT ↦ feasibleFactors ψ m₀ T₀ qT) := by
      ext f
      simp only [mem_feasibleFactors_iff, Finset.mem_biUnion, Ext, Finset.mem_filter]
      constructor
      · intro hf
        refine ⟨subsetQuery ψ m₀ T₀ f, ⟨hm₀ f, fun j ↦ ?_⟩, rfl⟩
        simpa [subsetQuery_apply] using congr_fun hf j
      · rintro ⟨qT, ⟨_, hqT⟩, hf⟩
        funext j
        have hj := hqT j
        rw [← hf] at hj
        simpa [subsetQuery_apply] using hj
    rw [hEq, Finset.card_biUnion]
    intro q₁ _ q₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro f hf₁ hf₂
    rw [mem_feasibleFactors_iff] at hf₁ hf₂
    exact hne (hf₁.symm.trans hf₂)
  rw [hdecomp m (fun f ↦ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ f))),
    hdecomp m' (fun f ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ f)))]
  exact Finset.sum_congr rfl fun qT _ ↦ hT T₀ hT₀_card m m' qT

/-- Specialization of subset privacy monotonicity to single servers ($|A| = 1$): colluding privacy
at threshold $1 \le T \le N$ implies single-server privacy for every server $j \in \mathrm{Fin}\ N$.
-/
theorem card_feasibleFactorsSingle_of_colluding
    {M N T : ℕ} {F Q : Type*} [Fintype F] [DecidableEq Q]
    (hT1 : 1 ≤ T) (hTN : T ≤ N)
    (ψ : Fin M × F → (Fin N → Q))
    (hT : ∀ T₀ : Finset (Fin N), T₀.card = T →
      ∀ (m m' : Fin M) (qT : T₀ → Q),
        (feasibleFactors ψ m T₀ qT).card = (feasibleFactors ψ m' T₀ qT).card)
    (j : Fin N) (m m' : Fin M) (qj : Q) :
    (feasibleFactorsSingle ψ m j qj).card = (feasibleFactorsSingle ψ m' j qj).card := by
  let qA : ({j} : Finset (Fin N)) → Q := fun _ ↦ qj
  have hsing (m₀ : Fin M) :
      feasibleFactorsSingle ψ m₀ j qj = feasibleFactors ψ m₀ {j} qA := by
    ext f
    simp only [mem_feasibleFactorsSingle_iff, mem_feasibleFactors_iff, qA]
    exact ⟨fun h ↦ funext fun ⟨j', hj'⟩ ↦ Finset.mem_singleton.mp hj' ▸ h,
      fun h ↦ congr_fun h ⟨j, Finset.mem_singleton_self j⟩⟩
  rw [hsing m, hsing m']
  exact card_feasibleFactors_of_subset hTN ψ hT (by simpa using hT1) m m' qA

end SunConfirmationAndMonotonicity

end Papers.arxiv_2511_06003
