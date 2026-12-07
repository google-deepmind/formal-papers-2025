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

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2511_06003.CapacityExtensions
public import Papers.arxiv_2511_06003.SunTwoMsgPrivacy
public import Papers.arxiv_2511_06003.Counterexamples

import Mathlib.Tactic

/-!
# Adversarial Capacity Witnesses via 2-Message Vandermonde Sun–Jafar / Banawan–Ulukus PIR

Proves unconditional non-degenerate joint-hypothesis witness theorems for all three capacity
characterizations of `CapacityConverse` using the unified 2-message ($M = 2$) Vandermonde-encoded
linear PIR scheme `sunTwoMsgQuery`, together with an injective-constructor disproof of literal
Theorem 5 sufficiency:

1. **Colluding PIR (`T ≥ 2`)**: `witness_colludingCapacity_iff` (general $1 \le T < S$ and
   concrete $(S = 3, T = 2, M = 2)$ over $\mathbb{F}_{11}$).
2. **Robust PIR (`U > 0`)**: `witness_robustCapacity_iff` (general $2 \le S, U > 0$ at $T = 1$,
   $N = S + U$, and concrete $(S = 2, U = 1, M = 2)$ over $\mathbb{F}_7$).
3. **Byzantine PIR (`B > 0`)**: `witness_byzantineCapacity_iff` (general $2 \le S, B > 0$ at
   $T = 1$, $N = S + 2B$, and concrete $(S = 2, B = 1, M = 2)$ over $\mathbb{F}_{11}$), plus
   `sunTwoMsgQuery_isByzantineCorrectable` and
   `witness_byzantineCapacity_iff_of_isByzantineCorrectable` for `IsByzantineCorrectable`.
4. **Injective-Constructor Disproof of Literal Theorem 5 Sufficiency**:
   `disproof_literal_theorem5_sufficiency_injective` (general $1 \le T$, $T + 2 \le S$, $M = 2$)
   and `concrete_disproof_literal_theorem5_sufficiency_injective` (concrete $(S = 4, T = 2,
   M = 2)$ over $\mathbb{F}_{11}$), obtained by idle-server padding `sunTwoMsgQuery` from
   $S_0 = T + 1$ active servers to $S$ servers via `padIdleServers`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06003

open Matrix
open scoped BigOperators

section AdversarialCapacityWitnesses

private lemma downloadRate_sun_sq_eq_colludingCapacity_two {S T : ℕ} (hT : 1 ≤ T) (hTS : T < S) :
    ((S * S : ℕ) : ℝ) / ((S : ℝ) * (S + T : ℝ)) = colludingCapacity S T 2 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hST_pos : (0 : ℝ) < (S : ℝ) + (T : ℝ) := by positivity
  have hsub_ne : (S : ℝ) - (T : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hTS.ne')
  rw [colludingCapacity_def]
  push_cast
  have h1 : 1 - (T : ℝ) / (S : ℝ) = ((S : ℝ) - (T : ℝ)) / (S : ℝ) := by field_simp
  have h2 :
      1 - ((T : ℝ) / (S : ℝ)) ^ 2 = ((S : ℝ) - (T : ℝ)) * ((S : ℝ) + (T : ℝ)) / (S : ℝ) ^ 2 := by
    field_simp
    ring
  rw [h1, h2]
  field_simp

private lemma sum_expectedServerDownloadRank_pos_of_correctness
    {S M Lw Lq : ℕ} {F K : Type*} [Fintype F] [Nonempty F] [Field K]
    (hLw : 0 < Lw) (Q : Fin M → F → LinearPIRQuery S M Lw (fun _ ↦ Lq) K) (m : Fin M)
    (hcorr : ∀ f : F, (Q m f).SatisfiesCorrectnessCondition m) :
    0 < ∑ j : Fin S, expectedServerDownloadRank Q m j := by
  by_contra hnot
  have hzero : (∑ j : Fin S, expectedServerDownloadRank Q m j) = 0 :=
    le_antisymm (le_of_not_gt hnot)
      (Finset.sum_nonneg fun j _ ↦ expectedServerDownloadRank_nonneg Q m j)
  have hj0 : ∀ j : Fin S, expectedServerDownloadRank Q m j = 0 := fun j ↦
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ expectedServerDownloadRank_nonneg Q m i)).mp hzero j (Finset.mem_univ j)
  obtain ⟨f₀⟩ := ‹Nonempty F›
  have hrank0 : ∀ j : Fin S, ((Q m f₀).serverSubmatrix j Finset.univ).rank = 0 := by
    intro j
    have hdiv0 := hj0 j
    rw [expectedServerDownloadRank_def, div_eq_zero_iff] at hdiv0
    have hF_ne : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
    have hsum0 : (∑ f : F, (((Q m f).serverSubmatrix j Finset.univ).rank : ℝ)) = 0 :=
      hdiv0.resolve_right hF_ne
    have hf0 : (((Q m f₀).serverSubmatrix j Finset.univ).rank : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun f _ ↦ Nat.cast_nonneg _)).mp hsum0 f₀
        (Finset.mem_univ f₀)
    exact_mod_cast hf0
  obtain ⟨D, hD⟩ := hcorr f₀
  rw [LinearPIRQuery.mul_stackedMatrix_eq_targetBlockMatrix_iff] at hD
  have hblk0 : (Q m f₀).stackedBlock m = 0 := by
    ext ⟨j, r⟩ c
    have hsub0 : (Q m f₀).serverSubmatrix j Finset.univ = 0 := by
      have h := hrank0 j
      rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h
      ext r' c'
      have hv := congr_fun (LinearMap.congr_fun h (Pi.single c' 1)) r'
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hv
    have hentry := congr_fun (congr_fun hsub0 r) ⟨⟨m, Finset.mem_univ m⟩, c⟩
    simpa [LinearPIRQuery.stackedBlock_apply, LinearPIRQuery.serverSubmatrix_apply] using hentry
  have h10 : (1 : Matrix (Fin Lw) (Fin Lw) K) = 0 := by
    rw [← hD.1, hblk0, Matrix.mul_zero]
  have h01 := congr_fun (congr_fun h10 ⟨0, hLw⟩) ⟨0, hLw⟩
  simp at h01

private lemma downloadRate_eq_of_upper_and_sum_le
    {N : ℕ} (Lw : ℕ) (r : Fin N → ℝ)
    (cap : ℝ) (hle_cap : downloadRate (Lw : ℝ) r ≤ cap)
    (bound : ℝ) (hsum_pos : 0 < ∑ j : Fin N, r j)
    (hsum_le : (∑ j : Fin N, r j) ≤ bound)
    (hcap_eq : ((Lw : ℝ) / bound) = cap) :
    downloadRate (Lw : ℝ) r = cap := by
  apply le_antisymm hle_cap
  rw [downloadRate_def, ← hcap_eq]
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg Lw) hsum_pos hsum_le

/-- **Colluding PIR Capacity & Repaired Rank Verification (`N = S, 1 ≤ T < S, M = 2`)**:
for any finite field $K$ and injective evaluation map `z : Fin (S * S) → K`, `sunTwoMsgQuery hTS z`
achieves the exact colluding PIR capacity `colludingCapacity S T 2`, satisfies the repaired
colluding capacity rank condition, and satisfies all Table 2 conditions. -/
theorem sunTwoMsgQuery_colluding_capacity_and_rank
    {S T : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hT : 1 ≤ T) (hTS : T < S)
    {z : Fin (S * S) → K} (hz : Function.Injective z) :
    (∀ m : Fin 2,
      downloadRate ((S * S : ℕ) : ℝ) (expectedServerDownloadRank (sunTwoMsgQuery hTS z) m) =
        colludingCapacity S T 2) ∧
    (∀ (m : Fin 2) (f : SunTwoMsgFactor S T K),
      (sunTwoMsgQuery hTS z m f).SatisfiesRepairedColludingCapacityRankCondition T m) ∧
    SatisfiesTable2Conditions T (sunTwoMsgQuery hTS z) := by
  have : Nonempty (SunTwoMsgFactor S T K) := sunTwoMsgFactor_nonempty hTS
  have hLw : 0 < S * S := Nat.mul_pos (by omega) (by omega)
  have hcorr : ∀ (m : Fin 2) (f : SunTwoMsgFactor S T K),
      (sunTwoMsgQuery hTS z m f).SatisfiesCorrectnessCondition m :=
    sunTwoMsgQuery_satisfiesCorrectnessCondition_of_le hT hTS le_rfl hz
  have hpriv : ∀ (T_set : Finset (Fin S)), T_set.card = T →
      ∀ (m m' : Fin 2) (qT : T_set → (Fin 2 → Matrix (Fin (S + T)) (Fin (S * S)) K)),
        (feasibleFactors (linearQueryConstructor (sunTwoMsgQuery hTS z)) m T_set qT).card =
          (feasibleFactors (linearQueryConstructor (sunTwoMsgQuery hTS z)) m' T_set qT).card :=
    fun T_set hT_card m m' qT ↦
      card_feasibleFactors_sunTwoMsgQuery_eq hTS hz T_set hT_card m m' qT
  have hrate : ∀ m : Fin 2,
      downloadRate ((S * S : ℕ) : ℝ) (expectedServerDownloadRank (sunTwoMsgQuery hTS z) m) =
        colludingCapacity S T 2 := by
    intro m
    refine downloadRate_eq_of_upper_and_sum_le (S * S) _
      (colludingCapacity S T 2)
      (downloadRate_le_colludingCapacity (by decide : 1 ≤ 2) hT hTS hLw
        (sunTwoMsgQuery hTS z) hcorr hpriv m)
      ((S : ℝ) * (S + T : ℝ))
      (sum_expectedServerDownloadRank_pos_of_correctness hLw (sunTwoMsgQuery hTS z) m (hcorr m))
      ?_
      (by simpa using downloadRate_sun_sq_eq_colludingCapacity_two hT hTS)
    calc ∑ j : Fin S, expectedServerDownloadRank (sunTwoMsgQuery hTS z) m j
        ≤ ∑ _j : Fin S, (S + T : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ sunTwoMsgQuery_expectedServerDownloadRank_le hTS z m j
      _ = (S : ℝ) * (S + T : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrep : ∀ (m : Fin 2) (f : SunTwoMsgFactor S T K),
      (sunTwoMsgQuery hTS z m f).SatisfiesRepairedColludingCapacityRankCondition T m :=
    (forall_downloadRate_eq_colludingCapacity_iff (by decide : 1 ≤ 2) hT hTS hLw
      (sunTwoMsgQuery hTS z) hcorr hpriv).mp hrate
  exact ⟨hrate, hrep, ⟨hcorr, hpriv, fun m f ↦ (hrep m f).to_literal hTS.le⟩⟩

/-- **Exact Per-Server Expected Download Rank**: for `1 ≤ T < S` and injective
`z : Fin (S * S) → K`, every server `j : Fin S` has expected download rank `(S + T : ℝ)`. -/
theorem sunTwoMsgQuery_expectedServerDownloadRank_eq
    {S T : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hT : 1 ≤ T) (hTS : T < S)
    {z : Fin (S * S) → K} (hz : Function.Injective z)
    (m : Fin 2) (j : Fin S) :
    expectedServerDownloadRank (sunTwoMsgQuery hTS z) m j = (S + T : ℝ) := by
  have hrate := (sunTwoMsgQuery_colluding_capacity_and_rank hT hTS hz).1 m
  rw [downloadRate_def, ← downloadRate_sun_sq_eq_colludingCapacity_two hT hTS] at hrate
  have hLw_ne : ((S * S : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hST_pos : (0 : ℝ) < (S : ℝ) + (T : ℝ) := by positivity
  have hsum_eq : (∑ i : Fin S, expectedServerDownloadRank (sunTwoMsgQuery hTS z) m i) =
      ∑ _i : Fin S, (S + T : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_eq_div_iff] at hrate
    · exact (mul_right_injective₀ hLw_ne hrate).symm
    · by_contra h0
      rw [h0, div_zero] at hrate
      exact div_ne_zero hLw_ne (mul_pos hS_pos hST_pos).ne' hrate.symm
    · exact (mul_pos hS_pos hST_pos).ne'
  exact (Finset.sum_eq_sum_iff_of_le
    (fun i _ ↦ sunTwoMsgQuery_expectedServerDownloadRank_le hTS z m i)).mp
    hsum_eq j (Finset.mem_univ j)

/-- **Robust PIR Capacity & Repaired Rank Verification (`T = 1, N = S + U, 2 ≤ S, M = 2`)**:
for any finite field $K$ and injective evaluation map `z : Fin ((S + U) * S) → K`,
`sunTwoMsgQuery (T := 1) hTS z` achieves `robustCapacity S 2` on every $S$-server subset $\kappa$,
satisfies `SatisfiesRepairedRobustCapacityRankCondition`,
and satisfies `SatisfiesTable1Conditions`. -/
theorem sunTwoMsgQuery_robust_capacity_and_rank
    {S U : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hS : 2 ≤ S) {z : Fin ((S + U) * S) → K} (hz : Function.Injective z) :
    let hTS : 1 < S := by omega
    let Q := sunTwoMsgQuery (T := 1) hTS z
    (∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin 2),
      downloadRate ((S * S : ℕ) : ℝ)
        (expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m) =
        robustCapacity S 2) ∧
    (∀ (m : Fin 2) (f : SunTwoMsgFactor S 1 K),
      (Q m f).SatisfiesRepairedRobustCapacityRankCondition (U := U) m) ∧
    SatisfiesTable1Conditions S Q := by
  intro hTS Q
  have : Nonempty (SunTwoMsgFactor S 1 K) := sunTwoMsgFactor_nonempty hTS
  have hLw : 0 < S * S := Nat.mul_pos (by omega) (by omega)
  have hcorr_sub : ∀ (m : Fin 2) (f : SunTwoMsgFactor S 1 K)
      (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m :=
    fun m f κ e ↦ sunTwoMsgQuery_restrictServers_satisfiesCorrectnessCondition le_rfl hTS hz e m f
  have hcorr_full : ∀ (m : Fin 2) (f : SunTwoMsgFactor S 1 K),
      (Q m f).SatisfiesCorrectnessCondition m :=
    sunTwoMsgQuery_satisfiesCorrectnessCondition_of_le le_rfl hTS (Nat.le_add_right S U) hz
  have hpriv : ∀ (j : Fin (S + U)) (m m' : Fin 2)
      (qj : Fin 2 → Matrix (Fin (S + 1)) (Fin (S * S)) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card :=
    fun j m m' qj ↦
      card_feasibleFactorsSingle_sunTwoMsgQuery_eq hTS (Nat.le_add_right S U) hz j m m' qj
  have hrate : ∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin 2),
      downloadRate ((S * S : ℕ) : ℝ)
        (expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m) =
        robustCapacity S 2 := by
    intro κ e m
    refine downloadRate_eq_of_upper_and_sum_le (S * S) _
      (robustCapacity S 2)
      (robust_subset_downloadRate_le_robustCapacity hS (by decide : 1 ≤ 2) hLw Q
        hcorr_sub hpriv κ e m)
      ((S : ℝ) * (S + (1 : ℕ) : ℝ))
      (sum_expectedServerDownloadRank_pos_of_correctness hLw
        (fun m' f ↦ (Q m' f).restrictServers e) m (fun f ↦ hcorr_sub m f κ e))
      ?_
      (by simpa [colludingCapacity_one] using
        downloadRate_sun_sq_eq_colludingCapacity_two le_rfl hTS)
    calc ∑ j : Fin S,
          expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m j
        ≤ ∑ _j : Fin S, (S + (1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun j _ ↦
            sunTwoMsgQuery_restrictServers_expectedServerDownloadRank_le hTS z e m j
      _ = (S : ℝ) * (S + (1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrep : ∀ (m : Fin 2) (f : SunTwoMsgFactor S 1 K),
      (Q m f).SatisfiesRepairedRobustCapacityRankCondition (U := U) m :=
    (forall_robust_subset_downloadRate_eq_robustCapacity_iff hS (by decide : 1 ≤ 2) hLw Q
      hcorr_sub hpriv).mp hrate
  exact ⟨hrate, hrep, ⟨hcorr_full, hpriv, fun m f ↦ (hrep m f).to_literal⟩⟩

private lemma downloadRate_sun_sq_eq_byzantineCapacity_two
    {S B : ℕ} (hS : 2 ≤ S) :
    ((S * S : ℕ) : ℝ) / (((S + 2 * B : ℕ) : ℝ) * (S + (1 : ℕ) : ℝ)) =
      byzantineCapacity S B 2 := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1S : (1 : ℕ) < S := by omega
  have hrob := downloadRate_sun_sq_eq_colludingCapacity_two le_rfl h1S
  rw [colludingCapacity_one] at hrob
  rw [byzantineCapacity_def, ← hrob]
  push_cast
  field_simp

/-- **Byzantine PIR Capacity & Repaired Rank Verification (`T = 1, N = S + 2*B, 2 ≤ S, M = 2`)**:
for any finite field $K$ and injective evaluation map `z : Fin ((S + 2 * B) * S) → K`,
`sunTwoMsgQuery (T := 1) hTS z` achieves `byzantineCapacity S B 2`, satisfies
`SatisfiesRepairedByzantineCapacityRankCondition`, and satisfies `SatisfiesTable1Conditions`. -/
theorem sunTwoMsgQuery_byzantine_capacity_and_rank
    {S B : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hS : 2 ≤ S) {z : Fin ((S + 2 * B) * S) → K} (hz : Function.Injective z) :
    let hTS : 1 < S := by omega
    let Q := sunTwoMsgQuery (T := 1) hTS z
    (∀ m : Fin 2,
      downloadRate ((S * S : ℕ) : ℝ) (expectedServerDownloadRank Q m) =
        byzantineCapacity S B 2) ∧
    (∀ (m : Fin 2) (f : SunTwoMsgFactor S 1 K),
      (Q m f).SatisfiesRepairedByzantineCapacityRankCondition (B := B) m) ∧
    SatisfiesTable1Conditions S Q := by
  intro hTS Q
  have : Nonempty (SunTwoMsgFactor S 1 K) := sunTwoMsgFactor_nonempty hTS
  have hLw : 0 < S * S := Nat.mul_pos (by omega) (by omega)
  have hcorr_sub : ∀ (m : Fin 2) (f : SunTwoMsgFactor S 1 K)
      (κ : Finset (Fin (S + 2 * B))) (e : Fin S ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m :=
    fun m f κ e ↦ sunTwoMsgQuery_restrictServers_satisfiesCorrectnessCondition le_rfl hTS hz e m f
  have hcorr_full : ∀ (m : Fin 2) (f : SunTwoMsgFactor S 1 K),
      (Q m f).SatisfiesCorrectnessCondition m :=
    sunTwoMsgQuery_satisfiesCorrectnessCondition_of_le le_rfl hTS (Nat.le_add_right S (2 * B)) hz
  have hpriv : ∀ (j : Fin (S + 2 * B)) (m m' : Fin 2)
      (qj : Fin 2 → Matrix (Fin (S + 1)) (Fin (S * S)) K),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card :=
    fun j m m' qj ↦
      card_feasibleFactorsSingle_sunTwoMsgQuery_eq hTS (Nat.le_add_right S (2 * B)) hz j m m' qj
  have hrate : ∀ m : Fin 2,
      downloadRate ((S * S : ℕ) : ℝ) (expectedServerDownloadRank Q m) =
        byzantineCapacity S B 2 := by
    intro m
    refine downloadRate_eq_of_upper_and_sum_le (S * S) _
      (byzantineCapacity S B 2)
      (byzantine_downloadRate_le_byzantineCapacity hS (by decide : 1 ≤ 2) hLw Q
        hcorr_sub hpriv m)
      (((S + 2 * B : ℕ) : ℝ) * (S + (1 : ℕ) : ℝ))
      (sum_expectedServerDownloadRank_pos_of_correctness hLw Q m (hcorr_full m))
      ?_
      (by simpa using downloadRate_sun_sq_eq_byzantineCapacity_two (B := B) hS)
    calc ∑ j : Fin (S + 2 * B), expectedServerDownloadRank Q m j
        ≤ ∑ _j : Fin (S + 2 * B), (S + (1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun j _ ↦ sunTwoMsgQuery_expectedServerDownloadRank_le hTS z m j
      _ = ((S + 2 * B : ℕ) : ℝ) * (S + (1 : ℕ) : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hrep : ∀ (m : Fin 2) (f : SunTwoMsgFactor S 1 K),
      (Q m f).SatisfiesRepairedByzantineCapacityRankCondition (B := B) m :=
    (forall_byzantine_downloadRate_eq_byzantineCapacity_iff hS (by decide : 1 ≤ 2) hLw Q
      hcorr_sub hpriv).mp hrate
  exact ⟨hrate, hrep, ⟨hcorr_full, hpriv, fun m f ↦ (hrep m f).to_literal⟩⟩

/-- Existence of a prime field `ZMod p` of size `p ≥ n` together with the canonical injective
evaluation map `i ↦ (i : ZMod p)` on `Fin n`. -/
theorem exists_prime_field_inj_eval (n : ℕ) :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)),
      n ≤ p ∧ Function.Injective (fun i : Fin n ↦ (i : ZMod p)) := by
  obtain ⟨p, hnp, hp⟩ := Nat.exists_infinite_primes n
  have : Fact (Nat.Prime p) := ⟨hp⟩
  refine ⟨p, ⟨hp⟩, hnp, fun i j hEq ↦ ?_⟩
  have hval := congr_arg ZMod.val hEq
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.2 hnp),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le j.2 hnp)] at hval
  exact Fin.ext hval

/-- **Unconditional Joint-Hypothesis Witness for Colluding PIR
(`forall_downloadRate_eq_colludingCapacity_iff`)**:
for every `1 ≤ T < S` (including `T ≥ 2`), there exists a finite field `K`, nonempty finite random
factor type `F`, and linear PIR query family `Q` satisfying correctness, `T`-colluding privacy,
injectivity of `linearQueryConstructor Q`, exact capacity achievement `colludingCapacity S T 2`,
repaired colluding capacity rank conditions, and Table 2 conditions. -/
theorem witness_colludingCapacity_iff
    {S T : ℕ} (hT : 1 ≤ T) (hTS : T < S) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (F : Type) (_ : Fintype F) (_ : Nonempty F)
      (Q : Fin 2 → F → LinearPIRQuery S 2 (S * S) (fun _ ↦ S + T) K),
      (∀ m f, (Q m f).SatisfiesCorrectnessCondition m) ∧
      (∀ T_set : Finset (Fin S), T_set.card = T →
        ∀ (m m' : Fin 2) (qT : T_set → (Fin 2 → Matrix (Fin (S + T)) (Fin (S * S)) K)),
          (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
            (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card) ∧
      Function.Injective (linearQueryConstructor Q) ∧
      (∀ m : Fin 2,
        downloadRate ((S * S : ℕ) : ℝ) (expectedServerDownloadRank Q m) =
          colludingCapacity S T 2) ∧
      (∀ (m : Fin 2) (f : F),
        (Q m f).SatisfiesRepairedColludingCapacityRankCondition T m) ∧
      SatisfiesTable2Conditions T Q := by
  obtain ⟨p, hp, _, hz⟩ := exists_prime_field_inj_eval (S * S)
  let _ := hp
  have : Nonempty (SunTwoMsgFactor S T (ZMod p)) := sunTwoMsgFactor_nonempty hTS
  let Q := sunTwoMsgQuery hTS (fun i : Fin (S * S) ↦ (i : ZMod p))
  have hcap := sunTwoMsgQuery_colluding_capacity_and_rank hT hTS hz
  exact ⟨ZMod p, inferInstance, inferInstance, inferInstance,
    SunTwoMsgFactor S T (ZMod p), inferInstance, inferInstance, Q,
    hcap.2.2.1, hcap.2.2.2.1,
    linearQueryConstructor_sunTwoMsgQuery_injective hTS le_rfl hz,
    hcap.1, hcap.2.1, hcap.2.2⟩

/-- Scoped primality fact for `7` used by concrete witness constructions over `ZMod 7`. -/
scoped instance instFactPrime7 : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Scoped primality fact for `11` used by concrete witness constructions over `ZMod 11`. -/
scoped instance instFactPrime11 : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Concrete Non-Degenerate Colluding PIR Witness (`S = 3, T = 2, M = 2`) over `ZMod 11`**. -/
theorem concrete_witness_colludingCapacity_iff :
    let Q := sunTwoMsgQuery (N := 3) (S := 3) (T := 2) (K := ZMod 11) (by decide)
      (fun i : Fin (3 * 3) ↦ (i : ZMod 11))
    (∀ m f, (Q m f).SatisfiesCorrectnessCondition m) ∧
    (∀ T_set : Finset (Fin 3), T_set.card = 2 →
      ∀ (m m' : Fin 2) (qT : T_set → (Fin 2 → Matrix (Fin (3 + 2)) (Fin (3 * 3)) (ZMod 11))),
        (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
          (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card) ∧
    Function.Injective (linearQueryConstructor Q) ∧
    (∀ m : Fin 2,
      downloadRate ((3 * 3 : ℕ) : ℝ) (expectedServerDownloadRank Q m) =
        colludingCapacity 3 2 2) ∧
    (∀ (m : Fin 2) (f : SunTwoMsgFactor 3 2 (ZMod 11)),
      (Q m f).SatisfiesRepairedColludingCapacityRankCondition 2 m) ∧
    SatisfiesTable2Conditions 2 Q := by
  have hz : Function.Injective (fun i : Fin (3 * 3) ↦ (i : ZMod 11)) := by
    intro i j hEq
    have hval := congr_arg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext hval
  have hcap := sunTwoMsgQuery_colluding_capacity_and_rank (by decide : 1 ≤ 2) (by decide : 2 < 3) hz
  exact ⟨hcap.2.2.1, hcap.2.2.2.1,
    linearQueryConstructor_sunTwoMsgQuery_injective (by decide : 2 < 3) le_rfl hz,
    hcap.1, hcap.2.1, hcap.2.2⟩

/-- **Unconditional Joint-Hypothesis Witness for Robust PIR
(`forall_robust_subset_downloadRate_eq_robustCapacity_iff`)**:
for every `2 ≤ S` and `U : ℕ` (including `U > 0`), there exists a finite field `K`, nonempty finite
random factor type `F`, and linear PIR query family `Q` over `S + U` servers satisfying
`S`-subset correctness, single-server privacy, injectivity of `linearQueryConstructor Q`,
exact subset capacity achievement `robustCapacity S 2`, repaired robust capacity rank conditions,
and Table 1 conditions. -/
theorem witness_robustCapacity_iff
    {S : ℕ} (hS : 2 ≤ S) (U : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (F : Type) (_ : Fintype F) (_ : Nonempty F)
      (Q : Fin 2 → F → LinearPIRQuery (S + U) 2 (S * S) (fun _ ↦ S + 1) K),
      (∀ (m : Fin 2) (f : F) (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ),
        ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m) ∧
      (∀ (j : Fin (S + U)) (m m' : Fin 2)
          (qj : Fin 2 → Matrix (Fin (S + 1)) (Fin (S * S)) K),
        (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
          (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) ∧
      Function.Injective (linearQueryConstructor Q) ∧
      (∀ (κ : Finset (Fin (S + U))) (e : Fin S ≃ κ) (m : Fin 2),
        downloadRate ((S * S : ℕ) : ℝ)
          (expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m) =
          robustCapacity S 2) ∧
      (∀ (m : Fin 2) (f : F),
        (Q m f).SatisfiesRepairedRobustCapacityRankCondition (U := U) m) ∧
      SatisfiesTable1Conditions S Q := by
  obtain ⟨p, hp, _, hz⟩ := exists_prime_field_inj_eval ((S + U) * S)
  let _ := hp
  have hTS : 1 < S := by omega
  have : Nonempty (SunTwoMsgFactor S 1 (ZMod p)) := sunTwoMsgFactor_nonempty hTS
  let Q := sunTwoMsgQuery (T := 1) hTS (fun i : Fin ((S + U) * S) ↦ (i : ZMod p))
  have hcap := sunTwoMsgQuery_robust_capacity_and_rank (U := U) hS hz
  exact ⟨ZMod p, inferInstance, inferInstance, inferInstance,
    SunTwoMsgFactor S 1 (ZMod p), inferInstance, inferInstance, Q,
    fun m f κ e ↦ sunTwoMsgQuery_restrictServers_satisfiesCorrectnessCondition le_rfl hTS hz e m f,
    hcap.2.2.2.1,
    linearQueryConstructor_sunTwoMsgQuery_injective hTS (Nat.le_add_right S U) hz,
    hcap.1, hcap.2.1, hcap.2.2⟩

/-- **Concrete Non-Degenerate Robust PIR Witness (`S = 2, U = 1, M = 2`) over `ZMod 7`**. -/
theorem concrete_witness_robustCapacity_iff :
    let Q := sunTwoMsgQuery (N := 2 + 1) (S := 2) (T := 1) (K := ZMod 7) (by decide)
      (fun i : Fin ((2 + 1) * 2) ↦ (i : ZMod 7))
    (∀ (m : Fin 2) (f : SunTwoMsgFactor 2 1 (ZMod 7))
        (κ : Finset (Fin (2 + 1))) (e : Fin 2 ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m) ∧
    (∀ (j : Fin (2 + 1)) (m m' : Fin 2)
        (qj : Fin 2 → Matrix (Fin (2 + 1)) (Fin (2 * 2)) (ZMod 7)),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) ∧
    Function.Injective (linearQueryConstructor Q) ∧
    (∀ (κ : Finset (Fin (2 + 1))) (e : Fin 2 ≃ κ) (m : Fin 2),
      downloadRate ((2 * 2 : ℕ) : ℝ)
        (expectedServerDownloadRank (fun m' f ↦ (Q m' f).restrictServers e) m) =
        robustCapacity 2 2) ∧
    (∀ (m : Fin 2) (f : SunTwoMsgFactor 2 1 (ZMod 7)),
      (Q m f).SatisfiesRepairedRobustCapacityRankCondition (U := 1) m) ∧
    SatisfiesTable1Conditions 2 Q := by
  have hz : Function.Injective (fun i : Fin ((2 + 1) * 2) ↦ (i : ZMod 7)) := by
    intro i j hEq
    have hval := congr_arg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext hval
  have hcap := sunTwoMsgQuery_robust_capacity_and_rank (U := 1) (by decide : 2 ≤ 2) hz
  exact ⟨fun m f κ e ↦
      sunTwoMsgQuery_restrictServers_satisfiesCorrectnessCondition
        le_rfl (by decide : 1 < 2) hz e m f,
    hcap.2.2.2.1,
    linearQueryConstructor_sunTwoMsgQuery_injective (by decide : 1 < 2) (by decide : 2 ≤ 2 + 1) hz,
    hcap.1, hcap.2.1, hcap.2.2⟩

/-- **Unconditional Joint-Hypothesis Witness for Byzantine PIR
(`forall_byzantine_downloadRate_eq_byzantineCapacity_iff`)**:
for every `2 ≤ S` and `B : ℕ` (including `B > 0`), there exists a finite field `K`, nonempty finite
random factor type `F`, and linear PIR query family `Q` over `S + 2 * B` servers satisfying
`S`-subset correctness, single-server privacy, injectivity of `linearQueryConstructor Q`,
exact capacity achievement `byzantineCapacity S B 2`, repaired Byzantine capacity rank conditions,
and Table 1 conditions. -/
theorem witness_byzantineCapacity_iff
    {S : ℕ} (hS : 2 ≤ S) (B : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (F : Type) (_ : Fintype F) (_ : Nonempty F)
      (Q : Fin 2 → F → LinearPIRQuery (S + 2 * B) 2 (S * S) (fun _ ↦ S + 1) K),
      (∀ (m : Fin 2) (f : F) (κ : Finset (Fin (S + 2 * B))) (e : Fin S ≃ κ),
        ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m) ∧
      (∀ (j : Fin (S + 2 * B)) (m m' : Fin 2)
          (qj : Fin 2 → Matrix (Fin (S + 1)) (Fin (S * S)) K),
        (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
          (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) ∧
      Function.Injective (linearQueryConstructor Q) ∧
      (∀ m : Fin 2,
        downloadRate ((S * S : ℕ) : ℝ) (expectedServerDownloadRank Q m) =
          byzantineCapacity S B 2) ∧
      (∀ (m : Fin 2) (f : F),
        (Q m f).SatisfiesRepairedByzantineCapacityRankCondition (B := B) m) ∧
      SatisfiesTable1Conditions S Q := by
  obtain ⟨p, hp, _, hz⟩ := exists_prime_field_inj_eval ((S + 2 * B) * S)
  let _ := hp
  have hTS : 1 < S := by omega
  have : Nonempty (SunTwoMsgFactor S 1 (ZMod p)) := sunTwoMsgFactor_nonempty hTS
  let Q := sunTwoMsgQuery (T := 1) hTS (fun i : Fin ((S + 2 * B) * S) ↦ (i : ZMod p))
  have hcap := sunTwoMsgQuery_byzantine_capacity_and_rank (B := B) hS hz
  exact ⟨ZMod p, inferInstance, inferInstance, inferInstance,
    SunTwoMsgFactor S 1 (ZMod p), inferInstance, inferInstance, Q,
    fun m f κ e ↦ sunTwoMsgQuery_restrictServers_satisfiesCorrectnessCondition le_rfl hTS hz e m f,
    hcap.2.2.2.1,
    linearQueryConstructor_sunTwoMsgQuery_injective hTS (Nat.le_add_right S (2 * B)) hz,
    hcap.1, hcap.2.1, hcap.2.2⟩

/-- **Concrete Non-Degenerate Byzantine PIR Witness (`S = 2, B = 1, M = 2`) over `ZMod 11`**. -/
theorem concrete_witness_byzantineCapacity_iff :
    let Q := sunTwoMsgQuery (N := 2 + 2 * 1) (S := 2) (T := 1) (K := ZMod 11) (by decide)
      (fun i : Fin ((2 + 2 * 1) * 2) ↦ (i : ZMod 11))
    (∀ (m : Fin 2) (f : SunTwoMsgFactor 2 1 (ZMod 11))
        (κ : Finset (Fin (2 + 2 * 1))) (e : Fin 2 ≃ κ),
      ((Q m f).restrictServers e).SatisfiesCorrectnessCondition m) ∧
    (∀ (j : Fin (2 + 2 * 1)) (m m' : Fin 2)
        (qj : Fin 2 → Matrix (Fin (2 + 1)) (Fin (2 * 2)) (ZMod 11)),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) ∧
    Function.Injective (linearQueryConstructor Q) ∧
    (∀ m : Fin 2,
      downloadRate ((2 * 2 : ℕ) : ℝ) (expectedServerDownloadRank Q m) =
        byzantineCapacity 2 1 2) ∧
    (∀ (m : Fin 2) (f : SunTwoMsgFactor 2 1 (ZMod 11)),
      (Q m f).SatisfiesRepairedByzantineCapacityRankCondition (B := 1) m) ∧
    SatisfiesTable1Conditions 2 Q := by
  have hz : Function.Injective (fun i : Fin ((2 + 2 * 1) * 2) ↦ (i : ZMod 11)) := by
    intro i j hEq
    have hval := congr_arg ZMod.val hEq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact Fin.ext hval
  have hcap := sunTwoMsgQuery_byzantine_capacity_and_rank (B := 1) (by decide : 2 ≤ 2) hz
  exact ⟨fun m f κ e ↦
      sunTwoMsgQuery_restrictServers_satisfiesCorrectnessCondition
        le_rfl (by decide : 1 < 2) hz e m f,
    hcap.2.2.2.1,
    linearQueryConstructor_sunTwoMsgQuery_injective
      (by decide : 1 < 2) (by decide : 2 ≤ 2 + 2 * 1) hz,
    hcap.1, hcap.2.1, hcap.2.2⟩

/-- Direct producer of `LinearPIRQuery.IsByzantineCorrectable` for the $T = 1$ Vandermonde-encoded
2-message Sun–Jafar / Banawan–Ulukus scheme `sunTwoMsgQuery` across $S + 2B$ servers. -/
theorem sunTwoMsgQuery_isByzantineCorrectable
    {S B : ℕ} {K : Type*} [Field K] (hTS : 1 < S)
    {z : Fin ((S + 2 * B) * S) → K} (hz : Function.Injective z)
    (m : Fin 2) (f : SunTwoMsgFactor S 1 K) :
    (sunTwoMsgQuery (N := S + 2 * B) (S := S) (T := 1) hTS z m f).IsByzantineCorrectable S B m :=
  ((sunTwoMsgQuery (N := S + 2 * B) (S := S) (T := 1) hTS z m
    f).isByzantineCorrectable_iff_forall_subset_correctness m).mpr
    fun _ e ↦ sunTwoMsgQuery_restrictServers_satisfiesCorrectnessCondition le_rfl hTS hz e m f

/-- **Unconditional Joint-Hypothesis Witness for Byzantine PIR under `IsByzantineCorrectable`**
(`forall_byzantine_downloadRate_eq_byzantineCapacity_iff_of_isByzantineCorrectable`). -/
theorem witness_byzantineCapacity_iff_of_isByzantineCorrectable
    {S : ℕ} (hS : 2 ≤ S) (B : ℕ) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (F : Type) (_ : Fintype F) (_ : Nonempty F)
      (Q : Fin 2 → F → LinearPIRQuery (S + 2 * B) 2 (S * S) (fun _ ↦ S + 1) K),
      (∀ (m : Fin 2) (f : F), (Q m f).IsByzantineCorrectable S B m) ∧
      (∀ (j : Fin (S + 2 * B)) (m m' : Fin 2)
          (qj : Fin 2 → Matrix (Fin (S + 1)) (Fin (S * S)) K),
        (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
          (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) ∧
      Function.Injective (linearQueryConstructor Q) ∧
      (∀ m : Fin 2,
        downloadRate ((S * S : ℕ) : ℝ) (expectedServerDownloadRank Q m) =
          byzantineCapacity S B 2) ∧
      (∀ (m : Fin 2) (f : F),
        (Q m f).SatisfiesRepairedByzantineCapacityRankCondition (B := B) m) ∧
      SatisfiesTable1Conditions S Q := by
  obtain ⟨p, hp, _, hz⟩ := exists_prime_field_inj_eval ((S + 2 * B) * S)
  let _ := hp
  have hTS : 1 < S := by omega
  have : Nonempty (SunTwoMsgFactor S 1 (ZMod p)) := sunTwoMsgFactor_nonempty hTS
  let Q := sunTwoMsgQuery (T := 1) hTS (fun i : Fin ((S + 2 * B) * S) ↦ (i : ZMod p))
  have hcap := sunTwoMsgQuery_byzantine_capacity_and_rank (B := B) hS hz
  exact ⟨ZMod p, inferInstance, inferInstance, inferInstance,
    SunTwoMsgFactor S 1 (ZMod p), inferInstance, inferInstance, Q,
    fun m f ↦ sunTwoMsgQuery_isByzantineCorrectable hTS hz m f,
    hcap.2.2.2.1,
    linearQueryConstructor_sunTwoMsgQuery_injective hTS (Nat.le_add_right S (2 * B)) hz,
    hcap.1, hcap.2.1, hcap.2.2⟩

end AdversarialCapacityWitnesses

section InjectiveTheorem5Counterexample

/-- Idle-server padding preserves injectivity of `linearQueryConstructor`. -/
theorem linearQueryConstructor_padIdleServers_injective
    {S₀ S M Lw Lq : ℕ} {F R : Type*} [Zero R]
    (hS : S₀ ≤ S) (Q₀ : Fin M → F → LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R)
    (hinj : Function.Injective (linearQueryConstructor Q₀)) :
    Function.Injective (linearQueryConstructor (fun m f ↦ padIdleServers hS (Q₀ m f))) := by
  intro x₁ x₂ hEq
  refine hinj (funext fun j₀ ↦ funext fun k ↦ ?_)
  have hj₀ : ((Fin.castLE hS j₀ : Fin S) : ℕ) < S₀ := j₀.2
  simpa [linearQueryConstructor_apply, padIdleServers_block_of_lt hS _ hj₀] using
    congr_fun (congr_fun hEq (Fin.castLE hS j₀)) k

private lemma colludingCapacity_lt_of_lt_two
    {S₀ S T : ℕ} (hT : 1 ≤ T) (hTS₀ : T < S₀) (hS₀S : S₀ < S) :
    colludingCapacity S₀ T 2 < colludingCapacity S T 2 := by
  have heq (n : ℕ) (hn : T < n) : colludingCapacity n T 2 = (n : ℝ) / ((n : ℝ) + (T : ℝ)) := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← downloadRate_sun_sq_eq_colludingCapacity_two hT hn]; push_cast; field_simp
  rw [heq S₀ hTS₀, heq S (lt_trans hTS₀ hS₀S),
    div_lt_div_iff₀ (by positivity : (0 : ℝ) < S₀ + T) (by positivity : (0 : ℝ) < S + T)]
  nlinarith [show (0 : ℝ) < T by positivity, show (S₀ : ℝ) < S by exact_mod_cast hS₀S]

private lemma not_repairedColluding_padIdleServers_sunTwoMsg
    {S T : ℕ} {K : Type*} [Field K] (hT : 1 ≤ T) (hTS : T + 2 ≤ S)
    {z : Fin ((T + 1) * (T + 1)) → K} (hz : Function.Injective z)
    (m : Fin 2) (f : SunTwoMsgFactor (T + 1) T K) :
    ¬ (padIdleServers (by omega : T + 1 ≤ S)
        (sunTwoMsgQuery (Nat.lt_succ_self T) z m f)).SatisfiesRepairedColludingCapacityRankCondition
          T m := by
  classical
  intro hrep
  let S₀ : ℕ := T + 1
  have hTS₀ : T < S₀ := Nat.lt_succ_self T
  have hS₀S : S₀ ≤ S := by omega
  let Q := padIdleServers hS₀S (sunTwoMsgQuery hTS₀ z m f)
  let rowOfSlot : Fin S₀ → Fin (S₀ + T) := fun s ↦
    if m = 0 then ⟨T + s.1, by omega⟩
    else if hs : s.1 < T then ⟨s.1, by omega⟩ else ⟨T + s.1, by omega⟩
  have hrow_inj : Function.Injective rowOfSlot := fun s₁ s₂ hEq ↦ by
    have hv := congr_arg Fin.val hEq
    by_cases hm : m = 0 <;> simp only [rowOfSlot, hm, ↓reduceIte] at hv
    · exact Fin.ext (by omega)
    · split_ifs at hv <;> dsimp at hv <;> exact Fin.ext (by omega)
  let eTS : Fin T × Fin S₀ ≃ Fin (T * S₀) := finProdFinEquiv
  let idxT : Fin (T * S₀) → Fin (S₀ * S₀) := fun p ↦
    sunSlot (Fin.castLE hTS₀.le (eTS.symm p).1) (eTS.symm p).2
  have hidxT : Function.Injective idxT := fun p₁ p₂ h ↦ by
    have hp := @sunSlot_injective S₀ S₀ (Fin.castLE hTS₀.le (eTS.symm p₁).1, (eTS.symm p₁).2)
      (Fin.castLE hTS₀.le (eTS.symm p₂).1, (eTS.symm p₂).2) h
    exact eTS.symm.injective (Prod.ext
      (Fin.castLE_injective hTS₀.le (Prod.mk.inj hp).1) (Prod.mk.inj hp).2)
  let VintT : Matrix (Fin (T * S₀)) (Fin (T * S₀)) K := (sunVInt (T := T) z).submatrix idxT id
  let rowMap : Fin (T * S₀) → LinearPIRQuery.StackedRow S (fun _ ↦ S₀ + T) := fun p ↦
    ⟨Fin.castLE (le_trans hTS₀.le hS₀S) (eTS.symm p).1, rowOfSlot (eTS.symm p).2⟩
  let colMap : Fin (S₀ * S₀) → LinearPIRQuery.SubsetCol ({m}ᶜ) (S₀ * S₀) := fun c ↦
    (⟨if m = 0 then 1 else 0, by rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl <;> decide⟩, c)
  have hsub_eq : (Q.stackedSubmatrix ({m}ᶜ)).submatrix rowMap colMap = VintT * f.2.1 := by
    ext p c; obtain ⟨⟨t, s⟩, rfl⟩ := eTS.surjective p; dsimp only [VintT]
    rw [← submatrix_mul_left_id (sunVInt (T := T) z) f.2.1 idxT]
    simp only [Matrix.submatrix_apply, LinearPIRQuery.stackedSubmatrix_apply, rowMap, colMap,
      Equiv.symm_apply_apply, id_eq, idxT, Q]
    rw [padIdleServers_block_of_lt hS₀S _ (lt_trans t.2 hTS₀), sunTwoMsgQuery_block_apply]
    rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
    · simp only [↓reduceIte, rowOfSlot, Fin.isValue, zero_ne_one, one_ne_zero]
      by_cases hr2 : T + s.1 < 2 * T <;>
        simp only [show ¬(T + s.1 < T) by omega, hr2, ↓reduceDIte, Nat.add_sub_cancel_left] <;> rfl
    · simp only [Fin.isValue, one_ne_zero, ↓reduceIte, rowOfSlot]
      by_cases hs : s.1 < T
      · simp only [hs, ↓reduceDIte]; rfl
      · simp only [hs, show ¬(T + s.1 < T) by omega, show ¬(T + s.1 < 2 * T) by omega,
          ↓reduceDIte, Nat.add_sub_cancel_left]; rfl
  have hlow : T * S₀ ≤ (Q.stackedSubmatrix ({m}ᶜ)).rank := by
    have hrk : (VintT * f.2.1).rank = T * S₀ := by
      rw [Matrix.rank_mul_eq_right_of_isUnit_det VintT f.2.1
        (isUnit_det_sunVInt_submatrix hz hidxT), f.2.2]
    rw [← hrk, ← hsub_eq]; exact Matrix.rank_submatrix_le _ _ _
  let j_idle : Fin S := ⟨S₀, by omega⟩
  obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.erase j_idle) (n := T - 1) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega)
  have hjA : j_idle ∉ A := fun h ↦ (Finset.mem_erase.mp (hAsub h)).1 rfl
  let T_set : Finset (Fin S) := insert j_idle A
  let B : Matrix (A × Fin S₀) (LinearPIRQuery.SubsetCol ({m}ᶜ) (S₀ * S₀)) K :=
    Matrix.of fun ⟨j, s⟩ kc ↦ Q.block j.1 kc.1.1 (rowOfSlot s) kc.2
  let P : Matrix (LinearPIRQuery.SubsetRow (fun _ ↦ S₀ + T) T_set) (A × Fin S₀) K :=
    Matrix.of fun jr js ↦ if jr.1.1 = js.1.1 ∧ jr.2 = rowOfSlot js.2 then 1 else 0
  have hfac : Q.subsetSubmatrix T_set ({m}ᶜ) = P * B := by
    ext ⟨j, r⟩ kc
    have hr_lt : r.1 < S₀ + T := r.2
    simp only [LinearPIRQuery.subsetSubmatrix_apply, Matrix.mul_apply, P, B, Matrix.of_apply]
    by_cases hhit : j.1 ∈ A ∧ ∃ s : Fin S₀, rowOfSlot s = r
    · rcases hhit with ⟨hjA_mem, s, hs⟩
      rw [Finset.sum_eq_single (⟨j.1, hjA_mem⟩, s)]
      · simp [hs]
      · intro js _ hjs
        simp [show ¬(j.1 = js.1.1 ∧ r = rowOfSlot js.2) from fun ⟨h1, h2⟩ ↦
          hjs (Prod.ext (Subtype.ext h1.symm) (hrow_inj (hs.trans h2)).symm)]
      · exact fun hmem ↦ (hmem (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero fun js _ ↦ by
        simp [show ¬(j.1 = js.1.1 ∧ r = rowOfSlot js.2) from fun ⟨h1, h2⟩ ↦
          hhit ⟨h1 ▸ js.1.2, js.2, h2.symm⟩]]
      by_cases hjlt : (j.1 : ℕ) < S₀
      · have hjA_mem : j.1 ∈ A := (Finset.mem_insert.mp j.2).resolve_left fun h ↦ by
          have : (j.1 : ℕ) = S₀ := congr_arg Fin.val h; omega
        have hrow : ¬∃ s : Fin S₀, rowOfSlot s = r := fun h ↦ hhit ⟨hjA_mem, h⟩
        simp only [Q, padIdleServers_block_of_lt hS₀S _ hjlt, sunTwoMsgQuery_block_apply]
        have hkm : kc.1.1 ≠ m := Finset.notMem_singleton.mp (Finset.mem_compl.mp kc.1.2)
        rcases (by omega : m = 0 ∨ m = 1) with rfl | rfl
        · have hr1 : r.1 < T := by
            by_contra hge; exact hrow ⟨⟨r.1 - T, by omega⟩, Fin.ext (by simp [rowOfSlot]; omega)⟩
          simp [show kc.1.1 = 1 by omega, hr1]
        · have hr1 : ¬r.1 < T := fun h ↦
            hrow ⟨⟨r.1, lt_trans h hTS₀⟩, Fin.ext (by simp [rowOfSlot, h])⟩
          have hr2 : r.1 < 2 * T := by
            by_contra hge; exact hrow ⟨⟨r.1 - T, by omega⟩, Fin.ext (by
              simp [rowOfSlot, show ¬(r.1 - T < T) by omega]; omega)⟩
          simp [show kc.1.1 = 0 by omega, hr1, hr2]
      · simpa [Q] using congr_fun (congr_fun
          (padIdleServers_block_of_not_lt hS₀S _ hjlt kc.1.1) r) kc.2
  have hupp : (Q.subsetSubmatrix T_set ({m}ᶜ)).rank ≤ (T - 1) * S₀ :=
    hfac ▸ (Matrix.rank_mul_le_right P B).trans (B.rank_le_card_height.trans_eq
      (by rw [Fintype.card_prod, Fintype.card_coe, hAcard, Fintype.card_fin]))
  have heq : (Q.stackedSubmatrix ({m}ᶜ)).rank = (Q.subsetSubmatrix T_set ({m}ᶜ)).rank :=
    hrep.2 T_set (by rw [Finset.card_insert_of_notMem hjA, hAcard]; omega)
  have hlt : (T - 1) * S₀ < T * S₀ := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  omega

private lemma padIdleServers_sunTwoMsgQuery_disproof
    {S T : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hT : 1 ≤ T) (hTS : T + 2 ≤ S)
    {z : Fin ((T + 1) * (T + 1)) → K} (hz : Function.Injective z) :
    let hTS₀ : T < T + 1 := Nat.lt_succ_self T
    let hS₀S : T + 1 ≤ S := by omega
    let Q := fun m f ↦ padIdleServers hS₀S (sunTwoMsgQuery hTS₀ z m f)
    SatisfiesTable2Conditions T Q ∧ Function.Injective (linearQueryConstructor Q) ∧
      (∀ m : Fin 2,
        downloadRate (((T + 1) * (T + 1) : ℕ) : ℝ) (expectedServerDownloadRank Q m) <
          colludingCapacity S T 2) ∧
      (∀ (m : Fin 2) (f : SunTwoMsgFactor (T + 1) T K),
        ¬ (Q m f).SatisfiesRepairedColludingCapacityRankCondition T m) := by
  intro hTS₀ hS₀S Q
  have hcap := sunTwoMsgQuery_colluding_capacity_and_rank hT hTS₀ hz
  refine ⟨⟨fun m f ↦ padIdleServers_satisfiesCorrectnessCondition hS₀S (hcap.2.2.1 m f),
      fun T_set hT_card m m' qT ↦
        card_feasibleFactors_padIdleServers_eq hS₀S (sunTwoMsgQuery hTS₀ z)
          (fun _ hT₀ _ _ _ ↦ card_feasibleFactors_of_subset hTS₀.le
            (linearQueryConstructor (sunTwoMsgQuery hTS₀ z)) hcap.2.2.2.1 hT₀ _ _ _)
          T_set hT_card.le m m' qT,
      fun m f ↦ padIdleServers_satisfiesColludingCapacityRankCondition hS₀S (hcap.2.2.2.2 m f)⟩,
    linearQueryConstructor_padIdleServers_injective hS₀S (sunTwoMsgQuery hTS₀ z)
      (linearQueryConstructor_sunTwoMsgQuery_injective hTS₀ le_rfl hz),
    fun m ↦ ?_,
    fun m f ↦ not_repairedColluding_padIdleServers_sunTwoMsg hT hTS hz m f⟩
  rw [downloadRate_def, sum_expectedServerDownloadRank_padIdleServers hS₀S
      (sunTwoMsgQuery hTS₀ z) m, ← downloadRate_def, hcap.1 m]
  exact colludingCapacity_lt_of_lt_two hT hTS₀ (by omega)

/-- **Injective-Constructor Disproof of Sufficiency in Literal Theorem 5 and Table 2**:
for all `1 ≤ T` and `T + 2 ≤ S` (`M = 2`), padding `sunTwoMsgQuery` on `S₀ = T + 1` active servers
to `S` servers satisfies `SatisfiesTable2Conditions T Q` and
`Function.Injective (linearQueryConstructor Q)`, yet achieves download rate strictly below
`colludingCapacity S T 2` and fails `SatisfiesRepairedColludingCapacityRankCondition T m` for every
`m` and `f`. -/
theorem disproof_literal_theorem5_sufficiency_injective
    {S T : ℕ} (hT : 1 ≤ T) (hTS : T + 2 ≤ S) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K)
      (F : Type) (_ : Fintype F) (_ : Nonempty F)
      (Q : Fin 2 → F → LinearPIRQuery S 2 ((T + 1) * (T + 1)) (fun _ ↦ (T + 1) + T) K),
      SatisfiesTable2Conditions T Q ∧
      Function.Injective (linearQueryConstructor Q) ∧
      (∀ m : Fin 2,
        downloadRate (((T + 1) * (T + 1) : ℕ) : ℝ) (expectedServerDownloadRank Q m) <
          colludingCapacity S T 2) ∧
      (∀ (m : Fin 2) (f : F), ¬ (Q m f).SatisfiesRepairedColludingCapacityRankCondition T m) := by
  obtain ⟨p, hp, _, hz⟩ := exists_prime_field_inj_eval ((T + 1) * (T + 1))
  let _ := hp
  exact ⟨ZMod p, inferInstance, inferInstance, inferInstance,
    SunTwoMsgFactor (T + 1) T (ZMod p), inferInstance,
    sunTwoMsgFactor_nonempty (Nat.lt_succ_self T),
    fun m f ↦ padIdleServers (by omega : T + 1 ≤ S)
      (sunTwoMsgQuery (Nat.lt_succ_self T) (fun i : Fin ((T + 1) * (T + 1)) ↦ (i : ZMod p)) m f),
    padIdleServers_sunTwoMsgQuery_disproof hT hTS hz⟩

/-- **Concrete Non-Degenerate Injective Disproof of Literal Theorem 5 (`S = 4, T = 2, M = 2`) over
`ZMod 11`**. -/
theorem concrete_disproof_literal_theorem5_sufficiency_injective :
    let Q := fun m f ↦ padIdleServers (by decide : 3 ≤ 4)
      (sunTwoMsgQuery (N := 3) (S := 3) (T := 2) (K := ZMod 11) (by decide)
        (fun i : Fin (3 * 3) ↦ (i : ZMod 11)) m f)
    SatisfiesTable2Conditions 2 Q ∧
      Function.Injective (linearQueryConstructor Q) ∧
      (∀ m : Fin 2,
        downloadRate ((3 * 3 : ℕ) : ℝ) (expectedServerDownloadRank Q m) <
          colludingCapacity 4 2 2) ∧
      (∀ (m : Fin 2) (f : SunTwoMsgFactor 3 2 (ZMod 11)),
        ¬ (Q m f).SatisfiesRepairedColludingCapacityRankCondition 2 m) :=
  padIdleServers_sunTwoMsgQuery_disproof (S := 4) (T := 2)
    (by decide : 1 ≤ 2) (by decide : 2 + 2 ≤ 4) fun i j hEq ↦ Fin.ext (by
      have h := congr_arg ZMod.val hEq
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h)

end InjectiveTheorem5Counterexample

end Papers.arxiv_2511_06003

end
