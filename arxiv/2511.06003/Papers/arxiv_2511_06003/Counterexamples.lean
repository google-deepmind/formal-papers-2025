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

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic

/-!
# Idle-Server Padding, Non-Vacuity Witnesses, and Counterexamples to Lemma 4 & Theorem 5

This module formalizes:

1. **Idle-Server Padding (`padIdleServers`)**: embeds an $S_0$-server linear PIR scheme into
   $S \ge S_0$ servers by appending $S - S_0$ idle servers with zero query blocks, preserving
   Theorem 1 correctness, Theorem 2 single-server privacy, Theorem 4 $T$-colluding privacy,
   literal Lemma 4 / Theorem 5 rank conditions, and total expected download rank.
2. **Two-Server CGKS Scheme (`cgksQuery`) & Padded Counterexample (`cgksPaddedQuery`)**:
   - Proves that the 2-server Chor–Goldreich–Kushilevitz–Sudan scheme over $\mathbb{F}_2$
     satisfies Theorem 1 correctness, Theorem 2 privacy, and Repaired Lemma 4, and achieves
     $\mathcal{C}_{\mathrm{Rob}}(2, M)$ (establishing non-vacuity of
     `forall_downloadRate_eq_robustCapacity_iff`).
   - Proves `disproof_literal_lemma4_sufficiency` (together with
     `linearQueryConstructor_cgksPaddedQuery_injective`): padding `cgksQuery` to $S \ge 3$ servers
     for $M \ge 2$ satisfies Theorem 1 correctness, Theorem 2 privacy, constructor injectivity,
     and literal Lemma 4 (`SatisfiesBasicCapacityRankCondition`, i.e. the degenerate $U = 0, B = 0$
     boundary of Theorem 3), while achieving download rate $\mathcal{C}_{\mathrm{Rob}}(2, M) <
     \mathcal{C}_{\mathrm{Rob}}(S, M)$ and failing `SatisfiesRepairedBasicCapacityRankCondition`.
     Under Theorem 3's actual standing hypotheses $U > 0$ and $B > 0$ (`arxiv.tex:179–180`),
     literal Theorem 3 holds (`↔`) unconditionally (`CapacityConverse.lean`,
     `CapacityExtensions.lean`).
3. **Deterministic Download-All Counterexample to Literal Theorem 5 (`downloadAllQuery`)**:
   - Proves `disproof_literal_theorem5_sufficiency` for all $1 \le T < S$ and $M \ge 2$ when the
     bijectivity assumption on $\psi(m, F)$ is not imposed (see `AdversarialWitnesses.lean` for
     `disproof_literal_theorem5_sufficiency_injective`, which additionally enforces
     `Function.Injective (linearQueryConstructor Q)` via idle-server-padded `sunTwoMsgQuery`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06003

open Matrix
open scoped BigOperators

/-! ## Section 1: Idle-Server Padding (`padIdleServers`) -/

section IdleServerPadding

/-- Embeds an $S_0$-server linear PIR query into $S \ge S_0$ servers by routing servers
$0, \dots, S_0 - 1$ to the original query blocks and assigning the zero matrix to idle servers
$S_0, \dots, S - 1$. -/
@[expose]
def padIdleServers {S₀ S M Lw Lq : ℕ} {R : Type*} [Zero R]
    (_hS : S₀ ≤ S) (Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R) :
    LinearPIRQuery S M Lw (fun _ ↦ Lq) R where
  block j k := if hj : (j : ℕ) < S₀ then Q.block ⟨j, hj⟩ k else 0

@[simp]
theorem padIdleServers_block_of_lt {S₀ S M Lw Lq : ℕ} {R : Type*} [Zero R]
    (hS : S₀ ≤ S) (Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R)
    {j : Fin S} (hj : (j : ℕ) < S₀) (k : Fin M) :
    (padIdleServers hS Q).block j k = Q.block ⟨j, hj⟩ k := by
  simp [padIdleServers, hj]

@[simp]
theorem padIdleServers_block_of_not_lt {S₀ S M Lw Lq : ℕ} {R : Type*} [Zero R]
    (hS : S₀ ≤ S) (Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R)
    {j : Fin S} (hj : ¬ (j : ℕ) < S₀) (k : Fin M) :
    (padIdleServers hS Q).block j k = 0 :=
  dite_eq_right_iff.mpr fun h ↦ absurd h hj

/-- Idle-server padding preserves the Theorem 1 matrix correctness condition. -/
theorem padIdleServers_satisfiesCorrectnessCondition
    {S₀ S M Lw Lq : ℕ} {R : Type*} [CommSemiring R]
    (hS : S₀ ≤ S) {Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R} {m : Fin M}
    (hcorr : Q.SatisfiesCorrectnessCondition m) :
    (padIdleServers hS Q).SatisfiesCorrectnessCondition m := by
  rcases hcorr with ⟨D₀, hD₀⟩
  let D : Matrix (Fin Lw) (LinearPIRQuery.StackedRow S (fun _ ↦ Lq)) R :=
    Matrix.of fun r ⟨j, row⟩ ↦ if hj : (j : ℕ) < S₀ then D₀ r ⟨⟨j, hj⟩, row⟩ else 0
  refine ⟨D, ?_⟩
  ext r kc
  have hD₀_rc := congr_fun (congr_fun hD₀ r) kc
  rw [← hD₀_rc]
  simp only [Matrix.mul_apply, LinearPIRQuery.stackedMatrix_apply, Fintype.sum_sigma, D]
  let fS : Fin S → R := fun j ↦
    ∑ row : Fin Lq, (if hj : (j : ℕ) < S₀ then D₀ r ⟨⟨j, hj⟩, row⟩ else 0) *
      (padIdleServers hS Q).block j kc.1 row kc.2
  change ∑ j : Fin S, fS j = ∑ j₀ : Fin S₀, ∑ row : Fin Lq,
    D₀ r ⟨j₀, row⟩ * Q.block j₀ kc.1 row kc.2
  have hsum_split : ∑ j : Fin S, fS j = ∑ j₀ : Fin S₀, fS (Fin.castLE hS j₀) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hS)))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hS h)]
    · intro j _ hj_not
      have hge : ¬ (j : ℕ) < S₀ := fun hlt ↦ hj_not
        (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      simp [fS, hge]
  rw [hsum_split]
  refine Finset.sum_congr rfl fun j₀ _ ↦ Finset.sum_congr rfl fun row _ ↦ ?_
  simp

/-- Idle-server padding preserves single-server query privacy (Theorem 2). -/
theorem card_feasibleFactorsSingle_padIdleServers_eq
    {S₀ S M Lw Lq : ℕ} {F R : Type*} [Fintype F] [Zero R]
    [DecidableEq (Matrix (Fin Lq) (Fin Lw) R)]
    (hS : S₀ ≤ S) (Q : Fin M → F → LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R)
    (hpriv : ∀ (j : Fin S₀) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) R),
      (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
        (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card)
    (j : Fin S) (m m' : Fin M) (qj : Fin M → Matrix (Fin Lq) (Fin Lw) R) :
    (feasibleFactorsSingle
      (linearQueryConstructor (fun m₁ f ↦ padIdleServers hS (Q m₁ f))) m j qj).card =
    (feasibleFactorsSingle
      (linearQueryConstructor (fun m₁ f ↦ padIdleServers hS (Q m₁ f))) m' j qj).card := by
  by_cases hj : (j : ℕ) < S₀
  · have hfib (m₁ : Fin M) :
        feasibleFactorsSingle
          (linearQueryConstructor (fun m₂ f ↦ padIdleServers hS (Q m₂ f))) m₁ j qj =
        feasibleFactorsSingle (linearQueryConstructor Q) m₁ ⟨j, hj⟩ qj := by
      ext f
      simp only [mem_feasibleFactorsSingle_iff, singleQuery_apply]
      constructor
      · intro h
        funext k
        simpa [linearQueryConstructor_apply, padIdleServers_block_of_lt hS _ hj] using congr_fun h k
      · intro h
        funext k
        simpa [linearQueryConstructor_apply, padIdleServers_block_of_lt hS _ hj] using congr_fun h k
    rw [hfib m, hfib m']
    exact hpriv ⟨j, hj⟩ m m' qj
  · have hfib :
        feasibleFactorsSingle
          (linearQueryConstructor (fun m₂ f ↦ padIdleServers hS (Q m₂ f))) m j qj =
        feasibleFactorsSingle
          (linearQueryConstructor (fun m₂ f ↦ padIdleServers hS (Q m₂ f))) m' j qj := by
      ext f
      simp only [mem_feasibleFactorsSingle_iff, singleQuery_apply]
      have hz (m₁ : Fin M) :
          linearQueryConstructor (fun m₂ f ↦ padIdleServers hS (Q m₂ f)) (m₁, f) j =
            fun _ ↦ 0 := by
        funext k
        exact padIdleServers_block_of_not_lt hS _ hj k
      rw [hz m, hz m']
    rw [hfib]

private def activeServersSubset {S₀ S : ℕ} (hS : S₀ ≤ S) (T_set : Finset (Fin S)) :
    Finset (Fin S₀) :=
  Finset.univ.filter fun j₀ : Fin S₀ ↦ Fin.castLE hS j₀ ∈ T_set

private lemma card_activeServersSubset_le {S₀ S : ℕ} (hS : S₀ ≤ S) (T_set : Finset (Fin S)) :
    (activeServersSubset hS T_set).card ≤ T_set.card := by
  have himg : (activeServersSubset hS T_set).image (Fin.castLE hS) ⊆ T_set := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨j₀, hj₀, rfl⟩
    exact (Finset.mem_filter.mp hj₀).2
  calc (activeServersSubset hS T_set).card
      = ((activeServersSubset hS T_set).image (Fin.castLE hS)).card :=
        (Finset.card_image_of_injective _ (Fin.castLE_injective hS)).symm
    _ ≤ T_set.card := Finset.card_le_card himg

/-- Idle-server padding preserves $T$-colluding query privacy (Theorem 4). -/
theorem card_feasibleFactors_padIdleServers_eq
    {S₀ S M Lw Lq : ℕ} {F R : Type*} [Fintype F] [Zero R]
    [DecidableEq (Matrix (Fin Lq) (Fin Lw) R)]
    (hS : S₀ ≤ S) (Q : Fin M → F → LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R)
    {T : ℕ}
    (hpriv : ∀ T_set : Finset (Fin S₀), T_set.card ≤ T →
      ∀ (m m' : Fin M) (qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) R)),
        (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
          (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card)
    (T_set : Finset (Fin S)) (hT_set : T_set.card ≤ T)
    (m m' : Fin M) (qT : T_set → (Fin M → Matrix (Fin Lq) (Fin Lw) R)) :
    (feasibleFactors
      (linearQueryConstructor (fun m₁ f ↦ padIdleServers hS (Q m₁ f))) m T_set qT).card =
    (feasibleFactors
      (linearQueryConstructor (fun m₁ f ↦ padIdleServers hS (Q m₁ f))) m' T_set qT).card := by
  by_cases hidle : ∀ j : T_set, ¬ (j.1 : ℕ) < S₀ → qT j = 0
  · let T₀ : Finset (Fin S₀) := activeServersSubset hS T_set
    have hT₀_le : T₀.card ≤ T := (card_activeServersSubset_le hS T_set).trans hT_set
    have hmem_T (j₀ : T₀) : (Fin.castLE hS j₀.1 : Fin S) ∈ T_set :=
      (Finset.mem_filter.mp j₀.2).2
    let qT₀ : T₀ → (Fin M → Matrix (Fin Lq) (Fin Lw) R) :=
      fun j₀ ↦ qT ⟨Fin.castLE hS j₀.1, hmem_T j₀⟩
    have hfib (m₁ : Fin M) :
        feasibleFactors
          (linearQueryConstructor (fun m₂ f ↦ padIdleServers hS (Q m₂ f))) m₁ T_set qT =
        feasibleFactors (linearQueryConstructor Q) m₁ T₀ qT₀ := by
      ext f
      simp only [mem_feasibleFactors_iff]
      constructor
      · intro hq
        funext j₀ k
        have h1 := congr_fun (congr_fun hq ⟨Fin.castLE hS j₀.1, hmem_T j₀⟩) k
        have hj₀_lt : ((Fin.castLE hS j₀.1 : Fin S) : ℕ) < S₀ := j₀.1.2
        simpa [subsetQuery_apply, linearQueryConstructor_apply,
          padIdleServers_block_of_lt hS _ hj₀_lt, qT₀] using h1
      · intro hq₀
        funext j k
        by_cases hj_lt : (j.1 : ℕ) < S₀
        · have hj₀_mem : (⟨j.1, hj_lt⟩ : Fin S₀) ∈ T₀ := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hcast : Fin.castLE hS (⟨j.1, hj_lt⟩ : Fin S₀) = j.1 := Fin.ext rfl
            rw [hcast]
            exact j.2
          have h1 := congr_fun (congr_fun hq₀ ⟨⟨j.1, hj_lt⟩, hj₀_mem⟩) k
          have hsub : (⟨Fin.castLE hS ⟨j.1, hj_lt⟩, hmem_T ⟨⟨j.1, hj_lt⟩, hj₀_mem⟩⟩ : T_set) = j :=
            Subtype.ext (Fin.ext rfl)
          simpa [subsetQuery_apply, linearQueryConstructor_apply,
            padIdleServers_block_of_lt hS _ hj_lt, qT₀, hsub] using h1
        · rw [subsetQuery_apply, linearQueryConstructor_apply,
            padIdleServers_block_of_not_lt hS _ hj_lt]
          exact (congr_fun (hidle j hj_lt) k).symm
    rw [hfib m, hfib m']
    exact hpriv T₀ hT₀_le m m' qT₀
  · push Not at hidle
    rcases hidle with ⟨j, hj_lt, hj_ne⟩
    have hemp (m₁ : Fin M) :
        feasibleFactors
          (linearQueryConstructor (fun m₂ f ↦ padIdleServers hS (Q m₂ f))) m₁ T_set qT = ∅ := by
      ext f
      simp only [mem_feasibleFactors_iff, Finset.notMem_empty, iff_false]
      intro hq
      apply hj_ne
      funext k
      have h1 : (padIdleServers hS (Q m₁ f)).block j.1 k = qT j k :=
        congr_fun (congr_fun hq j) k
      rw [padIdleServers_block_of_not_lt hS _ (Nat.not_lt.mpr hj_lt)] at h1
      exact h1.symm
    rw [hemp m, hemp m']

private lemma rank_padIdleServers_stackedSubmatrix
    {S₀ S M Lw Lq : ℕ} {R : Type*} [CommSemiring R] [StrongRankCondition R]
    (hS : S₀ ≤ S) (Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R) (I : Finset (Fin M)) :
    ((padIdleServers hS Q).stackedSubmatrix I).rank = (Q.stackedSubmatrix I).rank := by
  classical
  apply le_antisymm
  · let P_pad : Matrix (LinearPIRQuery.StackedRow S (fun _ ↦ Lq))
        (LinearPIRQuery.StackedRow S₀ (fun _ ↦ Lq)) R :=
      Matrix.of fun ⟨j, r⟩ ⟨j₀, r₀⟩ ↦ if (j : ℕ) = (j₀ : ℕ) ∧ r = r₀ then 1 else 0
    have hfac : (padIdleServers hS Q).stackedSubmatrix I = P_pad * Q.stackedSubmatrix I := by
      ext ⟨j, r⟩ kc
      simp only [LinearPIRQuery.stackedSubmatrix_apply, Matrix.mul_apply, P_pad, Matrix.of_apply,
        Fintype.sum_sigma]
      by_cases hj : (j : ℕ) < S₀
      · rw [padIdleServers_block_of_lt hS _ hj, Finset.sum_eq_single (⟨j, hj⟩ : Fin S₀)]
        · rw [Finset.sum_eq_single r]
          · simp
          · intro r₀ _ hrr₀
            simp [Ne.symm hrr₀]
          · intro hr
            exact (hr (Finset.mem_univ r)).elim
        · intro j₀ _ hj₀
          have hne : (j : ℕ) ≠ (j₀ : ℕ) := fun h ↦ hj₀ (Fin.ext h.symm)
          simp [hne]
        · intro hj₀
          exact (hj₀ (Finset.mem_univ _)).elim
      · rw [padIdleServers_block_of_not_lt hS _ hj]
        symm
        refine Finset.sum_eq_zero fun j₀ _ ↦ Finset.sum_eq_zero fun r₀ _ ↦ ?_
        have hne : (j : ℕ) ≠ (j₀ : ℕ) := fun h ↦ hj (h ▸ j₀.2)
        simp [hne]
    rw [hfac]
    exact Matrix.rank_mul_le_right P_pad (Q.stackedSubmatrix I)
  · have hsub : Q.stackedSubmatrix I =
        ((padIdleServers hS Q).stackedSubmatrix I).submatrix
          (fun ⟨j₀, r⟩ ↦ ⟨Fin.castLE hS j₀, r⟩) id := by
      ext ⟨j₀, r⟩ kc
      have hj₀ : ((Fin.castLE hS j₀ : Fin S) : ℕ) < S₀ := j₀.2
      simp only [LinearPIRQuery.stackedSubmatrix_apply, Matrix.submatrix_apply, id_eq]
      rw [padIdleServers_block_of_lt hS _ hj₀]
      rfl
    rw [hsub]
    exact Matrix.rank_submatrix_le _ _ _

private lemma rank_padIdleServers_serverSubmatrix_of_lt
    {S₀ S M Lw Lq : ℕ} {R : Type*} [CommSemiring R]
    (hS : S₀ ≤ S) (Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R)
    {j : Fin S} (hj : (j : ℕ) < S₀) (I : Finset (Fin M)) :
    ((padIdleServers hS Q).serverSubmatrix j I).rank = (Q.serverSubmatrix ⟨j, hj⟩ I).rank := by
  have hmat : (padIdleServers hS Q).serverSubmatrix j I = Q.serverSubmatrix ⟨j, hj⟩ I := by
    ext r kc
    simp [padIdleServers_block_of_lt hS _ hj]
  rw [hmat]

private lemma rank_padIdleServers_serverSubmatrix_of_not_lt
    {S₀ S M Lw Lq : ℕ} {R : Type*} [CommSemiring R] [StrongRankCondition R]
    (hS : S₀ ≤ S) (Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R)
    {j : Fin S} (hj : ¬ (j : ℕ) < S₀) (I : Finset (Fin M)) :
    ((padIdleServers hS Q).serverSubmatrix j I).rank = 0 := by
  have hmat : (padIdleServers hS Q).serverSubmatrix j I = 0 := by
    ext r kc
    simp [padIdleServers_block_of_not_lt hS _ hj]
  rw [hmat, Matrix.rank_zero]

private lemma sup_rank_padIdleServers_serverSubmatrix
    {S₀ S M Lw Lq : ℕ} {R : Type*} [CommSemiring R] [StrongRankCondition R]
    (hS : S₀ ≤ S) (Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R) (I : Finset (Fin M)) :
    (Finset.univ.sup fun j : Fin S ↦ ((padIdleServers hS Q).serverSubmatrix j I).rank) =
      Finset.univ.sup fun j₀ : Fin S₀ ↦ (Q.serverSubmatrix j₀ I).rank := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ ↦ ?_
    by_cases hj : (j : ℕ) < S₀
    · rw [rank_padIdleServers_serverSubmatrix_of_lt hS Q hj I]
      exact Finset.le_sup (f := fun j₀ : Fin S₀ ↦ (Q.serverSubmatrix j₀ I).rank)
        (Finset.mem_univ (⟨j, hj⟩ : Fin S₀))
    · rw [rank_padIdleServers_serverSubmatrix_of_not_lt hS Q hj I]
      exact bot_le
  · refine Finset.sup_le fun j₀ _ ↦ ?_
    have hj₀ : ((Fin.castLE hS j₀ : Fin S) : ℕ) < S₀ := j₀.2
    have hfin_eq : (⟨((Fin.castLE hS j₀ : Fin S) : ℕ), hj₀⟩ : Fin S₀) = j₀ := Fin.ext rfl
    have hle := Finset.le_sup
      (f := fun j : Fin S ↦ ((padIdleServers hS Q).serverSubmatrix j I).rank)
      (Finset.mem_univ (Fin.castLE hS j₀))
    rwa [rank_padIdleServers_serverSubmatrix_of_lt hS Q hj₀ I, hfin_eq] at hle

private lemma sum_rank_padIdleServers_serverSubmatrix
    {S₀ S M Lw Lq : ℕ} {R : Type*} [CommSemiring R] [StrongRankCondition R]
    (hS : S₀ ≤ S) (Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R) (I : Finset (Fin M)) :
    (∑ j : Fin S, ((padIdleServers hS Q).serverSubmatrix j I).rank) =
      ∑ j₀ : Fin S₀, (Q.serverSubmatrix j₀ I).rank := by
  have hsum_split :
      (∑ j : Fin S, ((padIdleServers hS Q).serverSubmatrix j I).rank) =
        ∑ j₀ : Fin S₀, ((padIdleServers hS Q).serverSubmatrix (Fin.castLE hS j₀) I).rank := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hS)))]
    · rw [Finset.sum_image (fun a _ b _ h ↦ Fin.castLE_injective hS h)]
    · intro j _ hj_not
      have hge : ¬ (j : ℕ) < S₀ := fun hlt ↦ hj_not
        (Finset.mem_image.mpr ⟨⟨j, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      exact rank_padIdleServers_serverSubmatrix_of_not_lt hS Q hge I
  rw [hsum_split]
  refine Finset.sum_congr rfl fun j₀ _ ↦ ?_
  have hj₀ : ((Fin.castLE hS j₀ : Fin S) : ℕ) < S₀ := j₀.2
  have hfin_eq : (⟨((Fin.castLE hS j₀ : Fin S) : ℕ), hj₀⟩ : Fin S₀) = j₀ := Fin.ext rfl
  rw [rank_padIdleServers_serverSubmatrix_of_lt hS Q hj₀ I, hfin_eq]

/-- Idle-server padding preserves literal Lemma 4 (`SatisfiesBasicCapacityRankCondition`). -/
theorem padIdleServers_satisfiesBasicCapacityRankCondition
    {S₀ S M Lw Lq : ℕ} {R : Type*} [CommSemiring R] [StrongRankCondition R]
    (hS : S₀ ≤ S) {Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R} {m : Fin M}
    (hcap : Q.SatisfiesBasicCapacityRankCondition m) :
    (padIdleServers hS Q).SatisfiesBasicCapacityRankCondition m := by
  refine ⟨?_, fun I_bar hI ↦ ?_⟩
  · rw [rank_padIdleServers_stackedSubmatrix, sup_rank_padIdleServers_serverSubmatrix]
    exact hcap.1
  · rw [rank_padIdleServers_stackedSubmatrix, sum_rank_padIdleServers_serverSubmatrix]
    exact hcap.2 I_bar hI

/-- Idle-server padding preserves literal Theorem 5 (`SatisfiesColludingCapacityRankCondition`). -/
theorem padIdleServers_satisfiesColludingCapacityRankCondition
    {S₀ S M Lw Lq : ℕ} {R : Type*} [CommSemiring R] [StrongRankCondition R]
    (hS : S₀ ≤ S) {Q : LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) R} {T : ℕ} {m : Fin M}
    (hcap : Q.SatisfiesColludingCapacityRankCondition T m) :
    (padIdleServers hS Q).SatisfiesColludingCapacityRankCondition T m := by
  refine ⟨fun I_bar hI ↦ ?_, ?_⟩
  · rw [rank_padIdleServers_stackedSubmatrix, sum_rank_padIdleServers_serverSubmatrix]
    exact hcap.1 I_bar hI
  · rw [rank_padIdleServers_stackedSubmatrix]
    apply le_antisymm
    · rw [hcap.2]
      refine Finset.sup_le fun T₀ hT₀ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₀
      let T_set : Finset (Fin S) := T₀.map (Fin.castLEEmb hS)
      have hT_set : T_set ∈ Finset.univ.filter (fun A : Finset (Fin S) ↦ A.card = T) := by
        simp [T_set, hT₀]
      have hrank_eq :
          (Q.subsetSubmatrix T₀ ({m}ᶜ)).rank =
            ((padIdleServers hS Q).subsetSubmatrix T_set ({m}ᶜ)).rank := by
        have hex (j : T_set) : ∃ j₀ ∈ T₀, Fin.castLE hS j₀ = j.1 := Finset.mem_map.mp j.2
        let rowE : LinearPIRQuery.SubsetRow (fun _ : Fin S₀ ↦ Lq) T₀ ≃
            LinearPIRQuery.SubsetRow (fun _ : Fin S ↦ Lq) T_set :=
          { toFun := fun ⟨j₀, r⟩ ↦ ⟨⟨Fin.castLE hS j₀.1, Finset.mem_map_of_mem _ j₀.2⟩, r⟩
            invFun := fun ⟨j, r⟩ ↦
              ⟨⟨Classical.choose (hex j), (Classical.choose_spec (hex j)).1⟩, r⟩
            left_inv := fun ⟨⟨j₀, hj₀⟩, r⟩ ↦ Sigma.ext
              (Subtype.ext (Fin.castLE_injective hS
                (Classical.choose_spec (hex ⟨Fin.castLE hS j₀, Finset.mem_map_of_mem _ hj₀⟩)).2))
              (heq_of_eq rfl)
            right_inv := fun ⟨⟨j, hj⟩, r⟩ ↦ Sigma.ext
              (Subtype.ext (Classical.choose_spec (hex ⟨j, hj⟩)).2)
              (heq_of_eq rfl) }
        have hmat : Q.subsetSubmatrix T₀ ({m}ᶜ) =
            ((padIdleServers hS Q).subsetSubmatrix T_set ({m}ᶜ)).submatrix
              rowE (Equiv.refl _) := by
          ext ⟨j₀, r⟩ kc
          have hj₀ : ((Fin.castLE hS j₀.1 : Fin S) : ℕ) < S₀ := j₀.1.2
          change Q.block j₀.1 kc.1.1 r kc.2 =
            (padIdleServers hS Q).block (Fin.castLE hS j₀.1) kc.1.1 r kc.2
          rw [padIdleServers_block_of_lt hS _ hj₀]
          rfl
        rw [hmat, Matrix.rank_submatrix]
      rw [hrank_eq]
      exact Finset.le_sup
        (f := fun A : Finset (Fin S) ↦ ((padIdleServers hS Q).subsetSubmatrix A ({m}ᶜ)).rank)
        hT_set
    · refine Finset.sup_le fun T_set _ ↦ ?_
      rw [← rank_padIdleServers_stackedSubmatrix hS Q ({m}ᶜ)]
      exact (padIdleServers hS Q).rank_subsetSubmatrix_le_rank_stackedSubmatrix T_set ({m}ᶜ)

/-- Idle-server padding preserves the total expected server download rank. -/
theorem sum_expectedServerDownloadRank_padIdleServers
    {S₀ S M Lw Lq : ℕ} {F K : Type*} [Fintype F] [CommSemiring K] [StrongRankCondition K]
    (hS : S₀ ≤ S) (Q : Fin M → F → LinearPIRQuery S₀ M Lw (fun _ ↦ Lq) K) (m : Fin M) :
    (∑ j : Fin S, expectedServerDownloadRank (fun m' f ↦ padIdleServers hS (Q m' f)) m j) =
      ∑ j₀ : Fin S₀, expectedServerDownloadRank Q m j₀ := by
  simp only [expectedServerDownloadRank_def, ← Finset.sum_div]
  rw [Finset.sum_comm (f := fun j f ↦
    (((padIdleServers hS (Q m f)).serverSubmatrix j Finset.univ).rank : ℝ))]
  conv_rhs =>
    rw [Finset.sum_comm (f := fun j₀ f ↦ (((Q m f).serverSubmatrix j₀ Finset.univ).rank : ℝ))]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  exact_mod_cast sum_rank_padIdleServers_serverSubmatrix hS (Q m f) Finset.univ

end IdleServerPadding

/-! ## Section 2: 2-Server CGKS Scheme & Disproof of Literal Lemma 4 Sufficiency -/

section CGKSCounterexample

/-- The classical 2-server Chor–Goldreich–Kushilevitz–Sudan (CGKS) linear PIR query scheme with
$L_w = 1$, $\ell_0 = \ell_1 = 1$, and random vector $f \in K^M$:
server $0$ receives $f$ and server $1$ receives $f + e_m$. -/
@[expose]
def cgksQuery {M : ℕ} {K : Type*} [Zero K] [One K] [Add K] (m : Fin M) (f : Fin M → K) :
    LinearPIRQuery 2 M 1 (fun _ ↦ 1) K where
  block j k :=
    if j = 0 then Matrix.of fun _ _ ↦ f k
    else Matrix.of fun _ _ ↦ f k + if k = m then 1 else 0

@[simp]
theorem cgksQuery_block_zero {M : ℕ} {K : Type*} [Zero K] [One K] [Add K]
    (m : Fin M) (f : Fin M → K) (k : Fin M) :
    (cgksQuery m f).block 0 k = Matrix.of fun _ _ ↦ f k := rfl

@[simp]
theorem cgksQuery_block_one {M : ℕ} {K : Type*} [Zero K] [One K] [Add K]
    (m : Fin M) (f : Fin M → K) (k : Fin M) :
    (cgksQuery m f).block 1 k = Matrix.of fun _ _ ↦ f k + if k = m then 1 else 0 := rfl

/-- The 2-server CGKS scheme satisfies Theorem 1 correctness via $D_m = (-1, 1)$. -/
theorem cgksQuery_satisfiesCorrectnessCondition
    {M : ℕ} {K : Type*} [CommRing K] (m : Fin M) (f : Fin M → K) :
    (cgksQuery m f).SatisfiesCorrectnessCondition m := by
  let Dm : Matrix (Fin 1) (LinearPIRQuery.StackedRow 2 (fun _ ↦ 1)) K :=
    Matrix.of fun _ ⟨j, _⟩ ↦ if j = 0 then (-1 : K) else 1
  refine ⟨Dm, ?_⟩
  rw [(cgksQuery m f).mul_stackedMatrix_eq_targetBlockMatrix_iff m Dm]
  refine ⟨?_, fun k hkm ↦ ?_⟩
  · ext r c
    fin_cases r; fin_cases c
    simp [Dm, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two]
  · ext r c
    fin_cases r; fin_cases c
    simp [Dm, Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, hkm]

/-- The 2-server CGKS scheme satisfies Theorem 2 single-server privacy (unique feasible $f$ per
server realization). -/
theorem card_feasibleFactorsSingle_cgksQuery_eq
    {M : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (j : Fin 2) (m m' : Fin M) (qj : Fin M → Matrix (Fin 1) (Fin 1) K) :
    (feasibleFactorsSingle (linearQueryConstructor (cgksQuery (K := K))) m j qj).card =
      (feasibleFactorsSingle (linearQueryConstructor (cgksQuery (K := K))) m' j qj).card := by
  have hcard (m₁ : Fin M) :
      (feasibleFactorsSingle (linearQueryConstructor (cgksQuery (K := K))) m₁ j qj).card = 1 := by
    fin_cases j
    · have hsing :
          feasibleFactorsSingle (linearQueryConstructor (cgksQuery (K := K))) m₁
              (0 : Fin 2) qj =
            {fun k ↦ qj k 0 0} := by
        ext f
        simp only [mem_feasibleFactorsSingle_iff, singleQuery_apply, Finset.mem_singleton]
        constructor
        · intro h
          funext k
          exact congr_fun (congr_fun (congr_fun h k) 0) 0
        · rintro rfl
          funext k r c
          fin_cases r; fin_cases c; rfl
      change (feasibleFactorsSingle (linearQueryConstructor (cgksQuery (K := K))) m₁
        (0 : Fin 2) qj).card = 1
      rw [hsing, Finset.card_singleton]
    · have hsing :
          feasibleFactorsSingle (linearQueryConstructor (cgksQuery (K := K))) m₁
              (1 : Fin 2) qj =
            {fun k ↦ qj k 0 0 - if k = m₁ then 1 else 0} := by
        ext f
        simp only [mem_feasibleFactorsSingle_iff, singleQuery_apply, Finset.mem_singleton]
        constructor
        · intro h
          funext k
          have hk : f k + (if k = m₁ then 1 else 0) = qj k 0 0 :=
            congr_fun (congr_fun (congr_fun h k) 0) 0
          exact eq_sub_of_add_eq hk
        · rintro rfl
          funext k r c
          fin_cases r; fin_cases c
          simp
      change (feasibleFactorsSingle (linearQueryConstructor (cgksQuery (K := K))) m₁
        (1 : Fin 2) qj).card = 1
      rw [hsing, Finset.card_singleton]
  rw [hcard m, hcard m']

private lemma matrix_eq_zero_of_rank_eq_zero {m n : Type*} [Fintype n]
    {K : Type*} [Field K] {A : Matrix m n K} (hr : A.rank = 0) : A = 0 := by
  by_contra hne
  have hex : ∃ i j, A i j ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (Matrix.ext fun i j ↦ hall i j)
  rcases hex with ⟨i, j, hij⟩
  let B : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ (A i j)⁻¹
  let C : Matrix (Fin 1) (Fin 1) K := A.submatrix (fun _ ↦ i) (fun _ ↦ j)
  have h1 : (1 : Matrix (Fin 1) (Fin 1) K) = B * C := by
    ext r c; fin_cases r; fin_cases c
    simp [B, C, Matrix.mul_apply, inv_mul_cancel₀ hij]
  have hle : 1 ≤ A.rank := by
    calc 1 = (1 : Matrix (Fin 1) (Fin 1) K).rank := by
          rw [Matrix.rank_one, Fintype.card_fin]
      _ = (B * C).rank := by rw [h1]
      _ ≤ C.rank := Matrix.rank_mul_le_right B C
      _ ≤ A.rank := Matrix.rank_submatrix_le A (fun _ ↦ i) (fun _ ↦ j)
  omega

private lemma rank_twoByN_eq_one_of_row_eq {n : Type*} [Fintype n] {K : Type*} [Field K]
    (A : Matrix (Fin 2) n K) (hrow : ∀ c, A 1 c = A 0 c) (hne : A ≠ 0) :
    A.rank = 1 := by
  apply le_antisymm
  · let P : Matrix (Fin 2) (Fin 1) K := Matrix.of fun _ _ ↦ 1
    let R₀ : Matrix (Fin 1) n K := Matrix.of fun _ c ↦ A 0 c
    have hfac : A = P * R₀ := by
      ext i c
      fin_cases i
      · simp [P, R₀, Matrix.mul_apply]
      · simp [P, R₀, Matrix.mul_apply, hrow c]
    rw [hfac]
    calc (P * R₀).rank ≤ R₀.rank := Matrix.rank_mul_le_right P R₀
      _ ≤ Fintype.card (Fin 1) := R₀.rank_le_card_height
      _ = 1 := Fintype.card_fin 1
  · exact Nat.pos_of_ne_zero fun hr ↦ hne (matrix_eq_zero_of_rank_eq_zero hr)

private lemma rank_twoByN_eq_two_of_indep {n : Type*} [Fintype n] {K : Type*} [Field K]
    (A : Matrix (Fin 2) n K) (c₀ c₁ : n)
    (h00 : A 0 c₀ ≠ 0) (h01 : A 0 c₁ = 0) (h11 : A 1 c₁ ≠ 0) :
    A.rank = 2 := by
  apply le_antisymm
  · simpa using A.rank_le_card_height
  · let e : Fin 2 → n := fun i ↦ if i = 0 then c₀ else c₁
    let B : Matrix (Fin 2) (Fin 2) K := A.submatrix id e
    have hdet : B.det ≠ 0 := by
      rw [Matrix.det_fin_two]
      simp [B, e, h00, h01, h11]
    have hB : B.rank = 2 := by
      rw [Matrix.rank_of_isUnit _
          ((Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)),
        Fintype.card_fin]
    calc 2 = B.rank := hB.symm
      _ ≤ A.rank := Matrix.rank_submatrix_le A id e

/-- Over $\mathbb{F}_2$, `cgksQuery` satisfies Repaired Lemma 4
(`SatisfiesRepairedBasicCapacityRankCondition`). -/
theorem cgksQuery_satisfiesRepairedBasicCapacityRankCondition
    {M : ℕ} (m : Fin M) (f : Fin M → ZMod 2) :
    (cgksQuery m f).SatisfiesRepairedBasicCapacityRankCondition m := by
  refine ⟨fun j ↦ ?_, fun I_bar hI ↦ ?_⟩
  · let Q := cgksQuery m f
    let S_stack := Q.stackedSubmatrix ({m}ᶜ)
    let S_srv := Q.serverSubmatrix j ({m}ᶜ)
    have hrow_eq (kc : LinearPIRQuery.SubsetCol ({m}ᶜ) 1) :
        Q.stackedSubmatrix ({m}ᶜ) ⟨1, 0⟩ kc = Q.stackedSubmatrix ({m}ᶜ) ⟨0, 0⟩ kc := by
      have hkm : kc.1.1 ≠ m := Finset.notMem_singleton.mp (Finset.mem_compl.mp kc.1.2)
      simp [Q, hkm]
    by_cases hall0 : ∀ k : Fin M, k ≠ m → f k = 0
    · have hst0 : S_stack = 0 := by
        ext ⟨j', r⟩ kc
        have hkm : kc.1.1 ≠ m := Finset.notMem_singleton.mp (Finset.mem_compl.mp kc.1.2)
        fin_cases j' <;> fin_cases r
        · change f kc.1.1 = 0
          exact hall0 _ hkm
        · change f kc.1.1 + (if kc.1.1 = m then 1 else 0) = 0
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkm), add_zero]
          exact hall0 _ hkm
      have hsr0 : S_srv = 0 := by
        ext r kc
        have hkm : kc.1.1 ≠ m := Finset.notMem_singleton.mp (Finset.mem_compl.mp kc.1.2)
        fin_cases j <;> fin_cases r
        · change f kc.1.1 = 0
          exact hall0 _ hkm
        · change f kc.1.1 + (if kc.1.1 = m then 1 else 0) = 0
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkm), add_zero]
          exact hall0 _ hkm
      change S_stack.rank = S_srv.rank
      rw [hst0, hsr0, Matrix.rank_zero, Matrix.rank_zero]
    · push Not at hall0
      rcases hall0 with ⟨k₀, hk₀m, hk₀_ne⟩
      have hk₀_mem : k₀ ∈ ({m}ᶜ : Finset (Fin M)) := by simp [hk₀m]
      let eRow : Fin 2 ≃ LinearPIRQuery.StackedRow 2 (fun _ ↦ 1) :=
        { toFun := fun i ↦ ⟨i, 0⟩
          invFun := fun jr ↦ jr.1
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨j', r⟩ ↦ by fin_cases r; rfl }
      let A2 : Matrix (Fin 2) (LinearPIRQuery.SubsetCol ({m}ᶜ) 1) (ZMod 2) :=
        S_stack.submatrix eRow id
      have hA2_ne : A2 ≠ 0 := by
        intro h0
        have hval := congr_fun (congr_fun h0 0) (⟨k₀, hk₀_mem⟩, 0)
        exact hk₀_ne (by simpa [A2, S_stack, Q, eRow] using hval)
      have hA2_row : ∀ kc, A2 1 kc = A2 0 kc := fun kc ↦ hrow_eq kc
      have hstack_rk : S_stack.rank = 1 := by
        rw [← Matrix.rank_submatrix S_stack eRow (Equiv.refl _)]
        exact rank_twoByN_eq_one_of_row_eq A2 hA2_row hA2_ne
      have hsrv_ne : S_srv ≠ 0 := by
        intro h0
        have hval := congr_fun (congr_fun h0 0) (⟨k₀, hk₀_mem⟩, 0)
        fin_cases j <;> exact hk₀_ne (by simpa [S_srv, Q, hk₀m] using hval)
      have hsrv_rk : S_srv.rank = 1 := by
        rw [rank_matrix_fin_one_eq_ite]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hsrv_ne
      exact hstack_rk.trans hsrv_rk.symm
  · let Q := cgksQuery m f
    let I := I_barᶜ
    have hmI : m ∈ I := by
      rw [Finset.mem_compl]
      intro hm
      have := hI hm
      simp at this
    let S_stack := Q.stackedSubmatrix I
    let S₀ := Q.serverSubmatrix 0 I
    let S₁ := Q.serverSubmatrix 1 I
    let eRow : Fin 2 ≃ LinearPIRQuery.StackedRow 2 (fun _ ↦ 1) :=
      { toFun := fun i ↦ ⟨i, 0⟩
        invFun := fun jr ↦ jr.1
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨j', r⟩ ↦ by fin_cases r; rfl }
    let A2 : Matrix (Fin 2) (LinearPIRQuery.SubsetCol I 1) (ZMod 2) :=
      S_stack.submatrix eRow id
    have hstack_eq : S_stack.rank = A2.rank :=
      (Matrix.rank_submatrix S_stack eRow (Equiv.refl _)).symm
    rw [Fin.sum_univ_two]
    change S_stack.rank = S₀.rank + S₁.rank
    rw [hstack_eq]
    have hfm : f m = 0 ∨ f m = 1 := by
      have hlt : (f m).val < 2 := ZMod.val_lt (f m)
      have hval : (f m).val = 0 ∨ (f m).val = 1 := by omega
      rcases hval with h | h
      · left; exact ZMod.val_injective 2 h
      · right; exact ZMod.val_injective 2 h
    rcases hfm with hfm0 | hfm1
    · have hS₁_ne : S₁ ≠ 0 := by
        intro h0
        have hval := congr_fun (congr_fun h0 0) (⟨m, hmI⟩, 0)
        simp [S₁, Q, hfm0] at hval
      have hS₁_rk : S₁.rank = 1 := by
        rw [rank_matrix_fin_one_eq_ite]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hS₁_ne
      by_cases hS₀ : S₀ = 0
      · have hS₀_rk : S₀.rank = 0 := by rw [hS₀, Matrix.rank_zero]
        have hA2_rk : A2.rank = 1 := by
          apply le_antisymm
          · let P : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of fun i _ ↦ if i = 0 then 0 else 1
            have hfac : A2 = P * S₁ := by
              ext i kc
              have h0val := congr_fun (congr_fun hS₀ 0) kc
              simp only [S₀, LinearPIRQuery.serverSubmatrix_apply, Q, cgksQuery_block_zero,
                Matrix.of_apply, Matrix.zero_apply] at h0val
              fin_cases i <;> simp [A2, S_stack, S₁, P, Q, eRow, Matrix.mul_apply, h0val]
            rw [hfac]
            calc (P * S₁).rank ≤ S₁.rank := Matrix.rank_mul_le_right P S₁
              _ = 1 := hS₁_rk
          · exact Nat.pos_of_ne_zero fun hr ↦ by
              have hval := congr_fun (congr_fun (matrix_eq_zero_of_rank_eq_zero hr) 1) (⟨m, hmI⟩, 0)
              simp [A2, S_stack, Q, eRow, hfm0] at hval
        omega
      · have hS₀_rk : S₀.rank = 1 := by
          rw [rank_matrix_fin_one_eq_ite]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hS₀
        have hex_k : ∃ kc : LinearPIRQuery.SubsetCol I 1, f kc.1.1 ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hS₀
          ext r kc
          fin_cases r
          simp [S₀, Q, hall kc]
        rcases hex_k with ⟨kc₀, hkc₀⟩
        have hkc₀_ne_m : kc₀.1.1 ≠ m := fun h ↦ hkc₀ (h ▸ hfm0)
        have hA2_rk : A2.rank = 2 :=
          rank_twoByN_eq_two_of_indep A2 kc₀ (⟨m, hmI⟩, 0)
            (by simpa [A2, S_stack, Q, eRow] using hkc₀)
            (by simp [A2, S_stack, Q, eRow, hfm0])
            (by simp [A2, S_stack, Q, eRow, hfm0])
        omega
    · have hS₀_ne : S₀ ≠ 0 := by
        intro h0
        have hval := congr_fun (congr_fun h0 0) (⟨m, hmI⟩, 0)
        simp [S₀, Q, hfm1] at hval
      have hS₀_rk : S₀.rank = 1 := by
        rw [rank_matrix_fin_one_eq_ite]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hS₀_ne
      by_cases hS₁ : S₁ = 0
      · have hS₁_rk : S₁.rank = 0 := by rw [hS₁, Matrix.rank_zero]
        have hA2_rk : A2.rank = 1 := by
          apply le_antisymm
          · let P : Matrix (Fin 2) (Fin 1) (ZMod 2) := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
            have hfac : A2 = P * S₀ := by
              ext i kc
              have h1val := congr_fun (congr_fun hS₁ 0) kc
              simp only [S₁, LinearPIRQuery.serverSubmatrix_apply, Q, cgksQuery_block_one,
                Matrix.of_apply, Matrix.zero_apply] at h1val
              fin_cases i <;> simp [A2, S_stack, S₀, P, Q, eRow, Matrix.mul_apply, h1val]
            rw [hfac]
            calc (P * S₀).rank ≤ S₀.rank := Matrix.rank_mul_le_right P S₀
              _ = 1 := hS₀_rk
          · exact Nat.pos_of_ne_zero fun hr ↦ by
              have hval := congr_fun (congr_fun (matrix_eq_zero_of_rank_eq_zero hr) 0) (⟨m, hmI⟩, 0)
              simp [A2, S_stack, Q, eRow, hfm1] at hval
        omega
      · have hS₁_rk : S₁.rank = 1 := by
          rw [rank_matrix_fin_one_eq_ite]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hS₁
        have hex_k : ∃ kc : LinearPIRQuery.SubsetCol I 1,
            f kc.1.1 + (if kc.1.1 = m then 1 else 0) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hS₁
          ext r kc
          fin_cases r
          simpa [S₁, Q] using hall kc
        rcases hex_k with ⟨kc₁, hkc₁⟩
        have hkc₁_ne_m : kc₁.1.1 ≠ m := by
          intro h
          rw [h, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), hfm1] at hkc₁
          exact hkc₁ (by decide)
        have hA2_rk : A2.rank = 2 := by
          have hrk_swap : (A2.submatrix ![1, 0] id).rank = 2 :=
            rank_twoByN_eq_two_of_indep (A2.submatrix ![1, 0] id) kc₁ (⟨m, hmI⟩, 0)
              (by simpa [A2, S_stack, Q, eRow] using hkc₁)
              (by
                change f m + (if m = m then 1 else 0) = 0
                rw [hfm1, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne)]
                decide)
              (by simp [A2, S_stack, Q, eRow, hfm1])
          have hperm : A2.submatrix ![1, 0] id =
              A2.submatrix (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _) := by
            ext i kc
            fin_cases i <;> rfl
          rwa [hperm, Matrix.rank_submatrix] at hrk_swap
        omega

private lemma expectedServerDownloadRank_cgksQuery_zmod2
    {M : ℕ} (m : Fin M) (j : Fin 2) :
    expectedServerDownloadRank (cgksQuery (K := ZMod 2)) m j =
      ((2 : ℝ) ^ M - 1) / (2 : ℝ) ^ M := by
  classical
  have hcardF : (Fintype.card (Fin M → ZMod 2) : ℝ) = (2 : ℝ) ^ M := by
    simp [ZMod.card]
  have hsum_zero :
      (∑ f : Fin M → ZMod 2,
        (((cgksQuery (K := ZMod 2) m f).serverSubmatrix 0 Finset.univ).rank : ℝ)) =
      (2 : ℝ) ^ M - 1 := by
    have hpt (f : Fin M → ZMod 2) :
        (((cgksQuery (K := ZMod 2) m f).serverSubmatrix 0 Finset.univ).rank : ℝ) =
          if f = 0 then 0 else 1 := by
      have h0 : (cgksQuery (K := ZMod 2) m f).serverSubmatrix 0 Finset.univ = 0 ↔ f = 0 := by
        constructor
        · intro h
          funext k
          exact congr_fun (congr_fun h 0) (⟨k, Finset.mem_univ k⟩, 0)
        · rintro rfl
          ext r kc
          fin_cases r; rfl
      rw [rank_matrix_fin_one_eq_ite]
      by_cases hf : f = 0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (h0.mpr hf) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hf h), Nat.cast_zero]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd (h0.mp h) hf),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hf), Nat.cast_one]
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have hfilt : (Finset.univ.filter fun f : Fin M → ZMod 2 ↦ ¬ f = 0) =
        Finset.univ.erase 0 := by
      ext f; simp
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub (Fintype.card_pos), hcardF, Nat.cast_one]
  rw [expectedServerDownloadRank_def, hcardF]
  fin_cases j
  · change (∑ f : Fin M → ZMod 2,
      (((cgksQuery (K := ZMod 2) m f).serverSubmatrix (0 : Fin 2) Finset.univ).rank : ℝ)) /
      (2 : ℝ) ^ M = ((2 : ℝ) ^ M - 1) / (2 : ℝ) ^ M
    rw [hsum_zero]
  · let σ : (Fin M → ZMod 2) ≃ (Fin M → ZMod 2) :=
      { toFun := fun f k ↦ f k + if k = m then 1 else 0
        invFun := fun f k ↦ f k - if k = m then 1 else 0
        left_inv := fun f ↦ funext fun k ↦ add_sub_cancel_right _ _
        right_inv := fun f ↦ funext fun k ↦ sub_add_cancel _ _ }
    have hmat_eq (f : Fin M → ZMod 2) :
        (cgksQuery (K := ZMod 2) m f).serverSubmatrix (1 : Fin 2) Finset.univ =
          (cgksQuery (K := ZMod 2) m (σ f)).serverSubmatrix (0 : Fin 2) Finset.univ := by
      ext r kc
      fin_cases r; rfl
    have hsum_eq :
        (∑ f : Fin M → ZMod 2,
          (((cgksQuery (K := ZMod 2) m f).serverSubmatrix (1 : Fin 2) Finset.univ).rank : ℝ)) =
        ∑ f : Fin M → ZMod 2,
          (((cgksQuery (K := ZMod 2) m (σ f)).serverSubmatrix (0 : Fin 2) Finset.univ).rank : ℝ) :=
      Finset.sum_congr rfl fun f _ ↦ by rw [hmat_eq f]
    change (∑ f : Fin M → ZMod 2,
      (((cgksQuery (K := ZMod 2) m f).serverSubmatrix (1 : Fin 2) Finset.univ).rank : ℝ)) /
      (2 : ℝ) ^ M = ((2 : ℝ) ^ M - 1) / (2 : ℝ) ^ M
    rw [hsum_eq, σ.sum_comp (fun f ↦
      (((cgksQuery (K := ZMod 2) m f).serverSubmatrix 0 Finset.univ).rank : ℝ)), hsum_zero]

/-- The 2-server CGKS scheme over $\mathbb{F}_2$ achieves $\mathcal{C}_{\mathrm{Rob}}(2, M)$
(confirming non-vacuity of Repaired Lemma 4 `forall_downloadRate_eq_robustCapacity_iff`). -/
theorem downloadRate_cgksQuery_zmod2_eq_robustCapacity
    {M : ℕ} (hM : 1 ≤ M) (m : Fin M) :
    downloadRate (1 : ℝ) (expectedServerDownloadRank (cgksQuery (K := ZMod 2)) m) =
      robustCapacity 2 M := by
  rw [downloadRate_def, Fin.sum_univ_two, expectedServerDownloadRank_cgksQuery_zmod2,
    expectedServerDownloadRank_cgksQuery_zmod2, robustCapacity_def]
  have hpow_ne : (2 : ℝ) ^ M ≠ 0 := pow_ne_zero M two_ne_zero
  have h1 : (1 : ℝ) - ((2 : ℝ) ^ M)⁻¹ = ((2 : ℝ) ^ M - 1) / (2 : ℝ) ^ M := by
    field_simp [hpow_ne]
  have h2 : (1 : ℝ) - (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  simp only [Nat.cast_ofNat, one_div]
  rw [inv_pow, h1, h2]
  have hsub_ne : (2 : ℝ) ^ M - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (2 : ℝ) ^ M := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  field_simp [hpow_ne, hsub_ne]
  ring

/-- The 2-server CGKS scheme over $\mathbb{F}_2$ padded to $S \ge 2$ servers with $S - 2$ idle
servers. -/
@[expose]
def cgksPaddedQuery {S M : ℕ} {K : Type*} [Zero K] [One K] [Add K]
    (hS : 2 ≤ S) (m : Fin M) (f : Fin M → K) :
    LinearPIRQuery S M 1 (fun _ ↦ 1) K :=
  padIdleServers hS (cgksQuery m f)

private lemma robustCapacity_two_lt_of_three_le {S M : ℕ} (hS : 3 ≤ S) (hM : 2 ≤ M) :
    robustCapacity 2 M < robustCapacity S M := by
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
  have hxS_pos : 0 < 1 / (S : ℝ) := one_div_pos.mpr hS_pos
  have hxS_lt_half : 1 / (S : ℝ) < 1 / 2 :=
    one_div_lt_one_div_of_lt (by norm_num) (by exact_mod_cast (by omega : 2 < S))
  have hhalf_lt : (1 : ℝ) / 2 < 1 := by norm_num
  have hgeom (x : ℝ) (hx1 : 1 - x ≠ 0) :
      (1 - x) / (1 - x ^ M) = 1 / (∑ k ∈ Finset.range M, x ^ k) := by
    rw [← geom_sum_mul_neg x M]
    simpa [one_mul] using mul_div_mul_right (1 : ℝ) (∑ k ∈ Finset.range M, x ^ k) hx1
  rw [robustCapacity_def, robustCapacity_def]
  simp only [Nat.cast_ofNat]
  rw [hgeom (1 / 2) (by norm_num),
    hgeom (1 / (S : ℝ)) (sub_pos.mpr (hxS_lt_half.trans hhalf_lt)).ne']
  have hsum_pos : 0 < ∑ k ∈ Finset.range M, (1 / (S : ℝ)) ^ k :=
    Finset.sum_pos (fun k _ ↦ pow_pos hxS_pos k) ⟨0, Finset.mem_range.mpr (by omega)⟩
  refine one_div_lt_one_div_of_lt hsum_pos ?_
  refine Finset.sum_lt_sum (fun k _ ↦ pow_le_pow_left₀ hxS_pos.le hxS_lt_half.le k) ?_
  exact ⟨1, Finset.mem_range.mpr hM, by simpa using hxS_lt_half⟩

/-- **Formal Disproof of Sufficiency in Literal Lemma 4 (Section 5.3, `arxiv.tex:622`)**:
For all $S \ge 3$ and $M \ge 2$, the padded CGKS scheme `cgksPaddedQuery (K := ZMod 2) hS`
satisfies Theorem 1 correctness, Theorem 2 single-server privacy, literal Lemma 4
(`SatisfiesBasicCapacityRankCondition`), and the degenerate $U = 0, B = 0$ specialization of
`SatisfiesRobustCapacityRankCondition` / `SatisfiesByzantineCapacityRankCondition` (outside
Theorem 3's standing domain $U > 0, B > 0$ of `arxiv.tex:179–180`, under which literal
Theorem 3 holds unconditionally), yet for every desired message $m \in \mathrm{Fin}\ M$ its
download rate is strictly below $\mathcal{C}_{\mathrm{Rob}}(S, M)$. -/
theorem disproof_literal_lemma4_sufficiency
    {S M : ℕ} (hS : 3 ≤ S) (hM : 2 ≤ M) :
    let hS2 : 2 ≤ S := by omega
    let Q := cgksPaddedQuery (K := ZMod 2) hS2
    (∀ (m : Fin M) (f : Fin M → ZMod 2), (Q m f).SatisfiesCorrectnessCondition m) ∧
      (∀ (j : Fin S) (m m' : Fin M) (qj : Fin M → Matrix (Fin 1) (Fin 1) (ZMod 2)),
        (feasibleFactorsSingle (linearQueryConstructor Q) m j qj).card =
          (feasibleFactorsSingle (linearQueryConstructor Q) m' j qj).card) ∧
      (∀ (m : Fin M) (f : Fin M → ZMod 2), (Q m f).SatisfiesBasicCapacityRankCondition m) ∧
      (∀ (m : Fin M) (f : Fin M → ZMod 2),
        (Q m f).SatisfiesRobustCapacityRankCondition (U := 0) m) ∧
      (∀ (m : Fin M) (f : Fin M → ZMod 2),
        (Q m f).SatisfiesByzantineCapacityRankCondition (B := 0) m) ∧
      ∀ m : Fin M,
        downloadRate (1 : ℝ) (expectedServerDownloadRank Q m) < robustCapacity S M := by
  intro hS2 Q
  have hbasic : ∀ (m : Fin M) (f : Fin M → ZMod 2),
      (Q m f).SatisfiesBasicCapacityRankCondition m := fun m f ↦
    padIdleServers_satisfiesBasicCapacityRankCondition hS2
      (cgksQuery_satisfiesRepairedBasicCapacityRankCondition m f).to_literal
  refine ⟨fun m f ↦ padIdleServers_satisfiesCorrectnessCondition hS2
      (cgksQuery_satisfiesCorrectnessCondition m f),
    fun j m m' qj ↦ card_feasibleFactorsSingle_padIdleServers_eq hS2
      (cgksQuery (K := ZMod 2)) card_feasibleFactorsSingle_cgksQuery_eq j m m' qj,
    hbasic,
    fun m f ↦ ((Q m f).satisfiesAdversarialCapacityRankCondition_self_iff m).mpr (hbasic m f),
    fun m f ↦ ((Q m f).satisfiesAdversarialCapacityRankCondition_self_iff m).mpr (hbasic m f),
    fun m ↦ ?_⟩
  change downloadRate (1 : ℝ)
    (expectedServerDownloadRank (fun m' f ↦ padIdleServers hS2 (cgksQuery m' f)) m) <
    robustCapacity S M
  rw [downloadRate_def, sum_expectedServerDownloadRank_padIdleServers hS2 (cgksQuery (K :=
    ZMod 2)) m,
    ← downloadRate_def, downloadRate_cgksQuery_zmod2_eq_robustCapacity (by omega : 1 ≤ M) m]
  exact robustCapacity_two_lt_of_three_le hS hM

/-- The padded CGKS scheme fails Repaired Lemma 4 (`SatisfiesRepairedBasicCapacityRankCondition`)
because idle servers have interference rank $0$ while the stacked interference rank is $1$. -/
theorem not_satisfiesRepairedBasicCapacityRankCondition_cgksPaddedQuery
    {S M : ℕ} (hS : 3 ≤ S) (hM : 2 ≤ M) (m : Fin M) :
    ∃ f : Fin M → ZMod 2,
      ¬ (cgksPaddedQuery (K :=
        ZMod 2) (by omega : 2 ≤ S) m f).SatisfiesRepairedBasicCapacityRankCondition m := by
  let f₀ : Fin M → ZMod 2 := fun k ↦ if k = m then 0 else 1
  refine ⟨f₀, fun hrep ↦ ?_⟩
  have hS2 : 2 ≤ S := by omega
  let j_idle : Fin S := ⟨2, by omega⟩
  have hidle_not : ¬ (j_idle : ℕ) < 2 := by simp [j_idle]
  have hidle_rk :
      ((cgksPaddedQuery (K := ZMod 2) hS2 m f₀).serverSubmatrix j_idle ({m}ᶜ)).rank = 0 :=
    rank_padIdleServers_serverSubmatrix_of_not_lt hS2 (cgksQuery m f₀) hidle_not ({m}ᶜ)
  have hstack_rk :
      ((cgksPaddedQuery (K := ZMod 2) hS2 m f₀).stackedSubmatrix ({m}ᶜ)).rank =
        ((cgksQuery m f₀).stackedSubmatrix ({m}ᶜ)).rank :=
    rank_padIdleServers_stackedSubmatrix hS2 (cgksQuery m f₀) ({m}ᶜ)
  obtain ⟨k₁, hk₁m⟩ : ∃ k₁ : Fin M, k₁ ≠ m := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin M)) ⊆ {m} := fun x _ ↦
      Finset.mem_singleton.mpr (hall x)
    have hcard := Finset.card_le_card hsub
    simp at hcard; omega
  have hcgks_ne : ((cgksQuery m f₀).stackedSubmatrix ({m}ᶜ)).rank ≠ 0 := by
    intro h0
    have hmat0 := matrix_eq_zero_of_rank_eq_zero h0
    have hval := congr_fun (congr_fun hmat0 ⟨0, 0⟩) (⟨k₁, by simp [hk₁m]⟩, 0)
    simp [f₀, hk₁m] at hval
  have heq := hrep.1 j_idle
  rw [hstack_rk, hidle_rk] at heq
  exact hcgks_ne heq

/-- The query constructor of `cgksPaddedQuery` over $\mathbb{F}_2$ is injective on
$\mathrm{Fin}\ M \times (\mathrm{Fin}\ M \to \mathbb{F}_2)$, matching the bijectivity standing
assumption on $\psi(m, F)$ in Section 5.2 (`arxiv.tex:488`). -/
theorem linearQueryConstructor_cgksPaddedQuery_injective
    {S M : ℕ} (hS : 2 ≤ S) :
    Function.Injective
      (linearQueryConstructor (cgksPaddedQuery (S := S) (M := M) (K := ZMod 2) hS)) := by
  rintro ⟨m₁, f₁⟩ ⟨m₂, f₂⟩ hEq
  have h0 : f₁ = f₂ := by
    funext k
    have hblk := congr_fun (congr_fun hEq ⟨0, by omega⟩) k
    have hent := congr_fun (congr_fun hblk 0) 0
    simpa [linearQueryConstructor_apply, cgksPaddedQuery, padIdleServers_block_of_lt,
      cgksQuery_block_zero] using hent
  subst h0
  have hm : m₁ = m₂ := by
    by_contra hne
    have hblk := congr_fun (congr_fun hEq ⟨1, by omega⟩) m₁
    have hent := congr_fun (congr_fun hblk 0) 0
    have h1lt : ((⟨1, by omega⟩ : Fin S) : ℕ) < 2 := Nat.one_lt_two
    change (padIdleServers hS (cgksQuery m₁ f₁)).block ⟨1, by omega⟩ m₁ 0 0 =
      (padIdleServers hS (cgksQuery m₂ f₁)).block ⟨1, by omega⟩ m₁ 0 0 at hent
    rw [padIdleServers_block_of_lt hS _ h1lt, padIdleServers_block_of_lt hS _ h1lt] at hent
    change f₁ m₁ + (if m₁ = m₁ then 1 else 0) = f₁ m₁ + (if m₁ = m₂ then 1 else 0) at hent
    simp only [↓reduceIte, ite_eq_right_iff.mpr (fun h ↦ absurd h hne), add_zero] at hent
    have h10 : (1 : ZMod 2) = 0 := by simpa using congr_arg (fun x ↦ x - f₁ m₁) hent
    exact one_ne_zero h10
  exact Prod.ext hm rfl

end CGKSCounterexample

/-! ## Section 3: Disproof of Literal Theorem 5 Sufficiency ($T \ge 1, T < S, M \ge 2$) -/

section Theorem5Counterexample

/-- Trivial download-all scheme on $S \ge 1$ servers where server $0$ returns all $M$ messages
($Q_0 = \mathbf{E}_M$) and servers $1, \dots, S - 1$ are idle ($Q_j = \mathbf{0}$). -/
@[expose]
def downloadAllQuery {S M : ℕ} {K : Type*} [Zero K] [One K]
    (_hS : 1 ≤ S) (_m : Fin M) (_f : PUnit) : LinearPIRQuery S M 1 (fun _ ↦ M) K where
  block j k := if (j : ℕ) = 0 then Matrix.of fun r _ ↦ if r = k then 1 else 0 else 0

private lemma rank_downloadAllQuery_serverSubmatrix_zero {S M : ℕ} {K : Type*} [Field K]
    (hS : 1 ≤ S) (m : Fin M) (f : PUnit) (I : Finset (Fin M)) :
    ((downloadAllQuery (K := K) hS m f).serverSubmatrix ⟨0, by omega⟩ I).rank = I.card := by
  let A := (downloadAllQuery (K := K) hS m f).serverSubmatrix ⟨0, by omega⟩ I
  apply le_antisymm
  · simpa [Fintype.card_prod, Fintype.card_coe] using A.rank_le_card_width
  · let rowMap : LinearPIRQuery.SubsetCol I 1 → Fin M := fun kc ↦ kc.1.1
    have hsub : A.submatrix rowMap id = (1 : Matrix (LinearPIRQuery.SubsetCol I 1) _ K) := by
      ext ⟨⟨k₁, hk₁⟩, c₁⟩ ⟨⟨k₂, hk₂⟩, c₂⟩
      fin_cases c₁; fin_cases c₂
      by_cases hk : k₁ = k₂
      · subst hk
        simp [A, rowMap, downloadAllQuery, LinearPIRQuery.serverSubmatrix_apply]
      · have hne : (⟨⟨k₁, hk₁⟩, (0 : Fin 1)⟩ : LinearPIRQuery.SubsetCol I 1) ≠
            ⟨⟨k₂, hk₂⟩, 0⟩ := fun h ↦ hk (congr_arg (fun x ↦ x.1.1) h)
        simp [A, rowMap, downloadAllQuery, LinearPIRQuery.serverSubmatrix_apply, hk, hne]
    have h1 : (A.submatrix rowMap id).rank = I.card := by
      rw [hsub, Matrix.rank_one]
      simp [Fintype.card_prod, Fintype.card_coe]
    exact h1 ▸ Matrix.rank_submatrix_le A rowMap id

private lemma rank_downloadAllQuery_serverSubmatrix_pos {S M : ℕ} {K : Type*} [Field K]
    (hS : 1 ≤ S) (m : Fin M) (f : PUnit) {j : Fin S} (hj : (j : ℕ) ≠ 0) (I : Finset (Fin M)) :
    ((downloadAllQuery (K := K) hS m f).serverSubmatrix j I).rank = 0 := by
  have h0 : (downloadAllQuery (K := K) hS m f).serverSubmatrix j I = 0 := by
    ext r kc; simp [downloadAllQuery, LinearPIRQuery.serverSubmatrix_apply, hj]
  rw [h0, Matrix.rank_zero]

private lemma rank_downloadAllQuery_stackedSubmatrix {S M : ℕ} {K : Type*} [Field K]
    (hS : 1 ≤ S) (m : Fin M) (f : PUnit) (I : Finset (Fin M)) :
    ((downloadAllQuery (K := K) hS m f).stackedSubmatrix I).rank = I.card := by
  apply le_antisymm
  · simpa [Fintype.card_prod, Fintype.card_coe] using
      ((downloadAllQuery (K := K) hS m f).stackedSubmatrix I).rank_le_card_width
  · rw [← rank_downloadAllQuery_serverSubmatrix_zero (K := K) hS m f I]
    exact (downloadAllQuery (K := K) hS m f).rank_serverSubmatrix_le_rank_stackedSubmatrix
      ⟨0, by omega⟩ I

private lemma rank_downloadAllQuery_subsetSubmatrix_of_mem {S M : ℕ} {K : Type*} [Field K]
    (hS : 1 ≤ S) (m : Fin M) (f : PUnit) {T_set : Finset (Fin S)}
    (h0 : (⟨0, by omega⟩ : Fin S) ∈ T_set) (I : Finset (Fin M)) :
    ((downloadAllQuery (K := K) hS m f).subsetSubmatrix T_set I).rank = I.card := by
  apply le_antisymm
  · simpa [Fintype.card_prod, Fintype.card_coe] using
      ((downloadAllQuery (K := K) hS m f).subsetSubmatrix T_set I).rank_le_card_width
  · rw [← rank_downloadAllQuery_serverSubmatrix_zero (K := K) hS m f I]
    exact (downloadAllQuery (K := K) hS m f).rank_serverSubmatrix_le_rank_subsetSubmatrix h0 I

private lemma rank_downloadAllQuery_subsetSubmatrix_of_notMem {S M : ℕ} {K : Type*} [Field K]
    (hS : 1 ≤ S) (m : Fin M) (f : PUnit) {T_set : Finset (Fin S)}
    (h0 : (⟨0, by omega⟩ : Fin S) ∉ T_set) (I : Finset (Fin M)) :
    ((downloadAllQuery (K := K) hS m f).subsetSubmatrix T_set I).rank = 0 := by
  have hzero : (downloadAllQuery (K := K) hS m f).subsetSubmatrix T_set I = 0 := by
    ext ⟨⟨j, hj⟩, r⟩ kc
    have hj0 : (j : ℕ) ≠ 0 := fun h ↦
      h0 (by rwa [show (⟨0, by omega⟩ : Fin S) = j from Fin.ext h.symm])
    simp [downloadAllQuery, LinearPIRQuery.subsetSubmatrix_apply, hj0]
  rw [hzero, Matrix.rank_zero]

/-- **Formal Disproof of Sufficiency in Literal Theorem 5 (Section 5.5, `arxiv.tex:867–868`)
and Table 2**:
For all $T \ge 1$, $T < S$, and $M \ge 2$ (covering the paper's standing colluding PIR regime
$T \ge 2, T < S, M \ge 2$), the deterministic download-all scheme `downloadAllQuery` satisfies
Theorem 1 correctness, Theorem 4 colluding privacy, literal Theorem 5
(`SatisfiesColludingCapacityRankCondition`), and all Table 2 conditions
(`SatisfiesTable2Conditions`), yet achieves download rate $1/M < \mathcal{C}_{\mathrm{Col}}(S, T,
M)$ and fails Repaired Theorem 5 (`SatisfiesRepairedColludingCapacityRankCondition`). -/
theorem disproof_literal_theorem5_sufficiency
    {S T M : ℕ} (hT : 1 ≤ T) (hTS : T < S) (hM : 2 ≤ M) :
    let hS1 : 1 ≤ S := by omega
    let Q := downloadAllQuery (S := S) (M := M) (K := ZMod 2) hS1
    SatisfiesTable2Conditions T Q ∧
      (∀ m : Fin M,
        downloadRate (1 : ℝ) (expectedServerDownloadRank Q m) < colludingCapacity S T M) ∧
      ∀ m : Fin M, ¬ (Q m PUnit.unit).SatisfiesRepairedColludingCapacityRankCondition T m := by
  intro hS1 Q
  have hcorr : ∀ (m : Fin M) (f : PUnit), (Q m f).SatisfiesCorrectnessCondition m := by
    intro m f
    let Dm : Matrix (Fin 1) (LinearPIRQuery.StackedRow S (fun _ ↦ M)) (ZMod 2) :=
      Matrix.of fun _ jr ↦ if jr = ⟨⟨0, by omega⟩, m⟩ then 1 else 0
    refine ⟨Dm, ?_⟩
    ext r ⟨k, c⟩
    fin_cases r; fin_cases c
    rw [Matrix.mul_apply, targetBlockMatrix_apply]
    rw [Finset.sum_eq_single (⟨⟨0, by omega⟩, m⟩ : LinearPIRQuery.StackedRow S (fun _ ↦ M))]
    · by_cases hkm : k = m
      · subst hkm
        simp [Dm, Q, downloadAllQuery, LinearPIRQuery.stackedMatrix_apply]
      · simp [Dm, Q, downloadAllQuery, LinearPIRQuery.stackedMatrix_apply, hkm, Ne.symm hkm]
    · intro jr _ hjr; simp [Dm, hjr]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hpriv : ∀ (T_set : Finset (Fin S)), T_set.card = T →
      ∀ (m m' : Fin M) (qT : T_set → (Fin M → Matrix (Fin M) (Fin 1) (ZMod 2))),
        (feasibleFactors (linearQueryConstructor Q) m T_set qT).card =
          (feasibleFactors (linearQueryConstructor Q) m' T_set qT).card := fun _ _ _ _ _ ↦ rfl
  have hcap : ∀ (m : Fin M) (f : PUnit), (Q m f).SatisfiesColludingCapacityRankCondition T m := by
    intro m f
    refine ⟨fun I_bar _ ↦ ?_, ?_⟩
    · rw [rank_downloadAllQuery_stackedSubmatrix (K := ZMod 2) hS1 m f (I_barᶜ),
        Finset.sum_eq_single (⟨0, by omega⟩ : Fin S)]
      · exact (rank_downloadAllQuery_serverSubmatrix_zero (K := ZMod 2) hS1 m f (I_barᶜ)).symm
      · intro j _ hj
        exact rank_downloadAllQuery_serverSubmatrix_pos (K := ZMod 2) hS1 m f
          (fun h ↦ hj (Fin.ext h)) (I_barᶜ)
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · apply le_antisymm
      · have hcard_er : (Finset.univ.erase (⟨0, by omega⟩ : Fin S)).card = S - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        obtain ⟨A, hAsub, hAcard⟩ := Finset.exists_subset_card_eq
          (s := Finset.univ.erase (⟨0, by omega⟩ : Fin S)) (n := T - 1) (by omega)
        have h0A : (⟨0, by omega⟩ : Fin S) ∉ A := fun h ↦ (Finset.mem_erase.mp (hAsub h)).1 rfl
        let T₀ : Finset (Fin S) := insert ⟨0, by omega⟩ A
        have hT₀_mem : T₀ ∈ Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = T) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [Finset.card_insert_of_notMem h0A, hAcard]; omega⟩
        calc ((Q m f).stackedSubmatrix ({m}ᶜ)).rank
            = ({m}ᶜ : Finset (Fin M)).card :=
              rank_downloadAllQuery_stackedSubmatrix (K := ZMod 2) hS1 m f ({m}ᶜ)
          _ = ((Q m f).subsetSubmatrix T₀ ({m}ᶜ)).rank :=
              (rank_downloadAllQuery_subsetSubmatrix_of_mem (K := ZMod 2) hS1 m f
                (Finset.mem_insert_self _ _) ({m}ᶜ)).symm
          _ ≤ (Finset.univ.filter (fun B : Finset (Fin S) ↦ B.card = T)).sup
                fun B ↦ ((Q m f).subsetSubmatrix B ({m}ᶜ)).rank :=
              Finset.le_sup (f := fun B ↦ ((Q m f).subsetSubmatrix B ({m}ᶜ)).rank) hT₀_mem
      · exact (Q m f).sup_rank_subsetSubmatrix_le_rank_stackedSubmatrix _ ({m}ᶜ)
  refine ⟨⟨hcorr, hpriv, hcap⟩, fun m ↦ ?_, fun m hrep ↦ ?_⟩
  · have hsum : (∑ j : Fin S, expectedServerDownloadRank Q m j) = (M : ℝ) := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin S)]
      · rw [expectedServerDownloadRank_def]
        simp only [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one, Q]
        exact_mod_cast (rank_downloadAllQuery_serverSubmatrix_zero (K := ZMod 2) hS1 m PUnit.unit
          Finset.univ).trans (by simp)
      · intro j _ hj
        rw [expectedServerDownloadRank_def]
        simp only [Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, div_one, Q]
        exact_mod_cast rank_downloadAllQuery_serverSubmatrix_pos (K := ZMod 2) hS1 m PUnit.unit
          (fun h ↦ hj (Fin.ext h)) Finset.univ
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [downloadRate_def, hsum, colludingCapacity_def]
    have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_nonneg : (0 : ℝ) ≤ (T : ℝ) / (S : ℝ) := div_nonneg (Nat.cast_nonneg _) hS_pos.le
    have hq_lt_one : (T : ℝ) / (S : ℝ) < 1 :=
      (div_lt_one hS_pos).mpr (by exact_mod_cast hTS)
    have h1q_pos : 0 < 1 - (T : ℝ) / (S : ℝ) := sub_pos.mpr hq_lt_one
    have hgeom : (1 - (T : ℝ) / (S : ℝ)) / (1 - ((T : ℝ) / (S : ℝ)) ^ M) =
        1 / ∑ k ∈ Finset.range M, ((T : ℝ) / (S : ℝ)) ^ k := by
      rw [← geom_sum_mul_neg ((T : ℝ) / (S : ℝ)) M]
      simpa [one_mul] using
        mul_div_mul_right (1 : ℝ) (∑ k ∈ Finset.range M, ((T : ℝ) / (S : ℝ)) ^ k) h1q_pos.ne'
    rw [hgeom]
    have hsum_pos : 0 < ∑ k ∈ Finset.range M, ((T : ℝ) / (S : ℝ)) ^ k := by
      refine lt_of_lt_of_le (by norm_num : (0 : ℝ) < ((T : ℝ) / (S : ℝ)) ^ 0) ?_
      exact Finset.single_le_sum (f := fun k ↦ ((T : ℝ) / (S : ℝ)) ^ k)
        (fun k _ ↦ pow_nonneg hq_nonneg k) (Finset.mem_range.mpr (by omega))
    refine one_div_lt_one_div_of_lt hsum_pos ?_
    have hM_eq : (M : ℝ) = ∑ _k ∈ Finset.range M, (1 : ℝ) := by simp
    rw [hM_eq]
    refine Finset.sum_lt_sum (fun k _ ↦ pow_le_one₀ hq_nonneg hq_lt_one.le) ?_
    exact ⟨1, Finset.mem_range.mpr hM, by simpa using hq_lt_one⟩
  · have hcard_er : (Finset.univ.erase (⟨0, by omega⟩ : Fin S)).card = S - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    obtain ⟨T₁, hT₁sub, hT₁card⟩ := Finset.exists_subset_card_eq
      (s := Finset.univ.erase (⟨0, by omega⟩ : Fin S)) (n := T) (by omega)
    have h0T₁ : (⟨0, by omega⟩ : Fin S) ∉ T₁ := fun h ↦ (Finset.mem_erase.mp (hT₁sub h)).1 rfl
    have heq := hrep.2 T₁ hT₁card
    rw [rank_downloadAllQuery_stackedSubmatrix (K := ZMod 2) hS1 m PUnit.unit ({m}ᶜ),
      rank_downloadAllQuery_subsetSubmatrix_of_notMem (K := ZMod 2) hS1 m PUnit.unit h0T₁ ({m}ᶜ),
      Finset.card_compl, Fintype.card_fin, Finset.card_singleton] at heq
    omega

end Theorem5Counterexample

end Papers.arxiv_2511_06003
