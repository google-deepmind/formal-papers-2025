module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Torres, Ramavarapu Sreenivas, Richard
   Sowers, "Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees",
   arXiv:2510.02727 (v2), https://arxiv.org/abs/2510.02727v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02727.Tree
public import Papers.arxiv_2510_02727.Cardinality
public import Papers.arxiv_2510_02727.PositiveSeed
public import Papers.arxiv_2510_02727.MassLayers
public import Papers.arxiv_2510_02727.Symmetry

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Stage Partition, Stage Seeds, Shift-and-Reseed, and Positive Reduction

Formalizes Section 5.1 stage blocks, maximal seeds, the shift-and-reseed operator $\mathcal S_M$,
and stage-to-positive reduction from `arXiv:2510.02727v2`:

- Stage blocks and partition (`maxStage`, `stageBlock`, `mem_stageBlock`,
  `mem_stageBlock_iff_supportMin`, `stageBlock_zero`, `stageBlock_disjoint`,
  `cardSet_eq_biUnion_stageBlock`; `\label{eq:stage-blocks}`).
- Maximal stage seeds (`stageSeedCount`, `stageSeed`, `stageSeed_apply`, `stageSeed_zero`,
  `stageSeed_mem_stageBlock`, `cardPrec_stageSeed_of_ne`; `\label{prop:stage-seed}`).
- Shift-and-reseed operator (`shiftAndReseed`, `shiftAndReseed_stageSeed_eq`;
  `\label{alg:init_neg_array}`).
- Positive stage reduction and dynamic total count (`stagePositiveMap`, `stagePositiveInv`,
  `stageBlockEquivPosCardSet`, `stagePositiveMap_stageSeed`, `cardPrec_stagePositiveMap_iff`,
  `card_stageBlock_eq`, `card_cardSet_eq_dynamic`, `card_cardSet_seven_two`;
  `\label{prop:stage-positive-reduction}`).
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

/-! ### Stage Blocks and Stage Partition -/

/-- Final outer stage index $T = -k_-$. -/
def maxStage (D : ℕ) (kStar : ℤ) : ℕ :=
  (-kMinus D kStar).toNat

/-- Key identities linking `maxStage D kStar` with `kMinus` and `kPlus`. -/
theorem maxStage_spec {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (maxStage D kStar : ℤ) = -kMinus D kStar ∧
      (maxStage D kStar : ℤ) = kPlus D kStar - kStar ∧
      2 * maxStage D kStar ≤ D - kStar.toNat := by
  have hkm := kMinus_le_zero (abs_le.mpr ⟨by omega, hk⟩)
  have hadd := kMinus_add_kPlus D kStar; have h2 := two_mul_kMinus_ge D kStar
  dsimp only [maxStage]; omega

/-- Stage block $\mathcal{B}_M$ consisting of cardinality tuples whose lowest occupied position
is `-M`. -/
noncomputable def stageBlock (D : ℕ) (kStar : ℤ) (M : ℕ) : Finset (VisitCounts D kStar) :=
  @Finset.filter _
    (fun c : VisitCounts D kStar ↦
      0 < c (-(M : ℤ)) ∧ ∀ k ∈ Finset.Ico (kMinus D kStar) (-(M : ℤ)), c k = 0)
    (fun _ ↦ inferInstance) (cardSet D kStar)

/-- Characterization of `stageBlock D kStar M` by `0 < c (-M)` and vanishing below `-M`. -/
theorem mem_stageBlock {D : ℕ} {kStar : ℤ} {M : ℕ} {c : VisitCounts D kStar} :
    c ∈ stageBlock D kStar M ↔
      c ∈ cardSet D kStar ∧ 0 < c (-(M : ℤ)) ∧ ∀ k < -(M : ℤ), c k = 0 := by
  simp only [stageBlock, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨fun ⟨hc, hpos, hzero⟩ ↦ ⟨hc, hpos, fun k hk ↦ ?_⟩,
    fun ⟨hc, hpos, hzero⟩ ↦ ⟨hc, hpos, fun k hk ↦ hzero k hk.2⟩⟩
  exact if hkm : kMinus D kStar ≤ k then hzero k ⟨hkm, hk⟩
    else c.apply_eq_zero_of_not_mem (fun hm ↦ hkm (mem_cardRange.mp hm).1)

/-- `c ∈ stageBlock D kStar M` iff `c ∈ cardSet D kStar` and `supportMin c = -M`. -/
theorem mem_stageBlock_iff_supportMin {D : ℕ} {kStar : ℤ} {M : ℕ} {c : VisitCounts D kStar} :
    c ∈ stageBlock D kStar M ↔ c ∈ cardSet D kStar ∧ supportMin c = -(M : ℤ) := by
  rw [mem_stageBlock]
  refine ⟨fun ⟨hc, hpos, hzero⟩ ↦ ⟨hc, ?_⟩,
    fun ⟨hc, hmin⟩ ↦ ⟨hc, ?_, fun k hk ↦ apply_eq_zero_of_lt_supportMin (hmin ▸ hk)⟩⟩
  · refine le_antisymm (supportMin_le_of_pos hpos) ?_
    have hmin := apply_supportMin_pos ⟨-(M : ℤ), mem_supportSet.mpr hpos⟩
    by_contra hlt; push Not at hlt; have hz := hzero (supportMin c) hlt; omega
  · rw [← hmin]; exact apply_supportMin_pos (support_nonempty_of_mem_cardSet hc)

/-- Stage `0` equals the positive cardinality set. -/
theorem stageBlock_zero (D : ℕ) (kStar : ℤ) : stageBlock D kStar 0 = PosCardSet D kStar := by
  ext c; rw [mem_stageBlock_iff_supportMin]
  refine ⟨fun ⟨hc, hmin⟩ ↦ (mem_PosCardSet_iff_supportMin_eq_zero hc).mpr (by simpa using hmin),
    fun hc ↦ let hcS := PosCardSet_subset_cardSet D kStar hc
      ⟨hcS, by simpa using (mem_PosCardSet_iff_supportMin_eq_zero hcS).mp hc⟩⟩

/-- Distinct stage blocks are pairwise disjoint. -/
theorem stageBlock_disjoint (D : ℕ) (kStar : ℤ) {M₁ M₂ : ℕ} (h : M₁ ≠ M₂) :
    Disjoint (stageBlock D kStar M₁) (stageBlock D kStar M₂) := by
  rw [Finset.disjoint_left]; intro c hc₁ hc₂
  rw [mem_stageBlock_iff_supportMin] at hc₁ hc₂; omega

/-- Stage blocks `M ∈ [0, maxStage D kStar]` partition `cardSet D kStar`. -/
theorem cardSet_eq_biUnion_stageBlock (D : ℕ) (kStar : ℤ) :
    cardSet D kStar = (Finset.Icc 0 (maxStage D kStar)).biUnion (stageBlock D kStar) := by
  ext c; simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_stageBlock_iff_supportMin]
  refine ⟨fun hc ↦ ?_, fun ⟨_, _, hc, _⟩ ↦ hc⟩
  have hs := support_nonempty_of_mem_cardSet hc
  have hle0 := supportMin_le_zero hc
  have hkm := (mem_cardRange.mp (supportMin_mem_cardRange hs)).1
  exact ⟨(-supportMin c).toNat, ⟨Nat.zero_le _, by dsimp only [maxStage]; omega⟩, hc, by omega⟩

/-- Support and admissibility invariants for elements of `stageBlock D kStar M`. -/
theorem stageBlock_invariants {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M : ℕ} (hM : M ≤ maxStage D kStar) {c : VisitCounts D kStar} (hc : c ∈ stageBlock D kStar M) :
    c ∈ cardSet D kStar ∧ supportMin c = -(M : ℤ) ∧
      kStar ≤ supportMax c ∧ supportMax c ≤ kPlus D kStar - (M : ℤ) ∧
      SupportAdmissible D kStar (-(M : ℤ)) (supportMax c) c ∧
      (∀ k, kPlus D kStar - (M : ℤ) < k → c k = 0) := by
  have hspec := maxStage_spec h0 hk
  obtain ⟨hcS, hmin⟩ := mem_stageBlock_iff_supportMin.mp hc
  have hs := support_nonempty_of_mem_cardSet hcS
  have hkb := kStar_le_supportMax hcS
  have hbkp := (mem_cardRange.mp (supportMax_mem_cardRange hs)).2
  have hadm := (mem_cardSet_iff_supportAdmissible_and_support h0 hk (by omega) (by omega) hkb
    hbkp c).mp ⟨hcS, hmin, rfl⟩
  have hb_le : supportMax c ≤ kPlus D kStar - (M : ℤ) := by
    have hIcc : Finset.Icc (-(M : ℤ)) (supportMax c) ⊆ cardRange D kStar := fun k hkI ↦
      mem_cardRange.mpr ⟨by rw [Finset.mem_Icc] at hkI; omega,
        (Finset.mem_Icc.mp hkI).2.trans hbkp⟩
    have hsum_lb : ∑ k ∈ Finset.Icc (-(M : ℤ)) (supportMax c),
        (1 + (if -(M : ℤ) < k ∧ k ≤ 0 then 1 else 0) +
          (if kStar ≤ k ∧ k < supportMax c then 1 else 0)) ≤ D + 1 := by
      rw [← hadm.2.1]
      exact (Finset.sum_le_sum fun k hkI ↦ by
        rw [Finset.mem_Icc] at hkI; exact hadm.2.2 k hkI.1 hkI.2).trans
        (Finset.sum_le_sum_of_subset hIcc)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Int.card_Icc,
      smul_eq_mul, mul_one, sum_Icc_ite_lt_le le_rfl (h0.trans hkb) (by omega),
      sum_Icc_ite_le_lt (by omega) le_rfl hkb] at hsum_lb
    have h2 := le_two_mul_kPlus_add_one D kStar; omega
  exact ⟨hcS, hmin, hkb, hb_le, hadm, fun _ hgt ↦ apply_eq_zero_of_supportMax_lt (by omega)⟩

/-! ### Stage Seeds and Shift-and-Reseed -/

/-- Coordinate formula for the stage-`M` maximal seed `\hat{s}^{(M)}`. -/
def stageSeedCount (D : ℕ) (kStar : ℤ) (M : ℕ) (k : ℤ) : ℕ :=
  if -(M : ℤ) ≤ k ∧ k ≤ kPlus D kStar - (M : ℤ) then
    1 + (if -(M : ℤ) < k ∧ k ≤ 0 then 1 else 0) +
      (if kStar ≤ k ∧ k < kPlus D kStar - (M : ℤ) then 1 else 0) +
      (if k = kPlus D kStar - (M : ℤ) then betaTerm D kStar - 1 else 0)
  else 0

/-- Definitional expansion of `stageSeedCount`. -/
theorem stageSeedCount_def (D : ℕ) (kStar : ℤ) (M : ℕ) (k : ℤ) :
    stageSeedCount D kStar M k =
      if -(M : ℤ) ≤ k ∧ k ≤ kPlus D kStar - (M : ℤ) then
        1 + (if -(M : ℤ) < k ∧ k ≤ 0 then 1 else 0) +
          (if kStar ≤ k ∧ k < kPlus D kStar - (M : ℤ) then 1 else 0) +
          (if k = kPlus D kStar - (M : ℤ) then betaTerm D kStar - 1 else 0)
      else 0 := rfl

/-- Maximal stage seed `\hat{s}^{(M)}` of stage `M`. -/
def stageSeed (D : ℕ) (kStar : ℤ) (M : ℕ) : VisitCounts D kStar :=
  VisitCounts.ofFn (stageSeedCount D kStar M)

/-- Coordinate evaluation of `stageSeed` when `0 ≤ kStar ≤ D` and `M ≤ maxStage D kStar`. -/
theorem stageSeed_apply {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M : ℕ} (hM : M ≤ maxStage D kStar) (k : ℤ) :
    stageSeed D kStar M k = stageSeedCount D kStar M k := by
  have hspec := maxStage_spec h0 hk
  dsimp only [stageSeed]; rw [VisitCounts.ofFn_apply]; split_ifs with hmem
  · rfl
  · rw [mem_cardRange] at hmem; dsimp only [stageSeedCount]; split_ifs <;> omega

/-- Stage-`0` seed reduces to the maximal positive seed `maxPosSeed D kStar`. -/
theorem stageSeed_zero {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    stageSeed D kStar 0 = maxPosSeed D kStar := by
  apply VisitCounts.ext; ext k
  rw [VisitCounts.count_eq_apply, VisitCounts.count_eq_apply,
    stageSeed_apply h0 hk (Nat.zero_le _), maxPosSeed_apply h0 hk, maxPosSeedCount_def]
  rw [stageSeedCount_def]
  have hks_kp := kStar_le_kPlus (abs_le.mpr ⟨by omega, hk⟩)
  have hbt := (betaTerm_spec D kStar).1
  simp only [Nat.cast_zero, neg_zero, sub_zero]; split_ifs <;> omega

/-- `stageSeed D kStar M` belongs to `stageBlock D kStar M`. -/
theorem stageSeed_mem_stageBlock {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M : ℕ} (hM : M ≤ maxStage D kStar) :
    stageSeed D kStar M ∈ stageBlock D kStar M := by
  have hspec := maxStage_spec h0 hk
  let a : ℤ := -(M : ℤ); let b : ℤ := kPlus D kStar - (M : ℤ)
  have hka : kMinus D kStar ≤ a := by dsimp [a]; omega
  have ha0 : a ≤ 0 := by dsimp [a]; omega
  have hkb : kStar ≤ b := by dsimp [b]; omega
  have hbkp : b ≤ kPlus D kStar := by dsimp [b]; omega
  have hIcc_sub : Finset.Icc a b ⊆ cardRange D kStar := fun k hkI ↦
    mem_cardRange.mpr ⟨hka.trans (Finset.mem_Icc.mp hkI).1, (Finset.mem_Icc.mp hkI).2.trans hbkp⟩
  have hadm : SupportAdmissible D kStar a b (stageSeed D kStar M) := by
    refine ⟨fun k _ hkI ↦ ?_, ?_, fun k hak hkb' ↦ ?_⟩
    · rw [stageSeed_apply h0 hk hM, stageSeedCount_def, ite_eq_right hkI]
    · rw [← Finset.sum_subset hIcc_sub (fun k _ hkI ↦ by
        rw [stageSeed_apply h0 hk hM, stageSeedCount_def, ite_eq_right (by simpa using hkI)])]
      have hcon : ∑ k ∈ Finset.Icc a b, stageSeed D kStar M k =
          ∑ k ∈ Finset.Icc a b, (1 + (if a < k ∧ k ≤ 0 then 1 else 0) +
            (if kStar ≤ k ∧ k < b then 1 else 0) +
            (if k = b then betaTerm D kStar - 1 else 0)) :=
        Finset.sum_congr rfl fun k hkI ↦ by
          rw [stageSeed_apply h0 hk hM, stageSeedCount_def, ite_eq_left (Finset.mem_Icc.mp hkI)]
      rw [hcon, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, Int.card_Icc, smul_eq_mul, mul_one,
        sum_Icc_ite_lt_le le_rfl (h0.trans hkb) ha0, sum_Icc_ite_le_lt (ha0.trans h0) le_rfl hkb,
        Finset.sum_ite_eq' (Finset.Icc a b) b, ite_eq_left (Finset.mem_Icc.mpr
          ⟨ha0.trans (h0.trans hkb), le_rfl⟩)]
      have hbt := betaTerm_spec D kStar; omega
    · dsimp only [a, b] at hak hkb'
      rw [stageSeed_apply h0 hk hM, stageSeedCount_def,
        ite_eq_left (show -(M : ℤ) ≤ k ∧ k ≤ kPlus D kStar - (M : ℤ) from ⟨hak, hkb'⟩)]
      rcases (betaTerm_spec D kStar).2 with hb | hb <;> (rw [hb]; split_ifs <;> omega)
  have hres := (mem_cardSet_iff_supportAdmissible_and_support h0 hk hka ha0 hkb hbkp
    (stageSeed D kStar M)).mpr hadm
  exact mem_stageBlock_iff_supportMin.mpr ⟨hres.1, hres.2.1⟩

/-- Shift-and-reseed operator $\mathcal{S}_M$ mapping $\hat{s}^{(M)}$ to $\hat{s}^{(M+1)}$
via the local array $v_0, \dots, v_{k_+}$. -/
def shiftAndReseed (D : ℕ) (kStar : ℤ) (M : ℕ) (c : VisitCounts D kStar) : VisitCounts D kStar :=
  let kp := (kPlus D kStar).toNat
  let v₀ : ℕ → ℕ := fun j ↦ if j = 0 then 1 else c ((j : ℤ) - (M : ℤ) - 1)
  let v₁ : ℕ → ℕ := fun j ↦ if betaTerm D kStar = 1 ∧ j = kp then v₀ j - 1 else v₀ j
  let v₂ : ℕ → ℕ := fun j ↦ if j = 1 then v₁ j + 1 else v₁ j
  VisitCounts.ofFn fun k ↦
    if -(M : ℤ) - 1 ≤ k ∧ k ≤ kPlus D kStar - (M : ℤ) - 1 then
      v₂ (k + (M : ℤ) + 1).toNat
    else 0

/-- Correctness of `shiftAndReseed`: for `M < maxStage D kStar`, applying `shiftAndReseed` to
`stageSeed D kStar M` produces `stageSeed D kStar (M + 1)`. -/
theorem shiftAndReseed_stageSeed_eq {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M : ℕ} (hM : M < maxStage D kStar) :
    shiftAndReseed D kStar M (stageSeed D kStar M) = stageSeed D kStar (M + 1) := by
  have hspec := maxStage_spec h0 hk; have hbt := betaTerm_spec D kStar
  rw [VisitCounts.ext_iff_mem_cardRange]; intro k hkR
  rw [stageSeed_apply h0 hk (by omega : M + 1 ≤ maxStage D kStar)]
  dsimp only [shiftAndReseed]; rw [VisitCounts.ofFn_apply_of_mem _ hkR]
  by_cases hwin : -(M : ℤ) - 1 ≤ k ∧ k ≤ kPlus D kStar - (M : ℤ) - 1
  · rw [ite_eq_left hwin, stageSeedCount_def]
    rw [ite_eq_left (by omega : -((M + 1 : ℕ) : ℤ) ≤ k ∧ k ≤ kPlus D kStar - ((M + 1 : ℕ) : ℤ))]
    set j := (k + (M : ℤ) + 1).toNat
    have hj_eq : (j : ℤ) = k + (M : ℤ) + 1 := by omega
    have hprev : (j : ℤ) - (M : ℤ) - 1 = k := by omega
    have hseed := stageSeed_apply h0 hk hM.le k
    by_cases hj0 : j = 0
    · have hk_eq : k = -(M : ℤ) - 1 := by omega
      have hkp_pos : 1 ≤ (kPlus D kStar).toNat := by omega
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hj0]
      split_ifs <;> omega
    · have hv0 : (if j = 0 then 1 else stageSeed D kStar M ((j : ℤ) - (M : ℤ) - 1)) =
          stageSeed D kStar M k := by rw [ite_eq_right hj0, hprev]
      have htop_ge2 : betaTerm D kStar = 1 → j = (kPlus D kStar).toNat →
          2 ≤ stageSeed D kStar M k := fun _ hjkp ↦ by
        have hk_top : k = kPlus D kStar - (M : ℤ) - 1 := by omega
        rw [hseed, stageSeedCount_def, ite_eq_left (by omega),
          ite_eq_left (by omega : kStar ≤ k ∧ k < kPlus D kStar - (M : ℤ))]; omega
      rw [hv0]
      rcases eq_or_ne j 1 with hj1 | hj1 <;> rcases eq_or_ne j (kPlus D kStar).toNat with hjp | hjp
      · have hk0 : k = -(M : ℤ) := by omega
        have hkt : k = kPlus D kStar - (M : ℤ) - 1 := by omega
        rcases hbt.2 with hb1 | hb2
        · have h2 := htop_ge2 hb1 hjp
          rw [ite_eq_left hj1, ite_eq_left ⟨hb1, hjp⟩]
          rw [hseed, stageSeedCount_def, ite_eq_left (by omega)]
          split_ifs <;> omega
        · rw [ite_eq_left hj1, ite_eq_right (by omega)]
          rw [hseed, stageSeedCount_def, ite_eq_left (by omega)]
          split_ifs <;> omega
      · have hk0 : k = -(M : ℤ) := by omega
        rw [ite_eq_left hj1, ite_eq_right (by omega), hseed, stageSeedCount_def,
          ite_eq_left (by omega)]
        split_ifs <;> omega
      · have hkt : k = kPlus D kStar - (M : ℤ) - 1 := by omega
        rcases hbt.2 with hb1 | hb2
        · have h2 := htop_ge2 hb1 hjp
          rw [ite_eq_right hj1, ite_eq_left ⟨hb1, hjp⟩, hseed, stageSeedCount_def,
            ite_eq_left (by omega)]
          split_ifs <;> omega
        · rw [ite_eq_right hj1, ite_eq_right (by omega), hseed, stageSeedCount_def,
            ite_eq_left (by omega)]
          split_ifs <;> omega
      · rw [ite_eq_right hj1, ite_eq_right (by omega), hseed, stageSeedCount_def,
          ite_eq_left (by omega)]
        split_ifs <;> omega
  · rw [ite_eq_right hwin, stageSeedCount_def, ite_eq_right (by omega)]

/-! ### Stage-to-Positive Reduction and Dynamic Total Count -/

/-- Reduction map from stage block `stageBlock D kStar M` to `PosCardSet (D - M) (kStar + M)`. -/
def stagePositiveMap (D : ℕ) (kStar : ℤ) (M : ℕ) (c : VisitCounts D kStar) :
    VisitCounts (D - M) (kStar + (M : ℤ)) :=
  VisitCounts.ofFn fun j ↦ c (j - (M : ℤ)) - (if 1 ≤ j ∧ j ≤ (M : ℤ) then 1 else 0)

/-- Inverse reduction map reconstructing `stageBlock D kStar M` from
`PosCardSet (D - M) (kStar + M)`. -/
def stagePositiveInv (D : ℕ) (kStar : ℤ) (M : ℕ)
    (c' : VisitCounts (D - M) (kStar + (M : ℤ))) : VisitCounts D kStar :=
  VisitCounts.ofFn fun k ↦
    if -(M : ℤ) ≤ k ∧ k ≤ kPlus D kStar - (M : ℤ) then
      c' (k + (M : ℤ)) + (if -(M : ℤ) < k ∧ k ≤ 0 then 1 else 0)
    else 0

/-- Forward image of `stagePositiveMap` lies in `PosCardSet (D - M) (kStar + M)`. -/
theorem stagePositiveMap_mem_posCardSet {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    (hk : kStar ≤ D) {M : ℕ} (hM : M ≤ maxStage D kStar) {c : VisitCounts D kStar}
    (hc : c ∈ stageBlock D kStar M) :
    stagePositiveMap D kStar M c ∈ PosCardSet (D - M) (kStar + (M : ℤ)) := by
  have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
  have h0' : 0 ≤ kStar + (M : ℤ) := by omega
  have hks' : kStar + (M : ℤ) ≤ (D - M : ℕ) := by rw [Int.ofNat_sub hMD]; omega
  obtain ⟨_, _, hkb, hb_le, hadm, _⟩ := stageBlock_invariants h0 hk hM hc
  let b' := supportMax c + (M : ℤ)
  have hb'_le : b' ≤ kPlus (D - M) (kStar + (M : ℤ)) := by rw [kPlus_shift hMD]; dsimp [b']; omega
  have hkm' : kMinus (D - M) (kStar + (M : ℤ)) ≤ 0 := by rw [kMinus_shift hMD]; omega
  have hadm' : SupportAdmissible (D - M) (kStar + (M : ℤ)) 0 b' (stagePositiveMap D kStar M c) := by
    refine ⟨fun j hjR hjI ↦ ?_, ?_, fun j hj0 hjb ↦ ?_⟩
    · dsimp only [stagePositiveMap]; rw [VisitCounts.ofFn_apply_of_mem _ hjR]
      have hc0 : c (j - (M : ℤ)) = 0 :=
        if hjm : j - (M : ℤ) ∈ cardRange D kStar then
          hadm.1 (j - (M : ℤ)) hjm (by dsimp [b'] at hjI; omega)
        else c.apply_eq_zero_of_not_mem hjm
      rw [hc0]; simp
    · rw [Finset.sum_congr rfl fun j hjR ↦
        show stagePositiveMap D kStar M c j =
            c (j - (M : ℤ)) - (if 1 ≤ j ∧ j ≤ (M : ℤ) then 1 else 0) from by
          dsimp only [stagePositiveMap]; exact VisitCounts.ofFn_apply_of_mem _ hjR]
      have hle_ind : ∀ j ∈ cardRange (D - M) (kStar + (M : ℤ)),
          (if 1 ≤ j ∧ j ≤ (M : ℤ) then 1 else 0) ≤ c (j - (M : ℤ)) := fun j _ ↦ by
        split_ifs with hjM
        · have := hadm.2.2 (j - (M : ℤ)) (by omega) (by omega); omega
        · exact Nat.zero_le _
      rw [Finset.sum_tsub_distrib _ hle_ind]
      have hshift : ∑ j ∈ cardRange (D - M) (kStar + (M : ℤ)), c (j - (M : ℤ)) = D + 1 := by
        have hIcc_sub : Finset.Icc (kMinus D kStar) (kPlus D kStar - (M : ℤ)) ⊆ cardRange D kStar :=
          fun k hkI ↦ mem_cardRange.mpr
            ⟨(Finset.mem_Icc.mp hkI).1, (Finset.mem_Icc.mp hkI).2.trans (by omega)⟩
        rw [← hadm.2.1, ← Finset.sum_subset hIcc_sub (fun k hkR hkI ↦
          hadm.1 k hkR (fun hk' ↦ hkI (Finset.mem_Icc.mpr
            ⟨(mem_cardRange.mp hkR).1, hk'.2.trans hb_le⟩)))]
        rw [cardRange_def, kMinus_shift hMD, kPlus_shift hMD]
        simpa [sub_eq_add_neg] using
          sum_Icc_shift (kMinus D kStar + (M : ℤ)) (kPlus D kStar) (-(M : ℤ)) c
      have hind : ∑ j ∈ cardRange (D - M) (kStar + (M : ℤ)),
          (if 1 ≤ j ∧ j ≤ (M : ℤ) then (1 : ℕ) else 0) = M := by
        have hsub : Finset.Icc (1 : ℤ) (M : ℤ) ⊆ cardRange (D - M) (kStar + (M : ℤ)) :=
          fun j hj ↦ by
            rw [Finset.mem_Icc] at hj; rw [mem_cardRange, kMinus_shift hMD, kPlus_shift hMD]; omega
        have hf : (cardRange (D - M) (kStar + (M : ℤ))).filter (fun j ↦ 1 ≤ j ∧ j ≤ (M : ℤ)) =
            Finset.Icc 1 (M : ℤ) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨fun h ↦ h.2, fun hj ↦ ⟨hsub (Finset.mem_Icc.mpr hj), hj⟩⟩
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, hf, Int.card_Icc,
          smul_eq_mul, mul_one]; omega
      rw [hshift, hind, Nat.sub_add_comm hMD]
    · have hjR : j ∈ cardRange (D - M) (kStar + (M : ℤ)) :=
        mem_cardRange.mpr ⟨hkm'.trans hj0, hjb.trans hb'_le⟩
      dsimp only [stagePositiveMap]; rw [VisitCounts.ofFn_apply_of_mem _ hjR]
      have hlb := hadm.2.2 (j - (M : ℤ)) (by omega) (by dsimp [b'] at hjb; omega)
      dsimp [b'] at hjb; split_ifs at hlb ⊢ <;> omega
  have hres := (mem_cardSet_iff_supportAdmissible_and_support h0' hks' hkm' le_rfl
    (by dsimp [b']; omega) hb'_le (stagePositiveMap D kStar M c)).mpr hadm'
  exact (mem_PosCardSet_iff_supportMin_eq_zero hres.1).mpr hres.2.1

/-- Inverse image of `stagePositiveInv` lies in `stageBlock D kStar M`. -/
theorem stagePositiveInv_mem_stageBlock {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    (hk : kStar ≤ D) {M : ℕ} (hM : M ≤ maxStage D kStar)
    {c' : VisitCounts (D - M) (kStar + (M : ℤ))}
    (hc' : c' ∈ PosCardSet (D - M) (kStar + (M : ℤ))) :
    stagePositiveInv D kStar M c' ∈ stageBlock D kStar M := by
  have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
  have h0' : 0 ≤ kStar + (M : ℤ) := by omega
  have hks' : kStar + (M : ℤ) ≤ (D - M : ℕ) := by rw [Int.ofNat_sub hMD]; omega
  have hc'S := PosCardSet_subset_cardSet _ _ hc'
  have hmin' := (mem_PosCardSet_iff_supportMin_eq_zero hc'S).mp hc'
  have hs' := support_nonempty_of_mem_cardSet hc'S
  have hkb' := kStar_le_supportMax hc'S
  have hbkp' := (mem_cardRange.mp (supportMax_mem_cardRange hs')).2
  rw [kPlus_shift hMD] at hbkp'
  have hadm' := (mem_cardSet_iff_supportAdmissible_and_support h0' hks'
    (hmin' ▸ (mem_cardRange.mp (supportMin_mem_cardRange hs')).1) le_rfl hkb'
    (by rw [kPlus_shift hMD]; exact hbkp') c').mp ⟨hc'S, hmin', rfl⟩
  let a : ℤ := -(M : ℤ); let b : ℤ := supportMax c' - (M : ℤ)
  have hka : kMinus D kStar ≤ a := by dsimp [a]; omega
  have hkb : kStar ≤ b := by dsimp [b]; omega
  have hbkp : b ≤ kPlus D kStar := by dsimp [b]; omega
  have hadm : SupportAdmissible D kStar a b (stagePositiveInv D kStar M c') := by
    refine ⟨fun k hkR hkI ↦ ?_, ?_, fun k hak hkb' ↦ ?_⟩
    · dsimp only [stagePositiveInv]; rw [VisitCounts.ofFn_apply_of_mem _ hkR]
      by_cases hwin : -(M : ℤ) ≤ k ∧ k ≤ kPlus D kStar - (M : ℤ)
      · rw [ite_eq_left hwin]
        have hc0 : c' (k + (M : ℤ)) = 0 :=
          if hjR : k + (M : ℤ) ∈ cardRange (D - M) (kStar + (M : ℤ)) then
            hadm'.1 (k + (M : ℤ)) hjR (by dsimp [a, b] at hkI; omega)
          else c'.apply_eq_zero_of_not_mem hjR
        rw [hc0, ite_eq_right (by dsimp [a, b] at hkI; omega)]
      · rw [ite_eq_right hwin]
    · have hIcc_sub : Finset.Icc a (kPlus D kStar - (M : ℤ)) ⊆ cardRange D kStar :=
        fun k hkI ↦ mem_cardRange.mpr
          ⟨hka.trans (Finset.mem_Icc.mp hkI).1, (Finset.mem_Icc.mp hkI).2.trans (by omega)⟩
      rw [← Finset.sum_subset hIcc_sub (fun k hkR hkI ↦ by
        dsimp only [stagePositiveInv]
        rw [VisitCounts.ofFn_apply_of_mem _ hkR, ite_eq_right (by simpa [a] using hkI)])]
      have hcon : ∑ k ∈ Finset.Icc a (kPlus D kStar - (M : ℤ)), stagePositiveInv D kStar M c' k =
          ∑ k ∈ Finset.Icc a (kPlus D kStar - (M : ℤ)),
            (c' (k + (M : ℤ)) + (if a < k ∧ k ≤ 0 then 1 else 0)) :=
        Finset.sum_congr rfl fun k hkI ↦ by
          dsimp only [stagePositiveInv]
          rw [VisitCounts.ofFn_apply_of_mem _ (hIcc_sub hkI), ite_eq_left (Finset.mem_Icc.mp hkI)]
      rw [hcon, Finset.sum_add_distrib, sum_Icc_ite_lt_le le_rfl (by omega) (by dsimp [a]; omega)]
      have hshift : ∑ k ∈ Finset.Icc a (kPlus D kStar - (M : ℤ)), c' (k + (M : ℤ)) = D - M + 1 := by
        have hIcc' : Finset.Icc 0 (kPlus D kStar) ⊆ cardRange (D - M) (kStar + (M : ℤ)) :=
          fun j hj ↦ mem_cardRange.mpr
            ⟨(by rw [kMinus_shift hMD]; omega : kMinus (D - M) (kStar + M) ≤ 0).trans
              (Finset.mem_Icc.mp hj).1, by rw [kPlus_shift hMD]; exact (Finset.mem_Icc.mp hj).2⟩
        rw [← hadm'.2.1, ← Finset.sum_subset hIcc' (fun j hjR hjI ↦
          hadm'.1 j hjR (by rw [Finset.mem_Icc] at hjI; omega)), sum_Icc_shift]
        simp [a]
      rw [hshift]; dsimp [a]; omega
    · have hkR : k ∈ cardRange D kStar := mem_cardRange.mpr ⟨hka.trans hak, hkb'.trans hbkp⟩
      dsimp only [stagePositiveInv, a, b] at hak hkb' ⊢
      rw [VisitCounts.ofFn_apply_of_mem _ hkR,
        ite_eq_left (show -(M : ℤ) ≤ k ∧ k ≤ kPlus D kStar - (M : ℤ) from ⟨hak, by omega⟩)]
      have hlb := hadm'.2.2 (k + (M : ℤ)) (by omega) (by omega)
      split_ifs at hlb ⊢ <;> omega
  have hres := (mem_cardSet_iff_supportAdmissible_and_support h0 hk hka (by dsimp [a]; omega)
    hkb hbkp (stagePositiveInv D kStar M c')).mpr hadm
  exact mem_stageBlock_iff_supportMin.mpr ⟨hres.1, hres.2.1⟩

/-- Bijection `stageBlock D kStar M ≃ PosCardSet (D - M) (kStar + M)`. -/
noncomputable def stageBlockEquivPosCardSet {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    (hk : kStar ≤ D) {M : ℕ} (hM : M ≤ maxStage D kStar) :
    { c : VisitCounts D kStar // c ∈ stageBlock D kStar M } ≃
      { c' : VisitCounts (D - M) (kStar + (M : ℤ)) //
        c' ∈ PosCardSet (D - M) (kStar + (M : ℤ)) } where
  toFun c := ⟨stagePositiveMap D kStar M c.1, stagePositiveMap_mem_posCardSet h0 hk hM c.2⟩
  invFun c' := ⟨stagePositiveInv D kStar M c'.1, stagePositiveInv_mem_stageBlock h0 hk hM c'.2⟩
  left_inv c := Subtype.ext (VisitCounts.ext_iff_mem_cardRange.mpr fun k hkR ↦ by
    have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
    obtain ⟨_, hmin, _, hb_le, hadm, hzero_hi⟩ := stageBlock_invariants h0 hk hM c.2
    dsimp only [stagePositiveInv, stagePositiveMap]
    rw [VisitCounts.ofFn_apply_of_mem _ hkR]
    split_ifs with hwin hneg
    · have hjR : k + (M : ℤ) ∈ cardRange (D - M) (kStar + (M : ℤ)) := by
        rw [mem_cardRange] at hkR ⊢; rw [kMinus_shift hMD, kPlus_shift hMD]; omega
      rw [VisitCounts.ofFn_apply_of_mem _ hjR, show k + (M : ℤ) - (M : ℤ) = k by ring,
        ite_eq_left (by omega : 1 ≤ k + (M : ℤ) ∧ k + (M : ℤ) ≤ (M : ℤ))]
      by_cases hk_le : k ≤ supportMax c.1
      · have := hadm.2.2 k hwin.1 hk_le; rw [ite_eq_left hneg] at this; omega
      · rw [apply_eq_zero_of_supportMax_lt (not_le.mp hk_le)]
        exfalso; have : 0 ≤ supportMax c.1 := zero_le_supportMax (mem_stageBlock.mp c.2).1; omega
    · have hjR : k + (M : ℤ) ∈ cardRange (D - M) (kStar + (M : ℤ)) := by
        rw [mem_cardRange] at hkR ⊢; rw [kMinus_shift hMD, kPlus_shift hMD]; omega
      rw [VisitCounts.ofFn_apply_of_mem _ hjR, show k + (M : ℤ) - (M : ℤ) = k by ring,
        ite_eq_right (by omega : ¬(1 ≤ k + (M : ℤ) ∧ k + (M : ℤ) ≤ (M : ℤ))),
        Nat.sub_zero, add_zero]
    · rcases lt_or_ge k (-(M : ℤ)) with hlt | hge
      · exact (apply_eq_zero_of_lt_supportMin (hmin.symm ▸ hlt)).symm
      · have hgt : kPlus D kStar - (M : ℤ) < k := by omega
        exact (hzero_hi k hgt).symm)
  right_inv c' := Subtype.ext (VisitCounts.ext_iff_mem_cardRange.mpr fun j hjR ↦ by
    have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
    have hneg' := (mem_PosCardSet_iff_neg_eq_zero.mp c'.2).2
    dsimp only [stagePositiveMap, stagePositiveInv]
    rw [VisitCounts.ofFn_apply_of_mem _ hjR]
    have hkR : j - (M : ℤ) ∈ cardRange D kStar := by
      rw [mem_cardRange] at hjR ⊢; rw [kMinus_shift hMD, kPlus_shift hMD] at hjR; omega
    rw [VisitCounts.ofFn_apply_of_mem _ hkR]
    have hk_le : j - (M : ℤ) ≤ kPlus D kStar - (M : ℤ) := by
      rw [mem_cardRange, kPlus_shift hMD] at hjR; omega
    rcases lt_or_ge (j - (M : ℤ)) (-(M : ℤ)) with hlt | hge
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.sub_zero]
      exact (hneg' j (by omega)).symm
    · rw [ite_eq_left ⟨hge, hk_le⟩, show j - (M : ℤ) + (M : ℤ) = j by ring]
      split_ifs <;> omega)

/-- Definitional expansion of `stagePositiveMap`. -/
theorem stagePositiveMap_def (D : ℕ) (kStar : ℤ) (M : ℕ) (c : VisitCounts D kStar) :
    stagePositiveMap D kStar M c = VisitCounts.ofFn
      (fun j ↦ c (j - (M : ℤ)) - (if 1 ≤ j ∧ j ≤ (M : ℤ) then 1 else 0)) := rfl

/-- Projection lemma for `stageBlockEquivPosCardSet`. -/
@[simp] theorem stageBlockEquivPosCardSet_apply {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    (hk : kStar ≤ D) {M : ℕ} (hM : M ≤ maxStage D kStar)
    (c : { c : VisitCounts D kStar // c ∈ stageBlock D kStar M }) :
    (stageBlockEquivPosCardSet h0 hk hM c).1 = stagePositiveMap D kStar M c.1 := rfl

/-- `stagePositiveMap` sends `stageSeed D kStar M` to `maxPosSeed (D - M) (kStar + M)`. -/
theorem stagePositiveMap_stageSeed {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M : ℕ} (hM : M ≤ maxStage D kStar) :
    stagePositiveMap D kStar M (stageSeed D kStar M) = maxPosSeed (D - M) (kStar + (M : ℤ)) := by
  have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
  have h0' : 0 ≤ kStar + (M : ℤ) := by omega
  have hks' : kStar + (M : ℤ) ≤ (D - M : ℕ) := by rw [Int.ofNat_sub hMD]; omega
  apply VisitCounts.ext; ext j
  rw [VisitCounts.count_eq_apply, VisitCounts.count_eq_apply]
  by_cases hjR : j ∈ cardRange (D - M) (kStar + (M : ℤ))
  · dsimp only [stagePositiveMap]
    rw [VisitCounts.ofFn_apply_of_mem _ hjR, stageSeed_apply h0 hk hM, maxPosSeed_apply h0' hks',
      maxPosSeedCount_def, kPlus_shift hMD, Int.ofNat_sub hMD, stageSeedCount_def]
    have hbt := (betaTerm_spec D kStar).1
    have hk_kp := kStar_le_kPlus (abs_le.mpr ⟨by omega, hk⟩)
    split_ifs <;> omega
  · rw [VisitCounts.apply_eq_zero_of_not_mem _ hjR, VisitCounts.apply_eq_zero_of_not_mem _ hjR]

/-- `stagePositiveMap` preserves and reflects `cardPrec` within `stageBlock D kStar M`. -/
theorem cardPrec_stagePositiveMap_iff {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M : ℕ} (hM : M ≤ maxStage D kStar) {c₁ c₂ : VisitCounts D kStar}
    (hc₁ : c₁ ∈ stageBlock D kStar M) (hc₂ : c₂ ∈ stageBlock D kStar M) :
    cardPrec c₁ c₂ ↔
      cardPrec (stagePositiveMap D kStar M c₁) (stagePositiveMap D kStar M c₂) := by
  have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
  obtain ⟨_, hm₁, _, _, hadm₁, hzero₁⟩ := stageBlock_invariants h0 hk hM hc₁
  obtain ⟨_, hm₂, _, _, hadm₂, hzero₂⟩ := stageBlock_invariants h0 hk hM hc₂
  rw [cardPrec_posCardSet_iff (stagePositiveMap_mem_posCardSet h0 hk hM hc₁)
    (stagePositiveMap_mem_posCardSet h0 hk hM hc₂), kPlus_shift hMD]
  change (supportMin c₁ < supportMin c₂ ∨
    (supportMin c₁ = supportMin c₂ ∧ ∃ k ∈ cardRange D kStar,
      (∀ j ∈ cardRange D kStar, k < j → c₁ j = c₂ j) ∧ c₁ k < c₂ k)) ↔ _
  rw [hm₁, hm₂]; simp only [lt_self_iff_false, false_or, true_and]
  have heval : ∀ (c : VisitCounts D kStar) (j : ℤ), j ∈ Finset.Icc 0 (kPlus D kStar) →
      stagePositiveMap D kStar M c j =
        c (j - (M : ℤ)) - (if 1 ≤ j ∧ j ≤ (M : ℤ) then 1 else 0) := fun c j hj ↦ by
    have hjR : j ∈ cardRange (D - M) (kStar + (M : ℤ)) := by
      rw [mem_cardRange, kMinus_shift hMD, kPlus_shift hMD]; rw [Finset.mem_Icc] at hj; omega
    dsimp only [stagePositiveMap]; rw [VisitCounts.ofFn_apply_of_mem _ hjR]
  have hge_lb : ∀ (c : VisitCounts D kStar), SupportAdmissible D kStar (-(M : ℤ)) (supportMax c) c →
      kStar ≤ supportMax c → ∀ j : ℤ, 1 ≤ j → j ≤ (M : ℤ) → 1 ≤ c (j - (M : ℤ)) :=
    fun c hadm hkb j hj1 hjM ↦ by have := hadm.2.2 (j - (M : ℤ)) (by omega) (by omega); omega
  constructor
  · rintro ⟨k, hkR, hall, hlt⟩
    have hk_lo : -(M : ℤ) ≤ k := by
      by_contra hlt'; push Not at hlt'
      rw [(mem_stageBlock.mp hc₁).2.2 k hlt', (mem_stageBlock.mp hc₂).2.2 k hlt'] at hlt; omega
    have hk_hi : k ≤ kPlus D kStar - (M : ℤ) := by
      by_contra hgt'; push Not at hgt'; rw [hzero₁ k hgt', hzero₂ k hgt'] at hlt; omega
    have hkM : k + (M : ℤ) ∈ Finset.Icc 0 (kPlus D kStar) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    refine ⟨k + (M : ℤ), hkM, fun j hjI hkj ↦ ?_, ?_⟩
    · rw [heval c₁ j hjI, heval c₂ j hjI]
      by_cases hjm : j - (M : ℤ) ∈ cardRange D kStar
      · rw [hall (j - (M : ℤ)) hjm (by omega)]
      · rw [c₁.apply_eq_zero_of_not_mem hjm, c₂.apply_eq_zero_of_not_mem hjm]
    · rw [heval c₁ _ hkM, heval c₂ _ hkM, show k + (M : ℤ) - (M : ℤ) = k by ring]
      split_ifs with hk1
      · have h1 := hge_lb c₁ hadm₁ (kStar_le_supportMax (mem_stageBlock.mp hc₁).1)
          (k + (M : ℤ)) hk1.1 hk1.2
        rw [show k + (M : ℤ) - (M : ℤ) = k by ring] at h1
        omega
      · exact hlt
  · rintro ⟨j, hjI, hall, hlt⟩; have hjI' := Finset.mem_Icc.mp hjI
    have hk_hi : j - (M : ℤ) ≤ kPlus D kStar - (M : ℤ) := by
      by_contra hgt'; push Not at hgt'
      rw [heval c₁ j hjI, heval c₂ j hjI, hzero₁ _ hgt', hzero₂ _ hgt'] at hlt; omega
    refine ⟨j - (M : ℤ), mem_cardRange.mpr (by omega), fun k _ hjk ↦ ?_, ?_⟩
    · rcases le_or_gt k (kPlus D kStar - (M : ℤ)) with hkle | hkgt
      · have hkM : k + (M : ℤ) ∈ Finset.Icc 0 (kPlus D kStar) :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hEq := hall (k + (M : ℤ)) hkM (by omega)
        rw [heval c₁ _ hkM, heval c₂ _ hkM, show k + (M : ℤ) - (M : ℤ) = k by ring] at hEq
        split_ifs at hEq with hk1
        · have h1 := hge_lb c₁ hadm₁ (kStar_le_supportMax (mem_stageBlock.mp hc₁).1)
            (k + (M : ℤ)) hk1.1 hk1.2
          have h2 := hge_lb c₂ hadm₂ (kStar_le_supportMax (mem_stageBlock.mp hc₂).1)
            (k + (M : ℤ)) hk1.1 hk1.2
          rw [show k + (M : ℤ) - (M : ℤ) = k by ring] at h1 h2
          omega
        · exact hEq
      · exact (hzero₁ k hkgt).trans (hzero₂ k hkgt).symm
    · rw [heval c₁ j hjI, heval c₂ j hjI] at hlt; split_ifs at hlt <;> omega

/-- `stageSeed D kStar M` is the unique `cardPrec`-maximum element of `stageBlock D kStar M`. -/
theorem cardPrec_stageSeed_of_ne {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M : ℕ} (hM : M ≤ maxStage D kStar) {c : VisitCounts D kStar}
    (hc : c ∈ stageBlock D kStar M) (hne : c ≠ stageSeed D kStar M) :
    cardPrec c (stageSeed D kStar M) := by
  have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
  have h0' : 0 ≤ kStar + (M : ℤ) := by omega
  have hks' : kStar + (M : ℤ) ≤ (D - M : ℕ) := by rw [Int.ofNat_sub hMD]; omega
  rw [cardPrec_stagePositiveMap_iff h0 hk hM hc (stageSeed_mem_stageBlock h0 hk hM),
    stagePositiveMap_stageSeed h0 hk hM]
  refine cardPrec_maxPosSeed_of_ne h0' hks'
    (stageBlockEquivPosCardSet h0 hk hM ⟨c, hc⟩).2 fun heq ↦ hne ?_
  have hinj : stageBlockEquivPosCardSet h0 hk hM ⟨c, hc⟩ =
      stageBlockEquivPosCardSet h0 hk hM ⟨stageSeed D kStar M, stageSeed_mem_stageBlock h0 hk hM⟩ :=
    Subtype.ext (by simpa [stagePositiveMap_stageSeed h0 hk hM] using heq)
  exact congrArg Subtype.val ((stageBlockEquivPosCardSet h0 hk hM).injective hinj)

/-- Available receiving slots `availSlots` are invariant under stage reduction
`(D - M, kStar + M)`. -/
theorem availSlots_shift {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M : ℕ} (hM : M ≤ maxStage D kStar) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ D - kStar.toNat - 2 * M) :
    availSlots (D - M) (kStar + (M : ℤ)) i = availSlots D kStar i := by
  have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
  have h1 := availSlots_eq_uniform_delta (D := D - M) (kStar := kStar + (M : ℤ)) (by omega)
    hi1 (by omega)
  have h2 := availSlots_eq_uniform_delta h0 hi1 (by omega : i ≤ D - kStar.toNat)
  have hkp : kPlus (D - M) (kStar + (M : ℤ)) = kPlus D kStar := kPlus_shift hMD kStar
  have hbt : betaTerm (D - M) (kStar + (M : ℤ)) = betaTerm D kStar := by
    have b1 := (betaTerm_spec (D - M) (kStar + (M : ℤ))).1
    have b2 := (betaTerm_spec D kStar).1
    rw [hkp, Int.ofNat_sub hMD] at b1; omega
  rw [hkp, hbt] at h1; omega

/-- Exact count of tuples in stage block `stageBlock D kStar M`. -/
theorem card_stageBlock_eq {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {M : ℕ} (hM : M ≤ maxStage D kStar) :
    (stageBlock D kStar M).card =
      1 + ∑ i ∈ Finset.Icc 1 (D - kStar.toNat - 2 * M),
        binomZ ((i : ℤ) + availSlots D kStar i - 1) ((availSlots D kStar i : ℤ) - 1) := by
  have hspec := maxStage_spec h0 hk; have hMD : M ≤ D := by omega
  have hks' : kStar + (M : ℤ) ≤ (D - M : ℕ) := by rw [Int.ofNat_sub hMD]; omega
  rw [← Fintype.card_coe (stageBlock D kStar M),
    Fintype.card_congr (stageBlockEquivPosCardSet h0 hk hM),
    Fintype.card_coe, card_PosCardSet_eq_layers (by omega) hks',
    show (D - M) - (kStar + (M : ℤ)).toNat = D - kStar.toNat - 2 * M by omega]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [availSlots_shift h0 hk hM (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2]

/-- Dynamic total cardinality-tuple count summed over all stages and layers. -/
theorem card_cardSet_eq_dynamic {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (cardSet D kStar).card =
      (maxStage D kStar + 1) +
        ∑ M ∈ Finset.Icc 0 (maxStage D kStar), ∑ i ∈ Finset.Icc 1 (D - kStar.toNat - 2 * M),
          binomZ ((i : ℤ) + availSlots D kStar i - 1) ((availSlots D kStar i : ℤ) - 1) := by
  rw [cardSet_eq_biUnion_stageBlock D kStar,
    Finset.card_biUnion (fun _ _ _ _ hne ↦ stageBlock_disjoint D kStar hne)]
  have hcon : ∑ M ∈ Finset.Icc 0 (maxStage D kStar), (stageBlock D kStar M).card =
      ∑ M ∈ Finset.Icc 0 (maxStage D kStar),
        (1 + ∑ i ∈ Finset.Icc 1 (D - kStar.toNat - 2 * M),
          binomZ ((i : ℤ) + availSlots D kStar i - 1) ((availSlots D kStar i : ℤ) - 1)) :=
    Finset.sum_congr rfl fun M hM ↦ card_stageBlock_eq h0 hk (Finset.mem_Icc.mp hM).2
  rw [hcon, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc]; simp

/-- Running example witness for `D = 7`, `kStar = 2`: `|\mathcal{C}_{7, 2}| = 76`. -/
theorem card_cardSet_seven_two : (cardSet 7 2).card = 76 := by
  rw [card_cardSet_eq_dynamic (by decide : (0 : ℤ) ≤ 2) (by decide : (2 : ℤ) ≤ 7)]
  have hT : maxStage 7 2 = 2 := by
    have h1 := two_mul_kMinus_ge 7 2; have h2 := two_mul_kMinus_le_succ 7 2
    dsimp only [maxStage]; omega
  rw [hT]; decide

end Papers.arxiv_2510_02727

end
