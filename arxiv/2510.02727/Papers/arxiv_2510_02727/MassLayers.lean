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
public import PaperLib.Combinatorics.Enumerative.WeakComposition

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Positive Mass Layers and Parity Closed Form

Formalizes positive mass-layer decomposition and closed-form parity counting from
`arXiv:2510.02727v2`:

- Positive mass-layer decomposition and order compatibility (`posLayerIndex`, `availSlots`,
  `posLayer`, `posLayerEquivWeakComp`, `card_posLayer`, `cardPrec_of_posLayerIndex_lt`,
  `cardPrec_posLayer_iff_lex`; `prop:positive-mass-layers`).
- Boundary cases and parity closed form (`betaTerm`, `deltaEven`, `binomZ`,
  `availSlots_eq_uniform_delta`, `card_posLayer_eq_binomZ`, `binomZ_availSlots_eq_single_summand`,
  `card_PosCardSet_eq_layers`, `card_PosCardSet_eq_closed_form`, `case_1`, `case_2`,
  `switching_term`, `delta`, `eq:uniform-delta`, `eq:single-summand`, `eq:final-closed-form`).
-/

@[expose] public section

namespace Papers.arxiv_2510_02727

open Finset

/-! ### Positive Mass-Layer Decomposition -/

/-- Mass-layer index `i(\hat{c})` for a positive cardinality vector. -/
def posLayerIndex {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) : ℕ :=
  let b := (supportMax c).toNat
  if c (supportMax c) = 1 then D + kStar.toNat - 2 * b else D + kStar.toNat - 2 * b - 1

/-- Definitional expansion of `posLayerIndex`. -/
theorem posLayerIndex_def {D : ℕ} {kStar : ℤ} (c : VisitCounts D kStar) :
    posLayerIndex c =
      let b := (supportMax c).toNat
      if c (supportMax c) = 1 then D + kStar.toNat - 2 * b
      else D + kStar.toNat - 2 * b - 1 := rfl

/-- Number of available mass-receiving slots `\ell(i)` at positive layer `i`. -/
def availSlots (D : ℕ) (kStar : ℤ) (i : ℕ) : ℕ :=
  ((D : ℤ) + kStar - (i : ℤ) + 1).toNat / 2

/-- Definitional expansion of `availSlots`. -/
theorem availSlots_def (D : ℕ) (kStar : ℤ) (i : ℕ) :
    availSlots D kStar i = ((D : ℤ) + kStar - (i : ℤ) + 1).toNat / 2 := rfl

/-- Positive mass layer `\mathcal{L}^+_{D, k^*, i}` of tuples with mass-layer index `i`. -/
noncomputable def posLayer (D : ℕ) (kStar : ℤ) (i : ℕ) : Finset (VisitCounts D kStar) :=
  (PosCardSet D kStar).filter fun c ↦ posLayerIndex c = i

/-- Membership characterization for `posLayer D kStar i`. -/
theorem mem_posLayer_iff {D : ℕ} {kStar : ℤ} {i : ℕ} {c : VisitCounts D kStar} :
    c ∈ posLayer D kStar i ↔ c ∈ PosCardSet D kStar ∧ posLayerIndex c = i :=
  Finset.mem_filter

private lemma posLayer_invariants {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ PosCardSet D kStar) :
    let b := (supportMax c).toNat
    let ksN := kStar.toNat
    let ℓc := if c (supportMax c) = 1 then b else b + 1
    (0 ≤ kStar ∧ kStar ≤ D) ∧
      (ksN ≤ b ∧ (b : ℤ) = supportMax c ∧ (b : ℤ) ≤ kPlus D kStar) ∧
      ((∀ j < ksN, 1 ≤ c (j : ℤ)) ∧ (∀ j, ksN ≤ j → j < b → 2 ≤ c (j : ℤ)) ∧
        1 ≤ c (b : ℤ)) ∧
      (posLayerIndex c = ∑ j ∈ Finset.range ℓc, (c (j : ℤ) - if j < ksN then 1 else 2)) ∧
      ((D : ℤ) + kStar - (posLayerIndex c : ℤ) =
        if c (supportMax c) = 1 then 2 * (b : ℤ) else 2 * (b : ℤ) + 1) ∧
      posLayerIndex c ≤ D - ksN ∧
      availSlots D kStar (posLayerIndex c) = ℓc := by
  have h0ks := zero_le_kStar_le_of_mem_PosCardSet hc
  have hadm := posAdmissible_of_mem_PosCardSet hc
  obtain ⟨hlow, hmid, htop⟩ := posAdmissible_bounds hadm h0ks.1
  have hs : (supportSet c).Nonempty := ⟨kStar, mem_supportSet.mpr (hadm.2.2.1 kStar h0ks.1 le_rfl)⟩
  have hks_le_b : kStar ≤ supportMax c := le_supportMax_of_pos (hadm.2.2.1 kStar h0ks.1 le_rfl)
  have hb_le_kp : supportMax c ≤ kPlus D kStar := (mem_cardRange.mp (supportMax_mem_cardRange hs)).2
  let b := (supportMax c).toNat; let ksN := kStar.toNat
  have hb_eq : (b : ℤ) = supportMax c := by dsimp [b]; omega
  have hks_eq : (ksN : ℤ) = kStar := by dsimp [ksN]; omega
  have hks_le_bN : ksN ≤ b := by omega
  have hlowN : ∀ j < ksN, 1 ≤ c (j : ℤ) := fun j hj ↦ hlow (j : ℤ) (by omega) (by omega)
  have hmidN : ∀ j, ksN ≤ j → j < b → 2 ≤ c (j : ℤ) := fun j h1 h2 ↦
    hmid (j : ℤ) (by omega) (hb_eq ▸ Nat.cast_lt.mpr h2)
  have htopN : 1 ≤ c (b : ℤ) := hb_eq ▸ htop
  have hsum_c : ∑ j ∈ Finset.range (b + 1), c (j : ℤ) = D + 1 :=
    sum_Icc_zero_eq_sum_range h0ks.1 h0ks.2 hadm.1 hadm.2.1 (hb_eq.symm ▸ hb_le_kp)
      (fun k hk_gt ↦ apply_eq_zero_of_supportMax_lt (hb_eq ▸ hk_gt))
  have hb_le_kp2 := two_mul_kPlus_le D kStar
  have h_le_c : ∀ j ∈ Finset.range (if c (supportMax c) = 1 then b else b + 1),
      (if j < ksN then 1 else 2) ≤ c (j : ℤ) := fun j hj ↦ by
    rw [Finset.mem_range] at hj; by_cases hc1 : c (supportMax c) = 1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc1 h)] at hj
      split_ifs with hjk
      · exact hlowN j hjk
      · exact hmidN j (not_lt.mp hjk) hj
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc1)] at hj
      split_ifs with hjk
      · exact hlowN j hjk
      · rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hjb
        · have hne : c (b : ℤ) ≠ 1 := hb_eq.symm ▸ hc1; omega
        · exact hmidN j (not_lt.mp hjk) hjb
  have hmin_ge2 : ¬c (supportMax c) = 1 → 2 * b - ksN + 2 ≤ D + 1 := fun hc1 ↦ by
    calc 2 * b - ksN + 2
        = ∑ j ∈ Finset.range (b + 1), (if j < ksN then 1 else 2) := by
            rw [sum_base_range (Nat.le_succ_of_le hks_le_bN)]; omega
      _ ≤ ∑ j ∈ Finset.range (b + 1), c (j : ℤ) := Finset.sum_le_sum fun j hj ↦
            h_le_c j (by rwa [ite_eq_right_iff.mpr (fun h ↦ absurd h hc1)])
      _ = D + 1 := hsum_c
  have hres : (∑ j ∈ Finset.range (if c (supportMax c) = 1 then b else b + 1),
      (c (j : ℤ) - if j < ksN then 1 else 2)) = posLayerIndex c := by
    rw [Finset.sum_tsub_distrib _ h_le_c]; unfold posLayerIndex; dsimp only [b, ksN]
    split_ifs with hc1
    · have hsum_b : ∑ j ∈ Finset.range b, c (j : ℤ) = D := by
        rw [Finset.sum_range_succ, hb_eq, hc1] at hsum_c; omega
      rw [hsum_b, sum_base_range hks_le_bN]; omega
    · rw [hsum_c, sum_base_range (Nat.le_succ_of_le hks_le_bN)]
      have hge2 := hmin_ge2 hc1; omega
  have hdiff : (D : ℤ) + kStar - (posLayerIndex c : ℤ) =
      if c (supportMax c) = 1 then 2 * (b : ℤ) else 2 * (b : ℤ) + 1 := by
    unfold posLayerIndex; dsimp only [b, ksN]; split_ifs with hc1
    · omega
    · have hge2 := hmin_ge2 hc1; omega
  refine ⟨h0ks, ⟨hks_le_bN, hb_eq, hb_eq.symm ▸ hb_le_kp⟩, ⟨hlowN, hmidN, htopN⟩, hres.symm,
    hdiff, ?_, ?_⟩
  · unfold posLayerIndex; dsimp only [b, ksN]; split_ifs with hc1
    · omega
    · have hge2 := hmin_ge2 hc1; omega
  · unfold availSlots; rw [hdiff]; split_ifs <;> omega

/-- Every positive cardinality vector has `posLayerIndex c ≤ D - kStar.toNat`. -/
theorem posLayerIndex_le {D : ℕ} {kStar : ℤ} {c : VisitCounts D kStar}
    (hc : c ∈ PosCardSet D kStar) : posLayerIndex c ≤ D - kStar.toNat :=
  (posLayer_invariants hc).2.2.2.2.2.1

/-- Layer `0` consists solely of the maximal positive seed `maxPosSeed D kStar`. -/
theorem posLayer_zero {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    posLayer D kStar 0 = {maxPosSeed D kStar} := by
  have hs := maxPosSeed_mem_PosCardSet h0 hk
  have habs : |kStar| ≤ (D : ℤ) := abs_le.mpr ⟨by omega, hk⟩
  have hkp := zero_le_kPlus habs; obtain ⟨hkp2_le, hkp2_ge⟩ := kPlus_bounds D kStar
  have hks_le := kStar_le_kPlus habs
  have hkp_nat : ((kPlus D kStar).toNat : ℤ) = kPlus D kStar := by omega
  have hks_nat : (kStar.toNat : ℤ) = kStar := by omega
  have hseed_max : supportMax (maxPosSeed D kStar) = kPlus D kStar := by
    refine supportMax_eq_of_pos_of_gt_zero ?_ ?_
    · rw [maxPosSeed_apply h0 hk, maxPosSeedCount_def]; split_ifs <;> omega
    · intro k hk_gt; rw [maxPosSeed_apply h0 hk, maxPosSeedCount_def]; split_ifs <;> omega
  have hseed_idx : posLayerIndex (maxPosSeed D kStar) = 0 := by
    unfold posLayerIndex; dsimp only; rw [hseed_max, maxPosSeed_apply h0 hk, maxPosSeedCount_def]
    split_ifs <;> omega
  ext c; simp only [posLayer, Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hc, hi⟩ ↦ ?_, fun heq ↦ heq ▸ ⟨hs, hseed_idx⟩⟩
  obtain ⟨_, ⟨hks_le_b, hb_eq, _⟩, ⟨hlowN, hmidN, htopN⟩, hres, hdiff, _, _⟩ :=
    posLayer_invariants hc
  rw [hi] at hres hdiff
  have hb_eq_kp : (supportMax c).toNat = (kPlus D kStar).toNat := by split_ifs at hdiff <;> omega
  have hres0 := Finset.sum_eq_zero_iff.mp hres.symm
  rw [VisitCounts.ext_iff_mem_cardRange]; intro k hkR; rw [mem_cardRange] at hkR
  rcases lt_or_ge k 0 with hk0 | hk0
  · rw [(mem_PosCardSet_iff_neg_eq_zero.mp hc).2 k hk0,
      (mem_PosCardSet_iff_neg_eq_zero.mp hs).2 k hk0]
  · rw [maxPosSeed_apply h0 hk, maxPosSeedCount_def]
    rcases lt_or_ge k (kPlus D kStar) with hlt | hge
    · have h0j := hres0 k.toNat (Finset.mem_range.mpr (by split_ifs <;> omega))
      rw [show (k.toNat : ℤ) = k by omega] at h0j
      rcases lt_or_ge k kStar with hks | hks
      · have := hlowN k.toNat (by omega); rw [show (k.toNat : ℤ) = k by omega] at this
        simp only [show ¬k < 0 by omega, ↓reduceIte, hks]
        simp only [show k.toNat < kStar.toNat by omega, ↓reduceIte] at h0j; omega
      · have := hmidN k.toNat (by omega) (by omega); rw [show (k.toNat : ℤ) = k by omega] at this
        simp only [show ¬k < 0 by omega, ↓reduceIte, not_lt.mpr hks, hlt]
        simp only [show ¬k.toNat < kStar.toNat by omega, ↓reduceIte] at h0j; omega
    · obtain rfl : k = kPlus D kStar := le_antisymm hkR.2 hge
      simp only [show ¬kPlus D kStar < 0 by omega, ↓reduceIte, not_lt.mpr hks_le, lt_irrefl]
      split_ifs at hdiff with hc1
      · rw [← hb_eq, hb_eq_kp, hkp_nat] at hc1; rw [hc1]; omega
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc1)] at hres0
        have h0top := hres0 (supportMax c).toNat (Finset.mem_range.mpr (Nat.lt_succ_self _))
        simp only [show ¬(supportMax c).toNat < kStar.toNat by omega, ↓reduceIte] at h0top
        have heq_kp : supportMax c = kPlus D kStar := by omega
        rw [hb_eq, heq_kp] at h0top htopN; rw [heq_kp] at hc1
        rw [hb_eq, heq_kp] at hdiff; omega

/-- Any layer `i > 0` with `availSlots D kStar i = 0` is empty. -/
theorem posLayer_eq_empty_of_availSlots_zero {D : ℕ} {kStar : ℤ} {i : ℕ}
    (hi : 0 < i) (hℓ : availSlots D kStar i = 0) : posLayer D kStar i = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro c hc
  rw [posLayer, Finset.mem_filter] at hc
  obtain ⟨h0ks, ⟨hks_b, hb_eq, _⟩, _, _, hdiff, _, hav⟩ := posLayer_invariants hc.1
  rw [hc.2, hℓ] at hav
  split_ifs at hav with hc1
  · have hb0 : (supportMax c).toNat = 0 := hav.symm
    have hks0 : kStar = 0 := by omega
    have h0_kp : (0 : ℤ) ≤ kPlus D kStar := zero_le_kPlus (abs_le.mpr ⟨by omega, h0ks.2⟩)
    have hsum1 := sum_Icc_zero_eq_sum_range h0ks.1 h0ks.2
      (posAdmissible_of_mem_PosCardSet hc.1).1 (posAdmissible_of_mem_PosCardSet hc.1).2.1
      h0_kp (fun k hk ↦ apply_eq_zero_of_supportMax_lt (by omega))
    rw [Finset.sum_range_one, Nat.cast_zero] at hsum1
    have hc0 : c 0 = 1 := by rw [← hb_eq, hb0] at hc1; exact hc1
    have hD0 : D = 0 := by omega
    rw [hc.2] at hdiff; omega

/-- Positive mass layers partition `PosCardSet D kStar` across `i ∈ [0, D - kStar.toNat]`. -/
theorem PosCardSet_eq_biUnion_posLayer (D : ℕ) (kStar : ℤ) :
    PosCardSet D kStar = (Finset.Icc 0 (D - kStar.toNat)).biUnion (posLayer D kStar) := by
  ext c; simp only [Finset.mem_biUnion, Finset.mem_Icc, posLayer, Finset.mem_filter]
  exact ⟨fun hc ↦ ⟨posLayerIndex c, ⟨Nat.zero_le _, posLayerIndex_le hc⟩, hc, rfl⟩,
    fun ⟨_, _, hc, _⟩ ↦ hc⟩

/-- Distinct positive mass layers are pairwise disjoint. -/
theorem posLayer_disjoint (D : ℕ) (kStar : ℤ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (posLayer D kStar i) (posLayer D kStar j) := by
  rw [Finset.disjoint_left]; intro c hci hcj
  rw [posLayer, Finset.mem_filter] at hci hcj; exact hij (hci.2.symm.trans hcj.2)

private lemma sum_range_getD (K : List ℕ) :
    ∑ j ∈ Finset.range K.length, K.getD j 0 = K.sum := by
  induction K with
  | nil => simp
  | cons a t ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, add_comm a t.sum, ← ih]
    simp

private lemma sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma posLayer_params {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ D - kStar.toNat) :
    let m := D + kStar.toNat - i
    let b := m / 2
    let ℓ := availSlots D kStar i
    ℓ = (m + 1) / 2 ∧ kStar.toNat ≤ b ∧ b ≤ ℓ ∧ ℓ ≤ b + 1 ∧ (b : ℤ) ≤ kPlus D kStar ∧
      2 * ℓ + (if m % 2 = 0 then 1 else 0) = m + 1 := by
  have hm_eq : (D : ℤ) + kStar - (i : ℤ) + 1 = ((D + kStar.toNat - i + 1 : ℕ) : ℤ) := by omega
  have hℓ_eq : availSlots D kStar i = (D + kStar.toNat - i + 1) / 2 := by
    unfold availSlots; rw [hm_eq]; rfl
  refine ⟨hℓ_eq, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · rw [hℓ_eq]; omega
  · rw [hℓ_eq]; omega
  · rw [le_kPlus_iff]; omega
  · rw [hℓ_eq]; split_ifs <;> omega

private lemma sum_layer_baseline_add (D : ℕ) (kStar : ℤ) {i : ℕ} (K : List ℕ)
    (hKlen : K.length = availSlots D kStar i) (hKsum : K.sum = i)
    (hks_ℓ : kStar.toNat ≤ availSlots D kStar i) :
    (∑ j ∈ Finset.range (availSlots D kStar i),
      ((if j < kStar.toNat then 1 else 2) + K.getD (availSlots D kStar i - 1 - j) 0)) =
      2 * availSlots D kStar i - kStar.toNat + i := by
  have href : ∑ j ∈ Finset.range (availSlots D kStar i), K.getD (availSlots D kStar i - 1 - j) 0 =
      i := by
    rw [Finset.sum_range_reflect (fun j ↦ K.getD j 0) (availSlots D kStar i), ← hKlen,
      sum_range_getD, hKsum]
  rw [Finset.sum_add_distrib, sum_base_range hks_ℓ, href]

/-- Explicit bijection between `posLayer D kStar i` and weak compositions of `i` into
`availSlots D kStar i` parts ordered from highest slot downward. -/
noncomputable def posLayerEquivWeakComp {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ D - kStar.toNat) (hℓ : 1 ≤ availSlots D kStar i) :
    { c : VisitCounts D kStar // c ∈ posLayer D kStar i } ≃
      { K : List ℕ // K ∈ Combinatorics.weakCompositions (availSlots D kStar i) i } :=
  let ℓ := availSlots D kStar i
  let ksN := kStar.toNat
  let m := D + ksN - i
  let b := m / 2
  { toFun := fun ⟨c, hc⟩ ↦
      ⟨(List.range ℓ).map fun j ↦
          c ((ℓ - 1 - j : ℕ) : ℤ) - (if ℓ - 1 - j < ksN then 1 else 2), by
        rw [posLayer, Finset.mem_filter] at hc
        obtain ⟨_, _, _, hres, _, _, hav⟩ := posLayer_invariants hc.1
        rw [hc.2] at hav hres; rw [Combinatorics.mem_weakCompositions_iff]
        refine ⟨by simp [ℓ], ?_⟩
        rw [sum_map_range, Finset.sum_range_reflect
          (fun j ↦ c (j : ℤ) - if j < ksN then 1 else 2) ℓ]
        have hℓ_if : ℓ = if c (supportMax c) = 1 then (supportMax c).toNat
            else (supportMax c).toNat + 1 := hav
        dsimp only [ksN]; rw [hℓ_if, ← hres]⟩
    invFun := fun ⟨K, hK⟩ ↦
      let f : ℤ → ℕ := fun k ↦
        if k < 0 then 0
        else if k.toNat < ℓ then (if k < kStar then 1 else 2) + K.getD (ℓ - 1 - k.toNat) 0
        else if k = (b : ℤ) then 1
        else 0
      ⟨VisitCounts.ofFn f, by
        have hKspec := Combinatorics.mem_weakCompositions_iff.mp hK
        have hpar := posLayer_params h0 hk hi1 hi2
        have hℓ_eq := hpar.1; have hks_le_b := hpar.2.1; have hb_le_ℓ := hpar.2.2.1
        have hℓ_le_b1 := hpar.2.2.2.1; have hb_kp := hpar.2.2.2.2.1
        have hkm := kMinus_le_zero (abs_le.mpr ⟨by omega, hk⟩)
        let c : VisitCounts D kStar := VisitCounts.ofFn f
        change c ∈ posLayer D kStar i
        have hc_apply : ∀ k : ℤ, c k = f k := fun k ↦ by
          dsimp [c]; rw [VisitCounts.ofFn_apply]; split_ifs with hmem
          · rfl
          · rw [mem_cardRange] at hmem; dsimp [f]; split_ifs <;> omega
        have hc_mem : c ∈ PosCardSet D kStar := by
          rw [mem_PosCardSet_iff_posAdmissible h0 hk]
          refine ⟨fun k hk0 ↦ by rw [hc_apply]; dsimp [f]; rw [ite_eq_left_iff.mpr (by omega)],
            ?_, ?_, ?_⟩
          · have hsum_range : ∑ j ∈ Finset.range (b + 1), c (j : ℤ) = D + 1 := by
              have hsum_cf : ∑ j ∈ Finset.range (b + 1), c (j : ℤ) =
                  ∑ j ∈ Finset.range (b + 1), f (j : ℤ) :=
                Finset.sum_congr rfl fun j _ ↦ hc_apply (j : ℤ)
              rw [hsum_cf]
              have hf_ℓ : ∑ j ∈ Finset.range ℓ, f (j : ℤ) = 2 * ℓ - ksN + i := by
                have hcon : ∀ j ∈ Finset.range ℓ,
                    f (j : ℤ) = (if j < ksN then 1 else 2) + K.getD (ℓ - 1 - j) 0 := by
                  intro j hj; rw [Finset.mem_range] at hj; dsimp [f]
                  rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
                  rcases lt_or_ge j ksN with hjk | hjk
                  · simp only [hjk, ↓reduceIte, show (j : ℤ) < kStar by omega]
                  · simp only [show ¬j < ksN by omega, ↓reduceIte,
                      show ¬(j : ℤ) < kStar by omega]
                rw [Finset.sum_congr rfl hcon]
                exact sum_layer_baseline_add D kStar K hKspec.1 hKspec.2 (hks_le_b.trans hb_le_ℓ)
              rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
              · have hℓb : ℓ = b := by dsimp only [ℓ]; rw [hℓ_eq]; omega
                rw [← hℓb, Finset.sum_range_succ, hf_ℓ]
                have htop : f (ℓ : ℤ) = 1 := by
                  dsimp [f]
                  rw [hℓb, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
                  simp
                rw [htop]; dsimp [m, ksN] at hev ⊢; omega
              · have hℓb : ℓ = b + 1 := by dsimp only [ℓ]; rw [hℓ_eq]; omega
                rw [← hℓb, hf_ℓ]; dsimp [m, ksN] at hodd ⊢; omega
            have hsub : ∀ k ∈ cardRange D kStar,
                k ∉ (Finset.range (b + 1)).image (Nat.cast : ℕ → ℤ) → c k = 0 := by
              intro k _ hkI; rw [Finset.mem_image] at hkI; rw [hc_apply]; dsimp [f]
              by_cases hk0 : k < 0
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h)]
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
                by_cases hkt : k.toNat < ℓ
                · exfalso; exact hkI ⟨k.toNat, Finset.mem_range.mpr (by omega), by omega⟩
                · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkt)]
                  by_cases hkb : k = (b : ℤ)
                  · exfalso; exact hkI ⟨b, Finset.mem_range.mpr (Nat.lt_succ_self b), hkb.symm⟩
                  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkb)]
            have hmap : (Finset.range (b + 1)).image (Nat.cast : ℕ → ℤ) ⊆ cardRange D kStar := by
              intro k hkI; rw [Finset.mem_image] at hkI; obtain ⟨j, hj, rfl⟩ := hkI
              rw [Finset.mem_range] at hj; rw [mem_cardRange]; omega
            rw [← Finset.sum_subset hmap hsub, Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
            exact hsum_range
          · intro k hk0 hks; rw [hc_apply]; dsimp [f]
            rcases lt_or_ge k.toNat ℓ with hlt | hge
            · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
              split_ifs <;> omega
            · have heq : k = (b : ℤ) := by omega
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
          · intro k hks _ hpos; rw [hc_apply] at hpos ⊢
            have hk_lt_b : k < (b : ℤ) := by
              by_contra hge
              have hnext : f (k + 1) = 0 := by
                have hlt_ℓ : ¬(k + 1).toNat < ℓ := by omega
                dsimp [f]; rw [ite_eq_right_iff.mpr (by omega),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hlt_ℓ),
                  ite_eq_right_iff.mpr (by omega)]
              rw [hnext] at hpos; exact Nat.not_lt_zero 0 hpos
            dsimp [f] at hpos ⊢
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega)]; omega
        have hc_max : supportMax c = (b : ℤ) := by
          refine supportMax_eq_of_pos_of_gt_zero ?_ ?_
          · rw [hc_apply]; dsimp [f]
            rcases lt_or_ge (b : ℤ).toNat ℓ with hlt | hge
            · rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
                ite_eq_right_iff.mpr (by omega)]; omega
            · rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; omega
          · intro k hk_gt; rw [hc_apply]; dsimp [f]
            rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
              ite_eq_right_iff.mpr (by omega)]
        have hc_idx : posLayerIndex c = i := by
          unfold posLayerIndex; dsimp only; rw [hc_max, Int.toNat_natCast, hc_apply]
          rcases Nat.mod_two_eq_zero_or_one m with hev | hodd
          · have hℓb : ℓ = b := by dsimp only [ℓ]; rw [hℓ_eq]; omega
            have hfb : f (b : ℤ) = 1 := by
              dsimp [f]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
                ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
            rw [hfb]; simp only [↓reduceIte]; dsimp [m, ksN] at hev ⊢; omega
          · have hℓb : ℓ = b + 1 := by dsimp only [ℓ]; rw [hℓ_eq]; omega
            have hfb : 2 ≤ f (b : ℤ) := by
              dsimp [f]
              rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega),
                ite_eq_right_iff.mpr (by omega)]; omega
            rw [ite_eq_right_iff.mpr (by omega)]; dsimp [m, ksN] at hodd ⊢; omega
        exact Finset.mem_filter.mpr ⟨hc_mem, hc_idx⟩⟩
    left_inv := fun ⟨c, hc⟩ ↦ by
      rw [posLayer, Finset.mem_filter] at hc
      obtain ⟨_, ⟨hks_b, hb_eq, _⟩, ⟨hlowN, hmidN, htopN⟩, _, hdiff, _, hav⟩ :=
        posLayer_invariants hc.1
      rw [hc.2] at hav hdiff
      have hpar := posLayer_params h0 hk hi1 hi2
      have hℓ_eq := hpar.1; have hks_le_b := hpar.2.1; have hb_le_ℓ := hpar.2.2.1
      apply Subtype.ext; rw [VisitCounts.ext_iff_mem_cardRange]; intro k hkR
      rw [VisitCounts.ofFn_apply_of_mem _ hkR]
      rcases lt_or_ge k 0 with hk0 | hk0
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hk0 h),
          (mem_PosCardSet_iff_neg_eq_zero.mp hc.1).2 k hk0]
      · rw [ite_eq_right_iff.mpr (by omega)]
        rcases lt_or_ge k.toNat ℓ with hkt | hkt
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkt h)]
          have hget : ((List.range ℓ).map fun j ↦
              c ((ℓ - 1 - j : ℕ) : ℤ) - if ℓ - 1 - j < ksN then 1 else 2).getD
                (ℓ - 1 - k.toNat) 0 =
              c k - (if k < kStar then 1 else 2) := by
            rw [List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_map, List.getElem_range]
            rw [show ℓ - 1 - (ℓ - 1 - k.toNat) = k.toNat by omega,
              show ((k.toNat : ℕ) : ℤ) = k by omega]
            congr 1; split_ifs with h1 h2 <;> first | rfl | omega
          rw [hget]
          have hb_c : (supportMax c).toNat = b := by
            dsimp [b, m, ksN]; split_ifs at hdiff <;> omega
          rcases lt_or_ge k kStar with hks | hks
          · have := hlowN k.toNat (by omega); rw [show (k.toNat : ℤ) = k by omega] at this
            simp only [hks, ↓reduceIte]; omega
          · simp only [show ¬k < kStar by omega, ↓reduceIte]
            split_ifs at hav with hc1
            · have := hmidN k.toNat (by omega) (by omega)
              rw [show (k.toNat : ℤ) = k by omega] at this; omega
            · rcases eq_or_lt_of_le (show k.toNat ≤ (supportMax c).toNat by omega) with heq | hlt
              · have := htopN; rw [← heq, show (k.toNat : ℤ) = k by omega] at this
                rw [← hb_eq, ← heq, show (k.toNat : ℤ) = k by omega] at hc1; omega
              · have := hmidN k.toNat (by omega) hlt
                rw [show (k.toNat : ℤ) = k by omega] at this; omega
        · rw [ite_eq_right_iff.mpr (by omega)]
          have hb_c : (supportMax c).toNat = b := by
            dsimp [b, m, ksN]; split_ifs at hdiff <;> omega
          by_cases hkb : k = (b : ℤ)
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hkb h), hkb]
            split_ifs at hav with hc1
            · rw [← hb_eq, hb_c] at hc1; exact hc1.symm
            · omega
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkb)]
            have hgt : supportMax c < k := by
              rw [← hb_eq, hb_c]; by_contra hle
              rcases eq_or_lt_of_le (show k.toNat ≤ b by omega) with heq | hlt
              · exact hkb (by omega)
              · omega
            exact (apply_eq_zero_of_supportMax_lt hgt).symm
    right_inv := fun ⟨K, hK⟩ ↦ by
      have hKspec := Combinatorics.mem_weakCompositions_iff.mp hK
      have hpar := posLayer_params h0 hk hi1 hi2
      have hks_le_b := hpar.2.1; have hb_le_ℓ := hpar.2.2.1; have hb_kp := hpar.2.2.2.2.1
      have hkm := kMinus_le_zero (abs_le.mpr ⟨by omega, hk⟩)
      apply Subtype.ext; dsimp only
      refine List.ext_getElem (by simp [ℓ, hKspec.1]) fun j hj1 hj2 ↦ ?_
      simp only [List.length_map, List.length_range] at hj1
      simp only [List.getElem_map, List.getElem_range]
      have hmem : ((ℓ - 1 - j : ℕ) : ℤ) ∈ cardRange D kStar := by
        rw [mem_cardRange]; have := hpar.2.2.2.1; omega
      rw [VisitCounts.ofFn_apply_of_mem _ hmem]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
      simp only [Int.toNat_natCast, show ℓ - 1 - (ℓ - 1 - j) = j by omega]
      rw [List.getD_eq_getElem _ _ hj2]
      split_ifs <;> omega }

/-- Forward evaluation of `posLayerEquivWeakComp`. -/
theorem posLayerEquivWeakComp_apply_val {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    (hk : kStar ≤ D) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ D - kStar.toNat)
    (hℓ : 1 ≤ availSlots D kStar i) (c : { c : VisitCounts D kStar // c ∈ posLayer D kStar i }) :
    (posLayerEquivWeakComp h0 hk hi1 hi2 hℓ c).1 =
      (List.range (availSlots D kStar i)).map fun j ↦
        c.1 ((availSlots D kStar i - 1 - j : ℕ) : ℤ) -
          (if availSlots D kStar i - 1 - j < kStar.toNat then 1 else 2) := rfl

/-- Cardinality of positive mass layer `i` when `1 ≤ i ≤ D - kStar.toNat` and
`1 ≤ availSlots D kStar i`. -/
theorem card_posLayer {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ D - kStar.toNat) (hℓ : 1 ≤ availSlots D kStar i) :
    (posLayer D kStar i).card =
      (i + availSlots D kStar i - 1).choose (availSlots D kStar i - 1) := by
  rw [← Fintype.card_coe (posLayer D kStar i),
    Fintype.card_congr (posLayerEquivWeakComp h0 hk hi1 hi2 hℓ), Fintype.card_coe,
    card_weakCompositions hℓ]

/-- Earlier positive mass layers (smaller `i`) strictly dominate later layers under `cardPrec`. -/
theorem cardPrec_of_posLayerIndex_lt {D : ℕ} {kStar : ℤ} {c₁ c₂ : VisitCounts D kStar}
    (hc₁ : c₁ ∈ PosCardSet D kStar) (hc₂ : c₂ ∈ PosCardSet D kStar)
    (hlt : posLayerIndex c₁ < posLayerIndex c₂) : cardPrec c₂ c₁ := by
  obtain ⟨h0ks, ⟨_, hb₁, hkp₁⟩, ⟨_, _, htop₁⟩, _, hdiff₁, _, _⟩ := posLayer_invariants hc₁
  obtain ⟨_, ⟨_, hb₂, _⟩, ⟨_, _, _⟩, _, hdiff₂, _, _⟩ := posLayer_invariants hc₂
  have hb_le : supportMax c₂ ≤ supportMax c₁ := by
    split_ifs at hdiff₁ <;> split_ifs at hdiff₂ <;> omega
  rw [cardPrec_posCardSet_iff hc₂ hc₁]
  refine ⟨supportMax c₁, Finset.mem_Icc.mpr ⟨by omega, hb₁ ▸ hkp₁⟩, fun j hj hkj ↦ ?_, ?_⟩
  · rw [apply_eq_zero_of_supportMax_lt (lt_of_le_of_lt hb_le hkj),
      apply_eq_zero_of_supportMax_lt hkj]
  · rcases eq_or_lt_of_le hb_le with heq | hlt_b
    · rw [hb₁] at htop₁
      split_ifs at hdiff₁ with h1 <;> split_ifs at hdiff₂ with h2
      · omega
      · omega
      · rw [heq] at h2; rw [h2]; omega
      · omega
    · rw [apply_eq_zero_of_supportMax_lt hlt_b]; rw [hb₁] at htop₁; exact htop₁

/-- Within a fixed positive mass layer `1 ≤ i ≤ D - kStar.toNat`, `cardPrec` agrees with
lexicographic comparison of descending residual weak compositions. -/
theorem cardPrec_posLayer_iff_lex {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ D - kStar.toNat) (hℓ : 1 ≤ availSlots D kStar i)
    {c₁ c₂ : VisitCounts D kStar} (hc₁ : c₁ ∈ posLayer D kStar i)
    (hc₂ : c₂ ∈ posLayer D kStar i) :
    cardPrec c₁ c₂ ↔
      List.Lex (· < ·) (posLayerEquivWeakComp h0 hk hi1 hi2 hℓ ⟨c₁, hc₁⟩).1
        (posLayerEquivWeakComp h0 hk hi1 hi2 hℓ ⟨c₂, hc₂⟩).1 := by
  have hc₁' := (Finset.mem_filter.mp hc₁).1; have hi₁' := (Finset.mem_filter.mp hc₁).2
  have hc₂' := (Finset.mem_filter.mp hc₂).1; have hi₂' := (Finset.mem_filter.mp hc₂).2
  obtain ⟨_, ⟨_, hb₁, _⟩, ⟨hlow₁, hmid₁, htop₁⟩, _, hdiff₁, _, hav₁⟩ := posLayer_invariants hc₁'
  obtain ⟨_, ⟨_, hb₂, _⟩, ⟨hlow₂, hmid₂, htop₂⟩, _, hdiff₂, _, hav₂⟩ := posLayer_invariants hc₂'
  rw [hi₁'] at hdiff₁ hav₁; rw [hi₂'] at hdiff₂ hav₂
  let ℓ := availSlots D kStar i
  let l : List ℤ := (List.range ℓ).map fun j : ℕ ↦ ((ℓ - 1 - j : ℕ) : ℤ)
  have hpw : List.Pairwise (· > ·) l := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab
    dsimp [l] at ha hb ⊢; rw [List.length_map, List.length_range] at ha hb
    simp only [List.getElem_map, List.getElem_range]; omega
  let base : ℤ → ℕ := fun k ↦ if k < kStar then 1 else 2
  have hmap : ∀ (c : VisitCounts D kStar) (hc : c ∈ posLayer D kStar i),
      (posLayerEquivWeakComp h0 hk hi1 hi2 hℓ ⟨c, hc⟩).1 = l.map (fun k ↦ c k - base k) := by
    intro c hc; dsimp only [posLayerEquivWeakComp]; simp only [l, List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    dsimp [Function.comp_def, base]
    congr 1; split_ifs with h1 h2 <;> first | rfl | omega
  have hmem : ∀ k : ℤ, k ∈ l ↔ 0 ≤ k ∧ k < (ℓ : ℤ) := fun k ↦ by
    simp only [l, List.mem_map, List.mem_range]
    exact ⟨fun ⟨j, hj, hjk⟩ ↦ by omega, fun ⟨hk0, hkl⟩ ↦ ⟨ℓ - 1 - k.toNat, by omega, by omega⟩⟩
  have hbase_le : ∀ k : ℤ, 0 ≤ k → k < (ℓ : ℤ) → base k ≤ c₁ k ∧ base k ≤ c₂ k := by
    intro k hk0 hkl; dsimp [base]
    have hkt1 : (supportMax c₁).toNat = (D + kStar.toNat - i) / 2 := by
      split_ifs at hdiff₁ <;> omega
    have hkt2 : (supportMax c₂).toNat = (D + kStar.toNat - i) / 2 := by
      split_ifs at hdiff₂ <;> omega
    split_ifs with hks
    · refine ⟨?_, ?_⟩
      · simpa [show (k.toNat : ℤ) = k by omega] using hlow₁ k.toNat (by omega)
      · simpa [show (k.toNat : ℤ) = k by omega] using hlow₂ k.toNat (by omega)
    · refine ⟨?_, ?_⟩
      · split_ifs at hav₁ with hc1a
        · simpa [show (k.toNat : ℤ) = k by omega] using hmid₁ k.toNat (by omega) (by omega)
        · rcases eq_or_lt_of_le (show k.toNat ≤ (supportMax c₁).toNat by omega) with heq | hlt
          · have := htop₁; rw [← heq, show (k.toNat : ℤ) = k by omega] at this
            rw [← hb₁, ← heq, show (k.toNat : ℤ) = k by omega] at hc1a; omega
          · simpa [show (k.toNat : ℤ) = k by omega] using hmid₁ k.toNat (by omega) hlt
      · split_ifs at hav₂ with hc2a
        · simpa [show (k.toNat : ℤ) = k by omega] using hmid₂ k.toNat (by omega) (by omega)
        · rcases eq_or_lt_of_le (show k.toNat ≤ (supportMax c₂).toNat by omega) with heq | hlt
          · have := htop₂; rw [← heq, show (k.toNat : ℤ) = k by omega] at this
            rw [← hb₂, ← heq, show (k.toNat : ℤ) = k by omega] at hc2a; omega
          · simpa [show (k.toNat : ℤ) = k by omega] using hmid₂ k.toNat (by omega) hlt
  have hge_eq : ∀ j : ℤ, (ℓ : ℤ) ≤ j → c₁ j = c₂ j := fun j hj ↦ by
    have hsame_b : supportMax c₁ = supportMax c₂ := by
      rw [← hb₁, ← hb₂]; split_ifs at hdiff₁ <;> split_ifs at hdiff₂ <;> omega
    have hle_b : supportMax c₁ ≤ j := by split_ifs at hav₁ <;> omega
    rcases eq_or_lt_of_le hle_b with rfl | hgt
    · split_ifs at hav₁ with hc1a <;> split_ifs at hav₂ with hc2a
      · rw [hc1a, hsame_b, hc2a]
      · exfalso; omega
      · exfalso; omega
      · exfalso; omega
    · rw [apply_eq_zero_of_supportMax_lt hgt,
        apply_eq_zero_of_supportMax_lt (hsame_b ▸ hgt)]
  rw [hmap c₁ hc₁, hmap c₂ hc₂, list_lex_map_iff_of_gt hpw, cardPrec_posCardSet_iff hc₁' hc₂']
  simp only [hmem, Finset.mem_Icc]
  constructor
  · rintro ⟨k, hk, hall, hlt⟩
    have hle_k : k < (ℓ : ℤ) := by by_contra hge; rw [hge_eq k (not_lt.mp hge)] at hlt; omega
    have hbase := hbase_le k hk.1 hle_k
    refine ⟨k, ⟨hk.1, hle_k⟩, fun j hj hkj ↦ ?_, by omega⟩
    rcases lt_or_ge j (ℓ : ℤ) with hjl | hjl
    · have := hall j ⟨hj.1, (mem_cardRange.mp (c₁.mem_cardRange_of_pos (by
        have := (hbase_le j hj.1 hjl).1; dsimp [base] at this; split_ifs at this <;> omega))).2⟩ hkj
      omega
    · exact congrArg (· - base j) (hge_eq j hjl)
  · rintro ⟨k, ⟨hk0, hkl⟩, hall, hlt⟩
    have hkp_k : k ≤ kPlus D kStar := (mem_cardRange.mp (c₁.mem_cardRange_of_pos (by
      have := (hbase_le k hk0 hkl).1; dsimp [base] at this; split_ifs at this <;> omega))).2
    have hbase := hbase_le k hk0 hkl
    refine ⟨k, ⟨hk0, hkp_k⟩, fun j hj hkj ↦ ?_, by omega⟩
    rcases lt_or_ge j (ℓ : ℤ) with hjl | hjl
    · have hj_base := hbase_le j hj.1 hjl
      have := hall j ⟨hj.1, hjl⟩ hkj; omega
    · exact hge_eq j hjl

/-! ### Cases 1–2 and Parity Closed Form -/

/-- Seed peak parity term `\beta = 1 + D + k^* - 2 k_+ \in \{1, 2\}`. -/
def betaTerm (D : ℕ) (kStar : ℤ) : ℕ :=
  (1 + (D : ℤ) + kStar - 2 * kPlus D kStar).toNat

/-- `betaTerm D kStar = 1` iff `D + kStar` is even. -/
theorem betaTerm_eq_one_iff {D : ℕ} {kStar : ℤ} :
    betaTerm D kStar = 1 ↔ ((D : ℤ) + kStar) % 2 = 0 := by
  obtain ⟨h1, h2⟩ := kPlus_bounds D kStar; unfold betaTerm; omega

/-- `betaTerm D kStar = 2` iff `D + kStar` is odd. -/
theorem betaTerm_eq_two_iff {D : ℕ} {kStar : ℤ} :
    betaTerm D kStar = 2 ↔ ((D : ℤ) + kStar) % 2 = 1 := by
  obtain ⟨h1, h2⟩ := kPlus_bounds D kStar; unfold betaTerm; omega

/-- Characterization `(betaTerm : ℤ) = 1 + D + k^* - 2 * k_+` and `betaTerm ∈ {1, 2}`. -/
theorem betaTerm_spec (D : ℕ) (kStar : ℤ) :
    (betaTerm D kStar : ℤ) = 1 + (D : ℤ) + kStar - 2 * kPlus D kStar ∧
      (betaTerm D kStar = 1 ∨ betaTerm D kStar = 2) := by
  obtain ⟨h1, h2⟩ := kPlus_bounds D kStar
  rcases Int.emod_two_eq_zero_or_one ((D : ℤ) + kStar) with hev | hodd
  · have hb := betaTerm_eq_one_iff.mpr hev; exact ⟨by rw [hb]; omega, Or.inl hb⟩
  · have hb := betaTerm_eq_two_iff.mpr hodd; exact ⟨by rw [hb]; omega, Or.inr hb⟩

/-- Parity indicator `\delta(i) = 1` if `i` is even, `0` otherwise. -/
def deltaEven (i : ℕ) : ℕ :=
  if Even i then 1 else 0

/-- Definitional expansion of `deltaEven`. -/
theorem deltaEven_def (i : ℕ) : deltaEven i = if Even i then 1 else 0 := rfl

/-- Integer-indexed binomial coefficient returning `0` when `n < 0`, `k < 0`, or `n < k`. -/
def binomZ (n k : ℤ) : ℕ :=
  if 0 ≤ n ∧ 0 ≤ k then n.toNat.choose k.toNat else 0

/-- Definitional expansion of `binomZ`. -/
theorem binomZ_def (n k : ℤ) :
    binomZ n k = if 0 ≤ n ∧ 0 ≤ k then n.toNat.choose k.toNat else 0 := rfl

private lemma binomZ_succ_succ {n : ℤ} (hn : 0 ≤ n) (k : ℤ) :
    binomZ (n + 1) (k + 1) = binomZ n k + binomZ n (k + 1) := by
  rcases lt_trichotomy k (-1) with hklt | rfl | hkgt
  · unfold binomZ; simp [show ¬(0 ≤ k + 1) by omega, show ¬(0 ≤ k) by omega]
  · unfold binomZ
    simp [show 0 ≤ n + 1 by omega, show 0 ≤ n by omega]
  · unfold binomZ
    simp only [show 0 ≤ n + 1 by omega, show 0 ≤ k + 1 by omega, show 0 ≤ n by omega,
      show 0 ≤ k by omega, and_self, ↓reduceIte]
    rw [show (n + 1).toNat = n.toNat + 1 by omega, show (k + 1).toNat = k.toNat + 1 by omega,
      Nat.choose_succ_succ]

/-- Uniform parity formula for available receiving slots `\ell(i)`. -/
theorem availSlots_eq_uniform_delta {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ D - kStar.toNat) :
    (availSlots D kStar i : ℤ) =
      kPlus D kStar + 1 - (((i : ℤ) + 2) / 2) +
        ((betaTerm D kStar : ℤ) - 1) * (deltaEven i : ℤ) := by
  obtain ⟨h1, h2⟩ := kPlus_bounds D kStar
  unfold availSlots betaTerm deltaEven
  rcases Int.emod_two_eq_zero_or_one ((D : ℤ) + kStar) with hev | hodd <;>
    by_cases hie : Even i
  · simp only [hie, ↓reduceIte]; rw [Nat.even_iff] at hie; omega
  · simp only [hie, ↓reduceIte]; rw [Nat.not_even_iff_odd, Nat.odd_iff] at hie; omega
  · simp only [hie, ↓reduceIte]; rw [Nat.even_iff] at hie; omega
  · simp only [hie, ↓reduceIte]; rw [Nat.not_even_iff_odd, Nat.odd_iff] at hie; omega

/-- Layer cardinality expressed via `binomZ`. -/
theorem card_posLayer_eq_binomZ {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ D - kStar.toNat) :
    (posLayer D kStar i).card =
      binomZ ((i : ℤ) + availSlots D kStar i - 1) ((availSlots D kStar i : ℤ) - 1) := by
  rcases Nat.eq_zero_or_pos (availSlots D kStar i) with hℓ0 | hℓ1
  · rw [posLayer_eq_empty_of_availSlots_zero (by omega) hℓ0, Finset.card_empty, hℓ0]
    unfold binomZ; simp
  · rw [card_posLayer h0 hk hi1 hi2 hℓ1]; unfold binomZ
    simp only [show 0 ≤ (i : ℤ) + availSlots D kStar i - 1 by omega,
      show 0 ≤ (availSlots D kStar i : ℤ) - 1 by omega, and_self, ↓reduceIte]
    congr 1 <;> omega

/-- Pascal expansion of the layer count into the two-binomial parity summand. -/
theorem binomZ_availSlots_eq_single_summand {D : ℕ} {kStar : ℤ}
    (h0 : 0 ≤ kStar) (hk : kStar ≤ D) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ D - kStar.toNat) :
    binomZ ((i : ℤ) + availSlots D kStar i - 1) ((availSlots D kStar i : ℤ) - 1) =
      binomZ ((i : ℤ) + kPlus D kStar - (((i : ℤ) + 2) / 2))
          (kPlus D kStar - (((i : ℤ) + 2) / 2)) +
        (betaTerm D kStar - 1) * deltaEven i *
          binomZ ((i : ℤ) + kPlus D kStar - (((i : ℤ) + 2) / 2))
            (kPlus D kStar + 1 - (((i : ℤ) + 2) / 2)) := by
  have hℓ := availSlots_eq_uniform_delta h0 hi1 hi2
  have hkp := zero_le_kPlus (abs_le.mpr ⟨by omega, hk⟩)
  have hnn : 0 ≤ (i : ℤ) + kPlus D kStar - (((i : ℤ) + 2) / 2) := by omega
  rcases Int.emod_two_eq_zero_or_one ((D : ℤ) + kStar) with hev | hodd
  · have hb1 := betaTerm_eq_one_iff.mpr hev
    rw [hb1, Nat.sub_self, zero_mul, zero_mul, add_zero]
    have hℓ_eq : (availSlots D kStar i : ℤ) - 1 = kPlus D kStar - (((i : ℤ) + 2) / 2) := by
      rw [hℓ, hb1]; ring
    rw [add_sub_assoc, hℓ_eq, ← add_sub_assoc]
  · have hb2 := betaTerm_eq_two_iff.mpr hodd
    by_cases hie : Even i
    · have hd1 : deltaEven i = 1 := by simp [deltaEven, hie]
      rw [hb2, hd1, show (2 - 1) * 1 = 1 by rfl, one_mul]
      have hℓ_eq : (availSlots D kStar i : ℤ) - 1 =
          kPlus D kStar - (((i : ℤ) + 2) / 2) + 1 := by
        rw [hℓ, hb2, hd1]; ring
      rw [add_sub_assoc, hℓ_eq, show (i : ℤ) + (kPlus D kStar - (((i : ℤ) + 2) / 2) + 1) =
          ((i : ℤ) + kPlus D kStar - (((i : ℤ) + 2) / 2)) + 1 by ring,
        binomZ_succ_succ hnn, show kPlus D kStar + 1 - (((i : ℤ) + 2) / 2) =
          kPlus D kStar - (((i : ℤ) + 2) / 2) + 1 by ring]
    · have hd0 : deltaEven i = 0 := by simp [deltaEven, hie]
      rw [hd0, mul_zero, zero_mul, add_zero]
      have hℓ_eq : (availSlots D kStar i : ℤ) - 1 = kPlus D kStar - (((i : ℤ) + 2) / 2) := by
        rw [hℓ, hd0]; ring
      rw [add_sub_assoc, hℓ_eq, ← add_sub_assoc]

/-- Positive-tuple layer summation formula. -/
theorem card_PosCardSet_eq_layers {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (PosCardSet D kStar).card =
      1 + ∑ i ∈ Finset.Icc 1 (D - kStar.toNat),
        binomZ ((i : ℤ) + availSlots D kStar i - 1) ((availSlots D kStar i : ℤ) - 1) := by
  rw [PosCardSet_eq_biUnion_posLayer, Finset.card_biUnion (fun i _ j _ hij ↦
    posLayer_disjoint D kStar hij)]
  have hpart : Finset.Icc 0 (D - kStar.toNat) = insert 0 (Finset.Icc 1 (D - kStar.toNat)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hpart, Finset.sum_insert (by simp), posLayer_zero h0 hk, Finset.card_singleton]
  congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  exact card_posLayer_eq_binomZ h0 hk hi.1 hi.2

/-- Parity closed form for `|\mathcal{C}^+_{D, k^*}|`. -/
theorem card_PosCardSet_eq_closed_form {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    (PosCardSet D kStar).card =
      1 + ∑ i ∈ Finset.Icc 1 (D - kStar.toNat),
        (binomZ ((i : ℤ) + kPlus D kStar - (((i : ℤ) + 2) / 2))
            (kPlus D kStar - (((i : ℤ) + 2) / 2)) +
          (betaTerm D kStar - 1) * deltaEven i *
            binomZ ((i : ℤ) + kPlus D kStar - (((i : ℤ) + 2) / 2))
              (kPlus D kStar + 1 - (((i : ℤ) + 2) / 2))) := by
  rw [card_PosCardSet_eq_layers h0 hk]; congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
  exact binomZ_availSlots_eq_single_summand h0 hk hi.1 hi.2

/-- Boundary specialization when `kStar = D`: `(PosCardSet D kStar).card = 1`. -/
theorem card_PosCardSet_eq_one_of_eq {D : ℕ} {kStar : ℤ} (hk : kStar = D) :
    (PosCardSet D kStar).card = 1 := by
  subst hk; rw [card_PosCardSet_eq_layers (Int.natCast_nonneg D) le_rfl]
  simp

/-- Boundary specialization when `kStar = D`: `(cardSet D kStar).card = 1`. -/
theorem card_cardSet_eq_one_of_eq {D : ℕ} {kStar : ℤ} (hk : kStar = D) :
    (cardSet D kStar).card = 1 := by
  have heq : cardSet D kStar = PosCardSet D kStar := by
    refine Finset.Subset.antisymm (fun c hc ↦ ?_) (PosCardSet_subset_cardSet D kStar)
    rw [mem_cardSet] at hc; obtain ⟨p, hp, rfl⟩ := hc; rw [mem_WalksAt] at hp
    rw [PosCardSet_eq_image_PosWalksAt, Finset.mem_image]
    refine ⟨p, mem_PosWalksAt.mpr ⟨hp, fun d ↦ ?_⟩, rfl⟩
    have hrem := abs_endPos_sub_posProj_le p d; rw [hp, hk] at hrem; rw [abs_le] at hrem
    have := d.2; omega
  rw [heq, card_PosCardSet_eq_one_of_eq hk]

/-- Boundary specialization when `kStar = D - 1` (`1 ≤ D`): `(PosCardSet D kStar).card = D`. -/
theorem card_PosCardSet_eq_of_eq_sub_one {D : ℕ} (hD : 1 ≤ D) {kStar : ℤ}
    (hk : kStar = (D : ℤ) - 1) : (PosCardSet D kStar).card = D := by
  subst hk; rw [card_PosCardSet_eq_layers (by omega) (by omega)]
  have hsub : D - ((D : ℤ) - 1).toNat = 1 := by omega
  rw [hsub, Finset.Icc_self, Finset.sum_singleton]
  have hav : availSlots D ((D : ℤ) - 1) 1 = D - 1 := by unfold availSlots; omega
  rw [hav]; unfold binomZ
  rcases eq_or_lt_of_le hD with rfl | hD2
  · simp
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by omega, by omega⟩ h)]
    have ha : (((1 : ℕ) : ℤ) + ((D - 1 : ℕ) : ℤ) - 1).toNat = D - 1 := by omega
    have hb : (((D - 1 : ℕ) : ℤ) - 1).toNat = D - 2 := by omega
    rw [ha, hb, show D - 1 = (D - 2) + 1 by omega, Nat.choose_succ_self_right]; omega

/-- Boundary specialization when `kStar = D - 1` (`1 ≤ D`): `(cardSet D kStar).card = D`. -/
theorem card_cardSet_eq_of_eq_sub_one {D : ℕ} (hD : 1 ≤ D) {kStar : ℤ}
    (hk : kStar = (D : ℤ) - 1) : (cardSet D kStar).card = D := by
  have heq : cardSet D kStar = PosCardSet D kStar := by
    refine Finset.Subset.antisymm (fun c hc ↦ ?_) (PosCardSet_subset_cardSet D kStar)
    rw [mem_cardSet] at hc; obtain ⟨p, hp, rfl⟩ := hc; rw [mem_WalksAt] at hp
    rw [PosCardSet_eq_image_PosWalksAt, Finset.mem_image]
    refine ⟨p, mem_PosWalksAt.mpr ⟨hp, fun d ↦ ?_⟩, rfl⟩
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hrem := abs_endPos_sub_posProj_le p d; rw [hp, hk] at hrem; rw [abs_le] at hrem
      have hpos : 0 < d.1 := Nat.pos_of_ne_zero fun h ↦ hd0 (Fin.ext h)
      omega
  rw [heq, card_PosCardSet_eq_of_eq_sub_one hD hk]

/-- Running example witness for `D = 7` and `kStar = 2`: `|\mathcal{C}^+_{7, 2}| = 46`. -/
theorem card_PosCardSet_seven_two : (PosCardSet 7 2).card = 46 := by
  rw [card_PosCardSet_eq_closed_form (by decide : (0 : ℤ) ≤ 2) (by decide : (2 : ℤ) ≤ 7)]
  have hkp : kPlus 7 2 = 4 := by obtain ⟨h1, h2⟩ := kPlus_bounds 7 2; omega
  have hb : betaTerm 7 2 = 2 := betaTerm_eq_two_iff.mpr (by decide)
  rw [hkp, hb]
  norm_num [show (7 - (2 : ℤ).toNat) = 5 by decide, Finset.sum_Icc_succ_top, deltaEven, binomZ]
  decide

end Papers.arxiv_2510_02727

end
