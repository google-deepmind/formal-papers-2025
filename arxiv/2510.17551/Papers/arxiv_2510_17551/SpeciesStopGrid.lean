module

/-
  Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Benjamin Marsh, "The Algorithmic Geometry of
  Decompression Schedules",
  arXiv:2510.17551 (v5), https://arxiv.org/abs/2510.17551.
  Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
  (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
  https://creativecommons.org/licenses/by/4.0/legalcode).
  Modifications: mathematical statements and proofs translated and formalized in Lean 4;
  no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.GasPruning
public import Papers.arxiv_2510_17551.WellPosedness
public import Papers.arxiv_2510_17551.BangBangAndGrid
public import Papers.arxiv_2510_17551.StopGrid
public import Papers.arxiv_2510_17551.MultiSpecies
public import Papers.arxiv_2510_17551.MultiSpeciesStructure
public import Papers.arxiv_2510_17551.MultiSpeciesDensity

import Papers.arxiv_2510_17551.Model
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Species Staged Bang-Bang Density and Finite Stop Grids

Section 11 (`prop:multi-structure` lifting `lem:bangbang` and `lem:grid`, `main.tex:2318`) of
Benjamin Marsh, *The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under
standard Lean axioms.

## Main declarations

* `exists_segmented_near_relaxed_ms`, `multiSpecies_bangbang_staged_density`: staged `{0, -ż_max}`
  bang-bang pure-gas profiles are dense in risk and scalarized cost in both the multi-species pure
  and relaxed classes (`prop:multi-structure`, `lem:bangbang`).
* `exists_finite_stopGrid_near_segmented_ms`, `multiSpecies_exists_finite_stopGrid`: existence of
  finite cell-respecting depth grids `Z_ε ⊆ [0, Z_max]` containing `z_exit` and all feasibility
  partition endpoints that achieve `ε`-optimality for `(P_λ)` and positive-slack feasibility for
  `(P_cap)` (`prop:multi-structure`, `lem:grid`).

## Source correspondence

* `main.tex`: Section 11, lines 2317–2319 (`prop:multi-structure`,
  lifting `lem:bangbang` and `lem:grid` to the multi-species model).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

section Helpers

private def ssgPwGas {α G : Type*} (g0 : ℝ → G) (P : α → Set ℝ) (v : α → G)
    [∀ a, DecidablePred (· ∈ P a)] : List α → ℝ → G
  | [], s => g0 s
  | a :: L, s => if s ∈ P a then v a else ssgPwGas g0 P v L s

private lemma ssgPwGas_measurable {α G : Type*} [MeasurableSpace G] {g0 : ℝ → G}
    (hg0 : Measurable g0) (P : α → Set ℝ) (v : α → G) [∀ a, DecidablePred (· ∈ P a)] :
    ∀ L : List α, (∀ a ∈ L, MeasurableSet (P a)) → Measurable (ssgPwGas g0 P v L)
  | [], _ => hg0
  | a :: L, hP => Measurable.ite (hP a List.mem_cons_self) measurable_const
      (ssgPwGas_measurable hg0 P v L fun b hb => hP b (List.mem_cons_of_mem a hb))

private lemma ssgPwGas_eq_of_mem {α G : Type*} (g0 : ℝ → G) (P : α → Set ℝ) (v : α → G)
    [∀ a, DecidablePred (· ∈ P a)] :
    ∀ (L : List α) {a : α} {s : ℝ}, a ∈ L → s ∈ P a → (∀ b ∈ L, s ∈ P b → b = a) →
      ssgPwGas g0 P v L s = v a
  | [], _, _, ha, _, _ => absurd ha List.not_mem_nil
  | b :: L, a, s, ha, hs, huniq => by
    dsimp only [ssgPwGas]; split_ifs with h
    · rw [huniq b List.mem_cons_self h]
    · have haL : a ∈ L := (List.mem_cons.mp ha).resolve_left fun hab => h (hab ▸ hs)
      exact ssgPwGas_eq_of_mem g0 P v L haL hs fun c hc => huniq c (List.mem_cons_of_mem b hc)

private lemma ssgPwGas_eq_default {α G : Type*} (g0 : ℝ → G) (P : α → Set ℝ) (v : α → G)
    [∀ a, DecidablePred (· ∈ P a)] :
    ∀ (L : List α) {s : ℝ}, (∀ a ∈ L, s ∉ P a) → ssgPwGas g0 P v L s = g0 s
  | [], _, _ => rfl
  | b :: L, s, h => by
    dsimp only [ssgPwGas]
    rw [ite_eq_right_iff.mpr fun hs => absurd hs (h b List.mem_cons_self)]
    exact ssgPwGas_eq_default g0 P v L fun a ha => h a (List.mem_cons_of_mem b ha)

private lemma ssg_strictMono_fin {N : ℕ} {f : Fin (N + 1) → ℝ}
    (h : ∀ i : Fin N, f i.castSucc < f i.succ) : StrictMono f := by
  have haux : ∀ d (a b : Fin (N + 1)), b.1 - a.1 = d → a < b → f a < f b := by
    intro d; induction d with
    | zero => intro a b hd hab; rw [Fin.lt_def] at hab; omega
    | succ d ih =>
      intro a b hd hab; rw [Fin.lt_def] at hab; let b' : Fin N := ⟨b.1 - 1, by omega⟩
      rw [show b = b'.succ from Fin.ext (by simp [b']; omega)]
      rcases eq_or_lt_of_le (show a.1 ≤ b'.1 by dsimp only [b']; omega) with heq | hlt
      · rw [show a = b'.castSucc from Fin.ext heq]; exact h b'
      · exact (ih a b'.castSucc (by simp [b']; omega) (Fin.lt_def.mpr hlt)).trans (h b')
  exact fun a b hab => haux (b.1 - a.1) a b rfl hab

private lemma ssg_monotone_fin {N : ℕ} {f : Fin (N + 1) → ℝ}
    (h : ∀ i : Fin N, f i.castSucc ≤ f i.succ) : Monotone f := by
  have haux : ∀ d (a b : Fin (N + 1)), b.1 - a.1 = d → a ≤ b → f a ≤ f b := by
    intro d; induction d with
    | zero => intro a b hd hab; rw [Fin.le_def] at hab; rw [show a = b from Fin.ext (by omega)]
    | succ d ih =>
      intro a b hd hab; rw [Fin.le_def] at hab; let b' : Fin N := ⟨b.1 - 1, by omega⟩
      rw [show b = b'.succ from Fin.ext (by simp [b']; omega)]
      exact (ih a b'.castSucc (by simp [b']; omega)
        (Fin.le_def.mpr (by rw [Fin.val_castSucc]; dsimp only [b']; omega))).trans (h b')
  exact fun a b hab => haux (b.1 - a.1) a b rfl hab

private lemma ssg_prefix_sum_succ {M : ℕ} (τ : Fin M → ℝ) (j : Fin M) :
    (∑ i : Fin M, if i.1 < j.1 + 1 then τ i else 0) =
      (∑ i : Fin M, if i.1 < j.1 then τ i else 0) + τ j := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    by_cases h : i.1 < j.1 <;> simp [h, show i.1 < j.1 + 1 ↔ i.1 < j.1 by omega]
  · simp

private lemma ssg_staged_pwProfile {G : Type*} [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : MultiSpeciesModel G} {M : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {t' z' : Fin (M + 1) → ℝ} (ht'_mono : Monotone t') (ht'0 : t' 0 = 0)
    (ht'M : t' (Fin.last M) = T) (hz'0 : z' 0 = m.zStart) (hz'M : z' (Fin.last M) = 0)
    (hz'_range : ∀ k, z' k ∈ Set.Icc 0 m.zMax)
    (isHold : Fin M → Prop) [DecidablePred isHold]
    (hhold_spec : ∀ j : Fin M, isHold j → z' j.succ = z' j.castSucc ∧
      (t' j.castSucc < t' j.succ → m.zExit ≤ z' j.castSucc))
    (htrans_spec : ∀ j : Fin M, ¬isHold j →
      z' j.castSucc - z' j.succ = m.zDotMax * (t' j.succ - t' j.castSucc))
    (segGas : Fin M → G)
    (hsegGas_feas : ∀ j : Fin M, t' j.castSucc < t' j.succ →
      ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), m.IsFeasibleGas
        (if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc))
        (segGas j)) :
    ∃ p : MultiSpeciesPureProfile m, MultiSpeciesIsSegmentedProfile p ∧ p.horizon = T ∧
      (∀ j : Fin M, ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), p.z s =
        if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc)) ∧
      (∀ j : Fin M, ∀ s ∈ Set.Ioo (t' j.castSucc) (t' j.succ), p.g s = segGas j) := by
  let _ : Fintype G := Fintype.ofFinite G
  obtain ⟨traj, htraj_hor, htraj_seg⟩ := ms_pwTrajectory m hT ht'_mono ht'0 ht'M hz'0 hz'M
    hz'_range isHold hhold_spec htrans_spec
  let P : Fin M → Set ℝ := fun j => Set.Ioo (t' j.castSucc) (t' j.succ)
  let g0 : ℝ → G := fun s => m.envelopeSelector (clampedPath traj s)
  let g : ℝ → G := ssgPwGas g0 P segGas (List.finRange M)
  have hP_uniq : ∀ (a b : Fin M) {s : ℝ}, s ∈ P a → s ∈ P b → a = b := fun a b {s} ha hb => by
    by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · linarith [ha.2, hb.1, ht'_mono (Fin.succ_le_castSucc_iff.mpr hlt)]
    · linarith [hb.2, ha.1, ht'_mono (Fin.succ_le_castSucc_iff.mpr hgt)]
  have hg_seg : ∀ j : Fin M, ∀ s ∈ Set.Ioo (t' j.castSucc) (t' j.succ), g s = segGas j :=
    fun j s hs => ssgPwGas_eq_of_mem g0 P segGas (List.finRange M) (List.mem_finRange j) hs
      fun b _ hb => (hP_uniq j b hs hb).symm
  let pPure : PureProfile m.toDecompressionModel :=
    { toDepthTrajectory := traj, g := g,
      hg_meas := ssgPwGas_measurable
        (m.envelopeSelector_measurable.comp (clampedPath_measurable traj))
        P segGas (List.finRange M) fun _ _ => measurableSet_Ioo,
      hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun s hs => by
        by_cases hex : ∃ j : Fin M, s ∈ P j
        · obtain ⟨j, hj⟩ := hex
          rw [hg_seg j s hj, htraj_seg j s ⟨hj.1.le, hj.2.le⟩]
          exact hsegGas_feas j (hj.1.trans hj.2) s ⟨hj.1.le, hj.2.le⟩
        · push Not at hex
          dsimp only [g]
          rw [ssgPwGas_eq_default g0 P segGas (List.finRange M) fun b _ => hex b]
          dsimp only [g0]; rw [clampedPath_eq_on traj hs]
          exact (m.envelopeSelector_isMinInertGas (traj.hz_range s hs)).1 }
  let p : MultiSpeciesPureProfile m := ⟨pPure⟩
  refine ⟨p, (multiSpeciesIsSegmentedProfile_def p).mpr ⟨M, t', ht'_mono, ht'0,
    ht'M.trans htraj_hor.symm, fun j => ⟨?_, segGas j, hg_seg j⟩⟩, htraj_hor, htraj_seg, hg_seg⟩
  by_cases hj : isHold j
  · left; intro s hs
    rw [show p.z s = traj.z s from rfl,
      show p.z (t' j.castSucc) = traj.z (t' j.castSucc) from rfl, htraj_seg j s hs,
      htraj_seg j _ ⟨le_rfl, ht'_mono (Fin.castSucc_le_succ j)⟩, ite_eq_left hj, ite_eq_left hj]
  · right; intro s hs
    rw [show p.z s = traj.z s from rfl,
      show p.z (t' j.castSucc) = traj.z (t' j.castSucc) from rfl, htraj_seg j s hs,
      htraj_seg j _ ⟨le_rfl, ht'_mono (Fin.castSucc_le_succ j)⟩, ite_eq_right hj, ite_eq_right hj]
    ring

private lemma ssg_uniform_subdiv {R K : ℕ} {T : ℝ} (hR_pos : 0 < R) (hK_pos : 0 < K)
    (uEmb : Fin (R + 1) ↪o ℝ) (hu0 : uEmb 0 = 0) (huR : uEmb (Fin.last R) = T) :
    ∃ blk : Fin (R * K + 1) → ℝ,
      blk 0 = 0 ∧ blk (Fin.last (R * K)) = T ∧ StrictMono blk ∧
      (∀ idx : Fin (R * K + 1), blk idx ∈ Set.Icc 0 T) ∧
      (∀ m0 : Fin (R * K),
        let r : Fin R := ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact m0.2)⟩
        blk m0.succ - blk m0.castSucc ≤ T / (K : ℝ) ∧
        uEmb r.castSucc ≤ blk m0.castSucc ∧ blk m0.succ ≤ uEmb r.succ) := by
  have hKR_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
  let blk : Fin (R * K + 1) → ℝ := fun idx =>
    if h : idx.1 < R * K then
      let r : Fin R := ⟨idx.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact h)⟩
      uEmb r.castSucc + ((idx.1 % K : ℕ) : ℝ) * ((uEmb r.succ - uEmb r.castSucc) / (K : ℝ))
    else T
  have hblk0 : blk 0 = 0 := by
    have h0 : (0 : Fin (R * K + 1)).1 < R * K := Nat.mul_pos hR_pos hK_pos
    dsimp only [blk]; rw [dite_eq_left h0]
    simp [Nat.zero_div, Nat.zero_mod, hu0]
  have hblk_last : blk (Fin.last (R * K)) = T := by
    dsimp only [blk]; rw [Fin.val_last, dite_eq_right (Nat.lt_irrefl _)]
  have hblk_step : ∀ m0 : Fin (R * K),
      let r : Fin R := ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact m0.2)⟩
      blk m0.succ - blk m0.castSucc = (uEmb r.succ - uEmb r.castSucc) / (K : ℝ) ∧
      uEmb r.castSucc ≤ blk m0.castSucc ∧ blk m0.succ ≤ uEmb r.succ := fun m0 => by
    let r : Fin R := ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact m0.2)⟩
    have hr_lt : r.1 < R := r.2
    have hrem_lt : m0.1 % K < K := Nat.mod_lt m0.1 hK_pos
    have hdiv_eq : K * r.1 + m0.1 % K = m0.1 := Nat.div_add_mod m0.1 K
    have hu_lt : uEmb r.castSucc < uEmb r.succ := uEmb.strictMono Fin.castSucc_lt_succ
    have hΔ_pos : 0 < (uEmb r.succ - uEmb r.castSucc) / (K : ℝ) :=
      div_pos (sub_pos.mpr hu_lt) hKR_pos
    have hc_val : blk m0.castSucc =
        uEmb r.castSucc + ((m0.1 % K : ℕ) : ℝ) * ((uEmb r.succ - uEmb r.castSucc) / (K : ℝ)) := by
      dsimp only [blk]; rw [Fin.val_castSucc, dite_eq_left m0.2]
    have hlo : uEmb r.castSucc ≤ blk m0.castSucc := by
      rw [hc_val]; exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hΔ_pos.le)
    have hs_val : blk m0.succ =
        uEmb r.castSucc + (((m0.1 % K + 1 : ℕ) : ℝ) *
          ((uEmb r.succ - uEmb r.castSucc) / (K : ℝ))) := by
      rcases lt_or_eq_of_le (show m0.1 % K + 1 ≤ K by omega) with hlt_K | heq_K
      · have hm1_lt : m0.1 + 1 < R * K := by
          calc m0.1 + 1 < K * r.1 + K := by omega
            _ = (r.1 + 1) * K := by ring
            _ ≤ R * K := Nat.mul_le_mul_right K hr_lt
        have hdiv1 : (m0.1 + 1) / K = r.1 := by
          have h1 : m0.1 + 1 = (m0.1 % K + 1) + r.1 * K := by rw [mul_comm r.1 K]; omega
          rw [h1, Nat.add_mul_div_right _ _ hK_pos, Nat.div_eq_of_lt hlt_K, zero_add]
        have hmod1 : (m0.1 + 1) % K = m0.1 % K + 1 := by
          have h1 : m0.1 + 1 = (m0.1 % K + 1) + K * r.1 := by omega
          rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_K]
        dsimp only [blk]; rw [Fin.val_succ, dite_eq_left hm1_lt]
        have hr_eq : (⟨(m0.1 + 1) / K,
            Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact hm1_lt)⟩ : Fin R) = r :=
          Fin.ext hdiv1
        rw [hr_eq, hmod1]
      · have hm1_eq : m0.1 + 1 = (r.1 + 1) * K := by
          calc m0.1 + 1 = K * r.1 + (m0.1 % K + 1) := by omega
            _ = (r.1 + 1) * K := by rw [heq_K]; ring
        have hrhs : uEmb r.castSucc + (((m0.1 % K + 1 : ℕ) : ℝ) *
            ((uEmb r.succ - uEmb r.castSucc) / (K : ℝ))) = uEmb r.succ := by
          rw [heq_K, mul_div_cancel₀ _ hKR_pos.ne']; ring
        rw [hrhs]
        rcases lt_or_eq_of_le (show r.1 + 1 ≤ R by omega) with hr1_lt | hr1_eq
        · have hm1_lt : m0.1 + 1 < R * K := hm1_eq ▸ Nat.mul_lt_mul_of_pos_right hr1_lt hK_pos
          dsimp only [blk]; rw [Fin.val_succ, dite_eq_left hm1_lt]
          have hdiv1 : (m0.1 + 1) / K = r.1 + 1 := by rw [hm1_eq, Nat.mul_div_cancel _ hK_pos]
          have hmod1 : (m0.1 + 1) % K = 0 := by rw [hm1_eq, Nat.mul_mod_left]
          have hr_eq : (⟨(m0.1 + 1) / K,
              Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact hm1_lt)⟩ : Fin R) =
              ⟨r.1 + 1, hr1_lt⟩ := Fin.ext hdiv1
          rw [hr_eq, hmod1, Nat.cast_zero, zero_mul, add_zero]; rfl
        · have hm1_RK : m0.1 + 1 = R * K := by rw [hm1_eq, hr1_eq]
          dsimp only [blk]; rw [Fin.val_succ, hm1_RK, dite_eq_right (Nat.lt_irrefl _)]
          have hr_last : r.succ = Fin.last R :=
            Fin.ext (by rw [Fin.val_succ, Fin.val_last]; exact hr1_eq)
          rw [hr_last, huR]
    refine ⟨by rw [hs_val, hc_val]; push_cast; ring, hlo, ?_⟩
    rw [hs_val]
    have hle_K : ((m0.1 % K + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hrem_lt
    calc uEmb r.castSucc + ((m0.1 % K + 1 : ℕ) : ℝ) *
            ((uEmb r.succ - uEmb r.castSucc) / (K : ℝ))
        ≤ uEmb r.castSucc + (K : ℝ) * ((uEmb r.succ - uEmb r.castSucc) / (K : ℝ)) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hle_K hΔ_pos.le) _
      _ = uEmb r.succ := by rw [mul_div_cancel₀ _ hKR_pos.ne']; ring
  have hblk_lt : ∀ m0 : Fin (R * K), blk m0.castSucc < blk m0.succ := fun m0 => by
    let r : Fin R := ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact m0.2)⟩
    have h : blk m0.succ - blk m0.castSucc = (uEmb r.succ - uEmb r.castSucc) / (K : ℝ) :=
      (hblk_step m0).1
    have hu_lt : uEmb r.castSucc < uEmb r.succ := uEmb.strictMono Fin.castSucc_lt_succ
    have hpos : 0 < (uEmb r.succ - uEmb r.castSucc) / (K : ℝ) :=
      div_pos (sub_pos.mpr hu_lt) hKR_pos
    linarith
  have hblk_strict : StrictMono blk := ssg_strictMono_fin hblk_lt
  have hblk_mem : ∀ idx : Fin (R * K + 1), blk idx ∈ Set.Icc 0 T := fun idx =>
    ⟨hblk0 ▸ hblk_strict.monotone (Fin.zero_le idx),
     (hblk_strict.monotone (Fin.le_last idx)).trans_eq hblk_last⟩
  refine ⟨blk, hblk0, hblk_last, hblk_strict, hblk_mem, fun m0 => ?_⟩
  obtain ⟨hst, hlo, hhi⟩ := hblk_step m0
  let r : Fin R := ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact m0.2)⟩
  have h0_le : 0 ≤ uEmb r.castSucc := hu0 ▸ uEmb.monotone (Fin.zero_le _)
  have hle_T : uEmb r.succ ≤ T := (uEmb.monotone (Fin.le_last _)).trans_eq huR
  exact ⟨hst ▸ div_le_div_of_nonneg_right (by linarith) hKR_pos.le, hlo, hhi⟩

end Helpers

/-! ## Staged Bang-Bang Density (`prop:multi-structure`, `lem:bangbang`) -/

section BangBangDensity

private lemma ssg_exit_threshold_spec {G : Type*} {m : MultiSpeciesModel G}
    (traj : DepthTrajectory m.toDecompressionModel 0) (hT_pos : 0 < traj.horizon) :
    ∃ tExit ∈ Set.Icc 0 traj.horizon,
      (0 < tExit → m.zExit ≤ traj.z tExit) ∧
      ∀ s ∈ Set.Icc tExit traj.horizon, traj.z s = m.zDotMax * (traj.horizon - s) := by
  let T := traj.horizon
  let E : Set ℝ := {s ∈ Set.Icc 0 T | traj.z s < m.zExit}
  have hT_E : T ∈ E := ⟨⟨hT_pos.le, le_rfl⟩, by rw [traj.hz_end]; exact m.hzExit_pos⟩
  have hE_bdd : BddBelow E := ⟨0, fun _ hs => hs.1.1⟩
  let tExit := sInf E
  have htExit_mem : tExit ∈ Set.Icc 0 T :=
    ⟨le_csInf ⟨T, hT_E⟩ fun _ hs => hs.1.1, csInf_le hE_bdd hT_E⟩
  refine ⟨tExit, htExit_mem, fun ht_pos => ?_, ?_⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
      ((tendsto_order.1 (traj.z_continuousOn tExit htExit_mem).tendsto).2 m.zExit hlt))
    let y := max 0 (tExit - δ / 2)
    have hy_mem : y ∈ Set.Icc 0 T :=
      ⟨le_max_left _ _, max_le hT_pos.le (by linarith [htExit_mem.2])⟩
    have hy_lt : y < tExit := max_lt ht_pos (by linarith)
    have hy_dist : dist y tExit < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [le_max_right (0 : ℝ) (tExit - δ / 2)], by linarith⟩
    exact hy_lt.not_ge (csInf_le hE_bdd ⟨hy_mem, hδ hy_dist hy_mem⟩)
  · have hIoc : ∀ s ∈ Set.Ioc tExit T, traj.z s = m.zDotMax * (T - s) := fun s hs => by
      obtain ⟨u, hu_E, hu_lt⟩ := (csInf_lt_iff hE_bdd ⟨T, hT_E⟩).mp hs.1
      obtain ⟨haff, hhor⟩ := ms_exit_affine traj hu_E.1 hu_E.2
      have hzu : traj.z u = m.zDotMax * (T - u) := by
        have h1 : T - u = traj.z u / m.zDotMax := by dsimp only [T]; linarith
        exact ((div_eq_iff m.hzDotMax.ne').mp h1.symm).trans (mul_comm _ _)
      rw [haff s ⟨hu_lt.le, hs.2⟩, hzu]; ring
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · rcases eq_or_lt_of_le hs.2 with h_eq | hlt_T
      · rw [h_eq, traj.hz_end, sub_self, mul_zero]
      · let seq : ℕ → ℝ := fun n => min T (tExit + 1 / ((n : ℝ) + 1))
        have hseq_Ioc : ∀ n, seq n ∈ Set.Ioc tExit T := fun n =>
          ⟨lt_min hlt_T (lt_add_of_pos_right _ (by positivity)), min_le_left _ _⟩
        have hseq_Icc : ∀ n, seq n ∈ Set.Icc 0 T := fun n =>
          ⟨htExit_mem.1.trans (hseq_Ioc n).1.le, (hseq_Ioc n).2⟩
        have hseq_tend : Tendsto seq atTop (𝓝 tExit) := by
          have h1 : Tendsto (fun n : ℕ => tExit + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (tExit + 0)) :=
            tendsto_const_nhds.add
              (tendsto_const_nhds.div_atTop
                ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
          rw [add_zero] at h1
          have hmin := (tendsto_const_nhds (x := T)).min h1
          rwa [min_eq_right hlt_T.le] at hmin
        have hlim1 : Tendsto (fun n => traj.z (seq n)) atTop (𝓝 (traj.z tExit)) :=
          (traj.z_continuousOn tExit htExit_mem).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_tend
              (Eventually.of_forall hseq_Icc))
        have hlim2 : Tendsto (fun n => m.zDotMax * (T - seq n)) atTop
            (𝓝 (m.zDotMax * (T - tExit))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub hseq_tend)
        exact tendsto_nhds_unique hlim1 (hlim2.congr fun n => (hIoc (seq n) (hseq_Ioc n)).symm)
    · exact hIoc s ⟨hgt, hs.2⟩

/-- Staged `{0, -ż_max}` bang-bang approximation of any multi-species relaxed profile `q₀`
preserving horizon `q₀.horizon` within arbitrary `ε > 0` in risk (`prop:multi-structure`,
`lem:bangbang`). -/
theorem exists_segmented_near_relaxed_ms {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : MultiSpeciesModel G} (q₀ : MultiSpeciesRelaxedProfile m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : MultiSpeciesPureProfile m,
      MultiSpeciesIsSegmentedProfile q ∧
      q.horizon = q₀.horizon ∧
      |q.totalRisk - q₀.totalRisk| ≤ ε ∧
      (∀ {lam : ℝ}, 0 ≤ lam → |q.scalarCost lam - q₀.scalarCost lam| ≤ lam * ε) ∧
      ∀ᵐ t ∂volume.restrict (Set.Icc 0 q.horizon), deriv q.z t ∈ ({0, -m.zDotMax} : Set ℝ) := by
  classical
  obtain ⟨p, hp_tr, hp_R, _, Mg, tGas, htGas_mono, htGas_0, htGas_last, hGas_seg⟩ :=
    exists_piecewiseConstGas_near_relaxed q₀ (half_pos hε)
  have hp_hor : p.horizon = q₀.horizon := congrArg DepthTrajectory.horizon hp_tr
  let T := p.horizon
  rcases p.hhorizon.eq_or_lt with hT0 | hT_pos
  · have hp_seg : MultiSpeciesIsSegmentedProfile p :=
      (multiSpeciesIsSegmentedProfile_def p).mpr
        ⟨0, fun _ => 0, monotone_const, rfl, hT0, fun j => Fin.elim0 j⟩
    have hR : |p.totalRisk - q₀.totalRisk| ≤ ε := hp_R.trans (by linarith)
    refine ⟨p, hp_seg, hp_hor, hR, fun {lam} hlam => ?_, hp_seg.ae_deriv_mem_bangbang⟩
    rw [MultiSpeciesPureProfile.scalarCost_def, MultiSpeciesRelaxedProfile.scalarCost_def, hp_hor,
      show q₀.horizon + lam * p.totalRisk - (q₀.horizon + lam * q₀.totalRisk) =
        lam * (p.totalRisk - q₀.totalRisk) by ring, abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left hR hlam
  · choose gPiece hgPiece_feas hgPiece_eq using hGas_seg
    obtain ⟨tExit, htExit_mem, htExit_pre, htExit_post⟩ :=
      ssg_exit_threshold_spec p.toDepthTrajectory hT_pos
    let S_base : Finset ℝ := ({0, tExit, T} : Finset ℝ) ∪ Finset.univ.image tGas
    have h0_S : (0 : ℝ) ∈ S_base := Finset.mem_union_left _ (by simp)
    have hEx_S : tExit ∈ S_base := Finset.mem_union_left _ (by simp)
    have hT_S : T ∈ S_base := Finset.mem_union_left _ (by simp)
    have hS_sub : (↑S_base : Set ℝ) ⊆ Set.Icc 0 T := by
      intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h0T | himg
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h0T
        rcases h0T with rfl | rfl | rfl
        exacts [⟨le_rfl, hT_pos.le⟩, htExit_mem, ⟨hT_pos.le, le_rfl⟩]
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp himg
        exact ⟨htGas_0 ▸ htGas_mono (Fin.zero_le k),
          (htGas_mono (Fin.le_last k)).trans_eq htGas_last⟩
    have hcard_ge2 : 2 ≤ S_base.card := by
      have hsub2 : ({0, T} : Finset ℝ) ⊆ S_base := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl; exacts [h0_S, hT_S]
      exact (Finset.card_pair hT_pos.ne) ▸ Finset.card_le_card hsub2
    let R := S_base.card - 1
    have hR_pos : 0 < R := by omega
    have hcard_R : S_base.card = R + 1 := by omega
    let uEmb : Fin (R + 1) ↪o ℝ := S_base.orderEmbOfFin hcard_R
    have hu0 : uEmb 0 = 0 := by
      change (S_base.orderEmbOfFin hcard_R) ⟨0, Nat.succ_pos R⟩ = 0
      rw [Finset.orderEmbOfFin_zero]
      exact le_antisymm (Finset.min'_le _ _ h0_S) (hS_sub (S_base.min'_mem _)).1
    have huR : uEmb (Fin.last R) = T := by
      change (S_base.orderEmbOfFin hcard_R) ⟨R, Nat.lt_succ_self R⟩ = T
      rw [show (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) =
        ⟨(R + 1) - 1, Nat.sub_lt (Nat.succ_pos R) Nat.zero_lt_one⟩ from Fin.ext (by simp),
        Finset.orderEmbOfFin_last hcard_R (Nat.succ_pos R)]
      exact le_antisymm (hS_sub (S_base.max'_mem _)).2 (Finset.le_max' _ _ hT_S)
    have hnot_oo : ∀ (r : Fin R) (y : ℝ), y ∈ S_base →
        y ∉ Set.Ioo (uEmb r.castSucc) (uEmb r.succ) := fun r y hy hy_oo => by
      obtain ⟨k, rfl⟩ := ((S_base.range_orderEmbOfFin hcard_R).symm ▸
        Finset.mem_coe.mpr hy : y ∈ Set.range uEmb)
      have h1 := uEmb.lt_iff_lt.mp hy_oo.1; have h2 := uEmb.lt_iff_lt.mp hy_oo.2
      rw [Fin.lt_def, Fin.val_castSucc] at h1; rw [Fin.lt_def, Fin.val_succ] at h2; omega
    have hcoarse_gas : ∀ r : Fin R, ∃ g : G,
        (∀ s ∈ Set.Icc (uEmb r.castSucc) (uEmb r.succ), m.IsFeasibleGas (p.z s) g) ∧
        ∀ s ∈ Set.Ioo (uEmb r.castSucc) (uEmb r.succ), p.g s = g := fun r => by
      have hu_lt : uEmb r.castSucc < uEmb r.succ := uEmb.strictMono Fin.castSucc_lt_succ
      let mid := (uEmb r.castSucc + uEmb r.succ) / 2
      have hmid_oo : mid ∈ Set.Ioo (uEmb r.castSucc) (uEmb r.succ) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
      have hmid_0 : 0 ≤ mid := (hu0 ▸ uEmb.monotone (Fin.zero_le r.castSucc)).trans hmid_oo.1.le
      have hmid_T : mid < T :=
        hmid_oo.2.trans_le ((uEmb.monotone (Fin.le_last r.succ)).trans_eq huR)
      obtain ⟨jr, hjr_lo, hjr_hi⟩ :=
        fin_interval_of_mem (htGas_0.symm ▸ hmid_0) (htGas_last.symm ▸ hmid_T)
      have hlo : tGas jr.castSucc ≤ uEmb r.castSucc := by
        by_contra hgt; push Not at hgt
        exact hnot_oo r _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          ⟨hgt, hjr_lo.trans_lt hmid_oo.2⟩
      have hhi : uEmb r.succ ≤ tGas jr.succ := by
        by_contra hlt; push Not at hlt
        exact hnot_oo r _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
          ⟨hmid_oo.1.trans_le hjr_hi.le, hlt⟩
      exact ⟨gPiece jr,
        fun s hs => hgPiece_feas jr (hlo.trans_lt (hu_lt.trans_le hhi)) s
          ⟨hlo.trans hs.1, hs.2.trans hhi⟩,
        fun s hs => hgPiece_eq jr s ⟨hlo.trans_lt hs.1, hs.2.trans_le hhi⟩⟩
    choose gCoarse hgCoarse_feas hgCoarse_eq using hcoarse_gas
    obtain ⟨Lz, Lr, hLz_nn, hLr_nn, hLr, hLz⟩ := ms_runningPenalty_lipschitz_box m
    obtain ⟨Lpsi, hLpsi_nn, hLpsi⟩ := ms_psi_lipschitz_box m
    let C_L1 : ℝ := 2 * T * m.gamma * m.zDotMax * T
    let C_P : ℝ := kSumMS m * C_L1
    let C_pwm : ℝ := T * (Lz * (m.zDotMax * T) + Lr * C_P) + Lpsi * C_P
    have hCpwm_nn : 0 ≤ C_pwm := by
      have := m.hgamma; have := m.hzDotMax; have := kSumMS_nonneg m
      dsimp only [C_pwm, C_P, C_L1]; positivity
    let K : ℕ := Nat.ceil (C_pwm / (ε / 2)) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hKR_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hCpwm_div : C_pwm / (K : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hKR_pos]
      have h1 : C_pwm / (ε / 2) < (K : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
      exact ((div_lt_iff₀ (half_pos hε)).mp h1).le.trans_eq (mul_comm _ _)
    obtain ⟨blk, hblk0, hblk_last, hblk_strict, hblk_mem, hblk_spec⟩ :=
      ssg_uniform_subdiv hR_pos hK_pos uEmb hu0 huR
    let Nblk := R * K
    let M := 2 * Nblk
    have hj_half : ∀ {n : ℕ}, n < M → n / 2 < Nblk := fun {n} hn => Nat.div_lt_of_lt_mul hn
    let t' : Fin (M + 1) → ℝ := fun idx =>
      if h : idx.1 < M then
        let m0 : Fin Nblk := ⟨idx.1 / 2, hj_half h⟩
        if idx.1 % 2 = 0 then blk m0.castSucc
        else blk m0.succ - (p.z (blk m0.castSucc) - p.z (blk m0.succ)) / m.zDotMax
      else T
    let z' : Fin (M + 1) → ℝ := fun idx =>
      if h : idx.1 < M then
        let m0 : Fin Nblk := ⟨idx.1 / 2, hj_half h⟩
        p.z (blk m0.castSucc)
      else 0
    let isHold : Fin M → Prop := fun j => j.1 % 2 = 0
    let segGas : Fin M → G := fun j =>
      let m0 : Fin Nblk := ⟨j.1 / 2, hj_half j.2⟩
      gCoarse ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact m0.2)⟩
    have ht'0 : t' 0 = 0 := by
      have h0 : (0 : Fin (M + 1)).1 < M := Nat.mul_pos zero_lt_two (Nat.mul_pos hR_pos hK_pos)
      dsimp only [t']; rw [dite_eq_left h0]; simp [hblk0]
    have ht'M : t' (Fin.last M) = T := by
      dsimp only [t']; rw [Fin.val_last, dite_eq_right (Nat.lt_irrefl _)]
    have hz'0 : z' 0 = m.zStart := by
      have h0 : (0 : Fin (M + 1)).1 < M := Nat.mul_pos zero_lt_two (Nat.mul_pos hR_pos hK_pos)
      dsimp only [z']; rw [dite_eq_left h0]; simp [hblk0, p.hz_start]
    have hz'M : z' (Fin.last M) = 0 := by
      dsimp only [z']; rw [Fin.val_last, dite_eq_right (Nat.lt_irrefl _)]
    have hz'_range : ∀ k : Fin (M + 1), z' k ∈ Set.Icc 0 m.zMax := fun k => by
      dsimp only [z']; split_ifs with hk
      · exact p.hz_range _ (hblk_mem _)
      · exact ⟨le_rfl, m.hzMax⟩
    have hm0_bounds : ∀ m0 : Fin Nblk,
        p.z (blk m0.succ) ≤ p.z (blk m0.castSucc) ∧
        p.z (blk m0.castSucc) - p.z (blk m0.succ) ≤
          m.zDotMax * (blk m0.succ - blk m0.castSucc) := fun m0 => by
      have hm_le := (hblk_strict (Fin.castSucc_lt_succ (i := m0))).le
      have hanti := p.z_antitoneOn (hblk_mem m0.castSucc) (hblk_mem m0.succ) hm_le
      have hlip := p.z_lipschitzOnWith.dist_le_mul _ (hblk_mem m0.castSucc) _ (hblk_mem m0.succ)
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le,
        abs_of_nonneg (sub_nonneg.mpr hanti), abs_sub_comm (blk m0.castSucc) (blk m0.succ),
        abs_of_nonneg (sub_nonneg.mpr hm_le)] at hlip
      exact ⟨hanti, hlip⟩
    have hj_endpoints : ∀ j : Fin M,
        let m0 : Fin Nblk := ⟨j.1 / 2, hj_half j.2⟩
        (j.1 % 2 = 0 →
          t' j.castSucc = blk m0.castSucc ∧
          t' j.succ = blk m0.succ - (p.z (blk m0.castSucc) - p.z (blk m0.succ)) / m.zDotMax ∧
          z' j.castSucc = p.z (blk m0.castSucc) ∧ z' j.succ = p.z (blk m0.castSucc)) ∧
        (j.1 % 2 ≠ 0 →
          t' j.castSucc = blk m0.succ - (p.z (blk m0.castSucc) - p.z (blk m0.succ)) / m.zDotMax ∧
          t' j.succ = blk m0.succ ∧
          z' j.castSucc = p.z (blk m0.castSucc) ∧ z' j.succ = p.z (blk m0.succ)) := fun j => by
      let m0 : Fin Nblk := ⟨j.1 / 2, hj_half j.2⟩
      have hm0_val : m0.1 = j.1 / 2 := rfl
      refine ⟨fun heven => ?_, fun hodd => ?_⟩
      · have hj1_lt : j.1 + 1 < M := by dsimp only [M]; omega
        have hmeq : (⟨(j.1 + 1) / 2, hj_half hj1_lt⟩ : Fin Nblk) = m0 :=
          Fin.ext (by dsimp only [m0]; omega)
        refine ⟨by dsimp only [t']; rw [Fin.val_castSucc, dite_eq_left j.2, ite_eq_left heven],
          by dsimp only [t']; rw [Fin.val_succ, dite_eq_left hj1_lt, ite_eq_right (by omega), hmeq],
          by dsimp only [z']; rw [Fin.val_castSucc, dite_eq_left j.2],
          by dsimp only [z']; rw [Fin.val_succ, dite_eq_left hj1_lt, hmeq]⟩
      · have htc : t' j.castSucc =
            blk m0.succ - (p.z (blk m0.castSucc) - p.z (blk m0.succ)) / m.zDotMax := by
          dsimp only [t']; rw [Fin.val_castSucc, dite_eq_left j.2, ite_eq_right hodd]
        have hzc : z' j.castSucc = p.z (blk m0.castSucc) := by
          dsimp only [z']; rw [Fin.val_castSucc, dite_eq_left j.2]
        rcases lt_or_eq_of_le (show m0.1 + 1 ≤ Nblk from m0.2) with hm_lt | hm_eq
        · have hj1_lt : j.1 + 1 < M := by dsimp only [M, m0] at hm_lt ⊢; omega
          have hm1 : (j.1 + 1) % 2 = 0 := by omega
          have hmeq : (⟨(j.1 + 1) / 2, hj_half hj1_lt⟩ : Fin Nblk).castSucc = m0.succ :=
            Fin.ext (by rw [Fin.val_castSucc, Fin.val_succ]; dsimp only [m0]; omega)
          exact ⟨htc, by dsimp only [t']; rw [Fin.val_succ, dite_eq_left hj1_lt, ite_eq_left hm1,
            hmeq], hzc, by dsimp only [z']; rw [Fin.val_succ, dite_eq_left hj1_lt, hmeq]⟩
        · have hj1_eq : j.1 + 1 = M := by dsimp only [M]; omega
          have hm_last : m0.succ = Fin.last Nblk :=
            Fin.ext (by rw [Fin.val_succ, Fin.val_last]; exact hm_eq)
          exact ⟨htc, by dsimp only [t']; rw [Fin.val_succ, hj1_eq,
            dite_eq_right (Nat.lt_irrefl _), hm_last, hblk_last], hzc, by dsimp only [z']; rw [
            Fin.val_succ, hj1_eq, dite_eq_right (Nat.lt_irrefl _), hm_last, hblk_last, p.hz_end]⟩
    have ht'_mono : Monotone t' := ssg_monotone_fin fun j => by
      let m0 : Fin Nblk := ⟨j.1 / 2, hj_half j.2⟩
      obtain ⟨hanti, hlip⟩ := hm0_bounds m0
      by_cases hev : j.1 % 2 = 0
      · obtain ⟨htc, hts, _, _⟩ := (hj_endpoints j).1 hev
        rw [htc, hts]
        have hdiv : (p.z (blk m0.castSucc) - p.z (blk m0.succ)) / m.zDotMax ≤
            blk m0.succ - blk m0.castSucc :=
          (div_le_iff₀' m.hzDotMax).mpr hlip
        linarith
      · obtain ⟨htc, hts, _, _⟩ := (hj_endpoints j).2 hev
        rw [htc, hts]
        have hnn : 0 ≤ (p.z (blk m0.castSucc) - p.z (blk m0.succ)) / m.zDotMax :=
          div_nonneg (sub_nonneg.mpr hanti) m.hzDotMax.le
        linarith
    have hhold_spec : ∀ j : Fin M, isHold j → z' j.succ = z' j.castSucc ∧
        (t' j.castSucc < t' j.succ → m.zExit ≤ z' j.castSucc) := fun j hj => by
      let m0 : Fin Nblk := ⟨j.1 / 2, hj_half j.2⟩
      obtain ⟨htc, hts, hzc, hzs⟩ := (hj_endpoints j).1 hj
      refine ⟨by rw [hzs, hzc], fun hlt => ?_⟩
      rw [htc, hts] at hlt
      let r : Fin R := ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact m0.2)⟩
      obtain ⟨_, hr_lo, hr_hi⟩ := hblk_spec m0
      have hEx_ge : uEmb r.succ ≤ tExit := by
        by_contra hEx_lt; push Not at hEx_lt
        have hEx_le : tExit ≤ uEmb r.castSucc := by
          by_contra hgt; push Not at hgt
          exact hnot_oo r tExit hEx_S ⟨hgt, hEx_lt⟩
        have ha : blk m0.castSucc ∈ Set.Icc tExit T :=
          ⟨hEx_le.trans hr_lo, (hblk_mem m0.castSucc).2⟩
        have hb : blk m0.succ ∈ Set.Icc tExit T :=
          ⟨hEx_le.trans (hr_lo.trans (hblk_strict (Fin.castSucc_lt_succ (i := m0))).le),
           (hblk_mem m0.succ).2⟩
        have hdiff_z : p.z (blk m0.castSucc) - p.z (blk m0.succ) =
            m.zDotMax * (blk m0.succ - blk m0.castSucc) := by
          rw [htExit_post _ ha, htExit_post _ hb]; ring
        rw [hdiff_z, mul_div_cancel_left₀ _ m.hzDotMax.ne'] at hlt
        linarith
      have hb_lt : blk m0.castSucc < blk m0.succ := hblk_strict Fin.castSucc_lt_succ
      have htEx_pos : 0 < tExit := (hblk_mem m0.castSucc).1.trans_lt (hb_lt.trans_le
        (hr_hi.trans hEx_ge))
      rw [hzc]
      exact (htExit_pre htEx_pos).trans
        (p.z_antitoneOn (hblk_mem m0.castSucc) htExit_mem (hb_lt.le.trans (hr_hi.trans hEx_ge)))
    have htrans_spec : ∀ j : Fin M, ¬isHold j →
        z' j.castSucc - z' j.succ = m.zDotMax * (t' j.succ - t' j.castSucc) := fun j hj => by
      obtain ⟨htc, hts, hzc, hzs⟩ := (hj_endpoints j).2 hj
      rw [htc, hts, hzc, hzs]
      field_simp [m.hzDotMax.ne']; ring
    have hsegGas_feas : ∀ j : Fin M, t' j.castSucc < t' j.succ →
        ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), m.IsFeasibleGas
          (if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc))
          (segGas j) := fun j _ s hs => by
      let m0 : Fin Nblk := ⟨j.1 / 2, hj_half j.2⟩
      let r : Fin R := ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact m0.2)⟩
      obtain ⟨_, hr_lo, hr_hi⟩ := hblk_spec m0
      have hc_in : blk m0.castSucc ∈ Set.Icc (uEmb r.castSucc) (uEmb r.succ) :=
        ⟨hr_lo, (hblk_strict (Fin.castSucc_lt_succ (i := m0))).le.trans hr_hi⟩
      have hs_in : blk m0.succ ∈ Set.Icc (uEmb r.castSucc) (uEmb r.succ) :=
        ⟨hr_lo.trans (hblk_strict (Fin.castSucc_lt_succ (i := m0))).le, hr_hi⟩
      by_cases hj : isHold j
      · obtain ⟨_, _, hzc, _⟩ := (hj_endpoints j).1 hj
        rw [ite_eq_left hj, hzc]
        exact hgCoarse_feas r _ hc_in
      · obtain ⟨htc, hts, hzc, hzs⟩ := (hj_endpoints j).2 hj
        rw [ite_eq_right hj]
        have hd_end := htrans_spec j hj
        have hlo_z : z' j.succ ≤ z' j.castSucc - m.zDotMax * (s - t' j.castSucc) := by
          have h1 : m.zDotMax * (s - t' j.castSucc) ≤ m.zDotMax * (t' j.succ - t' j.castSucc) :=
            mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) m.hzDotMax.le
          linarith
        have hhi_z : z' j.castSucc - m.zDotMax * (s - t' j.castSucc) ≤ z' j.castSucc := by
          have h1 : 0 ≤ m.zDotMax * (s - t' j.castSucc) :=
            mul_nonneg m.hzDotMax.le (sub_nonneg.mpr hs.1)
          linarith
        rw [hzs] at hlo_z; rw [hzc] at hlo_z hhi_z ⊢
        exact isFeasibleGas_of_mem_Icc m.toDecompressionModel (hgCoarse_feas r _ hs_in)
          (hgCoarse_feas r _ hc_in) ⟨hlo_z, hhi_z⟩
    obtain ⟨q, hq_seg, hq_hor, hq_z_seg, hq_g_seg⟩ := ssg_staged_pwProfile hT_pos.le ht'_mono ht'0
      ht'M hz'0 hz'M hz'_range isHold hhold_spec htrans_spec segGas hsegGas_feas
    have hz_diff : ∀ s ∈ Set.Icc 0 T, |q.z s - p.z s| ≤ m.zDotMax * T / (K : ℝ) := fun s hs => by
      rcases eq_or_lt_of_le hs.2 with hsT | hs_lt
      · rw [hsT, show q.z T = 0 by dsimp only [T]; rw [← hq_hor]; exact q.hz_end,
          p.hz_end, sub_self, abs_zero]
        have := m.hzDotMax; positivity
      · obtain ⟨m0, hm0_lo, hm0_hi⟩ :=
          fin_interval_of_mem (hblk0.symm ▸ hs.1) (hblk_last.symm ▸ hs_lt)
        have hp_in : p.z s ∈ Set.Icc (p.z (blk m0.succ)) (p.z (blk m0.castSucc)) :=
          ⟨p.z_antitoneOn ⟨hs.1, hs_lt.le⟩ (hblk_mem m0.succ) hm0_hi.le,
           p.z_antitoneOn (hblk_mem m0.castSucc) ⟨hs.1, hs_lt.le⟩ hm0_lo⟩
        let j0 : Fin M := ⟨2 * m0.1, by dsimp only [M]; omega⟩
        let j1 : Fin M := ⟨2 * m0.1 + 1, by dsimp only [M]; omega⟩
        have hj0_m0 : (⟨j0.1 / 2, hj_half j0.2⟩ : Fin Nblk) = m0 := Fin.ext (by dsimp [j0]; omega)
        have hj1_m0 : (⟨j1.1 / 2, hj_half j1.2⟩ : Fin Nblk) = m0 := Fin.ext (by dsimp [j1]; omega)
        obtain ⟨htc0, hts0, _, _⟩ := (hj_endpoints j0).1 (by dsimp [j0]; omega)
        obtain ⟨htc1, hts1, _, _⟩ := (hj_endpoints j1).2 (by dsimp [j1]; omega)
        rw [hj0_m0] at htc0 hts0; rw [hj1_m0] at htc1 hts1
        have hq_in : q.z s ∈ Set.Icc (p.z (blk m0.succ)) (p.z (blk m0.castSucc)) := by
          have hq_hi : q.z s ≤ q.z (blk m0.castSucc) :=
            q.z_antitoneOn (hblk_mem m0.castSucc |> fun h => ⟨h.1, h.2.trans_eq hq_hor.symm⟩)
              ⟨hs.1, hs.2.trans_eq hq_hor.symm⟩ hm0_lo
          have hq_lo : q.z (blk m0.succ) ≤ q.z s :=
            q.z_antitoneOn ⟨hs.1, hs.2.trans_eq hq_hor.symm⟩
              (hblk_mem m0.succ |> fun h => ⟨h.1, h.2.trans_eq hq_hor.symm⟩) hm0_hi.le
          have hqc : q.z (blk m0.castSucc) = p.z (blk m0.castSucc) := by
            have h1 := hq_z_seg j0 (t' j0.castSucc) ⟨le_rfl, ht'_mono (Fin.castSucc_le_succ j0)⟩
            rw [ite_eq_left (show isHold j0 by dsimp [isHold, j0]; omega), htc0] at h1
            have hz0c := ((hj_endpoints j0).1 (by dsimp [j0]; omega)).2.2.1
            rw [hj0_m0] at hz0c; exact h1.trans hz0c
          have hqs : q.z (blk m0.succ) = p.z (blk m0.succ) := by
            have h1 := hq_z_seg j1 (t' j1.succ) ⟨ht'_mono (Fin.castSucc_le_succ j1), le_rfl⟩
            obtain ⟨_, _, _, hz1s⟩ := (hj_endpoints j1).2 (by dsimp [j1]; omega)
            rw [hj1_m0] at hz1s
            have hd1 := htrans_spec j1 (by dsimp [isHold, j1]; omega)
            rw [ite_eq_right (show ¬isHold j1 by dsimp [isHold, j1]; omega), hts1] at h1
            rw [hts1] at hd1; linarith
          exact ⟨hqs ▸ hq_lo, hq_hi.trans_eq hqc⟩
        have hwidth : p.z (blk m0.castSucc) - p.z (blk m0.succ) ≤ m.zDotMax * T / (K : ℝ) :=
          (hm0_bounds m0).2.trans ((mul_le_mul_of_nonneg_left (hblk_spec m0).1
            m.hzDotMax.le).trans_eq (mul_div_assoc _ _ _).symm)
        exact abs_le.mpr ⟨by linarith [hp_in.2, hq_in.1], by linarith [hq_in.2, hp_in.1]⟩
    have hg_ae : ∀ᵐ s ∂volume.restrict (Set.Icc 0 T), q.g s = p.g s := by
      let knots : Finset ℝ := (Finset.univ.image t') ∪ (Finset.univ.image uEmb)
      have hno_k : ∀ᵐ s : ℝ, s ∉ knots := by
        rw [ae_iff]
        exact (knots.finite_toSet.subset fun _ h => not_not.mp h).measure_zero volume
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hno_k] with s hs_not hs
      have hs_ltT : s < T := lt_of_le_of_ne hs.2 fun h => hs_not (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨Fin.last M, Finset.mem_univ _, ht'M.trans h.symm⟩))
      obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht'0.symm ▸ hs.1) (ht'M.symm ▸ hs_ltT)
      have hj_lo' : t' j.castSucc < s := lt_of_le_of_ne hj_lo fun h =>
        hs_not (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, h⟩))
      have hqg := hq_g_seg j s ⟨hj_lo', hj_hi⟩
      let m0 : Fin Nblk := ⟨j.1 / 2, hj_half j.2⟩
      let r : Fin R := ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by rw [mul_comm K R]; exact m0.2)⟩
      obtain ⟨_, hr_lo, hr_hi⟩ := hblk_spec m0
      have hs_blk : s ∈ Set.Icc (blk m0.castSucc) (blk m0.succ) := by
        by_cases hev : j.1 % 2 = 0
        · obtain ⟨htc, hts, _, _⟩ := (hj_endpoints j).1 hev
          have hnn : 0 ≤ (p.z (blk m0.castSucc) - p.z (blk m0.succ)) / m.zDotMax :=
            div_nonneg (sub_nonneg.mpr (hm0_bounds m0).1) m.hzDotMax.le
          exact ⟨htc ▸ hj_lo, hj_hi.le.trans (hts ▸ sub_le_self _ hnn)⟩
        · obtain ⟨htc, hts, _, _⟩ := (hj_endpoints j).2 hev
          have hdiv : (p.z (blk m0.castSucc) - p.z (blk m0.succ)) / m.zDotMax ≤
              blk m0.succ - blk m0.castSucc := (div_le_iff₀' m.hzDotMax).mpr (hm0_bounds m0).2
          exact ⟨(by linarith : blk m0.castSucc ≤ t' j.castSucc).trans hj_lo, hts ▸ hj_hi.le⟩
      have hs_r_Icc : s ∈ Set.Icc (uEmb r.castSucc) (uEmb r.succ) :=
        ⟨hr_lo.trans hs_blk.1, hs_blk.2.trans hr_hi⟩
      have hs_r_Ioo : s ∈ Set.Ioo (uEmb r.castSucc) (uEmb r.succ) :=
        ⟨lt_of_le_of_ne hs_r_Icc.1 fun h => hs_not (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r.castSucc, Finset.mem_univ _, h⟩)),
         lt_of_le_of_ne hs_r_Icc.2 fun h => hs_not (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨r.succ, Finset.mem_univ _, h.symm⟩))⟩
      exact hqg.trans (hgCoarse_eq r s hs_r_Ioo).symm
    have hL1_sum : ∑ sp : InertSpecies, ∫ u in (0 : ℝ)..T,
        |q.drivingInput sp u - p.drivingInput sp u| ≤ C_L1 / (K : ℝ) := by
      have hsp_int : ∀ sp : InertSpecies,
          ∫ u in (0 : ℝ)..T, |q.drivingInput sp u - p.drivingInput sp u| ≤
            T * (m.gamma * (m.zDotMax * T / (K : ℝ))) := fun sp => by
        have hqi : IntervalIntegrable (q.drivingInput sp) volume 0 T := by
          dsimp only [T]; rw [← hq_hor]; exact q.drivingInput_intervalIntegrable sp
        have hint : IntervalIntegrable
            (fun u => |q.drivingInput sp u - p.drivingInput sp u|) volume 0 T :=
          (hqi.sub (p.drivingInput_intervalIntegrable sp)).abs
        refine (intervalIntegral.integral_mono_ae_restrict hT_pos.le hint
          intervalIntegrable_const ?_).trans_eq
          (by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero])
        filter_upwards [hg_ae, ae_restrict_mem measurableSet_Icc] with u hgu hu
        rw [MultiSpeciesPureProfile.drivingInput_def, MultiSpeciesPureProfile.drivingInput_def, hgu]
        exact (m.inspiredSpecies_lip sp (p.g u) (q.z u) (p.z u)).trans
          (mul_le_mul_of_nonneg_left (hz_diff u hu) m.hgamma.le)
      rw [sum_inertSpecies]
      exact (add_le_add (hsp_int .n2) (hsp_int .he)).trans_eq (by dsimp only [C_L1]; ring)
    have hP_diff : ∀ t ∈ Set.Icc 0 T,
        ∑ i : Fin m.n, |q.tissueState t i - p.tissueState t i| ≤ C_P / (K : ℝ) := fun t ht => by
      rw [MultiSpeciesPureProfile.tissueState_def, MultiSpeciesPureProfile.tissueState_def,
        MultiSpeciesPureProfile.speciesState_def, MultiSpeciesPureProfile.speciesState_def]
      exact (ms_tissueState_l1_le_L1 m ht
        (fun sp => by dsimp only [T]; rw [← hq_hor]; exact q.drivingInput_intervalIntegrable sp)
        p.drivingInput_intervalIntegrable).trans
        ((mul_le_mul_of_nonneg_left hL1_sum (kSumMS_nonneg m)).trans_eq (mul_div_assoc _ _ _).symm)
    have hqp_R : |q.totalRisk - p.totalRisk| ≤ ε / 2 := by
      rw [MultiSpeciesPureProfile.totalRisk_def, MultiSpeciesPureProfile.totalRisk_def, hq_hor]
      have hd := ms_risk_diff_le_of_sup_dist m hT_pos.le hLz_nn hLr_nn hLpsi_nn hLz hLr hLpsi
        (fun s hs => q.hz_range s ⟨hs.1, hs.2.trans_eq hq_hor.symm⟩) (fun s hs => p.hz_range s hs)
        (fun s hs => q.tissueState_mem_reachableBoxMS ⟨hs.1, hs.2.trans_eq hq_hor.symm⟩)
        (fun s hs => p.tissueState_mem_reachableBoxMS hs)
        (by rw [← hq_hor]; exact q.runningPenalty_intervalIntegrable)
        p.runningPenalty_intervalIntegrable hz_diff hP_diff
      exact (hd.trans_eq (by dsimp only [C_pwm]; ring)).trans hCpwm_div
    have hq_R : |q.totalRisk - q₀.totalRisk| ≤ ε :=
      (abs_sub_le q.totalRisk p.totalRisk q₀.totalRisk).trans (by linarith [hqp_R, hp_R])
    have hq_hor0 : q.horizon = q₀.horizon := hq_hor.trans hp_hor
    refine ⟨q, hq_seg, hq_hor0, hq_R, fun {lam} hlam => ?_, hq_seg.ae_deriv_mem_bangbang⟩
    rw [MultiSpeciesPureProfile.scalarCost_def, MultiSpeciesRelaxedProfile.scalarCost_def, hq_hor0,
      show q₀.horizon + lam * q.totalRisk - (q₀.horizon + lam * q₀.totalRisk) =
        lam * (q.totalRisk - q₀.totalRisk) by ring, abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left hq_R hlam

/-- **Multi-species staged bang-bang density (`prop:multi-structure`, `lem:bangbang`)**:
finite segmented `{0, -ż_max}` pure profiles are dense in cost across both the pure and relaxed
multi-species classes, and achieve `ε`-optimality for `(P_λ)` for every `0 ≤ λ` and `ε > 0`. -/
theorem multiSpecies_bangbang_staged_density {G : Type*} [Finite G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : MultiSpeciesModel G) :
    (∀ (p : MultiSpeciesPureProfile m) {lam ε : ℝ}, 0 ≤ lam → 0 < ε →
      ∃ q : MultiSpeciesPureProfile m,
        MultiSpeciesIsSegmentedProfile q ∧ q.horizon = p.horizon ∧
        |q.totalRisk - p.totalRisk| ≤ ε ∧
        |q.scalarCost lam - p.scalarCost lam| ≤ lam * ε ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc 0 q.horizon), deriv q.z t ∈ ({0, -m.zDotMax} : Set ℝ)) ∧
    (∀ {lam ε : ℝ}, 0 ≤ lam → 0 < ε →
      ∃ q : MultiSpeciesPureProfile m,
        MultiSpeciesIsSegmentedProfile q ∧
        (∀ᵐ t ∂volume.restrict (Set.Icc 0 q.horizon), deriv q.z t ∈ ({0, -m.zDotMax} : Set ℝ)) ∧
        q.scalarCost lam ≤
          sInf {v : ℝ | ∃ r : MultiSpeciesPureProfile m, r.scalarCost lam = v} + ε) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  refine ⟨fun p {lam ε} hlam hε => ?_, fun {lam ε} hlam hε => ?_⟩
  · obtain ⟨q, hq_seg, hq_hor, hq_R, hq_J, hq_bb⟩ :=
      exists_segmented_near_relaxed_ms p.toRelaxed hε
    rw [p.toRelaxed_horizon] at hq_hor
    rw [p.toRelaxed_totalRisk] at hq_R
    have hJ := hq_J hlam
    rw [p.toRelaxed_scalarCost] at hJ
    exact ⟨q, hq_seg, hq_hor, hq_R, hJ, hq_bb⟩
  · let p0 : MultiSpeciesPureProfile m := ⟨noHoldProfile m.toDecompressionModel⟩
    have hbdd : BddBelow {v : ℝ | ∃ r : MultiSpeciesPureProfile m, r.scalarCost lam = v} :=
      ⟨0, fun _ ⟨r, hr⟩ => hr ▸ r.hhorizon.trans (r.horizon_le_scalarCost hlam)⟩
    obtain ⟨v, ⟨r, hrv⟩, hr_lt⟩ := (csInf_lt_iff hbdd ⟨p0.scalarCost lam, p0, rfl⟩).mp
      (lt_add_of_pos_right _ (half_pos hε))
    subst hrv
    let δ := ε / (2 * (lam + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨q, hq_seg, _, _, hq_J, hq_bb⟩ := exists_segmented_near_relaxed_ms r.toRelaxed hδ
    have hJ := (abs_le.mp (hq_J hlam)).2
    rw [r.toRelaxed_scalarCost] at hJ
    have hlam_δ : lam * δ ≤ ε / 2 := by
      dsimp only [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    exact ⟨q, hq_seg, hq_bb, by linarith⟩

end BangBangDensity

/-! ## Finite Cell-Respecting Stop Grids (`prop:multi-structure`, `lem:grid`) -/

section FiniteStopGrid

private noncomputable def ssgStopGridBase {G : Type*} (m : DecompressionModel G) [Fintype G]
    (δ : ℝ) : Finset ℝ :=
  let K : ℕ := Nat.ceil (m.zMax / δ) + 1
  (({0, m.zExit, m.zStart} : Finset ℝ) ∪ Finset.univ.image m.feasibilityPartition.endpoints) ∪
    (Finset.range (K + 1)).image fun j : ℕ => (j : ℝ) * (m.zMax / (K : ℝ))

private lemma ssgStopGridBase_mem_Icc {G : Type*} [Fintype G] {m : DecompressionModel G} {δ : ℝ} :
    (↑(ssgStopGridBase m δ) : Set ℝ) ⊆ Set.Icc 0 m.zMax := by
  intro z hz
  simp only [ssgStopGridBase, Finset.mem_coe, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range] at hz
  rcases hz with ((rfl | rfl | rfl) | ⟨j, rfl⟩) | ⟨j, hj, rfl⟩
  · exact ⟨le_rfl, m.hzMax⟩
  · exact ⟨m.hzExit_pos.le, m.hzExit_le⟩
  · exact m.hzStart
  · exact ⟨m.feasibilityPartition.hzero ▸ m.feasibilityPartition.hmono.monotone (Fin.zero_le j),
      m.feasibilityPartition.hzMax ▸ m.feasibilityPartition.hmono.monotone (Fin.le_last j)⟩
  · have hK : (0 : ℝ) < ((Nat.ceil (m.zMax / δ) + 1 : ℕ) : ℝ) := by positivity
    have hΔ : 0 ≤ m.zMax / ((Nat.ceil (m.zMax / δ) + 1 : ℕ) : ℝ) := div_nonneg m.hzMax hK.le
    exact ⟨mul_nonneg (Nat.cast_nonneg _) hΔ, (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.lt_succ_iff.mp hj : (j : ℝ) ≤ (Nat.ceil (m.zMax / δ) + 1 : ℕ))
      hΔ).trans_eq (mul_div_cancel₀ _ hK.ne')⟩

private noncomputable def ssgCellWitness {G : Type*} (m : DecompressionModel G) [Fintype G]
    (δ : ℝ) (k : Fin m.feasibilityPartition.numCells) : ℝ :=
  let P := m.feasibilityPartition
  let U := (ssgStopGridBase m δ).filter fun g => P.endpoints k.castSucc < g
  have hU : U.Nonempty := ⟨P.endpoints k.succ, Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))), P.hmono Fin.castSucc_lt_succ⟩⟩
  (P.endpoints k.castSucc + min (U.min' hU) (P.endpoints k.castSucc + δ)) / 2

private noncomputable def ssgStopGrid {G : Type*} (m : DecompressionModel G) [Fintype G]
    (δ : ℝ) : Finset ℝ :=
  ssgStopGridBase m δ ∪ Finset.univ.image (ssgCellWitness m δ)

private lemma ssgCellWitness_spec {G : Type*} [Fintype G] (m : DecompressionModel G) {δ : ℝ}
    (hδ : 0 < δ) (k : Fin m.feasibilityPartition.numCells) :
    let P := m.feasibilityPartition
    ssgCellWitness m δ k ∈ Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ) ∧
      ssgCellWitness m δ k < P.endpoints k.castSucc + δ ∧
      ∀ g ∈ ssgStopGridBase m δ, P.endpoints k.castSucc < g → ssgCellWitness m δ k < g := by
  intro P; dsimp only [ssgCellWitness]
  let U := (ssgStopGridBase m δ).filter fun g => P.endpoints k.castSucc < g
  have hU : U.Nonempty := ⟨P.endpoints k.succ, Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))), P.hmono Fin.castSucc_lt_succ⟩⟩
  have hmin_gt : P.endpoints k.castSucc < U.min' hU := (Finset.mem_filter.mp (U.min'_mem hU)).2
  have hmin_le : U.min' hU ≤ P.endpoints k.succ := Finset.min'_le U _ (Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ _))), P.hmono Fin.castSucc_lt_succ⟩)
  have hlt1 := lt_min hmin_gt (by linarith : P.endpoints k.castSucc < P.endpoints k.castSucc + δ)
  refine ⟨⟨by linarith, by linarith [min_le_left (U.min' hU) (P.endpoints k.castSucc + δ)]⟩,
    by linarith [min_le_right (U.min' hU) (P.endpoints k.castSucc + δ)], fun g hg hgt => ?_⟩
  linarith [Finset.min'_le U g (Finset.mem_filter.mpr ⟨hg, hgt⟩),
    min_le_left (U.min' hU) (P.endpoints k.castSucc + δ)]

private lemma ssgStopGrid_spec {G : Type*} [Fintype G] (m : DecompressionModel G) {δ : ℝ}
    (hδ : 0 < δ) :
    (↑(ssgStopGrid m δ) : Set ℝ) ⊆ Set.Icc 0 m.zMax ∧
      (0 : ℝ) ∈ ssgStopGrid m δ ∧ m.zExit ∈ ssgStopGrid m δ ∧ m.zStart ∈ ssgStopGrid m δ ∧
      ∀ j : Fin (m.feasibilityPartition.numCells + 1),
        m.feasibilityPartition.endpoints j ∈ ssgStopGrid m δ := by
  let P := m.feasibilityPartition
  refine ⟨fun z hz => ?_, by simp [ssgStopGrid, ssgStopGridBase],
    by simp [ssgStopGrid, ssgStopGridBase], by simp [ssgStopGrid, ssgStopGridBase],
    fun j => by simp [ssgStopGrid, ssgStopGridBase]⟩
  rcases Finset.mem_union.mp (Finset.mem_coe.mp hz) with hz0 | hzw
  · exact ssgStopGridBase_mem_Icc hz0
  · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hzw; have hw := (ssgCellWitness_spec m hδ k).1
    exact ⟨(P.hzero ▸ P.hmono.monotone (Fin.zero_le k.castSucc)).trans hw.1.le,
      hw.2.le.trans (P.hzMax ▸ P.hmono.monotone (Fin.le_last k.succ))⟩

private noncomputable def ssgMaxLeOrZero (Z : Finset ℝ) (z : ℝ) : ℝ :=
  let F := Z.filter (· ≤ z); if h : F.Nonempty then F.max' h else 0

private lemma ssgMaxLeOrZero_spec {Z : Finset ℝ} (h0 : (0 : ℝ) ∈ Z) {z : ℝ} (hz : 0 ≤ z) :
    ssgMaxLeOrZero Z z ∈ Z ∧ ssgMaxLeOrZero Z z ≤ z ∧
      ∀ g ∈ Z, g ≤ z → g ≤ ssgMaxLeOrZero Z z := by
  classical
  let F := Z.filter (· ≤ z); have hF : F.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, hz⟩⟩
  dsimp only [ssgMaxLeOrZero]; split_ifs with h
  · have hm := Finset.mem_filter.mp (F.max'_mem h)
    exact ⟨hm.1, hm.2, fun g hg hgz => Finset.le_max' F g (Finset.mem_filter.mpr ⟨hg, hgz⟩)⟩
  · exact absurd hF h

private lemma ssg_mem_endpoints_or_Ioo {G : Type*} [Fintype G] (m : DecompressionModel G) {z : ℝ}
    (hz : z ∈ Set.Icc 0 m.zMax) :
    (∃ j : Fin (m.feasibilityPartition.numCells + 1), z = m.feasibilityPartition.endpoints j) ∨
      ∃ k : Fin m.feasibilityPartition.numCells,
        z ∈ Set.Ioo (m.feasibilityPartition.endpoints k.castSucc)
          (m.feasibilityPartition.endpoints k.succ) := by
  classical
  let P := m.feasibilityPartition
  let S := Finset.univ.filter fun j : Fin (P.numCells + 1) => P.endpoints j ≤ z
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, P.hzero.symm ▸ hz.1⟩⟩
  let j := S.max' hS; have hj_le : P.endpoints j ≤ z := (Finset.mem_filter.mp (S.max'_mem hS)).2
  rcases eq_or_lt_of_le hj_le with hjeq | hjlt
  · exact Or.inl ⟨j, hjeq.symm⟩
  · have hj_lt : j.1 < P.numCells := by
      by_contra hge
      have hjlast : j = Fin.last P.numCells := Fin.ext (by have := j.2; rw [Fin.val_last]; omega)
      linarith [P.hzMax ▸ hjlast ▸ hjlt, hz.2]
    refine Or.inr ⟨⟨j.1, hj_lt⟩, hjlt, ?_⟩; by_contra hle
    have hmax := Finset.le_max' S ⟨j.1 + 1, by omega⟩
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hle⟩)
    rw [Fin.le_def] at hmax; change j.1 + 1 ≤ j.1 at hmax; omega

private lemma ssg_Ioo_cell_unique {G : Type*} [Fintype G] {m : DecompressionModel G} {z : ℝ}
    {k₁ k₂ : Fin m.feasibilityPartition.numCells}
    (h1 : z ∈ Set.Ioo (m.feasibilityPartition.endpoints k₁.castSucc)
      (m.feasibilityPartition.endpoints k₁.succ))
    (h2 : z ∈ Set.Ioo (m.feasibilityPartition.endpoints k₂.castSucc)
      (m.feasibilityPartition.endpoints k₂.succ)) : k₁ = k₂ := by
  let P := m.feasibilityPartition; by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have := P.hmono.monotone (Fin.le_def.mpr hlt : k₁.succ ≤ k₂.castSucc); linarith [h1.2, h2.1]
  · have := P.hmono.monotone (Fin.le_def.mpr hgt : k₂.succ ≤ k₁.castSucc); linarith [h1.1, h2.2]

private noncomputable def ssgCellSnap {G : Type*} (m : DecompressionModel G) [Fintype G]
    (δ z : ℝ) : ℝ :=
  let P := m.feasibilityPartition; let gf := ssgMaxLeOrZero (ssgStopGrid m δ) z
  if h : ∃ k : Fin P.numCells, z ∈ Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ) then
    max gf (ssgCellWitness m δ h.choose)
  else gf

private lemma ssgCellSnap_props {G : Type*} [Fintype G] (m : DecompressionModel G) {δ : ℝ}
    (hδ : 0 < δ) :
    (∀ z ∈ Set.Icc 0 m.zMax, ssgCellSnap m δ z ∈ ssgStopGrid m δ ∧ |ssgCellSnap m δ z - z| ≤ δ ∧
      (∀ g : G, m.IsFeasibleGas (ssgCellSnap m δ z) g ↔ m.IsFeasibleGas z g) ∧
      (z = 0 → ssgCellSnap m δ z = 0) ∧ (z = m.zStart → ssgCellSnap m δ z = m.zStart) ∧
      (m.zExit ≤ z → m.zExit ≤ ssgCellSnap m δ z)) ∧
    MonotoneOn (ssgCellSnap m δ) (Set.Icc 0 m.zMax) := by
  classical
  let P := m.feasibilityPartition; let Z := ssgStopGrid m δ; have hZ := ssgStopGrid_spec m hδ
  have hcell : ∀ {z : ℝ} (hz : z ∈ Set.Icc 0 m.zMax), ssgCellSnap m δ z ∈ Z ∧
      |ssgCellSnap m δ z - z| ≤ δ ∧
      (∀ g : G, m.IsFeasibleGas (ssgCellSnap m δ z) g ↔ m.IsFeasibleGas z g) ∧
      (z = 0 → ssgCellSnap m δ z = 0) ∧ (z = m.zStart → ssgCellSnap m δ z = m.zStart) ∧
      (m.zExit ≤ z → m.zExit ≤ ssgCellSnap m δ z) := fun {z} hz => by
    obtain ⟨hgf_mem, hgf_le, hgf_max⟩ := ssgMaxLeOrZero_spec hZ.2.1 hz.1
    dsimp only [ssgCellSnap]; split_ifs with hIoo
    · set k := hIoo.choose; have hk_spec := hIoo.choose_spec; have hw := ssgCellWitness_spec m hδ k
      have hw_mem : ssgCellWitness m δ k ∈ Z :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hmax_mem : max (ssgMaxLeOrZero Z z) (ssgCellWitness m δ k) ∈ Z := by
        rcases le_total (ssgMaxLeOrZero Z z) (ssgCellWitness m δ k) with h | h
        · rwa [max_eq_right h]
        · rwa [max_eq_left h]
      have hsnap_in : max (ssgMaxLeOrZero Z z) (ssgCellWitness m δ k) ∈
          Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ) :=
        ⟨lt_max_of_lt_right hw.1.1, max_lt (hgf_le.trans_lt hk_spec.2) hw.1.2⟩
      let K := Nat.ceil (m.zMax / δ) + 1; let Δ := m.zMax / (K : ℝ)
      have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.succ_pos _)
      have hΔ_pos : 0 < Δ := div_pos (m.hzExit_pos.trans_le m.hzExit_le) hK_pos
      have hΔ_lt : Δ < δ := (div_lt_iff₀ hK_pos).mpr <|
        ((div_lt_iff₀ hδ).mp ((Nat.le_ceil _).trans_lt
        (by exact_mod_cast Nat.lt_succ_self _))).trans_eq (mul_comm _ _)
      let r := Nat.floor (z / Δ)
      have hr_lt : r < K := (Nat.floor_lt (div_nonneg hz.1 hΔ_pos.le)).mpr ((div_lt_iff₀ hΔ_pos).mpr
        ((hk_spec.2.trans_le (P.hzMax ▸ P.hmono.monotone (Fin.le_last k.succ))).trans_eq
          (mul_div_cancel₀ m.zMax hK_pos.ne').symm))
      have hgf_ge_r : (r : ℝ) * Δ ≤ ssgMaxLeOrZero Z z := hgf_max _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_lt hr_lt), rfl⟩)))
        ((le_div_iff₀ hΔ_pos).mp (Nat.floor_le (div_nonneg hz.1 hΔ_pos.le)))
      have hz_sub_hr : z - (r : ℝ) * Δ < δ := by
        linarith [(div_lt_iff₀ hΔ_pos).mp (Nat.lt_floor_add_one (z / Δ))]
      refine ⟨hmax_mem, abs_le.mpr
          ⟨by linarith [le_max_left (ssgMaxLeOrZero Z z) (ssgCellWitness m δ k)],
           sub_le_iff_le_add.mpr (max_le (by linarith) (by linarith [hw.2.1, hk_spec.1]))⟩,
        fun g => P.hfeas_const k hsnap_in hk_spec g,
        fun hz0 => by linarith [hk_spec.1, P.hzero ▸ P.hmono.monotone (Fin.zero_le k.castSucc)],
        fun hzS => ?_, fun hEx => (hgf_max m.zExit hZ.2.2.1 hEx).trans (le_max_left _ _)⟩
      have hgf_S : ssgMaxLeOrZero Z z = m.zStart :=
        le_antisymm (hzS ▸ hgf_le) (hgf_max m.zStart hZ.2.2.2.1 (hzS ▸ le_rfl))
      have hw_lt_S := hw.2.2 m.zStart (by simp [ssgStopGridBase]) (hzS ▸ hk_spec.1)
      change max (ssgMaxLeOrZero Z z) (ssgCellWitness m δ k) = m.zStart
      rw [hgf_S]; exact max_eq_left hw_lt_S.le
    · obtain ⟨j, hj⟩ := (ssg_mem_endpoints_or_Ioo m hz).resolve_right hIoo
      rw [le_antisymm hgf_le (hgf_max z (hj ▸ hZ.2.2.2.2 j) le_rfl)]
      exact ⟨hj ▸ hZ.2.2.2.2 j, by simp [hδ.le], fun _ => Iff.rfl, id, id, id⟩
  refine ⟨fun z hz => hcell hz, fun z₁ hz₁ z₂ hz₂ h12 => ?_⟩
  rcases eq_or_lt_of_le h12 with rfl | hlt; · exact le_rfl
  have hgf_mono : ssgMaxLeOrZero Z z₁ ≤ ssgMaxLeOrZero Z z₂ :=
    (ssgMaxLeOrZero_spec hZ.2.1 hz₂.1).2.2 _
      (ssgMaxLeOrZero_spec hZ.2.1 hz₁.1).1 ((ssgMaxLeOrZero_spec hZ.2.1 hz₁.1).2.1.trans h12)
  have hgf_le_snap : ssgMaxLeOrZero Z z₂ ≤ ssgCellSnap m δ z₂ := by
    dsimp only [ssgCellSnap]; split_ifs; exacts [le_max_left _ _, le_rfl]
  by_cases h1 : ∃ k : Fin P.numCells, z₁ ∈ Set.Ioo (P.endpoints k.castSucc) (P.endpoints k.succ)
  · obtain ⟨k, hk1⟩ := h1
    have hs1 : ssgCellSnap m δ z₁ = max (ssgMaxLeOrZero Z z₁) (ssgCellWitness m δ k) := by
      dsimp only [ssgCellSnap]; split_ifs with h1''
      exacts [congrArg (max _)
        (congrArg (ssgCellWitness m δ) (ssg_Ioo_cell_unique h1''.choose_spec hk1)),
        absurd ⟨k, hk1⟩ h1'']
    rcases lt_or_ge z₂ (P.endpoints k.succ) with hz2_lt | hz2_ge
    · rw [hs1]; dsimp only [ssgCellSnap]; split_ifs with h2
      · rw [ssg_Ioo_cell_unique h2.choose_spec ⟨hk1.1.trans hlt, hz2_lt⟩]
        exact max_le_max hgf_mono le_rfl
      · exact absurd ⟨k, hk1.1.trans hlt, hz2_lt⟩ h2
    · have hsnap1_lt : ssgCellSnap m δ z₁ < P.endpoints k.succ := hs1 ▸ max_lt
        ((ssgMaxLeOrZero_spec hZ.2.1 hz₁.1).2.1.trans_lt hk1.2) (ssgCellWitness_spec m hδ k).1.2
      exact hsnap1_lt.le.trans (((ssgMaxLeOrZero_spec hZ.2.1 hz₂.1).2.2 (P.endpoints k.succ)
        (hZ.2.2.2.2 k.succ) hz2_ge).trans hgf_le_snap)
  · have hs1 : ssgCellSnap m δ z₁ = z₁ := by
      obtain ⟨j, hj⟩ := (ssg_mem_endpoints_or_Ioo m hz₁).resolve_right h1
      have hs1' : ssgCellSnap m δ z₁ = ssgMaxLeOrZero Z z₁ := by
        dsimp only [ssgCellSnap]; split_ifs with h1'; exacts [absurd h1' h1, rfl]
      exact hs1'.trans (le_antisymm (ssgMaxLeOrZero_spec hZ.2.1 hz₁.1).2.1
        ((ssgMaxLeOrZero_spec hZ.2.1 hz₁.1).2.2 z₁ (hj ▸ hZ.2.2.2.2 j) le_rfl))
    exact (hs1 ▸ (ssgMaxLeOrZero_spec hZ.2.1 hz₂.1).2.2 z₁ (hs1 ▸ (hcell hz₁).1) h12).trans
      hgf_le_snap

private lemma ssg_interval_overlap_l1_bound {T a b a' b' d B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hd : 0 ≤ d) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hda : |a' - a| ≤ d) (hdb : |b' - b| ≤ d) {diff : ℝ → ℝ}
    (hint : IntervalIntegrable diff volume 0 T) (hbdd : ∀ s ∈ Set.Icc a b, diff s ≤ B)
    (hov : ∀ s ∈ Set.Ioo a b ∩ Set.Ioo a' b', diff s ≤ C) :
    ∫ s in a..b, diff s ≤ 2 * B * d + (b - a) * C := by
  let u := min b (max a a'); let v := max u (min b b')
  have hau : a ≤ u := le_min hab (le_max_left _ _); have huv : u ≤ v := le_max_left _ _
  have hvb : v ≤ b := max_le (min_le_left _ _) (min_le_left _ _)
  have hint_sub : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → IntervalIntegrable diff volume x y :=
    fun hax hxy hyb => hint.mono_set (Set.uIcc_of_le (ha.trans (hab.trans hb)) ▸
      Set.uIcc_of_le hxy ▸ Set.Icc_subset_Icc (ha.trans hax) (hyb.trans hb))
  have h_int_bdd : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → ∫ s in x..y, diff s ≤ (y - x) * B :=
    fun hax hxy hyb => (intervalIntegral.integral_mono_on hxy (hint_sub hax hxy hyb)
      intervalIntegrable_const fun s hs => hbdd s ⟨hax.trans hs.1, hs.2.trans hyb⟩).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul])
  have h1 : ∫ s in a..u, diff s ≤ B * d := by
    have hlen : u - a ≤ d := (sub_le_sub_right (min_le_right b _) a).trans
      (sub_le_iff_le_add'.mpr (max_le (le_add_of_nonneg_right hd)
        (by linarith [(abs_le.mp hda).2])))
    exact (h_int_bdd le_rfl hau (huv.trans hvb)).trans
      ((mul_le_mul_of_nonneg_right hlen hB).trans_eq (mul_comm _ _))
  have h3 : ∫ s in v..b, diff s ≤ B * d := by
    have hlen : b - v ≤ d := (sub_le_sub_left (le_max_right u _) b).trans
      (by linarith [(abs_le.mp hdb).1, min_le_right b b', min_le_left b b',
        le_min (sub_le_self b hd) (by linarith [(abs_le.mp hdb).1] : b - d ≤ b')])
    exact (h_int_bdd (hau.trans huv) hvb le_rfl).trans
      ((mul_le_mul_of_nonneg_right hlen hB).trans_eq (mul_comm _ _))
  have h2 : ∫ s in u..v, diff s ≤ (b - a) * C := by
    rcases eq_or_lt_of_le huv with huv_eq | huv_lt
    · rw [huv_eq, intervalIntegral.integral_same]; exact mul_nonneg (sub_nonneg.mpr hab) hC
    · have hu_lt : u < min b b' := (lt_max_iff.mp huv_lt).resolve_left (lt_irrefl u)
      have hv_eq : v = min b b' := max_eq_right_of_lt hu_lt
      have hu_eq : u = max a a' := min_eq_right_of_lt (by
        have hlt_b : u < b := hu_lt.trans_le (min_le_left _ _)
        by_contra hle; exact absurd (min_eq_left (not_lt.mp hle) ▸ hlt_b) (lt_irrefl b))
      have hae : diff ≤ᵐ[volume.restrict (Set.Icc u v)] fun _ => C := by
        change ∀ᵐ s ∂volume.restrict (Set.Icc u v), diff s ≤ C
        have hno_u : ∀ᵐ s : ℝ, s ≠ u := by simp [ae_iff, measure_singleton]
        have hno_v : ∀ᵐ s : ℝ, s ≠ v := by simp [ae_iff, measure_singleton]
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hno_u, hno_v] with s hsu hsv hs
        have hsu' : u < s := lt_of_le_of_ne hs.1 hsu.symm
        have hsv' : s < v := lt_of_le_of_ne hs.2 hsv
        exact hov s ⟨⟨hau.trans_lt hsu', hsv'.trans_le hvb⟩,
          ⟨(le_max_right a a').trans_lt (hu_eq ▸ hsu'), hsv'.trans_le (hv_eq ▸ min_le_right _ _)⟩⟩
      refine (intervalIntegral.integral_mono_ae_restrict huv_lt.le (hint_sub hau huv hvb)
        intervalIntegrable_const hae).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by linarith) hC
  have hadd : ∫ s in a..b, diff s =
      (∫ s in a..u, diff s) + (∫ s in u..v, diff s) + ∫ s in v..b, diff s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl (hau.trans huv) hvb) (hint_sub (hau.trans huv) hvb le_rfl),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hint_sub le_rfl hau (huv.trans hvb)) (hint_sub hau huv hvb)]
  linarith

private lemma ssg_isClosed_feasibleGas {G : Type*} (m : DecompressionModel G) (g : G) :
    IsClosed {z : ℝ | m.IsFeasibleGas z g} := by
  have hpp : Continuous (m.ppO2 g) := continuous_const.mul
    ((continuous_const.add (continuous_const.mul continuous_id)).sub continuous_const)
  have hend : Continuous (m.endDepth g) := (((continuous_const.mul ((continuous_const.add
    (continuous_const.mul continuous_id)).sub continuous_const)).add continuous_const).sub
    continuous_const).div_const _
  let F : ℝ → ℝ := fun z => max (m.pMin - m.ppO2 g z)
    (max (m.ppO2 g z - m.pMax) (m.endDepth g z - m.endMax))
  have hF_c : Continuous F := (continuous_const.sub hpp).max ((hpp.sub continuous_const).max
    (hend.sub continuous_const))
  have hF_iff : ∀ z, m.IsFeasibleGas z g ↔ F z ≤ 0 := fun z => by
    change (m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax) ↔ F z ≤ 0
    simp only [F, max_le_iff, sub_nonpos]
  rw [show {z : ℝ | m.IsFeasibleGas z g} = {z : ℝ | F z ≤ 0} from Set.ext hF_iff]
  exact isClosed_le hF_c continuous_const

private lemma ssg_dense_ae_Icc {a b : ℝ} (hab : a < b) {S : Set ℝ} (hS : IsClosed S)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b))
    (hae : ∀ᵐ t ∂volume.restrict (Set.Icc a b), f t ∈ S) :
    ∀ t ∈ Set.Icc a b, f t ∈ S := fun t ht => by
  have hex : ∀ k : ℕ, ∃ u ∈ Set.Icc a b, |u - t| ≤ 1 / ((k : ℝ) + 1) ∧ f u ∈ S := fun k => by
    set δ : ℝ := 1 / ((k : ℝ) + 1); have hδ : 0 < δ := by positivity
    set lo := max a (t - δ); set hi := min b (t + δ)
    have hlt : lo < hi := max_lt (lt_min hab (by linarith [ht.1]))
      (lt_min (by linarith [ht.2]) (by linarith))
    have hsub : Set.Ioo lo hi ⊆ Set.Icc a b := fun _ hx =>
      ⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩
    have hpos : 0 < volume (Set.Ioo lo hi) := by rw [Real.volume_Ioo]; simp [hlt]
    have hnull : volume {s ∈ Set.Icc a b | f s ∉ S} = 0 := by
      have h1 := ae_iff.mp hae
      rwa [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm] at h1
    by_contra hnone; push Not at hnone
    have hle := measure_mono (μ := volume) (s := Set.Ioo lo hi) (t := {s ∈ Set.Icc a b | f s ∉ S})
      (fun s hs => ⟨hsub hs, hnone s (hsub hs) (abs_le.mpr ⟨by
        linarith [le_max_right a (t - δ), hs.1], by linarith [min_le_right b (t + δ), hs.2]⟩)⟩)
    exact hpos.not_ge (hle.trans hnull.le)
  choose u hu_mem hu_dist hu_S using hex
  have hu_tend : Tendsto u atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    exact ⟨K, fun n hn => by
      rw [Real.dist_eq]
      exact (hu_dist n).trans_lt (hK.trans_le' (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)))⟩
  exact hS.mem_of_tendsto ((hf t ht).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
      (Eventually.of_forall hu_mem)))
    (Eventually.of_forall hu_S)

/-- Cell-respecting finite stop-grid approximation of any multi-species segmented pure profile `p`,
preserving horizon `p.horizon` and bounding risk change by `ε` (`prop:multi-structure`,
`lem:grid`). -/
theorem exists_finite_stopGrid_near_segmented_ms {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : MultiSpeciesModel G} {p : MultiSpeciesPureProfile m}
    (hp : MultiSpeciesIsSegmentedProfile p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Zgrid : Finset ℝ) (q : MultiSpeciesPureProfile m),
      (↑Zgrid : Set ℝ) ⊆ Set.Icc 0 m.zMax ∧
      (∀ j : Fin (m.feasibilityPartition.numCells + 1),
        m.feasibilityPartition.endpoints j ∈ Zgrid) ∧
      m.zExit ∈ Zgrid ∧ MultiSpeciesIsGridStagedProfile Zgrid q ∧
      q.horizon = p.horizon ∧ |q.totalRisk - p.totalRisk| ≤ ε := by
  classical
  obtain ⟨M, t, ht_mono, ht0, htM, hseg⟩ := (multiSpeciesIsSegmentedProfile_def p).mp hp
  choose gSeg hgSeg using fun j => (hseg j).2
  have ht_mem : ∀ k : Fin (M + 1), t k ∈ Set.Icc 0 p.horizon := fun k =>
    ⟨ht0 ▸ ht_mono (Fin.zero_le k), (ht_mono (Fin.le_last k)).trans_eq htM⟩
  have hgSeg_feas : ∀ j : Fin M, t j.castSucc < t j.succ →
      ∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), m.IsFeasibleGas (p.z s) (gSeg j) :=
    fun j hlt s hs => by
      have hsub : Set.Icc (t j.castSucc) (t j.succ) ⊆ Set.Icc 0 p.horizon :=
        Set.Icc_subset_Icc (ht_mem j.castSucc).1 (ht_mem j.succ).2
      have hno_c : ∀ᵐ u : ℝ, u ≠ t j.castSucc := by simp [ae_iff, measure_singleton]
      have hno_s : ∀ᵐ u : ℝ, u ≠ t j.succ := by simp [ae_iff, measure_singleton]
      have hae : ∀ᵐ u ∂volume.restrict (Set.Icc (t j.castSucc) (t j.succ)),
          p.z u ∈ {z : ℝ | m.IsFeasibleGas z (gSeg j)} := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp p.hg_feas, hno_c, hno_s]
          with u hfeas huc hus hu
        have hu_oo : u ∈ Set.Ioo (t j.castSucc) (t j.succ) :=
          ⟨lt_of_le_of_ne hu.1 huc.symm, lt_of_le_of_ne hu.2 hus⟩
        rw [← hgSeg j u hu_oo]
        exact hfeas (hsub hu)
      exact ssg_dense_ae_Icc hlt (ssg_isClosed_feasibleGas m.toDecompressionModel (gSeg j))
        (p.z_continuousOn.mono hsub) hae s hs
  obtain ⟨Lz, Lr, hLz_nn, hLr_nn, hLr, hLz⟩ := ms_runningPenalty_lipschitz_box m
  obtain ⟨Lpsi, hLpsi_nn, hLpsi⟩ := ms_psi_lipschitz_box m
  let Qmax : ℝ := qMax m.toDecompressionModel
  have hQmax_nn : 0 ≤ Qmax := qMax_nonneg m.toDecompressionModel
  let C_sp : ℝ := 2 * (M : ℝ) * (Qmax / m.zDotMax) + p.horizon * (2 * m.gamma)
  let C_P : ℝ := kSumMS m * (2 * C_sp)
  let C_err : ℝ := p.horizon * (2 * Lz + Lr * C_P) + Lpsi * C_P
  have hCerr_nn : 0 ≤ C_err := by
    have := m.hgamma; have := m.hzDotMax; have := kSumMS_nonneg m; have := p.hhorizon
    dsimp only [C_err, C_P, C_sp]; positivity
  let δ : ℝ := ε / (C_err + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hCerr_δ : C_err * δ ≤ ε :=
    (mul_le_mul_of_nonneg_right (by linarith : C_err ≤ C_err + 1) hδ.le).trans_eq
      (by dsimp only [δ]; field_simp [show (C_err + 1 : ℝ) ≠ 0 by linarith])
  let Z := ssgStopGrid m.toDecompressionModel δ
  have hZ_spec := ssgStopGrid_spec m.toDecompressionModel hδ
  have hsnap := ssgCellSnap_props m.toDecompressionModel hδ
  let z' : Fin (M + 1) → ℝ := fun k => ssgCellSnap m.toDecompressionModel δ (p.z (t k))
  let isHold : Fin M → Prop := fun j => p.z (t j.succ) = p.z (t j.castSucc)
  let τ : Fin M → ℝ := fun j => if isHold j then t j.succ - t j.castSucc else 0
  let t' : Fin (M + 1) → ℝ := fun k =>
    (∑ j : Fin M, if j.1 < k.1 then τ j else 0) + (m.zStart - z' k) / m.zDotMax
  have hz'_range : ∀ k : Fin (M + 1), z' k ∈ Set.Icc 0 m.zMax := fun k =>
    hZ_spec.1 (hsnap.1 _ (p.hz_range _ (ht_mem k))).1
  have hz'_anti : Antitone z' := fun a b hab =>
    hsnap.2 (p.hz_range _ (ht_mem b)) (p.hz_range _ (ht_mem a))
      (p.z_antitoneOn (ht_mem a) (ht_mem b) (ht_mono hab))
  have hz'0 : z' 0 = m.zStart := by
    dsimp only [z']; rw [ht0, p.hz_start]; exact (hsnap.1 _ m.hzStart).2.2.2.2.1 rfl
  have hz'M : z' (Fin.last M) = 0 := by
    dsimp only [z']; rw [htM, p.hz_end]; exact (hsnap.1 _ ⟨le_rfl, m.hzMax⟩).2.2.2.1 rfl
  have ht'_step : ∀ j : Fin M,
      t' j.succ - t' j.castSucc = τ j + (z' j.castSucc - z' j.succ) / m.zDotMax := fun j => by
    dsimp only [t']; rw [Fin.val_succ, Fin.val_castSucc, ssg_prefix_sum_succ]; ring
  have ht_step : ∀ j : Fin M,
      t j.succ - t j.castSucc = τ j + (p.z (t j.castSucc) - p.z (t j.succ)) / m.zDotMax :=
    fun j => by
      dsimp only [τ, isHold]; rcases (hseg j).1 with hhold | htrans
      · have heq := hhold (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩
        rw [ite_eq_left_iff.mpr fun h => absurd heq h, heq, sub_self, zero_div, add_zero]
      · have heq := htrans (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩
        by_cases h0 : t j.succ = t j.castSucc
        · rw [h0]; simp
        · have hne : p.z (t j.succ) ≠ p.z (t j.castSucc) := by
            have hpos := mul_pos m.hzDotMax
              (sub_pos.mpr (lt_of_le_of_ne (ht_mono (Fin.castSucc_le_succ j)) (Ne.symm h0)))
            linarith
          rw [ite_eq_right_iff.mpr fun h => absurd h hne, zero_add, heq]
          field_simp [m.hzDotMax.ne']; ring
  have ht'_mono : Monotone t' := ssg_monotone_fin fun j => by
    have hτ : 0 ≤ τ j := by
      dsimp only [τ]; split_ifs
      exacts [sub_nonneg.mpr (ht_mono (Fin.castSucc_le_succ j)), le_rfl]
    have hnn : 0 ≤ τ j + (z' j.castSucc - z' j.succ) / m.zDotMax := add_nonneg hτ
      (div_nonneg (sub_nonneg.mpr (hz'_anti (Fin.castSucc_le_succ j))) m.hzDotMax.le)
    linarith [ht'_step j]
  have ht_formula : ∀ k : Fin (M + 1),
      t k = (∑ j : Fin M, if j.1 < k.1 then τ j else 0) + (m.zStart - p.z (t k)) / m.zDotMax := by
    intro k; have hind : ∀ m0 (hm : m0 ≤ M), t ⟨m0, Nat.lt_succ_of_le hm⟩ =
        (∑ j : Fin M, if j.1 < m0 then τ j else 0) +
          (m.zStart - p.z (t ⟨m0, Nat.lt_succ_of_le hm⟩)) / m.zDotMax := by
      intro m0; induction m0 with
      | zero => intro _; change t 0 = _ + (m.zStart - p.z (t 0)) / m.zDotMax
                rw [ht0, p.hz_start, sub_self, zero_div]; simp
      | succ m0 ih =>
        intro hm; let j : Fin M := ⟨m0, hm⟩; have h1 := ih (Nat.le_of_lt hm)
        change t j.castSucc = (∑ i : Fin M, if i.1 < m0 then τ i else 0) +
          (m.zStart - p.z (t j.castSucc)) / m.zDotMax at h1
        have h2 := ht_step j
        have hd : (m.zStart - p.z (t j.castSucc)) / m.zDotMax + (p.z (t j.castSucc) -
            p.z (t j.succ)) / m.zDotMax = (m.zStart - p.z (t j.succ)) / m.zDotMax := by ring
        rw [show (⟨m0 + 1, Nat.lt_succ_of_le hm⟩ : Fin (M + 1)) = j.succ from rfl,
          show m0 = j.1 from rfl, ssg_prefix_sum_succ τ j]; linarith [h1, h2, hd]
    exact hind k.1 (Nat.le_of_lt_succ k.2)
  have ht'0 : t' 0 = 0 := by dsimp only [t']; rw [hz'0, sub_self, zero_div]; simp
  have ht'M : t' (Fin.last M) = p.horizon := by
    have htM' := ht_formula (Fin.last M); rw [htM, p.hz_end, sub_zero] at htM'
    dsimp only [t']; rw [hz'M, sub_zero]; exact htM'.symm
  have ht'_diff : ∀ k : Fin (M + 1), |t' k - t k| ≤ δ / m.zDotMax := fun k => by
    rw [show t' k - t k = (p.z (t k) - z' k) / m.zDotMax by
        have htk := ht_formula k; dsimp only [t']; linear_combination -htk,
      abs_div, abs_of_pos m.hzDotMax, abs_sub_comm]
    exact div_le_div_of_nonneg_right (hsnap.1 _ (p.hz_range _ (ht_mem k))).2.1 m.hzDotMax.le
  have ht'_lt_imp_lt : ∀ j : Fin M, t' j.castSucc < t' j.succ → t j.castSucc < t j.succ :=
    fun j hlt => by
      by_contra hge
      have heq : t j.castSucc = t j.succ := le_antisymm (ht_mono (Fin.castSucc_le_succ j))
        (not_lt.mp hge)
      have hjh : isHold j := by dsimp only [isHold]; rw [heq]
      have hz_eq : z' j.succ = z' j.castSucc := by dsimp only [z']; rw [heq]
      have hτ0 : τ j = 0 := by dsimp only [τ]; rw [ite_eq_left hjh, heq, sub_self]
      have hst := ht'_step j
      rw [hτ0, hz_eq, sub_self, zero_div, add_zero] at hst
      linarith
  have hhold_grid : ∀ j : Fin M, isHold j → z' j.succ = z' j.castSucc ∧
      (t' j.castSucc < t' j.succ → z' j.castSucc ∈ Z ∧ m.zExit ≤ z' j.castSucc) := fun j hj => by
    refine ⟨by dsimp only [z']; rw [hj], fun hlt => ?_⟩
    have ht_lt := ht'_lt_imp_lt j hlt
    have hconst : ∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), p.z s = p.z (t j.castSucc) := by
      rcases (hseg j).1 with hh | ht
      exacts [hh, fun _ _ => absurd (ht (t j.succ) ⟨ht_lt.le, le_rfl⟩) (by
        dsimp only [isHold] at hj; have hpos := mul_pos m.hzDotMax (sub_pos.mpr ht_lt); linarith)]
    exact ⟨(hsnap.1 _ (p.hz_range _ (ht_mem j.castSucc))).1,
      (hsnap.1 _ (p.hz_range _ (ht_mem j.castSucc))).2.2.2.2.2
        (p.toPureProfile.hold_ge_zExit (ht_mem j.castSucc).1 ht_lt (ht_mem j.succ).2 hconst)⟩
  have htrans_spec : ∀ j : Fin M, ¬isHold j →
      z' j.castSucc - z' j.succ = m.zDotMax * (t' j.succ - t' j.castSucc) := fun j hj => by
    have hst := ht'_step j; dsimp only [τ] at hst
    rw [ite_eq_right_iff.mpr fun h => absurd h hj, zero_add] at hst
    field_simp [m.hzDotMax.ne'] at hst ⊢; linarith
  have hsegGas_feas : ∀ j : Fin M, t' j.castSucc < t' j.succ →
      ∀ s ∈ Set.Icc (t' j.castSucc) (t' j.succ), m.IsFeasibleGas
        (if isHold j then z' j.castSucc else z' j.castSucc - m.zDotMax * (s - t' j.castSucc))
        (gSeg j) := fun j hlt s hs => by
    have ht_lt := ht'_lt_imp_lt j hlt
    have hfeas_c : m.IsFeasibleGas (z' j.castSucc) (gSeg j) :=
      ((hsnap.1 _ (p.hz_range _ (ht_mem j.castSucc))).2.2.1 (gSeg j)).mpr
        (hgSeg_feas j ht_lt _ ⟨le_rfl, ht_lt.le⟩)
    have hfeas_s : m.IsFeasibleGas (z' j.succ) (gSeg j) :=
      ((hsnap.1 _ (p.hz_range _ (ht_mem j.succ))).2.2.1 (gSeg j)).mpr
        (hgSeg_feas j ht_lt _ ⟨ht_lt.le, le_rfl⟩)
    by_cases hj : isHold j
    · rw [ite_eq_left hj]; exact hfeas_c
    · rw [ite_eq_right hj]
      have hd_end := htrans_spec j hj
      have hlo : z' j.succ ≤ z' j.castSucc - m.zDotMax * (s - t' j.castSucc) := by
        have h1 : m.zDotMax * (s - t' j.castSucc) ≤ m.zDotMax * (t' j.succ - t' j.castSucc) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hs.2 _) m.hzDotMax.le
        linarith
      have hhi : z' j.castSucc - m.zDotMax * (s - t' j.castSucc) ≤ z' j.castSucc := by
        have h1 : 0 ≤ m.zDotMax * (s - t' j.castSucc) :=
          mul_nonneg m.hzDotMax.le (sub_nonneg.mpr hs.1)
        linarith
      exact isFeasibleGas_of_mem_Icc m.toDecompressionModel hfeas_s hfeas_c ⟨hlo, hhi⟩
  obtain ⟨q, _, hq_hor, hq_seg, hq_g_seg⟩ := ssg_staged_pwProfile p.hhorizon ht'_mono ht'0 ht'M
    hz'0 hz'M hz'_range isHold (fun j hj => ⟨(hhold_grid j hj).1, fun hlt =>
      ((hhold_grid j hj).2 hlt).2⟩) htrans_spec gSeg hsegGas_feas
  have hq_grid : MultiSpeciesIsGridStagedProfile Z q := by
    refine (multiSpeciesIsGridStagedProfile_def Z q).mpr ⟨hZ_spec.2.1, hZ_spec.2.2.1,
      M, t', ht'_mono, ht'0, ht'M.trans hq_hor.symm, fun j => ⟨?_, gSeg j, hq_g_seg j⟩⟩
    have hc_eq : q.z (t' j.castSucc) = z' j.castSucc := by
      have h1 := hq_seg j (t' j.castSucc) ⟨le_rfl, ht'_mono (Fin.castSucc_le_succ j)⟩
      by_cases hj : isHold j
      · rwa [ite_eq_left hj] at h1
      · rw [ite_eq_right hj, sub_self, mul_zero, sub_zero] at h1; exact h1
    by_cases hj : isHold j
    · left; refine ⟨fun s hs => ?_, fun hlt => ?_⟩
      · rw [hq_seg j s hs, ite_eq_left hj, hc_eq]
      · rw [hc_eq]; exact (hhold_grid j hj).2 hlt
    · right; intro s hs; rw [hq_seg j s hs, ite_eq_right hj, hc_eq]
  have hfk_rel : ∀ j : Fin M, z' j.castSucc + m.zDotMax * t' j.castSucc =
      p.z (t j.castSucc) + m.zDotMax * t j.castSucc := fun j => by
    have hfk' : m.zDotMax * t' j.castSucc = m.zDotMax *
        (∑ i : Fin M, if i.1 < j.castSucc.1 then τ i else 0) + (m.zStart - z' j.castSucc) := by
      dsimp only [t']; rw [mul_add, mul_div_cancel₀ _ m.hzDotMax.ne']
    have hfk := congrArg (m.zDotMax * ·) (ht_formula j.castSucc)
    rw [mul_add, mul_div_cancel₀ _ m.hzDotMax.ne'] at hfk; linarith [hfk, hfk']
  have hz_err : ∀ s ∈ Set.Icc 0 p.horizon, |q.z s - p.z s| ≤ 2 * δ := fun s hs => by
    rcases eq_or_lt_of_le hs.2 with hsT | hs_lt
    · rw [hsT, show q.z p.horizon = 0 from hq_hor ▸ q.hz_end, p.hz_end, sub_self, abs_zero]
      linarith
    · obtain ⟨j, hj_lo, hj_hi⟩ := fin_interval_of_mem (ht0.symm ▸ hs.1) (htM.symm ▸ hs_lt)
      have hsj : s ∈ Set.Icc (t j.castSucc) (t j.succ) := ⟨hj_lo, hj_hi.le⟩
      let s' := max (t' j.castSucc) (min (t' j.succ) s)
      have hs'_mem : s' ∈ Set.Icc (t' j.castSucc) (t' j.succ) :=
        ⟨le_max_left _ _, max_le (ht'_mono (Fin.castSucc_le_succ j)) (min_le_left _ _)⟩
      have hss'_le : |s' - s| ≤ δ / m.zDotMax := by
        have ha := (abs_le.mp (ht'_diff j.castSucc)).2; have hb := (abs_le.mp (ht'_diff j.succ)).1
        have hd := div_nonneg hδ.le m.hzDotMax.le
        have hlo : s - δ / m.zDotMax ≤ s' :=
          (le_min (by linarith [hsj.2]) (sub_le_self s hd)).trans (le_max_right _ _)
        have hhi : s' ≤ s + δ / m.zDotMax := max_le (by linarith [hsj.1])
          ((min_le_right _ _).trans (le_add_of_nonneg_right hd))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hqz_lip : |q.z s - q.z s'| ≤ δ := by
        have hlip := q.z_lipschitzOnWith.dist_le_mul s ⟨hs.1, hs.2.trans_eq hq_hor.symm⟩ s'
          ⟨(ht'0 ▸ ht'_mono (Fin.zero_le j.castSucc)).trans hs'_mem.1,
           hs'_mem.2.trans ((ht'_mono (Fin.le_last j.succ)).trans_eq (ht'M.trans hq_hor.symm))⟩
        simp only [Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le, abs_sub_comm s s'] at hlip
        exact hlip.trans ((mul_le_mul_of_nonneg_left hss'_le m.hzDotMax.le).trans_eq
          (mul_div_cancel₀ _ m.hzDotMax.ne'))
      have hmid_err : |q.z s' - p.z s| ≤ δ := by
        rw [hq_seg j s' hs'_mem]; rcases (hseg j).1 with hhold | htrans
        · have heq : isHold j := hhold (t j.succ) ⟨ht_mono (Fin.castSucc_le_succ j), le_rfl⟩
          rw [ite_eq_left_iff.mpr fun h => absurd heq h, hhold s hsj]
          exact (hsnap.1 _ (p.hz_range _ (ht_mem j.castSucc))).2.1
        · by_cases heq : isHold j
          · rw [ite_eq_left_iff.mpr fun h => absurd heq h, htrans s hsj]
            have h0 : t j.succ = t j.castSucc := by
              by_contra hne
              have hlt := lt_of_le_of_ne (ht_mono (Fin.castSucc_le_succ j)) (Ne.symm hne)
              have hpos := mul_pos m.hzDotMax (sub_pos.mpr hlt)
              have htr := htrans (t j.succ) ⟨hlt.le, le_rfl⟩
              dsimp only [isHold] at heq; linarith
            rw [le_antisymm (hsj.2.trans_eq h0) hsj.1, sub_self, mul_zero, sub_zero]
            exact (hsnap.1 _ (p.hz_range _ (ht_mem j.castSucc))).2.1
          · rw [ite_eq_right_iff.mpr fun h => absurd h heq, htrans s hsj,
              show z' j.castSucc - m.zDotMax * (s' - t' j.castSucc) -
                (p.z (t j.castSucc) - m.zDotMax * (s - t j.castSucc)) = m.zDotMax * (s - s') by
                  linarith [hfk_rel j], abs_mul, abs_of_pos m.hzDotMax, abs_sub_comm s s']
            exact (mul_le_mul_of_nonneg_left hss'_le m.hzDotMax.le).trans_eq
              (mul_div_cancel₀ _ m.hzDotMax.ne')
      exact (abs_sub_le (q.z s) (q.z s') (p.z s)).trans (by linarith)
  have hL1_sp : ∀ sp : InertSpecies,
      ∫ s in (0 : ℝ)..p.horizon, |q.drivingInput sp s - p.drivingInput sp s| ≤ C_sp * δ :=
    fun sp => by
      let diff : ℝ → ℝ := fun s => |q.drivingInput sp s - p.drivingInput sp s|
      have hqi_sp : IntervalIntegrable (q.drivingInput sp) volume 0 p.horizon := by
        rw [← hq_hor]; exact q.drivingInput_intervalIntegrable sp
      have hint_diff : IntervalIntegrable diff volume 0 p.horizon :=
        (hqi_sp.sub (p.drivingInput_intervalIntegrable sp)).abs
      rw [show ∫ s in (0 : ℝ)..p.horizon, diff s = ∫ s in t 0..t (Fin.last M), diff s by
          rw [ht0, htM], sum_integral_fin_partition ht_mono (by rw [ht0, htM]; exact hint_diff)]
      have hseg_L1 : ∀ j : Fin M, ∫ s in t j.castSucc..t j.succ, diff s ≤
          2 * (Qmax / m.zDotMax) * δ + (t j.succ - t j.castSucc) * (2 * m.gamma * δ) := fun j => by
        refine (ssg_interval_overlap_l1_bound (B := Qmax) (C := 2 * m.gamma * δ)
          (d := δ / m.zDotMax) hQmax_nn (by have := m.hgamma; positivity)
          (div_nonneg hδ.le m.hzDotMax.le) (ht_mem j.castSucc).1 (ht_mono (Fin.castSucc_le_succ j))
          (ht_mem j.succ).2 (ht'_diff j.castSucc) (ht'_diff j.succ) hint_diff
          (fun s hs => ?_) (fun s hs => ?_)).trans_eq (by ring)
        · have hs_all : s ∈ Set.Icc 0 p.horizon :=
            ⟨(ht_mem j.castSucc).1.trans hs.1, hs.2.trans (ht_mem j.succ).2⟩
          have hsq : s ∈ Set.Icc 0 q.horizon := ⟨hs_all.1, hs_all.2.trans_eq hq_hor.symm⟩
          have hq_nn := m.inspiredSpecies_nonneg sp (q.g s) (q.hz_range s hsq).1
          have hq_hi := m.inspiredSpecies_le sp (g := q.g s) (q.hz_range s hsq).1
            (q.hz_range s hsq).2
          have hp_nn := m.inspiredSpecies_nonneg sp (p.g s) (p.hz_range s hs_all).1
          have hp_hi := m.inspiredSpecies_le sp (g := p.g s) (p.hz_range s hs_all).1
            (p.hz_range s hs_all).2
          dsimp only [diff, Qmax]
          rw [MultiSpeciesPureProfile.drivingInput_def, MultiSpeciesPureProfile.drivingInput_def,
            qMax_def, abs_le]
          exact ⟨by linarith, by linarith⟩
        · have hs_all : s ∈ Set.Icc 0 p.horizon :=
            ⟨(ht_mem j.castSucc).1.trans hs.1.1.le, hs.1.2.le.trans (ht_mem j.succ).2⟩
          dsimp only [diff]
          rw [MultiSpeciesPureProfile.drivingInput_def, MultiSpeciesPureProfile.drivingInput_def,
            hq_g_seg j s hs.2, hgSeg j s hs.1]
          exact (m.inspiredSpecies_lip sp (gSeg j) (q.z s) (p.z s)).trans
            ((mul_le_mul_of_nonneg_left (hz_err s hs_all) m.hgamma.le).trans_eq (by ring))
      refine (Finset.sum_le_sum fun j _ => hseg_L1 j).trans_eq ?_
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, fin_sum_sub_telescope t, htM, ht0, sub_zero]
      dsimp only [C_sp]; ring
  have hP_err : ∀ s ∈ Set.Icc 0 p.horizon,
      ∑ i : Fin m.n, |q.tissueState s i - p.tissueState s i| ≤ C_P * δ := fun s hs => by
    rw [MultiSpeciesPureProfile.tissueState_def, MultiSpeciesPureProfile.tissueState_def,
      MultiSpeciesPureProfile.speciesState_def, MultiSpeciesPureProfile.speciesState_def]
    refine (ms_tissueState_l1_le_L1 m hs
      (fun sp => by rw [← hq_hor]; exact q.drivingInput_intervalIntegrable sp)
      p.drivingInput_intervalIntegrable).trans ?_
    rw [sum_inertSpecies]
    exact (mul_le_mul_of_nonneg_left (add_le_add (hL1_sp .n2) (hL1_sp .he))
      (kSumMS_nonneg m)).trans_eq (by dsimp only [C_P]; ring)
  have hR_diff : |q.totalRisk - p.totalRisk| ≤ ε := by
    rw [MultiSpeciesPureProfile.totalRisk_def, MultiSpeciesPureProfile.totalRisk_def, hq_hor]
    have hd := ms_risk_diff_le_of_sup_dist m p.hhorizon hLz_nn hLr_nn hLpsi_nn hLz hLr hLpsi
      (fun s hs => q.hz_range s ⟨hs.1, hs.2.trans_eq hq_hor.symm⟩) (fun s hs => p.hz_range s hs)
      (fun s hs => q.tissueState_mem_reachableBoxMS ⟨hs.1, hs.2.trans_eq hq_hor.symm⟩)
      (fun s hs => p.tissueState_mem_reachableBoxMS hs)
      (by rw [← hq_hor]; exact q.runningPenalty_intervalIntegrable)
      p.runningPenalty_intervalIntegrable hz_err hP_err
    exact (hd.trans_eq (by dsimp only [C_err]; ring)).trans hCerr_δ
  exact ⟨Z, q, hZ_spec.1, hZ_spec.2.2.2.2, hZ_spec.2.2.1, hq_grid, hq_hor, hR_diff⟩

/-- **Multi-species finite stop-grid reduction (`prop:multi-structure`, `lem:grid`)**:
for every `ε > 0`, there exists a finite cell-respecting depth grid `Z_ε ⊆ [0, Z_max]` containing
`m.zExit` and all feasibility partition endpoints that achieves `ε`-optimality for `(P_λ)` and
positive-slack cap feasibility for `(P_cap)`. -/
theorem multiSpecies_exists_finite_stopGrid {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : MultiSpeciesModel G) :
    (∀ {lam ε : ℝ}, 0 ≤ lam → 0 < ε →
      ∃ (Zgrid : Finset ℝ) (q : MultiSpeciesPureProfile m),
        (↑Zgrid : Set ℝ) ⊆ Set.Icc 0 m.zMax ∧
        (∀ j : Fin (m.feasibilityPartition.numCells + 1),
          m.feasibilityPartition.endpoints j ∈ Zgrid) ∧
        m.zExit ∈ Zgrid ∧ MultiSpeciesIsGridStagedProfile Zgrid q ∧
        q.scalarCost lam ≤
          sInf {v : ℝ | ∃ r : MultiSpeciesPureProfile m, r.scalarCost lam = v} + ε) ∧
    (∀ {rho ε : ℝ}, (∃ r : MultiSpeciesRelaxedProfile m, r.totalRisk ≤ rho) → 0 < ε →
      ∃ (Zgrid : Finset ℝ) (q : MultiSpeciesPureProfile m),
        (↑Zgrid : Set ℝ) ⊆ Set.Icc 0 m.zMax ∧
        (∀ j : Fin (m.feasibilityPartition.numCells + 1),
          m.feasibilityPartition.endpoints j ∈ Zgrid) ∧
        m.zExit ∈ Zgrid ∧ MultiSpeciesIsGridStagedProfile Zgrid q ∧
        q.horizon ≤
          sInf {T : ℝ | ∃ r : MultiSpeciesRelaxedProfile m, r.totalRisk ≤ rho ∧ r.horizon = T} +
            ε ∧
        q.totalRisk ≤ rho + ε) := by
  classical
  refine ⟨fun {lam ε} hlam hε => ?_, fun {rho ε} ⟨r0, hr0⟩ hε => ?_⟩
  · obtain ⟨p, hp_seg, _, hp_cost⟩ := (multiSpecies_bangbang_staged_density m).2 hlam (half_pos hε)
    let δ := ε / (2 * (lam + 1))
    have hδ : 0 < δ := div_pos hε (by positivity)
    obtain ⟨Zgrid, q, hZ_sub, hZ_end, hZ_ex, hq_grid, hq_hor, hq_R⟩ :=
      exists_finite_stopGrid_near_segmented_ms hp_seg hδ
    refine ⟨Zgrid, q, hZ_sub, hZ_end, hZ_ex, hq_grid, ?_⟩
    rw [MultiSpeciesPureProfile.scalarCost_def, hq_hor]
    rw [MultiSpeciesPureProfile.scalarCost_def] at hp_cost
    have hR_le := (abs_le.mp hq_R).2
    have hmul := mul_le_mul_of_nonneg_left hR_le hlam; rw [mul_sub] at hmul
    have hlam_δ : lam * δ ≤ ε / 2 := by
      dsimp only [δ]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    linarith
  · have hbdd : BddBelow
        {T : ℝ | ∃ r : MultiSpeciesRelaxedProfile m, r.totalRisk ≤ rho ∧ r.horizon = T} :=
      ⟨0, fun _ ⟨r, _, hrT⟩ => hrT ▸ r.hhorizon⟩
    obtain ⟨T, ⟨r, hrrho, hrT⟩, hT_lt⟩ := (csInf_lt_iff hbdd ⟨r0.horizon, r0, hr0, rfl⟩).mp
      (lt_add_of_pos_right _ hε)
    subst hrT
    obtain ⟨p, hp_seg, hp_hor, hp_R, _, _⟩ := exists_segmented_near_relaxed_ms r (half_pos hε)
    obtain ⟨Zgrid, q, hZ_sub, hZ_end, hZ_ex, hq_grid, hq_hor, hq_R⟩ :=
      exists_finite_stopGrid_near_segmented_ms hp_seg (half_pos hε)
    refine ⟨Zgrid, q, hZ_sub, hZ_end, hZ_ex, hq_grid, ?_, ?_⟩
    · rw [hq_hor, hp_hor]; exact hT_lt.le
    · linarith [(abs_le.mp hp_R).2, (abs_le.mp hq_R).2]

end FiniteStopGrid

end Papers.arxiv_2510_17551
