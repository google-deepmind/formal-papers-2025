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

public import Papers.arxiv_2510_17551.Model
public import Papers.arxiv_2510_17551.GasEnvelope
public import Papers.arxiv_2510_17551.GasPruning
public import Papers.arxiv_2510_17551.MultiSpecies
public import Papers.arxiv_2510_17551.MultiSpeciesStructure

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Species Chattering Density and Enlarged State Complexity

Section 11 (`prop:multi-structure`, `main.tex:2317–2322`) of Benjamin Marsh,
*The Algorithmic Geometry of Decompression Schedules* (`arXiv:2510.17551`), under standard Lean
axioms.

## Main declarations

* `multiSpecies_state_card`: enlarged `(compartment, species)` state cardinality `2 * m.n`
  (`c_upd(n, |S|) = Θ(n |S|)`, `main.tex:2321`).
* `isFeasibleGas_of_mem_Icc`: convexity (order-connectedness) of feasible depth intervals for any
  breathing gas `g`.
* `exists_piecewiseConstGas_near_relaxed`, `multiSpecies_chattering_density`: chattering density of
  piecewise-constant pure-gas profiles in the multi-species relaxed class, zero scalarized
  relaxation gap in `(P_λ)`, and positive-slack hard-cap purification (`prop:multi-structure`).

## Source correspondence

* `main.tex`: Section 11, lines 2309–2322 (`sec:multi-species`,
  `prop:multi-structure`; continued in `SpeciesEnvelopeGap.lean` and `SpeciesStopGrid.lean`).

## Formalization notes

None in this module.
-/

public section

open Filter Function MeasureTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2510_17551

/-! ## Enlarged State Dimension (`main.tex:2321`) -/

section StateCard

/-- Enlarged multi-species state cardinality `|Fin m.n × InertSpecies| = 2 * m.n` matching the
per-transition update complexity `c_upd(n, |S|) = Θ(n |S|)` (`main.tex:2321`). -/
theorem multiSpecies_state_card {G : Type*} (m : MultiSpeciesModel G) :
    Fintype.card InertSpecies = 2 ∧
    Fintype.card (Fin m.n × InertSpecies) = m.n * Fintype.card InertSpecies ∧
    Fintype.card (Fin m.n × InertSpecies) = 2 * m.n := by
  have hS : Fintype.card InertSpecies = 2 := by decide
  refine ⟨hS, ?_, ?_⟩
  · rw [Fintype.card_prod, Fintype.card_fin]
  · rw [Fintype.card_prod, Fintype.card_fin, hS, mul_comm]

end StateCard

/-! ## Chattering Density of Pure Controls in the Relaxed Class (`prop:multi-structure`) -/

section Chattering

private lemma msd_ambientPressure_val {G : Type*} (m : DecompressionModel G) (z : ℝ) :
    m.ambientPressure z = m.pSurf + m.gamma * z := rfl

private lemma msd_ppO2_val {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ) :
    m.ppO2 g z = m.fO2 g * (m.ambientPressure z - m.w) := rfl

private lemma msd_endDepth_val {G : Type*} (m : DecompressionModel G) (g : G) (z : ℝ) :
    m.endDepth g z =
      (m.narFrac g / (79 / 100 : ℝ) * (m.ambientPressure z - m.w) + m.w - m.pSurf) / m.gamma := rfl

private lemma msd_isFeasibleGas_iff {G : Type*} (m : DecompressionModel G) (z : ℝ) (g : G) :
    m.IsFeasibleGas z g ↔
      m.pMin ≤ m.ppO2 g z ∧ m.ppO2 g z ≤ m.pMax ∧ m.endDepth g z ≤ m.endMax := Iff.rfl

private lemma msd_tissueCoord_val (k p0 : ℝ) (q : ℝ → ℝ) (t : ℝ) :
    tissueCoord k p0 q t =
      Real.exp (-k * t) * p0 + k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q s := rfl

private def msdPwGas {α G : Type*} (g0 : ℝ → G) (P : α → Set ℝ) (v : α → G)
    [∀ a, DecidablePred (· ∈ P a)] : List α → ℝ → G
  | [], s => g0 s
  | a :: L, s => if s ∈ P a then v a else msdPwGas g0 P v L s

private lemma msdPwGas_measurable {α G : Type*} [MeasurableSpace G] {g0 : ℝ → G}
    (hg0 : Measurable g0) (P : α → Set ℝ) (v : α → G) [∀ a, DecidablePred (· ∈ P a)] :
    ∀ L : List α, (∀ a ∈ L, MeasurableSet (P a)) → Measurable (msdPwGas g0 P v L)
  | [], _ => hg0
  | a :: L, hP => Measurable.ite (hP a List.mem_cons_self) measurable_const
      (msdPwGas_measurable hg0 P v L fun b hb => hP b (List.mem_cons_of_mem a hb))

private lemma msdPwGas_eq_of_mem {α G : Type*} (g0 : ℝ → G) (P : α → Set ℝ) (v : α → G)
    [∀ a, DecidablePred (· ∈ P a)] :
    ∀ (L : List α) {a : α} {s : ℝ}, a ∈ L → s ∈ P a → (∀ b ∈ L, s ∈ P b → b = a) →
      msdPwGas g0 P v L s = v a
  | [], _, _, ha, _, _ => absurd ha List.not_mem_nil
  | b :: L, a, s, ha, hs, huniq => by
    dsimp only [msdPwGas]; split_ifs with h
    · rw [huniq b List.mem_cons_self h]
    · have haL : a ∈ L := (List.mem_cons.mp ha).resolve_left fun hab => h (hab ▸ hs)
      exact msdPwGas_eq_of_mem g0 P v L haL hs fun c hc => huniq c (List.mem_cons_of_mem b hc)

private lemma msdPwGas_eq_default {α G : Type*} (g0 : ℝ → G) (P : α → Set ℝ) (v : α → G)
    [∀ a, DecidablePred (· ∈ P a)] :
    ∀ (L : List α) {s : ℝ}, (∀ a ∈ L, s ∉ P a) → msdPwGas g0 P v L s = g0 s
  | [], _, _ => rfl
  | b :: L, s, h => by
    dsimp only [msdPwGas]
    rw [ite_eq_right_iff.mpr fun hs => absurd hs (h b List.mem_cons_self)]
    exact msdPwGas_eq_default g0 P v L fun a ha => h a (List.mem_cons_of_mem b ha)

private lemma msd_prefix_sum_succ {M : ℕ} (τ : Fin M → ℝ) (j : Fin M) :
    (∑ i : Fin M, if i.1 < j.1 + 1 then τ i else 0) =
      (∑ i : Fin M, if i.1 < j.1 then τ i else 0) + τ j := by
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    by_cases h : i.1 < j.1 <;> simp [h, show i.1 < j.1 + 1 ↔ i.1 < j.1 by omega]
  · simp

private lemma msd_block_sum {R L : ℕ} (f : Fin (R * L) → ℝ) (r : Fin R) :
    (∑ j : Fin (R * L), if j.1 < (r.1 + 1) * L then f j else 0) -
      (∑ j : Fin (R * L), if j.1 < r.1 * L then f j else 0) =
    ∑ l : Fin L, f ⟨r.1 * L + l.1, by nlinarith [r.2, l.2]⟩ := by
  rw [← Finset.sum_sub_distrib]
  have heq : ∀ j : Fin (R * L),
      (if j.1 < (r.1 + 1) * L then f j else 0) - (if j.1 < r.1 * L then f j else 0) =
      if r.1 * L ≤ j.1 ∧ j.1 < (r.1 + 1) * L then f j else 0 := fun j => by
    by_cases h1 : j.1 < r.1 * L
    · have h2 : j.1 < (r.1 + 1) * L :=
        Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right L (Nat.le_succ r.1))
      simp [h1, h2, not_le.mpr h1]
    · by_cases h2 : j.1 < (r.1 + 1) * L
      · simp [h1, h2, not_lt.mp h1]
      · simp [h1, h2]
  simp_rw [heq, ← Finset.sum_filter]
  refine Finset.sum_bij (fun j hj => (⟨j.1 - r.1 * L, by
      have hm := (Finset.mem_filter.mp hj).2; rw [Nat.add_mul, one_mul] at hm; omega⟩ : Fin L))
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro a₁ ha₁ a₂ ha₂ h
    have hm1 := (Finset.mem_filter.mp ha₁).2; have hm2 := (Finset.mem_filter.mp ha₂).2
    have hval : a₁.1 - r.1 * L = a₂.1 - r.1 * L := congrArg Fin.val h
    exact Fin.ext (by omega)
  · intro b _
    refine ⟨⟨r.1 * L + b.1, by nlinarith [r.2, b.2]⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.le_add_right _ _, by nlinarith [b.2]⟩, Fin.ext (by simp)⟩
  · intro a ha; have hm := (Finset.mem_filter.mp ha).2
    congr 1; exact Fin.ext (by simp [Nat.add_sub_of_le hm.1])

private lemma msd_affine_le_max (A B : ℝ) {z₁ z₂ z : ℝ} (hz : z ∈ Set.Icc z₁ z₂) :
    A * z + B ≤ max (A * z₁ + B) (A * z₂ + B) := by
  rcases le_total 0 A with hA | hA
  · exact le_max_of_le_right (by nlinarith [hz.2])
  · exact le_max_of_le_left (by nlinarith [hz.1])

/-- Order-connectedness (convexity) of `{z : ℝ | m.IsFeasibleGas z g}`: if `g` is feasible at
`z₁` and `z₂`, it is feasible on `[z₁, z₂]`. -/
theorem isFeasibleGas_of_mem_Icc {G : Type*} (m : DecompressionModel G) {g : G} {z₁ z₂ z : ℝ}
    (h1 : m.IsFeasibleGas z₁ g) (h2 : m.IsFeasibleGas z₂ g) (hz : z ∈ Set.Icc z₁ z₂) :
    m.IsFeasibleGas z g := by
  rw [msd_isFeasibleGas_iff] at h1 h2 ⊢
  have hpp : ∀ x, m.ppO2 g x = (m.fO2 g * m.gamma) * x + m.fO2 g * (m.pSurf - m.w) := fun x => by
    rw [msd_ppO2_val, msd_ambientPressure_val]; ring
  have hend : ∀ x, m.endDepth g x =
      (m.narFrac g / (79 / 100 : ℝ)) * x +
        (m.narFrac g / (79 / 100 : ℝ) * (m.pSurf - m.w) + m.w - m.pSurf) / m.gamma := fun x => by
    rw [msd_endDepth_val, msd_ambientPressure_val]
    have hg := m.hgamma.ne'; field_simp [hg]; ring
  refine ⟨?_, ?_, ?_⟩
  · have hm := msd_affine_le_max (-(m.fO2 g * m.gamma)) (-(m.fO2 g * (m.pSurf - m.w))) hz
    have h1' := h1.1; have h2' := h2.1
    rw [hpp] at h1' h2' ⊢
    rcases le_max_iff.mp hm with h | h <;> linarith
  · have hm := msd_affine_le_max (m.fO2 g * m.gamma) (m.fO2 g * (m.pSurf - m.w)) hz
    have h1' := h1.2.1; have h2' := h2.2.1
    rw [hpp] at h1' h2' ⊢
    exact hm.trans (max_le h1' h2')
  · have hm := msd_affine_le_max (m.narFrac g / (79 / 100 : ℝ))
      ((m.narFrac g / (79 / 100 : ℝ) * (m.pSurf - m.w) + m.w - m.pSurf) / m.gamma) hz
    have h1' := h1.2.2; have h2' := h2.2.2
    rw [hend] at h1' h2' ⊢
    exact hm.trans (max_le h1' h2')

private lemma msd_feasSet_interval {G : Type*} {m : MultiSpeciesModel G}
    (traj : DepthTrajectory m.toDecompressionModel 0) (g : G) :
    let Ig : Set ℝ := {t ∈ Set.Icc 0 traj.horizon | m.IsFeasibleGas (traj.z t) g}
    IsClosed Ig ∧
    (Ig.Nonempty → sInf Ig ∈ Ig ∧ sSup Ig ∈ Ig ∧ Ig = Set.Icc (sInf Ig) (sSup Ig)) := by
  intro Ig
  have hclamp_cont : Continuous (clampedPath traj) :=
    traj.z_continuousOn.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun _ => ⟨le_max_left _ _, max_le traj.hhorizon (min_le_right _ _)⟩
  have hpp_c : Continuous (m.ppO2 g) :=
    continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).sub
      continuous_const)
  have hend_c : Continuous (m.endDepth g) :=
    (((continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).sub
      continuous_const)).add continuous_const).sub continuous_const).div_const _
  let F : ℝ → ℝ := fun z =>
    max (m.pMin - m.ppO2 g z) (max (m.ppO2 g z - m.pMax) (m.endDepth g z - m.endMax))
  have hF_c : Continuous F :=
    (continuous_const.sub hpp_c).max ((hpp_c.sub continuous_const).max
      (hend_c.sub continuous_const))
  have hF_iff : ∀ z, m.IsFeasibleGas z g ↔ F z ≤ 0 := fun z => by
    simp only [F, msd_isFeasibleGas_iff, max_le_iff, sub_nonpos]
  have hIg_eq : Ig = Set.Icc 0 traj.horizon ∩ {t : ℝ | F (clampedPath traj t) ≤ 0} := by
    ext t; simp only [Ig, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ht, hf⟩ => ⟨ht, by rw [clampedPath_eq_on traj ht, ← hF_iff]; exact hf⟩,
      fun ⟨ht, hf⟩ => ⟨ht, by rw [clampedPath_eq_on traj ht, ← hF_iff] at hf; exact hf⟩⟩
  have hcl : IsClosed Ig :=
    hIg_eq ▸ isClosed_Icc.inter (isClosed_le (hF_c.comp hclamp_cont) continuous_const)
  refine ⟨hcl, fun hne => ?_⟩
  have hbdd_lo : BddBelow Ig := ⟨0, fun _ ht => ht.1.1⟩
  have hbdd_hi : BddAbove Ig := ⟨traj.horizon, fun _ ht => ht.1.2⟩
  have hinf_mem : sInf Ig ∈ Ig := hcl.csInf_mem hne hbdd_lo
  have hsup_mem : sSup Ig ∈ Ig := hcl.csSup_mem hne hbdd_hi
  refine ⟨hinf_mem, hsup_mem, Set.Subset.antisymm (fun t ht => ⟨csInf_le hbdd_lo ht,
    le_csSup hbdd_hi ht⟩) fun t ht => ?_⟩
  have ht_Icc : t ∈ Set.Icc 0 traj.horizon := ⟨hinf_mem.1.1.trans ht.1, ht.2.trans hsup_mem.1.2⟩
  exact ⟨ht_Icc, isFeasibleGas_of_mem_Icc m.toDecompressionModel hsup_mem.2 hinf_mem.2
    ⟨traj.z_antitoneOn ht_Icc hsup_mem.1 ht.2, traj.z_antitoneOn hinf_mem.1 ht_Icc ht.1⟩⟩

private lemma msd_strictMono_fin {N : ℕ} {f : Fin (N + 1) → ℝ}
    (h : ∀ i : Fin N, f i.castSucc < f i.succ) : StrictMono f := by
  have haux : ∀ d (a b : Fin (N + 1)), b.1 - a.1 = d → a < b → f a < f b := by
    intro d; induction d with
    | zero => intro a b hd hab; rw [Fin.lt_def] at hab; omega
    | succ d ih =>
      intro a b hd hab; rw [Fin.lt_def] at hab
      let b' : Fin N := ⟨b.1 - 1, by omega⟩
      have hb_eq : b = b'.succ := Fin.ext (by simp [b']; omega)
      rw [hb_eq]
      rcases eq_or_lt_of_le (show a.1 ≤ b'.1 by dsimp only [b']; omega) with heq | hlt
      · rw [show a = b'.castSucc from Fin.ext heq]; exact h b'
      · exact (ih a b'.castSucc (by simp [b']; omega) (Fin.lt_def.mpr hlt)).trans (h b')
  intro a b hab; exact haux (b.1 - a.1) a b rfl hab

private lemma msd_osc_integral_bound {N : ℕ} {T t K_real Pmax LΦ : ℝ}
    (hT_pos : 0 < T) (ht : t ∈ Set.Icc 0 T) (hKR_pos : 0 < K_real)
    (hPmax_pos : 0 < Pmax) (hLΦ_pos : 0 < LΦ)
    (blk : Fin (N + 1) → ℝ) (hblk0 : blk 0 = 0) (hblk_last : blk (Fin.last N) = T)
    (hblk_lt : ∀ m0 : Fin N, blk m0.castSucc < blk m0.succ)
    (hblk_strict : StrictMono blk)
    (hblk_mem : ∀ idx : Fin (N + 1), blk idx ∈ Set.Icc 0 T)
    (hblk_len_le : ∀ m0 : Fin N, blk m0.succ - blk m0.castSucc ≤ T / K_real)
    {Φ df : ℝ → ℝ} (hdf_int : IntervalIntegrable df volume 0 T)
    (hΦdf_int : IntervalIntegrable (fun u => Φ u * df u) volume 0 T)
    (hdf_abs : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T), |df u| ≤ 1)
    (hΦ_bnd : ∀ u ∈ Set.Icc 0 t, |Φ u| ≤ Pmax)
    (hΦ_lip : ∀ u₁ ∈ Set.Icc 0 t, ∀ u₂ ∈ Set.Icc 0 t, |Φ u₁ - Φ u₂| ≤ LΦ * |u₁ - u₂|)
    (hzero_blk : ∀ m0 : Fin N, ∫ u in blk m0.castSucc..blk m0.succ, df u = 0) :
    |∫ u in (0 : ℝ)..t, Φ u * df u| ≤ (LΦ * T ^ 2 + Pmax * T) / K_real := by
  have hfull_blk : ∀ m0 : Fin N, blk m0.succ ≤ t →
      |∫ u in blk m0.castSucc..blk m0.succ, Φ u * df u| ≤
        LΦ * (T / K_real) * (blk m0.succ - blk m0.castSucc) := fun m0 hm0_t => by
    have hm_le := (hblk_lt m0).le
    have hsub_m : Set.uIcc (blk m0.castSucc) (blk m0.succ) ⊆ Set.uIcc 0 T := by
      rw [Set.uIcc_of_le hm_le, Set.uIcc_of_le hT_pos.le]
      exact Set.Icc_subset_Icc (hblk_mem m0.castSucc).1 (hblk_mem m0.succ).2
    have hzero_c : ∫ u in blk m0.castSucc..blk m0.succ, Φ (blk m0.castSucc) * df u = 0 := by
      rw [intervalIntegral.integral_const_mul, hzero_blk m0, mul_zero]
    have hsub_int : ∫ u in blk m0.castSucc..blk m0.succ, Φ u * df u =
        ∫ u in blk m0.castSucc..blk m0.succ, (Φ u - Φ (blk m0.castSucc)) * df u := by
      have hrw : (fun u => (Φ u - Φ (blk m0.castSucc)) * df u) =
          fun u => Φ u * df u - Φ (blk m0.castSucc) * df u := funext fun _ => sub_mul _ _ _
      rw [hrw, intervalIntegral.integral_sub (hΦdf_int.mono_set hsub_m)
        ((hdf_int.mono_set hsub_m).const_mul _), hzero_c, sub_zero]
    rw [hsub_int, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun _ => LΦ * (T / K_real)) hm_le ?_ intervalIntegrable_const).trans ?_
    · have hsub_oc : Set.Ioc (blk m0.castSucc) (blk m0.succ) ⊆ Set.Icc 0 T :=
        Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc (hblk_mem m0.castSucc).1 (hblk_mem m0.succ).2)
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdf_abs] with u hdf_u hu_oc
      have hu_t : u ∈ Set.Icc 0 t :=
        ⟨(hblk_mem m0.castSucc).1.trans hu_oc.1.le, hu_oc.2.trans hm0_t⟩
      have hc_t : blk m0.castSucc ∈ Set.Icc 0 t :=
        ⟨(hblk_mem m0.castSucc).1, hm_le.trans hm0_t⟩
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := (hΦ_lip u hu_t (blk m0.castSucc) hc_t).trans
        (mul_le_mul_of_nonneg_left
          ((abs_of_nonneg (sub_nonneg.mpr hu_oc.1.le)).trans_le
            ((sub_le_sub_right hu_oc.2 _).trans (hblk_len_le m0))) hLΦ_pos.le)
      exact (mul_le_of_le_one_right (abs_nonneg _) (hdf_u (hsub_oc hu_oc))).trans h1
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hpart_int : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ t →
      |∫ u in a..b, Φ u * df u| ≤ Pmax * (b - a) := fun {a b} ha hab hbt => by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le (g := fun _ => Pmax) hab ?_
      intervalIntegrable_const).trans_eq ?_
    · have hsub_oc : Set.Ioc a b ⊆ Set.Icc 0 T :=
        Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc ha (hbt.trans ht.2))
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdf_abs] with u hdf_u hu_oc
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hdf_u (hsub_oc hu_oc))).trans
        (hΦ_bnd u ⟨ha.trans hu_oc.1.le, hu_oc.2.trans hbt⟩)
    · rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  rcases eq_or_lt_of_le ht.2 with ht_eq | ht_lt
  · have hpart : ∫ u in (0 : ℝ)..t, Φ u * df u =
        ∑ m0 : Fin N, ∫ u in blk m0.castSucc..blk m0.succ, Φ u * df u := by
      rw [ht_eq, ← hblk0, ← hblk_last]
      exact sum_integral_fin_partition hblk_strict.monotone
        (by rw [hblk0, hblk_last]; exact hΦdf_int)
    rw [hpart]
    have hsum1 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum fun m0 _ => hfull_blk m0 ((hblk_mem m0.succ).2.trans_eq ht_eq.symm))
    rw [← Finset.mul_sum, fin_sum_sub_telescope blk, hblk_last, hblk0, sub_zero] at hsum1
    refine hsum1.trans ?_
    have hnn : 0 ≤ Pmax * T / K_real := by positivity
    have hrw : LΦ * (T / K_real) * T = LΦ * T ^ 2 / K_real := by ring
    rw [add_div]; linarith
  · obtain ⟨m0, hm0_lo, hm0_hi⟩ :=
      fin_interval_of_mem (hblk0.symm ▸ ht.1) (hblk_last.symm ▸ ht_lt)
    let preBlk : Fin (m0.1 + 1) → ℝ := fun i =>
      blk ⟨i.1, Nat.lt_succ_of_le ((Nat.le_of_lt_succ i.2).trans m0.2.le)⟩
    have hpre_mono : Monotone preBlk := fun a b hab =>
      hblk_strict.monotone (Fin.mk_le_mk.mpr hab)
    have hpre_0 : preBlk 0 = 0 := hblk0
    have hpre_last : preBlk (Fin.last m0.1) = blk m0.castSucc := rfl
    have hsplit_t : ∫ u in (0 : ℝ)..t, Φ u * df u =
        (∫ u in (0 : ℝ)..blk m0.castSucc, Φ u * df u) +
          ∫ u in blk m0.castSucc..t, Φ u * df u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hΦdf_int.mono_set (Set.uIcc_of_le hT_pos.le ▸
          Set.uIcc_of_le (hblk_mem m0.castSucc).1 ▸
          Set.Icc_subset_Icc_right (hblk_mem m0.castSucc).2))
        (hΦdf_int.mono_set (Set.uIcc_of_le hT_pos.le ▸ Set.uIcc_of_le hm0_lo ▸
          Set.Icc_subset_Icc (hblk_mem m0.castSucc).1 ht_lt.le))).symm
    have hpre_abs : |∫ u in (0 : ℝ)..blk m0.castSucc, Φ u * df u| ≤ LΦ * T ^ 2 / K_real := by
      rw [← hpre_0, ← hpre_last, sum_integral_fin_partition hpre_mono
        (by rw [hpre_0, hpre_last]
            exact hΦdf_int.mono_set (Set.uIcc_of_le hT_pos.le ▸
              Set.uIcc_of_le (hblk_mem m0.castSucc).1 ▸
              Set.Icc_subset_Icc_right (hblk_mem m0.castSucc).2))]
      have hs := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
        (Finset.sum_le_sum fun (i : Fin m0.1) _ => by
          let mi : Fin N := ⟨i.1, i.2.trans m0.2⟩
          have hi_t : blk mi.succ ≤ t :=
            (hblk_strict.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt i.2))).trans hm0_lo
          change |∫ u in preBlk i.castSucc..preBlk i.succ, Φ u * df u| ≤
            LΦ * (T / K_real) * (preBlk i.succ - preBlk i.castSucc)
          exact hfull_blk mi hi_t)
      rw [← Finset.mul_sum, fin_sum_sub_telescope preBlk, hpre_last, hpre_0, sub_zero] at hs
      exact hs.trans ((mul_le_mul_of_nonneg_left (hm0_lo.trans ht_lt.le)
        (mul_nonneg hLΦ_pos.le (div_pos hT_pos hKR_pos).le)).trans_eq
        (by ring : LΦ * (T / K_real) * T = LΦ * T ^ 2 / K_real))
    have htail_abs : |∫ u in blk m0.castSucc..t, Φ u * df u| ≤ Pmax * T / K_real := by
      refine (hpart_int (hblk_mem m0.castSucc).1 hm0_lo le_rfl).trans ?_
      have hlen : t - blk m0.castSucc ≤ T / K_real :=
        (sub_le_sub_right hm0_hi.le _).trans (hblk_len_le m0)
      exact (mul_le_mul_of_nonneg_left hlen hPmax_pos.le).trans_eq (mul_div_assoc _ _ _).symm
    rw [hsplit_t, add_div]
    exact (abs_add_le _ _).trans (add_le_add hpre_abs htail_abs)

private lemma msd_abs_exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))), abs_sub_comm a b,
    abs_of_nonneg (sub_nonneg.mpr hab), show Real.exp (-a) - Real.exp (-b) =
      Real.exp (-a) * (1 - Real.exp (-(b - a))) by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
    (Real.exp_le_one_iff.mpr (by linarith))).trans (by linarith [Real.add_one_le_exp (-(b - a))])

/-- Chattering approximation of any multi-species relaxed profile `q` by a piecewise-constant
pure-gas profile `p` on the exact same depth trajectory within arbitrary `ε > 0` in risk
(`prop:multi-structure`). -/
theorem exists_piecewiseConstGas_near_relaxed {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] {m : MultiSpeciesModel G} (q : MultiSpeciesRelaxedProfile m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MultiSpeciesPureProfile m,
      p.toDepthTrajectory = q.toDepthTrajectory ∧
      |p.totalRisk - q.totalRisk| ≤ ε ∧
      (∀ {lam : ℝ}, 0 ≤ lam → |p.scalarCost lam - q.scalarCost lam| ≤ lam * ε) ∧
      ∃ (M : ℕ) (t : Fin (M + 1) → ℝ),
        Monotone t ∧ t 0 = 0 ∧ t (Fin.last M) = p.horizon ∧
        ∀ j : Fin M, ∃ g : G,
          (t j.castSucc < t j.succ →
            ∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), m.IsFeasibleGas (p.z s) g) ∧
          ∀ s ∈ Set.Ioo (t j.castSucc) (t j.succ), p.g s = g := by
  classical
  let T := q.horizon
  rcases q.hhorizon.eq_or_lt with hT0 | hT_pos
  · obtain ⟨g₀, hg₀⟩ := m.exists_feasibleGas m.hzStart
    let pPure : PureProfile m.toDecompressionModel :=
      { toDepthTrajectory := q.toDepthTrajectory
        g := fun _ => g₀
        hg_meas := measurable_const
        hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun t ht => by
          have ht0 : t = 0 := le_antisymm (ht.2.trans hT0.symm.le) ht.1
          rw [ht0, q.hz_start]; exact hg₀ }
    let p : MultiSpeciesPureProfile m := ⟨pPure⟩
    have hpR : p.totalRisk = m.psi m.pInit := by
      rw [MultiSpeciesPureProfile.totalRisk_def, show p.horizon = 0 from hT0.symm,
        intervalIntegral.integral_same, zero_add, MultiSpeciesPureProfile.tissueState_def,
        MultiSpeciesPureProfile.speciesState_def, m.speciesPath_zero,
        m.totalInertPressure_pInitSpecies]
    have hqR : q.totalRisk = m.psi m.pInit := by
      rw [MultiSpeciesRelaxedProfile.totalRisk_def, show q.horizon = 0 from hT0.symm,
        intervalIntegral.integral_same, zero_add, MultiSpeciesRelaxedProfile.tissueState_def,
        MultiSpeciesRelaxedProfile.speciesState_def, m.speciesPath_zero,
        m.totalInertPressure_pInitSpecies]
    refine ⟨p, rfl, by rw [hpR, hqR, sub_self, abs_zero]; exact hε.le, fun {lam} hlam => ?_,
      0, fun _ => 0, monotone_const, rfl, hT0, fun j => Fin.elim0 j⟩
    rw [MultiSpeciesPureProfile.scalarCost_def, MultiSpeciesRelaxedProfile.scalarCost_def,
      show p.horizon = q.horizon from rfl, hpR, hqR, sub_self, abs_zero]
    exact mul_nonneg hlam hε.le
  · obtain ⟨Lz, Lr, hLz_nn, hLr_nn, hLr, hLz⟩ := ms_runningPenalty_lipschitz_box m
    obtain ⟨Lpsi, hLpsi_nn, hLpsi⟩ := ms_psi_lipschitz_box m
    let Ig : G → Set ℝ := fun g => {t ∈ Set.Icc 0 T | m.IsFeasibleGas (q.z t) g}
    have hIg_spec : ∀ g, IsClosed (Ig g) ∧ ((Ig g).Nonempty →
        sInf (Ig g) ∈ Ig g ∧ sSup (Ig g) ∈ Ig g ∧ Ig g = Set.Icc (sInf (Ig g)) (sSup (Ig g))) :=
      fun g => msd_feasSet_interval q.toDepthTrajectory g
    let S_feas : Finset ℝ := ({0, T} : Finset ℝ) ∪ Finset.univ.biUnion fun g : G =>
      if (Ig g).Nonempty then ({sInf (Ig g), sSup (Ig g)} : Finset ℝ) else ∅
    have h0_S : (0 : ℝ) ∈ S_feas := Finset.mem_union_left _ (by simp)
    have hT_S : T ∈ S_feas := Finset.mem_union_left _ (by simp)
    have hS_sub : (↑S_feas : Set ℝ) ⊆ Set.Icc 0 T := by
      intro x hx
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h0T | hbi
      · simp only [Finset.mem_insert, Finset.mem_singleton] at h0T
        rcases h0T with rfl | rfl
        exacts [⟨le_rfl, hT_pos.le⟩, ⟨hT_pos.le, le_rfl⟩]
      · obtain ⟨g, _, hg_mem⟩ := Finset.mem_biUnion.mp hbi
        split_ifs at hg_mem with hne
        · have hs := (hIg_spec g).2 hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at hg_mem
          rcases hg_mem with rfl | rfl
          exacts [hs.1.1, hs.2.1.1]
        · exact absurd hg_mem (Finset.notMem_empty _)
    have hcard_ge2 : 2 ≤ S_feas.card := by
      have hsub2 : ({0, T} : Finset ℝ) ⊆ S_feas := Finset.subset_union_left
      have h2 : ({0, T} : Finset ℝ).card = 2 := Finset.card_pair hT_pos.ne
      exact h2 ▸ Finset.card_le_card hsub2
    let R := S_feas.card - 1
    have hR_pos : 0 < R := by omega
    have hcard_R : S_feas.card = R + 1 := by omega
    let uEmb : Fin (R + 1) ↪o ℝ := S_feas.orderEmbOfFin hcard_R
    have hu0 : uEmb 0 = 0 := by
      change (S_feas.orderEmbOfFin hcard_R) ⟨0, Nat.succ_pos R⟩ = 0
      rw [Finset.orderEmbOfFin_zero]
      exact le_antisymm (Finset.min'_le _ _ h0_S) (hS_sub (S_feas.min'_mem _)).1
    have huR : uEmb (Fin.last R) = T := by
      change (S_feas.orderEmbOfFin hcard_R) ⟨R, Nat.lt_succ_self R⟩ = T
      rw [show (⟨R, Nat.lt_succ_self R⟩ : Fin (R + 1)) =
        ⟨(R + 1) - 1, Nat.sub_lt (Nat.succ_pos R) Nat.zero_lt_one⟩ from Fin.ext (by simp),
        Finset.orderEmbOfFin_last hcard_R (Nat.succ_pos R)]
      exact le_antisymm (hS_sub (S_feas.max'_mem _)).2 (Finset.le_max' _ _ hT_S)
    have hcell_feas : ∀ (r : Fin R) (g : G),
        (Set.Ioo (uEmb r.castSucc) (uEmb r.succ) ∩ Ig g).Nonempty →
        Set.Icc (uEmb r.castSucc) (uEmb r.succ) ⊆ Ig g := fun r g ⟨x, hx_oo, hx_Ig⟩ => by
      have hne : (Ig g).Nonempty := ⟨x, hx_Ig⟩
      obtain ⟨hinf_m, hsup_m, hIg_eq⟩ := (hIg_spec g).2 hne
      have hinf_S : sInf (Ig g) ∈ S_feas := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, by simp [hne]⟩)
      have hsup_S : sSup (Ig g) ∈ S_feas := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨g, Finset.mem_univ g, by simp [hne]⟩)
      have hnot_oo : ∀ y ∈ S_feas, y ∉ Set.Ioo (uEmb r.castSucc) (uEmb r.succ) :=
        fun y hy hy_oo => by
          obtain ⟨k, rfl⟩ := ((S_feas.range_orderEmbOfFin hcard_R).symm ▸
            Finset.mem_coe.mpr hy : y ∈ Set.range uEmb)
          have h1 := uEmb.lt_iff_lt.mp hy_oo.1; have h2 := uEmb.lt_iff_lt.mp hy_oo.2
          rw [Fin.lt_def, Fin.val_castSucc] at h1; rw [Fin.lt_def, Fin.val_succ] at h2; omega
      have hlo : sInf (Ig g) ≤ uEmb r.castSucc := by
        by_contra hgt; push Not at hgt
        have hle_x : sInf (Ig g) ≤ x := (hIg_eq ▸ hx_Ig).1
        exact hnot_oo _ hinf_S ⟨hgt, hle_x.trans_lt hx_oo.2⟩
      have hhi : uEmb r.succ ≤ sSup (Ig g) := by
        by_contra hlt; push Not at hlt
        have hge_x : x ≤ sSup (Ig g) := (hIg_eq ▸ hx_Ig).2
        exact hnot_oo _ hsup_S ⟨hx_oo.1.trans_le hge_x, hlt⟩
      rw [hIg_eq]; exact Set.Icc_subset_Icc hlo hhi
    let Pmax : ℝ := m.ambientPressure m.zMax - m.w
    have hPmax_pos : 0 < Pmax := m.ambientPressure_sub_w_pos m.hzMax
    let C_coord : ℝ := ∑ p : Fin m.n × InertSpecies,
      m.rateSpecies p.1 p.2 * ((m.rateSpecies p.1 p.2 * Pmax + m.gamma * m.zDotMax) * T ^ 2 +
        Pmax * T)
    have hCc_nn : 0 ≤ C_coord := Finset.sum_nonneg fun p _ => by
      have hk := (m.rateSpecies_pos p.1 p.2).le
      have hg := m.hgamma.le; have hzd := m.hzDotMax.le; positivity
    let C_tot : ℝ := (T * Lr + Lpsi) * C_coord
    have hCtot_nn : 0 ≤ C_tot := mul_nonneg (by positivity) hCc_nn
    let K : ℕ := Nat.ceil (C_tot / ε) + 1
    have hK_pos : 0 < K := Nat.succ_pos _
    have hKR_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hCtot_div : C_tot / (K : ℝ) ≤ ε := by
      rw [div_le_iff₀ hKR_pos]
      have h1 : C_tot / ε < (K : ℝ) :=
        (Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)
      exact ((div_lt_iff₀ hε).mp h1).le.trans_eq (mul_comm _ _)
    let blk : Fin (R * K + 1) → ℝ := fun idx =>
      if h : idx.1 < R * K then
        let r : Fin R := ⟨idx.1 / K, Nat.div_lt_of_lt_mul (by linarith)⟩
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
            have h1 : m0.1 + 1 = (m0.1 % K + 1) + r.1 * K := by
              rw [mul_comm r.1 K]; omega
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
          · have hm1_lt : m0.1 + 1 < R * K :=
              hm1_eq ▸ Nat.mul_lt_mul_of_pos_right hr1_lt hK_pos
            dsimp only [blk]; rw [Fin.val_succ, dite_eq_left hm1_lt]
            have hdiv1 : (m0.1 + 1) / K = r.1 + 1 := by
              rw [hm1_eq, Nat.mul_div_cancel _ hK_pos]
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
    have hblk_strict : StrictMono blk := msd_strictMono_fin hblk_lt
    have hblk_mem : ∀ idx : Fin (R * K + 1), blk idx ∈ Set.Icc 0 T := fun idx =>
      ⟨hblk0 ▸ hblk_strict.monotone (Fin.zero_le idx),
       (hblk_strict.monotone (Fin.le_last idx)).trans_eq hblk_last⟩
    have hblk_len_le : ∀ m0 : Fin (R * K),
        blk m0.succ - blk m0.castSucc ≤ T / (K : ℝ) := fun m0 => by
      obtain ⟨hst, _, _⟩ := hblk_step m0
      rw [hst]
      let r : Fin R := ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by linarith [m0.2])⟩
      have hlo : 0 ≤ uEmb r.castSucc := hu0 ▸ uEmb.monotone (Fin.zero_le _)
      have hhi : uEmb r.succ ≤ T := (uEmb.monotone (Fin.le_last _)).trans_eq huR
      exact div_le_div_of_nonneg_right (by linarith) hKR_pos.le
    let L := Fintype.card G
    obtain ⟨gAny⟩ := m.nonempty_of_model
    have hL_pos : 0 < L := Fintype.card_pos_iff.mpr ⟨gAny⟩
    let eG : Fin L ≃ G := (Fintype.equivFin G).symm
    have halpha_int : ∀ g : G, IntervalIntegrable (fun s => q.alpha s g) volume 0 T := fun g =>
      intervalIntegrable_iff.mpr <| Set.uIoc_of_le hT_pos.le ▸ MeasureTheory.Integrable.mono'
        (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 1))
        ((q.halpha_meas g).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
        ((ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
          (q.halpha_nonneg.and q.halpha_sum)).mono fun s hs => by
          rw [Real.norm_of_nonneg (hs.1 g)]
          exact (Finset.single_le_sum (fun j _ => hs.1 j) (Finset.mem_univ g)).trans_eq hs.2)
    let w : Fin (R * K) → Fin L → ℝ := fun m0 l =>
      ∫ s in blk m0.castSucc..blk m0.succ, q.alpha s (eG l)
    have hw_nn : ∀ m0 l, 0 ≤ w m0 l := fun m0 l => by
      have hm_le := (hblk_lt m0).le
      have hsub : Set.Icc (blk m0.castSucc) (blk m0.succ) ⊆ Set.Icc 0 T :=
        Set.Icc_subset_Icc (hblk_mem m0.castSucc).1 (hblk_mem m0.succ).2
      exact intervalIntegral.integral_nonneg_of_ae_restrict hm_le
        ((ae_restrict_of_ae_restrict_of_subset hsub q.halpha_nonneg).mono fun _ h => h (eG l))
    have hw_sum : ∀ m0 : Fin (R * K), ∑ l : Fin L, w m0 l = blk m0.succ - blk m0.castSucc :=
      fun m0 => by
        have hm_le := (hblk_lt m0).le
        have hsub : Set.uIcc (blk m0.castSucc) (blk m0.succ) ⊆ Set.uIcc 0 T := by
          rw [Set.uIcc_of_le hm_le, Set.uIcc_of_le hT_pos.le]
          exact Set.Icc_subset_Icc (hblk_mem m0.castSucc).1 (hblk_mem m0.succ).2
        dsimp only [w]
        rw [← intervalIntegral.integral_finsetSum fun l _ => (halpha_int (eG l)).mono_set hsub]
        have hcon : ∫ s in blk m0.castSucc..blk m0.succ, ∑ l : Fin L, q.alpha s (eG l) =
            ∫ _ in blk m0.castSucc..blk m0.succ, (1 : ℝ) := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [Set.uIoc_of_le hm_le]
          have hsub_oc : Set.Ioc (blk m0.castSucc) (blk m0.succ) ⊆ Set.Icc 0 T :=
            Set.Ioc_subset_Icc_self.trans
              (Set.Icc_subset_Icc (hblk_mem m0.castSucc).1 (hblk_mem m0.succ).2)
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp q.halpha_sum] with s hs hsm
          exact (Fintype.sum_equiv eG _ _ fun _ => rfl).trans (hs (hsub_oc hsm))
        rw [hcon, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hw_feas : ∀ (m0 : Fin (R * K)) (l : Fin L), 0 < w m0 l →
        ∀ s ∈ Set.Icc (blk m0.castSucc) (blk m0.succ), m.IsFeasibleGas (q.z s) (eG l) :=
      fun m0 l hw_pos => by
        let r : Fin R := ⟨m0.1 / K, Nat.div_lt_of_lt_mul (by linarith [m0.2])⟩
        obtain ⟨_, hr_lo, hr_hi⟩ := hblk_step m0
        suffices hne_oo : (Set.Ioo (uEmb r.castSucc) (uEmb r.succ) ∩ Ig (eG l)).Nonempty by
          intro s hs
          exact (hcell_feas r (eG l) hne_oo ⟨hr_lo.trans hs.1, hs.2.trans hr_hi⟩).2
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        have hm_le := (hblk_lt m0).le
        have hsub_oc : Set.Ioc (blk m0.castSucc) (blk m0.succ) ⊆ Set.Icc 0 T :=
          Set.Ioc_subset_Icc_self.trans
            (Set.Icc_subset_Icc (hblk_mem m0.castSucc).1 (hblk_mem m0.succ).2)
        have hzero : w m0 l = 0 := by
          dsimp only [w]
          rw [ ← intervalIntegral.integral_zero (a := blk m0.castSucc) (b := blk m0.succ)]
          refine intervalIntegral.integral_congr_ae ?_
          have hno_end : ∀ᵐ s : ℝ, s ≠ blk m0.succ := by simp [ae_iff, measure_singleton]
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp q.halpha_supp, hno_end]
            with s hsupp hne_end hs_uoc
          rw [Set.uIoc_of_le hm_le] at hs_uoc
          have hs_oo : s ∈ Set.Ioo (uEmb r.castSucc) (uEmb r.succ) :=
            ⟨hr_lo.trans_lt hs_uoc.1, (lt_of_le_of_ne hs_uoc.2 hne_end).trans_le hr_hi⟩
          exact hsupp (hsub_oc hs_uoc) (eG l) fun hf =>
            Set.eq_empty_iff_forall_notMem.mp hempty s ⟨hs_oo, hsub_oc hs_uoc, hf⟩
        linarith
    let Mtot := R * K * L
    have hj_div_lt : ∀ j : Fin Mtot, j.1 / L < R * K := fun j =>
      Nat.div_lt_of_lt_mul (by rw [mul_comm L (R * K)]; exact j.2)
    let τFine : Fin Mtot → ℝ := fun j =>
      w ⟨j.1 / L, hj_div_lt j⟩ ⟨j.1 % L, Nat.mod_lt j.1 hL_pos⟩
    let tFine : Fin (Mtot + 1) → ℝ := fun idx =>
      ∑ j : Fin Mtot, if j.1 < idx.1 then τFine j else 0
    have htFine_step : ∀ j : Fin Mtot, tFine j.succ - tFine j.castSucc = τFine j := fun j => by
      dsimp only [tFine]; rw [Fin.val_succ, Fin.val_castSucc, msd_prefix_sum_succ]; ring
    have htFine_mono : Monotone tFine := fun a b hab => Finset.sum_le_sum fun j _ => by
      by_cases hj : j.1 < b.1
      · by_cases hja : j.1 < a.1
        · rw [ite_eq_left hja, ite_eq_left hj]
        · rw [ite_eq_right hja, ite_eq_left hj]; exact hw_nn _ _
      · have hja : ¬ j.1 < a.1 := fun h => hj (lt_of_lt_of_le h hab)
        rw [ite_eq_right hja, ite_eq_right hj]
    have htFine_0 : tFine 0 = 0 := by simp [tFine]
    have htFine_blk : ∀ k (hk : k ≤ R * K),
        tFine ⟨k * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right L hk)⟩ =
          blk ⟨k, Nat.lt_succ_of_le hk⟩ := by
      intro k; induction k with
      | zero => intro _; simp [htFine_0, hblk0]
      | succ k ih =>
        intro hk
        let m0 : Fin (R * K) := ⟨k, hk⟩
        have hdiff := msd_block_sum τFine m0
        change tFine ⟨(k + 1) * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right L hk)⟩ -
          tFine ⟨k * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right L (Nat.le_of_succ_le hk))⟩ = _
          at hdiff
        have hm_lt : ∀ l : Fin L, k * L + l.1 < Mtot := fun l =>
          calc k * L + l.1 < k * L + L := Nat.add_lt_add_left l.2 _
            _ = (k + 1) * L := by rw [Nat.add_mul, one_mul]
            _ ≤ (R * K) * L := Nat.mul_le_mul_right L hk
        have hrhs : (∑ l : Fin L, τFine ⟨k * L + l.1, hm_lt l⟩) =
            blk m0.succ - blk m0.castSucc := by
          refine (Finset.sum_congr rfl fun l _ => ?_).trans (hw_sum m0)
          dsimp only [τFine]
          have hd : (k * L + l.1) / L = k := by
            rw [mul_comm k L, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt l.2, add_zero]
          have hm : (k * L + l.1) % L = l.1 := by
            rw [add_comm, mul_comm k L, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2]
          congr 1
          · exact Fin.ext hd
          · exact Fin.ext hm
        have hdiff_r : tFine ⟨(k + 1) * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right L hk)⟩ -
            tFine ⟨k * L, Nat.lt_succ_of_le (Nat.mul_le_mul_right L (Nat.le_of_succ_le hk))⟩ =
            blk m0.succ - blk m0.castSucc := hdiff.trans hrhs
        have hprev := ih (Nat.le_of_succ_le hk)
        have hc_eq : blk m0.castSucc = blk ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩ :=
          congrArg blk (Fin.ext rfl)
        have hs_eq : blk m0.succ = blk ⟨k + 1, Nat.lt_succ_of_le hk⟩ :=
          congrArg blk (Fin.ext rfl)
        linarith
    have htFine_last : tFine (Fin.last Mtot) = T :=
      (htFine_blk (R * K) le_rfl).trans hblk_last
    have htFine_in_blk : ∀ j : Fin Mtot,
        let m0 : Fin (R * K) := ⟨j.1 / L, hj_div_lt j⟩
        blk m0.castSucc ≤ tFine j.castSucc ∧ tFine j.succ ≤ blk m0.succ := fun j => by
      let m0 : Fin (R * K) := ⟨j.1 / L, hj_div_lt j⟩
      have hdiv_mod : L * m0.1 + j.1 % L = j.1 := Nat.div_add_mod j.1 L
      have hmod_lt : j.1 % L < L := Nat.mod_lt j.1 hL_pos
      have hlo_idx : m0.1 * L ≤ j.1 := by rw [mul_comm m0.1 L]; omega
      have hhi_idx : j.1 + 1 ≤ (m0.1 + 1) * L := by
        rw [Nat.add_mul, one_mul, mul_comm m0.1 L]; omega
      have hb_lo := htFine_blk m0.1 m0.2.le
      have hb_hi := htFine_blk (m0.1 + 1) (Nat.succ_le_of_lt m0.2)
      exact ⟨hb_lo ▸ htFine_mono (Fin.mk_le_mk.mpr hlo_idx),
        (htFine_mono (Fin.mk_le_mk.mpr hhi_idx)).trans_eq hb_hi⟩
    let segGas : Fin Mtot → G := fun j => eG ⟨j.1 % L, Nat.mod_lt j.1 hL_pos⟩
    have hj_feas : ∀ j : Fin Mtot, tFine j.castSucc < tFine j.succ →
        ∀ s ∈ Set.Icc (tFine j.castSucc) (tFine j.succ), m.IsFeasibleGas (q.z s) (segGas j) :=
      fun j hlt s hs => by
        have hstep := htFine_step j
        have hw_pos : 0 < τFine j := by linarith
        have hbounds := htFine_in_blk j
        exact hw_feas _ _ hw_pos s ⟨hbounds.1.trans hs.1, hs.2.trans hbounds.2⟩
    obtain ⟨p, hp_tr, hp_g_seg⟩ : ∃ p : MultiSpeciesPureProfile m,
        p.toDepthTrajectory = q.toDepthTrajectory ∧
        ∀ j : Fin Mtot, ∀ s ∈ Set.Ioo (tFine j.castSucc) (tFine j.succ), p.g s = segGas j := by
      let Pset : Fin Mtot → Set ℝ := fun j => Set.Ioo (tFine j.castSucc) (tFine j.succ)
      let g0 : ℝ → G := fun s => m.envelopeSelector (clampedPath q.toDepthTrajectory s)
      let gFun : ℝ → G := msdPwGas g0 Pset segGas (List.finRange Mtot)
      have hP_uniq : ∀ (a b : Fin Mtot) {s : ℝ}, s ∈ Pset a → s ∈ Pset b → a = b :=
        fun a b {s} ha hb => by
          by_contra hne; rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · linarith [ha.2, hb.1, htFine_mono (Fin.succ_le_castSucc_iff.mpr hlt)]
          · linarith [hb.2, ha.1, htFine_mono (Fin.succ_le_castSucc_iff.mpr hgt)]
      have hg_seg : ∀ j : Fin Mtot, ∀ s ∈ Set.Ioo (tFine j.castSucc) (tFine j.succ),
          gFun s = segGas j := fun j s hs =>
        msdPwGas_eq_of_mem g0 Pset segGas (List.finRange Mtot) (List.mem_finRange j) hs
          fun b _ hb => (hP_uniq j b hs hb).symm
      let pPure : PureProfile m.toDecompressionModel :=
        { toDepthTrajectory := q.toDepthTrajectory
          g := gFun
          hg_meas := msdPwGas_measurable
            (m.envelopeSelector_measurable.comp (clampedPath_measurable q.toDepthTrajectory))
            Pset segGas (List.finRange Mtot) fun _ _ => measurableSet_Ioo
          hg_feas := (ae_restrict_mem measurableSet_Icc).mono fun s hs => by
            by_cases hex : ∃ j : Fin Mtot, s ∈ Pset j
            · obtain ⟨j, hj⟩ := hex
              rw [hg_seg j s hj]
              exact hj_feas j (hj.1.trans hj.2) s ⟨hj.1.le, hj.2.le⟩
            · push Not at hex
              dsimp only [gFun]
              rw [msdPwGas_eq_default g0 Pset segGas (List.finRange Mtot) fun b _ => hex b]
              dsimp only [g0]; rw [clampedPath_eq_on q.toDepthTrajectory hs]
              exact (m.envelopeSelector_isMinInertGas (q.hz_range s hs)).1 }
      exact ⟨⟨pPure⟩, rfl, hg_seg⟩
    have hp_hor : p.horizon = T := congrArg DepthTrajectory.horizon hp_tr
    have hp_z : p.z = q.z := congrArg DepthTrajectory.z hp_tr
    have hfp_blk_zero : ∀ (sp : InertSpecies) (m0 : Fin (R * K)),
        ∫ s in blk m0.castSucc..blk m0.succ,
          (m.speciesFrac sp (p.g s) - ∑ g : G, q.alpha s g * m.speciesFrac sp g) = 0 :=
      fun sp m0 => by
        have hm_le := (hblk_lt m0).le
        have hsub : Set.uIcc (blk m0.castSucc) (blk m0.succ) ⊆ Set.uIcc 0 T := by
          rw [Set.uIcc_of_le hm_le, Set.uIcc_of_le hT_pos.le]
          exact Set.Icc_subset_Icc (hblk_mem m0.castSucc).1 (hblk_mem m0.succ).2
        have hfp_int : IntervalIntegrable (fun s => m.speciesFrac sp (p.g s)) volume 0 T :=
          intervalIntegrable_iff.mpr <| Set.uIoc_of_le hT_pos.le ▸ MeasureTheory.Integrable.mono'
            (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 1))
            (((Measurable.of_discrete : Measurable (m.speciesFrac sp)).comp
              p.hg_meas).aestronglyMeasurable)
            (Eventually.of_forall fun s => by
              rw [Real.norm_of_nonneg (m.speciesFrac_nonneg sp _)]
              exact m.speciesFrac_le_one sp _)
        have hfq_int : IntervalIntegrable (fun s => ∑ g : G, q.alpha s g * m.speciesFrac sp g)
            volume 0 T := by
          convert IntervalIntegrable.sum Finset.univ fun g _ =>
            (halpha_int g).mul_const (m.speciesFrac sp g) using 1
          ext s; simp
        rw [intervalIntegral.integral_sub (hfp_int.mono_set hsub) (hfq_int.mono_set hsub)]
        have hq_val : ∫ s in blk m0.castSucc..blk m0.succ,
            (∑ g : G, q.alpha s g * m.speciesFrac sp g) =
            ∑ l : Fin L, m.speciesFrac sp (eG l) * w m0 l := by
          have hrw : (fun s => ∑ g : G, q.alpha s g * m.speciesFrac sp g) =
              fun s => ∑ l : Fin L, m.speciesFrac sp (eG l) * q.alpha s (eG l) := by
            ext s
            exact (Fintype.sum_equiv eG _ _ fun l => mul_comm (m.speciesFrac sp (eG l)) _).symm
          rw [hrw, intervalIntegral.integral_finsetSum fun l _ =>
            ((halpha_int (eG l)).mono_set hsub).const_mul _]
          exact Finset.sum_congr rfl fun l _ => intervalIntegral.integral_const_mul _ _
        have hm0_l_le : ∀ k ≤ L, m0.1 * L + k ≤ Mtot := fun k hk =>
          calc m0.1 * L + k ≤ m0.1 * L + L := Nat.add_le_add_left hk _
            _ = (m0.1 + 1) * L := by rw [Nat.add_mul, one_mul]
            _ ≤ (R * K) * L := Nat.mul_le_mul_right L m0.2
        have hm0_l_lt : ∀ l : Fin L, m0.1 * L + l.1 < Mtot := fun l =>
          calc m0.1 * L + l.1 < m0.1 * L + L := Nat.add_lt_add_left l.2 _
            _ = (m0.1 + 1) * L := by rw [Nat.add_mul, one_mul]
            _ ≤ (R * K) * L := Nat.mul_le_mul_right L m0.2
        let subT : Fin (L + 1) → ℝ := fun l =>
          tFine ⟨m0.1 * L + l.1, Nat.lt_succ_of_le (hm0_l_le l.1 (Nat.le_of_lt_succ l.2))⟩
        have hsubT_mono : Monotone subT := fun a b hab =>
          htFine_mono (Fin.mk_le_mk.mpr (Nat.add_le_add_left hab _))
        have hsubT_0 : subT 0 = blk m0.castSucc := by
          dsimp only [subT, Fin.val_zero, add_zero]
          exact (htFine_blk m0.1 m0.2.le).trans (congrArg blk (Fin.ext rfl))
        have hsubT_L : subT (Fin.last L) = blk m0.succ := by
          have h := htFine_blk (m0.1 + 1) (Nat.succ_le_of_lt m0.2)
          dsimp only [subT, Fin.val_last]
          have hidx : (⟨m0.1 * L + L,
              Nat.lt_succ_of_le (hm0_l_le L le_rfl)⟩ : Fin (Mtot + 1)) =
              ⟨(m0.1 + 1) * L, Nat.lt_succ_of_le
                (Nat.mul_le_mul_right L (Nat.succ_le_of_lt m0.2))⟩ :=
            Fin.ext (by dsimp only; rw [Nat.add_mul, one_mul])
          rw [hidx, h]; exact congrArg blk (Fin.ext rfl)
        have hp_val : ∫ s in blk m0.castSucc..blk m0.succ, m.speciesFrac sp (p.g s) =
            ∑ l : Fin L, m.speciesFrac sp (eG l) * w m0 l := by
          rw [← hsubT_0, ← hsubT_L, sum_integral_fin_partition hsubT_mono
            (by rw [hsubT_0, hsubT_L]; exact hfp_int.mono_set hsub)]
          refine Finset.sum_congr rfl fun l _ => ?_
          let j : Fin Mtot := ⟨m0.1 * L + l.1, hm0_l_lt l⟩
          have hj_c : subT l.castSucc = tFine j.castSucc := rfl
          have hj_s : subT l.succ = tFine j.succ := rfl
          have hj_div : j.1 / L = m0.1 := by
            dsimp only [j]
            rw [mul_comm m0.1 L, Nat.mul_add_div hL_pos, Nat.div_eq_of_lt l.2, add_zero]
          have hj_mod : j.1 % L = l.1 := by
            dsimp only [j]
            rw [add_comm, mul_comm m0.1 L, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l.2]
          have hj_len : tFine j.succ - tFine j.castSucc = w m0 l := by
            rw [htFine_step j]; dsimp only [τFine]
            congr 1; exacts [Fin.ext hj_div, Fin.ext hj_mod]
          have hj_gas : segGas j = eG l := by dsimp only [segGas]; congr 1; exact Fin.ext hj_mod
          rw [hj_c, hj_s]
          rcases eq_or_lt_of_le (htFine_mono (Fin.castSucc_le_succ j)) with heq | hlt
          · have hw0 : w m0 l = 0 := by linarith [hj_len]
            rw [heq, intervalIntegral.integral_same, hw0, mul_zero]
          · have hcon : ∫ s in tFine j.castSucc..tFine j.succ, m.speciesFrac sp (p.g s) =
                ∫ _ in tFine j.castSucc..tFine j.succ, m.speciesFrac sp (eG l) := by
              refine intervalIntegral.integral_congr_ae ?_
              have hne_end : ∀ᵐ s : ℝ, s ≠ tFine j.succ := by simp [ae_iff, measure_singleton]
              filter_upwards [hne_end] with s hs_ne hs_uoc
              rw [Set.uIoc_of_le hlt.le] at hs_uoc
              rw [hp_g_seg j s ⟨hs_uoc.1, lt_of_le_of_ne hs_uoc.2 hs_ne⟩, hj_gas]
            rw [hcon, intervalIntegral.integral_const, smul_eq_mul, hj_len, mul_comm]
        rw [hp_val, hq_val, sub_self]
    have hstate_l1 : ∀ t ∈ Set.Icc 0 T,
        ∑ i : Fin m.n, |p.tissueState t i - q.tissueState t i| ≤ C_coord / (K : ℝ) :=
      fun t ht => by
        have hsum_le : ∑ i : Fin m.n, |p.tissueState t i - q.tissueState t i| ≤
            ∑ idx : Fin m.n × InertSpecies, |p.speciesState t idx - q.speciesState t idx| := by
          rw [MultiSpeciesPureProfile.tissueState_def, MultiSpeciesRelaxedProfile.tissueState_def,
            Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun i _ => ?_
          rw [m.totalInertPressure_apply, m.totalInertPressure_apply, ← Finset.sum_sub_distrib]
          exact Finset.abs_sum_le_sum_abs _ _
        refine hsum_le.trans ?_
        dsimp only [C_coord]
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun idx _ => ?_
        let k := m.rateSpecies idx.1 idx.2
        have hk_pos : 0 < k := m.rateSpecies_pos idx.1 idx.2
        let sp := idx.2
        let Φ : ℝ → ℝ := fun u => Real.exp (-k * (t - u)) * (m.ambientPressure (q.z u) - m.w)
        let df : ℝ → ℝ :=
          fun u => m.speciesFrac sp (p.g u) - ∑ g : G, q.alpha u g * m.speciesFrac sp g
        have hsub_t : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
          rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT_pos.le]; exact Set.Icc_subset_Icc_right ht.2
        have he_c : ContinuousOn (fun u => Real.exp (-k * (t - u))) (Set.uIcc 0 t) :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
        have hdiff_eq : p.speciesState t idx - q.speciesState t idx =
            k * ∫ u in (0 : ℝ)..t, Φ u * df u := by
          rw [MultiSpeciesPureProfile.speciesState_def, MultiSpeciesRelaxedProfile.speciesState_def,
            m.speciesPath_apply, m.speciesPath_apply, msd_tissueCoord_val, msd_tissueCoord_val]
          have hi1 :=
            ((hp_hor ▸ p.drivingInput_intervalIntegrable sp).mono_set hsub_t).continuousOn_mul he_c
          have hi2 := ((q.drivingInput_intervalIntegrable sp).mono_set hsub_t).continuousOn_mul he_c
          have hrw : (fun u => Real.exp (-k * (t - u)) * p.drivingInput sp u -
                Real.exp (-k * (t - u)) * q.drivingInput sp u) =
              fun u => Φ u * df u := by
            ext u; dsimp only [Φ, df]
            rw [MultiSpeciesPureProfile.drivingInput_def, hp_z,
              MultiSpeciesRelaxedProfile.drivingInput_def, m.inspiredSpecies_def]
            have hsum_q : (∑ g : G, q.alpha u g * m.inspiredSpecies sp g (q.z u)) =
                (∑ g : G, q.alpha u g * m.speciesFrac sp g) *
                  (m.ambientPressure (q.z u) - m.w) := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun g _ => by rw [m.inspiredSpecies_def]; ring
            rw [hsum_q]; change _ * (_ * (m.ambientPressure (q.z u) - m.w)) - _ = _; ring
          change (Real.exp (-k * t) * m.pInitSpecies.ofLp idx +
              k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * p.drivingInput sp s) -
            (Real.exp (-k * t) * m.pInitSpecies.ofLp idx +
              k * ∫ s in (0 : ℝ)..t, Real.exp (-k * (t - s)) * q.drivingInput sp s) = _
          rw [show ∀ a b c : ℝ, (a + k * b) - (a + k * c) = k * (b - c) from fun a b c => by ring,
            ← intervalIntegral.integral_sub hi1 hi2, hrw]
        have hdf_int : IntervalIntegrable df volume 0 T := by
          have hfp_int : IntervalIntegrable (fun s => m.speciesFrac sp (p.g s)) volume 0 T :=
            intervalIntegrable_iff.mpr <| Set.uIoc_of_le hT_pos.le ▸ MeasureTheory.Integrable.mono'
              (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := 1))
              (((Measurable.of_discrete : Measurable (m.speciesFrac sp)).comp
                p.hg_meas).aestronglyMeasurable)
              (Eventually.of_forall fun s => by
                rw [Real.norm_of_nonneg (m.speciesFrac_nonneg sp _)]
                exact m.speciesFrac_le_one sp _)
          have hfq_int : IntervalIntegrable (fun s => ∑ g : G, q.alpha s g * m.speciesFrac sp g)
              volume 0 T := by
            convert IntervalIntegrable.sum Finset.univ fun g _ =>
              (halpha_int g).mul_const (m.speciesFrac sp g) using 1
            ext s; simp
          exact hfp_int.sub hfq_int
        have hΦ_cont : ContinuousOn Φ (Set.Icc 0 T) :=
          (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
            ((continuousOn_const.add (continuousOn_const.mul q.z_continuousOn)).sub
              continuousOn_const)
        have hΦdf_int : IntervalIntegrable (fun u => Φ u * df u) volume 0 T :=
          hdf_int.continuousOn_mul (Set.uIcc_of_le hT_pos.le ▸ hΦ_cont)
        have hdf_abs : ∀ᵐ u ∂volume.restrict (Set.Icc 0 T), |df u| ≤ 1 := by
          filter_upwards [q.halpha_nonneg, q.halpha_sum] with u hnn hsum
          dsimp only [df]
          have hfp_0 : 0 ≤ m.speciesFrac sp (p.g u) := m.speciesFrac_nonneg sp _
          have hfp_1 : m.speciesFrac sp (p.g u) ≤ 1 := m.speciesFrac_le_one sp _
          have hfq_0 : 0 ≤ ∑ g : G, q.alpha u g * m.speciesFrac sp g :=
            Finset.sum_nonneg fun g _ => mul_nonneg (hnn g) (m.speciesFrac_nonneg sp g)
          have hfq_1 : (∑ g : G, q.alpha u g * m.speciesFrac sp g) ≤ 1 :=
            (Finset.sum_le_sum fun g _ => mul_le_of_le_one_right (hnn g)
              (m.speciesFrac_le_one sp g)).trans_eq hsum
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have hΦ_bnd : ∀ u ∈ Set.Icc 0 t, |Φ u| ≤ Pmax := fun u hu => by
          have huT : u ∈ Set.Icc 0 T := ⟨hu.1, hu.2.trans ht.2⟩
          dsimp only [Φ]
          rw [abs_mul, abs_of_pos (Real.exp_pos _),
            abs_of_pos (m.ambientPressure_sub_w_pos (q.hz_range u huT).1)]
          have hexp1 : Real.exp (-k * (t - u)) ≤ 1 :=
            Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk_pos.le) (sub_nonneg.mpr hu.2))
          have hp_le : m.ambientPressure (q.z u) - m.w ≤ Pmax :=
            sub_le_sub_right (m.ambientPressure_mono (q.hz_range u huT).2) m.w
          exact (mul_le_of_le_one_left (m.ambientPressure_sub_w_pos (q.hz_range u huT).1).le
            hexp1).trans hp_le
        let LΦ : ℝ := k * Pmax + m.gamma * m.zDotMax
        have hLΦ_pos : 0 < LΦ := by have := m.hgamma; have := m.hzDotMax; positivity
        have hΦ_lip : ∀ u₁ ∈ Set.Icc 0 t, ∀ u₂ ∈ Set.Icc 0 t,
            |Φ u₁ - Φ u₂| ≤ LΦ * |u₁ - u₂| := fun u₁ hu₁ u₂ hu₂ => by
          have hu₁T : u₁ ∈ Set.Icc 0 T := ⟨hu₁.1, hu₁.2.trans ht.2⟩
          have hu₂T : u₂ ∈ Set.Icc 0 T := ⟨hu₂.1, hu₂.2.trans ht.2⟩
          dsimp only [Φ]
          have hexp_diff : |Real.exp (-k * (t - u₁)) - Real.exp (-k * (t - u₂))| ≤
              k * |u₁ - u₂| := by
            have h1 := msd_abs_exp_neg_sub_le (a := k * (t - u₁)) (b := k * (t - u₂))
              (mul_nonneg hk_pos.le (sub_nonneg.mpr hu₁.2))
              (mul_nonneg hk_pos.le (sub_nonneg.mpr hu₂.2))
            simpa only [neg_mul, show k * (t - u₁) - k * (t - u₂) = -k * (u₁ - u₂) by ring,
              abs_mul, abs_neg, abs_of_pos hk_pos] using h1
          have hp2_le : |m.ambientPressure (q.z u₂) - m.w| ≤ Pmax := by
            rw [abs_of_pos (m.ambientPressure_sub_w_pos (q.hz_range u₂ hu₂T).1)]
            exact sub_le_sub_right (m.ambientPressure_mono (q.hz_range u₂ hu₂T).2) m.w
          have hexp1_le : |Real.exp (-k * (t - u₁))| ≤ 1 := by
            rw [abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk_pos.le) (sub_nonneg.mpr hu₁.2))
          have hz_lip := (q.z_lipschitzOnWith m.hzDotMax.le).dist_le_mul u₁ hu₁T u₂ hu₂T
          rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ m.hzDotMax.le] at hz_lip
          have hp_diff : |(m.ambientPressure (q.z u₁) - m.w) -
              (m.ambientPressure (q.z u₂) - m.w)| ≤ m.gamma * m.zDotMax * |u₁ - u₂| := by
            rw [msd_ambientPressure_val, msd_ambientPressure_val,
              show m.pSurf + m.gamma * q.z u₁ - m.w - (m.pSurf + m.gamma * q.z u₂ - m.w) =
                m.gamma * (q.z u₁ - q.z u₂) by ring, abs_mul, abs_of_pos m.hgamma]
            exact (mul_le_mul_of_nonneg_left hz_lip m.hgamma.le).trans_eq (by ring)
          have hsplit : Real.exp (-k * (t - u₁)) * (m.ambientPressure (q.z u₁) - m.w) -
              Real.exp (-k * (t - u₂)) * (m.ambientPressure (q.z u₂) - m.w) =
              (Real.exp (-k * (t - u₁)) - Real.exp (-k * (t - u₂))) *
                (m.ambientPressure (q.z u₂) - m.w) +
              Real.exp (-k * (t - u₁)) * ((m.ambientPressure (q.z u₁) - m.w) -
                (m.ambientPressure (q.z u₂) - m.w)) := by ring
          rw [hsplit]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have ht1 : |Real.exp (-k * (t - u₁)) - Real.exp (-k * (t - u₂))| *
              |m.ambientPressure (q.z u₂) - m.w| ≤ (k * |u₁ - u₂|) * Pmax :=
            mul_le_mul hexp_diff hp2_le (abs_nonneg _) (mul_nonneg hk_pos.le (abs_nonneg _))
          have ht2 : |Real.exp (-k * (t - u₁))| *
              |(m.ambientPressure (q.z u₁) - m.w) - (m.ambientPressure (q.z u₂) - m.w)| ≤
              1 * (m.gamma * m.zDotMax * |u₁ - u₂|) :=
            mul_le_mul hexp1_le hp_diff (abs_nonneg _) zero_le_one
          dsimp only [LΦ]; linarith
        have hint_bound := msd_osc_integral_bound hT_pos ht hKR_pos hPmax_pos hLΦ_pos
          blk hblk0 hblk_last hblk_lt hblk_strict hblk_mem hblk_len_le hdf_int hΦdf_int hdf_abs
          hΦ_bnd hΦ_lip (hfp_blk_zero sp)
        rw [hdiff_eq, abs_mul, abs_of_pos hk_pos]
        exact (mul_le_mul_of_nonneg_left hint_bound hk_pos.le).trans_eq (mul_div_assoc _ _ _).symm
    have hR_diff : |p.totalRisk - q.totalRisk| ≤ ε := by
      rw [MultiSpeciesPureProfile.totalRisk_def, MultiSpeciesRelaxedProfile.totalRisk_def, hp_hor]
      have hd := ms_risk_diff_le_of_sup_dist m hT_pos.le hLz_nn hLr_nn hLpsi_nn hLz hLr hLpsi
        (fun t ht => hp_z ▸ q.hz_range t ht) (fun t ht => q.hz_range t ht)
        (fun t ht => p.tissueState_mem_reachableBoxMS (hp_hor.symm ▸ ht))
        (fun t ht => q.tissueState_mem_reachableBoxMS ht)
        (by change IntervalIntegrable _ volume 0 T
            rw [← hp_hor]; exact p.runningPenalty_intervalIntegrable)
        q.runningPenalty_intervalIntegrable
        (fun t _ => by rw [hp_z, sub_self, abs_zero]) hstate_l1
      refine hd.trans ?_
      have heq : T * (Lz * 0 + Lr * (C_coord / (K : ℝ))) + Lpsi * (C_coord / (K : ℝ)) =
          C_tot / (K : ℝ) := by dsimp only [C_tot]; ring
      rw [heq]; exact hCtot_div
    refine ⟨p, hp_tr, hR_diff, fun {lam} hlam => ?_, Mtot, tFine, htFine_mono, htFine_0,
      hp_hor.symm ▸ htFine_last,
      fun j => ⟨segGas j, fun hlt s hs => hp_z.symm ▸ hj_feas j hlt s hs, hp_g_seg j⟩⟩
    rw [MultiSpeciesPureProfile.scalarCost_def, MultiSpeciesRelaxedProfile.scalarCost_def,
      hp_hor, show T + lam * p.totalRisk - (T + lam * q.totalRisk) =
        lam * (p.totalRisk - q.totalRisk) by ring, abs_mul, abs_of_nonneg hlam]
    exact mul_le_mul_of_nonneg_left hR_diff hlam

/-- **Chattering density and positive-slack cap purification (`prop:multi-structure`)**:
pure profiles are dense in the multi-species relaxed class on the exact same depth trajectory,
yielding zero scalarized relaxation gap `inf_pure J_λ = inf_relaxed J_λ` for every `λ ≥ 0` and
purification of any cap-feasible relaxed profile under arbitrary positive cap slack `δ > 0`. -/
theorem multiSpecies_chattering_density {G : Type*} [Fintype G] [MeasurableSpace G]
    [MeasurableSingletonClass G] (m : MultiSpeciesModel G) :
    (∀ (q : MultiSpeciesRelaxedProfile m) {ε : ℝ}, 0 < ε →
      ∃ p : MultiSpeciesPureProfile m,
        p.toDepthTrajectory = q.toDepthTrajectory ∧
        |p.totalRisk - q.totalRisk| ≤ ε ∧
        ∀ {lam : ℝ}, 0 ≤ lam → |p.scalarCost lam - q.scalarCost lam| ≤ lam * ε) ∧
    (∀ {lam : ℝ}, 0 ≤ lam →
      sInf {v : ℝ | ∃ p : MultiSpeciesPureProfile m, p.scalarCost lam = v} =
        sInf {v : ℝ | ∃ q : MultiSpeciesRelaxedProfile m, q.scalarCost lam = v}) ∧
    (∀ (q : MultiSpeciesRelaxedProfile m) {ρ δ : ℝ}, 0 < δ → q.totalRisk ≤ ρ →
      ∃ p : MultiSpeciesPureProfile m,
        p.toDepthTrajectory = q.toDepthTrajectory ∧ p.horizon = q.horizon ∧
        p.totalRisk ≤ ρ + δ) := by
  classical
  refine ⟨fun q {ε} hε => ?_, fun {lam} hlam => ?_, fun q {ρ δ} hδ hq => ?_⟩
  · obtain ⟨p, htr, hR, hJ, _⟩ := exists_piecewiseConstGas_near_relaxed q hε
    exact ⟨p, htr, hR, hJ⟩
  · let p0 : MultiSpeciesPureProfile m := ⟨noHoldProfile m.toDecompressionModel⟩
    have hbddP : BddBelow {v : ℝ | ∃ p : MultiSpeciesPureProfile m, p.scalarCost lam = v} :=
      ⟨0, fun _ ⟨p, hp⟩ => hp ▸ p.hhorizon.trans (p.horizon_le_scalarCost hlam)⟩
    have hbddR : BddBelow {v : ℝ | ∃ q : MultiSpeciesRelaxedProfile m, q.scalarCost lam = v} :=
      ⟨0, fun _ ⟨q, hq⟩ => hq ▸ q.hhorizon.trans (q.horizon_le_scalarCost hlam)⟩
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun η hη => ?_
      obtain ⟨v, ⟨q, hqv⟩, hq_lt⟩ :=
        (csInf_lt_iff hbddR ⟨p0.toRelaxed.scalarCost lam, p0.toRelaxed, rfl⟩).mp
          (lt_add_of_pos_right _ (half_pos hη))
      subst hqv
      let ε := η / (2 * (lam + 1))
      have hε : 0 < ε := div_pos hη (by positivity)
      obtain ⟨p, _, _, hJ, _⟩ := exists_piecewiseConstGas_near_relaxed q hε
      have hp_le : p.scalarCost lam ≤ q.scalarCost lam + η / 2 := by
        have h1 := (abs_le.mp (hJ hlam)).2
        have h2 : lam * ε ≤ η / 2 := by
          dsimp only [ε]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
          linarith
        linarith
      exact (csInf_le hbddP ⟨p, rfl⟩).trans_lt (by linarith)
    · refine le_csInf ⟨p0.scalarCost lam, p0, rfl⟩ fun v ⟨p, hpv⟩ => ?_
      subst hpv
      exact csInf_le hbddR ⟨p.toRelaxed, p.toRelaxed_scalarCost lam⟩
  · obtain ⟨p, htr, hR, _⟩ := exists_piecewiseConstGas_near_relaxed q hδ
    exact ⟨p, htr, congrArg DepthTrajectory.horizon htr, by linarith [(abs_le.mp hR).2]⟩

end Chattering

end Papers.arxiv_2510_17551
