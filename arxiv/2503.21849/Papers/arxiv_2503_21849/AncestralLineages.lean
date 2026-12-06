module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Mallein, Francesco Paparella,
   Emmanuel Schertzer, Zsófia Talyigás, "Selection of the fittest or selection of the luckiest:
   the emergence of Goodhart's law in evolution", arXiv:2503.21849 (v2),
   https://arxiv.org/abs/2503.21849v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2503_21849.Apriori
public import Papers.arxiv_2503_21849.Defs
public import Papers.arxiv_2503_21849.FullyPulled
public import Papers.arxiv_2503_21849.SemiPulled
public import Papers.arxiv_2503_21849.SlopeAndSpeed

import PaperLib.Data.EReal.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.EReal.Operations

/-!
# Ancestral Maps and Single-Lineage Asymptotics

This module formalizes the single-lineage ancestral structure (`lem: Ax`,
`thm:ancestralLineages`, and the associated remarks on $g(-c_1) < \gamma$ and the monotonicity
of $\mu \mapsto \chi(\mu, \gamma) = v_{\mathrm{s}} - s_{\mathrm{s}}$) of `arXiv:2503.21849v2`
under standard Lean axioms.

In `lem: Ax`, we record and prove the sharp Case-1 repair for the semi-pulled rightmost
argmax $A^+(x)$ when $K \mu = 2$ (i.e. $2/\mu \in \mathbb{N}$), $s < 0$, and
$x < s - (K + 1) v$, where the flat slope-$1$ segment of $g$ on $[d, s - K v]$ yields
$A^+(x) = s - K v$ rather than $\min(0, \max(x + v, d))$. We also establish the exact
conditions under which the literal paper formula $A^+(x) = \min(0, \max(x + v, d))$ holds.

## Main declarations

- `Papers.arxiv_2503_21849.mem_ancestralArgmaxSet_iff`,
  `Papers.arxiv_2503_21849.ancestralArgmaxSet_nonempty`,
  `Papers.arxiv_2503_21849.ancestralArgmaxSet_subset_Icc`,
  `Papers.arxiv_2503_21849.ancestralMin_le_ancestralMax`: general well-posedness and
  variational characterization of `ancestralArgmaxSet`, `ancestralMin`, and `ancestralMax`.
- `Papers.arxiv_2503_21849.lem_Ax_fullyPulled`,
  `Papers.arxiv_2503_21849.lem_Ax_semiPulled`,
  `Papers.arxiv_2503_21849.ancestralMax_eq_min_zero_max`,
  `Papers.arxiv_2503_21849.lem_Ax`: sharp characterization of $A(x)$ and $A^+(x)$.
- `Papers.arxiv_2503_21849.ancestralMin_monotoneOn`,
  `Papers.arxiv_2503_21849.ancestralMax_monotoneOn`,
  `Papers.arxiv_2503_21849.thm_ancestralLineages`: monotonicity and finite-time convergence
  of backward ancestral lineages.
- `Papers.arxiv_2503_21849.semiPulledWave_at_neg_ancestralWidth`,
  `Papers.arxiv_2503_21849.ancestralIntervalWidth_monotoneOn_mu`: ancestral bulk-separation
  and disorder monotonicity remarks.

## Source correspondence

Corresponds to `luckyArXiv.tex`:
- Section S.1 (`\label{thm:ancestralLineages}`, lines 747–754; Remark on $c_1$, lines 756–758,
  which in `v2` states $L < -c_1$ and for $\mu < 1$, $g(-c_1) < \gamma$).
- Section 4.5 (Remark on $\chi$ monotonicity, line 486).
- Section S.4.1 (`\label{lem: Ax}`, lines 1350–1365; proof of `thm:ancestralLineages`,
  lines 1396–1400).
-/

public section

namespace Papers.arxiv_2503_21849

open Set

/-! ### 1. General Properties of `ancestralArgmaxSet`, `ancestralMin`, and `ancestralMax` -/

private lemma norm_lt_zero' {g : ℝ → EReal} {L : ℝ} (hg : IsNormalizedWave g L) : L < 0 :=
  ((isNormalizedWave_def g L).1 hg).1

private lemma norm_supp_eq' {g : ℝ → EReal} {L : ℝ} (hg : IsNormalizedWave g L) :
    profileSupport g = Icc L 0 :=
  ((isNormalizedWave_def g L).1 hg).2.1

private lemma norm_eq_bot' {g : ℝ → EReal} {L : ℝ} (hg : IsNormalizedWave g L) {x : ℝ}
    (hx : x ∉ Icc L 0) : g x = ⊥ :=
  ((isNormalizedWave_def g L).1 hg).2.2.2 x hx

private lemma coe_toReal_of_mem_Icc {g : ℝ → EReal} {L : ℝ} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) {y : ℝ} (hy : y ∈ Icc L 0) :
    ((g y).toReal : EReal) = g y := by
  have hy_supp : y ∈ profileSupport g := (norm_supp_eq' hg_norm).symm ▸ hy
  have h0 : (0 : EReal) ≤ g y := mem_profileSupport_iff.1 hy_supp
  exact EReal.coe_toReal (hg_conc.ne_top y) fun hbot ↦ by
    rw [hbot] at h0
    exact absurd h0 (not_le.2 EReal.bot_lt_zero)

private lemma iSup_ancestral_eq_max {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (x : ℝ) :
    ∃ y₀ ∈ Icc L 0,
      IsMaxOn (fun y : ℝ ↦ (g y).toReal - |x + v - y|) (Icc L 0) y₀ ∧
      (⨆ z : ℝ, (g z - ((|x + v - z| : ℝ) : EReal))) =
        (((g y₀).toReal - |x + v - y₀| : ℝ) : EReal) := by
  let f : ℝ → ℝ := fun y ↦ (g y).toReal - |x + v - y|
  have hcont : ContinuousOn f (Icc L 0) :=
    (continuousOn_toReal_of_isNormalizedWave hg_conc hg_norm hg_tw).sub
      (continuous_const.sub continuous_id).abs.continuousOn
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (norm_lt_zero' hg_norm).le) hcont
  refine ⟨y₀, hy₀_mem, hy₀_max, le_antisymm (iSup_le fun z ↦ ?_) ?_⟩
  · by_cases hz : z ∈ Icc L 0
    · rw [← coe_toReal_of_mem_Icc hg_conc hg_norm hz, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact hy₀_max hz
    · rw [norm_eq_bot' hg_norm hz, EReal.bot_sub]
      exact bot_le
  · have hterm := le_iSup (fun z : ℝ ↦ g z - ((|x + v - z| : ℝ) : EReal)) y₀
    rwa [← coe_toReal_of_mem_Icc hg_conc hg_norm hy₀_mem, ← EReal.coe_sub] at hterm

/-- Variational characterization of `ancestralArgmaxSet g v x` on `[L, 0]` via the real
objective `y ↦ (g y).toReal - |x + v - y|`. -/
theorem mem_ancestralArgmaxSet_iff {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (x y : ℝ) :
    y ∈ ancestralArgmaxSet g v x ↔
      y ∈ Icc L 0 ∧ IsMaxOn (fun z : ℝ ↦ (g z).toReal - |x + v - z|) (Icc L 0) y := by
  obtain ⟨y₀, hy₀_mem, hy₀_max, hsup⟩ := iSup_ancestral_eq_max hg_conc hg_norm hg_tw x
  rw [ancestralArgmaxSet_def, mem_ofPred_eq, hsup]
  constructor
  · intro hy
    have hy_Icc : y ∈ Icc L 0 := by
      by_contra hnot
      rw [norm_eq_bot' hg_norm hnot, EReal.bot_sub] at hy
      exact EReal.bot_ne_coe _ hy
    rw [← coe_toReal_of_mem_Icc hg_conc hg_norm hy_Icc, ← EReal.coe_sub,
      EReal.coe_eq_coe_iff] at hy
    exact ⟨hy_Icc, fun z hz ↦ (hy₀_max hz).trans hy.symm.le⟩
  · rintro ⟨hy_Icc, hy_max⟩
    rw [← coe_toReal_of_mem_Icc hg_conc hg_norm hy_Icc, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    exact le_antisymm (hy₀_max hy_Icc) (hy_max hy₀_mem)

/-- For any normalized concave traveling wave, `ancestralArgmaxSet g v x` is contained in
`Icc L 0` (hence bounded above and below). -/
theorem ancestralArgmaxSet_subset_Icc {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (x : ℝ) :
    ancestralArgmaxSet g v x ⊆ Icc L 0 := fun y hy ↦
  ((mem_ancestralArgmaxSet_iff hg_conc hg_norm hg_tw x y).1 hy).1

/-- For any normalized concave traveling wave, `ancestralArgmaxSet g v x` is nonempty. -/
theorem ancestralArgmaxSet_nonempty {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (x : ℝ) :
    (ancestralArgmaxSet g v x).Nonempty := by
  obtain ⟨y₀, hy₀_mem, hy₀_max, _⟩ := iSup_ancestral_eq_max hg_conc hg_norm hg_tw x
  exact ⟨y₀, (mem_ancestralArgmaxSet_iff hg_conc hg_norm hg_tw x y₀).2 ⟨hy₀_mem, hy₀_max⟩⟩

/-- Both `ancestralMin g v x` and `ancestralMax g v x` lie in `[L, 0]` and satisfy
`ancestralMin g v x ≤ ancestralMax g v x`. -/
theorem ancestralMin_le_ancestralMax {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (x : ℝ) :
    ancestralMin g v x ∈ Icc L 0 ∧
      ancestralMax g v x ∈ Icc L 0 ∧
      ancestralMin g v x ≤ ancestralMax g v x := by
  have hne := ancestralArgmaxSet_nonempty hg_conc hg_norm hg_tw x
  have hsub := ancestralArgmaxSet_subset_Icc hg_conc hg_norm hg_tw x
  have hbddL : BddBelow (ancestralArgmaxSet g v x) := bddBelow_Icc.mono hsub
  have hbddU : BddAbove (ancestralArgmaxSet g v x) := bddAbove_Icc.mono hsub
  have ⟨y, hy⟩ := hne
  have hy_Icc := hsub hy
  have hmin_le : ancestralMin g v x ≤ y := by
    rw [ancestralMin_def]
    exact csInf_le hbddL hy
  have hle_max : y ≤ ancestralMax g v x := by
    rw [ancestralMax_def]
    exact le_csSup hbddU hy
  have hL_min : L ≤ ancestralMin g v x := by
    rw [ancestralMin_def]
    exact le_csInf hne fun z hz ↦ (hsub hz).1
  have hmax_0 : ancestralMax g v x ≤ 0 := by
    rw [ancestralMax_def]
    exact csSup_le hne fun z hz ↦ (hsub hz).2
  exact ⟨⟨hL_min, (hmin_le.trans hle_max).trans hmax_0⟩,
    ⟨(hy_Icc.1.trans hle_max), hmax_0⟩, hmin_le.trans hle_max⟩

/-- Helper turning a strict uniqueness criterion on `[L, 0]` into `ancestralArgmaxSet = {c}`. -/
private theorem ancestralArgmaxSet_eq_singleton_of_strict {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) {x c : ℝ} (hc : c ∈ Icc L 0)
    (hstrict : ∀ y ∈ Icc L 0, y ≠ c →
      (g y).toReal - |x + v - y| < (g c).toReal - |x + v - c|) :
    ancestralArgmaxSet g v x = {c} := by
  ext y
  rw [mem_ancestralArgmaxSet_iff hg_conc hg_norm hg_tw x y, mem_singleton_iff]
  constructor
  · rintro ⟨hy_Icc, hy_max⟩
    by_contra hne
    have h1 : (g c).toReal - |x + v - c| ≤ (g y).toReal - |x + v - y| := hy_max hc
    linarith [hstrict y hy_Icc hne]
  · intro hy
    rw [hy]
    refine ⟨hc, fun z hz ↦ ?_⟩
    rcases eq_or_ne z c with rfl | hzc
    · exact le_rfl
    · exact (hstrict z hz hzc).le

/-- Helper turning an interval maximality criterion on `[L, 0]` into
`ancestralArgmaxSet = Icc a b`. -/
private theorem ancestralArgmaxSet_eq_Icc_of_strict {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) {x a b : ℝ} (ha : a ∈ Icc L 0) (hb : b ∈ Icc L 0)
    (heq : ∀ y ∈ Icc a b,
      (g y).toReal - |x + v - y| = (g a).toReal - |x + v - a|)
    (hlt : ∀ y ∈ Icc L 0, y ∉ Icc a b →
      (g y).toReal - |x + v - y| < (g a).toReal - |x + v - a|) :
    ancestralArgmaxSet g v x = Icc a b := by
  ext y
  rw [mem_ancestralArgmaxSet_iff hg_conc hg_norm hg_tw x y]
  constructor
  · rintro ⟨hy_Icc, hy_max⟩
    by_contra hy_not
    have h1 : (g a).toReal - |x + v - a| ≤ (g y).toReal - |x + v - y| := hy_max ha
    linarith [hlt y hy_Icc hy_not]
  · intro hy_ab
    have hy_Icc : y ∈ Icc L 0 := ⟨ha.1.trans hy_ab.1, hy_ab.2.trans hb.2⟩
    refine ⟨hy_Icc, fun z hz ↦ ?_⟩
    change (g z).toReal - |x + v - z| ≤ (g y).toReal - |x + v - y|
    rw [heq y hy_ab]
    by_cases hzab : z ∈ Icc a b
    · rw [heq z hzab]
    · exact (hlt z hz hzab).le

/-! ### 2. Regime Classification and `lem: Ax` -/

private lemma regime_le_critical_iff_speed_le {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) :
    γ ≤ criticalGamma μ ↔ v ≤ phenoThreshold γ μ g := by
  constructor
  · intro hcrit
    by_contra hlt
    obtain ⟨_, _, hgt, _, _, _⟩ := prop_sem hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw (not_le.1 hlt)
    exact hgt.not_ge hcrit
  · intro hvs
    exact (prop_ful hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hvs).2.2.2.1

private lemma one_le_of_mul_eq_two {K : ℕ} {μ : ℝ} (hK : (K : ℝ) * μ = 2) : 1 ≤ K := by
  by_contra h0
  have hK0 : K = 0 := by omega
  rw [hK0, Nat.cast_zero, zero_mul] at hK
  norm_num at hK

private lemma threshold_lt_speed_of_critical {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v)
    (hcrit : criticalGamma μ < γ) : phenoThreshold γ μ g < v := by
  by_contra hvs
  exact hcrit.not_ge ((regime_le_critical_iff_speed_le hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm
    hg_tw).2 (not_lt.1 hvs))

private lemma two_le_regimeIdxTwo' {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    2 ≤ regimeIdxTwo μ := by
  rw [regimeIdxTwo_def]
  have hlt : (2 : ℝ) < 2 / μ := (lt_div_iff₀ hμ0).2 (by linarith)
  have hle : (2 : ℤ) ≤ ⌊2 / μ⌋ := Int.le_floor.2 (by exact_mod_cast hlt.le)
  omega

private lemma fullyPulledRaw_add_id_strictMono {γ μ : ℝ} (hμ0 : 0 < μ) :
    StrictMono (fun y : ℝ ↦ fullyPulledRaw γ μ y + y) := by
  intro y₁ y₂ hy
  dsimp only
  obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_Icc.mpr (le_max_left 1 (regimeIdxTwo μ)))
    (fun i ↦ fullyPulledLine γ μ i y₂)
  rw [← fullyPulledRaw_apply] at hj_eq
  have hj1 : 1 ≤ j := (Finset.mem_Icc.1 hj).1
  have hle₁ : fullyPulledRaw γ μ y₁ ≤ fullyPulledLine γ μ j y₁ := by
    rw [fullyPulledRaw_apply]
    exact Finset.inf'_le _ hj
  rw [hj_eq]
  have hdiff :
      (fullyPulledLine γ μ j y₂ + y₂) - (fullyPulledLine γ μ j y₁ + y₁) =
        ((j : ℝ) * μ) * (y₂ - y₁) := by
    simp only [fullyPulledLine_apply]
    ring
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  linarith [mul_pos (mul_pos hj_pos hμ0) (sub_pos.2 hy)]

private lemma fullyPulledRaw_leftEdge_of_two_div {γ μ : ℝ} (hγ0 : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (hK2 : (regimeIdxTwo μ : ℝ) * μ = 2) :
    fullyPulledLeftEdge γ μ =
      -((regimeIdxTwo μ - 1 : ℕ) : ℝ) * fullyPulledSpeed γ μ := by
  set K := regimeIdxTwo μ
  set v := fullyPulledSpeed γ μ
  set L := fullyPulledLeftEdge γ μ
  have hK2_nat : 2 ≤ K := two_le_regimeIdxTwo' hμ0 hμ1
  have hK1 : 1 ≤ K := by omega
  obtain ⟨_, hL_le, _, _, hpos_iff, _⟩ := fullyPulledRaw_leftEdge_bounds hγ0 hμ0 hμ1
  refine le_antisymm hL_le ?_
  by_contra hlt
  have hL_lt : L < -((K - 1 : ℕ) : ℝ) * v := not_le.1 hlt
  have hv_pos : 0 < v := by
    obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ1
    dsimp only [v]
    rw [fullyPulledSpeed_def]
    positivity
  have hk_neg : -((K - 1 : ℕ) : ℝ) * v < 0 := by
    have hm1 : (1 : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ K - 1)
    nlinarith
  have hpos : 0 < fullyPulledRaw γ μ (-((K - 1 : ℕ) : ℝ) * v) :=
    (hpos_iff _).2 ⟨hL_lt, hk_neg⟩
  have hmem_K : -((K - 1 : ℕ) : ℝ) * v ∈
      Icc (-(K : ℝ) * v) (-((K - 1 : ℕ) : ℝ) * v) := by
    have hcast : ((K - 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.sub_le K 1
    exact ⟨by nlinarith, le_rfl⟩
  have hval : fullyPulledRaw γ μ (-((K - 1 : ℕ) : ℝ) * v) = 0 := by
    rw [fullyPulledRaw_eq_line_of_mem_Icc hγ0 hμ0 hμ1 hK1 le_rfl hmem_K,
      fullyPulledLine_apply]
    simp only [fullyPulledNode_apply, v]
    have hcast : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by exact_mod_cast Nat.sub_add_cancel hK1
    have hfactor :
        ((K - 1 : ℕ) : ℝ) - μ * (((K - 1 : ℕ) : ℝ) * (((K - 1 : ℕ) : ℝ) + 1) / 2) =
          (((K - 1 : ℕ) : ℝ) / 2) * (2 - (K : ℝ) * μ) := by
      rw [hcast]
      ring
    rw [hfactor, hK2, sub_self, mul_zero, mul_zero]
    ring
  linarith

private lemma fullyPulledLine_K_sub_pred {γ μ : ℝ} {K : ℕ} (hK : 2 ≤ K) (x : ℝ) :
    fullyPulledLine γ μ K x - fullyPulledLine γ μ (K - 1) x =
      μ * (x + ((K - 1 : ℕ) : ℝ) * fullyPulledSpeed γ μ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K - 1 ≠ 0)
  have hK_eq : K = m + 2 := by omega
  subst hK_eq
  simp only [fullyPulledLine_apply, fullyPulledNode_apply]
  push_cast
  ring

private lemma fullyPulledRaw_sub_id_strictAntiOn {γ μ : ℝ} (hγ0 : 0 < γ) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) :
    StrictAntiOn (fun y : ℝ ↦ fullyPulledRaw γ μ y - y)
      (Icc (fullyPulledLeftEdge γ μ) 0) := by
  set K := regimeIdxTwo μ
  set L := fullyPulledLeftEdge γ μ
  set v := fullyPulledSpeed γ μ
  have hK2 : 2 ≤ K := two_le_regimeIdxTwo' hμ0 hμ1
  have hK1 : 1 ≤ K := by omega
  have hmaxK : max 1 K = K := max_eq_right hK1
  obtain ⟨hK_le, _⟩ := regimeIdxTwo_bounds hμ0
  intro y₁ hy₁ y₂ hy₂ hy
  dsimp only
  have hj_exists : ∃ j : ℕ, 1 ≤ j ∧ j ≤ K ∧ (j : ℝ) * μ < 2 ∧
      fullyPulledRaw γ μ y₁ = fullyPulledLine γ μ j y₁ := by
    by_cases hK_eq : (K : ℝ) * μ = 2
    · have hL_eq := fullyPulledRaw_leftEdge_of_two_div hγ0 hμ0 hμ1 hK_eq
      have hy₁_ge : -((K - 1 : ℕ) : ℝ) * v ≤ y₁ := hL_eq ▸ hy₁.1
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf'
        (Finset.nonempty_Icc.mpr (le_max_left 1 K)) (fun i ↦ fullyPulledLine γ μ i y₁)
      rw [← fullyPulledRaw_apply] at hj₀_eq
      rw [hmaxK, Finset.mem_Icc] at hj₀
      rcases lt_or_eq_of_le hj₀.2 with hj_lt | rfl
      · have hj_real : (j₀ : ℝ) < (K : ℝ) := by exact_mod_cast hj_lt
        exact ⟨j₀, hj₀.1, hj_lt.le, by nlinarith, hj₀_eq⟩
      · refine ⟨K - 1, by omega, Nat.sub_le K 1, ?_, le_antisymm ?_ ?_⟩
        · have h_lt : ((K - 1 : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : K - 1 < K)
          nlinarith
        · rw [fullyPulledRaw_apply]
          exact Finset.inf'_le _ (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
        · have hsub := fullyPulledLine_K_sub_pred (γ := γ) (μ := μ) hK2 y₁
          have hnonneg : 0 ≤ μ * (y₁ + ((K - 1 : ℕ) : ℝ) * v) :=
            mul_nonneg hμ0.le (by linarith)
          linarith
    · have hK_lt : (K : ℝ) * μ < 2 := lt_of_le_of_ne hK_le hK_eq
      obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_inf'
        (Finset.nonempty_Icc.mpr (le_max_left 1 K)) (fun i ↦ fullyPulledLine γ μ i y₁)
      rw [← fullyPulledRaw_apply] at hj_eq
      rw [hmaxK, Finset.mem_Icc] at hj
      have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj.2
      exact ⟨j, hj.1, hj.2, by nlinarith, hj_eq⟩
  obtain ⟨j, hj1, hjK, hj_mul, hj_eq⟩ := hj_exists
  have hle₂ : fullyPulledRaw γ μ y₂ ≤ fullyPulledLine γ μ j y₂ := by
    rw [fullyPulledRaw_apply]
    exact Finset.inf'_le _ (Finset.mem_Icc.2 ⟨hj1, hjK.trans (le_max_right 1 K)⟩)
  have hdiff :
      (fullyPulledLine γ μ j y₂ - y₂) - (fullyPulledLine γ μ j y₁ - y₁) =
        ((j : ℝ) * μ - 2) * (y₂ - y₁) := by
    simp only [fullyPulledLine_apply]
    ring
  have hslope : (j : ℝ) * μ - 2 < 0 := sub_neg.2 hj_mul
  linarith [mul_neg_of_neg_of_pos hslope (sub_pos.2 hy)]

/-- `lem: Ax` (fully-pulled case, `γ ≤ criticalGamma μ`): for all `x ∈ [L, 0]`, the parental
argmax set is the singleton `{min (x + v) 0}` unconditionally, including when `2 / μ ∈ ℕ`. -/
theorem lem_Ax_fullyPulled {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v)
    (hcrit : γ ≤ criticalGamma μ) {x : ℝ} (hx : x ∈ Icc L 0) :
    ancestralArgmaxSet g v x = {min (x + v) 0} ∧
      ancestralMin g v x = min (x + v) 0 ∧
      ancestralMax g v x = min (x + v) 0 := by
  have hvs := (regime_le_critical_iff_speed_le hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw).1 hcrit
  obtain ⟨hμ_lt, hv_eq, _, _, hL_eq, _, hg_all, _⟩ :=
    prop_ful hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hvs
  have hv_pos : 0 < v := lem_speed_pos hγ0 hγ1 hμ0 hg_conc hg_norm hg_tw
  have htoReal : ∀ y ∈ Icc L 0, (g y).toReal = fullyPulledRaw γ μ y := fun y hy ↦ by
    obtain ⟨_, _, _, _, _, hnonneg⟩ := fullyPulledRaw_leftEdge_bounds hγ0 hμ0 hμ_lt
    rw [hg_all y, fullyPulledWave_apply, piProj_coe_of_nonneg ((hnonneg y).2 (hL_eq ▸ hy)),
      EReal.toReal_coe]
  have hadd_mono : StrictMonoOn (fun y : ℝ ↦ (g y).toReal + y) (Icc L 0) := by
    intro y₁ hy₁ y₂ hy₂ hy
    dsimp only
    rw [htoReal y₁ hy₁, htoReal y₂ hy₂]
    exact fullyPulledRaw_add_id_strictMono hμ0 hy
  have hsub_anti : StrictAntiOn (fun y : ℝ ↦ (g y).toReal - y) (Icc L 0) := by
    intro y₁ hy₁ y₂ hy₂ hy
    dsimp only
    rw [htoReal y₁ hy₁, htoReal y₂ hy₂]
    exact fullyPulledRaw_sub_id_strictAntiOn hγ0 hμ0 hμ_lt (hL_eq ▸ hy₁) (hL_eq ▸ hy₂) hy
  set c : ℝ := min (x + v) 0
  have hc_mem : c ∈ Icc L 0 :=
    ⟨le_min (by linarith [hx.1, hv_pos]) (norm_lt_zero' hg_norm).le, min_le_right _ _⟩
  have hset : ancestralArgmaxSet g v x = {c} := by
    refine ancestralArgmaxSet_eq_singleton_of_strict hg_conc hg_norm hg_tw hc_mem ?_
    intro y hy hyc
    rcases lt_or_gt_of_ne hyc with hyc_lt | hcy_lt
    · have hy_xv : y ≤ x + v := hyc_lt.le.trans (min_le_left _ _)
      have hc_xv : c ≤ x + v := min_le_left _ _
      rw [abs_of_nonneg (sub_nonneg.2 hy_xv), abs_of_nonneg (sub_nonneg.2 hc_xv)]
      have hlt := hadd_mono hy hc_mem hyc_lt
      dsimp only at hlt
      linarith
    · have hxv_neg : x + v < 0 := by
        by_contra h0
        have hc0 : c = 0 := min_eq_right (not_lt.1 h0)
        linarith [hy.2]
      have hc_eq : c = x + v := min_eq_left hxv_neg.le
      rw [abs_of_nonpos (by linarith : x + v - c ≤ 0),
        abs_of_nonpos (by linarith : x + v - y ≤ 0)]
      have hlt := hsub_anti hc_mem hy hcy_lt
      dsimp only at hlt
      linarith
  refine ⟨hset, ?_, ?_⟩
  · rw [ancestralMin_def, hset, csInf_singleton]
  · rw [ancestralMax_def, hset, csSup_singleton]

private noncomputable def spSlope' (μ : ℝ) : ℕ → ℝ
  | 0 => -1
  | m + 1 => if m < regimeIdxTwo μ + 1 then ((m + 1 : ℕ) : ℝ) * μ - 1 else 1 + μ

private lemma semiPulledLine_sub_apply (γ μ : ℝ) (j : ℕ) (x y : ℝ) :
    semiPulledLine γ μ j x - semiPulledLine γ μ j y = spSlope' μ j * (x - y) := by
  cases j with
  | zero => simp [semiPulledLine_apply, spSlope']; ring
  | succ m =>
    by_cases hm : m < regimeIdxTwo μ + 1
    · simp [semiPulledLine_apply, spSlope', hm]; ring
    · simp [semiPulledLine_apply, spSlope', hm]; ring

private lemma semiPulledNode_succ' {γ μ : ℝ} {j : ℕ} (hj : 1 ≤ j) :
    semiPulledNode γ μ (j + 1) =
      semiPulledNode γ μ j + (1 - (j : ℝ) * μ) * semiPulledSpeed γ := by
  simp only [semiPulledNode_apply, Finset.sum_Ico_succ_top hj]
  ring

private lemma semiPulledLine_succ_sub (γ μ : ℝ) {j : ℕ} (hj : j ≤ regimeIdxTwo μ + 1)
    (x : ℝ) :
    semiPulledLine γ μ (j + 1) x - semiPulledLine γ μ j x =
      (spSlope' μ (j + 1) - spSlope' μ j) *
        (x - (semiPulledThreshold γ μ - ((j + 1 : ℕ) : ℝ) * semiPulledSpeed γ)) := by
  cases j with
  | zero =>
    simp only [semiPulledLine_apply, semiPulledNode_apply, spSlope', Nat.zero_lt_succ, ↓reduceIte,
      Finset.Ico_self, Finset.sum_empty, mul_zero, add_zero]
    ring
  | succ m =>
    have hm1 : m < regimeIdxTwo μ + 1 := hj
    by_cases hm2 : m + 1 < regimeIdxTwo μ + 1
    · simp only [semiPulledLine_apply, spSlope', hm1, hm2, ↓reduceIte,
        semiPulledNode_succ' (Nat.succ_pos m)]
      push_cast
      ring
    · obtain rfl : m = regimeIdxTwo μ := by omega
      simp only [semiPulledLine_apply, spSlope', lt_add_one, lt_self_iff_false, ↓reduceIte,
        Nat.add_assoc, semiPulledNode_succ' (Nat.succ_pos (regimeIdxTwo μ))]
      push_cast
      ring

private lemma spSlope'_mono {μ : ℝ} (hμ : 0 < μ) {j : ℕ} (hj : j ≤ regimeIdxTwo μ + 1) :
    spSlope' μ j ≤ spSlope' μ (j + 1) := by
  cases j with
  | zero =>
    simp only [spSlope', Nat.zero_lt_succ, ↓reduceIte]
    push_cast
    linarith
  | succ m =>
    have hm : m < regimeIdxTwo μ + 1 := hj
    by_cases hm1 : m + 1 < regimeIdxTwo μ + 1
    · simp only [spSlope', hm, hm1, ↓reduceIte]
      push_cast
      linarith
    · obtain rfl : m = regimeIdxTwo μ := by omega
      have hK := (regimeIdxTwo_bounds hμ).1
      simp only [spSlope', lt_add_one, lt_self_iff_false, ↓reduceIte]
      push_cast
      linarith

private lemma semiPulledLine_le_of_ge {γ μ : ℝ} (hγ1 : γ < 1) (hμ : 0 < μ) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ regimeIdxTwo μ + 2)
    {x : ℝ} (hx : semiPulledThreshold γ μ - ((i + 1 : ℕ) : ℝ) * semiPulledSpeed γ ≤ x) :
    semiPulledLine γ μ i x ≤ semiPulledLine γ μ j x := by
  have hv : 0 < semiPulledSpeed γ := by rw [semiPulledSpeed_def]; linarith
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have him : i ≤ m := Nat.lt_succ_iff.1 hlt
      have hm_le : m ≤ regimeIdxTwo μ + 1 := by omega
      have hcast : ((i + 1 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : i < m + 1)
      have hxm : semiPulledThreshold γ μ - ((m + 1 : ℕ) : ℝ) * semiPulledSpeed γ ≤ x := by
        nlinarith
      have hdiff := semiPulledLine_succ_sub γ μ hm_le x
      have hmul := mul_nonneg (sub_nonneg.2 (spSlope'_mono hμ hm_le)) (sub_nonneg.2 hxm)
      exact (ih him (Nat.le_succ_of_le hm_le)).trans (by linarith)

private lemma semiPulledLine_ge_of_le {γ μ : ℝ} (hγ1 : γ < 1) (hμ : 0 < μ) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ regimeIdxTwo μ + 2)
    {x : ℝ} (hx : x ≤ semiPulledThreshold γ μ - (j : ℝ) * semiPulledSpeed γ) :
    semiPulledLine γ μ j x ≤ semiPulledLine γ μ i x := by
  have hv : 0 < semiPulledSpeed γ := by rw [semiPulledSpeed_def]; linarith
  induction j with
  | zero => rw [Nat.le_zero.1 hij]
  | succ m ih =>
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have him : i ≤ m := Nat.lt_succ_iff.1 hlt
      have hm_le : m ≤ regimeIdxTwo μ + 1 := by omega
      have hcast : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
      have hdiff := semiPulledLine_succ_sub γ μ hm_le x
      have hmul := mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.2 (spSlope'_mono hμ hm_le)) (sub_nonpos.2 hx)
      have hprev := ih him (Nat.le_succ_of_le hm_le) (by nlinarith)
      linarith

private lemma semiPulledRaw_add_id_strictMonoOn {γ μ : ℝ} (hγ1 : γ < 1) (hμ : 0 < μ) :
    StrictMonoOn (fun y : ℝ ↦ semiPulledRaw γ μ y + y)
      (Iic (semiPulledThreshold γ μ - semiPulledSpeed γ)) := by
  intro y₁ _ y₂ hy₂ hy
  dsimp only
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_add_one (n := regimeIdxTwo μ + 2))
    (fun i ↦ semiPulledLine γ μ i y₂)
  rw [← semiPulledRaw_apply] at hj₀_eq
  have hj₀_le : j₀ ≤ regimeIdxTwo μ + 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₀)
  set j : ℕ := max j₀ 1
  have hj_le : j ≤ regimeIdxTwo μ + 2 := max_le hj₀_le (by omega)
  have hj_eq : semiPulledRaw γ μ y₂ = semiPulledLine γ μ j y₂ := by
    rcases eq_or_ne j₀ 0 with rfl | hne
    · have hj1 : j = 1 := rfl
      rw [hj1]
      refine le_antisymm ?_ ?_
      · rw [semiPulledRaw_apply]
        exact Finset.inf'_le _ (Finset.mem_range.2 (by omega))
      · have h01 := semiPulledLine_ge_of_le hγ1 hμ (i := 0) (j := 1) (by omega) (by omega)
          (by simpa using hy₂)
        linarith
    · have : j = j₀ := max_eq_left (Nat.pos_of_ne_zero hne)
      rw [this, hj₀_eq]
  have hle₁ : semiPulledRaw γ μ y₁ ≤ semiPulledLine γ μ j y₁ := by
    rw [semiPulledRaw_apply]
    exact Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj_le))
  have hdiff := semiPulledLine_sub_apply γ μ j y₂ y₁
  have hslope_pos : 0 < spSlope' μ j + 1 := by
    have hj_pos : 0 < j := lt_of_lt_of_le Nat.zero_lt_one (le_max_right j₀ 1)
    cases h : j with
    | zero => exact absurd h hj_pos.ne'
    | succ m =>
      by_cases hm : m < regimeIdxTwo μ + 1
      · simp only [spSlope', hm, ↓reduceIte]
        have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
      · simp only [spSlope', hm, ↓reduceIte]
        linarith
  linarith [mul_pos hslope_pos (sub_pos.2 hy)]

private lemma semiPulledRaw_sub_id_strictMonoOn' {γ μ : ℝ} (hγ1 : γ < 1) (hμ : 0 < μ) :
    StrictMonoOn (fun y : ℝ ↦ semiPulledRaw γ μ y - y)
      (Iic (semiPulledThreshold γ μ - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * semiPulledSpeed γ)) := by
  set K := regimeIdxTwo μ
  intro y₁ _ y₂ hy₂ hy
  dsimp only
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_add_one (n := K + 2)) (fun i ↦ semiPulledLine γ μ i y₂)
  rw [← semiPulledRaw_apply] at hj₀_eq
  have hj₀_le : j₀ ≤ K + 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₀)
  set j : ℕ := max j₀ (K + 1)
  have hj_le : j ≤ K + 2 := max_le hj₀_le (Nat.le_succ _)
  have hj_eq : semiPulledRaw γ μ y₂ = semiPulledLine γ μ j y₂ := by
    rcases le_or_gt (K + 1) j₀ with h | h
    · rw [show j = j₀ from max_eq_left h, hj₀_eq]
    · rw [show j = K + 1 from max_eq_right h.le]
      refine le_antisymm ?_ ?_
      · rw [semiPulledRaw_apply]
        exact Finset.inf'_le _ (Finset.mem_range.2 (by omega))
      · rw [hj₀_eq]
        exact semiPulledLine_ge_of_le hγ1 hμ h.le (by omega) hy₂
  have hle₁ : semiPulledRaw γ μ y₁ ≤ semiPulledLine γ μ j y₁ := by
    rw [semiPulledRaw_apply]
    exact Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj_le))
  have hdiff := semiPulledLine_sub_apply γ μ j y₂ y₁
  have hslope_pos : 0 < spSlope' μ j - 1 := by
    have hK_gt := (regimeIdxTwo_bounds hμ).2
    rcases (by omega : j = K + 1 ∨ j = K + 2) with h1 | h2
    · rw [h1]
      simp only [spSlope']
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_self K) h]
      push_cast
      linarith
    · rw [h2]
      simp only [spSlope']
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl _)]
      linarith
  linarith [mul_pos hslope_pos (sub_pos.2 hy)]

private lemma semiPulledRaw_sub_id_strictAntiOn_tail {γ μ : ℝ} (hγ1 : γ < 1) (hμ : 0 < μ) :
    let s := semiPulledThreshold γ μ
    let v := semiPulledSpeed γ
    let K := regimeIdxTwo μ
    let t₀ := if (K : ℝ) * μ = 2 then s - (K : ℝ) * v else s - ((K + 1 : ℕ) : ℝ) * v
    StrictAntiOn (fun y : ℝ ↦ semiPulledRaw γ μ y - y) (Ici t₀) := by
  dsimp only
  set s := semiPulledThreshold γ μ
  set v := semiPulledSpeed γ
  set K := regimeIdxTwo μ
  set t₀ := if (K : ℝ) * μ = 2 then s - (K : ℝ) * v else s - ((K + 1 : ℕ) : ℝ) * v
  set m₀ : ℕ := if (K : ℝ) * μ = 2 then K - 1 else K
  have hm₀_K : m₀ ≤ K := by
    by_cases hK : (K : ℝ) * μ = 2 <;> simp [m₀, hK]
  have ht₀_eq : t₀ = s - ((m₀ + 1 : ℕ) : ℝ) * v := by
    by_cases hK : (K : ℝ) * μ = 2
    · have hK1 := one_le_of_mul_eq_two hK
      simp [t₀, m₀, hK, Nat.sub_add_cancel hK1]
    · simp [t₀, m₀, hK]
  intro y₁ hy₁ y₂ _ hy
  dsimp only
  obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf'
    (Finset.nonempty_range_add_one (n := K + 2)) (fun i ↦ semiPulledLine γ μ i y₁)
  rw [← semiPulledRaw_apply] at hj₀_eq
  have hj₀_le : j₀ ≤ K + 2 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj₀)
  set j : ℕ := min j₀ m₀
  have hj_le : j ≤ m₀ := min_le_right _ _
  have hj_eq : semiPulledRaw γ μ y₁ = semiPulledLine γ μ j y₁ := by
    rcases le_or_gt j₀ m₀ with h | h
    · rw [show j = j₀ from min_eq_left h, hj₀_eq]
    · rw [show j = m₀ from min_eq_right h.le]
      refine le_antisymm ?_ ?_
      · rw [semiPulledRaw_apply]
        exact Finset.inf'_le _ (Finset.mem_range.2 (by omega))
      · rw [hj₀_eq]
        exact semiPulledLine_le_of_ge hγ1 hμ h.le hj₀_le (ht₀_eq ▸ hy₁)
  have hle₂ : semiPulledRaw γ μ y₂ ≤ semiPulledLine γ μ j y₂ := by
    rw [semiPulledRaw_apply]
    exact Finset.inf'_le _ (Finset.mem_range.2 (by omega))
  have hdiff := semiPulledLine_sub_apply γ μ j y₂ y₁
  have hslope_neg : spSlope' μ j - 1 < 0 := by
    cases h : j with
    | zero => simp [spSlope']
    | succ m =>
      have hm_le : m + 1 ≤ m₀ := h ▸ hj_le
      have hm_lt : m < K + 1 := by omega
      simp only [spSlope']
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hm_lt hnot]
      obtain ⟨hK_le, _⟩ := regimeIdxTwo_bounds hμ
      by_cases hK : (K : ℝ) * μ = 2
      · have hm₀_eq : m₀ = K - 1 := by simp [m₀, hK]
        have hK1 := one_le_of_mul_eq_two hK
        have hm_lt_K : ((m + 1 : ℕ) : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : m + 1 < K)
        nlinarith
      · have hK_lt : (K : ℝ) * μ < 2 := lt_of_le_of_ne hK_le hK
        have hm₀_eq : m₀ = K := by simp [m₀, hK]
        have hm_le_K : ((m + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ K)
        nlinarith
  linarith [mul_neg_of_neg_of_pos hslope_neg (sub_pos.2 hy)]

private lemma semiPulledRaw_sub_id_const_on_flat {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ)
    (hK2 : (regimeIdxTwo μ : ℝ) * μ = 2) {y₁ y₂ : ℝ}
    (hy₁ : y₁ ∈ Icc (semiPulledThreshold γ μ - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) *
        semiPulledSpeed γ)
      (semiPulledThreshold γ μ - (regimeIdxTwo μ : ℝ) * semiPulledSpeed γ))
    (hy₂ : y₂ ∈ Icc (semiPulledThreshold γ μ - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) *
        semiPulledSpeed γ)
      (semiPulledThreshold γ μ - (regimeIdxTwo μ : ℝ) * semiPulledSpeed γ)) :
    semiPulledRaw γ μ y₁ - y₁ = semiPulledRaw γ μ y₂ - y₂ := by
  set K := regimeIdxTwo μ
  have hK1 := one_le_of_mul_eq_two hK2
  rw [semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit hK1 (Nat.le_succ K) hy₁,
    semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit hK1 (Nat.le_succ K) hy₂]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  have hslope : spSlope' μ K = 1 := by
    have hm_lt : m < regimeIdxTwo μ + 1 := by dsimp only [K] at hm; omega
    rw [hm]
    simp only [spSlope', ite_eq_left_iff.mpr fun h ↦ absurd hm_lt h]
    have hm_eq : ((m + 1 : ℕ) : ℝ) = (K : ℝ) := by exact_mod_cast hm.symm
    rw [hm_eq, hK2]
    ring
  have hdiff := semiPulledLine_sub_apply γ μ K y₁ y₂
  rw [hslope, one_mul] at hdiff
  linarith

private lemma semiPulled_break_le_leftEdge_of_nonneg_threshold {γ μ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ)
    (hK2 : (regimeIdxTwo μ : ℝ) * μ = 2) (hs0 : 0 ≤ semiPulledThreshold γ μ) :
    semiPulledThreshold γ μ - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * semiPulledSpeed γ ≤
      semiPulledLeftEdge γ μ := by
  set K := regimeIdxTwo μ
  set v := semiPulledSpeed γ
  set s := semiPulledThreshold γ μ
  set bK := s - ((K + 1 : ℕ) : ℝ) * v
  have hv : 0 < v := by dsimp only [v]; rw [semiPulledSpeed_def]; linarith
  have hK1 := one_le_of_mul_eq_two hK2
  have hbK_val : semiPulledRaw γ μ bK = -s := by
    have hbK_mem : bK ∈ Icc (s - ((K + 1 + 1 : ℕ) : ℝ) * v) (s - ((K + 1 : ℕ) : ℝ) * v) := by
      have h1 : ((K + 1 + 1 : ℕ) : ℝ) = ((K + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [h1]
      exact ⟨by linarith, le_rfl⟩
    rw [semiPulledRaw_eq_line_of_mem_Icc hγ0 hγ1 hμ0 hμ1 hcrit (Nat.le_add_left 1 K) le_rfl
      hbK_mem, semiPulledLine_apply]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.lt_succ_self K) h)]
    have hsum : ∀ j : ℕ, 1 ≤ j →
        (v - s) + v * ∑ i ∈ Finset.Ico 1 j, (1 - (i : ℝ) * μ) =
          (j : ℝ) * v / 2 * (2 - ((j - 1 : ℕ) : ℝ) * μ) - s := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => simp
      | @succ n hn ih =>
        rw [Finset.sum_Ico_succ_top hn]
        have h1 : n + 1 - 1 = n := Nat.add_sub_cancel n 1
        have h2 : n = n - 1 + 1 := (Nat.sub_add_cancel hn).symm
        rw [h1]
        have hn_real : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast h2
        have hstep :
            (v - s) + v * (∑ i ∈ Finset.Ico 1 n, (1 - (i : ℝ) * μ) + (1 - (n : ℝ) * μ)) =
              ((v - s) + v * ∑ i ∈ Finset.Ico 1 n, (1 - (i : ℝ) * μ)) +
                v * (1 - (n : ℝ) * μ) := by
          ring
        rw [hstep, ih]
        push_cast
        rw [hn_real]
        ring
    have hK_eq := hsum (K + 1) (Nat.le_add_left 1 K)
    rw [Nat.add_sub_cancel] at hK_eq
    simp only [semiPulledNode_apply]
    have hnode : semiPulledSpeed γ - semiPulledThreshold γ μ +
        semiPulledSpeed γ * ∑ i ∈ Finset.Ico 1 (K + 1), (1 - (i : ℝ) * μ) = -s := by
      change (v - s) + v * ∑ i ∈ Finset.Ico 1 (K + 1), (1 - (i : ℝ) * μ) = -s
      rw [hK_eq, hK2, sub_self, mul_zero, zero_sub]
    rw [hnode]
    change -s + (((K + 1 : ℕ) : ℝ) * μ - 1) * (bK - bK) = -s
    ring
  obtain ⟨_, _, hsb, _, _, hpos_iff, hnonneg_iff⟩ :=
    semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit
  have hK1_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hbK_neg : bK < 0 := by dsimp only [bK]; push_cast; nlinarith [hsb]
  rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
  · refine le_of_not_gt fun hlt ↦ ?_
    have hpos : 0 < semiPulledRaw γ μ bK := (hpos_iff bK).2 ⟨hlt, hbK_neg⟩
    linarith
  · by_contra hlt
    have hLbK : semiPulledLeftEdge γ μ ≤ bK := (not_le.1 hlt).le
    have hnonneg := (hnonneg_iff bK).2 ⟨hLbK, hbK_neg.le⟩
    linarith

/-- `lem: Ax` (semi-pulled case, `criticalGamma μ < γ`): sharp characterization of
`ancestralArgmaxSet g v x`, `ancestralMin g v x`, and `ancestralMax g v x` for all
`x ∈ [L, 0]`, covering `K = 0` (`μ > 2`), `K ≥ 1`, `K * μ < 2`, and `K * μ = 2` (both `s < 0`
and `0 ≤ s`). -/
theorem lem_Ax_semiPulled {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v)
    (hcrit : criticalGamma μ < γ) {x : ℝ} (hx : x ∈ Icc L 0) :
    let s := phenoThreshold γ μ g
    let d := steepCutoff g L
    let K := regimeIdxTwo μ
    let a := min (s - v) (max (x + v) d)
    let b := if (K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v then
        s - (K : ℝ) * v
      else min 0 (max (x + v) d)
    ancestralArgmaxSet g v x = Icc a b ∧
      ancestralMin g v x = a ∧
      ancestralMax g v x = b := by
  dsimp only
  have hsv := threshold_lt_speed_of_critical hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit
  obtain ⟨hv_eq, hs_eq, _, hL_eq, hd_eq, hg_all⟩ :=
    prop_sem hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hsv
  obtain ⟨_, hL_sb, hsb, hL0, _, _, hnonneg⟩ :=
    semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit
  obtain ⟨hd_Icc, hd_neg⟩ := steepCutoff_mem hg_conc hg_norm hg_tw
  set s := phenoThreshold γ μ g
  set d := steepCutoff g L
  set K := regimeIdxTwo μ
  set c := x + v
  set a := min (s - v) (max c d)
  set b := if (K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v then
      s - (K : ℝ) * v
    else min 0 (max c d)
  have hb_pos : (K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v → b = s - (K : ℝ) * v :=
    fun h ↦ by dsimp only [b]; exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot
  have hb_neg : ¬ ((K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v) →
      b = min 0 (max c d) := fun h ↦ by
    dsimp only [b]; exact ite_eq_right_iff.mpr fun hyes ↦ absurd hyes h
  have hv_pos : 0 < v := by rw [hv_eq, semiPulledSpeed_def]; linarith
  have hsb' : s - v < 0 := by rw [hs_eq, hv_eq]; exact hsb
  have hL_sb' : L < s - v := by rw [hL_eq, hs_eq, hv_eq]; exact hL_sb
  have hd_le_sb : d ≤ s - v := by
    rw [hd_eq, hs_eq, hv_eq, hL_eq]
    refine max_le hL_sb.le ?_
    have h1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
    nlinarith
  have htoReal : ∀ y ∈ Icc L 0, (g y).toReal = semiPulledRaw γ μ y := fun y hy ↦ by
    rw [hg_all y, semiPulledWave_apply, piProj_coe_of_nonneg ((hnonneg y).2 (hL_eq ▸ hy)),
      EReal.toReal_coe]
  have ha_mem : a ∈ Icc L 0 :=
    ⟨le_min hL_sb'.le (le_max_of_le_right hd_Icc.1), (min_le_left _ _).trans hsb'.le⟩
  have hb_mem : b ∈ Icc L 0 := by
    by_cases hcond : (K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v
    · have hK1 := one_le_of_mul_eq_two hcond.1
      rw [hb_pos hcond]
      have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have h1 : s - ((K + 1 : ℕ) : ℝ) * v = s - (K : ℝ) * v - v := by push_cast; ring
      exact ⟨(by linarith [hx.1, hcond.2] : L < s - (K : ℝ) * v).le, by nlinarith [hsb']⟩
    · rw [hb_neg hcond]
      exact ⟨le_min (by rw [hL_eq]; exact hL0.le) (le_max_of_le_right hd_Icc.1), min_le_left _ _⟩
  have hab : a ≤ b := by
    by_cases hcond : (K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v
    · have hK1 := one_le_of_mul_eq_two hcond.1
      rw [hb_pos hcond]
      have h1 : s - ((K + 1 : ℕ) : ℝ) * v = s - (K : ℝ) * v - v := by push_cast; ring
      have hxc : c < s - (K : ℝ) * v := by dsimp only [c]; linarith [hcond.2]
      have hd_le : d ≤ s - (K : ℝ) * v := by
        rw [hd_eq, hs_eq, hv_eq, hL_eq]
        refine max_le ?_ ?_
        · rw [← hs_eq, ← hv_eq, ← hL_eq]; linarith [hx.1, hcond.2]
        · have : (K : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
          nlinarith
      exact (min_le_right _ _).trans (max_le hxc.le hd_le)
    · rw [hb_neg hcond]
      exact le_min ((min_le_left _ _).trans hsb'.le) (min_le_right _ _)
  have hadd_mono : StrictMonoOn (fun y : ℝ ↦ (g y).toReal + y) (Icc L (s - v)) := by
    intro y₁ hy₁ y₂ hy₂ hy
    dsimp only
    rw [htoReal y₁ ⟨hy₁.1, hy₁.2.trans hsb'.le⟩, htoReal y₂ ⟨hy₂.1, hy₂.2.trans hsb'.le⟩]
    exact semiPulledRaw_add_id_strictMonoOn hγ1 hμ0 (hs_eq ▸ hv_eq ▸ hy₁.2)
      (hs_eq ▸ hv_eq ▸ hy₂.2) hy
  have hsub_mono_left : StrictMonoOn (fun y : ℝ ↦ (g y).toReal - y)
      (Icc L (s - ((K + 1 : ℕ) : ℝ) * v)) := by
    intro y₁ hy₁ y₂ hy₂ hy
    dsimp only
    have hyb : y₂ ≤ 0 := by
      have h1 : (1 : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos K
      nlinarith [hy₂.2, hsb']
    rw [htoReal y₁ ⟨hy₁.1, hy.le.trans hyb⟩, htoReal y₂ ⟨hy₁.1.trans hy.le, hyb⟩]
    exact semiPulledRaw_sub_id_strictMonoOn' hγ1 hμ0 (hs_eq ▸ hv_eq ▸ hy₁.2)
      (hs_eq ▸ hv_eq ▸ hy₂.2) hy
  set t₀ : ℝ := if (K : ℝ) * μ = 2 then s - (K : ℝ) * v else s - ((K + 1 : ℕ) : ℝ) * v
  have hsub_anti_tail : StrictAntiOn (fun y : ℝ ↦ (g y).toReal - y) (Icc (max L t₀) 0) := by
    intro y₁ hy₁ y₂ hy₂ hy
    dsimp only
    rw [htoReal y₁ ⟨(le_max_left L t₀).trans hy₁.1, hy₁.2⟩,
      htoReal y₂ ⟨(le_max_left L t₀).trans hy₂.1, hy₂.2⟩]
    have ht₀_eq : t₀ = if (regimeIdxTwo μ : ℝ) * μ = 2 then
        semiPulledThreshold γ μ - (regimeIdxTwo μ : ℝ) * semiPulledSpeed γ
      else semiPulledThreshold γ μ - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * semiPulledSpeed γ := by
      dsimp only [t₀, K]; rw [hs_eq, hv_eq]
    exact semiPulledRaw_sub_id_strictAntiOn_tail hγ1 hμ0
      (ht₀_eq ▸ (le_max_right L t₀).trans hy₁.1)
      (ht₀_eq ▸ (le_max_right L t₀).trans hy₂.1) hy
  have hmaxLt₀_le_b : max L t₀ ≤ b := by
    refine max_le hb_mem.1 ?_
    by_cases hK : (K : ℝ) * μ = 2
    · have hK1 := one_le_of_mul_eq_two hK
      have ht₀ : t₀ = s - (K : ℝ) * v := by
        dsimp only [t₀]; exact ite_eq_left_iff.mpr fun h ↦ absurd hK h
      rw [ht₀]
      by_cases hx_lt : x < s - ((K + 1 : ℕ) : ℝ) * v
      · rw [hb_pos ⟨hK, hx_lt⟩]
      · rw [hb_neg (fun h ↦ hx_lt h.2)]
        have hle_x : s - ((K + 1 : ℕ) : ℝ) * v ≤ x := not_lt.1 hx_lt
        have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have h1 : s - ((K + 1 : ℕ) : ℝ) * v = s - (K : ℝ) * v - v := by push_cast; ring
        exact le_min (by nlinarith [hsb'])
          ((by dsimp only [c]; linarith : s - (K : ℝ) * v ≤ c).trans (le_max_left _ _))
    · have ht₀ : t₀ = s - ((K + 1 : ℕ) : ℝ) * v := by
        dsimp only [t₀]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hK
      rw [hb_neg (fun h ↦ hK h.1), ht₀]
      have hle_d : s - ((K + 1 : ℕ) : ℝ) * v ≤ d := by
        rw [hd_eq, hs_eq, hv_eq, hL_eq]; exact le_max_right _ _
      exact le_min ((hle_d.trans hd_le_sb).trans hsb'.le) (hle_d.trans (le_max_right _ _))
  have hconst_ab : ∀ y ∈ Icc a b,
      (g y).toReal - |c - y| = (g a).toReal - |c - a| := by
    intro y hy
    rcases le_or_gt (s - v) c with hsc | hcs
    · have ha_eq : a = s - v := min_eq_left (hsc.trans (le_max_left _ _))
      have hb_eq : b = min 0 c := by
        have hnot : ¬ ((K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v) := by
          rintro ⟨hK, hx_lt⟩
          have hK1 := one_le_of_mul_eq_two hK
          have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          have h1 : s - ((K + 1 : ℕ) : ℝ) * v = s - (K : ℝ) * v - v := by push_cast; ring
          have : c < s - v := by dsimp only [c]; nlinarith [hx_lt, h1]
          linarith
        rw [hb_neg hnot, max_eq_left (hd_le_sb.trans hsc)]
      have hy_sb : s - v ≤ y := ha_eq ▸ hy.1
      have hy_c : y ≤ c := hy.2.trans (hb_eq ▸ min_le_right _ _)
      have ha_c : a ≤ c := ha_eq.le.trans hsc
      rw [htoReal y ⟨ha_mem.1.trans hy.1, hy.2.trans hb_mem.2⟩, htoReal a ha_mem,
        semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit (hs_eq ▸ hv_eq ▸ hy_sb),
        semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit (hs_eq ▸ hv_eq ▸ (ha_eq ▸ le_rfl)),
        abs_of_nonneg (sub_nonneg.2 hy_c), abs_of_nonneg (sub_nonneg.2 ha_c)]
      ring
    · by_cases hcond : (K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v
      · have hK : (K : ℝ) * μ = 2 := hcond.1
        have ha_eq : a = max c d := min_eq_right (max_le hcs.le hd_le_sb)
        have hb_eq : b = s - (K : ℝ) * v := hb_pos hcond
        have hd_bK : d = s - ((K + 1 : ℕ) : ℝ) * v := by
          rw [hd_eq, hs_eq, hv_eq, hL_eq]
          exact max_eq_right (by rw [← hs_eq, ← hv_eq, ← hL_eq]; exact hx.1.trans hcond.2.le)
        have hc_le_a : c ≤ a := ha_eq ▸ le_max_left _ _
        have hy_c : c ≤ y := hc_le_a.trans hy.1
        have ha_mem_flat : a ∈ Icc (semiPulledThreshold γ μ -
            ((K + 1 : ℕ) : ℝ) * semiPulledSpeed γ)
            (semiPulledThreshold γ μ - (K : ℝ) * semiPulledSpeed γ) := by
          rw [← hs_eq, ← hv_eq, ← hd_bK]
          exact ⟨ha_eq ▸ le_max_right _ _, hab.trans hb_eq.le⟩
        have hy_mem_flat : y ∈ Icc (semiPulledThreshold γ μ -
            ((K + 1 : ℕ) : ℝ) * semiPulledSpeed γ)
            (semiPulledThreshold γ μ - (K : ℝ) * semiPulledSpeed γ) := by
          rw [← hs_eq, ← hv_eq, ← hd_bK]
          exact ⟨(ha_eq ▸ le_max_right _ _).trans hy.1, hy.2.trans hb_eq.le⟩
        have hconst := semiPulledRaw_sub_id_const_on_flat hγ0 hγ1 hμ0 hμ1 hcrit hK
          hy_mem_flat ha_mem_flat
        rw [htoReal y ⟨ha_mem.1.trans hy.1, hy.2.trans hb_mem.2⟩, htoReal a ha_mem,
          abs_of_nonpos (sub_nonpos.2 hy_c), abs_of_nonpos (sub_nonpos.2 hc_le_a)]
        linarith
      · have ha_eq : a = max c d := min_eq_right (max_le hcs.le hd_le_sb)
        have hb_eq : b = max c d := by
          rw [hb_neg hcond, min_eq_right ((max_le hcs.le hd_le_sb).trans hsb'.le)]
        rw [le_antisymm (hy.2.trans (by rw [hb_eq, ← ha_eq])) hy.1]
  have hlt_out : ∀ y ∈ Icc L 0, y ∉ Icc a b →
      (g y).toReal - |c - y| < (g a).toReal - |c - a| := by
    intro y hy hy_not
    rcases not_and_or.1 hy_not with hya | hby
    · have hy_lt : y < a := lt_of_not_ge hya
      have ha_sb : a ≤ s - v := min_le_left _ _
      rcases lt_or_ge y (min c (s - v)) with hy_min | hmin_y
      · have hy_c : y ≤ c := hy_min.le.trans (min_le_left _ _)
        have hy_sb : y ≤ s - v := hy_min.le.trans (min_le_right _ _)
        have hadd_lt := hadd_mono ⟨hy.1, hy_sb⟩ ⟨hy.1.trans hy_min.le, min_le_right _ _⟩ hy_min
        dsimp only at hadd_lt
        rw [abs_of_nonneg (sub_nonneg.2 hy_c)]
        have h_min_le_Fa :
            (g (min c (s - v))).toReal - (c - min c (s - v)) ≤ (g a).toReal - |c - a| := by
          have hmin_le_a : min c (s - v) ≤ a :=
            le_min (min_le_right _ _) ((min_le_left _ _).trans (le_max_left _ _))
          rcases eq_or_lt_of_le hmin_le_a with heq | hlt_a
          · rw [heq, abs_of_nonneg (sub_nonneg.2 (heq ▸ min_le_left c (s - v)))]
          · have hc_lt : c < s - v := by
              by_contra hsc
              have hmin_eq : min c (s - v) = s - v := min_eq_right (not_lt.1 hsc)
              linarith [ha_sb]
            have hc_eq : min c (s - v) = c := min_eq_left hc_lt.le
            rw [hc_eq] at hlt_a
            rw [hc_eq, sub_self]
            have ha_eq : a = d := by
              rw [show a = max c d from min_eq_right (max_le hc_lt.le hd_le_sb)] at hlt_a ⊢
              exact (max_choice c d).resolve_left fun h ↦ by linarith
            have hy_lt_c : y < c := hc_eq ▸ hy_min
            have hLd : L < d := ha_eq ▸ (hy.1.trans_lt (hy_lt_c.trans hlt_a))
            have hd_bK : d = s - ((K + 1 : ℕ) : ℝ) * v := by
              rw [hd_eq] at hLd ⊢
              rw [hs_eq, hv_eq]
              exact (max_choice _ _).resolve_left fun h ↦ by linarith
            have hc_mem : c ∈ Icc L (s - ((K + 1 : ℕ) : ℝ) * v) :=
              ⟨hy.1.trans hy_lt_c.le, hd_bK ▸ ha_eq ▸ hlt_a.le⟩
            have ha_mem' : a ∈ Icc L (s - ((K + 1 : ℕ) : ℝ) * v) :=
              ⟨ha_mem.1, (ha_eq.trans hd_bK).le⟩
            have hsub_lt := hsub_mono_left hc_mem ha_mem' hlt_a
            dsimp only at hsub_lt
            rw [abs_of_nonpos (sub_nonpos.2 hlt_a.le)]
            linarith
        linarith
      · have hmin_eq_c : min c (s - v) = c := by
          apply min_eq_left
          by_contra hsc
          have hle : s - v ≤ c := (not_le.1 hsc).le
          have ha' : a = s - v := min_eq_left (hle.trans (le_max_left _ _))
          have hmin' : min c (s - v) = s - v := min_eq_right hle
          linarith [hy_lt, hmin_y]
        have hc_le_y : c ≤ y := hmin_eq_c ▸ hmin_y
        have hc_lt_a : c < a := hc_le_y.trans_lt hy_lt
        have ha_eq : a = d := by
          have ha_max : a = max c d := min_eq_right (max_le (hc_lt_a.trans_le ha_sb).le hd_le_sb)
          rw [ha_max] at hc_lt_a ⊢
          exact (max_choice c d).resolve_left fun h ↦ by linarith
        have hLd : L < d := ha_eq ▸ (hy.1.trans_lt hy_lt)
        have hd_bK : d = s - ((K + 1 : ℕ) : ℝ) * v := by
          rw [hd_eq] at hLd ⊢
          rw [hs_eq, hv_eq]
          exact (max_choice _ _).resolve_left fun h ↦ by linarith
        have ha_bK : a = s - ((K + 1 : ℕ) : ℝ) * v := ha_eq.trans hd_bK
        have hsub_lt := hsub_mono_left ⟨hy.1, hy_lt.le.trans ha_bK.le⟩
          ⟨ha_mem.1, ha_bK.le⟩ hy_lt
        dsimp only at hsub_lt
        rw [abs_of_nonpos (sub_nonpos.2 hc_le_y), abs_of_nonpos (sub_nonpos.2 hc_lt_a.le)]
        linarith
    · have hy_gt : b < y := lt_of_not_ge hby
      rw [← hconst_ab b ⟨hab, le_rfl⟩]
      rcases le_or_gt (s - v) c with hsc | hcs
      · have hnot : ¬ ((K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v) := by
          rintro ⟨hK, hx_lt⟩
          have hK1 := one_le_of_mul_eq_two hK
          have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
          have h1 : s - ((K + 1 : ℕ) : ℝ) * v = s - (K : ℝ) * v - v := by push_cast; ring
          have : c < s - v := by dsimp only [c]; nlinarith [hx_lt, h1]
          linarith
        have hb_eq : b = min 0 c := by rw [hb_neg hnot, max_eq_left (hd_le_sb.trans hsc)]
        have hc_neg : c < 0 := by
          by_contra h0
          have : b = 0 := hb_eq.trans (min_eq_left (not_lt.1 h0))
          linarith [hy.2]
        have hb_c : b = c := hb_eq.trans (min_eq_right hc_neg.le)
        rw [htoReal y hy, htoReal b hb_mem,
          semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit
            (hs_eq ▸ hv_eq ▸ (hsc.trans (hb_c ▸ hy_gt.le))),
          semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit (hs_eq ▸ hv_eq ▸ (hb_c ▸ hsc)),
          abs_of_nonpos (sub_nonpos.2 (hb_c ▸ hy_gt.le)),
          abs_of_nonpos (sub_nonpos.2 (hb_c ▸ le_rfl))]
        linarith
      · have hc_le_b : c ≤ b := by
          by_cases hcond : (K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v
          · rw [hb_pos hcond]
            have h1 : s - ((K + 1 : ℕ) : ℝ) * v = s - (K : ℝ) * v - v := by push_cast; ring
            dsimp only [c]; linarith [hcond.2]
          · rw [hb_neg hcond, min_eq_right ((max_le hcs.le hd_le_sb).trans hsb'.le)]
            exact le_max_left _ _
        have hc_le_y : c ≤ y := hc_le_b.trans hy_gt.le
        have hsub_lt := hsub_anti_tail ⟨hmaxLt₀_le_b, hb_mem.2⟩
          ⟨hmaxLt₀_le_b.trans hy_gt.le, hy.2⟩ hy_gt
        dsimp only at hsub_lt
        rw [abs_of_nonpos (sub_nonpos.2 hc_le_y), abs_of_nonpos (sub_nonpos.2 hc_le_b)]
        linarith
  have hset : ancestralArgmaxSet g v x = Icc a b :=
    ancestralArgmaxSet_eq_Icc_of_strict hg_conc hg_norm hg_tw ha_mem hb_mem hconst_ab hlt_out
  refine ⟨hset, ?_, ?_⟩
  · rw [ancestralMin_def, hset, csInf_Icc hab]
  · rw [ancestralMax_def, hset, csSup_Icc hab]

/-- Whenever `K * μ < 2`, or `0 ≤ s`, or `s - (K + 1) * v ≤ x`, the literal paper formula
`ancestralMax g v x = min 0 (max (x + v) d)` holds in the semi-pulled regime. -/
theorem ancestralMax_eq_min_zero_max {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v)
    (hcrit : criticalGamma μ < γ) {x : ℝ} (hx : x ∈ Icc L 0)
    (hcond : (regimeIdxTwo μ : ℝ) * μ < 2 ∨ 0 ≤ phenoThreshold γ μ g ∨
      phenoThreshold γ μ g - ((regimeIdxTwo μ + 1 : ℕ) : ℝ) * v ≤ x) :
    ancestralMax g v x = min 0 (max (x + v) (steepCutoff g L)) := by
  rw [(lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx).2.2]
  refine ite_eq_right_iff.mpr fun h ↦ False.elim ?_
  rcases hcond with hK | hs0 | hx_ge
  · exact hK.ne h.1
  · have hsv := threshold_lt_speed_of_critical hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit
    obtain ⟨hv_eq, hs_eq, _, hL_eq, _, _⟩ :=
      prop_sem hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hsv
    have hle := semiPulled_break_le_leftEdge_of_nonneg_threshold hγ0 hγ1 hμ0 hμ1 hcrit h.1
      (hs_eq ▸ hs0)
    rw [← hs_eq, ← hv_eq, ← hL_eq] at hle
    linarith [hx.1, h.2]
  · exact not_lt.2 hx_ge h.2

/-- `lem: Ax`: complete characterization of `ancestralArgmaxSet`, `ancestralMin`, and
`ancestralMax` on `[L, 0]` across both the fully-pulled and semi-pulled regimes. -/
theorem lem_Ax {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ) (hμ1 : μ ≠ 1)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    let s := phenoThreshold γ μ g
    let d := steepCutoff g L
    let K := regimeIdxTwo μ
    (γ ≤ criticalGamma μ → ∀ x ∈ Icc L 0,
      ancestralArgmaxSet g v x = {min (x + v) 0} ∧
        ancestralMin g v x = min (x + v) 0 ∧
        ancestralMax g v x = min (x + v) 0) ∧
    (criticalGamma μ < γ → ∀ x ∈ Icc L 0,
      let a := min (s - v) (max (x + v) d)
      let b := if (K : ℝ) * μ = 2 ∧ x < s - ((K + 1 : ℕ) : ℝ) * v then
          s - (K : ℝ) * v
        else min 0 (max (x + v) d)
      ancestralArgmaxSet g v x = Icc a b ∧
        ancestralMin g v x = a ∧
        ancestralMax g v x = b) :=
  ⟨fun hcrit _ hx ↦ lem_Ax_fullyPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx,
    fun hcrit _ hx ↦ lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx⟩

/-! ### 3. Monotonicity and Finite-Time Ancestral Convergence (`thm:ancestralLineages`) -/

/-- `ancestralMin g v` is monotone non-decreasing on `[L, 0]` in both regimes. -/
theorem ancestralMin_monotoneOn {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) :
    MonotoneOn (ancestralMin g v) (Icc L 0) := by
  intro x₁ hx₁ x₂ hx₂ hx
  rcases le_or_gt γ (criticalGamma μ) with hcrit | hcrit
  · rw [(lem_Ax_fullyPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx₁).2.1,
      (lem_Ax_fullyPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx₂).2.1]
    exact min_le_min_right 0 (add_le_add hx le_rfl)
  · rw [(lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx₁).2.1,
      (lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx₂).2.1]
    exact min_le_min_left _ (max_le_max_right _ (add_le_add hx le_rfl))

/-- `ancestralMax g v` is monotone non-decreasing on `[L, 0]` in both regimes (including the
repaired branch when `2 / μ ∈ ℕ` and `s < 0`). -/
theorem ancestralMax_monotoneOn {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) :
    MonotoneOn (ancestralMax g v) (Icc L 0) := by
  intro x₁ hx₁ x₂ hx₂ hx
  rcases le_or_gt γ (criticalGamma μ) with hcrit | hcrit
  · rw [(lem_Ax_fullyPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx₁).2.2,
      (lem_Ax_fullyPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx₂).2.2]
    exact min_le_min_right 0 (add_le_add hx le_rfl)
  · rw [(lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx₁).2.2,
      (lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx₂).2.2]
    set s := phenoThreshold γ μ g
    set d := steepCutoff g L
    set K := regimeIdxTwo μ
    set t := s - ((K + 1 : ℕ) : ℝ) * v
    by_cases hK : (K : ℝ) * μ = 2
    · have hK1 := one_le_of_mul_eq_two hK
      have hsv := threshold_lt_speed_of_critical hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit
      obtain ⟨hv_eq, hs_eq, _, _, _, _⟩ := prop_sem hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hsv
      have hsb : s - v < 0 := by
        dsimp only [s]
        rw [hs_eq, hv_eq]
        exact sub_neg.2 ((semiPulledThreshold_lt_speed_iff hμ0 hμ1).2 hcrit)
      have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have hv_pos : 0 < v := lem_speed_pos hγ0 hγ1 hμ0 hg_conc hg_norm hg_tw
      have hsK_neg : s - (K : ℝ) * v ≤ 0 := by nlinarith [hsb]
      have hpos : ∀ {z : ℝ}, z < t → (if (K : ℝ) * μ = 2 ∧ z < t then s - (K : ℝ) * v
          else min 0 (max (z + v) d)) = s - (K : ℝ) * v := fun hz ↦
        ite_eq_left_iff.mpr fun h ↦ absurd ⟨hK, hz⟩ h
      have hneg : ∀ {z : ℝ}, ¬ z < t → (if (K : ℝ) * μ = 2 ∧ z < t then s - (K : ℝ) * v
          else min 0 (max (z + v) d)) = min 0 (max (z + v) d) := fun hz ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h.2 hz
      by_cases hx₂_lt : x₂ < t
      · rw [hpos (hx.trans_lt hx₂_lt), hpos hx₂_lt]
      · rw [hneg hx₂_lt]
        by_cases hx₁_lt : x₁ < t
        · rw [hpos hx₁_lt]
          have hle_xv : s - (K : ℝ) * v ≤ x₂ + v := by
            have : s - (K : ℝ) * v = t + v := by dsimp only [t]; push_cast; ring
            linarith [not_lt.1 hx₂_lt]
          exact le_min hsK_neg (hle_xv.trans (le_max_left _ _))
        · rw [hneg hx₁_lt]
          exact min_le_min_left 0 (max_le_max_right _ (add_le_add hx le_rfl))
    · have hneg : ∀ {z : ℝ}, (if (K : ℝ) * μ = 2 ∧ z < t then s - (K : ℝ) * v
          else min 0 (max (z + v) d)) = min 0 (max (z + v) d) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h.1 hK
      rw [hneg, hneg]
      exact min_le_min_left 0 (max_le_max_right _ (add_le_add hx le_rfl))

private lemma iterate_mem_Icc_of_mapsTo {f : ℝ → ℝ} {S : Set ℝ}
    (hf : ∀ x ∈ S, f x ∈ S) {x : ℝ} (hx : x ∈ S) (j : ℕ) : f^[j] x ∈ S := by
  induction j with
  | zero => exact hx
  | succ m ih => simpa only [Function.iterate_succ_apply'] using hf _ ih

/-- `thm:ancestralLineages`: monotonicity and finite-time eventual behavior of `A^j(x)` and
`(A^+)^j(x)` for all `x ∈ [L, 0]` in both the fully-pulled and semi-pulled regimes. -/
theorem thm_ancestralLineages {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ1 : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) :
    MonotoneOn (ancestralMin g v) (Icc L 0) ∧
      MonotoneOn (ancestralMax g v) (Icc L 0) ∧
      (γ ≤ criticalGamma μ → ∀ x ∈ Icc L 0,
        (∀ j : ℕ, |L| ≤ (j : ℝ) * v →
          (ancestralMin g v)^[j] x = 0 ∧ (ancestralMax g v)^[j] x = 0) ∧
        (∃ J : ℕ, ∀ j ≥ J,
          (ancestralMin g v)^[j] x = 0 ∧ (ancestralMax g v)^[j] x = 0)) ∧
      (criticalGamma μ < γ →
        let c₁ := ancestralIntervalWidth γ μ
        0 < c₁ ∧ ∀ x ∈ Icc L 0,
          (∀ j : ℕ, |L| ≤ (j : ℝ) * v →
            (ancestralMin g v)^[j] x = -c₁ ∧ (ancestralMax g v)^[j] x = 0) ∧
          (∃ J : ℕ, ∀ j ≥ J,
            (ancestralMin g v)^[j] x = -c₁ ∧ (ancestralMax g v)^[j] x = 0)) := by
  have hmono_min := ancestralMin_monotoneOn hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw
  have hmono_max := ancestralMax_monotoneOn hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw
  have hmin_maps : ∀ x ∈ Icc L 0, ancestralMin g v x ∈ Icc L 0 := fun x _ ↦
    (ancestralMin_le_ancestralMax hg_conc hg_norm hg_tw x).1
  have hmax_maps : ∀ x ∈ Icc L 0, ancestralMax g v x ∈ Icc L 0 := fun x _ ↦
    (ancestralMin_le_ancestralMax hg_conc hg_norm hg_tw x).2.1
  have hv_pos : 0 < v := lem_speed_pos hγ0 hγ1 hμ0 hg_conc hg_norm hg_tw
  have hL0 : L < 0 := norm_lt_zero' hg_norm
  have hL_abs : |L| = -L := abs_of_neg hL0
  refine ⟨hmono_min, hmono_max, ?_, ?_⟩
  · intro hcrit x hx
    have hiter_eq : ∀ j : ℕ,
        (ancestralMin g v)^[j] x = min (x + (j : ℝ) * v) 0 ∧
        (ancestralMax g v)^[j] x = min (x + (j : ℝ) * v) 0 := by
      intro j
      induction j with
      | zero => simpa using (min_eq_left hx.2).symm
      | succ m ih =>
        have hax_min := (lem_Ax_fullyPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit
          (iterate_mem_Icc_of_mapsTo hmin_maps hx m)).2.1
        have hax_max := (lem_Ax_fullyPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit
          (iterate_mem_Icc_of_mapsTo hmax_maps hx m)).2.2
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hax_min, hax_max, ih.1,
          ih.2]
        have heq : min (x + (m : ℝ) * v) 0 + v = min (x + ((m + 1 : ℕ) : ℝ) * v) v := by
          rw [min_add, zero_add]
          congr 1; push_cast; ring
        rw [heq, min_assoc, min_eq_right hv_pos.le]
        exact ⟨rfl, rfl⟩
    have hstep : ∀ j : ℕ, |L| ≤ (j : ℝ) * v →
        (ancestralMin g v)^[j] x = 0 ∧ (ancestralMax g v)^[j] x = 0 := by
      intro j hj
      have h0 : 0 ≤ x + (j : ℝ) * v := by linarith [hx.1, hL_abs]
      rw [(hiter_eq j).1, (hiter_eq j).2, min_eq_right h0]
      exact ⟨rfl, rfl⟩
    obtain ⟨J, hJ⟩ := exists_nat_ge (|L| / v)
    exact ⟨hstep, ⟨J, fun j hj ↦ hstep j ((div_le_iff₀ hv_pos).1 (hJ.trans (Nat.cast_le.2 hj)))⟩⟩
  · intro hcrit
    dsimp only
    have hc₁_pos : 0 < ancestralIntervalWidth γ μ := ancestralIntervalWidth_pos hμ0 hμ1 hcrit
    have hsv := threshold_lt_speed_of_critical hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit
    obtain ⟨hv_eq, hs_eq, _, _, _, _⟩ := prop_sem hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hsv
    set s := phenoThreshold γ μ g
    set d := steepCutoff g L
    set K := regimeIdxTwo μ
    have hc₁_eq : -ancestralIntervalWidth γ μ = s - v := by
      rw [ancestralIntervalWidth_eq_sub, hs_eq, hv_eq]; ring
    have hsb : s - v < 0 := by linarith [hc₁_pos]
    have hmin_bounds : ∀ x ∈ Icc L 0, ∀ j : ℕ, 1 ≤ j →
        min (s - v) (x + (j : ℝ) * v) ≤ (ancestralMin g v)^[j] x ∧
          (ancestralMin g v)^[j] x ≤ s - v := by
      intro x hx j hj1
      induction j, hj1 using Nat.le_induction with
      | base =>
        simp only [Function.iterate_one, Nat.cast_one, one_mul]
        rw [(lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit hx).2.1]
        exact ⟨le_min (min_le_left _ _) ((min_le_right _ _).trans (le_max_left _ _)),
          min_le_left _ _⟩
      | @succ m hm ih =>
        have hax := (lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit
          (iterate_mem_Icc_of_mapsTo hmin_maps hx m)).2.1
        rw [Function.iterate_succ_apply', hax]
        refine ⟨le_min (min_le_left _ _) ?_, min_le_left _ _⟩
        have h1 : min (s - v) (x + ((m + 1 : ℕ) : ℝ) * v) ≤ (ancestralMin g v)^[m] x + v := by
          have h2 : min (s - v) (x + (m : ℝ) * v) + v = min s (x + ((m + 1 : ℕ) : ℝ) * v) := by
            rw [min_add, sub_add_cancel]; congr 1; push_cast; ring
          have h3 : min (s - v) (x + ((m + 1 : ℕ) : ℝ) * v) ≤
              min s (x + ((m + 1 : ℕ) : ℝ) * v) := min_le_min_right _ (by linarith)
          linarith [ih.1]
        exact h1.trans (le_max_left _ _)
    have hmax_bounds : ∀ x ∈ Icc L 0, ∀ j : ℕ,
        min 0 (x + (j : ℝ) * v) ≤ (ancestralMax g v)^[j] x ∧
          (ancestralMax g v)^[j] x ≤ 0 := by
      intro x hx j
      induction j with
      | zero =>
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, add_zero]
        exact ⟨(min_eq_right hx.2).le, hx.2⟩
      | succ m ih =>
        have hax := (lem_Ax_semiPulled hγ0 hγ1 hμ0 hμ1 hg_conc hg_norm hg_tw hcrit
          (iterate_mem_Icc_of_mapsTo hmax_maps hx m)).2.2
        rw [Function.iterate_succ_apply', hax]
        have h_step : min 0 ((ancestralMax g v)^[m] x + v) ≤
            if (K : ℝ) * μ = 2 ∧ (ancestralMax g v)^[m] x < s - ((K + 1 : ℕ) : ℝ) * v then
              s - (K : ℝ) * v
            else min 0 (max ((ancestralMax g v)^[m] x + v) d) := by
          split_ifs with hcond
          · have h1 : s - ((K + 1 : ℕ) : ℝ) * v = s - (K : ℝ) * v - v := by push_cast; ring
            exact (min_le_right _ _).trans (by linarith [hcond.2])
          · exact le_min (min_le_left _ _) ((min_le_right _ _).trans (le_max_left _ _))
        have h_upper : (if (K : ℝ) * μ = 2 ∧
              (ancestralMax g v)^[m] x < s - ((K + 1 : ℕ) : ℝ) * v then
                s - (K : ℝ) * v
              else min 0 (max ((ancestralMax g v)^[m] x + v) d)) ≤ 0 := by
          split_ifs with hcond
          · have h1K : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast one_le_of_mul_eq_two hcond.1
            nlinarith [hsb]
          · exact min_le_left _ _
        refine ⟨le_trans ?_ h_step, h_upper⟩
        have h2 : min 0 (x + (m : ℝ) * v) + v = min v (x + ((m + 1 : ℕ) : ℝ) * v) := by
          rw [min_add, zero_add]; congr 1; push_cast; ring
        have h3 : min 0 (x + ((m + 1 : ℕ) : ℝ) * v) =
            min 0 (min v (x + ((m + 1 : ℕ) : ℝ) * v)) := by
          rw [← min_assoc, min_eq_left hv_pos.le]
        rw [h3, ← h2]
        exact min_le_min_left 0 (add_le_add ih.1 le_rfl)
    refine ⟨hc₁_pos, fun x hx ↦ ?_⟩
    have hstep : ∀ j : ℕ, |L| ≤ (j : ℝ) * v →
        (ancestralMin g v)^[j] x = -ancestralIntervalWidth γ μ ∧
          (ancestralMax g v)^[j] x = 0 := by
      intro j hj
      have hj1 : 1 ≤ j := by
        by_contra h0
        have hj0 : j = 0 := by omega
        rw [hj0, Nat.cast_zero, zero_mul, hL_abs] at hj
        linarith
      have h0 : 0 ≤ x + (j : ℝ) * v := by linarith [hx.1, hL_abs]
      have hmin_b := hmin_bounds x hx j hj1
      have hmax_b := hmax_bounds x hx j
      rw [min_eq_left (hsb.le.trans h0)] at hmin_b
      rw [min_eq_left h0] at hmax_b
      exact ⟨hc₁_eq ▸ le_antisymm hmin_b.2 hmin_b.1, le_antisymm hmax_b.2 hmax_b.1⟩
    obtain ⟨J, hJ⟩ := exists_nat_ge (|L| / v)
    exact ⟨hstep, ⟨J, fun j hj ↦ hstep j ((div_le_iff₀ hv_pos).1 (hJ.trans (Nat.cast_le.2 hj)))⟩⟩

/-! ### 4. Ancestral Bulk-Separation and Monotonicity Remarks -/

/-- Remark (Section S.1, `luckyArXiv.tex:756-758`): in the semi-pulled regime
(`criticalGamma μ < γ`), the ancestral interval width `c₁ := ancestralIntervalWidth γ μ`
satisfies `L < -c₁ < 0` (`-c₁ ∈ Ioo L 0`), `g c₁ = ⊥ < γ`, and for `μ < 1`,
`g (-c₁) = c₁ < γ` (matching the `v2` statement that $L < -c_1$ and $g(-c_1) < \gamma$ when
$\mu < 1$: ancestors come from neither the bulk `{y | g y = γ}` nor the tip), while for
`1 < μ`, `g (-c₁) = γ`. -/
theorem semiPulledWave_at_neg_ancestralWidth {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) (hcrit : criticalGamma μ < γ) :
    let g := semiPulledWave γ μ
    let c₁ := ancestralIntervalWidth γ μ
    0 < c₁ ∧
      -c₁ ∈ Ioo (semiPulledLeftEdge γ μ) 0 ∧
      g c₁ = ⊥ ∧
      g c₁ < (γ : EReal) ∧
      (μ < 1 → g (-c₁) = (c₁ : EReal) ∧ g (-c₁) < (γ : EReal)) ∧
      (1 < μ → g (-c₁) = (γ : EReal)) := by
  dsimp only
  set g := semiPulledWave γ μ
  set c₁ := ancestralIntervalWidth γ μ
  have hc₁_pos : 0 < c₁ := ancestralIntervalWidth_pos hμ0 hμ1 hcrit
  have hneg_c₁ : -c₁ = semiPulledThreshold γ μ - semiPulledSpeed γ := by
    dsimp only [c₁]; rw [ancestralIntervalWidth_eq_sub]; ring
  obtain ⟨_, hL_sb, hsb, _, _, _, _⟩ :=
    semiPulledRaw_leftEdge_bounds hγ0 hγ1 hμ0 hμ1 hcrit
  have hmem : -c₁ ∈ Ioo (semiPulledLeftEdge γ μ) 0 := by rw [hneg_c₁]; exact ⟨hL_sb, hsb⟩
  have hnorm := semiPulledWave_isNormalizedWave hγ0 hγ1 hμ0 hμ1 hcrit
  have hc₁_not : c₁ ∉ Icc (semiPulledLeftEdge γ μ) 0 := fun h ↦ hc₁_pos.not_ge h.2
  have hg_c₁ : g c₁ = ⊥ := norm_eq_bot' hnorm hc₁_not
  have hg_neg_c₁ : g (-c₁) = (c₁ : EReal) := by
    have hraw := semiPulledRaw_eq_neg_of_ge hγ0 hγ1 hμ0 hμ1 hcrit (by rw [← hneg_c₁])
    rw [neg_neg] at hraw
    dsimp only [g]
    rw [semiPulledWave_apply, hraw, piProj_coe_of_nonneg hc₁_pos.le]
  have hdiff : γ - c₁ =
      (regimeIdx μ : ℝ) * (2 - ((regimeIdx μ : ℝ) + 1) * μ) * (1 - γ) / 2 := by
    dsimp only [c₁]; rw [ancestralIntervalWidth_def]; ring
  refine ⟨hc₁_pos, hmem, hg_c₁, hg_c₁ ▸ EReal.bot_lt_coe γ, ?_, ?_⟩
  · intro hμ_lt
    obtain ⟨hk_pos, hsub1, _⟩ := regimeIdx_denom_pos hμ0 hμ_lt
    have h1g : 0 < 1 - γ := sub_pos.2 hγ1
    have hc₁_lt : c₁ < γ := by linarith [mul_pos (mul_pos hk_pos hsub1) h1g]
    exact ⟨hg_neg_c₁, hg_neg_c₁ ▸ EReal.coe_lt_coe_iff.2 hc₁_lt⟩
  · intro hμ_gt
    have hk0 : regimeIdx μ = 0 := regimeIdx_eq_zero_of_one_lt hμ_gt
    rw [hk0, Nat.cast_zero, zero_mul, zero_mul, zero_div] at hdiff
    have hc₁_eq : c₁ = γ := by linarith
    rw [hg_neg_c₁, hc₁_eq]

private noncomputable def widthBranch (n : ℕ) (μ : ℝ) : ℝ :=
  (n : ℝ) * (2 - ((n : ℝ) + 1) * μ)

private lemma widthBranch_le_regimeIdx {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    widthBranch n μ ≤ widthBranch (regimeIdx μ) μ := by
  obtain ⟨hk_le, hk_gt⟩ := regimeIdx_bounds hμ
  have hstep : ∀ m : ℕ, widthBranch (m + 1) μ - widthBranch m μ =
      2 * (1 - ((m : ℝ) + 1) * μ) := fun m ↦ by
    simp only [widthBranch, Nat.cast_add, Nat.cast_one]; ring
  rcases le_total n (regimeIdx μ) with hnk | hkn
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hnk
    clear hnk
    induction d generalizing n with
    | zero => rw [add_zero] at hd; rw [hd]
    | succ d ih =>
      have hn1 : n + 1 ≤ regimeIdx μ := by omega
      have hn_le : ((n : ℝ) + 1) ≤ (regimeIdx μ : ℝ) := by exact_mod_cast hn1
      have hmul : ((n : ℝ) + 1) * μ ≤ 1 := (mul_le_mul_of_nonneg_right hn_le hμ.le).trans hk_le
      have hinc : widthBranch n μ ≤ widthBranch (n + 1) μ := by linarith [hstep n]
      exact hinc.trans (ih (n + 1) (by omega))
  · induction n, hkn using Nat.le_induction with
    | base => exact le_rfl
    | @succ m hm ih =>
      have hm_ge : (regimeIdx μ : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
      have hmul : 1 < ((m : ℝ) + 1) * μ :=
        hk_gt.trans_le (mul_le_mul_of_nonneg_right hm_ge hμ.le)
      have hdec : widthBranch (m + 1) μ - widthBranch m μ ≤ 0 := by rw [hstep m]; linarith
      exact (by linarith : widthBranch (m + 1) μ ≤ widthBranch m μ).trans ih

/-- Remark (Section 4.5, `luckyArXiv.tex:486`): for every `γ ∈ (0, 1)`, the semi-pulled
ancestral interval width `μ ↦ ancestralIntervalWidth γ μ = v_s - s_s` is monotone
non-decreasing on `Ioi 0 \ {1}`. -/
theorem ancestralIntervalWidth_monotoneOn_mu {γ : ℝ} (_hγ0 : 0 < γ) (hγ1 : γ < 1) :
    MonotoneOn (fun μ ↦ ancestralIntervalWidth γ μ) (Ioi 0 \ {1}) := by
  intro μ₁ hμ₁ μ₂ hμ₂ hle
  dsimp only
  have h1 : widthBranch (regimeIdx μ₂) μ₂ ≤ widthBranch (regimeIdx μ₂) μ₁ := by
    simp only [widthBranch]
    have hcoeff : 0 ≤ (regimeIdx μ₂ : ℝ) * ((regimeIdx μ₂ : ℝ) + 1) := by positivity
    nlinarith
  have h2 : widthBranch (regimeIdx μ₂) μ₁ ≤ widthBranch (regimeIdx μ₁) μ₁ :=
    widthBranch_le_regimeIdx hμ₁.1 (regimeIdx μ₂)
  have hbranch : widthBranch (regimeIdx μ₂) μ₂ ≤ widthBranch (regimeIdx μ₁) μ₁ := h1.trans h2
  have hwidth : ∀ μ : ℝ, ancestralIntervalWidth γ μ =
      1 - (1 - γ) * (widthBranch (regimeIdx μ) μ / 2 + 1) := fun μ ↦ by
    rw [ancestralIntervalWidth_def, widthBranch]; ring
  rw [hwidth μ₁, hwidth μ₂]
  have h1g : 0 < 1 - γ := sub_pos.2 hγ1
  nlinarith

end Papers.arxiv_2503_21849

end
