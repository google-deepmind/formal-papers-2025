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

public import Papers.arxiv_2503_21849.Defs
public import Mathlib.Topology.EMetricSpace.Lipschitz

import PaperLib.Data.EReal.Lattice
import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import TauCeti.Data.EReal.Operations

/-!
# A Priori Properties of the Deterministic Dynamics

This module formalizes Section S.2 ("Some a priori properties of the deterministic dynamics") of
`arXiv:2503.21849v2`, establishing concavity preservation under tropical sup-convolution,
finiteness and Lipschitz regularity of the phenotypic and selection-mutation operators, threshold
attainment, dual formulations (`lem: s`, `prop: sngn`), the slope-bound monotonicity lemma
(`lem: lambda`), and translation equivariance for traveling waves.

## Main declarations

- `Papers.arxiv_2503_21849.supConvEReal`: tropical sup-convolution in `EReal`.
- `Papers.arxiv_2503_21849.lem_concave_hypograph`,
  `Papers.arxiv_2503_21849.lem_concave`: concavity preservation under sup-convolution.
- `Papers.arxiv_2503_21849.IsConcaveProfile.exists_bddAbove_of_hasCompactSupport`: upper
  boundedness of compactly supported concave profiles.
- `Papers.arxiv_2503_21849.lipschitzWith_toReal_phenoBar`,
  `Papers.arxiv_2503_21849.lipschitzWith_toReal_psiOp`,
  `Papers.arxiv_2503_21849.lipschitzWith_toReal_phiOp`: Lipschitz continuity of the operators.
- `Papers.arxiv_2503_21849.prop_regularityG`: concavity propagation along `dynGeno` and
  `dynPhenoNext`.
- `Papers.arxiv_2503_21849.iSup_phiOp_eq_phenoBar`, `Papers.arxiv_2503_21849.lem_s_antitone`,
  `Papers.arxiv_2503_21849.prop_sngn`, `Papers.arxiv_2503_21849.lem_lambda`: dual threshold
  dynamics and slope bound.
- `Papers.arxiv_2503_21849.isTravelingWave_of_one_step`: reduction of `IsTravelingWave` to
  one-step invariance.
- `Papers.arxiv_2503_21849.phenoBar_strictAnti_of_le_gamma`,
  `Papers.arxiv_2503_21849.iSup_genoStep_eq_gamma_iff`,
  `Papers.arxiv_2503_21849.dynThresholdNext_unique_iSup_eq_gamma`: free-boundary uniqueness of
  the phenotypic threshold (`\eqref{eq: deterministicDynamic2}`).

## Source correspondence

Corresponds to `luckyArXiv.tex`, Section S.2 (lines 868–975) and
Section 4.1 (`\eqref{eq: deterministicDynamic2}`, lines 277–285):
- `\label{lem:concave}`: `lem_concave_hypograph`, `lem_concave`.
- `\label{prop:regularityG}`: `prop_regularityG`.
- `\label{lem: s}`: `iSup_phiOp_eq_phenoBar`, `lem_s_antitone`.
- `\label{prop: sngn}`: `prop_sngn`.
- `\label{lem: lambda}`: `lem_lambda`.
- `luckyArXiv.tex:277-285, 871`: `phenoBar_strictAnti_of_le_gamma`, `iSup_genoStep_eq_gamma_iff`,
  `dynThresholdNext_unique_iSup_eq_gamma`.
-/

public section

namespace Papers.arxiv_2503_21849

open Set

/-! ### 1. Tropical Sup-Convolution and Concavity Preservation (`lem:concave`) -/

/-- Tropical sup-convolution $(f \mathbin{\Box}_{\sup} g)(x) = \sup_{z \in \mathbb{R}}
(f(z) + g(x - z))$ in `EReal`. -/
noncomputable def supConvEReal (f g : ℝ → EReal) (x : ℝ) : EReal :=
  ⨆ z : ℝ, (f z + g (x - z))

/-- Definitional expansion of `supConvEReal`. -/
theorem supConvEReal_def (f g : ℝ → EReal) (x : ℝ) :
    supConvEReal f g x = ⨆ z : ℝ, (f z + g (x - z)) := by rfl

/-- Each summand `f z + g (x - z)` is bounded above by `supConvEReal f g x`. -/
theorem le_supConvEReal (f g : ℝ → EReal) (x z : ℝ) :
    f z + g (x - z) ≤ supConvEReal f g x :=
  le_iSup (fun w : ℝ ↦ f w + g (x - w)) z

/-- Characterization of upper bounds on `supConvEReal f g x`. -/
theorem supConvEReal_le_iff {f g : ℝ → EReal} {x : ℝ} {a : EReal} :
    supConvEReal f g x ≤ a ↔ ∀ z : ℝ, f z + g (x - z) ≤ a :=
  iSup_le_iff

/-- Commutativity of tropical sup-convolution on `ℝ`. -/
theorem supConvEReal_comm (f g : ℝ → EReal) : supConvEReal f g = supConvEReal g f := by
  ext x
  simp only [supConvEReal_def]
  have hshift := (Equiv.subLeft x).iSup_comp (g := fun z : ℝ ↦ g z + f (x - z))
  rw [← hshift]
  refine iSup_congr fun z ↦ ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  exact add_comm _ _

/-- If both profiles are uniformly bounded above by reals, their sup-convolution is never `⊤`. -/
theorem supConvEReal_ne_top_of_bddAbove {f g : ℝ → EReal} {M N : ℝ}
    (hf : ∀ x : ℝ, f x ≤ (M : EReal)) (hg : ∀ x : ℝ, g x ≤ (N : EReal)) (x : ℝ) :
    supConvEReal f g x ≠ ⊤ := by
  have hle : supConvEReal f g x ≤ ((M + N : ℝ) : EReal) := by
    rw [supConvEReal_le_iff]
    intro z
    rw [EReal.coe_add]
    exact add_le_add (hf z) (hg (x - z))
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hle

private lemma ereal_neg_add_of_ne_top {a b : EReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤) :
    -(a + b) = -a + -b := by
  cases a with
  | top => exact absurd rfl ha
  | bot =>
    cases b with
    | top => exact absurd rfl hb
    | bot => simp
    | coe _ => simp
  | coe r =>
    cases b with
    | top => exact absurd rfl hb
    | bot => simp
    | coe s =>
      simp only [← EReal.coe_add, ← EReal.coe_neg]
      ring_nf

private lemma neg_supConvEReal_eq_infConv {f g : ℝ → EReal}
    (hf : ∀ x : ℝ, f x ≠ ⊤) (hg : ∀ x : ℝ, g x ≠ ⊤) :
    -supConvEReal f g = VariationalAnalysis.infConv (-f) (-g) := by
  ext x
  simp only [Pi.neg_apply, supConvEReal_def, VariationalAnalysis.infConv_apply, EReal.neg_iSup]
  refine iInf_congr fun z ↦ ?_
  exact ereal_neg_add_of_ne_top (hf z) (hg (x - z))

/-- `lem:concave` (hypograph convexity): the sup-convolution of two concave profiles has a convex
hypograph. -/
theorem lem_concave_hypograph {f g : ℝ → EReal}
    (hf : IsConcaveProfile f) (hg : IsConcaveProfile g) :
    Convex ℝ (Convex.hypograph (supConvEReal f g)) := by
  have hf_bot : ∀ z : ℝ, (-f) z ≠ ⊥ := fun z ↦ by
    simpa [Pi.neg_apply, EReal.neg_eq_bot_iff] using hf.ne_top z
  have hg_bot : ∀ z : ℝ, (-g) z ≠ ⊥ := fun z ↦ by
    simpa [Pi.neg_apply, EReal.neg_eq_bot_iff] using hg.ne_top z
  have hf_epi : Convex ℝ {p : ℝ × ℝ | (-f) p.1 ≤ (p.2 : EReal)} :=
    (Convex.convex_hypograph_iff_convex_epigraph_neg f).1 hf.convex_hypograph
  have hg_epi : Convex ℝ {p : ℝ × ℝ | (-g) p.1 ≤ (p.2 : EReal)} :=
    (Convex.convex_hypograph_iff_convex_epigraph_neg g).1 hg.convex_hypograph
  have hinf := VariationalAnalysis.convex_epigraph_infConv hf_bot hg_bot hf_epi hg_epi
  rw [← neg_supConvEReal_eq_infConv hf.ne_top hg.ne_top] at hinf
  exact (Convex.convex_hypograph_iff_convex_epigraph_neg (supConvEReal f g)).2 hinf

/-- `lem:concave`: the sup-convolution of two concave profiles is a concave profile whenever it
never takes the value `⊤`. -/
theorem lem_concave {f g : ℝ → EReal} (hf : IsConcaveProfile f) (hg : IsConcaveProfile g)
    (htop : ∀ x : ℝ, supConvEReal f g x ≠ ⊤) :
    IsConcaveProfile (supConvEReal f g) := by
  rw [isConcaveProfile_def]
  exact ⟨htop, lem_concave_hypograph hf hg⟩

/-- Adding a constant on the left preserves `IsConcaveProfile`. -/
theorem IsConcaveProfile.const_add {g : ℝ → EReal} (hg : IsConcaveProfile g) (c : ℝ) :
    IsConcaveProfile (fun x : ℝ ↦ (c : EReal) + g x) := by
  have hfun : (fun x : ℝ ↦ (c : EReal) + g x) = fun x : ℝ ↦ g x + (c : EReal) := by
    ext x
    exact add_comm _ _
  rw [hfun]
  exact hg.add_concaveOn (concaveOn_const c convex_univ)

/-- The nonnegative support `profileSupport g` of a concave profile is convex. -/
theorem IsConcaveProfile.convex_profileSupport {g : ℝ → EReal} (hg : IsConcaveProfile g) :
    Convex ℝ (profileSupport g) := by
  intro x hx y hy a b ha hb hab
  rw [mem_profileSupport_iff] at hx hy ⊢
  have hx' : (x, (0 : ℝ)) ∈ Convex.hypograph g := by simpa [Convex.mem_hypograph_iff] using hx
  have hy' : (y, (0 : ℝ)) ∈ Convex.hypograph g := by simpa [Convex.mem_hypograph_iff] using hy
  simpa [Convex.mem_hypograph_iff, smul_eq_mul] using hg.convex_hypograph hx' hy' ha hb hab

private lemma ne_bot_of_mem_profileSupport {g : ℝ → EReal} {x : ℝ} (hx : x ∈ profileSupport g) :
    g x ≠ ⊥ := fun hbot ↦ by
  have h0 : (0 : EReal) ≤ g x := mem_profileSupport_iff.1 hx
  rw [hbot] at h0
  exact absurd h0 (not_le.mpr EReal.bot_lt_zero)

/-- A concave profile with compact nonnegative support is uniformly bounded above by a nonnegative
real number. -/
theorem IsConcaveProfile.exists_bddAbove_of_hasCompactSupport {g : ℝ → EReal}
    (hg : IsConcaveProfile g) (hsupp : HasCompactSupportProfile g) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, g x ≤ (M : EReal) := by
  obtain ⟨a, ha⟩ := hsupp.isCompact.exists_isLeast hsupp.nonempty
  obtain ⟨b, hb⟩ := hsupp.isCompact.exists_isGreatest hsupp.nonempty
  have hab : a ≤ b := hb.2 ha.1
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have ha_ne_bot := ne_bot_of_mem_profileSupport ha.1
    refine ⟨(g a).toReal, EReal.toReal_nonneg (mem_profileSupport_iff.1 ha.1), fun x ↦ ?_⟩
    by_cases hx : x ∈ profileSupport g
    · rw [le_antisymm (hb.2 hx) (ha.2 hx), EReal.coe_toReal (hg.ne_top a) ha_ne_bot]
    · rw [hsupp.eq_bot_of_notMem hx]
      exact bot_le
  · set c : ℝ := (a + b) / 2
    have hc_mem : c ∈ profileSupport g := by
      have hc_comb : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = c := by
        simp only [smul_eq_mul, c]
        ring
      rw [← hc_comb]
      exact hg.convex_profileSupport ha.1 hb.1 (by norm_num) (by norm_num) (by norm_num)
    have hc_ne_bot := ne_bot_of_mem_profileSupport hc_mem
    have ha_ne_bot := ne_bot_of_mem_profileSupport ha.1
    have hb_ne_bot := ne_bot_of_mem_profileSupport hb.1
    have ha_real : 0 ≤ (g a).toReal := EReal.toReal_nonneg (mem_profileSupport_iff.1 ha.1)
    have hb_real : 0 ≤ (g b).toReal := EReal.toReal_nonneg (mem_profileSupport_iff.1 hb.1)
    have hc_real : 0 ≤ (g c).toReal := EReal.toReal_nonneg (mem_profileSupport_iff.1 hc_mem)
    refine ⟨2 * (g c).toReal, by positivity, fun x ↦ ?_⟩
    by_cases hx : x ∈ profileSupport g
    · have hx_ne_bot := ne_bot_of_mem_profileSupport hx
      have hax : a ≤ x := ha.2 hx
      have hxb : x ≤ b := hb.2 hx
      have hx_real_nonneg : 0 ≤ (g x).toReal := EReal.toReal_nonneg (mem_profileSupport_iff.1 hx)
      have hle_real : (g x).toReal ≤ 2 * (g c).toReal := by
        by_cases hxc : x ≤ c
        · have hbx : 0 < b - x := by dsimp [c] at *; linarith
          set t : ℝ := (b - c) / (b - x)
          have ht_half : 1 / 2 ≤ t := by
            rw [le_div_iff₀ hbx]
            dsimp [c]
            linarith
          have ht_le : t ≤ 1 := (div_le_one hbx).2 (by dsimp [c] at hxc ⊢; linarith)
          have h1t : 0 ≤ 1 - t := by linarith
          have hcomb_x : t * x + (1 - t) * b = c := by
            dsimp [t]
            field_simp [hbx.ne']
            dsimp [c]
            ring
          have hcomb := hg.le_comb hx_ne_bot hb_ne_bot (by linarith) h1t (by ring)
          rw [hcomb_x, ← EReal.coe_toReal (hg.ne_top c) hc_ne_bot, EReal.coe_le_coe_iff] at hcomb
          have hmul : (1 / 2 : ℝ) * (g x).toReal ≤ t * (g x).toReal :=
            mul_le_mul_of_nonneg_right ht_half hx_real_nonneg
          have hterm : 0 ≤ (1 - t) * (g b).toReal := mul_nonneg h1t hb_real
          linarith
        · have hcx : c ≤ x := le_of_not_ge hxc
          have hxa : 0 < x - a := by dsimp [c] at *; linarith
          set t : ℝ := (c - a) / (x - a)
          have ht_half : 1 / 2 ≤ t := by
            rw [le_div_iff₀ hxa]
            dsimp [c]
            linarith
          have ht_le : t ≤ 1 := (div_le_one hxa).2 (by dsimp [c] at hcx ⊢; linarith)
          have h1t : 0 ≤ 1 - t := by linarith
          have hcomb_x : t * x + (1 - t) * a = c := by
            dsimp [t]
            field_simp [hxa.ne']
            dsimp [c]
            ring
          have hcomb := hg.le_comb hx_ne_bot ha_ne_bot (by linarith) h1t (by ring)
          rw [hcomb_x, ← EReal.coe_toReal (hg.ne_top c) hc_ne_bot, EReal.coe_le_coe_iff] at hcomb
          have hmul : (1 / 2 : ℝ) * (g x).toReal ≤ t * (g x).toReal :=
            mul_le_mul_of_nonneg_right ht_half hx_real_nonneg
          have hterm : 0 ≤ (1 - t) * (g a).toReal := mul_nonneg h1t ha_real
          linarith
      rw [← EReal.coe_toReal (hg.ne_top x) hx_ne_bot, EReal.coe_le_coe_iff]
      exact hle_real
    · rw [hsupp.eq_bot_of_notMem hx]
      exact bot_le

/-! ### 2. Finite Bounds, Lipschitz Continuity, Concavity, and Attainment -/

private lemma ereal_sub_coe_le_add_coe {a : EReal} {r s d : ℝ} (h : r ≤ s + d) :
    a - (s : EReal) ≤ a - (r : EReal) + (d : EReal) := by
  cases a with
  | bot => simp
  | top => simp
  | coe x =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith

private lemma ereal_sub_coe_le_of_le {a : EReal} {M : ℝ} (ha : a ≤ (M : EReal)) {r : ℝ}
    (hr : 0 ≤ r) : a - (r : EReal) ≤ (M : EReal) := by
  cases a with
  | bot => simp
  | top => exact absurd ha (not_le.mpr (EReal.coe_lt_top _))
  | coe x =>
    rw [EReal.coe_le_coe_iff] at ha
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

private lemma ereal_coe_add_ne_bot {c : ℝ} {z : EReal} (hz : z ≠ ⊥) :
    (c : EReal) + z ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot c, hz⟩

private lemma ereal_sub_coe_ne_bot {z : EReal} {r : ℝ} (hz : z ≠ ⊥) :
    z - (r : EReal) ≠ ⊥ := by
  cases z with
  | bot => exact absurd rfl hz
  | top => simp
  | coe s =>
    rw [← EReal.coe_sub]
    exact EReal.coe_ne_bot _

private lemma ereal_sub_coe_ne_top {z : EReal} {r : ℝ} (hz : z ≠ ⊤) :
    z - (r : EReal) ≠ ⊤ := by
  cases z with
  | bot => simp
  | top => exact absurd rfl hz
  | coe s =>
    rw [← EReal.coe_sub]
    exact EReal.coe_ne_top _

/-- For `μ ≥ 0`, `phenoBar γ μ g` is antitone in `x`. -/
theorem phenoBar_antitone {γ μ : ℝ} (hμ : 0 ≤ μ) (g : ℝ → EReal) :
    Antitone (phenoBar γ μ g) := by
  intro x₁ x₂ hx
  rw [phenoBar_def, phenoBar_def]
  refine add_le_add le_rfl (iSup_mono fun y ↦ EReal.sub_le_sub le_rfl ?_)
  rw [EReal.coe_le_coe_iff]
  have hc : 0 ≤ min 1 μ := le_min zero_le_one hμ
  exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_right hx y)) hc

/-- If `g` is not identically `⊥`, then `phenoBar γ μ g x ≠ ⊥` everywhere. -/
theorem phenoBar_ne_bot {γ μ : ℝ} {g : ℝ → EReal} (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥) (x : ℝ) :
    phenoBar γ μ g x ≠ ⊥ := by
  obtain ⟨y₀, hy₀⟩ := hbot
  rw [phenoBar_def]
  refine ereal_coe_add_ne_bot fun hsup ↦
    ereal_sub_coe_ne_bot (r := min 1 μ * max (x - y₀) 0) hy₀ ?_
  have hle : g y₀ - ((min 1 μ * max (x - y₀) 0 : ℝ) : EReal) ≤ ⊥ :=
    hsup ▸ le_iSup (fun y : ℝ ↦ g y - ((min 1 μ * max (x - y) 0 : ℝ) : EReal)) y₀
  exact le_bot_iff.1 hle

/-- If `g ≤ M` and `0 ≤ μ`, then `phenoBar γ μ g x ≤ 1 - γ + M`. -/
theorem phenoBar_le_coe_add {γ μ M : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hbdd : ∀ y : ℝ, g y ≤ (M : EReal)) (x : ℝ) :
    phenoBar γ μ g x ≤ ((1 - γ + M : ℝ) : EReal) := by
  rw [phenoBar_def, EReal.coe_add]
  refine add_le_add le_rfl (iSup_le fun y ↦ ?_)
  exact ereal_sub_coe_le_of_le (hbdd y) (mul_nonneg (le_min zero_le_one hμ) (le_max_right _ _))

/-- If `g` is bounded above by a real constant and `0 ≤ μ`, then `phenoBar γ μ g x ≠ ⊤`. -/
theorem phenoBar_ne_top {γ μ : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) (x : ℝ) :
    phenoBar γ μ g x ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (phenoBar_le_coe_add hμ hM x)

/-- For `0 ≤ μ`, `x ↦ (phenoBar γ μ g x).toReal` is `(min 1 μ)`-Lipschitz when `g` is proper
from below and bounded above. -/
theorem lipschitzWith_toReal_phenoBar {γ μ : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    LipschitzWith (Real.toNNReal (min 1 μ)) (fun x : ℝ ↦ (phenoBar γ μ g x).toReal) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x₁ x₂
  set c : ℝ := min 1 μ
  have hc : 0 ≤ c := le_min zero_le_one hμ
  have hstep : ∀ u v : ℝ, phenoBar γ μ g u ≤ phenoBar γ μ g v + ((c * |u - v| : ℝ) : EReal) := by
    intro u v
    rw [phenoBar_def, phenoBar_def, add_assoc]
    refine add_le_add le_rfl ?_
    rw [EReal.iSup_add_coe]
    refine iSup_mono fun y ↦ ereal_sub_coe_le_add_coe ?_
    have hmax : max (v - y) 0 ≤ max (u - y) 0 + |u - v| := by
      apply max_le
      · linarith [neg_le_abs (u - v), le_max_left (u - y) 0]
      · exact add_nonneg (le_max_right _ _) (abs_nonneg _)
    linarith [mul_le_mul_of_nonneg_left hmax hc]
  have hfin : ∀ x : ℝ, ((phenoBar γ μ g x).toReal : EReal) = phenoBar γ μ g x := fun x ↦
    EReal.coe_toReal (phenoBar_ne_top hμ hbdd x) (phenoBar_ne_bot hbot x)
  have h12 : (phenoBar γ μ g x₁).toReal - (phenoBar γ μ g x₂).toReal ≤ c * |x₁ - x₂| := by
    have hle := hstep x₁ x₂
    rw [← hfin x₁, ← hfin x₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  have h21 : (phenoBar γ μ g x₂).toReal - (phenoBar γ μ g x₁).toReal ≤ c * |x₁ - x₂| := by
    have hle := hstep x₂ x₁
    rw [← hfin x₁, ← hfin x₂, ← EReal.coe_add, EReal.coe_le_coe_iff, abs_sub_comm] at hle
    linarith
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal c hc]
  exact abs_sub_le_iff.2 ⟨h12, h21⟩

/-- Continuity of `x ↦ (phenoBar γ μ g x).toReal`. -/
theorem continuous_toReal_phenoBar {γ μ : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    Continuous (fun x : ℝ ↦ (phenoBar γ μ g x).toReal) :=
  (lipschitzWith_toReal_phenoBar hμ hbot hbdd).continuous

/-- Antitonicity of `x ↦ (phenoBar γ μ g x).toReal`. -/
theorem antitone_toReal_phenoBar {γ μ : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    Antitone (fun x : ℝ ↦ (phenoBar γ μ g x).toReal) := fun _ _ hx ↦
  EReal.toReal_le_toReal (phenoBar_antitone hμ g hx)
    (phenoBar_ne_bot hbot _) (phenoBar_ne_top hμ hbdd _)

/-- If `g` is not identically `⊥`, then `psiOp γ g x ≠ ⊥` everywhere. -/
theorem psiOp_ne_bot {γ : ℝ} {g : ℝ → EReal} (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥) (x : ℝ) :
    psiOp γ g x ≠ ⊥ := by
  obtain ⟨y₀, hy₀⟩ := hbot
  rw [psiOp_def]
  refine ereal_coe_add_ne_bot fun hsup ↦ ereal_sub_coe_ne_bot (r := |x - y₀|) hy₀ ?_
  have hle : g y₀ - ((|x - y₀| : ℝ) : EReal) ≤ ⊥ :=
    hsup ▸ le_iSup (fun y : ℝ ↦ g y - ((|x - y| : ℝ) : EReal)) y₀
  exact le_bot_iff.1 hle

/-- If `g ≤ M`, then `psiOp γ g x ≤ 1 - γ + M`. -/
theorem psiOp_le_coe_add {γ M : ℝ} {g : ℝ → EReal} (hbdd : ∀ y : ℝ, g y ≤ (M : EReal))
    (x : ℝ) : psiOp γ g x ≤ ((1 - γ + M : ℝ) : EReal) := by
  rw [psiOp_def, EReal.coe_add]
  exact add_le_add le_rfl (iSup_le fun y ↦ ereal_sub_coe_le_of_le (hbdd y) (abs_nonneg _))

/-- If `g` is bounded above by a real constant, then `psiOp γ g x ≠ ⊤`. -/
theorem psiOp_ne_top {γ : ℝ} {g : ℝ → EReal} (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal))
    (x : ℝ) : psiOp γ g x ≠ ⊤ := by
  obtain ⟨M, hM⟩ := hbdd
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (psiOp_le_coe_add hM x)

/-- `x ↦ (psiOp γ g x).toReal` is `1`-Lipschitz. -/
theorem lipschitzWith_toReal_psiOp {γ : ℝ} {g : ℝ → EReal} (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥)
    (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    LipschitzWith 1 (fun x : ℝ ↦ (psiOp γ g x).toReal) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x₁ x₂
  have hstep : ∀ u v : ℝ, psiOp γ g u ≤ psiOp γ g v + ((|u - v| : ℝ) : EReal) := by
    intro u v
    rw [psiOp_def, psiOp_def, add_assoc]
    refine add_le_add le_rfl ?_
    rw [EReal.iSup_add_coe]
    refine iSup_mono fun y ↦ ereal_sub_coe_le_add_coe ?_
    have : v - y = (u - y) - (u - v) := by ring
    rw [this]
    exact abs_sub _ _
  have hfin : ∀ x : ℝ, ((psiOp γ g x).toReal : EReal) = psiOp γ g x := fun x ↦
    EReal.coe_toReal (psiOp_ne_top hbdd x) (psiOp_ne_bot hbot x)
  have h12 : (psiOp γ g x₁).toReal - (psiOp γ g x₂).toReal ≤ |x₁ - x₂| := by
    have hle := hstep x₁ x₂
    rw [← hfin x₁, ← hfin x₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    linarith
  have h21 : (psiOp γ g x₂).toReal - (psiOp γ g x₁).toReal ≤ |x₁ - x₂| := by
    have hle := hstep x₂ x₁
    rw [← hfin x₁, ← hfin x₂, ← EReal.coe_add, EReal.coe_le_coe_iff, abs_sub_comm] at hle
    linarith
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]
  exact abs_sub_le_iff.2 ⟨h12, h21⟩

/-- Continuity of `x ↦ (psiOp γ g x).toReal`. -/
theorem continuous_toReal_psiOp {γ : ℝ} {g : ℝ → EReal} (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥)
    (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    Continuous (fun x : ℝ ↦ (psiOp γ g x).toReal) :=
  (lipschitzWith_toReal_psiOp hbot hbdd).continuous

/-- If `g` is not identically `⊥`, then `phiOp γ μ ξ g x ≠ ⊥` everywhere. -/
theorem phiOp_ne_bot {γ μ ξ : ℝ} {g : ℝ → EReal} (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥) (x : ℝ) :
    phiOp γ μ ξ g x ≠ ⊥ := by
  rw [phiOp_eq_psiOp_sub]
  exact ereal_sub_coe_ne_bot (psiOp_ne_bot (γ := γ) hbot x)

/-- If `g ≤ M` and `0 ≤ μ`, then `phiOp γ μ ξ g x ≤ 1 - γ + M`. -/
theorem phiOp_le_coe_add {γ μ ξ M : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hbdd : ∀ y : ℝ, g y ≤ (M : EReal)) (x : ℝ) :
    phiOp γ μ ξ g x ≤ ((1 - γ + M : ℝ) : EReal) := by
  rw [phiOp_eq_psiOp_sub]
  exact ereal_sub_coe_le_of_le (psiOp_le_coe_add hbdd x) (mul_nonneg hμ (le_max_right _ _))

/-- If `g` is bounded above by a real constant, then `phiOp γ μ ξ g x ≠ ⊤` everywhere. -/
theorem phiOp_ne_top {γ μ ξ : ℝ} {g : ℝ → EReal} (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal))
    (x : ℝ) : phiOp γ μ ξ g x ≠ ⊤ := by
  rw [phiOp_eq_psiOp_sub]
  exact ereal_sub_coe_ne_top (psiOp_ne_top (γ := γ) hbdd x)

/-- Real value formula `(phiOp γ μ ξ g x).toReal = (psiOp γ g x).toReal - μ * max (ξ - x) 0`. -/
theorem toReal_phiOp_eq {γ μ ξ : ℝ} {g : ℝ → EReal} (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥)
    (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) (x : ℝ) :
    (phiOp γ μ ξ g x).toReal = (psiOp γ g x).toReal - μ * max (ξ - x) 0 := by
  have hfin_phi := EReal.coe_toReal (@phiOp_ne_top γ μ ξ g hbdd x) (@phiOp_ne_bot γ μ ξ g hbot x)
  have hfin_psi := EReal.coe_toReal (@psiOp_ne_top γ g hbdd x) (@psiOp_ne_bot γ g hbot x)
  have heq := phiOp_eq_psiOp_sub γ μ ξ g x
  rw [← hfin_phi, ← hfin_psi, ← EReal.coe_sub, EReal.coe_eq_coe_iff] at heq
  exact heq

/-- `x ↦ (phiOp γ μ ξ g x).toReal` is `(1 + |μ|)`-Lipschitz. -/
theorem lipschitzWith_toReal_phiOp {γ μ ξ : ℝ} {g : ℝ → EReal} (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥)
    (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    LipschitzWith (Real.toNNReal (1 + |μ|)) (fun x : ℝ ↦ (phiOp γ μ ξ g x).toReal) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x₁ x₂
  have hpsi := (lipschitzWith_iff_dist_le_mul.1 (lipschitzWith_toReal_psiOp (γ := γ) hbot hbdd))
    x₁ x₂
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hpsi
  have hmax : |max (ξ - x₁) 0 - max (ξ - x₂) 0| ≤ |x₁ - x₂| := by
    rw [abs_sub_le_iff]
    constructor
    · have h1 : max (ξ - x₁) 0 ≤ max (ξ - x₂) 0 + |x₁ - x₂| := by
        apply max_le
        · linarith [neg_le_abs (x₁ - x₂), le_max_left (ξ - x₂) 0]
        · exact add_nonneg (le_max_right _ _) (abs_nonneg _)
      linarith
    · have h2 : max (ξ - x₂) 0 ≤ max (ξ - x₁) 0 + |x₁ - x₂| := by
        apply max_le
        · linarith [le_abs_self (x₁ - x₂), le_max_left (ξ - x₁) 0]
        · exact add_nonneg (le_max_right _ _) (abs_nonneg _)
      linarith
  have htail : |μ * max (ξ - x₁) 0 - μ * max (ξ - x₂) 0| ≤ |μ| * |x₁ - x₂| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left hmax (abs_nonneg μ)
  rw [toReal_phiOp_eq hbot hbdd x₁, toReal_phiOp_eq hbot hbdd x₂, Real.dist_eq, Real.dist_eq,
    Real.coe_toNNReal (1 + |μ|) (by positivity)]
  have hsplit : ((psiOp γ g x₁).toReal - μ * max (ξ - x₁) 0) -
      ((psiOp γ g x₂).toReal - μ * max (ξ - x₂) 0) =
      ((psiOp γ g x₁).toReal - (psiOp γ g x₂).toReal) -
        (μ * max (ξ - x₁) 0 - μ * max (ξ - x₂) 0) := by ring
  rw [hsplit]
  calc
    |(psiOp γ g x₁).toReal - (psiOp γ g x₂).toReal -
        (μ * max (ξ - x₁) 0 - μ * max (ξ - x₂) 0)|
      ≤ |(psiOp γ g x₁).toReal - (psiOp γ g x₂).toReal| +
          |μ * max (ξ - x₁) 0 - μ * max (ξ - x₂) 0| := abs_sub _ _
    _ ≤ |x₁ - x₂| + |μ| * |x₁ - x₂| := add_le_add hpsi htail
    _ = (1 + |μ|) * |x₁ - x₂| := by ring

/-- Continuity of `x ↦ (phiOp γ μ ξ g x).toReal`. -/
theorem continuous_toReal_phiOp {γ μ ξ : ℝ} {g : ℝ → EReal} (hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥)
    (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    Continuous (fun x : ℝ ↦ (phiOp γ μ ξ g x).toReal) :=
  (lipschitzWith_toReal_phiOp hbot hbdd).continuous

private lemma concaveOn_neg_mul_max_pos {c : ℝ} (hc : 0 ≤ c) :
    ConcaveOn ℝ univ (fun z : ℝ ↦ -(c * max z 0)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmax : max (a * x + b * y) 0 ≤ a * max x 0 + b * max y 0 := by
    apply max_le
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  have hmul := mul_le_mul_of_nonneg_left hmax hc
  linarith

private lemma concaveOn_neg_abs : ConcaveOn ℝ univ (fun z : ℝ ↦ -|z|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have habs : |a * x + b * y| ≤ a * |x| + b * |y| := by
    calc
      |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  linarith

private lemma concaveOn_neg_mul_max_sub {μ ξ : ℝ} (hμ : 0 ≤ μ) :
    ConcaveOn ℝ univ (fun x : ℝ ↦ -(μ * max (ξ - x) 0)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : ξ - (a * x + b * y) = a * (ξ - x) + b * (ξ - y) := by
    calc
      ξ - (a * x + b * y) = (a + b) * ξ - (a * x + b * y) := by rw [hab, one_mul]
      _ = a * (ξ - x) + b * (ξ - y) := by ring
  have hmax : max (ξ - (a * x + b * y)) 0 ≤ a * max (ξ - x) 0 + b * max (ξ - y) 0 := by
    rw [hcomb]
    apply max_le
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    · exact add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))
  have hmul := mul_le_mul_of_nonneg_left hmax hμ
  linarith

/-- `phenoBar γ μ g` preserves concavity when `0 ≤ μ` and `g` is bounded above. -/
theorem phenoBar_isConcaveProfile {γ μ : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg : IsConcaveProfile g) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    IsConcaveProfile (phenoBar γ μ g) := by
  obtain ⟨M, hM⟩ := hbdd
  let k : ℝ → EReal := fun z ↦ ((-(min 1 μ * max z 0) : ℝ) : EReal)
  have hk_conc : IsConcaveProfile k :=
    isConcaveProfile_coe_of_concaveOn (concaveOn_neg_mul_max_pos (le_min zero_le_one hμ))
  have hk_le : ∀ z : ℝ, k z ≤ (0 : EReal) := fun z ↦ EReal.coe_nonpos.2 <|
    neg_nonpos.2 (mul_nonneg (le_min zero_le_one hμ) (le_max_right _ _))
  have hsup : IsConcaveProfile (supConvEReal g k) :=
    lem_concave hg hk_conc (supConvEReal_ne_top_of_bddAbove hM hk_le)
  have heq : phenoBar γ μ g = fun x ↦ ((1 - γ : ℝ) : EReal) + supConvEReal g k x := by
    ext x
    rw [phenoBar_def, supConvEReal_def]
    congr 1
  rw [heq]
  exact hsup.const_add (1 - γ)

/-- `phenoProfile γ μ g` preserves concavity when `0 ≤ μ` and `g` is bounded above. -/
theorem phenoProfile_isConcaveProfile {γ μ : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg : IsConcaveProfile g) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    IsConcaveProfile (phenoProfile γ μ g) := by
  have heq : phenoProfile γ μ g = fun x ↦ piProj (phenoBar γ μ g x) :=
    funext (phenoProfile_def γ μ g)
  rw [heq]
  exact (phenoBar_isConcaveProfile hμ hg hbdd).comp_piProj

/-- `psiOp γ g` preserves concavity when `g` is bounded above. -/
theorem psiOp_isConcaveProfile {γ : ℝ} {g : ℝ → EReal} (hg : IsConcaveProfile g)
    (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    IsConcaveProfile (psiOp γ g) := by
  obtain ⟨M, hM⟩ := hbdd
  let k : ℝ → EReal := fun z ↦ ((-|z| : ℝ) : EReal)
  have hk_conc : IsConcaveProfile k := isConcaveProfile_coe_of_concaveOn concaveOn_neg_abs
  have hk_le : ∀ z : ℝ, k z ≤ (0 : EReal) :=
    fun z ↦ EReal.coe_nonpos.2 (neg_nonpos.2 (abs_nonneg z))
  have hsup : IsConcaveProfile (supConvEReal g k) :=
    lem_concave hg hk_conc (supConvEReal_ne_top_of_bddAbove hM hk_le)
  have heq : psiOp γ g = fun x ↦ ((1 - γ : ℝ) : EReal) + supConvEReal g k x := by
    ext x
    rw [psiOp_def, supConvEReal_def]
    congr 1
  rw [heq]
  exact hsup.const_add (1 - γ)

/-- `phiOp γ μ ξ g` preserves concavity when `0 ≤ μ` and `g` is bounded above. -/
theorem phiOp_isConcaveProfile {γ μ ξ : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg : IsConcaveProfile g) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    IsConcaveProfile (phiOp γ μ ξ g) := by
  have heq : phiOp γ μ ξ g =
      fun x ↦ psiOp γ g x + ((-(μ * max (ξ - x) 0) : ℝ) : EReal) := by
    ext x
    rw [phiOp_eq_psiOp_sub, sub_eq_add_neg, EReal.coe_neg]
  rw [heq]
  exact (psiOp_isConcaveProfile hg hbdd).add_concaveOn (concaveOn_neg_mul_max_sub hμ)

/-- `genoStep γ μ s g` preserves concavity when `0 ≤ μ` and `g` is bounded above. -/
theorem genoStep_isConcaveProfile {γ μ s : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg : IsConcaveProfile g) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    IsConcaveProfile (genoStep γ μ s g) := by
  have heq : genoStep γ μ s g = fun x ↦ piProj (phiOp γ μ s g x) :=
    funext (genoStep_def γ μ s g)
  rw [heq]
  exact (phiOp_isConcaveProfile hμ hg hbdd).comp_piProj

private lemma iSup_sub_eq_biSup_of_eq_bot {g : ℝ → EReal} {S : Set ℝ}
    (hbot : ∀ y : ℝ, y ∉ S → g y = ⊥) (f : ℝ → ℝ) :
    ⨆ y : ℝ, (g y - (f y : EReal)) = ⨆ y ∈ S, (g y - (f y : EReal)) := by
  refine le_antisymm (iSup_le fun y ↦ ?_)
    (iSup₂_le fun y _ ↦ le_iSup (fun w : ℝ ↦ g w - (f w : EReal)) y)
  by_cases hy : y ∈ S
  · exact le_biSup (fun w : ℝ ↦ g w - (f w : EReal)) hy
  · rw [hbot y hy, EReal.bot_sub]
    exact bot_le

/-- On compactly supported profiles, `phenoBar` reduces to the supremum over
`profileSupport g`. -/
theorem phenoBar_eq_iSup_profileSupport {γ μ : ℝ} {g : ℝ → EReal}
    (hsupp : HasCompactSupportProfile g) (x : ℝ) :
    phenoBar γ μ g x =
      ((1 - γ : ℝ) : EReal) +
        ⨆ y ∈ profileSupport g, (g y - ((min 1 μ * max (x - y) 0 : ℝ) : EReal)) := by
  rw [phenoBar_def]
  congr 1
  exact iSup_sub_eq_biSup_of_eq_bot (fun y hy ↦ hsupp.eq_bot_of_notMem hy) _

/-- On compactly supported profiles, `psiOp` reduces to the supremum over `profileSupport g`. -/
theorem psiOp_eq_iSup_profileSupport {γ : ℝ} {g : ℝ → EReal}
    (hsupp : HasCompactSupportProfile g) (x : ℝ) :
    psiOp γ g x =
      ((1 - γ : ℝ) : EReal) + ⨆ y ∈ profileSupport g, (g y - ((|x - y| : ℝ) : EReal)) := by
  rw [psiOp_def]
  congr 1
  exact iSup_sub_eq_biSup_of_eq_bot (fun y hy ↦ hsupp.eq_bot_of_notMem hy) _

/-- On compactly supported profiles, `phiOp` reduces to the supremum over `profileSupport g`. -/
theorem phiOp_eq_iSup_profileSupport {γ μ ξ : ℝ} {g : ℝ → EReal}
    (hsupp : HasCompactSupportProfile g) (x : ℝ) :
    phiOp γ μ ξ g x =
      ((1 - γ : ℝ) : EReal) +
        ⨆ y ∈ profileSupport g, (g y - ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal)) := by
  rw [phiOp_def]
  congr 1
  exact iSup_sub_eq_biSup_of_eq_bot (fun y hy ↦ hsupp.eq_bot_of_notMem hy) _

/-- For `0 < μ` and compactly supported bounded-above `g`, `phenoBar γ μ g x` drops strictly below
any real threshold `C` for sufficiently large `x`. -/
theorem exists_phenoBar_lt_of_hasCompactSupport {γ μ : ℝ} (hμ : 0 < μ) {g : ℝ → EReal}
    (hsupp : HasCompactSupportProfile g) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal))
    (C : ℝ) :
    ∃ B : ℝ, ∀ x : ℝ, B ≤ x → phenoBar γ μ g x < (C : EReal) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨b, hb⟩ := hsupp.isCompact.exists_isGreatest hsupp.nonempty
  set c : ℝ := min 1 μ
  have hc : 0 < c := lt_min zero_lt_one hμ
  refine ⟨b + max 0 ((1 - γ + M - C + 1) / c), fun x hx ↦ ?_⟩
  have hbx : (1 - γ + M - C + 1) / c ≤ x - b := by
    have : max 0 ((1 - γ + M - C + 1) / c) ≤ x - b := by linarith
    exact (le_max_right _ _).trans this
  have hmul : 1 - γ + M - C + 1 ≤ c * (x - b) := by
    rw [mul_comm]
    exact (div_le_iff₀ hc).1 hbx
  have hsup_le :
      (⨆ y ∈ profileSupport g, (g y - ((c * max (x - y) 0 : ℝ) : EReal))) ≤
        ((M - c * (x - b) : ℝ) : EReal) := by
    refine iSup₂_le fun y hy ↦ ?_
    have hyb : y ≤ b := hb.2 hy
    have hxy : x - b ≤ max (x - y) 0 := (sub_le_sub_left hyb x).trans (le_max_left _ _)
    have hcmul : c * (x - b) ≤ c * max (x - y) 0 := mul_le_mul_of_nonneg_left hxy hc.le
    calc
      g y - ((c * max (x - y) 0 : ℝ) : EReal)
        ≤ (M : EReal) - ((c * (x - b) : ℝ) : EReal) :=
          EReal.sub_le_sub (hM y) (EReal.coe_le_coe_iff.2 hcmul)
      _ = ((M - c * (x - b) : ℝ) : EReal) := (EReal.coe_sub M _).symm
  have hbar_le : phenoBar γ μ g x ≤ ((1 - γ + (M - c * (x - b)) : ℝ) : EReal) := by
    rw [phenoBar_eq_iSup_profileSupport hsupp, EReal.coe_add]
    exact add_le_add le_rfl hsup_le
  have hlt : 1 - γ + (M - c * (x - b)) < C := by linarith
  exact hbar_le.trans_lt (EReal.coe_lt_coe_iff.2 hlt)

/-- Compact support, boundedness above, `0 ≤ γ`, `0 < μ`, and a point with `g y₀ ≥ 2γ - 1`
guarantee a valid phenotypic threshold `phenoThreshold γ μ g`. -/
theorem hasValidThreshold_of_hasCompactSupport {γ μ : ℝ} (hγ0 : 0 ≤ γ) (hμ : 0 < μ)
    {g : ℝ → EReal} (hsupp : HasCompactSupportProfile g)
    (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal))
    {y₀ : ℝ} (hy₀ : ((2 * γ - 1 : ℝ) : EReal) ≤ g y₀) :
    HasValidThreshold γ μ g (phenoThreshold γ μ g) := by
  let S : Set ℝ := {x : ℝ | (γ : EReal) ≤ phenoProfile γ μ g x}
  have hS_ne : S.Nonempty := by
    refine ⟨y₀, ?_⟩
    dsimp only [S]
    rw [mem_ofPred_eq, phenoProfile_def, le_piProj_iff_of_nonneg (EReal.coe_nonneg.2 hγ0),
      phenoBar_def]
    have hterm : g y₀ ≤ ⨆ y : ℝ, (g y - ((min 1 μ * max (y₀ - y) 0 : ℝ) : EReal)) := by
      have h0 : g y₀ - ((min 1 μ * max (y₀ - y₀) 0 : ℝ) : EReal) = g y₀ := by simp
      rw [← h0]
      exact le_iSup (fun y : ℝ ↦ g y - ((min 1 μ * max (y₀ - y) 0 : ℝ) : EReal)) y₀
    have hsum : (γ : EReal) = ((1 - γ : ℝ) : EReal) + ((2 * γ - 1 : ℝ) : EReal) := by
      rw [← EReal.coe_add]
      congr 1
      ring
    rw [hsum]
    exact add_le_add le_rfl (hy₀.trans hterm)
  have hS_bdd : BddAbove S := by
    obtain ⟨B, hB⟩ := exists_phenoBar_lt_of_hasCompactSupport (γ := γ) hμ hsupp hbdd γ
    refine ⟨B, fun x hx ↦ ?_⟩
    by_contra hlt
    have hBx : B ≤ x := (not_le.1 hlt).le
    dsimp only [S] at hx
    rw [mem_ofPred_eq, phenoProfile_def, le_piProj_iff_of_nonneg (EReal.coe_nonneg.2 hγ0)] at hx
    exact not_lt.2 hx (hB x hBx)
  rw [hasValidThreshold_def, phenoThreshold_def]
  exact isLUB_csSup hS_ne hS_bdd

/-- Under `0 ≤ γ < 1`, `0 < μ`, compact support, and `⨆ y, g y = γ`, `phenoThreshold γ μ g` is a
valid threshold. -/
theorem hasValidThreshold_of_iSup_eq {γ μ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hμ : 0 < μ)
    {g : ℝ → EReal} (hsupp : HasCompactSupportProfile g) (hsup : ⨆ y : ℝ, g y = (γ : EReal)) :
    HasValidThreshold γ μ g (phenoThreshold γ μ g) := by
  have hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal) := ⟨γ, fun y ↦ hsup ▸ le_iSup g y⟩
  have hlt : ((2 * γ - 1 : ℝ) : EReal) < ⨆ y : ℝ, g y := by
    rw [hsup, EReal.coe_lt_coe_iff]
    linarith
  obtain ⟨y₀, hy₀⟩ := lt_iSup_iff.1 hlt
  exact hasValidThreshold_of_hasCompactSupport hγ0 hμ hsupp hbdd hy₀.le

/-- Any profile admitting a valid threshold cannot be identically `⊥`. -/
theorem exists_ne_bot_of_hasValidThreshold {γ μ : ℝ} {g : ℝ → EReal} {s : ℝ}
    (hs : HasValidThreshold γ μ g s) : ∃ y₀ : ℝ, g y₀ ≠ ⊥ := by
  by_contra hbot
  push Not at hbot
  have hset : {x : ℝ | (γ : EReal) ≤ phenoProfile γ μ g x} = ∅ := by
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have hbar : phenoBar γ μ g x = ⊥ := by
      rw [phenoBar_def]
      have hsup : (⨆ y : ℝ, (g y - ((min 1 μ * max (x - y) 0 : ℝ) : EReal))) = ⊥ :=
        le_bot_iff.1 (iSup_le fun y ↦ by rw [hbot y, EReal.bot_sub])
      rw [hsup, EReal.add_bot]
    rw [phenoProfile_def, hbar, piProj_bot]
    exact EReal.bot_lt_coe γ
  have hne := hs.nonempty_and_bddAbove.1
  rw [hset] at hne
  exact Set.not_nonempty_empty hne

/-- At any valid threshold `s` (for `0 ≤ γ`, `0 ≤ μ`, and bounded-above `g`), `phenoBar γ μ g s`
equals `γ`. -/
theorem phenoBar_eq_gamma_of_hasValidThreshold {γ μ : ℝ} (hγ0 : 0 ≤ γ) (hμ : 0 ≤ μ)
    {g : ℝ → EReal} (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) {s : ℝ}
    (hs : HasValidThreshold γ μ g s) :
    phenoBar γ μ g s = (γ : EReal) := by
  have hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥ := exists_ne_bot_of_hasValidThreshold hs
  let f : ℝ → ℝ := fun x ↦ (phenoBar γ μ g x).toReal
  have hf_cont : Continuous f := continuous_toReal_phenoBar hμ hbot hbdd
  have hfin : ∀ x : ℝ, (f x : EReal) = phenoBar γ μ g x := fun x ↦
    EReal.coe_toReal (phenoBar_ne_top hμ hbdd x) (phenoBar_ne_bot hbot x)
  let S : Set ℝ := {x : ℝ | (γ : EReal) ≤ phenoProfile γ μ g x}
  have hS_eq : S = {x : ℝ | γ ≤ f x} := by
    ext x
    dsimp only [S]
    simp only [mem_ofPred_eq]
    rw [phenoProfile_def, le_piProj_iff_of_nonneg (EReal.coe_nonneg.2 hγ0), ← hfin x,
      EReal.coe_le_coe_iff]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact isClosed_le continuous_const hf_cont
  have hS_ne : S.Nonempty := hs.nonempty_and_bddAbove.1
  have hS_bdd : BddAbove S := hs.nonempty_and_bddAbove.2
  have hs_eq : s = sSup S := by
    rw [← hs.eq_phenoThreshold, phenoThreshold_def]
  have hs_mem : s ∈ S := by
    have hmem := csSup_mem_closure hS_ne hS_bdd
    rwa [hS_closed.closure_eq, ← hs_eq] at hmem
  have hge : γ ≤ f s := by
    rw [hS_eq] at hs_mem
    exact hs_mem
  have hle : f s ≤ γ := by
    by_contra hgt
    have hlt : γ < f s := not_le.1 hgt
    have hop : IsOpen {x : ℝ | γ < f x} := isOpen_lt continuous_const hf_cont
    obtain ⟨δ, hδ0, hδ⟩ := Metric.isOpen_iff.1 hop s hlt
    have hs_mem' : s + δ / 2 ∈ S := by
      rw [hS_eq, mem_ofPred_eq]
      have hdist : dist (s + δ / 2) s < δ := by
        rw [Real.dist_eq]
        simp [abs_of_pos (half_pos hδ0), half_lt_self_iff.2 hδ0]
      have hlt' : γ < f (s + δ / 2) := hδ hdist
      exact hlt'.le
    rw [hasValidThreshold_def] at hs
    have hle_s : s + δ / 2 ≤ s := hs.1 hs_mem'
    linarith
  rw [← hfin s, le_antisymm hle hge]

/-- Specialization of `phenoBar_eq_gamma_of_hasValidThreshold` to `phenoThreshold γ μ g`. -/
theorem phenoBar_phenoThreshold_eq_gamma {γ μ : ℝ} (hγ0 : 0 ≤ γ) (hμ : 0 ≤ μ)
    {g : ℝ → EReal} (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal))
    (hs : HasValidThreshold γ μ g (phenoThreshold γ μ g)) :
    phenoBar γ μ g (phenoThreshold γ μ g) = (γ : EReal) :=
  phenoBar_eq_gamma_of_hasValidThreshold hγ0 hμ hbdd hs

/-! ### 3. Regularity and Compact Support Propagation (`prop:regularityG`) -/

/-- Concavity and real upper boundedness propagate along all generations `dynGeno γ μ g₀ n`. -/
theorem dynGeno_isConcaveProfile_and_bddAbove {γ μ : ℝ} (hμ : 0 ≤ μ) {g₀ : ℝ → EReal}
    (hg₀ : IsConcaveProfile g₀) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g₀ y ≤ (M : EReal)) :
    ∀ n : ℕ, IsConcaveProfile (dynGeno γ μ g₀ n) ∧
      ∃ M : ℝ, ∀ y : ℝ, dynGeno γ μ g₀ n y ≤ (M : EReal)
  | 0 => by
    rw [dynGeno_zero]
    exact ⟨hg₀, hbdd⟩
  | n + 1 => by
    obtain ⟨ih_conc, M, ih_bdd⟩ := dynGeno_isConcaveProfile_and_bddAbove hμ hg₀ hbdd n
    refine ⟨?_, ⟨1 - γ + M, fun x ↦ ?_⟩⟩
    · rw [dynGeno_succ]
      exact genoStep_isConcaveProfile hμ ih_conc ⟨M, ih_bdd⟩
    · rw [dynGeno_succ, genoStep_def]
      exact (piProj_le_self _).trans (phiOp_le_coe_add hμ ih_bdd x)

/-- `prop:regularityG`: for all `n : ℕ`, `dynPhenoNext γ μ g₀ n` and `dynGeno γ μ g₀ (n + 1)`
are concave profiles. -/
theorem prop_regularityG {γ μ : ℝ} (hμ : 0 ≤ μ) {g₀ : ℝ → EReal}
    (hg₀ : IsConcaveProfile g₀) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g₀ y ≤ (M : EReal)) (n : ℕ) :
    IsConcaveProfile (dynPhenoNext γ μ g₀ n) ∧ IsConcaveProfile (dynGeno γ μ g₀ (n + 1)) := by
  obtain ⟨hgn, M, hbdd_n⟩ := dynGeno_isConcaveProfile_and_bddAbove (γ := γ) hμ hg₀ hbdd n
  obtain ⟨hgn1, _⟩ := dynGeno_isConcaveProfile_and_bddAbove (γ := γ) hμ hg₀ hbdd (n + 1)
  refine ⟨?_, hgn1⟩
  rw [dynPhenoNext_def]
  exact phenoProfile_isConcaveProfile hμ hgn ⟨M, hbdd_n⟩

/-- `genoStep γ μ s g` preserves compact support whenever `0 ≤ μ`, `g` has compact support and is
bounded above, and `phiOp γ μ s g` is nonnegative at some point. -/
theorem genoStep_hasCompactSupport {γ μ s : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hsupp : HasCompactSupportProfile g) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal))
    (hne : ∃ x : ℝ, (0 : EReal) ≤ phiOp γ μ s g x) :
    HasCompactSupportProfile (genoStep γ μ s g) := by
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨a, ha⟩ := hsupp.isCompact.exists_isLeast hsupp.nonempty
  obtain ⟨b, hb⟩ := hsupp.isCompact.exists_isGreatest hsupp.nonempty
  have hbot : ∃ y₀ : ℝ, g y₀ ≠ ⊥ := by
    obtain ⟨y₀, hy₀⟩ := hsupp.nonempty
    exact ⟨y₀, ne_bot_of_mem_profileSupport hy₀⟩
  have hcont : Continuous (fun x : ℝ ↦ (phiOp γ μ s g x).toReal) :=
    continuous_toReal_phiOp hbot ⟨M, hM⟩
  have hfin : ∀ x : ℝ, ((phiOp γ μ s g x).toReal : EReal) = phiOp γ μ s g x := fun x ↦
    EReal.coe_toReal (phiOp_ne_top ⟨M, hM⟩ x) (phiOp_ne_bot hbot x)
  set R : ℝ := max 0 (1 - γ + M + 1)
  have hsupp_eq : profileSupport (genoStep γ μ s g) =
      {x : ℝ | 0 ≤ (phiOp γ μ s g x).toReal} := by
    ext x
    rw [mem_profileSupport_iff, genoStep_def, zero_le_piProj_iff, ← hfin x, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    exact iff_of_eq mem_ofPred_eq.symm
  have hclosed : IsClosed (profileSupport (genoStep γ μ s g)) := by
    rw [hsupp_eq]
    exact isClosed_le continuous_const hcont
  have hsub : profileSupport (genoStep γ μ s g) ⊆ Icc (a - R) (b + R) := by
    intro x hx
    rw [mem_profileSupport_iff, genoStep_def, zero_le_piProj_iff] at hx
    have hbound : phiOp γ μ s g x ≤
        ((1 - γ + M - max (a - x) (x - b) : ℝ) : EReal) := by
      rw [phiOp_eq_iSup_profileSupport hsupp]
      have hsup_le : (⨆ y ∈ profileSupport g,
          (g y - ((|x - y| + μ * max (s - x) 0 : ℝ) : EReal))) ≤
          ((M - max (a - x) (x - b) : ℝ) : EReal) := by
        refine iSup₂_le fun y hy ↦ ?_
        have hay : a ≤ y := ha.2 hy
        have hyb : y ≤ b := hb.2 hy
        have hdist : max (a - x) (x - b) ≤ |x - y| := by
          apply max_le
          · exact (by linarith : a - x ≤ -(x - y)).trans (neg_le_abs (x - y))
          · exact (by linarith : x - b ≤ x - y).trans (le_abs_self (x - y))
        have hpen : max (a - x) (x - b) ≤ |x - y| + μ * max (s - x) 0 :=
          hdist.trans (le_add_of_nonneg_right (mul_nonneg hμ (le_max_right _ _)))
        rw [EReal.coe_sub]
        exact EReal.sub_le_sub (hM y) (EReal.coe_le_coe_iff.2 hpen)
      have hle := add_le_add (le_refl ((1 - γ : ℝ) : EReal)) hsup_le
      have halg : ((1 - γ : ℝ) : EReal) + ((M - max (a - x) (x - b) : ℝ) : EReal) =
          ((1 - γ + M - max (a - x) (x - b) : ℝ) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        ring
      exact hle.trans halg.le
    have h0_le : 0 ≤ 1 - γ + M - max (a - x) (x - b) := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_zero]
      exact hx.trans hbound
    have hmax_le : max (a - x) (x - b) ≤ R := by
      have : 1 - γ + M ≤ R := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
      linarith
    exact ⟨by linarith [le_max_left (a - x) (x - b)], by linarith [le_max_right (a - x) (x - b)]⟩
  rw [hasCompactSupportProfile_def]
  refine ⟨?_, isCompact_Icc.of_isClosed_subset hclosed hsub, fun x hx ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hne
    exact ⟨x₀, by rw [mem_profileSupport_iff, genoStep_def, zero_le_piProj_iff]; exact hx₀⟩
  · rw [mem_profileSupport_iff, genoStep_def, zero_le_piProj_iff, not_le] at hx
    rw [genoStep_def, piProj_of_lt_zero hx]

/-! ### 4. Dual Threshold Dynamics (`lem: s`, `prop: sngn`) and Slope Bound (`lem: lambda`) -/

private lemma min_mul_max_le_abs_add_mul_max {μ ξ x y : ℝ} (hμ : 0 ≤ μ) :
    min 1 μ * max (ξ - y) 0 ≤ |x - y| + μ * max (ξ - x) 0 := by
  by_cases hξy : ξ ≤ y
  · rw [max_eq_right (sub_nonpos.2 hξy), mul_zero]
    exact add_nonneg (abs_nonneg _) (mul_nonneg hμ (le_max_right _ _))
  · have hyξ : y < ξ := not_le.1 hξy
    rw [max_eq_left (sub_nonneg.2 hyξ.le)]
    have hc : 0 ≤ min 1 μ := le_min zero_le_one hμ
    by_cases hxξ : x ≤ ξ
    · rw [max_eq_left (sub_nonneg.2 hxξ)]
      have hsplit : ξ - y ≤ |x - y| + (ξ - x) := by linarith [le_abs_self (x - y)]
      have hmul := mul_le_mul_of_nonneg_left hsplit hc
      have h1 : min 1 μ * |x - y| ≤ 1 * |x - y| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      have h2 : min 1 μ * (ξ - x) ≤ μ * (ξ - x) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.2 hxξ)
      linarith
    · have hle : ξ - y ≤ |x - y| := by linarith [le_abs_self (x - y)]
      have hmul : min 1 μ * (ξ - y) ≤ 1 * |x - y| :=
        mul_le_mul (min_le_left _ _) hle (sub_nonneg.2 hyξ.le) zero_le_one
      linarith [mul_nonneg hμ (le_max_right (ξ - x) 0)]

/-- `lem: s` (identity): for `0 ≤ μ`, the supremum of `phiOp γ μ ξ g` equals
`phenoBar γ μ g ξ`. -/
theorem iSup_phiOp_eq_phenoBar {γ μ : ℝ} (hμ : 0 ≤ μ) (ξ : ℝ) (g : ℝ → EReal) :
    ⨆ x : ℝ, phiOp γ μ ξ g x = phenoBar γ μ g ξ := by
  simp only [phiOp_def, phenoBar_def]
  rw [← EReal.add_iSup_coe, iSup_comm]
  congr 1
  refine iSup_congr fun y ↦ le_antisymm (iSup_le fun x ↦ ?_) ?_
  · exact EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 (min_mul_max_le_abs_add_mul_max hμ))
  · let x₀ : ℝ := if μ ≤ 1 then y else max y ξ
    have hx₀ : |x₀ - y| + μ * max (ξ - x₀) 0 = min 1 μ * max (ξ - y) 0 := by
      by_cases hμ1 : μ ≤ 1
      · simp [x₀, hμ1]
      · have h1μ : 1 ≤ μ := le_of_not_ge hμ1
        simp only [x₀, hμ1, ↓reduceIte, min_eq_left h1μ, one_mul]
        by_cases hyξ : y ≤ ξ
        · rw [max_eq_right hyξ, sub_self, max_eq_right le_rfl, mul_zero, add_zero,
            abs_of_nonneg (sub_nonneg.2 hyξ), max_eq_left (sub_nonneg.2 hyξ)]
        · have hξy : ξ ≤ y := le_of_not_ge hyξ
          simp [max_eq_left hξy, sub_nonpos.2 hξy]
    rw [← hx₀]
    exact le_iSup (fun x : ℝ ↦ g y - ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal)) x₀

/-- `lem: s`: `ξ ↦ ⨆ x, phiOp γ μ ξ g x` is antitone for `0 ≤ μ`. -/
theorem lem_s_antitone {γ μ : ℝ} (hμ : 0 ≤ μ) (g : ℝ → EReal) :
    Antitone (fun ξ : ℝ ↦ ⨆ x : ℝ, phiOp γ μ ξ g x) := fun ξ₁ ξ₂ hξ ↦ by
  simpa only [iSup_phiOp_eq_phenoBar hμ] using phenoBar_antitone hμ g hξ

private lemma iSup_piProj_eq_of_pos {h : ℝ → EReal} {γ : ℝ} (hγ : 0 < γ)
    (hsup : ⨆ x : ℝ, h x = (γ : EReal)) :
    ⨆ x : ℝ, piProj (h x) = (γ : EReal) := by
  refine le_antisymm ?_ ?_
  · exact iSup_le fun x ↦ (piProj_le_self (h x)).trans (hsup ▸ le_iSup h x)
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun a ha ↦ ?_
    have haγ : a < γ := EReal.coe_lt_coe_iff.1 ha
    set b : ℝ := max 0 a
    have hb0 : 0 ≤ b := le_max_left _ _
    have hbγ : b < γ := max_lt hγ haγ
    have hlt : (b : EReal) < ⨆ x : ℝ, h x := by
      rw [hsup, EReal.coe_lt_coe_iff]
      exact hbγ
    obtain ⟨x, hx⟩ := lt_iSup_iff.1 hlt
    have h0hx : (0 : EReal) ≤ h x := (EReal.coe_nonneg.2 hb0).trans hx.le
    calc
      (a : EReal) ≤ (b : EReal) := EReal.coe_le_coe_iff.2 (le_max_right _ _)
      _ ≤ h x := hx.le
      _ = piProj (h x) := (piProj_of_nonneg h0hx).symm
      _ ≤ ⨆ z : ℝ, piProj (h z) := le_iSup (fun z : ℝ ↦ piProj (h z)) x

/-- Single-step mass conservation `⨆ x, genoStep γ μ (phenoThreshold γ μ g) g x = γ` for bounded
profiles admitting a valid threshold. -/
theorem iSup_genoStep_phenoThreshold_eq_gamma {γ μ : ℝ} (hγ0 : 0 < γ) (hμ : 0 ≤ μ)
    {g : ℝ → EReal} (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal))
    (hs : HasValidThreshold γ μ g (phenoThreshold γ μ g)) :
    ⨆ x : ℝ, genoStep γ μ (phenoThreshold γ μ g) g x = (γ : EReal) := by
  have hbar := phenoBar_phenoThreshold_eq_gamma hγ0.le hμ hbdd hs
  have hphi_sup : ⨆ x : ℝ, phiOp γ μ (phenoThreshold γ μ g) g x = (γ : EReal) := by
    rw [iSup_phiOp_eq_phenoBar hμ]
    exact hbar
  simp only [genoStep_def]
  exact iSup_piProj_eq_of_pos hγ0 hphi_sup

/-- `prop: sngn`: dual threshold characterization, threshold attainment `p_{n+1}(s_{n+1}) = γ`,
and mass conservation `⨆ x, g_{n+1}(x) = γ`. -/
theorem prop_sngn {γ μ : ℝ} (hγ0 : 0 < γ) (hμ : 0 ≤ μ) {g₀ : ℝ → EReal}
    (hsup0 : ⨆ x : ℝ, g₀ x = (γ : EReal)) (hwp : IsWellPosedDynamics γ μ g₀) (n : ℕ) :
    dynThresholdNext γ μ g₀ n =
        sSup {ξ : ℝ | (γ : EReal) ≤ ⨆ x : ℝ, phiOp γ μ ξ (dynGeno γ μ g₀ n) x} ∧
      phenoBar γ μ (dynGeno γ μ g₀ n) (dynThresholdNext γ μ g₀ n) = (γ : EReal) ∧
      ⨆ x : ℝ, dynGeno γ μ g₀ (n + 1) x = (γ : EReal) := by
  rw [isWellPosedDynamics_def] at hwp
  have hsup_all : ∀ k : ℕ, ⨆ x : ℝ, dynGeno γ μ g₀ k x = (γ : EReal) := by
    intro k
    induction k with
    | zero =>
      rw [dynGeno_zero]
      exact hsup0
    | succ m ihm =>
      have hbdd : ∃ M : ℝ, ∀ y : ℝ, dynGeno γ μ g₀ m y ≤ (M : EReal) :=
        ⟨γ, fun y ↦ ihm ▸ le_iSup (dynGeno γ μ g₀ m) y⟩
      have hbar : phenoBar γ μ (dynGeno γ μ g₀ m) (dynThresholdNext γ μ g₀ m) = (γ : EReal) :=
        phenoBar_eq_gamma_of_hasValidThreshold hγ0.le hμ hbdd (hwp m)
      have hphi_sup :
          ⨆ x : ℝ, phiOp γ μ (phenoThreshold γ μ (dynGeno γ μ g₀ m)) (dynGeno γ μ g₀ m) x =
            (γ : EReal) := by
        rw [iSup_phiOp_eq_phenoBar hμ]
        simpa [dynThresholdNext_def] using hbar
      rw [dynGeno_succ]
      simp only [genoStep_def]
      exact iSup_piProj_eq_of_pos hγ0 hphi_sup
  have hsup_n : ⨆ x : ℝ, dynGeno γ μ g₀ n x = (γ : EReal) := hsup_all n
  have hbdd_n : ∃ M : ℝ, ∀ y : ℝ, dynGeno γ μ g₀ n y ≤ (M : EReal) :=
    ⟨γ, fun y ↦ hsup_n ▸ le_iSup (dynGeno γ μ g₀ n) y⟩
  refine ⟨?_, phenoBar_eq_gamma_of_hasValidThreshold hγ0.le hμ hbdd_n (hwp n), hsup_all (n + 1)⟩
  rw [dynThresholdNext_def, phenoThreshold_def]
  congr 1
  ext ξ
  simp only [mem_ofPred_eq, phenoProfile_def, le_piProj_iff_of_nonneg (EReal.coe_nonneg.2 hγ0.le),
    iSup_phiOp_eq_phenoBar hμ]

/-- Under the hypotheses of `prop_sngn`, every generation satisfies
`⨆ x, dynGeno γ μ g₀ n x = γ`. -/
theorem iSup_dynGeno_eq_gamma {γ μ : ℝ} (hγ0 : 0 < γ) (hμ : 0 ≤ μ) {g₀ : ℝ → EReal}
    (hsup0 : ⨆ x : ℝ, g₀ x = (γ : EReal)) (hwp : IsWellPosedDynamics γ μ g₀) :
    ∀ n : ℕ, ⨆ x : ℝ, dynGeno γ μ g₀ n x = (γ : EReal)
  | 0 => by
    rw [dynGeno_zero]
    exact hsup0
  | n + 1 => (prop_sngn hγ0 hμ hsup0 hwp n).2.2

private lemma dynGeno_hasCompactSupport_and_iSup_eq {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ : 0 < μ) {g₀ : ℝ → EReal} (hsupp : HasCompactSupportProfile g₀)
    (hsup0 : ⨆ y : ℝ, g₀ y = (γ : EReal)) (n : ℕ) :
    HasCompactSupportProfile (dynGeno γ μ g₀ n) ∧
      ⨆ y : ℝ, dynGeno γ μ g₀ n y = (γ : EReal) := by
  induction n with
  | zero =>
    rw [dynGeno_zero]
    exact ⟨hsupp, hsup0⟩
  | succ m ihm =>
    obtain ⟨hsupp_m, hsup_m⟩ := ihm
    have hbdd_m : ∃ M : ℝ, ∀ y : ℝ, dynGeno γ μ g₀ m y ≤ (M : EReal) :=
      ⟨γ, fun y ↦ hsup_m ▸ le_iSup (dynGeno γ μ g₀ m) y⟩
    have hval_m : HasValidThreshold γ μ (dynGeno γ μ g₀ m)
        (phenoThreshold γ μ (dynGeno γ μ g₀ m)) :=
      hasValidThreshold_of_iSup_eq hγ0.le hγ1 hμ hsupp_m hsup_m
    have hbar_m :
        phenoBar γ μ (dynGeno γ μ g₀ m) (phenoThreshold γ μ (dynGeno γ μ g₀ m)) =
          (γ : EReal) :=
      phenoBar_phenoThreshold_eq_gamma hγ0.le hμ.le hbdd_m hval_m
    have hphi_sup :
        ⨆ x : ℝ, phiOp γ μ (phenoThreshold γ μ (dynGeno γ μ g₀ m)) (dynGeno γ μ g₀ m) x =
          (γ : EReal) := by
      rw [iSup_phiOp_eq_phenoBar hμ.le]
      exact hbar_m
    have hne_m : ∃ x : ℝ, (0 : EReal) ≤
        phiOp γ μ (phenoThreshold γ μ (dynGeno γ μ g₀ m)) (dynGeno γ μ g₀ m) x := by
      have hlt : (0 : EReal) < ⨆ x : ℝ,
          phiOp γ μ (phenoThreshold γ μ (dynGeno γ μ g₀ m)) (dynGeno γ μ g₀ m) x := by
        rw [hphi_sup, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
        exact hγ0
      obtain ⟨x, hx⟩ := lt_iSup_iff.1 hlt
      exact ⟨x, hx.le⟩
    rw [dynGeno_succ]
    refine ⟨genoStep_hasCompactSupport hμ.le hsupp_m hbdd_m hne_m, ?_⟩
    simp only [genoStep_def]
    exact iSup_piProj_eq_of_pos hγ0 hphi_sup

/-- Compactly supported profiles with `⨆ y, g₀ y = γ` (for `0 < γ < 1` and `0 < μ`) automatically
generate well-posed dynamics. -/
theorem isWellPosedDynamics_of_hasCompactSupport {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ : 0 < μ) {g₀ : ℝ → EReal} (hsupp : HasCompactSupportProfile g₀)
    (hsup0 : ⨆ y : ℝ, g₀ y = (γ : EReal)) :
    IsWellPosedDynamics γ μ g₀ := by
  rw [isWellPosedDynamics_def]
  intro n
  obtain ⟨hsupp_n, hsup_n⟩ := dynGeno_hasCompactSupport_and_iSup_eq hγ0 hγ1 hμ hsupp hsup0 n
  rw [dynThresholdNext_def]
  exact hasValidThreshold_of_iSup_eq hγ0.le hγ1 hμ hsupp_n hsup_n

/-- For `0 < γ < 1`, `0 < μ`, and a concave profile `g` with `⨆ y, g y = γ`, `phenoBar γ μ g` is
strictly antitone once it reaches `≤ γ`. -/
theorem phenoBar_strictAnti_of_le_gamma {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ)
    {g : ℝ → EReal} (hg : IsConcaveProfile g) (hsup : ⨆ y : ℝ, g y = (γ : EReal))
    {ξ₁ ξ₂ : ℝ} (hξ₁ : phenoBar γ μ g ξ₁ ≤ (γ : EReal)) (hlt : ξ₁ < ξ₂) :
    phenoBar γ μ g ξ₂ < (γ : EReal) := by
  set c : ℝ := min 1 μ
  have hc : 0 < c := lt_min zero_lt_one hμ
  have hlt_sup : (((3 * γ - 1) / 2 : ℝ) : EReal) < ⨆ y : ℝ, g y :=
    (EReal.coe_lt_coe_iff.2 (show (3 * γ - 1) / 2 < γ by linarith)).trans_eq hsup.symm
  obtain ⟨y₀, hy₀⟩ := lt_iSup_iff.1 hlt_sup
  have hy₀_bot : g y₀ ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hy₀
    exact not_lt.2 bot_le hy₀
  set r₀ : ℝ := (g y₀).toReal
  have hr₀_coe : (r₀ : EReal) = g y₀ := EReal.coe_toReal (hg.ne_top y₀) hy₀_bot
  have hr₀_gt : (3 * γ - 1) / 2 < r₀ := EReal.coe_lt_coe_iff.1 (hr₀_coe.symm ▸ hy₀)
  have hterm_le : ∀ y : ℝ, g y - ((c * max (ξ₁ - y) 0 : ℝ) : EReal) ≤
      ((2 * γ - 1 : ℝ) : EReal) := by
    intro y
    have hle_bar : ((1 - γ : ℝ) : EReal) + (g y - ((c * max (ξ₁ - y) 0 : ℝ) : EReal)) ≤
        ((1 - γ : ℝ) : EReal) + ((2 * γ - 1 : ℝ) : EReal) := by
      have hsum : ((1 - γ : ℝ) : EReal) + ((2 * γ - 1 : ℝ) : EReal) = (γ : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
      rw [← hsum, phenoBar_def] at hξ₁
      exact (add_le_add le_rfl (le_iSup
        (fun w : ℝ ↦ g w - ((c * max (ξ₁ - w) 0 : ℝ) : EReal)) y)).trans hξ₁
    cases hgy : g y with
    | bot => simp
    | top => exact absurd hgy (hg.ne_top y)
    | coe ry =>
      rw [hgy, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_bar
      rw [← EReal.coe_sub, EReal.coe_le_coe_iff]; linarith
  have hy₀_lt : y₀ < ξ₁ := by
    by_contra hnot
    have h0 : max (ξ₁ - y₀) 0 = 0 := max_eq_right (sub_nonpos.2 (not_lt.1 hnot))
    have hle := hterm_le y₀
    rw [← hr₀_coe, h0, mul_zero, EReal.coe_zero, sub_zero, EReal.coe_le_coe_iff] at hle
    linarith
  have hconv : ∀ {y : ℝ}, ξ₁ < y → g y ≠ ⊥ →
      ((((y - ξ₁) / (y - y₀)) * r₀ + (1 - (y - ξ₁) / (y - y₀)) * (g y).toReal : ℝ) : EReal) ≤
        g ξ₁ := by
    intro y hy_gt hgy
    have hden : 0 < y - y₀ := by linarith
    have ht0 : 0 ≤ (y - ξ₁) / (y - y₀) := div_nonneg (sub_nonneg.2 hy_gt.le) hden.le
    have h1t : 0 ≤ 1 - (y - ξ₁) / (y - y₀) := by rw [sub_nonneg, div_le_one hden]; linarith
    have hcomb_x : ((y - ξ₁) / (y - y₀)) * y₀ + (1 - (y - ξ₁) / (y - y₀)) * y = ξ₁ := by
      field_simp [hden.ne']; ring
    simpa only [hcomb_x, r₀] using hg.le_comb hy₀_bot hgy ht0 h1t (by ring)
  have hslope : ∃ m : ℝ, 0 < m ∧
      ∀ y : ℝ, ξ₁ ≤ y → g y ≠ ⊥ → g y ≤ ((2 * γ - 1 - m * (y - ξ₁) : ℝ) : EReal) := by
    by_cases hξ₁_bot : g ξ₁ = ⊥
    · refine ⟨1, zero_lt_one, fun y hy hgy ↦ ?_⟩
      exfalso
      rcases eq_or_lt_of_le hy with rfl | hy_gt
      · exact hgy hξ₁_bot
      · have hcomb := hconv hy_gt hgy
        rw [hξ₁_bot] at hcomb
        exact not_le.2 (EReal.bot_lt_coe _) hcomb
    · set r₁ : ℝ := (g ξ₁).toReal
      have hr₁_coe : (r₁ : EReal) = g ξ₁ := EReal.coe_toReal (hg.ne_top ξ₁) hξ₁_bot
      have hr₁_le : r₁ ≤ 2 * γ - 1 := by
        have hle := hterm_le ξ₁
        rw [← hr₁_coe, sub_self, max_eq_right le_rfl, mul_zero, EReal.coe_zero, sub_zero,
          EReal.coe_le_coe_iff] at hle
        exact hle
      have hden0 : 0 < ξ₁ - y₀ := sub_pos.2 hy₀_lt
      set m : ℝ := (r₀ - r₁) / (ξ₁ - y₀)
      have hm_pos : 0 < m := div_pos (by linarith) hden0
      refine ⟨m, hm_pos, fun y hy hgy ↦ ?_⟩
      set ry : ℝ := (g y).toReal
      have hry_coe : (ry : EReal) = g y := EReal.coe_toReal (hg.ne_top y) hgy
      rw [← hry_coe, EReal.coe_le_coe_iff]
      rcases eq_or_lt_of_le hy with rfl | hy_gt
      · simp only [sub_self, mul_zero, sub_zero]; exact hr₁_le
      · have hden : 0 < y - y₀ := by linarith
        have hcomb := hconv hy_gt hgy
        rw [← hr₁_coe, EReal.coe_le_coe_iff] at hcomb
        have hmul : (((y - ξ₁) / (y - y₀)) * r₀ + (1 - (y - ξ₁) / (y - y₀)) * ry) * (y - y₀) ≤
            r₁ * (y - y₀) := mul_le_mul_of_nonneg_right hcomb hden.le
        have hmul_lhs :
            (((y - ξ₁) / (y - y₀)) * r₀ + (1 - (y - ξ₁) / (y - y₀)) * ry) * (y - y₀) =
              (y - ξ₁) * r₀ + (ξ₁ - y₀) * ry := by field_simp [hden.ne']; ring
        rw [hmul_lhs] at hmul
        have hm_mul : m * (y - ξ₁) * (ξ₁ - y₀) = (r₀ - r₁) * (y - ξ₁) := by
          dsimp [m]; field_simp [hden0.ne']
        have hstep : ry * (ξ₁ - y₀) ≤ (r₁ - m * (y - ξ₁)) * (ξ₁ - y₀) := by nlinarith
        have hry_bound : ry ≤ r₁ - m * (y - ξ₁) := le_of_mul_le_mul_right hstep hden0
        linarith
  obtain ⟨m, hm_pos, hm_bound⟩ := hslope
  set κ : ℝ := min (min (γ / 2) m) c
  have hκ0 : 0 < κ := lt_min (lt_min (half_pos hγ0) hm_pos) hc
  have hκ_le_m : κ ≤ m := (min_le_left _ _).trans (min_le_right _ _)
  have hκ_le_c : κ ≤ c := min_le_right _ _
  set δ : ℝ := κ * (ξ₂ - ξ₁)
  have hδ0 : 0 < δ := mul_pos hκ0 (sub_pos.2 hlt)
  have hbar_le : phenoBar γ μ g ξ₂ ≤ ((γ - δ : ℝ) : EReal) := by
    rw [phenoBar_def]
    have hsum : ((γ - δ : ℝ) : EReal) =
        ((1 - γ : ℝ) : EReal) + ((2 * γ - 1 - δ : ℝ) : EReal) := by
      rw [← EReal.coe_add]; congr 1; ring
    rw [hsum]
    refine add_le_add le_rfl (iSup_le fun y ↦ ?_)
    by_cases hyξ₁ : y ≤ ξ₁
    · have hmax : max (ξ₂ - y) 0 = max (ξ₁ - y) 0 + (ξ₂ - ξ₁) := by
        rw [max_eq_left (by linarith), max_eq_left (sub_nonneg.2 hyξ₁)]; ring
      have hle1 := hterm_le y
      cases hgy : g y with
      | bot => simp
      | top => exact absurd hgy (hg.ne_top y)
      | coe ry =>
        rw [hgy, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle1
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff, hmax]
        have hc_mul : δ ≤ c * (ξ₂ - ξ₁) :=
          mul_le_mul_of_nonneg_right hκ_le_c (sub_nonneg.2 hlt.le)
        nlinarith
    · have hξ₁y : ξ₁ < y := not_le.1 hyξ₁
      by_cases hgy_bot : g y = ⊥
      · rw [hgy_bot, EReal.bot_sub]; exact bot_le
      · have hgy_le := hm_bound y hξ₁y.le hgy_bot
        set ry : ℝ := (g y).toReal
        have hry_coe : (ry : EReal) = g y := EReal.coe_toReal (hg.ne_top y) hgy_bot
        rw [← hry_coe, EReal.coe_le_coe_iff] at hgy_le
        rw [← hry_coe, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        have h1 : κ * (y - ξ₁) ≤ m * (y - ξ₁) :=
          mul_le_mul_of_nonneg_right hκ_le_m (sub_nonneg.2 hξ₁y.le)
        have h2 : κ * max (ξ₂ - y) 0 ≤ c * max (ξ₂ - y) 0 :=
          mul_le_mul_of_nonneg_right hκ_le_c (le_max_right _ _)
        have h3 : ξ₂ - ξ₁ ≤ (y - ξ₁) + max (ξ₂ - y) 0 := by linarith [le_max_left (ξ₂ - y) 0]
        have h4 : δ ≤ κ * ((y - ξ₁) + max (ξ₂ - y) 0) := mul_le_mul_of_nonneg_left h3 hκ0.le
        linarith
  exact hbar_le.trans_lt (EReal.coe_lt_coe_iff.2 (sub_lt_self γ hδ0))

/-- Free-boundary uniqueness of the phenotypic threshold: for `0 < γ < 1`, `0 < μ`, and a
compactly supported concave profile `g` with `⨆ y, g y = γ`, a threshold `s` satisfies
`⨆ x, genoStep γ μ s g x = γ` if and only if `s = phenoThreshold γ μ g`. -/
theorem iSup_genoStep_eq_gamma_iff {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ)
    {g : ℝ → EReal} (hg : IsConcaveProfile g) (hsupp : HasCompactSupportProfile g)
    (hsup : ⨆ y : ℝ, g y = (γ : EReal)) (s : ℝ) :
    (⨆ x : ℝ, genoStep γ μ s g x) = (γ : EReal) ↔ s = phenoThreshold γ μ g := by
  have hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal) := ⟨γ, fun y ↦ hsup ▸ le_iSup g y⟩
  have hval : HasValidThreshold γ μ g (phenoThreshold γ μ g) :=
    hasValidThreshold_of_iSup_eq hγ0.le hγ1 hμ hsupp hsup
  constructor
  · intro hs
    have hge : (γ : EReal) ≤ phenoBar γ μ g s := by
      rw [← hs, ← iSup_phiOp_eq_phenoBar hμ.le]
      refine iSup_mono fun x ↦ ?_
      rw [genoStep_def]
      exact piProj_le_self _
    have hle : phenoBar γ μ g s ≤ (γ : EReal) := by
      by_contra hnot
      have hlt : (γ : EReal) < ⨆ x : ℝ, phiOp γ μ s g x := by
        rw [iSup_phiOp_eq_phenoBar hμ.le]
        exact not_le.1 hnot
      obtain ⟨x, hx⟩ := lt_iSup_iff.1 hlt
      have h0x : (0 : EReal) ≤ phiOp γ μ s g x := (EReal.coe_nonneg.2 hγ0.le).trans hx.le
      have hlt_step : (γ : EReal) < ⨆ z : ℝ, genoStep γ μ s g z := by
        refine hx.trans_le ?_
        have heq : phiOp γ μ s g x = genoStep γ μ s g x := by
          rw [genoStep_def, piProj_of_nonneg h0x]
        rw [heq]
        exact le_iSup (genoStep γ μ s g) x
      rw [hs] at hlt_step
      exact lt_irrefl _ hlt_step
    have hbar_s : phenoBar γ μ g s = (γ : EReal) := le_antisymm hle hge
    set s₀ : ℝ := phenoThreshold γ μ g
    have hbar_s₀ : phenoBar γ μ g s₀ = (γ : EReal) :=
      phenoBar_phenoThreshold_eq_gamma hγ0.le hμ.le hbdd hval
    rcases lt_trichotomy s s₀ with hlt | rfl | hgt
    · have hlt' := phenoBar_strictAnti_of_le_gamma hγ0 hγ1 hμ hg hsup hbar_s.le hlt
      rw [hbar_s₀] at hlt'
      exact absurd hlt' (lt_irrefl _)
    · rfl
    · have hlt' := phenoBar_strictAnti_of_le_gamma hγ0 hγ1 hμ hg hsup hbar_s₀.le hgt
      rw [hbar_s] at hlt'
      exact absurd hlt' (lt_irrefl _)
  · rintro rfl
    exact iSup_genoStep_phenoThreshold_eq_gamma hγ0 hμ.le hbdd hval

/-- Along the deterministic dynamics starting from a compactly supported concave profile `g₀` with
`⨆ y, g₀ y = γ`, `dynThresholdNext γ μ g₀ n` is the unique real threshold `s` satisfying
`⨆ x, genoStep γ μ s (dynGeno γ μ g₀ n) x = γ`. -/
theorem dynThresholdNext_unique_iSup_eq_gamma {γ μ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ : 0 < μ) {g₀ : ℝ → EReal} (hg₀ : IsConcaveProfile g₀)
    (hsupp : HasCompactSupportProfile g₀) (hsup0 : ⨆ y : ℝ, g₀ y = (γ : EReal))
    (n : ℕ) (s : ℝ) :
    (⨆ x : ℝ, genoStep γ μ s (dynGeno γ μ g₀ n) x) = (γ : EReal) ↔
      s = dynThresholdNext γ μ g₀ n := by
  have hbdd0 : ∃ M : ℝ, ∀ y : ℝ, g₀ y ≤ (M : EReal) := ⟨γ, fun y ↦ hsup0 ▸ le_iSup g₀ y⟩
  obtain ⟨hconc_n, _⟩ := dynGeno_isConcaveProfile_and_bddAbove (γ := γ) hμ.le hg₀ hbdd0 n
  obtain ⟨hsupp_n, hsup_n⟩ := dynGeno_hasCompactSupport_and_iSup_eq hγ0 hγ1 hμ hsupp hsup0 n
  rw [dynThresholdNext_def]
  exact iSup_genoStep_eq_gamma_iff hγ0 hγ1 hμ hconc_n hsupp_n hsup_n s

/-- `lem: lambda`: for `0 ≤ μ`, `x ↦ phiOp γ μ ξ g x + x` is monotone non-decreasing. -/
theorem lem_lambda (g : ℝ → EReal) (γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (ξ : ℝ) :
    Monotone (fun x : ℝ ↦ phiOp γ μ ξ g x + (x : EReal)) := by
  intro x₁ x₂ hx
  simp only [phiOp_def]
  rw [add_assoc, add_assoc]
  refine add_le_add le_rfl ?_
  rw [EReal.iSup_add_coe, EReal.iSup_add_coe]
  refine iSup_mono fun y ↦ ?_
  cases hgy : g y with
  | bot => simp
  | top =>
    rw [EReal.top_sub_coe, EReal.top_sub_coe,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have htri : |x₂ - y| ≤ (x₂ - x₁) + |x₁ - y| := by
      have : x₂ - y = (x₂ - x₁) + (x₁ - y) := by ring
      rw [this]
      calc
        |(x₂ - x₁) + (x₁ - y)| ≤ |x₂ - x₁| + |x₁ - y| := abs_add_le _ _
        _ = (x₂ - x₁) + |x₁ - y| := by rw [abs_of_nonneg (sub_nonneg.2 hx)]
    have hmax : max (ξ - x₂) 0 ≤ max (ξ - x₁) 0 :=
      max_le_max_right 0 (sub_le_sub_left hx ξ)
    have hmul : μ * max (ξ - x₂) 0 ≤ μ * max (ξ - x₁) 0 :=
      mul_le_mul_of_nonneg_left hmax hμ
    linarith

/-! ### 5. Translation Equivariance and Traveling Wave Reduction -/

/-- Translation equivariance of `phenoBar`. -/
theorem phenoBar_comp_sub (γ μ c : ℝ) (g : ℝ → EReal) (x : ℝ) :
    phenoBar γ μ (fun y ↦ g (y - c)) x = phenoBar γ μ g (x - c) := by
  simp only [phenoBar_def]
  congr 1
  have hshift := (Equiv.subRight c).iSup_comp
    (g := fun y : ℝ ↦ g y - ((min 1 μ * max ((x - c) - y) 0 : ℝ) : EReal))
  rw [← hshift]
  refine iSup_congr fun y ↦ ?_
  simp only [Equiv.subRight_apply]
  have hxy : (x - c) - (y - c) = x - y := by ring
  rw [hxy]

/-- Translation equivariance of `phenoProfile`. -/
theorem phenoProfile_comp_sub (γ μ c : ℝ) (g : ℝ → EReal) (x : ℝ) :
    phenoProfile γ μ (fun y ↦ g (y - c)) x = phenoProfile γ μ g (x - c) := by
  simp only [phenoProfile_def, phenoBar_comp_sub]

/-- Equivalence of `HasValidThreshold` under spatial translation. -/
theorem hasValidThreshold_comp_sub_iff (γ μ s c : ℝ) (g : ℝ → EReal) :
    HasValidThreshold γ μ (fun y ↦ g (y - c)) (s + c) ↔ HasValidThreshold γ μ g s := by
  simp only [hasValidThreshold_def, phenoProfile_comp_sub, IsLUB, upperBounds, mem_ofPred_eq]
  constructor
  · rintro ⟨hub, hleast⟩
    refine ⟨fun u hu ↦ ?_, fun b hb ↦ ?_⟩
    · have := hub (a := u + c) (by simpa using hu)
      linarith
    · have := hleast (a := b + c) (fun x hx ↦ by
        have hle := hb (by simpa using hx)
        linarith)
      linarith
  · rintro ⟨hub, hleast⟩
    refine ⟨fun x hx ↦ ?_, fun b hb ↦ ?_⟩
    · have := hub hx
      linarith
    · have := hleast (a := b - c) (fun u hu ↦ by
        have hle := hb (a := u + c) (by simpa using hu)
        linarith)
      linarith

/-- Forward translation equivariance of `HasValidThreshold`. -/
theorem hasValidThreshold_comp_sub {γ μ s : ℝ} {g : ℝ → EReal}
    (hs : HasValidThreshold γ μ g s) (c : ℝ) :
    HasValidThreshold γ μ (fun y ↦ g (y - c)) (s + c) :=
  (hasValidThreshold_comp_sub_iff γ μ s c g).2 hs

/-- Translation equivariance of `phenoThreshold` when `g` admits a valid threshold. -/
theorem phenoThreshold_comp_sub {γ μ : ℝ} {g : ℝ → EReal}
    (hs : HasValidThreshold γ μ g (phenoThreshold γ μ g)) (c : ℝ) :
    phenoThreshold γ μ (fun y ↦ g (y - c)) = phenoThreshold γ μ g + c :=
  (hasValidThreshold_comp_sub hs c).eq_phenoThreshold

/-- Translation equivariance of `phiOp`. -/
theorem phiOp_comp_sub (γ μ s c : ℝ) (g : ℝ → EReal) (x : ℝ) :
    phiOp γ μ (s + c) (fun y ↦ g (y - c)) x = phiOp γ μ s g (x - c) := by
  simp only [phiOp_def]
  congr 1
  have hshift := (Equiv.subRight c).iSup_comp
    (g := fun y : ℝ ↦ g y - ((|(x - c) - y| + μ * max (s - (x - c)) 0 : ℝ) : EReal))
  rw [← hshift]
  refine iSup_congr fun y ↦ ?_
  simp only [Equiv.subRight_apply]
  have hxy : (x - c) - (y - c) = x - y := by ring
  have hsx : s - (x - c) = (s + c) - x := by ring
  rw [hxy, hsx]

/-- Translation equivariance of `genoStep`. -/
theorem genoStep_comp_sub (γ μ s c : ℝ) (g : ℝ → EReal) (x : ℝ) :
    genoStep γ μ (s + c) (fun y ↦ g (y - c)) x = genoStep γ μ s g (x - c) := by
  simp only [genoStep_def, phiOp_comp_sub]

/-- A profile satisfying `HasValidThreshold` at step zero and the one-step traveling-wave equation
`genoStep γ μ (phenoThreshold γ μ g) g x = g (x - v)` is a traveling wave of speed `v`. -/
theorem isTravelingWave_of_one_step {γ μ v : ℝ} {g : ℝ → EReal}
    (h0 : HasValidThreshold γ μ g (phenoThreshold γ μ g))
    (h1 : ∀ x : ℝ, genoStep γ μ (phenoThreshold γ μ g) g x = g (x - v)) :
    IsTravelingWave γ μ g v := by
  have hdyn : ∀ n : ℕ, (∀ x : ℝ, dynGeno γ μ g n x = g (x - (n : ℝ) * v)) := by
    intro n
    induction n with
    | zero =>
      intro x
      simp
    | succ m ihm =>
      intro x
      have hfun : dynGeno γ μ g m = fun y ↦ g (y - (m : ℝ) * v) := funext ihm
      rw [dynGeno_succ, hfun, phenoThreshold_comp_sub h0 ((m : ℝ) * v),
        genoStep_comp_sub, h1]
      congr 1
      push_cast
      ring
  rw [isTravelingWave_def, isWellPosedDynamics_def]
  refine ⟨fun n ↦ ?_, hdyn⟩
  have hfun : dynGeno γ μ g n = fun y ↦ g (y - (n : ℝ) * v) := funext (hdyn n)
  rw [dynThresholdNext_def, hfun, phenoThreshold_comp_sub h0 ((n : ℝ) * v)]
  exact hasValidThreshold_comp_sub h0 ((n : ℝ) * v)

end Papers.arxiv_2503_21849

end
