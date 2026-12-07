/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Habring, Alexander Falk, Martin
   Zach, Thomas Pock, "Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau
   Envelopes [journal paper]", arXiv:2503.22258v3, https://arxiv.org/abs/2503.22258. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke
public import PaperLib.Probability.MarkovProcess.LangevinErgodicity
public import PaperLib.Probability.ReversibleDiffusion.Basic

import Mathlib.Analysis.Convex.Continuous

/-!
# Core Definitions for Diffusion at Absolute Zero (`arXiv:2503.22258`)

Defines the mathematical objects, regularity and growth predicates, Gibbs measures, ULA-DAZ Markov
kernel, and annealed diffusion potential from Sections 1, 3, and 4 of Habring, Falk, Zach, and
Pock (*Diffusion at Absolute Zero: Langevin Sampling using Successive Moreau Envelopes*,
`arXiv:2503.22258`), directly over canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

* `Papers.«arxiv-2503.22258».regSubdiff`: regular (Fréchet) subdifferential $\partial H(x)$ via
  `VariationalAnalysis.innerFrechetSubdiff`.
* `Papers.«arxiv-2503.22258».moreauEnv`, `Papers.«arxiv-2503.22258».proxSet`: Moreau envelope
  $M_H^t(x)$ and proximal set $\mathrm{prox}_{tH}(x)$ via `TauCeti.moreauEnvelope` and
  `TauCeti.moreauYosidaResolvent` (with lower-bound helper `coe_le_moreauYosida_of_forall_le`).
* `Papers.«arxiv-2503.22258».nonconvexity`: nonconvexity functional $\mathrm{NC}(H) \in [0, \infty]$
  in `EReal`.
* `Papers.«arxiv-2503.22258».ConvexOutsideBall`, `Papers.«arxiv-2503.22258».IsSuperexponentialWith`,
  `Papers.«arxiv-2503.22258».IsSuperexponential`: geometric and coercivity conditions.
* `Papers.«arxiv-2503.22258».phiBound`, `Papers.«arxiv-2503.22258».StandingPotential`,
  `Papers.«arxiv-2503.22258».RegularAssumptions`: standing assumptions (§1) and Assumption 4.3.
* `Papers.«arxiv-2503.22258».dazPotential`, `Papers.«arxiv-2503.22258».gibbsNormalizer`,
  `Papers.«arxiv-2503.22258».gibbsMeasure`, `Papers.«arxiv-2503.22258».proxSel`,
  `Papers.«arxiv-2503.22258».dazDrift`, `Papers.«arxiv-2503.22258».dazKernel`,
  `Papers.«arxiv-2503.22258».diffusionPotential`,
  `Papers.«arxiv-2503.22258».diffusionGibbsMeasure`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real RealInnerProductSpace

namespace Papers.arxiv_2503_22258

local notation3 "Euc(" k ")" => EuclideanSpace ℝ (Fin k)

/-! ### 1. Regular Subdifferential, Moreau Envelope, and Proximal Map -/

section SubdiffAndMoreau

/-- **Regular (Fréchet) subdifferential** $\partial H(x) \subseteq \mathbb{R}^d$ of
`H : Euc(d) → ℝ` at `x` (§3, Eq. on p. 4), identified with primal vectors via
`VariationalAnalysis.innerFrechetSubdiff`. -/
@[expose]
def regSubdiff {d : ℕ} (H : Euc(d) → ℝ) (x : Euc(d)) : Set (Euc(d)) :=
  VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (H z : EReal)) x

/-- Definitional unfolding of `regSubdiff`. -/
theorem regSubdiff_def {d : ℕ} (H : Euc(d) → ℝ) (x : Euc(d)) :
    regSubdiff H x = VariationalAnalysis.innerFrechetSubdiff (fun z ↦ (H z : EReal)) x := by
  unfold regSubdiff; rfl

/-- Filter-based characterization of `v ∈ regSubdiff H x`. -/
theorem mem_regSubdiff_iff_eventually {d : ℕ} {H : Euc(d) → ℝ} {x v : Euc(d)} :
    v ∈ regSubdiff H x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, H x + ⟪v, y - x⟫ - ε * ‖y - x‖ ≤ H y := by
  rw [regSubdiff_def, VariationalAnalysis.mem_innerFrechetSubdiff_iff,
    VariationalAnalysis.mem_frechetSubdiff_coe_iff]
  simp only [innerSL_apply_apply]

/-- Metric `ε`-`δ` characterization of `v ∈ regSubdiff H x` matching the $\liminf$ inequality in
§3. -/
theorem mem_regSubdiff_iff {d : ℕ} {H : Euc(d) → ℝ} {x v : Euc(d)} :
    v ∈ regSubdiff H x ↔
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y : Euc(d), ‖y - x‖ < δ →
        H x + ⟪v, y - x⟫ - ε * ‖y - x‖ ≤ H y := by
  rw [regSubdiff_def, VariationalAnalysis.mem_innerFrechetSubdiff_iff_exists_pos]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, EReal.toReal_coe,
    EReal.coe_le_coe_iff, true_and]

/-- At any point where `H` has Fréchet gradient `g`, its regular subdifferential is `{g}`. -/
theorem regSubdiff_eq_singleton_of_hasGradientAt {d : ℕ} {H : Euc(d) → ℝ} {g x : Euc(d)}
    (hH : HasGradientAt H g x) : regSubdiff H x = {g} := by
  ext v
  simp only [mem_regSubdiff_iff, mem_singleton_iff]
  constructor
  · intro hv
    by_contra hne
    set u : Euc(d) := v - g
    have hu_pos : 0 < ‖u‖ := norm_sub_pos_iff.mpr hne
    set ε : ℝ := ‖u‖ / 3
    have hε : 0 < ε := by positivity
    obtain ⟨δ₁, hδ₁, hv_bd⟩ := hv ε hε
    have hf_ev := (hasGradientAt_iff_hasFDerivAt.mp hH).isLittleO.bound hε
    obtain ⟨δ₂, hδ₂, hgrad_bd⟩ := Metric.eventually_nhds_iff.mp hf_ev
    set t : ℝ := min (δ₁ / 2) (δ₂ / 2) / ‖u‖
    have ht : 0 < t := by positivity
    set y : Euc(d) := x + t • u
    have hyx : y - x = t • u := by simp [y]
    have hnorm_yx : ‖y - x‖ = t * ‖u‖ := by
      rw [hyx, norm_smul, Real.norm_of_nonneg ht.le]
    have hlt₁ : ‖y - x‖ < δ₁ := by
      rw [hnorm_yx]
      dsimp [t]
      rw [div_mul_cancel₀ _ hu_pos.ne']
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have hlt₂ : dist y x < δ₂ := by
      rw [dist_eq_norm, hnorm_yx]
      dsimp [t]
      rw [div_mul_cancel₀ _ hu_pos.ne']
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)
    have h1 := hv_bd y hlt₁
    have h2 :=
      (Real.le_norm_self
        (H y - H x - (InnerProductSpace.toDual ℝ (Euc(d)) g) (y - x))).trans
      (hgrad_bd hlt₂)
    rw [InnerProductSpace.toDual_apply_apply] at h2
    have hdiff : ⟪u, y - x⟫ ≤ 2 * ε * ‖y - x‖ := by
      rw [show ⟪u, y - x⟫ = ⟪v, y - x⟫ - ⟪g, y - x⟫ by simp [u, inner_sub_left]]
      linarith
    have hlhs : ⟪u, y - x⟫ = t * ‖u‖ ^ 2 := by
      rw [hyx, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hlhs, hnorm_yx] at hdiff
    have hcontra : ‖u‖ ^ 2 ≤ 2 * ε * ‖u‖ := le_of_mul_le_mul_left (by linarith) ht
    have hdiv : ‖u‖ ≤ 2 * ε := le_of_mul_le_mul_right (by linarith [sq ‖u‖]) hu_pos
    dsimp [ε] at hdiv
    linarith
  · rintro rfl ε hε
    have hf_ev := (hasGradientAt_iff_hasFDerivAt.mp hH).isLittleO.bound hε
    obtain ⟨δ, hδ, hgrad_bd⟩ := Metric.eventually_nhds_iff.mp hf_ev
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    have h2 := hgrad_bd (by rwa [dist_eq_norm])
    have hneg : -(H y - H x - (InnerProductSpace.toDual ℝ (Euc(d)) v) (y - x)) ≤
        ‖H y - H x - (InnerProductSpace.toDual ℝ (Euc(d)) v) (y - x)‖ := neg_le_abs _
    rw [InnerProductSpace.toDual_apply_apply] at h2 hneg
    linarith

/-- **Moreau envelope** $M_H^t(x)$ of `H : Euc(d) → ℝ` with parameter `t : ℝ`, wrapped directly
around `TauCeti.moreauEnvelope` (coerced to `ℝ≥0` via `Real.toNNReal`, agreeing with $H(x)$ at
$t = 0$). -/
@[expose]
def moreauEnv {d : ℕ} (H : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) : ℝ :=
  TauCeti.moreauEnvelope (fun z ↦ (H z : EReal)) (Real.toNNReal t) x

/-- Definitional unfolding of `moreauEnv`. -/
theorem moreauEnv_def {d : ℕ} (H : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) :
    moreauEnv H t x =
      TauCeti.moreauEnvelope (fun z ↦ (H z : EReal)) (Real.toNNReal t) x := by
  unfold moreauEnv; rfl

/-- **Proximal set** $\mathrm{prox}_{t H}(x) \subseteq \mathbb{R}^d$ of `H : Euc(d) → ℝ` with
parameter `t : ℝ`, wrapped directly around `TauCeti.moreauYosidaResolvent`. -/
@[expose]
def proxSet {d : ℕ} (H : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) : Set (Euc(d)) :=
  TauCeti.moreauYosidaResolvent (fun z ↦ (H z : EReal)) (Real.toNNReal t) x

/-- Definitional unfolding of `proxSet`. -/
theorem proxSet_def {d : ℕ} (H : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) :
    proxSet H t x =
      TauCeti.moreauYosidaResolvent (fun z ↦ (H z : EReal)) (Real.toNNReal t) x := by
  unfold proxSet; rfl

/-- At `t ≤ 0`, `moreauEnv H t x = H x` identically (in particular $M_H^0 = H$). -/
@[simp]
theorem moreauEnv_of_nonpos {d : ℕ} (H : Euc(d) → ℝ) {t : ℝ} (ht : t ≤ 0) (x : Euc(d)) :
    moreauEnv H t x = H x := by
  rw [moreauEnv_def, Real.toNNReal_of_nonpos ht, TauCeti.moreauEnvelope_def]
  have heq : TauCeti.moreauYosida (fun z ↦ (H z : EReal)) 0 x = (H x : EReal) := by
    refine le_antisymm (TauCeti.moreauYosida_le_self _ 0 x)
      (TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_)
    by_cases hy : y = x
    · subst hy; simp
    · have hed : edist x y ≠ 0 := by simpa [eq_comm] using hy
      rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero (pow_ne_zero 2 hed),
        EReal.coe_ennreal_top, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  rw [heq, EReal.toReal_coe]

/-- Membership in `proxSet H t x` for `t > 0` characterizes global minimizers of
$y \mapsto H(y) + \frac{1}{2t}\|x - y\|^2$. -/
theorem mem_proxSet_iff {d : ℕ} {H : Euc(d) → ℝ} {t : ℝ} (ht : 0 < t) {x p : Euc(d)} :
    p ∈ proxSet H t x ↔ IsMinOn (fun y ↦ H y + ‖x - y‖ ^ 2 / (2 * t)) Set.univ p := by
  have htnn : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht
  rw [proxSet_def, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff,
    isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div htnn,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div htnn, dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal t ht.le, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]

/-- Every element of `proxSet H t x` (`0 < t`) satisfies the real penalized minimality
inequality. -/
theorem add_div_le_of_mem_proxSet {d : ℕ} {H : Euc(d) → ℝ} {t : ℝ} (ht : 0 < t) {x p : Euc(d)}
    (hp : p ∈ proxSet H t x) (y : Euc(d)) :
    H p + ‖x - p‖ ^ 2 / (2 * t) ≤ H y + ‖x - y‖ ^ 2 / (2 * t) :=
  (mem_proxSet_iff ht).1 hp (mem_univ y)

/-- Evaluation of `moreauEnv H t x` at any proximal point $p \in \mathrm{prox}_{tH}(x)$
(`0 < t`). -/
theorem moreauEnv_eq_of_mem_proxSet {d : ℕ} {H : Euc(d) → ℝ} {t : ℝ} (ht : 0 < t) {x p : Euc(d)}
    (hp : p ∈ proxSet H t x) : moreauEnv H t x = H p + ‖x - p‖ ^ 2 / (2 * t) := by
  have htnn : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht
  have heq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1 hp).2
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div htnn, dist_eq_norm,
    Real.coe_toNNReal t ht.le, ← EReal.coe_add] at heq
  rw [moreauEnv_def, TauCeti.moreauEnvelope_def, ← heq, EReal.toReal_coe]

/-- For `t > 0` and any `H` bounded below by `c`, `moreauYosida (fun z ↦ (H z : EReal)) t x` is
finite and bounded below by `c`. -/
theorem coe_le_moreauYosida_of_forall_le {d : ℕ} {H : Euc(d) → ℝ} {c : ℝ} (hc : ∀ y, c ≤ H y)
    (t : ℝ) (x : Euc(d)) : (c : EReal) ≤ TauCeti.moreauYosida (fun z ↦ (H z : EReal))
    (Real.toNNReal t) x :=
  TauCeti.le_moreauYosida_iff.2 fun y _ ↦
    (EReal.coe_le_coe_iff.2 (hc y)).trans (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))

/-- When `H` is bounded below, `moreauEnv H t x` coerces back to `TauCeti.moreauYosida`. -/
theorem coe_moreauEnv_eq_moreauYosida {d : ℕ} {H : Euc(d) → ℝ} {c : ℝ} (hc : ∀ y, c ≤ H y)
    (t : ℝ) (x : Euc(d)) :
    ((moreauEnv H t x : ℝ) : EReal) =
      TauCeti.moreauYosida (fun z ↦ (H z : EReal)) (Real.toNNReal t) x := by
  have hbot : TauCeti.moreauYosida (fun z ↦ (H z : EReal)) (Real.toNNReal t) x ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) (coe_le_moreauYosida_of_forall_le hc t x)
  have htop : TauCeti.moreauYosida (fun z ↦ (H z : EReal)) (Real.toNNReal t) x ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (H x))
      (TauCeti.moreauYosida_le_self (fun z ↦ (H z : EReal)) _ x)
  rw [moreauEnv_def, TauCeti.moreauEnvelope_def, EReal.coe_toReal htop hbot]

/-- When `H` is bounded below, `moreauEnv H t x ≤ H y + ‖x - y‖ ^ 2 / (2 * t)` for all `y` and
`0 < t`. -/
theorem moreauEnv_le_add_div {d : ℕ} {H : Euc(d) → ℝ} {c : ℝ} (hc : ∀ y, c ≤ H y)
    {t : ℝ} (ht : 0 < t) (x y : Euc(d)) :
    moreauEnv H t x ≤ H y + ‖x - y‖ ^ 2 / (2 * t) := by
  have htnn : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht
  have hle := TauCeti.moreauYosida_le (fun z ↦ (H z : EReal)) (Real.toNNReal t)
    (edist_ne_top x y)
  rw [← coe_moreauEnv_eq_moreauYosida hc t x, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div htnn,
    dist_eq_norm, Real.coe_toNNReal t ht.le, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Pointwise dominance $M_H^t(x) \le H(x)$ whenever $H$ is bounded below. -/
theorem moreauEnv_le_self {d : ℕ} {H : Euc(d) → ℝ} {c : ℝ} (hc : ∀ y, c ≤ H y)
    (t : ℝ) (x : Euc(d)) : moreauEnv H t x ≤ H x := by
  have hle := TauCeti.moreauYosida_le_self (fun z ↦ (H z : EReal)) (Real.toNNReal t) x
  rw [← coe_moreauEnv_eq_moreauYosida hc t x, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Lower bound preservation: if $c \le H(y)$ everywhere then $c \le M_H^t(x)$. -/
theorem le_moreauEnv {d : ℕ} {H : Euc(d) → ℝ} {c : ℝ} (hc : ∀ y, c ≤ H y)
    (t : ℝ) (x : Euc(d)) : c ≤ moreauEnv H t x := by
  have hle := coe_le_moreauYosida_of_forall_le hc t x
  rw [← coe_moreauEnv_eq_moreauYosida hc t x, EReal.coe_le_coe_iff] at hle
  exact hle

/-- Antitonicity of `t ↦ moreauEnv H t x` for bounded-below `H`. -/
theorem antitone_moreauEnv {d : ℕ} {H : Euc(d) → ℝ} {c : ℝ} (hc : ∀ y, c ≤ H y) (x : Euc(d)) :
    Antitone (fun t : ℝ ↦ moreauEnv H t x) := by
  intro s t hst
  have hle := TauCeti.antitone_moreauYosida (fun z ↦ (H z : EReal)) x (Real.toNNReal_mono hst)
  dsimp only at hle ⊢
  rw [← coe_moreauEnv_eq_moreauYosida hc t x, ← coe_moreauEnv_eq_moreauYosida hc s x,
    EReal.coe_le_coe_iff] at hle
  exact hle

/-- Exact real infimum formula for `moreauEnv H t x` when `H` is bounded below and `t > 0`. -/
theorem moreauEnv_eq_sInf {d : ℕ} {H : Euc(d) → ℝ} {c : ℝ} (hc : ∀ y, c ≤ H y)
    {t : ℝ} (ht : 0 < t) (x : Euc(d)) :
    moreauEnv H t x = sInf (Set.range fun y ↦ H y + ‖x - y‖ ^ 2 / (2 * t)) := by
  have hne : (Set.range fun y ↦ H y + ‖x - y‖ ^ 2 / (2 * t)).Nonempty :=
    ⟨H x + ‖x - x‖ ^ 2 / (2 * t), x, rfl⟩
  have hbdd : BddBelow (Set.range fun y ↦ H y + ‖x - y‖ ^ 2 / (2 * t)) :=
    ⟨c, forall_mem_range.2 fun y ↦ by linarith [hc y, show 0 ≤ ‖x - y‖ ^ 2 / (2 * t) by positivity]⟩
  refine le_antisymm (le_csInf hne fun r ⟨y, hy⟩ ↦ hy ▸ moreauEnv_le_add_div hc ht x y) ?_
  have hle_y : ((sInf (Set.range fun y ↦ H y + ‖x - y‖ ^ 2 / (2 * t)) : ℝ) : EReal) ≤
      TauCeti.moreauYosida (fun z ↦ (H z : EReal)) (Real.toNNReal t) x := by
    refine TauCeti.le_moreauYosida_iff.2 fun y _ ↦ ?_
    have htnn : 0 < Real.toNNReal t := Real.toNNReal_pos.2 ht
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div htnn, dist_eq_norm, Real.coe_toNNReal t ht.le,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact csInf_le hbdd ⟨y, rfl⟩
  rwa [← coe_moreauEnv_eq_moreauYosida hc t x, EReal.coe_le_coe_iff] at hle_y

/-- **Proximal subgradient optimality inclusion** for arbitrary `H : Euc(d) → ℝ` and `0 < t`:
for every $p \in \mathrm{prox}_{tH}(x)$, $\frac{1}{t}(x - p) \in \partial H(p)$. -/
theorem smul_sub_mem_regSubdiff_of_mem_proxSet {d : ℕ} {H : Euc(d) → ℝ} {t : ℝ} (ht : 0 < t)
    {x p : Euc(d)} (hp : p ∈ proxSet H t x) :
    t⁻¹ • (x - p) ∈ regSubdiff H p := by
  rw [mem_regSubdiff_iff]
  intro ε hε
  refine ⟨2 * t * ε, by positivity, fun y hy ↦ ?_⟩
  have hmin := add_div_le_of_mem_proxSet ht hp y
  have hsq : ‖x - y‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2 := by
    rw [show x - y = (x - p) - (y - p) by abel, norm_sub_sq_real]
  rw [hsq] at hmin
  have hquad : ‖y - p‖ ^ 2 / (2 * t) ≤ ε * ‖y - p‖ := by
    have h1 : ‖y - p‖ ^ 2 = ‖y - p‖ * ‖y - p‖ := sq ‖y - p‖
    have h2 : ‖y - p‖ * ‖y - p‖ ≤ (2 * t * ε) * ‖y - p‖ :=
      mul_le_mul_of_nonneg_right hy.le (norm_nonneg _)
    have hdiv := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 2 * t)
    calc ‖y - p‖ ^ 2 / (2 * t) = (‖y - p‖ * ‖y - p‖) / (2 * t) := by rw [h1]
      _ ≤ ((2 * t * ε) * ‖y - p‖) / (2 * t) := hdiv
      _ = ε * ‖y - p‖ := by field_simp
  have hinner : ⟪t⁻¹ • (x - p), y - p⟫ = ⟪x - p, y - p⟫ / t := by
    rw [real_inner_smul_left, inv_mul_eq_div]
  linarith [show (‖x - p‖ ^ 2 - 2 * ⟪x - p, y - p⟫ + ‖y - p‖ ^ 2) / (2 * t) =
    ‖x - p‖ ^ 2 / (2 * t) - ⟪x - p, y - p⟫ / t + ‖y - p‖ ^ 2 / (2 * t) by ring]

end SubdiffAndMoreau

/-! ### 2. Nonconvexity, Convexity Outside a Ball, and Superexponentiality -/

section GeometricConditions

/-- **Nonconvexity functional** $\mathrm{NC}(H) \in [0, \infty]$ (Lemma 4.1):
$\sup_{x, y \in \mathbb{R}^d, \lambda \in [0, 1]}
(H(\lambda x + (1-\lambda)y) - \lambda H(x) - (1-\lambda)H(y))$. -/
@[expose]
def nonconvexity {d : ℕ} (H : Euc(d) → ℝ) : EReal :=
  ⨆ (x : Euc(d)) (y : Euc(d)) (a : Icc (0 : ℝ) 1),
    ((H ((a : ℝ) • x + (1 - (a : ℝ)) • y) - (a : ℝ) * H x -
      (1 - (a : ℝ)) * H y : ℝ) : EReal)

/-- Definitional unfolding of `nonconvexity`. -/
theorem nonconvexity_def {d : ℕ} (H : Euc(d) → ℝ) :
    nonconvexity H = ⨆ (x : Euc(d)) (y : Euc(d)) (a : Icc (0 : ℝ) 1),
      ((H ((a : ℝ) • x + (1 - (a : ℝ)) • y) - (a : ℝ) * H x -
        (1 - (a : ℝ)) * H y : ℝ) : EReal) := by
  unfold nonconvexity; rfl

/-- `0 ≤ nonconvexity H` for every `H : Euc(d) → ℝ` (attained at $x = y$). -/
@[simp]
theorem nonconvexity_nonneg {d : ℕ} (H : Euc(d) → ℝ) : (0 : EReal) ≤ nonconvexity H := by
  let x₀ : Euc(d) := 0
  let a₀ : Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hle := le_iSup₂ (f := fun (x y : Euc(d)) ↦ ⨆ a : Icc (0 : ℝ) 1,
    ((H ((a : ℝ) • x + (1 - (a : ℝ)) • y) - (a : ℝ) * H x - (1 - (a : ℝ)) * H y : ℝ) : EReal))
    x₀ x₀
  have hle' := le_iSup (fun a : Icc (0 : ℝ) 1 ↦
    ((H ((a : ℝ) • x₀ + (1 - (a : ℝ)) • x₀) - (a : ℝ) * H x₀ -
      (1 - (a : ℝ)) * H x₀ : ℝ) : EReal)) a₀
  have h0 : ((H ((a₀ : ℝ) • x₀ + (1 - (a₀ : ℝ)) • x₀) - (a₀ : ℝ) * H x₀ -
      (1 - (a₀ : ℝ)) * H x₀ : ℝ) : EReal) = 0 := by
    simp [a₀]
  exact h0 ▸ hle'.trans hle

/-- **Convexity outside a ball** $B_M(0)$ (Assumption 4.3.3): for any $x, y \in B_M^c(0)$
(i.e. $M < \|x\|$ and $M < \|y\|$) and convex combination $\lambda x + (1-\lambda)y$,
$H(\lambda x + (1-\lambda)y) \le \lambda H(x) + (1-\lambda)H(y)$. -/
@[expose]
def ConvexOutsideBall {d : ℕ} (M : ℝ) (H : Euc(d) → ℝ) : Prop :=
  ∀ ⦃x y : Euc(d)⦄, M < ‖x‖ → M < ‖y‖ → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    H (a • x + b • y) ≤ a * H x + b * H y

/-- Logical unfolding of `ConvexOutsideBall`. -/
theorem convexOutsideBall_iff {d : ℕ} {M : ℝ} {H : Euc(d) → ℝ} :
    ConvexOutsideBall M H ↔
      ∀ ⦃x y : Euc(d)⦄, M < ‖x‖ → M < ‖y‖ → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        H (a • x + b • y) ≤ a * H x + b * H y := Iff.rfl

/-- Every globally convex function is convex outside every ball. -/
theorem ConvexOn.convexOutsideBall {d : ℕ} {H : Euc(d) → ℝ} (hH : ConvexOn ℝ Set.univ H)
    (M : ℝ) : ConvexOutsideBall M H :=
  fun x y _ _ a b ha hb hab ↦ by
    simpa only [smul_eq_mul] using hH.2 (mem_univ x) (mem_univ y) ha hb hab

/-- First-order monotonicity outside $B_M(0)$ (Remark 4.4.4): if $H$ is convex outside
$B_M(0)$, then for any $x, y \in B_M^c(0)$, $v_x \in \partial H(x)$, and $v_y \in \partial H(y)$,
$\langle v_x - v_y, x - y \rangle \ge 0$. -/
theorem inner_sub_nonneg_of_convexOutsideBall {d : ℕ} {M : ℝ} {H : Euc(d) → ℝ}
    (hconv : ConvexOutsideBall M H) {x y : Euc(d)} (hx : M < ‖x‖) (hy : M < ‖y‖)
    {vx vy : Euc(d)} (hvx : vx ∈ regSubdiff H x) (hvy : vy ∈ regSubdiff H y) :
    0 ≤ ⟪vx - vy, x - y⟫ := by
  by_cases hxy : x = y
  · subst hxy; simp
  have hnorm_pos : 0 < ‖x - y‖ := norm_sub_pos_iff.mpr hxy
  rw [mem_regSubdiff_iff] at hvx hvy
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set ε : ℝ := η / (2 * ‖x - y‖)
  have hε : 0 < ε := by positivity
  obtain ⟨δ₁, hδ₁, hsub_x⟩ := hvx ε hε
  obtain ⟨δ₂, hδ₂, hsub_y⟩ := hvy ε hε
  set t : ℝ := min (1 / 2) (min (δ₁ / (2 * ‖x - y‖)) (δ₂ / (2 * ‖x - y‖)))
  have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have ht_le1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr ht_le1
  set z : Euc(d) := (1 - t) • x + t • y
  have hzx : z - x = t • (y - x) := by simp [z]; module
  have hzy : z - y = (1 - t) • (x - y) := by simp [z]; module
  have hzx_lt : ‖z - x‖ < δ₁ := by
    rw [hzx, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev]
    have ht_lt : t ≤ δ₁ / (2 * ‖x - y‖) := (min_le_right _ _).trans (min_le_left _ _)
    have hmul : t * ‖x - y‖ ≤ δ₁ / 2 := by
      calc t * ‖x - y‖ ≤ (δ₁ / (2 * ‖x - y‖)) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right ht_lt (norm_nonneg _)
        _ = δ₁ / 2 := by field_simp
    exact hmul.trans_lt (half_lt_self hδ₁)
  set w : Euc(d) := t • x + (1 - t) • y
  have hwy : w - y = t • (x - y) := by simp [w]; module
  have hwy_lt : ‖w - y‖ < δ₂ := by
    rw [hwy, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_lt : t ≤ δ₂ / (2 * ‖x - y‖) := (min_le_right _ _).trans (min_le_right _ _)
    have hmul : t * ‖x - y‖ ≤ δ₂ / 2 := by
      calc t * ‖x - y‖ ≤ (δ₂ / (2 * ‖x - y‖)) * ‖x - y‖ :=
            mul_le_mul_of_nonneg_right ht_lt (norm_nonneg _)
        _ = δ₂ / 2 := by field_simp
    exact hmul.trans_lt (half_lt_self hδ₂)
  have h1 := hsub_x z hzx_lt
  have h2 := hsub_y w hwy_lt
  have hcz := hconv hx hy h1t_nn ht_pos.le (by ring)
  have hcw := hconv hx hy ht_pos.le h1t_nn (by ring)
  have hsum_conv : H z + H w ≤ H x + H y := by
    have : (1 - t) * H x + t * H y + (t * H x + (1 - t) * H y) = H x + H y := by ring
    linarith
  have hsub_add : (H x + ⟪vx, z - x⟫ - ε * ‖z - x‖) + (H y + ⟪vy, w - y⟫ - ε * ‖w - y‖) ≤
      H z + H w := add_le_add h1 h2
  rw [hzx, hwy, norm_smul, norm_smul, Real.norm_of_nonneg ht_pos.le,
    norm_sub_rev y x, inner_smul_right, inner_smul_right] at hsub_add
  have h_inner_sum : ⟪vx, y - x⟫ + ⟪vy, x - y⟫ = -⟪vx - vy, x - y⟫ := by
    rw [show y - x = -(x - y) by abel, inner_neg_right, inner_sub_left]; ring
  have h_neg : -(t * ⟪vx - vy, x - y⟫) ≤ 2 * ε * (t * ‖x - y‖) := by
    linarith [show t * ⟪vx, y - x⟫ + t * ⟪vy, x - y⟫ = -(t * ⟪vx - vy, x - y⟫) by
      linear_combination t * h_inner_sum]
  have h_div : -⟪vx - vy, x - y⟫ ≤ 2 * ε * ‖x - y‖ :=
    le_of_mul_le_mul_left (by linarith) ht_pos
  have hε_eq : 2 * ε * ‖x - y‖ = η := by
    dsimp [ε]
    field_simp
  linarith

/-- **Superexponentiality with explicit parameters** (`def:superexponential`, `main.tex:529-536`):
$x^*$ is a global minimizer of $H$, $\rho > 0$, $M_\rho > 0$, and for all $x \in B_{M_\rho}^c(x^*)$
and $v \in \partial H(x)$, $\langle v, x - x^* \rangle \ge \rho \|x - x^*\|^2$. -/
@[expose]
def IsSuperexponentialWith {d : ℕ} (H : Euc(d) → ℝ) (xStar : Euc(d)) (ρ Mρ : ℝ) : Prop :=
  IsMinOn H Set.univ xStar ∧ 0 < ρ ∧ 0 < Mρ ∧
    ∀ x : Euc(d), Mρ < ‖x - xStar‖ → ∀ v ∈ regSubdiff H x,
      ρ * ‖x - xStar‖ ^ 2 ≤ ⟪v, x - xStar⟫

/-- Definitional characterization of `IsSuperexponentialWith`. -/
theorem isSuperexponentialWith_iff {d : ℕ} {H : Euc(d) → ℝ} {xStar : Euc(d)} {ρ Mρ : ℝ} :
    IsSuperexponentialWith H xStar ρ Mρ ↔
      IsMinOn H Set.univ xStar ∧ 0 < ρ ∧ 0 < Mρ ∧
        ∀ x : Euc(d), Mρ < ‖x - xStar‖ → ∀ v ∈ regSubdiff H x,
          ρ * ‖x - xStar‖ ^ 2 ≤ ⟪v, x - xStar⟫ := Iff.rfl

/-- **Superexponentiality** of `H : Euc(d) → ℝ` (`def:superexponential`, `main.tex:529-536`). -/
@[expose]
def IsSuperexponential {d : ℕ} (H : Euc(d) → ℝ) : Prop :=
  ∃ xStar ρ Mρ, IsSuperexponentialWith H xStar ρ Mρ

/-- Definitional characterization of `IsSuperexponential`. -/
theorem isSuperexponential_iff {d : ℕ} {H : Euc(d) → ℝ} :
    IsSuperexponential H ↔ ∃ xStar ρ Mρ, IsSuperexponentialWith H xStar ρ Mρ := Iff.rfl

end GeometricConditions

/-! ### 3. Standing Potential, Assumption 4.3, DAZ Potentials, and Markov Kernels -/

section PotentialAndKernels

/-- **Proximal subgradient growth envelope** $\phi(s)$ (`ass:phi integrable`, `main.tex:402`):
$\sup \{ \|p\| \mid p \in \partial G(q), q \in \mathrm{prox}_{t G}(x),
\|x\| \le s, 0 < t \le t_{\max} \}$. -/
@[expose]
def phiBound {d : ℕ} (G : Euc(d) → ℝ) (tmax s : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (x : Euc(d)) (t : ℝ) (q p : Euc(d)),
    ‖x‖ ≤ s ∧ 0 < t ∧ t ≤ tmax ∧ q ∈ proxSet G t x ∧ p ∈ regSubdiff G q ∧ r = ‖p‖}

/-- Definitional unfolding of `phiBound`. -/
theorem phiBound_def {d : ℕ} (G : Euc(d) → ℝ) (tmax s : ℝ) :
    phiBound G tmax s =
      sSup {r : ℝ | ∃ (x : Euc(d)) (t : ℝ) (q p : Euc(d)),
        ‖x‖ ≤ s ∧ 0 < t ∧ t ≤ tmax ∧ q ∈ proxSet G t x ∧ p ∈ regSubdiff G q ∧ r = ‖p‖} := by
  unfold phiBound; rfl

/-- `0 ≤ phiBound G tmax s` everywhere. -/
@[simp]
theorem phiBound_nonneg {d : ℕ} (G : Euc(d) → ℝ) (tmax s : ℝ) : 0 ≤ phiBound G tmax s :=
  Real.sSup_nonneg fun _ ⟨_, _, _, _, _, _, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- Monotonicity of `phiBound G tmax` whenever the upper-radius set is bounded above. -/
theorem phiBound_mono {d : ℕ} {G : Euc(d) → ℝ} {tmax s₁ s₂ : ℝ} (hs : s₁ ≤ s₂)
    (hbdd : BddAbove {r : ℝ | ∃ (x : Euc(d)) (t : ℝ) (q p : Euc(d)),
      ‖x‖ ≤ s₂ ∧ 0 < t ∧ t ≤ tmax ∧ q ∈ proxSet G t x ∧ p ∈ regSubdiff G q ∧ r = ‖p‖}) :
    phiBound G tmax s₁ ≤ phiBound G tmax s₂ := by
  by_cases hne : ({r : ℝ | ∃ (x : Euc(d)) (t : ℝ) (q p : Euc(d)),
      ‖x‖ ≤ s₁ ∧ 0 < t ∧ t ≤ tmax ∧ q ∈ proxSet G t x ∧ p ∈ regSubdiff G q ∧ r = ‖p‖}).Nonempty
  · refine csSup_le hne fun r ⟨x, t, q, p, hx, ht0, htt, hq, hp, hr⟩ ↦ ?_
    exact le_csSup hbdd ⟨x, t, q, p, hx.trans hs, ht0, htt, hq, hp, hr⟩
  · rw [phiBound_def, Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact phiBound_nonneg G tmax s₂

/-- **DAZ regularized potential** $U^t(x) \coloneqq F(x) + M_G^t(x)$ (`main.tex:270`), reducing
to $U(x) = F(x) + G(x)$ at $t = 0$. -/
@[expose]
def dazPotential {d : ℕ} (F G : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) : ℝ :=
  F x + moreauEnv G t x

/-- Definitional unfolding of `dazPotential`. -/
theorem dazPotential_def {d : ℕ} (F G : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) :
    dazPotential F G t x = F x + moreauEnv G t x := by
  unfold dazPotential; rfl

/-- At `t ≤ 0`, `dazPotential F G t x = F x + G x` identically. -/
@[simp]
theorem dazPotential_of_nonpos {d : ℕ} (F G : Euc(d) → ℝ) {t : ℝ} (ht : t ≤ 0) (x : Euc(d)) :
    dazPotential F G t x = F x + G x := by
  rw [dazPotential_def, moreauEnv_of_nonpos G ht x]

/-- Antitonicity of `t ↦ dazPotential F G t x` for bounded-below `G`. -/
theorem antitone_dazPotential {d : ℕ} (F : Euc(d) → ℝ) {G : Euc(d) → ℝ} {c : ℝ}
    (hc : ∀ y, c ≤ G y) (x : Euc(d)) : Antitone (fun t : ℝ ↦ dazPotential F G t x) := by
  intro s t hst
  dsimp only
  rw [dazPotential_def, dazPotential_def]
  exact _root_.add_le_add_right (antitone_moreauEnv hc x hst) (F x)

/-- **Standing assumptions on the composite potential** $U = F + G$ (§1, `main.tex:68`):
$F, G : \mathbb{R}^d \to [0, \infty)$ and
$\int_{\mathbb{R}^d} \exp(-(F(x) + G(x)))\,\mathrm{d}x < \infty$. -/
@[expose]
def StandingPotential {d : ℕ} (F G : Euc(d) → ℝ) : Prop :=
  (∀ x : Euc(d), 0 ≤ F x) ∧ (∀ x : Euc(d), 0 ≤ G x) ∧
    Integrable (fun x : Euc(d) ↦ Real.exp (-(F x + G x))) volume

/-- Characterization of `StandingPotential`. -/
theorem standingPotential_iff {d : ℕ} {F G : Euc(d) → ℝ} :
    StandingPotential F G ↔
      (∀ x : Euc(d), 0 ≤ F x) ∧ (∀ x : Euc(d), 0 ≤ G x) ∧
        Integrable (fun x : Euc(d) ↦ Real.exp (-(F x + G x))) volume := Iff.rfl

/-- **Assumption 4.3** (`ass`, `main.tex:390-410`) with parameters $(\rho_G, M, t_{\max})$:
1. $F$ is differentiable everywhere with globally Lipschitz gradient $\nabla F$;
2. $G$ is $\rho_G$-weakly convex ($\rho_G > 0$), and either $G$ is globally Lipschitz or
   $\int_{\mathbb{R}^d} \exp(-G(x))\,\mathrm{d}x < \infty$;
3. $F$ and $G$ are convex outside the ball $B_M(0)$ ($M > 0$);
4. $0 < t_{\max} < 1 / \rho_G$ and
   $\int_{\mathbb{R}^d} \phi(\|x\|)^2 \exp(-U^{t_{\max}}(x))\,\mathrm{d}x < \infty$.
(Note that on $\mathbb{R}^d$, weak convexity implies local Lipschitz continuity and hence local
boundedness.) -/
@[expose]
def RegularAssumptions {d : ℕ} (F G : Euc(d) → ℝ) (ρG M tmax : ℝ) : Prop :=
  (∃ LF : ℝ≥0, (∀ x, HasGradientAt F (gradient F x) x) ∧ LipschitzWith LF (gradient F)) ∧
  (0 < ρG ∧ NonsmoothOptimization.IsWeaklyConvex ρG G) ∧
  ((∃ LG : ℝ≥0, LipschitzWith LG G) ∨ Integrable (fun x ↦ Real.exp (-G x)) volume) ∧
  (0 < M ∧ ConvexOutsideBall M F ∧ ConvexOutsideBall M G) ∧
  (0 < tmax ∧ tmax < 1 / ρG ∧
    Integrable (fun x ↦ phiBound G tmax ‖x‖ ^ 2 * Real.exp (-dazPotential F G tmax x)) volume)

/-- Characterization of `RegularAssumptions`. -/
theorem regularAssumptions_iff {d : ℕ} {F G : Euc(d) → ℝ} {ρG M tmax : ℝ} :
    RegularAssumptions F G ρG M tmax ↔
      (∃ LF : ℝ≥0, (∀ x, HasGradientAt F (gradient F x) x) ∧ LipschitzWith LF (gradient F)) ∧
      (0 < ρG ∧ NonsmoothOptimization.IsWeaklyConvex ρG G) ∧
      ((∃ LG : ℝ≥0, LipschitzWith LG G) ∨ Integrable (fun x ↦ Real.exp (-G x)) volume) ∧
      (0 < M ∧ ConvexOutsideBall M F ∧ ConvexOutsideBall M G) ∧
      (0 < tmax ∧ tmax < 1 / ρG ∧
        Integrable (fun x ↦ phiBound G tmax ‖x‖ ^ 2 *
          Real.exp (-dazPotential F G tmax x)) volume) := Iff.rfl

/-- Gibbs normalizing constant $Z_U = \int_{\mathbb{R}^d} \exp(-U(y))\,\mathrm{d}y$. -/
@[expose]
def gibbsNormalizer {d : ℕ} (U : Euc(d) → ℝ) : ℝ :=
  ∫ y : Euc(d), Real.exp (-U y)

/-- Definitional unfolding of `gibbsNormalizer`. -/
theorem gibbsNormalizer_def {d : ℕ} (U : Euc(d) → ℝ) :
    gibbsNormalizer U = ∫ y : Euc(d), Real.exp (-U y) := by
  unfold gibbsNormalizer; rfl

/-- Normalized Gibbs probability measure $\pi_U(\mathrm{d}x) \propto \exp(-U(x))\,\mathrm{d}x$
via `ProbabilityTheory.lebesgueDensityMeasure`. -/
@[expose]
def gibbsMeasure {d : ℕ} (U : Euc(d) → ℝ) : Measure (Euc(d)) :=
  ProbabilityTheory.lebesgueDensityMeasure (fun y ↦ Real.exp (-U y))

/-- Definitional unfolding of `gibbsMeasure`. -/
theorem gibbsMeasure_def {d : ℕ} (U : Euc(d) → ℝ) :
    gibbsMeasure U = ProbabilityTheory.lebesgueDensityMeasure (fun y ↦ Real.exp (-U y)) := by
  unfold gibbsMeasure; rfl

/-- `gibbsMeasure U` is a probability measure whenever `U` is continuous and $\exp(-U)$ is
integrable. -/
theorem isProbabilityMeasure_gibbsMeasure {d : ℕ} {U : Euc(d) → ℝ} (hU_cont : Continuous U)
    (hU_int : Integrable (fun x ↦ Real.exp (-U x)) volume) :
    IsProbabilityMeasure (gibbsMeasure U) :=
  ProbabilityTheory.isProbabilityMeasure_lebesgueDensityMeasure
    (Real.continuous_exp.comp hU_cont.neg) (fun _ ↦ Real.exp_pos _) hU_int

/-- Strictly positive Gibbs normalizer for continuous `U` with integrable `exp (-U)`. -/
theorem gibbsNormalizer_pos {d : ℕ} {U : Euc(d) → ℝ} (hU_cont : Continuous U)
    (hU_int : Integrable (fun x ↦ Real.exp (-U x)) volume) :
    0 < gibbsNormalizer U :=
  ProbabilityTheory.integral_pos_of_continuous_pos
    (Real.continuous_exp.comp hU_cont.neg) (fun _ ↦ Real.exp_pos _) hU_int

/-- Borel-measurable proximal selector `proxSel G t : Euc(d) → Euc(d)` extracted via
Kuratowski–Ryll-Nardzewski (`MeasureTheory.measurableSelection`) whenever `proxSet G t` has
nonempty, closed values and is Effros measurable (falling back to `TauCeti.proximalMap`
otherwise). -/
def proxSel {d : ℕ} (G : Euc(d) → ℝ) (t : ℝ) : Euc(d) → Euc(d) := by
  classical
  exact if h : (∀ x, (proxSet G t x).Nonempty) ∧ (∀ x, IsClosed (proxSet G t x)) ∧
      IsEffrosMeasurable (proxSet G t) then
    MeasureTheory.measurableSelection h.1 h.2.1 h.2.2
  else
    TauCeti.proximalMap (fun z ↦ (G z : EReal)) (Real.toNNReal t)

/-- When `proxSet G t` is nonempty, closed-valued, and Effros measurable, `proxSel G t` is Borel
measurable and everywhere selects inside `proxSet G t`. -/
theorem measurable_proxSel_and_mem {d : ℕ} {G : Euc(d) → ℝ} {t : ℝ}
    (hne : ∀ x, (proxSet G t x).Nonempty) (hcl : ∀ x, IsClosed (proxSet G t x))
    (hm : IsEffrosMeasurable (proxSet G t)) :
    Measurable (proxSel G t) ∧ ∀ x, proxSel G t x ∈ proxSet G t x := by
  classical
  have hcond : (∀ x, (proxSet G t x).Nonempty) ∧ (∀ x, IsClosed (proxSet G t x)) ∧
      IsEffrosMeasurable (proxSet G t) := ⟨hne, hcl, hm⟩
  rw [proxSel]
  split_ifs
  exact ⟨MeasureTheory.measurable_measurableSelection hne hcl hm,
    MeasureTheory.measurableSelection_mem hne hcl hm⟩

/-- Whenever `proxSet G t x` is a singleton `{p}` (in particular for $0 < t < 1/\rho_G$),
`proxSel G t x = p` regardless of measurable selection branch. -/
theorem proxSel_eq_of_proxSet_eq_singleton {d : ℕ} {G : Euc(d) → ℝ} {t : ℝ} {x p : Euc(d)}
    (hsingle : proxSet G t x = {p}) : proxSel G t x = p := by
  classical
  rw [proxSel]
  split_ifs with h
  · have hmem := MeasureTheory.measurableSelection_mem (Φ := proxSet G t)
      (h_ne := h.1) (h_closed := h.2.1) (h_meas := h.2.2) x
    rwa [hsingle, mem_singleton_iff] at hmem
  · have hmem := TauCeti.proximalMap_mem_of_nonempty (φ := fun z ↦ (G z : EReal))
      (τ := Real.toNNReal t) (x := x) (by rw [← proxSet_def, hsingle]; exact singleton_nonempty p)
    rw [← proxSet_def, hsingle, mem_singleton_iff] at hmem
    exact hmem

/-- **DAZ ULA drift vector field** $x \mapsto \nabla F(x) + \frac{1}{t}(x - \mathrm{prox}_{tG}(x))$
(`eq:ULA_subroutine`, `main.tex:455`), implemented using `proxSel G t`. -/
@[expose]
def dazDrift {d : ℕ} (F G : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) : Euc(d) :=
  gradient F x + t⁻¹ • (x - proxSel G t x)

/-- Definitional unfolding of `dazDrift`. -/
theorem dazDrift_def {d : ℕ} (F G : Euc(d) → ℝ) (t : ℝ) (x : Euc(d)) :
    dazDrift F G t x = gradient F x + t⁻¹ • (x - proxSel G t x) := by
  unfold dazDrift; rfl

/-- **DAZ ULA Markov transition kernel** $R_\tau$ (`eq:ULA_subroutine`, `main.tex:455, 461`),
defined via `ProbabilityTheory.ulaKernel`. -/
@[expose]
def dazKernel {d : ℕ} (F G : Euc(d) → ℝ) (t τ : ℝ) : Kernel (Euc(d)) (Euc(d)) :=
  ProbabilityTheory.ulaKernel (dazDrift F G t) τ

/-- Definitional unfolding of `dazKernel`. -/
theorem dazKernel_def {d : ℕ} (F G : Euc(d) → ℝ) (t τ : ℝ) :
    dazKernel F G t τ = ProbabilityTheory.ulaKernel (dazDrift F G t) τ := by
  unfold dazKernel; rfl

/-- `dazKernel F G t τ` is unconditionally a Markov kernel. -/
instance instIsMarkovKernelDazKernel {d : ℕ} (F G : Euc(d) → ℝ) (t τ : ℝ) :
    ProbabilityTheory.IsMarkovKernel (dazKernel F G t τ) :=
  ProbabilityTheory.isMarkovKernel_ulaKernel (dazDrift F G t) τ

/-- **Annealed diffusion potential at Boltzmann temperature $T > 0$** (`eq:diff_pot`,
`main.tex:994-996`):
$$G_T^t(x) \coloneqq -T \log \left( \frac{1}{(2\pi T t)^{d/2}} \int_{\mathbb{R}^d}
  \exp\left(-\frac{G(y)}{T} - \frac{1}{2Tt}\|x - y\|^2\right)\,\mathrm{d}y \right).$$ -/
@[expose]
def diffusionPotential {d : ℕ} (G : Euc(d) → ℝ) (t T : ℝ) (x : Euc(d)) : ℝ :=
  -T * Real.log (((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹ *
    ∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t)))

/-- Definitional unfolding of `diffusionPotential`. -/
theorem diffusionPotential_def {d : ℕ} (G : Euc(d) → ℝ) (t T : ℝ) (x : Euc(d)) :
    diffusionPotential G t T x =
      -T * Real.log (((2 * Real.pi * T * t) ^ ((d : ℝ) / 2))⁻¹ *
        ∫ y : Euc(d), Real.exp (-G y / T - ‖x - y‖ ^ 2 / (2 * T * t))) := by
  unfold diffusionPotential; rfl

/-- Normalized Gibbs probability measure $\pi_T^t(\mathrm{d}x) \propto \exp(-G_T^t(x))\,\mathrm{d}x$
for the annealed diffusion potential (`prop:zero_temp_TV`, `main.tex:1075`). -/
@[expose]
def diffusionGibbsMeasure {d : ℕ} (G : Euc(d) → ℝ) (t T : ℝ) : Measure (Euc(d)) :=
  gibbsMeasure (diffusionPotential G t T)

/-- Definitional unfolding of `diffusionGibbsMeasure`. -/
theorem diffusionGibbsMeasure_def {d : ℕ} (G : Euc(d) → ℝ) (t T : ℝ) :
    diffusionGibbsMeasure G t T = gibbsMeasure (diffusionPotential G t T) := by
  unfold diffusionGibbsMeasure; rfl

end PotentialAndKernels

end Papers.arxiv_2503_22258
