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

import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone
import TauCeti.Data.EReal.Operations

/-!
# Normalized Traveling Waves, Slope Cutoff, Piecewise Iteration Formula, and Speed Bounds

This module formalizes the first part of Section S.3 ("Traveling wave genotypic profiles") of
`arXiv:2503.21849v2` under standard Lean axioms. Given any compactly supported concave traveling
wave $g$, we establish its mass conservation $\sup g = \gamma$, prove that its support is a
nondegenerate compact interval $[L, R]$ with $g(L) = g(R) = 0$ and $\max g = \gamma$ attained in
$(L, R)$, and construct its normalized translate supported on $[L - R, 0]$. We then introduce the
steepness cutoff `steepCutoff` ($d \in [L, 0)$), prove the slope monotonicity lemma `lem_slope`,
derive the three-branch piecewise formula `cor_formula` for $\Phi_s[g]$, and establish wave-speed
positivity and the exact speed equation `lem_speed_formula`.

## Main declarations

- `Papers.arxiv_2503_21849.iSup_eq_gamma_of_isTravelingWave`: mass conservation and threshold
  attainment for compactly supported concave traveling waves.
- `Papers.arxiv_2503_21849.isNormalizedWave_translate_of_isTravelingWave`: support interval,
  continuity, peak attainment, and normalization of the right-edge translate.
- `Papers.arxiv_2503_21849.g_eq_phiOp_add`,
  `Papers.arxiv_2503_21849.continuousOn_toReal_of_isNormalizedWave`,
  `Papers.arxiv_2503_21849.exists_mem_Ioo_eq_gamma`: fixed-point relation and regularity on
  $[L, 0]$.
- `Papers.arxiv_2503_21849.steepCutoff`, `Papers.arxiv_2503_21849.steepCutoff_mem`,
  `Papers.arxiv_2503_21849.isMaxOn_steepCutoff`: steepness cutoff $d \in [L, 0)$ maximizing
  $z \mapsto g(z) - z$ on $[L, 0]$.
- `Papers.arxiv_2503_21849.lem_slope`: slope monotonicity properties on $(-\infty, 0]$,
  $[d, \infty)$, and $[L, d]$.
- `Papers.arxiv_2503_21849.phiOp_eq_of_gt_zero`,
  `Papers.arxiv_2503_21849.phiOp_eq_of_mem_Icc`,
  `Papers.arxiv_2503_21849.phiOp_eq_of_lt_steepCutoff`,
  `Papers.arxiv_2503_21849.cor_formula`: three-branch formula for $\Phi_s[g]$.
- `Papers.arxiv_2503_21849.phiOp_eq_zero_at_speed`,
  `Papers.arxiv_2503_21849.phenoThreshold_lt_of_lt_one`,
  `Papers.arxiv_2503_21849.phenoThreshold_lt_speed_of_one_lt`,
  `Papers.arxiv_2503_21849.lem_speed_pos`,
  `Papers.arxiv_2503_21849.lem_speed_formula`: speed positivity and closed-form speed relation.

## Source correspondence

Corresponds to `luckyArXiv.tex`, Section S.3 (lines 977–1150):
- `\eqref{eq: rightedge0}`–`\eqref{eqn:travelingWaveV2}`: normalization, continuity, and
  fixed-point equation.
- `\label{lem:slope}`: `lem_slope`.
- `\label{cor:formula}`, `\eqref{eqn:iterate}`: `cor_formula`.
- `\label{lem: speed}`: `lem_speed_pos`, `lem_speed_formula`, `lem_speed`.
-/

public section

namespace Papers.arxiv_2503_21849

open Set

/-! ### 1. Traveling-Wave Support, Normalization, Continuity, and Concavity -/

private lemma ne_bot_of_mem_profileSupport {g : ℝ → EReal} {x : ℝ} (hx : x ∈ profileSupport g) :
    g x ≠ ⊥ := fun hbot ↦ by
  have h0 : (0 : EReal) ≤ g x := mem_profileSupport_iff.1 hx
  rw [hbot] at h0
  exact absurd h0 (not_le.mpr EReal.bot_lt_zero)

private lemma coe_toReal_of_mem_profileSupport {g : ℝ → EReal} (hg : IsConcaveProfile g)
    {x : ℝ} (hx : x ∈ profileSupport g) : ((g x).toReal : EReal) = g x :=
  EReal.coe_toReal (hg.ne_top x) (ne_bot_of_mem_profileSupport hx)

private lemma exists_ne_bot_of_hasCompactSupport {g : ℝ → EReal}
    (hsupp : HasCompactSupportProfile g) : ∃ y₀ : ℝ, g y₀ ≠ ⊥ := by
  obtain ⟨y₀, hy₀⟩ := hsupp.nonempty
  exact ⟨y₀, ne_bot_of_mem_profileSupport hy₀⟩

private lemma concaveOn_toReal_of_subset_profileSupport {g : ℝ → EReal} (hg : IsConcaveProfile g)
    {S : Set ℝ} (hS : S ⊆ profileSupport g) (hconv : Convex ℝ S) :
    ConcaveOn ℝ S (fun x : ℝ ↦ (g x).toReal) := by
  refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hx_ne : g x ≠ ⊥ := ne_bot_of_mem_profileSupport (hS hx)
  have hy_ne : g y ≠ ⊥ := ne_bot_of_mem_profileSupport (hS hy)
  have hcomb := hg.le_comb hx_ne hy_ne ha hb hab
  have hxy_mem : a * x + b * y ∈ profileSupport g :=
    hS (by simpa [smul_eq_mul] using hconv hx hy ha hb hab)
  rw [← coe_toReal_of_mem_profileSupport hg hxy_mem, EReal.coe_le_coe_iff] at hcomb
  exact hcomb

private lemma norm_lt_zero {g : ℝ → EReal} {L : ℝ} (hg : IsNormalizedWave g L) : L < 0 :=
  ((isNormalizedWave_def g L).1 hg).1

private lemma norm_supp_eq {g : ℝ → EReal} {L : ℝ} (hg : IsNormalizedWave g L) :
    profileSupport g = Icc L 0 :=
  ((isNormalizedWave_def g L).1 hg).2.1

private lemma norm_pos_iff {g : ℝ → EReal} {L : ℝ} (hg : IsNormalizedWave g L) (x : ℝ) :
    (0 : EReal) < g x ↔ x ∈ Ioo L 0 :=
  ((isNormalizedWave_def g L).1 hg).2.2.1 x

private lemma norm_eq_bot {g : ℝ → EReal} {L : ℝ} (hg : IsNormalizedWave g L) {x : ℝ}
    (hx : x ∉ Icc L 0) : g x = ⊥ :=
  ((isNormalizedWave_def g L).1 hg).2.2.2 x hx

/-- For a normalized wave `IsNormalizedWave g L`, the profile vanishes at the left edge `L`. -/
theorem isNormalizedWave_left_eq_zero {g : ℝ → EReal} {L : ℝ} (hg : IsNormalizedWave g L) :
    g L = 0 := by
  have hmem : L ∈ profileSupport g := by
    rw [norm_supp_eq hg]
    exact left_mem_Icc.mpr (norm_lt_zero hg).le
  have hge : (0 : EReal) ≤ g L := mem_profileSupport_iff.1 hmem
  have hnot : ¬ (0 : EReal) < g L := by
    rw [norm_pos_iff hg L]
    exact fun h ↦ absurd h.1 (lt_irrefl L)
  exact le_antisymm (not_lt.1 hnot) hge

/-- For a normalized wave `IsNormalizedWave g L`, the profile vanishes at the right edge `0`. -/
theorem isNormalizedWave_right_eq_zero {g : ℝ → EReal} {L : ℝ} (hg : IsNormalizedWave g L) :
    g 0 = 0 := by
  have hmem : (0 : ℝ) ∈ profileSupport g := by
    rw [norm_supp_eq hg]
    exact right_mem_Icc.mpr (norm_lt_zero hg).le
  have hge : (0 : EReal) ≤ g 0 := mem_profileSupport_iff.1 hmem
  have hnot : ¬ (0 : EReal) < g 0 := by
    rw [norm_pos_iff hg 0]
    exact fun h ↦ absurd h.2 (lt_irrefl 0)
  exact le_antisymm (not_lt.1 hnot) hge

/-- Mass conservation and threshold attainment for compactly supported concave traveling waves. -/
theorem iSup_eq_gamma_of_isTravelingWave {γ μ v : ℝ} (hγ0 : 0 < γ) (_hγ1 : γ < 1) (hμ : 0 < μ)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_supp : HasCompactSupportProfile g)
    (hg_tw : IsTravelingWave γ μ g v) :
    ⨆ x : ℝ, g x = (γ : EReal) ∧ (∀ x : ℝ, g x ≤ (γ : EReal)) ∧
      phenoBar γ μ g (phenoThreshold γ μ g) = (γ : EReal) := by
  obtain ⟨M, _, hM⟩ := hg_conc.exists_bddAbove_of_hasCompactSupport hg_supp
  have hbdd : ∃ N : ℝ, ∀ y : ℝ, g y ≤ (N : EReal) := ⟨M, hM⟩
  have hstep_sup : ⨆ x : ℝ, genoStep γ μ (phenoThreshold γ μ g) g x = (γ : EReal) :=
    iSup_genoStep_phenoThreshold_eq_gamma hγ0 hμ.le hbdd hg_tw.hasValidThreshold_zero
  have hsup : ⨆ x : ℝ, g x = (γ : EReal) := by
    have hshift : ⨆ x : ℝ, g (x - v) = ⨆ x : ℝ, g x :=
      (Equiv.subRight v).iSup_comp (g := g)
    rw [← hshift]
    simpa only [hg_tw.one_step] using hstep_sup
  refine ⟨hsup, fun x ↦ hsup ▸ le_iSup g x, ?_⟩
  exact phenoBar_eq_gamma_of_hasValidThreshold hγ0.le hμ.le hbdd hg_tw.hasValidThreshold_zero

/-- Fixed-point relation `g x = piProj (phiOp γ μ s g (x + v))` everywhere and
`g x = phiOp γ μ s g (x + v)` on `[L, 0]` for a normalized traveling wave. -/
theorem g_eq_phiOp_add {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) :
    (∀ x : ℝ, g x = piProj (phiOp γ μ (phenoThreshold γ μ g) g (x + v))) ∧
      (∀ x ∈ Icc L 0, g x = phiOp γ μ (phenoThreshold γ μ g) g (x + v)) := by
  have hall : ∀ x : ℝ, g x = piProj (phiOp γ μ (phenoThreshold γ μ g) g (x + v)) := by
    intro x
    have h1 := hg_tw.one_step (x + v)
    rw [genoStep_def, add_sub_cancel_right] at h1
    exact h1.symm
  refine ⟨hall, fun x hx ↦ ?_⟩
  have h0g : (0 : EReal) ≤ g x := mem_profileSupport_iff.1 ((norm_supp_eq hg_norm).symm ▸ hx)
  rw [hall x] at h0g ⊢
  exact piProj_of_nonneg (zero_le_piProj_iff.1 h0g)

/-- Continuity of `x ↦ (g x).toReal` on `[L, 0]` for a normalized concave traveling wave. -/
theorem continuousOn_toReal_of_isNormalizedWave {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    ContinuousOn (fun x : ℝ ↦ (g x).toReal) (Icc L 0) := by
  have hsupp := hg_norm.hasCompactSupport
  have hbot := exists_ne_bot_of_hasCompactSupport hsupp
  obtain ⟨M, _, hM⟩ := hg_conc.exists_bddAbove_of_hasCompactSupport hsupp
  have hcont : Continuous (fun x : ℝ ↦ (phiOp γ μ (phenoThreshold γ μ g) g (x + v)).toReal) :=
    (continuous_toReal_phiOp hbot ⟨M, hM⟩).comp (continuous_id.add continuous_const)
  have h_eq := (g_eq_phiOp_add hg_norm hg_tw).2
  refine hcont.continuousOn.congr fun x hx ↦ ?_
  rw [h_eq x hx]

/-- Peak attainment: a normalized concave traveling wave attains its supremum `γ` at an interior
point `m ∈ (L, 0)`. -/
theorem exists_mem_Ioo_eq_gamma {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    ∃ m ∈ Ioo L 0, g m = (γ : EReal) := by
  have hsupp := hg_norm.hasCompactSupport
  obtain ⟨hsup, hle_gamma, _⟩ :=
    iSup_eq_gamma_of_isTravelingWave hγ0 hγ1 hμ hg_conc hsupp hg_tw
  have hcont := continuousOn_toReal_of_isNormalizedWave hg_conc hg_norm hg_tw
  obtain ⟨m, hm_mem, hm_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (norm_lt_zero hg_norm).le) hcont
  have hm_supp : m ∈ profileSupport g := (norm_supp_eq hg_norm).symm ▸ hm_mem
  have h_all_le : ∀ x : ℝ, g x ≤ g m := by
    intro x
    by_cases hx : x ∈ profileSupport g
    · have hx_mem : x ∈ Icc L 0 := norm_supp_eq hg_norm ▸ hx
      rw [← coe_toReal_of_mem_profileSupport hg_conc hx,
        ← coe_toReal_of_mem_profileSupport hg_conc hm_supp, EReal.coe_le_coe_iff]
      exact hm_max hx_mem
    · rw [hsupp.eq_bot_of_notMem hx]
      exact bot_le
  have hsup_le : (γ : EReal) ≤ g m := by
    rw [← hsup]
    exact iSup_le h_all_le
  have hgm : g m = (γ : EReal) := le_antisymm (hle_gamma m) hsup_le
  have hm_ne_L : m ≠ L := by
    intro h
    rw [h, isNormalizedWave_left_eq_zero hg_norm] at hgm
    have : (0 : ℝ) = γ := EReal.coe_eq_coe_iff.1 hgm
    linarith
  have hm_ne_zero : m ≠ 0 := by
    intro h
    rw [h, isNormalizedWave_right_eq_zero hg_norm] at hgm
    have : (0 : ℝ) = γ := EReal.coe_eq_coe_iff.1 hgm
    linarith
  exact ⟨m, ⟨lt_of_le_of_ne hm_mem.1 hm_ne_L.symm, lt_of_le_of_ne hm_mem.2 hm_ne_zero⟩, hgm⟩

/-- Support characterization, continuity, peak attainment, and normalization of the right-edge
translate `x ↦ g (x + R)` for any compactly supported concave traveling wave. -/
theorem isNormalizedWave_translate_of_isTravelingWave {γ μ v : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ : 0 < μ)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_supp : HasCompactSupportProfile g) (hg_tw : IsTravelingWave γ μ g v) :
    let L := sInf (profileSupport g)
    let R := sSup (profileSupport g)
    L < R ∧ profileSupport g = Icc L R ∧
      (∀ x : ℝ, (0 : EReal) < g x ↔ x ∈ Ioo L R) ∧ g L = 0 ∧ g R = 0 ∧
      ContinuousOn (fun x : ℝ ↦ (g x).toReal) (Icc L R) ∧
      (∃ m ∈ Ioo L R, g m = (γ : EReal)) ∧
      IsConcaveProfile (fun x ↦ g (x + R)) ∧
      IsNormalizedWave (fun x ↦ g (x + R)) (L - R) ∧
      IsTravelingWave γ μ (fun x ↦ g (x + R)) v ∧
      sSup {x : ℝ | (0 : EReal) < g (x + R)} = 0 ∧
      sInf {x : ℝ | (0 : EReal) < g (x + R)} = L - R := by
  dsimp only
  set L : ℝ := sInf (profileSupport g)
  set R : ℝ := sSup (profileSupport g)
  obtain ⟨hsup, hle_gamma, _⟩ :=
    iSup_eq_gamma_of_isTravelingWave hγ0 hγ1 hμ hg_conc hg_supp hg_tw
  have hbot := exists_ne_bot_of_hasCompactSupport hg_supp
  obtain ⟨M, _, hM⟩ := hg_conc.exists_bddAbove_of_hasCompactSupport hg_supp
  have hbdd : ∃ N : ℝ, ∀ y : ℝ, g y ≤ (N : EReal) := ⟨M, hM⟩
  let s : ℝ := phenoThreshold γ μ g
  let f : ℝ → ℝ := fun x ↦ (phiOp γ μ s g (x + v)).toReal
  have hf_fin : ∀ x : ℝ, (f x : EReal) = phiOp γ μ s g (x + v) := fun x ↦
    EReal.coe_toReal (phiOp_ne_top hbdd (x + v)) (phiOp_ne_bot hbot (x + v))
  have hf_cont : Continuous f :=
    (continuous_toReal_phiOp hbot hbdd).comp (continuous_id.add continuous_const)
  have hg_pi : ∀ x : ℝ, g x = piProj (f x : EReal) := by
    intro x
    have h1 := hg_tw.one_step (x + v)
    rw [genoStep_def, add_sub_cancel_right] at h1
    rw [← h1, hf_fin x]
  have hmem_iff : ∀ x : ℝ, x ∈ profileSupport g ↔ 0 ≤ f x := by
    intro x
    rw [mem_profileSupport_iff, hg_pi x, zero_le_piProj_iff, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
  have htoReal_eq : ∀ x ∈ profileSupport g, (g x).toReal = f x := by
    intro x hx
    rw [hg_pi x, piProj_coe_of_nonneg ((hmem_iff x).1 hx), EReal.toReal_coe]
  have hL_mem : L ∈ profileSupport g :=
    hg_supp.isCompact.isClosed.csInf_mem hg_supp.nonempty hg_supp.isCompact.bddBelow
  have hR_mem : R ∈ profileSupport g :=
    hg_supp.isCompact.isClosed.csSup_mem hg_supp.nonempty hg_supp.isCompact.bddAbove
  have hL_le : ∀ x ∈ profileSupport g, L ≤ x := fun x hx ↦
    csInf_le hg_supp.isCompact.bddBelow hx
  have hle_R : ∀ x ∈ profileSupport g, x ≤ R := fun x hx ↦
    le_csSup hg_supp.isCompact.bddAbove hx
  have hsupp_eq : profileSupport g = Icc L R := by
    refine Subset.antisymm (fun x hx ↦ ⟨hL_le x hx, hle_R x hx⟩) (fun x hx ↦ ?_)
    rcases eq_or_lt_of_le (hL_le R hR_mem) with hLR | hLR
    · have : x = L := le_antisymm (hLR ▸ hx.2) hx.1
      rwa [this]
    · set a : ℝ := (R - x) / (R - L)
      set b : ℝ := (x - L) / (R - L)
      have hden : 0 < R - L := sub_pos.2 hLR
      have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hx.2) hden.le
      have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 hx.1) hden.le
      have hab : a + b = 1 := by
        dsimp [a, b]
        field_simp [hden.ne']
        ring
      have hcomb : a • L + b • R = x := by
        simp only [smul_eq_mul, a, b]
        field_simp [hden.ne']
        ring
      rw [← hcomb]
      exact hg_conc.convex_profileSupport hL_mem hR_mem ha hb hab
  have hfL : f L = 0 := by
    have h0L : 0 ≤ f L := (hmem_iff L).1 hL_mem
    refine le_antisymm ?_ h0L
    by_contra hlt
    have hpos : 0 < f L := not_le.1 hlt
    have hev : ∀ᶠ y in nhds L, 0 < f y := hf_cont.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 hev
    have hy_mem : L - δ / 2 ∈ profileSupport g := by
      rw [hmem_iff]
      refine (hδ ?_).le
      rw [Real.dist_eq]
      have : |(L - δ / 2) - L| = δ / 2 := by
        rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ0)]
      linarith
    have hle := hL_le (L - δ / 2) hy_mem
    linarith
  have hfR : f R = 0 := by
    have h0R : 0 ≤ f R := (hmem_iff R).1 hR_mem
    refine le_antisymm ?_ h0R
    by_contra hlt
    have hpos : 0 < f R := not_le.1 hlt
    have hev : ∀ᶠ y in nhds R, 0 < f y := hf_cont.continuousAt.eventually (lt_mem_nhds hpos)
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.1 hev
    have hy_mem : R + δ / 2 ∈ profileSupport g := by
      rw [hmem_iff]
      refine (hδ ?_).le
      rw [Real.dist_eq]
      have : |(R + δ / 2) - R| = δ / 2 := by
        rw [add_sub_cancel_left, abs_of_pos (half_pos hδ0)]
      linarith
    have hle := hle_R (R + δ / 2) hy_mem
    linarith
  have hgL : g L = 0 := by rw [hg_pi L, hfL]; simp
  have hgR : g R = 0 := by rw [hg_pi R, hfR]; simp
  obtain ⟨m, hm_supp, hm_max⟩ :=
    hg_supp.isCompact.exists_isMaxOn hg_supp.nonempty hf_cont.continuousOn
  have hm_eq_gamma : f m = γ := by
    have hle : f m ≤ γ := by
      have hm_le := hle_gamma m
      rw [← coe_toReal_of_mem_profileSupport hg_conc hm_supp, htoReal_eq m hm_supp,
        EReal.coe_le_coe_iff] at hm_le
      exact hm_le
    have hge : γ ≤ f m := by
      have h_all : ∀ x : ℝ, g x ≤ (f m : EReal) := by
        intro x
        by_cases hx : x ∈ profileSupport g
        · rw [← coe_toReal_of_mem_profileSupport hg_conc hx, htoReal_eq x hx,
            EReal.coe_le_coe_iff]
          exact hm_max hx
        · rw [hg_supp.eq_bot_of_notMem hx]
          exact bot_le
      have hsup_le : (γ : EReal) ≤ (f m : EReal) := hsup ▸ iSup_le h_all
      exact EReal.coe_le_coe_iff.1 hsup_le
    exact le_antisymm hle hge
  have hm_mem_Icc : m ∈ Icc L R := hsupp_eq ▸ hm_supp
  have hm_ne_L : m ≠ L := by
    intro h
    rw [h, hfL] at hm_eq_gamma
    linarith
  have hm_ne_R : m ≠ R := by
    intro h
    rw [h, hfR] at hm_eq_gamma
    linarith
  have hm_Ioo : m ∈ Ioo L R :=
    ⟨lt_of_le_of_ne hm_mem_Icc.1 hm_ne_L.symm, lt_of_le_of_ne hm_mem_Icc.2 hm_ne_R⟩
  have hLR : L < R := hm_Ioo.1.trans hm_Ioo.2
  have hgm : g m = (γ : EReal) := by
    rw [← coe_toReal_of_mem_profileSupport hg_conc hm_supp, htoReal_eq m hm_supp, hm_eq_gamma]
  have hpos_iff : ∀ x : ℝ, (0 : EReal) < g x ↔ x ∈ Ioo L R := by
    intro x
    constructor
    · intro hx
      have hx_supp : x ∈ profileSupport g := mem_profileSupport_iff.2 hx.le
      have hx_Icc : x ∈ Icc L R := hsupp_eq ▸ hx_supp
      have hxL : x ≠ L := fun h ↦ by rw [h, hgL] at hx; exact lt_irrefl _ hx
      have hxR : x ≠ R := fun h ↦ by rw [h, hgR] at hx; exact lt_irrefl _ hx
      exact ⟨lt_of_le_of_ne hx_Icc.1 hxL.symm, lt_of_le_of_ne hx_Icc.2 hxR⟩
    · intro hx
      have hconc_Icc : ConcaveOn ℝ (Icc L R) f := by
        have hconc_g := concaveOn_toReal_of_subset_profileSupport hg_conc
          (hsupp_eq ▸ Subset.rfl) (convex_Icc L R)
        refine ⟨convex_Icc L R, fun u hu v hv a b ha hb hab ↦ ?_⟩
        have h1 := hconc_g.2 hu hv ha hb hab
        simp only [smul_eq_mul] at h1 ⊢
        have hu_supp : u ∈ profileSupport g := hsupp_eq ▸ hu
        have hv_supp : v ∈ profileSupport g := hsupp_eq ▸ hv
        have huv_supp : a * u + b * v ∈ profileSupport g :=
          hsupp_eq ▸ (convex_Icc L R hu hv ha hb hab)
        rwa [htoReal_eq u hu_supp, htoReal_eq v hv_supp, htoReal_eq _ huv_supp] at h1
      have hfx_pos : 0 < f x := by
        rcases lt_trichotomy x m with hxm | rfl | hmx
        · set a : ℝ := (m - x) / (m - L)
          set b : ℝ := (x - L) / (m - L)
          have hden : 0 < m - L := sub_pos.2 hm_Ioo.1
          have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hxm.le) hden.le
          have hb : 0 < b := div_pos (sub_pos.2 hx.1) hden
          have hab : a + b = 1 := by
            dsimp [a, b]
            field_simp [hden.ne']
            ring
          have hcomb : a * L + b * m = x := by
            dsimp [a, b]
            field_simp [hden.ne']
            ring
          have hc := hconc_Icc.2 (left_mem_Icc.mpr hLR.le) hm_mem_Icc ha hb.le hab
          simp only [smul_eq_mul] at hc
          rw [hcomb, hfL, hm_eq_gamma, mul_zero, zero_add] at hc
          exact (mul_pos hb hγ0).trans_le hc
        · rw [hm_eq_gamma]
          exact hγ0
        · set a : ℝ := (R - x) / (R - m)
          set b : ℝ := (x - m) / (R - m)
          have hden : 0 < R - m := sub_pos.2 hm_Ioo.2
          have ha : 0 < a := div_pos (sub_pos.2 hx.2) hden
          have hb : 0 ≤ b := div_nonneg (sub_nonneg.2 hmx.le) hden.le
          have hab : a + b = 1 := by
            dsimp [a, b]
            field_simp [hden.ne']
            ring
          have hcomb : a * m + b * R = x := by
            dsimp [a, b]
            field_simp [hden.ne']
            ring
          have hc := hconc_Icc.2 hm_mem_Icc (right_mem_Icc.mpr hLR.le) ha.le hb hab
          simp only [smul_eq_mul] at hc
          rw [hcomb, hm_eq_gamma, hfR, mul_zero, add_zero] at hc
          exact (mul_pos ha hγ0).trans_le hc
      rw [hg_pi x, lt_piProj_iff_of_nonneg le_rfl, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact hfx_pos
  have hcont_g : ContinuousOn (fun x : ℝ ↦ (g x).toReal) (Icc L R) := by
    refine hf_cont.continuousOn.congr fun x hx ↦ ?_
    exact htoReal_eq x (hsupp_eq ▸ hx)
  have hshift_eq : (fun x : ℝ ↦ g (x + R)) = fun x : ℝ ↦ g (x - (-R)) := by
    ext x
    rw [sub_neg_eq_add]
  have hconc' : IsConcaveProfile (fun x ↦ g (x + R)) := by
    rw [hshift_eq]
    exact hg_conc.comp_sub (-R)
  have hnorm' : IsNormalizedWave (fun x ↦ g (x + R)) (L - R) := by
    rw [isNormalizedWave_def]
    refine ⟨sub_neg.2 hLR, ?_, ?_, ?_⟩
    · ext x
      rw [mem_profileSupport_iff]
      have hx_mem : (0 : EReal) ≤ g (x + R) ↔ x + R ∈ profileSupport g :=
        mem_profileSupport_iff.symm
      rw [hx_mem, hsupp_eq, mem_Icc, mem_Icc]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · intro x
      rw [hpos_iff (x + R), mem_Ioo, mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    · intro x hx
      apply hg_supp.eq_bot_of_notMem
      rw [hsupp_eq, mem_Icc]
      intro h
      exact hx ⟨by linarith, by linarith⟩
  have htw' : IsTravelingWave γ μ (fun x ↦ g (x + R)) v := by
    rw [hshift_eq]
    have hval0 := hg_tw.hasValidThreshold_zero
    have hval' : HasValidThreshold γ μ (fun y ↦ g (y - (-R)))
        (phenoThreshold γ μ (fun y ↦ g (y - (-R)))) := by
      rw [phenoThreshold_comp_sub hval0 (-R)]
      exact (hasValidThreshold_comp_sub_iff γ μ (phenoThreshold γ μ g) (-R) g).2 hval0
    refine isTravelingWave_of_one_step hval' fun x ↦ ?_
    rw [phenoThreshold_comp_sub hval0 (-R), genoStep_comp_sub, hg_tw.one_step (x - (-R))]
    congr 1
    ring
  have hset' : {x : ℝ | (0 : EReal) < g (x + R)} = Ioo (L - R) 0 := by
    ext x
    exact norm_pos_iff hnorm' x
  have hLR0 : L - R < 0 := sub_neg.2 hLR
  refine ⟨hLR, hsupp_eq, hpos_iff, hgL, hgR, hcont_g, ⟨m, hm_Ioo, hgm⟩, hconc', hnorm', htw',
    ?_, ?_⟩
  · rw [hset', csSup_Ioo hLR0]
  · rw [hset']
    exact (isGLB_Ioo hLR0).csInf_eq (nonempty_Ioo.2 hLR0)

/-! ### 2. Steepness Cutoff `d` and Slope Monotonicity (`lem:slope`) -/

/-- The steepness cutoff $d \in [L, 0)$, defined as the leftmost maximizer of
$z \mapsto g(z) - z$ on $[L, 0]$. -/
noncomputable def steepCutoff (g : ℝ → EReal) (L : ℝ) : ℝ :=
  sInf {y : ℝ | y ∈ Icc L 0 ∧ IsMaxOn (fun z : ℝ ↦ (g z).toReal - z) (Icc L 0) y}

/-- Definitional expansion of `steepCutoff`. -/
theorem steepCutoff_def (g : ℝ → EReal) (L : ℝ) :
    steepCutoff g L =
      sInf {y : ℝ | y ∈ Icc L 0 ∧ IsMaxOn (fun z : ℝ ↦ (g z).toReal - z) (Icc L 0) y} := by
  rfl

private noncomputable def tiltedDiff (g : ℝ → EReal) (z : ℝ) : ℝ :=
  (g z).toReal - z

private lemma continuousOn_tiltedDiff {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    ContinuousOn (tiltedDiff g) (Icc L 0) :=
  (continuousOn_toReal_of_isNormalizedWave hg_conc hg_norm hg_tw).sub continuousOn_id

private lemma concaveOn_tiltedDiff {g : ℝ → EReal} {L : ℝ}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L) :
    ConcaveOn ℝ (Icc L 0) (tiltedDiff g) := by
  have hconc_g := concaveOn_toReal_of_subset_profileSupport hg_conc
    ((norm_supp_eq hg_norm).symm ▸ Subset.rfl) (convex_Icc L 0)
  refine ⟨convex_Icc L 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hc := hconc_g.2 hx hy ha hb hab
  simp only [tiltedDiff, smul_eq_mul] at hc ⊢
  linarith

private lemma steepCutoff_aux {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    (steepCutoff g L ∈ Icc L 0 ∧ steepCutoff g L < 0) ∧
      IsMaxOn (fun z : ℝ ↦ (g z).toReal - z) (Icc L 0) (steepCutoff g L) := by
  let h : ℝ → ℝ := tiltedDiff g
  let M : Set ℝ := {y : ℝ | y ∈ Icc L 0 ∧ IsMaxOn h (Icc L 0) y}
  have hcont : ContinuousOn h (Icc L 0) := continuousOn_tiltedDiff hg_conc hg_norm hg_tw
  have hne_Icc : (Icc L 0).Nonempty := nonempty_Icc.mpr (norm_lt_zero hg_norm).le
  obtain ⟨m₀, hm₀_mem, hm₀_max⟩ := isCompact_Icc.exists_isMaxOn hne_Icc hcont
  have hM_ne : M.Nonempty := ⟨m₀, hm₀_mem, hm₀_max⟩
  have hM_eq : M = {y : ℝ | y ∈ Icc L 0 ∧ h m₀ ≤ h y} := by
    ext y
    simp only [M, mem_ofPred_eq, and_congr_right_iff]
    intro hy
    constructor
    · intro hy_max
      exact hy_max hm₀_mem
    · intro hle z hz
      exact (hm₀_max hz).trans hle
  have hM_closed : IsClosed M := by
    rw [hM_eq]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hM_bdd : BddBelow M := bddBelow_Icc.mono (fun _ hx ↦ hx.1)
  have hd_mem_M : steepCutoff g L ∈ M := by
    rw [steepCutoff_def]
    exact hM_closed.csInf_mem hM_ne hM_bdd
  have hd_Icc : steepCutoff g L ∈ Icc L 0 := hd_mem_M.1
  have hd_max : IsMaxOn h (Icc L 0) (steepCutoff g L) := hd_mem_M.2
  have hd_ne_zero : steepCutoff g L ≠ 0 := by
    intro h0
    have h0_max : IsMaxOn h (Icc L 0) 0 := h0 ▸ hd_max
    have hL_le : h L ≤ h 0 := h0_max (left_mem_Icc.mpr (norm_lt_zero hg_norm).le)
    have hgL : g L = 0 := isNormalizedWave_left_eq_zero hg_norm
    have hg0 : g 0 = 0 := isNormalizedWave_right_eq_zero hg_norm
    have hL_val : h L = -L := by
      simp [h, tiltedDiff, hgL]
    have h0_val : h 0 = 0 := by
      simp [h, tiltedDiff, hg0]
    rw [hL_val, h0_val] at hL_le
    linarith [norm_lt_zero hg_norm]
  exact ⟨⟨hd_Icc, lt_of_le_of_ne hd_Icc.2 hd_ne_zero⟩, hd_max⟩

/-- Membership and strict negativity of the steepness cutoff: `steepCutoff g L ∈ [L, 0)` (in
particular `steepCutoff g L < 0`). -/
theorem steepCutoff_mem {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    steepCutoff g L ∈ Icc L 0 ∧ steepCutoff g L < 0 :=
  (steepCutoff_aux hg_conc hg_norm hg_tw).1

/-- Maximality of `steepCutoff g L` for `z ↦ (g z).toReal - z` on `[L, 0]`. -/
theorem isMaxOn_steepCutoff {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    IsMaxOn (fun z : ℝ ↦ (g z).toReal - z) (Icc L 0) (steepCutoff g L) :=
  (steepCutoff_aux hg_conc hg_norm hg_tw).2

/-- `lem:slope` (part 1a): `y ↦ g y + (y : EReal)` is monotone non-decreasing on `(-∞, 0]`. -/
theorem lem_slope_add_monotoneOn {γ μ v L : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) :
    MonotoneOn (fun y : ℝ ↦ g y + (y : EReal)) (Iic 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  dsimp only
  by_cases hy₁_mem : y₁ ∈ Icc L 0
  · have hy₂_mem : y₂ ∈ Icc L 0 := ⟨hy₁_mem.1.trans hy, hy₂⟩
    have h_eq := (g_eq_phiOp_add hg_norm hg_tw).2
    rw [h_eq y₁ hy₁_mem, h_eq y₂ hy₂_mem]
    have hlam := lem_lambda g γ hμ (phenoThreshold γ μ g) (by linarith : y₁ + v ≤ y₂ + v)
    rw [← EReal.add_le_add_iff_coe_right v]
    simpa only [EReal.coe_add, add_assoc] using hlam
  · have hg₁ : g y₁ = ⊥ := norm_eq_bot hg_norm hy₁_mem
    rw [hg₁, EReal.bot_add]
    exact bot_le

/-- `lem:slope` (part 1b): `y ↦ (g y).toReal + y` is monotone non-decreasing on `[L, 0]`. -/
theorem lem_slope_toReal_add_monotoneOn {γ μ v L : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    MonotoneOn (fun y : ℝ ↦ (g y).toReal + y) (Icc L 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  dsimp only
  have hmono := lem_slope_add_monotoneOn hμ hg_norm hg_tw hy₁.2 hy₂.2 hy
  dsimp only at hmono
  have h1 : ((g y₁).toReal : EReal) = g y₁ :=
    coe_toReal_of_mem_profileSupport hg_conc ((norm_supp_eq hg_norm).symm ▸ hy₁)
  have h2 : ((g y₂).toReal : EReal) = g y₂ :=
    coe_toReal_of_mem_profileSupport hg_conc ((norm_supp_eq hg_norm).symm ▸ hy₂)
  rw [← h1, ← h2, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hmono
  exact hmono

/-- `lem:slope` (part 2b): `y ↦ (g y).toReal - y` is antitone on `[d, 0]`. -/
theorem lem_slope_toReal_sub_antitoneOn {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    AntitoneOn (fun y : ℝ ↦ (g y).toReal - y) (Icc (steepCutoff g L) 0) := by
  set d : ℝ := steepCutoff g L
  obtain ⟨⟨hd_Icc, _⟩, hd_max⟩ := steepCutoff_aux hg_conc hg_norm hg_tw
  have hconc := concaveOn_tiltedDiff hg_conc hg_norm
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  rcases eq_or_lt_of_le hx.1 with rfl | hdx
  · exact hd_max ⟨hd_Icc.1.trans hy.1, hy.2⟩
  · have hy_Icc : y ∈ Icc L 0 := ⟨hd_Icc.1.trans hy.1, hy.2⟩
    have hslope := hconc.slope_anti_adjacent hd_Icc hy_Icc hdx hlt
    have hxd : 0 < x - d := sub_pos.2 hdx
    have hyx : 0 < y - x := sub_pos.2 hlt
    have hmax_x : tiltedDiff g x ≤ tiltedDiff g d :=
      hd_max ⟨hd_Icc.1.trans hx.1, hx.2⟩
    have h_nonpos : (tiltedDiff g x - tiltedDiff g d) / (x - d) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hmax_x) hxd.le
    have h_div : (tiltedDiff g y - tiltedDiff g x) / (y - x) ≤ 0 := hslope.trans h_nonpos
    have h_sub : tiltedDiff g y - tiltedDiff g x ≤ 0 :=
      (div_nonpos_iff.1 h_div).elim (fun h ↦ absurd h.2 (not_le.2 hyx)) (fun h ↦ h.1)
    exact sub_nonpos.1 h_sub

/-- `lem:slope` (part 2a): `y ↦ g y - (y : EReal)` is antitone on `[d, ∞)`. -/
theorem lem_slope_sub_antitoneOn {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    AntitoneOn (fun y : ℝ ↦ g y - (y : EReal)) (Ici (steepCutoff g L)) := by
  set d : ℝ := steepCutoff g L
  obtain ⟨⟨hd_Icc, _⟩, _⟩ := steepCutoff_aux hg_conc hg_norm hg_tw
  have hanti := lem_slope_toReal_sub_antitoneOn hg_conc hg_norm hg_tw
  intro x hx y hy hxy
  dsimp only
  by_cases hy0 : y ≤ 0
  · have hx_Icc : x ∈ Icc d 0 := ⟨hx, hxy.trans hy0⟩
    have hy_Icc : y ∈ Icc d 0 := ⟨hy, hy0⟩
    have hx_supp : x ∈ profileSupport g :=
      (norm_supp_eq hg_norm).symm ▸ ⟨hd_Icc.1.trans hx, hx_Icc.2⟩
    have hy_supp : y ∈ profileSupport g :=
      (norm_supp_eq hg_norm).symm ▸ ⟨hd_Icc.1.trans hy, hy0⟩
    have hle := hanti hx_Icc hy_Icc hxy
    dsimp only at hle
    rw [← coe_toReal_of_mem_profileSupport hg_conc hx_supp,
      ← coe_toReal_of_mem_profileSupport hg_conc hy_supp,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    exact hle
  · have hy_not : y ∉ Icc L 0 := fun h ↦ hy0 h.2
    rw [norm_eq_bot hg_norm hy_not, EReal.bot_sub]
    exact bot_le

/-- `lem:slope` (part 3a): `y ↦ (g y).toReal - y` is strictly monotone on `[L, d]`. -/
theorem lem_slope_toReal_sub_strictMonoOn {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    StrictMonoOn (fun y : ℝ ↦ (g y).toReal - y) (Icc L (steepCutoff g L)) := by
  set d : ℝ := steepCutoff g L
  obtain ⟨⟨hd_Icc, _⟩, hd_max⟩ := steepCutoff_aux hg_conc hg_norm hg_tw
  have hconc := concaveOn_tiltedDiff hg_conc hg_norm
  intro x hx y hy hxy
  dsimp only
  have hxd : x < d := hxy.trans_le hy.2
  have hx_Icc : x ∈ Icc L 0 := ⟨hx.1, hx.2.trans hd_Icc.2⟩
  have hx_not_max : ¬ IsMaxOn (tiltedDiff g) (Icc L 0) x := by
    intro hx_max
    have hx_in_set : x ∈ {z : ℝ | z ∈ Icc L 0 ∧ IsMaxOn (tiltedDiff g) (Icc L 0) z} :=
      ⟨hx_Icc, hx_max⟩
    have hd_le_x : d ≤ x :=
      csInf_le (bddBelow_Icc.mono (fun _ hz ↦ hz.1)) hx_in_set
    linarith
  have hlt_hd : tiltedDiff g x < tiltedDiff g d := by
    by_contra hle
    exact hx_not_max (fun z hz ↦ (hd_max hz).trans (not_lt.1 hle))
  set a : ℝ := (d - y) / (d - x)
  set b : ℝ := (y - x) / (d - x)
  have hden : 0 < d - x := sub_pos.2 hxd
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.2 hy.2) hden.le
  have hb : 0 < b := div_pos (sub_pos.2 hxy) hden
  have hab : a + b = 1 := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hcomb : a * x + b * d = y := by
    dsimp [a, b]
    field_simp [hden.ne']
    ring
  have hc := hconc.2 hx_Icc hd_Icc ha hb.le hab
  simp only [smul_eq_mul] at hc
  rw [hcomb] at hc
  change a * tiltedDiff g x + b * tiltedDiff g d ≤ tiltedDiff g y at hc
  calc
    tiltedDiff g x = (a + b) * tiltedDiff g x := by rw [hab, one_mul]
    _ = a * tiltedDiff g x + b * tiltedDiff g x := by ring
    _ < a * tiltedDiff g x + b * tiltedDiff g d := by gcongr
    _ ≤ tiltedDiff g y := hc

/-- `lem:slope` (part 3b): `y ↦ g y - (y : EReal)` is strictly monotone on `[L, d]`. -/
theorem lem_slope_sub_strictMonoOn {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    StrictMonoOn (fun y : ℝ ↦ g y - (y : EReal)) (Icc L (steepCutoff g L)) := by
  set d : ℝ := steepCutoff g L
  obtain ⟨⟨hd_Icc, _⟩, _⟩ := steepCutoff_aux hg_conc hg_norm hg_tw
  have hmono := lem_slope_toReal_sub_strictMonoOn hg_conc hg_norm hg_tw
  intro x hx y hy hxy
  dsimp only
  have hx_supp : x ∈ profileSupport g := (norm_supp_eq hg_norm).symm ▸ ⟨hx.1, hx.2.trans hd_Icc.2⟩
  have hy_supp : y ∈ profileSupport g := (norm_supp_eq hg_norm).symm ▸ ⟨hy.1, hy.2.trans hd_Icc.2⟩
  rw [← coe_toReal_of_mem_profileSupport hg_conc hx_supp,
    ← coe_toReal_of_mem_profileSupport hg_conc hy_supp,
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
  exact hmono hx hy hxy

/-- `lem:slope`: combined slope monotonicity properties for a normalized concave traveling
wave. -/
theorem lem_slope {γ μ v L : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    MonotoneOn (fun y : ℝ ↦ g y + (y : EReal)) (Iic 0) ∧
      MonotoneOn (fun y : ℝ ↦ (g y).toReal + y) (Icc L 0) ∧
      AntitoneOn (fun y : ℝ ↦ g y - (y : EReal)) (Ici (steepCutoff g L)) ∧
      AntitoneOn (fun y : ℝ ↦ (g y).toReal - y) (Icc (steepCutoff g L) 0) ∧
      StrictMonoOn (fun y : ℝ ↦ (g y).toReal - y) (Icc L (steepCutoff g L)) ∧
      StrictMonoOn (fun y : ℝ ↦ g y - (y : EReal)) (Icc L (steepCutoff g L)) :=
  ⟨lem_slope_add_monotoneOn hμ hg_norm hg_tw,
    lem_slope_toReal_add_monotoneOn hμ hg_conc hg_norm hg_tw,
    lem_slope_sub_antitoneOn hg_conc hg_norm hg_tw,
    lem_slope_toReal_sub_antitoneOn hg_conc hg_norm hg_tw,
    lem_slope_toReal_sub_strictMonoOn hg_conc hg_norm hg_tw,
    lem_slope_sub_strictMonoOn hg_conc hg_norm hg_tw⟩

/-! ### 3. Three-Branch Piecewise Iteration Formula (`cor:formula`) -/

/-- `cor:formula` (branch `x > 0`): $\Phi_s[g](x) = 1 - \gamma - x - \mu (s - x)_+$. -/
theorem phiOp_eq_of_gt_zero {γ μ v L : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v)
    {x : ℝ} (hx : 0 < x) :
    let s := phenoThreshold γ μ g
    phiOp γ μ s g x = ((1 - γ - x - μ * max (s - x) 0 : ℝ) : EReal) := by
  dsimp only
  set s : ℝ := phenoThreshold γ μ g
  have hsupp := hg_norm.hasCompactSupport
  have hmono := lem_slope_add_monotoneOn hμ hg_norm hg_tw
  have hsup : (⨆ y ∈ profileSupport g, (g y - ((|x - y| : ℝ) : EReal))) = ((-x : ℝ) : EReal) := by
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
    · have hy0 : y ≤ 0 := (norm_supp_eq hg_norm ▸ hy).2
      have hxy : 0 ≤ x - y := by linarith
      have habs : |x - y| = x - y := abs_of_nonneg hxy
      have hle_y : g y + (y : EReal) ≤ g 0 + ((0 : ℝ) : EReal) := hmono hy0 le_rfl hy0
      rw [isNormalizedWave_right_eq_zero hg_norm, EReal.coe_zero, add_zero] at hle_y
      cases hgy : g y with
      | bot => simp
      | top => simp [hgy] at hle_y
      | coe r =>
        rw [hgy, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hle_y
        rw [habs, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    · have h0_mem : (0 : ℝ) ∈ profileSupport g :=
        (norm_supp_eq hg_norm).symm ▸ right_mem_Icc.mpr (norm_lt_zero hg_norm).le
      have hterm := le_biSup (fun y : ℝ ↦ g y - ((|x - y| : ℝ) : EReal)) h0_mem
      rwa [isNormalizedWave_right_eq_zero hg_norm, sub_zero, abs_of_pos hx,
        ← EReal.coe_zero, ← EReal.coe_sub, zero_sub] at hterm
  rw [phiOp_eq_psiOp_sub, psiOp_eq_iSup_profileSupport hsupp, hsup, ← EReal.coe_add,
    ← EReal.coe_sub]
  congr 1

/-- `cor:formula` (branch `d ≤ x ≤ 0`): $\Phi_s[g](x) = 1 - \gamma + g(x) - \mu (s - x)_+$. -/
theorem phiOp_eq_of_mem_Icc {γ μ v L : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v)
    {x : ℝ} (hdx : steepCutoff g L ≤ x) (hx0 : x ≤ 0) :
    let s := phenoThreshold γ μ g
    phiOp γ μ s g x = ((1 - γ + (g x).toReal - μ * max (s - x) 0 : ℝ) : EReal) := by
  dsimp only
  set s : ℝ := phenoThreshold γ μ g
  set d : ℝ := steepCutoff g L
  have hsupp := hg_norm.hasCompactSupport
  obtain ⟨⟨hd_Icc, _⟩, _⟩ := steepCutoff_aux hg_conc hg_norm hg_tw
  have hx_Icc : x ∈ Icc L 0 := ⟨hd_Icc.1.trans hdx, hx0⟩
  have hx_supp : x ∈ profileSupport g := (norm_supp_eq hg_norm).symm ▸ hx_Icc
  have hgx_fin : ((g x).toReal : EReal) = g x := coe_toReal_of_mem_profileSupport hg_conc hx_supp
  have hmono := lem_slope_add_monotoneOn hμ hg_norm hg_tw
  have hanti := lem_slope_sub_antitoneOn hg_conc hg_norm hg_tw
  have hsup : (⨆ y ∈ profileSupport g, (g y - ((|x - y| : ℝ) : EReal))) = g x := by
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
    · have hy_Icc : y ∈ Icc L 0 := norm_supp_eq hg_norm ▸ hy
      have hgy_fin : ((g y).toReal : EReal) = g y :=
        coe_toReal_of_mem_profileSupport hg_conc hy
      rcases le_total y x with hyx | hxy
      · have hle_y : g y + (y : EReal) ≤ g x + (x : EReal) := hmono hy_Icc.2 hx0 hyx
        rw [← hgy_fin, ← hgx_fin, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_y
        rw [abs_of_nonneg (sub_nonneg.2 hyx), ← hgy_fin, ← hgx_fin, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        linarith
      · have hdy : d ≤ y := hdx.trans hxy
        have hle_y : g y - (y : EReal) ≤ g x - (x : EReal) := hanti hdx hdy hxy
        rw [← hgy_fin, ← hgx_fin, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle_y
        rw [abs_of_nonpos (sub_nonpos.2 hxy), ← hgy_fin, ← hgx_fin, ← EReal.coe_sub,
          EReal.coe_le_coe_iff]
        linarith
    · have hterm := le_biSup (fun y : ℝ ↦ g y - ((|x - y| : ℝ) : EReal)) hx_supp
      simpa using hterm
  rw [phiOp_eq_psiOp_sub, psiOp_eq_iSup_profileSupport hsupp, hsup, ← hgx_fin, ← EReal.coe_add,
    ← EReal.coe_sub]
  congr 1

/-- `cor:formula` (branch `x < d`):
$\Phi_s[g](x) = 1 - \gamma + g(d) - (d - x) - \mu (s - x)_+$. -/
theorem phiOp_eq_of_lt_steepCutoff {γ μ v L : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v)
    {x : ℝ} (hxd : x < steepCutoff g L) :
    let s := phenoThreshold γ μ g
    let d := steepCutoff g L
    phiOp γ μ s g x = ((1 - γ + (g d).toReal - (d - x) - μ * max (s - x) 0 : ℝ) : EReal) := by
  dsimp only
  set s : ℝ := phenoThreshold γ μ g
  set d : ℝ := steepCutoff g L
  have hsupp := hg_norm.hasCompactSupport
  obtain ⟨⟨hd_Icc, hd_neg⟩, hd_max⟩ := steepCutoff_aux hg_conc hg_norm hg_tw
  have hd_supp : d ∈ profileSupport g := (norm_supp_eq hg_norm).symm ▸ hd_Icc
  have hgd_fin : ((g d).toReal : EReal) = g d := coe_toReal_of_mem_profileSupport hg_conc hd_supp
  have hmono := lem_slope_add_monotoneOn hμ hg_norm hg_tw
  have hsup : (⨆ y ∈ profileSupport g, (g y - ((|x - y| : ℝ) : EReal))) =
      (((g d).toReal - (d - x) : ℝ) : EReal) := by
    refine le_antisymm (iSup₂_le fun y hy ↦ ?_) ?_
    · have hy_Icc : y ∈ Icc L 0 := norm_supp_eq hg_norm ▸ hy
      have hgy_fin : ((g y).toReal : EReal) = g y :=
        coe_toReal_of_mem_profileSupport hg_conc hy
      rcases le_total y x with hyx | hxy
      · have hx_Icc : x ∈ Icc L 0 := ⟨hy_Icc.1.trans hyx, (hxd.trans hd_neg).le⟩
        have hx_supp : x ∈ profileSupport g := (norm_supp_eq hg_norm).symm ▸ hx_Icc
        have hgx_fin : ((g x).toReal : EReal) = g x :=
          coe_toReal_of_mem_profileSupport hg_conc hx_supp
        have hle1 : g y + (y : EReal) ≤ g x + (x : EReal) :=
          hmono hy_Icc.2 hx_Icc.2 hyx
        rw [← hgy_fin, ← hgx_fin, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle1
        have hle2 : (g x).toReal - x ≤ (g d).toReal - d := hd_max hx_Icc
        rw [abs_of_nonneg (sub_nonneg.2 hyx), ← hgy_fin, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
      · have hle2 : (g y).toReal - y ≤ (g d).toReal - d := hd_max hy_Icc
        rw [abs_of_nonpos (sub_nonpos.2 hxy), ← hgy_fin, ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    · have hterm := le_biSup (fun y : ℝ ↦ g y - ((|x - y| : ℝ) : EReal)) hd_supp
      rw [abs_of_neg (sub_neg.2 hxd), neg_sub, ← hgd_fin, ← EReal.coe_sub] at hterm
      exact hterm
  rw [phiOp_eq_psiOp_sub, psiOp_eq_iSup_profileSupport hsupp, hsup, ← EReal.coe_add,
    ← EReal.coe_sub]
  congr 1
  ring

/-- `cor:formula` (`\eqref{eqn:iterate}`): unified three-branch formula for `phiOp γ μ s g x`. -/
theorem cor_formula {γ μ v L : ℝ} (hμ : 0 ≤ μ) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) (x : ℝ) :
    let s := phenoThreshold γ μ g
    let d := steepCutoff g L
    phiOp γ μ s g x =
      ((if 0 < x then 1 - γ - x - μ * max (s - x) 0
        else if d ≤ x then 1 - γ + (g x).toReal - μ * max (s - x) 0
        else 1 - γ + (g d).toReal - (d - x) - μ * max (s - x) 0 : ℝ) : EReal) := by
  dsimp only
  split_ifs with hx0 hdx
  · exact phiOp_eq_of_gt_zero hμ hg_norm hg_tw hx0
  · exact phiOp_eq_of_mem_Icc hμ hg_conc hg_norm hg_tw hdx (not_lt.1 hx0)
  · exact phiOp_eq_of_lt_steepCutoff hμ hg_conc hg_norm hg_tw (not_le.1 hdx)

/-! ### 4. Speed Positivity and Speed Equation (`lem: speed`) -/

/-- Support characterization for `phiOp γ μ s g`: nonnegative on `[L + v, v]`, strictly positive
on `(L + v, v)`. -/
theorem zero_le_phiOp_iff_mem_Icc {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) (x : ℝ) :
    (0 : EReal) ≤ phiOp γ μ (phenoThreshold γ μ g) g x ↔ x ∈ Icc (L + v) v := by
  have h1 := hg_tw.one_step x
  rw [genoStep_def] at h1
  rw [← zero_le_piProj_iff, h1, ← mem_profileSupport_iff, norm_supp_eq hg_norm, mem_Icc, mem_Icc]
  constructor <;> rintro ⟨hL, h0⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Strict positivity locus of `phiOp γ μ s g` is `(L + v, v)`. -/
theorem zero_lt_phiOp_iff_mem_Ioo {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) (x : ℝ) :
    (0 : EReal) < phiOp γ μ (phenoThreshold γ μ g) g x ↔ x ∈ Ioo (L + v) v := by
  have h1 := hg_tw.one_step x
  rw [genoStep_def] at h1
  rw [← lt_piProj_iff_of_nonneg le_rfl, h1, norm_pos_iff hg_norm (x - v), mem_Ioo, mem_Ioo]
  constructor <;> rintro ⟨hL, h0⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Boundary vanishing and strict negativity outside `[L + v, v]` for `phiOp γ μ s g`. -/
theorem phiOp_eq_zero_at_speed {γ μ v L : ℝ} {g : ℝ → EReal}
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) :
    let s := phenoThreshold γ μ g
    phiOp γ μ s g v = 0 ∧ phiOp γ μ s g (L + v) = 0 ∧
      (∀ x : ℝ, x ∉ Icc (L + v) v → phiOp γ μ s g x < (0 : EReal)) := by
  dsimp only
  set s : ℝ := phenoThreshold γ μ g
  have hL0 : L < 0 := norm_lt_zero hg_norm
  have hv_nonneg : (0 : EReal) ≤ phiOp γ μ s g v :=
    (zero_le_phiOp_iff_mem_Icc hg_norm hg_tw v).2 (right_mem_Icc.mpr (by linarith))
  have hLv_nonneg : (0 : EReal) ≤ phiOp γ μ s g (L + v) :=
    (zero_le_phiOp_iff_mem_Icc hg_norm hg_tw (L + v)).2 (left_mem_Icc.mpr (by linarith))
  have hv_eq : phiOp γ μ s g v = 0 := by
    have h1 := hg_tw.one_step v
    rw [genoStep_def, sub_self, isNormalizedWave_right_eq_zero hg_norm,
      piProj_of_nonneg hv_nonneg] at h1
    exact h1
  have hLv_eq : phiOp γ μ s g (L + v) = 0 := by
    have h1 := hg_tw.one_step (L + v)
    rw [genoStep_def, add_sub_cancel_right, isNormalizedWave_left_eq_zero hg_norm,
      piProj_of_nonneg hLv_nonneg] at h1
    exact h1
  refine ⟨hv_eq, hLv_eq, fun x hx ↦ ?_⟩
  rw [← not_le]
  intro hnonneg
  exact hx ((zero_le_phiOp_iff_mem_Icc hg_norm hg_tw x).1 hnonneg)

private lemma phenoThreshold_lt_of_le_one {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    phenoThreshold γ μ g < (1 - γ) / μ := by
  set s : ℝ := phenoThreshold γ μ g
  have hsupp := hg_norm.hasCompactSupport
  obtain ⟨_, hle_gamma, hbar⟩ :=
    iSup_eq_gamma_of_isTravelingWave hγ0 hγ1 hμ0 hg_conc hsupp hg_tw
  by_contra hle
  have hs_ge : (1 - γ) / μ ≤ s := not_lt.1 hle
  have hs_pos : 0 < s := lt_of_lt_of_le (div_pos (sub_pos.2 hγ1) hμ0) hs_ge
  have hμs : 1 - γ - μ * s ≤ 0 := by
    have := (div_le_iff₀ hμ0).1 hs_ge
    linarith
  let φ : ℝ → ℝ := fun y ↦ (g y).toReal + μ * y
  have hφ_cont : ContinuousOn φ (Icc L 0) :=
    (continuousOn_toReal_of_isNormalizedWave hg_conc hg_norm hg_tw).add
      (continuousOn_const.mul continuousOn_id)
  obtain ⟨y₀, hy₀_mem, hy₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (norm_lt_zero hg_norm).le) hφ_cont
  have hφ_lt : φ y₀ < γ := by
    rcases eq_or_lt_of_le hy₀_mem.2 with hy0 | hy0
    · rw [hy0]
      simp only [φ, isNormalizedWave_right_eq_zero hg_norm, EReal.toReal_zero, mul_zero, add_zero]
      exact hγ0
    · have hg_y₀ : (g y₀).toReal ≤ γ := by
        have hy_supp : y₀ ∈ profileSupport g := (norm_supp_eq hg_norm).symm ▸ hy₀_mem
        rw [← EReal.coe_le_coe_iff, coe_toReal_of_mem_profileSupport hg_conc hy_supp]
        exact hle_gamma y₀
      have hμy₀ : μ * y₀ < 0 := mul_neg_of_pos_of_neg hμ0 hy0
      dsimp [φ]
      linarith
  have hbar_lt : phenoBar γ μ g s < (γ : EReal) := by
    rw [phenoBar_eq_iSup_profileSupport hsupp]
    have hsup_le : (⨆ y ∈ profileSupport g,
        (g y - ((min 1 μ * max (s - y) 0 : ℝ) : EReal))) ≤
        ((φ y₀ - μ * s : ℝ) : EReal) := by
      refine iSup₂_le fun y hy ↦ ?_
      have hy_Icc : y ∈ Icc L 0 := norm_supp_eq hg_norm ▸ hy
      have hgy_fin : ((g y).toReal : EReal) = g y :=
        coe_toReal_of_mem_profileSupport hg_conc hy
      have hsy : max (s - y) 0 = s - y := max_eq_left (by linarith [hy_Icc.2, hs_pos])
      rw [min_eq_right hμ1, hsy, ← hgy_fin, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have hφ_le := hy₀_max hy_Icc
      dsimp [φ] at hφ_le
      linarith
    have hle_bar : ((1 - γ : ℝ) : EReal) +
        (⨆ y ∈ profileSupport g, (g y - ((min 1 μ * max (s - y) 0 : ℝ) : EReal))) ≤
        ((1 - γ + (φ y₀ - μ * s) : ℝ) : EReal) := by
      rw [EReal.coe_add]
      exact add_le_add le_rfl hsup_le
    refine hle_bar.trans_lt (EReal.coe_lt_coe_iff.2 ?_)
    linarith
  rw [hbar] at hbar_lt
  exact lt_irrefl _ hbar_lt

/-- For `μ < 1`, the phenotypic threshold satisfies `s < (1 - γ) / μ`. -/
theorem phenoThreshold_lt_of_lt_one {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ0 : 0 < μ) (hμ1 : μ < 1) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    phenoThreshold γ μ g < (1 - γ) / μ :=
  phenoThreshold_lt_of_le_one hγ0 hγ1 hμ0 hμ1.le hg_conc hg_norm hg_tw

private lemma phenoThreshold_lt_speed_of_one_le {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ1 : 1 ≤ μ) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    phenoThreshold γ μ g < v ∧ 0 < v := by
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ1
  set s : ℝ := phenoThreshold γ μ g
  have hsupp := hg_norm.hasCompactSupport
  obtain ⟨_, _, hbar⟩ :=
    iSup_eq_gamma_of_isTravelingWave hγ0 hγ1 hμ0 hg_conc hsupp hg_tw
  by_cases hs0 : 0 ≤ s
  · have hphi_eq : phiOp γ μ s g s = phenoBar γ μ g s := by
      rw [phiOp_eq_iSup_profileSupport hsupp, phenoBar_eq_iSup_profileSupport hsupp]
      congr 1
      refine iSup_congr fun y ↦ ?_
      by_cases hy : y ∈ profileSupport g
      · have hy0 : y ≤ 0 := (norm_supp_eq hg_norm ▸ hy).2
        have hsy : 0 ≤ s - y := by linarith
        simp only [hy, iSup_pos, sub_self, max_eq_right le_rfl, mul_zero, add_zero,
          min_eq_left hμ1, one_mul, abs_of_nonneg hsy, max_eq_left hsy]
      · simp [hy]
    have hs_pos_phi : (0 : EReal) < phiOp γ μ s g s := by
      rw [hphi_eq, hbar, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact hγ0
    have hs_Ioo := (zero_lt_phiOp_iff_mem_Ioo hg_norm hg_tw s).1 hs_pos_phi
    exact ⟨hs_Ioo.2, hs0.trans_lt hs_Ioo.2⟩
  · have hs_neg : s < 0 := not_le.1 hs0
    have h0_mem : (0 : ℝ) ∈ profileSupport g :=
      (norm_supp_eq hg_norm).symm ▸ right_mem_Icc.mpr (norm_lt_zero hg_norm).le
    have hphi_ge : ((1 - γ : ℝ) : EReal) ≤ phiOp γ μ s g 0 := by
      rw [phiOp_eq_iSup_profileSupport hsupp]
      have hterm := le_biSup
        (fun y : ℝ ↦ g y - ((|(0 : ℝ) - y| + μ * max (s - 0) 0 : ℝ) : EReal)) h0_mem
      simp only [sub_zero, abs_zero, max_eq_right hs_neg.le, mul_zero, add_zero, EReal.coe_zero,
        isNormalizedWave_right_eq_zero hg_norm, sub_self] at hterm
      have h0_le : (0 : EReal) ≤ ⨆ y ∈ profileSupport g,
          (g y - ((|(0 : ℝ) - y| + μ * max (s - 0) 0 : ℝ) : EReal)) := by
        simpa only [sub_zero, max_eq_right hs_neg.le, mul_zero, add_zero, EReal.coe_zero] using
          hterm
      simpa only [add_zero] using add_le_add le_rfl h0_le
    have h0_pos_phi : (0 : EReal) < phiOp γ μ s g 0 :=
      (EReal.coe_lt_coe_iff.2 (sub_pos.2 hγ1)).trans_le hphi_ge
    have h0_Ioo := (zero_lt_phiOp_iff_mem_Ioo hg_norm hg_tw 0).1 h0_pos_phi
    exact ⟨hs_neg.trans h0_Ioo.2, h0_Ioo.2⟩

/-- For `1 < μ`, the phenotypic threshold satisfies `s < v` and the wave speed is positive
`0 < v`. -/
theorem phenoThreshold_lt_speed_of_one_lt {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hμ1 : 1 < μ) {g : ℝ → EReal}
    (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    phenoThreshold γ μ g < v ∧ 0 < v :=
  phenoThreshold_lt_speed_of_one_le hγ0 hγ1 hμ1.le hg_conc hg_norm hg_tw

/-- `lem: speed` (positivity): every compactly supported concave normalized traveling wave has
strictly positive speed `0 < v`. -/
theorem lem_speed_pos {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    0 < v := by
  rcases lt_or_ge μ 1 with hμ_lt | hμ_ge
  · set s : ℝ := phenoThreshold γ μ g
    have hs_lt := phenoThreshold_lt_of_lt_one hγ0 hγ1 hμ0 hμ_lt hg_conc hg_norm hg_tw
    obtain ⟨_, hd_neg⟩ := steepCutoff_mem hg_conc hg_norm hg_tw
    have hphi0 := phiOp_eq_of_mem_Icc hμ0.le hg_conc hg_norm hg_tw hd_neg.le le_rfl
    dsimp only at hphi0
    rw [sub_zero, isNormalizedWave_right_eq_zero hg_norm, EReal.toReal_zero, add_zero] at hphi0
    have hpos_real : 0 < 1 - γ - μ * max s 0 := by
      rcases le_or_gt s 0 with hs0 | hs0
      · rw [max_eq_right hs0, mul_zero, sub_zero]
        exact sub_pos.2 hγ1
      · rw [max_eq_left hs0.le]
        have := (lt_div_iff₀ hμ0).1 hs_lt
        linarith
    have h0_pos_phi : (0 : EReal) < phiOp γ μ s g 0 := by
      rw [hphi0, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact hpos_real
    exact ((zero_lt_phiOp_iff_mem_Ioo hg_norm hg_tw 0).1 h0_pos_phi).2
  · exact (phenoThreshold_lt_speed_of_one_le hγ0 hγ1 hμ_ge hg_conc hg_norm hg_tw).2

/-- `lem: speed` (closed-form speed relation):
`v = if v ≤ s then (1 - γ - μ * s) / (1 - μ) else 1 - γ`. -/
theorem lem_speed_formula {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ)
    (hμ_ne : μ ≠ 1) {g : ℝ → EReal} (hg_conc : IsConcaveProfile g)
    (hg_norm : IsNormalizedWave g L) (hg_tw : IsTravelingWave γ μ g v) :
    let s := phenoThreshold γ μ g
    v = if v ≤ s then (1 - γ - μ * s) / (1 - μ) else 1 - γ := by
  dsimp only
  set s : ℝ := phenoThreshold γ μ g
  have hv_pos : 0 < v := lem_speed_pos hγ0 hγ1 hμ0 hg_conc hg_norm hg_tw
  have hphi_v : phiOp γ μ s g v = 0 := (phiOp_eq_zero_at_speed hg_norm hg_tw).1
  rw [phiOp_eq_of_gt_zero hμ0.le hg_norm hg_tw hv_pos, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    at hphi_v
  split_ifs with hvs
  · have hμ_lt : μ < 1 := by
      rcases lt_or_gt_of_ne hμ_ne with h | h
      · exact h
      · have hs_lt := (phenoThreshold_lt_speed_of_one_lt hγ0 hγ1 h hg_conc hg_norm hg_tw).1
        linarith
    have h1μ : 1 - μ ≠ 0 := sub_ne_zero.2 hμ_lt.ne'
    rw [max_eq_left (sub_nonneg.2 hvs)] at hphi_v
    field_simp [h1μ]
    linarith
  · have hsv : s < v := not_le.1 hvs
    rw [max_eq_right (sub_nonpos.2 hsv.le), mul_zero, sub_zero] at hphi_v
    linarith

/-- Full statement of `lem: speed`, bundling `0 < v`, the piecewise formula for `v`, and `s < v`
for `1 < μ`. -/
theorem lem_speed {γ μ v L : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hμ0 : 0 < μ) (hμ_ne : μ ≠ 1)
    {g : ℝ → EReal} (hg_conc : IsConcaveProfile g) (hg_norm : IsNormalizedWave g L)
    (hg_tw : IsTravelingWave γ μ g v) :
    let s := phenoThreshold γ μ g
    0 < v ∧ (v = if v ≤ s then (1 - γ - μ * s) / (1 - μ) else 1 - γ) ∧ (1 < μ → s < v) :=
  ⟨lem_speed_pos hγ0 hγ1 hμ0 hg_conc hg_norm hg_tw,
    lem_speed_formula hγ0 hγ1 hμ0 hμ_ne hg_conc hg_norm hg_tw,
    fun hμ1 ↦ (phenoThreshold_lt_speed_of_one_lt hγ0 hγ1 hμ1 hg_conc hg_norm hg_tw).1⟩

end Papers.arxiv_2503_21849

end
