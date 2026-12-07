module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Djameleddine Belgoumri, Mohamed
   Reda Bouadjenek, Hakim Hacid, Imran Razzak, Sunil Aryal, "Rolling Ball Optimizer: Learning by
   ironing out loss landscape wrinkles", arXiv:2505.19527 (v3),
   https://arxiv.org/abs/2505.19527. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_19527.UpperOffset

/-!
# Upper Offset Manifolds and Connected-Component Identification

This module defines the upper offset set `S(X, ρ)` (`upperOffsetSet`) of a subset `X ⊂ ℝ^(d + 1)`
and proves that when `X = graph φ` for a continuous function `φ : ℝ^d → ℝ` and `ρ > 0`, `S(Γ, ρ)`
equals the graph of `upperOffset φ ρ`, is continuous, and coincides with the upper connected
component of `frontier (Metric.thickening ρ (graph φ))` for `arXiv:2505.19527v3` under standard
Lean axioms.

## Main declarations

- `upperOffsetSet`, `setUpperOffset`: upper boundary envelope `S(X, ρ)` inside
  `frontier (Metric.thickening ρ X)` and vertical-slice supremum `setUpperOffset`.
- `upperOffsetSet_graph_eq`: `upperOffsetSet (graph φ) ρ = graph (upperOffset φ ρ)` for continuous
  `φ` and `ρ > 0`.
- `isContinuous_upperOffset`: continuity of `upperOffset φ ρ` when `φ` is continuous and `ρ > 0`.
- `upperOffsetSet_eq_connectedComponent`: identification of `upperOffsetSet (graph φ) ρ` with the
  upper connected component of `frontier (Metric.thickening ρ (graph φ))`.

## Source correspondence

- `analysis.tex`: `\label{sub:notation}` (definition of `S(X, ρ)` as
  the upper connected component of `\partial B(X, \rho)`) and `\label{sub:ironing}` (identification
  of `S(\Gamma, \rho)` with the graph of `\phi_\rho`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2505_19527

section OffsetManifold

variable {d : ℕ}

/-- The upper offset set `S(X, ρ)` of a subset `X ⊂ ℝ^(d + 1)`, defined as the upper boundary
points of `Metric.thickening ρ X`: points `p ∈ frontier (Metric.thickening ρ X)` lying at maximal
height on their vertical line inside `closure (Metric.thickening ρ X)`. -/
def upperOffsetSet (X : Set (EuclideanSpace ℝ (Fin (d + 1)))) (ρ : ℝ) :
    Set (EuclideanSpace ℝ (Fin (d + 1))) :=
  {p ∈ frontier (Metric.thickening ρ X) |
    ∀ y : ℝ, heightProj d p < y →
      graphPt d (paramProj d p) y ∉ closure (Metric.thickening ρ X)}

/-- Definitional unfolding of `upperOffsetSet`. -/
theorem upperOffsetSet_def (X : Set (EuclideanSpace ℝ (Fin (d + 1)))) (ρ : ℝ) :
    upperOffsetSet X ρ =
      {p ∈ frontier (Metric.thickening ρ X) |
        ∀ y : ℝ, heightProj d p < y →
          graphPt d (paramProj d p) y ∉ closure (Metric.thickening ρ X)} :=
  rfl

/-- Membership characterization for `upperOffsetSet X ρ`. -/
@[simp]
theorem mem_upperOffsetSet_iff {X : Set (EuclideanSpace ℝ (Fin (d + 1)))} {ρ : ℝ}
    {p : EuclideanSpace ℝ (Fin (d + 1))} :
    p ∈ upperOffsetSet X ρ ↔
      p ∈ frontier (Metric.thickening ρ X) ∧
        ∀ y : ℝ, heightProj d p < y →
          graphPt d (paramProj d p) y ∉ closure (Metric.thickening ρ X) :=
  Iff.rfl

/-- Characterization of membership in `Metric.thickening ρ X` in parameter-height coordinates. -/
theorem graphPt_mem_thickening_iff {X : Set (EuclideanSpace ℝ (Fin (d + 1)))} {ρ : ℝ}
    (hρ : 0 ≤ ρ) {θ : EuclideanSpace ℝ (Fin d)} {y : ℝ} :
    graphPt d θ y ∈ Metric.thickening ρ X ↔
      ∃ p ∈ X, ‖paramProj d p - θ‖ ^ 2 + (y - heightProj d p) ^ 2 < ρ ^ 2 := by
  simp only [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨p, hp, hdist⟩
    refine ⟨p, hp, ?_⟩
    have hsq : dist (graphPt d θ y) p ^ 2 < ρ ^ 2 := by
      have hnonneg : 0 ≤ dist (graphPt d θ y) p := dist_nonneg
      have hρ_pos : 0 < ρ := hnonneg.trans_lt hdist
      nlinarith
    conv_lhs at hsq => rw [← graphPt_paramProj_heightProj p]
    rw [dist_sq_graphPt] at hsq
    simpa [dist_eq_norm, norm_sub_rev] using hsq
  · rintro ⟨p, hp, hlt⟩
    refine ⟨p, hp, ?_⟩
    have hsq : dist (graphPt d θ y) p ^ 2 < ρ ^ 2 := by
      conv_lhs => rw [← graphPt_paramProj_heightProj p]
      rw [dist_sq_graphPt]
      simpa [dist_eq_norm, norm_sub_rev] using hlt
    nlinarith [dist_nonneg (x := graphPt d θ y) (y := p)]

/-- Upper vertical-slice height `sup {y | (θ, y) ∈ Metric.thickening ρ X}` for `X ⊂ ℝ^(d + 1)`. -/
noncomputable def setUpperOffset (X : Set (EuclideanSpace ℝ (Fin (d + 1)))) (ρ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {y : ℝ | graphPt d θ y ∈ Metric.thickening ρ X}

/-- When `X = graph φ` and `ρ > 0`, `setUpperOffset (graph φ) ρ θ = upperOffset φ ρ θ`. -/
theorem setUpperOffset_graph (φ : EuclideanSpace ℝ (Fin d) → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    setUpperOffset (graph φ) ρ θ = upperOffset φ ρ θ := by
  rw [setUpperOffset, upperOffset_def]
  congr 1
  ext y
  exact (mem_upperOffset_support_iff hρ).symm

/-- For any continuous `φ : ℝ^d → ℝ` and `ρ > 0`, `(θ, φ_ρ(θ))` lies in
`frontier (Metric.thickening ρ (graph φ))`. -/
theorem graphPt_upperOffset_mem_frontier {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    {ρ : ℝ} (hρ : 0 < ρ) (θ : EuclideanSpace ℝ (Fin d)) :
    graphPt d θ (upperOffset φ ρ θ) ∈ frontier (Metric.thickening ρ (graph φ)) := by
  rw [Metric.isOpen_thickening.frontier_eq]
  have hbdd := upperOffset_set_bddAbove_of_continuous hφ hρ.le θ
  have hne : {y : ℝ | ∃ θ' : EuclideanSpace ℝ (Fin d),
      ‖θ' - θ‖ ^ 2 + (y - φ θ') ^ 2 < ρ ^ 2}.Nonempty :=
    upperOffset_set_nonempty hρ θ
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨y, hy_mem, hy_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (upperOffset φ ρ θ) hε)
    have hy_le : y ≤ upperOffset φ ρ θ := le_csSup hbdd hy_mem
    refine ⟨graphPt d θ y, (mem_upperOffset_support_iff hρ).mp hy_mem, ?_⟩
    rw [dist_graphPt_same, abs_of_nonneg (sub_nonneg.mpr hy_le)]
    linarith
  · intro hmem
    rcases Metric.isOpen_iff.mp Metric.isOpen_thickening _ hmem with ⟨δ, hδ_pos, hball⟩
    have hmem' : graphPt d θ (upperOffset φ ρ θ + δ / 2) ∈ Metric.thickening ρ (graph φ) := by
      refine hball ?_
      rw [Metric.mem_ball, dist_graphPt_same, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith
    have hy_le : upperOffset φ ρ θ + δ / 2 ≤ upperOffset φ ρ θ :=
      le_csSup hbdd ((mem_upperOffset_support_iff hρ).mpr hmem')
    linarith

/-- If `(θ, y)` lies in `closure (Metric.thickening ρ (graph φ))` for continuous `φ` and `ρ > 0`,
then `y ≤ upperOffset φ ρ θ`. -/
theorem height_le_upperOffset_of_mem_closure {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) {ρ : ℝ} (hρ : 0 < ρ) {θ : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hmem : graphPt d θ y ∈ closure (Metric.thickening ρ (graph φ))) :
    y ≤ upperOffset φ ρ θ := by
  by_contra hlt
  push Not at hlt
  set δ := y - upperOffset φ ρ θ
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  rw [Metric.mem_closure_iff] at hmem
  have hex : ∀ n : ℕ, ∃ p : EuclideanSpace ℝ (Fin (d + 1)),
      p ∈ Metric.thickening ρ (graph φ) ∧ dist (graphPt d θ y) p < 1 / (n + 1 : ℝ) :=
    fun n ↦ hmem (1 / (n + 1 : ℝ)) (by positivity)
  choose p hp_mem hp_dist using hex
  have hcomp : IsCompact (Metric.closedBall θ (ρ + 1)) := isCompact_closedBall θ (ρ + 1)
  have hq : ∀ n : ℕ, ∃ θ' : EuclideanSpace ℝ (Fin d),
      ‖θ' - paramProj d (p n)‖ ^ 2 + (heightProj d (p n) - φ θ') ^ 2 < ρ ^ 2 := by
    intro n
    have hpn := hp_mem n
    rw [← graphPt_paramProj_heightProj (p n), graphPt_mem_thickening_iff hρ.le] at hpn
    rcases hpn with ⟨q, hq_mem, hq_lt⟩
    refine ⟨paramProj d q, ?_⟩
    simpa [mem_graph_iff.mp hq_mem] using hq_lt
  choose θ' hθ' using hq
  have hθ'_mem : ∀ n : ℕ, θ' n ∈ Metric.closedBall θ (ρ + 1) := by
    intro n
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : ‖θ' n - paramProj d (p n)‖ < ρ := by
      have hsq : ‖θ' n - paramProj d (p n)‖ ^ 2 < ρ ^ 2 := by
        linarith [sq_nonneg (heightProj d (p n) - φ (θ' n)), hθ' n]
      nlinarith [norm_nonneg (θ' n - paramProj d (p n))]
    have h2 : ‖paramProj d (p n) - θ‖ < 1 / (n + 1 : ℝ) := by
      have hdp := hp_dist n
      rw [dist_comm, dist_eq_norm] at hdp
      calc ‖paramProj d (p n) - θ‖
          = ‖paramProj d (p n - graphPt d θ y)‖ := by rw [map_sub, paramProj_graphPt]
        _ ≤ ‖p n - graphPt d θ y‖ := norm_paramProj_le _
        _ < 1 / (n + 1 : ℝ) := hdp
    have h3 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    calc ‖θ' n - θ‖
        = ‖(θ' n - paramProj d (p n)) + (paramProj d (p n) - θ)‖ := by abel_nf
      _ ≤ ‖θ' n - paramProj d (p n)‖ + ‖paramProj d (p n) - θ‖ := norm_add_le _ _
      _ ≤ ρ + 1 := by linarith
  rcases hcomp.isSeqCompact hθ'_mem with ⟨θ_lim, -, φn, hφn_mono, hφn_tend⟩
  have hp_tend : Tendsto (fun k ↦ p (φn k)) atTop (𝓝 (graphPt d θ y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun k hk ↦ ?_⟩
    have hk_le : N ≤ φn k := hk.trans (hφn_mono.id_le k)
    have hdiv : (1 : ℝ) / (φn k + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
    rw [dist_comm]
    exact (hp_dist (φn k)).trans_le (hdiv.trans hN.le)
  have hparam_tend : Tendsto (fun k ↦ paramProj d (p (φn k))) atTop (𝓝 θ) := by
    have ht := ((paramProj d).continuous.tendsto (graphPt d θ y)).comp hp_tend
    rwa [paramProj_graphPt] at ht
  have hheight_tend : Tendsto (fun k ↦ heightProj d (p (φn k))) atTop (𝓝 y) := by
    have ht := ((heightProj d).continuous.tendsto (graphPt d θ y)).comp hp_tend
    rwa [heightProj_graphPt] at ht
  have hφ_tend : Tendsto (fun k ↦ φ (θ' (φn k))) atTop (𝓝 (φ θ_lim)) :=
    (hφ.continuousAt.tendsto).comp hφn_tend
  have hlim_le : ‖θ_lim - θ‖ ^ 2 + (y - φ θ_lim) ^ 2 ≤ ρ ^ 2 := by
    have hcont :
        Tendsto (fun k ↦ ‖θ' (φn k) - paramProj d (p (φn k))‖ ^ 2 +
          (heightProj d (p (φn k)) - φ (θ' (φn k))) ^ 2)
          atTop (𝓝 (‖θ_lim - θ‖ ^ 2 + (y - φ θ_lim) ^ 2)) :=
      ((hφn_tend.sub hparam_tend).norm.pow 2).add ((hheight_tend.sub hφ_tend).pow 2)
    exact le_of_tendsto hcont (Eventually.of_forall fun k ↦ (hθ' (φn k)).le)
  have hbdd := upperOffset_set_bddAbove_of_continuous hφ hρ.le θ
  have hnorm_le : ‖θ_lim - θ‖ ≤ ρ := by
    have : ‖θ_lim - θ‖ ^ 2 ≤ ρ ^ 2 := by nlinarith [sq_nonneg (y - φ θ_lim)]
    nlinarith [norm_nonneg (θ_lim - θ)]
  rcases hnorm_le.eq_or_lt with hnorm_eq | hnorm_lt
  · have hy_eq : y = φ θ_lim := by
      have : (y - φ θ_lim) ^ 2 ≤ 0 := by rw [hnorm_eq] at hlim_le; linarith
      nlinarith
    have htend : Tendsto (fun t : ℝ ↦ (1 - t) • θ_lim + t • θ) (𝓝 0) (𝓝 θ_lim) := by
      have h0 : (1 - (0 : ℝ)) • θ_lim + (0 : ℝ) • θ = θ_lim := by simp
      conv_rhs => rw [← h0]
      exact ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const) |>.tendsto 0
    have hφ_ev : ∀ᶠ t in 𝓝 (0 : ℝ), φ θ_lim - δ / 2 < φ ((1 - t) • θ_lim + t • θ) :=
      (hφ.continuousAt.tendsto.comp htend).eventually (lt_mem_nhds (by linarith))
    have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ 0 < t ∧
        φ θ_lim - δ / 2 < φ ((1 - t) • θ_lim + t • θ) := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one, nhdsWithin_le_nhds hφ_ev] with t ht1 ht2
      exact ⟨ht1.2, ht1.1, ht2⟩
    obtain ⟨t, ht_lt1, ht_pos, hφ_gt⟩ := hsmall.exists
    set θ'' := (1 - t) • θ_lim + t • θ
    have hsub_eq : θ'' - θ = (1 - t) • (θ_lim - θ) := by
      simp only [θ'']
      module
    have hnorm'' : ‖θ'' - θ‖ = (1 - t) * ρ := by
      rw [hsub_eq, norm_smul, Real.norm_of_nonneg (by linarith), hnorm_eq]
    have hnorm_lt'' : ‖θ'' - θ‖ < ρ := by rw [hnorm'']; nlinarith
    have hle_uo := add_sqrt_le_upperOffset hρ hnorm_lt'' hbdd
    have hsqrt_nn : 0 ≤ Real.sqrt (ρ ^ 2 - ‖θ'' - θ‖ ^ 2) := Real.sqrt_nonneg _
    linarith
  · have hr_nn : 0 ≤ ρ ^ 2 - ‖θ_lim - θ‖ ^ 2 := by
      have : ‖θ_lim - θ‖ ^ 2 < ρ ^ 2 := by nlinarith [norm_nonneg (θ_lim - θ)]
      linarith
    have hy_le : y ≤ φ θ_lim + Real.sqrt (ρ ^ 2 - ‖θ_lim - θ‖ ^ 2) := by
      have hysq : (y - φ θ_lim) ^ 2 ≤ Real.sqrt (ρ ^ 2 - ‖θ_lim - θ‖ ^ 2) ^ 2 := by
        rw [Real.sq_sqrt hr_nn]; linarith
      have hsqrt_nn : 0 ≤ Real.sqrt (ρ ^ 2 - ‖θ_lim - θ‖ ^ 2) := Real.sqrt_nonneg _
      nlinarith
    have hle_uo := add_sqrt_le_upperOffset hρ hnorm_lt hbdd
    linarith

/-- For a continuous function `φ : ℝ^d → ℝ` and `ρ > 0`, `upperOffsetSet (graph φ) ρ` equals the
graph of `upperOffset φ ρ`. -/
theorem upperOffsetSet_graph_eq {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    upperOffsetSet (graph φ) ρ = graph (upperOffset φ ρ) := by
  ext p
  simp only [mem_upperOffsetSet_iff, mem_graph_iff]
  constructor
  · rintro ⟨hp_fr, hp_max⟩
    have hp_cl : graphPt d (paramProj d p) (heightProj d p) ∈
        closure (Metric.thickening ρ (graph φ)) := by
      rw [graphPt_paramProj_heightProj]
      exact frontier_subset_closure hp_fr
    have hle : heightProj d p ≤ upperOffset φ ρ (paramProj d p) :=
      height_le_upperOffset_of_mem_closure hφ hρ hp_cl
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have hfr := graphPt_upperOffset_mem_frontier hφ hρ (paramProj d p)
    exact hp_max (upperOffset φ ρ (paramProj d p)) hlt (frontier_subset_closure hfr)
  · intro hp
    have hp_eq : p = graphPt d (paramProj d p) (upperOffset φ ρ (paramProj d p)) := by
      conv_lhs => rw [← graphPt_paramProj_heightProj p, hp]
    refine ⟨?_, ?_⟩
    · rw [hp_eq]
      exact graphPt_upperOffset_mem_frontier hφ hρ (paramProj d p)
    · intro y hy hcl
      have hle := height_le_upperOffset_of_mem_closure hφ hρ hcl
      linarith

/-- Upper offset set of the constant landscape `θ ↦ c` at radius `ρ > 0`. -/
theorem upperOffsetSet_graph_const (c : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    upperOffsetSet (graph (fun _ : EuclideanSpace ℝ (Fin d) ↦ c)) ρ =
      graph (fun _ : EuclideanSpace ℝ (Fin d) ↦ ρ + c) := by
  rw [upperOffsetSet_graph_eq continuous_const hρ, upperOffset_const c hρ]

/-- For continuous `φ : ℝ^d → ℝ` and `ρ > 0`, `upperOffset φ ρ` is continuous on `ℝ^d`. -/
theorem isContinuous_upperOffset {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ)
    {ρ : ℝ} (hρ : 0 < ρ) : Continuous (upperOffset φ ρ) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ θ : EuclideanSpace ℝ (Fin d),
      dist θ θ₀ < 1 / (n + 1 : ℝ) ∧ ε ≤ |upperOffset φ ρ θ - upperOffset φ ρ θ₀| :=
    fun n ↦ hnot (1 / (n + 1 : ℝ)) (by positivity)
  choose θn hθn_dist hθn_val using hex
  have hθn_tend : Tendsto θn atTop (𝓝 θ₀) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
    refine ⟨N, fun k hk ↦ (hθn_dist k).trans_le ?_⟩
    have hle : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) := by gcongr
    exact hle.trans hN.le
  have hcomp_big : IsCompact (Metric.closedBall θ₀ (ρ + 1)) := isCompact_closedBall θ₀ (ρ + 1)
  obtain ⟨M_hi, hM_hi⟩ := hcomp_big.bddAbove_image hφ.continuousOn
  obtain ⟨M_lo, hM_lo⟩ := hcomp_big.bddBelow_image hφ.continuousOn
  have hbdd_seq : ∀ k, upperOffset φ ρ (θn k) ∈ Set.Icc (M_lo + ρ) (M_hi + ρ) := by
    intro k
    have hθk_ball : θn k ∈ Metric.closedBall θ₀ 1 := by
      rw [Metric.mem_closedBall]
      have h1 : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      exact (hθn_dist k).le.trans h1
    have hsub_ball : Metric.ball (θn k) ρ ⊆ Metric.closedBall θ₀ (ρ + 1) := by
      intro u hu
      rw [Metric.mem_ball] at hu
      rw [Metric.mem_closedBall]
      calc dist u θ₀ ≤ dist u (θn k) + dist (θn k) θ₀ := dist_triangle _ _ _
        _ ≤ ρ + 1 := by linarith [Metric.mem_closedBall.mp hθk_ball]
    have hbdd_k := upperOffset_set_bddAbove_of_continuous hφ hρ.le (θn k)
    refine ⟨?_, ?_⟩
    · have hlo : M_lo ≤ φ (θn k) :=
        hM_lo ⟨θn k, hsub_ball (Metric.mem_ball_self hρ), rfl⟩
      linarith [add_radius_le_upperOffset hρ (θn k) hbdd_k]
    · refine csSup_le (upperOffset_set_nonempty hρ (θn k)) ?_
      rintro y ⟨θ', hlt⟩
      have hθ'_ball : θ' ∈ Metric.ball (θn k) ρ := by
        rw [Metric.mem_ball, dist_eq_norm]
        have : ‖θ' - θn k‖ ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg (y - φ θ')]
        nlinarith [norm_nonneg (θ' - θn k)]
      have hhi : φ θ' ≤ M_hi := hM_hi ⟨θ', hsub_ball hθ'_ball, rfl⟩
      have hysq : (y - φ θ') ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg ‖θ' - θn k‖]
      have hy : y - φ θ' < ρ := by nlinarith
      linarith
  rcases isCompact_Icc.isSeqCompact hbdd_seq with ⟨L, -, φn, hφn_mono, hL_tend⟩
  have hpt_mem : ∀ k, graphPt d (θn (φn k)) (upperOffset φ ρ (θn (φn k))) ∈
      closure (Metric.thickening ρ (graph φ)) := fun k ↦
    frontier_subset_closure (graphPt_upperOffset_mem_frontier hφ hρ (θn (φn k)))
  have hpt_tend :
      Tendsto (fun k ↦ graphPt d (θn (φn k)) (upperOffset φ ρ (θn (φn k)))) atTop
        (𝓝 (graphPt d θ₀ L)) := by
    have hθ_sub : Tendsto (fun k ↦ θn (φn k)) atTop (𝓝 θ₀) :=
      hθn_tend.comp hφn_mono.tendsto_atTop
    have hpair : Tendsto (fun k ↦ WithLp.toLp 2 (θn (φn k), upperOffset φ ρ (θn (φn k))))
        atTop (𝓝 (WithLp.toLp 2 (θ₀, L))) :=
      ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin d)) ℝ).tendsto (θ₀, L)).comp
        (hθ_sub.prodMk_nhds hL_tend)
    exact ((euclidProdEquiv d).continuous.tendsto _).comp hpair
  have hlim_cl : graphPt d θ₀ L ∈ closure (Metric.thickening ρ (graph φ)) :=
    isClosed_closure.mem_of_tendsto hpt_tend (Eventually.of_forall hpt_mem)
  have hL_le : L ≤ upperOffset φ ρ θ₀ := height_le_upperOffset_of_mem_closure hφ hρ hlim_cl
  have hle_L : upperOffset φ ρ θ₀ ≤ L := by
    refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
    obtain ⟨y, hy_mem, hy_gt⟩ :=
      exists_lt_of_lt_csSup (upperOffset_set_nonempty hρ θ₀)
        (sub_lt_self (upperOffset φ ρ θ₀) (half_pos hδ))
    have hy_thick : graphPt d θ₀ y ∈ Metric.thickening ρ (graph φ) :=
      (mem_upperOffset_support_iff hρ).mp hy_mem
    have hnhds : Metric.thickening ρ (graph φ) ∈ 𝓝 (graphPt d θ₀ y) :=
      Metric.isOpen_thickening.mem_nhds hy_thick
    have htend_y : Tendsto (fun k ↦ graphPt d (θn (φn k)) y) atTop (𝓝 (graphPt d θ₀ y)) := by
      have hθ_sub : Tendsto (fun k ↦ θn (φn k)) atTop (𝓝 θ₀) :=
        hθn_tend.comp hφn_mono.tendsto_atTop
      have hpair : Tendsto (fun k ↦ WithLp.toLp 2 (θn (φn k), y)) atTop
          (𝓝 (WithLp.toLp 2 (θ₀, y))) :=
        ((WithLp.prod_continuous_toLp 2 (EuclideanSpace ℝ (Fin d)) ℝ).tendsto (θ₀, y)).comp
          (hθ_sub.prodMk_nhds tendsto_const_nhds)
      exact ((euclidProdEquiv d).continuous.tendsto _).comp hpair
    have hev : ∀ᶠ k in atTop, graphPt d (θn (φn k)) y ∈ Metric.thickening ρ (graph φ) :=
      htend_y.eventually hnhds
    have hle_ev : ∀ᶠ k in atTop, y ≤ upperOffset φ ρ (θn (φn k)) := by
      filter_upwards [hev] with k hk
      exact le_csSup (upperOffset_set_bddAbove_of_continuous hφ hρ.le (θn (φn k)))
        ((mem_upperOffset_support_iff hρ).mpr hk)
    have hy_le_L : y ≤ L := ge_of_tendsto hL_tend hle_ev
    linarith
  have hL_eq : L = upperOffset φ ρ θ₀ := le_antisymm hL_le hle_L
  have hdiff_tend : Tendsto (fun k ↦ |upperOffset φ ρ (θn (φn k)) - upperOffset φ ρ θ₀|)
      atTop (𝓝 0) := by
    have hsub := hL_tend.sub (tendsto_const_nhds (x := upperOffset φ ρ θ₀))
    have habs := hsub.abs
    simpa [hL_eq] using habs
  have hlt_ev : ∀ᶠ k in atTop, |upperOffset φ ρ (θn (φn k)) - upperOffset φ ρ θ₀| < ε :=
    hdiff_tend.eventually (gt_mem_nhds hε)
  obtain ⟨k, hk⟩ := hlt_ev.exists
  linarith [hθn_val (φn k)]

/-- For a continuous function `φ : ℝ^d → ℝ` and `ρ > 0`, `upperOffsetSet (graph φ) ρ` coincides
with the connected component of `(0, φ_ρ(0))` in `frontier (Metric.thickening ρ (graph φ))`. -/
theorem upperOffsetSet_eq_connectedComponent {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : Continuous φ) {ρ : ℝ} (hρ : 0 < ρ) :
    upperOffsetSet (graph φ) ρ =
      Subtype.val '' connectedComponent
        (⟨graphPt d 0 (upperOffset φ ρ 0),
          graphPt_upperOffset_mem_frontier hφ hρ 0⟩ :
          ↥(frontier (Metric.thickening ρ (graph φ)))) := by
  have heq := upperOffsetSet_graph_eq hφ hρ
  rw [heq]
  set F := frontier (Metric.thickening ρ (graph φ))
  have hsub : graph (upperOffset φ ρ) ⊆ F := by
    rw [← heq]
    intro p hp
    exact hp.1
  have hcont_uo : Continuous (upperOffset φ ρ) := isContinuous_upperOffset hφ hρ
  have hconn_graph : IsPreconnected (graph (upperOffset φ ρ)) := by
    rw [graph_eq_range, ← Set.image_univ]
    exact isPreconnected_univ.image _ (continuous_graph_embed hcont_uo).continuousOn
  have hzero_mem : graphPt d 0 (upperOffset φ ρ 0) ∈ graph (upperOffset φ ρ) :=
    graphPt_self_mem_graph (upperOffset φ ρ) 0
  set p₀ : ↥F := ⟨graphPt d 0 (upperOffset φ ρ 0), hsub hzero_mem⟩
  have hpre_sub : (Subtype.val ⁻¹' graph (upperOffset φ ρ) : Set ↥F) ⊆ connectedComponent p₀ := by
    refine IsPreconnected.subset_connectedComponent ?_ hzero_mem
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
      Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub]
    exact hconn_graph
  have hupper_eq : {p : ↥F | φ (paramProj d p.1) < heightProj d p.1} =
      Subtype.val ⁻¹' graph (upperOffset φ ρ) := by
    ext ⟨p, hpF⟩
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_graph_iff]
    constructor
    · intro hgt
      have hp_cl : graphPt d (paramProj d p) (heightProj d p) ∈
          closure (Metric.thickening ρ (graph φ)) := by
        rw [graphPt_paramProj_heightProj]
        exact frontier_subset_closure hpF
      have hle : heightProj d p ≤ upperOffset φ ρ (paramProj d p) :=
        height_le_upperOffset_of_mem_closure hφ hρ hp_cl
      refine le_antisymm hle ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨y', hy'_mem, hy'_gt⟩ :=
        exists_lt_of_lt_csSup (upperOffset_set_nonempty hρ (paramProj d p)) hlt
      rcases hy'_mem with ⟨θ', hθ'_lt⟩
      have hmem_p : p ∈ Metric.thickening ρ (graph φ) := by
        rw [← graphPt_paramProj_heightProj p, graphPt_mem_thickening_iff hρ.le]
        rcases le_or_gt (φ θ') (heightProj d p) with hle' | hgt'
        · refine ⟨graphPt d θ' (φ θ'), graphPt_self_mem_graph φ θ', ?_⟩
          simp only [paramProj_graphPt, heightProj_graphPt]
          have h1 : 0 ≤ heightProj d p - φ θ' := sub_nonneg.mpr hle'
          have h2 : heightProj d p - φ θ' < y' - φ θ' := by linarith
          have hsq : (heightProj d p - φ θ') ^ 2 < (y' - φ θ') ^ 2 := by nlinarith
          linarith
        · set θ₀ := paramProj d p
          set g : ℝ → ℝ := fun t ↦ φ ((1 - t) • θ₀ + t • θ')
          have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
            (hφ.comp (((continuous_const.sub continuous_id).smul continuous_const).add
              (continuous_id.smul continuous_const))).continuousOn
          have hg0 : g 0 = φ θ₀ := by simp [g]
          have hg1 : g 1 = φ θ' := by simp [g]
          have hmem_iv : heightProj d p ∈ Set.Icc (g 0) (g 1) := ⟨by linarith, by linarith⟩
          obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc zero_le_one hg_cont hmem_iv
          set θ'' := (1 - t) • θ₀ + t • θ'
          have hsub : θ'' - θ₀ = t • (θ' - θ₀) := by simp only [θ'']; module
          have hnorm_lt : ‖θ'' - θ₀‖ < ρ := by
            have hnorm' : ‖θ' - θ₀‖ < ρ := by
              have : ‖θ' - θ₀‖ ^ 2 < ρ ^ 2 := by nlinarith [sq_nonneg (y' - φ θ')]
              nlinarith [norm_nonneg (θ' - θ₀)]
            rw [hsub, norm_smul, Real.norm_of_nonneg ht_mem.1]
            calc t * ‖θ' - θ₀‖ ≤ 1 * ‖θ' - θ₀‖ := by
                  gcongr; exact ht_mem.2
              _ < ρ := by linarith
          refine ⟨graphPt d θ'' (φ θ''), graphPt_self_mem_graph φ θ'', ?_⟩
          simp only [paramProj_graphPt, heightProj_graphPt]
          have hφ_eq : φ θ'' = heightProj d p := ht_eq
          rw [hφ_eq, sub_self, zero_pow two_ne_zero, add_zero]
          nlinarith [norm_nonneg (θ'' - θ₀)]
      exact hpF.2 (by rw [Metric.isOpen_thickening.interior_eq]; exact hmem_p)
    · intro hp_eq
      rw [hp_eq]
      have hbdd := upperOffset_set_bddAbove_of_continuous hφ hρ.le (paramProj d p)
      have hge := add_radius_le_upperOffset hρ (paramProj d p) hbdd
      linarith
  have hlower_eq : {p : ↥F | heightProj d p.1 < φ (paramProj d p.1)} =
      (Subtype.val ⁻¹' graph (upperOffset φ ρ))ᶜ := by
    ext ⟨p, hpF⟩
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    have hp_mem : ⟨p, hpF⟩ ∈ Subtype.val ⁻¹' graph (upperOffset φ ρ) ↔
        φ (paramProj d p) < heightProj d p := by
      rw [← hupper_eq]
      rfl
    rw [hp_mem]
    have hne : heightProj d p ≠ φ (paramProj d p) := by
      intro heq
      have hp_in_graph : p ∈ graph φ := heq
      have hp_in_thick : p ∈ Metric.thickening ρ (graph φ) :=
        Metric.self_subset_thickening hρ _ hp_in_graph
      exact hpF.2 (by rw [Metric.isOpen_thickening.interior_eq]; exact hp_in_thick)
    constructor
    · intro hlt hgt; linarith
    · intro hnot; exact lt_of_le_of_ne (not_lt.mp hnot) hne
  have hopen_upper : IsOpen (Subtype.val ⁻¹' graph (upperOffset φ ρ) : Set ↥F) := by
    rw [← hupper_eq]
    exact isOpen_lt (hφ.comp ((paramProj d).continuous.comp continuous_subtype_val))
      ((heightProj d).continuous.comp continuous_subtype_val)
  have hopen_lower : IsOpen (Subtype.val ⁻¹' graph (upperOffset φ ρ) : Set ↥F)ᶜ := by
    rw [← hlower_eq]
    exact isOpen_lt ((heightProj d).continuous.comp continuous_subtype_val)
      (hφ.comp ((paramProj d).continuous.comp continuous_subtype_val))
  have hcomp_sub : connectedComponent p₀ ⊆ Subtype.val ⁻¹' graph (upperOffset φ ρ) :=
    isPreconnected_connectedComponent.subset_left_of_subset_union hopen_upper hopen_lower
      disjoint_compl_right (by rw [Set.union_compl_self]; exact Set.subset_univ _)
      ⟨p₀, mem_connectedComponent, hzero_mem⟩
  have heq_sub : connectedComponent p₀ = Subtype.val ⁻¹' graph (upperOffset φ ρ) :=
    le_antisymm hcomp_sub hpre_sub
  rw [heq_sub, Subtype.image_preimage_coe, Set.inter_eq_right.mpr hsub]

end OffsetManifold

end Papers.arxiv_2505_19527
