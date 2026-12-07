module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Sipione, Giacomo Como, "On the
   Stability of Dynamical Multi-Commodity Flow Networks", arXiv:2508.17804,
   https://arxiv.org/abs/2508.17804. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Directed Multigraphs, Supply/Demand Functions, and Routing Matrices

Infrastructure definitions and properties for multi-commodity transportation networks:

1. **Directed multigraph topology**: `DirectedMultigraph` with external-world node `world`,
   on-ramps (`onRamps`), off-ramps (`offRamps`), and internal adjacent link pairs
   (`adjacentPairs`).
2. **Supply and demand functions**: `IsSupplyFunction`, `IsDemandFunction`, monotonicity,
   injectivity, image convexity, inverse demand `invDemand` with continuity and convexity
   transfer, and `linearDemand` / `affineSupply`.
3. **Routing matrices**: `IsRoutingMatrix`, row-substochasticity, Schur stability
   `Matrix.perronRoot R < 1`, Neumann-series invertibility and nonnegativity for `1 - R` and
   `1 - Rᵀ`, and positive weight `lyapunovWeight`.

## Main declarations

* `Papers.arxiv_2508_17804.DirectedMultigraph`,
  `Papers.arxiv_2508_17804.DirectedMultigraph.onRamps`,
  `Papers.arxiv_2508_17804.DirectedMultigraph.offRamps`,
  `Papers.arxiv_2508_17804.DirectedMultigraph.adjacentPairs`.
* `Papers.arxiv_2508_17804.IsSupplyFunction`, `Papers.arxiv_2508_17804.IsDemandFunction`,
  `Papers.arxiv_2508_17804.invDemand`, `Papers.arxiv_2508_17804.linearDemand`,
  `Papers.arxiv_2508_17804.affineSupply`.
* `Papers.arxiv_2508_17804.IsRoutingMatrix`, `Papers.arxiv_2508_17804.lyapunovWeight`.

## Source correspondence

Corresponds to `multicommodity-stability-revised.tex`
(`arXiv:2508.17804v1`):
* Section II.A (directed multigraph topology): `DirectedMultigraph`,
  `DirectedMultigraph.onRamps`, `DirectedMultigraph.offRamps`,
  `DirectedMultigraph.adjacentPairs`.
* Section II.A, Assumption 1 and Example 1: `IsSupplyFunction`, `IsDemandFunction`,
  `invDemand`, `linearDemand`, `affineSupply`.
* Section II.A, Assumption 2 and Schur stability: `IsRoutingMatrix`,
  `IsRoutingMatrix.perronRoot_lt_one`, `IsRoutingMatrix.isUnit_one_sub`,
  `IsRoutingMatrix.hasSum_pow_inv_one_sub`, `IsRoutingMatrix.inv_one_sub_nonneg`,
  `lyapunovWeight`.
-/

public section

open scoped Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2508_17804

/-! ### 1. Directed multigraph topology -/

/-- A loopless directed multigraph topology with a distinguished external-world node `world`. -/
@[ext]
structure DirectedMultigraph (V E : Type*) where
  /-- Tail node of each directed link. -/
  tail : E → V
  /-- Head node of each directed link. -/
  head : E → V
  /-- Absence of self-loops on links. -/
  tail_ne_head : ∀ i : E, tail i ≠ head i
  /-- Distinguished node representing the external world. -/
  world : V

namespace DirectedMultigraph

variable {V E : Type*}

/-- On-ramp links originating at `G.world`. -/
def onRamps (G : DirectedMultigraph V E) : Set E := {i | G.tail i = G.world}
theorem onRamps_def (G : DirectedMultigraph V E) : G.onRamps = {i | G.tail i = G.world} := by rfl
@[simp, grind =] theorem mem_onRamps_iff {G : DirectedMultigraph V E} {i : E} :
    i ∈ G.onRamps ↔ G.tail i = G.world := Iff.rfl

/-- Off-ramp links terminating at `G.world`. -/
def offRamps (G : DirectedMultigraph V E) : Set E := {i | G.head i = G.world}
theorem offRamps_def (G : DirectedMultigraph V E) : G.offRamps = {i | G.head i = G.world} := by rfl
@[simp, grind =] theorem mem_offRamps_iff {G : DirectedMultigraph V E} {i : E} :
    i ∈ G.offRamps ↔ G.head i = G.world := Iff.rfl

/-- Ordered pairs `(i, j)` of links meeting at an internal node `G.head i = G.tail j ≠ G.world`. -/
def adjacentPairs (G : DirectedMultigraph V E) : Set (E × E) :=
  {p | G.head p.1 = G.tail p.2 ∧ G.head p.1 ≠ G.world}
theorem adjacentPairs_def (G : DirectedMultigraph V E) :
    G.adjacentPairs = {p | G.head p.1 = G.tail p.2 ∧ G.head p.1 ≠ G.world} := by rfl
@[grind =] theorem mem_adjacentPairs_iff {G : DirectedMultigraph V E} {p : E × E} :
    p ∈ G.adjacentPairs ↔ G.head p.1 = G.tail p.2 ∧ G.head p.1 ≠ G.world := Iff.rfl

/-- On-ramps and off-ramps are disjoint because `G` has no self-loops. -/
theorem disjoint_onRamps_offRamps (G : DirectedMultigraph V E) : Disjoint G.onRamps G.offRamps :=
  Set.disjoint_left.mpr fun i hion hioff ↦ G.tail_ne_head i (hion.trans hioff.symm)
theorem notMem_offRamps_of_mem_onRamps {G : DirectedMultigraph V E} {i : E} (hi : i ∈ G.onRamps) :
    i ∉ G.offRamps := Set.disjoint_left.mp G.disjoint_onRamps_offRamps hi
theorem notMem_onRamps_of_mem_offRamps {G : DirectedMultigraph V E} {i : E} (hi : i ∈ G.offRamps) :
    i ∉ G.onRamps := Set.disjoint_right.mp G.disjoint_onRamps_offRamps hi
theorem fst_notMem_offRamps_of_mem_adjacentPairs {G : DirectedMultigraph V E} {p : E × E}
    (hp : p ∈ G.adjacentPairs) : p.1 ∉ G.offRamps := hp.2
theorem snd_notMem_onRamps_of_mem_adjacentPairs {G : DirectedMultigraph V E} {p : E × E}
    (hp : p ∈ G.adjacentPairs) : p.2 ∉ G.onRamps := fun h ↦ hp.2 (hp.1.trans h)
/-- Adjacent links are distinct; in particular `(i, i) ∉ G.adjacentPairs`. -/
theorem ne_of_mem_adjacentPairs {G : DirectedMultigraph V E} {i j : E}
    (hp : (i, j) ∈ G.adjacentPairs) : i ≠ j := fun h ↦ G.tail_ne_head i (h ▸ hp.1.symm)
theorem self_notMem_adjacentPairs (G : DirectedMultigraph V E) (i : E) :
    (i, i) ∉ G.adjacentPairs := fun hp ↦ G.ne_of_mem_adjacentPairs hp rfl

end DirectedMultigraph

/-! ### 2. Supply and demand functions, inverse demand, and affine-linear examples -/

/-- A supply function on `[0, ∞)` is nonnegative, Lipschitz continuous, strictly positive at `0`,
and antitone on `[0, ∞)`. -/
def IsSupplyFunction (s : ℝ → ℝ) : Prop :=
  (∀ ξ ≥ 0, 0 ≤ s ξ) ∧ (∃ L : ℝ≥0, LipschitzOnWith L s (Set.Ici 0)) ∧
    0 < s 0 ∧ AntitoneOn s (Set.Ici 0)
theorem isSupplyFunction_def (s : ℝ → ℝ) :
    IsSupplyFunction s ↔ (∀ ξ ≥ 0, 0 ≤ s ξ) ∧ (∃ L : ℝ≥0, LipschitzOnWith L s (Set.Ici 0)) ∧
      0 < s 0 ∧ AntitoneOn s (Set.Ici 0) := Iff.rfl
@[grind =] theorem isSupplyFunction_iff {s : ℝ → ℝ} :
    IsSupplyFunction s ↔ (∀ ξ ≥ 0, 0 ≤ s ξ) ∧ (∃ L : ℝ≥0, LipschitzOnWith L s (Set.Ici 0)) ∧
      0 < s 0 ∧ AntitoneOn s (Set.Ici 0) := Iff.rfl

namespace IsSupplyFunction

variable {s : ℝ → ℝ}

theorem nonneg (hs : IsSupplyFunction s) {ξ : ℝ} (hξ : 0 ≤ ξ) : 0 ≤ s ξ := hs.1 ξ hξ
theorem lipschitzOnWith (hs : IsSupplyFunction s) :
    ∃ L : ℝ≥0, LipschitzOnWith L s (Set.Ici 0) := hs.2.1
theorem pos_zero (hs : IsSupplyFunction s) : 0 < s 0 := hs.2.2.1
theorem antitoneOn (hs : IsSupplyFunction s) : AntitoneOn s (Set.Ici 0) := hs.2.2.2
/-- Continuity of `s` on `[0, ∞)`. -/
theorem continuousOn (hs : IsSupplyFunction s) : ContinuousOn s (Set.Ici 0) :=
  let ⟨_, hL⟩ := hs.lipschitzOnWith; hL.continuousOn
/-- Upper bound `s ξ ≤ s 0` for all `ξ ≥ 0`. -/
theorem le_zero_apply (hs : IsSupplyFunction s) {ξ : ℝ} (hξ : 0 ≤ ξ) : s ξ ≤ s 0 :=
  hs.antitoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hξ hξ

end IsSupplyFunction

/-- Local Lipschitz continuity of a real-valued function on bounded intervals `[0, r]` (`r ≥ 0`). -/
def IsLocallyLipschitzOnIci (f : ℝ → ℝ) : Prop :=
  ∀ r ≥ 0, ∃ L : ℝ≥0, LipschitzOnWith L f (Set.Icc 0 r)
theorem isLocallyLipschitzOnIci_def (f : ℝ → ℝ) :
    IsLocallyLipschitzOnIci f ↔ ∀ r ≥ 0, ∃ L : ℝ≥0, LipschitzOnWith L f (Set.Icc 0 r) := Iff.rfl
@[grind =] theorem isLocallyLipschitzOnIci_iff {f : ℝ → ℝ} :
    IsLocallyLipschitzOnIci f ↔ ∀ r ≥ 0, ∃ L : ℝ≥0, LipschitzOnWith L f (Set.Icc 0 r) := Iff.rfl
theorem IsLocallyLipschitzOnIci.lipschitzOnWith_Icc {f : ℝ → ℝ} (hf : IsLocallyLipschitzOnIci f)
    {r : ℝ} (hr : 0 ≤ r) : ∃ L : ℝ≥0, LipschitzOnWith L f (Set.Icc 0 r) :=
  (isLocallyLipschitzOnIci_iff.mp hf) r hr

/-- A demand function vanishes at `0` and has strictly positive derivative within `[0, ∞)` at every
`ξ ≥ 0` (Assumption 1(ii)). -/
def IsDemandFunction (d : ℝ → ℝ) : Prop :=
  d 0 = 0 ∧ ∀ ξ ≥ 0, ∃ d' > 0, HasDerivWithinAt d d' (Set.Ici 0) ξ
theorem isDemandFunction_def (d : ℝ → ℝ) :
    IsDemandFunction d ↔ d 0 = 0 ∧ ∀ ξ ≥ 0, ∃ d' > 0, HasDerivWithinAt d d' (Set.Ici 0) ξ :=
  Iff.rfl
@[grind =] theorem isDemandFunction_iff {d : ℝ → ℝ} :
    IsDemandFunction d ↔ d 0 = 0 ∧ ∀ ξ ≥ 0, ∃ d' > 0, HasDerivWithinAt d d' (Set.Ici 0) ξ :=
  Iff.rfl

namespace IsDemandFunction

variable {d : ℝ → ℝ}

theorem apply_zero (hd : IsDemandFunction d) : d 0 = 0 := hd.1
/-- Continuity of a demand function on `[0, ∞)`. -/
theorem continuousOn (hd : IsDemandFunction d) : ContinuousOn d (Set.Ici 0) :=
  fun ξ hξ ↦ let ⟨_, _, hd'⟩ := hd.2 ξ hξ; hd'.continuousWithinAt
/-- At every strictly positive density `ξ > 0`, `d` has a strictly positive two-sided derivative. -/
theorem hasDerivAt_of_pos (hd : IsDemandFunction d) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ d' > 0, HasDerivAt d d' ξ :=
  let ⟨d', hd'_pos, hd'⟩ := hd.2 ξ hξ.le; ⟨d', hd'_pos, hd'.hasDerivAt (Ici_mem_nhds hξ)⟩

/-- If a demand function has continuous derivative within `[0, ∞)` on `[0, r]`, then it is
Lipschitz on `[0, r]`. -/
theorem lipschitzOnWith_Icc (hd : IsDemandFunction d) {r : ℝ} (hr : 0 ≤ r)
    (hc : ContinuousOn (derivWithin d (Set.Ici 0)) (Set.Icc 0 r)) :
    ∃ L : ℝ≥0, LipschitzOnWith L d (Set.Icc 0 r) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hr⟩)
  refine ⟨⟨C, hC_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  have hbound : ∀ a b, a ∈ Set.Icc 0 r → b ∈ Set.Icc 0 r → a < b →
      dist (d a) (d b) ≤ C * dist a b := by
    intro a b ha hb hab
    have hcont : ContinuousOn d (Set.Icc a b) :=
      hd.continuousOn.mono fun z hz ↦ ha.1.trans hz.1
    have hder : ∀ z ∈ Set.Ioo a b, HasDerivAt d (derivWithin d (Set.Ici 0) z) z := by
      intro z hz
      have hz_pos : 0 < z := ha.1.trans_lt hz.1
      obtain ⟨d', _, hd'⟩ := hd.hasDerivAt_of_pos hz_pos
      have hdw : derivWithin d (Set.Ici 0) z = d' := by
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds hz_pos), hd'.deriv]
      rwa [hdw]
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      exists_hasDerivAt_eq_slope d (derivWithin d (Set.Ici 0)) hab hcont hder
    have hc_Icc : c ∈ Set.Icc 0 r := ⟨ha.1.trans hc_mem.1.le, hc_mem.2.le.trans hb.2⟩
    have hnorm_c : |derivWithin d (Set.Ici 0) c| ≤ C := by
      simpa only [Real.norm_eq_abs] using hC c hc_Icc
    have hslope : d b - d a = derivWithin d (Set.Ici 0) c * (b - a) := by
      rw [hc_eq, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm (d a) (d b), hslope, abs_mul, abs_sub_comm a b]
    exact mul_le_mul_of_nonneg_right hnorm_c (abs_nonneg _)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hbound x y hx hy hxy
  · simp
  · rw [dist_comm (d x) (d y), dist_comm x y]
    exact hbound y x hy hx hyx

/-- Strict monotonicity of a demand function on `[0, ∞)`. -/
theorem strictMonoOn (hd : IsDemandFunction d) : StrictMonoOn d (Set.Ici 0) := by
  classical
  let f' : ℝ → ℝ := fun x ↦ if hx : 0 ≤ x then (hd.2 x hx).choose else 1
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) hd.continuousOn (f' := f') ?_ ?_
  · intro x hx
    have hx0 : 0 ≤ x := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hx)
    simpa only [f', hx0, ↓reduceDIte] using (hd.2 x hx0).choose_spec.2.mono interior_subset
  · intro x hx
    have hx0 : 0 ≤ x := le_of_lt (by simpa only [interior_Ici, Set.mem_Ioi] using hx)
    simpa only [f', hx0, ↓reduceDIte] using (hd.2 x hx0).choose_spec.1

theorem monotoneOn (hd : IsDemandFunction d) : MonotoneOn d (Set.Ici 0) :=
  hd.strictMonoOn.monotoneOn
theorem injOn (hd : IsDemandFunction d) : Set.InjOn d (Set.Ici 0) := hd.strictMonoOn.injOn
theorem nonneg (hd : IsDemandFunction d) {ξ : ℝ} (hξ : 0 ≤ ξ) : 0 ≤ d ξ :=
  hd.apply_zero ▸ hd.monotoneOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hξ hξ
theorem pos_of_pos (hd : IsDemandFunction d) {ξ : ℝ} (hξ : 0 < ξ) : 0 < d ξ :=
  hd.apply_zero ▸ hd.strictMonoOn (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hξ.le hξ
/-- On `[0, ∞)`, `d ξ = 0` holds if and only if `ξ = 0`. -/
theorem eq_zero_iff_of_nonneg (hd : IsDemandFunction d) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    d ξ = 0 ↔ ξ = 0 :=
  ⟨fun h ↦ hd.injOn hξ (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (h.trans hd.apply_zero.symm),
    fun h ↦ h ▸ hd.apply_zero⟩
theorem zero_mem_image_Ici (hd : IsDemandFunction d) : 0 ∈ d '' Set.Ici 0 :=
  ⟨0, le_rfl, hd.apply_zero⟩
theorem nonneg_of_mem_image_Ici (hd : IsDemandFunction d) {ζ : ℝ} (hζ : ζ ∈ d '' Set.Ici 0) :
    0 ≤ ζ := by obtain ⟨ξ, hξ, rfl⟩ := hζ; exact hd.nonneg hξ

/-- Downward closure of `d '' Set.Ici 0` inside `[0, ∞)` by the intermediate value theorem. -/
theorem mem_image_Ici_of_le (hd : IsDemandFunction d) {ζ η : ℝ}
    (hζ0 : 0 ≤ ζ) (hζη : ζ ≤ η) (hη : η ∈ d '' Set.Ici 0) : ζ ∈ d '' Set.Ici 0 := by
  obtain ⟨ξ, hξ, rfl⟩ := hη
  obtain ⟨c, hc, rfl⟩ := intermediate_value_Icc hξ (hd.continuousOn.mono Set.Icc_subset_Ici_self)
    ⟨hd.apply_zero.symm ▸ hζ0, hζη⟩
  exact ⟨c, hc.1, rfl⟩

/-- The demand range `d '' Set.Ici 0` is convex. -/
theorem convex_image_Ici (hd : IsDemandFunction d) : Convex ℝ (d '' Set.Ici 0) := by
  intro x hx y hy a b ha hb hab; simp only [smul_eq_mul]
  have hcomb0 : 0 ≤ a * x + b * y :=
    add_nonneg (mul_nonneg ha (hd.nonneg_of_mem_image_Ici hx))
      (mul_nonneg hb (hd.nonneg_of_mem_image_Ici hy))
  have hle : a * x + b * y ≤ max x y := calc
    a * x + b * y ≤ a * max x y + b * max x y :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left x y) ha)
        (mul_le_mul_of_nonneg_left (le_max_right x y) hb)
    _ = (a + b) * max x y := (add_mul a b _).symm
    _ = max x y := by rw [hab, one_mul]
  rcases max_choice x y with hmax | hmax
  · exact hd.mem_image_Ici_of_le hcomb0 (le_trans hle (le_of_eq hmax)) hx
  · exact hd.mem_image_Ici_of_le hcomb0 (le_trans hle (le_of_eq hmax)) hy

end IsDemandFunction

/-- Inverse of a demand function `d` on `[0, ∞)`, defined via `Function.invFunOn d (Set.Ici 0)`. -/
noncomputable def invDemand (d : ℝ → ℝ) (ζ : ℝ) : ℝ := Function.invFunOn d (Set.Ici 0) ζ
theorem invDemand_def (d : ℝ → ℝ) (ζ : ℝ) :
    invDemand d ζ = Function.invFunOn d (Set.Ici 0) ζ := by rfl
theorem invDemand_nonneg {d : ℝ → ℝ} {ζ : ℝ} (hζ : ζ ∈ d '' Set.Ici 0) : 0 ≤ invDemand d ζ :=
  Function.invFunOn_mem hζ
theorem apply_invDemand {d : ℝ → ℝ} {ζ : ℝ} (hζ : ζ ∈ d '' Set.Ici 0) : d (invDemand d ζ) = ζ :=
  Function.invFunOn_eq hζ
@[simp] theorem invDemand_apply_of_nonneg {d : ℝ → ℝ} (hd : IsDemandFunction d) {ξ : ℝ}
    (hξ : 0 ≤ ξ) : invDemand d (d ξ) = ξ := hd.injOn.leftInvOn_invFunOn hξ
@[simp] theorem invDemand_zero {d : ℝ → ℝ} (hd : IsDemandFunction d) : invDemand d 0 = 0 := by
  have h := invDemand_apply_of_nonneg hd le_rfl; rwa [hd.apply_zero] at h
/-- Equivalence `invDemand d ζ = ξ ↔ ζ = d ξ` for `ζ ∈ d '' Set.Ici 0` and `ξ ≥ 0`. -/
theorem invDemand_eq_iff {d : ℝ → ℝ} (hd : IsDemandFunction d) {ζ ξ : ℝ}
    (hζ : ζ ∈ d '' Set.Ici 0) (hξ : 0 ≤ ξ) : invDemand d ζ = ξ ↔ ζ = d ξ :=
  ⟨fun h ↦ by rw [← h, apply_invDemand hζ], fun h ↦ by rw [h, invDemand_apply_of_nonneg hd hξ]⟩

/-- Strict monotonicity of `invDemand d` on `d '' Set.Ici 0`. -/
theorem strictMonoOn_invDemand {d : ℝ → ℝ} (hd : IsDemandFunction d) :
    StrictMonoOn (invDemand d) (d '' Set.Ici 0) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ hlt; by_contra! hle
  have hmono := hd.monotoneOn (invDemand_nonneg hζ₂) (invDemand_nonneg hζ₁) hle
  rw [apply_invDemand hζ₂, apply_invDemand hζ₁] at hmono; exact hlt.not_ge hmono

/-- Continuity of `invDemand d` on `d '' Set.Ici 0`. -/
theorem continuousOn_invDemand {d : ℝ → ℝ} (hd : IsDemandFunction d) :
    ContinuousOn (invDemand d) (d '' Set.Ici 0) := by
  have hord : Set.OrdConnected (d '' Set.Ici 0) := hd.convex_image_Ici.ordConnected
  let _ : OrderTopology ↥(d '' Set.Ici 0) := orderTopology_of_ordConnected (ht := hord)
  let e : Set.Ici (0 : ℝ) ≃o d '' Set.Ici 0 := hd.strictMonoOn.orderIso d (Set.Ici 0)
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (d '' Set.Ici 0).domRestrict (invDemand d) = Subtype.val ∘ e.symm := by
    ext z
    have hz : d (e.symm z).1 = z.1 := congr_arg Subtype.val (e.apply_symm_apply z)
    exact hd.injOn (invDemand_nonneg z.2) (e.symm z).2 ((apply_invDemand z.2).trans hz.symm)
  rw [heq]; exact continuous_subtype_val.comp e.symm.continuous

/-- If a demand function `d` is concave on `[0, ∞)`, then `invDemand d` is convex on
`d '' Set.Ici 0`. -/
theorem convexOn_invDemand_of_concaveOn {d : ℝ → ℝ} (hd : IsDemandFunction d)
    (hconc : ConcaveOn ℝ (Set.Ici 0) d) : ConvexOn ℝ (d '' Set.Ici 0) (invDemand d) := by
  refine ⟨hd.convex_image_Ici, fun ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a * ζ₁ + b * ζ₂ ∈ d '' Set.Ici 0 := hd.convex_image_Ici hζ₁ hζ₂ ha hb hab
  have hξ₁ : invDemand d ζ₁ ∈ Set.Ici (0 : ℝ) := invDemand_nonneg hζ₁
  have hξ₂ : invDemand d ζ₂ ∈ Set.Ici (0 : ℝ) := invDemand_nonneg hζ₂
  have hξ_comb : a * invDemand d ζ₁ + b * invDemand d ζ₂ ∈ Set.Ici (0 : ℝ) :=
    convex_Ici 0 hξ₁ hξ₂ ha hb hab
  have hd_le : d (invDemand d (a * ζ₁ + b * ζ₂)) ≤
      d (a * invDemand d ζ₁ + b * invDemand d ζ₂) := by
    simpa only [smul_eq_mul, apply_invDemand hcomb, apply_invDemand hζ₁, apply_invDemand hζ₂] using
      hconc.2 hξ₁ hξ₂ ha hb hab
  exact (hd.strictMonoOn.le_iff_le (invDemand_nonneg hcomb) hξ_comb).mp hd_le

/-- Linear demand function `ξ ↦ β * ξ`. -/
def linearDemand (β : ℝ) (ξ : ℝ) : ℝ := β * ξ
theorem linearDemand_def (β ξ : ℝ) : linearDemand β ξ = β * ξ := by rfl
@[simp, grind =] theorem linearDemand_apply (β ξ : ℝ) : linearDemand β ξ = β * ξ := by rfl

/-- Truncated affine supply function `ξ ↦ max 0 (γ - α * ξ)`. -/
def affineSupply (γ α : ℝ) (ξ : ℝ) : ℝ := max 0 (γ - α * ξ)
theorem affineSupply_def (γ α ξ : ℝ) : affineSupply γ α ξ = max 0 (γ - α * ξ) := by rfl
@[simp, grind =] theorem affineSupply_apply (γ α ξ : ℝ) :
    affineSupply γ α ξ = max 0 (γ - α * ξ) := by rfl
/-- In the unsaturated regime `α * ξ ≤ γ`, `affineSupply γ α ξ = γ - α * ξ`. -/
theorem affineSupply_eq_sub_of_le {γ α ξ : ℝ} (h : α * ξ ≤ γ) :
    affineSupply γ α ξ = γ - α * ξ := max_eq_right (sub_nonneg.mpr h)

/-- For `0 ≤ β`, `linearDemand β` is `β.toNNReal`-Lipschitz on `[0, ∞)`. -/
theorem lipschitzOnWith_linearDemand {β : ℝ} (hβ : 0 ≤ β) :
    LipschitzOnWith β.toNNReal (linearDemand β) (Set.Ici 0) := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x _ y _
  rw [Real.coe_toNNReal β hβ, Real.dist_eq, Real.dist_eq, linearDemand_apply, linearDemand_apply,
    ← mul_sub, abs_mul, abs_of_nonneg hβ]

/-- For `0 ≤ β`, `linearDemand β` satisfies `IsLocallyLipschitzOnIci`. -/
theorem isLocallyLipschitzOnIci_linearDemand {β : ℝ} (hβ : 0 ≤ β) :
    IsLocallyLipschitzOnIci (linearDemand β) :=
  fun _ _ ↦ ⟨β.toNNReal, (lipschitzOnWith_linearDemand hβ).mono Set.Icc_subset_Ici_self⟩

/-- `linearDemand β` is a demand function if and only if `0 < β`. -/
theorem isDemandFunction_linearDemand_iff {β : ℝ} :
    IsDemandFunction (linearDemand β) ↔ 0 < β := by
  refine ⟨fun hd ↦ by simpa only [linearDemand_apply, mul_one] using hd.pos_of_pos zero_lt_one,
    fun hβ ↦ ⟨mul_zero β, fun ξ _ ↦ ⟨β, hβ, ?_⟩⟩⟩
  have hd1 : HasDerivAt (linearDemand β) (β * 1) ξ := (hasDerivAt_id ξ).const_mul β
  rw [mul_one] at hd1; exact hd1.hasDerivWithinAt

/-- For `0 < β`, `linearDemand β` maps `[0, ∞)` onto `[0, ∞)`. -/
theorem image_Ici_linearDemand {β : ℝ} (hβ : 0 < β) :
    linearDemand β '' Set.Ici 0 = Set.Ici 0 := by
  ext ζ; simp only [Set.mem_image, Set.mem_Ici, linearDemand_apply]
  exact ⟨fun ⟨ξ, hξ, heq⟩ ↦ heq ▸ mul_nonneg hβ.le hξ,
    fun hζ ↦ ⟨ζ / β, div_nonneg hζ hβ.le, mul_div_cancel₀ ζ hβ.ne'⟩⟩

/-- For `0 < β` and `0 ≤ ζ`, `invDemand (linearDemand β) ζ = ζ / β`. -/
theorem invDemand_linearDemand {β ζ : ℝ} (hβ : 0 < β) (hζ : 0 ≤ ζ) :
    invDemand (linearDemand β) ζ = ζ / β := by
  have hd : IsDemandFunction (linearDemand β) := isDemandFunction_linearDemand_iff.mpr hβ
  calc invDemand (linearDemand β) ζ
      = invDemand (linearDemand β) (linearDemand β (ζ / β)) := by
          rw [linearDemand_apply, mul_div_cancel₀ ζ hβ.ne']
    _ = ζ / β := invDemand_apply_of_nonneg hd (div_nonneg hζ hβ.le)

/-- `linearDemand β` is concave on `[0, ∞)` for every `β : ℝ`. -/
theorem concaveOn_linearDemand (β : ℝ) : ConcaveOn ℝ (Set.Ici 0) (linearDemand β) :=
  ⟨convex_Ici 0, fun x _ y _ a b _ _ _ ↦ by simp only [smul_eq_mul, linearDemand_apply]; linarith⟩

/-- For `0 < γ` and `0 ≤ α`, `affineSupply γ α` satisfies `IsSupplyFunction`. -/
theorem isSupplyFunction_affineSupply {γ α : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α) :
    IsSupplyFunction (affineSupply γ α) := by
  refine ⟨fun _ _ ↦ le_max_left 0 _, ⟨α.toNNReal, ?_⟩, ?_, ?_⟩
  · rw [lipschitzOnWith_iff_dist_le_mul]; intro x _ y _
    rw [Real.coe_toNNReal α hα, Real.dist_eq, Real.dist_eq, affineSupply_apply, affineSupply_apply]
    have hsub : ∀ u v : ℝ, max 0 u - max 0 v ≤ |u - v| := fun u v ↦
      sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left 0 v, abs_nonneg (u - v)])
        (by linarith [le_max_right 0 v, le_abs_self (u - v)]))
    have hmax : |max 0 (γ - α * x) - max 0 (γ - α * y)| ≤ |(γ - α * x) - (γ - α * y)| :=
      abs_sub_le_iff.mpr ⟨hsub _ _, by rw [abs_sub_comm]; exact hsub _ _⟩
    refine hmax.trans ?_
    have hring : (γ - α * x) - (γ - α * y) = -α * (x - y) := by ring
    rw [hring, abs_mul, abs_neg, abs_of_nonneg hα]
  · simp only [affineSupply_apply, mul_zero, sub_zero, lt_max_iff]; exact Or.inr hγ
  · intro x _ y _ hxy
    exact max_le_max_left 0 (sub_le_sub_left (mul_le_mul_of_nonneg_left hxy hα) γ)

/-- `affineSupply γ α` is concave on its positivity set `{ξ ≥ 0 | 0 < affineSupply γ α ξ}`. -/
theorem concaveOn_posSet_affineSupply (γ α : ℝ) :
    ConcaveOn ℝ {ξ ≥ 0 | 0 < affineSupply γ α ξ} (affineSupply γ α) := by
  have hpos_iff : ∀ ξ : ℝ, 0 < affineSupply γ α ξ ↔ 0 < γ - α * ξ := fun ξ ↦ by
    simp only [affineSupply_apply, lt_max_iff, lt_irrefl, false_or]
  refine ⟨?_, ?_⟩
  · intro x hx y hy a b ha hb hab; simp only [smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), (hpos_iff _).mpr ?_⟩
    have hx' : 0 < γ - α * x := (hpos_iff x).mp hx.2
    have hy' : 0 < γ - α * y := (hpos_iff y).mp hy.2
    have hlin : γ - α * (a * x + b * y) = a * (γ - α * x) + b * (γ - α * y) := by
      calc γ - α * (a * x + b * y) = (a + b) * γ - α * (a * x + b * y) := by rw [hab, one_mul]
        _ = a * (γ - α * x) + b * (γ - α * y) := by ring
    rw [hlin]
    rcases ha.eq_or_lt with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hx') (mul_nonneg hb hy'.le)
  · intro x hx y hy a b ha hb hab
    have hx' : 0 ≤ γ - α * x := ((hpos_iff x).mp hx.2).le
    have hy' : 0 ≤ γ - α * y := ((hpos_iff y).mp hy.2).le
    have hcomb : 0 ≤ γ - α * (a * x + b * y) := by
      have hlin : γ - α * (a * x + b * y) = a * (γ - α * x) + b * (γ - α * y) := by
        calc γ - α * (a * x + b * y) = (a + b) * γ - α * (a * x + b * y) := by rw [hab, one_mul]
          _ = a * (γ - α * x) + b * (γ - α * y) := by ring
      rw [hlin]; exact add_nonneg (mul_nonneg ha hx') (mul_nonneg hb hy')
    simp only [smul_eq_mul, affineSupply_apply, max_eq_right hx', max_eq_right hy',
      max_eq_right hcomb]
    calc a * (γ - α * x) + b * (γ - α * y)
        = (a + b) * γ - α * (a * x + b * y) := by ring
      _ = γ - α * (a * x + b * y) := by rw [hab, one_mul]
      _ ≤ γ - α * (a * x + b * y) := le_rfl

/-- For `0 < γ` and `0 < α`, `affineSupply γ α` is not concave on the full half-line `[0, ∞)`. -/
theorem not_concaveOn_Ici_affineSupply {γ α : ℝ} (hγ : 0 < γ) (hα : 0 < α) :
    ¬ ConcaveOn ℝ (Set.Ici 0) (affineSupply γ α) := by
  intro hconc
  have h0 : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  have h2 : 2 * (γ / α) ∈ Set.Ici 0 := mul_nonneg zero_le_two (div_nonneg hγ.le hα.le)
  have hineq := hconc.2 h0 h2 (show (0 : ℝ) ≤ 1 / 2 by positivity)
    (show (0 : ℝ) ≤ 1 / 2 by positivity) (by norm_num)
  have hmid : (1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * (2 * (γ / α)) = γ / α := by ring
  have hval0 : affineSupply γ α 0 = γ := by simp [affineSupply_apply, hγ.le]
  have hval_mid : affineSupply γ α (γ / α) = 0 := by
    simp [affineSupply_apply, mul_div_cancel₀ γ hα.ne']
  have hval2 : affineSupply γ α (2 * (γ / α)) = 0 := by
    have hmul : α * (2 * (γ / α)) = 2 * γ := by
      calc α * (2 * (γ / α)) = 2 * (α * (γ / α)) := by ring
        _ = 2 * γ := by rw [mul_div_cancel₀ γ hα.ne']
    rw [affineSupply_apply, hmul, max_eq_left (by linarith)]
  simp only [smul_eq_mul, hmid, hval0, hval_mid, hval2] at hineq
  linarith

/-! ### 3. Routing matrices, Schur stability, Neumann series, and Lyapunov weights -/

/-- A square matrix `R` on the cells of `G` is a routing matrix if it has nonnegative entries
supported on `G.adjacentPairs`, has row sum `1` on non-off-ramps and `0` on off-ramps, and from
every cell `i₀` admits a directed walk of positive routing weight to an off-ramp. -/
@[expose] def IsRoutingMatrix {V E : Type*} [Fintype E] (G : DirectedMultigraph V E)
    (R : Matrix E E ℝ) : Prop :=
  (∀ i j, 0 ≤ R i j) ∧ (∀ i j, (i, j) ∉ G.adjacentPairs → R i j = 0) ∧
    ((∀ i ∉ G.offRamps, ∑ j, R i j = 1) ∧ (∀ i ∈ G.offRamps, ∑ j, R i j = 0)) ∧
    (∀ i₀ : E, ∃ (l : ℕ) (p : Fin (l + 1) → E),
      p 0 = i₀ ∧ p (Fin.last l) ∈ G.offRamps ∧ 0 < ∏ h : Fin l, R (p h.castSucc) (p h.succ))
theorem isRoutingMatrix_def {V E : Type*} [Fintype E] (G : DirectedMultigraph V E)
    (R : Matrix E E ℝ) :
    IsRoutingMatrix G R ↔
      (∀ i j, 0 ≤ R i j) ∧ (∀ i j, (i, j) ∉ G.adjacentPairs → R i j = 0) ∧
        ((∀ i ∉ G.offRamps, ∑ j, R i j = 1) ∧ (∀ i ∈ G.offRamps, ∑ j, R i j = 0)) ∧
        (∀ i₀ : E, ∃ (l : ℕ) (p : Fin (l + 1) → E),
          p 0 = i₀ ∧ p (Fin.last l) ∈ G.offRamps ∧
            0 < ∏ h : Fin l, R (p h.castSucc) (p h.succ)) := by rfl
@[grind =] theorem isRoutingMatrix_iff {V E : Type*} [Fintype E] {G : DirectedMultigraph V E}
    {R : Matrix E E ℝ} :
    IsRoutingMatrix G R ↔
      (∀ i j, 0 ≤ R i j) ∧ (∀ i j, (i, j) ∉ G.adjacentPairs → R i j = 0) ∧
        ((∀ i ∉ G.offRamps, ∑ j, R i j = 1) ∧ (∀ i ∈ G.offRamps, ∑ j, R i j = 0)) ∧
        (∀ i₀ : E, ∃ (l : ℕ) (p : Fin (l + 1) → E),
          p 0 = i₀ ∧ p (Fin.last l) ∈ G.offRamps ∧
            0 < ∏ h : Fin l, R (p h.castSucc) (p h.succ)) := Iff.rfl

/-- Positive row-sum Lyapunov weight vector `(1 - R)⁻¹ *ᵥ 1` associated with a routing matrix. -/
noncomputable def lyapunovWeight {E : Type*} [Fintype E] [DecidableEq E]
    (R : Matrix E E ℝ) : E → ℝ := (1 - R)⁻¹ *ᵥ 1
theorem lyapunovWeight_def {E : Type*} [Fintype E] [DecidableEq E] (R : Matrix E E ℝ) :
    lyapunovWeight R = (1 - R)⁻¹ *ᵥ 1 := by rfl

private lemma prod_walk_le_pow_apply {E : Type*} [Fintype E] [DecidableEq E]
    {R : Matrix E E ℝ} (hR : R.IsRowSubstochastic) :
    ∀ (m : ℕ) (p : Fin (m + 1) → E),
      ∏ h : Fin m, R (p h.castSucc) (p h.succ) ≤ (R ^ m) (p 0) (p (Fin.last m))
  | 0, p => by
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, h0, Matrix.one_apply_eq, le_rfl]
  | m + 1, p => by
    rw [Fin.prod_univ_castSucc, pow_succ, Matrix.mul_apply]
    let q : Fin (m + 1) → E := fun k ↦ p k.castSucc
    have hstep : (∏ i : Fin m, R (q i.castSucc) (q i.succ)) *
        R (q (Fin.last m)) (p (Fin.last (m + 1))) ≤
        (R ^ m) (q 0) (q (Fin.last m)) * R (q (Fin.last m)) (p (Fin.last (m + 1))) :=
      mul_le_mul_of_nonneg_right (prod_walk_le_pow_apply hR m q) (hR.nonneg _ _)
    have hle_sum : (R ^ m) (q 0) (q (Fin.last m)) * R (q (Fin.last m)) (p (Fin.last (m + 1))) ≤
        ∑ k : E, (R ^ m) (q 0) k * R k (p (Fin.last (m + 1))) :=
      Finset.single_le_sum
        (fun k _ ↦ mul_nonneg ((hR.pow m).nonneg (q 0) k) (hR.nonneg k _)) (Finset.mem_univ _)
    simpa only [q, Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last] using hstep.trans hle_sum

namespace IsRoutingMatrix

variable {V E : Type*} [Fintype E] {G : DirectedMultigraph V E} {R : Matrix E E ℝ}

theorem nonneg (hR : IsRoutingMatrix G R) (i j : E) : 0 ≤ R i j := hR.1 i j
theorem eq_zero_of_notMem_adjacentPairs (hR : IsRoutingMatrix G R) {i j : E}
    (h : (i, j) ∉ G.adjacentPairs) : R i j = 0 := hR.2.1 i j h
theorem diag_eq_zero (hR : IsRoutingMatrix G R) (i : E) : R i i = 0 :=
  hR.eq_zero_of_notMem_adjacentPairs (G.self_notMem_adjacentPairs i)
theorem rowSum_eq_one_of_notMem_offRamps (hR : IsRoutingMatrix G R) {i : E}
    (hi : i ∉ G.offRamps) : ∑ j, R i j = 1 := hR.2.2.1.1 i hi
theorem rowSum_eq_zero_of_mem_offRamps (hR : IsRoutingMatrix G R) {i : E}
    (hi : i ∈ G.offRamps) : ∑ j, R i j = 0 := hR.2.2.1.2 i hi
theorem exists_path_to_offRamp (hR : IsRoutingMatrix G R) (i₀ : E) :
    ∃ (l : ℕ) (p : Fin (l + 1) → E),
      p 0 = i₀ ∧ p (Fin.last l) ∈ G.offRamps ∧ 0 < ∏ h : Fin l, R (p h.castSucc) (p h.succ) :=
  hR.2.2.2 i₀
theorem apply_eq_zero_of_mem_offRamps (hR : IsRoutingMatrix G R) {i : E}
    (hi : i ∈ G.offRamps) (j : E) : R i j = 0 :=
  hR.eq_zero_of_notMem_adjacentPairs fun hp ↦ G.fst_notMem_offRamps_of_mem_adjacentPairs hp hi
theorem apply_eq_zero_of_mem_onRamps (hR : IsRoutingMatrix G R) (i : E) {j : E}
    (hj : j ∈ G.onRamps) : R i j = 0 :=
  hR.eq_zero_of_notMem_adjacentPairs fun hp ↦ G.snd_notMem_onRamps_of_mem_adjacentPairs hp hj
theorem rowSum_le_one (hR : IsRoutingMatrix G R) (i : E) : ∑ j, R i j ≤ 1 := by
  by_cases hi : i ∈ G.offRamps
  · exact (hR.rowSum_eq_zero_of_mem_offRamps hi).trans_le zero_le_one
  · exact (hR.rowSum_eq_one_of_notMem_offRamps hi).le
/-- Every routing matrix is row-substochastic. -/
theorem isRowSubstochastic (hR : IsRoutingMatrix G R) : R.IsRowSubstochastic :=
  Matrix.isRowSubstochastic_iff.mpr ⟨hR.nonneg, hR.rowSum_le_one⟩
/-- If `E` is nonempty and admits a routing matrix, then `G.offRamps` is nonempty. -/
theorem offRamps_nonempty [Nonempty E] (hR : IsRoutingMatrix G R) : G.offRamps.Nonempty := by
  obtain ⟨i₀⟩ := ‹Nonempty E›
  obtain ⟨l, p, _, hp_last, _⟩ := hR.exists_path_to_offRamp i₀; exact ⟨p (Fin.last l), hp_last⟩

/-- **Schur stability of routing matrices**: `Matrix.perronRoot R < 1`. -/
theorem perronRoot_lt_one (hR : IsRoutingMatrix G R) : Matrix.perronRoot R < 1 := by
  classical
  refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hR.isRowSubstochastic
    fun i₀ ↦ ?_
  obtain ⟨l, p, hp0, hp_off, hprod⟩ := hR.exists_path_to_offRamp i₀
  refine ⟨l + 1, Nat.succ_pos l, ?_⟩
  have hpow_pos : 0 < (R ^ l) i₀ (p (Fin.last l)) := by
    have hle := prod_walk_le_pow_apply hR.isRowSubstochastic l p
    rw [hp0] at hle; exact hprod.trans_le hle
  have hrow_rewrite : ∑ j, (R ^ (l + 1)) i₀ j = ∑ k, (R ^ l) i₀ k * ∑ j, R k j := by
    simp_rw [pow_succ, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_comm
  rw [hrow_rewrite]
  have hstrict : ∑ k, (R ^ l) i₀ k * (∑ j, R k j) < ∑ k, (R ^ l) i₀ k := by
    refine Finset.sum_lt_sum
      (fun k _ ↦ mul_le_of_le_one_right ((hR.isRowSubstochastic.pow l).nonneg i₀ k)
        (hR.rowSum_le_one k))
      ⟨p (Fin.last l), Finset.mem_univ _, ?_⟩
    rw [hR.rowSum_eq_zero_of_mem_offRamps hp_off, mul_zero]; exact hpow_pos
  exact hstrict.trans_le ((hR.isRowSubstochastic.pow l).rowSum_le_one i₀)

/-- `1 - R` is invertible for every routing matrix `R`. -/
theorem isUnit_one_sub [DecidableEq E] (hR : IsRoutingMatrix G R) : IsUnit (1 - R) :=
  Matrix.isUnit_one_sub_of_perronRoot_lt_one hR.perronRoot_lt_one
/-- `1 - Rᵀ` is invertible for every routing matrix `R`. -/
theorem isUnit_one_sub_transpose [DecidableEq E] (hR : IsRoutingMatrix G R) : IsUnit (1 - Rᵀ) := by
  have hdet : IsUnit (1 - R).det := (Matrix.isUnit_iff_isUnit_det (1 - R)).mp hR.isUnit_one_sub
  have heq : (1 - Rᵀ).det = (1 - R).det := by
    rw [← Matrix.det_transpose (1 - R), Matrix.transpose_sub, Matrix.transpose_one]
  exact (Matrix.isUnit_iff_isUnit_det (1 - Rᵀ)).mpr (heq ▸ hdet)
/-- Neumann-series convergence `∑' m, R ^ m = (1 - R)⁻¹` in `HasSum` form. -/
theorem hasSum_pow_inv_one_sub [DecidableEq E] (hR : IsRoutingMatrix G R) :
    HasSum (fun m : ℕ ↦ R ^ m) (1 - R)⁻¹ :=
  Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hR.perronRoot_lt_one
/-- Neumann-series convergence `∑' m, (Rᵀ) ^ m = (1 - Rᵀ)⁻¹` in `HasSum` form. -/
theorem hasSum_pow_transpose_inv_one_sub [DecidableEq E] (hR : IsRoutingMatrix G R) :
    HasSum (fun m : ℕ ↦ (Rᵀ) ^ m) (1 - Rᵀ)⁻¹ := by
  rw [← Matrix.transpose_one, ← Matrix.transpose_sub, ← Matrix.transpose_nonsing_inv]
  refine Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ ?_
  simpa only [← Matrix.transpose_pow, Matrix.transpose_apply] using
    Pi.hasSum.mp (Pi.hasSum.mp hR.hasSum_pow_inv_one_sub j) i
/-- Entrywise nonnegativity of `(1 - R)⁻¹`. -/
theorem inv_one_sub_nonneg [DecidableEq E] (hR : IsRoutingMatrix G R) (i j : E) :
    0 ≤ (1 - R)⁻¹ i j :=
  Matrix.inv_one_sub_nonneg_of_perronRoot_lt_one hR.nonneg hR.perronRoot_lt_one i j
/-- Entrywise nonnegativity of `(1 - Rᵀ)⁻¹`. -/
theorem inv_one_sub_transpose_nonneg [DecidableEq E] (hR : IsRoutingMatrix G R) (i j : E) :
    0 ≤ (1 - Rᵀ)⁻¹ i j := by
  rw [← Matrix.transpose_one, ← Matrix.transpose_sub, ← Matrix.transpose_nonsing_inv,
    Matrix.transpose_apply]
  exact hR.inv_one_sub_nonneg j i
/-- Diagonal entries of `(1 - R)⁻¹` are bounded below by `1`. -/
theorem diag_inv_one_sub_ge_one [DecidableEq E] (hR : IsRoutingMatrix G R) (i : E) :
    1 ≤ (1 - R)⁻¹ i i := by
  have hmul : (1 - R)⁻¹ - R * (1 - R)⁻¹ = 1 := by
    simpa only [sub_mul, Matrix.one_mul] using
      Matrix.mul_nonsing_inv (1 - R) ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit_one_sub)
  have hdiag : (1 - R)⁻¹ i i - ∑ k, R i k * (1 - R)⁻¹ k i = 1 := by
    simpa only [Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply_eq] using
      congr_fun (congr_fun hmul i) i
  have hnn : 0 ≤ ∑ k, R i k * (1 - R)⁻¹ k i :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hR.nonneg i k) (hR.inv_one_sub_nonneg k i)
  linarith
/-- Diagonal entries of `(1 - Rᵀ)⁻¹` are bounded below by `1`. -/
theorem diag_inv_one_sub_transpose_ge_one [DecidableEq E] (hR : IsRoutingMatrix G R) (i : E) :
    1 ≤ (1 - Rᵀ)⁻¹ i i := by
  rw [← Matrix.transpose_one, ← Matrix.transpose_sub, ← Matrix.transpose_nonsing_inv,
    Matrix.transpose_apply]
  exact hR.diag_inv_one_sub_ge_one i

/-- Every coordinate of `lyapunovWeight R` is at least `1`. -/
theorem one_le_lyapunovWeight [DecidableEq E] (hR : IsRoutingMatrix G R) (i : E) :
    1 ≤ lyapunovWeight R i := calc
  (1 : ℝ) ≤ (1 - R)⁻¹ i i := hR.diag_inv_one_sub_ge_one i
  _ ≤ ∑ j, (1 - R)⁻¹ i j :=
    Finset.single_le_sum (fun j _ ↦ hR.inv_one_sub_nonneg i j) (Finset.mem_univ i)
  _ = lyapunovWeight R i := by
    simp only [lyapunovWeight_def, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one]
theorem lyapunovWeight_pos [DecidableEq E] (hR : IsRoutingMatrix G R) (i : E) :
    0 < lyapunovWeight R i := lt_of_lt_of_le zero_lt_one (hR.one_le_lyapunovWeight i)
/-- Defining linear identity `(1 - R) *ᵥ lyapunovWeight R = 1`. -/
theorem one_sub_mulVec_lyapunovWeight [DecidableEq E] (hR : IsRoutingMatrix G R) :
    (1 - R) *ᵥ lyapunovWeight R = 1 := by
  rw [lyapunovWeight_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit_one_sub),
    Matrix.one_mulVec]
/-- Weighted row-contraction identity `∑ j, R i j * lyapunovWeight R j = lyapunovWeight R i - 1`. -/
theorem sum_mul_lyapunovWeight [DecidableEq E] (hR : IsRoutingMatrix G R) (i : E) :
    ∑ j, R i j * lyapunovWeight R j = lyapunovWeight R i - 1 := by
  have hvec : lyapunovWeight R - R *ᵥ lyapunovWeight R = 1 := by
    simpa only [Matrix.sub_mulVec, Matrix.one_mulVec] using hR.one_sub_mulVec_lyapunovWeight
  have hi := congr_fun hvec i
  simp only [Pi.sub_apply, Pi.one_apply, Matrix.mulVec, dotProduct] at hi; linarith

end IsRoutingMatrix

end Papers.arxiv_2508_17804
