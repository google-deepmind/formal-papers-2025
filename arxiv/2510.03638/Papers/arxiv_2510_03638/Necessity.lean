module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jialin Liu, Lisang Ding, Stanley Osher,
   Wotao Yin, "Expressive Power of Implicit Models: Rich Equilibria and Test-Time Scaling",
   arXiv:2510.03638 (v4), https://arxiv.org/abs/2510.03638. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.ExtendFrom
public import Papers.arxiv_2510_03638.Sufficiency
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Necessity, Sharp Expressivity Equivalence, and Encoder–Decoder Architecture

This module formalizes the necessity direction of the implicit expressivity theory and the
encoder–decoder variant architecture from Section 2, Appendix A.2, and Appendix B of Jialin Liu,
Lisang Ding, Stanley Osher, and Wotao Yin, *"Expressive Power of Implicit Models: Rich Equilibria
and Test-Time Scaling"* (`arXiv:2510.03638v4`):

## Main declarations

* `lipschitzOnWith_closure_extendFrom` and `tendsto_norm_sub_div_closure_extendFrom`: closure
  extension of `L`-Lipschitz maps via `extendFrom X g` preserving the exact Lipschitz constant
  and difference-quotient bounds on `closure X`.
* `closureImplicitOp`, `exists_lipschitzOnWith_closureImplicitOp`, and
  `norm_closureImplicitOp_sub_le_of_tendsto`: extension of a regular implicit operator `G` to
  `ℝ^n × closure X` with preserved linear-growth `x`-Lipschitz modulus and limiting `y`-contraction
  factor.
* `exists_uniform_bound_implicitIterate_and_fixedPoint`,
  `norm_implicitIterate_sub_le_of_uniform_contraction`, and
  `lipschitzOnWith_implicitFixedPoint_of_uniform_contraction`: uniform boundedness and uniform
  Lipschitz bounds across all Picard iterates `implicitIterate G y₀ x k` and their limit
  `implicitFixedPoint hG` on bounded subsets with uniform contraction factor `μ_r < 1`.
* `locallyLipschitzOn_implicitFixedPoint_of_isBounded`: local Lipschitz regularity of the unique
  equilibrium map `implicitFixedPoint hG` on bounded domains `X ⊆ ℝ^d`.
* `necGridCube`, `implicitFixedPoint_mono_eq`, and `locallyLipschitzOn_implicitFixedPoint`:
  globalization to arbitrary (possibly unbounded, non-closed, disconnected) domains `X ⊆ ℝ^d` via
  side-`3` closed cubes centered on `2ℤ^d` and overlap uniqueness of Banach fixed points.
* `exists_isRegularImplicitOp_iff_locallyLipschitzOn` and
  `not_exists_isRegularImplicitOp_sqrtAbsEuclideanMap`: exact characterization of regular implicit
  equilibria as locally Lipschitz mappings, together with the continuous compact-domain negative
  witness `x ↦ √|x₀|` on `[-1, 1]`.
* `encoderDecoderIterate`, `IsRegularImplicitOp.comp_encoder`,
  `locallyLipschitzOn_encoderDecoder_readout`, `exists_encoderDecoder_of_locallyLipschitzOn`, and
  `locallyLipschitzOn_iff_exists_encoderDecoder`: expressivity invariance of the encoder–decoder
  variant `z_* = G(z_*, Q₁(x))`, `y_* = Q₂(z_*)` under standard Lean axioms.

## Source correspondence

* Section 2, Theorem 2.5 (`\label{thm:lip-2}`, lines 202–206):
  `locallyLipschitzOn_implicitFixedPoint`, `existsUnique_fixedPt_and_locallyLipschitzOn`.
* Appendix A.2, Step 1 (lines 1076–1116): `lipschitzOnWith_closure_extendFrom`,
  `lipschitzOnWith_closure_extendFrom_iff`, `tendsto_norm_sub_div_closure_extendFrom`,
  `exists_lipschitzOnWith_closureImplicitOp`, `norm_closureImplicitOp_sub_le_of_tendsto`.
* Appendix A.2, Steps 3–4 (lines 1125–1166): `norm_implicitIterate_sub_succ_le`,
  `norm_sub_implicitIterate_le_div`, `norm_sub_implicitFixedPoint_le_div`,
  `exists_uniform_bound_implicitIterate_and_fixedPoint`,
  `norm_implicitIterate_sub_le_of_uniform_contraction`,
  `lipschitzOnWith_implicitFixedPoint_of_uniform_contraction`.
* Appendix A.2, Theorem A.5 (`\label{thm:lip-2-bdd}`, lines 1068–1167):
  `locallyLipschitzOn_implicitFixedPoint_of_isBounded`.
* Appendix A.2, Proof of Theorem 2.5 (lines 1175–1183): `necGridCube`,
  `implicitFixedPoint_mono_eq`, `locallyLipschitzOn_implicitFixedPoint`.
* Appendix B (`\label{eq:imp-pq}`, Corollary B.1 `\label{coro:imp-pq}`, lines 1189–1213):
  `encoderDecoderIterate`, `IsRegularImplicitOp.comp_encoder`,
  `locallyLipschitzOn_encoderDecoder_readout`, `exists_encoderDecoder_of_locallyLipschitzOn`,
  `locallyLipschitzOn_iff_exists_encoderDecoder`.
-/

@[expose] public section

open Filter Topology Metric Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2510_03638

/-! ### 1. Closure Extension of Lipschitz Maps and Regular Implicit Operators -/

private theorem lipschitzOnWith_of_eqOn {E F : Type*}
    [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {L : ℝ≥0} {f g : E → F} {S : Set E}
    (hf : LipschitzOnWith L f S) (heq : Set.EqOn f g S) :
    LipschitzOnWith L g S :=
  fun _ hx _ hy ↦ by rw [← heq hx, ← heq hy]; exact hf hx hy

private theorem locallyLipschitzOn_of_eqOn {E F : Type*}
    [PseudoMetricSpace E] [PseudoEMetricSpace F]
    {f g : E → F} {S : Set E}
    (hf : LocallyLipschitzOn S f) (heq : Set.EqOn f g S) :
    LocallyLipschitzOn S g := by
  rw [locallyLipschitzOn_iff_forall_ball] at hf ⊢
  intro x hx
  obtain ⟨δ, hδ, L, hL⟩ := hf x hx
  exact ⟨δ, hδ, L, lipschitzOnWith_of_eqOn hL (heq.mono Set.inter_subset_left)⟩

/-- Any uniformly continuous map `g` on `X` into a complete metric space converges along the
within-neighborhood filter `𝓝[X] xBar` at every point `xBar ∈ closure X`, with limit
`extendFrom X g xBar`. -/
theorem tendsto_nhdsWithin_extendFrom_of_uniformContinuousOn {E F : Type*}
    [PseudoMetricSpace E] [MetricSpace F] [CompleteSpace F]
    {X : Set E} {g : E → F} (hg : UniformContinuousOn g X)
    {xBar : E} (hxBar : xBar ∈ closure X) :
    Tendsto g (𝓝[X] xBar) (𝓝 (extendFrom X g xBar)) := by
  have hne : (𝓝[X] xBar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxBar
  have hcauchy_x : Cauchy (𝓝[X] xBar) := cauchy_nhds.mono nhdsWithin_le_nhds
  have hcauchy_y : Cauchy (Filter.map g (𝓝[X] xBar)) :=
    hcauchy_x.map_of_le hg inf_le_right
  exact tendsto_extendFrom (CompleteSpace.complete hcauchy_y)

/-- For a uniformly continuous map `g` on `X` into a complete metric space, `extendFrom X g`
is the unique continuous map on `closure X` agreeing with `g` on `X`. -/
theorem continuousOn_and_unique_extendFrom_of_uniformContinuousOn {E F : Type*}
    [PseudoMetricSpace E] [MetricSpace F] [CompleteSpace F]
    {X : Set E} {g : E → F} (hg : UniformContinuousOn g X) :
    Set.EqOn (extendFrom X g) g X ∧
    ContinuousOn (extendFrom X g) (closure X) ∧
    ∀ gBar : E → F, ContinuousOn gBar (closure X) → Set.EqOn gBar g X →
      Set.EqOn gBar (extendFrom X g) (closure X) := by
  have hexists : ∀ z ∈ closure X, ∃ y : F, Tendsto g (𝓝[X] z) (𝓝 y) :=
    fun z hz ↦ ⟨extendFrom X g z, tendsto_nhdsWithin_extendFrom_of_uniformContinuousOn hg hz⟩
  refine ⟨fun x hx ↦ extendFrom_extends hg.continuousOn x hx,
    continuousOn_extendFrom Subset.rfl hexists, fun gBar hgBar_cont hgBar_eq z hz ↦ ?_⟩
  have hne : (𝓝[X] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz
  have hlim₁ : Tendsto g (𝓝[X] z) (𝓝 (gBar z)) := by
    have hsub : Tendsto gBar (𝓝[X] z) (𝓝 (gBar z)) :=
      (hgBar_cont z hz).mono subset_closure
    exact hsub.congr' (eventuallyEq_nhdsWithin_of_eqOn hgBar_eq)
  have hlim₂ : Tendsto g (𝓝[X] z) (𝓝 (extendFrom X g z)) :=
    tendsto_nhdsWithin_extendFrom_of_uniformContinuousOn hg hz
  exact tendsto_nhds_unique hlim₁ hlim₂

/-- Extending an `L`-Lipschitz map `g : E → F` from `X` to `closure X` via `extendFrom X g`
preserves the exact Lipschitz constant `L` on `closure X`, agrees with `g` on `X`, and is the
unique continuous extension on `closure X`. -/
theorem lipschitzOnWith_closure_extendFrom {E F : Type*}
    [SeminormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F]
    {X : Set E} {g : E → F} {L : ℝ≥0} (hg : LipschitzOnWith L g X) :
    Set.EqOn (extendFrom X g) g X ∧
    ContinuousOn (extendFrom X g) (closure X) ∧
    LipschitzOnWith L (extendFrom X g) (closure X) ∧
    ∀ gBar : E → F, ContinuousOn gBar (closure X) → Set.EqOn gBar g X →
      Set.EqOn gBar (extendFrom X g) (closure X) := by
  obtain ⟨heq, hcont, huniq⟩ :=
    continuousOn_and_unique_extendFrom_of_uniformContinuousOn hg.uniformContinuousOn
  refine ⟨heq, hcont, lipschitzOnWith_iff_norm_sub_le.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_, huniq⟩
  have hne₁ : (𝓝[X] z₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₁
  have hne₂ : (𝓝[X] z₂).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz₂
  have hprod_ne : (𝓝[X] z₁ ×ˢ 𝓝[X] z₂).NeBot := Filter.prod_neBot.mpr ⟨hne₁, hne₂⟩
  have ht₁ : Tendsto (fun p : E × E ↦ g p.1) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂) (𝓝 (extendFrom X g z₁)) :=
    (tendsto_nhdsWithin_extendFrom_of_uniformContinuousOn hg.uniformContinuousOn hz₁).comp
      tendsto_fst
  have ht₂ : Tendsto (fun p : E × E ↦ g p.2) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂) (𝓝 (extendFrom X g z₂)) :=
    (tendsto_nhdsWithin_extendFrom_of_uniformContinuousOn hg.uniformContinuousOn hz₂).comp
      tendsto_snd
  have hlhs : Tendsto (fun p : E × E ↦ ‖g p.1 - g p.2‖) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂)
      (𝓝 ‖extendFrom X g z₁ - extendFrom X g z₂‖) :=
    (ht₁.sub ht₂).norm
  have hx₁ : Tendsto (fun p : E × E ↦ p.1) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂) (𝓝 z₁) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hx₂ : Tendsto (fun p : E × E ↦ p.2) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂) (𝓝 z₂) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hrhs : Tendsto (fun p : E × E ↦ (L : ℝ) * ‖p.1 - p.2‖) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂)
      (𝓝 ((L : ℝ) * ‖z₁ - z₂‖)) :=
    (hx₁.sub hx₂).norm.const_mul (L : ℝ)
  have hev : ∀ᶠ p : E × E in 𝓝[X] z₁ ×ˢ 𝓝[X] z₂, ‖g p.1 - g p.2‖ ≤ (L : ℝ) * ‖p.1 - p.2‖ := by
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
    exact lipschitzOnWith_iff_norm_sub_le.mp hg p.1 hp.1 p.2 hp.2
  exact le_of_tendsto_of_tendsto hlhs hrhs hev

/-- Exact preservation of Lipschitz moduli under closure extension: for any map `g` continuous on
`X`, `extendFrom X g` is `L`-Lipschitz on `closure X` if and only if `g` is `L`-Lipschitz on `X`. -/
theorem lipschitzOnWith_closure_extendFrom_iff {E F : Type*}
    [SeminormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F]
    {X : Set E} {g : E → F} (hg_cont : ContinuousOn g X) (L : ℝ≥0) :
    LipschitzOnWith L (extendFrom X g) (closure X) ↔ LipschitzOnWith L g X := by
  constructor
  · intro hcl
    exact lipschitzOnWith_of_eqOn (hcl.mono subset_closure) (extendFrom_extends hg_cont)
  · intro hg
    exact (lipschitzOnWith_closure_extendFrom hg).2.2.1

/-- Difference-quotient limit formula on `closure X`: for distinct points `z₁, z₂ ∈ closure X`
with `‖z₁ - z₂‖ ≠ 0`, the secant slope `‖g x₁ - g x₂‖ / ‖x₁ - x₂‖` converges along
`𝓝[X] z₁ ×ˢ 𝓝[X] z₂` to `‖extendFrom X g z₁ - extendFrom X g z₂‖ / ‖z₁ - z₂‖` and remains bounded
by `L`. -/
theorem tendsto_norm_sub_div_closure_extendFrom {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [CompleteSpace F]
    {X : Set E} {g : E → F} {L : ℝ≥0} (hg : LipschitzOnWith L g X)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ closure X) (hz₂ : z₂ ∈ closure X) (hne : z₁ ≠ z₂) :
    Tendsto (fun p : E × E ↦ ‖g p.1 - g p.2‖ / ‖p.1 - p.2‖) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂)
        (𝓝 (‖extendFrom X g z₁ - extendFrom X g z₂‖ / ‖z₁ - z₂‖)) ∧
      ‖extendFrom X g z₁ - extendFrom X g z₂‖ / ‖z₁ - z₂‖ ≤ (L : ℝ) := by
  have hnorm_pos : 0 < ‖z₁ - z₂‖ := norm_sub_pos_iff.mpr hne
  have ht₁ : Tendsto (fun p : E × E ↦ g p.1) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂) (𝓝 (extendFrom X g z₁)) :=
    (tendsto_nhdsWithin_extendFrom_of_uniformContinuousOn hg.uniformContinuousOn hz₁).comp
      tendsto_fst
  have ht₂ : Tendsto (fun p : E × E ↦ g p.2) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂) (𝓝 (extendFrom X g z₂)) :=
    (tendsto_nhdsWithin_extendFrom_of_uniformContinuousOn hg.uniformContinuousOn hz₂).comp
      tendsto_snd
  have hx₁ : Tendsto (fun p : E × E ↦ p.1) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂) (𝓝 z₁) :=
    tendsto_fst.mono_right nhdsWithin_le_nhds
  have hx₂ : Tendsto (fun p : E × E ↦ p.2) (𝓝[X] z₁ ×ˢ 𝓝[X] z₂) (𝓝 z₂) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  refine ⟨(ht₁.sub ht₂).norm.div (hx₁.sub hx₂).norm hnorm_pos.ne', ?_⟩
  rw [div_le_iff₀ hnorm_pos]
  exact lipschitzOnWith_iff_norm_sub_le.mp (lipschitzOnWith_closure_extendFrom hg).2.2.1
    z₁ hz₁ z₂ hz₂

/-- Extension of an implicit operator `G : ℝ^n → ℝ^d → ℝ^n` from `X` to `closure X` in the input
variable `x`, defined by `GBar(y, xBar) = lim_{X ∋ x → xBar} G(y, x)` via `extendFrom`. -/
noncomputable def closureImplicitOp {d n : ℕ} (X : Set (EuclideanSpace ℝ (Fin d)))
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin n) :=
  extendFrom X (fun z ↦ G y z) x

/-- On `X`, `closureImplicitOp X G` agrees identically with `G` whenever `G` is regular on `X`. -/
theorem closureImplicitOp_eq_of_mem {d n : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (y : EuclideanSpace ℝ (Fin n))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    closureImplicitOp X G y x = G y x := by
  obtain ⟨L₁, L₂, hLx⟩ := hG.exists_lipschitz_x
  exact (lipschitzOnWith_closure_extendFrom (hLx y)).1 hx

/-- For any regular implicit operator `G` on `X`, `closureImplicitOp X G` extends `G` continuously
to `closure X` with the exact same linear-growth `x`-Lipschitz bound `L₁ + L₂ * ‖y‖₊`. -/
theorem exists_lipschitzOnWith_closureImplicitOp {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) :
    ∃ L₁ L₂ : ℝ≥0, ∀ y : EuclideanSpace ℝ (Fin n),
      LipschitzOnWith (L₁ + L₂ * ‖y‖₊) (fun x ↦ closureImplicitOp X G y x) (closure X) := by
  obtain ⟨L₁, L₂, hLx⟩ := hG.exists_lipschitz_x
  exact ⟨L₁, L₂, fun y ↦ (lipschitzOnWith_closure_extendFrom (hLx y)).2.2.1⟩

/-- Limiting `y`-Lipschitz modulus on `closure X`: whenever a contraction modulus `μ` of `G` on `X`
converges along `𝓝[X] xBar` to `μBar` at `xBar ∈ closure X`, `μBar ∈ [0, 1]` and
`y ↦ closureImplicitOp X G y xBar` has Lipschitz factor `μBar` on `ℝ^n` (contractive whenever
`μBar < 1`). -/
theorem norm_closureImplicitOp_sub_le_of_tendsto {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) {μ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hμ_bdd : ∀ x ∈ X, 0 ≤ μ x ∧ μ x < 1)
    (hμ_lip : ∀ x ∈ X, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ x * ‖y₁ - y₂‖)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ closure X) {μBar : ℝ}
    (hμ_lim : Tendsto μ (𝓝[X] xBar) (𝓝 μBar)) :
    (0 ≤ μBar ∧ μBar ≤ 1) ∧
      ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
        ‖closureImplicitOp X G y₁ xBar - closureImplicitOp X G y₂ xBar‖ ≤
          μBar * ‖y₁ - y₂‖ := by
  have hne : (𝓝[X] xBar).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hxBar
  have hμ₀ : 0 ≤ μBar :=
    ge_of_tendsto hμ_lim (eventually_nhdsWithin_of_forall fun x hx ↦ (hμ_bdd x hx).1)
  have hμ₁ : μBar ≤ 1 :=
    le_of_tendsto hμ_lim (eventually_nhdsWithin_of_forall fun x hx ↦ (hμ_bdd x hx).2.le)
  refine ⟨⟨hμ₀, hμ₁⟩, fun y₁ y₂ ↦ ?_⟩
  obtain ⟨L₁, L₂, hLx⟩ := hG.exists_lipschitz_x
  have ht₁ : Tendsto (fun x ↦ G y₁ x) (𝓝[X] xBar) (𝓝 (closureImplicitOp X G y₁ xBar)) :=
    tendsto_nhdsWithin_extendFrom_of_uniformContinuousOn (hLx y₁).uniformContinuousOn hxBar
  have ht₂ : Tendsto (fun x ↦ G y₂ x) (𝓝[X] xBar) (𝓝 (closureImplicitOp X G y₂ xBar)) :=
    tendsto_nhdsWithin_extendFrom_of_uniformContinuousOn (hLx y₂).uniformContinuousOn hxBar
  refine le_of_tendsto_of_tendsto (ht₁.sub ht₂).norm (hμ_lim.mul_const ‖y₁ - y₂‖) ?_
  exact eventually_nhdsWithin_of_forall fun x hx ↦ hμ_lip x hx y₁ y₂

/-! ### 2. Controllable Picard Sequence and Uniform Iterate Lipschitz Bounds -/

/-- Consecutive Picard step decay `‖y_k(x) - y_{k+1}(x)‖ ≤ μ_r^k ‖y₀ - G(y₀, x)‖` under a
contraction factor `μ_r ≥ 0`. -/
theorem norm_implicitIterate_sub_succ_le {d n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} {μ_r : ℝ} (hμ_nonneg : 0 ≤ μ_r)
    (hcontr : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ_r * ‖y₁ - y₂‖)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖implicitIterate G y₀ x k - implicitIterate G y₀ x (k + 1)‖ ≤
      μ_r ^ k * ‖y₀ - G y₀ x‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [implicitIterate_succ]
    calc
      ‖G (implicitIterate G y₀ x k) x - G (G (implicitIterate G y₀ x k) x) x‖
          ≤ μ_r * ‖implicitIterate G y₀ x k - implicitIterate G y₀ x (k + 1)‖ := by
        simpa only [implicitIterate_succ] using hcontr _ _
      _ ≤ μ_r * (μ_r ^ k * ‖y₀ - G y₀ x‖) :=
        mul_le_mul_of_nonneg_left ih hμ_nonneg
      _ = μ_r ^ (k + 1) * ‖y₀ - G y₀ x‖ := by
        rw [← mul_assoc, ← pow_succ']

/-- Telescoping bound `‖y₀ - y_k(x)‖ ≤ ‖y₀ - G(y₀, x)‖ / (1 - μ_r)` for every Picard iterate `k`
when `y ↦ G y x` is `μ_r`-contractive with `0 ≤ μ_r < 1`. -/
theorem norm_sub_implicitIterate_le_div {d n : ℕ}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin d)} {μ_r : ℝ} (hμ₀ : 0 ≤ μ_r) (hμ₁ : μ_r < 1)
    (hcontr : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ_r * ‖y₁ - y₂‖)
    (y₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    ‖y₀ - implicitIterate G y₀ x k‖ ≤ ‖y₀ - G y₀ x‖ / (1 - μ_r) := by
  have h1m : 0 < 1 - μ_r := sub_pos.mpr hμ₁
  induction k with
  | zero =>
    simp only [implicitIterate_zero, sub_self, norm_zero]
    positivity
  | succ k ih =>
    calc
      ‖y₀ - implicitIterate G y₀ x (k + 1)‖
          = ‖(y₀ - G y₀ x) + (G y₀ x - G (implicitIterate G y₀ x k) x)‖ := by
        simp only [implicitIterate_succ, sub_add_sub_cancel]
      _ ≤ ‖y₀ - G y₀ x‖ + ‖G y₀ x - G (implicitIterate G y₀ x k) x‖ := norm_add_le _ _
      _ ≤ ‖y₀ - G y₀ x‖ + μ_r * ‖y₀ - implicitIterate G y₀ x k‖ := by
        gcongr
        exact hcontr _ _
      _ ≤ ‖y₀ - G y₀ x‖ + μ_r * (‖y₀ - G y₀ x‖ / (1 - μ_r)) := by
        gcongr
      _ = ‖y₀ - G y₀ x‖ / (1 - μ_r) := by
        field_simp [h1m.ne']
        ring

/-- Limiting displacement bound `‖y₀ - y_*(x)‖ ≤ ‖y₀ - G(y₀, x)‖ / (1 - μ_r)` for the Banach fixed
point of a regular implicit operator with contraction factor `μ_r ∈ [0, 1)` at `x ∈ X`. -/
theorem norm_sub_implicitFixedPoint_le_div {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X)
    {μ_r : ℝ} (hμ₀ : 0 ≤ μ_r) (hμ₁ : μ_r < 1)
    (hcontr : ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ_r * ‖y₁ - y₂‖)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    ‖y₀ - implicitFixedPoint hG x‖ ≤ ‖y₀ - G y₀ x‖ / (1 - μ_r) := by
  have htend : Tendsto (fun k ↦ ‖y₀ - implicitIterate G y₀ x k‖) atTop
      (𝓝 ‖y₀ - implicitFixedPoint hG x‖) :=
    (tendsto_const_nhds.sub (tendsto_implicitIterate_implicitFixedPoint hG hx y₀)).norm
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun k ↦
    norm_sub_implicitIterate_le_div hμ₀ hμ₁ hcontr y₀ k)

/-- Uniform norm bound `M_r ≥ 0` on all Picard iterates `implicitIterate G y₀ x k` and on the
equilibrium `implicitFixedPoint hG x` across any bounded subset `U ⊆ X` with uniform contraction
factor `μ_r ∈ [0, 1)`. -/
theorem exists_uniform_bound_implicitIterate_and_fixedPoint {d n : ℕ}
    {X U : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (hUX : U ⊆ X) (hU_bdd : Bornology.IsBounded U)
    {μ_r : ℝ} (hμ₀ : 0 ≤ μ_r) (hμ₁ : μ_r < 1)
    (hcontr : ∀ x ∈ U, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ_r * ‖y₁ - y₂‖)
    (y₀ : EuclideanSpace ℝ (Fin n)) :
    ∃ M_r : ℝ, 0 ≤ M_r ∧
      (∀ x ∈ U, ∀ k : ℕ, ‖implicitIterate G y₀ x k‖ ≤ M_r) ∧
      (∀ x ∈ U, ‖implicitFixedPoint hG x‖ ≤ M_r) := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨0, le_rfl, fun _ hx _ ↦ False.elim hx, fun _ hx ↦ False.elim hx⟩
  obtain ⟨L₁, L₂, hLx⟩ := hG.exists_lipschitz_x
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hU_bdd
  have hD₀ : 0 ≤ D := (dist_nonneg (x := x₀) (y := x₀)).trans (hD hx₀ hx₀)
  have h1m : 0 < 1 - μ_r := sub_pos.mpr hμ₁
  let S_r : ℝ := ‖y₀ - G y₀ x₀‖ + ((L₁ + L₂ * ‖y₀‖₊ : ℝ≥0) : ℝ) * D
  have hS_nonneg : 0 ≤ S_r := by positivity
  have hstep_bdd : ∀ x ∈ U, ‖y₀ - G y₀ x‖ ≤ S_r := by
    intro x hx
    calc
      ‖y₀ - G y₀ x‖
          = ‖(y₀ - G y₀ x₀) + (G y₀ x₀ - G y₀ x)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖y₀ - G y₀ x₀‖ + ‖G y₀ x₀ - G y₀ x‖ := norm_add_le _ _
      _ ≤ ‖y₀ - G y₀ x₀‖ + ((L₁ + L₂ * ‖y₀‖₊ : ℝ≥0) : ℝ) * ‖x₀ - x‖ := by
        gcongr
        exact lipschitzOnWith_iff_norm_sub_le.mp (hLx y₀) x₀ (hUX hx₀) x (hUX hx)
      _ ≤ ‖y₀ - G y₀ x₀‖ + ((L₁ + L₂ * ‖y₀‖₊ : ℝ≥0) : ℝ) * D := by
        gcongr
        simpa [dist_eq_norm] using hD hx₀ hx
  let M_r : ℝ := ‖y₀‖ + S_r / (1 - μ_r)
  refine ⟨M_r, by positivity, fun x hx k ↦ ?_, fun x hx ↦ ?_⟩
  · calc
      ‖implicitIterate G y₀ x k‖
          = ‖y₀ - (y₀ - implicitIterate G y₀ x k)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖y₀‖ + ‖y₀ - implicitIterate G y₀ x k‖ := norm_sub_le _ _
      _ ≤ ‖y₀‖ + ‖y₀ - G y₀ x‖ / (1 - μ_r) := by
        gcongr
        exact norm_sub_implicitIterate_le_div hμ₀ hμ₁ (hcontr x hx) y₀ k
      _ ≤ ‖y₀‖ + S_r / (1 - μ_r) := by
        gcongr
        exact hstep_bdd x hx
  · calc
      ‖implicitFixedPoint hG x‖
          = ‖y₀ - (y₀ - implicitFixedPoint hG x)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖y₀‖ + ‖y₀ - implicitFixedPoint hG x‖ := norm_sub_le _ _
      _ ≤ ‖y₀‖ + ‖y₀ - G y₀ x‖ / (1 - μ_r) := by
        gcongr
        exact norm_sub_implicitFixedPoint_le_div hG (hUX hx) hμ₀ hμ₁ (hcontr x hx) y₀
      _ ≤ ‖y₀‖ + S_r / (1 - μ_r) := by
        gcongr
        exact hstep_bdd x hx

/-- Uniform Lipschitz bound across all Picard iterates `k : ℕ`: when `x ↦ G y x` is
`(L₁ + L₂ * ‖y‖₊)`-Lipschitz on `X`, `y ↦ G y x` is `μ_r`-contractive on `U ⊆ X` (`0 ≤ μ_r < 1`),
and `‖implicitIterate G y₀ x k‖ ≤ M_r` on `U`, every iterate `implicitIterate G y₀ · k` satisfies
`‖y_k(x₁) - y_k(x₂)‖ ≤ ((L₁ + L₂ * M_r) / (1 - μ_r)) * ‖x₁ - x₂‖` on `U`. -/
theorem norm_implicitIterate_sub_le_of_uniform_contraction {d n : ℕ}
    {X U : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {L₁ L₂ : ℝ≥0}
    (hLx : ∀ y : EuclideanSpace ℝ (Fin n), LipschitzOnWith (L₁ + L₂ * ‖y‖₊) (fun x ↦ G y x) X)
    (hUX : U ⊆ X) {μ_r M_r : ℝ} (hμ₀ : 0 ≤ μ_r) (hμ₁ : μ_r < 1) (hM₀ : 0 ≤ M_r)
    (hcontr : ∀ x ∈ U, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ_r * ‖y₁ - y₂‖)
    {y₀ : EuclideanSpace ℝ (Fin n)}
    (hM_bdd : ∀ x ∈ U, ∀ k : ℕ, ‖implicitIterate G y₀ x k‖ ≤ M_r)
    {x₁ x₂ : EuclideanSpace ℝ (Fin d)} (hx₁ : x₁ ∈ U) (hx₂ : x₂ ∈ U) (k : ℕ) :
    ‖implicitIterate G y₀ x₁ k - implicitIterate G y₀ x₂ k‖ ≤
      (((L₁ : ℝ) + (L₂ : ℝ) * M_r) / (1 - μ_r)) * ‖x₁ - x₂‖ := by
  have h1m : 0 < 1 - μ_r := sub_pos.mpr hμ₁
  let L_r : ℝ := (L₁ : ℝ) + (L₂ : ℝ) * M_r
  have hLr_nonneg : 0 ≤ L_r := by positivity
  induction k with
  | zero =>
    simp only [implicitIterate_zero, sub_self, norm_zero]
    positivity
  | succ k ih =>
    simp only [implicitIterate_succ]
    have hstep_x :
        ‖G (implicitIterate G y₀ x₂ k) x₁ - G (implicitIterate G y₀ x₂ k) x₂‖ ≤
          L_r * ‖x₁ - x₂‖ := by
      calc
        ‖G (implicitIterate G y₀ x₂ k) x₁ - G (implicitIterate G y₀ x₂ k) x₂‖
            ≤ ((L₁ + L₂ * ‖implicitIterate G y₀ x₂ k‖₊ : ℝ≥0) : ℝ) * ‖x₁ - x₂‖ :=
          lipschitzOnWith_iff_norm_sub_le.mp (hLx _) x₁ (hUX hx₁) x₂ (hUX hx₂)
        _ ≤ L_r * ‖x₁ - x₂‖ := by
          dsimp only [L_r]
          push_cast
          gcongr
          exact hM_bdd x₂ hx₂ k
    calc
      ‖G (implicitIterate G y₀ x₁ k) x₁ - G (implicitIterate G y₀ x₂ k) x₂‖
          ≤ ‖G (implicitIterate G y₀ x₁ k) x₁ - G (implicitIterate G y₀ x₂ k) x₁‖ +
            ‖G (implicitIterate G y₀ x₂ k) x₁ - G (implicitIterate G y₀ x₂ k) x₂‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ μ_r * ‖implicitIterate G y₀ x₁ k - implicitIterate G y₀ x₂ k‖ + L_r * ‖x₁ - x₂‖ :=
        add_le_add (hcontr x₁ hx₁ _ _) hstep_x
      _ ≤ μ_r * ((L_r / (1 - μ_r)) * ‖x₁ - x₂‖) + L_r * ‖x₁ - x₂‖ := by
        gcongr
      _ = (L_r / (1 - μ_r)) * ‖x₁ - x₂‖ := by
        field_simp [h1m.ne']
        ring

/-- Pointwise limit passage from uniform iterate Lipschitz bounds to Lipschitz regularity of
`implicitFixedPoint hG` on any bounded subset `U ⊆ X` with uniform contraction factor
`μ_r ∈ [0, 1)`. -/
theorem lipschitzOnWith_implicitFixedPoint_of_uniform_contraction {d n : ℕ}
    {X U : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (hUX : U ⊆ X) (hU_bdd : Bornology.IsBounded U)
    {μ_r : ℝ} (hμ₀ : 0 ≤ μ_r) (hμ₁ : μ_r < 1)
    (hcontr : ∀ x ∈ U, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n), ‖G y₁ x - G y₂ x‖ ≤ μ_r * ‖y₁ - y₂‖) :
    ∃ C_r : ℝ≥0, LipschitzOnWith C_r (implicitFixedPoint hG) U := by
  obtain ⟨L₁, L₂, hLx⟩ := hG.exists_lipschitz_x
  obtain ⟨M_r, hM₀, hM_iter, _⟩ :=
    exists_uniform_bound_implicitIterate_and_fixedPoint hG hUX hU_bdd hμ₀ hμ₁ hcontr 0
  have h1m : 0 < 1 - μ_r := sub_pos.mpr hμ₁
  let C_real : ℝ := ((L₁ : ℝ) + (L₂ : ℝ) * M_r) / (1 - μ_r)
  have hC_nonneg : 0 ≤ C_real := by positivity
  refine ⟨Real.toNNReal C_real, lipschitzOnWith_iff_norm_sub_le.mpr fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ hC_nonneg]
  have ht₁ := tendsto_implicitIterate_implicitFixedPoint hG (hUX hx₁) 0
  have ht₂ := tendsto_implicitIterate_implicitFixedPoint hG (hUX hx₂) 0
  refine le_of_tendsto (ht₁.sub ht₂).norm (Filter.Eventually.of_forall fun k ↦ ?_)
  exact norm_implicitIterate_sub_le_of_uniform_contraction hLx hUX hμ₀ hμ₁ hM₀ hcontr
    hM_iter hx₁ hx₂ k

/-! ### 3. Necessity on Bounded Domains -/

/-- On any bounded domain `X ⊆ ℝ^d`, every regular implicit operator `G` admits a unique fixed
point `implicitFixedPoint hG x` at each `x ∈ X`, and the resulting equilibrium mapping
`implicitFixedPoint hG` is locally Lipschitz on `X`. -/
theorem locallyLipschitzOn_implicitFixedPoint_of_isBounded {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hX : Bornology.IsBounded X) (hG : IsRegularImplicitOp X G) :
    (∀ x ∈ X, ∃! y : EuclideanSpace ℝ (Fin n), G y x = y) ∧
      LocallyLipschitzOn X (implicitFixedPoint hG) := by
  refine ⟨fun x hx ↦ ⟨implicitFixedPoint hG x, implicitFixedPoint_eq hG hx,
    fun _ hy ↦ eq_implicitFixedPoint_of_fixedPt hG hx hy⟩, ?_⟩
  rw [locallyLipschitzOn_iff_forall_ball]
  intro x₀ hx₀
  obtain ⟨μ, hμ_cont, hμ_bdd, hμ_lip⟩ := hG.exists_contraction_y
  set μ_r : ℝ := (μ x₀ + 1) / 2 with hμ_r_def
  have hμ₀_bounds := hμ_bdd x₀ hx₀
  have hμ_r_nonneg : 0 ≤ μ_r := by linarith [hμ₀_bounds.1]
  have hμ_r_lt_one : μ_r < 1 := by linarith [hμ₀_bounds.2]
  have hμ₀_lt : μ x₀ < μ_r := by linarith [hμ₀_bounds.2]
  have hnhds : μ ⁻¹' Set.Iio μ_r ∈ 𝓝[X] x₀ :=
    hμ_cont x₀ hx₀ (isOpen_Iio.mem_nhds hμ₀_lt)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let U : Set (EuclideanSpace ℝ (Fin d)) := X ∩ Metric.ball x₀ δ
  have hU_bdd : Bornology.IsBounded U := hX.subset Set.inter_subset_left
  have hcontr_U : ∀ x ∈ U, ∀ y₁ y₂ : EuclideanSpace ℝ (Fin n),
      ‖G y₁ x - G y₂ x‖ ≤ μ_r * ‖y₁ - y₂‖ := by
    rintro x ⟨hxX, hxBall⟩ y₁ y₂
    have hx_lt : μ x < μ_r := hball ⟨hxBall, hxX⟩
    calc
      ‖G y₁ x - G y₂ x‖ ≤ μ x * ‖y₁ - y₂‖ := hμ_lip x hxX y₁ y₂
      _ ≤ μ_r * ‖y₁ - y₂‖ := by gcongr
  obtain ⟨C_r, hLip_U⟩ :=
    lipschitzOnWith_implicitFixedPoint_of_uniform_contraction hG Set.inter_subset_left
      hU_bdd hμ_r_nonneg hμ_r_lt_one hcontr_U
  exact ⟨δ, hδ_pos, C_r, hLip_U⟩

/-! ### 4. Globalization to Arbitrary Domains via `2ℤ^d` Cubic Regions -/

/-- Closed cubic region `C_k = ∏_{i=1}^d [2 k_i - 3/2, 2 k_i + 3/2]` of side length `3` centered
at the even lattice point `2 k ∈ 2ℤ^d`. -/
def necGridCube {d : ℕ} (k : Fin d → ℤ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (2 * (k i : ℝ) - 3 / 2) (2 * (k i : ℝ) + 3 / 2)}

@[simp]
theorem mem_necGridCube_iff {d : ℕ} {k : Fin d → ℤ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ necGridCube k ↔
      ∀ i : Fin d, 2 * (k i : ℝ) - 3 / 2 ≤ x i ∧ x i ≤ 2 * (k i : ℝ) + 3 / 2 :=
  Iff.rfl

/-- Each cubic region `necGridCube k` is closed in `ℝ^d`. -/
theorem isClosed_necGridCube {d : ℕ} (k : Fin d → ℤ) : IsClosed (necGridCube k) := by
  have h_eq : necGridCube k =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
        Set.Icc (2 * (k i : ℝ) - 3 / 2) (2 * (k i : ℝ) + 3 / 2) := by
    ext x
    simp [necGridCube]
  rw [h_eq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- Each cubic region `necGridCube k` is bounded in `ℝ^d`. -/
theorem isBounded_necGridCube {d : ℕ} (k : Fin d → ℤ) :
    Bornology.IsBounded (necGridCube k) := by
  refine Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin d)) |>.mpr ?_
  refine ⟨Real.sqrt (∑ i : Fin d, (2 * |(k i : ℝ)| + 3 / 2) ^ 2), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs, sq_abs]
  obtain ⟨hlo, hhi⟩ := mem_necGridCube_iff.mp hx i
  have habs_sub : |x i - 2 * (k i : ℝ)| ≤ 3 / 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have htri : |x i| ≤ 2 * |(k i : ℝ)| + 3 / 2 := by
    have h1 : |x i| ≤ |x i - 2 * (k i : ℝ)| + |2 * (k i : ℝ)| := by
      simpa using abs_add_le (x i - 2 * (k i : ℝ)) (2 * (k i : ℝ))
    rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)] at h1
    linarith
  have hpos : 0 ≤ 2 * |(k i : ℝ)| + 3 / 2 := by positivity
  nlinarith [sq_abs (x i), abs_nonneg (x i)]

/-- Every point `x ∈ ℝ^d` has a radius-`1/2` open ball completely contained in `necGridCube k`
for `k_i = ⌊(x_i + 1) / 2⌋`. -/
theorem exists_ball_subset_necGridCube {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ∃ k : Fin d → ℤ, Metric.ball x (1 / 2) ⊆ necGridCube k := by
  let k : Fin d → ℤ := fun i ↦ ⌊(x i + 1) / 2⌋
  refine ⟨k, fun y hy i ↦ ?_⟩
  have hk_lo : (k i : ℝ) ≤ (x i + 1) / 2 := Int.floor_le _
  have hk_hi : (x i + 1) / 2 < (k i : ℝ) + 1 := Int.lt_floor_add_one _
  have hcoord : |y i - x i| < 1 / 2 := by
    have hle : |y i - x i| ≤ ‖y - x‖ := by
      simpa [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hle.trans_lt hy
  obtain ⟨hd_lo, hd_hi⟩ := abs_lt.mp hcoord
  exact ⟨by linarith, by linarith⟩

/-- The `2ℤ^d` side-`3` closed cubes cover all of `ℝ^d`. -/
theorem iUnion_necGridCube {d : ℕ} :
    (⋃ k : Fin d → ℤ, necGridCube k) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨k, hk⟩ := exists_ball_subset_necGridCube x
  exact ⟨k, hk (Metric.mem_ball_self (by positivity))⟩

/-- Restriction consistency of Banach equilibria: restricting a regular implicit operator `G` from
`X` to `X' ⊆ X` yields the exact same fixed point `implicitFixedPoint` at every `x ∈ X'`. -/
theorem implicitFixedPoint_mono_eq {d n : ℕ}
    {X X' : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (hsub : X' ⊆ X)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X') :
    implicitFixedPoint (hG.mono hsub) x = implicitFixedPoint hG x :=
  eq_implicitFixedPoint_of_fixedPt hG (hsub hx) (implicitFixedPoint_eq (hG.mono hsub) hx)

/-- Overlap consistency on intersecting cubic subdomains `necGridCube k ∩ X` and
`necGridCube k' ∩ X`: local equilibrium maps coincide on overlaps by contraction uniqueness. -/
theorem implicitFixedPoint_necGridCube_overlap {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (k k' : Fin d → ℤ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ (necGridCube k ∩ X) ∩ (necGridCube k' ∩ X)) :
    implicitFixedPoint (hG.mono (Set.inter_subset_right : necGridCube k ∩ X ⊆ X)) x =
      implicitFixedPoint (hG.mono (Set.inter_subset_right : necGridCube k' ∩ X ⊆ X)) x := by
  rw [implicitFixedPoint_mono_eq hG Set.inter_subset_right hx.1,
    implicitFixedPoint_mono_eq hG Set.inter_subset_right hx.2]

/-- Necessity for arbitrary (not necessarily bounded) domains `X ⊆ ℝ^d`: for every regular
implicit operator `G` on `X`, the unique equilibrium mapping `implicitFixedPoint hG` is locally
Lipschitz on `X`. -/
theorem locallyLipschitzOn_implicitFixedPoint {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) :
    LocallyLipschitzOn X (implicitFixedPoint hG) := by
  rw [locallyLipschitzOn_iff_forall_ball]
  intro x₀ hx₀
  obtain ⟨k, hk_ball⟩ := exists_ball_subset_necGridCube x₀
  have hCk_bdd : Bornology.IsBounded (necGridCube k ∩ X) :=
    (isBounded_necGridCube k).subset Set.inter_subset_left
  let hGk : IsRegularImplicitOp (necGridCube k ∩ X) G := hG.mono Set.inter_subset_right
  have hx₀_mem : x₀ ∈ necGridCube k ∩ X :=
    ⟨hk_ball (Metric.mem_ball_self (by positivity)), hx₀⟩
  have hloc := (locallyLipschitzOn_implicitFixedPoint_of_isBounded hCk_bdd hGk).2
  obtain ⟨δ, hδ_pos, L, hL⟩ := locallyLipschitzOn_iff_forall_ball.mp hloc x₀ hx₀_mem
  let r : ℝ := min δ (1 / 2)
  have hr_pos : 0 < r := lt_min hδ_pos (by positivity)
  refine ⟨r, hr_pos, L, ?_⟩
  have hsub : X ∩ Metric.ball x₀ r ⊆ (necGridCube k ∩ X) ∩ Metric.ball x₀ δ := by
    rintro x ⟨hxX, hx_r⟩
    have hx_half : x ∈ Metric.ball x₀ (1 / 2) :=
      Metric.ball_subset_ball (min_le_right _ _) hx_r
    have hx_δ : x ∈ Metric.ball x₀ δ :=
      Metric.ball_subset_ball (min_le_left _ _) hx_r
    exact ⟨⟨hk_ball hx_half, hxX⟩, hx_δ⟩
  refine lipschitzOnWith_of_eqOn (hL.mono hsub) fun x hx ↦ ?_
  exact implicitFixedPoint_mono_eq hG Set.inter_subset_right (hsub hx).1

/-- Complete necessity statement on an arbitrary domain `X ⊆ ℝ^d`: a regular implicit operator `G`
on `X` has a unique fixed point `implicitFixedPoint hG x` for each `x ∈ X`, Picard iterates
converge globally from every initial state `y₀ ∈ ℝ^n`, and `implicitFixedPoint hG` is locally
Lipschitz on `X`. -/
theorem existsUnique_fixedPt_and_locallyLipschitzOn {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) :
    (∀ x ∈ X, ∃! y : EuclideanSpace ℝ (Fin n), G y x = y) ∧
    (∀ x ∈ X, ∀ y₀ : EuclideanSpace ℝ (Fin n),
      Tendsto (implicitIterate G y₀ x) atTop (𝓝 (implicitFixedPoint hG x))) ∧
    LocallyLipschitzOn X (implicitFixedPoint hG) :=
  ⟨fun x hx ↦ ⟨implicitFixedPoint hG x, implicitFixedPoint_eq hG hx,
      fun _ hy ↦ eq_implicitFixedPoint_of_fixedPt hG hx hy⟩,
    fun _ hx y₀ ↦ tendsto_implicitIterate_implicitFixedPoint hG hx y₀,
    locallyLipschitzOn_implicitFixedPoint hG⟩

/-- Any mapping `F : ℝ^d → ℝ^n` satisfying `G (F x) x = F x` on `X` for a regular implicit
operator `G` is necessarily locally Lipschitz on `X`. -/
theorem locallyLipschitzOn_of_isRegularImplicitOp {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hG : IsRegularImplicitOp X G) (hFix : ∀ x ∈ X, G (F x) x = F x) :
    LocallyLipschitzOn X F :=
  locallyLipschitzOn_of_eqOn (locallyLipschitzOn_implicitFixedPoint hG) fun x hx ↦
    (eq_implicitFixedPoint_of_fixedPt hG hx (hFix x hx)).symm

/-! ### 5. Sharp Expressivity Characterization and Non-Expressibility Witness -/

/-- Exact expressivity characterization for regular implicit models on arbitrary domains `X ⊆ ℝ^d`:
a mapping `F : ℝ^d → ℝ^n` is the unique equilibrium map of some regular implicit operator `G` on
`X` if and only if `F` is locally Lipschitz on `X`. -/
theorem exists_isRegularImplicitOp_iff_locallyLipschitzOn {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    (∃ G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n),
      IsRegularImplicitOp X G ∧
      ∀ x ∈ X, ∀ y : EuclideanSpace ℝ (Fin n), G y x = y ↔ y = F x) ↔
    LocallyLipschitzOn X F := by
  constructor
  · rintro ⟨G, hG, hFix⟩
    exact locallyLipschitzOn_of_isRegularImplicitOp hG fun x hx ↦ (hFix x hx (F x)).mpr rfl
  · intro hF
    obtain ⟨G, hG, hFix, _⟩ := exists_isRegularImplicitOp_of_locallyLipschitzOn hF
    exact ⟨G, hG, hFix⟩

/-- Compact unit interval `[-1, 1]` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-1) 1}

/-- Continuous `1/2`-Hölder cusp map `x ↦ √|x₀|` on `EuclideanSpace ℝ (Fin 1)`, serving as a
negative witness outside the locally Lipschitz expressivity boundary. -/
noncomputable def sqrtAbsEuclideanMap (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ Real.sqrt |x 0|)

/-- `sqrtAbsEuclideanMap` is globally continuous on `ℝ¹`. -/
theorem continuous_sqrtAbsEuclideanMap : Continuous sqrtAbsEuclideanMap :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ Real.continuous_sqrt.comp (PiLp.continuous_apply 2 _ 0).abs)

/-- Despite being continuous on the compact interval `[-1, 1]`, `sqrtAbsEuclideanMap` is not
locally Lipschitz on `unitIntervalDomain` due to its infinite slope at `0`. -/
theorem not_locallyLipschitzOn_sqrtAbsEuclideanMap :
    ¬ LocallyLipschitzOn unitIntervalDomain sqrtAbsEuclideanMap := by
  intro hLip
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitIntervalDomain := by
    simp [unitIntervalDomain]
  obtain ⟨δ, hδ_pos, L, hL⟩ := locallyLipschitzOn_iff_forall_ball.mp hLip 0 h0_mem
  let t : ℝ := min (δ / 2) (min 1 (1 / (4 * ((L : ℝ) + 1) ^ 2)))
  have ht_pos : 0 < t := lt_min (half_pos hδ_pos) (lt_min zero_lt_one (by positivity))
  have ht_lt_δ : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  have ht_le_one : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have ht_le_bound : t ≤ 1 / (4 * ((L : ℝ) + 1) ^ 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let x : EuclideanSpace ℝ (Fin 1) := (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ t)
  have hx0 : x 0 = t := by simp [x]
  have hx_mem : x ∈ unitIntervalDomain ∩ Metric.ball 0 δ := by
    refine ⟨?_, ?_⟩
    · simp only [unitIntervalDomain, Set.mem_ofPred_eq, hx0, Set.mem_Icc]
      exact ⟨by linarith, ht_le_one⟩
    · rw [Metric.mem_ball, dist_zero_right]
      simpa [x, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_pos ht_pos] using ht_lt_δ
  have h0_ball : (0 : EuclideanSpace ℝ (Fin 1)) ∈ unitIntervalDomain ∩ Metric.ball 0 δ :=
    ⟨h0_mem, Metric.mem_ball_self hδ_pos⟩
  have hineq := lipschitzOnWith_iff_norm_sub_le.mp hL x hx_mem 0 h0_ball
  have hcoord : Real.sqrt t ≤ (L : ℝ) * t := by
    have hnorm_lhs : ‖sqrtAbsEuclideanMap x - sqrtAbsEuclideanMap 0‖ = Real.sqrt t := by
      simp [sqrtAbsEuclideanMap, hx0, EuclideanSpace.norm_eq, abs_of_pos ht_pos]
    have hnorm_rhs : ‖x - 0‖ = t := by
      simp [x, EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs, abs_of_pos ht_pos]
    rw [hnorm_lhs, hnorm_rhs] at hineq
    exact hineq
  have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqrt_le : Real.sqrt t ≤ 1 / (2 * ((L : ℝ) + 1)) := by
    have h1 := Real.sqrt_le_sqrt ht_le_bound
    have hden_pos : 0 < 2 * ((L : ℝ) + 1) := by positivity
    have hsq : 1 / (4 * ((L : ℝ) + 1) ^ 2) = (1 / (2 * ((L : ℝ) + 1))) ^ 2 := by
      field_simp [hden_pos.ne']
      ring
    have hr_nonneg : 0 ≤ 1 / (2 * ((L : ℝ) + 1)) := by positivity
    rw [hsq, Real.sqrt_sq hr_nonneg] at h1
    exact h1
  have hLt_lt : (L : ℝ) * t < Real.sqrt t := by
    have htsq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
    have hmul : ((L : ℝ) + 1) * Real.sqrt t ≤ 1 / 2 := by
      have hden_pos : 0 < 2 * ((L : ℝ) + 1) := by positivity
      have := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : 0 ≤ (L : ℝ) + 1)
      calc
        ((L : ℝ) + 1) * Real.sqrt t
            ≤ ((L : ℝ) + 1) * (1 / (2 * ((L : ℝ) + 1))) := this
        _ = 1 / 2 := by
          field_simp [hden_pos.ne']
    have hL_sqrt : (L : ℝ) * Real.sqrt t < 1 := by linarith
    have hrewrite : (L : ℝ) * t = ((L : ℝ) * Real.sqrt t) * Real.sqrt t := by
      conv_lhs => rw [htsq]
      ring
    calc
      (L : ℝ) * t = ((L : ℝ) * Real.sqrt t) * Real.sqrt t := hrewrite
      _ < 1 * Real.sqrt t := mul_lt_mul_of_pos_right hL_sqrt hsqrt_pos
      _ = Real.sqrt t := one_mul _
  linarith

/-- Sharpness of necessity: no regular implicit operator on `[-1, 1]` can have `x ↦ √|x₀|` as its
equilibrium mapping. -/
theorem not_exists_isRegularImplicitOp_sqrtAbsEuclideanMap :
    ¬ ∃ G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1),
      IsRegularImplicitOp unitIntervalDomain G ∧
      ∀ x ∈ unitIntervalDomain, ∀ y : EuclideanSpace ℝ (Fin 1),
        G y x = y ↔ y = sqrtAbsEuclideanMap x := by
  rw [exists_isRegularImplicitOp_iff_locallyLipschitzOn]
  exact not_locallyLipschitzOn_sqrtAbsEuclideanMap

/-! ### 6. Variant Encoder–Decoder Architecture -/

/-- Inference-time rollout of the encoder–decoder implicit architecture: iterate
`z_t(x) = G(z_{t-1}(x), Q₁(x))` from `z₀` in latent space and decode via `y_t(x) = Q₂(z_t(x))`. -/
def encoderDecoderIterate {X ZIn Z Y : Type*}
    (Q₁ : X → ZIn) (Q₂ : Z → Y) (G : Z → ZIn → Z) (z₀ : Z) (x : X) (t : ℕ) : Y :=
  Q₂ (implicitIterate G z₀ (Q₁ x) t)

@[simp]
theorem encoderDecoderIterate_apply {X ZIn Z Y : Type*}
    (Q₁ : X → ZIn) (Q₂ : Z → Y) (G : Z → ZIn → Z) (z₀ : Z) (x : X) (t : ℕ) :
    encoderDecoderIterate Q₁ Q₂ G z₀ x t = Q₂ (implicitIterate G z₀ (Q₁ x) t) :=
  rfl

/-- Iterating `(z, x) ↦ G(z, Q₁(x))` at `x` coincides identically with iterating `G` at `Q₁(x)`. -/
@[simp]
theorem implicitIterate_comp_input {X ZIn Z : Type*}
    (Q₁ : X → ZIn) (G : Z → ZIn → Z) (z₀ : Z) (x : X) (t : ℕ) :
    implicitIterate (fun z u ↦ G z (Q₁ u)) z₀ x t = implicitIterate G z₀ (Q₁ x) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Precomposing a regular implicit operator `G` on `Y ⊆ ℝ^{d'}` with a globally Lipschitz encoder
`Q₁ : ℝ^d → ℝ^{d'}` mapping `X` into `Y` yields a regular implicit operator
`(z, x) ↦ G(z, Q₁(x))` on `X`. -/
theorem IsRegularImplicitOp.comp_encoder {d d' m : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {Y : Set (EuclideanSpace ℝ (Fin d'))}
    {Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d')}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin m)}
    {K₁ : ℝ≥0} (hQ₁ : LipschitzOnWith K₁ Q₁ X) (hMaps : Set.MapsTo Q₁ X Y)
    (hG : IsRegularImplicitOp Y G) :
    IsRegularImplicitOp X (fun z x ↦ G z (Q₁ x)) := by
  obtain ⟨⟨L₁, L₂, hLz⟩, ⟨μ, hμ_cont, hμ_bdd, hμ_lip⟩⟩ := hG
  refine ⟨⟨L₁ * K₁, L₂ * K₁, fun z ↦ ?_⟩,
    ⟨fun x ↦ μ (Q₁ x), hμ_cont.comp hQ₁.continuousOn hMaps,
      fun x hx ↦ hμ_bdd (Q₁ x) (hMaps hx),
      fun x hx z₁ z₂ ↦ hμ_lip (Q₁ x) (hMaps hx) z₁ z₂⟩⟩
  have hcomp : LipschitzOnWith ((L₁ + L₂ * ‖z‖₊) * K₁) (fun x ↦ G z (Q₁ x)) X :=
    (hLz z).comp hQ₁ hMaps
  have hmod : (L₁ + L₂ * ‖z‖₊) * K₁ = L₁ * K₁ + L₂ * K₁ * ‖z‖₊ := by
    rw [add_mul, mul_right_comm]
  rwa [hmod] at hcomp

/-- Necessity for the encoder–decoder architecture `z_* = G(z_*, Q₁(x))`, `y_* = Q₂(z_*)`:
for any globally Lipschitz encoder `Q₁` on `X`, globally Lipschitz decoder `Q₂` on `ℝ^m`, and
regular latent implicit operator `G` on `Q₁ '' X`, the composite latent update is regular on `X`,
admits a unique latent fixed point `z_*(x)` at each `x ∈ X`, has globally convergent decoded
iterates `encoderDecoderIterate Q₁ Q₂ G z₀ x t → Q₂(z_*(x))`, and induces a locally Lipschitz
readout mapping `x ↦ Q₂(z_*(x))` on `X`. -/
theorem locallyLipschitzOn_encoderDecoder_readout {d d' m n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d')}
    {Q₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin m)}
    {K₁ K₂ : ℝ≥0} (hQ₁ : LipschitzOnWith K₁ Q₁ X) (hQ₂ : LipschitzWith K₂ Q₂)
    (hG : IsRegularImplicitOp (Q₁ '' X) G) :
    ∃ hG_enc : IsRegularImplicitOp X (fun z x ↦ G z (Q₁ x)),
      (∀ x ∈ X, ∃! z : EuclideanSpace ℝ (Fin m), G z (Q₁ x) = z) ∧
      (∀ x ∈ X, ∀ z₀ : EuclideanSpace ℝ (Fin m),
        Tendsto (encoderDecoderIterate Q₁ Q₂ G z₀ x) atTop
          (𝓝 (Q₂ (implicitFixedPoint hG_enc x)))) ∧
      LocallyLipschitzOn X (fun x ↦ Q₂ (implicitFixedPoint hG_enc x)) := by
  have hG_enc : IsRegularImplicitOp X (fun z x ↦ G z (Q₁ x)) :=
    hG.comp_encoder hQ₁ (Set.mapsTo_image Q₁ X)
  refine ⟨hG_enc,
    fun x hx ↦ ⟨implicitFixedPoint hG_enc x, implicitFixedPoint_eq hG_enc hx,
      fun _ hz ↦ eq_implicitFixedPoint_of_fixedPt hG_enc hx hz⟩,
    fun x hx z₀ ↦ ?_, ?_⟩
  · have hlatent := tendsto_implicitIterate_implicitFixedPoint hG_enc hx z₀
    have hfun : implicitIterate (fun z u ↦ G z (Q₁ u)) z₀ x = implicitIterate G z₀ (Q₁ x) :=
      funext (implicitIterate_comp_input Q₁ G z₀ x)
    rw [hfun] at hlatent
    exact hQ₂.continuous.continuousAt.tendsto.comp hlatent
  · have hLatent_lip : LocallyLipschitzOn X (implicitFixedPoint hG_enc) :=
      locallyLipschitzOn_implicitFixedPoint hG_enc
    rw [locallyLipschitzOn_iff_forall_ball] at hLatent_lip ⊢
    intro x hx
    obtain ⟨δ, hδ, L, hL⟩ := hLatent_lip x hx
    exact ⟨δ, hδ, K₂ * L, hQ₂.comp_lipschitzOnWith hL⟩

/-- Sufficiency for the encoder–decoder architecture: every locally Lipschitz target `F` on `X` is
realized by globally Lipschitz maps `Q₁, Q₂` (specifically identity maps) and a regular implicit
operator `G` on `Q₁ '' X` such that `z ↦ G(z, Q₁(x))` has a unique fixed point `z_*(x)` and
`Q₂(z_*(x)) = F(x)` for all `x ∈ X`. -/
theorem exists_encoderDecoder_of_locallyLipschitzOn {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    (hF : LocallyLipschitzOn X F) :
    ∃ (Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
      (Q₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)),
      (∃ K₁ : ℝ≥0, LipschitzWith K₁ Q₁) ∧
      (∃ K₂ : ℝ≥0, LipschitzWith K₂ Q₂) ∧
      IsRegularImplicitOp (Q₁ '' X) G ∧
      (∀ x ∈ X, (∃! z : EuclideanSpace ℝ (Fin n), G z (Q₁ x) = z) ∧
        ∀ z : EuclideanSpace ℝ (Fin n), G z (Q₁ x) = z → Q₂ z = F x) ∧
      (∀ x ∈ X, ∀ z₀ : EuclideanSpace ℝ (Fin n),
        Tendsto (encoderDecoderIterate Q₁ Q₂ G z₀ x) atTop (𝓝 (F x))) := by
  obtain ⟨G, hG, hFix, hConv⟩ := exists_isRegularImplicitOp_of_locallyLipschitzOn hF
  refine ⟨id, id, G, ⟨1, LipschitzWith.id⟩, ⟨1, LipschitzWith.id⟩, by simpa using hG,
    fun x hx ↦ ⟨⟨F x, (hFix x hx (F x)).mpr rfl, fun z hz ↦ (hFix x hx z).mp hz⟩,
      fun z hz ↦ (hFix x hx z).mp hz⟩,
    fun x hx z₀ ↦ hConv x hx z₀⟩

/-- Expressivity invariance of encoder–decoder implicit models across arbitrary latent dimensions:
a target `F : ℝ^d → ℝ^n` on `X` is realizable by an encoder–decoder model `(Q₁, G, Q₂)` with
globally Lipschitz `Q₁, Q₂` and regular `G` on `Q₁ '' X` if and only if `F` is locally Lipschitz
on `X`. -/
theorem locallyLipschitzOn_iff_exists_encoderDecoder {d n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    LocallyLipschitzOn X F ↔
      ∃ (d' m : ℕ)
        (Q₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d'))
        (Q₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
        (G : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin m)),
        (∃ K₁ : ℝ≥0, LipschitzOnWith K₁ Q₁ X) ∧
        (∃ K₂ : ℝ≥0, LipschitzWith K₂ Q₂) ∧
        IsRegularImplicitOp (Q₁ '' X) G ∧
        ∀ x ∈ X, ∀ z : EuclideanSpace ℝ (Fin m), G z (Q₁ x) = z → Q₂ z = F x := by
  constructor
  · intro hF
    obtain ⟨Q₁, Q₂, G, ⟨K₁, hQ₁⟩, ⟨K₂, hQ₂⟩, hG, hFix, _⟩ :=
      exists_encoderDecoder_of_locallyLipschitzOn hF
    exact ⟨d, n, Q₁, Q₂, G, ⟨K₁, hQ₁.lipschitzOnWith⟩, ⟨K₂, hQ₂⟩, hG,
      fun x hx z hz ↦ (hFix x hx).2 z hz⟩
  · rintro ⟨d', m, Q₁, Q₂, G, ⟨K₁, hQ₁⟩, ⟨K₂, hQ₂⟩, hG, hReadout⟩
    obtain ⟨hG_enc, _, _, hLip⟩ := locallyLipschitzOn_encoderDecoder_readout hQ₁ hQ₂ hG
    refine locallyLipschitzOn_of_eqOn hLip fun x hx ↦ ?_
    exact hReadout x hx (implicitFixedPoint hG_enc x) (implicitFixedPoint_eq hG_enc hx)

end Papers.arxiv_2510_03638
