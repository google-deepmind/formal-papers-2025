module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.WaveChains

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Smooth Weak PDE Solution Classes for the Dam-Break Problem

Defines the fixed-bed-trace piecewise-$C^1$ shallow-water weak PDE competitor class
`IsWeakDamSolution g b₀ b₁ T Vₗ W` and the unrestricted càdlàg-bed-trace branching class
`IsWeakDamSolutionCadlag g b₀ b₁ T Vₗ W` for Theorem 5.1 of `arXiv:2502.08329v2`, and proves:

* Every `IsDamRiemannSolution` belongs to `IsWeakDamSolution`
  (`isWeakDamSolution_of_isDamRiemannSolution`), and every `IsWeakDamSolution` belongs to
  `IsWeakDamSolutionCadlag` (`isWeakDamSolutionCadlag_of_isWeakDamSolution`).
* Forward derivative reduction at `τ = 0`: any `IsWeakDamSolution` or `IsWeakDamSolutionCadlag`
  yields an admissible dam-break connection `(V₀_init, V₁_init)` matching its forward energy
  derivative at `τ = 0` (`damConnection_and_rate_of_weakDamSolution_zero`,
  `damConnection_and_rate_of_weakDamSolutionCadlag_zero`).
* Forward derivative invariance at `τ > 0` for continuous bed traces: any `IsWeakDamSolution`
  agreeing with an admissible `damWaveProfile` for `t < τ` has the exact same forward energy
  derivative at `t = τ` (`hasDerivWithinAt_weakDamSolution_eq_damWave_gt`), without forcing
  self-similarity on `t > τ`, whereas `IsWeakDamSolutionCadlag` permits discontinuous bed-trace
  branching at `τ > 0` (which refutes Theorem 5.1 at `τ > 0` when `[b] < maxDepthRoot`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology

/-! ### 1. Smooth PDE strips, interface chains, and weak solution classes -/

section WeakDamDef

/-- A single $C^1$ shallow-water PDE strip `(α(t), β(t))` over `[τ, τ + δ)` matching a $C^1$
solution `W_ext` of `IsSmoothSWOn g W_ext U` with edge limits `A, B` as `t → τ⁺`. -/
structure IsSWStrip (g b_bed τ δ : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ)
    (α β α' β' : ℝ → ℝ) (A B : Fin 2 → ℝ) : Prop where
  hle : ∀ t ∈ Ico τ (τ + δ), α t ≤ β t
  hα_tau : HasDerivWithinAt α (α' τ) (Ici τ) τ
  hβ_tau : HasDerivWithinAt β (β' τ) (Ici τ) τ
  hα_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt α (α' t) t
  hβ_oo : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt β (β' t) t
  hα'_cont : ContinuousOn α' (Ioo τ (τ + δ))
  hβ'_cont : ContinuousOn β' (Ioo τ (τ + δ))
  hα'_tend : Tendsto α' (𝓝[>] τ) (𝓝 (α' τ))
  hβ'_tend : Tendsto β' (𝓝[>] τ) (𝓝 (β' τ))
  has_ext : ∃ (W_ext : ℝ → ℝ → Fin 2 → ℝ) (U : Set (ℝ × ℝ)),
    IsOpen U ∧
    IsSmoothSWOn g W_ext U ∧
    (∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Icc (α t) (β t), (x, t) ∈ U) ∧
    (∀ t ∈ Ioo τ (τ + δ), ∀ x ∈ Ioo (α t) (β t), W x t = W_ext x t) ∧
    Tendsto (fun t ↦ W_ext (α t) t) (𝓝[>] τ) (𝓝 A) ∧
    Tendsto (fun t ↦ W_ext (β t) t) (𝓝[>] τ) (𝓝 B) ∧
    (α τ < β τ → (∀ x ∈ Icc (α τ) (β τ), (x, τ) ∈ U) ∧
      (∀ x ∈ Ioo (α τ) (β τ), W x τ = W_ext x τ))
  hcont_int : ContinuousWithinAt
    (fun t ↦ ∫ x in (α t)..(β t), swEnergy g b_bed (W x t)) (Ici τ) τ

private lemma intervalIntegrable_of_eqOn_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : IntervalIntegrable g volume a b) (heq : EqOn f g (Ioo a b)) :
    IntervalIntegrable f volume a b := by
  refine ⟨?_, ?_⟩
  · exact ((hg.1.mono_set Ioo_subset_Ioc_self).congr_fun heq.symm measurableSet_Ioo).congr_set_ae
      Ioo_ae_eq_Ioc.symm
  · rw [Ioc_eq_empty hab.not_gt]
    exact integrableOn_empty

theorem isSWStrip_intervalIntegrable {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
    (hs : IsSWStrip g b_bed τ δ W α β α' β' A B) :
    ∀ t ∈ Ico τ (τ + δ),
      IntervalIntegrable (fun x ↦ swEnergy g b_bed (W x t)) volume (α t) (β t) := by
  intro t ht
  obtain ⟨W_ext, U, _hU, hSW, hsub, hW_eq, _, _, htau⟩ := hs.has_ext
  have hη_cont : Continuous (swEnergy g b_bed) := by
    change Continuous (fun V : Fin 2 → ℝ ↦ V 0 * (V 1 ^ 2 / 2) + g / 2 * V 0 ^ 2 + b_bed * V 0)
    fun_prop
  rcases eq_or_lt_of_le (hs.hle t ht) with heq | hlt
  · rw [heq]
  · have hsub_t : ∀ x ∈ Icc (α t) (β t), (x, t) ∈ U := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · exact (htau hlt).1
      · exact hsub t ⟨ht_gt, ht.2⟩
    have hW_t : ∀ x ∈ Ioo (α t) (β t), W x t = W_ext x t := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · exact (htau hlt).2
      · exact hW_eq t ⟨ht_gt, ht.2⟩
    have hcont_ext : ContinuousOn (fun x ↦ swEnergy g b_bed (W_ext x t)) (Icc (α t) (β t)) := by
      have hW_x : ContinuousOn (fun x ↦ W_ext x t) (Icc (α t) (β t)) :=
        hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx ↦ hsub_t x hx
      exact hη_cont.comp_continuousOn hW_x
    exact intervalIntegrable_of_eqOn_Ioo hlt.le (hcont_ext.intervalIntegrable_of_Icc hlt.le)
      fun x hx ↦ congrArg (swEnergy g b_bed) (hW_t x hx)

/-- Elementary wave classification of a degenerate strip (`α τ = β τ`) opening at `t = τ`
(covers constant sectors, centered $1$-rarefactions, centered $2$-rarefactions, and
$1$-rarefactions to vacuum; $2$-rarefactions emerging from vacuum are not included). -/
@[expose] def IsDegenerateStripWave (g : ℝ) (α' β' : ℝ → ℝ) (τ : ℝ) (A B : Fin 2 → ℝ)
    (segs : List WaveSeg) : Prop :=
  (A = B ∧ α' τ ≤ β' τ ∧ segs = [⟨.const, A, B, α' τ, β' τ⟩]) ∨
  (IsOneRarefaction g A B ∧ segs = [⟨.raref1, A, B, α' τ, β' τ⟩] ∧
    α' τ = PDE.ShallowWater.swEigenvalues g A 0 ∧
    β' τ = PDE.ShallowWater.swEigenvalues g B 0) ∨
  (IsTwoRarefaction g A B ∧ segs = [⟨.raref2, A, B, α' τ, β' τ⟩] ∧
    α' τ = PDE.ShallowWater.swEigenvalues g A 1 ∧
    β' τ = PDE.ShallowWater.swEigenvalues g B 1) ∨
  (IsPosOneRarefactionVacuum g A ∧ B 0 = 0 ∧ segs = [⟨.raref1Vac, A, ![0, 0], α' τ, β' τ⟩] ∧
    α' τ = PDE.ShallowWater.swEigenvalues g A 0 ∧
    β' τ = A 1 + 2 * Real.sqrt (g * A 0))

/-- Recursive piecewise-$C^1$ shallow-water PDE partition of `[α(t), β(t)]` over `[τ, τ + δ)`. -/
inductive IsSWChain (g b_bed τ δ : ℝ) (W : ℝ → ℝ → Fin 2 → ℝ) :
    (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) →
    (Fin 2 → ℝ) → (Fin 2 → ℝ) → List WaveSeg → Prop
  | nondeg {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
      (hlt : α τ < β τ)
      (hstrip : IsSWStrip g b_bed τ δ W α β α' β' A B) :
      IsSWChain g b_bed τ δ W α β α' β' A B []
  | deg {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {segs : List WaveSeg}
      (heq : α τ = β τ)
      (hwave : IsDegenerateStripWave g α' β' τ A B segs)
      (hstrip : IsSWStrip g b_bed τ δ W α β α' β' A B) :
      IsSWChain g b_bed τ δ W α β α' β' A B segs
  | join {α γ β α' γ' β' : ℝ → ℝ} {A B_L A_R B : Fin 2 → ℝ}
      {segs₁ iface segs₂ : List WaveSeg}
      (hleft : IsSWChain g b_bed τ δ W α γ α' γ' A B_L segs₁)
      (hright : IsSWChain g b_bed τ δ W γ β γ' β' A_R B segs₂)
      (hif : (B_L = A_R ∧ iface = []) ∨
        (B_L 0 = 0 ∧ A_R 0 = 0 ∧ iface = []) ∨
        (IsLaxShock g (γ' τ) B_L A_R ∧ iface = [⟨.shock (γ' τ), B_L, A_R, γ' τ, γ' τ⟩])) :
      IsSWChain g b_bed τ δ W α β α' β' A B (segs₁ ++ iface ++ segs₂)

/-- Piecewise-smooth weak PDE solution class with **continuous bed traces** on `(0, T)` for the
dam-break Riemann problem on `ℝ × [0, T]` with step bathymetry `bedStep b₀ b₁` and left data `Vₗ`:
1. Exact Riemann initial data on `t ≤ 0`;
2. Weak time-continuity of primitive spatial integrals `∫ a..b W x t i` on `[0, T]`;
3. Two-sided continuous bed-jump traces `(V₀(t), V₁(t))` on `(0, T)` with `t → 0⁺` limit
   `(V₀_init, V₁_init)` satisfying stationary shadow-wave Rankine–Hugoniot and jump entropy
   admissibility;
4. Local piecewise-$C^1$ smooth-strip + Lax-shock decompositions `IsSWChain` on `[-L, 0]` and
   `[0, L]` at every `τ ∈ [0, T)` (with degenerate strips classified by `IsDegenerateStripWave`).

Note on scope: Because `ContinuousOn V₀ (Ioo 0 T) ∧ ContinuousOn V₁ (Ioo 0 T)` fixes the forward
(`t → τ⁺`) bed traces to the past (`t → τ⁻`) limit at every `τ ∈ (0, T)`, this class rules out
competitors whose bed traces `(V₀(t), V₁(t))` jump discontinuously at `τ > 0` (see
`IsWeakDamSolutionCadlag` and `counterexample_theorem5_1_cadlag_branching`). -/
structure IsWeakDamSolution (g b₀ b₁ T : ℝ) (Vₗ : Fin 2 → ℝ)
    (W : ℝ → ℝ → Fin 2 → ℝ) : Prop where
  ht_pos : 0 < T
  init : ∀ x : ℝ, ∀ t ≤ 0, W x t = if x < 0 then Vₗ else ![0, 0]
  weak_cont : ∀ a b : ℝ, ∀ i : Fin 2, ContinuousOn (fun t ↦ ∫ x in a..b, W x t i) (Icc 0 T)
  bed_traces : ∃ (V₀ V₁ : ℝ → Fin 2 → ℝ) (V₀_init V₁_init : Fin 2 → ℝ),
    ContinuousOn V₀ (Ioo 0 T) ∧ ContinuousOn V₁ (Ioo 0 T) ∧
    Tendsto V₀ (𝓝[>] 0) (𝓝 V₀_init) ∧ Tendsto V₁ (𝓝[>] 0) (𝓝 V₁_init) ∧
    (∀ t ∈ Ioo 0 T, 0 < V₀ t 0 ∧ 0 ≤ V₁ t 0 ∧
      (∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ (V₀ t) (V₁ t) χ) ∧
      IsJumpEntropyAdmissible b₀ b₁ (V₀ t) (V₁ t)) ∧
    0 < V₀_init 0 ∧ 0 ≤ V₁_init 0 ∧
    (∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀_init V₁_init χ) ∧
    IsJumpEntropyAdmissible b₀ b₁ V₀_init V₁_init ∧
    (∀ L > 0, ∃ δ > 0, δ ≤ T ∧
      ∃ segs_L segs_R : List WaveSeg,
        IsSWChain g b₀ 0 δ W (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          Vₗ V₀_init segs_L ∧
        IsSWChain g b₁ 0 δ W (fun _ ↦ 0) (fun _ ↦ L) (fun _ ↦ 0) (fun _ ↦ 0)
          V₁_init ![0, 0] segs_R) ∧
    (∀ τ ∈ Ioo 0 T, ∀ L > 0,
      (∃ r > 0, ∀ t ∈ Ico 0 τ,
        (∀ x ∈ Ioo (-L - r) (-L + r), W x t = Vₗ) ∧
        (∀ x ∈ Ioo (L - r) (L + r), W x t = ![0, 0])) →
      ∃ δ > 0, τ + δ ≤ T ∧
        ∃ segs_L segs_R : List WaveSeg,
          IsSWChain g b₀ τ δ W (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
            Vₗ (V₀ τ) segs_L ∧
          IsSWChain g b₁ τ δ W (fun _ ↦ 0) (fun _ ↦ L) (fun _ ↦ 0) (fun _ ↦ 0)
            (V₁ τ) ![0, 0] segs_R)

/-- Unrestricted càdlàg-bed-trace piecewise-smooth weak PDE solution class for the dam-break
Riemann problem on `ℝ × [0, T]`: identical to `IsWeakDamSolution` except that at each branching
time `τ ∈ (0, T)`, the forward (`t → τ⁺`) bed-jump traces `(V₀_τ, V₁_τ)` are arbitrary admissible
stationary-shadow-wave traces without requiring two-sided continuity of `(V₀, V₁)` across `τ`. -/
structure IsWeakDamSolutionCadlag (g b₀ b₁ T : ℝ) (Vₗ : Fin 2 → ℝ)
    (W : ℝ → ℝ → Fin 2 → ℝ) : Prop where
  ht_pos : 0 < T
  init : ∀ x : ℝ, ∀ t ≤ 0, W x t = if x < 0 then Vₗ else ![0, 0]
  weak_cont : ∀ a b : ℝ, ∀ i : Fin 2, ContinuousOn (fun t ↦ ∫ x in a..b, W x t i) (Icc 0 T)
  init_chain : ∃ V₀_init V₁_init : Fin 2 → ℝ,
    0 < V₀_init 0 ∧ 0 ≤ V₁_init 0 ∧
    (∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀_init V₁_init χ) ∧
    IsJumpEntropyAdmissible b₀ b₁ V₀_init V₁_init ∧
    (∀ L > 0, ∃ δ > 0, δ ≤ T ∧
      ∃ segs_L segs_R : List WaveSeg,
        IsSWChain g b₀ 0 δ W (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
          Vₗ V₀_init segs_L ∧
        IsSWChain g b₁ 0 δ W (fun _ ↦ 0) (fun _ ↦ L) (fun _ ↦ 0) (fun _ ↦ 0)
          V₁_init ![0, 0] segs_R)
  pos_chain : ∀ τ ∈ Ioo 0 T, ∀ L > 0,
    (∃ r > 0, ∀ t ∈ Ico 0 τ,
      (∀ x ∈ Ioo (-L - r) (-L + r), W x t = Vₗ) ∧
      (∀ x ∈ Ioo (L - r) (L + r), W x t = ![0, 0])) →
    ∃ δ > 0, τ + δ ≤ T ∧
      ∃ V₀_τ V₁_τ : Fin 2 → ℝ,
        0 < V₀_τ 0 ∧ 0 ≤ V₁_τ 0 ∧
        (∃ χ : ℝ, IsStationaryShadowWaveRH g b₀ b₁ V₀_τ V₁_τ χ) ∧
        IsJumpEntropyAdmissible b₀ b₁ V₀_τ V₁_τ ∧
        ∃ segs_L segs_R : List WaveSeg,
          IsSWChain g b₀ τ δ W (fun _ ↦ -L) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
            Vₗ V₀_τ segs_L ∧
          IsSWChain g b₁ τ δ W (fun _ ↦ 0) (fun _ ↦ L) (fun _ ↦ 0) (fun _ ↦ 0)
            V₁_τ ![0, 0] segs_R

/-- Every continuous-bed-trace weak solution in `IsWeakDamSolution` belongs to
`IsWeakDamSolutionCadlag`. -/
theorem isWeakDamSolutionCadlag_of_isWeakDamSolution {g b₀ b₁ T : ℝ} {Vₗ : Fin 2 → ℝ}
    {W : ℝ → ℝ → Fin 2 → ℝ} (hweak : IsWeakDamSolution g b₀ b₁ T Vₗ W) :
    IsWeakDamSolutionCadlag g b₀ b₁ T Vₗ W := by
  obtain ⟨V₀, V₁, V₀_init, V₁_init, _, _, _, _, hbt_oo, hh₀_init, hh₁_init, hSW_init,
    hadm_init, hinit, hpos⟩ := hweak.bed_traces
  refine ⟨hweak.ht_pos, hweak.init, hweak.weak_cont,
    ⟨V₀_init, V₁_init, hh₀_init, hh₁_init, hSW_init, hadm_init, hinit⟩, ?_⟩
  intro τ hτ L hL hbox
  obtain ⟨δ, hδ, hδT, segs_L, segs_R, hcL, hcR⟩ := hpos τ hτ L hL hbox
  obtain ⟨hh₀_τ, hh₁_τ, hSW_τ, hadm_τ⟩ := hbt_oo τ hτ
  exact ⟨δ, hδ, hδT, V₀ τ, V₁ τ, hh₀_τ, hh₁_τ, hSW_τ, hadm_τ, segs_L, segs_R, hcL, hcR⟩

theorem isSWStrip_mono_delta {g b_bed τ δ δ' : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
    (hδ' : δ' ≤ δ) (hs : IsSWStrip g b_bed τ δ W α β α' β' A B) :
    IsSWStrip g b_bed τ δ' W α β α' β' A B := by
  obtain ⟨W_ext, U, hU, hSW, hsub, hW_eq, hA, hB, htau⟩ := hs.has_ext
  have hle_end : τ + δ' ≤ τ + δ := by linarith
  exact ⟨fun t ht ↦ hs.hle t ⟨ht.1, ht.2.trans_le hle_end⟩,
    hs.hα_tau, hs.hβ_tau,
    fun t ht ↦ hs.hα_oo t ⟨ht.1, ht.2.trans_le hle_end⟩,
    fun t ht ↦ hs.hβ_oo t ⟨ht.1, ht.2.trans_le hle_end⟩,
    hs.hα'_cont.mono (Ioo_subset_Ioo_right hle_end),
    hs.hβ'_cont.mono (Ioo_subset_Ioo_right hle_end),
    hs.hα'_tend, hs.hβ'_tend,
    ⟨W_ext, U, hU, hSW,
      fun t ht ↦ hsub t ⟨ht.1, ht.2.trans_le hle_end⟩,
      fun t ht ↦ hW_eq t ⟨ht.1, ht.2.trans_le hle_end⟩,
      hA, hB, htau⟩,
    hs.hcont_int⟩

theorem isSWChain_mono_delta {g b_bed τ δ δ' : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {segs : List WaveSeg}
    (hδ' : δ' ≤ δ) (hc : IsSWChain g b_bed τ δ W α β α' β' A B segs) :
    IsSWChain g b_bed τ δ' W α β α' β' A B segs := by
  induction hc with
  | nondeg hlt hs => exact IsSWChain.nondeg hlt (isSWStrip_mono_delta hδ' hs)
  | deg heq hwave hs => exact IsSWChain.deg heq hwave (isSWStrip_mono_delta hδ' hs)
  | join _ _ hif ih1 ih2 => exact IsSWChain.join ih1 ih2 hif

theorem isSWStrip_congr_on {g b_bed τ δ : ℝ} {W₁ W₂ : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
    (hδ : 0 < δ) (hs : IsSWStrip g b_bed τ δ W₁ α β α' β' A B)
    (hW : ∀ t ∈ Ico τ (τ + δ), ∀ x ∈ Ioo (α t) (β t), W₂ x t = W₁ x t) :
    IsSWStrip g b_bed τ δ W₂ α β α' β' A B := by
  obtain ⟨W_ext, U, hU, hSW, hsub, hW_eq, hA, hB, htau⟩ := hs.has_ext
  have hae : ∀ c : ℝ, ∀ᵐ x : ℝ ∂volume, x ≠ c := fun c ↦ by simp [ae_iff]
  refine ⟨hs.hle, hs.hα_tau, hs.hβ_tau, hs.hα_oo, hs.hβ_oo, hs.hα'_cont, hs.hβ'_cont,
    hs.hα'_tend, hs.hβ'_tend, ⟨W_ext, U, hU, hSW, hsub, ?_, hA, hB, ?_⟩, ?_⟩
  · intro t ht x hx
    exact (hW t ⟨ht.1.le, ht.2⟩ x hx).trans (hW_eq t ht x hx)
  · intro hlt
    exact ⟨(htau hlt).1, fun x hx ↦
      (hW τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩ x hx).trans ((htau hlt).2 x hx)⟩
  · have hev : (fun t ↦ ∫ x in (α t)..(β t), swEnergy g b_bed (W₂ x t)) =ᶠ[𝓝[≥] τ]
        fun t ↦ ∫ x in (α t)..(β t), swEnergy g b_bed (W₁ x t) := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (lt_add_of_pos_right τ hδ)] with t ht_lt ht_ge
      have ht_mem : t ∈ Ico τ (τ + δ) := ⟨ht_ge, ht_lt⟩
      rcases eq_or_lt_of_le (hs.hle t ht_mem) with heq | hlt
      · simp [heq]
      · refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hlt.le]
        filter_upwards [hae (β t)] with x hxb hx_mem
        exact congrArg (swEnergy g b_bed)
          (hW t ht_mem x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩)
    have h0 : (∫ x in (α τ)..(β τ), swEnergy g b_bed (W₂ x τ)) =
        ∫ x in (α τ)..(β τ), swEnergy g b_bed (W₁ x τ) := by
      rcases eq_or_lt_of_le (hs.hle τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩) with heq | hlt
      · simp [heq]
      · refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hlt.le]
        filter_upwards [hae (β τ)] with x hxb hx_mem
        exact congrArg (swEnergy g b_bed)
          (hW τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩ x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩)
    exact hs.hcont_int.congr_of_eventuallyEq hev h0

private lemma isSWChain_hle_aux {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {segs : List WaveSeg}
    (hc : IsSWChain g b_bed τ δ W α β α' β' A B segs) :
    ∀ t ∈ Ico τ (τ + δ), α t ≤ β t := by
  induction hc with
  | nondeg _ hs => exact hs.hle
  | deg _ _ hs => exact hs.hle
  | join _ _ _ ih1 ih2 => intro t ht; exact (ih1 t ht).trans (ih2 t ht)

theorem isSWChain_congr_on {g b_bed τ δ : ℝ} {W₁ W₂ : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {segs : List WaveSeg}
    (hδ : 0 < δ) (hc : IsSWChain g b_bed τ δ W₁ α β α' β' A B segs)
    (hW : ∀ t ∈ Ico τ (τ + δ), ∀ x ∈ Ioo (α t) (β t), W₂ x t = W₁ x t) :
    IsSWChain g b_bed τ δ W₂ α β α' β' A B segs := by
  induction hc with
  | nondeg hlt hs => exact IsSWChain.nondeg hlt (isSWStrip_congr_on hδ hs hW)
  | deg heq hwave hs => exact IsSWChain.deg heq hwave (isSWStrip_congr_on hδ hs hW)
  | @join α γ β α' γ' β' A B_L A_R B segs₁ iface segs₂ hleft hright hif ih1 ih2 =>
    refine IsSWChain.join (ih1 fun t ht x hx ↦ ?_) (ih2 fun t ht x hx ↦ ?_) hif
    · exact hW t ht x ⟨hx.1, hx.2.trans_le (isSWChain_hle_aux hright t ht)⟩
    · exact hW t ht x ⟨(isSWChain_hle_aux hleft t ht).trans_lt hx.1, hx.2⟩

theorem isSWStrip_shift {g b_bed τ δ t₀ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
    (hs : IsSWStrip g b_bed τ δ W α β α' β' A B) :
    IsSWStrip g b_bed (τ + t₀) δ (fun x t ↦ W x (t - t₀))
      (fun t ↦ α (t - t₀)) (fun t ↦ β (t - t₀))
      (fun t ↦ α' (t - t₀)) (fun t ↦ β' (t - t₀)) A B := by
  obtain ⟨W_ext, U, hU, hSW, hsub, hW_eq, hA, hB, htau⟩ := hs.has_ext
  have hshift_sub_mem : ∀ t, t ∈ Ioo (τ + t₀) (τ + t₀ + δ) → t - t₀ ∈ Ioo τ (τ + δ) :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hshift_tend_gt : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[>] (τ + t₀)) (𝓝[>] τ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun t : ℝ ↦ t - t₀) (τ + t₀) :=
        continuousAt_id.sub continuousAt_const
      simpa using hcont.continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change τ < t - t₀
      linarith [mem_Ioi.mp ht]
  have hshift_tend_ge : Tendsto (fun t : ℝ ↦ t - t₀) (𝓝[≥] (τ + t₀)) (𝓝[≥] τ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun t : ℝ ↦ t - t₀) (τ + t₀) :=
        continuousAt_id.sub continuousAt_const
      simpa using hcont.continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with t ht
      change τ ≤ t - t₀
      linarith [mem_Ici.mp ht]
  have hder_shift_within :
      HasDerivWithinAt (fun t : ℝ ↦ t - t₀) 1 (Ici (τ + t₀)) (τ + t₀) :=
    ((hasDerivAt_id (τ + t₀)).sub_const t₀).hasDerivWithinAt
  have hα_tau' : HasDerivWithinAt (fun t ↦ α (t - t₀)) (α' ((τ + t₀) - t₀))
      (Ici (τ + t₀)) (τ + t₀) := by
    rw [add_sub_cancel_right]
    have hcomp := (show HasDerivWithinAt α (α' τ) (Ici τ) ((τ + t₀) - t₀) from by
      simpa [add_sub_cancel_right] using hs.hα_tau).comp (τ + t₀) hder_shift_within
      (fun t ht ↦ by change τ ≤ t - t₀; linarith [mem_Ici.mp ht])
    simpa [Function.comp_def, mul_one] using hcomp
  have hβ_tau' : HasDerivWithinAt (fun t ↦ β (t - t₀)) (β' ((τ + t₀) - t₀))
      (Ici (τ + t₀)) (τ + t₀) := by
    rw [add_sub_cancel_right]
    have hcomp := (show HasDerivWithinAt β (β' τ) (Ici τ) ((τ + t₀) - t₀) from by
      simpa [add_sub_cancel_right] using hs.hβ_tau).comp (τ + t₀) hder_shift_within
      (fun t ht ↦ by change τ ≤ t - t₀; linarith [mem_Ici.mp ht])
    simpa [Function.comp_def, mul_one] using hcomp
  let U₁ : Set (ℝ × ℝ) := { p : ℝ × ℝ | (p.1, p.2 - t₀) ∈ U }
  have hU₁ : IsOpen U₁ := hU.preimage (continuous_fst.prodMk (continuous_snd.sub continuous_const))
  have hSW₁ : IsSmoothSWOn g (fun x t ↦ W_ext x (t - t₀)) U₁ := by
    refine ⟨?_, fun x t hxt ↦ ?_⟩
    · have hcd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (p.1, p.2 - t₀)) :=
        contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
      exact hSW.1.comp hcd.contDiffOn fun _ h ↦ h
    · obtain ⟨hnn, ht, hx, ut, ux, hht, hhx, hut, hux, he1, he2⟩ := hSW.2 x (t - t₀) hxt
      refine ⟨hnn, ht, hx, ut, ux, ?_, hhx, ?_, hux, he1, he2⟩
      · simpa [Function.comp_def, mul_one] using hht.comp t ((hasDerivAt_id t).sub_const t₀)
      · simpa [Function.comp_def, mul_one] using hut.comp t ((hasDerivAt_id t).sub_const t₀)
  refine ⟨fun t ht ↦ hs.hle (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    hα_tau', hβ_tau',
    fun t ht ↦ by simpa [Function.comp_def, mul_one] using
      (hs.hα_oo (t - t₀) (hshift_sub_mem t ht)).comp t ((hasDerivAt_id t).sub_const t₀),
    fun t ht ↦ by simpa [Function.comp_def, mul_one] using
      (hs.hβ_oo (t - t₀) (hshift_sub_mem t ht)).comp t ((hasDerivAt_id t).sub_const t₀),
    hs.hα'_cont.comp (continuousOn_id.sub continuousOn_const) hshift_sub_mem,
    hs.hβ'_cont.comp (continuousOn_id.sub continuousOn_const) hshift_sub_mem,
    by simpa [Function.comp_def, add_sub_cancel_right] using hs.hα'_tend.comp hshift_tend_gt,
    by simpa [Function.comp_def, add_sub_cancel_right] using hs.hβ'_tend.comp hshift_tend_gt,
    ⟨fun x t ↦ W_ext x (t - t₀), U₁, hU₁, hSW₁,
      fun t ht x hx ↦ hsub (t - t₀) (hshift_sub_mem t ht) x hx,
      fun t ht x hx ↦ hW_eq (t - t₀) (hshift_sub_mem t ht) x hx,
      by simpa [Function.comp_def] using hA.comp hshift_tend_gt,
      by simpa [Function.comp_def] using hB.comp hshift_tend_gt,
      fun hlt ↦ by
        simp only [add_sub_cancel_right] at hlt ⊢
        obtain ⟨h1, h2⟩ := htau hlt
        exact ⟨fun x hx ↦ by simpa only [U₁, Set.mem_ofPred_eq, add_sub_cancel_right] using h1 x hx,
          fun x hx ↦ h2 x hx⟩⟩, ?_⟩
  have hcomp := hs.hcont_int.tendsto.comp hshift_tend_ge
  simpa [ContinuousWithinAt, Function.comp_def, add_sub_cancel_right] using hcomp

theorem isSWChain_shift {g b_bed τ δ t₀ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {segs : List WaveSeg}
    (hc : IsSWChain g b_bed τ δ W α β α' β' A B segs) :
    IsSWChain g b_bed (τ + t₀) δ (fun x t ↦ W x (t - t₀))
      (fun t ↦ α (t - t₀)) (fun t ↦ β (t - t₀))
      (fun t ↦ α' (t - t₀)) (fun t ↦ β' (t - t₀)) A B segs := by
  induction hc with
  | nondeg hlt hs =>
    exact IsSWChain.nondeg (by simpa [add_sub_cancel_right] using hlt) (isSWStrip_shift hs)
  | deg heq hwave hs =>
    exact IsSWChain.deg (by simpa [add_sub_cancel_right] using heq)
      (by simpa [IsDegenerateStripWave, add_sub_cancel_right] using hwave)
      (isSWStrip_shift hs)
  | join _ _ hif ih1 ih2 =>
    exact IsSWChain.join ih1 ih2 (by simpa [add_sub_cancel_right] using hif)

end WeakDamDef

/-! ### 2. Arbitrary-bed integrability and forward derivatives on strips and chains -/

section ChainDerivatives

private lemma ae_ne_real' (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  simp [ae_iff]

theorem isSWStrip_hle {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
    (hs : IsSWStrip g b_bed τ δ W α β α' β' A B) :
    ∀ t ∈ Ico τ (τ + δ), α t ≤ β t := hs.hle

theorem isSWChain_hle {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {segs : List WaveSeg}
    (hc : IsSWChain g b_bed τ δ W α β α' β' A B segs) :
    ∀ t ∈ Ico τ (τ + δ), α t ≤ β t := by
  induction hc with
  | nondeg _ hs => exact hs.hle
  | deg _ _ hs => exact hs.hle
  | join _ _ _ ih1 ih2 => intro t ht; exact (ih1 t ht).trans (ih2 t ht)

theorem isSWStrip_intervalIntegrable_any_bed {g b_bed b' τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
    (hs : IsSWStrip g b_bed τ δ W α β α' β' A B) :
    ∀ t ∈ Ico τ (τ + δ),
      IntervalIntegrable (fun x ↦ swEnergy g b' (W x t)) volume (α t) (β t) := by
  intro t ht
  obtain ⟨W_ext, U, _hU, hSW, hsub, hW_eq, _, _, htau⟩ := hs.has_ext
  have hη_cont : Continuous (swEnergy g b') := by
    change Continuous (fun V : Fin 2 → ℝ ↦ V 0 * (V 1 ^ 2 / 2) + g / 2 * V 0 ^ 2 + b' * V 0)
    fun_prop
  rcases eq_or_lt_of_le (hs.hle t ht) with heq | hlt
  · rw [heq]
  · have hsub_t : ∀ x ∈ Icc (α t) (β t), (x, t) ∈ U := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · exact (htau hlt).1
      · exact hsub t ⟨ht_gt, ht.2⟩
    have hW_t : ∀ x ∈ Ioo (α t) (β t), W x t = W_ext x t := by
      rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
      · exact (htau hlt).2
      · exact hW_eq t ⟨ht_gt, ht.2⟩
    have hcont_ext : ContinuousOn (fun x ↦ swEnergy g b' (W_ext x t)) (Icc (α t) (β t)) := by
      have hW_x : ContinuousOn (fun x ↦ W_ext x t) (Icc (α t) (β t)) :=
        hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx ↦ hsub_t x hx
      exact hη_cont.comp_continuousOn hW_x
    exact intervalIntegrable_of_eqOn_Ioo hlt.le (hcont_ext.intervalIntegrable_of_Icc hlt.le)
      fun x hx ↦ congrArg (swEnergy g b') (hW_t x hx)

theorem isSWStrip_intervalIntegrable_mass {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
    (hs : IsSWStrip g b_bed τ δ W α β α' β' A B) :
    ∀ t ∈ Ico τ (τ + δ), IntervalIntegrable (fun x ↦ W x t 0) volume (α t) (β t) := by
  intro t ht
  have h0 := isSWStrip_intervalIntegrable_any_bed (b' := 0) hs t ht
  have h1 := isSWStrip_intervalIntegrable_any_bed (b' := 1) hs t ht
  have hsub : (fun x ↦ W x t 0) =
      fun x ↦ swEnergy g 1 (W x t) - swEnergy g 0 (W x t) := by
    ext x; simp [swEnergy_def]
  rw [hsub]
  exact h1.sub h0

private lemma continuousWithinAt_Ici_of_tendsto_Ioi {f : ℝ → ℝ} {τ : ℝ}
    (h : Tendsto f (𝓝[>] τ) (𝓝 (f τ))) : ContinuousWithinAt f (Ici τ) τ := by
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ', hδ', hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp h ε hε
  refine ⟨δ', hδ', fun t ht_mem ht_dist ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_Ici.mp ht_mem) with rfl | ht_gt
  · simpa using hε
  · exact hball ht_gt ht_dist

private lemma isSWStrip_continuousWithinAt_mass {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
    (hg : 0 < g) (hδ : 0 < δ) (hs : IsSWStrip g b_bed τ δ W α β α' β' A B) :
    ContinuousWithinAt (fun t ↦ ∫ x in (α t)..(β t), W x t 0) (Ici τ) τ := by
  obtain ⟨W_ext, U, hU, hSW, hsub, hW_eq, _, _, htau⟩ := hs.has_ext
  rcases eq_or_lt_of_le (hs.hle τ ⟨le_rfl, lt_add_of_pos_right τ hδ⟩) with heq | hlt
  · have hF_tau : (∫ x in (α τ)..(β τ), W x τ 0) = 0 := by
      rw [heq, intervalIntegral.integral_same]
    have hupper : Tendsto
        (fun t ↦ (∫ x in (α t)..(β t), swEnergy g b_bed (W x t)) +
          (β t - α t) * ((b_bed - 1) ^ 2 / (2 * g)))
        (𝓝[>] τ) (𝓝 0) := by
      have ht_en := hs.hcont_int.tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
      have h_tau0 : (∫ x in (α τ)..(β τ), swEnergy g b_bed (W x τ)) = 0 := by
        rw [heq, intervalIntegral.integral_same]
      have ht_α := hs.hα_tau.continuousWithinAt.tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      have ht_β := hs.hβ_tau.continuousWithinAt.tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      have hlim : (∫ x in (α τ)..(β τ), swEnergy g b_bed (W x τ)) +
          (β τ - α τ) * ((b_bed - 1) ^ 2 / (2 * g)) = 0 := by
        rw [h_tau0, heq, sub_self, zero_mul, add_zero]
      rw [← hlim]
      exact ht_en.add ((ht_β.sub ht_α).mul_const _)
    have hle_ev : (fun _ : ℝ ↦ (0 : ℝ)) ≤ᶠ[𝓝[>] τ]
        fun t ↦ ∫ x in (α t)..(β t), W x t 0 := by
      rw [EventuallyLE, eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (lt_add_of_pos_right τ hδ)] with t ht_lt ht_gt
      have ht_mem : t ∈ Ioo τ (τ + δ) := ⟨ht_gt, ht_lt⟩
      have hle_t := hs.hle t ⟨ht_gt.le, ht_lt⟩
      rcases eq_or_lt_of_le hle_t with heq_t | hlt_t
      · rw [heq_t, intervalIntegral.integral_same]
      · have heq_W : (∫ x in (α t)..(β t), W x t 0) =
            ∫ x in (α t)..(β t), W_ext x t 0 := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hlt_t.le]
          filter_upwards [ae_ne_real' (β t)] with x hxb hx_mem
          exact congrArg (fun V ↦ V 0)
            (hW_eq t ht_mem x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩)
        rw [heq_W]
        exact intervalIntegral.integral_nonneg hlt_t.le fun x hx_mem ↦
          (hSW.2 x t (hsub t ht_mem x hx_mem)).1
    have hge_ev : (fun t ↦ ∫ x in (α t)..(β t), W x t 0) ≤ᶠ[𝓝[>] τ]
        fun t ↦ (∫ x in (α t)..(β t), swEnergy g b_bed (W x t)) +
          (β t - α t) * ((b_bed - 1) ^ 2 / (2 * g)) := by
      rw [EventuallyLE, eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (lt_add_of_pos_right τ hδ)] with t ht_lt ht_gt
      have ht_mem : t ∈ Ioo τ (τ + δ) := ⟨ht_gt, ht_lt⟩
      have hle_t := hs.hle t ⟨ht_gt.le, ht_lt⟩
      rcases eq_or_lt_of_le hle_t with heq_t | hlt_t
      · simp [heq_t]
      · have hW_x : ContinuousOn (fun x ↦ W_ext x t) (Icc (α t) (β t)) :=
          hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
            fun x hx ↦ hsub t ht_mem x hx
        have hi0 : IntervalIntegrable (fun x ↦ W_ext x t 0) volume (α t) (β t) :=
          ((continuous_apply 0).comp_continuousOn hW_x).intervalIntegrable_of_Icc hlt_t.le
        have hi_en_ext : IntervalIntegrable
            (fun x ↦ swEnergy g b_bed (W_ext x t)) volume (α t) (β t) :=
          ((show Continuous (swEnergy g b_bed) from by
            change Continuous
              (fun V : Fin 2 → ℝ ↦ V 0 * (V 1 ^ 2 / 2) + g / 2 * V 0 ^ 2 + b_bed * V 0)
            fun_prop).comp_continuousOn hW_x).intervalIntegrable_of_Icc hlt_t.le
        have hi2 : IntervalIntegrable
            (fun x ↦ swEnergy g b_bed (W_ext x t) + (b_bed - 1) ^ 2 / (2 * g))
            volume (α t) (β t) :=
          hi_en_ext.add intervalIntegrable_const
        have heq_W : (∫ x in (α t)..(β t), W x t 0) =
            ∫ x in (α t)..(β t), W_ext x t 0 := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hlt_t.le]
          filter_upwards [ae_ne_real' (β t)] with x hxb hx_mem
          exact congrArg (fun V ↦ V 0)
            (hW_eq t ht_mem x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩)
        have heq_en : (∫ x in (α t)..(β t), swEnergy g b_bed (W x t)) =
            ∫ x in (α t)..(β t), swEnergy g b_bed (W_ext x t) := by
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le hlt_t.le]
          filter_upwards [ae_ne_real' (β t)] with x hxb hx_mem
          exact congrArg (swEnergy g b_bed)
            (hW_eq t ht_mem x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hxb⟩)
        have hint_eq : (∫ x in (α t)..(β t),
            swEnergy g b_bed (W_ext x t) + (b_bed - 1) ^ 2 / (2 * g)) =
            (∫ x in (α t)..(β t), swEnergy g b_bed (W_ext x t)) +
              (β t - α t) * ((b_bed - 1) ^ 2 / (2 * g)) := by
          rw [intervalIntegral.integral_add hi_en_ext intervalIntegrable_const,
            intervalIntegral.integral_const, smul_eq_mul]
        rw [heq_W, heq_en, ← hint_eq]
        refine intervalIntegral.integral_mono_on hlt_t.le hi0 hi2 fun x hx_mem ↦ ?_
        have hh : 0 ≤ W_ext x t 0 := (hSW.2 x t (hsub t ht_mem x hx_mem)).1
        have hsq : 0 ≤ W_ext x t 0 * (W_ext x t 1 ^ 2 / 2) +
            g / 2 * (W_ext x t 0 + (b_bed - 1) / g) ^ 2 := by positivity
        have hid : swEnergy g b_bed (W_ext x t) + (b_bed - 1) ^ 2 / (2 * g) - W_ext x t 0 =
            W_ext x t 0 * (W_ext x t 1 ^ 2 / 2) +
              g / 2 * (W_ext x t 0 + (b_bed - 1) / g) ^ 2 := by
          rw [swEnergy_def]
          field_simp [hg.ne']
          ring
        linarith
    have ht_oi : Tendsto (fun t ↦ ∫ x in (α t)..(β t), W x t 0) (𝓝[>] τ) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper hle_ev hge_ev
    refine continuousWithinAt_Ici_of_tendsto_Ioi ?_
    rwa [hF_tau]
  · obtain ⟨hsub_tau, hW_tau⟩ := htau hlt
    have hprod_sub : Icc (α τ) (β τ) ×ˢ ({τ} : Set ℝ) ⊆ U := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      rw [mem_singleton_iff] at ht
      subst ht
      exact hsub_tau x hx
    obtain ⟨V, W_nb, hV, hW_nb, hsubV, hsubW, hVW⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hU hprod_sub
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hV (α τ) (hsubV (left_mem_Icc.mpr hlt.le))
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.isOpen_iff.mp hV (β τ) (hsubV (right_mem_Icc.mpr hlt.le))
    obtain ⟨r₃, hr₃, hball₃⟩ := Metric.isOpen_iff.mp hW_nb τ (hsubW (mem_singleton τ))
    let r := min (r₁ / 2) (min (r₂ / 2) (r₃ / 2))
    have hr : 0 < r := by positivity
    have hr_1 : r ≤ r₁ / 2 := min_le_left _ _
    have hr_2 : r ≤ r₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hr_3 : r ≤ r₃ / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let K : Set (ℝ × ℝ) := Icc (α τ - r) (β τ + r) ×ˢ Icc τ (τ + r)
    have hK_sub : K ⊆ U := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      refine hVW ⟨?_, hball₃ ?_⟩
      · by_cases hx1 : x < α τ
        · exact hball₁ (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            constructor <;> linarith [hx.1, hr₁, hr_1])
        · by_cases hx2 : x ≤ β τ
          · exact hsubV ⟨not_lt.mp hx1, hx2⟩
          · exact hball₂ (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              constructor <;> linarith [hx.2, hr₂, hr_2])
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [ht.1, ht.2, hr₃, hr_3]
    have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hW0_cont_K : ContinuousOn (fun p : ℝ × ℝ ↦ W_ext p.1 p.2 0) K :=
      ((continuous_apply 0).comp_continuousOn hSW.1.continuousOn).mono hK_sub
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hW0_cont_K
    have hM_nonneg : 0 ≤ M := by
      have hp : (α τ, τ) ∈ K := ⟨⟨by linarith, by linarith⟩, ⟨le_rfl, by linarith⟩⟩
      exact (norm_nonneg _).trans (hM _ hp)
    have huc : UniformContinuousOn (fun p : ℝ × ℝ ↦ W_ext p.1 p.2 0) K :=
      hK_comp.uniformContinuousOn_of_continuous hW0_cont_K
    refine continuousWithinAt_Ici_of_tendsto_Ioi ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    let L₀ := β τ - α τ + 1
    have hL₀ : 0 < L₀ := by dsimp [L₀]; linarith
    let ε₀ := ε / (3 * L₀)
    have hε₀ : 0 < ε₀ := div_pos hε (by positivity)
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨η, hη, huc_bound⟩ := huc ε₀ hε₀
    let η' := min r (min δ η)
    have hη' : 0 < η' := by positivity
    let δ₀ := ε / (3 * (M + 1))
    have hδ₀ : 0 < δ₀ := div_pos hε (by positivity)
    have hα_close : ∀ᶠ t in 𝓝[>] τ, |α t - α τ| < min r δ₀ := by
      have := hs.hα_tau.continuousWithinAt.tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      rw [Metric.tendsto_nhds] at this
      simpa only [Real.dist_eq] using this (min r δ₀) (lt_min hr hδ₀)
    have hβ_close : ∀ᶠ t in 𝓝[>] τ, |β t - β τ| < min r δ₀ := by
      have := hs.hβ_tau.continuousWithinAt.tendsto.mono_left
        (nhdsWithin_mono _ Ioi_subset_Ici_self)
      rw [Metric.tendsto_nhds] at this
      simpa only [Real.dist_eq] using this (min r δ₀) (lt_min hr hδ₀)
    have ht_close : ∀ᶠ t in 𝓝[>] τ, t ∈ Ioo τ (τ + η') := by
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (lt_add_of_pos_right τ hη')] with t ht_lt ht_gt
      exact ⟨ht_gt, ht_lt⟩
    filter_upwards [ht_close, hα_close, hβ_close] with t ht_mem hα_b hβ_b
    have ht_oo : t ∈ Ioo τ (τ + δ) :=
      ⟨ht_mem.1, ht_mem.2.trans_le (by linarith [min_le_right r (min δ η), min_le_left δ η])⟩
    have ht_co : t ∈ Ico τ (τ + δ) := ⟨ht_oo.1.le, ht_oo.2⟩
    have hα_K : α t ∈ Icc (α τ - r) (β τ + r) := by
      rcases abs_lt.mp (lt_of_lt_of_le hα_b (min_le_left _ _)) with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hβ_K : β t ∈ Icc (α τ - r) (β τ + r) := by
      rcases abs_lt.mp (lt_of_lt_of_le hβ_b (min_le_left _ _)) with ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    have hατ_K : α τ ∈ Icc (α τ - r) (β τ + r) := ⟨by linarith, by linarith⟩
    have hβτ_K : β τ ∈ Icc (α τ - r) (β τ + r) := ⟨by linarith, by linarith⟩
    have ht_K : t ∈ Icc τ (τ + r) :=
      ⟨ht_mem.1.le, ht_mem.2.le.trans (by linarith [min_le_left r (min δ η)])⟩
    have hτ_K : τ ∈ Icc τ (τ + r) := ⟨le_rfl, by linarith⟩
    have hint_W_t : (∫ x in (α t)..(β t), W x t 0) = ∫ x in (α t)..(β t), W_ext x t 0 := by
      rcases eq_or_lt_of_le (hs.hle t ht_co) with heq_t | hlt_t
      · simp [heq_t]
      · refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le hlt_t.le]
        filter_upwards [ae_ne_real' (β t)] with x hx_ne hx_mem
        exact congrArg (fun V ↦ V 0) (hW_eq t ht_oo x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx_ne⟩)
    have hint_W_τ : (∫ x in (α τ)..(β τ), W x τ 0) = ∫ x in (α τ)..(β τ), W_ext x τ 0 := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hlt.le]
      filter_upwards [ae_ne_real' (β τ)] with x hx_ne hx_mem
      exact congrArg (fun V ↦ V 0) (hW_tau x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx_ne⟩)
    have hint_on_t : ∀ a b : ℝ, a ∈ Icc (α τ - r) (β τ + r) → b ∈ Icc (α τ - r) (β τ + r) →
        IntervalIntegrable (fun x ↦ W_ext x t 0) volume a b := by
      intro a b ha hb
      refine ContinuousOn.intervalIntegrable ?_
      refine hW0_cont_K.comp (continuous_id.prodMk continuous_const).continuousOn ?_
      intro x hx
      rcases mem_uIcc.mp hx with ⟨hxa, hxb⟩ | ⟨hxb, hxa⟩
      · exact ⟨⟨ha.1.trans hxa, hxb.trans hb.2⟩, ht_K⟩
      · exact ⟨⟨hb.1.trans hxb, hxa.trans ha.2⟩, ht_K⟩
    have hint_on_τ : IntervalIntegrable (fun x ↦ W_ext x τ 0) volume (α τ) (β τ) := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hW0_cont_K.comp (continuous_id.prodMk continuous_const).continuousOn ?_
      intro x hx
      rw [uIcc_of_le hlt.le] at hx
      exact ⟨⟨hx.1.trans' (by linarith), hx.2.trans (by linarith)⟩, hτ_K⟩
    rw [Real.dist_eq, hint_W_t, hint_W_τ]
    have hsplit : (∫ x in (α t)..(β t), W_ext x t 0) =
        (∫ x in (α t)..(α τ), W_ext x t 0) + (∫ x in (α τ)..(β τ), W_ext x t 0) +
          (∫ x in (β τ)..(β t), W_ext x t 0) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hint_on_t (α t) (α τ) hα_K hατ_K) (hint_on_t (α τ) (β τ) hατ_K hβτ_K),
        intervalIntegral.integral_add_adjacent_intervals
          (hint_on_t (α t) (β τ) hα_K hβτ_K) (hint_on_t (β τ) (β t) hβτ_K hβ_K)]
    rw [hsplit]
    have hdiff : (∫ x in (α t)..(α τ), W_ext x t 0) + (∫ x in (α τ)..(β τ), W_ext x t 0) +
        (∫ x in (β τ)..(β t), W_ext x t 0) - (∫ x in (α τ)..(β τ), W_ext x τ 0) =
        (∫ x in (α t)..(α τ), W_ext x t 0) +
          (∫ x in (α τ)..(β τ), (W_ext x t 0 - W_ext x τ 0)) +
          (∫ x in (β τ)..(β t), W_ext x t 0) := by
      rw [intervalIntegral.integral_sub (hint_on_t (α τ) (β τ) hατ_K hβτ_K) hint_on_τ]
      ring
    rw [hdiff]
    have hb1 : ‖∫ x in (α t)..(α τ), W_ext x t 0‖ ≤ M * |α τ - α t| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      refine hM (x, t) ⟨?_, ht_K⟩
      rcases mem_uIcc.mp (uIoc_subset_uIcc hx) with ⟨hxa, hxb⟩ | ⟨hxb, hxa⟩
      · exact ⟨hα_K.1.trans hxa, hxb.trans hατ_K.2⟩
      · exact ⟨hατ_K.1.trans hxb, hxa.trans hα_K.2⟩
    have hb2 : ‖∫ x in (β τ)..(β t), W_ext x t 0‖ ≤ M * |β t - β τ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      refine hM (x, t) ⟨?_, ht_K⟩
      rcases mem_uIcc.mp (uIoc_subset_uIcc hx) with ⟨hxa, hxb⟩ | ⟨hxb, hxa⟩
      · exact ⟨hβτ_K.1.trans hxa, hxb.trans hβ_K.2⟩
      · exact ⟨hβ_K.1.trans hxb, hxa.trans hβτ_K.2⟩
    have hb3 : ‖∫ x in (α τ)..(β τ), (W_ext x t 0 - W_ext x τ 0)‖ ≤ ε₀ * |β τ - α τ| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
      rw [uIoc_of_le hlt.le] at hx
      have hx_K : x ∈ Icc (α τ - r) (β τ + r) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hdist : dist (x, t) (x, τ) < η := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · simpa using hη
        · rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht_mem.1)]
          exact (sub_lt_iff_lt_add'.mpr ht_mem.2).trans_le
            ((min_le_right r (min δ η)).trans (min_le_right δ η))
      exact (huc_bound (x, t) ⟨hx_K, ht_K⟩ (x, τ) ⟨hx_K, hτ_K⟩ hdist).le
    have h1_lt : M * |α τ - α t| < ε / 3 := by
      rw [abs_sub_comm]
      have hlt' : |α t - α τ| < δ₀ := lt_of_lt_of_le hα_b (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hlt'.le hM_nonneg
      have hM_lt : M * δ₀ < ε / 3 := by
        dsimp [δ₀]
        have : M * (ε / (3 * (M + 1))) = (M / (M + 1)) * (ε / 3) := by field_simp
        rw [this]
        have hfrac : M / (M + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith [hε]
      linarith
    have h2_lt : M * |β t - β τ| < ε / 3 := by
      have hlt' : |β t - β τ| < δ₀ := lt_of_lt_of_le hβ_b (min_le_right _ _)
      have hmul := mul_le_mul_of_nonneg_left hlt'.le hM_nonneg
      have hM_lt : M * δ₀ < ε / 3 := by
        dsimp [δ₀]
        have : M * (ε / (3 * (M + 1))) = (M / (M + 1)) * (ε / 3) := by field_simp
        rw [this]
        have hfrac : M / (M + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        nlinarith [hε]
      linarith
    have h3_lt : ε₀ * |β τ - α τ| < ε / 3 := by
      rw [abs_of_pos (sub_pos.mpr hlt)]
      dsimp [ε₀, L₀]
      have : ε / (3 * (β τ - α τ + 1)) * (β τ - α τ) =
          ((β τ - α τ) / (β τ - α τ + 1)) * (ε / 3) := by field_simp
      rw [this]
      have hfrac : (β τ - α τ) / (β τ - α τ + 1) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      nlinarith [hε]
    calc |((∫ x in (α t)..(α τ), W_ext x t 0) +
          (∫ x in (α τ)..(β τ), (W_ext x t 0 - W_ext x τ 0)) +
          (∫ x in (β τ)..(β t), W_ext x t 0))|
        ≤ ‖∫ x in (α t)..(α τ), W_ext x t 0‖ +
            ‖∫ x in (α τ)..(β τ), (W_ext x t 0 - W_ext x τ 0)‖ +
            ‖∫ x in (β τ)..(β t), W_ext x t 0‖ := by
          simpa [Real.norm_eq_abs, add_assoc] using
            (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ ≤ M * |α τ - α t| + ε₀ * |β τ - α τ| + M * |β t - β τ| := by linarith
      _ < ε / 3 + ε / 3 + ε / 3 := by linarith
      _ = ε := by ring

theorem isSWStrip_hasDerivWithinAt_mass {g b_bed τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
    (hg : 0 < g) (hδ : 0 < δ) (hs : IsSWStrip g b_bed τ δ W α β α' β' A B) :
    HasDerivWithinAt (fun t ↦ ∫ x in (α t)..(β t), W x t 0)
      (β' τ * B 0 - α' τ * A 0 + A 0 * A 1 - B 0 * B 1) (Ici τ) τ := by
  obtain ⟨W_ext, U, hU, hSW, hsub, hW_eq, hA_tend, hB_tend, _⟩ := hs.has_ext
  let F : ℝ → ℝ := fun t ↦ ∫ x in (α t)..(β t), W x t 0
  let F_ext : ℝ → ℝ := fun t ↦ ∫ x in (α t)..(β t), W_ext x t 0
  let F' : ℝ → ℝ := fun t ↦
    β' t * W_ext (β t) t 0 - α' t * W_ext (α t) t 0 +
      W_ext (α t) t 0 * W_ext (α t) t 1 - W_ext (β t) t 0 * W_ext (β t) t 1
  have hderiv_ext : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt F_ext (F' t) t := by
    intro t ht
    have h0 := hasDerivAt_integral_strip_open (b := 0) hU hSW hs.hα_oo hs.hβ_oo
      hs.hα'_cont hs.hβ'_cont (fun s hs' ↦ hs.hle s ⟨hs'.1.le, hs'.2⟩) hsub t ht
    have h1 := hasDerivAt_integral_strip_open (b := 1) hU hSW hs.hα_oo hs.hβ_oo
      hs.hα'_cont hs.hβ'_cont (fun s hs' ↦ hs.hle s ⟨hs'.1.le, hs'.2⟩) hsub t ht
    have hev_sub : F_ext =ᶠ[𝓝 t] fun s ↦
        (∫ x in (α s)..(β s), swEnergy g 1 (W_ext x s)) -
          (∫ x in (α s)..(β s), swEnergy g 0 (W_ext x s)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_mem
      have hle_s := hs.hle s ⟨hs_mem.1.le, hs_mem.2⟩
      have hW_x : ContinuousOn (fun x ↦ W_ext x s) (Icc (α s) (β s)) :=
        hSW.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
          fun x hx ↦ hsub s hs_mem x hx
      have hi0 : IntervalIntegrable (fun x ↦ swEnergy g 0 (W_ext x s)) volume (α s) (β s) :=
        ((show Continuous (swEnergy g 0) from by
          change Continuous (fun V : Fin 2 → ℝ ↦ V 0 * (V 1 ^ 2 / 2) + g / 2 * V 0 ^ 2 + 0 * V 0)
          fun_prop).comp_continuousOn hW_x).intervalIntegrable_of_Icc hle_s
      have hi1 : IntervalIntegrable (fun x ↦ swEnergy g 1 (W_ext x s)) volume (α s) (β s) :=
        ((show Continuous (swEnergy g 1) from by
          change Continuous (fun V : Fin 2 → ℝ ↦ V 0 * (V 1 ^ 2 / 2) + g / 2 * V 0 ^ 2 + 1 * V 0)
          fun_prop).comp_continuousOn hW_x).intervalIntegrable_of_Icc hle_s
      dsimp [F_ext]
      rw [← intervalIntegral.integral_sub hi1 hi0]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      simp [swEnergy_def]
    refine ((h1.sub h0).congr_of_eventuallyEq hev_sub).congr_deriv ?_
    dsimp [F']
    simp only [swEnergy_def, swLitEnergyFlux_def, swEnergyFlux_def]
    ring
  have hF_eq_ext : ∀ t ∈ Ioo τ (τ + δ), F t = F_ext t := by
    intro t ht
    dsimp [F, F_ext]
    rcases eq_or_lt_of_le (hs.hle t ⟨ht.1.le, ht.2⟩) with heq | hlt
    · simp [heq]
    · refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hlt.le]
      filter_upwards [ae_ne_real' (β t)] with x hx_ne hx_mem
      exact congrArg (fun V ↦ V 0) (hW_eq t ht x ⟨hx_mem.1, lt_of_le_of_ne hx_mem.2 hx_ne⟩)
  have hderiv_F : ∀ t ∈ Ioo τ (τ + δ), HasDerivAt F (F' t) t := by
    intro t ht
    have hev : F =ᶠ[𝓝 t] F_ext := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs_mem
      exact hF_eq_ext s hs_mem
    exact (hderiv_ext t ht).congr_of_eventuallyEq hev
  have hcont_F : ContinuousOn F (Ico τ (τ + δ)) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · exact (isSWStrip_continuousWithinAt_mass hg hδ hs).mono Ico_subset_Ici_self
    · exact (hderiv_F t ⟨ht_gt, ht.2⟩).continuousAt.continuousWithinAt
  have htend : Tendsto F' (𝓝[>] τ)
      (𝓝 (β' τ * B 0 - α' τ * A 0 + A 0 * A 1 - B 0 * B 1)) := by
    have hA0 : Tendsto (fun t ↦ W_ext (α t) t 0) (𝓝[>] τ) (𝓝 (A 0)) :=
      (continuous_apply 0).continuousAt.tendsto.comp hA_tend
    have hA1 : Tendsto (fun t ↦ W_ext (α t) t 1) (𝓝[>] τ) (𝓝 (A 1)) :=
      (continuous_apply 1).continuousAt.tendsto.comp hA_tend
    have hB0 : Tendsto (fun t ↦ W_ext (β t) t 0) (𝓝[>] τ) (𝓝 (B 0)) :=
      (continuous_apply 0).continuousAt.tendsto.comp hB_tend
    have hB1 : Tendsto (fun t ↦ W_ext (β t) t 1) (𝓝[>] τ) (𝓝 (B 1)) :=
      (continuous_apply 1).continuousAt.tendsto.comp hB_tend
    exact (((hs.hβ'_tend.mul hB0).sub (hs.hα'_tend.mul hA0)).add
      (hA0.mul hA1)).sub (hB0.mul hB1)
  exact hasDerivWithinAt_Ici_of_tendsto_deriv hδ hcont_F hderiv_F htend

theorem isSWStrip_hasDerivWithinAt_any_bed {g b_bed b' τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ}
    (hg : 0 < g) (hδ : 0 < δ) (hs : IsSWStrip g b_bed τ δ W α β α' β' A B) :
    HasDerivWithinAt (fun t ↦ ∫ x in (α t)..(β t), swEnergy g b' (W x t))
      (β' τ * swEnergy g b' B - α' τ * swEnergy g b' A +
        swLitEnergyFlux g b' A - swLitEnergyFlux g b' B) (Ici τ) τ := by
  obtain ⟨W_ext, _U, hU, hSW, hsub, hW_eq, hA_tend, hB_tend, _⟩ := hs.has_ext
  have hd_bed : HasDerivWithinAt (fun t ↦ ∫ x in (α t)..(β t), swEnergy g b_bed (W x t))
      (β' τ * swEnergy g b_bed B - α' τ * swEnergy g b_bed A +
        swLitEnergyFlux g b_bed A - swLitEnergyFlux g b_bed B) (Ici τ) τ :=
    hasDerivWithinAt_strip_of_smooth hδ hU hSW hs.hα_oo hs.hβ_oo hs.hα'_cont hs.hβ'_cont
      hs.hα'_tend hs.hβ'_tend hs.hle hsub hW_eq hA_tend hB_tend hs.hcont_int
  have hd_mass := isSWStrip_hasDerivWithinAt_mass hg hδ hs
  have hd_sum := hd_bed.add (hd_mass.const_mul (b' - b_bed))
  have hev : (fun t ↦ ∫ x in (α t)..(β t), swEnergy g b' (W x t)) =ᶠ[𝓝[≥] τ]
      fun t ↦ (∫ x in (α t)..(β t), swEnergy g b_bed (W x t)) +
        (b' - b_bed) * (∫ x in (α t)..(β t), W x t 0) := by
    rw [EventuallyEq, eventually_nhdsWithin_iff]
    filter_upwards [Iio_mem_nhds (lt_add_of_pos_right τ hδ)] with t ht_lt ht_ge
    have ht_mem : t ∈ Ico τ (τ + δ) := ⟨ht_ge, ht_lt⟩
    have hi_bed := isSWStrip_intervalIntegrable hs t ht_mem
    have hi_mass := (isSWStrip_intervalIntegrable_mass hs t ht_mem).const_mul (b' - b_bed)
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi_bed hi_mass]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [swEnergy_def]
    ring
  refine (hd_sum.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin le_rfl)).congr_deriv ?_
  simp only [swEnergy_def, swLitEnergyFlux_def, swEnergyFlux_def]
  ring

theorem isSWChain_intervalIntegrable_any_bed {g b_bed b' τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {segs : List WaveSeg}
    (hc : IsSWChain g b_bed τ δ W α β α' β' A B segs) :
    ∀ t ∈ Ico τ (τ + δ),
      IntervalIntegrable (fun x ↦ swEnergy g b' (W x t)) volume (α t) (β t) := by
  induction hc with
  | nondeg _ hs => exact isSWStrip_intervalIntegrable_any_bed hs
  | deg _ _ hs => exact isSWStrip_intervalIntegrable_any_bed hs
  | join _ _ _ ih1 ih2 => intro t ht; exact (ih1 t ht).trans (ih2 t ht)

theorem isSWChain_hasDerivWithinAt_any_bed {g b_bed b' τ δ : ℝ} {W : ℝ → ℝ → Fin 2 → ℝ}
    {α β α' β' : ℝ → ℝ} {A B : Fin 2 → ℝ} {segs : List WaveSeg}
    (hg : 0 < g) (hδ : 0 < δ) (hc : IsSWChain g b_bed τ δ W α β α' β' A B segs) :
    HasDerivWithinAt (fun t ↦ ∫ x in (α t)..(β t), swEnergy g b' (W x t))
      (β' τ * swEnergy g b' B - α' τ * swEnergy g b' A +
        swLitEnergyFlux g b' A - swLitEnergyFlux g b' B +
        (segs.map (segEnergyProd g b_bed)).sum) (Ici τ) τ := by
  induction hc with
  | @nondeg α β α' β' A B _ hstrip =>
    simpa using isSWStrip_hasDerivWithinAt_any_bed (b' := b') hg hδ hstrip
  | @deg α β α' β' A B segs _ hwave hstrip =>
    have hzero : (segs.map (segEnergyProd g b_bed)).sum = 0 := by
      rcases hwave with ⟨_, _, rfl⟩ | ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> simp
    rw [hzero, add_zero]
    exact isSWStrip_hasDerivWithinAt_any_bed (b' := b') hg hδ hstrip
  | @join α γ β α' γ' β' A B_L A_R B segs₁ iface segs₂ hleft hright hif ih1 ih2 =>
    have hsum_deriv := ih1.add ih2
    have hev : (fun t ↦ ∫ x in (α t)..(β t), swEnergy g b' (W x t)) =ᶠ[𝓝[≥] τ]
        fun t ↦ (∫ x in (α t)..(γ t), swEnergy g b' (W x t)) +
          (∫ x in (γ t)..(β t), swEnergy g b' (W x t)) := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [Iio_mem_nhds (lt_add_of_pos_right τ hδ)] with t ht_lt ht_ge
      have ht_mem : t ∈ Ico τ (τ + δ) := ⟨ht_ge, ht_lt⟩
      exact (intervalIntegral.integral_add_adjacent_intervals
        (isSWChain_intervalIntegrable_any_bed hleft t ht_mem)
        (isSWChain_intervalIntegrable_any_bed hright t ht_mem)).symm
    refine (hsum_deriv.congr_of_eventuallyEq hev (hev.eq_of_nhdsWithin le_rfl)).congr_deriv ?_
    have hiface : -γ' τ * (swEnergy g b' A_R - swEnergy g b' B_L) +
        (swLitEnergyFlux g b' A_R - swLitEnergyFlux g b' B_L) =
        (iface.map (segEnergyProd g b_bed)).sum := by
      rcases hif with ⟨rfl, rfl⟩ | ⟨hBL0, hAR0, rfl⟩ | ⟨hLax, rfl⟩
      · simp
      · simp [swEnergy_def, swLitEnergyFlux_def, swEnergyFlux_def, hBL0, hAR0]
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [segEnergyProd_shock _ _ _ rfl]
        have hmass : -γ' τ * (A_R 0 - B_L 0) + (A_R 0 * A_R 1 - B_L 0 * B_L 1) = 0 := by
          linarith [hLax.1.1]
        have hid : (-γ' τ * (swEnergy g b' A_R - swEnergy g b' B_L) +
            (swLitEnergyFlux g b' A_R - swLitEnergyFlux g b' B_L)) -
            (-γ' τ * (swEnergy g b_bed A_R - swEnergy g b_bed B_L) +
              (swLitEnergyFlux g b_bed A_R - swLitEnergyFlux g b_bed B_L)) =
            (b' - b_bed) * (-γ' τ * (A_R 0 - B_L 0) + (A_R 0 * A_R 1 - B_L 0 * B_L 1)) := by
          simp only [swEnergy_def, swLitEnergyFlux_def, swEnergyFlux_def]
          ring
        rw [hmass, mul_zero, sub_eq_zero] at hid
        rw [hid]
    rw [List.append_assoc, chainShockProd_append, chainShockProd_append]
    linarith

end ChainDerivatives

end Papers.arxiv_2502_08329
