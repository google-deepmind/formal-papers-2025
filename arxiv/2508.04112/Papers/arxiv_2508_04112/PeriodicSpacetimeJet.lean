module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04112.PeriodicSpacetimeTrace

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Sobolev.Mollification.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.Analysis.Sobolev.WeakDeriv.Local
import TauCeti.Analysis.Sobolev.WeakDeriv.Symmetry
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Periodic Spacetime Weak Partial Jets and 2D Anisotropic `L^∞` Embeddings

This module defines canonical iterated weak partial derivatives `weakPartial` and `t = 0` `L^2`
initial traces `weakPartialTrace` on `(0, T) × AddCircle L`, proves their Sobolev, commuting,
linearity, parameter-independence, spatial trace-compatibility, and classical smooth evaluation
properties, and proves the 2D anisotropic `L^∞` Sobolev embedding yielding `L^∞` bounds through
second order on `H^4((0, T) × AddCircle L)` and through order `m` on `W^{m,∞}((0, T) × AddCircle L)`
for Giesselmann and Ranocha (2025).

## Main declarations

* `Papers.«arxiv-2508.04112».weakPartial`, `Papers.«arxiv-2508.04112».weakPartialTrace`:
  canonical iterated weak partial derivatives `∂_t^α ∂_x^β u` and `t = 0` `L^2` traces on
  `(0, T) × AddCircle L`.
* `Papers.«arxiv-2508.04112».MemPeriodicWkp.memPeriodicWkp_weakPartial`,
  `Papers.«arxiv-2508.04112».MemPeriodicWkp.hasPeriodicWeakTimeDeriv_weakPartial`,
  `Papers.«arxiv-2508.04112».MemPeriodicWkp.hasPeriodicWeakSpaceDeriv_weakPartial`,
  `Papers.«arxiv-2508.04112».MemPeriodicWkp.weakPartialTrace_zero_ae_eq_spaceWeakDeriv`:
  Sobolev regularity, commuting weak time/space derivative steps, and spatial trace compatibility
  `weakPartialTrace ... 0 β u =ᵐ spaceWeakDeriv β u₀`.
* `Papers.«arxiv-2508.04112».memLp_top_of_hasPeriodicWeakTimeSpaceDeriv`,
  `Papers.«arxiv-2508.04112».MemPeriodicWkp.memLp_top_weakPartial_of_four`,
  `Papers.«arxiv-2508.04112».MemPeriodicWkp.memLp_top_weakPartial`: 2D anisotropic `L^∞`
  embedding (`v, ∂_t v, ∂_x v, ∂_t ∂_x v ∈ L^2 ⇒ v ∈ L^∞`), `H^4((0, T) × AddCircle L)` `L^∞`
  bounds through second order, and `W^{m,∞}` boundedness through order `m`.

## Source correspondence

* Section 2, Theorem 2.1: `H^4((0, T) × Ω)` weak partial jets,
  initial traces `(u_0, \partial_x u_0, -\partial_{tx} u|_{t=0})`, and `L^\infty` bounds up to
  second order.
* Section 3: `W^{m,\infty}((0, T) \times \Omega)` weak partial jets and spatial
  initial trace compatibility `\partial_x^j u|_{t=0} = \partial_x^j u_0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_04112

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Topology

/-! ### Section 3: Iterated weak partial derivatives (`weakPartial`) and `weakPartialTrace` -/

/-- Canonical single-step weak time derivative on `(0, T) × AddCircle L`. -/
def weakTimeDerivStep (L T : ℝ) (v : ℝ → AddCircle L → ℝ) : ℝ → AddCircle L → ℝ :=
  @ite _ (ContDiff ℝ 1 (spacetimeCover v)) (Classical.propDecidable _) (periodicTimeDeriv v)
    (@dite _ (∃ vt : ℝ → AddCircle L → ℝ, HasPeriodicWeakTimeDeriv L T v vt)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0))

/-- Canonical single-step weak spatial derivative on `(0, T) × AddCircle L`. -/
def weakSpaceDerivStep (L T : ℝ) (v : ℝ → AddCircle L → ℝ) : ℝ → AddCircle L → ℝ :=
  @ite _ (ContDiff ℝ 1 (spacetimeCover v)) (Classical.propDecidable _)
    (fun t ↦ periodicSpaceDeriv (v t))
    (@dite _ (∃ vx : ℝ → AddCircle L → ℝ, HasPeriodicWeakSpaceDeriv L T v vx)
      (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ 0))

private theorem hasPeriodicWeakTimeDeriv_step {L T : ℝ} {v vt : ℝ → AddCircle L → ℝ}
    (h : HasPeriodicWeakTimeDeriv L T v vt) :
    HasPeriodicWeakTimeDeriv L T v (weakTimeDerivStep L T v) := by
  dsimp only [weakTimeDerivStep]
  split_ifs with hc hex
  · exact hasPeriodicWeakTimeDeriv_of_contDiff v hc
  · exact Classical.choose_spec hex
  · exact absurd ⟨vt, h⟩ hex

private theorem hasPeriodicWeakSpaceDeriv_step {L T : ℝ} {v vx : ℝ → AddCircle L → ℝ}
    (h : HasPeriodicWeakSpaceDeriv L T v vx) :
    HasPeriodicWeakSpaceDeriv L T v (weakSpaceDerivStep L T v) := by
  dsimp only [weakSpaceDerivStep]
  split_ifs with hc hex
  · exact hasPeriodicWeakSpaceDeriv_of_contDiff v hc
  · exact Classical.choose_spec hex
  · exact absurd ⟨vx, h⟩ hex

/-- Raw iterated weak partial derivative `∂_t^α ∂_x^β u` before continuous-in-`L^2` time
regularization. -/
def iteratedWeakPartial (L T : ℝ) :
    ℕ → ℕ → (ℝ → AddCircle L → ℝ) → ℝ → AddCircle L → ℝ
  | 0, 0, u => u
  | α + 1, 0, u => weakTimeDerivStep L T (iteratedWeakPartial L T α 0 u)
  | α, β + 1, u => weakSpaceDerivStep L T (iteratedWeakPartial L T α β u)

@[simp] private theorem iteratedWeakPartial_zero_zero (L T : ℝ) (u : ℝ → AddCircle L → ℝ) :
    iteratedWeakPartial L T 0 0 u = u := by unfold iteratedWeakPartial; rfl
@[simp] private theorem iteratedWeakPartial_succ_zero (L T : ℝ) (α : ℕ)
    (u : ℝ → AddCircle L → ℝ) :
    iteratedWeakPartial L T (α + 1) 0 u =
      weakTimeDerivStep L T (iteratedWeakPartial L T α 0 u) := by
  conv_lhs => unfold iteratedWeakPartial
@[simp] private theorem iteratedWeakPartial_succ_right (L T : ℝ) (α β : ℕ)
    (u : ℝ → AddCircle L → ℝ) :
    iteratedWeakPartial L T α (β + 1) u =
      weakSpaceDerivStep L T (iteratedWeakPartial L T α β u) := by
  cases α <;> conv_lhs => unfold iteratedWeakPartial

private theorem iteratedWeakPartial_eq_iteratedPeriodicPartial_of_contDiff {L T : ℝ}
    {u : ℝ → AddCircle L → ℝ} :
    ∀ α β : ℕ, ContDiff ℝ (α + β : ℕ) (spacetimeCover u) →
      iteratedWeakPartial L T α β u = iteratedPeriodicPartial α β u := by
  intro α β
  induction β with
  | zero =>
    induction α with
    | zero => intro _; simp
    | succ α ih =>
      intro hu
      have hprev : ContDiff ℝ (α + 0 : ℕ) (spacetimeCover u) :=
        hu.of_le (by exact_mod_cast Nat.le_add_right α 1)
      have hc1 : ContDiff ℝ 1 (spacetimeCover (iteratedPeriodicPartial α 0 u)) :=
        contDiff_spacetimeCover_iteratedPeriodicPartial 1 α 0 (by convert hu using 2; omega)
      simp only [iteratedWeakPartial_succ_zero, ih hprev, iteratedPeriodicPartial_succ_zero,
        weakTimeDerivStep, hc1, ↓reduceIte]
  | succ β ih =>
    intro hu
    have hprev : ContDiff ℝ (α + β : ℕ) (spacetimeCover u) :=
      hu.of_le (by exact_mod_cast Nat.le_succ (α + β))
    have hc1 : ContDiff ℝ 1 (spacetimeCover (iteratedPeriodicPartial α β u)) :=
      contDiff_spacetimeCover_iteratedPeriodicPartial 1 α β (by convert hu using 2; omega)
    simp only [iteratedWeakPartial_succ_right, ih hprev, iteratedPeriodicPartial_succ_right,
      weakSpaceDerivStep, hc1, ↓reduceIte]

private theorem memPeriodicWkp_of_eq {L T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m₁ m₂ : ℕ}
    (hm : m₁ = m₂) {u : ℝ → AddCircle L → ℝ} (h : MemPeriodicWkp L T p m₁ u) :
    MemPeriodicWkp L T p m₂ u := hm ▸ h

private theorem memPeriodicWkp_iteratedWeakPartial {L T : ℝ} [Fact (0 < L)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) :
    ∀ α β : ℕ, α + β ≤ m →
      MemPeriodicWkp L T p (m - (α + β)) (iteratedWeakPartial L T α β u) := by
  intro α β
  induction β with
  | zero =>
    induction α with
    | zero => intro _; simpa using hu
    | succ α ih =>
      intro hα
      have hprev : MemPeriodicWkp L T p ((m - (α + 1)) + 1) (iteratedWeakPartial L T α 0 u) :=
        memPeriodicWkp_of_eq (by omega) (ih (by omega))
      obtain ⟨vt, hvt, hvt_mem⟩ := hprev.exists_hasPeriodicWeakTimeDeriv
      obtain ⟨d, hd⟩ := memPeriodicWkp_iff.1 hvt_mem
      rw [iteratedWeakPartial_succ_zero]
      exact memPeriodicWkp_iff.2 ⟨d, hd.trans (ae_eq_spacetimeCover_iff.2
        (hvt.ae_eq (hasPeriodicWeakTimeDeriv_step hvt)))⟩
  | succ β ih =>
    intro hαβ
    have hprev : MemPeriodicWkp L T p ((m - (α + (β + 1))) + 1)
        (iteratedWeakPartial L T α β u) :=
      memPeriodicWkp_of_eq (by omega) (ih (by omega))
    obtain ⟨vx, hvx, hvx_mem⟩ := hprev.exists_hasPeriodicWeakSpaceDeriv
    obtain ⟨d, hd⟩ := memPeriodicWkp_iff.1 hvx_mem
    rw [iteratedWeakPartial_succ_right]
    exact memPeriodicWkp_iff.2 ⟨d, hd.trans (ae_eq_spacetimeCover_iff.2
      (hvx.ae_eq (hasPeriodicWeakSpaceDeriv_step hvx)))⟩

private theorem hasPeriodicWeakSpaceDeriv_iteratedWeakPartial {L T : ℝ} [Fact (0 < L)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hαβ : α + β + 1 ≤ m) :
    HasPeriodicWeakSpaceDeriv L T (iteratedWeakPartial L T α β u)
      (iteratedWeakPartial L T α (β + 1) u) := by
  have hprev : MemPeriodicWkp L T p ((m - (α + β + 1)) + 1) (iteratedWeakPartial L T α β u) :=
    memPeriodicWkp_of_eq (by omega) (memPeriodicWkp_iteratedWeakPartial hu α β (by omega))
  obtain ⟨vx, hvx, -⟩ := hprev.exists_hasPeriodicWeakSpaceDeriv
  rw [iteratedWeakPartial_succ_right]
  exact hasPeriodicWeakSpaceDeriv_step hvx

private theorem hasPeriodicWeakTimeDeriv_iteratedWeakPartial {L T : ℝ} [Fact (0 < L)]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hαβ : α + β + 1 ≤ m) :
    HasPeriodicWeakTimeDeriv L T (iteratedWeakPartial L T α β u)
      (iteratedWeakPartial L T (α + 1) β u) := by
  induction β with
  | zero =>
    have hprev : MemPeriodicWkp L T p ((m - (α + 1)) + 1) (iteratedWeakPartial L T α 0 u) :=
      memPeriodicWkp_of_eq (by omega) (memPeriodicWkp_iteratedWeakPartial hu α 0 (by omega))
    obtain ⟨vt, hvt, -⟩ := hprev.exists_hasPeriodicWeakTimeDeriv
    rw [iteratedWeakPartial_succ_zero]
    exact hasPeriodicWeakTimeDeriv_step hvt
  | succ β ih =>
    exact (ih (by omega)).comm_space
      (hasPeriodicWeakSpaceDeriv_iteratedWeakPartial hu (by omega))
      (hasPeriodicWeakSpaceDeriv_iteratedWeakPartial hu (by omega))

/-- Canonical continuous-in-`L^2` time representative and `t = 0` trace pair associated with a
periodic spacetime function `v : ℝ → AddCircle L → ℝ`. -/
def l2TimePair (L T : ℝ) [Fact (0 < L)] (v : ℝ → AddCircle L → ℝ) :
    (ℝ → AddCircle L → ℝ) × (AddCircle L → ℝ) :=
  @ite _ (Continuous (spacetimeCover v)) (Classical.propDecidable _) (v, v 0)
    (@dite _ (0 < T ∧
        MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
        ∃ vt : ℝ → AddCircle L → ℝ,
          MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume) ∧
          HasPeriodicWeakTimeDeriv L T v vt)
      (Classical.propDecidable _)
      (fun h ↦
        let hvt := Classical.choose_spec h.2.2
        let hex := hvt.2.exists_hasInitialL2Trace_ae_eq h.1 h.2.1 hvt.1
        (Classical.choose hex, Classical.choose (Classical.choose_spec hex)))
      (fun _ ↦ (v, 0)))

private theorem l2TimePair_fst_ae_eq {L T : ℝ} [Fact (0 < L)] (v : ℝ → AddCircle L → ℝ) :
    Function.uncurry (l2TimePair L T v).1 =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
      Function.uncurry v := by
  dsimp only [l2TimePair]
  split_ifs with hc hex
  · rfl
  · exact (Classical.choose_spec (Classical.choose_spec
      ((Classical.choose_spec hex.2.2).2.exists_hasInitialL2Trace_ae_eq
        hex.1 hex.2.1 (Classical.choose_spec hex.2.2).1))).1
  · rfl

private theorem l2TimePair_hasInitialL2Trace {L T : ℝ} [Fact (0 < L)]
    {v vt : ℝ → AddCircle L → ℝ} (hT : 0 < T)
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvt : MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hd : HasPeriodicWeakTimeDeriv L T v vt) :
    HasInitialL2Trace L (l2TimePair L T v).1 (l2TimePair L T v).2 := by
  dsimp only [l2TimePair]
  split_ifs with hc hex
  · exact (hasInitialL2Trace_and_essSup_of_continuous (T := T) hc).1
  · exact (Classical.choose_spec (Classical.choose_spec
      ((Classical.choose_spec hex.2.2).2.exists_hasInitialL2Trace_ae_eq
        hex.1 hex.2.1 (Classical.choose_spec hex.2.2).1))).2
  · exact absurd ⟨hT, hv, vt, hvt, hd⟩ hex

/-- Canonical iterated weak partial derivative `∂_t^α ∂_x^β u` on `(0, T) × AddCircle L` for
`u ∈ W^{m,p}((0, T) × AddCircle L)`. At `(α, β) = (0, 0)` this is `u` itself, while for
`(α, β) ≠ (0, 0)` and `α + β + 1 ≤ m` it selects the continuous-in-`L^2` time representative so
that `HasInitialL2Trace` holds directly on `weakPartial L T p m α β u`. -/
def weakPartial (L T : ℝ) [Fact (0 < L)] (p : ENNReal) [Fact (1 ≤ p)] (m α β : ℕ)
    (u : ℝ → AddCircle L → ℝ) : ℝ → AddCircle L → ℝ :=
  if α = 0 ∧ β = 0 then u
  else @ite _ (MemPeriodicWkp L T p m u ∧ α + β + 1 ≤ m) (Classical.propDecidable _)
    (l2TimePair L T (iteratedWeakPartial L T α β u)).1
    (iteratedWeakPartial L T α β u)

theorem weakPartial_def (L T : ℝ) [Fact (0 < L)] (p : ENNReal) [Fact (1 ≤ p)] (m α β : ℕ)
    (u : ℝ → AddCircle L → ℝ) :
    weakPartial L T p m α β u =
      if α = 0 ∧ β = 0 then u
      else @ite _ (MemPeriodicWkp L T p m u ∧ α + β + 1 ≤ m) (Classical.propDecidable _)
        (l2TimePair L T (iteratedWeakPartial L T α β u)).1
        (iteratedWeakPartial L T α β u) := by rfl

@[simp] theorem weakPartial_zero_zero (L T : ℝ) [Fact (0 < L)] (p : ENNReal) [Fact (1 ≤ p)]
    (m : ℕ) (u : ℝ → AddCircle L → ℝ) :
    weakPartial L T p m 0 0 u = u := by simp [weakPartial]

theorem weakPartial_zero_zero_ae_eq (L T : ℝ) [Fact (0 < L)] (p : ENNReal) [Fact (1 ≤ p)]
    (m : ℕ) (u : ℝ → AddCircle L → ℝ) :
    Function.uncurry (weakPartial L T p m 0 0 u) =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
      Function.uncurry u := by simp

private theorem weakPartial_ae_eq_iteratedWeakPartial (L T : ℝ) [Fact (0 < L)]
    (p : ENNReal) [Fact (1 ≤ p)] (m α β : ℕ) (u : ℝ → AddCircle L → ℝ) :
    Function.uncurry (weakPartial L T p m α β u) =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
      Function.uncurry (iteratedWeakPartial L T α β u) := by
  dsimp only [weakPartial]
  split_ifs with h0 hmem
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · exact l2TimePair_fst_ae_eq _
  · rfl

/-- Up to almost-everywhere equality on `(0, T) × AddCircle L`, `weakPartial` is independent of the
Sobolev parameters `(p, m)`. -/
theorem weakPartial_ae_eq_of_param (L T : ℝ) [Fact (0 < L)]
    (p₁ : ENNReal) [Fact (1 ≤ p₁)] (m₁ : ℕ) (p₂ : ENNReal) [Fact (1 ≤ p₂)] (m₂ α β : ℕ)
    (u : ℝ → AddCircle L → ℝ) :
    Function.uncurry (weakPartial L T p₁ m₁ α β u) =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
      Function.uncurry (weakPartial L T p₂ m₂ α β u) :=
  (weakPartial_ae_eq_iteratedWeakPartial L T p₁ m₁ α β u).trans
    (weakPartial_ae_eq_iteratedWeakPartial L T p₂ m₂ α β u).symm

/-- Residual periodic Sobolev regularity `W^{m-(α+β),p}` of `weakPartial L T p m α β u` when
`α + β ≤ m`. -/
theorem MemPeriodicWkp.memPeriodicWkp_weakPartial {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hαβ : α + β ≤ m) :
    MemPeriodicWkp L T p (m - (α + β)) (weakPartial L T p m α β u) := by
  obtain ⟨w, hw⟩ := memPeriodicWkp_iff.1 (memPeriodicWkp_iteratedWeakPartial hu α β hαβ)
  exact memPeriodicWkp_iff.2 ⟨w, hw.trans (ae_eq_spacetimeCover_iff.2
    (weakPartial_ae_eq_iteratedWeakPartial L T p m α β u).symm)⟩

/-- `L^p((0, T) × AddCircle L)` membership of `weakPartial L T p m α β u` when `α + β ≤ m`. -/
theorem MemPeriodicWkp.memLp_weakPartial {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hαβ : α + β ≤ m) :
    MemLp (Function.uncurry (weakPartial L T p m α β u)) p
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  obtain ⟨w, hw⟩ := memPeriodicWkp_iff.1 (hu.memPeriodicWkp_weakPartial hαβ)
  exact memLp_spacetimeCover_iff.1 ((Lp.memLp (TauCeti.Wkp.value _ w)).ae_eq hw)

/-- `L^2((0, T) × AddCircle L)` membership of `weakPartial L T p m α β u` when `2 ≤ p` and
`α + β ≤ m`. -/
theorem MemPeriodicWkp.memLp_two_weakPartial {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hp : 2 ≤ p) (hαβ : α + β ≤ m) :
    MemLp (Function.uncurry (weakPartial L T p m α β u)) 2
      ((volume.restrict (Ioo 0 T)).prod volume) := by
  have := isFiniteMeasure_prod_slab L T
  exact (hu.memLp_weakPartial hαβ).mono_exponent hp

/-- Weak time derivative step `∂_t (weakPartial α β u) = weakPartial (α + 1) β u` for
`α + β + 1 ≤ m`. -/
theorem MemPeriodicWkp.hasPeriodicWeakTimeDeriv_weakPartial {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hαβ : α + β + 1 ≤ m) :
    HasPeriodicWeakTimeDeriv L T (weakPartial L T p m α β u)
      (weakPartial L T p m (α + 1) β u) :=
  (hasPeriodicWeakTimeDeriv_iteratedWeakPartial hu hαβ).congr_ae
    (weakPartial_ae_eq_iteratedWeakPartial L T p m α β u).symm
    (weakPartial_ae_eq_iteratedWeakPartial L T p m (α + 1) β u).symm

/-- Weak spatial derivative step `∂_x (weakPartial α β u) = weakPartial α (β + 1) u` for
`α + β + 1 ≤ m`. -/
theorem MemPeriodicWkp.hasPeriodicWeakSpaceDeriv_weakPartial {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hαβ : α + β + 1 ≤ m) :
    HasPeriodicWeakSpaceDeriv L T (weakPartial L T p m α β u)
      (weakPartial L T p m α (β + 1) u) :=
  (hasPeriodicWeakSpaceDeriv_iteratedWeakPartial hu hαβ).congr_ae
    (weakPartial_ae_eq_iteratedWeakPartial L T p m α β u).symm
    (weakPartial_ae_eq_iteratedWeakPartial L T p m α (β + 1) u).symm

/-- Closure of `MemPeriodicWkp` under addition. -/
theorem MemPeriodicWkp.add {L T : ℝ} {p : ENNReal} [Fact (1 ≤ p)] {m : ℕ}
    {u v : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T p m u)
    (hv : MemPeriodicWkp L T p m v) : MemPeriodicWkp L T p m (u + v) := by
  obtain ⟨wu, hwu⟩ := memPeriodicWkp_iff.1 hu
  obtain ⟨wv, hwv⟩ := memPeriodicWkp_iff.1 hv
  refine memPeriodicWkp_iff.2 ⟨wu + wv, ?_⟩
  rw [TauCeti.Wkp.value_add, spacetimeCover_add]
  exact (Lp.coeFn_add _ _).trans (hwu.add hwv)

/-- Closure of `MemPeriodicWkp` under scalar multiplication. -/
theorem MemPeriodicWkp.const_smul {L T : ℝ} {p : ENNReal} [Fact (1 ≤ p)] {m : ℕ}
    (c : ℝ) {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T p m u) :
    MemPeriodicWkp L T p m (c • u) := by
  obtain ⟨wu, hwu⟩ := memPeriodicWkp_iff.1 hu
  refine memPeriodicWkp_iff.2 ⟨c • wu, ?_⟩
  rw [TauCeti.Wkp.value_smul, spacetimeCover_smul]
  exact (Lp.coeFn_smul _ _).trans (hwu.const_smul c)

/-- Closure of `MemPeriodicWkp` under negation. -/
theorem MemPeriodicWkp.neg {L T : ℝ} {p : ENNReal} [Fact (1 ≤ p)] {m : ℕ}
    {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T p m u) :
    MemPeriodicWkp L T p m (-u) := by
  simpa using hu.const_smul (-1 : ℝ)

/-- Closure of `MemPeriodicWkp` under subtraction. -/
theorem MemPeriodicWkp.sub {L T : ℝ} {p : ENNReal} [Fact (1 ≤ p)] {m : ℕ}
    {u v : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T p m u)
    (hv : MemPeriodicWkp L T p m v) : MemPeriodicWkp L T p m (u - v) := by
  simpa only [sub_eq_add_neg] using hu.add hv.neg

/-- Almost-everywhere congruence of `weakPartial`. -/
theorem weakPartial_congr_ae {L T : ℝ} [Fact (0 < L)] {p : ENNReal} [Fact (1 ≤ p)]
    {m α β : ℕ} {u v : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hv : MemPeriodicWkp L T p m v)
    (huv : Function.uncurry u =ᵐ[(volume.restrict (Ioo 0 T)).prod volume] Function.uncurry v)
    (hαβ : α + β ≤ m) :
    Function.uncurry (weakPartial L T p m α β u) =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
      Function.uncurry (weakPartial L T p m α β v) := by
  induction β generalizing α with
  | zero =>
    induction α with
    | zero => simpa using huv
    | succ α ih =>
      have hprev := ih (by omega)
      exact ((hu.hasPeriodicWeakTimeDeriv_weakPartial (by omega)).congr_ae hprev
        EventuallyEq.rfl).ae_eq (hv.hasPeriodicWeakTimeDeriv_weakPartial (by omega))
  | succ β ih =>
    have hprev := ih (α := α) (by omega)
    exact ((hu.hasPeriodicWeakSpaceDeriv_weakPartial (by omega)).congr_ae hprev
      EventuallyEq.rfl).ae_eq (hv.hasPeriodicWeakSpaceDeriv_weakPartial (by omega))

/-- Additivity of `weakPartial` up to almost-everywhere equality on `(0, T) × AddCircle L`. -/
theorem weakPartial_add_ae_eq {L T : ℝ} [Fact (0 < L)] {p : ENNReal} [Fact (1 ≤ p)]
    {m α β : ℕ} {u v : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hv : MemPeriodicWkp L T p m v) (hαβ : α + β ≤ m) :
    Function.uncurry (weakPartial L T p m α β (u + v)) =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
      Function.uncurry (weakPartial L T p m α β u + weakPartial L T p m α β v) := by
  induction β generalizing α with
  | zero =>
    induction α with
    | zero => simp
    | succ α ih =>
      have hprev := ih (by omega)
      have hsum := (hu.hasPeriodicWeakTimeDeriv_weakPartial (α := α) (β := 0) (by omega)).add
        (hv.hasPeriodicWeakTimeDeriv_weakPartial (α := α) (β := 0) (by omega))
      exact ((hu.add hv).hasPeriodicWeakTimeDeriv_weakPartial (α := α) (β := 0) (by omega)).ae_eq
        (hsum.congr_ae hprev.symm EventuallyEq.rfl)
  | succ β ih =>
    have hprev := ih (α := α) (by omega)
    have hsum := (hu.hasPeriodicWeakSpaceDeriv_weakPartial (α := α) (β := β) (by omega)).add
      (hv.hasPeriodicWeakSpaceDeriv_weakPartial (α := α) (β := β) (by omega))
    exact ((hu.add hv).hasPeriodicWeakSpaceDeriv_weakPartial (α := α) (β := β) (by omega)).ae_eq
      (hsum.congr_ae hprev.symm EventuallyEq.rfl)

/-- Scalar-multiplication linearity of `weakPartial` up to almost-everywhere equality. -/
theorem weakPartial_const_smul_ae_eq {L T : ℝ} [Fact (0 < L)] {p : ENNReal} [Fact (1 ≤ p)]
    {m α β : ℕ} (c : ℝ) {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hαβ : α + β ≤ m) :
    Function.uncurry (weakPartial L T p m α β (c • u)) =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
      Function.uncurry (c • weakPartial L T p m α β u) := by
  induction β generalizing α with
  | zero =>
    induction α with
    | zero => simp
    | succ α ih =>
      have hprev := ih (by omega)
      have hsm :=
        (hu.hasPeriodicWeakTimeDeriv_weakPartial (α := α) (β := 0) (by omega)).const_smul c
      exact ((hu.const_smul c).hasPeriodicWeakTimeDeriv_weakPartial (α := α) (β := 0)
        (by omega)).ae_eq (hsm.congr_ae hprev.symm EventuallyEq.rfl)
  | succ β ih =>
    have hprev := ih (α := α) (by omega)
    have hsm :=
      (hu.hasPeriodicWeakSpaceDeriv_weakPartial (α := α) (β := β) (by omega)).const_smul c
    exact ((hu.const_smul c).hasPeriodicWeakSpaceDeriv_weakPartial (α := α) (β := β)
      (by omega)).ae_eq (hsm.congr_ae hprev.symm EventuallyEq.rfl)

/-- Negation linearity of `weakPartial` up to almost-everywhere equality. -/
theorem weakPartial_neg_ae_eq {L T : ℝ} [Fact (0 < L)] {p : ENNReal} [Fact (1 ≤ p)]
    {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hαβ : α + β ≤ m) :
    Function.uncurry (weakPartial L T p m α β (-u)) =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
      Function.uncurry (-weakPartial L T p m α β u) := by
  simpa using weakPartial_const_smul_ae_eq (-1 : ℝ) hu hαβ

/-- Subtraction linearity of `weakPartial` up to almost-everywhere equality. -/
theorem weakPartial_sub_ae_eq {L T : ℝ} [Fact (0 < L)] {p : ENNReal} [Fact (1 ≤ p)]
    {m α β : ℕ} {u v : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hv : MemPeriodicWkp L T p m v) (hαβ : α + β ≤ m) :
    Function.uncurry (weakPartial L T p m α β (u - v)) =ᵐ[(volume.restrict (Ioo 0 T)).prod volume]
      Function.uncurry (weakPartial L T p m α β u - weakPartial L T p m α β v) := by
  have h1 := weakPartial_add_ae_eq hu hv.neg hαβ
  have h2 := weakPartial_neg_ae_eq hv hαβ
  rw [sub_eq_add_neg]
  filter_upwards [h1, h2] with ⟨t, x⟩ htx1 htx2
  have htx1' : weakPartial L T p m α β (u + -v) t x =
      weakPartial L T p m α β u t x + weakPartial L T p m α β (-v) t x := htx1
  have htx2' : weakPartial L T p m α β (-v) t x = -weakPartial L T p m α β v t x := htx2
  change weakPartial L T p m α β (u + -v) t x =
      weakPartial L T p m α β u t x - weakPartial L T p m α β v t x
  linarith [htx1', htx2']

/-- For `C^k` periodic spacetime functions (`m ≤ k` and `α + β ≤ m`), `weakPartial` agrees
pointwise everywhere with the classical iterated partial derivative `iteratedPeriodicPartial`. -/
theorem weakPartial_eq_iteratedPeriodicPartial_of_contDiff {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {k : WithTop ℕ∞} {u : ℝ → AddCircle L → ℝ}
    (hu : ContDiff ℝ k (spacetimeCover u)) (hm : (m : WithTop ℕ∞) ≤ k) (hαβ : α + β ≤ m) :
    weakPartial L T p m α β u = iteratedPeriodicPartial α β u := by
  have hu_αβ : ContDiff ℝ (α + β : ℕ) (spacetimeCover u) :=
    hu.of_le (le_trans (by exact_mod_cast hαβ) hm)
  have hraw := iteratedWeakPartial_eq_iteratedPeriodicPartial_of_contDiff
    (L := L) (T := T) α β hu_αβ
  have hcont : Continuous (spacetimeCover (iteratedPeriodicPartial α β u)) :=
    (contDiff_spacetimeCover_iteratedPeriodicPartial 0 α β
      (by simpa using hu_αβ)).continuous
  dsimp only [weakPartial]
  split_ifs with h0 hmem
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · simp [hraw, l2TimePair, hcont]
  · exact hraw

/-- Canonical `L^2(AddCircle L)` initial trace at `t = 0` of the `(α, β)` weak partial derivative
of `u ∈ W^{m,p}((0, T) × AddCircle L)`. -/
def weakPartialTrace (L T : ℝ) [Fact (0 < L)] (p : ENNReal) [Fact (1 ≤ p)] (m α β : ℕ)
    (u : ℝ → AddCircle L → ℝ) : AddCircle L → ℝ :=
  if α = 0 ∧ β = 0 then
    @ite _ (Continuous (spacetimeCover u)) (Classical.propDecidable _) (u 0)
      (@dite _ (∃ u₀ : AddCircle L → ℝ, HasInitialL2Trace L u u₀)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h)
        (fun _ ↦
          @ite _ (MemPeriodicWkp L T p m u ∧ 1 ≤ m) (Classical.propDecidable _)
            (l2TimePair L T u).2 0))
  else
    @ite _ (MemPeriodicWkp L T p m u ∧ α + β + 1 ≤ m) (Classical.propDecidable _)
      (l2TimePair L T (iteratedWeakPartial L T α β u)).2 0

theorem weakPartialTrace_def (L T : ℝ) [Fact (0 < L)] (p : ENNReal) [Fact (1 ≤ p)]
    (m α β : ℕ) (u : ℝ → AddCircle L → ℝ) :
    weakPartialTrace L T p m α β u =
      if α = 0 ∧ β = 0 then
        @ite _ (Continuous (spacetimeCover u)) (Classical.propDecidable _) (u 0)
          (@dite _ (∃ u₀ : AddCircle L → ℝ, HasInitialL2Trace L u u₀)
            (Classical.propDecidable _) (fun h ↦ Classical.choose h)
            (fun _ ↦
              @ite _ (MemPeriodicWkp L T p m u ∧ 1 ≤ m) (Classical.propDecidable _)
                (l2TimePair L T u).2 0))
      else
        @ite _ (MemPeriodicWkp L T p m u ∧ α + β + 1 ≤ m) (Classical.propDecidable _)
          (l2TimePair L T (iteratedWeakPartial L T α β u)).2 0 := by rfl

/-- At `(0, 0)`, `weakPartialTrace` agrees almost everywhere on `AddCircle L` with any initial
`L^2` trace `u₀` of `u`. -/
theorem weakPartialTrace_zero_zero_ae_eq {L T : ℝ} [Fact (0 < L)]
    (p : ENNReal) [Fact (1 ≤ p)] (m : ℕ) {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu₀ : HasInitialL2Trace L u u₀) :
    weakPartialTrace L T p m 0 0 u =ᵐ[volume] u₀ := by
  dsimp only [weakPartialTrace]
  have h00 : (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 := ⟨rfl, rfl⟩
  rw [ite_eq_left h00]
  split_ifs with hc hex
  · exact (hasInitialL2Trace_and_essSup_of_continuous (T := T) hc).1.ae_eq_of_same hu₀
  · exact (Classical.choose_spec hex).ae_eq_of_same hu₀
  · exact absurd ⟨u₀, hu₀⟩ hex
  · exact absurd ⟨u₀, hu₀⟩ hex

private theorem hasInitialL2Trace_l2TimePair_iteratedWeakPartial {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hT : 0 < T) (hp : 2 ≤ p) (hu : MemPeriodicWkp L T p m u) (hαβ : α + β + 1 ≤ m) :
    HasInitialL2Trace L (l2TimePair L T (iteratedWeakPartial L T α β u)).1
      (l2TimePair L T (iteratedWeakPartial L T α β u)).2 := by
  have hv2 := (hu.memLp_two_weakPartial hp (by omega : α + β ≤ m)).ae_eq
    (weakPartial_ae_eq_iteratedWeakPartial L T p m α β u)
  have hvt2 := (hu.memLp_two_weakPartial hp (by omega : (α + 1) + β ≤ m)).ae_eq
    (weakPartial_ae_eq_iteratedWeakPartial L T p m (α + 1) β u)
  exact l2TimePair_hasInitialL2Trace hT hv2 hvt2
    (hasPeriodicWeakTimeDeriv_iteratedWeakPartial hu hαβ)

/-- `L^2(AddCircle L)` membership of `weakPartialTrace L T p m α β u` when `0 < T`, `2 ≤ p`, and
`α + β + 1 ≤ m`. -/
theorem MemPeriodicWkp.memLp_weakPartialTrace {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hT : 0 < T) (hp : 2 ≤ p) (hαβ : α + β + 1 ≤ m) :
    MemLp (weakPartialTrace L T p m α β u) 2 volume := by
  dsimp only [weakPartialTrace]
  split_ifs with h0 hc hex hmem1 hmem2
  · exact (hasInitialL2Trace_iff.1
      (hasInitialL2Trace_and_essSup_of_continuous (T := T) hc).1).1
  · exact (hasInitialL2Trace_iff.1 (Classical.choose_spec hex)).1
  · rcases h0 with ⟨rfl, rfl⟩
    simpa using (hasInitialL2Trace_iff.1
      (hasInitialL2Trace_l2TimePair_iteratedWeakPartial (α := 0) (β := 0) hT hp hu
        hαβ)).1
  · rcases h0 with ⟨rfl, rfl⟩; exact absurd ⟨hu, hαβ⟩ hmem1
  · exact (hasInitialL2Trace_iff.1
      (hasInitialL2Trace_l2TimePair_iteratedWeakPartial hT hp hu hαβ)).1
  · exact absurd ⟨hu, hαβ⟩ hmem2

/-- For `(α, β) ≠ (0, 0)` and `α + β + 1 ≤ m`, `weakPartial L T p m α β u` satisfies
`HasInitialL2Trace L · (weakPartialTrace L T p m α β u)` directly (`0 < T`, `2 ≤ p`). -/
theorem MemPeriodicWkp.hasInitialL2Trace_weakPartial {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hT : 0 < T) (hp : 2 ≤ p)
    (hαβ : α + β + 1 ≤ m) (hne : (α, β) ≠ (0, 0)) :
    HasInitialL2Trace L (weakPartial L T p m α β u) (weakPartialTrace L T p m α β u) := by
  have hnot0 : ¬(α = 0 ∧ β = 0) := fun ⟨h1, h2⟩ ↦ hne (Prod.ext h1 h2)
  have hm : MemPeriodicWkp L T p m u ∧ α + β + 1 ≤ m := ⟨hu, hαβ⟩
  have heq1 : weakPartial L T p m α β u =
      (l2TimePair L T (iteratedWeakPartial L T α β u)).1 := by
    dsimp only [weakPartial]
    rw [ite_eq_right hnot0, ite_eq_left hm]
  have heq2 : weakPartialTrace L T p m α β u =
      (l2TimePair L T (iteratedWeakPartial L T α β u)).2 := by
    dsimp only [weakPartialTrace]
    rw [ite_eq_right hnot0, ite_eq_left hm]
  rw [heq1, heq2]
  exact hasInitialL2Trace_l2TimePair_iteratedWeakPartial hT hp hu hαβ

/-- Spatial-derivative trace compatibility at `t = 0`: if `HasInitialL2Trace L u u₀`,
`u ∈ W^{m,p}((0, T) × AddCircle L)`, and `u₀ ∈ W^{m,p}(AddCircle L)` (`2 ≤ p`, `0 < T`), then for
all `β` with `β + 1 ≤ m`, `weakPartialTrace L T p m 0 β u =ᵐ[volume] spaceWeakDeriv β u₀`. -/
theorem MemPeriodicWkp.weakPartialTrace_zero_ae_eq_spaceWeakDeriv {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m β : ℕ} {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hu₀ : MemPeriodicSpaceWkp L p m u₀)
    (htr : HasInitialL2Trace L u u₀) (hT : 0 < T) (hp : 2 ≤ p) (hβ : β + 1 ≤ m) :
    weakPartialTrace L T p m 0 β u =ᵐ[volume] spaceWeakDeriv β u₀ := by
  obtain ⟨hmem_u₀, hderiv_u₀⟩ := memPeriodicSpaceWkp_and_weakDeriv_spaceWeakDeriv hu₀
  induction β with
  | zero => simpa using weakPartialTrace_zero_zero_ae_eq p m htr
  | succ β ih =>
    have hprev_ae := ih (by omega)
    have hprev_tr : HasInitialL2Trace L (weakPartial L T p m 0 β u) (spaceWeakDeriv β u₀) := by
      rcases Nat.eq_zero_or_pos β with rfl | hβpos
      · simpa using htr
      · exact (hu.hasInitialL2Trace_weakPartial hT hp (by omega)
          (fun h ↦ hβpos.ne' (Prod.mk.inj h).2)).congr_right hprev_ae
    have hnext_tr : HasInitialL2Trace L (weakPartial L T p m 0 (β + 1) u)
        (weakPartialTrace L T p m 0 (β + 1) u) :=
      hu.hasInitialL2Trace_weakPartial hT hp (by omega)
        (fun h ↦ Nat.succ_ne_zero β (Prod.mk.inj h).2)
    have hvx₀_2 : MemLp (spaceWeakDeriv (β + 1) u₀) 2 volume :=
      (hmem_u₀ (β + 1) (by omega)).2.mono_exponent hp
    exact ae_eq_space_trace_step hT
      (hu.memLp_two_weakPartial hp (by omega))
      (hu.memLp_two_weakPartial hp (by omega))
      (hu.hasPeriodicWeakSpaceDeriv_weakPartial (by omega))
      hprev_tr hnext_tr hvx₀_2 (hderiv_u₀ β (by omega))

/-- Initial `L^2` trace `HasInitialL2Trace L (weakPartial L T p m 0 β u) (spaceWeakDeriv β u₀)`
for positive spatial orders `1 ≤ β` with `β + 1 ≤ m`. -/
theorem MemPeriodicWkp.hasInitialL2Trace_weakPartial_zero {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m β : ℕ} {u : ℝ → AddCircle L → ℝ} {u₀ : AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T p m u) (hu₀ : MemPeriodicSpaceWkp L p m u₀)
    (htr : HasInitialL2Trace L u u₀) (hT : 0 < T) (hp : 2 ≤ p)
    (hβ1 : 1 ≤ β) (hβm : β + 1 ≤ m) :
    HasInitialL2Trace L (weakPartial L T p m 0 β u) (spaceWeakDeriv β u₀) :=
  (hu.hasInitialL2Trace_weakPartial hT hp (by omega)
    (fun h ↦ (Nat.one_le_iff_ne_zero.1 hβ1) (Prod.mk.inj h).2)).congr_right
    (hu.weakPartialTrace_zero_ae_eq_spaceWeakDeriv hu₀ htr hT hp hβm)

/-- Smooth periodic spacetime functions satisfy `HasInitialL2Trace L u (u 0)`. -/
theorem hasInitialL2Trace_of_contDiff {L : ℝ} [Fact (0 < L)] {k : WithTop ℕ∞}
    {u : ℝ → AddCircle L → ℝ} (hu : ContDiff ℝ k (spacetimeCover u)) :
    HasInitialL2Trace L u (u 0) :=
  (hasInitialL2Trace_and_essSup_of_continuous (T := 1) hu.continuous).1

/-- For `C^k` periodic spacetime functions (`m ≤ k` and `α + β + 1 ≤ m`), `weakPartialTrace`
evaluates pointwise to `iteratedPeriodicPartial α β u 0`. -/
theorem weakPartialTrace_eq_of_contDiff {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {k : WithTop ℕ∞} {u : ℝ → AddCircle L → ℝ}
    (hu : ContDiff ℝ k (spacetimeCover u)) (hm : (m : WithTop ℕ∞) ≤ k)
    (hαβ : α + β + 1 ≤ m) :
    weakPartialTrace L T p m α β u = iteratedPeriodicPartial α β u 0 := by
  have hu_m : MemPeriodicWkp L T p m u := memPeriodicWkp_of_contDiff hu hm
  have hu_αβ : ContDiff ℝ (α + β : ℕ) (spacetimeCover u) :=
    hu.of_le (le_trans (by exact_mod_cast (by omega : α + β ≤ m)) hm)
  have hraw := iteratedWeakPartial_eq_iteratedPeriodicPartial_of_contDiff
    (L := L) (T := T) α β hu_αβ
  have hcont : Continuous (spacetimeCover (iteratedPeriodicPartial α β u)) :=
    (contDiff_spacetimeCover_iteratedPeriodicPartial 0 α β
      (by simpa using hu_αβ)).continuous
  dsimp only [weakPartialTrace]
  by_cases h0 : α = 0 ∧ β = 0
  · rcases h0 with ⟨rfl, rfl⟩
    have hcond : (0 : ℕ) = 0 ∧ (0 : ℕ) = 0 := ⟨rfl, rfl⟩
    rw [ite_eq_left hcond, ite_eq_left hu.continuous]
    simp
  · have hm' : MemPeriodicWkp L T p m u ∧ α + β + 1 ≤ m := ⟨hu_m, hαβ⟩
    have hcont' : Continuous (spacetimeCover (iteratedWeakPartial L T α β u)) :=
      hraw ▸ hcont
    rw [ite_eq_right h0, ite_eq_left hm']
    dsimp only [l2TimePair]
    rw [ite_eq_left hcont', hraw]

/-- Almost-everywhere version of `weakPartialTrace_eq_of_contDiff`. -/
theorem weakPartialTrace_ae_eq_of_contDiff {L T : ℝ} [Fact (0 < L)]
    {p : ENNReal} [Fact (1 ≤ p)] {m α β : ℕ} {k : WithTop ℕ∞} {u : ℝ → AddCircle L → ℝ}
    (hu : ContDiff ℝ k (spacetimeCover u)) (hm : (m : WithTop ℕ∞) ≤ k)
    (hαβ : α + β + 1 ≤ m) :
    weakPartialTrace L T p m α β u =ᵐ[volume] iteratedPeriodicPartial α β u 0 :=
  EventuallyEq.of_eq (weakPartialTrace_eq_of_contDiff hu hm hαβ)


/-! ### Section 4: 2D anisotropic `L^∞` embedding (`H^4`) and `W^{m,∞}` boundedness -/

private theorem abs_le_inv_mul_integral_add_integral_of_hasDerivAt {g g' : ℝ → ℝ}
    {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hgc : ContinuousOn g (Icc a b)) (hg'c : ContinuousOn g' (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt g (g' s) s) :
    |g t| ≤ (b - a)⁻¹ * (∫ s in Ioo a b, |g s|) + ∫ s in Ioo a b, |g' s| := by
  have hweak : TauCeti.HasWeakLineDerivOn volume ⟨Ioo a b, isOpen_Ioo⟩ g g' 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((hgc.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      ((hg'c.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      fun s hs ↦ by simpa using (hd s hs).hasFDerivAt.hasLineDerivAt 1
  have hg'_int : IntegrableOn g' (Ioo a b) volume :=
    (hg'c.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hb := hweak.norm_le_setAverage_add_integral hab hg'_int hgc EventuallyEq.rfl ht
  have hlen : volume.real (Ioo a b) = b - a := by simp [Measure.real, hab.le]
  simpa only [Real.norm_eq_abs, setAverage_eq, hlen, smul_eq_mul] using hb

/-- **2D Anisotropic `L^∞` Sobolev Lemma** on `(0, T) × AddCircle L`: if `0 < T` and
`v, vt, vx, vtx` all belong to `L^2((0, T) × AddCircle L)` with `HasPeriodicWeakTimeDeriv L T v vt`,
`HasPeriodicWeakSpaceDeriv L T v vx`, and `HasPeriodicWeakSpaceDeriv L T vt vtx`, then
`v ∈ L^∞((0, T) × AddCircle L)`. -/
theorem memLp_top_of_hasPeriodicWeakTimeSpaceDeriv {L T : ℝ} [hL : Fact (0 < L)]
    {v vt vx vtx : ℝ → AddCircle L → ℝ} (hT : 0 < T)
    (hv : MemLp (Function.uncurry v) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvt : MemLp (Function.uncurry vt) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvx : MemLp (Function.uncurry vx) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hvtx : MemLp (Function.uncurry vtx) 2 ((volume.restrict (Ioo 0 T)).prod volume))
    (hd_t : HasPeriodicWeakTimeDeriv L T v vt)
    (hd_x : HasPeriodicWeakSpaceDeriv L T v vx)
    (hd_tx : HasPeriodicWeakSpaceDeriv L T vt vtx) :
    MemLp (Function.uncurry v) ⊤ ((volume.restrict (Ioo 0 T)).prod volume) := by
  rw [← memLp_spacetimeCover_iff]
  have := isFiniteMeasure_periodicSlab L T
  have hd_xt : HasPeriodicWeakTimeDeriv L T vx vtx := hd_t.comm_space hd_tx hd_x
  set S : Set (WithLp 2 (ℝ × ℝ)) := (periodicSlab L T : Set (WithLp 2 (ℝ × ℝ)))
  have hSm : MeasurableSet S := (periodicSlab L T).isOpen.measurableSet
  set V := S.indicator (spacetimeCover v)
  set Vt := S.indicator (spacetimeCover vt)
  set Vx := S.indicator (spacetimeCover vx)
  set Vtx := S.indicator (spacetimeCover vtx)
  have hmem1 {g : ℝ → AddCircle L → ℝ}
      (hg : MemLp (Function.uncurry g) 2 ((volume.restrict (Ioo 0 T)).prod volume)) :
      MemLp (S.indicator (spacetimeCover g)) 1 volume :=
    (memLp_indicator_iff_restrict hSm.nullMeasurableSet).2
      ((memLp_spacetimeCover_iff.2 hg).mono_exponent one_le_two)
  have hV1 := hmem1 hv; have hVt1 := hmem1 hvt
  have hVx1 := hmem1 hvx; have hVtx1 := hmem1 hvtx
  let ρ : ℕ → ContDiffBump (0 : WithLp 2 (ℝ × ℝ)) := fun n ↦
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      rw [one_div, one_div]; exact inv_strictAnti₀ (by positivity) (by linarith)⟩
  have hρ_tendsto : Tendsto (fun n ↦ (ρ n).rOut) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  let conv (n : ℕ) (F : WithLp 2 (ℝ × ℝ) → ℝ) : WithLp 2 (ℝ × ℝ) → ℝ :=
    F ⋆[(ContinuousLinearMap.lsmul ℝ ℝ).flip, volume] ((ρ n).normed volume)
  have hconv_cont (n : ℕ) {F : WithLp 2 (ℝ × ℝ) → ℝ} (hF : MemLp F 1 volume) :
      Continuous (conv n F) :=
    ((ρ n).hasCompactSupport_normed.contDiff_convolution_right (n := (0 : ℕ∞))
      (ContinuousLinearMap.lsmul ℝ ℝ).flip (hF.locallyIntegrable le_rfl)
      (ρ n).contDiff_normed).continuous
  have hconv_L1 (n : ℕ) {F : WithLp 2 (ℝ × ℝ) → ℝ} (hF : MemLp F 1 volume) :
      Integrable (conv n F) volume ∧
        (∫ z, |conv n F z|) ≤ (eLpNorm F 1 volume).toReal := by
    have hfl : conv n F = (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] F :=
      convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)
    have hle := TauCeti.eLpNorm_normed_convolution_le ENNReal.one_ne_top (ρ n) hF
    have hint : Integrable (conv n F) volume := by
      rw [hfl]
      exact (ρ n).integrable_normed.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
        (memLp_one_iff_integrable.1 hF)
    refine ⟨hint, ?_⟩
    have heq : ENNReal.ofReal (∫ z, |conv n F z|) = eLpNorm (conv n F) 1 volume := by
      simpa [Real.norm_eq_abs] using (ofReal_integral_norm_eq_lintegral_eNorm hint).trans
        (eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable).symm
    rw [← ENNReal.ofReal_le_iff_le_toReal hF.eLpNorm_lt_top.ne, heq, hfl]
    exact hle
  set M : ℝ := (2 / (L * T)) * (eLpNorm V 1 volume).toReal +
      L⁻¹ * (eLpNorm Vt 1 volume).toReal +
      (2 / T) * (eLpNorm Vx 1 volume).toReal + (eLpNorm Vtx 1 volume).toReal
  have hlim_V : Tendsto (fun n ↦ eLpNorm (conv n V - V) 1 volume) atTop (nhds 0) := by
    have h := TauCeti.tendsto_eLpNorm_normed_convolution_sub ENNReal.one_ne_top hρ_tendsto hV1
    refine h.congr fun n ↦ eLpNorm_congr_ae (.of_forall fun z ↦ ?_)
    have hfl : conv n V = (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V :=
      convolution_flip (L := ContinuousLinearMap.lsmul ℝ ℝ)
    change (((ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] V) z - V z) =
      (conv n V z - V z)
    rw [hfl]
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hlim_V).exists_seq_tendsto_ae
  refine memLp_top_of_bound (memLp_spacetimeCover_iff.2 hv).aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_of_ae hns_ae, ae_restrict_mem hSm] with z hz_lim hzS
  have hVz : V z = spacetimeCover v z := Set.indicator_of_mem hzS _
  rw [hVz] at hz_lim
  refine le_of_tendsto (hz_lim.norm) ?_
  have hzS' : (WithLp.ofLp z).1 ∈ Ioo 0 T ∧ (WithLp.ofLp z).2 ∈ Ioo (-L) (2 * L) :=
    mem_periodicSlab.1 hzS
  set t₀ := (WithLp.ofLp z).1
  set x₀ := (WithLp.ofLp z).2
  set δ := min (min (t₀ / 2) ((T - t₀) / 2)) (T / 8)
  set δ' := min (min ((x₀ + L) / 2) ((2 * L - x₀) / 2)) (L / 4)
  have hδ : 0 < δ := lt_min (lt_min (half_pos hzS'.1.1) (half_pos (sub_pos.2 hzS'.1.2)))
    (by positivity)
  have hδ' : 0 < δ' := lt_min (lt_min (half_pos (by linarith [hzS'.2.1]))
    (half_pos (by linarith [hzS'.2.2]))) (by linarith [hL.out])
  set a := δ; set b := T - δ; set c := -L + δ'; set d := 2 * L - δ'
  have hab : a < b := by
    have : δ ≤ T / 8 := min_le_right _ _; dsimp [a, b]; linarith
  have hcd : c < d := by
    have : δ' ≤ L / 4 := min_le_right _ _; dsimp [c, d]; linarith [hL.out]
  have hba_ge : T / 2 ≤ b - a := by
    have : δ ≤ T / 8 := min_le_right _ _; dsimp [a, b]; linarith
  have hdc_ge : L ≤ d - c := by
    have : δ' ≤ L / 4 := min_le_right _ _; dsimp [c, d]; linarith [hL.out]
  have ht₀ : t₀ ∈ Icc a b := by
    have h1 : δ ≤ t₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ ≤ (T - t₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
  have hx₀ : x₀ ∈ Icc c d := by
    have h1 : δ' ≤ (x₀ + L) / 2 := (min_le_left _ _).trans (min_le_left _ _)
    have h2 : δ' ≤ (2 * L - x₀) / 2 := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by dsimp [c]; linarith, by dsimp [d]; linarith⟩
  filter_upwards [(hρ_tendsto.comp hns_mono.tendsto_atTop).eventually
    (gt_mem_nhds (lt_min hδ hδ'))] with j hj
  set n := ns j
  have hr_lt : (ρ n).rOut < min δ δ' := hj
  have hball_in : ∀ t ∈ Icc a b, ∀ x ∈ Icc c d,
      ∀ y ∈ tsupport ((ρ n).normed volume), WithLp.toLp 2 (t, x) - y ∈ periodicSlab L T := by
    intro t ht x hx y hy
    rw [(ρ n).tsupport_normed_eq, Metric.mem_closedBall, dist_zero_right] at hy
    have hy1 : |(WithLp.ofLp y).1| ≤ (ρ n).rOut :=
      (WithLp.norm_fst_le (x := y)).trans hy
    have hy2 : |(WithLp.ofLp y).2| ≤ (ρ n).rOut :=
      (WithLp.norm_snd_le (x := y)).trans hy
    have hr1 : (ρ n).rOut < δ := hr_lt.trans_le (min_le_left _ _)
    have hr2 : (ρ n).rOut < δ' := hr_lt.trans_le (min_le_right _ _)
    rw [mem_periodicSlab]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [WithLp.ofLp_sub, Prod.fst_sub]
      linarith [(abs_le.1 hy1).2, ht.1]
    · simp only [WithLp.ofLp_sub, Prod.fst_sub]
      linarith [(abs_le.1 hy1).1, ht.2]
    · simp only [WithLp.ofLp_sub, Prod.snd_sub]
      linarith [(abs_le.1 hy2).2, hx.1]
    · simp only [WithLp.ofLp_sub, Prod.snd_sub]
      linarith [(abs_le.1 hy2).1, hx.2]
  have hd_ind {g gd : ℝ → AddCircle L → ℝ} {dir : WithLp 2 (ℝ × ℝ)}
      (h : TauCeti.HasWeakLineDerivOn volume (periodicSlab L T)
        (spacetimeCover g) (spacetimeCover gd) dir) :
      TauCeti.HasWeakLineDerivOn volume (periodicSlab L T)
        (S.indicator (spacetimeCover g)) (S.indicator (spacetimeCover gd)) dir :=
    (h.congr_ae ((ae_restrict_iff' hSm).2 (.of_forall fun _ hw ↦ (Set.indicator_of_mem hw _).symm)))
      |>.congr_ae_deriv
        ((ae_restrict_iff' hSm).2 (.of_forall fun _ hw ↦ (Set.indicator_of_mem hw _).symm))
  have hderiv_t {F Ft : WithLp 2 (ℝ × ℝ) → ℝ} (hF : MemLp F 1 volume)
      (h : TauCeti.HasWeakLineDerivOn volume (periodicSlab L T) F Ft timeDir)
      (x : ℝ) (hx : x ∈ Icc c d) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun τ ↦ conv n F (WithLp.toLp 2 (τ, x)))
        (conv n Ft (WithLp.toLp 2 (t, x))) t := by
    have hline := h.hasLineDerivAt_convolution_right (hF.locallyIntegrable le_rfl)
      ((ρ n).normed volume) (ρ n).contDiff_normed (ρ n).hasCompactSupport_normed
      (WithLp.toLp 2 (t, x)) (hball_in t (Ioo_subset_Icc_self ht) x hx)
    have h1 : (fun s : ℝ ↦ conv n F (WithLp.toLp 2 (t, x) + s • timeDir)) =
        fun s : ℝ ↦ conv n F (WithLp.toLp 2 (t + s, x)) := by
      ext s; congr 1; apply WithLp.ofLp_injective 2; ext <;> simp [timeDir_def]
    rw [HasLineDerivAt, h1] at hline
    have hsub : HasDerivAt (fun τ : ℝ ↦ τ - t) 1 t := (hasDerivAt_id t).sub_const t
    have hline' : HasDerivAt (fun s ↦ conv n F (WithLp.toLp 2 (t + s, x)))
        (conv n Ft (WithLp.toLp 2 (t, x))) ((fun τ : ℝ ↦ τ - t) t) := by
      simpa only [sub_self] using hline
    simpa [Function.comp_def, add_sub_cancel] using
      HasDerivAt.comp (h := fun τ : ℝ ↦ τ - t) t hline' hsub
  have hderiv_x (t : ℝ) (ht : t ∈ Icc a b) (x : ℝ) (hx : x ∈ Ioo c d) :
      HasDerivAt (fun ξ ↦ conv n V (WithLp.toLp 2 (t, ξ)))
        (conv n Vx (WithLp.toLp 2 (t, x))) x := by
    have hline := (hd_ind (hasPeriodicWeakSpaceDeriv_iff.1 hd_x)).hasLineDerivAt_convolution_right
      (hV1.locallyIntegrable le_rfl) ((ρ n).normed volume) (ρ n).contDiff_normed
      (ρ n).hasCompactSupport_normed (WithLp.toLp 2 (t, x))
      (hball_in t ht x (Ioo_subset_Icc_self hx))
    have h1 : (fun s : ℝ ↦ conv n V (WithLp.toLp 2 (t, x) + s • spaceDir)) =
        fun s : ℝ ↦ conv n V (WithLp.toLp 2 (t, x + s)) := by
      ext s; congr 1; apply WithLp.ofLp_injective 2; ext <;> simp [spaceDir_def]
    rw [HasLineDerivAt, h1] at hline
    have hsub : HasDerivAt (fun ξ : ℝ ↦ ξ - x) 1 x := (hasDerivAt_id x).sub_const x
    have hline' : HasDerivAt (fun s ↦ conv n V (WithLp.toLp 2 (t, x + s)))
        (conv n Vx (WithLp.toLp 2 (t, x))) ((fun ξ : ℝ ↦ ξ - x) x) := by
      simpa only [sub_self] using hline
    simpa [Function.comp_def, add_sub_cancel] using
      HasDerivAt.comp (h := fun ξ : ℝ ↦ ξ - x) x hline' hsub
  have hz_eq : WithLp.toLp 2 (t₀, x₀) = z := (WithLp.ofLp_injective 2) (by ext <;> rfl)
  rw [← hz_eq, Real.norm_eq_abs]
  have hx_bound : |conv n V (WithLp.toLp 2 (t₀, x₀))| ≤
      (d - c)⁻¹ * (∫ y in Ioo c d, |conv n V (WithLp.toLp 2 (t₀, y))|) +
        ∫ ξ in Ioo c d, |conv n Vx (WithLp.toLp 2 (t₀, ξ))| :=
    abs_le_inv_mul_integral_add_integral_of_hasDerivAt hcd hx₀
      (((hconv_cont n hV1).comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
        (continuous_const.prodMk continuous_id))).continuousOn)
      (((hconv_cont n hVx1).comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
        (continuous_const.prodMk continuous_id))).continuousOn)
      (hderiv_x t₀ ht₀)
  have ht_bound_y {F Ft : WithLp 2 (ℝ × ℝ) → ℝ} (hF : MemLp F 1 volume) (hFt : MemLp Ft 1 volume)
      (hdF : TauCeti.HasWeakLineDerivOn volume (periodicSlab L T) F Ft timeDir)
      (y : ℝ) (hy : y ∈ Ioo c d) :
      |conv n F (WithLp.toLp 2 (t₀, y))| ≤
        (2 / T) * (∫ τ in Ioo a b, |conv n F (WithLp.toLp 2 (τ, y))|) +
          ∫ τ in Ioo a b, |conv n Ft (WithLp.toLp 2 (τ, y))| := by
    have hb1 := abs_le_inv_mul_integral_add_integral_of_hasDerivAt hab ht₀
      (((hconv_cont n hF).comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
        (continuous_id.prodMk continuous_const))).continuousOn)
      (((hconv_cont n hFt).comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
        (continuous_id.prodMk continuous_const))).continuousOn)
      (hderiv_t hF hdF y (Ioo_subset_Icc_self hy))
    have hinv_le : (b - a)⁻¹ ≤ 2 / T := by
      rw [← one_div, div_le_div_iff₀ (sub_pos.2 hab) hT]; linarith
    have hint_nn : 0 ≤ ∫ τ in Ioo a b, |conv n F (WithLp.toLp 2 (τ, y))| :=
      setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
    exact hb1.trans (add_le_add_left (mul_le_mul_of_nonneg_right hinv_le hint_nn) _)
  have hrect_le {F : WithLp 2 (ℝ × ℝ) → ℝ} (hF : MemLp F 1 volume) :
      (∫ y in Ioo c d, ∫ τ in Ioo a b, |conv n F (WithLp.toLp 2 (τ, y))|) ≤
        (eLpNorm F 1 volume).toReal := by
    have hintF : Integrable (fun w ↦ |conv n F w|) volume := by
      simpa only [Real.norm_eq_abs] using (hconv_L1 n hF).1.norm
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ |conv n F (WithLp.toLp 2 p)|)
        (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (WithLp.volume_preserving_toLp ℝ ℝ).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding |>.2 hintF
    have hres_int : Integrable (fun p : ℝ × ℝ ↦ |conv n F (WithLp.toLp 2 p)|)
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) :=
      hprod_int.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
    rw [← integral_prod_symm _ hres_int]
    calc (∫ p, |conv n F (WithLp.toLp 2 p)|
          ∂(volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d)))
        ≤ ∫ p, |conv n F (WithLp.toLp 2 p)| ∂volume.prod volume :=
          integral_mono_measure (Measure.prod_mono Measure.restrict_le_self
            Measure.restrict_le_self) (.of_forall fun _ ↦ abs_nonneg _) hprod_int
      _ = ∫ w, |conv n F w| := by
          rw [← Measure.volume_eq_prod]
          exact (WithLp.volume_preserving_toLp ℝ ℝ).integral_comp
            (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding (fun w ↦ |conv n F w|)
      _ ≤ (eLpNorm F 1 volume).toReal := (hconv_L1 n hF).2
  have hslice_int {F : WithLp 2 (ℝ × ℝ) → ℝ} (hF : MemLp F 1 volume) :
      IntegrableOn (fun y ↦ ∫ τ in Ioo a b, |conv n F (WithLp.toLp 2 (τ, y))|) (Ioo c d)
        volume := by
    have hintF : Integrable (fun w ↦ |conv n F w|) volume := by
      simpa only [Real.norm_eq_abs] using (hconv_L1 n hF).1.norm
    have hp : Integrable (fun p : ℝ × ℝ ↦ |conv n F (WithLp.toLp 2 p)|) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (WithLp.volume_preserving_toLp ℝ ℝ).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurableEmbedding |>.2 hintF
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦ |conv n F (WithLp.toLp 2 p)|)
        ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo c d))) :=
      hp.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
    exact hprod_int.integral_prod_right
  have hint_y : (∫ y in Ioo c d, |conv n V (WithLp.toLp 2 (t₀, y))|) ≤
      (2 / T) * (eLpNorm V 1 volume).toReal + (eLpNorm Vt 1 volume).toReal := by
    have hmono := setIntegral_mono_on
      (f := fun y ↦ |conv n V (WithLp.toLp 2 (t₀, y))|)
      (g := fun y ↦ (2 / T) * (∫ τ in Ioo a b, |conv n V (WithLp.toLp 2 (τ, y))|) +
        ∫ τ in Ioo a b, |conv n Vt (WithLp.toLp 2 (τ, y))|)
      ((((hconv_cont n hV1).comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
        (continuous_const.prodMk continuous_id))).abs.continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      (((hslice_int hV1).const_mul (2 / T)).add (hslice_int hVt1))
      measurableSet_Ioo fun y hy ↦
        ht_bound_y hV1 hVt1 (hd_ind (hasPeriodicWeakTimeDeriv_iff.1 hd_t)) y hy
    rw [integral_add ((hslice_int hV1).const_mul (2 / T)) (hslice_int hVt1),
      integral_const_mul] at hmono
    exact hmono.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hrect_le hV1) (by positivity)) (hrect_le hVt1))
  have hint_ξ : (∫ ξ in Ioo c d, |conv n Vx (WithLp.toLp 2 (t₀, ξ))|) ≤
      (2 / T) * (eLpNorm Vx 1 volume).toReal + (eLpNorm Vtx 1 volume).toReal := by
    have hmono := setIntegral_mono_on
      (f := fun ξ ↦ |conv n Vx (WithLp.toLp 2 (t₀, ξ))|)
      (g := fun ξ ↦ (2 / T) * (∫ τ in Ioo a b, |conv n Vx (WithLp.toLp 2 (τ, ξ))|) +
        ∫ τ in Ioo a b, |conv n Vtx (WithLp.toLp 2 (τ, ξ))|)
      ((((hconv_cont n hVx1).comp ((WithLp.prod_continuous_toLp 2 ℝ ℝ).comp
        (continuous_const.prodMk continuous_id))).abs.continuousOn).integrableOn_Icc.mono_set
        Ioo_subset_Icc_self)
      (((hslice_int hVx1).const_mul (2 / T)).add (hslice_int hVtx1))
      measurableSet_Ioo fun ξ hξ ↦
        ht_bound_y hVx1 hVtx1 (hd_ind (hasPeriodicWeakTimeDeriv_iff.1 hd_xt)) ξ hξ
    rw [integral_add ((hslice_int hVx1).const_mul (2 / T)) (hslice_int hVtx1),
      integral_const_mul] at hmono
    exact hmono.trans (add_le_add
      (mul_le_mul_of_nonneg_left (hrect_le hVx1) (by positivity)) (hrect_le hVtx1))
  have hinv_dc : (d - c)⁻¹ ≤ L⁻¹ := inv_anti₀ hL.out hdc_ge
  have hint_y_nn : 0 ≤ ∫ y in Ioo c d, |conv n V (WithLp.toLp 2 (t₀, y))| :=
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _
  calc |conv n V (WithLp.toLp 2 (t₀, x₀))|
      ≤ (d - c)⁻¹ * (∫ y in Ioo c d, |conv n V (WithLp.toLp 2 (t₀, y))|) +
          ∫ ξ in Ioo c d, |conv n Vx (WithLp.toLp 2 (t₀, ξ))| := hx_bound
    _ ≤ L⁻¹ * ((2 / T) * (eLpNorm V 1 volume).toReal + (eLpNorm Vt 1 volume).toReal) +
          ((2 / T) * (eLpNorm Vx 1 volume).toReal + (eLpNorm Vtx 1 volume).toReal) :=
        add_le_add ((mul_le_mul_of_nonneg_right hinv_dc hint_y_nn).trans
          (mul_le_mul_of_nonneg_left hint_y (inv_nonneg.2 hL.out.le))) hint_ξ
    _ = M := by
        dsimp only [M]
        field_simp [hL.out.ne', hT.ne']
        ring

/-- For `u ∈ H^4((0, T) × AddCircle L)` (`0 < T`), every weak partial derivative
`weakPartial L T 2 4 α β u` of order `α + β ≤ 2` belongs to `L^∞((0, T) × AddCircle L)`. -/
theorem MemPeriodicWkp.memLp_top_weakPartial_of_four {L T : ℝ} [Fact (0 < L)]
    {α β : ℕ} {u : ℝ → AddCircle L → ℝ} (hT : 0 < T) (hu : MemPeriodicWkp L T 2 4 u)
    (hαβ : α + β ≤ 2) :
    MemLp (Function.uncurry (weakPartial L T 2 4 α β u)) ⊤
      ((volume.restrict (Ioo 0 T)).prod volume) :=
  memLp_top_of_hasPeriodicWeakTimeSpaceDeriv hT
    (hu.memLp_weakPartial (by omega))
    (hu.memLp_weakPartial (by omega))
    (hu.memLp_weakPartial (by omega))
    (hu.memLp_weakPartial (by omega))
    (hu.hasPeriodicWeakTimeDeriv_weakPartial (by omega))
    (hu.hasPeriodicWeakSpaceDeriv_weakPartial (by omega))
    (hu.hasPeriodicWeakSpaceDeriv_weakPartial (by omega))

/-- For `u ∈ W^{m,∞}((0, T) × AddCircle L)`, every weak partial derivative
`weakPartial L T ⊤ m α β u` of order `α + β ≤ m` belongs to `L^∞((0, T) × AddCircle L)`. -/
theorem MemPeriodicWkp.memLp_top_weakPartial {L T : ℝ} [Fact (0 < L)]
    {m α β : ℕ} {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ m u) (hαβ : α + β ≤ m) :
    MemLp (Function.uncurry (weakPartial L T ⊤ m α β u)) ⊤
      ((volume.restrict (Ioo 0 T)).prod volume) :=
  hu.memLp_weakPartial hαβ

/-- For `u ∈ W^{m,∞}((0, T) × AddCircle L)`, every weak partial derivative
`weakPartial L T ⊤ m α β u` of order `α + β ≤ m` also belongs to `L^2((0, T) × AddCircle L)`. -/
theorem MemPeriodicWkp.memLp_two_of_top_weakPartial {L T : ℝ} [Fact (0 < L)]
    {m α β : ℕ} {u : ℝ → AddCircle L → ℝ} (hu : MemPeriodicWkp L T ⊤ m u) (hαβ : α + β ≤ m) :
    MemLp (Function.uncurry (weakPartial L T ⊤ m α β u)) 2
      ((volume.restrict (Ioo 0 T)).prod volume) :=
  hu.memLp_two_weakPartial le_top hαβ

end Papers.arxiv_2508_04112

end
