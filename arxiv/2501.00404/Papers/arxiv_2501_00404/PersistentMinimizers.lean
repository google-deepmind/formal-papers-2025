module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Raphael Hauser, Yang Liu,
   Karl Welzel, Wenqi Zhu, "Efficient Implementation of Third-Order Tensor Methods with Adaptive
   Regularization for Unconstrained Optimization", arXiv:2501.00404 (v3),
   https://arxiv.org/abs/2501.00404, DOI: https://doi.org/10.1007/s12532-026-00313-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00404.Models
public import Mathlib.Data.List.TFAE

import Mathlib.Order.Zorn
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Persistent and Transient Model Minimizers

Formalizes Section 4.2 (`arXiv:2501.00404v3`) on regularized minimizers, minimizer curves,
Zorn's-lemma maximal extensions, persistent/transient classification, and the local
characterization of persistent minimizer curves.

## Main declarations

- `IsPosRegMinimizer`, `IsRegMinimizer`: regularized minimizers for $\sigma > 0$ (literal
  Definition 4.2 wording) and $\sigma \ge 0$ (consistent with $I \subset \mathbb{R}_{\ge 0}$).
- `MinimizerCurve`, `MinimizerCurve.Extends`, `MinimizerCurve.IsMaximal`: continuous branches of
  local minimizers of `regModel t p σ` on intervals $I \subseteq [0, \infty)$.
- `exists_maximal_minimizerCurve_extending`, `exists_maximal_minimizerCurve_of_isRegMinimizer`:
  every minimizer curve (and every regularized minimizer) extends to a maximal minimizer curve.
- `def1_pos_strict_vs_nonneg_counterexample`: quadratic witness showing that under the strict
  $\sigma > 0$ definition, a minimizer curve on $[0, \infty)$ can contain points at $\sigma = 0$
  that are not `IsPosRegMinimizer`s.
- `MinimizerCurve.IsCPersistent`, `MinimizerCurve.IsPersistent`,
  `MinimizerCurve.IsZeroPersistent`, `MinimizerCurve.IsTransient`, `MinimizerCurve.IsBounded`,
  `IsPersistentRegMinimizer`, `IsTransientRegMinimizer`: persistence and boundedness definitions
  (Definition 4.4).
- `persistent_minimizers_local`, `persistent_minimizers_local_of_taylorPoly`,
  `persistent_minimizers_local_gradient`: equivalence of persistence, convergence to `0`, and
  zero infimal step norm (Theorem 4.5).

## Source correspondence

- `ARp.tex`: Definition 4.2, Definition 4.3, Definition 4.4 (Persistent/transient minimizers),
  Theorem 4.5 (local characterization of persistent minimizer curves).
- `appendix.tex`: Appendix B.1 (Proof of Theorem 4.5).
-/

public section

open Filter Set Topology
open scoped Gradient

namespace Papers.arxiv_2501_00404

section RegularizedMinimizerDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A point `s` is a strictly-positive-parameter regularized minimizer of `t` at order `p` if it
is a local minimizer of `regModel t p σ` for some `σ > 0` (literal wording of Definition 4.2). -/
def IsPosRegMinimizer (t : E → ℝ) (p : ℕ) (s : E) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ IsLocalMin (regModel t p σ) s

lemma isPosRegMinimizer_def (t : E → ℝ) (p : ℕ) (s : E) :
    IsPosRegMinimizer t p s = (∃ σ : ℝ, 0 < σ ∧ IsLocalMin (regModel t p σ) s) := by
  rw [IsPosRegMinimizer]

@[simp, grind =]
lemma isPosRegMinimizer_iff (t : E → ℝ) (p : ℕ) (s : E) :
    IsPosRegMinimizer t p s ↔ ∃ σ : ℝ, 0 < σ ∧ IsLocalMin (regModel t p σ) s := by
  rw [isPosRegMinimizer_def]

/-- A point `s` is a regularized minimizer of `t` at order `p` if it is a local minimizer of
`regModel t p σ` for some `σ ≥ 0` (matching $I \subset \mathbb{R}_{\ge 0}$ in Definition 4.3
and Theorem 4.6). -/
def IsRegMinimizer (t : E → ℝ) (p : ℕ) (s : E) : Prop :=
  ∃ σ : ℝ, 0 ≤ σ ∧ IsLocalMin (regModel t p σ) s

lemma isRegMinimizer_def (t : E → ℝ) (p : ℕ) (s : E) :
    IsRegMinimizer t p s = (∃ σ : ℝ, 0 ≤ σ ∧ IsLocalMin (regModel t p σ) s) := by
  rw [IsRegMinimizer]

@[simp, grind =]
lemma isRegMinimizer_iff (t : E → ℝ) (p : ℕ) (s : E) :
    IsRegMinimizer t p s ↔ ∃ σ : ℝ, 0 ≤ σ ∧ IsLocalMin (regModel t p σ) s := by
  rw [isRegMinimizer_def]

lemma IsPosRegMinimizer.isRegMinimizer {t : E → ℝ} {p : ℕ} {s : E}
    (h : IsPosRegMinimizer t p s) : IsRegMinimizer t p s := by
  rcases h with ⟨σ, hσ, hmin⟩
  exact ⟨σ, hσ.le, hmin⟩

/-- A minimizer curve of `t` at order `p` is a continuous map `γ.curve` on a nonempty interval
`γ.domain ⊆ [0, ∞)` such that `γ.curve σ` is a local minimizer of `regModel t p σ` for every
`σ ∈ γ.domain` (Definition 4.3). -/
structure MinimizerCurve (t : E → ℝ) (p : ℕ) where
  /-- The interval domain of regularization parameters `σ ≥ 0`. -/
  domain : Set ℝ
  /-- The curve mapping `σ` to a local minimizer of `regModel t p σ`. -/
  curve : ℝ → E
  /-- The parameter domain is nonempty. -/
  nonempty : domain.Nonempty
  /-- Every parameter in the domain is nonnegative. -/
  subset_nonneg : domain ⊆ Set.Ici 0
  /-- The domain is an interval (`OrdConnected`). -/
  ordConnected : domain.OrdConnected
  /-- The curve is continuous on its domain. -/
  continuousOn : ContinuousOn curve domain
  /-- At each parameter `σ ∈ domain`, `curve σ` is a local minimizer of `regModel t p σ`. -/
  isLocalMin : ∀ σ ∈ domain, IsLocalMin (regModel t p σ) (curve σ)

/-- Extension relation between minimizer curves: `γ₂` extends `γ₁` if `γ₁.domain ⊆ γ₂.domain`
and `γ₂.curve` agrees with `γ₁.curve` on `γ₁.domain`. -/
def MinimizerCurve.Extends {t : E → ℝ} {p : ℕ} (γ₁ γ₂ : MinimizerCurve t p) : Prop :=
  γ₁.domain ⊆ γ₂.domain ∧ ∀ σ ∈ γ₁.domain, γ₂.curve σ = γ₁.curve σ

lemma MinimizerCurve.extends_def {t : E → ℝ} {p : ℕ} (γ₁ γ₂ : MinimizerCurve t p) :
    γ₁.Extends γ₂ = (γ₁.domain ⊆ γ₂.domain ∧ ∀ σ ∈ γ₁.domain, γ₂.curve σ = γ₁.curve σ) := by
  rw [MinimizerCurve.Extends]

@[simp, grind =]
lemma MinimizerCurve.extends_iff {t : E → ℝ} {p : ℕ} (γ₁ γ₂ : MinimizerCurve t p) :
    γ₁.Extends γ₂ ↔ γ₁.domain ⊆ γ₂.domain ∧ ∀ σ ∈ γ₁.domain, γ₂.curve σ = γ₁.curve σ := by
  rw [MinimizerCurve.extends_def]

lemma MinimizerCurve.Extends.refl {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.Extends γ :=
  ⟨Subset.rfl, fun _ _ ↦ rfl⟩

lemma MinimizerCurve.Extends.trans {t : E → ℝ} {p : ℕ} {γ₁ γ₂ γ₃ : MinimizerCurve t p}
    (h₁₂ : γ₁.Extends γ₂) (h₂₃ : γ₂.Extends γ₃) : γ₁.Extends γ₃ :=
  ⟨h₁₂.1.trans h₂₃.1, fun σ hσ ↦ (h₂₃.2 σ (h₁₂.1 hσ)).trans (h₁₂.2 σ hσ)⟩

/-- A minimizer curve `γ` is maximal if it cannot be extended to any minimizer curve on a
strictly larger interval (Definition 4.3). -/
def MinimizerCurve.IsMaximal {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) : Prop :=
  ∀ γ' : MinimizerCurve t p, γ.Extends γ' → γ'.domain = γ.domain

lemma MinimizerCurve.isMaximal_def {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.IsMaximal = (∀ γ' : MinimizerCurve t p, γ.Extends γ' → γ'.domain = γ.domain) := by
  rw [MinimizerCurve.IsMaximal]

@[simp, grind =]
lemma MinimizerCurve.isMaximal_iff {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.IsMaximal ↔ ∀ γ' : MinimizerCurve t p, γ.Extends γ' → γ'.domain = γ.domain := by
  rw [MinimizerCurve.isMaximal_def]

lemma MinimizerCurve.IsMaximal.eq_domain_of_extends {t : E → ℝ} {p : ℕ}
    {γ γ' : MinimizerCurve t p} (hmax : γ.IsMaximal) (hext : γ.Extends γ') :
    γ'.domain = γ.domain :=
  hmax γ' hext

end RegularizedMinimizerDefs

section MaximalExtension

variable {E : Type*} [NormedAddCommGroup E]

private lemma exists_chainUnion_upperBound {t : E → ℝ} {p : ℕ} {γ₀ : MinimizerCurve t p}
    (c : Set { γ : MinimizerCurve t p // γ₀.Extends γ })
    (hc_chain : IsChain (fun a b ↦ a.1.Extends b.1) c)
    (hc_ne : c.Nonempty) :
    ∃ ub : { γ : MinimizerCurve t p // γ₀.Extends γ }, ∀ a ∈ c, a.1.Extends ub.1 := by
  classical
  have hcomp : ∀ a ∈ c, ∀ b ∈ c, a.1.Extends b.1 ∨ b.1.Extends a.1 := by
    intro a ha b hb
    rcases eq_or_ne a b with rfl | hne
    · exact Or.inl (MinimizerCurve.Extends.refl a.1)
    · exact hc_chain ha hb hne
  let I : Set ℝ := ⋃ a ∈ c, a.1.domain
  let ψ : ℝ → E := fun σ ↦
    if h : ∃ a ∈ c, σ ∈ a.1.domain then h.choose.1.curve σ else 0
  have hψ_eq : ∀ a ∈ c, ∀ σ ∈ a.1.domain, ψ σ = a.1.curve σ := by
    intro a ha σ hσ
    change (if h : ∃ a' ∈ c, σ ∈ a'.1.domain then h.choose.1.curve σ else 0) = a.1.curve σ
    split_ifs with hex
    · rcases hcomp a ha hex.choose hex.choose_spec.1 with hle | hge
      · exact hle.2 σ hσ
      · exact (hge.2 σ hex.choose_spec.2).symm
    · exact absurd ⟨a, ha, hσ⟩ hex
  have hI_ne : I.Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hc_ne
    obtain ⟨σ₀, hσ₀⟩ := a₀.1.nonempty
    exact ⟨σ₀, mem_biUnion ha₀ hσ₀⟩
  have hI_nonneg : I ⊆ Set.Ici 0 := by
    intro σ hσ
    rcases mem_iUnion₂.mp hσ with ⟨a, _, haσ⟩
    exact a.1.subset_nonneg haσ
  have hI_ord : I.OrdConnected := by
    refine ⟨fun x hx y hy z hz ↦ ?_⟩
    rcases mem_iUnion₂.mp hx with ⟨a, ha, hax⟩
    rcases mem_iUnion₂.mp hy with ⟨b, hb, hby⟩
    rcases hcomp a ha b hb with hab | hba
    · exact mem_biUnion hb (b.1.ordConnected.out (hab.1 hax) hby hz)
    · exact mem_biUnion ha (a.1.ordConnected.out hax (hba.1 hby) hz)
  have hI_cont : ContinuousOn ψ I := by
    intro σ hσ
    rcases mem_iUnion₂.mp hσ with ⟨a₀, ha₀, hσ₀⟩
    obtain ⟨aL, haL, x, hxL, U_L, hU_L, hLU⟩ :
        ∃ aL ∈ c, ∃ x ∈ aL.1.domain, ∃ U_L ∈ 𝓝 σ, ∀ z ∈ I ∩ U_L, x ≤ z := by
      by_cases hL : ∃ x ∈ I, x < σ
      · rcases hL with ⟨x, hxI, hxσ⟩
        rcases mem_iUnion₂.mp hxI with ⟨aL, haL, hxL⟩
        exact ⟨aL, haL, x, hxL, Set.Ioi x, Ioi_mem_nhds hxσ, fun _ hz ↦ hz.2.le⟩
      · refine ⟨a₀, ha₀, σ, hσ₀, Set.univ, Filter.univ_mem, fun z hz ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        exact hL ⟨z, hz.1, hlt⟩
    obtain ⟨aR, haR, y, hyR, U_R, hU_R, hRU⟩ :
        ∃ aR ∈ c, ∃ y ∈ aR.1.domain, ∃ U_R ∈ 𝓝 σ, ∀ z ∈ I ∩ U_R, z ≤ y := by
      by_cases hR : ∃ y ∈ I, σ < y
      · rcases hR with ⟨y, hyI, hσy⟩
        rcases mem_iUnion₂.mp hyI with ⟨aR, haR, hyR⟩
        exact ⟨aR, haR, y, hyR, Set.Iio y, Iio_mem_nhds hσy, fun _ hz ↦ hz.2.le⟩
      · refine ⟨a₀, ha₀, σ, hσ₀, Set.univ, Filter.univ_mem, fun z hz ↦ ?_⟩
        by_contra hgt
        push Not at hgt
        exact hR ⟨z, hz.1, hgt⟩
    obtain ⟨a₁, ha₁, h₀₁, hL₁⟩ :
        ∃ a₁ ∈ c, a₀.1.Extends a₁.1 ∧ aL.1.Extends a₁.1 := by
      rcases hcomp a₀ ha₀ aL haL with h | h
      · exact ⟨aL, haL, h, MinimizerCurve.Extends.refl _⟩
      · exact ⟨a₀, ha₀, MinimizerCurve.Extends.refl _, h⟩
    obtain ⟨a, ha, h₁a, hRa⟩ :
        ∃ a ∈ c, a₁.1.Extends a.1 ∧ aR.1.Extends a.1 := by
      rcases hcomp a₁ ha₁ aR haR with h | h
      · exact ⟨aR, haR, h, MinimizerCurve.Extends.refl _⟩
      · exact ⟨a₁, ha₁, MinimizerCurve.Extends.refl _, h⟩
    have hσa : σ ∈ a.1.domain := h₁a.1 (h₀₁.1 hσ₀)
    have hxa : x ∈ a.1.domain := h₁a.1 (hL₁.1 hxL)
    have hya : y ∈ a.1.domain := hRa.1 hyR
    have hsub : I ∩ (U_L ∩ U_R) ⊆ a.1.domain := fun z hz ↦
      a.1.ordConnected.out hxa hya ⟨hLU z ⟨hz.1, hz.2.1⟩, hRU z ⟨hz.1, hz.2.2⟩⟩
    have hcongr : EqOn ψ a.1.curve (I ∩ (U_L ∩ U_R)) := fun z hz ↦ hψ_eq a ha z (hsub hz)
    have hcont_ψ : ContinuousWithinAt ψ (I ∩ (U_L ∩ U_R)) σ :=
      ((a.1.continuousOn σ hσa).mono hsub).congr hcongr (hψ_eq a ha σ hσa)
    exact (continuousWithinAt_inter' (nhdsWithin_le_nhds (Filter.inter_mem hU_L hU_R))).mp hcont_ψ
  have hI_min : ∀ σ ∈ I, IsLocalMin (regModel t p σ) (ψ σ) := by
    intro σ hσ
    rcases mem_iUnion₂.mp hσ with ⟨a, ha, haσ⟩
    rw [hψ_eq a ha σ haσ]
    exact a.1.isLocalMin σ haσ
  let ubCurve : MinimizerCurve t p :=
    { domain := I
      curve := ψ
      nonempty := hI_ne
      subset_nonneg := hI_nonneg
      ordConnected := hI_ord
      continuousOn := hI_cont
      isLocalMin := hI_min }
  have hub_ext : ∀ a ∈ c, a.1.Extends ubCurve := by
    intro a ha
    exact ⟨subset_biUnion_of_mem (u := fun x : { γ : MinimizerCurve t p // γ₀.Extends γ } ↦
      x.1.domain) ha, fun σ hσ ↦ hψ_eq a ha σ hσ⟩
  obtain ⟨a₀, ha₀⟩ := hc_ne
  exact ⟨⟨ubCurve, a₀.2.trans (hub_ext a₀ ha₀)⟩, hub_ext⟩

/-- Every minimizer curve extends to a maximal minimizer curve (Definition 4.3, via Zorn's
lemma). -/
theorem exists_maximal_minimizerCurve_extending {t : E → ℝ} {p : ℕ}
    (γ : MinimizerCurve t p) :
    ∃ γMax : MinimizerCurve t p, γ.Extends γMax ∧ γMax.IsMaximal := by
  let S := { γ' : MinimizerCurve t p // γ.Extends γ' }
  have : Nonempty S := ⟨⟨γ, MinimizerCurve.Extends.refl γ⟩⟩
  have hchain : ∀ c : Set S, IsChain (fun a b ↦ a.1.Extends b.1) c → c.Nonempty →
      ∃ ub : S, ∀ a ∈ c, a.1.Extends ub.1 :=
    fun c hc_chain hc_ne ↦ exists_chainUnion_upperBound c hc_chain hc_ne
  obtain ⟨⟨γMax, hγMax_ext⟩, hmax⟩ := exists_maximal_of_nonempty_chains_bounded hchain
    (fun {a b c} hab hbc ↦ hab.trans hbc)
  refine ⟨γMax, hγMax_ext, fun γ' hExt ↦ ?_⟩
  have hback : γ'.Extends γMax := hmax ⟨γ', hγMax_ext.trans hExt⟩ hExt
  exact subset_antisymm hback.1 hExt.1

/-- The image of any minimizer curve of `t` is contained in the set of regularized minimizers
`IsRegMinimizer t p` (`ARp.tex` line 694, under the `σ ≥ 0` definition). -/
theorem image_subset_isRegMinimizer {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    ∀ σ ∈ γ.domain, IsRegMinimizer t p (γ.curve σ) :=
  fun σ hσ ↦ ⟨σ, γ.subset_nonneg hσ, γ.isLocalMin σ hσ⟩

/-- Every regularized minimizer of `t` lies on a maximal minimizer curve of `t`
(`ARp.tex` line 694). -/
theorem exists_maximal_minimizerCurve_of_isRegMinimizer {t : E → ℝ} {p : ℕ} {s : E}
    (hs : IsRegMinimizer t p s) :
    ∃ γ : MinimizerCurve t p, γ.IsMaximal ∧ ∃ σ ∈ γ.domain, γ.curve σ = s := by
  rcases hs with ⟨σ₀, hσ₀, hmin⟩
  let γ₀ : MinimizerCurve t p :=
    { domain := {σ₀}
      curve := fun _ ↦ s
      nonempty := singleton_nonempty σ₀
      subset_nonneg := singleton_subset_iff.mpr hσ₀
      ordConnected := ordConnected_singleton
      continuousOn := continuous_const.continuousOn
      isLocalMin := fun σ hσ ↦ by rw [mem_singleton_iff.mp hσ]; exact hmin }
  obtain ⟨γMax, hExt, hMax⟩ := exists_maximal_minimizerCurve_extending γ₀
  exact ⟨γMax, hMax, σ₀, hExt.1 (mem_singleton σ₀), hExt.2 σ₀ (mem_singleton σ₀)⟩

/-- Counterexample showing why Definition 4.2 (`σ > 0`, `IsPosRegMinimizer`) conflicts with
`ARp.tex` line 694 when `I ⊆ [0, ∞)` includes `σ = 0`: for `t(s) = (1/2) s^2 - s` and `p = 2`,
the explicit minimizer curve `σ ↦ 2 / (1 + √(1 + 4σ))` on `[0, ∞)` passes through `s = 1` at
`σ = 0`, yet `1` is not an `IsPosRegMinimizer`. -/
theorem def1_pos_strict_vs_nonneg_counterexample :
    let t : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * s ^ 2 - s
    ∃ γ : MinimizerCurve t 2,
      γ.domain = Set.Ici 0 ∧ γ.curve 0 = 1 ∧
        IsRegMinimizer t 2 1 ∧ ¬ IsPosRegMinimizer t 2 1 := by
  intro t
  let ψ : ℝ → ℝ := fun σ ↦ 2 / (1 + Real.sqrt (1 + 4 * σ))
  have hden_pos : ∀ σ : ℝ, 0 ≤ σ → 0 < 1 + Real.sqrt (1 + 4 * σ) := by
    intro σ hσ
    have hsqrt : 0 ≤ Real.sqrt (1 + 4 * σ) := Real.sqrt_nonneg _
    linarith
  have hcont : ContinuousOn ψ (Set.Ici 0) := by
    refine ContinuousOn.div continuousOn_const ?_ (fun σ hσ ↦ (hden_pos σ hσ).ne')
    refine continuousOn_const.add ?_
    have hc : Continuous fun σ : ℝ ↦ Real.sqrt (1 + 4 * σ) :=
      Real.continuous_sqrt.comp (by fun_prop : Continuous fun σ : ℝ ↦ 1 + 4 * σ)
    exact hc.continuousOn
  have hmin : ∀ σ ∈ Set.Ici (0 : ℝ), IsLocalMin (regModel t 2 σ) (ψ σ) := by
    intro σ hσ
    have hσ0 : 0 ≤ σ := hσ
    let u := Real.sqrt (1 + 4 * σ)
    let s₀ := ψ σ
    have hu_sq : u ^ 2 = 1 + 4 * σ := Real.sq_sqrt (by linarith)
    have hden : 0 < 1 + u := hden_pos σ hσ0
    have hs₀_pos : 0 < s₀ := div_pos (by norm_num) hden
    have hquad : σ * s₀ ^ 2 + s₀ - 1 = 0 := by
      have hden_ne : 1 + u ≠ 0 := hden.ne'
      change σ * (2 / (1 + u)) ^ 2 + 2 / (1 + u) - 1 = 0
      field_simp [hden_ne]
      linear_combination -hu_sq
    rw [IsLocalMin, IsMinFilter, Filter.eventually_iff_exists_mem]
    refine ⟨Set.Ioi 0, Ioi_mem_nhds hs₀_pos, fun s hs ↦ ?_⟩
    have hs_pos : 0 < s := hs
    change regModel t 2 σ s₀ ≤ regModel t 2 σ s
    rw [regModel_def, regModel_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs_pos, abs_of_pos hs₀_pos]
    have hdiff : ((1 / 2 : ℝ) * s ^ 2 - s + (σ / 3) * s ^ 3) -
        ((1 / 2 : ℝ) * s₀ ^ 2 - s₀ + (σ / 3) * s₀ ^ 3) =
        (s - s₀) ^ 2 * ((σ / 3) * (s + 2 * s₀) + 1 / 2) +
          (s - s₀) * (σ * s₀ ^ 2 + s₀ - 1) := by
      ring
    have hnonneg : 0 ≤ (s - s₀) ^ 2 * ((σ / 3) * (s + 2 * s₀) + 1 / 2) := by positivity
    dsimp [t]
    norm_num
    rw [hquad, mul_zero, add_zero] at hdiff
    linarith [hdiff, hnonneg]
  let γ : MinimizerCurve t 2 :=
    { domain := Set.Ici 0
      curve := ψ
      nonempty := ⟨0, le_rfl⟩
      subset_nonneg := Subset.rfl
      ordConnected := ordConnected_Ici
      continuousOn := hcont
      isLocalMin := hmin }
  have hcurve0 : γ.curve 0 = 1 := by
    dsimp [γ, ψ]
    norm_num
  refine ⟨γ, rfl, hcurve0, ?_, ?_⟩
  · exact hcurve0 ▸ image_subset_isRegMinimizer γ 0 le_rfl
  · rintro ⟨σ, hσ_pos, hmin1⟩
    have hev : (fun s : ℝ ↦ regModel t 2 σ s) =ᶠ[𝓝 (1 : ℝ)]
        (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 - s + (σ / 3) * s ^ 3) := by
      filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with s hs
      rw [regModel_def, Real.norm_eq_abs, abs_of_pos hs]
      norm_num [t]
    have hderiv_poly :
        HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2 - s + (σ / 3) * s ^ 3) σ 1 := by
      have h1 := ((hasDerivAt_pow 2 (1 : ℝ)).const_mul (1 / 2 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
      have h2 := h1.add ((hasDerivAt_pow 3 (1 : ℝ)).const_mul (σ / 3))
      convert h2 using 1
      · ext s
        simp only [Pi.add_apply, Pi.sub_apply, id_eq]
      · norm_num
    have hderiv_m : HasDerivAt (regModel t 2 σ) σ 1 := hderiv_poly.congr_of_eventuallyEq hev
    have hzero : deriv (regModel t 2 σ) 1 = 0 := hmin1.deriv_eq_zero
    rw [hderiv_m.deriv] at hzero
    linarith

end MaximalExtension

section PersistenceDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A minimizer curve `γ` is `c`-persistent if `0 ≤ c` and `(c, ∞) ⊆ γ.domain`
(Definition 4.4, item 1). -/
def MinimizerCurve.IsCPersistent {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) (c : ℝ) : Prop :=
  0 ≤ c ∧ Set.Ioi c ⊆ γ.domain

lemma MinimizerCurve.isCPersistent_def {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) (c : ℝ) :
    γ.IsCPersistent c = (0 ≤ c ∧ Set.Ioi c ⊆ γ.domain) := by
  rw [MinimizerCurve.IsCPersistent]

@[simp, grind =]
lemma MinimizerCurve.isCPersistent_iff {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) (c : ℝ) :
    γ.IsCPersistent c ↔ 0 ≤ c ∧ Set.Ioi c ⊆ γ.domain := by
  rw [MinimizerCurve.isCPersistent_def]

/-- A minimizer curve `γ` is persistent if it is `c`-persistent for some `c ≥ 0`
(Definition 4.4, item 2). -/
def MinimizerCurve.IsPersistent {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) : Prop :=
  ∃ c : ℝ, γ.IsCPersistent c

lemma MinimizerCurve.isPersistent_def {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.IsPersistent = (∃ c : ℝ, γ.IsCPersistent c) := by
  rw [MinimizerCurve.IsPersistent]

@[simp, grind =]
lemma MinimizerCurve.isPersistent_iff {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.IsPersistent ↔ ∃ c : ℝ, γ.IsCPersistent c := by
  rw [MinimizerCurve.isPersistent_def]

/-- A minimizer curve `γ` is globally (`0`-)persistent if it is `0`-persistent
(Definition 4.4, item 3). -/
def MinimizerCurve.IsZeroPersistent {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) : Prop :=
  γ.IsCPersistent 0

lemma MinimizerCurve.isZeroPersistent_def {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.IsZeroPersistent = γ.IsCPersistent 0 := by
  rw [MinimizerCurve.IsZeroPersistent]

@[simp, grind =]
lemma MinimizerCurve.isZeroPersistent_iff {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.IsZeroPersistent ↔ γ.IsCPersistent 0 := by
  rw [MinimizerCurve.isZeroPersistent_def]

lemma MinimizerCurve.IsZeroPersistent.isPersistent {t : E → ℝ} {p : ℕ}
    {γ : MinimizerCurve t p} (h : γ.IsZeroPersistent) : γ.IsPersistent :=
  ⟨0, h⟩

/-- A minimizer curve `γ` is transient if it is not persistent
(Definition 4.4, item 4). -/
def MinimizerCurve.IsTransient {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) : Prop :=
  ¬ γ.IsPersistent

lemma MinimizerCurve.isTransient_def {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.IsTransient = ¬ γ.IsPersistent := by
  rw [MinimizerCurve.IsTransient]

@[simp, grind =]
lemma MinimizerCurve.isTransient_iff {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.IsTransient ↔ ¬ γ.IsPersistent := by
  rw [MinimizerCurve.isTransient_def]

/-- A minimizer curve `γ` is bounded if `sup_{σ ∈ γ.domain} ‖γ.curve σ‖ < ∞`
(Definition 4.4, item 5). -/
def MinimizerCurve.IsBounded {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) : Prop :=
  BddAbove ((fun σ ↦ ‖γ.curve σ‖) '' γ.domain)

lemma MinimizerCurve.isBounded_def {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.IsBounded = BddAbove ((fun σ ↦ ‖γ.curve σ‖) '' γ.domain) := by
  rw [MinimizerCurve.IsBounded]

@[simp, grind =]
lemma MinimizerCurve.isBounded_iff {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    γ.IsBounded ↔ BddAbove ((fun σ ↦ ‖γ.curve σ‖) '' γ.domain) := by
  rw [MinimizerCurve.isBounded_def]

/-- A point `s` is a persistent regularized minimizer of `t` at order `p` if it lies on a
maximal persistent minimizer curve of `t` (Definition 4.4). -/
def IsPersistentRegMinimizer (t : E → ℝ) (p : ℕ) (s : E) : Prop :=
  ∃ γ : MinimizerCurve t p, γ.IsMaximal ∧ γ.IsPersistent ∧ ∃ σ ∈ γ.domain, γ.curve σ = s

lemma isPersistentRegMinimizer_def (t : E → ℝ) (p : ℕ) (s : E) :
    IsPersistentRegMinimizer t p s =
      (∃ γ : MinimizerCurve t p,
        γ.IsMaximal ∧ γ.IsPersistent ∧ ∃ σ ∈ γ.domain, γ.curve σ = s) := by
  rw [IsPersistentRegMinimizer]

@[simp, grind =]
lemma isPersistentRegMinimizer_iff (t : E → ℝ) (p : ℕ) (s : E) :
    IsPersistentRegMinimizer t p s ↔
      ∃ γ : MinimizerCurve t p, γ.IsMaximal ∧ γ.IsPersistent ∧ ∃ σ ∈ γ.domain, γ.curve σ = s := by
  rw [isPersistentRegMinimizer_def]

/-- A regularized minimizer `s` is transient if it is not persistent (Definition 4.4). -/
def IsTransientRegMinimizer (t : E → ℝ) (p : ℕ) (s : E) : Prop :=
  IsRegMinimizer t p s ∧ ¬ IsPersistentRegMinimizer t p s

lemma isTransientRegMinimizer_def (t : E → ℝ) (p : ℕ) (s : E) :
    IsTransientRegMinimizer t p s =
      (IsRegMinimizer t p s ∧ ¬ IsPersistentRegMinimizer t p s) := by
  rw [IsTransientRegMinimizer]

@[simp, grind =]
lemma isTransientRegMinimizer_iff (t : E → ℝ) (p : ℕ) (s : E) :
    IsTransientRegMinimizer t p s ↔ IsRegMinimizer t p s ∧ ¬ IsPersistentRegMinimizer t p s := by
  rw [isTransientRegMinimizer_def]

lemma IsPersistentRegMinimizer.isRegMinimizer {t : E → ℝ} {p : ℕ} {s : E}
    (h : IsPersistentRegMinimizer t p s) : IsRegMinimizer t p s := by
  rcases h with ⟨γ, _, _, σ, hσ, rfl⟩
  exact image_subset_isRegMinimizer γ σ hσ

lemma isRegMinimizer_iff_persistent_or_transient {t : E → ℝ} {p : ℕ} {s : E} :
    IsRegMinimizer t p s ↔ IsPersistentRegMinimizer t p s ∨ IsTransientRegMinimizer t p s := by
  constructor
  · intro h
    by_cases hp : IsPersistentRegMinimizer t p s
    · exact Or.inl hp
    · exact Or.inr ⟨h, hp⟩
  · rintro (h | h)
    · exact h.isRegMinimizer
    · exact h.1

/-- Equivalence between lying on any persistent minimizer curve and lying on a maximal
persistent minimizer curve (`exists_maximal_minimizerCurve_extending`). -/
theorem isPersistentRegMinimizer_iff_exists_persistent_curve {t : E → ℝ} {p : ℕ} {s : E} :
    IsPersistentRegMinimizer t p s ↔
      ∃ γ : MinimizerCurve t p, γ.IsPersistent ∧ ∃ σ ∈ γ.domain, γ.curve σ = s := by
  constructor
  · rintro ⟨γ, _, hp, σ, hσ, hcurve⟩
    exact ⟨γ, hp, σ, hσ, hcurve⟩
  · rintro ⟨γ, ⟨c, hc0, hIoi⟩, σ, hσ, hcurve⟩
    obtain ⟨γMax, hExt, hMax⟩ := exists_maximal_minimizerCurve_extending γ
    exact ⟨γMax, hMax, ⟨c, hc0, hIoi.trans hExt.1⟩, σ, hExt.1 hσ,
      (hExt.2 σ hσ).trans hcurve⟩

/-- Equality between the subtype infimum `⨅ σ : γ.domain, ‖γ.curve σ‖` and the set infimum
`sInf ((fun σ ↦ ‖γ.curve σ‖) '' γ.domain)`. -/
theorem iInf_norm_eq_sInf_image {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    (⨅ σ : γ.domain, ‖γ.curve σ‖) = sInf ((fun σ ↦ ‖γ.curve σ‖) '' γ.domain) := by
  rw [iInf]
  congr 1
  ext y
  simp [Set.mem_range, Set.mem_image]

/-- Since `γ.domain` is nonempty and norms are nonnegative, the infimal step norm vanishes iff
`‖γ.curve σ‖` gets arbitrarily close to `0` on `γ.domain`. -/
theorem sInf_norm_image_eq_zero_iff {t : E → ℝ} {p : ℕ} (γ : MinimizerCurve t p) :
    sInf ((fun σ ↦ ‖γ.curve σ‖) '' γ.domain) = 0 ↔
      ∀ ε > 0, ∃ σ ∈ γ.domain, ‖γ.curve σ‖ < ε := by
  let S : Set ℝ := (fun σ ↦ ‖γ.curve σ‖) '' γ.domain
  have hS_ne : S.Nonempty := γ.nonempty.image _
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨σ, _, rfl⟩; exact norm_nonneg _⟩
  constructor
  · intro h0 ε hε
    have hlt : sInf S < ε := h0 ▸ hε
    rcases (csInf_lt_iff hS_bdd hS_ne).mp hlt with ⟨_, ⟨σ, hσ, rfl⟩, hlt_ε⟩
    exact ⟨σ, hσ, hlt_ε⟩
  · intro hε
    have hge : 0 ≤ sInf S := le_csInf hS_ne (by rintro _ ⟨σ, _, rfl⟩; exact norm_nonneg _)
    have hle : sInf S ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε_pos ↦ ?_
      rcases hε ε hε_pos with ⟨σ, hσ, hlt_ε⟩
      have hmem : ‖γ.curve σ‖ ∈ S := ⟨σ, hσ, rfl⟩
      linarith [csInf_le hS_bdd hmem]
    exact le_antisymm hle hge

end PersistenceDefs

section PersistentMinimizersLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- First-order stationarity identity `‖fderiv ℝ t s‖ = σ * ‖s‖ ^ p` for any local minimizer
`s` of `regModel t p σ` (Eq. (41)), without requiring `[CompleteSpace E]`. -/
theorem norm_fderiv_eq_of_isLocalMin_regModel {t : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {σ : ℝ} (hσ : 0 ≤ σ) {s : E} {L : E →L[ℝ] ℝ}
    (ht : HasFDerivAt t L s) (hmin : IsLocalMin (regModel t p σ) s) :
    ‖L‖ = σ * ‖s‖ ^ p := by
  have hm : HasFDerivAt (regModel t p σ) (L + innerSL ℝ ((σ * ‖s‖ ^ (p - 1)) • s)) s := by
    have hadd := ht.add (hasFDerivAt_regTerm hp σ s)
    rw [show regModel t p σ = (fun u ↦ t u + (σ / ((p + 1 : ℕ) : ℝ)) * ‖u‖ ^ (p + 1)) from
      funext fun u ↦ regModel_def t p σ u]
    exact hadd
  have hfderiv : fderiv ℝ (regModel t p σ) s = 0 := hmin.fderiv_eq_zero
  rw [hm.fderiv] at hfderiv
  have hL : L = -innerSL ℝ ((σ * ‖s‖ ^ (p - 1)) • s) := eq_neg_of_add_eq_zero_left hfderiv
  rw [hL, norm_neg, innerSL_apply_norm, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_assoc, ← pow_succ, Nat.sub_add_cancel hp]

private lemma norm_toContinuousLinearMap_const_le {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin (j + 1) ↦ E) ℝ) (s : E) :
    ‖M.toContinuousLinearMap (fun _ : Fin (j + 1) ↦ s) 0‖ ≤ ‖M‖ * ‖s‖ ^ j := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  rw [Real.norm_eq_abs, ContinuousMultilinearMap.toContinuousLinearMap_apply]
  have hle := M.le_opNorm (Function.update (fun _ : Fin (j + 1) ↦ s) 0 u)
  rw [Real.norm_eq_abs] at hle
  have hprod : ∏ k : Fin (j + 1), ‖Function.update (fun _ : Fin (j + 1) ↦ s) 0 u k‖ =
      ‖u‖ * ‖s‖ ^ j := by
    rw [Fin.prod_univ_succ]
    simp [Function.update, Fin.succ_ne_zero, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hprod] at hle
  linarith [le_trans hle (by ring_nf; rfl)]

private lemma norm_fderiv_taylorExpansion_le {f : E → ℝ} {p : ℕ} {x₀ : E}
    (hf : ContDiffAt ℝ p f x₀) (s : E) :
    ‖fderiv ℝ (taylorExpansion f p x₀) s‖ ≤
      ∑ j ∈ Finset.range p,
        (1 / (j.factorial : ℝ)) * ‖iteratedFDeriv ℝ (j + 1) f x₀‖ * ‖s‖ ^ j := by
  rw [(hasFDerivAt_taylorExpansion hf s).fderiv]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_toContinuousLinearMap_const_le _ s) (by positivity)

private lemma continuousAt_fderiv_taylorExpansion_zero {f : E → ℝ} {p : ℕ} {x₀ : E}
    (hf : ContDiffAt ℝ p f x₀) :
    ContinuousAt (fderiv ℝ (taylorExpansion f p x₀)) 0 := by
  have heq : fderiv ℝ (taylorExpansion f p x₀) = fun s ↦
      ∑ j ∈ Finset.range p, (1 / (j.factorial : ℝ)) •
        ((iteratedFDeriv ℝ (j + 1) f x₀).toContinuousLinearMap (fun _ : Fin (j + 1) ↦ s) 0) :=
    funext fun s ↦ (hasFDerivAt_taylorExpansion hf s).fderiv
  rw [heq]
  change Tendsto (fun s ↦ ∑ j ∈ Finset.range p, (1 / (j.factorial : ℝ)) •
    ((iteratedFDeriv ℝ (j + 1) f x₀).toContinuousLinearMap (fun _ : Fin (j + 1) ↦ s) 0))
    (𝓝 0) (𝓝 _)
  refine tendsto_finsetSum (Finset.range p) fun j _ ↦ ?_
  refine Tendsto.const_smul ?_ (1 / (j.factorial : ℝ))
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · have hconst : (fun s : E ↦
        (iteratedFDeriv ℝ 1 f x₀).toContinuousLinearMap (fun _ : Fin 1 ↦ s) 0) =
        fun _ ↦ (iteratedFDeriv ℝ 1 f x₀).toContinuousLinearMap (fun _ : Fin 1 ↦ (0 : E)) 0 := by
      ext s u
      simp only [ContinuousMultilinearMap.toContinuousLinearMap_apply]
      congr 1
      ext k
      have hk : k = 0 := Fin.eq_zero k
      subst hk
      simp [Function.update]
    rw [hconst]
    exact tendsto_const_nhds
  · have h0 : (iteratedFDeriv ℝ (j + 1) f x₀).toContinuousLinearMap
        (fun _ : Fin (j + 1) ↦ (0 : E)) 0 = 0 := by
      rw [← norm_le_zero_iff]
      have hle := norm_toContinuousLinearMap_const_le (iteratedFDeriv ℝ (j + 1) f x₀) (0 : E)
      simpa [hj.ne'] using hle
    rw [h0, tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ s : E,
        ‖(iteratedFDeriv ℝ (j + 1) f x₀).toContinuousLinearMap (fun _ : Fin (j + 1) ↦ s) 0‖ ≤
          ‖iteratedFDeriv ℝ (j + 1) f x₀‖ * ‖s‖ ^ j :=
      fun s ↦ norm_toContinuousLinearMap_const_le _ s
    have hlim : Tendsto (fun s : E ↦ ‖iteratedFDeriv ℝ (j + 1) f x₀‖ * ‖s‖ ^ j) (𝓝 0) (𝓝 0) := by
      have hpow : Tendsto (fun s : E ↦ ‖s‖ ^ j) (𝓝 0) (𝓝 0) := by
        simpa [hj.ne'] using (tendsto_norm_zero.pow j)
      simpa using hpow.const_mul ‖iteratedFDeriv ℝ (j + 1) f x₀‖
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

/-- Local characterization of persistent minimizer curves (Theorem 4.5,
`ARp.tex:711-718`, `appendix.tex:163-197`) for any Taylor expansion `t = taylorExpansion f p x₀`
with `1 ≤ p`, `ContDiffAt ℝ p f x₀`, and `fderiv ℝ t 0 ≠ 0`. Holds for any `MinimizerCurve t p`
(and in particular any maximal one), over any real inner product space without requiring
completeness. -/
theorem persistent_minimizers_local {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {x₀ : E}
    (hf : ContDiffAt ℝ p f x₀) (ht0 : fderiv ℝ (taylorExpansion f p x₀) 0 ≠ 0)
    (γ : MinimizerCurve (taylorExpansion f p x₀) p) :
    [ γ.IsPersistent,
      γ.IsPersistent ∧ Tendsto γ.curve atTop (𝓝 0),
      sInf ((fun σ ↦ ‖γ.curve σ‖) '' γ.domain) = 0 ].TFAE := by
  have hstat : ∀ σ ∈ γ.domain,
      ‖fderiv ℝ (taylorExpansion f p x₀) (γ.curve σ)‖ = σ * ‖γ.curve σ‖ ^ p := by
    intro σ hσ
    exact norm_fderiv_eq_of_isLocalMin_regModel hp (γ.subset_nonneg hσ)
      ((hasFDerivAt_taylorExpansion hf (γ.curve σ)).fderiv ▸
        hasFDerivAt_taylorExpansion hf (γ.curve σ))
      (γ.isLocalMin σ hσ)
  let C : ℝ :=
    ∑ j ∈ Finset.range p, (1 / (j.factorial : ℝ)) * ‖iteratedFDeriv ℝ (j + 1) f x₀‖
  have hC_nonneg : 0 ≤ C := by positivity
  have hbound_small : ∀ s : E, ‖s‖ ≤ 1 → ‖fderiv ℝ (taylorExpansion f p x₀) s‖ ≤ C := by
    intro s hs
    refine (norm_fderiv_taylorExpansion_le hf s).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    have hpow : ‖s‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg s) hs
    have hc : 0 ≤ (1 / (j.factorial : ℝ)) * ‖iteratedFDeriv ℝ (j + 1) f x₀‖ := by positivity
    simpa using mul_le_mul_of_nonneg_left hpow hc
  have hbound_large : ∀ s : E,
      1 ≤ ‖s‖ → ‖fderiv ℝ (taylorExpansion f p x₀) s‖ ≤ C * ‖s‖ ^ (p - 1) := by
    intro s hs
    refine (norm_fderiv_taylorExpansion_le hf s).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ p - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hj)
    have hpow : ‖s‖ ^ j ≤ ‖s‖ ^ (p - 1) := pow_le_pow_right₀ hs hj_le
    have hc : 0 ≤ (1 / (j.factorial : ℝ)) * ‖iteratedFDeriv ℝ (j + 1) f x₀‖ := by positivity
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hpow hc
  tfae_have 1 → 2 := by
    rintro ⟨c, hc0, hIoi⟩
    refine ⟨⟨c, hc0, hIoi⟩, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hle_env : ∀ᶠ σ in atTop,
        ‖γ.curve σ‖ ≤ max (C / σ) ((C / σ) ^ (1 / (p : ℝ))) := by
      rw [eventually_atTop]
      refine ⟨c + 1, fun σ hσ ↦ ?_⟩
      have hσ_mem : σ ∈ γ.domain := hIoi (by simp only [Set.mem_Ioi]; linarith)
      have hσ_pos : 0 < σ := by linarith
      have heq := hstat σ hσ_mem
      rcases le_total ‖γ.curve σ‖ 1 with hs1 | hs1
      · have h1 : σ * ‖γ.curve σ‖ ^ p ≤ C := heq ▸ hbound_small (γ.curve σ) hs1
        have h2 : ‖γ.curve σ‖ ^ p ≤ C / σ := (le_div_iff₀' hσ_pos).mpr h1
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
        have hrpow : (‖γ.curve σ‖ ^ p) ^ (1 / (p : ℝ)) ≤ (C / σ) ^ (1 / (p : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) p) h2 (by positivity)
        have hleft : (‖γ.curve σ‖ ^ p) ^ (1 / (p : ℝ)) = ‖γ.curve σ‖ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne',
            Real.rpow_one]
        rw [hleft] at hrpow
        exact le_trans hrpow (le_max_right _ _)
      · have h1 : σ * ‖γ.curve σ‖ ^ p ≤ C * ‖γ.curve σ‖ ^ (p - 1) :=
          heq ▸ hbound_large (γ.curve σ) hs1
        have hpow_eq : ‖γ.curve σ‖ ^ p = ‖γ.curve σ‖ * ‖γ.curve σ‖ ^ (p - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hp]
        have hpow_pos : 0 < ‖γ.curve σ‖ ^ (p - 1) := pow_pos (by linarith) (p - 1)
        have h2 : σ * ‖γ.curve σ‖ ≤ C := by
          have hmul : (σ * ‖γ.curve σ‖) * ‖γ.curve σ‖ ^ (p - 1) ≤
              C * ‖γ.curve σ‖ ^ (p - 1) := by
            calc
              (σ * ‖γ.curve σ‖) * ‖γ.curve σ‖ ^ (p - 1)
                  = σ * (‖γ.curve σ‖ * ‖γ.curve σ‖ ^ (p - 1)) := by ring
              _ = σ * ‖γ.curve σ‖ ^ p := by rw [← hpow_eq]
              _ ≤ C * ‖γ.curve σ‖ ^ (p - 1) := h1
          exact le_of_mul_le_mul_right hmul hpow_pos
        exact le_trans ((le_div_iff₀' hσ_pos).mpr h2) (le_max_left _ _)
    have hdiv : Tendsto (fun σ : ℝ ↦ C / σ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hrpow : Tendsto (fun σ : ℝ ↦ (C / σ) ^ (1 / (p : ℝ))) atTop (𝓝 0) := by
      have hp_pos : 0 < (1 / (p : ℝ)) := by positivity
      have h0 : (0 : ℝ) ^ (1 / (p : ℝ)) = 0 := Real.zero_rpow hp_pos.ne'
      have hcont : ContinuousAt (fun x : ℝ ↦ x ^ (1 / (p : ℝ))) 0 :=
        Real.continuousAt_rpow_const 0 (1 / (p : ℝ)) (Or.inr hp_pos.le)
      have hlim := hcont.tendsto
      rw [h0] at hlim
      exact hlim.comp hdiv
    have hmax : Tendsto (fun σ : ℝ ↦ max (C / σ) ((C / σ) ^ (1 / (p : ℝ)))) atTop (𝓝 0) := by
      simpa using hdiv.max hrpow
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hle_env hmax
  tfae_have 2 → 3 := by
    rintro ⟨⟨c, hc0, hIoi⟩, htend⟩
    rw [sInf_norm_image_eq_zero_iff]
    intro ε hε
    rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend ε hε
    let σ := max (c + 1) N
    refine ⟨σ, hIoi (by simp only [Set.mem_Ioi]; linarith [le_max_left (c + 1) N]), ?_⟩
    simpa [Real.dist_eq, abs_norm] using hN σ (le_max_right (c + 1) N)
  tfae_have 3 → 1 := by
    intro hsInf
    rw [sInf_norm_image_eq_zero_iff] at hsInf
    obtain ⟨c, hc⟩ := γ.nonempty
    refine ⟨c, γ.subset_nonneg hc, fun M hM ↦ ?_⟩
    have hcont : ContinuousAt (fderiv ℝ (taylorExpansion f p x₀)) 0 :=
      continuousAt_fderiv_taylorExpansion_zero hf
    have hnorm_pos : 0 < ‖fderiv ℝ (taylorExpansion f p x₀) 0‖ := norm_pos_iff.mpr ht0
    have hnhds : ∀ᶠ s in 𝓝 (0 : E),
        ‖fderiv ℝ (taylorExpansion f p x₀) 0‖ / 2 ≤ ‖fderiv ℝ (taylorExpansion f p x₀) s‖ := by
      have hcont_norm : ContinuousAt (fun s : E ↦ ‖fderiv ℝ (taylorExpansion f p x₀) s‖) 0 :=
        hcont.norm
      exact hcont_norm.eventually (Ici_mem_nhds (by linarith))
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hnhds
    have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hfrac_pos : 0 < (‖fderiv ℝ (taylorExpansion f p x₀) 0‖ / 2) / (max M 1) :=
      div_pos (by positivity) hM1
    let ε :=
      min r (((‖fderiv ℝ (taylorExpansion f p x₀) 0‖ / 2) / (max M 1)) ^ (1 / (p : ℝ)))
    have hε_pos : 0 < ε := lt_min hr_pos (Real.rpow_pos_of_pos hfrac_pos _)
    obtain ⟨σ, hσ, hσ_lt⟩ := hsInf ε hε_pos
    have hσ_r : ‖γ.curve σ‖ < r := lt_of_lt_of_le hσ_lt (min_le_left _ _)
    have hderiv_lb :
        ‖fderiv ℝ (taylorExpansion f p x₀) 0‖ / 2 ≤
          ‖fderiv ℝ (taylorExpansion f p x₀) (γ.curve σ)‖ :=
      hr (by simpa [dist_zero_right] using hσ_r)
    have hstat_σ := hstat σ hσ
    have hcurve_ne : γ.curve σ ≠ 0 := by
      intro hzero
      rw [hzero, norm_zero, zero_pow (Nat.ne_of_gt hp), mul_zero] at hstat_σ
      exact ht0 (norm_eq_zero.mp hstat_σ)
    have hcurve_pos : 0 < ‖γ.curve σ‖ := norm_pos_iff.mpr hcurve_ne
    have hpow_lt :
        ‖γ.curve σ‖ ^ p < ((‖fderiv ℝ (taylorExpansion f p x₀) 0‖ / 2) / (max M 1)) := by
      have hlt_pow :
          ‖γ.curve σ‖ <
            (((‖fderiv ℝ (taylorExpansion f p x₀) 0‖ / 2) / (max M 1)) ^ (1 / (p : ℝ))) :=
        lt_of_lt_of_le hσ_lt (min_le_right _ _)
      have hpow_rpow : ‖γ.curve σ‖ ^ p <
          ((((‖fderiv ℝ (taylorExpansion f p x₀) 0‖ / 2) / (max M 1)) ^ (1 / (p : ℝ))) ^ p) :=
        pow_lt_pow_left₀ hlt_pow (norm_nonneg _) (Nat.ne_of_gt hp)
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
      have hsimp :
          ((((‖fderiv ℝ (taylorExpansion f p x₀) 0‖ / 2) / (max M 1)) ^ (1 / (p : ℝ))) ^ p) =
            (‖fderiv ℝ (taylorExpansion f p x₀) 0‖ / 2) / (max M 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hfrac_pos.le, one_div_mul_cancel hp_pos.ne',
          Real.rpow_one]
      rwa [hsimp] at hpow_rpow
    have hpow_pos : 0 < ‖γ.curve σ‖ ^ p := pow_pos hcurve_pos p
    have hσ_gt : M < σ := by
      have hprod : (max M 1) * ‖γ.curve σ‖ ^ p < ‖fderiv ℝ (taylorExpansion f p x₀) 0‖ / 2 :=
        (lt_div_iff₀' hM1).mp hpow_lt
      have hprod' : (max M 1) * ‖γ.curve σ‖ ^ p < σ * ‖γ.curve σ‖ ^ p :=
        lt_of_lt_of_le hprod (hstat_σ ▸ hderiv_lb)
      have hle_σ : max M 1 < σ := lt_of_mul_lt_mul_right hprod' hpow_pos.le
      exact lt_of_le_of_lt (le_max_left M 1) hle_σ
    exact γ.ordConnected.out hc hσ ⟨hM.le, hσ_gt.le⟩
  tfae_finish

/-- Variant of `persistent_minimizers_local` using the subtype infimum
`⨅ σ : γ.domain, ‖γ.curve σ‖ = 0`. -/
theorem persistent_minimizers_local_iInf {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {x₀ : E}
    (hf : ContDiffAt ℝ p f x₀) (ht0 : fderiv ℝ (taylorExpansion f p x₀) 0 ≠ 0)
    (γ : MinimizerCurve (taylorExpansion f p x₀) p) :
    [ γ.IsPersistent,
      γ.IsPersistent ∧ Tendsto γ.curve atTop (𝓝 0),
      (⨅ σ : γ.domain, ‖γ.curve σ‖) = 0 ].TFAE := by
  simpa [iInf_norm_eq_sInf_image] using persistent_minimizers_local hp hf ht0 γ

/-- Version of `persistent_minimizers_local` stated directly for any polynomial `t : E → ℝ`
that equals its `p`-th order Taylor expansion at `0`
(`Optimization.highOrderTaylorPoly t p 0`). -/
theorem persistent_minimizers_local_of_taylorPoly {t : E → ℝ} {p : ℕ}
    (ht : ContDiffAt ℝ p t 0)
    (htPoly : ∀ s : E, t s = Optimization.highOrderTaylorPoly t p 0 s)
    (ht0 : fderiv ℝ t 0 ≠ 0) (γ : MinimizerCurve t p) :
    [ γ.IsPersistent,
      γ.IsPersistent ∧ Tendsto γ.curve atTop (𝓝 0),
      sInf ((fun σ ↦ ‖γ.curve σ‖) '' γ.domain) = 0 ].TFAE := by
  have hp : 1 ≤ p := by
    by_contra hp0
    have hpz : p = 0 := by omega
    subst hpz
    have hconst : t = fun _ ↦ t 0 := funext fun s ↦ by
      rw [htPoly s, Optimization.highOrderTaylorPoly_zero]
    have hfd : fderiv ℝ t 0 = 0 := by rw [hconst]; simp
    exact ht0 hfd
  have heq : t = taylorExpansion t p 0 := funext fun s ↦ by
    rw [taylorExpansion_def, zero_add, htPoly s]
  let γ' : MinimizerCurve (taylorExpansion t p 0) p :=
    { domain := γ.domain
      curve := γ.curve
      nonempty := γ.nonempty
      subset_nonneg := γ.subset_nonneg
      ordConnected := γ.ordConnected
      continuousOn := γ.continuousOn
      isLocalMin := fun σ hσ ↦ by
        rw [show regModel (taylorExpansion t p 0) p σ = regModel t p σ by
          ext u; simp only [regModel_def]; rw [← heq]]
        exact γ.isLocalMin σ hσ }
  have hht : ContDiffAt ℝ p t 0 := ht
  have hht0 : fderiv ℝ (taylorExpansion t p 0) 0 ≠ 0 := by rwa [← heq]
  exact persistent_minimizers_local hp hht hht0 γ'

/-- Complete-space gradient version of `persistent_minimizers_local` (`∇ t 0 ≠ 0`). -/
theorem persistent_minimizers_local_gradient [CompleteSpace E] {f : E → ℝ} {p : ℕ}
    (hp : 1 ≤ p) {x₀ : E} (hf : ContDiffAt ℝ p f x₀)
    (ht0 : ∇ (taylorExpansion f p x₀) 0 ≠ 0)
    (γ : MinimizerCurve (taylorExpansion f p x₀) p) :
    [ γ.IsPersistent,
      γ.IsPersistent ∧ Tendsto γ.curve atTop (𝓝 0),
      sInf ((fun σ ↦ ‖γ.curve σ‖) '' γ.domain) = 0 ].TFAE := by
  have hf0 : fderiv ℝ (taylorExpansion f p x₀) 0 ≠ 0 := by
    intro h
    apply ht0
    rw [gradient, h, map_zero]
  exact persistent_minimizers_local hp hf hf0 γ

/-- Complete-space gradient version of `persistent_minimizers_local_of_taylorPoly`
(`∇ t 0 ≠ 0`). -/
theorem persistent_minimizers_local_of_taylorPoly_gradient [CompleteSpace E] {t : E → ℝ} {p : ℕ}
    (ht : ContDiffAt ℝ p t 0)
    (htPoly : ∀ s : E, t s = Optimization.highOrderTaylorPoly t p 0 s)
    (ht0 : ∇ t 0 ≠ 0) (γ : MinimizerCurve t p) :
    [ γ.IsPersistent,
      γ.IsPersistent ∧ Tendsto γ.curve atTop (𝓝 0),
      sInf ((fun σ ↦ ‖γ.curve σ‖) '' γ.domain) = 0 ].TFAE := by
  have hf0 : fderiv ℝ t 0 ≠ 0 := by
    intro h
    apply ht0
    rw [gradient, h, map_zero]
  exact persistent_minimizers_local_of_taylorPoly ht htPoly hf0 γ

end PersistentMinimizersLocal

end Papers.arxiv_2501_00404

end
