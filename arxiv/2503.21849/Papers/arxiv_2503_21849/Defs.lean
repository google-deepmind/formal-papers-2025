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

public import PaperLib.Analysis.AbstractConvexity.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.EReal.Operations

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Definitions for Deterministic Profiles, Traveling Waves, and Ancestral Maps

This module establishes the core extended-real profile spaces, deterministic phenotypic and
genotypic update operators, traveling-wave predicates, regime parameters (`criticalGamma`,
`waveSpeed`), and ancestral argmax maps used throughout the formalization of `arXiv:2503.21849v2`.

## Main declarations

- `Papers.arxiv_2503_21849.piProj`: truncation projector $\pi$ sending negative values to
  $\bot$.
- `Papers.arxiv_2503_21849.IsConcaveProfile`,
  `Papers.arxiv_2503_21849.HasCompactSupportProfile`,
  `Papers.arxiv_2503_21849.IsNormalizedWave`: concavity, compact support, and right-edge
  normalization predicates on $\mathbb{R} \to \mathrm{EReal}$ profiles.
- `Papers.arxiv_2503_21849.phenoBar`, `Papers.arxiv_2503_21849.phenoProfile`,
  `Papers.arxiv_2503_21849.HasValidThreshold`, `Papers.arxiv_2503_21849.phenoThreshold`,
  `Papers.arxiv_2503_21849.phiOp`, `Papers.arxiv_2503_21849.genoStep`,
  `Papers.arxiv_2503_21849.psiOp`, `Papers.arxiv_2503_21849.reprodProfile`: single-step
  phenotypic, genotypic, and pre-selection reproduction operators.
- `Papers.arxiv_2503_21849.dynGeno`, `Papers.arxiv_2503_21849.dynPhenoNext`,
  `Papers.arxiv_2503_21849.dynThresholdNext`, `Papers.arxiv_2503_21849.IsWellPosedDynamics`,
  `Papers.arxiv_2503_21849.IsTravelingWave`: recursive deterministic dynamics and traveling
  waves.
- `Papers.arxiv_2503_21849.regimeIdx`, `Papers.arxiv_2503_21849.regimeIdxTwo`,
  `Papers.arxiv_2503_21849.criticalGamma`, `Papers.arxiv_2503_21849.waveSpeed`,
  `Papers.arxiv_2503_21849.waveThreshold`, `Papers.arxiv_2503_21849.ancestralIntervalWidth`:
  critical selection curve $\gamma_c(\mu)$, wave speed $v(\gamma, \mu)$, threshold $s$, and
  ancestral interval width $\chi(\mu, \gamma)$.
- `Papers.arxiv_2503_21849.ancestralArgmaxSet`, `Papers.arxiv_2503_21849.ancestralMin`,
  `Papers.arxiv_2503_21849.ancestralMax`: leftmost and rightmost parental argmax maps
  $A(x)$ and $A^+(x)$.

## Source correspondence

Corresponds to definitions in `luckyArXiv.tex`:
- Section 4.1–4.2 (`luckyArXiv.tex:257-315, 453`: `\eqref{eq: deterministicDynamic}`,
  `\eqref{eqn:travelingWave}`, `\eqref{eq:gamma_c}`, `\eqref{eq:ancestor}`)
- Section S.1 (`luckyArXiv.tex:586-780`: `\eqref{eq: SdeterministicDynamic}`,
  `\eqref{eqn:StravelingWave}`)
- Section S.2 (`luckyArXiv.tex:917`: `\eqref{eq: Phis}`), Section S.3
  (`luckyArXiv.tex:983-1042`: `\eqref{eq: rightedge0}`, `\eqref{eq: L}`,
  `\eqref{eqn:defSigma}`), Section S.4.1 (`luckyArXiv.tex:1340-1365`: `A(x)` and `A^+(x)`)
-/

public section

namespace Papers.arxiv_2503_21849

open Set

/-! ### 1. Truncation Projector $\pi$ -/

/-- Truncation projector $\pi : \mathrm{EReal} \to \mathrm{EReal}$ preserving nonnegative values
and mapping strictly negative values (including $\bot$) to $\bot$. -/
noncomputable def piProj (x : EReal) : EReal :=
  if (0 : EReal) ≤ x then x else ⊥

/-- Definitional expansion of `piProj`. -/
theorem piProj_def : piProj = fun x ↦ if (0 : EReal) ≤ x then x else ⊥ := by rfl

@[simp]
theorem piProj_of_nonneg {x : EReal} (hx : (0 : EReal) ≤ x) : piProj x = x := by
  simp [piProj, hx]

@[simp]
theorem piProj_of_lt_zero {x : EReal} (hx : x < (0 : EReal)) : piProj x = ⊥ := by
  simp [piProj, not_le.mpr hx]

/-- `piProj` sends `⊥` to `⊥`. -/
theorem piProj_bot : piProj ⊥ = ⊥ :=
  piProj_of_lt_zero EReal.bot_lt_zero

/-- `piProj` fixes `⊤`. -/
theorem piProj_top : piProj ⊤ = ⊤ :=
  piProj_of_nonneg le_top

/-- `piProj` acts as the identity on nonnegative real numbers coerced to `EReal`. -/
theorem piProj_coe_of_nonneg {r : ℝ} (hr : 0 ≤ r) : piProj (r : EReal) = (r : EReal) :=
  piProj_of_nonneg (EReal.coe_nonneg.mpr hr)

/-- `piProj` sends strictly negative real numbers coerced to `EReal` to `⊥`. -/
theorem piProj_coe_of_neg {r : ℝ} (hr : r < 0) : piProj (r : EReal) = ⊥ :=
  piProj_of_lt_zero (EReal.coe_lt_coe_iff.mpr hr)

@[simp]
theorem piProj_eq_bot_iff {x : EReal} : piProj x = ⊥ ↔ x < (0 : EReal) := by
  by_cases hx : (0 : EReal) ≤ x
  · rw [piProj_of_nonneg hx]
    refine ⟨fun hbot ↦ ?_, fun hlt ↦ absurd hx (not_le.mpr hlt)⟩
    rw [hbot] at hx
    exact absurd hx (not_le.mpr EReal.bot_lt_zero)
  · rw [piProj_of_lt_zero (not_le.mp hx)]
    exact iff_of_true rfl (not_le.mp hx)

@[simp]
theorem zero_le_piProj_iff {x : EReal} : (0 : EReal) ≤ piProj x ↔ (0 : EReal) ≤ x := by
  by_cases hx : (0 : EReal) ≤ x
  · simp [hx]
  · simp [not_le.mp hx, hx]

theorem le_piProj_iff_of_nonneg {a x : EReal} (ha : (0 : EReal) ≤ a) :
    a ≤ piProj x ↔ a ≤ x := by
  by_cases hx : (0 : EReal) ≤ x
  · simp [hx]
  · have hlt : x < a := (not_le.mp hx).trans_le ha
    have hbot : ¬ a ≤ ⊥ := not_le.mpr (EReal.bot_lt_zero.trans_le ha)
    simp [not_le.mp hx, hlt.not_ge, hbot]

theorem lt_piProj_iff_of_nonneg {a x : EReal} (ha : (0 : EReal) ≤ a) :
    a < piProj x ↔ a < x := by
  by_cases hx : (0 : EReal) ≤ x
  · simp [hx]
  · have hlt : x < a := (not_le.mp hx).trans_le ha
    simp [not_le.mp hx, hlt.not_gt]

/-- `piProj` never exceeds its input. -/
theorem piProj_le_self (x : EReal) : piProj x ≤ x := by
  by_cases hx : (0 : EReal) ≤ x
  · simp [hx]
  · simp [not_le.mp hx]

/-- `piProj` is monotone on `EReal`. -/
theorem piProj_mono : Monotone piProj := by
  intro x y hxy
  by_cases hx : (0 : EReal) ≤ x
  · rw [piProj_of_nonneg hx, piProj_of_nonneg (hx.trans hxy)]
    exact hxy
  · rw [piProj_of_lt_zero (not_le.mp hx)]
    exact bot_le

/-- `piProj` maps non-top elements to non-top elements. -/
theorem piProj_ne_top_of_ne_top {x : EReal} (hx : x ≠ ⊤) : piProj x ≠ ⊤ := by
  by_cases hx0 : (0 : EReal) ≤ x
  · rwa [piProj_of_nonneg hx0]
  · simp [not_le.mp hx0]

/-- Every output of `piProj` is either `⊥` or nonnegative. -/
theorem piProj_bot_or_nonneg (x : EReal) : piProj x = ⊥ ∨ (0 : EReal) ≤ piProj x := by
  by_cases hx : (0 : EReal) ≤ x
  · exact Or.inr (by simp [hx])
  · exact Or.inl (piProj_of_lt_zero (not_le.mp hx))

@[simp]
theorem piProj_piProj (x : EReal) : piProj (piProj x) = piProj x := by
  rcases piProj_bot_or_nonneg x with h | h
  · simp [h]
  · exact piProj_of_nonneg h

/-! ### 2. Concave Profiles, Support, and Normalization -/

/-- A function $g : \mathbb{R} \to \mathbb{R} \cup \{-\infty\}$ is a concave profile if it
never takes the value $+\infty$ and its real hypograph is convex. -/
def IsConcaveProfile (g : ℝ → EReal) : Prop :=
  (∀ x : ℝ, g x ≠ ⊤) ∧ Convex ℝ (Convex.hypograph g)

/-- Equivalence characterization of `IsConcaveProfile`. -/
theorem isConcaveProfile_def (g : ℝ → EReal) :
    IsConcaveProfile g ↔ (∀ x : ℝ, g x ≠ ⊤) ∧ Convex ℝ (Convex.hypograph g) :=
  Iff.rfl

/-- A concave profile never takes the value `⊤`. -/
theorem IsConcaveProfile.ne_top {g : ℝ → EReal} (hg : IsConcaveProfile g) (x : ℝ) :
    g x ≠ ⊤ :=
  hg.1 x

/-- A concave profile has convex hypograph. -/
theorem IsConcaveProfile.convex_hypograph {g : ℝ → EReal} (hg : IsConcaveProfile g) :
    Convex ℝ (Convex.hypograph g) :=
  hg.2

/-- A concave profile composed with `piProj` remains a concave profile. -/
theorem IsConcaveProfile.comp_piProj {g : ℝ → EReal} (hg : IsConcaveProfile g) :
    IsConcaveProfile (fun x ↦ piProj (g x)) := by
  refine ⟨fun x ↦ piProj_ne_top_of_ne_top (hg.ne_top x), ?_⟩
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Convex.mem_hypograph_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  have hp₁ : (x₁, r₁) ∈ Convex.hypograph g := hx₁.trans (piProj_le_self (g x₁))
  have hp₂ : (x₂, r₂) ∈ Convex.hypograph g := hx₂.trans (piProj_le_self (g x₂))
  have hcomb : ((a * r₁ + b * r₂ : ℝ) : EReal) ≤ g (a * x₁ + b * x₂) := by
    simpa [Convex.mem_hypograph_iff, smul_eq_mul] using hg.2 hp₁ hp₂ ha hb hab
  have h0₁ : (0 : EReal) ≤ g x₁ := by
    rcases piProj_bot_or_nonneg (g x₁) with hbot | hnonneg
    · rw [hbot] at hx₁
      exact absurd hx₁ (not_le.mpr (EReal.bot_lt_coe r₁))
    · exact zero_le_piProj_iff.mp hnonneg
  have h0₂ : (0 : EReal) ≤ g x₂ := by
    rcases piProj_bot_or_nonneg (g x₂) with hbot | hnonneg
    · rw [hbot] at hx₂
      exact absurd hx₂ (not_le.mpr (EReal.bot_lt_coe r₂))
    · exact zero_le_piProj_iff.mp hnonneg
  have hp0₁ : (x₁, (0 : ℝ)) ∈ Convex.hypograph g := by simpa using h0₁
  have hp0₂ : (x₂, (0 : ℝ)) ∈ Convex.hypograph g := by simpa using h0₂
  have hcomb0 : (0 : EReal) ≤ g (a * x₁ + b * x₂) := by
    have h0' := hg.2 hp0₁ hp0₂ ha hb hab
    simpa [Convex.mem_hypograph_iff, smul_eq_mul] using h0'
  rw [piProj_of_nonneg hcomb0]
  exact hcomb

/-- The real convex combination inequality for a concave profile at finite points. -/
theorem IsConcaveProfile.le_comb {g : ℝ → EReal} (hg : IsConcaveProfile g)
    {x₁ x₂ : ℝ} (hx₁ : g x₁ ≠ ⊥) (hx₂ : g x₂ ≠ ⊥)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ((a * (g x₁).toReal + b * (g x₂).toReal : ℝ) : EReal) ≤ g (a * x₁ + b * x₂) := by
  have hp₁ : (x₁, (g x₁).toReal) ∈ Convex.hypograph g := by
    rw [Convex.mem_hypograph_iff, EReal.coe_toReal (hg.ne_top x₁) hx₁]
  have hp₂ : (x₂, (g x₂).toReal) ∈ Convex.hypograph g := by
    rw [Convex.mem_hypograph_iff, EReal.coe_toReal (hg.ne_top x₂) hx₂]
  have h := hg.2 hp₁ hp₂ ha hb hab
  simpa [Convex.mem_hypograph_iff, smul_eq_mul] using h

/-- Midpoint concavity in `EReal` holding unconditionally for every pair of points. -/
theorem IsConcaveProfile.add_le_two_mul_midpoint {g : ℝ → EReal} (hg : IsConcaveProfile g)
    (x y : ℝ) : g x + g y ≤ (2 : EReal) * g ((x + y) / 2) := by
  by_cases hx : g x = ⊥
  · simp [hx]
  by_cases hy : g y = ⊥
  · simp [hy]
  have hcomb := hg.le_comb hx hy (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  have hxy : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
  rw [hxy] at hcomb
  have hmid_ne_bot : g ((x + y) / 2) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hcomb
    exact absurd hcomb (not_le.mpr (EReal.bot_lt_coe _))
  have hcomb_real : (1 / 2 : ℝ) * (g x).toReal + (1 / 2 : ℝ) * (g y).toReal ≤
      (g ((x + y) / 2)).toReal := by
    rw [← EReal.coe_le_coe_iff]
    exact hcomb.trans_eq (EReal.coe_toReal (hg.ne_top ((x + y) / 2)) hmid_ne_bot).symm
  rw [← EReal.coe_toReal (hg.ne_top x) hx, ← EReal.coe_toReal (hg.ne_top y) hy,
    ← EReal.coe_toReal (hg.ne_top ((x + y) / 2)) hmid_ne_bot, ← EReal.coe_add]
  have hcoe2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
  rw [hcoe2, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  linarith

/-- Adding a concave real function to a concave profile yields a concave profile. -/
theorem IsConcaveProfile.add_concaveOn {g : ℝ → EReal} (hg : IsConcaveProfile g)
    {h : ℝ → ℝ} (hh : ConcaveOn ℝ univ h) :
    IsConcaveProfile (fun x ↦ g x + (h x : EReal)) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · exact EReal.add_ne_top (hg.ne_top x) (EReal.coe_ne_top _)
  · rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [Convex.mem_hypograph_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
    by_cases hb₁ : g x₁ = ⊥
    · simp [hb₁] at hx₁
    by_cases hb₂ : g x₂ = ⊥
    · simp [hb₂] at hx₂
    have h1 : r₁ ≤ (g x₁).toReal + h x₁ := by
      rwa [← EReal.coe_toReal (hg.ne_top x₁) hb₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx₁
    have h2 : r₂ ≤ (g x₂).toReal + h x₂ := by
      rwa [← EReal.coe_toReal (hg.ne_top x₂) hb₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx₂
    have hgcomb := hg.le_comb hb₁ hb₂ ha hb hab
    have hhcomb := hh.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hhcomb
    have hcomb_real :
        ((a * r₁ + b * r₂ : ℝ) : EReal) ≤
          ((a * (g x₁).toReal + b * (g x₂).toReal : ℝ) : EReal) +
            ((h (a * x₁ + b * x₂) : ℝ) : EReal) := by
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have ha1 : a * r₁ ≤ a * ((g x₁).toReal + h x₁) := mul_le_mul_of_nonneg_left h1 ha
      have hb2 : b * r₂ ≤ b * ((g x₂).toReal + h x₂) := mul_le_mul_of_nonneg_left h2 hb
      linarith
    exact hcomb_real.trans (add_le_add hgcomb le_rfl)

/-- Every real-valued concave function defines a concave profile in `EReal`. -/
theorem isConcaveProfile_coe_of_concaveOn {h : ℝ → ℝ} (hh : ConcaveOn ℝ univ h) :
    IsConcaveProfile (fun x ↦ (h x : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_top _, (Convex.convex_hypograph_coe_iff h).mpr hh⟩

/-- Translating the argument of a concave profile preserves concavity. -/
theorem IsConcaveProfile.comp_sub {g : ℝ → EReal} (hg : IsConcaveProfile g) (c : ℝ) :
    IsConcaveProfile (fun x ↦ g (x - c)) := by
  refine ⟨fun x ↦ hg.ne_top (x - c), ?_⟩
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Convex.mem_hypograph_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  have hp₁ : (x₁ - c, r₁) ∈ Convex.hypograph g := hx₁
  have hp₂ : (x₂ - c, r₂) ∈ Convex.hypograph g := hx₂
  have h := hg.2 hp₁ hp₂ ha hb hab
  have hx : a * x₁ + b * x₂ - c = a * (x₁ - c) + b * (x₂ - c) := by
    calc
      a * x₁ + b * x₂ - c = a * x₁ + b * x₂ - (a + b) * c := by rw [hab, one_mul]
      _ = a * (x₁ - c) + b * (x₂ - c) := by ring
  simpa [Convex.mem_hypograph_iff, smul_eq_mul, hx] using h

/-- The nonnegative support $g^{-1}(\mathbb{R}_{\ge 0})$ of a profile. -/
def profileSupport (g : ℝ → EReal) : Set ℝ :=
  {x : ℝ | (0 : EReal) ≤ g x}

/-- Definitional expansion of `profileSupport`. -/
theorem profileSupport_def (g : ℝ → EReal) :
    profileSupport g = {x : ℝ | (0 : EReal) ≤ g x} := by rfl

@[simp]
theorem mem_profileSupport_iff {g : ℝ → EReal} {x : ℝ} :
    x ∈ profileSupport g ↔ (0 : EReal) ≤ g x := Iff.rfl

/-- A profile has compact support if its nonnegative support is nonempty and compact, and it
takes the value $\bot$ outside its nonnegative support. -/
def HasCompactSupportProfile (g : ℝ → EReal) : Prop :=
  (profileSupport g).Nonempty ∧ IsCompact (profileSupport g) ∧
    ∀ x : ℝ, x ∉ profileSupport g → g x = ⊥

/-- Equivalence characterization of `HasCompactSupportProfile`. -/
theorem hasCompactSupportProfile_def (g : ℝ → EReal) :
    HasCompactSupportProfile g ↔
      (profileSupport g).Nonempty ∧ IsCompact (profileSupport g) ∧
        ∀ x : ℝ, x ∉ profileSupport g → g x = ⊥ := Iff.rfl

/-- Nonemptiness of the support of a compactly supported profile. -/
theorem HasCompactSupportProfile.nonempty {g : ℝ → EReal} (hg : HasCompactSupportProfile g) :
    (profileSupport g).Nonempty := hg.1

/-- Compactness of the support of a compactly supported profile. -/
theorem HasCompactSupportProfile.isCompact {g : ℝ → EReal} (hg : HasCompactSupportProfile g) :
    IsCompact (profileSupport g) := hg.2.1

/-- Outside its nonnegative support, a compactly supported profile vanishes as `⊥`. -/
theorem HasCompactSupportProfile.eq_bot_of_notMem {g : ℝ → EReal}
    (hg : HasCompactSupportProfile g) {x : ℝ} (hx : x ∉ profileSupport g) : g x = ⊥ :=
  hg.2.2 x hx

/-- Translating a compactly supported profile preserves compact support. -/
theorem HasCompactSupportProfile.comp_sub {g : ℝ → EReal}
    (hg : HasCompactSupportProfile g) (c : ℝ) :
    HasCompactSupportProfile (fun x ↦ g (x - c)) := by
  have hsupp : profileSupport (fun x ↦ g (x - c)) = (fun x ↦ x + c) '' profileSupport g := by
    ext x
    simp only [mem_profileSupport_iff, mem_image]
    constructor
    · intro hx
      exact ⟨x - c, hx, sub_add_cancel x c⟩
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
  refine ⟨?_, ?_, ?_⟩
  · rw [hsupp]
    exact hg.nonempty.image _
  · rw [hsupp]
    exact hg.isCompact.image (continuous_id.add continuous_const)
  · intro x hx
    exact hg.eq_bot_of_notMem (by simpa [mem_profileSupport_iff] using hx)

/-- A profile is normalized with left edge $L < 0$ if its nonnegative support is $[L, 0]$,
its strict positivity locus is $(L, 0)$, and it equals $\bot$ outside $[L, 0]$. -/
def IsNormalizedWave (g : ℝ → EReal) (L : ℝ) : Prop :=
  L < 0 ∧ profileSupport g = Icc L 0 ∧
    (∀ x : ℝ, (0 : EReal) < g x ↔ x ∈ Ioo L 0) ∧
    (∀ x : ℝ, x ∉ Icc L 0 → g x = ⊥)

/-- Equivalence characterization of `IsNormalizedWave`. -/
theorem isNormalizedWave_def (g : ℝ → EReal) (L : ℝ) :
    IsNormalizedWave g L ↔ L < 0 ∧ profileSupport g = Icc L 0 ∧
      (∀ x : ℝ, (0 : EReal) < g x ↔ x ∈ Ioo L 0) ∧
      (∀ x : ℝ, x ∉ Icc L 0 → g x = ⊥) := Iff.rfl

/-- Every normalized wave has compact support. -/
theorem IsNormalizedWave.hasCompactSupport {g : ℝ → EReal} {L : ℝ}
    (hg : IsNormalizedWave g L) : HasCompactSupportProfile g := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hg.2.1]
    exact nonempty_Icc.mpr hg.1.le
  · rw [hg.2.1]
    exact isCompact_Icc
  · intro x hx
    rw [hg.2.1] at hx
    exact hg.2.2.2 x hx

/-! ### 3. Deterministic Update Operators and Dynamics -/

/-- The pre-truncation phenotypic log-profile $\bar{p}$ generated by a genotypic profile $g$. -/
noncomputable def phenoBar (γ μ : ℝ) (g : ℝ → EReal) (x : ℝ) : EReal :=
  ((1 - γ : ℝ) : EReal) + ⨆ y : ℝ, (g y - ((min 1 μ * max (x - y) 0 : ℝ) : EReal))

/-- Definitional expansion of `phenoBar`. -/
theorem phenoBar_def (γ μ : ℝ) (g : ℝ → EReal) (x : ℝ) :
    phenoBar γ μ g x =
      ((1 - γ : ℝ) : EReal) + ⨆ y : ℝ, (g y - ((min 1 μ * max (x - y) 0 : ℝ) : EReal)) := by
  rfl

/-- The phenotypic log-profile $p = \pi \circ \bar{p}$ generated by a genotypic profile $g$. -/
noncomputable def phenoProfile (γ μ : ℝ) (g : ℝ → EReal) (x : ℝ) : EReal :=
  piProj (phenoBar γ μ g x)

/-- Definitional expansion of `phenoProfile`. -/
theorem phenoProfile_def (γ μ : ℝ) (g : ℝ → EReal) (x : ℝ) :
    phenoProfile γ μ g x = piProj (phenoBar γ μ g x) := by rfl

/-- Predicate asserting that $s \in \mathbb{R}$ is a well-defined finite phenotypic selection
threshold for $g$, i.e. the least upper bound of $\{x \in \mathbb{R} : p(x) \ge \gamma\}$. -/
def HasValidThreshold (γ μ : ℝ) (g : ℝ → EReal) (s : ℝ) : Prop :=
  IsLUB {x : ℝ | (γ : EReal) ≤ phenoProfile γ μ g x} s

/-- Equivalence characterization of `HasValidThreshold`. -/
theorem hasValidThreshold_def (γ μ : ℝ) (g : ℝ → EReal) (s : ℝ) :
    HasValidThreshold γ μ g s ↔ IsLUB {x : ℝ | (γ : EReal) ≤ phenoProfile γ μ g x} s :=
  Iff.rfl

/-- The phenotypic selection threshold $s = \sup \{x \in \mathbb{R} : p(x) \ge \gamma\}$. -/
noncomputable def phenoThreshold (γ μ : ℝ) (g : ℝ → EReal) : ℝ :=
  sSup {x : ℝ | (γ : EReal) ≤ phenoProfile γ μ g x}

/-- Definitional expansion of `phenoThreshold`. -/
theorem phenoThreshold_def (γ μ : ℝ) (g : ℝ → EReal) :
    phenoThreshold γ μ g = sSup {x : ℝ | (γ : EReal) ≤ phenoProfile γ μ g x} := by rfl

/-- A valid threshold guarantees nonemptiness and upper boundedness of the superlevel set. -/
theorem HasValidThreshold.nonempty_and_bddAbove {γ μ : ℝ} {g : ℝ → EReal} {s : ℝ}
    (hs : HasValidThreshold γ μ g s) :
    {x : ℝ | (γ : EReal) ≤ phenoProfile γ μ g x}.Nonempty ∧
      BddAbove {x : ℝ | (γ : EReal) ≤ phenoProfile γ μ g x} := by
  refine ⟨?_, ⟨s, hs.1⟩⟩
  by_contra hempty
  have hset : {x : ℝ | (γ : EReal) ≤ phenoProfile γ μ g x} = ∅ :=
    not_nonempty_iff_eq_empty.mp hempty
  rw [hasValidThreshold_def, hset] at hs
  have hle : s ≤ s - 1 := hs.2 (by simp)
  linarith

/-- Any valid threshold equals `phenoThreshold`. -/
theorem HasValidThreshold.eq_phenoThreshold {γ μ : ℝ} {g : ℝ → EReal} {s : ℝ}
    (hs : HasValidThreshold γ μ g s) : phenoThreshold γ μ g = s :=
  hs.csSup_eq hs.nonempty_and_bddAbove.1

/-- The pre-truncation selection-mutation operator $\Phi_\xi[g](x)$. -/
noncomputable def phiOp (γ μ ξ : ℝ) (g : ℝ → EReal) (x : ℝ) : EReal :=
  ((1 - γ : ℝ) : EReal) + ⨆ y : ℝ, (g y - ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal))

/-- Definitional expansion of `phiOp`. -/
theorem phiOp_def (γ μ ξ : ℝ) (g : ℝ → EReal) (x : ℝ) :
    phiOp γ μ ξ g x =
      ((1 - γ : ℝ) : EReal) +
        ⨆ y : ℝ, (g y - ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal)) := by rfl

/-- One-step genotypic profile update $g_n = \pi \circ \Phi_{s_n}[g_{n-1}]$. -/
noncomputable def genoStep (γ μ s : ℝ) (g : ℝ → EReal) (x : ℝ) : EReal :=
  piProj (phiOp γ μ s g x)

/-- Definitional expansion of `genoStep`. -/
theorem genoStep_def (γ μ s : ℝ) (g : ℝ → EReal) (x : ℝ) :
    genoStep γ μ s g x = piProj (phiOp γ μ s g x) := by rfl

/-- The pre-truncation reproduction operator $\Psi[g](x)$ before selection. -/
noncomputable def psiOp (γ : ℝ) (g : ℝ → EReal) (x : ℝ) : EReal :=
  ((1 - γ : ℝ) : EReal) + ⨆ y : ℝ, (g y - ((|x - y| : ℝ) : EReal))

/-- Definitional expansion of `psiOp`. -/
theorem psiOp_def (γ : ℝ) (g : ℝ → EReal) (x : ℝ) :
    psiOp γ g x = ((1 - γ : ℝ) : EReal) + ⨆ y : ℝ, (g y - ((|x - y| : ℝ) : EReal)) := by rfl

/-- The post-reproduction, pre-selection genotypic log-profile $r = \pi \circ \Psi[g]$. -/
noncomputable def reprodProfile (γ : ℝ) (g : ℝ → EReal) (x : ℝ) : EReal :=
  piProj (psiOp γ g x)

/-- Definitional expansion of `reprodProfile`. -/
theorem reprodProfile_def (γ : ℝ) (g : ℝ → EReal) (x : ℝ) :
    reprodProfile γ g x = piProj (psiOp γ g x) := by rfl

private lemma ereal_sub_coe_add_coe (z : EReal) (a b : ℝ) :
    z - ((a + b : ℝ) : EReal) = (z - (a : EReal)) - (b : EReal) := by
  cases z with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub]
    congr 1
    ring

private lemma ereal_coe_add_sub_coe (a b : ℝ) (z : EReal) :
    (a : EReal) + (z - (b : EReal)) = ((a : EReal) + z) - (b : EReal) := by
  cases z with
  | bot => simp
  | top => simp
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_sub]
    congr 1
    ring

/-- Subtracting the phenotypic penalty relates $\Phi_\xi[g]$ to $\Psi[g]$. -/
theorem phiOp_eq_psiOp_sub (γ μ ξ : ℝ) (g : ℝ → EReal) (x : ℝ) :
    phiOp γ μ ξ g x = psiOp γ g x - ((μ * max (ξ - x) 0 : ℝ) : EReal) := by
  rw [phiOp_def, psiOp_def]
  have hterm : ∀ y : ℝ,
      g y - ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal) =
        (g y - ((|x - y| : ℝ) : EReal)) - ((μ * max (ξ - x) 0 : ℝ) : EReal) :=
    fun y ↦ ereal_sub_coe_add_coe (g y) |x - y| (μ * max (ξ - x) 0)
  simp_rw [hterm, EReal.iSup_sub_coe]
  exact ereal_coe_add_sub_coe (1 - γ) (μ * max (ξ - x) 0) _

/-- Adding the phenotypic penalty recovers $\Psi[g]$ from $\Phi_\xi[g]$. -/
theorem psiOp_eq_phiOp_add (γ μ ξ : ℝ) (g : ℝ → EReal) (x : ℝ) :
    psiOp γ g x = phiOp γ μ ξ g x + ((μ * max (ξ - x) 0 : ℝ) : EReal) := by
  rw [phiOp_eq_psiOp_sub]
  cases h : psiOp γ g x with
  | bot => simp
  | top =>
    rw [EReal.top_sub_coe, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  | coe r =>
    rw [← EReal.coe_sub, ← EReal.coe_add]
    congr 1
    ring

/-- The $n$-th genotypic profile $g_n$ in the deterministic recursion. -/
noncomputable def dynGeno (γ μ : ℝ) (g₀ : ℝ → EReal) : ℕ → ℝ → EReal
  | 0 => g₀
  | n + 1 =>
    let gPrev := dynGeno γ μ g₀ n
    let sNext := phenoThreshold γ μ gPrev
    genoStep γ μ sNext gPrev

@[simp]
theorem dynGeno_zero (γ μ : ℝ) (g₀ : ℝ → EReal) :
    dynGeno γ μ g₀ 0 = g₀ := by rfl

@[simp]
theorem dynGeno_succ (γ μ : ℝ) (g₀ : ℝ → EReal) (n : ℕ) :
    dynGeno γ μ g₀ (n + 1) =
      genoStep γ μ (phenoThreshold γ μ (dynGeno γ μ g₀ n)) (dynGeno γ μ g₀ n) := by rfl

/-- The phenotypic profile $p_{n+1}$ at step $n + 1$. -/
noncomputable def dynPhenoNext (γ μ : ℝ) (g₀ : ℝ → EReal) (n : ℕ) : ℝ → EReal :=
  phenoProfile γ μ (dynGeno γ μ g₀ n)

/-- Definitional expansion of `dynPhenoNext`. -/
theorem dynPhenoNext_def (γ μ : ℝ) (g₀ : ℝ → EReal) (n : ℕ) :
    dynPhenoNext γ μ g₀ n = phenoProfile γ μ (dynGeno γ μ g₀ n) := by rfl

/-- The phenotypic selection threshold $s_{n+1}$ at step $n + 1$. -/
noncomputable def dynThresholdNext (γ μ : ℝ) (g₀ : ℝ → EReal) (n : ℕ) : ℝ :=
  phenoThreshold γ μ (dynGeno γ μ g₀ n)

/-- Definitional expansion of `dynThresholdNext`. -/
theorem dynThresholdNext_def (γ μ : ℝ) (g₀ : ℝ → EReal) (n : ℕ) :
    dynThresholdNext γ μ g₀ n = phenoThreshold γ μ (dynGeno γ μ g₀ n) := by rfl

/-- The deterministic recursion has a valid finite threshold at every generation. -/
def IsWellPosedDynamics (γ μ : ℝ) (g₀ : ℝ → EReal) : Prop :=
  ∀ n : ℕ, HasValidThreshold γ μ (dynGeno γ μ g₀ n) (dynThresholdNext γ μ g₀ n)

/-- Equivalence characterization of `IsWellPosedDynamics`. -/
theorem isWellPosedDynamics_def (γ μ : ℝ) (g₀ : ℝ → EReal) :
    IsWellPosedDynamics γ μ g₀ ↔
      ∀ n : ℕ, HasValidThreshold γ μ (dynGeno γ μ g₀ n) (dynThresholdNext γ μ g₀ n) := Iff.rfl

/-- A profile $g$ is a traveling wave with speed $v$ if the deterministic recursion is well-posed
and shifts $g$ by $n v$ in generation $n$. -/
def IsTravelingWave (γ μ : ℝ) (g : ℝ → EReal) (v : ℝ) : Prop :=
  IsWellPosedDynamics γ μ g ∧
    ∀ (n : ℕ) (x : ℝ), dynGeno γ μ g n x = g (x - (n : ℝ) * v)

/-- Equivalence characterization of `IsTravelingWave`. -/
theorem isTravelingWave_def (γ μ : ℝ) (g : ℝ → EReal) (v : ℝ) :
    IsTravelingWave γ μ g v ↔
      IsWellPosedDynamics γ μ g ∧
        ∀ (n : ℕ) (x : ℝ), dynGeno γ μ g n x = g (x - (n : ℝ) * v) := Iff.rfl

/-- One-step characterization of a traveling wave. -/
theorem IsTravelingWave.one_step {γ μ v : ℝ} {g : ℝ → EReal}
    (hg : IsTravelingWave γ μ g v) (x : ℝ) :
    genoStep γ μ (phenoThreshold γ μ g) g x = g (x - v) := by
  have h1 := hg.2 1 x
  simpa using h1

/-- A traveling wave satisfies `HasValidThreshold` at step zero. -/
theorem IsTravelingWave.hasValidThreshold_zero {γ μ v : ℝ} {g : ℝ → EReal}
    (hg : IsTravelingWave γ μ g v) :
    HasValidThreshold γ μ g (phenoThreshold γ μ g) :=
  hg.1 0

/-! ### 4. Regime Indices, Critical Curve, Speed, and Threshold Formulas -/

/-- Integer regime index $k = \lfloor 1 / \mu \rfloor$. -/
noncomputable def regimeIdx (μ : ℝ) : ℕ :=
  Int.toNat ⌊1 / μ⌋

/-- Integer regime index $K = \lfloor 2 / \mu \rfloor$. -/
noncomputable def regimeIdxTwo (μ : ℝ) : ℕ :=
  Int.toNat ⌊2 / μ⌋

/-- Definitional expansion of `regimeIdx`. -/
theorem regimeIdx_def (μ : ℝ) : regimeIdx μ = Int.toNat ⌊1 / μ⌋ := by rfl

/-- Definitional expansion of `regimeIdxTwo`. -/
theorem regimeIdxTwo_def (μ : ℝ) : regimeIdxTwo μ = Int.toNat ⌊2 / μ⌋ := by rfl

/-- For $\mu > 0$, $(k : \mathbb{R}) = \lfloor 1 / \mu \rfloor$ satisfies
$k \mu \le 1 < (k + 1) \mu$. -/
theorem regimeIdx_bounds {μ : ℝ} (hμ : 0 < μ) :
    (regimeIdx μ : ℝ) * μ ≤ 1 ∧ 1 < ((regimeIdx μ : ℝ) + 1) * μ := by
  rw [regimeIdx_def]
  have h0 : (0 : ℤ) ≤ ⌊1 / μ⌋ := Int.floor_nonneg.mpr (by positivity)
  have hk_cast : ((Int.toNat ⌊1 / μ⌋ : ℕ) : ℝ) = (⌊1 / μ⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [hk_cast]
  have hle : (⌊1 / μ⌋ : ℝ) ≤ 1 / μ := Int.floor_le (1 / μ)
  have hlt : 1 / μ < (⌊1 / μ⌋ : ℝ) + 1 := Int.lt_floor_add_one (1 / μ)
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hle hμ.le).trans_eq (div_mul_cancel₀ 1 hμ.ne')
  · exact (div_mul_cancel₀ 1 hμ.ne').symm.trans_lt (mul_lt_mul_of_pos_right hlt hμ)

/-- For $\mu \in (0, 1)$, `regimeIdx μ` is positive. -/
theorem one_le_regimeIdx_of_lt_one {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    1 ≤ regimeIdx μ := by
  rw [regimeIdx_def]
  have h1 : (1 : ℝ) < 1 / μ := one_lt_one_div hμ0 hμ1
  have hle : (1 : ℤ) ≤ ⌊1 / μ⌋ := Int.le_floor.mpr (by exact_mod_cast h1.le)
  omega

/-- For $\mu > 1$, `regimeIdx μ = 0`. -/
theorem regimeIdx_eq_zero_of_one_lt {μ : ℝ} (hμ : 1 < μ) : regimeIdx μ = 0 := by
  rw [regimeIdx_def]
  have h0 : 0 ≤ 1 / μ := by positivity
  have h1 : 1 / μ < 1 := (div_lt_one (zero_lt_one.trans hμ)).mpr hμ
  have hfl : ⌊1 / μ⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  rw [hfl]
  rfl

/-- For $\mu > 0$, $(K : \mathbb{R}) = \lfloor 2 / \mu \rfloor$ satisfies
$K \mu \le 2 < (K + 1) \mu$. -/
theorem regimeIdxTwo_bounds {μ : ℝ} (hμ : 0 < μ) :
    (regimeIdxTwo μ : ℝ) * μ ≤ 2 ∧ 2 < ((regimeIdxTwo μ : ℝ) + 1) * μ := by
  rw [regimeIdxTwo_def]
  have h0 : (0 : ℤ) ≤ ⌊2 / μ⌋ := Int.floor_nonneg.mpr (by positivity)
  have hK_cast : ((Int.toNat ⌊2 / μ⌋ : ℕ) : ℝ) = (⌊2 / μ⌋ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg h0
  rw [hK_cast]
  have hle : (⌊2 / μ⌋ : ℝ) ≤ 2 / μ := Int.floor_le (2 / μ)
  have hlt : 2 / μ < (⌊2 / μ⌋ : ℝ) + 1 := Int.lt_floor_add_one (2 / μ)
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_right hle hμ.le).trans_eq (div_mul_cancel₀ 2 hμ.ne')
  · exact (div_mul_cancel₀ 2 hμ.ne').symm.trans_lt (mul_lt_mul_of_pos_right hlt hμ)

/-- Critical selection pressure $\gamma_c(\mu)$. -/
noncomputable def criticalGamma (μ : ℝ) : ℝ :=
  let k : ℝ := (regimeIdx μ : ℝ)
  (k / (k + 1)) * (1 - μ / (2 - k * μ))

/-- Definitional expansion of `criticalGamma`. -/
theorem criticalGamma_def (μ : ℝ) :
    criticalGamma μ =
      let k : ℝ := (regimeIdx μ : ℝ)
      (k / (k + 1)) * (1 - μ / (2 - k * μ)) := by rfl

/-- Fully-pulled wave speed $v_{\mathrm{f}}(\gamma, \mu)$. -/
noncomputable def fullyPulledSpeed (γ μ : ℝ) : ℝ :=
  let k : ℝ := (regimeIdx μ : ℝ)
  (2 * γ) / (k * (2 - (k + 1) * μ))

/-- Definitional expansion of `fullyPulledSpeed`. -/
theorem fullyPulledSpeed_def (γ μ : ℝ) :
    fullyPulledSpeed γ μ =
      let k : ℝ := (regimeIdx μ : ℝ)
      (2 * γ) / (k * (2 - (k + 1) * μ)) := by rfl

/-- Fully-pulled phenotypic threshold $s_{\mathrm{f}}(\gamma, \mu)$. -/
noncomputable def fullyPulledThreshold (γ μ : ℝ) : ℝ :=
  (1 - γ - (1 - μ) * fullyPulledSpeed γ μ) / μ

/-- Definitional expansion of `fullyPulledThreshold`. -/
theorem fullyPulledThreshold_def (γ μ : ℝ) :
    fullyPulledThreshold γ μ = (1 - γ - (1 - μ) * fullyPulledSpeed γ μ) / μ := by rfl

/-- Semi-pulled wave speed $v_{\mathrm{s}}(\gamma) = 1 - \gamma$. -/
def semiPulledSpeed (γ : ℝ) : ℝ :=
  1 - γ

/-- Definitional expansion of `semiPulledSpeed`. -/
theorem semiPulledSpeed_def (γ : ℝ) : semiPulledSpeed γ = 1 - γ := by rfl

/-- Semi-pulled phenotypic threshold $s_{\mathrm{s}}(\gamma, \mu)$. -/
noncomputable def semiPulledThreshold (γ μ : ℝ) : ℝ :=
  let k : ℝ := (regimeIdx μ : ℝ)
  ((k + 1) * (1 - γ) / 2) * (2 - k * μ) - γ

/-- Definitional expansion of `semiPulledThreshold`. -/
theorem semiPulledThreshold_def (γ μ : ℝ) :
    semiPulledThreshold γ μ =
      let k : ℝ := (regimeIdx μ : ℝ)
      ((k + 1) * (1 - γ) / 2) * (2 - k * μ) - γ := by rfl

/-- Ancestral interval width $\chi(\mu, \gamma) = v_{\mathrm{s}} - s_{\mathrm{s}}$. -/
noncomputable def ancestralIntervalWidth (γ μ : ℝ) : ℝ :=
  let k : ℝ := (regimeIdx μ : ℝ)
  1 - (1 - γ) * (k * (1 - ((k + 1 : ℝ) / 2) * μ) + 1)

/-- Definitional expansion of `ancestralIntervalWidth`. -/
theorem ancestralIntervalWidth_def (γ μ : ℝ) :
    ancestralIntervalWidth γ μ =
      let k : ℝ := (regimeIdx μ : ℝ)
      1 - (1 - γ) * (k * (1 - ((k + 1 : ℝ) / 2) * μ) + 1) := by rfl

/-- Equivalence $\chi(\mu, \gamma) = v_{\mathrm{s}}(\gamma) - s_{\mathrm{s}}(\gamma, \mu)$. -/
theorem ancestralIntervalWidth_eq_sub (γ μ : ℝ) :
    ancestralIntervalWidth γ μ = semiPulledSpeed γ - semiPulledThreshold γ μ := by
  rw [ancestralIntervalWidth_def, semiPulledSpeed_def, semiPulledThreshold_def]
  ring

/-- Traveling wave speed $v(\gamma, \mu)$. -/
noncomputable def waveSpeed (γ μ : ℝ) : ℝ :=
  if γ ≤ criticalGamma μ then fullyPulledSpeed γ μ else semiPulledSpeed γ

/-- Definitional expansion of `waveSpeed`. -/
theorem waveSpeed_def (γ μ : ℝ) :
    waveSpeed γ μ =
      if γ ≤ criticalGamma μ then fullyPulledSpeed γ μ else semiPulledSpeed γ := by rfl

/-- Traveling wave phenotypic threshold $s(\gamma, \mu)$. -/
noncomputable def waveThreshold (γ μ : ℝ) : ℝ :=
  if γ ≤ criticalGamma μ then fullyPulledThreshold γ μ else semiPulledThreshold γ μ

/-- Definitional expansion of `waveThreshold`. -/
theorem waveThreshold_def (γ μ : ℝ) :
    waveThreshold γ μ =
      if γ ≤ criticalGamma μ then fullyPulledThreshold γ μ else semiPulledThreshold γ μ := by
  rfl

/-- Denominator positivity in `criticalGamma` and `fullyPulledSpeed`. -/
theorem regimeIdx_denom_pos {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    0 < (regimeIdx μ : ℝ) ∧ 0 < 2 - ((regimeIdx μ : ℝ) + 1) * μ ∧
      0 < 2 - (regimeIdx μ : ℝ) * μ := by
  have hk1 : 1 ≤ regimeIdx μ := one_le_regimeIdx_of_lt_one hμ0 hμ1
  have hk_pos : (0 : ℝ) < (regimeIdx μ : ℝ) := by exact_mod_cast hk1
  obtain ⟨hk_le, _⟩ := regimeIdx_bounds hμ0
  have hsub1 : 0 < 2 - ((regimeIdx μ : ℝ) + 1) * μ := by
    have hmul : ((regimeIdx μ : ℝ) + 1) * μ = (regimeIdx μ : ℝ) * μ + μ := by ring
    linarith
  have hsub2 : 0 < 2 - (regimeIdx μ : ℝ) * μ := by linarith
  exact ⟨hk_pos, hsub1, hsub2⟩

/-- For $\mu > 1$, `criticalGamma μ = 0`. -/
theorem criticalGamma_eq_zero_of_one_lt {μ : ℝ} (hμ : 1 < μ) : criticalGamma μ = 0 := by
  rw [criticalGamma_def, regimeIdx_eq_zero_of_one_lt hμ]
  simp

private lemma one_sub_mu_div_eq {k μ : ℝ} (hne : 2 - k * μ ≠ 0) :
    1 - μ / (2 - k * μ) = (2 - (k + 1) * μ) / (2 - k * μ) := by
  calc
    1 - μ / (2 - k * μ) = (2 - k * μ) / (2 - k * μ) - μ / (2 - k * μ) := by rw [div_self hne]
    _ = (2 - (k + 1) * μ) / (2 - k * μ) := by
      rw [← sub_div]
      ring_nf

/-- For $\mu \in (0, 1)$, $0 < \gamma_c(\mu) < 1$. -/
theorem criticalGamma_mem_Ioo {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    criticalGamma μ ∈ Ioo 0 1 := by
  rw [criticalGamma_def]
  dsimp only
  obtain ⟨hk_pos, hsub1, hsub2⟩ := regimeIdx_denom_pos hμ0 hμ1
  set k : ℝ := (regimeIdx μ : ℝ)
  have hk1_pos : 0 < k + 1 := by positivity
  rw [one_sub_mu_div_eq hsub2.ne']
  refine ⟨?_, ?_⟩
  · positivity
  · have hlt1 : k / (k + 1) < 1 := (div_lt_one hk1_pos).mpr (by linarith)
    have hlt2 : (2 - (k + 1) * μ) / (2 - k * μ) < 1 :=
      (div_lt_one hsub2).mpr (by linarith)
    nlinarith [div_nonneg hk_pos.le hk1_pos.le, div_nonneg hsub1.le hsub2.le]

/-- Equivalence between $v_{\mathrm{f}} \le s_{\mathrm{f}}$ and $\gamma \le \gamma_c(\mu)$ for
$\mu \in (0, 1)$. -/
theorem fullyPulledSpeed_le_threshold_iff {γ μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    fullyPulledSpeed γ μ ≤ fullyPulledThreshold γ μ ↔ γ ≤ criticalGamma μ := by
  obtain ⟨hk_pos, hsub1, hsub2⟩ := regimeIdx_denom_pos hμ0 hμ1
  rw [fullyPulledThreshold_def, le_div_iff₀ hμ0, fullyPulledSpeed_def, criticalGamma_def]
  dsimp only
  set k : ℝ := (regimeIdx μ : ℝ)
  have hstep1 :
      (2 * γ / (k * (2 - (k + 1) * μ))) * μ ≤
        1 - γ - (1 - μ) * (2 * γ / (k * (2 - (k + 1) * μ))) ↔
          2 * γ / (k * (2 - (k + 1) * μ)) ≤ 1 - γ := by
    constructor <;> intro h <;> linarith
  rw [hstep1]
  have hden : 0 < k * (2 - (k + 1) * μ) := mul_pos hk_pos hsub1
  have hk1 : 0 < k + 1 := by positivity
  have hcrit_eq :
      (k / (k + 1)) * (1 - μ / (2 - k * μ)) =
        (k * (2 - (k + 1) * μ)) / (k * (2 - (k + 1) * μ) + 2) := by
    have h1 : k * (2 - (k + 1) * μ) + 2 = (k + 1) * (2 - k * μ) := by ring
    rw [h1, one_sub_mu_div_eq hsub2.ne', div_mul_div_comm]
  rw [hcrit_eq, div_le_iff₀ hden, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Strict equivalence $v_{\mathrm{f}} < s_{\mathrm{f}} \iff \gamma < \gamma_c(\mu)$ for
$\mu \in (0, 1)$. -/
theorem fullyPulledSpeed_lt_threshold_iff {γ μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    fullyPulledSpeed γ μ < fullyPulledThreshold γ μ ↔ γ < criticalGamma μ := by
  obtain ⟨hk_pos, hsub1, hsub2⟩ := regimeIdx_denom_pos hμ0 hμ1
  rw [fullyPulledThreshold_def, lt_div_iff₀ hμ0, fullyPulledSpeed_def, criticalGamma_def]
  dsimp only
  set k : ℝ := (regimeIdx μ : ℝ)
  have hstep1 :
      (2 * γ / (k * (2 - (k + 1) * μ))) * μ <
        1 - γ - (1 - μ) * (2 * γ / (k * (2 - (k + 1) * μ))) ↔
          2 * γ / (k * (2 - (k + 1) * μ)) < 1 - γ := by
    constructor <;> intro h <;> linarith
  rw [hstep1]
  have hden : 0 < k * (2 - (k + 1) * μ) := mul_pos hk_pos hsub1
  have hk1 : 0 < k + 1 := by positivity
  have hcrit_eq :
      (k / (k + 1)) * (1 - μ / (2 - k * μ)) =
        (k * (2 - (k + 1) * μ)) / (k * (2 - (k + 1) * μ) + 2) := by
    have h1 : k * (2 - (k + 1) * μ) + 2 = (k + 1) * (2 - k * μ) := by ring
    rw [h1, one_sub_mu_div_eq hsub2.ne', div_mul_div_comm]
  rw [hcrit_eq, div_lt_iff₀ hden, lt_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- Equivalence $v_{\mathrm{s}} > s_{\mathrm{s}} \iff \gamma > \gamma_c(\mu)$ for all
$\mu \in (0, \infty) \setminus \{1\}$. -/
theorem semiPulledThreshold_lt_speed_iff {γ μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≠ 1) :
    semiPulledThreshold γ μ < semiPulledSpeed γ ↔ criticalGamma μ < γ := by
  rcases lt_or_gt_of_ne hμ1 with hμ_lt | hμ_gt
  · obtain ⟨_, _, hsub2⟩ := regimeIdx_denom_pos hμ0 hμ_lt
    rw [semiPulledThreshold_def, semiPulledSpeed_def, criticalGamma_def]
    dsimp only
    set k : ℝ := (regimeIdx μ : ℝ)
    have hk1 : 0 < k + 1 := by positivity
    have hcrit_eq :
        (k / (k + 1)) * (1 - μ / (2 - k * μ)) =
          ((k + 1) * (2 - k * μ) - 2) / ((k + 1) * (2 - k * μ)) := by
      calc
        (k / (k + 1)) * (1 - μ / (2 - k * μ))
          = (k * (2 - (k + 1) * μ)) / ((k + 1) * (2 - k * μ)) := by
            rw [one_sub_mu_div_eq hsub2.ne', div_mul_div_comm]
        _ = ((k + 1) * (2 - k * μ) - 2) / ((k + 1) * (2 - k * μ)) := by
            congr 1; ring
    rw [hcrit_eq, div_lt_iff₀ (mul_pos hk1 hsub2)]
    constructor <;> intro h <;> linarith
  · rw [criticalGamma_eq_zero_of_one_lt hμ_gt, semiPulledThreshold_def, semiPulledSpeed_def,
      regimeIdx_eq_zero_of_one_lt hμ_gt]
    dsimp only
    simp only [Nat.cast_zero, zero_add, one_mul, zero_mul, sub_zero, div_mul_cancel₀,
      Ne.eq_def, OfNat.ofNat_ne_zero, not_false_eq_true]
    constructor <;> intro h <;> linarith

/-- Positivity of $\chi(\mu, \gamma) = v_{\mathrm{s}} - s_{\mathrm{s}}$ when
$\gamma > \gamma_c(\mu)$. -/
theorem ancestralIntervalWidth_pos {γ μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≠ 1)
    (hγ : criticalGamma μ < γ) : 0 < ancestralIntervalWidth γ μ := by
  rw [ancestralIntervalWidth_eq_sub]
  exact sub_pos.mpr ((semiPulledThreshold_lt_speed_iff hμ0 hμ1).mpr hγ)

/-! ### 5. Ancestral Maps $A(x)$ and $A^+(x)$ -/

/-- Set of maximizing parental genotypes $y$ for an offspring at distance $x$ from the tip of a
traveling wave of speed $v$. -/
noncomputable def ancestralArgmaxSet (g : ℝ → EReal) (v x : ℝ) : Set ℝ :=
  {y : ℝ | g y - ((|x + v - y| : ℝ) : EReal) = ⨆ z : ℝ, (g z - ((|x + v - z| : ℝ) : EReal))}

/-- Definitional expansion of `ancestralArgmaxSet`. -/
theorem ancestralArgmaxSet_def (g : ℝ → EReal) (v x : ℝ) :
    ancestralArgmaxSet g v x =
      {y : ℝ | g y - ((|x + v - y| : ℝ) : EReal) =
        ⨆ z : ℝ, (g z - ((|x + v - z| : ℝ) : EReal))} := by rfl

/-- The leftmost maximizing parental genotype $A(x)$. -/
noncomputable def ancestralMin (g : ℝ → EReal) (v x : ℝ) : ℝ :=
  sInf (ancestralArgmaxSet g v x)

/-- Definitional expansion of `ancestralMin`. -/
theorem ancestralMin_def (g : ℝ → EReal) (v x : ℝ) :
    ancestralMin g v x = sInf (ancestralArgmaxSet g v x) := by rfl

/-- The rightmost maximizing parental genotype $A^+(x)$. -/
noncomputable def ancestralMax (g : ℝ → EReal) (v x : ℝ) : ℝ :=
  sSup (ancestralArgmaxSet g v x)

/-- Definitional expansion of `ancestralMax`. -/
theorem ancestralMax_def (g : ℝ → EReal) (v x : ℝ) :
    ancestralMax g v x = sSup (ancestralArgmaxSet g v x) := by rfl

end Papers.arxiv_2503_21849

end
