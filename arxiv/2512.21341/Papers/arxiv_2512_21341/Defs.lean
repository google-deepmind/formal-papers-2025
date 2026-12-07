module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdelhamid Moussaoui, "Novel Perturbed
   b-Metric and Perturbed Extended b-Metric Spaces with Banach-Type Fixed Point Theorem",
   arXiv:2512.21341v1, https://arxiv.org/abs/2512.21341v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.PerturbedMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.SbMetricSpace.Basic

import Mathlib.Tactic

/-!
# Definitions and Structural Properties of Perturbed Extended $b$-Metric Spaces

This module formalizes the foundational definitions, reductions, continuity properties, and
multi-point extensions introduced in Abdelhamid Moussaoui, *Novel Perturbed b-Metric and
Perturbed Extended b-Metric Spaces with Banach-Type Fixed Point Theorem* (`arXiv:2512.21341v1`),
built directly over the canonical `BMetric`, `PaperLib.PerturbedMetric`, and `PaperLib.SbMetric`
predicates in `PaperLib`:

1. **Extended $b$-metric spaces**: `IsExtendedBMetric` (two-point control function
   $\zeta : X \times X \to [1, +\infty)$), `IsThreePointExtendedBMetric` (three-point control
   function $\zeta_3 : X^3 \to [1, +\infty)$), specialization to two-point extended $b$-metrics
   and constant-control $b$-metrics (`BMetric.IsBMetric`), and uniqueness of limits of convergent
   sequences (`IsExtendedBMetric.convergesTo_unique`).
2. **Perturbed extended $b$-metric and perturbed $b$-metric spaces**: `exactDist`
   ($d_\zeta = \mathcal{D}_\zeta - \hbar$), `IsPerturbedExtendedBMetric`,
   `IsThreePointPerturbedExtendedBMetric`, `IsPerturbedBMetric`, reduction at $s = 1$ to
   perturbed metric spaces (`PaperLib.PerturbedMetric.IsPerturbedMetric`), and preservation of
   continuity and unique limits when $\mathcal{D}_\zeta$ and $\hbar$ are continuous.
3. **Sequential convergence, Cauchy sequences, completeness, and perturbed continuity**:
   `IsPerturbedConvergent`, `IsPerturbedCauchySeq`, `IsPerturbedComplete`, and
   `IsPerturbedContinuous`.
4. **Multi-point perturbative extensions**: `IsExtendedSbMetric`, `exactSbDist`,
   `IsPerturbedExtendedSbMetric`, `IsPerturbedSbMetric`, and `IsPerturbedSMetric`, together
   with their constant-control and $s = 1$ specializations to `PaperLib.SbMetric.IsSbMetric` and
   `PaperLib.SbMetric.IsSMetric`.

## Main declarations

- `Papers.arxiv_2512_21341.IsExtendedBMetric`,
  `Papers.arxiv_2512_21341.IsThreePointExtendedBMetric`,
  `Papers.arxiv_2512_21341.IsExtendedBMetric.convergesTo_unique`.
- `Papers.arxiv_2512_21341.exactDist`,
  `Papers.arxiv_2512_21341.IsPerturbedExtendedBMetric`,
  `Papers.arxiv_2512_21341.IsThreePointPerturbedExtendedBMetric`,
  `Papers.arxiv_2512_21341.IsPerturbedBMetric`,
  `Papers.arxiv_2512_21341.IsPerturbedExtendedBMetric.continuous_exactDist`.
- `Papers.arxiv_2512_21341.IsPerturbedConvergent`,
  `Papers.arxiv_2512_21341.IsPerturbedCauchySeq`,
  `Papers.arxiv_2512_21341.IsPerturbedComplete`,
  `Papers.arxiv_2512_21341.IsPerturbedContinuous`.
- `Papers.arxiv_2512_21341.IsExtendedSbMetric`,
  `Papers.arxiv_2512_21341.exactSbDist`,
  `Papers.arxiv_2512_21341.IsPerturbedExtendedSbMetric`,
  `Papers.arxiv_2512_21341.IsPerturbedSbMetric`,
  `Papers.arxiv_2512_21341.IsPerturbedSMetric`.

## Source correspondence

- `sn-article.tex`:
  - Section 1 (`sn-article.tex:180-292`):
    - Definition 1 (`sn-article.tex:180-190`) and Remark 1 (`sn-article.tex:192-194`): bridged via
      `BMetric.IsBMetric` and `BMetric.isBMetric_one_iff`.
    - Definition 2 (`sn-article.tex:226-236`): `IsExtendedBMetric`,
      `isExtendedBMetric_const_iff`, `isExtendedBMetric_of_isBMetric`.
    - Remark 3 (`sn-article.tex:238-247`): `IsThreePointExtendedBMetric`,
      `IsThreePointExtendedBMetric.isExtendedBMetric_of_eq`.
    - Lemma 1 (`sn-article.tex:288-292`): `IsExtendedBMetric.convergesTo_unique`,
      `IsExtendedBMetric.convergesTo_unique_of_continuous`.
  - Section 2 (`sn-article.tex:313-616`):
    - Definition 3 (`sn-article.tex:313-349`): `exactDist`,
      `IsPerturbedExtendedBMetric`.
    - Remark 4 (`sn-article.tex:351-365`): `IsThreePointPerturbedExtendedBMetric`,
      `IsThreePointPerturbedExtendedBMetric.isPerturbedExtendedBMetric_of_eq`.
    - Remark 6 (`sn-article.tex:436-464`), Definition 4 (`sn-article.tex:466-498`), and Remark 7
      (`sn-article.tex:500-502`): `IsPerturbedBMetric`,
      `isPerturbedBMetric_iff_isPerturbedExtendedBMetric_const`, `isPerturbedBMetric_one_iff`,
      `isPerturbedBMetric_one_iff_isPerturbedMetric`.
    - Proposition 1 (`sn-article.tex:575-586`):
      `IsPerturbedExtendedBMetric.continuous_exactDist`,
      `IsPerturbedExtendedBMetric.convergesTo_unique_of_continuous`.
    - Definition 5 (`sn-article.tex:592-616`): `IsPerturbedConvergent`, `IsPerturbedCauchySeq`,
      `IsPerturbedComplete`, `IsPerturbedContinuous`.
  - Section 3 (`sn-article.tex:840-896`):
    - Extended $S_b$-metric (`sn-article.tex:844-865`): `IsExtendedSbMetric`,
      `isExtendedSbMetric_const_iff`, `isExtendedSbMetric_one_iff`.
    - Definition 6 (`sn-article.tex:871-896`): `exactSbDist`, `IsPerturbedExtendedSbMetric`,
      `IsPerturbedSbMetric`, `isPerturbedSbMetric_iff_const`, `IsPerturbedSMetric`,
      `isPerturbedSMetric_iff_one`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2512_21341

/-! ### Extended $b$-Metric Spaces -/

section ExtendedBMetric

variable {X : Type*}

/-- A function $d_\zeta : X \times X \to \mathbb{R}$ is an *extended $b$-metric* with respect to a
control function $\zeta : X \times X \to \mathbb{R}$ if $1 \le \zeta(v, \omega)$ and
$0 \le d_\zeta(v, \omega)$ for all $v, \omega \in X$, $d_\zeta(v, \omega) = 0 \iff v = \omega$,
$d_\zeta$ is symmetric, and
$d_\zeta(v, z) \le \zeta(v, z) (d_\zeta(v, \omega) + d_\zeta(\omega, z))$ for all
$v, \omega, z \in X$. -/
@[expose, nolint defsWithUnderscore]
def IsExtendedBMetric (ζ : X → X → ℝ) (d : X → X → ℝ) : Prop :=
  (∀ v ω, 1 ≤ ζ v ω) ∧ (∀ v ω, 0 ≤ d v ω) ∧ (∀ v ω, d v ω = 0 ↔ v = ω) ∧
    (∀ v ω, d v ω = d ω v) ∧ ∀ v ω z, d v z ≤ ζ v z * (d v ω + d ω z)

/-- Definitional unfolding of `IsExtendedBMetric`. -/
lemma isExtendedBMetric_def (ζ : X → X → ℝ) (d : X → X → ℝ) :
    IsExtendedBMetric ζ d =
      ((∀ v ω, 1 ≤ ζ v ω) ∧ (∀ v ω, 0 ≤ d v ω) ∧ (∀ v ω, d v ω = 0 ↔ v = ω) ∧
        (∀ v ω, d v ω = d ω v) ∧ ∀ v ω z, d v z ≤ ζ v z * (d v ω + d ω z)) := rfl

/-- Unfolding characterization of `IsExtendedBMetric`. -/
@[grind =]
lemma isExtendedBMetric_iff {ζ : X → X → ℝ} {d : X → X → ℝ} :
    IsExtendedBMetric ζ d ↔
      (∀ v ω, 1 ≤ ζ v ω) ∧ (∀ v ω, 0 ≤ d v ω) ∧ (∀ v ω, d v ω = 0 ↔ v = ω) ∧
        (∀ v ω, d v ω = d ω v) ∧ ∀ v ω z, d v z ≤ ζ v z * (d v ω + d ω z) := Iff.rfl

/-- The control function of an extended $b$-metric satisfies $1 \le \zeta(v, \omega)$. -/
lemma IsExtendedBMetric.one_le_zeta {ζ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedBMetric ζ d) (v ω : X) : 1 ≤ ζ v ω := hd.1 v ω

/-- The control function of an extended $b$-metric is strictly positive everywhere. -/
lemma IsExtendedBMetric.zeta_pos {ζ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedBMetric ζ d) (v ω : X) : 0 < ζ v ω :=
  zero_lt_one.trans_le (hd.one_le_zeta v ω)

/-- An extended $b$-metric takes nonnegative values. -/
lemma IsExtendedBMetric.nonneg {ζ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedBMetric ζ d) (v ω : X) : 0 ≤ d v ω := hd.2.1 v ω

/-- An extended $b$-metric vanishes if and only if its two arguments coincide. -/
lemma IsExtendedBMetric.eq_zero_iff {ζ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedBMetric ζ d) {v ω : X} : d v ω = 0 ↔ v = ω := hd.2.2.1 v ω

/-- Self-distance vanishes in any extended $b$-metric space. -/
lemma IsExtendedBMetric.self {ζ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedBMetric ζ d) (v : X) : d v v = 0 :=
  hd.eq_zero_iff.mpr rfl

/-- Distinct points in an extended $b$-metric space have strictly positive distance. -/
lemma IsExtendedBMetric.pos_of_ne {ζ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedBMetric ζ d) {v ω : X} (hvω : v ≠ ω) : 0 < d v ω :=
  lt_of_le_of_ne (hd.nonneg v ω) (Ne.symm (mt hd.eq_zero_iff.mp hvω))

/-- Symmetry of an extended $b$-metric. -/
lemma IsExtendedBMetric.symm {ζ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedBMetric ζ d) (v ω : X) : d v ω = d ω v := hd.2.2.2.1 v ω

/-- Extended $b$-triangle inequality $d(v, z) \le \zeta(v, z)(d(v, \omega) + d(\omega, z))$. -/
lemma IsExtendedBMetric.triangle {ζ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedBMetric ζ d) (v ω z : X) : d v z ≤ ζ v z * (d v ω + d ω z) :=
  hd.2.2.2.2 v ω z

/-- On a nonempty carrier, an extended $b$-metric with constant control function
$\zeta(v, \omega) = s$ is equivalent to a $b$-metric with coefficient $s$. -/
theorem isExtendedBMetric_const_iff [Nonempty X] {s : ℝ} {d : X → X → ℝ} :
    IsExtendedBMetric (fun _ _ ↦ s) d ↔ BMetric.IsBMetric s d := by
  simp only [isExtendedBMetric_iff, BMetric.isBMetric_iff, forall_const]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun x y z ↦ h5 x z y⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, fun v ω z ↦ h5 v z ω⟩⟩

/-- Every $b$-metric with coefficient $s$ is an extended $b$-metric with constant control
function $\zeta(v, \omega) = s$. -/
theorem isExtendedBMetric_of_isBMetric {s : ℝ} {d : X → X → ℝ}
    (hd : BMetric.IsBMetric s d) : IsExtendedBMetric (fun _ _ ↦ s) d :=
  ⟨fun _ _ ↦ hd.one_le, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff, hd.symm,
    fun v ω z ↦ hd.triangle v z ω⟩

/-- Three-point extended $b$-metric predicate in the sense of Aydi et al., where the control
function $\zeta_3 : X \times X \times X \to [1, +\infty)$ depends on all three points
$(v, \omega, z)$. -/
@[expose, nolint defsWithUnderscore]
def IsThreePointExtendedBMetric (ζ₃ : X → X → X → ℝ) (d : X → X → ℝ) : Prop :=
  (∀ v ω z, 1 ≤ ζ₃ v ω z) ∧ (∀ v ω, 0 ≤ d v ω) ∧ (∀ v ω, d v ω = 0 ↔ v = ω) ∧
    (∀ v ω, d v ω = d ω v) ∧ ∀ v ω z, d v z ≤ ζ₃ v ω z * (d v ω + d ω z)

/-- Definitional unfolding of `IsThreePointExtendedBMetric`. -/
lemma isThreePointExtendedBMetric_def (ζ₃ : X → X → X → ℝ) (d : X → X → ℝ) :
    IsThreePointExtendedBMetric ζ₃ d =
      ((∀ v ω z, 1 ≤ ζ₃ v ω z) ∧ (∀ v ω, 0 ≤ d v ω) ∧ (∀ v ω, d v ω = 0 ↔ v = ω) ∧
        (∀ v ω, d v ω = d ω v) ∧ ∀ v ω z, d v z ≤ ζ₃ v ω z * (d v ω + d ω z)) := rfl

/-- Unfolding characterization of `IsThreePointExtendedBMetric`. -/
@[grind =]
lemma isThreePointExtendedBMetric_iff {ζ₃ : X → X → X → ℝ} {d : X → X → ℝ} :
    IsThreePointExtendedBMetric ζ₃ d ↔
      (∀ v ω z, 1 ≤ ζ₃ v ω z) ∧ (∀ v ω, 0 ≤ d v ω) ∧ (∀ v ω, d v ω = 0 ↔ v = ω) ∧
        (∀ v ω, d v ω = d ω v) ∧ ∀ v ω z, d v z ≤ ζ₃ v ω z * (d v ω + d ω z) := Iff.rfl

/-- When the three-point control function depends only on the outer endpoints
$\zeta_3(v, \omega, z) = \zeta(v, z)$, a three-point extended $b$-metric reduces to an extended
$b$-metric with control function $\zeta$. -/
theorem IsThreePointExtendedBMetric.isExtendedBMetric_of_eq {ζ₃ : X → X → X → ℝ}
    {ζ : X → X → ℝ} {d : X → X → ℝ} (hd : IsThreePointExtendedBMetric ζ₃ d)
    (hζ : ∀ v ω z, ζ₃ v ω z = ζ v z) : IsExtendedBMetric ζ d := by
  refine ⟨fun v z ↦ ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, fun v ω z ↦ ?_⟩
  · simpa [hζ v v z] using hd.1 v v z
  · simpa [hζ v ω z] using hd.2.2.2.2 v ω z

/-- Sequential convergence in an extended $b$-metric space has unique limits: if
$d_\zeta(v_n, l_1) \to 0$ and $d_\zeta(v_n, l_2) \to 0$, then $l_1 = l_2$. -/
theorem IsExtendedBMetric.convergesTo_unique {ζ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedBMetric ζ d) {seq : ℕ → X} {l₁ l₂ : X}
    (hl₁ : BMetric.ConvergesTo d seq l₁) (hl₂ : BMetric.ConvergesTo d seq l₂) :
    l₁ = l₂ := by
  by_contra hne
  have hpos : 0 < d l₁ l₂ := hd.pos_of_ne hne
  have hζpos : 0 < ζ l₁ l₂ := hd.zeta_pos l₁ l₂
  have hε : 0 < d l₁ l₂ / (3 * ζ l₁ l₂) := div_pos hpos (mul_pos (by norm_num) hζpos)
  rw [BMetric.convergesTo_iff, Metric.tendsto_atTop] at hl₁ hl₂
  rcases hl₁ _ hε with ⟨N₁, hN₁⟩
  rcases hl₂ _ hε with ⟨N₂, hN₂⟩
  let N := max N₁ N₂
  have h1 : d (seq N) l₁ < d l₁ l₂ / (3 * ζ l₁ l₂) := by
    have hdist := hN₁ N (le_max_left _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at hdist
  have h2 : d (seq N) l₂ < d l₁ l₂ / (3 * ζ l₁ l₂) := by
    have hdist := hN₂ N (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at hdist
  have htri : d l₁ l₂ ≤ ζ l₁ l₂ * (d l₁ (seq N) + d (seq N) l₂) := hd.triangle l₁ (seq N) l₂
  rw [hd.symm l₁ (seq N)] at htri
  have hmul : ζ l₁ l₂ * (d (seq N) l₁ + d (seq N) l₂) <
      ζ l₁ l₂ * (2 * (d l₁ l₂ / (3 * ζ l₁ l₂))) :=
    mul_lt_mul_of_pos_left (by linarith) hζpos
  have hζne : ζ l₁ l₂ ≠ 0 := hζpos.ne'
  have heq : ζ l₁ l₂ * (2 * (d l₁ l₂ / (3 * ζ l₁ l₂))) = (2 / 3 : ℝ) * d l₁ l₂ := by
    field_simp [hζne]
  linarith

/-- If $d_\zeta$ is continuous on $(X, \tau_{d_\zeta}) \times (X, \tau_{d_\zeta})$, every
convergent sequence in $(X, d_\zeta)$ has a unique limit. -/
theorem IsExtendedBMetric.convergesTo_unique_of_continuous {ζ : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsExtendedBMetric ζ d)
    (_hcont : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X
      (BMetric.inducedTopology d) (BMetric.inducedTopology d)) _ (Function.uncurry d))
    {seq : ℕ → X} {l₁ l₂ : X}
    (hl₁ : BMetric.ConvergesTo d seq l₁) (hl₂ : BMetric.ConvergesTo d seq l₂) :
    l₁ = l₂ :=
  hd.convergesTo_unique hl₁ hl₂

end ExtendedBMetric

/-! ### Perturbed Extended $b$-Metric and Perturbed $b$-Metric Spaces -/

section PerturbedExtendedBMetric

variable {X : Type*}

/-- The exact distance $d_\zeta(v, \omega) = \mathcal{D}_\zeta(v, \omega) - \hbar(v, \omega)$
associated with a perturbed distance $\mathcal{D}_\zeta$ and perturbation mapping $\hbar$. -/
@[expose, nolint defsWithUnderscore]
def exactDist (D h : X → X → ℝ) (v ω : X) : ℝ :=
  D v ω - h v ω

/-- Definitional unfolding of `exactDist`. -/
lemma exactDist_def (D h : X → X → ℝ) (v ω : X) :
    exactDist D h v ω = D v ω - h v ω := rfl

/-- Pointwise evaluation of `exactDist`. -/
@[simp, grind =]
lemma exactDist_apply (D h : X → X → ℝ) (v ω : X) :
    exactDist D h v ω = D v ω - h v ω := rfl

/-- A mapping $\mathcal{D}_\zeta : X \times X \to \mathbb{R}$ is a *perturbed extended $b$-metric*
with respect to a perturbation $\hbar : X \times X \to \mathbb{R}$ and control function
$\zeta : X \times X \to \mathbb{R}$ if $\mathcal{D}_\zeta$ and $\hbar$ are nonnegative everywhere
and the exact distance $d_\zeta = \mathcal{D}_\zeta - \hbar$ is an extended $b$-metric with
respect to $\zeta$. -/
@[expose, nolint defsWithUnderscore]
def IsPerturbedExtendedBMetric (ζ D h : X → X → ℝ) : Prop :=
  (∀ v ω, 0 ≤ D v ω) ∧ (∀ v ω, 0 ≤ h v ω) ∧ IsExtendedBMetric ζ (exactDist D h)

/-- Definitional unfolding of `IsPerturbedExtendedBMetric`. -/
lemma isPerturbedExtendedBMetric_def (ζ D h : X → X → ℝ) :
    IsPerturbedExtendedBMetric ζ D h =
      ((∀ v ω, 0 ≤ D v ω) ∧ (∀ v ω, 0 ≤ h v ω) ∧ IsExtendedBMetric ζ (exactDist D h)) := rfl

/-- Unfolding characterization of `IsPerturbedExtendedBMetric`. -/
@[grind =]
lemma isPerturbedExtendedBMetric_iff {ζ D h : X → X → ℝ} :
    IsPerturbedExtendedBMetric ζ D h ↔
      (∀ v ω, 0 ≤ D v ω) ∧ (∀ v ω, 0 ≤ h v ω) ∧ IsExtendedBMetric ζ (exactDist D h) := Iff.rfl

/-- Nonnegativity of $\mathcal{D}_\zeta$ in a perturbed extended $b$-metric space. -/
lemma IsPerturbedExtendedBMetric.nonneg {ζ D h : X → X → ℝ}
    (hD : IsPerturbedExtendedBMetric ζ D h) (v ω : X) : 0 ≤ D v ω := hD.1 v ω

/-- Nonnegativity of the perturbation $\hbar$ in a perturbed extended $b$-metric space. -/
lemma IsPerturbedExtendedBMetric.perturbation_nonneg {ζ D h : X → X → ℝ}
    (hD : IsPerturbedExtendedBMetric ζ D h) (v ω : X) : 0 ≤ h v ω := hD.2.1 v ω

/-- The associated exact distance $d_\zeta = \mathcal{D}_\zeta - \hbar$ is an extended
$b$-metric. -/
lemma IsPerturbedExtendedBMetric.isExtendedBMetric {ζ D h : X → X → ℝ}
    (hD : IsPerturbedExtendedBMetric ζ D h) : IsExtendedBMetric ζ (exactDist D h) := hD.2.2

/-- The exact distance is bounded above by the perturbed distance:
$d_\zeta(v, \omega) \le \mathcal{D}_\zeta(v, \omega)$. -/
lemma IsPerturbedExtendedBMetric.exactDist_le {ζ D h : X → X → ℝ}
    (hD : IsPerturbedExtendedBMetric ζ D h) (v ω : X) :
    exactDist D h v ω ≤ D v ω := by
  rw [exactDist_apply]
  linarith [hD.perturbation_nonneg v ω]

/-- Three-point variant of a perturbed extended $b$-metric with control function
$\zeta_3 : X^3 \to [1, +\infty)$. -/
@[expose, nolint defsWithUnderscore]
def IsThreePointPerturbedExtendedBMetric (ζ₃ : X → X → X → ℝ) (D h : X → X → ℝ) : Prop :=
  (∀ v ω, 0 ≤ D v ω) ∧ (∀ v ω, 0 ≤ h v ω) ∧ IsThreePointExtendedBMetric ζ₃ (exactDist D h)

/-- Definitional unfolding of `IsThreePointPerturbedExtendedBMetric`. -/
lemma isThreePointPerturbedExtendedBMetric_def (ζ₃ : X → X → X → ℝ) (D h : X → X → ℝ) :
    IsThreePointPerturbedExtendedBMetric ζ₃ D h =
      ((∀ v ω, 0 ≤ D v ω) ∧ (∀ v ω, 0 ≤ h v ω) ∧
        IsThreePointExtendedBMetric ζ₃ (exactDist D h)) := rfl

/-- Unfolding characterization of `IsThreePointPerturbedExtendedBMetric`. -/
@[grind =]
lemma isThreePointPerturbedExtendedBMetric_iff {ζ₃ : X → X → X → ℝ} {D h : X → X → ℝ} :
    IsThreePointPerturbedExtendedBMetric ζ₃ D h ↔
      (∀ v ω, 0 ≤ D v ω) ∧ (∀ v ω, 0 ≤ h v ω) ∧
        IsThreePointExtendedBMetric ζ₃ (exactDist D h) := Iff.rfl

/-- Reduction of a three-point perturbed extended $b$-metric to a two-point perturbed extended
$b$-metric when $\zeta_3(v, \omega, z) = \zeta(v, z)$. -/
theorem IsThreePointPerturbedExtendedBMetric.isPerturbedExtendedBMetric_of_eq
    {ζ₃ : X → X → X → ℝ} {ζ D h : X → X → ℝ}
    (hD : IsThreePointPerturbedExtendedBMetric ζ₃ D h)
    (hζ : ∀ v ω z, ζ₃ v ω z = ζ v z) : IsPerturbedExtendedBMetric ζ D h :=
  ⟨hD.1, hD.2.1, hD.2.2.isExtendedBMetric_of_eq hζ⟩

/-- A mapping $\mathcal{D}_s : X \times X \to \mathbb{R}$ is a *perturbed $b$-metric* with
constant $s \ge 1$ and perturbation $\hbar : X \times X \to \mathbb{R}$ if $\mathcal{D}_s$ and
$\hbar$ are nonnegative everywhere and $d_s = \mathcal{D}_s - \hbar$ is a $b$-metric with
coefficient $s$. -/
@[expose, nolint defsWithUnderscore]
def IsPerturbedBMetric (s : ℝ) (D h : X → X → ℝ) : Prop :=
  (∀ v ω, 0 ≤ D v ω) ∧ (∀ v ω, 0 ≤ h v ω) ∧ BMetric.IsBMetric s (exactDist D h)

/-- Definitional unfolding of `IsPerturbedBMetric`. -/
lemma isPerturbedBMetric_def (s : ℝ) (D h : X → X → ℝ) :
    IsPerturbedBMetric s D h =
      ((∀ v ω, 0 ≤ D v ω) ∧ (∀ v ω, 0 ≤ h v ω) ∧ BMetric.IsBMetric s (exactDist D h)) := rfl

/-- Unfolding characterization of `IsPerturbedBMetric`. -/
@[grind =]
lemma isPerturbedBMetric_iff {s : ℝ} {D h : X → X → ℝ} :
    IsPerturbedBMetric s D h ↔
      (∀ v ω, 0 ≤ D v ω) ∧ (∀ v ω, 0 ≤ h v ω) ∧ BMetric.IsBMetric s (exactDist D h) := Iff.rfl

/-- On a nonempty carrier, a perturbed $b$-metric with constant $s$ is equivalent to a perturbed
extended $b$-metric with constant control function $\zeta(v, \omega) = s$. -/
theorem isPerturbedBMetric_iff_isPerturbedExtendedBMetric_const [Nonempty X] {s : ℝ}
    {D h : X → X → ℝ} :
    IsPerturbedBMetric s D h ↔ IsPerturbedExtendedBMetric (fun _ _ ↦ s) D h := by
  rw [isPerturbedBMetric_iff, isPerturbedExtendedBMetric_iff, isExtendedBMetric_const_iff]

/-- At $s = 1$, a perturbed $b$-metric reduces to a Jleli–Samet perturbed metric where
$d_1 = \mathcal{D}_1 - \hbar$ satisfies the ordinary metric axioms. -/
theorem isPerturbedBMetric_one_iff {D h : X → X → ℝ} :
    IsPerturbedBMetric 1 D h ↔
      (∀ v ω, 0 ≤ D v ω) ∧ (∀ v ω, 0 ≤ h v ω) ∧
        (∀ v ω, 0 ≤ exactDist D h v ω) ∧ (∀ v ω, exactDist D h v ω = 0 ↔ v = ω) ∧
        (∀ v ω, exactDist D h v ω = exactDist D h ω v) ∧
        ∀ v ω z, exactDist D h v ω ≤ exactDist D h v z + exactDist D h z ω := by
  simp only [isPerturbedBMetric_iff, BMetric.isBMetric_one_iff]

/-- At $s = 1$, a perturbed $b$-metric is equivalent to the canonical Jleli–Samet
`PaperLib.PerturbedMetric.IsPerturbedMetric` predicate. -/
theorem isPerturbedBMetric_one_iff_isPerturbedMetric {D h : X → X → ℝ} :
    IsPerturbedBMetric 1 D h ↔ PaperLib.PerturbedMetric.IsPerturbedMetric D h := by
  rw [isPerturbedBMetric_one_iff, PaperLib.PerturbedMetric.isPerturbedMetric_iff]
  simp only [PaperLib.PerturbedMetric.exactDist_apply, exactDist_apply]

/-- If $\mathcal{D}_\zeta$ and $\hbar$ are continuous on $X \times X$, then the associated exact
extended $b$-metric $d_\zeta = \mathcal{D}_\zeta - \hbar$ is continuous. -/
theorem IsPerturbedExtendedBMetric.continuous_exactDist [TopologicalSpace X]
    {ζ D h : X → X → ℝ} (_hD : IsPerturbedExtendedBMetric ζ D h)
    (hDcont : Continuous (Function.uncurry D)) (hhcont : Continuous (Function.uncurry h)) :
    Continuous (Function.uncurry (exactDist D h)) := by
  have heq : Function.uncurry (exactDist D h) =
      fun p : X × X ↦ Function.uncurry D p - Function.uncurry h p := by
    ext p
    rfl
  rw [heq]
  exact hDcont.sub hhcont

/-- When $\mathcal{D}_\zeta$ and $\hbar$ are continuous with respect to the topology induced by
$d_\zeta$, every convergent sequence in $(X, d_\zeta)$ admits a unique limit. -/
theorem IsPerturbedExtendedBMetric.convergesTo_unique_of_continuous {ζ D h : X → X → ℝ}
    (hD : IsPerturbedExtendedBMetric ζ D h)
    (_hDcont : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X
      (BMetric.inducedTopology (exactDist D h)) (BMetric.inducedTopology (exactDist D h))) _
      (Function.uncurry D))
    (_hhcont : @Continuous (X × X) ℝ (@instTopologicalSpaceProd X X
      (BMetric.inducedTopology (exactDist D h)) (BMetric.inducedTopology (exactDist D h))) _
      (Function.uncurry h))
    {seq : ℕ → X} {l₁ l₂ : X}
    (hl₁ : BMetric.ConvergesTo (exactDist D h) seq l₁)
    (hl₂ : BMetric.ConvergesTo (exactDist D h) seq l₂) :
    l₁ = l₂ :=
  hD.isExtendedBMetric.convergesTo_unique hl₁ hl₂

end PerturbedExtendedBMetric

/-! ### Topological and Sequential Notions in Perturbed Extended $b$-Metric Spaces -/

section PerturbedTopology

variable {X : Type*}

/-- A sequence $(v_n)$ is *perturbed convergent* to $v \in X$ in $(X, \mathcal{D}_\zeta, \hbar)$
if it converges to $v$ with respect to the exact extended $b$-metric
$d_\zeta = \mathcal{D}_\zeta - \hbar$. -/
@[expose, nolint defsWithUnderscore]
def IsPerturbedConvergent (D h : X → X → ℝ) (seq : ℕ → X) (v : X) : Prop :=
  BMetric.ConvergesTo (exactDist D h) seq v

/-- Definitional unfolding of `IsPerturbedConvergent`. -/
lemma isPerturbedConvergent_def (D h : X → X → ℝ) (seq : ℕ → X) (v : X) :
    IsPerturbedConvergent D h seq v = BMetric.ConvergesTo (exactDist D h) seq v := rfl

/-- Unfolding characterization of `IsPerturbedConvergent`. -/
@[simp, grind =]
lemma isPerturbedConvergent_iff {D h : X → X → ℝ} {seq : ℕ → X} {v : X} :
    IsPerturbedConvergent D h seq v ↔ BMetric.ConvergesTo (exactDist D h) seq v := Iff.rfl

/-- A sequence $(v_n)$ is a *perturbed Cauchy sequence* in $(X, \mathcal{D}_\zeta, \hbar)$ if it is
Cauchy with respect to the exact extended $b$-metric $d_\zeta = \mathcal{D}_\zeta - \hbar$. -/
@[expose, nolint defsWithUnderscore]
def IsPerturbedCauchySeq (D h : X → X → ℝ) (seq : ℕ → X) : Prop :=
  BMetric.IsCauchySeq (exactDist D h) seq

/-- Definitional unfolding of `IsPerturbedCauchySeq`. -/
lemma isPerturbedCauchySeq_def (D h : X → X → ℝ) (seq : ℕ → X) :
    IsPerturbedCauchySeq D h seq = BMetric.IsCauchySeq (exactDist D h) seq := rfl

/-- Unfolding characterization of `IsPerturbedCauchySeq`. -/
@[simp, grind =]
lemma isPerturbedCauchySeq_iff {D h : X → X → ℝ} {seq : ℕ → X} :
    IsPerturbedCauchySeq D h seq ↔ BMetric.IsCauchySeq (exactDist D h) seq := Iff.rfl

/-- A space $(X, \mathcal{D}_\zeta, \hbar)$ is *complete in the perturbed extended $b$-metric sense*
whenever the associated exact space $(X, d_\zeta)$ is complete. -/
@[expose, nolint defsWithUnderscore]
def IsPerturbedComplete (D h : X → X → ℝ) : Prop :=
  BMetric.IsComplete (exactDist D h)

/-- Definitional unfolding of `IsPerturbedComplete`. -/
lemma isPerturbedComplete_def (D h : X → X → ℝ) :
    IsPerturbedComplete D h = BMetric.IsComplete (exactDist D h) := rfl

/-- Unfolding characterization of `IsPerturbedComplete`. -/
@[simp, grind =]
lemma isPerturbedComplete_iff {D h : X → X → ℝ} :
    IsPerturbedComplete D h ↔ BMetric.IsComplete (exactDist D h) := Iff.rfl

/-- A self-map $T : X \to X$ is *perturbed continuous* in $(X, \mathcal{D}_\zeta, \hbar)$ if it
preserves perturbed convergence: whenever $d_\zeta(v_n, v) \to 0$, we also have
$d_\zeta(T v_n, T v) \to 0$. -/
@[expose, nolint defsWithUnderscore]
def IsPerturbedContinuous (D h : X → X → ℝ) (T : X → X) : Prop :=
  ∀ (seq : ℕ → X) (v : X),
    IsPerturbedConvergent D h seq v → IsPerturbedConvergent D h (fun n ↦ T (seq n)) (T v)

/-- Definitional unfolding of `IsPerturbedContinuous`. -/
lemma isPerturbedContinuous_def (D h : X → X → ℝ) (T : X → X) :
    IsPerturbedContinuous D h T =
      (∀ (seq : ℕ → X) (v : X),
        IsPerturbedConvergent D h seq v → IsPerturbedConvergent D h (fun n ↦ T (seq n)) (T v)) :=
  rfl

/-- Unfolding characterization of `IsPerturbedContinuous`. -/
@[grind =]
lemma isPerturbedContinuous_iff {D h : X → X → ℝ} {T : X → X} :
    IsPerturbedContinuous D h T ↔
      ∀ (seq : ℕ → X) (v : X),
        IsPerturbedConvergent D h seq v → IsPerturbedConvergent D h (fun n ↦ T (seq n)) (T v) :=
  Iff.rfl

end PerturbedTopology

/-! ### Perturbative Extensions to Extended $S_b$-Metric Spaces -/

section PerturbedExtendedSbMetric

variable {X : Type*}

/-- A function $S_\zeta : X^3 \to \mathbb{R}$ is an *extended $S_b$-metric* with respect to a
control function $\zeta : X^3 \to \mathbb{R}$ if $1 \le \zeta(v, \omega, z)$ and
$0 \le S_\zeta(v, \omega, z)$ for all $v, \omega, z \in X$, $S_\zeta(v, \omega, z) = 0$ if and
only if $v = \omega = z$, and
$S_\zeta(v, \omega, z) \le \zeta(v, \omega, z)(S_\zeta(v, v, t) + S_\zeta(\omega, \omega, t) +
S_\zeta(z, z, t))$ for all $v, \omega, z, t \in X$. -/
@[expose, nolint defsWithUnderscore]
def IsExtendedSbMetric (ζ : X → X → X → ℝ) (S : X → X → X → ℝ) : Prop :=
  (∀ v ω z, 1 ≤ ζ v ω z) ∧ (∀ v ω z, 0 ≤ S v ω z) ∧
    (∀ v ω z, S v ω z = 0 ↔ v = ω ∧ ω = z) ∧
    ∀ v ω z t, S v ω z ≤ ζ v ω z * (S v v t + S ω ω t + S z z t)

/-- Definitional unfolding of `IsExtendedSbMetric`. -/
lemma isExtendedSbMetric_def (ζ : X → X → X → ℝ) (S : X → X → X → ℝ) :
    IsExtendedSbMetric ζ S =
      ((∀ v ω z, 1 ≤ ζ v ω z) ∧ (∀ v ω z, 0 ≤ S v ω z) ∧
        (∀ v ω z, S v ω z = 0 ↔ v = ω ∧ ω = z) ∧
        ∀ v ω z t, S v ω z ≤ ζ v ω z * (S v v t + S ω ω t + S z z t)) := rfl

/-- Unfolding characterization of `IsExtendedSbMetric`. -/
@[grind =]
lemma isExtendedSbMetric_iff {ζ : X → X → X → ℝ} {S : X → X → X → ℝ} :
    IsExtendedSbMetric ζ S ↔
      (∀ v ω z, 1 ≤ ζ v ω z) ∧ (∀ v ω z, 0 ≤ S v ω z) ∧
        (∀ v ω z, S v ω z = 0 ↔ v = ω ∧ ω = z) ∧
        ∀ v ω z t, S v ω z ≤ ζ v ω z * (S v v t + S ω ω t + S z z t) := Iff.rfl

/-- On a nonempty carrier, an extended $S_b$-metric with constant control function
$\zeta(v, \omega, z) = s$ is equivalent to an $S_b$-metric with constant $s$. -/
theorem isExtendedSbMetric_const_iff [Nonempty X] {s : ℝ} {S : X → X → X → ℝ} :
    IsExtendedSbMetric (fun _ _ _ ↦ s) S ↔ PaperLib.SbMetric.IsSbMetric s S := by
  simp only [isExtendedSbMetric_iff, PaperLib.SbMetric.isSbMetric_iff, forall_const]

/-- On a nonempty carrier, an extended $S_b$-metric with constant control function $1$ is
equivalent to an $S$-metric. -/
theorem isExtendedSbMetric_one_iff [Nonempty X] {S : X → X → X → ℝ} :
    IsExtendedSbMetric (fun _ _ _ ↦ 1) S ↔ PaperLib.SbMetric.IsSMetric S := by
  rw [isExtendedSbMetric_const_iff, PaperLib.SbMetric.isSMetric_iff_isSbMetric_one]

/-- The exact component $S_b(v, \omega, z) = \mathcal{S}(v, \omega, z) - \hbar_S(v, \omega, z)$
of a perturbed three-point distance $\mathcal{S}$ with perturbation $\hbar_S$. -/
@[expose, nolint defsWithUnderscore]
def exactSbDist (S hS : X → X → X → ℝ) (v ω z : X) : ℝ :=
  S v ω z - hS v ω z

/-- Definitional unfolding of `exactSbDist`. -/
lemma exactSbDist_def (S hS : X → X → X → ℝ) (v ω z : X) :
    exactSbDist S hS v ω z = S v ω z - hS v ω z := rfl

/-- Pointwise evaluation of `exactSbDist`. -/
@[simp, grind =]
lemma exactSbDist_apply (S hS : X → X → X → ℝ) (v ω z : X) :
    exactSbDist S hS v ω z = S v ω z - hS v ω z := rfl

/-- A mapping $\mathcal{S} : X^3 \to \mathbb{R}$ is a *perturbed extended $S_b$-metric* on $X$
with respect to a perturbation $\hbar_S : X^3 \to \mathbb{R}$ and control function
$\zeta : X^3 \to \mathbb{R}$ if $\mathcal{S}$ and $\hbar_S$ are nonnegative everywhere and the
exact component $S_b = \mathcal{S} - \hbar_S$ is an extended $S_b$-metric with respect to
$\zeta$. -/
@[expose, nolint defsWithUnderscore]
def IsPerturbedExtendedSbMetric (ζ S hS : X → X → X → ℝ) : Prop :=
  (∀ v ω z, 0 ≤ S v ω z) ∧ (∀ v ω z, 0 ≤ hS v ω z) ∧ IsExtendedSbMetric ζ (exactSbDist S hS)

/-- Definitional unfolding of `IsPerturbedExtendedSbMetric`. -/
lemma isPerturbedExtendedSbMetric_def (ζ S hS : X → X → X → ℝ) :
    IsPerturbedExtendedSbMetric ζ S hS =
      ((∀ v ω z, 0 ≤ S v ω z) ∧ (∀ v ω z, 0 ≤ hS v ω z) ∧
        IsExtendedSbMetric ζ (exactSbDist S hS)) := rfl

/-- Unfolding characterization of `IsPerturbedExtendedSbMetric`. -/
@[grind =]
lemma isPerturbedExtendedSbMetric_iff {ζ S hS : X → X → X → ℝ} :
    IsPerturbedExtendedSbMetric ζ S hS ↔
      (∀ v ω z, 0 ≤ S v ω z) ∧ (∀ v ω z, 0 ≤ hS v ω z) ∧
        IsExtendedSbMetric ζ (exactSbDist S hS) := Iff.rfl

/-- Constant-control specialization of a perturbed extended $S_b$-metric: a *perturbed
$S_b$-metric* with constant $s \ge 1$. -/
@[expose, nolint defsWithUnderscore]
def IsPerturbedSbMetric (s : ℝ) (S hS : X → X → X → ℝ) : Prop :=
  (∀ v ω z, 0 ≤ S v ω z) ∧ (∀ v ω z, 0 ≤ hS v ω z) ∧
    PaperLib.SbMetric.IsSbMetric s (exactSbDist S hS)

/-- Definitional unfolding of `IsPerturbedSbMetric`. -/
lemma isPerturbedSbMetric_def (s : ℝ) (S hS : X → X → X → ℝ) :
    IsPerturbedSbMetric s S hS =
      ((∀ v ω z, 0 ≤ S v ω z) ∧ (∀ v ω z, 0 ≤ hS v ω z) ∧
        PaperLib.SbMetric.IsSbMetric s (exactSbDist S hS)) := rfl

/-- Unfolding characterization of `IsPerturbedSbMetric`. -/
@[grind =]
lemma isPerturbedSbMetric_iff {s : ℝ} {S hS : X → X → X → ℝ} :
    IsPerturbedSbMetric s S hS ↔
      (∀ v ω z, 0 ≤ S v ω z) ∧ (∀ v ω z, 0 ≤ hS v ω z) ∧
        PaperLib.SbMetric.IsSbMetric s (exactSbDist S hS) := Iff.rfl

/-- On a nonempty carrier, a perturbed $S_b$-metric with constant $s$ is equivalent to a
perturbed extended $S_b$-metric with constant control function $\zeta(v, \omega, z) = s$. -/
theorem isPerturbedSbMetric_iff_const [Nonempty X] {s : ℝ} {S hS : X → X → X → ℝ} :
    IsPerturbedSbMetric s S hS ↔ IsPerturbedExtendedSbMetric (fun _ _ _ ↦ s) S hS := by
  rw [isPerturbedSbMetric_iff, isPerturbedExtendedSbMetric_iff, isExtendedSbMetric_const_iff]

/-- Unit-control specialization ($s = 1$) of a perturbed extended $S_b$-metric: a *perturbed
$S$-metric*. -/
@[expose, nolint defsWithUnderscore]
def IsPerturbedSMetric (S hS : X → X → X → ℝ) : Prop :=
  (∀ v ω z, 0 ≤ S v ω z) ∧ (∀ v ω z, 0 ≤ hS v ω z) ∧
    PaperLib.SbMetric.IsSMetric (exactSbDist S hS)

/-- Definitional unfolding of `IsPerturbedSMetric`. -/
lemma isPerturbedSMetric_def (S hS : X → X → X → ℝ) :
    IsPerturbedSMetric S hS =
      ((∀ v ω z, 0 ≤ S v ω z) ∧ (∀ v ω z, 0 ≤ hS v ω z) ∧
        PaperLib.SbMetric.IsSMetric (exactSbDist S hS)) := rfl

/-- Unfolding characterization of `IsPerturbedSMetric`. -/
@[grind =]
lemma isPerturbedSMetric_iff {S hS : X → X → X → ℝ} :
    IsPerturbedSMetric S hS ↔
      (∀ v ω z, 0 ≤ S v ω z) ∧ (∀ v ω z, 0 ≤ hS v ω z) ∧
        PaperLib.SbMetric.IsSMetric (exactSbDist S hS) := Iff.rfl

/-- A perturbed $S$-metric is equivalent to a perturbed $S_b$-metric with constant $s = 1$, and
hence to a perturbed extended $S_b$-metric with constant control function $1$. -/
theorem isPerturbedSMetric_iff_one {S hS : X → X → X → ℝ} :
    IsPerturbedSMetric S hS ↔ IsPerturbedSbMetric 1 S hS := by
  simp only [isPerturbedSMetric_iff, isPerturbedSbMetric_iff,
    PaperLib.SbMetric.isSMetric_iff_isSbMetric_one]

end PerturbedExtendedSbMetric

end Papers.arxiv_2512_21341
