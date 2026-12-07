module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayesha Javed, Koondanibha Mitra, Iuliu
   Sorin Pop, "Robust, fast, and adaptive splitting schemes for nonlinear doubly-degenerate
   diffusion equations", arXiv:2508.07420 (v1), https://arxiv.org/abs/2508.07420v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2508_07420.Spaces
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Standing Assumptions, Weak Formulations, and Weight Schemes (`arXiv:2508.07420`, §§2.2–2.4)

This module formalizes the standing assumptions on $\Phi$, $(b, B)$, $\bm{F}$, $f$, and $u_0$,
Nemytskii and multiplication operators on $L^2(\Omega)$, the weak formulations of the implicit
Euler step (Problem 1) and double-splitting linearization (Problem 2), and the Newton, L-scheme,
and M-scheme weights from Sections 2.2–2.4 of Javed, Mitra, and Pop (`arXiv:2508.07420v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_07420.IsDiffusionPhi`, `IsSplittingPair`, `IsLinearlyCoercive`,
  `IsAdvectionFlux`, `IsValidInitialData`, `HasExtraRegularity`: standing assumptions `(A.1a)`,
  `(A.1b)`, `(A.2)`, `(A.3)`, and `(B.1)`.
* `Papers.arxiv_2508_07420.liftL2Scalar`, `liftL2Vec`, `mulWeightL2`, `IsPosBoundedWeight`:
  Nemytskii composition and bounded-weight multiplication operators on $L^2(\Omega)$.
* `Papers.arxiv_2508_07420.IsTimeDiscreteWeakSolution`, `IsLinearizedWeakSolution`: weak
  formulations of the Euler-implicit step (Problem 1) and double-splitting linearization
  (Problem 2).
* `Papers.arxiv_2508_07420.newtonWeight`, `lSchemeWeight`, `mSchemeWeight`: linearization
  weights from Table 1 (`tab:1`) and reductions between schemes.

## Source correspondence

* `main.tex:409-466`: standing hypotheses on $\Phi$, $(b, B)$, $\bm{F}$, $f$,
  and $u_0$.
* `main.tex:506-568`: weak formulations of time-discrete and linearized systems.
* `main.tex:595-646`: Newton, L-scheme, and M-scheme
  coefficient choices and no-splitting reductions.

## Formalization Notes

* `IsSplittingPair` matches Condition `(1.2)` and Assumption `(A.1b)` (`main.tex:189, 419-421`)
  literally without imposing strict monotonicity of $B$ on $(-\infty, 0]$ (so constant-$0$
  negative extensions such as the Section 5.2 splitting `paperToyCapB` satisfy `IsSplittingPair`).
  Well-posedness (`WellPosedness.lean`) requires `IsLinearlyCoercive B` for existence with general
  distributional sources $f \in H^{-1}(\Omega)$, while uniqueness and nonnegativity hold on every
  `IsSplittingPair` without `StrictMono B`. Likewise, Lemma 3.6, Theorem 3.1, and Theorem 3.3
  (`ConvergenceCriteria.lean`, `MSchemeConvergence.lean`) hold under `(hΦ : IsDiffusionPhi ω Φ)`
  and a.e. nonnegativity of the exact solution (`0 ≤ᵐ zS z`), without `StrictMono B`. See companion
  modules and `README.md#formalization-notes` for statement-level notes on Remark 2.1, Lemma 2.4,
  Proposition 2.5, Proposition 3.7, Lemma 3.8, Theorem 3.3, and Remark 3.4.
-/

public section

namespace Papers.arxiv_2508_07420

open Bornology Filter InnerProductSpace MeasureTheory Metric Set TopologicalSpace TauCeti
open scoped ENNReal NNReal RealInnerProductSpace


section Assumptions

/-- Open admissibility interval $(0, \omega)$ for $\omega \in \{1, \infty\}$. -/
def admissibleOpen (ω : EReal) : Set ℝ :=
  { u : ℝ | 0 < u ∧ (u : EReal) < ω }

/-- Half-open admissibility interval $[0, \omega)$ for $\omega \in \{1, \infty\}$. -/
def admissibleHalfOpen (ω : EReal) : Set ℝ :=
  { u : ℝ | 0 ≤ u ∧ (u : EReal) < ω }

@[simp]
theorem mem_admissibleOpen_iff {ω : EReal} {u : ℝ} :
    u ∈ admissibleOpen ω ↔ 0 < u ∧ (u : EReal) < ω := by
  unfold admissibleOpen; rfl

@[simp]
theorem mem_admissibleHalfOpen_iff {ω : EReal} {u : ℝ} :
    u ∈ admissibleHalfOpen ω ↔ 0 ≤ u ∧ (u : EReal) < ω := by
  unfold admissibleHalfOpen; rfl

theorem admissibleOpen_subset_admissibleHalfOpen (ω : EReal) :
    admissibleOpen ω ⊆ admissibleHalfOpen ω := fun _ hu ↦ ⟨hu.1.le, hu.2⟩

theorem zero_mem_admissibleHalfOpen {ω : EReal} (hω : ω = 1 ∨ ω = ⊤) :
    (0 : ℝ) ∈ admissibleHalfOpen ω := by
  rw [mem_admissibleHalfOpen_iff]
  rcases hω with rfl | rfl
  · exact ⟨le_rfl, by norm_cast⟩
  · exact ⟨le_rfl, EReal.coe_lt_top 0⟩

/-- **Assumption (A.1a)** (`ass:A1a`, `main.tex:412-418`): $\omega \in \{1, \infty\}$, and
$\Phi : [0, \omega) \to [0, \infty)$ is locally Lipschitz on $[0, \omega)$, a.e. differentiable
and strictly increasing on $(0, \omega)$, with $\Phi(0) = 0$, and either $\Phi'(0^+) > 0$ or
$\Phi$ is convex on $[0, \delta)$ for some $\delta > 0$. -/
structure IsDiffusionPhi (ω : EReal) (Φ : ℝ → ℝ) : Prop where
  /-- Either $\omega = 1$ (concentration) or $\omega = \infty$ (density). -/
  omega_cases : ω = 1 ∨ ω = ⊤
  /-- $\Phi$ takes nonnegative values on $[0, \omega)$. -/
  nonneg_on : ∀ u ∈ admissibleHalfOpen ω, 0 ≤ Φ u
  /-- $\Phi$ is locally Lipschitz on $[0, \omega)$. -/
  locallyLipschitz_on : ∀ K ⊆ admissibleHalfOpen ω, IsCompact K → ∃ L : ℝ≥0, LipschitzOnWith L Φ K
  /-- $\Phi$ is almost everywhere differentiable on $(0, \omega)$. -/
  ae_differentiable_on : ∀ᵐ u ∂volume.restrict (admissibleOpen ω), DifferentiableAt ℝ Φ u
  /-- $\Phi$ is strictly increasing on $(0, \omega)$. -/
  strictMonoOn : StrictMonoOn Φ (admissibleOpen ω)
  /-- Normalization $\Phi(0) = 0$. -/
  map_zero : Φ 0 = 0
  /-- Behavior near $0$: either positive right derivative at $0$ or right-neighborhood convexity. -/
  zero_regularity :
    (∃ α > 0, HasDerivWithinAt Φ α (Ici 0) 0) ∨
      (∃ δ > 0, Ico (0 : ℝ) δ ⊆ admissibleHalfOpen ω ∧ ConvexOn ℝ (Ico 0 δ) Φ)

/-- **Assumption (A.1b) & Condition (1.2)** (`ass:A1b`, `eq:condition`, `main.tex:189, 419-421`):
splitting functions $b, B \in C^1(\mathbb{R})$ with $b(0) = B(0) = 0$, $0 \le b', B' \le 1$,
$b' + B' \ge 1$, and compatibility $(b(s), B(s)) \in \tilde{\Phi}$ on $[0, \infty)$ (matching
$B(s) = \Phi(b(s))$ whenever $b(s) < \omega$, and $B(s) \ge \Phi(u)$ for all $u \in [0, \omega)$ at
the multivalued saturation endpoint $b(s) = \omega$). -/
structure IsSplittingPair (ω : EReal) (Φ b B : ℝ → ℝ) : Prop where
  /-- $b \in C^1(\mathbb{R})$. -/
  contDiff_b : ContDiff ℝ 1 b
  /-- $B \in C^1(\mathbb{R})$. -/
  contDiff_B : ContDiff ℝ 1 B
  /-- Normalization $b(0) = 0$. -/
  b_zero : b 0 = 0
  /-- Normalization $B(0) = 0$. -/
  B_zero : B 0 = 0
  /-- Nonnegativity $0 \le b'(s)$ on $\mathbb{R}$. -/
  deriv_b_nonneg : ∀ s, 0 ≤ deriv b s
  /-- Upper bound $b'(s) \le 1$ on $\mathbb{R}$. -/
  deriv_b_le_one : ∀ s, deriv b s ≤ 1
  /-- Nonnegativity $0 \le B'(s)$ on $\mathbb{R}$. -/
  deriv_B_nonneg : ∀ s, 0 ≤ deriv B s
  /-- Upper bound $B'(s) \le 1$ on $\mathbb{R}$. -/
  deriv_B_le_one : ∀ s, deriv B s ≤ 1
  /-- Non-simultaneous degeneracy $b'(s) + B'(s) \ge 1$ on $\mathbb{R}$. -/
  deriv_sum_ge_one : ∀ s, 1 ≤ deriv b s + deriv B s
  /-- Range bound $b(s) \le \omega$ for $s \ge 0$. -/
  b_le_omega : ∀ s, 0 ≤ s → (b s : EReal) ≤ ω
  /-- Graph relation $B(s) = \Phi(b(s))$ whenever $s \ge 0$ and $b(s) < \omega$. -/
  comp_eq_of_lt : ∀ s, 0 ≤ s → (b s : EReal) < ω → B s = Φ (b s)
  /-- Multivalued extension bound $B(s) \ge \Phi_{\mathrm{M}}$ when $s \ge 0$ and $b(s) = \omega$.
  -/
  ge_of_eq_omega : ∀ s, 0 ≤ s → (b s : EReal) = ω → ∀ u ∈ admissibleHalfOpen ω, Φ u ≤ B s

namespace IsSplittingPair

theorem monotone_b {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B) :
    Monotone b :=
  monotone_of_deriv_nonneg (h.contDiff_b.differentiable one_ne_zero) h.deriv_b_nonneg

theorem monotone_B {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B) :
    Monotone B :=
  monotone_of_deriv_nonneg (h.contDiff_B.differentiable one_ne_zero) h.deriv_B_nonneg

theorem lipschitzWith_b {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B) :
    LipschitzWith 1 b := by
  refine lipschitzWith_of_nnNorm_deriv_le (h.contDiff_b.differentiable one_ne_zero) fun s ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one, abs_le]
  exact ⟨by linarith [h.deriv_b_nonneg s], h.deriv_b_le_one s⟩

theorem lipschitzWith_B {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B) :
    LipschitzWith 1 B := by
  refine lipschitzWith_of_nnNorm_deriv_le (h.contDiff_B.differentiable one_ne_zero) fun s ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one, abs_le]
  exact ⟨by linarith [h.deriv_B_nonneg s], h.deriv_B_le_one s⟩

theorem abs_b_le {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B) (s : ℝ) :
    |b s| ≤ |s| := by
  simpa [h.b_zero, Real.dist_eq] using h.lipschitzWith_b.dist_le_mul s 0

theorem abs_B_le {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B) (s : ℝ) :
    |B s| ≤ |s| := by
  simpa [h.B_zero, Real.dist_eq] using h.lipschitzWith_B.dist_le_mul s 0

theorem diffQuot_b_mem_Icc {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B)
    (t v : ℝ) : diffQuot b t v ∈ Icc (0 : ℝ) 1 :=
  diffQuot_mem_Icc_of_deriv_mem_Icc h.contDiff_b h.deriv_b_nonneg h.deriv_b_le_one t v

theorem diffQuot_B_mem_Icc {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B)
    (t v : ℝ) : diffQuot B t v ∈ Icc (0 : ℝ) 1 :=
  diffQuot_mem_Icc_of_deriv_mem_Icc h.contDiff_B h.deriv_B_nonneg h.deriv_B_le_one t v

theorem one_le_diffQuot_b_add_diffQuot_B {ω : EReal} {Φ b B : ℝ → ℝ}
    (h : IsSplittingPair ω Φ b B) (t v : ℝ) :
    1 ≤ diffQuot b t v + diffQuot B t v := by
  have hsum : ContDiff ℝ 1 (fun s ↦ b s + B s) := h.contDiff_b.add h.contDiff_B
  obtain ⟨υ, -, hυ⟩ := exists_mem_uIcc_deriv_eq_diffQuot hsum t v
  have hd : deriv (fun s ↦ b s + B s) υ = deriv b υ + deriv B υ :=
    deriv_add (h.contDiff_b.differentiable one_ne_zero υ)
      (h.contDiff_B.differentiable one_ne_zero υ)
  rw [← diffQuot_add (h.contDiff_b.differentiable one_ne_zero)
    (h.contDiff_B.differentiable one_ne_zero), ← hυ, hd]
  exact h.deriv_sum_ge_one υ

theorem strictMono_add {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B) :
    StrictMono (fun r ↦ b r + B r) := by
  refine strictMono_of_deriv_pos fun s ↦ ?_
  rw [show (fun r ↦ b r + B r) = b + B from rfl,
    deriv_add (h.contDiff_b.differentiable one_ne_zero s)
      (h.contDiff_B.differentiable one_ne_zero s)]
  linarith [h.deriv_sum_ge_one s]

theorem eq_of_b_eq_of_B_eq {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B)
    {s₁ s₂ : ℝ} (hb : b s₁ = b s₂) (hB : B s₁ = B s₂) : s₁ = s₂ :=
  h.strictMono_add.injective (by simp [hb, hB])

theorem nonneg_of_b_nonneg_of_B_nonneg {ω : EReal} {Φ b B : ℝ → ℝ} (h : IsSplittingPair ω Φ b B)
    {s : ℝ} (hb : 0 ≤ b s) (hB : 0 ≤ B s) : 0 ≤ s := by
  have hle : b 0 + B 0 ≤ b s + B s := by simpa [h.b_zero, h.B_zero] using add_nonneg hb hB
  exact h.strictMono_add.le_iff_le.mp hle

theorem strictMonoOn_B_nonneg {ω : EReal} {Φ b B : ℝ → ℝ}
    (hΦ : IsDiffusionPhi ω Φ) (h : IsSplittingPair ω Φ b B) :
    StrictMonoOn B (Ici 0) := by
  intro s₁ hs₁ s₂ hs₂ hs
  rcases eq_or_lt_of_le (h.monotone_b hs.le) with hb_eq | hb_lt
  · have hq := h.one_le_diffQuot_b_add_diffQuot_B s₂ s₁
    rw [diffQuot_of_ne b hs.ne', diffQuot_of_ne B hs.ne', hb_eq, sub_self, zero_div,
      zero_add, le_div_iff₀ (sub_pos.mpr hs)] at hq
    linarith
  · have hb1_nonneg : 0 ≤ b s₁ := h.b_zero ▸ h.monotone_b hs₁
    have hb1_lt : (b s₁ : EReal) < ω :=
      lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hb_lt) (h.b_le_omega s₂ hs₂)
    rw [h.comp_eq_of_lt s₁ hs₁ hb1_lt]
    have hphi_lt : ∀ {u v : ℝ}, u ∈ admissibleHalfOpen ω → v ∈ admissibleOpen ω →
        u < v → Φ u < Φ v := by
      intro u v hu hv huv
      rw [mem_admissibleHalfOpen_iff] at hu
      rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
      · have hw_om : ((v / 2 : ℝ) : EReal) < ω :=
          (EReal.coe_lt_coe_iff.mpr (half_lt_self huv)).trans hv.2
        have hm_half : v / 2 ∈ admissibleHalfOpen ω :=
          mem_admissibleHalfOpen_iff.mpr ⟨(half_pos huv).le, hw_om⟩
        have hm_open : v / 2 ∈ admissibleOpen ω :=
          mem_admissibleOpen_iff.mpr ⟨half_pos huv, hw_om⟩
        exact (hΦ.map_zero.trans_le (hΦ.nonneg_on (v / 2) hm_half)).trans_lt
          (hΦ.strictMonoOn hm_open hv (half_lt_self huv))
      · exact hΦ.strictMonoOn (mem_admissibleOpen_iff.mpr ⟨hu_pos, hu.2⟩) hv huv
    rcases lt_or_eq_of_le (h.b_le_omega s₂ hs₂) with hb2_lt | hb2_eq
    · rw [h.comp_eq_of_lt s₂ hs₂ hb2_lt]
      exact hphi_lt (mem_admissibleHalfOpen_iff.mpr ⟨hb1_nonneg, hb1_lt⟩)
        (mem_admissibleOpen_iff.mpr ⟨hb1_nonneg.trans_lt hb_lt, hb2_lt⟩) hb_lt
    · set m := (b s₁ + b s₂) / 2
      have hm_lt : (m : EReal) < ω := by
        rw [← hb2_eq]
        exact EReal.coe_lt_coe_iff.mpr (by dsimp [m]; linarith)
      have hm_open : m ∈ admissibleOpen ω :=
        mem_admissibleOpen_iff.mpr ⟨by dsimp [m]; linarith, hm_lt⟩
      have hm_half : m ∈ admissibleHalfOpen ω := admissibleOpen_subset_admissibleHalfOpen ω hm_open
      exact (hphi_lt (mem_admissibleHalfOpen_iff.mpr ⟨hb1_nonneg, hb1_lt⟩) hm_open
        (by dsimp [m]; linarith)).trans_le (h.ge_of_eq_omega s₂ hs₂ hb2_eq m hm_half)

end IsSplittingPair

/-- **Linear coercivity of $B$**: $|B(s)| \ge c_B |s| - C_B$ for constants $c_B > 0$ and
$C_B \ge 0$, guaranteeing properness of $s \mapsto B(s)$ on $L^2(\Omega)$ for general distributional
sources $f \in H^{-1}(\Omega)$. -/
def IsLinearlyCoercive (B : ℝ → ℝ) : Prop :=
  ∃ c_B > 0, ∃ C_B ≥ 0, ∀ s : ℝ, c_B * |s| - C_B ≤ |B s|

theorem isLinearlyCoercive_iff (B : ℝ → ℝ) :
    IsLinearlyCoercive B ↔ ∃ c_B > 0, ∃ C_B ≥ 0, ∀ s : ℝ, c_B * |s| - C_B ≤ |B s| := by
  unfold IsLinearlyCoercive; rfl

/-- **Assumption (A.2)** (`A.2`, `main.tex:427-430`) in splitted form (`main.tex:782`): for some
$L_F > 0$, the advective flux $\bm{F} : \mathbb{R} \to \mathbb{R}^d$ satisfies both the
$\Phi$-coupled estimate $\|\bm{F}(u) - \bm{F}(v)\|^2 \le L_F |u - v| |\Phi(u) - \Phi(v)|$ on
$(0, \omega)$ and its global splitted consequence
$\|\bm{F}(b(s_1)) - \bm{F}(b(s_2))\|^2 \le L_F |b(s_1) - b(s_2)| |B(s_1) - B(s_2)|$ on
$\mathbb{R}$ (which follows automatically when $\bm{F}$ is extended constantly outside
$(0, \omega)$ as in `main.tex:434`). -/
structure IsAdvectionFlux {d : ℕ} (ω : EReal) (Φ b B : ℝ → ℝ)
    (F : ℝ → EuclideanSpace ℝ (Fin d)) (L_F : ℝ) : Prop where
  /-- Positive flux-coupling constant $L_F > 0$. -/
  L_F_pos : 0 < L_F
  /-- Coupling estimate on $(0, \omega)$ (`main.tex:429`). -/
  norm_sub_sq_le_on : ∀ u ∈ admissibleOpen ω, ∀ v ∈ admissibleOpen ω,
    ‖F u - F v‖ ^ 2 ≤ L_F * |u - v| * |Φ u - Φ v|
  /-- Splitted coupling estimate on $\mathbb{R}$ (`main.tex:782`). -/
  norm_comp_b_sub_sq_le : ∀ s₁ s₂ : ℝ,
    ‖F (b s₁) - F (b s₂)‖ ^ 2 ≤ L_F * |b s₁ - b s₂| * |B s₁ - B s₂|

theorem IsAdvectionFlux.lipschitzWith_comp_b {d : ℕ} {ω : EReal} {Φ b B : ℝ → ℝ}
    {F : ℝ → EuclideanSpace ℝ (Fin d)} {L_F : ℝ}
    (hsplit : IsSplittingPair ω Φ b B) (hF : IsAdvectionFlux ω Φ b B F L_F) :
    LipschitzWith (Real.toNNReal (Real.sqrt L_F)) (fun s ↦ F (b s)) := by
  intro s₁ s₂
  rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg L_F)]
  have h1 := hF.norm_comp_b_sub_sq_le s₁ s₂
  have hb : |b s₁ - b s₂| ≤ |s₁ - s₂| := by
    simpa [Real.dist_eq] using hsplit.lipschitzWith_b.dist_le_mul s₁ s₂
  have hB : |B s₁ - B s₂| ≤ |s₁ - s₂| := by
    simpa [Real.dist_eq] using hsplit.lipschitzWith_B.dist_le_mul s₁ s₂
  have h2 : L_F * |b s₁ - b s₂| * |B s₁ - B s₂| ≤ (Real.sqrt L_F * |s₁ - s₂|) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hF.L_F_pos.le, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hF.L_F_pos.le
    rw [sq]
    exact mul_le_mul hb hB (abs_nonneg _) (abs_nonneg _)
  exact le_of_sq_le_sq (h1.trans h2) (by positivity)

/-- **Assumption (A.3)** (`ass:u0`, `main.tex:432`): $u_0 \in L^\infty(\Omega)$ satisfies
$0 \le u_0(x) \le \omega - \varepsilon$ a.e. (with $\varepsilon > 0$ when $\Phi$ is unbounded on
$[0, \omega)$ and $\omega = 1$, or $0 \le u_0(x) \le M_0 < \infty$ when $\omega = \infty$). -/
structure IsValidInitialData {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (ω : EReal) (Φ : ℝ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Essential boundedness $u_0 \in L^\infty(\Omega)$. -/
  memLp_top : MemLp u₀ ∞ (DomainMeasure Ω)
  /-- Almost-everywhere nonnegativity $0 \le u_0(x)$. -/
  ae_nonneg : ∀ᵐ x ∂DomainMeasure Ω, 0 ≤ u₀ x
  /-- Almost-everywhere upper bound separated from any singular blowup at $\omega$. -/
  ae_upper :
    (∃ M_Φ : ℝ, ∀ u ∈ admissibleHalfOpen ω, Φ u ≤ M_Φ) ∧
        (∀ᵐ x ∂DomainMeasure Ω, (u₀ x : EReal) ≤ ω) ∨
      ∃ ε > 0, ∀ᵐ x ∂DomainMeasure Ω, ((u₀ x + ε : ℝ) : EReal) ≤ ω

/-- **Assumption (B.1)** (`ass:Bphi`, `main.tex:457-466`): $\Phi$ is $C^1$ on $(0, \omega)$ with
locally Lipschitz derivative on $(0, \omega)$, and there exists a transition point
$u^* \in (0, \omega)$ with $\Phi'(u) \le 1$ on $(0, u^*)$, $\Phi'(u^*) = 1$, and $\Phi'(u) \ge 1$
on $(u^*, \omega)$. -/
structure HasExtraRegularity (ω : EReal) (Φ : ℝ → ℝ) (uStar : ℝ) : Prop where
  /-- Transition point $u^* \in (0, \omega)$. -/
  uStar_mem : uStar ∈ admissibleOpen ω
  /-- Differentiability of $\Phi$ across $(0, \omega)$. -/
  differentiableOn : DifferentiableOn ℝ Φ (admissibleOpen ω)
  /-- Local Lipschitz continuity of $\Phi'$ on compact subsets of $(0, \omega)$. -/
  locallyLipschitz_deriv : ∀ K ⊆ admissibleOpen ω, IsCompact K →
    ∃ L : ℝ≥0, LipschitzOnWith L (deriv Φ) K
  /-- Sub-unit slope $\Phi'(u) \le 1$ on $(0, u^*)$. -/
  deriv_le_one : ∀ u, 0 < u → u < uStar → deriv Φ u ≤ 1
  /-- Unit slope $\Phi'(u^*) = 1$ at $u^*$. -/
  deriv_at_uStar : deriv Φ uStar = 1
  /-- Super-unit slope $\Phi'(u) \ge 1$ on $(u^*, \omega)$. -/
  deriv_ge_one : ∀ u, uStar < u → (u : EReal) < ω → 1 ≤ deriv Φ u

end Assumptions

/-! ### Nemytskii Composition and Bounded-Weight Multiplication on $L^2(\Omega)$ -/

section L2Operators

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Scalar Nemytskii lift $s \mapsto g \circ s$ on $L^2(\Omega)$ (returning $0$ outside `MemLp`). -/
noncomputable def liftL2Scalar (g : ℝ → ℝ) (s : L2Space Ω) : L2Space Ω := by
  classical
  exact if h : MemLp (fun x ↦ g (s x)) 2 (DomainMeasure Ω) then h.toLp (fun x ↦ g (s x)) else 0

/-- Vector Nemytskii lift $s \mapsto G \circ s$ from $L^2(\Omega)$ to $L^2(\Omega; \mathbb{R}^d)$.
-/
noncomputable def liftL2Vec (G : ℝ → EuclideanSpace ℝ (Fin d)) (s : L2Space Ω) :
    L2VecSpace Ω := by
  classical
  exact if h : MemLp (fun x ↦ G (s x)) 2 (DomainMeasure Ω) then h.toLp (fun x ↦ G (s x)) else 0

/-- Pointwise multiplication $s \mapsto L \cdot s$ on $L^2(\Omega)$ by a weight $L : \mathbb{R}^d
\to \mathbb{R}$. -/
noncomputable def mulWeightL2 (L : EuclideanSpace ℝ (Fin d) → ℝ) (s : L2Space Ω) :
    L2Space Ω := by
  classical
  exact if h : MemLp (fun x ↦ L x * s x) 2 (DomainMeasure Ω) then h.toLp (fun x ↦ L x * s x)
    else 0

theorem memLp_comp_of_lipschitz_zero {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hg0 : g 0 = 0) (s : L2Space Ω) :
    MemLp (fun x ↦ g (s x)) 2 (DomainMeasure Ω) := by
  refine MemLp.of_le_mul (Lp.memLp s) (hg.continuous.comp_aestronglyMeasurable
    (Lp.aestronglyMeasurable s)) (c := K) ?_
  filter_upwards with x
  have h := hg.dist_le_mul (s x) 0
  simpa [hg0, Real.dist_eq] using h

theorem coeFn_liftL2Scalar_of_memLp {g : ℝ → ℝ} {s : L2Space Ω}
    (h : MemLp (fun x ↦ g (s x)) 2 (DomainMeasure Ω)) :
    (liftL2Scalar g s : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω] fun x ↦ g (s x) := by
  unfold liftL2Scalar
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.coeFn_toLp

theorem coeFn_liftL2Scalar_of_lipschitz_zero {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hg0 : g 0 = 0) (s : L2Space Ω) :
    (liftL2Scalar g s : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω] fun x ↦ g (s x) :=
  coeFn_liftL2Scalar_of_memLp (memLp_comp_of_lipschitz_zero hg hg0 s)

theorem norm_liftL2Scalar_sub_le {g : ℝ → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g)
    (hg0 : g 0 = 0) (s₁ s₂ : L2Space Ω) :
    ‖liftL2Scalar g s₁ - liftL2Scalar g s₂‖ ≤ (K : ℝ) * ‖s₁ - s₂‖ := by
  have h1 := coeFn_liftL2Scalar_of_lipschitz_zero hg hg0 s₁
  have h2 := coeFn_liftL2Scalar_of_lipschitz_zero hg hg0 s₂
  have hsub : ((liftL2Scalar g s₁ - liftL2Scalar g s₂ : L2Space Ω) :
      EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω] fun x ↦ g (s₁ x) - g (s₂ x) := by
    filter_upwards [Lp.coeFn_sub (liftL2Scalar g s₁) (liftL2Scalar g s₂), h1, h2] with x hx ha hb
    rw [hx, Pi.sub_apply, ha, hb]
  have hdom : ∀ᵐ x ∂DomainMeasure Ω,
      ‖g (s₁ x) - g (s₂ x)‖₊ ≤ K * ‖((s₁ - s₂ : L2Space Ω) : _ → ℝ) x‖₊ := by
    filter_upwards [Lp.coeFn_sub s₁ s₂] with x hx
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, coe_nnNorm]
    change ‖g (s₁ x) - g (s₂ x)‖ ≤ (K : ℝ) * ‖((s₁ - s₂ : L2Space Ω) : _ → ℝ) x‖
    rw [hx, Pi.sub_apply, Real.norm_eq_abs, Real.norm_eq_abs, ← Real.dist_eq, ← Real.dist_eq]
    exact hg.dist_le_mul (s₁ x) (s₂ x)
  have hmeas : AEStronglyMeasurable (fun x ↦ g (s₁ x) - g (s₂ x)) (DomainMeasure Ω) :=
    (hg.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable s₁)).sub
      (hg.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable s₂))
  have heLp : eLpNorm (liftL2Scalar g s₁ - liftL2Scalar g s₂) 2 (DomainMeasure Ω) ≤
      K • eLpNorm (s₁ - s₂) 2 (DomainMeasure Ω) := by
    rw [eLpNorm_congr_ae hsub]
    exact eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul hmeas hdom 2
  rw [Lp.norm_def, Lp.norm_def]
  have hfin : (K : ℝ≥0∞) * eLpNorm (s₁ - s₂) 2 (DomainMeasure Ω) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top (s₁ - s₂))
  rw [ENNReal.smul_def, smul_eq_mul] at heLp
  exact (ENNReal.toReal_mono hfin heLp).trans_eq (by rw [ENNReal.toReal_mul, ENNReal.coe_toReal])

theorem memLp_vec_comp_of_lipschitz_bdd {G : ℝ → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hG : LipschitzWith K G) (s : L2Space Ω) :
    MemLp (fun x ↦ G (s x)) 2 (DomainMeasure Ω) := by
  have : IsFiniteMeasure (DomainMeasure Ω) := isFiniteMeasure_domainMeasure hΩ_bdd
  have h0 : MemLp (fun _ : EuclideanSpace ℝ (Fin d) ↦ G 0) 2 (DomainMeasure Ω) :=
    memLp_const (G 0)
  have hdiff : MemLp (fun x ↦ G (s x) - G 0) 2 (DomainMeasure Ω) := by
    refine MemLp.of_le_mul (Lp.memLp s)
      ((hG.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable s)).sub
        aestronglyMeasurable_const) (c := K) ?_
    filter_upwards with x
    simpa [dist_eq_norm, Real.dist_eq] using hG.dist_le_mul (s x) 0
  have hsum := hdiff.add h0
  refine hsum.congr_norm (hG.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable s)) ?_
  filter_upwards with x
  simp [Pi.add_apply]

theorem coeFn_liftL2Vec_of_memLp {G : ℝ → EuclideanSpace ℝ (Fin d)} {s : L2Space Ω}
    (h : MemLp (fun x ↦ G (s x)) 2 (DomainMeasure Ω)) :
    (liftL2Vec G s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[DomainMeasure Ω]
      fun x ↦ G (s x) := by
  unfold liftL2Vec
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact h.coeFn_toLp

theorem coeFn_liftL2Vec_of_lipschitz_bdd {G : ℝ → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hG : LipschitzWith K G) (s : L2Space Ω) :
    (liftL2Vec G s : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =ᵐ[DomainMeasure Ω]
      fun x ↦ G (s x) :=
  coeFn_liftL2Vec_of_memLp (memLp_vec_comp_of_lipschitz_bdd hΩ_bdd hG s)

/-- Uniformly positive and bounded measurable weight $0 < c \le L(x) \le M$ a.e. on $\Omega$. -/
structure IsPosBoundedWeight (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (c M : ℝ) (L : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Strictly positive lower bound $0 < c$. -/
  c_pos : 0 < c
  /-- Ordering $c \le M$. -/
  c_le_M : c ≤ M
  /-- Almost-everywhere strong measurability of $L$ on $\Omega$. -/
  aestronglyMeasurable : AEStronglyMeasurable L (DomainMeasure Ω)
  /-- Almost-everywhere two-sided bound $c \le L(x) \le M$. -/
  ae_mem_Icc : ∀ᵐ x ∂DomainMeasure Ω, L x ∈ Icc c M

theorem IsPosBoundedWeight.memLp_mul {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) (s : L2Space Ω) :
    MemLp (fun x ↦ L x * s x) 2 (DomainMeasure Ω) := by
  have hM : 0 ≤ M := hL.c_pos.le.trans hL.c_le_M
  refine MemLp.of_le_mul (Lp.memLp s) (hL.aestronglyMeasurable.mul (Lp.aestronglyMeasurable s))
    (c := Real.toNNReal M) ?_
  filter_upwards [hL.ae_mem_Icc] with x hx
  rw [Real.coe_toNNReal M hM, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
    abs_of_pos (hL.c_pos.trans_le hx.1)]
  exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)

theorem coeFn_mulWeightL2 {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) (s : L2Space Ω) :
    (mulWeightL2 L s : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[DomainMeasure Ω]
      fun x ↦ L x * s x := by
  have hm := hL.memLp_mul s
  unfold mulWeightL2
  rw [dite_eq_left_of_eq_true (eq_true hm)]
  exact hm.coeFn_toLp

theorem norm_mulWeightL2_le {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) (s : L2Space Ω) :
    ‖mulWeightL2 L s‖ ≤ M * ‖s‖ := by
  have hM : 0 ≤ M := hL.c_pos.le.trans hL.c_le_M
  have hdom : ∀ᵐ x ∂DomainMeasure Ω,
      ‖(mulWeightL2 L s : _ → ℝ) x‖₊ ≤ Real.toNNReal M * ‖s x‖₊ := by
    filter_upwards [coeFn_mulWeightL2 hL s, hL.ae_mem_Icc] with x hx hmem
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_mul, coe_nnNorm, hx,
      Real.coe_toNNReal M hM, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_pos (hL.c_pos.trans_le hmem.1)]
    exact mul_le_mul_of_nonneg_right hmem.2 (abs_nonneg _)
  have heLp := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    (Lp.aestronglyMeasurable (mulWeightL2 L s)) hdom 2
  rw [Lp.norm_def, Lp.norm_def]
  have hfin : (Real.toNNReal M : ℝ≥0∞) * eLpNorm s 2 (DomainMeasure Ω) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (Lp.eLpNorm_ne_top s)
  rw [ENNReal.smul_def, smul_eq_mul] at heLp
  exact (ENNReal.toReal_mono hfin heLp).trans_eq (by
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal, Real.coe_toNNReal M hM])

theorem mulWeightL2_sub {c M : ℝ} {L : EuclideanSpace ℝ (Fin d) → ℝ}
    (hL : IsPosBoundedWeight Ω c M L) (s₁ s₂ : L2Space Ω) :
    mulWeightL2 L (s₁ - s₂) = mulWeightL2 L s₁ - mulWeightL2 L s₂ := by
  ext1
  filter_upwards [coeFn_mulWeightL2 hL (s₁ - s₂), Lp.coeFn_sub s₁ s₂,
    coeFn_mulWeightL2 hL s₁, coeFn_mulWeightL2 hL s₂,
    Lp.coeFn_sub (mulWeightL2 L s₁) (mulWeightL2 L s₂)] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.sub_apply, h5, Pi.sub_apply, h3, h4]
  ring

theorem isPosBoundedWeight_const {c : ℝ} (hc : 0 < c) :
    IsPosBoundedWeight Ω c c (fun _ ↦ c) where
  c_pos := hc
  c_le_M := le_rfl
  aestronglyMeasurable := aestronglyMeasurable_const
  ae_mem_Icc := Eventually.of_forall fun _ ↦ ⟨le_rfl, le_rfl⟩

end L2Operators

/-! ### Section 2.3 & 2.4: Weak Formulations and Iterative Linearization Schemes -/

section WeakFormulations

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Weak formulation of the time-discrete system**: a triple $z_n = (s_n, u_n, w_n) \in
\mathcal{Z}$ solves the implicit Euler step at time $t_n$ if for all
$(\psi, \phi, \varphi) \in \mathcal{Z}$,
$\langle \frac{1}{\tau}(u_n - u_{n-1}), \varphi \rangle + \langle \nabla w_n, \nabla \varphi
\rangle = \langle \bm{F}(b(s_n)), \nabla \varphi \rangle + \langle f, \varphi \rangle$,
$\langle u_n, \phi \rangle = \langle b(s_n), \phi \rangle$, and
$\langle w_n, \psi \rangle = \langle B(s_n), \psi \rangle$. -/
def IsTimeDiscreteWeakSolution (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (τ : ℝ) (z : ZSpace Ω) : Prop :=
  (∀ φ : H10Space Ω,
    ⟪(1 / τ : ℝ) • (zU z - uPrev), h10Value φ⟫_ℝ + ⟪h10Grad (zW z), h10Grad φ⟫_ℝ =
      ⟪liftL2Vec (fun r ↦ F (b r)) (zS z), h10Grad φ⟫_ℝ + f φ) ∧
  (∀ ϕ : L2Space Ω, ⟪zU z, ϕ⟫_ℝ = ⟪liftL2Scalar b (zS z), ϕ⟫_ℝ) ∧
  (∀ ψ : L2Space Ω, ⟪h10Value (zW z), ψ⟫_ℝ = ⟪liftL2Scalar B (zS z), ψ⟫_ℝ)

theorem isTimeDiscreteWeakSolution_iff (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev : L2Space Ω) (τ : ℝ) (z : ZSpace Ω) :
    IsTimeDiscreteWeakSolution b B F f uPrev τ z ↔
      (∀ φ : H10Space Ω,
        ⟪(1 / τ : ℝ) • (zU z - uPrev), h10Value φ⟫_ℝ + ⟪h10Grad (zW z), h10Grad φ⟫_ℝ =
          ⟪liftL2Vec (fun r ↦ F (b r)) (zS z), h10Grad φ⟫_ℝ + f φ) ∧
      (∀ ϕ : L2Space Ω, ⟪zU z, ϕ⟫_ℝ = ⟪liftL2Scalar b (zS z), ϕ⟫_ℝ) ∧
      (∀ ψ : L2Space Ω, ⟪h10Value (zW z), ψ⟫_ℝ = ⟪liftL2Scalar B (zS z), ψ⟫_ℝ) := by
  unfold IsTimeDiscreteWeakSolution; rfl

theorem IsTimeDiscreteWeakSolution.zU_eq {b B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} {z : ZSpace Ω}
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z) :
    zU z = liftL2Scalar b (zS z) :=
  ext_inner_right ℝ hz.2.1

theorem IsTimeDiscreteWeakSolution.zW_value_eq {b B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev : L2Space Ω} {τ : ℝ} {z : ZSpace Ω}
    (hz : IsTimeDiscreteWeakSolution b B F f uPrev τ z) :
    h10Value (zW z) = liftL2Scalar B (zS z) :=
  ext_inner_right ℝ hz.2.2

/-- **Weak formulation of the double-splitting linearization**: given previous iterate
$s_n^{i-1} \in L^2(\Omega)$ and weights $L_b, L_B : \Omega \to \mathbb{R}$, a triple
$z_n^i = (s_n^i, u_n^i, w_n^i) \in \mathcal{Z}$ solves the linearized step if all three
variational identities hold for every $(\psi, \phi, \varphi) \in \mathcal{Z}$. -/
def IsLinearizedWeakSolution (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev sPrev : L2Space Ω)
    (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z : ZSpace Ω) : Prop :=
  (∀ φ : H10Space Ω,
    ⟪(1 / τ : ℝ) • (zU z - uPrev), h10Value φ⟫_ℝ + ⟪h10Grad (zW z), h10Grad φ⟫_ℝ =
      ⟪liftL2Vec (fun r ↦ F (b r)) sPrev, h10Grad φ⟫_ℝ + f φ) ∧
  (∀ ϕ : L2Space Ω,
    ⟪zU z - liftL2Scalar b sPrev, ϕ⟫_ℝ = ⟪mulWeightL2 L_b (zS z - sPrev), ϕ⟫_ℝ) ∧
  (∀ ψ : L2Space Ω,
    ⟪h10Value (zW z) - liftL2Scalar B sPrev, ψ⟫_ℝ = ⟪mulWeightL2 L_B (zS z - sPrev), ψ⟫_ℝ)

theorem isLinearizedWeakSolution_iff (b B : ℝ → ℝ) (F : ℝ → EuclideanSpace ℝ (Fin d))
    (f : HMinusOneSpace Ω) (uPrev sPrev : L2Space Ω)
    (L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ) (τ : ℝ) (z : ZSpace Ω) :
    IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ z ↔
      (∀ φ : H10Space Ω,
        ⟪(1 / τ : ℝ) • (zU z - uPrev), h10Value φ⟫_ℝ + ⟪h10Grad (zW z), h10Grad φ⟫_ℝ =
          ⟪liftL2Vec (fun r ↦ F (b r)) sPrev, h10Grad φ⟫_ℝ + f φ) ∧
      (∀ ϕ : L2Space Ω,
        ⟪zU z - liftL2Scalar b sPrev, ϕ⟫_ℝ = ⟪mulWeightL2 L_b (zS z - sPrev), ϕ⟫_ℝ) ∧
      (∀ ψ : L2Space Ω,
        ⟪h10Value (zW z) - liftL2Scalar B sPrev, ψ⟫_ℝ =
          ⟪mulWeightL2 L_B (zS z - sPrev), ψ⟫_ℝ) := by
  unfold IsLinearizedWeakSolution; rfl

theorem IsLinearizedWeakSolution.zU_sub_eq {b B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev sPrev : L2Space Ω}
    {L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} {z : ZSpace Ω}
    (hz : IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ z) :
    zU z - liftL2Scalar b sPrev = mulWeightL2 L_b (zS z - sPrev) :=
  ext_inner_right ℝ hz.2.1

theorem IsLinearizedWeakSolution.zW_sub_eq {b B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev sPrev : L2Space Ω}
    {L_b L_B : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} {z : ZSpace Ω}
    (hz : IsLinearizedWeakSolution b B F f uPrev sPrev L_b L_B τ z) :
    h10Value (zW z) - liftL2Scalar B sPrev = mulWeightL2 L_B (zS z - sPrev) :=
  ext_inner_right ℝ hz.2.2

/-- **Newton scheme weight**: $L_{\rho, n}^i(x) = \rho'(s_n^{i-1}(x))$. -/
noncomputable def newtonWeight (ρ : ℝ → ℝ) (sPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv ρ (sPrev x)

theorem newtonWeight_def (ρ : ℝ → ℝ) (sPrev : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    newtonWeight ρ sPrev x = deriv ρ (sPrev x) := by
  unfold newtonWeight; rfl

/-- **L-scheme weight**: constant stabilization $L_{\rho, n}^i(x) = 1 + \epsilon$. -/
def lSchemeWeight (ε : ℝ) (_ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + ε

@[simp]
theorem lSchemeWeight_apply (ε : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    lSchemeWeight ε x = 1 + ε := by
  unfold lSchemeWeight; rfl

/-- **M-scheme scalar formula**:
$\min(\max(\rho'(\sigma) + M\tau, 2M\tau), 1 + \epsilon)$. -/
noncomputable def mSchemeScalar (ρ : ℝ → ℝ) (M τ ε σ : ℝ) : ℝ :=
  min (max (deriv ρ σ + M * τ) (2 * M * τ)) (1 + ε)

theorem mSchemeScalar_def (ρ : ℝ → ℝ) (M τ ε σ : ℝ) :
    mSchemeScalar ρ M τ ε σ = min (max (deriv ρ σ + M * τ) (2 * M * τ)) (1 + ε) := by
  unfold mSchemeScalar; rfl

/-- **M-scheme spatial weight**:
$L_{\rho, n}^i(x) = \min(\max(\rho'(s_n^{i-1}(x)) + M\tau, 2M\tau), 1 + \epsilon)$. -/
noncomputable def mSchemeWeight (ρ : ℝ → ℝ) (M τ ε : ℝ)
    (sPrev : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  mSchemeScalar ρ M τ ε (sPrev x)

@[simp]
theorem mSchemeWeight_apply (ρ : ℝ → ℝ) (M τ ε : ℝ)
    (sPrev : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    mSchemeWeight ρ M τ ε sPrev x = mSchemeScalar ρ M τ ε (sPrev x) := by
  unfold mSchemeWeight; rfl

/-- At $M = 0$ with $\epsilon \ge 0$ and $0 \le \rho' \le 1$, the M-scheme coincides with the
Newton weight. -/
theorem mSchemeWeight_zero_eq_newtonWeight {ρ : ℝ → ℝ}
    (h0 : ∀ s, 0 ≤ deriv ρ s) (h1 : ∀ s, deriv ρ s ≤ 1) (τ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (sPrev : EuclideanSpace ℝ (Fin d) → ℝ) :
    mSchemeWeight (d := d) ρ 0 τ ε sPrev = newtonWeight ρ sPrev := by
  ext x
  simp only [mSchemeWeight_apply, mSchemeScalar_def, newtonWeight_def, zero_mul, mul_zero, add_zero]
  rw [max_eq_left (h0 (sPrev x))]
  exact min_eq_left ((h1 (sPrev x)).trans (by linarith))

/-- Whenever $2M\tau \ge 1 + \epsilon$, the M-scheme reduces identically to the constant L-scheme
weight $1 + \epsilon$. -/
theorem mSchemeWeight_eq_lSchemeWeight_of_ge (ρ : ℝ → ℝ) {M τ ε : ℝ}
    (hge : 1 + ε ≤ 2 * M * τ) (sPrev : EuclideanSpace ℝ (Fin d) → ℝ) :
    mSchemeWeight (d := d) ρ M τ ε sPrev = lSchemeWeight ε := by
  ext x
  rw [mSchemeWeight_apply, mSchemeScalar_def, lSchemeWeight_apply]
  exact min_eq_right (hge.trans (le_max_right _ _))

/-- Positive boundedness of the M-scheme weight whenever $M > 0$, $\tau > 0$, $\epsilon > 0$, and
$\rho \in C^1(\mathbb{R})$. -/
theorem isPosBoundedWeight_mSchemeWeight {ρ : ℝ → ℝ} (hρ : ContDiff ℝ 1 ρ)
    {M τ ε : ℝ} (hM : 0 < M) (hτ : 0 < τ) (hε : 0 < ε) (sPrev : L2Space Ω) :
    IsPosBoundedWeight Ω (min (2 * M * τ) (1 + ε)) (1 + ε)
      (mSchemeWeight ρ M τ ε sPrev) where
  c_pos := lt_min (by positivity) (by linarith)
  c_le_M := min_le_right _ _
  aestronglyMeasurable := by
    have hcont : Continuous (mSchemeScalar ρ M τ ε) := by
      unfold mSchemeScalar
      exact (((hρ.continuous_deriv le_rfl).add continuous_const).max continuous_const).min
        continuous_const
    exact hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable sPrev)
  ae_mem_Icc := Eventually.of_forall fun x ↦ by
    rw [mSchemeWeight_apply, mSchemeScalar_def]
    exact ⟨min_le_min (le_max_right _ _) le_rfl, min_le_right _ _⟩

/-- No-splitting reduction in $w$: when $B = \mathrm{id}$ and $L_B \equiv 1$, the double-splitting
linearization identifies $w_n^i = s_n^i$ in $L^2(\Omega)$. -/
theorem zW_eq_zS_of_B_id {b : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev sPrev : L2Space Ω}
    {L_b : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} {z : ZSpace Ω}
    (hz : IsLinearizedWeakSolution b id F f uPrev sPrev L_b (fun _ ↦ 1) τ z) :
    h10Value (zW z) = zS z := by
  have hB : liftL2Scalar (Ω := Ω) id sPrev = sPrev := by
    ext1
    exact (coeFn_liftL2Scalar_of_lipschitz_zero LipschitzWith.id rfl sPrev).trans
      (Eventually.of_forall fun _ ↦ rfl)
  have h1 : mulWeightL2 (Ω := Ω) (fun _ ↦ 1) (zS z - sPrev) = zS z - sPrev := by
    ext1
    filter_upwards [coeFn_mulWeightL2 (isPosBoundedWeight_const one_pos) (zS z - sPrev)]
      with x hx
    rw [hx, one_mul]
  have hsub := hz.zW_sub_eq
  rw [hB, h1] at hsub
  exact sub_left_inj.mp hsub

/-- No-splitting reduction in $u$: when $b = \mathrm{id}$ and $L_b \equiv 1$, the double-splitting
linearization identifies $u_n^i = s_n^i$ in $L^2(\Omega)$. -/
theorem zU_eq_zS_of_b_id {B : ℝ → ℝ} {F : ℝ → EuclideanSpace ℝ (Fin d)}
    {f : HMinusOneSpace Ω} {uPrev sPrev : L2Space Ω}
    {L_B : EuclideanSpace ℝ (Fin d) → ℝ} {τ : ℝ} {z : ZSpace Ω}
    (hz : IsLinearizedWeakSolution id B F f uPrev sPrev (fun _ ↦ 1) L_B τ z) :
    zU z = zS z := by
  have hb : liftL2Scalar (Ω := Ω) id sPrev = sPrev := by
    ext1
    exact (coeFn_liftL2Scalar_of_lipschitz_zero LipschitzWith.id rfl sPrev).trans
      (Eventually.of_forall fun _ ↦ rfl)
  have h1 : mulWeightL2 (Ω := Ω) (fun _ ↦ 1) (zS z - sPrev) = zS z - sPrev := by
    ext1
    filter_upwards [coeFn_mulWeightL2 (isPosBoundedWeight_const one_pos) (zS z - sPrev)]
      with x hx
    rw [hx, one_mul]
  have hsub := hz.zU_sub_eq
  rw [hb, h1] at hsub
  exact sub_left_inj.mp hsub

end WeakFormulations

end Papers.arxiv_2508_07420
