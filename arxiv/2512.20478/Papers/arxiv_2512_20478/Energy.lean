module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang, Juan Peypouquet, "Adaptive
   Accelerated Gradient Method for Smooth Convex Optimization", arXiv:2512.20478,
   https://arxiv.org/abs/2512.20478. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20478.Algorithm

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Adaptive Accelerated Gradient Method (AdaAGM): Energy Estimations

Formalization of Section 3 of Zepeng Wang and Juan Peypouquet,
*Adaptive Accelerated Gradient Method for Smooth Convex Optimization* (`arXiv:2512.20478v1`).

## Main declarations

* `Papers.arxiv_2512_20478.phiSeq`: auxiliary vector sequence `(\phi_k)_{k ≥ 0}`.
* `Papers.arxiv_2512_20478.energySeq`: Lyapunov energy sequence `(E_k(x^*))_{k ≥ 0}`.
* `Papers.arxiv_2512_20478.energySeq_sub_le`: one-step energy difference inequality for
  `μ`-strongly convex and `L`-smooth objectives (Lemma 3.1, `main.tex:308-320`).
* `Papers.arxiv_2512_20478.energySeq_sub_le_of_hypo`: Lyapunov dissipation bound under the
  standing adaptive step-size hypothesis (Lemma 3.2, `main.tex:414-422`), together with
  monotonicity `energySeq_antitone` and convergence `tendsto_energySeq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2512.20478v1`, Section 3):
* Eqs. (3.1)–(3.2) (`main.tex:293-303`): `energySeq`, `phiSeq`, `phiSeq_eq_prev`,
  `phiSeq_eq_sub_one`.
* Eqs. (3.4)–(3.5) (`main.tex:334-378`): `phiSeq_succ_sub`, `half_norm_phiSeq_succ_sub`.
* Lemma 3.1 (`main.tex:308-320`): `energySeq_sub_le`.
* Lemma 3.2 (`main.tex:414-422`): `energySeq_sub_le_of_hypo`, `energySeq_antitone`,
  `energySeq_le_zero`, `tendsto_energySeq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_20478

section EnergySequence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Auxiliary sequence `\phi_k = t_{k+1} • (x_{k+1} - y_{k+1}) + (y_{k+1} - x^*)`
(Eq. (3.2), `main.tex:297-303`). -/
def phiSeq (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (xStar : H)
    (k : ℕ) : H :=
  tSeq m t₀ (k + 1) •
      (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)) +
    (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - xStar)

/-- Defining formula for `phiSeq`. -/
theorem phiSeq_def (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (xStar : H)
    (k : ℕ) :
    phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k =
      tSeq m t₀ (k + 1) •
          (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
            adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)) +
        (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - xStar) := by rfl

/-- Lyapunov energy sequence `E_k(x^*)` (Eq. (3.1), `main.tex:293-295`). -/
def energySeq (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (xStar : H)
    (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k‖ ^ 2 +
    (β / 2) * γ ^ 2 * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k ^ 2 *
      ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)‖ ^ 2 +
    γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k *
      (f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) - f xStar)

/-- Defining formula for `energySeq`. -/
theorem energySeq_def (f : H → ℝ) (g : H → H) (m t₀ ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (xStar : H)
    (k : ℕ) :
    energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k =
      (1 / 2 : ℝ) * ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k‖ ^ 2 +
        (β / 2) * γ ^ 2 * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k ^ 2 *
          ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)‖ ^ 2 +
        γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k *
          (f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) - f xStar) := by rfl

/-- Equivalent form of Eq. (3.2) (`main.tex:297-303`, second line):
`\phi_k = t_k • (x_k - y_k) + (γ * t_k) • (y_{k+1} - x_k) + (y_k - x^*)`. -/
theorem phiSeq_eq_prev (f : H → ℝ) (g : H → H) {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 1 ≤ t₀)
    (ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (xStar : H) (k : ℕ) :
    phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k =
      tSeq m t₀ k •
          (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k - adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k) +
        (γ * tSeq m t₀ k) •
          (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) +
        (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k - xStar) := by
  rw [phiSeq_def, adaAgm_inertial_identity f g hm ht₀]
  abel

/-- Equivalent form of Eq. (3.2) (`main.tex:297-303`, third line):
`\phi_k = (t_k - 1) • (x_k - y_k) + (γ * t_k) • (y_{k+1} - x_k) + (x_k - x^*)`. -/
theorem phiSeq_eq_sub_one (f : H → ℝ) (g : H → H) {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 1 ≤ t₀)
    (ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (xStar : H) (k : ℕ) :
    phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k =
      (tSeq m t₀ k - 1) •
          (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k - adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ k) +
        (γ * tSeq m t₀ k) •
          (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) +
        (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k - xStar) := by
  rw [phiSeq_eq_prev f g hm ht₀, sub_smul, one_smul]
  abel

/-- Consecutive difference `\phi_{k+1} - \phi_k = (γ * t_{k+1}) • (y_{k+2} - x_{k+1})`
(Eq. (3.4), `main.tex:334-340`). -/
theorem phiSeq_succ_sub (f : H → ℝ) (g : H → H) {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 1 ≤ t₀)
    (ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (xStar : H) (k : ℕ) :
    phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar (k + 1) -
        phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k =
      (γ * tSeq m t₀ (k + 1)) •
        (adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 2) -
          adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)) := by
  rw [phiSeq_eq_prev f g hm ht₀ ω δ β γ x₀ y₀ s₀ xStar (k + 1), phiSeq_def]
  abel

/-- Nonnegativity `0 ≤ energySeq ... k` at any global minimizer `xStar`. -/
theorem energySeq_nonneg {f : H → ℝ} (g : H → H) (m t₀ ω δ : ℝ) {β γ : ℝ} (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (x₀ y₀ : H) {s₀ : ℝ} {xStar : H} (hmin : IsMinOn f univ xStar)
    {k : ℕ} (hsk : 0 ≤ adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k) :
    0 ≤ energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k := by
  rw [energySeq_def]
  have hfmin : 0 ≤ f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) - f xStar :=
    sub_nonneg.mpr (hmin (mem_univ _))
  positivity

/-- Suboptimality bound `f(x_k) - f(x^*) ≤ E_k(x^*) / (γ * t_k^2 * s_k)`. -/
theorem sub_le_energySeq_div {f : H → ℝ} (g : H → H) {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 1 ≤ t₀)
    (ω δ : ℝ) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (x₀ y₀ : H) {s₀ : ℝ} {xStar : H}
    {k : ℕ} (hsk : 0 < adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k) :
    f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) - f xStar ≤
      energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k /
        (γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k) := by
  have htk : 1 ≤ tSeq m t₀ k := ht₀.trans (tSeq_ge_init hm (zero_le_one.trans ht₀) k)
  have hden : 0 < γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k := by positivity
  rw [le_div_iff₀ hden, energySeq_def]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k‖ ^ 2 := by positivity
  have h2 : 0 ≤ (β / 2) * γ ^ 2 * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k ^ 2 *
      ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)‖ ^ 2 := by positivity
  nlinarith

/-- Quadratic identity (Eq. (3.5), `main.tex:366-378`) for
`(1 / 2) * ‖\phi_{k+1}‖^2 - (1 / 2) * ‖\phi_k‖^2`. -/
theorem half_norm_phiSeq_succ_sub (f : H → ℝ) (g : H → H) {m t₀ : ℝ} (hm : 0 ≤ m) (ht₀ : 1 ≤ t₀)
    (ω δ β γ : ℝ) (x₀ y₀ : H) (s₀ : ℝ) (xStar : H) (k : ℕ) :
    (1 / 2 : ℝ) * ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar (k + 1)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k‖ ^ 2 =
      -γ * tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) *
          adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) *
          ⟪g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)),
            adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
              adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k⟫_ℝ -
        γ * tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) *
          adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) *
          adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k *
          ⟪g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)),
            g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)⟫_ℝ +
        (1 / 2 : ℝ) * γ ^ 2 * tSeq m t₀ (k + 1) ^ 2 *
          adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) ^ 2 *
          ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1))‖ ^ 2 -
        γ * tSeq m t₀ (k + 1) * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) *
          ⟪g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)),
            adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - xStar⟫_ℝ := by
  set φ1 := phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar (k + 1)
  set φ0 := phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k
  set x1 := adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  set x0 := adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k
  set y1 := adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  set y2 := adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 2)
  set t1 := tSeq m t₀ (k + 1)
  set s1 := adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  set s0 := adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k
  have hnorm_id : (1 / 2 : ℝ) * ‖φ1‖ ^ 2 - (1 / 2 : ℝ) * ‖φ0‖ ^ 2 =
      ⟪φ1 - φ0, φ1⟫_ℝ - (1 / 2 : ℝ) * ‖φ1 - φ0‖ ^ 2 := by
    have h0 : φ0 = φ1 - (φ1 - φ0) := by abel
    have hsq : ‖φ0‖ ^ 2 = ‖φ1‖ ^ 2 - 2 * ⟪φ1, φ1 - φ0⟫_ℝ + ‖φ1 - φ0‖ ^ 2 := by
      conv_lhs => rw [h0]
      exact norm_sub_sq_real φ1 (φ1 - φ0)
    rw [hsq, real_inner_comm φ1 (φ1 - φ0)]
    ring
  have hdiff : φ1 - φ0 = (γ * t1) • (y2 - x1) := phiSeq_succ_sub f g hm ht₀ ω δ β γ x₀ y₀ s₀ xStar k
  have hφ1 : φ1 = (t1 - 1) • (x1 - y1) + (γ * t1) • (y2 - x1) + (x1 - xStar) :=
    phiSeq_eq_sub_one f g hm ht₀ ω δ β γ x₀ y₀ s₀ xStar (k + 1)
  have hsplit : x1 - y1 = (x1 - x0) + (x0 - y1) := by abel
  have hy2 : y2 - x1 = -s1 • g x1 := by
    have : y2 = x1 - s1 • g x1 := adaAgmY_succ f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
    rw [this]; module
  have hy1 : x0 - y1 = s0 • g x0 := by
    have : y1 = x0 - s0 • g x0 := adaAgmY_succ f g m t₀ ω δ β γ x₀ y₀ s₀ k
    rw [this]; module
  rw [hnorm_id, hdiff, hφ1, hsplit, hy2, hy1]
  simp only [inner_add_right, inner_smul_left, inner_smul_right,
    norm_smul, norm_neg, Real.norm_eq_abs, real_inner_self_eq_norm_sq, RCLike.conj_to_real]
  have habs1 : |γ * t1| ^ 2 = (γ * t1) ^ 2 := sq_abs _
  have habs2 : |s1| ^ 2 = s1 ^ 2 := sq_abs _
  rw [mul_pow, mul_pow, habs1, habs2]
  ring

/-- **Lemma 3.1 (`main.tex:308-320`):** one-step energy difference bound for a
`μ`-strongly convex (`0 ≤ μ`) and `L`-smooth (`0 < L`) function `f`. -/
theorem energySeq_sub_le {L μ : ℝ} {f : H → ℝ} {g : H → H} (hL : 0 < L) (hμ : 0 ≤ μ)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ : ℝ} (hm : 0 ≤ m) (ht₀ : 1 ≤ t₀) (hω0 : 0 ≤ ω) (hω1 : ω < 1)
    (hγ : 0 ≤ γ) (x₀ y₀ : H) (s₀ : ℝ) (xStar : H) {k : ℕ}
    (hs1 : 0 ≤ adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)) :
    energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar (k + 1) -
        energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k ≤
      γ * (tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) *
            adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
          tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k) *
        (f (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k) - f xStar) +
      ((1 + β) / 2) * γ ^ 2 * tSeq m t₀ (k + 1) ^ 2 *
        adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) ^ 2 *
        ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1))‖ ^ 2 -
      (β / 2) * γ ^ 2 * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k ^ 2 *
        ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)‖ ^ 2 -
      γ * tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) *
        adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) *
        adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k *
        ⟪g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)),
          g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)⟫_ℝ -
      ((1 - ω) * γ * tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) *
          adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) /
        (2 * adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1))) *
        ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)) -
          g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)‖ ^ 2 -
      (ω * μ * γ / 2) * tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) *
        adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) *
        ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
          adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ ^ 2 -
      (μ * γ / 2) * tSeq m t₀ (k + 1) * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) *
        ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - xStar‖ ^ 2 := by
  set x1 := adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  set x0 := adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k
  set t1 := tSeq m t₀ (k + 1)
  set t0 := tSeq m t₀ k
  set s1 := adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  set s0 := adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k
  set L1 := adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  have ht1 : 1 ≤ t1 := ht₀.trans (tSeq_ge_init hm (zero_le_one.trans ht₀) (k + 1))
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf.mono hμ)
  have hb1 : f x1 - f xStar + (μ / 2) * ‖x1 - xStar‖ ^ 2 ≤ ⟪g x1, x1 - xStar⟫_ℝ := by
    have hsc := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x1) xStar
    have hin : ⟪g x1, xStar - x1⟫_ℝ = -⟪g x1, x1 - xStar⟫_ℝ := by
      rw [show xStar - x1 = -(x1 - xStar) by abel, inner_neg_right]
    rw [norm_sub_rev xStar x1, hin] at hsc
    linarith
  have hb2 : f x1 - f x0 + (μ / 2) * ‖x1 - x0‖ ^ 2 ≤ ⟪g x1, x1 - x0⟫_ℝ := by
    have hsc := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x1) x0
    have hin : ⟪g x1, x0 - x1⟫_ℝ = -⟪g x1, x1 - x0⟫_ℝ := by
      rw [show x0 - x1 = -(x1 - x0) by abel, inner_neg_right]
    rw [norm_sub_rev x0 x1, hin] at hsc
    linarith
  have hb3 : ⟪g x1, x1 - x0⟫_ℝ = f x1 - f x0 + (1 / (2 * L1)) * ‖g x1 - g x0‖ ^ 2 := by
    dsimp only [L1]
    rw [adaAgmL_succ]
    exact localSmoothEst_bregman_eq hL hf_conv hsmooth x1 x0
  have hb23 : f x1 - f x0 + ((1 - ω) / (2 * L1)) * ‖g x1 - g x0‖ ^ 2 +
      (ω * μ / 2) * ‖x1 - x0‖ ^ 2 ≤ ⟪g x1, x1 - x0⟫_ℝ := by
    have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω1.le
    have hcomb1 := mul_le_mul_of_nonneg_left hb2 hω0
    have hcomb2 : (1 - ω) * ⟪g x1, x1 - x0⟫_ℝ =
        (1 - ω) * (f x1 - f x0 + (1 / (2 * L1)) * ‖g x1 - g x0‖ ^ 2) := by
      rw [hb3]
    have hexpand : ω * (f x1 - f x0 + (μ / 2) * ‖x1 - x0‖ ^ 2) +
        (1 - ω) * (f x1 - f x0 + (1 / (2 * L1)) * ‖g x1 - g x0‖ ^ 2) =
        f x1 - f x0 + ((1 - ω) / (2 * L1)) * ‖g x1 - g x0‖ ^ 2 +
          (ω * μ / 2) * ‖x1 - x0‖ ^ 2 := by ring
    linarith
  have hc1 : 0 ≤ γ * t1 * s1 := by positivity
  have hc2 : 0 ≤ γ * t1 * (t1 - 1) * s1 := by
    have : 0 ≤ t1 - 1 := sub_nonneg.mpr ht1
    positivity
  have hmul1 : γ * t1 * s1 * (f x1 - f xStar + (μ / 2) * ‖x1 - xStar‖ ^ 2) ≤
      γ * t1 * s1 * ⟪g x1, x1 - xStar⟫_ℝ :=
    mul_le_mul_of_nonneg_left hb1 hc1
  have hmul2 : γ * t1 * (t1 - 1) * s1 *
      (f x1 - f x0 + ((1 - ω) / (2 * L1)) * ‖g x1 - g x0‖ ^ 2 + (ω * μ / 2) * ‖x1 - x0‖ ^ 2) ≤
      γ * t1 * (t1 - 1) * s1 * ⟪g x1, x1 - x0⟫_ℝ :=
    mul_le_mul_of_nonneg_left hb23 hc2
  have hexp1 : γ * t1 * s1 * (f x1 - f xStar + (μ / 2) * ‖x1 - xStar‖ ^ 2) =
      γ * t1 * s1 * (f x1 - f xStar) + (μ * γ / 2) * t1 * s1 * ‖x1 - xStar‖ ^ 2 := by ring
  have hexp2 : γ * t1 * (t1 - 1) * s1 *
      (f x1 - f x0 + ((1 - ω) / (2 * L1)) * ‖g x1 - g x0‖ ^ 2 + (ω * μ / 2) * ‖x1 - x0‖ ^ 2) =
      γ * t1 * (t1 - 1) * s1 * (f x1 - f x0) +
      ((1 - ω) * γ * t1 * (t1 - 1) * s1 / (2 * L1)) * ‖g x1 - g x0‖ ^ 2 +
      (ω * μ * γ / 2) * t1 * (t1 - 1) * s1 * ‖x1 - x0‖ ^ 2 := by ring
  have hphi := half_norm_phiSeq_succ_sub f g hm ht₀ ω δ β γ x₀ y₀ s₀ xStar k
  dsimp only [x1, x0, t1, t0, s1, s0, L1] at hmul1 hmul2 hexp1 hexp2 ⊢
  rw [energySeq_def, energySeq_def]
  linarith

private lemma quad_form_nonneg_of_disc_nonpos {a b c : ℝ} (ha : 0 < a) (hdisc : b ^ 2 ≤ a * c)
    (u v : H) :
    0 ≤ a * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 + 2 * b * ⟪u, v⟫_ℝ := by
  have hcs : -(|b| * ‖u‖ * ‖v‖) ≤ b * ⟪u, v⟫_ℝ := by
    have h1 : |b * ⟪u, v⟫_ℝ| ≤ |b| * (‖u‖ * ‖v‖) := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v) (abs_nonneg b)
    linarith [(abs_le.mp h1).1]
  have hsq : 0 ≤ (a * ‖u‖ - |b| * ‖v‖) ^ 2 + (a * c - b ^ 2) * ‖v‖ ^ 2 := by
    have : 0 ≤ a * c - b ^ 2 := sub_nonneg.mpr hdisc
    positivity
  have hid : a * (a * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 - 2 * |b| * ‖u‖ * ‖v‖) =
      (a * ‖u‖ - |b| * ‖v‖) ^ 2 + (a * c - b ^ 2) * ‖v‖ ^ 2 := by
    have habs : |b| ^ 2 = b ^ 2 := sq_abs b
    nlinarith
  have hinner : 0 ≤ a * ‖u‖ ^ 2 + c * ‖v‖ ^ 2 - 2 * |b| * ‖u‖ * ‖v‖ := by
    nlinarith
  linarith

private lemma energySeq_grad_quad_bound {t1 t0 s1 s0 L1 ω δ β γ : ℝ}
    (ht1 : 1 < t1) (ht0 : 0 < t0) (hs1 : 0 < s1) (hL1 : 0 < L1)
    (hω1 : ω < 1) (hδ1 : δ < 1) (hβ : 0 < β) (hγ0 : 0 < γ)
    (hB_lin : (1 + β) * γ * t1 * s1 ≤ 2 * (t1 - 1) * s0)
    (hC_recip : ((1 + β) * γ * t1 / ((1 - ω) * (t1 - 1)) +
        t1 * (t1 - 1) / (β * (1 - δ) * (1 - ω) * γ * t0 ^ 2)) * (s1 * L1) ≤ 1)
    (u1 u0 : H) :
    ((1 + β) / 2) * γ ^ 2 * t1 ^ 2 * s1 ^ 2 * ‖u1‖ ^ 2 -
      (β / 2) * γ ^ 2 * t0 ^ 2 * s0 ^ 2 * ‖u0‖ ^ 2 -
      γ * t1 * (t1 - 1) * s1 * s0 * ⟪u1, u0⟫_ℝ -
      ((1 - ω) * γ * t1 * (t1 - 1) * s1 / (2 * L1)) * ‖u1 - u0‖ ^ 2 ≤
      -(β * δ * γ ^ 2 * t0 ^ 2 * s0 ^ 2 / 2) * ‖u0‖ ^ 2 := by
  have ht1_pos : 0 < t1 := zero_lt_one.trans ht1
  have ht1_sub_pos : 0 < t1 - 1 := sub_pos.mpr ht1
  have h1ω_pos : 0 < 1 - ω := sub_pos.mpr hω1
  have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
  set a : ℝ := 1 - (1 + β) * γ * t1 * s1 * L1 / ((1 - ω) * (t1 - 1))
  set b : ℝ := s0 * L1 / (1 - ω) - 1
  set c : ℝ := 1 + β * (1 - δ) * γ * t0 ^ 2 * s0 ^ 2 * L1 / ((1 - ω) * t1 * (t1 - 1) * s1)
  have ha_pos : 0 < a := by
    have h1 : (1 + β) * γ * t1 * s1 * L1 / ((1 - ω) * (t1 - 1)) =
        ((1 + β) * γ * t1 / ((1 - ω) * (t1 - 1))) * (s1 * L1) := by ring
    have h2 : 0 < (t1 * (t1 - 1) / (β * (1 - δ) * (1 - ω) * γ * t0 ^ 2)) * (s1 * L1) := by
      positivity
    dsimp only [a]
    linarith
  have hprod_ge_one : 1 ≤ a * (β * (1 - ω) * (1 - δ) * γ * t0 ^ 2 / (t1 * (t1 - 1) * s1 * L1)) := by
    set K : ℝ := t1 * (t1 - 1) * s1 * L1 / (β * (1 - ω) * (1 - δ) * γ * t0 ^ 2)
    have hK_pos : 0 < K := by positivity
    have hK_le : K ≤ a := by
      have h1 : K = (t1 * (t1 - 1) / (β * (1 - δ) * (1 - ω) * γ * t0 ^ 2)) * (s1 * L1) := by
        dsimp only [K]; ring
      have h2 : (1 + β) * γ * t1 * s1 * L1 / ((1 - ω) * (t1 - 1)) =
          ((1 + β) * γ * t1 / ((1 - ω) * (t1 - 1))) * (s1 * L1) := by ring
      dsimp only [a]
      linarith
    have hinv : a * (β * (1 - ω) * (1 - δ) * γ * t0 ^ 2 / (t1 * (t1 - 1) * s1 * L1)) = a / K := by
      dsimp only [K]
      field_simp [h1ω_pos.ne', ht1_sub_pos.ne', hβ.ne', h1δ_pos.ne', hγ0.ne', ht0.ne',
        ht1_pos.ne', hs1.ne', hL1.ne']
    rw [hinv, one_le_div hK_pos]
    exact hK_le
  have hdisc : b ^ 2 ≤ a * c := by
    have hB_quad : (2 * L1 / (1 - ω)) * ((1 + β) * γ * t1 * s1 / (2 * (t1 - 1)) - s0) ≤ 0 := by
      have h1 : (1 + β) * γ * t1 * s1 / (2 * (t1 - 1)) - s0 ≤ 0 := by
        rw [sub_nonpos, div_le_iff₀ (by positivity)]
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
    have hsq_nonneg : 0 ≤ (s0 * L1 / (1 - ω)) ^ 2 := sq_nonneg _
    have h1_sub : 1 - a * (β * (1 - ω) * (1 - δ) * γ * t0 ^ 2 / (t1 * (t1 - 1) * s1 * L1)) ≤ 0 :=
      sub_nonpos.mpr hprod_ge_one
    have hdisc_eq : b ^ 2 - a * c =
        (1 - a * (β * (1 - ω) * (1 - δ) * γ * t0 ^ 2 / (t1 * (t1 - 1) * s1 * L1))) *
          (s0 * L1 / (1 - ω)) ^ 2 +
        (2 * L1 / (1 - ω)) * ((1 + β) * γ * t1 * s1 / (2 * (t1 - 1)) - s0) := by
      dsimp only [a, b, c]
      field_simp [h1ω_pos.ne', ht1_sub_pos.ne', hβ.ne', h1δ_pos.ne', hγ0.ne', ht0.ne',
        ht1_pos.ne', hs1.ne', hL1.ne']
      ring
    have hnonpos : b ^ 2 - a * c ≤ 0 := by nlinarith
    linarith
  have hW_nonneg : 0 ≤ a * ‖u1‖ ^ 2 + c * ‖u0‖ ^ 2 + 2 * b * ⟪u1, u0⟫_ℝ :=
    quad_form_nonneg_of_disc_nonpos ha_pos hdisc u1 u0
  set pre : ℝ := (1 - ω) * γ * t1 * (t1 - 1) * s1 / (2 * L1)
  have hpre_pos : 0 < pre := by positivity
  have hnorm_sub : ‖u1 - u0‖ ^ 2 = ‖u1‖ ^ 2 - 2 * ⟪u1, u0⟫_ℝ + ‖u0‖ ^ 2 := norm_sub_sq_real u1 u0
  have hR_id : ((1 + β) / 2) * γ ^ 2 * t1 ^ 2 * s1 ^ 2 * ‖u1‖ ^ 2 -
      (β / 2) * γ ^ 2 * t0 ^ 2 * s0 ^ 2 * ‖u0‖ ^ 2 -
      γ * t1 * (t1 - 1) * s1 * s0 * ⟪u1, u0⟫_ℝ -
      pre * ‖u1 - u0‖ ^ 2 +
      (β * δ * γ ^ 2 * t0 ^ 2 * s0 ^ 2 / 2) * ‖u0‖ ^ 2 =
      -pre * (a * ‖u1‖ ^ 2 + c * ‖u0‖ ^ 2 + 2 * b * ⟪u1, u0⟫_ℝ) := by
    rw [hnorm_sub]
    dsimp only [pre, a, b, c]
    field_simp [h1ω_pos.ne', ht1_sub_pos.ne', hβ.ne', h1δ_pos.ne', hγ0.ne', ht0.ne',
      ht1_pos.ne', hs1.ne', hL1.ne']
    ring
  have hW_nonpos : -pre * (a * ‖u1‖ ^ 2 + c * ‖u0‖ ^ 2 + 2 * b * ⟪u1, u0⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpre_pos.le) hW_nonneg
  dsimp only [pre] at hR_id
  linarith

/-- **Lemma 3.2 (`main.tex:414-422`):** Lyapunov dissipation bound under
`AdaAgmParamHypothesis`. -/
theorem energySeq_sub_le_of_hypo {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ ω δ β γ s₀)
    (x₀ y₀ : H) {xStar : H} (hmin : IsMinOn f univ xStar) (k : ℕ) :
    energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar (k + 1) -
        energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k ≤
      -(ω * μ * γ * tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) *
          adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) / 2) *
        ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
          adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ ^ 2 -
      (μ * γ * tSeq m t₀ (k + 1) * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) / 2) *
        ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - xStar‖ ^ 2 -
      (β * δ * γ ^ 2 * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k ^ 2 / 2) *
        ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)‖ ^ 2 := by
  rw [adaAgmParamHypothesis_iff] at hhyp
  rcases hhyp with ⟨hL, hm0, hm1, hω0, hω1, hδ0, hδ1, hβ, hγ0, hγ2, ht₀, hs₀, hB⟩
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf.mono hμ)
  set x1 := adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  set x0 := adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k
  set t1 := tSeq m t₀ (k + 1)
  set t0 := tSeq m t₀ k
  set s1 := adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  set s0 := adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k
  set L1 := adaAgmL f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  have hs0_pos : 0 < s0 :=
    adaAgmS_pos hL hf_conv hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ k
  have hs1_pos : 0 < s1 :=
    adaAgmS_pos hL hf_conv hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ (k + 1)
  have ht0_pos : 0 < t0 := lt_of_lt_of_le zero_lt_one
    (ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k))
  have ht1_gt : 1 < t1 := lt_of_le_of_lt ht₀ (lt_of_le_of_lt
    (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k)
    (tSeq_lt_succ hm0 (zero_le_one.trans ht₀) k))
  have ht1_sub_pos : 0 < t1 - 1 := sub_pos.mpr ht1_gt
  have hbase := energySeq_sub_le hL hμ hf hsmooth hm0.le ht₀ hω0 hω1 hγ0.le x₀ y₀ s₀ xStar (k := k)
    hs1_pos.le
  -- Bound the `f(x_k) - f(x^*)` coefficient using `s_{k+1} ≤ A_k * s_k`.
  have hs1_le_A : s1 ≤ coeffA m t₀ k * s0 :=
    adaAgmS_succ_le_coeffA_mul f g m t₀ ω δ β γ x₀ y₀ s₀ k
  have hcoeff_f : t1 * (t1 - 1) * s1 - t0 ^ 2 * s0 ≤ 0 := by
    have hA_eq : coeffA m t₀ k = t0 ^ 2 / (t1 * (t1 - 1)) :=
      coeffA_eq_sq_div hm0 ht₀ k
    rw [hA_eq] at hs1_le_A
    have hden_pos : 0 < t1 * (t1 - 1) := mul_pos (zero_lt_one.trans ht1_gt) ht1_sub_pos
    have hmul : t1 * (t1 - 1) * s1 ≤ t0 ^ 2 * s0 := by
      have := mul_le_mul_of_nonneg_left hs1_le_A hden_pos.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hden_pos.ne'] at this
    linarith
  have hf_diff_nonneg : 0 ≤ f x0 - f xStar := sub_nonneg.mpr (hmin (mem_univ x0))
  have hterm_f : γ * (t1 * (t1 - 1) * s1 - t0 ^ 2 * s0) * (f x0 - f xStar) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ0.le hcoeff_f) hf_diff_nonneg
  -- Also `s_{k+1} ≤ B_k * s_k`, i.e.,
  -- `((1 + β) * γ * t_{k+1} / 2) * s_{k+1} ≤ (t_{k+1} - 1) * s_k`.
  have hs1_le_B : s1 ≤ coeffB m t₀ β γ k * s0 :=
    adaAgmS_succ_le_coeffB_mul f g m t₀ ω δ β γ x₀ y₀ s₀ k
  have hB_lin : (1 + β) * γ * t1 * s1 ≤ 2 * (t1 - 1) * s0 := by
    rw [coeffB_def] at hs1_le_B
    have h1 : 1 - 1 / t1 = (t1 - 1) / t1 := by
      field_simp [(zero_lt_one.trans ht1_gt).ne']
    rw [h1] at hs1_le_B
    have hden_pos : 0 < (1 + β) * γ * t1 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hs1_le_B hden_pos.le
    have hid : (1 + β) * γ * t1 * (2 / ((1 + β) * γ) * ((t1 - 1) / t1) * s0) =
        2 * (t1 - 1) * s0 := by
      field_simp [(by positivity : 1 + β ≠ 0), hγ0.ne', (zero_lt_one.trans ht1_gt).ne']
    linarith
  -- Case split on `g x1 = g x0`.
  by_cases hg : g x1 = g x0
  · have hgrad_step : ((1 + β) / 2) * γ ^ 2 * t1 ^ 2 * s1 ^ 2 * ‖g x1‖ ^ 2 -
        (β / 2) * γ ^ 2 * t0 ^ 2 * s0 ^ 2 * ‖g x0‖ ^ 2 -
        γ * t1 * (t1 - 1) * s1 * s0 * ⟪g x1, g x0⟫_ℝ ≤
        -(β * δ * γ ^ 2 * t0 ^ 2 * s0 ^ 2 / 2) * ‖g x0‖ ^ 2 := by
      rw [hg, real_inner_self_eq_norm_sq]
      have hfac : ((1 + β) / 2) * γ ^ 2 * t1 ^ 2 * s1 ^ 2 * ‖g x0‖ ^ 2 -
          (β / 2) * γ ^ 2 * t0 ^ 2 * s0 ^ 2 * ‖g x0‖ ^ 2 -
          γ * t1 * (t1 - 1) * s1 * s0 * ‖g x0‖ ^ 2 +
          (β * δ * γ ^ 2 * t0 ^ 2 * s0 ^ 2 / 2) * ‖g x0‖ ^ 2 =
          (1 / 2 : ℝ) * γ * t1 * s1 * ((1 + β) * γ * t1 * s1 - 2 * (t1 - 1) * s0) * ‖g x0‖ ^ 2 -
          (β * (1 - δ) * γ ^ 2 * t0 ^ 2 * s0 ^ 2 / 2) * ‖g x0‖ ^ 2 := by ring
      have hp1 : (1 / 2 : ℝ) * γ * t1 * s1 * ((1 + β) * γ * t1 * s1 - 2 * (t1 - 1) * s0) *
          ‖g x0‖ ^ 2 ≤ 0 := by
        have h1 : 0 ≤ (1 / 2 : ℝ) * γ * t1 * s1 := by positivity
        have h2 : (1 + β) * γ * t1 * s1 - 2 * (t1 - 1) * s0 ≤ 0 := sub_nonpos.mpr hB_lin
        have h3 : 0 ≤ ‖g x0‖ ^ 2 := sq_nonneg _
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h1 h2) h3
      have hp2 : 0 ≤ (β * (1 - δ) * γ ^ 2 * t0 ^ 2 * s0 ^ 2 / 2) * ‖g x0‖ ^ 2 := by
        have : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1.le
        positivity
      linarith
    have hgrad_diff0 : ‖g x1 - g x0‖ ^ 2 = 0 := by rw [hg, sub_self, norm_zero, sq, mul_zero]
    rw [hgrad_diff0] at hbase
    linarith
  · -- Case `g x1 ≠ g x0`, so `0 < L1` and quadratic discriminant argument applies.
    have hL1_pos : 0 < L1 := by
      dsimp only [L1]; rw [adaAgmL_succ]; exact localSmoothEst_pos_of_ne hL hf_conv hsmooth hg
    have h1ω_pos : 0 < 1 - ω := sub_pos.mpr hω1
    have h1δ_pos : 0 < 1 - δ := sub_pos.mpr hδ1
    have hs1L1_le : s1 * L1 ≤ coeffC m t₀ ω δ β γ k :=
      adaAgmS_succ_mul_L_le_coeffC hL hf_conv hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB x₀ y₀ k
    have hC_recip : ((1 + β) * γ * t1 / ((1 - ω) * (t1 - 1)) +
        t1 * (t1 - 1) / (β * (1 - δ) * (1 - ω) * γ * t0 ^ 2)) * (s1 * L1) ≤ 1 := by
      rw [coeffC_def] at hs1L1_le
      have hdenC : 0 < (1 + β) * γ * t1 / (t1 - 1) +
          t1 * (t1 - 1) / (β * (1 - δ) * γ * t0 ^ 2) := by positivity
      rw [le_div_iff₀ hdenC] at hs1L1_le
      have hdiv1ω := div_le_div_of_nonneg_right hs1L1_le h1ω_pos.le
      rw [div_self h1ω_pos.ne'] at hdiv1ω
      have hid : (s1 * L1 * ((1 + β) * γ * t1 / (t1 - 1) +
          t1 * (t1 - 1) / (β * (1 - δ) * γ * t0 ^ 2))) / (1 - ω) =
          ((1 + β) * γ * t1 / ((1 - ω) * (t1 - 1)) +
            t1 * (t1 - 1) / (β * (1 - δ) * (1 - ω) * γ * t0 ^ 2)) * (s1 * L1) := by
        field_simp [h1ω_pos.ne', ht1_sub_pos.ne', hβ.ne', h1δ_pos.ne', hγ0.ne', ht0_pos.ne']
      linarith
    have hquad := energySeq_grad_quad_bound ht1_gt ht0_pos hs1_pos hL1_pos hω1 hδ1 hβ hγ0
      hB_lin hC_recip (g x1) (g x0)
    linarith

/-- Monotonicity `energySeq ... (k + 1) ≤ energySeq ... k` under `AdaAgmParamHypothesis`. -/
theorem energySeq_succ_le_of_hypo {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ ω δ β γ s₀)
    (x₀ y₀ : H) {xStar : H} (hmin : IsMinOn f univ xStar) (k : ℕ) :
    energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar (k + 1) ≤
      energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k := by
  have hd := energySeq_sub_le_of_hypo hμ hf hsmooth hhyp x₀ y₀ hmin k
  rw [adaAgmParamHypothesis_iff] at hhyp
  rcases hhyp with ⟨hL, hm0, hm1, hω0, hω1, hδ0, hδ1, hβ, hγ0, hγ2, ht₀, hs₀, hB⟩
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf.mono hμ)
  have hs1 : 0 < adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) :=
    adaAgmS_pos hL hf_conv hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ (k + 1)
  have hs0 : 0 < adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k :=
    adaAgmS_pos hL hf_conv hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ k
  have ht1 : 1 ≤ tSeq m t₀ (k + 1) :=
    ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) (k + 1))
  have ht0 : 1 ≤ tSeq m t₀ k := ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k)
  have ht1_sub : 0 ≤ tSeq m t₀ (k + 1) - 1 := sub_nonneg.mpr ht1
  have hp1 : 0 ≤ (ω * μ * γ * tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) *
      adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) / 2) *
      ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
        adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ ^ 2 := by positivity
  have hp2 : 0 ≤ (μ * γ * tSeq m t₀ (k + 1) * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) / 2) *
      ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - xStar‖ ^ 2 := by positivity
  have hp3 : 0 ≤ (β * δ * γ ^ 2 * tSeq m t₀ k ^ 2 *
      adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k ^ 2 / 2) *
      ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)‖ ^ 2 := by positivity
  linarith

/-- Antitonicity `Antitone (energySeq ...)` under `AdaAgmParamHypothesis`. -/
theorem energySeq_antitone {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ ω δ β γ s₀)
    (x₀ y₀ : H) {xStar : H} (hmin : IsMinOn f univ xStar) :
    Antitone (energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar) :=
  antitone_nat_of_succ_le (energySeq_succ_le_of_hypo hμ hf hsmooth hhyp x₀ y₀ hmin)

/-- Initial energy bound `energySeq ... k ≤ energySeq ... 0`. -/
theorem energySeq_le_zero {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ ω δ β γ s₀)
    (x₀ y₀ : H) {xStar : H} (hmin : IsMinOn f univ xStar) (k : ℕ) :
    energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k ≤
      energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar 0 :=
  energySeq_antitone hμ hf hsmooth hhyp x₀ y₀ hmin (Nat.zero_le k)

/-- Convergence `∃ E_lim, Tendsto (energySeq ...) atTop (𝓝 E_lim)` under `AdaAgmParamHypothesis`. -/
theorem tendsto_energySeq {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ ω δ β γ s₀)
    (x₀ y₀ : H) {xStar : H} (hmin : IsMinOn f univ xStar) :
    ∃ E_lim : ℝ, Tendsto (energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar) atTop (𝓝 E_lim) := by
  have hant := energySeq_antitone hμ hf hsmooth hhyp x₀ y₀ hmin
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf.mono hμ)
  have hbdd : BddBelow (range (energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    rw [adaAgmParamHypothesis_iff] at hhyp
    rcases hhyp with ⟨hL, hm0, hm1, hω0, hω1, hδ0, hδ1, hβ, hγ0, hγ2, ht₀, hs₀, hB⟩
    exact energySeq_nonneg g m t₀ ω δ hβ.le hγ0.le x₀ y₀ hmin
      (adaAgmS_pos hL hf_conv hsmooth hm0 hm1.le hω1 hδ1 hβ hγ0 ht₀ hB hs₀ x₀ y₀ k).le
  exact ⟨_, tendsto_atTop_ciInf hant hbdd⟩

end EnergySequence

end Papers.arxiv_2512_20478
