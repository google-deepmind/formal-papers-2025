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

public import Papers.arxiv_2503_21849.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sexual Reproduction Reduction and Concavity Preservation

This module formalizes the sexual reproduction model of `arXiv:2503.21849v2` (Section 4.1 and
Section S.6) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2503_21849.sexualPhiTwo`: two-parent sexual selection-mutation operator
  `\eqref{eq: sex2}`.
- `Papers.arxiv_2503_21849.sexualPhiOne`: reduced single-variable sexual selection-mutation
  operator `\eqref{eq:sex1}`.
- `Papers.arxiv_2503_21849.sexualPhiTwo_eq_sexualPhiOne`: reduction of `sexualPhiTwo` to
  `sexualPhiOne` on concave profiles.
- `Papers.arxiv_2503_21849.sexualGenoStep`, `Papers.arxiv_2503_21849.sexualDynGeno`:
  single-step and recursive sexual genotypic profile dynamics.
- `Papers.arxiv_2503_21849.iSup_sexualGenoStep_eq_gamma`: free-boundary mass conservation
  $\sup_x g_{n+1}(x) = \gamma$ (`\eqref{eq: deterministicDynamic2sex}`, `\eqref{eq:sex1}`).
- `Papers.arxiv_2503_21849.convex_hypograph_sexualPhiOne`,
  `Papers.arxiv_2503_21849.sexualPhiOne_isConcaveProfile`,
  `Papers.arxiv_2503_21849.sexualPhiOne_isConcaveProfile_of_bddAbove`,
  `Papers.arxiv_2503_21849.sexualGenoStep_isConcaveProfile`,
  `Papers.arxiv_2503_21849.sexualDynGeno_isConcaveProfile`,
  `Papers.arxiv_2503_21849.sexualDynGeno_isConcaveProfile_of_ne_top`: preservation of profile
  concavity along the sexual dynamics.

## Source correspondence

Corresponds to `luckyArXiv.tex`:
- Section 4.1 (`\eqref{eq: deterministicDynamic2sex}`, lines 288–296).
- Section S.6 (`sect: sexual`, `\eqref{eq:sex1}`, `\eqref{eq: sex2}`, lines 1743–1799).
-/

public section

namespace Papers.arxiv_2503_21849

/-! ### 1. Two-Parent and Reduced Sexual Operators (`\eqref{eq: sex2}`, `\eqref{eq:sex1}`) -/

/-- Two-parent sexual selection-mutation operator `\eqref{eq: sex2}` from Section S.6. -/
noncomputable def sexualPhiTwo (γ μ ξ : ℝ) (g : ℝ → EReal) (x : ℝ) : EReal :=
  ⨆ y₁ : ℝ, ⨆ y₂ : ℝ,
    ((1 - 2 * γ : ℝ) : EReal) + g y₁ + g y₂ -
      ((|x - (y₁ + y₂) / 2| + μ * max (ξ - x) 0 : ℝ) : EReal)

/-- Definitional expansion of `sexualPhiTwo`. -/
theorem sexualPhiTwo_def (γ μ ξ : ℝ) (g : ℝ → EReal) :
    sexualPhiTwo γ μ ξ g =
      fun x ↦ ⨆ y₁ : ℝ, ⨆ y₂ : ℝ,
        ((1 - 2 * γ : ℝ) : EReal) + g y₁ + g y₂ -
          ((|x - (y₁ + y₂) / 2| + μ * max (ξ - x) 0 : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `sexualPhiTwo`. -/
theorem sexualPhiTwo_apply (γ μ ξ : ℝ) (g : ℝ → EReal) (x : ℝ) :
    sexualPhiTwo γ μ ξ g x =
      ⨆ y₁ : ℝ, ⨆ y₂ : ℝ,
        ((1 - 2 * γ : ℝ) : EReal) + g y₁ + g y₂ -
          ((|x - (y₁ + y₂) / 2| + μ * max (ξ - x) 0 : ℝ) : EReal) := by rfl

/-- Reduced single-variable sexual selection-mutation operator `\eqref{eq:sex1}`. -/
noncomputable def sexualPhiOne (γ μ ξ : ℝ) (g : ℝ → EReal) (x : ℝ) : EReal :=
  ⨆ y : ℝ,
    ((1 - 2 * γ : ℝ) : EReal) + (2 : EReal) * g y -
      ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal)

/-- Definitional expansion of `sexualPhiOne`. -/
theorem sexualPhiOne_def (γ μ ξ : ℝ) (g : ℝ → EReal) :
    sexualPhiOne γ μ ξ g =
      fun x ↦ ⨆ y : ℝ,
        ((1 - 2 * γ : ℝ) : EReal) + (2 : EReal) * g y -
          ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal) := by rfl

/-- Pointwise evaluation of `sexualPhiOne`. -/
theorem sexualPhiOne_apply (γ μ ξ : ℝ) (g : ℝ → EReal) (x : ℝ) :
    sexualPhiOne γ μ ξ g x =
      ⨆ y : ℝ,
        ((1 - 2 * γ : ℝ) : EReal) + (2 : EReal) * g y -
          ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal) := by rfl

private lemma ereal_coe_add_add (r : ℝ) {u v : EReal} (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
    (r : EReal) + u + v = (r : EReal) + (u + v) := by
  cases u with
  | bot => simp
  | top => exact absurd rfl hu
  | coe a =>
    cases v with
    | bot => simp
    | top => exact absurd rfl hv
    | coe b =>
      rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, add_assoc]

private lemma ereal_two_mul_eq_add_self (u : EReal) : (2 : EReal) * u = u + u := by
  cases u with
  | bot => rw [EReal.mul_bot_of_pos (by norm_num), EReal.bot_add]
  | top => rw [EReal.mul_top_of_pos (by norm_num), EReal.top_add_top]
  | coe a =>
    have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
    rw [h2, ← EReal.coe_mul, ← EReal.coe_add]
    congr 1; ring

private lemma ereal_sub_coe_mono {u v : EReal} (huv : u ≤ v) (r : ℝ) :
    u - (r : EReal) ≤ v - (r : EReal) := by
  cases u with
  | bot => simp
  | top => rw [top_le_iff] at huv; rw [huv]
  | coe a =>
    cases v with
    | bot => exact absurd huv (not_le.mpr (EReal.bot_lt_coe a))
    | top => rw [EReal.top_sub_coe]; exact le_top
    | coe b =>
      rw [← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [EReal.coe_le_coe_iff.mp huv]

private lemma sexualPhiTerm_bot (c r : ℝ) : (c : EReal) + (2 : EReal) * ⊥ - (r : EReal) = ⊥ := by
  rw [EReal.mul_bot_of_pos (by norm_num), EReal.add_bot, EReal.bot_sub]

private lemma sexualPhiTerm_coe (c v r : ℝ) :
    (c : EReal) + (2 : EReal) * (v : EReal) - (r : EReal) = ((c + 2 * v - r : ℝ) : EReal) := by
  have h2 : (2 : EReal) = ((2 : ℝ) : EReal) := rfl
  rw [h2, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]

/-- Sexual reproduction reduction (`\eqref{eq: sex2}` equals `\eqref{eq:sex1}`): whenever $g$ is
a concave profile, `sexualPhiTwo` reduces to `sexualPhiOne`. -/
theorem sexualPhiTwo_eq_sexualPhiOne (γ μ ξ : ℝ) {g : ℝ → EReal}
    (hg : IsConcaveProfile g) (x : ℝ) :
    sexualPhiTwo γ μ ξ g x = sexualPhiOne γ μ ξ g x := by
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun y₁ y₂ ↦ ?_
    have hmid : g y₁ + g y₂ ≤ (2 : EReal) * g ((y₁ + y₂) / 2) :=
      hg.add_le_two_mul_midpoint y₁ y₂
    have hadd :
        ((1 - 2 * γ : ℝ) : EReal) + g y₁ + g y₂ ≤
          ((1 - 2 * γ : ℝ) : EReal) + (2 : EReal) * g ((y₁ + y₂) / 2) := by
      rw [ereal_coe_add_add (1 - 2 * γ) (hg.ne_top y₁) (hg.ne_top y₂)]
      exact add_le_add le_rfl hmid
    have hterm := ereal_sub_coe_mono hadd (|x - (y₁ + y₂) / 2| + μ * max (ξ - x) 0)
    exact hterm.trans (le_iSup (fun y ↦
      ((1 - 2 * γ : ℝ) : EReal) + (2 : EReal) * g y -
        ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal)) ((y₁ + y₂) / 2))
  · refine iSup_le fun y ↦ ?_
    have hself :
        ((1 - 2 * γ : ℝ) : EReal) + (2 : EReal) * g y -
            ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal) =
          ((1 - 2 * γ : ℝ) : EReal) + g y + g y -
            ((|x - (y + y) / 2| + μ * max (ξ - x) 0 : ℝ) : EReal) := by
      have hy : (y + y) / 2 = y := by ring
      rw [hy, ereal_two_mul_eq_add_self,
        ereal_coe_add_add (1 - 2 * γ) (hg.ne_top y) (hg.ne_top y)]
    rw [hself]
    exact le_iSup₂ (f := fun y₁ y₂ ↦
      ((1 - 2 * γ : ℝ) : EReal) + g y₁ + g y₂ -
        ((|x - (y₁ + y₂) / 2| + μ * max (ξ - x) 0 : ℝ) : EReal)) y y

/-! ### 2. Sexual Dynamics and Concavity Preservation -/

/-- Single-step genotypic profile update $g_n = \pi \circ \Phi_{s_n}^{\mathrm{sex}}[g_{n-1}]$ for
the sexual model. -/
noncomputable def sexualGenoStep (γ μ s : ℝ) (g : ℝ → EReal) (x : ℝ) : EReal :=
  piProj (sexualPhiOne γ μ s g x)

/-- Definitional expansion of `sexualGenoStep`. -/
theorem sexualGenoStep_def (γ μ s : ℝ) (g : ℝ → EReal) :
    sexualGenoStep γ μ s g = fun x ↦ piProj (sexualPhiOne γ μ s g x) := by rfl

/-- Pointwise evaluation of `sexualGenoStep`. -/
theorem sexualGenoStep_apply (γ μ s : ℝ) (g : ℝ → EReal) (x : ℝ) :
    sexualGenoStep γ μ s g x = piProj (sexualPhiOne γ μ s g x) := by rfl

/-- Recursive sexual genotypic profile sequence $g_n$ for a given threshold sequence
`sSeq : ℕ → ℝ`. -/
noncomputable def sexualDynGeno (γ μ : ℝ) (g₀ : ℝ → EReal) (sSeq : ℕ → ℝ) :
    ℕ → ℝ → EReal
  | 0 => g₀
  | n + 1 => sexualGenoStep γ μ (sSeq n) (sexualDynGeno γ μ g₀ sSeq n)

/-- Step zero of `sexualDynGeno`. -/
@[simp]
theorem sexualDynGeno_zero (γ μ : ℝ) (g₀ : ℝ → EReal) (sSeq : ℕ → ℝ) :
    sexualDynGeno γ μ g₀ sSeq 0 = g₀ := by rfl

/-- Successor step of `sexualDynGeno`. -/
@[simp]
theorem sexualDynGeno_succ (γ μ : ℝ) (g₀ : ℝ → EReal) (sSeq : ℕ → ℝ) (n : ℕ) :
    sexualDynGeno γ μ g₀ sSeq (n + 1) =
      sexualGenoStep γ μ (sSeq n) (sexualDynGeno γ μ g₀ sSeq n) := by rfl

/-- Sexual free-boundary mass conservation (`\eqref{eq: deterministicDynamic2sex}`,
`\eqref{eq:sex1}`): whenever $\gamma > 0$ and $\sup_x \Phi_s^{\mathrm{sex}}[g](x) = \gamma$,
truncation by $\pi$ preserves the supremum $\sup_x g_{\mathrm{next}}(x) = \gamma$. -/
theorem iSup_sexualGenoStep_eq_gamma {γ μ s : ℝ} (hγ0 : 0 < γ) {g : ℝ → EReal}
    (hsup : ⨆ x : ℝ, sexualPhiOne γ μ s g x = (γ : EReal)) :
    ⨆ x : ℝ, sexualGenoStep γ μ s g x = (γ : EReal) := by
  have hle : ⨆ x : ℝ, sexualGenoStep γ μ s g x ≤ (γ : EReal) :=
    (iSup_mono fun x ↦ piProj_le_self _).trans_eq hsup
  have hge : ∀ ε : ℝ, 0 < ε → ((γ - ε : ℝ) : EReal) ≤ ⨆ x : ℝ, sexualGenoStep γ μ s g x := by
    intro ε hε
    obtain ⟨x, hx⟩ := lt_iSup_iff.mp
      (hsup ▸ EReal.coe_lt_coe_iff.mpr (max_lt (show γ - ε < γ by linarith) hγ0))
    have hnonneg : (0 : EReal) ≤ sexualPhiOne γ μ s g x :=
      (EReal.coe_nonneg.mpr (le_max_right _ _)).trans hx.le
    exact (EReal.coe_le_coe_iff.mpr (le_max_left _ _)).trans
      ((hx.le.trans_eq (by rw [sexualGenoStep_apply, piProj_of_nonneg hnonneg])).trans
        (le_iSup (sexualGenoStep γ μ s g) x))
  cases hval : ⨆ x : ℝ, sexualGenoStep γ μ s g x with
  | bot => exact absurd (hval ▸ hge 1 zero_lt_one) (not_le.mpr (EReal.bot_lt_coe _))
  | top => exact absurd (hval ▸ hle) (not_le.mpr (EReal.coe_lt_top γ))
  | coe r =>
    rw [hval] at hle hge; congr 1
    exact le_antisymm (EReal.coe_le_coe_iff.mp hle)
      (le_of_forall_pos_le_add fun ε hε ↦ by linarith [EReal.coe_le_coe_iff.mp (hge ε hε)])

/-- Hypograph convexity of `sexualPhiOne` for any concave profile `g` and `μ ≥ 0`. -/
theorem convex_hypograph_sexualPhiOne (γ : ℝ) {μ : ℝ} (ξ : ℝ) (hμ : 0 ≤ μ)
    {g : ℝ → EReal} (hg : IsConcaveProfile g) :
    Convex ℝ (Convex.hypograph (sexualPhiOne γ μ ξ g)) := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
  simp only [Convex.mem_hypograph_iff, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | _
  · obtain rfl : b = 1 := by linarith
    simpa using hx₂
  rcases eq_or_lt_of_le hb with rfl | _
  · obtain rfl : a = 1 := by linarith
    simpa using hx₁
  let F : ℝ → ℝ → EReal := fun x y ↦
    ((1 - 2 * γ : ℝ) : EReal) + (2 : EReal) * g y -
      ((|x - y| + μ * max (ξ - x) 0 : ℝ) : EReal)
  have hstep : ∀ ε : ℝ, 0 < ε →
      ((a * r₁ + b * r₂ - ε : ℝ) : EReal) ≤ sexualPhiOne γ μ ξ g (a * x₁ + b * x₂) := by
    intro ε hε
    obtain ⟨y₁, hy₁⟩ := lt_iSup_iff.mp
      ((EReal.coe_lt_coe_iff.mpr (by linarith : r₁ - ε < r₁)).trans_le hx₁)
    obtain ⟨y₂, hy₂⟩ := lt_iSup_iff.mp
      ((EReal.coe_lt_coe_iff.mpr (by linarith : r₂ - ε < r₂)).trans_le hx₂)
    have hg₁_bot : g y₁ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, sexualPhiTerm_bot] at hy₁; exact absurd hy₁ (not_lt.mpr bot_le)
    have hg₂_bot : g y₂ ≠ ⊥ := fun hbot ↦ by
      rw [hbot, sexualPhiTerm_bot] at hy₂; exact absurd hy₂ (not_lt.mpr bot_le)
    have hcoe₁ : g y₁ = ((g y₁).toReal : EReal) := (EReal.coe_toReal (hg.ne_top y₁) hg₁_bot).symm
    have hcoe₂ : g y₂ = ((g y₂).toReal : EReal) := (EReal.coe_toReal (hg.ne_top y₂) hg₂_bot).symm
    have hF₁ : F x₁ y₁ =
        ((1 - 2 * γ + 2 * (g y₁).toReal - (|x₁ - y₁| + μ * max (ξ - x₁) 0) : ℝ) : EReal) := by
      dsimp only [F]; rw [hcoe₁]; exact sexualPhiTerm_coe _ _ _
    have hF₂ : F x₂ y₂ =
        ((1 - 2 * γ + 2 * (g y₂).toReal - (|x₂ - y₂| + μ * max (ξ - x₂) 0) : ℝ) : EReal) := by
      dsimp only [F]; rw [hcoe₂]; exact sexualPhiTerm_coe _ _ _
    have hr₁ : r₁ - ε < 1 - 2 * γ + 2 * (g y₁).toReal - (|x₁ - y₁| + μ * max (ξ - x₁) 0) :=
      EReal.coe_lt_coe_iff.mp (hF₁ ▸ hy₁)
    have hr₂ : r₂ - ε < 1 - 2 * γ + 2 * (g y₂).toReal - (|x₂ - y₂| + μ * max (ξ - x₂) 0) :=
      EReal.coe_lt_coe_iff.mp (hF₂ ▸ hy₂)
    have hcomb := hg.le_comb hg₁_bot hg₂_bot ha hb hab
    have habs : |(a * x₁ + b * x₂) - (a * y₁ + b * y₂)| ≤ a * |x₁ - y₁| + b * |x₂ - y₂| := by
      calc |(a * x₁ + b * x₂) - (a * y₁ + b * y₂)|
          = |a * (x₁ - y₁) + b * (x₂ - y₂)| := by congr 1; ring
        _ ≤ |a * (x₁ - y₁)| + |b * (x₂ - y₂)| := abs_add_le _ _
        _ = a * |x₁ - y₁| + b * |x₂ - y₂| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hmax : max (ξ - (a * x₁ + b * x₂)) 0 ≤ a * max (ξ - x₁) 0 + b * max (ξ - x₂) 0 := by
      refine max_le ?_ (by positivity)
      have hlin : ξ - (a * x₁ + b * x₂) = a * (ξ - x₁) + b * (ξ - x₂) := by
        calc ξ - (a * x₁ + b * x₂) = (a + b) * ξ - (a * x₁ + b * x₂) := by rw [hab, one_mul]
          _ = a * (ξ - x₁) + b * (ξ - x₂) := by ring
      rw [hlin]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
    have hpen :
        |(a * x₁ + b * x₂) - (a * y₁ + b * y₂)| + μ * max (ξ - (a * x₁ + b * x₂)) 0 ≤
          a * (|x₁ - y₁| + μ * max (ξ - x₁) 0) + b * (|x₂ - y₂| + μ * max (ξ - x₂) 0) := by
      linarith [mul_le_mul_of_nonneg_left hmax hμ]
    have hreal_bound :
        a * r₁ + b * r₂ - ε ≤
          1 - 2 * γ + 2 * (a * (g y₁).toReal + b * (g y₂).toReal) -
            (|(a * x₁ + b * x₂) - (a * y₁ + b * y₂)| + μ * max (ξ - (a * x₁ + b * x₂)) 0) := by
      have ha_mul := mul_le_mul_of_nonneg_left hr₁.le ha
      have hb_mul := mul_le_mul_of_nonneg_left hr₂.le hb
      have hcomb_lin : a * (r₁ - ε) + b * (r₂ - ε) = a * r₁ + b * r₂ - ε := by
        calc a * (r₁ - ε) + b * (r₂ - ε) = a * r₁ + b * r₂ - (a + b) * ε := by ring
          _ = a * r₁ + b * r₂ - ε := by rw [hab, one_mul]
      have hconst : a * (1 - 2 * γ) + b * (1 - 2 * γ) = 1 - 2 * γ := by
        calc a * (1 - 2 * γ) + b * (1 - 2 * γ) = (a + b) * (1 - 2 * γ) := by ring
          _ = 1 - 2 * γ := by rw [hab, one_mul]
      linarith
    have hereal_bound :
        ((a * r₁ + b * r₂ - ε : ℝ) : EReal) ≤
          ((1 - 2 * γ : ℝ) : EReal) +
            (2 : EReal) * ((a * (g y₁).toReal + b * (g y₂).toReal : ℝ) : EReal) -
            ((|(a * x₁ + b * x₂) - (a * y₁ + b * y₂)| +
              μ * max (ξ - (a * x₁ + b * x₂)) 0 : ℝ) : EReal) := by
      rw [sexualPhiTerm_coe, EReal.coe_le_coe_iff]
      exact hreal_bound
    have h2comb :
        (2 : EReal) * ((a * (g y₁).toReal + b * (g y₂).toReal : ℝ) : EReal) ≤
          (2 : EReal) * g (a * y₁ + b * y₂) := by
      rw [ereal_two_mul_eq_add_self, ereal_two_mul_eq_add_self]
      exact add_le_add hcomb hcomb
    have hmono :
        ((1 - 2 * γ : ℝ) : EReal) +
            (2 : EReal) * ((a * (g y₁).toReal + b * (g y₂).toReal : ℝ) : EReal) -
            ((|(a * x₁ + b * x₂) - (a * y₁ + b * y₂)| +
              μ * max (ξ - (a * x₁ + b * x₂)) 0 : ℝ) : EReal) ≤
          F (a * x₁ + b * x₂) (a * y₁ + b * y₂) :=
      ereal_sub_coe_mono (add_le_add le_rfl h2comb) _
    exact (hereal_bound.trans hmono).trans (le_iSup (F (a * x₁ + b * x₂)) (a * y₁ + b * y₂))
  cases hz : sexualPhiOne γ μ ξ g (a * x₁ + b * x₂) with
  | bot =>
    have h1 := hstep 1 zero_lt_one; rw [hz] at h1
    exact absurd h1 (not_le.mpr (EReal.bot_lt_coe _))
  | top => exact le_top
  | coe c =>
    rw [EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hε' := hstep ε hε; rw [hz, EReal.coe_le_coe_iff] at hε'; linarith

/-- Uniform upper bound on `sexualPhiOne` when `g` is bounded above by `M` and `0 ≤ μ`. -/
theorem sexualPhiOne_le_of_bddAbove (γ : ℝ) {μ : ℝ} (ξ : ℝ) (hμ : 0 ≤ μ)
    {g : ℝ → EReal} {M : ℝ} (hM : ∀ y : ℝ, g y ≤ (M : EReal)) (x : ℝ) :
    sexualPhiOne γ μ ξ g x ≤ ((1 - 2 * γ + 2 * M : ℝ) : EReal) := by
  rw [sexualPhiOne_apply]
  refine iSup_le fun y ↦ ?_
  have h2M : (2 : EReal) * g y ≤ ((2 * M : ℝ) : EReal) := by
    calc (2 : EReal) * g y = g y + g y := ereal_two_mul_eq_add_self (g y)
      _ ≤ (M : EReal) + (M : EReal) := add_le_add (hM y) (hM y)
      _ = ((2 * M : ℝ) : EReal) := by rw [← EReal.coe_add]; congr 1; ring
  have hadd :
      ((1 - 2 * γ : ℝ) : EReal) + (2 : EReal) * g y ≤ ((1 - 2 * γ + 2 * M : ℝ) : EReal) :=
    (add_le_add le_rfl h2M).trans_eq (by rw [← EReal.coe_add])
  have hsub := ereal_sub_coe_mono hadd (|x - y| + μ * max (ξ - x) 0)
  refine hsub.trans ?_
  rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
  have hnonneg : 0 ≤ |x - y| + μ * max (ξ - x) 0 := by positivity
  linarith

/-- Preservation of `IsConcaveProfile` by `sexualPhiOne` when sups stay finite. -/
theorem sexualPhiOne_isConcaveProfile (γ : ℝ) {μ : ℝ} (ξ : ℝ) (hμ : 0 ≤ μ)
    {g : ℝ → EReal} (hg : IsConcaveProfile g)
    (hnt : ∀ x : ℝ, sexualPhiOne γ μ ξ g x ≠ ⊤) :
    IsConcaveProfile (sexualPhiOne γ μ ξ g) :=
  (isConcaveProfile_def _).mpr ⟨hnt, convex_hypograph_sexualPhiOne γ ξ hμ hg⟩

/-- Preservation of `IsConcaveProfile` by `sexualPhiOne` for any bounded-above concave
profile. -/
theorem sexualPhiOne_isConcaveProfile_of_bddAbove (γ : ℝ) {μ : ℝ} (ξ : ℝ) (hμ : 0 ≤ μ)
    {g : ℝ → EReal} (hg : IsConcaveProfile g)
    (hbdd : ∃ M : ℝ, ∀ y : ℝ, g y ≤ (M : EReal)) :
    IsConcaveProfile (sexualPhiOne γ μ ξ g) := by
  obtain ⟨M, hM⟩ := hbdd
  refine sexualPhiOne_isConcaveProfile γ ξ hμ hg fun x ↦ ?_
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (sexualPhiOne_le_of_bddAbove γ ξ hμ hM x)

/-- Preservation of `IsConcaveProfile` by `sexualGenoStep`. -/
theorem sexualGenoStep_isConcaveProfile (γ : ℝ) {μ : ℝ} (s : ℝ) (hμ : 0 ≤ μ)
    {g : ℝ → EReal} (hg : IsConcaveProfile g)
    (hnt : ∀ x : ℝ, sexualPhiOne γ μ s g x ≠ ⊤) :
    IsConcaveProfile (sexualGenoStep γ μ s g) := by
  have hphi := sexualPhiOne_isConcaveProfile γ s hμ hg hnt
  simpa [sexualGenoStep_def] using hphi.comp_piProj

/-- Intermediate profiles in `sexualDynGeno` remain uniformly bounded above whenever `g₀` is
bounded above and `0 ≤ μ`. -/
theorem sexualDynGeno_bddAbove (γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) {g₀ : ℝ → EReal}
    (hbdd : ∃ M : ℝ, ∀ y : ℝ, g₀ y ≤ (M : EReal)) (sSeq : ℕ → ℝ) (n : ℕ) :
    ∃ M : ℝ, ∀ y : ℝ, sexualDynGeno γ μ g₀ sSeq n y ≤ (M : EReal) := by
  induction n with
  | zero => exact hbdd
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨1 - 2 * γ + 2 * M, fun x ↦ ?_⟩
    rw [sexualDynGeno_succ, sexualGenoStep_apply]
    exact (piProj_le_self _).trans (sexualPhiOne_le_of_bddAbove γ (sSeq n) hμ hM x)

/-- Preservation of `IsConcaveProfile` along the sexual genotypic recursion `sexualDynGeno` when
the initial profile `g₀` is bounded above. -/
theorem sexualDynGeno_isConcaveProfile (γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) {g₀ : ℝ → EReal}
    (hg₀ : IsConcaveProfile g₀) (hbdd : ∃ M : ℝ, ∀ y : ℝ, g₀ y ≤ (M : EReal))
    (sSeq : ℕ → ℝ) (n : ℕ) :
    IsConcaveProfile (sexualDynGeno γ μ g₀ sSeq n) := by
  induction n with
  | zero => exact hg₀
  | succ n ih =>
    obtain ⟨M, hM⟩ := sexualDynGeno_bddAbove γ hμ hbdd sSeq n
    have hphi := sexualPhiOne_isConcaveProfile_of_bddAbove γ (sSeq n) hμ ih ⟨M, hM⟩
    simpa [sexualDynGeno_succ, sexualGenoStep_def] using hphi.comp_piProj

/-- Preservation of `IsConcaveProfile` along `sexualDynGeno` assuming finiteness of intermediate
suprema up to generation `n`. -/
theorem sexualDynGeno_isConcaveProfile_of_ne_top (γ : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    {g₀ : ℝ → EReal} (hg₀ : IsConcaveProfile g₀) (sSeq : ℕ → ℝ) (n : ℕ)
    (hnt : ∀ k < n, ∀ x : ℝ, sexualPhiOne γ μ (sSeq k) (sexualDynGeno γ μ g₀ sSeq k) x ≠ ⊤) :
    IsConcaveProfile (sexualDynGeno γ μ g₀ sSeq n) := by
  induction n with
  | zero => exact hg₀
  | succ n ih =>
    have ih' := ih fun k hk ↦ hnt k (Nat.lt_succ_of_lt hk)
    exact sexualGenoStep_isConcaveProfile γ (sSeq n) hμ ih' (hnt n (Nat.lt_succ_self n))

end Papers.arxiv_2503_21849

end
