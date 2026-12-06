module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Anton Åkerman, Pontus Giselsson,
   "Extending Douglas-Rachford Splitting for Convex Optimization", arXiv:2511.19637 (v2),
   https://arxiv.org/abs/2511.19637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19637.LyapunovConvergence
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Abel
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential
import TauCeti.Data.EReal.Operations

/-!
# Ergodic Primal-Dual Gap Convergence Rates

Formalization under standard Lean axioms of the primal-dual optimality characterization,
Fenchel Lagrangians, primal-dual gap functions, Bregman-conjugate identity, ergodic iterates,
and ergodic $\mathcal{O}(1/K)$ convergence rate over $S^{(1)} \cup S^{(2)}$ from Section 5 of
Max Nilsson, Anton Åkerman, and Pontus Giselsson, "Extending Douglas-Rachford Splitting for
Convex Optimization" (`arXiv:2511.19637v2`).

## Main declarations

- **Primal-dual optimality pairs**: `IsPrimalDualOptPair`,
  `isPrimalDualOptPair_iff_neg_mem_subdifferential`,
  `exists_isPrimalDualOptPair_iff_mem_zeroSet`, `edrUStar_add_smul`,
  `mem_extendedDRFix_of_isPrimalDualOptPair`, `isPrimalDualOptPair_edrUStar_of_mem_extendedDRFix`.
- **Fenchel Lagrangians and primal-dual gaps**: `fenchelLagrangian`, `dualFenchelLagrangian`,
  `primalDualGap`, `dualPrimalDualGap`, `primalDualGap_eq_add_subgradientBregman`,
  `dualPrimalDualGap_eq_add_subgradientBregman`, `primalDualGap_nonneg`,
  `dualPrimalDualGap_nonneg`, `convex_epigraph_primalDualGap`, `convex_epigraph_dualPrimalDualGap`,
  `convexOn_toReal_primalDualGap`, `convexOn_toReal_dualPrimalDualGap`.
- **Bregman-conjugate and iterate duality-gap identities**:
  `subgradientBregman_add_fenchelConjugate`, `primalDualGap_add_dualPrimalDualGap_edrSeq`,
  `toReal_primalDualGap_add_dualPrimalDualGap_edrSeq`.
- **Ergodic iterates and $\mathcal{O}(1/K)$ convergence rates**: `edrErgodicX1`, `edrErgodicX2`,
  `edrErgodicU1`, `edrErgodicU2`, `toReal_ergodic_primalDualGap_add_dual_le_S1`,
  `ergodic_primalDualGap_add_dual_le_S1`, `toReal_ergodic_primalDualGap_add_dual_le_S2`,
  `ergodic_primalDualGap_add_dual_le_S2`, `ergodic_primalDualGap_isBigO_inv`,
  `tendsto_ergodic_primalDualGap_zero`, `tendsto_ergodic_primalDualGap_zero_ereal`.
- **Non-vacuity witness**: `exists_nontrivial_ergodic_primalDualGap_witness`.

## Source correspondence

Anchored to `sections/5_Additional_convergence_results.tex`:
- Eq. (10): `IsPrimalDualOptPair`,
  `isPrimalDualOptPair_iff_neg_mem_subdifferential`,
  `exists_isPrimalDualOptPair_iff_mem_zeroSet`, `mem_extendedDRFix_of_isPrimalDualOptPair`.
- Lagrangians and primal-dual gap definitions:
  `fenchelLagrangian`, `dualFenchelLagrangian`, `primalDualGap`, `dualPrimalDualGap`,
  `primalDualGap_eq_add_subgradientBregman`, `dualPrimalDualGap_eq_add_subgradientBregman`,
  `primalDualGap_nonneg`, `dualPrimalDualGap_nonneg`, `convex_epigraph_primalDualGap`,
  `convex_epigraph_dualPrimalDualGap`.
- Definition 5.1: `edrErgodicX1`, `edrErgodicX2`, `edrErgodicU1`,
  `edrErgodicU2`.
- Eq. (14): `subgradientBregman_add_fenchelConjugate`.
- Eq. (15): `primalDualGap_add_dualPrimalDualGap_edrSeq`.
- Section 5 ergodic $\mathcal{O}(1/K)$ proposition: `toReal_ergodic_primalDualGap_add_dual_le_S1`,
  `toReal_ergodic_primalDualGap_add_dual_le_S2`, `ergodic_primalDualGap_isBigO_inv`,
  `tendsto_ergodic_primalDualGap_zero`.

## Formalization Notes

None.
-/

public section

open Asymptotics Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_19637

/-! ### Primal-Dual Optimality Condition -/

section PrimalDualOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A pair $(x^\star, u^\star) \in H^2$ is a primal-dual optimal pair for $(f, g)$ if
$u^\star \in \partial f(x^\star)$ and $x^\star \in \partial g^\star(-u^\star)$. -/
@[expose] def IsPrimalDualOptPair (f g : H → EReal) (xStar uStar : H) : Prop :=
  uStar ∈ TauCeti.subdifferential (innerₗ H) f xStar ∧
    xStar ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) (-uStar)

/-- Definitional unfolding of `IsPrimalDualOptPair`. -/
theorem isPrimalDualOptPair_def (f g : H → EReal) (xStar uStar : H) :
    IsPrimalDualOptPair f g xStar uStar =
      (uStar ∈ TauCeti.subdifferential (innerₗ H) f xStar ∧
        xStar ∈ TauCeti.subdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) g) (-uStar)) := rfl

/-- Logical equivalence characterizing `IsPrimalDualOptPair`. -/
@[simp, grind =]
theorem isPrimalDualOptPair_iff {f g : H → EReal} {xStar uStar : H} :
    IsPrimalDualOptPair f g xStar uStar ↔
      uStar ∈ TauCeti.subdifferential (innerₗ H) f xStar ∧
        xStar ∈ TauCeti.subdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) g) (-uStar) := Iff.rfl

/-- For a closed proper convex function $g$ on a real Hilbert space, `IsPrimalDualOptPair f g`
is equivalent to $u^\star \in \partial f(x^\star)$ and $-u^\star \in \partial g(x^\star)$. -/
theorem isPrimalDualOptPair_iff_neg_mem_subdifferential [CompleteSpace H]
    {f g : H → EReal} (hg : VariationalAnalysis.InGamma0 g) {xStar uStar : H} :
    IsPrimalDualOptPair f g xStar uStar ↔
      uStar ∈ TauCeti.subdifferential (innerₗ H) f xStar ∧
        -uStar ∈ TauCeti.subdifferential (innerₗ H) g xStar := by
  have hbiconj :
      TauCeti.fenchelConjugate (innerₗ H).flip (TauCeti.fenchelConjugate (innerₗ H) g) xStar =
        g xStar := by
    rw [flip_innerₗ]
    exact congrFun
      (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
        hg.convex_epigraph hg.lowerSemicontinuous hg.ne_bot)
      xStar
  have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ H) (y := -uStar) hbiconj
  rw [flip_innerₗ] at hrec
  rw [isPrimalDualOptPair_iff, hrec]

/-- Symmetry of primal-dual optimality pairs: if $(x^\star, u^\star)$ is a primal-dual optimal
pair for $(f, g)$ with $g$ closed, proper, and convex, then $(x^\star, -u^\star)$ is a
primal-dual optimal pair for $(g, f)$. -/
theorem IsPrimalDualOptPair.symm [CompleteSpace H] {f g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) :
    IsPrimalDualOptPair g f xStar (-uStar) := by
  have hmem := (isPrimalDualOptPair_iff_neg_mem_subdifferential hg).mp hpair
  refine ⟨hmem.2, ?_⟩
  rw [neg_neg]
  simpa only [flip_innerₗ] using
    TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hmem.1

/-- On a real Hilbert space with $g$ closed, proper, and convex, there exists $u^\star$ making
$(x^\star, u^\star)$ a primal-dual optimal pair for $(f, g)$ if and only if
$x^\star \in \mathrm{zer}(\partial f + \partial g)$. -/
theorem exists_isPrimalDualOptPair_iff_mem_zeroSet [CompleteSpace H]
    {f g : H → EReal} (hg : VariationalAnalysis.InGamma0 g) (xStar : H) :
    (∃ uStar : H, IsPrimalDualOptPair f g xStar uStar) ↔
      xStar ∈ MonotoneOperator.zeroSet
        (MonotoneOperator.opAdd (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g)) := by
  simp_rw [isPrimalDualOptPair_iff_neg_mem_subdifferential hg,
    MonotoneOperator.mem_zeroSet_iff, MonotoneOperator.mem_opAdd_iff]
  refine ⟨fun ⟨uStar, hu, hv⟩ ↦ ⟨uStar, hu, -uStar, hv, add_neg_cancel uStar⟩, ?_⟩
  rintro ⟨u, hu, v, hv, huv⟩
  exact ⟨u, hu, (eq_neg_of_add_eq_zero_right huv) ▸ hv⟩

/-- For $\alpha \ne 0$, setting $z^\star = x^\star + \alpha u^\star$ recovers
`edrUStar α xStar zStar = uStar`. -/
@[simp]
theorem edrUStar_add_smul {α : ℝ} (hα : α ≠ 0) (xStar uStar : H) :
    edrUStar α xStar (xStar + α • uStar) = uStar := by
  rw [edrUStar_def, add_sub_cancel_left, inv_smul_smul₀ hα]

/-- Every primal-dual optimal pair $(x^\star, u^\star)$ for closed proper convex $(f, g)$ lifts
explicitly via $z^\star = x^\star + \alpha u^\star$ to a fixed point
$(x^\star, x^\star, z^\star) \in \mathrm{Fix}(\partial f, \partial g, \alpha, \beta)$ with
`edrUStar α xStar zStar = uStar`. -/
theorem mem_extendedDRFix_of_isPrimalDualOptPair [CompleteSpace H]
    {f g : H → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) :
    (xStar, xStar, xStar + α • uStar) ∈
      extendedDRFix (TauCeti.subdifferential (innerₗ H) f)
        (TauCeti.subdifferential (innerₗ H) g) α β := by
  rw [mem_extendedDRFix_iff_mem_sub (isMaximalMonotone_subdifferential_of_inGamma0 hf)
    (isMaximalMonotone_subdifferential_of_inGamma0 hg) hα hβ]
  have hmem := (isPrimalDualOptPair_iff_neg_mem_subdifferential hg).mp hpair
  refine ⟨?_, ?_⟩
  · simpa [add_sub_cancel_left, inv_smul_smul₀ hα.ne'] using hmem.1
  · have hsub : α⁻¹ • (xStar - (xStar + α • uStar)) = -uStar := by
      rw [sub_add_cancel_left, smul_neg, inv_smul_smul₀ hα.ne']
    rw [hsub]
    exact hmem.2

/-- Conversely, every fixed point $(x^\star, x^\star, z^\star) \in
\mathrm{Fix}(\partial f, \partial g, \alpha, \beta)$ defines a primal-dual optimal pair
$(x^\star, u^\star)$ with $u^\star = \alpha^{-1}(z^\star - x^\star)$. -/
theorem isPrimalDualOptPair_edrUStar_of_mem_extendedDRFix [CompleteSpace H]
    {f g : H → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (hg : VariationalAnalysis.InGamma0 g)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈
      extendedDRFix (TauCeti.subdifferential (innerₗ H) f)
        (TauCeti.subdifferential (innerₗ H) g) α β) :
    IsPrimalDualOptPair f g xStar (edrUStar α xStar zStar) := by
  rw [isPrimalDualOptPair_iff_neg_mem_subdifferential hg]
  exact edrUStar_mem_of_mem_extendedDRFix (isMaximalMonotone_subdifferential_of_inGamma0 hf)
    (isMaximalMonotone_subdifferential_of_inGamma0 hg) hα hβ hfix

end PrimalDualOptimality

/-! ### Fenchel Lagrangians and Primal-Dual Gap Functions -/

section LagrangiansAndDualityGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Fenchel Lagrangian $\mathcal{L}(x, u) := f(x) + \langle x, u\rangle - g^\star(u)$. -/
@[expose] noncomputable def fenchelLagrangian (f g : H → EReal) (x u : H) : EReal :=
  f x + (⟪x, u⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ H) g u

/-- Definitional unfolding of `fenchelLagrangian`. -/
theorem fenchelLagrangian_def (f g : H → EReal) (x u : H) :
    fenchelLagrangian f g x u =
      f x + (⟪x, u⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ H) g u := rfl

/-- The dual Fenchel Lagrangian
$\bar{\mathcal{L}}(x, u) := g(x) + \langle x, u\rangle - f^\star(u)$. -/
@[expose] noncomputable def dualFenchelLagrangian (f g : H → EReal) (x u : H) : EReal :=
  g x + (⟪x, u⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ H) f u

/-- Definitional unfolding of `dualFenchelLagrangian`. -/
theorem dualFenchelLagrangian_def (f g : H → EReal) (x u : H) :
    dualFenchelLagrangian f g x u =
      g x + (⟪x, u⟫_ℝ : EReal) - TauCeti.fenchelConjugate (innerₗ H) f u := rfl

/-- Symmetry between the dual Fenchel Lagrangian and the primal Fenchel Lagrangian with
$(f, g)$ swapped. -/
theorem dualFenchelLagrangian_eq_fenchelLagrangian_swap (f g : H → EReal) (x u : H) :
    dualFenchelLagrangian f g x u = fenchelLagrangian g f x u := rfl

/-- The primal-dual gap function
$\mathcal{D}_{x^\star, -u^\star}(x, u) := \mathcal{L}(x, -u^\star) - \mathcal{L}(x^\star, u)$. -/
@[expose] noncomputable def primalDualGap (f g : H → EReal) (xStar uStar x u : H) : EReal :=
  fenchelLagrangian f g x (-uStar) - fenchelLagrangian f g xStar u

/-- Definitional unfolding of `primalDualGap`. -/
theorem primalDualGap_def (f g : H → EReal) (xStar uStar x u : H) :
    primalDualGap f g xStar uStar x u =
      fenchelLagrangian f g x (-uStar) - fenchelLagrangian f g xStar u := rfl

/-- The dual primal-dual gap function
$\bar{\mathcal{D}}_{x^\star, u^\star}(x, u) := \bar{\mathcal{L}}(x, u^\star) -
\bar{\mathcal{L}}(x^\star, u)$. -/
@[expose] noncomputable def dualPrimalDualGap (f g : H → EReal) (xStar uStar x u : H) : EReal :=
  dualFenchelLagrangian f g x uStar - dualFenchelLagrangian f g xStar u

/-- Definitional unfolding of `dualPrimalDualGap`. -/
theorem dualPrimalDualGap_def (f g : H → EReal) (xStar uStar x u : H) :
    dualPrimalDualGap f g xStar uStar x u =
      dualFenchelLagrangian f g x uStar - dualFenchelLagrangian f g xStar u := rfl

/-- Symmetry relating `dualPrimalDualGap f g xStar uStar` to
`primalDualGap g f xStar (-uStar)`. -/
theorem dualPrimalDualGap_eq_primalDualGap_swap (f g : H → EReal) (xStar uStar x u : H) :
    dualPrimalDualGap f g xStar uStar x u = primalDualGap g f xStar (-uStar) x u := by
  simp only [dualPrimalDualGap_def, primalDualGap_def,
    dualFenchelLagrangian_eq_fenchelLagrangian_swap, neg_neg]

/-- Decomposition of `primalDualGap` as a sum of extended-real parts when $(x^\star, u^\star)$ is a
primal-dual optimal pair:
$\mathcal{D}_{x^\star, -u^\star}(x, u) = (f(x) - f(x^\star) - \langle u^\star, x - x^\star\rangle)
+ (g^\star(u) - g^\star(-u^\star) - \langle x^\star, u + u^\star\rangle)$. -/
private lemma primalDualGap_eq_ereal_sum {f g : H → EReal} {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (x u : H) :
    primalDualGap f g xStar uStar x u =
      (f x + (⟪x, -uStar⟫_ℝ - (TauCeti.fenchelConjugate (innerₗ H) g (-uStar)).toReal : ℝ)) +
        (TauCeti.fenchelConjugate (innerₗ H) g u +
          (-(f xStar).toReal - ⟪xStar, u⟫_ℝ : ℝ)) := by
  have hfx_top : f xStar ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hpair.1
  have hfx_bot : f xStar ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hpair.1
  have hgu_top : TauCeti.fenchelConjugate (innerₗ H) g (-uStar) ≠ ⊤ :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hpair.2
  have hgu_bot : TauCeti.fenchelConjugate (innerₗ H) g (-uStar) ≠ ⊥ :=
    TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hpair.2
  have hbot_f : f x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hpair.1 x
  have hbot_g : TauCeti.fenchelConjugate (innerₗ H) g u ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hpair.2 u
  rw [primalDualGap_def, fenchelLagrangian_def, fenchelLagrangian_def]
  conv_lhs =>
    rw [← EReal.coe_toReal hfx_top hfx_bot, ← EReal.coe_toReal hgu_top hgu_bot]
  have hL1 :
      f x + (⟪x, -uStar⟫_ℝ : EReal) -
          ((TauCeti.fenchelConjugate (innerₗ H) g (-uStar)).toReal : EReal) =
        f x + ((⟪x, -uStar⟫_ℝ -
          (TauCeti.fenchelConjugate (innerₗ H) g (-uStar)).toReal : ℝ) : EReal) := by
    rw [sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add, sub_eq_add_neg]
  have hL2 :
      -(((f xStar).toReal : EReal) + (⟪xStar, u⟫_ℝ : EReal) -
          TauCeti.fenchelConjugate (innerₗ H) g u) =
        TauCeti.fenchelConjugate (innerₗ H) g u +
          ((-(f xStar).toReal - ⟪xStar, u⟫_ℝ : ℝ) : EReal) := by
    rw [← EReal.coe_add, EReal.neg_coe_sub, sub_eq_add_neg, ← EReal.coe_neg, neg_add,
      sub_eq_add_neg]
  rw [sub_eq_add_neg, hL1, hL2]

/-- At any primal-dual optimal pair, `primalDualGap` never takes $-\infty$. -/
theorem primalDualGap_ne_bot {f g : H → EReal} {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (x u : H) :
    primalDualGap f g xStar uStar x u ≠ ⊥ := by
  rw [primalDualGap_eq_ereal_sum hpair]
  have hbot_f : f x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hpair.1 x
  have hbot_g : TauCeti.fenchelConjugate (innerₗ H) g u ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hpair.2 u
  exact EReal.add_ne_bot_iff.mpr
    ⟨EReal.add_ne_bot_iff.mpr ⟨hbot_f, EReal.coe_ne_bot _⟩,
      EReal.add_ne_bot_iff.mpr ⟨hbot_g, EReal.coe_ne_bot _⟩⟩

/-- At any primal-dual optimal pair, `primalDualGap` is finite if and only if
$x \in \mathrm{dom}\, f$ and $u \in \mathrm{dom}\, g^\star$. -/
theorem primalDualGap_ne_top_iff {f g : H → EReal} {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (x u : H) :
    primalDualGap f g xStar uStar x u ≠ ⊤ ↔
      x ∈ funEffectiveDomain f ∧
        u ∈ funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g) := by
  have hbot_f : f x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hpair.1 x
  have hbot_g : TauCeti.fenchelConjugate (innerₗ H) g u ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hpair.2 u
  have h1_bot : f x + ((⟪x, -uStar⟫_ℝ -
      (TauCeti.fenchelConjugate (innerₗ H) g (-uStar)).toReal : ℝ) : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hbot_f, EReal.coe_ne_bot _⟩
  have h2_bot : TauCeti.fenchelConjugate (innerₗ H) g u +
      ((-(f xStar).toReal - ⟪xStar, u⟫_ℝ : ℝ) : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hbot_g, EReal.coe_ne_bot _⟩
  rw [primalDualGap_eq_ereal_sum hpair, EReal.add_ne_top_iff_ne_top₂ h1_bot h2_bot,
    EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _),
    mem_funEffectiveDomain_iff, mem_funEffectiveDomain_iff]

/-- Bregman decomposition of `primalDualGap`: on $\mathrm{dom}\, f \times \mathrm{dom}\, g^\star$,
$\mathcal{D}_{x^\star, -u^\star}(x, u) = D_f(x, x^\star, u^\star) +
D_{g^\star}(u, -u^\star, x^\star)$. -/
theorem primalDualGap_eq_add_subgradientBregman {f g : H → EReal} {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) {x u : H}
    (hx : x ∈ funEffectiveDomain f)
    (hu : u ∈ funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g)) :
    primalDualGap f g xStar uStar x u =
      ((subgradientBregman f x xStar uStar +
        subgradientBregman (TauCeti.fenchelConjugate (innerₗ H) g) u (-uStar) xStar : ℝ) :
        EReal) := by
  have hfx_bot : f x ≠ ⊥ := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hpair.1 x
  have hgu_bot : TauCeti.fenchelConjugate (innerₗ H) g u ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hpair.2 u
  rw [primalDualGap_eq_ereal_sum hpair]
  conv_lhs =>
    rw [← EReal.coe_toReal hx hfx_bot, ← EReal.coe_toReal hu hgu_bot]
  simp only [← EReal.coe_add, EReal.coe_eq_coe_iff, subgradientBregman_def,
    inner_neg_right, inner_sub_right, sub_neg_eq_add, inner_add_right]
  rw [real_inner_comm x uStar, real_inner_comm xStar uStar]
  ring

/-- Nonnegativity of `primalDualGap` everywhere on $H^2$ at any primal-dual optimal pair. -/
theorem primalDualGap_nonneg {f g : H → EReal} {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (x u : H) :
    0 ≤ primalDualGap f g xStar uStar x u := by
  by_cases htop : primalDualGap f g xStar uStar x u = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨hx, hu⟩ := (primalDualGap_ne_top_iff hpair x u).mp htop
    rw [primalDualGap_eq_add_subgradientBregman hpair hx hu, EReal.coe_nonneg]
    exact add_nonneg
      (subgradientBregman_nonneg_of_mem_subdifferential hx hpair.1)
      (subgradientBregman_nonneg_of_mem_subdifferential hu hpair.2)

/-- Nonnegativity of `(primalDualGap f g xStar uStar x u).toReal`. -/
theorem toReal_primalDualGap_nonneg {f g : H → EReal} {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (x u : H) :
    0 ≤ (primalDualGap f g xStar uStar x u).toReal :=
  EReal.toReal_nonneg (primalDualGap_nonneg hpair x u)

/-- Vanishing of `primalDualGap` at the saddle point $(x^\star, -u^\star)$. -/
theorem primalDualGap_self {f g : H → EReal} {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) :
    primalDualGap f g xStar uStar xStar (-uStar) = 0 := by
  have hx : xStar ∈ funEffectiveDomain f :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hpair.1
  have hu : -uStar ∈ funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g) :=
    TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hpair.2
  rw [primalDualGap_eq_add_subgradientBregman hpair hx hu, subgradientBregman_self,
    subgradientBregman_self, add_zero, EReal.coe_zero]

/-- At any primal-dual optimal pair with $g$ closed, proper, and convex, `dualPrimalDualGap` never
takes $-\infty$. -/
theorem dualPrimalDualGap_ne_bot [CompleteSpace H] {f g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (x u : H) :
    dualPrimalDualGap f g xStar uStar x u ≠ ⊥ := by
  rw [dualPrimalDualGap_eq_primalDualGap_swap]
  exact primalDualGap_ne_bot (hpair.symm hg) x u

/-- At any primal-dual optimal pair with $g$ closed, proper, and convex, `dualPrimalDualGap` is
finite if and only if $x \in \mathrm{dom}\, g$ and $u \in \mathrm{dom}\, f^\star$. -/
theorem dualPrimalDualGap_ne_top_iff [CompleteSpace H] {f g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (x u : H) :
    dualPrimalDualGap f g xStar uStar x u ≠ ⊤ ↔
      x ∈ funEffectiveDomain g ∧
        u ∈ funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) f) := by
  rw [dualPrimalDualGap_eq_primalDualGap_swap]
  exact primalDualGap_ne_top_iff (hpair.symm hg) x u

/-- Bregman decomposition of `dualPrimalDualGap`: on $\mathrm{dom}\, g \times \mathrm{dom}\,
f^\star$, $\bar{\mathcal{D}}_{x^\star, u^\star}(x, u) = D_{f^\star}(u, u^\star, x^\star) +
D_g(x, x^\star, -u^\star)$. -/
theorem dualPrimalDualGap_eq_add_subgradientBregman [CompleteSpace H] {f g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) {x u : H}
    (hx : x ∈ funEffectiveDomain g)
    (hu : u ∈ funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) f)) :
    dualPrimalDualGap f g xStar uStar x u =
      ((subgradientBregman (TauCeti.fenchelConjugate (innerₗ H) f) u uStar xStar +
        subgradientBregman g x xStar (-uStar) : ℝ) : EReal) := by
  rw [dualPrimalDualGap_eq_primalDualGap_swap,
    primalDualGap_eq_add_subgradientBregman (hpair.symm hg) hx hu, neg_neg, add_comm]

/-- Nonnegativity of `dualPrimalDualGap` everywhere on $H^2$ at any primal-dual optimal pair. -/
theorem dualPrimalDualGap_nonneg [CompleteSpace H] {f g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (x u : H) :
    0 ≤ dualPrimalDualGap f g xStar uStar x u := by
  rw [dualPrimalDualGap_eq_primalDualGap_swap]
  exact primalDualGap_nonneg (hpair.symm hg) x u

/-- Nonnegativity of `(dualPrimalDualGap f g xStar uStar x u).toReal`. -/
theorem toReal_dualPrimalDualGap_nonneg [CompleteSpace H] {f g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (x u : H) :
    0 ≤ (dualPrimalDualGap f g xStar uStar x u).toReal :=
  EReal.toReal_nonneg (dualPrimalDualGap_nonneg hg hpair x u)

/-- Vanishing of `dualPrimalDualGap` at the saddle point $(x^\star, u^\star)$. -/
theorem dualPrimalDualGap_self [CompleteSpace H] {f g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) :
    dualPrimalDualGap f g xStar uStar xStar uStar = 0 := by
  rw [dualPrimalDualGap_eq_primalDualGap_swap]
  simpa using primalDualGap_self (hpair.symm hg)

/-- Convexity of the real epigraph of `primalDualGap` on $(H \times H) \times \mathbb{R}$. -/
theorem convex_epigraph_primalDualGap {f g : H → EReal} (hf : VariationalAnalysis.InGamma0 f)
    {xStar uStar : H} (hpair : IsPrimalDualOptPair f g xStar uStar) :
    Convex ℝ {p : (H × H) × ℝ | primalDualGap f g xStar uStar p.1.1 p.1.2 ≤ p.2} := by
  intro ⟨⟨x₁, u₁⟩, t₁⟩ h₁ ⟨⟨x₂, u₂⟩, t₂⟩ h₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at h₁ h₂ ⊢
  have h1_ntop : primalDualGap f g xStar uStar x₁ u₁ ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top t₁) h₁
  have h2_ntop : primalDualGap f g xStar uStar x₂ u₂ ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top t₂) h₂
  obtain ⟨hx1, hu1⟩ := (primalDualGap_ne_top_iff hpair x₁ u₁).mp h1_ntop
  obtain ⟨hx2, hu2⟩ := (primalDualGap_ne_top_iff hpair x₂ u₂).mp h2_ntop
  have hf_comb := TauCeti.le_coe_of_convex_epigraph hf.convex_epigraph hx1 hx2 ha hb hab
  have hg_comb := TauCeti.le_coe_of_convex_epigraph
    (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) g) hu1 hu2 ha hb hab
  have hbot_f := hf.ne_bot
  have hbot_g : ∀ w, TauCeti.fenchelConjugate (innerₗ H) g w ≠ ⊥ :=
    TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ H) hpair.2
  have hx_comb : a • x₁ + b • x₂ ∈ funEffectiveDomain f :=
    TauCeti.convex_setOf_ne_top hf.convex_epigraph hx1 hx2 ha hb hab
  have hu_comb : a • u₁ + b • u₂ ∈ funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g) :=
    TauCeti.convex_setOf_ne_top (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) g)
      hu1 hu2 ha hb hab
  have hf_le := EReal.toReal_le_toReal hf_comb (hbot_f _) (EReal.coe_ne_top _)
  have hg_le := EReal.toReal_le_toReal hg_comb (hbot_g _) (EReal.coe_ne_top _)
  rw [EReal.toReal_coe] at hf_le hg_le
  have h1_real : (primalDualGap f g xStar uStar x₁ u₁).toReal ≤ t₁ := by
    simpa [EReal.toReal_coe] using
      EReal.toReal_le_toReal h₁ (primalDualGap_ne_bot hpair x₁ u₁) (EReal.coe_ne_top t₁)
  have h2_real : (primalDualGap f g xStar uStar x₂ u₂).toReal ≤ t₂ := by
    simpa [EReal.toReal_coe] using
      EReal.toReal_le_toReal h₂ (primalDualGap_ne_bot hpair x₂ u₂) (EReal.coe_ne_top t₂)
  rw [primalDualGap_eq_add_subgradientBregman hpair hx1 hu1, EReal.toReal_coe] at h1_real
  rw [primalDualGap_eq_add_subgradientBregman hpair hx2 hu2, EReal.toReal_coe] at h2_real
  have hcomb_eq : (a • (x₁, u₁) + b • (x₂, u₂)) = (a • x₁ + b • x₂, a • u₁ + b • u₂) := rfl
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  rw [primalDualGap_eq_add_subgradientBregman hpair hx_comb hu_comb, EReal.coe_le_coe_iff]
  simp only [subgradientBregman_def, inner_sub_right, inner_add_right, real_inner_smul_right]
  have hcomb1 : (a + b) * (f xStar).toReal = (f xStar).toReal := by rw [hab, one_mul]
  have hcomb2 : (a + b) * (TauCeti.fenchelConjugate (innerₗ H) g (-uStar)).toReal =
      (TauCeti.fenchelConjugate (innerₗ H) g (-uStar)).toReal := by rw [hab, one_mul]
  have hcomb3 : (a + b) * ⟪uStar, xStar⟫_ℝ = ⟪uStar, xStar⟫_ℝ := by rw [hab, one_mul]
  have hcomb4 : (a + b) * ⟪xStar, -uStar⟫_ℝ = ⟪xStar, -uStar⟫_ℝ := by rw [hab, one_mul]
  simp only [subgradientBregman_def, inner_sub_right] at h1_real h2_real
  nlinarith

/-- Convexity of the real epigraph of `dualPrimalDualGap` on $(H \times H) \times \mathbb{R}$. -/
theorem convex_epigraph_dualPrimalDualGap [CompleteSpace H] {f g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) :
    Convex ℝ {p : (H × H) × ℝ | dualPrimalDualGap f g xStar uStar p.1.1 p.1.2 ≤ p.2} := by
  simpa only [dualPrimalDualGap_eq_primalDualGap_swap] using
    convex_epigraph_primalDualGap hg (hpair.symm hg)

/-- Real-valued convexity of `(primalDualGap f g xStar uStar · ·).toReal` on the product of
effective domains $\mathrm{dom}\, f \times \mathrm{dom}\, g^\star$. -/
theorem convexOn_toReal_primalDualGap {f g : H → EReal} (hf : VariationalAnalysis.InGamma0 f)
    {xStar uStar : H} (hpair : IsPrimalDualOptPair f g xStar uStar) :
    ConvexOn ℝ
      (funEffectiveDomain f ×ˢ funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g))
      (fun p : H × H ↦ (primalDualGap f g xStar uStar p.1 p.2).toReal) := by
  have hdom : {p : H × H | primalDualGap f g xStar uStar p.1 p.2 ≠ ⊤} =
      funEffectiveDomain f ×ˢ funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g) := by
    ext ⟨x, u⟩
    exact primalDualGap_ne_top_iff hpair x u
  rw [← hdom]
  exact TauCeti.convexOn_toReal (convex_epigraph_primalDualGap hf hpair)
    fun ⟨x, u⟩ ↦ primalDualGap_ne_bot hpair x u

/-- Real-valued convexity of `(dualPrimalDualGap f g xStar uStar · ·).toReal` on the product of
effective domains $\mathrm{dom}\, g \times \mathrm{dom}\, f^\star$. -/
theorem convexOn_toReal_dualPrimalDualGap [CompleteSpace H] {f g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) :
    ConvexOn ℝ
      (funEffectiveDomain g ×ˢ funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) f))
      (fun p : H × H ↦ (dualPrimalDualGap f g xStar uStar p.1 p.2).toReal) := by
  simpa only [dualPrimalDualGap_eq_primalDualGap_swap] using
    convexOn_toReal_primalDualGap hg (hpair.symm hg)

end LagrangiansAndDualityGap

/-! ### Fenchel-Young Bregman Conjugate Identity and Iterate Duality-Gap Identity -/

section BregmanConjugateAndIterateIdentity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Bregman-conjugate identity**: whenever $u \in \partial h(x)$ and $v \in \partial h(y)$,
$D_h(y, x, u) + D_{h^\star}(v, u, x) = \langle v - u, y - x\rangle$. -/
theorem subgradientBregman_add_fenchelConjugate {h : H → EReal} {x y u v : H}
    (hu : u ∈ TauCeti.subdifferential (innerₗ H) h x)
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) h y) :
    subgradientBregman h y x u +
        subgradientBregman (TauCeti.fenchelConjugate (innerₗ H) h) v u x =
      ⟪v - u, y - x⟫_ℝ := by
  have hfy1 := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hu
  have hfy2 := TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H) hv
  rw [innerₗ_apply_apply] at hfy1 hfy2
  simp only [subgradientBregman_def, inner_sub_left, inner_sub_right]
  have h1 : ⟪x, u⟫_ℝ = ⟪u, x⟫_ℝ := real_inner_comm _ _
  have h2 : ⟪y, v⟫_ℝ = ⟪v, y⟫_ℝ := real_inner_comm _ _
  have h3 : ⟪x, v⟫_ℝ = ⟪v, x⟫_ℝ := real_inner_comm _ _
  linarith

section HilbertIterates

variable [CompleteSpace H]

/-- For every iterate $k \in \mathbb{N}$, $x_1^k \in \mathrm{dom}\, f$. -/
theorem edrX1Seq_mem_funEffectiveDomain {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (B : H → Set H) (z₀ : H) {α : ℝ} (hα : 0 < α) (β θ : ℝ) (k : ℕ) :
    edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k ∈ funEffectiveDomain f :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)

/-- For every iterate $k \in \mathbb{N}$, $x_2^k \in \mathrm{dom}\, g$. -/
theorem edrX2Seq_mem_funEffectiveDomain (A : H → Set H) {g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (z₀ : H) (α : ℝ) {β : ℝ} (hβ : 0 < β) (θ : ℝ) (k : ℕ) :
    edrX2Seq A (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ k ∈ funEffectiveDomain g :=
  TauCeti.ne_top_of_mem_subdifferential (innerₗ H)
    (edrU2Seq_mem A (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ α hβ θ k)

/-- For every iterate $k \in \mathbb{N}$, $u_1^k \in \mathrm{dom}\, f^\star$. -/
theorem edrU1Seq_mem_funEffectiveDomain {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (B : H → Set H) (z₀ : H) {α : ℝ} (hα : 0 < α) (β θ : ℝ) (k : ℕ) :
    edrU1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k ∈
      funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) f) :=
  TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H)
    (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)

/-- For every iterate $k \in \mathbb{N}$, $u_2^k \in \mathrm{dom}\, g^\star$. -/
theorem edrU2Seq_mem_funEffectiveDomain (A : H → Set H) {g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (z₀ : H) (α : ℝ) {β : ℝ} (hβ : 0 < β) (θ : ℝ) (k : ℕ) :
    edrU2Seq A (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ k ∈
      funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g) :=
  TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H)
    (edrU2Seq_mem A (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ α hβ θ k)

/-- **Iterate duality-gap identity** in $\mathbb{R} \cup \{\pm\infty\}$: for every $k \in
\mathbb{N}$,
$\mathcal{D}_{x^\star, -u^\star}(x_1^k, u_2^k) + \bar{\mathcal{D}}_{x^\star, u^\star}(x_2^k, u_1^k)
= \langle u_1^k - u^\star, x_1^k - x^\star \rangle +
\langle u_2^k + u^\star, x_2^k - x^\star \rangle$. -/
theorem primalDualGap_add_dualPrimalDualGap_edrSeq {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ℝ) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (k : ℕ) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    primalDualGap f g xStar uStar (edrX1Seq A B z₀ α β θ k) (edrU2Seq A B z₀ α β θ k) +
        dualPrimalDualGap f g xStar uStar (edrX2Seq A B z₀ α β θ k) (edrU1Seq A B z₀ α β θ k) =
      ((⟪edrU1Seq A B z₀ α β θ k - uStar, edrX1Seq A B z₀ α β θ k - xStar⟫_ℝ +
          ⟪edrU2Seq A B z₀ α β θ k + uStar, edrX2Seq A B z₀ α β θ k - xStar⟫_ℝ : ℝ) : EReal) := by
  dsimp only
  set A := TauCeti.subdifferential (innerₗ H) f
  set B := TauCeti.subdifferential (innerₗ H) g
  have hx1_dom : edrX1Seq A B z₀ α β θ k ∈ funEffectiveDomain f :=
    edrX1Seq_mem_funEffectiveDomain hf B z₀ hα β θ k
  have hx2_dom : edrX2Seq A B z₀ α β θ k ∈ funEffectiveDomain g :=
    edrX2Seq_mem_funEffectiveDomain A hg z₀ α hβ θ k
  have hu1_dom : edrU1Seq A B z₀ α β θ k ∈
      funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) f) :=
    edrU1Seq_mem_funEffectiveDomain hf B z₀ hα β θ k
  have hu2_dom : edrU2Seq A B z₀ α β θ k ∈
      funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g) :=
    edrU2Seq_mem_funEffectiveDomain A hg z₀ α hβ θ k
  rw [primalDualGap_eq_add_subgradientBregman hpair hx1_dom hu2_dom,
    dualPrimalDualGap_eq_add_subgradientBregman hg hpair hx2_dom hu1_dom,
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  have hmem := (isPrimalDualOptPair_iff_neg_mem_subdifferential hg).mp hpair
  have hf_id := subgradientBregman_add_fenchelConjugate hmem.1
    (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)
  have hg_id := subgradientBregman_add_fenchelConjugate hmem.2
    (edrU2Seq_mem A (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ α hβ θ k)
  rw [sub_neg_eq_add] at hg_id
  linarith

/-- Real-representative version of `primalDualGap_add_dualPrimalDualGap_edrSeq`. -/
theorem toReal_primalDualGap_add_dualPrimalDualGap_edrSeq {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ℝ) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (k : ℕ) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    (primalDualGap f g xStar uStar (edrX1Seq A B z₀ α β θ k) (edrU2Seq A B z₀ α β θ k)).toReal +
        (dualPrimalDualGap f g xStar uStar (edrX2Seq A B z₀ α β θ k)
          (edrU1Seq A B z₀ α β θ k)).toReal =
      ⟪edrU1Seq A B z₀ α β θ k - uStar, edrX1Seq A B z₀ α β θ k - xStar⟫_ℝ +
        ⟪edrU2Seq A B z₀ α β θ k + uStar, edrX2Seq A B z₀ α β θ k - xStar⟫_ℝ := by
  dsimp only
  set A := TauCeti.subdifferential (innerₗ H) f
  set B := TauCeti.subdifferential (innerₗ H) g
  have hx1_dom : edrX1Seq A B z₀ α β θ k ∈ funEffectiveDomain f :=
    edrX1Seq_mem_funEffectiveDomain hf B z₀ hα β θ k
  have hx2_dom : edrX2Seq A B z₀ α β θ k ∈ funEffectiveDomain g :=
    edrX2Seq_mem_funEffectiveDomain A hg z₀ α hβ θ k
  have hu1_dom : edrU1Seq A B z₀ α β θ k ∈
      funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) f) :=
    edrU1Seq_mem_funEffectiveDomain hf B z₀ hα β θ k
  have hu2_dom : edrU2Seq A B z₀ α β θ k ∈
      funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g) :=
    edrU2Seq_mem_funEffectiveDomain A hg z₀ α hβ θ k
  have h1_ntop :
      primalDualGap f g xStar uStar (edrX1Seq A B z₀ α β θ k) (edrU2Seq A B z₀ α β θ k) ≠ ⊤ :=
    (primalDualGap_ne_top_iff hpair _ _).mpr ⟨hx1_dom, hu2_dom⟩
  have h2_ntop :
      dualPrimalDualGap f g xStar uStar (edrX2Seq A B z₀ α β θ k) (edrU1Seq A B z₀ α β θ k) ≠ ⊤ :=
    (dualPrimalDualGap_ne_top_iff hg hpair _ _).mpr ⟨hx2_dom, hu1_dom⟩
  have hid := congrArg EReal.toReal
    (primalDualGap_add_dualPrimalDualGap_edrSeq hf hg z₀ hα hβ θ hpair k)
  rw [EReal.toReal_add h1_ntop (primalDualGap_ne_bot hpair _ _) h2_ntop
    (dualPrimalDualGap_ne_bot hg hpair _ _), EReal.toReal_coe] at hid
  exact hid

end HilbertIterates

end BregmanConjugateAndIterateIdentity

/-! ### Ergodic Iterates and $\mathcal{O}(1/K)$ Convergence Rates -/

section ErgodicIteratesAndRates

section ErgodicDefinitions

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- First ergodic primal iterate $\bar{x}_1^K := \frac{1}{K+1}\sum_{k=0}^K x_1^k$. -/
@[expose] noncomputable def edrErgodicX1 (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (K : ℕ) : H :=
  ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), edrX1Seq A B z₀ α β θ k

/-- Definitional unfolding of `edrErgodicX1`. -/
theorem edrErgodicX1_def (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (K : ℕ) :
    edrErgodicX1 A B z₀ α β θ K =
      ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), edrX1Seq A B z₀ α β θ k := rfl

/-- Initial ergodic iterate $\bar{x}_1^0 = x_1^0$. -/
@[simp]
theorem edrErgodicX1_zero (A B : H → Set H) (z₀ : H) (α β θ : ℝ) :
    edrErgodicX1 A B z₀ α β θ 0 = edrX1Seq A B z₀ α β θ 0 := by
  simp [edrErgodicX1_def]

/-- Second ergodic primal iterate $\bar{x}_2^K := \frac{1}{K+1}\sum_{k=0}^K x_2^k$. -/
@[expose] noncomputable def edrErgodicX2 (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (K : ℕ) : H :=
  ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), edrX2Seq A B z₀ α β θ k

/-- Definitional unfolding of `edrErgodicX2`. -/
theorem edrErgodicX2_def (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (K : ℕ) :
    edrErgodicX2 A B z₀ α β θ K =
      ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), edrX2Seq A B z₀ α β θ k := rfl

/-- Initial ergodic iterate $\bar{x}_2^0 = x_2^0$. -/
@[simp]
theorem edrErgodicX2_zero (A B : H → Set H) (z₀ : H) (α β θ : ℝ) :
    edrErgodicX2 A B z₀ α β θ 0 = edrX2Seq A B z₀ α β θ 0 := by
  simp [edrErgodicX2_def]

/-- First ergodic dual iterate $\bar{u}_1^K := \frac{1}{K+1}\sum_{k=0}^K u_1^k$. -/
@[expose] noncomputable def edrErgodicU1 (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (K : ℕ) : H :=
  ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), edrU1Seq A B z₀ α β θ k

/-- Definitional unfolding of `edrErgodicU1`. -/
theorem edrErgodicU1_def (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (K : ℕ) :
    edrErgodicU1 A B z₀ α β θ K =
      ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), edrU1Seq A B z₀ α β θ k := rfl

/-- Initial ergodic iterate $\bar{u}_1^0 = u_1^0$. -/
@[simp]
theorem edrErgodicU1_zero (A B : H → Set H) (z₀ : H) (α β θ : ℝ) :
    edrErgodicU1 A B z₀ α β θ 0 = edrU1Seq A B z₀ α β θ 0 := by
  simp [edrErgodicU1_def]

/-- Second ergodic dual iterate $\bar{u}_2^K := \frac{1}{K+1}\sum_{k=0}^K u_2^k$. -/
@[expose] noncomputable def edrErgodicU2 (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (K : ℕ) : H :=
  ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), edrU2Seq A B z₀ α β θ k

/-- Definitional unfolding of `edrErgodicU2`. -/
theorem edrErgodicU2_def (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (K : ℕ) :
    edrErgodicU2 A B z₀ α β θ K =
      ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), edrU2Seq A B z₀ α β θ k := rfl

/-- Initial ergodic iterate $\bar{u}_2^0 = u_2^0$. -/
@[simp]
theorem edrErgodicU2_zero (A B : H → Set H) (z₀ : H) (α β θ : ℝ) :
    edrErgodicU2 A B z₀ α β θ 0 = edrU2Seq A B z₀ α β θ 0 := by
  simp [edrErgodicU2_def]

end ErgodicDefinitions

section ErgodicRatesProofs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma sum_ergodic_weights_eq_one (K : ℕ) :
    ∑ _k ∈ Finset.range (K + 1), ((K : ℝ) + 1)⁻¹ = 1 := by
  have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  simp [hpos.ne']

/-- For every $K \in \mathbb{N}$, the ergodic iterate $\bar{x}_1^K$ lies in
$\mathrm{dom}\, f$. -/
theorem edrErgodicX1_mem_funEffectiveDomain {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (B : H → Set H) (z₀ : H) {α : ℝ} (hα : 0 < α) (β θ : ℝ) (K : ℕ) :
    edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ K ∈ funEffectiveDomain f := by
  rw [edrErgodicX1_def, Finset.smul_sum]
  exact (TauCeti.convex_setOf_ne_top hf.convex_epigraph).sum_mem
    (fun _ _ ↦ by positivity) (sum_ergodic_weights_eq_one K)
    fun k _ ↦ edrX1Seq_mem_funEffectiveDomain hf B z₀ hα β θ k

/-- For every $K \in \mathbb{N}$, the ergodic iterate $\bar{x}_2^K$ lies in
$\mathrm{dom}\, g$. -/
theorem edrErgodicX2_mem_funEffectiveDomain (A : H → Set H) {g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (z₀ : H) (α : ℝ) {β : ℝ} (hβ : 0 < β) (θ : ℝ) (K : ℕ) :
    edrErgodicX2 A (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K ∈ funEffectiveDomain g := by
  rw [edrErgodicX2_def, Finset.smul_sum]
  exact (TauCeti.convex_setOf_ne_top hg.convex_epigraph).sum_mem
    (fun _ _ ↦ by positivity) (sum_ergodic_weights_eq_one K)
    fun k _ ↦ edrX2Seq_mem_funEffectiveDomain A hg z₀ α hβ θ k

/-- For every $K \in \mathbb{N}$, the ergodic iterate $\bar{u}_1^K$ lies in
$\mathrm{dom}\, f^\star$. -/
theorem edrErgodicU1_mem_funEffectiveDomain {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (B : H → Set H) (z₀ : H) {α : ℝ} (hα : 0 < α) (β θ : ℝ) (K : ℕ) :
    edrErgodicU1 (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ K ∈
      funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) f) := by
  rw [edrErgodicU1_def, Finset.smul_sum]
  exact (TauCeti.convex_setOf_ne_top
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) f)).sum_mem
    (fun _ _ ↦ by positivity) (sum_ergodic_weights_eq_one K)
    fun k _ ↦ edrU1Seq_mem_funEffectiveDomain hf B z₀ hα β θ k

/-- For every $K \in \mathbb{N}$, the ergodic iterate $\bar{u}_2^K$ lies in
$\mathrm{dom}\, g^\star$. -/
theorem edrErgodicU2_mem_funEffectiveDomain (A : H → Set H) {g : H → EReal}
    (hg : VariationalAnalysis.InGamma0 g) (z₀ : H) (α : ℝ) {β : ℝ} (hβ : 0 < β) (θ : ℝ) (K : ℕ) :
    edrErgodicU2 A (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K ∈
      funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g) := by
  rw [edrErgodicU2_def, Finset.smul_sum]
  exact (TauCeti.convex_setOf_ne_top
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) g)).sum_mem
    (fun _ _ ↦ by positivity) (sum_ergodic_weights_eq_one K)
    fun k _ ↦ edrU2Seq_mem_funEffectiveDomain A hg z₀ α hβ θ k

/-- Finiteness of $\mathcal{D}_{x^\star, -u^\star}(\bar{x}_1^K, \bar{u}_2^K)$ for all
$K \in \mathbb{N}$. -/
theorem primalDualGap_edrErgodic_ne_top {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ℝ) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (K : ℕ) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    primalDualGap f g xStar uStar (edrErgodicX1 A B z₀ α β θ K)
      (edrErgodicU2 A B z₀ α β θ K) ≠ ⊤ :=
  (primalDualGap_ne_top_iff hpair _ _).mpr
    ⟨edrErgodicX1_mem_funEffectiveDomain hf _ z₀ hα β θ K,
      edrErgodicU2_mem_funEffectiveDomain _ hg z₀ α hβ θ K⟩

/-- Finiteness of $\bar{\mathcal{D}}_{x^\star, u^\star}(\bar{x}_2^K, \bar{u}_1^K)$ for all
$K \in \mathbb{N}$. -/
theorem dualPrimalDualGap_edrErgodic_ne_top {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ℝ) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (K : ℕ) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    dualPrimalDualGap f g xStar uStar (edrErgodicX2 A B z₀ α β θ K)
      (edrErgodicU1 A B z₀ α β θ K) ≠ ⊤ :=
  (dualPrimalDualGap_ne_top_iff hg hpair _ _).mpr
    ⟨edrErgodicX2_mem_funEffectiveDomain _ hg z₀ α hβ θ K,
      edrErgodicU1_mem_funEffectiveDomain hf _ z₀ hα β θ K⟩

omit [CompleteSpace H] in
private lemma prod_ergodic_eq_sum {x u : ℕ → H} (K : ℕ) :
    (((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), x k,
        ((K : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (K + 1), u k) =
      ∑ k ∈ Finset.range (K + 1), ((K : ℝ) + 1)⁻¹ • (x k, u k) := by
  ext <;> simp [Finset.smul_sum, Prod.fst_sum, Prod.snd_sum]

private lemma ergodic_jensen_sum_le_lyapunovI {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ℝ) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (K : ℕ) :
    (primalDualGap f g xStar uStar
          (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
          (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)).toReal +
        (dualPrimalDualGap f g xStar uStar
          (edrErgodicX2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
          (edrErgodicU1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)).toReal ≤
      ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1),
        lyapunovI (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) z₀ xStar (xStar + α • uStar) α β θ k := by
  set A := TauCeti.subdifferential (innerₗ H) f
  set B := TauCeti.subdifferential (innerₗ H) g
  have hc1 := convexOn_toReal_primalDualGap hf hpair
  have hc2 := convexOn_toReal_dualPrimalDualGap hg hpair
  have hj1 := hc1.map_sum_le (t := Finset.range (K + 1)) (w := fun _ ↦ ((K : ℝ) + 1)⁻¹)
    (p := fun k ↦ (edrX1Seq A B z₀ α β θ k, edrU2Seq A B z₀ α β θ k))
    (fun _ _ ↦ by positivity) (sum_ergodic_weights_eq_one K)
    fun k _ ↦ ⟨edrX1Seq_mem_funEffectiveDomain hf B z₀ hα β θ k,
      edrU2Seq_mem_funEffectiveDomain A hg z₀ α hβ θ k⟩
  have hj2 := hc2.map_sum_le (t := Finset.range (K + 1)) (w := fun _ ↦ ((K : ℝ) + 1)⁻¹)
    (p := fun k ↦ (edrX2Seq A B z₀ α β θ k, edrU1Seq A B z₀ α β θ k))
    (fun _ _ ↦ by positivity) (sum_ergodic_weights_eq_one K)
    fun k _ ↦ ⟨edrX2Seq_mem_funEffectiveDomain A hg z₀ α hβ θ k,
      edrU1Seq_mem_funEffectiveDomain hf B z₀ hα β θ k⟩
  rw [← prod_ergodic_eq_sum (x := edrX1Seq A B z₀ α β θ) (u := edrU2Seq A B z₀ α β θ) K] at hj1
  rw [← prod_ergodic_eq_sum (x := edrX2Seq A B z₀ α β θ) (u := edrU1Seq A B z₀ α β θ) K] at hj2
  have hcomb :
      (primalDualGap f g xStar uStar (edrErgodicX1 A B z₀ α β θ K)
            (edrErgodicU2 A B z₀ α β θ K)).toReal +
          (dualPrimalDualGap f g xStar uStar (edrErgodicX2 A B z₀ α β θ K)
            (edrErgodicU1 A B z₀ α β θ K)).toReal ≤
        ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ((primalDualGap f g xStar uStar (edrX1Seq A B z₀ α β θ k)
              (edrU2Seq A B z₀ α β θ k)).toReal +
            (dualPrimalDualGap f g xStar uStar (edrX2Seq A B z₀ α β θ k)
              (edrU1Seq A B z₀ α β θ k)).toReal) := by
    have hsum1 : ∑ k ∈ Finset.range (K + 1), ((K : ℝ) + 1)⁻¹ •
          (primalDualGap f g xStar uStar (edrX1Seq A B z₀ α β θ k)
            (edrU2Seq A B z₀ α β θ k)).toReal =
        ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          (primalDualGap f g xStar uStar (edrX1Seq A B z₀ α β θ k)
            (edrU2Seq A B z₀ α β θ k)).toReal := by
      simp only [smul_eq_mul, ← Finset.mul_sum]
    have hsum2 : ∑ k ∈ Finset.range (K + 1), ((K : ℝ) + 1)⁻¹ •
          (dualPrimalDualGap f g xStar uStar (edrX2Seq A B z₀ α β θ k)
            (edrU1Seq A B z₀ α β θ k)).toReal =
        ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          (dualPrimalDualGap f g xStar uStar (edrX2Seq A B z₀ α β θ k)
            (edrU1Seq A B z₀ α β θ k)).toReal := by
      simp only [smul_eq_mul, ← Finset.mul_sum]
    rw [hsum1] at hj1
    rw [hsum2] at hj2
    change _ ≤ _ at hj1 hj2
    rw [Finset.sum_add_distrib, mul_add]
    exact add_le_add hj1 hj2
  refine hcomb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity))
  rw [toReal_primalDualGap_add_dualPrimalDualGap_edrSeq hf hg z₀ hα hβ θ hpair k, lyapunovI_def,
    edrUStar_add_smul hα.ne']
  have hmem := (isPrimalDualOptPair_iff_neg_mem_subdifferential hg).mp hpair
  have hm1 : 0 ≤ ⟪edrU1Seq A B z₀ α β θ (k + 1) - uStar,
      edrX1Seq A B z₀ α β θ (k + 1) - xStar⟫_ℝ := by
    rw [real_inner_comm]
    exact MonotoneOperator.isSetMonotone_subdifferential f
      (edrU1Seq_mem_subdifferential hf B z₀ hα β θ (k + 1)) hmem.1
  have hm2 : 0 ≤ ⟪edrU2Seq A B z₀ α β θ (k + 1) + uStar,
      edrX2Seq A B z₀ α β θ (k + 1) - xStar⟫_ℝ := by
    rw [real_inner_comm, show edrU2Seq A B z₀ α β θ (k + 1) + uStar =
      edrU2Seq A B z₀ α β θ (k + 1) - (-uStar) by abel]
    exact MonotoneOperator.isSetMonotone_subdifferential g
      (edrU2Seq_mem A (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ α hβ θ (k + 1)) hmem.2
  linarith

private lemma ergodic_gap_bound_of_sum_I_le {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hθ : 0 < θ) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (K : ℕ) {V₀ : ℝ}
    (hsum : θ * α * ∑ k ∈ Finset.range (K + 1),
        lyapunovI (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) z₀ xStar (xStar + α • uStar) α β θ k ≤ V₀) :
    (primalDualGap f g xStar uStar
          (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
          (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)).toReal +
        (dualPrimalDualGap f g xStar uStar
          (edrErgodicX2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
          (edrErgodicU1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)).toReal ≤
      V₀ / (α * θ * ((K : ℝ) + 1)) := by
  have hdiv_I :
      ∑ k ∈ Finset.range (K + 1),
          lyapunovI (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ xStar (xStar + α • uStar) α β θ k ≤
        V₀ / (α * θ) := by
    rw [le_div_iff₀ (mul_pos hα hθ)]
    linarith
  have hj := ergodic_jensen_sum_le_lyapunovI hf hg z₀ hα hβ θ hpair K
  have hscale :
      ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          lyapunovI (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ xStar (xStar + α • uStar) α β θ k ≤
        V₀ / (α * θ * ((K : ℝ) + 1)) := by
    calc ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            lyapunovI (TauCeti.subdifferential (innerₗ H) f)
              (TauCeti.subdifferential (innerₗ H) g) z₀ xStar (xStar + α • uStar) α β θ k
        ≤ ((K : ℝ) + 1)⁻¹ * (V₀ / (α * θ)) := mul_le_mul_of_nonneg_left hdiv_I (by positivity)
      _ = V₀ / (α * θ * ((K : ℝ) + 1)) := by field_simp
  exact hj.trans hscale

private lemma ergodic_gap_ereal_of_toReal {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β θ : ℝ} (hα : 0 < α) (hβ : 0 < β) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (K : ℕ) {Bnd : ℝ}
    (hreal :
      (primalDualGap f g xStar uStar
          (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
          (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)).toReal +
        (dualPrimalDualGap f g xStar uStar
          (edrErgodicX2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
          (edrErgodicU1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)).toReal ≤ Bnd) :
    primalDualGap f g xStar uStar
          (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
          (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K) +
        dualPrimalDualGap f g xStar uStar
          (edrErgodicX2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
          (edrErgodicU1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K) ≤ (Bnd : EReal) := by
  have h1_ntop := primalDualGap_edrErgodic_ne_top hf hg z₀ hα hβ θ hpair K
  have h2_ntop := dualPrimalDualGap_edrErgodic_ne_top hf hg z₀ hα hβ θ hpair K
  have h1_nbot := primalDualGap_ne_bot hpair
    (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
      (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
    (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
      (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
  have h2_nbot := dualPrimalDualGap_ne_bot hg hpair
    (edrErgodicX2 (TauCeti.subdifferential (innerₗ H) f)
      (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
    (edrErgodicU1 (TauCeti.subdifferential (innerₗ H) f)
      (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
  rw [← EReal.coe_toReal h1_ntop h1_nbot, ← EReal.coe_toReal h2_ntop h2_nbot,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hreal

/-- **Ergodic $\mathcal{O}(1/K)$ primal-dual gap bound on $S^{(1)}$** (real values): for
$(\alpha, \beta, \theta) \in S^{(1)}$ and all $K \in \mathbb{N}$,
$\mathcal{D}_{x^\star, -u^\star}(\bar{x}_1^K, \bar{u}_2^K) +
\bar{\mathcal{D}}_{x^\star, u^\star}(\bar{x}_2^K, \bar{u}_1^K) \le
\frac{V_0^{(1)}}{\alpha\theta (K + 1)}$ with $z^\star = x^\star + \alpha u^\star$. -/
theorem toReal_ergodic_primalDualGap_add_dual_le_S1 {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β θ : ℝ} (hS1 : (α, β, θ) ∈ paramRegionS1) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (K : ℕ) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    (primalDualGap f g xStar uStar (edrErgodicX1 A B z₀ α β θ K)
          (edrErgodicU2 A B z₀ α β θ K)).toReal +
        (dualPrimalDualGap f g xStar uStar (edrErgodicX2 A B z₀ α β θ K)
          (edrErgodicU1 A B z₀ α β θ K)).toReal ≤
      lyapunovV1 f B z₀ xStar (xStar + α • uStar) α β θ 0 / (α * θ * ((K : ℝ) + 1)) := by
  dsimp only
  have hfix := mem_extendedDRFix_of_isPrimalDualOptPair hf hg hS1.1 hS1.2.1 hpair
  have htel :=
    lyapunov_telescoping_bound_S1 hf (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ hS1 hfix
      (K + 1)
  have hVK :=
    (lyapunov_equality_S1 hf (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ hS1 hfix
      (K + 1)).1
  refine ergodic_gap_bound_of_sum_I_le hf hg z₀ hS1.1 hS1.2.1 hS1.2.2.1 hpair K ?_
  rw [Finset.mul_sum]
  have hR : ∑ k ∈ Finset.range (K + 1), θ * α *
        lyapunovI (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) z₀ xStar (xStar + α • uStar) α β θ k ≤
      ∑ k ∈ Finset.range (K + 1), (lyapunovR1 f (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ k +
        θ * α * lyapunovI (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) z₀ xStar (xStar + α • uStar) α β θ k) :=
    Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_left
      (lyapunov_equality_S1 hf (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ hS1 hfix
        k).2.1
  linarith [htel.1]

/-- **Ergodic $\mathcal{O}(1/K)$ primal-dual gap bound on $S^{(1)}$** (in `EReal`). -/
theorem ergodic_primalDualGap_add_dual_le_S1 {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β θ : ℝ} (hS1 : (α, β, θ) ∈ paramRegionS1) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (K : ℕ) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    primalDualGap f g xStar uStar (edrErgodicX1 A B z₀ α β θ K)
          (edrErgodicU2 A B z₀ α β θ K) +
        dualPrimalDualGap f g xStar uStar (edrErgodicX2 A B z₀ α β θ K)
          (edrErgodicU1 A B z₀ α β θ K) ≤
      ((lyapunovV1 f B z₀ xStar (xStar + α • uStar) α β θ 0 /
        (α * θ * ((K : ℝ) + 1)) : ℝ) : EReal) :=
  ergodic_gap_ereal_of_toReal hf hg z₀ hS1.1 hS1.2.1 hpair K
    (toReal_ergodic_primalDualGap_add_dual_le_S1 hf hg z₀ hS1 hpair K)

/-- **Ergodic $\mathcal{O}(1/K)$ primal-dual gap bound on $S^{(2)}$** (real values): for
$(\alpha, \beta, \theta) \in S^{(2)}$ and all $K \in \mathbb{N}$,
$\mathcal{D}_{x^\star, -u^\star}(\bar{x}_1^K, \bar{u}_2^K) +
\bar{\mathcal{D}}_{x^\star, u^\star}(\bar{x}_2^K, \bar{u}_1^K) \le
\frac{V_0^{(2)}}{\alpha\theta (K + 1)}$ with $z^\star = x^\star + \alpha u^\star$. -/
theorem toReal_ergodic_primalDualGap_add_dual_le_S2 {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β θ : ℝ} (hS2 : (α, β, θ) ∈ paramRegionS2) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (K : ℕ) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    (primalDualGap f g xStar uStar (edrErgodicX1 A B z₀ α β θ K)
          (edrErgodicU2 A B z₀ α β θ K)).toReal +
        (dualPrimalDualGap f g xStar uStar (edrErgodicX2 A B z₀ α β θ K)
          (edrErgodicU1 A B z₀ α β θ K)).toReal ≤
      lyapunovV2 f B z₀ xStar (xStar + α • uStar) α β θ 0 / (α * θ * ((K : ℝ) + 1)) := by
  dsimp only
  have hfix := mem_extendedDRFix_of_isPrimalDualOptPair hf hg hS2.1 hS2.2.1 hpair
  have htel :=
    lyapunov_telescoping_bound_S2 hf (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ hS2 hfix
      (K + 1)
  have hVK :=
    (lyapunov_equality_S2 hf (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ hS2 hfix
      (K + 1)).1
  refine ergodic_gap_bound_of_sum_I_le hf hg z₀ hS2.1 hS2.2.1 hS2.2.2.1 hpair K ?_
  rw [Finset.mul_sum]
  have hR : ∑ k ∈ Finset.range (K + 1), θ * α *
        lyapunovI (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) z₀ xStar (xStar + α • uStar) α β θ k ≤
      ∑ k ∈ Finset.range (K + 1), (lyapunovR2 f (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ k +
        θ * α * lyapunovI (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) z₀ xStar (xStar + α • uStar) α β θ k) :=
    Finset.sum_le_sum fun k _ ↦ le_add_of_nonneg_left
      (lyapunov_equality_S2 hf (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ hS2 hfix
        k).2.1
  linarith [htel.1]

/-- **Ergodic $\mathcal{O}(1/K)$ primal-dual gap bound on $S^{(2)}$** (in `EReal`). -/
theorem ergodic_primalDualGap_add_dual_le_S2 {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β θ : ℝ} (hS2 : (α, β, θ) ∈ paramRegionS2) {xStar uStar : H}
    (hpair : IsPrimalDualOptPair f g xStar uStar) (K : ℕ) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    primalDualGap f g xStar uStar (edrErgodicX1 A B z₀ α β θ K)
          (edrErgodicU2 A B z₀ α β θ K) +
        dualPrimalDualGap f g xStar uStar (edrErgodicX2 A B z₀ α β θ K)
          (edrErgodicU1 A B z₀ α β θ K) ≤
      ((lyapunovV2 f B z₀ xStar (xStar + α • uStar) α β θ 0 /
        (α * θ * ((K : ℝ) + 1)) : ℝ) : EReal) :=
  ergodic_gap_ereal_of_toReal hf hg z₀ hS2.1 hS2.2.1 hpair K
    (toReal_ergodic_primalDualGap_add_dual_le_S2 hf hg z₀ hS2 hpair K)

private lemma exists_const_bound_ergodic_gaps {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2)
    {xStar uStar : H} (hpair : IsPrimalDualOptPair f g xStar uStar) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ,
      (primalDualGap f g xStar uStar
          (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
          (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)).toReal +
        (dualPrimalDualGap f g xStar uStar
          (edrErgodicX2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
          (edrErgodicU1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)).toReal ≤
        C / ((K : ℝ) + 1) := by
  set B := TauCeti.subdifferential (innerₗ H) g
  rcases hU with hS1 | hS2
  · have hα := hS1.1
    have hβ := hS1.2.1
    have hθ := hS1.2.2.1
    have hfix := mem_extendedDRFix_of_isPrimalDualOptPair hf hg hα hβ hpair
    have hV0 :=
      (lyapunov_equality_S1 hf (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ hS1 hfix 0).1
    refine ⟨lyapunovV1 f B z₀ xStar (xStar + α • uStar) α β θ 0 / (α * θ),
      div_nonneg hV0 (mul_pos hα hθ).le, fun K ↦ ?_⟩
    rw [div_div]
    exact toReal_ergodic_primalDualGap_add_dual_le_S1 hf hg z₀ hS1 hpair K
  · have hα := hS2.1
    have hβ := hS2.2.1
    have hθ := hS2.2.2.1
    have hfix := mem_extendedDRFix_of_isPrimalDualOptPair hf hg hα hβ hpair
    have hV0 :=
      (lyapunov_equality_S2 hf (isMaximalMonotone_subdifferential_of_inGamma0 hg) z₀ hS2 hfix 0).1
    refine ⟨lyapunovV2 f B z₀ xStar (xStar + α • uStar) α β θ 0 / (α * θ),
      div_nonneg hV0 (mul_pos hα hθ).le, fun K ↦ ?_⟩
    rw [div_div]
    exact toReal_ergodic_primalDualGap_add_dual_le_S2 hf hg z₀ hS2 hpair K

/-- **Ergodic $\mathcal{O}(1/K)$ convergence rate**: for $(\alpha, \beta, \theta) \in
S^{(1)} \cup S^{(2)}$ and any primal-dual optimal pair $(x^\star, u^\star)$, both nonnegative
ergodic primal-dual gap sequences are $\mathcal{O}(1/K)$ as $K \to \infty$. -/
theorem ergodic_primalDualGap_isBigO_inv {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2)
    {xStar uStar : H} (hpair : IsPrimalDualOptPair f g xStar uStar) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    (fun K : ℕ ↦ (primalDualGap f g xStar uStar (edrErgodicX1 A B z₀ α β θ K)
          (edrErgodicU2 A B z₀ α β θ K)).toReal) =O[atTop] (fun K : ℕ ↦ 1 / (K : ℝ)) ∧
      (fun K : ℕ ↦ (dualPrimalDualGap f g xStar uStar (edrErgodicX2 A B z₀ α β θ K)
          (edrErgodicU1 A B z₀ α β θ K)).toReal) =O[atTop] (fun K : ℕ ↦ 1 / (K : ℝ)) := by
  dsimp only
  set A := TauCeti.subdifferential (innerₗ H) f
  set B := TauCeti.subdifferential (innerₗ H) g
  obtain ⟨C, hC, hbd⟩ := exists_const_bound_ergodic_gaps hf hg z₀ hU hpair
  refine ⟨IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩),
    IsBigO.of_bound C (eventually_atTop.mpr ⟨1, fun K hK ↦ ?_⟩)⟩
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hnn1 := toReal_primalDualGap_nonneg hpair
      (edrErgodicX1 A B z₀ α β θ K) (edrErgodicU2 A B z₀ α β θ K)
    have hnn2 := toReal_dualPrimalDualGap_nonneg hg hpair
      (edrErgodicX2 A B z₀ α β θ K) (edrErgodicU1 A B z₀ α β θ K)
    rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg (one_div_nonneg.mpr hK_pos.le)]
    calc (primalDualGap f g xStar uStar _ _).toReal
        ≤ _ + (dualPrimalDualGap f g xStar uStar _ _).toReal := le_add_of_nonneg_right hnn2
      _ ≤ C / ((K : ℝ) + 1) := hbd K
      _ ≤ C / (K : ℝ) := div_le_div_of_nonneg_left hC hK_pos (by linarith)
      _ = C * (1 / (K : ℝ)) := by rw [mul_one_div]
  · have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hnn1 := toReal_primalDualGap_nonneg hpair
      (edrErgodicX1 A B z₀ α β θ K) (edrErgodicU2 A B z₀ α β θ K)
    have hnn2 := toReal_dualPrimalDualGap_nonneg hg hpair
      (edrErgodicX2 A B z₀ α β θ K) (edrErgodicU1 A B z₀ α β θ K)
    rw [Real.norm_of_nonneg hnn2, Real.norm_of_nonneg (one_div_nonneg.mpr hK_pos.le)]
    calc (dualPrimalDualGap f g xStar uStar _ _).toReal
        ≤ (primalDualGap f g xStar uStar _ _).toReal + _ := le_add_of_nonneg_left hnn1
      _ ≤ C / ((K : ℝ) + 1) := hbd K
      _ ≤ C / (K : ℝ) := div_le_div_of_nonneg_left hC hK_pos (by linarith)
      _ = C * (1 / (K : ℝ)) := by rw [mul_one_div]

/-- **Ergodic primal-dual gap convergence**: for $(\alpha, \beta, \theta) \in S^{(1)} \cup S^{(2)}$
and any primal-dual optimal pair $(x^\star, u^\star)$, both nonnegative ergodic primal-dual gap
sequences converge to $0$ as $K \to \infty$. -/
theorem tendsto_ergodic_primalDualGap_zero {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2)
    {xStar uStar : H} (hpair : IsPrimalDualOptPair f g xStar uStar) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    Tendsto (fun K : ℕ ↦ (primalDualGap f g xStar uStar (edrErgodicX1 A B z₀ α β θ K)
          (edrErgodicU2 A B z₀ α β θ K)).toReal) atTop (𝓝 0) ∧
      Tendsto (fun K : ℕ ↦ (dualPrimalDualGap f g xStar uStar (edrErgodicX2 A B z₀ α β θ K)
          (edrErgodicU1 A B z₀ α β θ K)).toReal) atTop (𝓝 0) := by
  dsimp only
  obtain ⟨hO1, hO2⟩ := ergodic_primalDualGap_isBigO_inv hf hg z₀ hU hpair
  have hinv : Tendsto (fun K : ℕ ↦ 1 / (K : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  exact ⟨hO1.trans_tendsto hinv, hO2.trans_tendsto hinv⟩

/-- Extended-real version of `tendsto_ergodic_primalDualGap_zero`. -/
theorem tendsto_ergodic_primalDualGap_zero_ereal {f g : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) (hg : VariationalAnalysis.InGamma0 g)
    (z₀ : H) {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2)
    {xStar uStar : H} (hpair : IsPrimalDualOptPair f g xStar uStar) :
    let A := TauCeti.subdifferential (innerₗ H) f
    let B := TauCeti.subdifferential (innerₗ H) g
    Tendsto (fun K : ℕ ↦ primalDualGap f g xStar uStar (edrErgodicX1 A B z₀ α β θ K)
          (edrErgodicU2 A B z₀ α β θ K)) atTop (𝓝 0) ∧
      Tendsto (fun K : ℕ ↦ dualPrimalDualGap f g xStar uStar (edrErgodicX2 A B z₀ α β θ K)
          (edrErgodicU1 A B z₀ α β θ K)) atTop (𝓝 0) := by
  dsimp only
  have hα : 0 < α := by rcases hU with h | h <;> exact h.1
  have hβ : 0 < β := by rcases hU with h | h <;> exact h.2.1
  obtain ⟨h1, h2⟩ := tendsto_ergodic_primalDualGap_zero hf hg z₀ hU hpair
  have hlim1 : Tendsto (fun K : ℕ ↦ ((primalDualGap f g xStar uStar
        (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
        (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)).toReal : EReal))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, EReal.coe_zero] using
      (continuous_coe_real_ereal.tendsto 0).comp h1
  have hlim2 : Tendsto (fun K : ℕ ↦ ((dualPrimalDualGap f g xStar uStar
        (edrErgodicX2 (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)
        (edrErgodicU1 (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) z₀ α β θ K)).toReal : EReal))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, EReal.coe_zero] using
      (continuous_coe_real_ereal.tendsto 0).comp h2
  refine ⟨hlim1.congr fun K ↦ ?_, hlim2.congr fun K ↦ ?_⟩
  · exact EReal.coe_toReal (primalDualGap_edrErgodic_ne_top hf hg z₀ hα hβ θ hpair K)
      (primalDualGap_ne_bot hpair _ _)
  · exact EReal.coe_toReal (dualPrimalDualGap_edrErgodic_ne_top hf hg z₀ hα hβ θ hpair K)
      (dualPrimalDualGap_ne_bot hg hpair _ _)

end ErgodicRatesProofs

end ErgodicIteratesAndRates

/-! ### Non-Vacuity Witness -/

section NonVacuity

private lemma half_norm_sq_sub_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) :
    (1 / 2 : ℝ) * ‖y‖ ^ 2 - ((1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪y - x, x⟫_ℝ) =
      (1 / 2 : ℝ) * ‖y - x‖ ^ 2 := by
  rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq]
  ring

/-- On any nontrivial real Hilbert space $H$ and any $(\alpha, \beta, \theta) \in
S^{(1)} \cup S^{(2)}$, the pair $f(x) = \frac{1}{2}\|x\|^2$, $g = \iota_{\{v\}}$ ($v \ne 0$)
admits a nontrivial primal-dual optimal pair $(v, v)$ with strictly positive initial ergodic
primal-dual gap, finite $\mathcal{O}(1/K)$ decay, and convergence to $0$. -/
theorem exists_nontrivial_ergodic_primalDualGap_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    {α β θ : ℝ} (hU : (α, β, θ) ∈ paramRegionS1 ∪ paramRegionS2) :
    ∃ (f g : H → EReal) (xStar uStar : H),
      VariationalAnalysis.InGamma0 f ∧ VariationalAnalysis.InGamma0 g ∧
      xStar ≠ 0 ∧ uStar ≠ 0 ∧ IsPrimalDualOptPair f g xStar uStar ∧
      0 < primalDualGap f g xStar uStar
        (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) 0 α β θ 0)
        (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) 0 α β θ 0) ∧
      (fun K : ℕ ↦ (primalDualGap f g xStar uStar
          (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) 0 α β θ K)
          (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) 0 α β θ K)).toReal) =O[atTop]
        (fun K : ℕ ↦ 1 / (K : ℝ)) ∧
      Tendsto (fun K : ℕ ↦ (primalDualGap f g xStar uStar
          (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) 0 α β θ K)
          (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
            (TauCeti.subdifferential (innerₗ H) g) 0 α β θ K)).toReal)
        atTop (𝓝 0) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  let f : H → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
  let g : H → EReal := VariationalAnalysis.charIndicator ({v} : Set H)
  have hf_conv : ConvexOn ℝ Set.univ (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hsq : ‖a • x + b • y‖ ^ 2 =
        a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
      ring
    have hdiff : a * ((1 / 2 : ℝ) * ‖x‖ ^ 2) + b * ((1 / 2 : ℝ) * ‖y‖ ^ 2) -
        (1 / 2 : ℝ) * ‖a • x + b • y‖ ^ 2 = (1 / 2 : ℝ) * (a * b * ‖x - y‖ ^ 2) := by
      rw [hsq, norm_sub_sq_real]
      have ha_eq : a - a ^ 2 = a * b := by nlinarith
      have hb_eq : b - b ^ 2 = a * b := by nlinarith
      nlinarith
    linarith [hdiff, mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)
      (mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖x - y‖))]
  have hf_epi : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} := by
    convert hf_conv.convex_epigraph using 1
    ext ⟨x, r⟩
    simp only [f, Set.mem_ofPred_eq, Set.mem_univ, true_and, EReal.coe_le_coe_iff]
  have hf : VariationalAnalysis.InGamma0 f := VariationalAnalysis.inGamma0_iff.mpr
    ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
      (continuous_coe_real_ereal.comp
        (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous,
      hf_epi⟩
  have hg : VariationalAnalysis.InGamma0 g := inGamma0_charIndicator_singleton v
  have hf_sub : ∀ x : H, x ∈ TauCeti.subdifferential (innerₗ H) f x := fun x ↦ by
    rw [TauCeti.mem_subdifferential_coe_iff (innerₗ H) (fun z : H ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2)]
    intro y
    rw [innerₗ_apply_apply]
    linarith [half_norm_sq_sub_eq x y, sq_nonneg ‖y - x‖]
  have hg_sub : -v ∈ TauCeti.subdifferential (innerₗ H) g v := by
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    exact ⟨Set.mem_singleton v, fun z hz ↦ by simp [Set.mem_singleton_iff.mp hz]⟩
  have hpair : IsPrimalDualOptPair f g v v :=
    (isPrimalDualOptPair_iff_neg_mem_subdifferential hg).mpr ⟨hf_sub v, hg_sub⟩
  have hα : 0 < α := by rcases hU with h | h <;> exact h.1
  have hβ : 0 < β := by rcases hU with h | h <;> exact h.2.1
  have hx1_zero :
      edrX1Seq (TauCeti.subdifferential (innerₗ H) f)
        (TauCeti.subdifferential (innerₗ H) g) 0 α β θ 0 = 0 := by
    rw [edrX1Seq_apply, edrZSeq_zero]
    symm
    rw [(isMaximalMonotone_subdifferential_of_inGamma0 hf).eq_resolvent_iff_mem hα, sub_self,
      smul_zero]
    exact hf_sub 0
  have hgap_pos :
      0 < primalDualGap f g v v
        (edrErgodicX1 (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) 0 α β θ 0)
        (edrErgodicU2 (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) 0 α β θ 0) := by
    rw [edrErgodicX1_zero, edrErgodicU2_zero, hx1_zero]
    have hx0 : (0 : H) ∈ funEffectiveDomain f := by simp [f]
    have hu0 : edrU2Seq (TauCeti.subdifferential (innerₗ H) f)
        (TauCeti.subdifferential (innerₗ H) g) 0 α β θ 0 ∈
        funEffectiveDomain (TauCeti.fenchelConjugate (innerₗ H) g) :=
      edrU2Seq_mem_funEffectiveDomain _ hg 0 α hβ θ 0
    rw [primalDualGap_eq_add_subgradientBregman hpair hx0 hu0, EReal.coe_pos]
    have hD1 : 0 < subgradientBregman f 0 v v := by
      simp only [subgradientBregman_def, f, EReal.toReal_coe, norm_zero, sq, mul_zero, zero_sub,
        inner_neg_right, real_inner_self_eq_norm_sq, sub_neg_eq_add]
      have hsq_pos : 0 < ‖v‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hv)
      linarith
    have hD2 : 0 ≤ subgradientBregman (TauCeti.fenchelConjugate (innerₗ H) g)
        (edrU2Seq (TauCeti.subdifferential (innerₗ H) f)
          (TauCeti.subdifferential (innerₗ H) g) 0 α β θ 0) (-v) v :=
      subgradientBregman_nonneg_of_mem_subdifferential hu0 hpair.2
    linarith
  exact ⟨f, g, v, v, hf, hg, hv, hv, hpair, hgap_pos,
    (ergodic_primalDualGap_isBigO_inv hf hg 0 hU hpair).1,
    (tendsto_ergodic_primalDualGap_zero hf hg 0 hU hpair).1⟩

end NonVacuity

end Papers.arxiv_2511_19637

end
