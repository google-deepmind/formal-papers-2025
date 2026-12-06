module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2512_13017.Basic

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Exact Penalty Equivalence, KKT Subgradients, and Linear Regularity

Constrained composite objective, indicator functional (`TauCeti.erealIndicator`), Hilbert
constrained minimizer existence and uniqueness, Slater dual multiplier bounds, exact hinge-penalty
equivalence, first-order variational and KKT penalty-component subgradients with variance bounds,
and Hilbert metric projection (`Optimization.convexProj`) and linear regularity for Rajoriya,
Pradhan, and Rajawat, *Hinge-Proximal Stochastic Gradient Methods for Convex Optimization with
Functional Constraints* (`arXiv:2512.13017`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_13017.constrainedObj`,
  `Papers.arxiv_2512_13017.existsUnique_constrainedMinimizer`,
  `Papers.arxiv_2512_13017.slater_dist_sq_le`: composite constrained objective, Hilbert
  constrained minimizer existence/uniqueness via `TauCeti.erealIndicator`, and quadratic distance
  bounds.
* `Papers.arxiv_2512_13017.exists_slater_multipliers`,
  `Papers.arxiv_2512_13017.isMinOn_penalizedObj_of_slater`,
  `Papers.arxiv_2512_13017.penalizedObj_minimizer_iff_constrained_minimizer`,
  `Papers.arxiv_2512_13017.penalizedObj_eq_iInf_slack`: Slater `ℓ₁`-bounded dual multipliers,
  exact-penalty sufficiency and equivalence, and epigraph slack reformulation.
* `Papers.arxiv_2512_13017.neg_grad_lagrangian_mem_subdifferential`,
  `Papers.arxiv_2512_13017.exists_optSubgrad_variational_ineq`,
  `Papers.arxiv_2512_13017.exists_kkt_penaltyComponent_subgradients_slater`,
  `Papers.arxiv_2512_13017.exists_kkt_penaltyComponent_subgradients`,
  `Papers.arxiv_2512_13017.penaltyComponent_toReal_sub_le_inner`: first-order variational
  optimality, KKT penalty-component subgradients and variance bounds, and subgradient inequalities.
* `Papers.arxiv_2512_13017.infDist_eq_norm_sub_convexProj`,
  `Papers.arxiv_2512_13017.HasLinearRegularity`: Hilbert metric projection bridge
  (`Optimization.convexProj`) and linear regularity.

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):
* Section 2 (`\eqref{optgrad0}`, `\eqref{optgrad2}`, `\eqref{optdist}`, lines 327–386):
  `constrainedObj`, `existsUnique_constrainedMinimizer`,
  `exists_optSubgrad_variational_ineq`, `exists_slater_multipliers`,
  `exists_kkt_penaltyComponent_subgradients_slater`, `exists_kkt_penaltyComponent_subgradients`,
  `slater_dist_sq_le`, `slater_dist_sq_le_of_le`, `HasLinearRegularity`,
  `HasLinearRegularity.mul_norm_sub_convexProj_sq_le`.
* Appendix A (`\label{penaltyequivalent}`, `\eqref{penalty1_equivalent}`, lines 955–979):
  `penalizedObj_eq_iInf_slack`, `isMinOn_penalizedObj_of_slater`,
  `penalizedObj_minimizer_iff_constrained_minimizer`.
* Appendix B (`\eqref{phistarbound}`, lines 1000–1005): `kkt_penaltyComponent_pmf_variance_le`,
  `kkt_penaltyComponent_uniform_variance_le`, `penaltyComponent_toReal_sub_le_inner`.

## Formalization notes
None.
-/
@[expose] public section
noncomputable section

open Asymptotics Filter Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

/-! ### Section 1: Constrained Objective, Set Indicator, and Epigraph Slack Identity -/

section ConstrainedObjAndIndicator
variable {H : Type*}
/-- The composite objective `F_h(x) := f(x) + h(x)` in `EReal` on the ambient space. -/
def constrainedObj (f : H → ℝ) (h : H → EReal) (x : H) : EReal := (f x : EReal) + h x
/-- Defining formula for `constrainedObj`. -/
theorem constrainedObj_def (f : H → ℝ) (h : H → EReal) (x : H) :
    constrainedObj f h x = (f x : EReal) + h x := rfl
/-- `constrainedObj` never takes `⊥` when `h x ≠ ⊥`. -/
theorem constrainedObj_ne_bot {f : H → ℝ} {h : H → EReal} {x : H} (hx : h x ≠ ⊥) :
    constrainedObj f h x ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hx⟩
@[simp, grind =] theorem constrainedObj_ne_top_iff {f : H → ℝ} {h : H → EReal} {x : H} :
    constrainedObj f h x ≠ ⊤ ↔ h x ≠ ⊤ := by
  rw [constrainedObj_def]
  exact ⟨fun hne ht ↦ hne (by rw [ht, EReal.coe_add_top]),
    fun hne ↦ EReal.add_ne_top (EReal.coe_ne_top _) hne⟩
/-- Real value of `constrainedObj` at any point where `h` is finite. -/
theorem constrainedObj_toReal {f : H → ℝ} {h : H → EReal} {x : H}
    (htop : h x ≠ ⊤) (hbot : h x ≠ ⊥) :
    (constrainedObj f h x).toReal = f x + (h x).toReal := by
  rw [constrainedObj_def, ← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe,
    EReal.toReal_coe]
/-- On `feasibleSet g`, `penalizedObj` coincides with `constrainedObj`. -/
theorem penalizedObj_eq_constrainedObj_of_mem_feasibleSet {m : ℕ} {f : H → ℝ} {h : H → EReal}
    {γ : ℝ} {g : Fin m → H → ℝ} {x : H} (hx : x ∈ feasibleSet g) :
    penalizedObj f h γ g x = constrainedObj f h x := by
  rw [penalizedObj_eq_of_mem_feasibleSet hx, constrainedObj_def]
/-- Real value of `penalizedObj` at any point where `h` is finite. -/
theorem penalizedObj_toReal {m : ℕ} {f : H → ℝ} {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ}
    {x : H} (htop : h x ≠ ⊤) (hbot : h x ≠ ⊥) :
    (penalizedObj f h γ g x).toReal =
      f x + (h x).toReal + (γ / (m : ℝ)) * ∑ j : Fin m, hinge (g j x) := by
  rw [penalizedObj_def,
    ← EReal.coe_toReal (penaltyAvg_ne_top_iff.2 htop) (penaltyAvg_ne_bot hbot),
    ← EReal.coe_add, EReal.toReal_coe, penaltyAvg_toReal htop hbot, add_assoc]
private lemma real_le_of_constrainedObj_le {f : H → ℝ} {h : H → EReal} {x y : H}
    (hbot : ∀ z, h z ≠ ⊥) (hx : h x ≠ ⊤) (hy : h y ≠ ⊤)
    (hle : constrainedObj f h x ≤ constrainedObj f h y) :
    f x + (h x).toReal ≤ f y + (h y).toReal := by
  rw [← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hx) (constrainedObj_ne_bot (hbot x)),
    ← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hy) (constrainedObj_ne_bot (hbot y)),
    EReal.coe_le_coe_iff, constrainedObj_toReal hx (hbot x),
    constrainedObj_toReal hy (hbot y)] at hle
  exact hle
/-- Any minimizer of `constrainedObj f h` on `feasibleSet g` belongs to `{x | h x ≠ ⊤}` whenever
`feasibleSet g` intersects `{x | h x ≠ ⊤}`. -/
theorem ne_top_of_isMinOn_constrainedObj {m : ℕ} {f : H → ℝ} {h : H → EReal} {g : Fin m → H → ℝ}
    {xStar : H} (hfeas₀ : ∃ x₀ ∈ feasibleSet g, h x₀ ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar) : h xStar ≠ ⊤ :=
  let ⟨_, hx₀_feas, hx₀_top⟩ := hfeas₀
  constrainedObj_ne_top_iff.1
    (ne_top_of_le_ne_top (constrainedObj_ne_top_iff.2 hx₀_top) (hmin hx₀_feas))
/-- Under Slater feasibility `g j xTil ≤ -ν < 0` with `h xTil ≠ ⊤`, any upper bound `Btilde` on the
optimality gap at `xTil` relative to a constrained minimizer `xStar` is nonnegative. -/
theorem slater_gap_nonneg {m : ℕ} {f : H → ℝ} {h : H → EReal} {g : Fin m → H → ℝ} {ν Btilde : ℝ}
    {xTil xStar : H} (hh_prop : TauCeti.IsProper h) (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤)
    (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar)
    (hgap : f xTil + (h xTil).toReal - f xStar - (h xStar).toReal ≤ Btilde) : 0 ≤ Btilde := by
  have hxTil_feas : xTil ∈ feasibleSet g :=
    mem_feasibleSet_iff.2 fun j ↦ (hxTil_slater j).trans (neg_nonpos.2 hν.le)
  linarith [real_le_of_constrainedObj_le hh_prop.ne_bot hxStar_top hxTil_top (hmin hxTil_feas)]
/-- If `h` is proper, then `penaltyAvg h γ g` is proper. -/
theorem isProper_penaltyAvg {m : ℕ} {h : H → EReal} (hh : TauCeti.IsProper h) (γ : ℝ)
    (g : Fin m → H → ℝ) : TauCeti.IsProper (penaltyAvg h γ g) :=
  let ⟨x₀, hx₀⟩ := hh.exists_ne_top
  TauCeti.isProper_iff.2 ⟨fun x ↦ penaltyAvg_ne_bot (hh.ne_bot x), x₀, penaltyAvg_ne_top_iff.2 hx₀⟩
/-- **Epigraph slack reformulation (`\eqref{penalty1_equivalent}`):** for `0 ≤ γ`, the exact hinge
penalty objective equals the infimum of `(f x : EReal) + h x + (γ / m) * ∑_j v_j` over nonnegative
slack vectors `v : Fin m → ℝ` satisfying `g j x ≤ v j` for every `j`. -/
theorem penalizedObj_eq_iInf_slack {m : ℕ} (f : H → ℝ) (h : H → EReal) {γ : ℝ} (hγ : 0 ≤ γ)
    (g : Fin m → H → ℝ) (x : H) :
    penalizedObj f h γ g x =
      ⨅ v : {v : Fin m → ℝ // ∀ j, 0 ≤ v j ∧ g j x ≤ v j},
        ((f x : EReal) + h x + (((γ / (m : ℝ)) * ∑ j : Fin m, v.1 j : ℝ) : EReal)) := by
  have hadd_assoc (r : ℝ) :
      (f x : EReal) + (h x + (r : EReal)) = (f x : EReal) + h x + (r : EReal) := by
    induction h x with
    | bot => simp
    | top => simp
    | coe s => simp only [← EReal.coe_add, add_assoc]
  rw [penalizedObj_def, penaltyAvg_def, hadd_assoc]
  refine le_antisymm (le_iInf fun v ↦ add_le_add_right (EReal.coe_le_coe_iff.2 ?_) _) ?_
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ max_le (v.2 j).1 (v.2 j).2)
      (div_nonneg hγ (Nat.cast_nonneg m))
  · exact iInf_le (fun v : {v : Fin m → ℝ // ∀ j, 0 ≤ v j ∧ g j x ≤ v j} ↦
      (f x : EReal) + h x + (((γ / (m : ℝ)) * ∑ j : Fin m, v.1 j : ℝ) : EReal))
      ⟨fun j ↦ hinge (g j x), fun j ↦ ⟨hinge_nonneg _, le_hinge _⟩⟩
end ConstrainedObjAndIndicator

/-! ### Section 2: Hilbert Constrained Minimizer Existence, Uniqueness, and Quadratic Growth -/

section IndicatorRegularityAndExistence
private lemma convex_epigraph_add_of_ne_bot {H : Type*} [AddCommMonoid H] [Module ℝ H]
    {φ₁ φ₂ : H → EReal} (hb₁ : ∀ x, φ₁ x ≠ ⊥) (hb₂ : ∀ x, φ₂ x ≠ ⊥)
    (hc₁ : Convex ℝ {p : H × ℝ | φ₁ p.1 ≤ p.2}) (hc₂ : Convex ℝ {p : H × ℝ | φ₂ p.1 ≤ p.2}) :
    Convex ℝ {p : H × ℝ | φ₁ p.1 + φ₂ p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hp hq ⊢
  have hp₁ : φ₁ p.1 ≠ ⊤ := fun ht ↦ EReal.coe_ne_top p.2
    (top_le_iff.1 ((EReal.top_add_of_ne_bot (hb₂ p.1)).symm.trans_le (ht ▸ hp)))
  have hp₂ : φ₂ p.1 ≠ ⊤ := fun ht ↦ EReal.coe_ne_top p.2
    (top_le_iff.1 ((EReal.add_top_of_ne_bot (hb₁ p.1)).symm.trans_le (ht ▸ hp)))
  have hq₁ : φ₁ q.1 ≠ ⊤ := fun ht ↦ EReal.coe_ne_top q.2
    (top_le_iff.1 ((EReal.top_add_of_ne_bot (hb₂ q.1)).symm.trans_le (ht ▸ hq)))
  have hq₂ : φ₂ q.1 ≠ ⊤ := fun ht ↦ EReal.coe_ne_top q.2
    (top_le_iff.1 ((EReal.add_top_of_ne_bot (hb₁ q.1)).symm.trans_le (ht ▸ hq)))
  rw [← EReal.coe_toReal hp₁ (hb₁ p.1), ← EReal.coe_toReal hp₂ (hb₂ p.1), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hp
  rw [← EReal.coe_toReal hq₁ (hb₁ q.1), ← EReal.coe_toReal hq₂ (hb₂ q.1), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hq
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
  refine (add_le_add (TauCeti.le_coe_of_convex_epigraph hc₁ hp₁ hq₁ ha hb hab)
    (TauCeti.le_coe_of_convex_epigraph hc₂ hp₂ hq₂ ha hb hab)).trans ?_
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]; nlinarith
private lemma lowerSemicontinuous_add_of_ne_bot {H : Type*} [TopologicalSpace H]
    {φ₁ φ₂ : H → EReal} (hl₁ : LowerSemicontinuous φ₁) (hl₂ : LowerSemicontinuous φ₂)
    (hb₁ : ∀ x, φ₁ x ≠ ⊥) (hb₂ : ∀ x, φ₂ x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ φ₁ x + φ₂ x) := by
  intro x y hy
  obtain ⟨r, hyr, hr⟩ := EReal.lt_iff_exists_real_btwn.1 hy
  dsimp only at hr
  have hex : ∃ s₁ s₂ : ℝ, (s₁ : EReal) < φ₁ x ∧ (s₂ : EReal) < φ₂ x ∧ r = s₁ + s₂ := by
    rcases eq_or_ne (φ₁ x) ⊤ with ht₁ | ht₁
    · obtain ⟨m₂, -, hm₂⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 (hb₂ x))
      exact ⟨r - m₂, m₂, ht₁ ▸ EReal.coe_lt_top _, hm₂, by ring⟩
    · rcases eq_or_ne (φ₂ x) ⊤ with ht₂ | ht₂
      · obtain ⟨m₁, -, hm₁⟩ := EReal.lt_iff_exists_real_btwn.1 (bot_lt_iff_ne_bot.2 (hb₁ x))
        exact ⟨m₁, r - m₁, hm₁, ht₂ ▸ EReal.coe_lt_top _, by ring⟩
      · set a := (φ₁ x).toReal; set b := (φ₂ x).toReal
        have ha : ((a : ℝ) : EReal) = φ₁ x := EReal.coe_toReal ht₁ (hb₁ x)
        have hb : ((b : ℝ) : EReal) = φ₂ x := EReal.coe_toReal ht₂ (hb₂ x)
        rw [← ha, ← hb, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hr
        exact ⟨a - (a + b - r) / 2, b - (a + b - r) / 2,
          by rw [← ha, EReal.coe_lt_coe_iff]; linarith,
          by rw [← hb, EReal.coe_lt_coe_iff]; linarith, by ring⟩
  obtain ⟨s₁, s₂, hs₁, hs₂, rfl⟩ := hex
  filter_upwards [hl₁ x s₁ hs₁, hl₂ x s₂ hs₂] with z hz₁ hz₂
  exact hyr.trans_le (EReal.coe_add s₁ s₂ ▸ add_le_add hz₁.le hz₂.le)
/-- **Hilbert constrained composite minimizer existence and uniqueness:** on a real Hilbert space
`H`, if `f` is `μ`-strongly convex (`0 < μ`) and continuous, `h` is proper, lower semicontinuous,
and has convex real epigraph, all constraints `g j` are convex and continuous, and `feasibleSet g`
intersects `{x | h x ≠ ⊤}`, then `constrainedObj f h` has a unique minimizer on `feasibleSet g`. -/
theorem existsUnique_constrainedMinimizer {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {m : ℕ} {μ : ℝ} {f : H → ℝ} {h : H → EReal}
    {g : Fin m → H → ℝ} (hμ : 0 < μ) (hf_sc : StrongConvexOn univ μ f) (hf_cont : Continuous f)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_cont : ∀ j : Fin m, Continuous (g j)) (hfeas₀ : ∃ x₀ ∈ feasibleSet g, h x₀ ≠ ⊤) :
    ∃! xStar : H, xStar ∈ feasibleSet g ∧ IsMinOn (constrainedObj f h) (feasibleSet g) xStar := by
  set fShift : H → ℝ := fun x ↦ f x - μ / 2 * ‖x‖ ^ 2
  set φ₁ : H → EReal := fun x ↦ (fShift x : EReal) + h x
  set φ : H → EReal := fun x ↦ φ₁ x + TauCeti.erealIndicator (feasibleSet g) x
  set τ : ℝ≥0 := Real.toNNReal μ⁻¹
  have hτ_coe : (τ : ℝ) = μ⁻¹ := Real.coe_toNNReal μ⁻¹ (inv_pos.2 hμ).le
  have hτ_pos : 0 < τ := NNReal.coe_pos.1 (hτ_coe ▸ inv_pos.2 hμ)
  have hφ₁_bot (x : H) : φ₁ x ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, hh_prop.ne_bot x⟩
  have hφ_bot (x : H) : φ x ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨hφ₁_bot x, TauCeti.erealIndicator_ne_bot _ x⟩
  obtain ⟨x₀, hx₀_feas, hx₀_top⟩ := hfeas₀
  have hφ_prop : TauCeti.IsProper φ := TauCeti.isProper_iff.2 ⟨hφ_bot, x₀, by
    simp only [φ, φ₁, TauCeti.erealIndicator_of_mem hx₀_feas, add_zero]
    exact EReal.add_ne_top (EReal.coe_ne_top _) hx₀_top⟩
  have hfShift_epi : Convex ℝ {p : H × ℝ | (fShift p.1 : EReal) ≤ p.2} := by
    intro p hp q hq a b ha hb h1
    simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    have hc := (TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf_sc).2
      (mem_univ p.1) (mem_univ q.1) ha hb h1
    simp only [smul_eq_mul] at hc; dsimp only [fShift] at hp hq ⊢; nlinarith
  have hφ_conv : Convex ℝ {p : H × ℝ | φ p.1 ≤ p.2} :=
    convex_epigraph_add_of_ne_bot hφ₁_bot (TauCeti.erealIndicator_ne_bot _)
      (convex_epigraph_add_of_ne_bot (fun _ ↦ EReal.coe_ne_bot _) hh_prop.ne_bot hfShift_epi
        hh_conv)
      (TauCeti.convex_epigraph_erealIndicator_iff.2 (convex_feasibleSet hg_conv))
  have hfShift_cont : Continuous fShift :=
    hf_cont.sub (continuous_const.mul (continuous_norm.pow 2))
  have hφ_lsc : LowerSemicontinuous φ :=
    lowerSemicontinuous_add_of_ne_bot
      (lowerSemicontinuous_add_of_ne_bot
        (continuous_coe_real_ereal.comp hfShift_cont).lowerSemicontinuous hh_lsc
        (fun _ ↦ EReal.coe_ne_bot _) hh_prop.ne_bot)
      (TauCeti.lowerSemicontinuous_erealIndicator_iff.2 (isClosed_feasibleSet hg_cont))
      hφ₁_bot (TauCeti.erealIndicator_ne_bot _)
  have hpen_eq (z : H) : φ z + ((dist (0 : H) z ^ 2 / (2 * (τ : ℝ)) : ℝ) : EReal) =
      constrainedObj f h z + TauCeti.erealIndicator (feasibleSet g) z := by
    rw [show dist (0 : H) z ^ 2 / (2 * (τ : ℝ)) = μ / 2 * ‖z‖ ^ 2 by
      rw [dist_zero_left, hτ_coe]; field_simp [hμ.ne']]
    by_cases hz_feas : z ∈ feasibleSet g
    · simp only [φ, φ₁, TauCeti.erealIndicator_of_mem hz_feas, add_zero, constrainedObj_def]
      rcases eq_or_ne (h z) ⊤ with hzt | hzt
      · rw [hzt, EReal.coe_add_top, EReal.top_add_coe, EReal.coe_add_top]
      · rw [← EReal.coe_toReal hzt (hh_prop.ne_bot z), ← EReal.coe_add, ← EReal.coe_add,
          ← EReal.coe_add, EReal.coe_eq_coe_iff]
        dsimp only [fShift]; ring
    · simp only [φ, TauCeti.erealIndicator_of_notMem hz_feas, EReal.add_top_of_ne_bot (hφ₁_bot z),
        EReal.top_add_coe, EReal.add_top_of_ne_bot (constrainedObj_ne_bot (hh_prop.ne_bot z))]
  have hmem_iff (p : H) : p ∈ TauCeti.moreauYosidaResolvent φ τ 0 ↔
      p ∈ feasibleSet g ∧ IsMinOn (constrainedObj f h) (feasibleSet g) p := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    simp_rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ_pos, hpen_eq]
    refine ⟨fun hp ↦ ?_, fun ⟨hp_feas, hp_min⟩ z ↦ ?_⟩
    · have hp₀ := hp x₀; rw [TauCeti.erealIndicator_of_mem hx₀_feas, add_zero] at hp₀
      have hp_top := ne_top_of_le_ne_top (constrainedObj_ne_top_iff.2 hx₀_top) hp₀
      have hp_feas : p ∈ feasibleSet g := by
        by_contra hnp
        exact hp_top (by rw [TauCeti.erealIndicator_of_notMem hnp,
          EReal.add_top_of_ne_bot (constrainedObj_ne_bot (hh_prop.ne_bot p))])
      exact ⟨hp_feas, isMinOn_iff.2 fun z hz ↦ by
        have hpz := hp z
        rwa [TauCeti.erealIndicator_of_mem hp_feas, TauCeti.erealIndicator_of_mem hz,
          add_zero, add_zero] at hpz⟩
    · rw [TauCeti.erealIndicator_of_mem hp_feas, add_zero]
      by_cases hz : z ∈ feasibleSet g
      · rw [TauCeti.erealIndicator_of_mem hz, add_zero]; exact hp_min hz
      · rw [TauCeti.erealIndicator_of_notMem hz,
          EReal.add_top_of_ne_bot (constrainedObj_ne_bot (hh_prop.ne_bot z))]; exact le_top
  simpa only [hmem_iff] using
    TauCeti.existsUnique_mem_moreauYosidaResolvent hφ_prop hφ_conv hφ_lsc hτ_pos 0

end IndicatorRegularityAndExistence

section ConstrainedQuadraticGrowth
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma norm_affine_comb_sq (xStar x : H) (t : ℝ) :
    (1 - t) * ‖xStar‖ ^ 2 + t * ‖x‖ ^ 2 - ‖(1 - t) • xStar + t • x‖ ^ 2 =
      t * (1 - t) * ‖x - xStar‖ ^ 2 := by
  have hw : (1 - t) • xStar + t • x = xStar + t • (x - xStar) := by module
  have hx : ‖x‖ ^ 2 = ‖xStar + (x - xStar)‖ ^ 2 := congrArg (fun v ↦ ‖v‖ ^ 2) (by abel)
  rw [hw, hx, norm_add_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_right]; ring
/-- **Strong-convexity quadratic distance bound (`\eqref{optdist}`):** for `0 < μ`, if `f` is
`μ`-strongly convex on `Set.univ`, `h` is proper with convex real epigraph, all constraints `g j`
are convex, and `xStar ∈ feasibleSet g` with `h xStar ≠ ⊤` minimizes `constrainedObj f h` on
`feasibleSet g`, then every feasible `x ∈ feasibleSet g` with `h x ≠ ⊤` satisfies
`(μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x + (h x).toReal - f xStar - (h xStar).toReal`. -/
theorem slater_dist_sq_le {m : ℕ} {μ : ℝ} {f : H → ℝ} {h : H → EReal} {g : Fin m → H → ℝ}
    {xStar x : H} (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar)
    (hx_feas : x ∈ feasibleSet g) (hx_top : h x ≠ ⊤) :
    (μ / 2) * ‖x - xStar‖ ^ 2 ≤ f x + (h x).toReal - f xStar - (h xStar).toReal := by
  set A := (μ / 2) * ‖x - xStar‖ ^ 2
  set B := f x + (h x).toReal - f xStar - (h xStar).toReal
  have hA_nn : 0 ≤ A := mul_nonneg (div_nonneg hμ.le (by norm_num)) (sq_nonneg _)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set t := min (1 / 2 : ℝ) (ε / (A + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by linarith))
  have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))
  set w := (1 - t) • xStar + t • x
  have hw_feas : w ∈ feasibleSet g :=
    (convex_feasibleSet hg_conv) hxStar_feas hx_feas h1t_nn ht_pos.le (by ring)
  have hw_f : f w ≤ (1 - t) * f xStar + t * f x - t * (1 - t) * A := by
    have hc := (TauCeti.strongConvexOn_sub_half_norm_sq_convexOn hf).2
      (mem_univ xStar) (mem_univ x) h1t_nn ht_pos.le (by ring)
    simp only [smul_eq_mul] at hc
    have hn := norm_affine_comb_sq xStar x t
    dsimp only [w, A] at hc ⊢; nlinarith
  have hw_epi := TauCeti.le_coe_of_convex_epigraph hh_conv hxStar_top hx_top h1t_nn ht_pos.le
    (by ring)
  have hw_top : h w ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
  have hw_h : (h w).toReal ≤ (1 - t) * (h xStar).toReal + t * (h x).toReal :=
    EReal.coe_le_coe_iff.1 (EReal.coe_toReal hw_top (hh_prop.ne_bot w) ▸ hw_epi)
  have hw_min := real_le_of_constrainedObj_le hh_prop.ne_bot hxStar_top hw_top (hmin hw_feas)
  have h1t_ineq : (1 - t) * A ≤ B :=
    le_of_mul_le_mul_left (by dsimp only [B]; nlinarith) ht_pos
  have hm : t * (A + 1) ≤ ε := (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
  nlinarith
/-- Bounded-gap specialization of `slater_dist_sq_le` (`\eqref{optdist}`): if the optimality gap at
a feasible point `x` is at most `Btilde`, then `(μ / 2) * ‖x - xStar‖ ^ 2 ≤ Btilde`. -/
theorem slater_dist_sq_le_of_le {m : ℕ} {μ Btilde : ℝ} {f : H → ℝ} {h : H → EReal}
    {g : Fin m → H → ℝ} {xStar x : H} (hμ : 0 < μ) (hf : StrongConvexOn univ μ f)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar)
    (hx_feas : x ∈ feasibleSet g) (hx_top : h x ≠ ⊤)
    (hgap : f x + (h x).toReal - f xStar - (h xStar).toReal ≤ Btilde) :
    (μ / 2) * ‖x - xStar‖ ^ 2 ≤ Btilde :=
  (slater_dist_sq_le hμ hf hh_prop hh_conv hg_conv hxStar_feas hxStar_top hmin
    hx_feas hx_top).trans hgap
end ConstrainedQuadraticGrowth

/-! ### Section 3: Slater Multiplier Bound and Exact Penalty Equivalence -/

section SlaterAndExactPenalty
variable {H : Type*} [AddCommGroup H] [Module ℝ H] {m : ℕ}
private lemma exists_slater_saddle_multipliers {f : H → ℝ} {h : H → EReal} {g : Fin m → H → ℝ}
    {ν : ℝ} {xTil xStar : H} (hf : ConvexOn ℝ univ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar) :
    ∃ lamStar : Fin m → ℝ, (∀ j, 0 ≤ lamStar j) ∧ (∀ j, lamStar j * g j xStar = 0) ∧
      ∀ x : H, h x ≠ ⊤ →
        f xStar + (h xStar).toReal ≤ f x + (h x).toReal + ∑ j : Fin m, lamStar j * g j x := by
  let C₀ : Set H := {x : H | h x ≠ ⊤}
  let f₀ : H → ℝ := fun x ↦ f x + (h x).toReal
  have hC₀ : Convex ℝ C₀ := TauCeti.convex_setOf_ne_top hh_conv
  have hf₀ : ConvexOn ℝ C₀ f₀ :=
    (hf.subset (subset_univ C₀) hC₀).add (TauCeti.convexOn_toReal hh_conv hh_prop.ne_bot)
  have hg₀ : ∀ j : Fin m, ConvexOn ℝ C₀ (g j) := fun j ↦ (hg_conv j).subset (subset_univ C₀) hC₀
  have hsl : TauCeti.HasSlaterCondition C₀ g := TauCeti.hasSlaterCondition_iff.2
    ⟨xTil, hxTil_top, fun j ↦ (hxTil_slater j).trans_lt (neg_lt_zero.2 hν)⟩
  have hfeas₀ : xStar ∈ TauCeti.ineqFeasibleSet C₀ g :=
    TauCeti.mem_ineqFeasibleSet_iff.2 ⟨hxStar_top, mem_feasibleSet_iff.1 hxStar_feas⟩
  have hmin₀ : IsMinOn f₀ (TauCeti.ineqFeasibleSet C₀ g) xStar := isMinOn_iff.2 fun x hx ↦
    let ⟨hx_top, hx_g⟩ := TauCeti.mem_ineqFeasibleSet_iff.1 hx
    real_le_of_constrainedObj_le hh_prop.ne_bot hxStar_top hx_top
      (hmin (mem_feasibleSet_iff.2 hx_g))
  obtain ⟨lamStar, hsad⟩ :=
    TauCeti.exists_isLagrangianSaddleOn_of_hasSlaterCondition hC₀ hf₀ hg₀ hsl hfeas₀ hmin₀
  obtain ⟨-, hlam_nn, hcompl, hsad_min⟩ := TauCeti.isLagrangianSaddleOn_iff_feasible_compl.1 hsad
  refine ⟨lamStar, hlam_nn, hcompl, fun x hx_top ↦ ?_⟩
  have hx_lag := hsad_min x hx_top
  rwa [TauCeti.ineqLagrangian_def, TauCeti.ineqLagrangian_def,
    Finset.sum_eq_zero fun j _ ↦ hcompl j, add_zero] at hx_lag
/-- **Slater dual multiplier existence and `ℓ₁` bound:** under convexity of `f`, `h`, and `g j`,
if a Slater point `xTil` in `{x | h x ≠ ⊤}` satisfies `g j xTil ≤ -ν` (`0 < ν`) with optimality
gap `f xTil + (h xTil).toReal - f xStar - (h xStar).toReal ≤ Btilde` relative to a feasible
minimizer `xStar`, then there exist nonnegative complementary multipliers `lamStar : Fin m → ℝ`
with `∑ j, lamStar j ≤ Btilde / ν` minimizing the Lagrangian over `{x | h x ≠ ⊤}`. -/
theorem exists_slater_multipliers {f : H → ℝ} {h : H → EReal} {g : Fin m → H → ℝ}
    {ν Btilde : ℝ} {xTil xStar : H} (hf : ConvexOn ℝ univ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar)
    (hgap : f xTil + (h xTil).toReal - f xStar - (h xStar).toReal ≤ Btilde) :
    ∃ lamStar : Fin m → ℝ, (∀ j, 0 ≤ lamStar j) ∧ (∀ j, lamStar j * g j xStar = 0) ∧
      (∑ j, lamStar j ≤ Btilde / ν) ∧
      ∀ x : H, h x ≠ ⊤ →
        f xStar + (h xStar).toReal ≤ f x + (h x).toReal + ∑ j, lamStar j * g j x := by
  obtain ⟨lamStar, hlam_nn, hcompl, hlag⟩ :=
    exists_slater_saddle_multipliers hf hh_prop hh_conv hg_conv hν hxTil_top hxTil_slater
      hxStar_feas hxStar_top hmin
  refine ⟨lamStar, hlam_nn, hcompl, ?_, hlag⟩
  have htil := hlag xTil hxTil_top
  have hsum_le : ∑ j : Fin m, lamStar j * g j xTil ≤ -(ν * ∑ j : Fin m, lamStar j) :=
    (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hxTil_slater j) (hlam_nn j)).trans_eq
      (by simp_rw [mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, mul_comm])
  exact (le_div_iff₀ hν).2 (by linarith)
/-- **Exact hinge-penalty sufficiency under Slater's condition:** when `(m : ℝ) * (Btilde / ν) ≤ γ`,
any constrained global minimizer `xStar` is also an unconstrained global minimizer of
`penalizedObj f h γ g`. -/
theorem isMinOn_penalizedObj_of_slater {f : H → ℝ} {h : H → EReal} {g : Fin m → H → ℝ}
    {ν Btilde γ : ℝ} {xTil xStar : H} (hf : ConvexOn ℝ univ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar)
    (hgap : f xTil + (h xTil).toReal - f xStar - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ) :
    IsMinOn (penalizedObj f h γ g) univ xStar := by
  obtain ⟨lamStar, hlam_nn, -, hlam_sum, hlag⟩ :=
    exists_slater_multipliers hf hh_prop hh_conv hg_conv hν hxTil_top hxTil_slater
      hxStar_feas hxStar_top hmin hgap
  refine isMinOn_univ_iff.2 fun x ↦ ?_
  by_cases hx_top : h x = ⊤
  · exact (Classical.not_not.1 fun hne ↦ penalizedObj_ne_top_iff.1 hne hx_top) ▸ le_top
  · rw [penalizedObj_eq_constrainedObj_of_mem_feasibleSet hxStar_feas,
      ← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hxStar_top)
        (constrainedObj_ne_bot (hh_prop.ne_bot xStar)),
      ← EReal.coe_toReal (penalizedObj_ne_top_iff.2 hx_top)
        (penalizedObj_ne_bot (hh_prop.ne_bot x)),
      EReal.coe_le_coe_iff, constrainedObj_toReal hxStar_top (hh_prop.ne_bot xStar),
      penalizedObj_toReal hx_top (hh_prop.ne_bot x)]
    have hx_lag := hlag x hx_top
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero] at hx_lag ⊢
      exact hx_lag
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hγ_div : Btilde / ν ≤ γ / (m : ℝ) := (le_div_iff₀ hm_pos).2 (by linarith)
      have hpen_ge : ∑ j : Fin m, lamStar j * g j x ≤
          (γ / (m : ℝ)) * ∑ j : Fin m, hinge (g j x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj_le : lamStar j ≤ γ / (m : ℝ) :=
          (Finset.single_le_sum (fun k _ ↦ hlam_nn k) (Finset.mem_univ j)).trans
            (hlam_sum.trans hγ_div)
        exact (mul_le_mul_of_nonneg_left (le_hinge (g j x)) (hlam_nn j)).trans
          (mul_le_mul_of_nonneg_right hj_le (hinge_nonneg (g j x)))
      linarith
/-- **Exact penalty equivalence:** under Slater's condition, whenever
`(m : ℝ) * (Btilde / ν) < γ`, a point `x : H` is a global minimizer of `penalizedObj f h γ g` on
`Set.univ` if and only if `x` is feasible and minimizes `constrainedObj f h` on `feasibleSet g`. -/
theorem penalizedObj_minimizer_iff_constrained_minimizer {f : H → ℝ} {h : H → EReal}
    {g : Fin m → H → ℝ} {ν Btilde γ : ℝ} {xTil xStar : H}
    (hf : ConvexOn ℝ univ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar)
    (hgap : f xTil + (h xTil).toReal - f xStar - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) < γ) (x : H) :
    IsMinOn (penalizedObj f h γ g) univ x ↔
      x ∈ feasibleSet g ∧ IsMinOn (constrainedObj f h) (feasibleSet g) x := by
  have hxStar_pen_min := isMinOn_penalizedObj_of_slater hf hh_prop hh_conv hg_conv hν
    hxTil_top hxTil_slater hxStar_feas hxStar_top hmin hgap hγ.le
  constructor
  · intro hx_min
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hx_feas : x ∈ feasibleSet g := by simp
      exact ⟨hx_feas, isMinOn_iff.2 fun z hz ↦ by
        simpa only [penalizedObj_eq_constrainedObj_of_mem_feasibleSet hx_feas,
          penalizedObj_eq_constrainedObj_of_mem_feasibleSet hz] using isMinOn_univ_iff.1 hx_min z⟩
    · obtain ⟨lamStar, hlam_nn, -, hlam_sum, hlag⟩ :=
        exists_slater_multipliers hf hh_prop hh_conv hg_conv hν hxTil_top hxTil_slater
          hxStar_feas hxStar_top hmin hgap
      have hx_le_star : penalizedObj f h γ g x ≤ constrainedObj f h xStar := by
        simpa only [penalizedObj_eq_constrainedObj_of_mem_feasibleSet hxStar_feas] using
          isMinOn_univ_iff.1 hx_min xStar
      have hx_top : h x ≠ ⊤ := penalizedObj_ne_top_iff.1
        (ne_top_of_le_ne_top (constrainedObj_ne_top_iff.2 hxStar_top) hx_le_star)
      have hx_real_le : f x + (h x).toReal + (γ / (m : ℝ)) * ∑ j : Fin m, hinge (g j x) ≤
          f xStar + (h xStar).toReal := by
        rw [← EReal.coe_toReal (penalizedObj_ne_top_iff.2 hx_top)
            (penalizedObj_ne_bot (hh_prop.ne_bot x)),
          ← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hxStar_top)
            (constrainedObj_ne_bot (hh_prop.ne_bot xStar)),
          EReal.coe_le_coe_iff, penalizedObj_toReal hx_top (hh_prop.ne_bot x),
          constrainedObj_toReal hxStar_top (hh_prop.ne_bot xStar)] at hx_le_star
        exact hx_le_star
      have hx_lag := hlag x hx_top
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      have hγ_div : Btilde / ν < γ / (m : ℝ) := (lt_div_iff₀ hm_pos).2 (by linarith)
      have hx_feas : x ∈ feasibleSet g := mem_feasibleSet_iff.2 fun j₀ ↦ by
        by_contra! hj₀_pos
        have hlam_lt (j : Fin m) : lamStar j < γ / (m : ℝ) :=
          ((Finset.single_le_sum (fun k _ ↦ hlam_nn k) (Finset.mem_univ j)).trans
            hlam_sum).trans_lt hγ_div
        have hsum_le : ∑ j : Fin m, lamStar j * g j x ≤ ∑ j : Fin m, lamStar j * hinge (g j x) :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (le_hinge (g j x)) (hlam_nn j)
        have hsum_lt : ∑ j : Fin m, lamStar j * hinge (g j x) <
            (γ / (m : ℝ)) * ∑ j : Fin m, hinge (g j x) := by
          rw [Finset.mul_sum]
          exact Finset.sum_lt_sum
            (fun j _ ↦ mul_le_mul_of_nonneg_right (hlam_lt j).le (hinge_nonneg (g j x)))
            ⟨j₀, Finset.mem_univ j₀,
              mul_lt_mul_of_pos_right (hlam_lt j₀) (lt_max_of_lt_right hj₀_pos)⟩
        linarith
      exact ⟨hx_feas, isMinOn_iff.2 fun z hz ↦ by
        simpa only [penalizedObj_eq_constrainedObj_of_mem_feasibleSet hx_feas,
          penalizedObj_eq_constrainedObj_of_mem_feasibleSet hz] using isMinOn_univ_iff.1 hx_min z⟩
  · rintro ⟨hx_feas, hx_min_c⟩
    refine isMinOn_univ_iff.2 fun z ↦ ?_
    rw [penalizedObj_eq_constrainedObj_of_mem_feasibleSet hx_feas]
    exact (hx_min_c hxStar_feas).trans
      ((penalizedObj_eq_constrainedObj_of_mem_feasibleSet hxStar_feas).symm.trans_le
        (isMinOn_univ_iff.1 hxStar_pen_min z))
end SlaterAndExactPenalty

/-! ### Section 4: First-Order Optimality and KKT Penalty-Component Subgradients -/

section FirstOrderOptimalityAndKKT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {m : ℕ}
/-- **Lagrangian stationarity subgradient membership:** if `xStar` minimizes the composite
Lagrangian `x ↦ f x + (h x).toReal + ∑ j, lamStar j * g j x` over `{x | h x ≠ ⊤}` with
complementary slackness `lamStar j * g j xStar = 0`, and `f` and each `g j` are Fréchet
differentiable at `xStar` with gradients `df xStar` and `dg j xStar`, then
`-df xStar - ∑ j, lamStar j • dg j xStar` belongs to `∂h(xStar)`. -/
theorem neg_grad_lagrangian_mem_subdifferential {f : H → ℝ} {df : H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {lamStar : Fin m → ℝ} {xStar : H}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hxStar_top : h xStar ≠ ⊤) (hdf : HasFDerivAt f (innerSL ℝ (df xStar)) xStar)
    (hdg : ∀ j : Fin m, HasFDerivAt (g j) (innerSL ℝ (dg j xStar)) xStar)
    (hcompl : ∀ j : Fin m, lamStar j * g j xStar = 0)
    (hlag : ∀ x : H, h x ≠ ⊤ →
      f xStar + (h xStar).toReal ≤ f x + (h x).toReal + ∑ j : Fin m, lamStar j * g j x) :
    -df xStar - ∑ j : Fin m, lamStar j • dg j xStar ∈
      TauCeti.subdifferential (innerₗ H) h xStar := by
  set wStar : H := df xStar + ∑ j : Fin m, lamStar j • dg j xStar
  rw [show -df xStar - ∑ j : Fin m, lamStar j • dg j xStar = -wStar by simp only [wStar]; abel]
  set Ψ : H → ℝ := fun x ↦ f x + ∑ j : Fin m, lamStar j * g j x
  have hΨ_xStar : Ψ xStar = f xStar := by simp only [Ψ, hcompl, Finset.sum_const_zero, add_zero]
  have hΨ_deriv : HasFDerivAt Ψ (innerSL ℝ wStar) xStar := by
    refine (hdf.add (HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (hdg j).const_mul (lamStar j))).congr_fderiv ?_
    ext v
    simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, innerSL_apply_apply, wStar, inner_add_left, sum_inner, real_inner_smul_left]
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ H) hh_prop.ne_bot hxStar_top).2 fun y hy_top ↦ ?_
  rw [innerₗ_apply_apply, inner_neg_right, real_inner_comm wStar (y - xStar)]
  by_cases hyx : y = xStar
  · subst hyx; simp
  · have hnorm_pos : 0 < ‖y - xStar‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    suffices (h xStar).toReal - (h y).toReal ≤ ⟪wStar, y - xStar⟫_ℝ by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.1
      ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hΨ_deriv).def (div_pos hε hnorm_pos))
    set t : ℝ := min (1 / 2) (δ / (2 * ‖y - xStar‖))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))
    have hd_mem : t • (y - xStar) ∈ Metric.ball (0 : H) δ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hm : t * (2 * ‖y - xStar‖) ≤ δ := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      linarith
    have hΨ_approx := hδ_ball hd_mem
    simp only [Set.mem_ofPred_eq, innerSL_apply_apply, Real.norm_eq_abs,
      real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hΨ_approx
    have hΨ_ub : Ψ (xStar + t • (y - xStar)) - Ψ xStar ≤ t * (⟪wStar, y - xStar⟫_ℝ + ε) := by
      have habs := (abs_le.1 hΨ_approx).2
      have hcancel : ε / ‖y - xStar‖ * (t * ‖y - xStar‖) = t * ε := by field_simp [hnorm_pos.ne']
      linarith
    have hw_epi := TauCeti.le_coe_of_convex_epigraph hh_conv hxStar_top hy_top h1t_nn ht_pos.le
      (by ring)
    rw [show (1 - t) • xStar + t • y = xStar + t • (y - xStar) by module] at hw_epi
    have hw_top : h (xStar + t • (y - xStar)) ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hw_epi
    have hw_h : (h (xStar + t • (y - xStar))).toReal ≤
        (1 - t) * (h xStar).toReal + t * (h y).toReal :=
      EReal.coe_le_coe_iff.1 (EReal.coe_toReal hw_top (hh_prop.ne_bot _) ▸ hw_epi)
    have hl := hlag (xStar + t • (y - xStar)) hw_top
    have ht_mul : t * ((h xStar).toReal - (h y).toReal) ≤ t * (⟪wStar, y - xStar⟫_ℝ + ε) := by
      dsimp only [Ψ] at hΨ_ub hΨ_xStar; linarith
    exact le_of_mul_le_mul_left ht_mul ht_pos
private lemma variational_ineq_of_compl {df : H → H} {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    {lamStar : Fin m → ℝ} {xStar : H} (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hdg : ∀ j : Fin m, HasFDerivAt (g j) (innerSL ℝ (dg j xStar)) xStar)
    (hlam_nn : ∀ j : Fin m, 0 ≤ lamStar j) (hcompl : ∀ j : Fin m, lamStar j * g j xStar = 0) :
    ∀ x ∈ feasibleSet g,
      0 ≤ ⟪df xStar + (-df xStar - ∑ j : Fin m, lamStar j • dg j xStar), x - xStar⟫_ℝ := by
  intro x hx_feas
  rw [show df xStar + (-df xStar - ∑ j : Fin m, lamStar j • dg j xStar) =
      -∑ j : Fin m, lamStar j • dg j xStar by abel, inner_neg_left, sum_inner]
  suffices ∑ j : Fin m, ⟪lamStar j • dg j xStar, x - xStar⟫_ℝ ≤ 0 by linarith
  refine Finset.sum_nonpos fun j _ ↦ ?_
  rw [real_inner_smul_left]
  have hmul := mul_le_mul_of_nonneg_left
    ((hg_conv j).add_inner_le_of_hasFDerivAt (hdg j) x) (hlam_nn j)
  linarith [hcompl j, mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (mem_feasibleSet_iff.1 hx_feas j)]
/-- **First-order variational optimality condition (`\eqref{optgrad0}`):** under Slater's condition
and Fréchet differentiability of `f` and `g j` at a feasible minimizer `xStar`, there exists
`vh ∈ ∂h(xStar)` such that `0 ≤ ⟪df xStar + vh, x - xStar⟫_ℝ` for all `x ∈ feasibleSet g`. -/
theorem exists_optSubgrad_variational_ineq {f : H → ℝ} {df : H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {ν : ℝ} {xTil xStar : H}
    (hf : ConvexOn ℝ univ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar)
    (hdf : HasFDerivAt f (innerSL ℝ (df xStar)) xStar)
    (hdg : ∀ j : Fin m, HasFDerivAt (g j) (innerSL ℝ (dg j xStar)) xStar) :
    ∃ vh ∈ TauCeti.subdifferential (innerₗ H) h xStar,
      ∀ x ∈ feasibleSet g, 0 ≤ ⟪df xStar + vh, x - xStar⟫_ℝ := by
  obtain ⟨lamStar, hlam_nn, hcompl, hlag⟩ :=
    exists_slater_saddle_multipliers hf hh_prop hh_conv hg_conv hν hxTil_top hxTil_slater
      hxStar_feas hxStar_top hmin
  exact ⟨-df xStar - ∑ j : Fin m, lamStar j • dg j xStar,
    neg_grad_lagrangian_mem_subdifferential hh_prop hh_conv hxStar_top hdf hdg hcompl hlag,
    variational_ineq_of_compl hg_conv hdg hlam_nn hcompl⟩
/-- **Penalty-component subgradient PMF variance bound (`\eqref{phistarbound}`):** if
`yStarComp j = vh + (γ * α j) • dg j xStar` with `α j ∈ [0, 1]` for all `j : Fin m`, then for
every `q : PMF (Fin m)`, `∑ j, (q j).toReal * ‖yStarComp j - ∑ k, (q k).toReal • yStarComp k‖ ^ 2 ≤
γ ^ 2 * ∑ j, (q j).toReal * ‖dg j xStar‖ ^ 2`. -/
theorem kkt_penaltyComponent_pmf_variance_le {vh : H} {γ : ℝ} {α : Fin m → ℝ}
    {dg : Fin m → H → H} {xStar : H} {yStarComp : Fin m → H}
    (hα : ∀ j : Fin m, α j ∈ Icc (0 : ℝ) 1)
    (hy : ∀ j : Fin m, yStarComp j = vh + (γ * α j) • dg j xStar) (q : PMF (Fin m)) :
    ∑ j : Fin m, (q j).toReal * ‖yStarComp j - ∑ k : Fin m, (q k).toReal • yStarComp k‖ ^ 2 ≤
      γ ^ 2 * ∑ j : Fin m, (q j).toReal * ‖dg j xStar‖ ^ 2 := by
  let u : Fin m → H := fun j ↦ (γ * α j) • dg j xStar
  have hy_u (j : Fin m) : yStarComp j = vh + u j := hy j
  have hdiff (j : Fin m) : yStarComp j - ∑ k : Fin m, (q k).toReal • yStarComp k =
      u j - ∑ k : Fin m, (q k).toReal • u k := by
    have hmean : ∑ k : Fin m, (q k).toReal • yStarComp k =
        vh + ∑ k : Fin m, (q k).toReal • u k := by
      simp_rw [hy_u, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
        PMF.sum_toReal_eq_one q, one_smul]
    rw [hy_u j, hmean]; abel
  simp_rw [hdiff]
  refine (pmf_sum_norm_sub_mean_sq_le q u).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hα_sq : (α j) ^ 2 ≤ 1 := by nlinarith [(hα j).1, (hα j).2]
  have hu_norm : ‖u j‖ ^ 2 ≤ γ ^ 2 * ‖dg j xStar‖ ^ 2 := by
    simp only [u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hle := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hα_sq (sq_nonneg ‖dg j xStar‖)) (sq_nonneg γ)
    linarith
  exact (mul_le_mul_of_nonneg_left hu_norm ENNReal.toReal_nonneg).trans_eq (by ring)
/-- Uniform-sampling specialization of `kkt_penaltyComponent_pmf_variance_le` (`0 < m`):
`(m : ℝ)⁻¹ * ∑ j, ‖yStarComp j - (m : ℝ)⁻¹ • ∑ k, yStarComp k‖ ^ 2 ≤
γ ^ 2 * ((m : ℝ)⁻¹ * ∑ j, ‖dg j xStar‖ ^ 2)`. -/
theorem kkt_penaltyComponent_uniform_variance_le {vh : H} {γ : ℝ} {α : Fin m → ℝ}
    {dg : Fin m → H → H} {xStar : H} {yStarComp : Fin m → H} (hm : 0 < m)
    (hα : ∀ j : Fin m, α j ∈ Icc (0 : ℝ) 1)
    (hy : ∀ j : Fin m, yStarComp j = vh + (γ * α j) • dg j xStar) :
    (m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - (m : ℝ)⁻¹ • ∑ k : Fin m, yStarComp k‖ ^ 2 ≤
      γ ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2) := by
  let q : PMF (Fin m) := @PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩
  have hq_real (j : Fin m) : (q j).toReal = (m : ℝ)⁻¹ :=
    @uniformFintype_fin_apply_toReal m ⟨⟨0, hm⟩⟩ j
  have hpmf := kkt_penaltyComponent_pmf_variance_le hα hy q
  simp_rw [hq_real, ← Finset.smul_sum, ← Finset.mul_sum] at hpmf
  exact hpmf
private lemma kkt_penaltyComponent_slater_core {f : H → ℝ} {df : H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {ν Btilde γ : ℝ} {xTil xStar : H}
    (hm : 0 < m) (hf : ConvexOn ℝ univ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar)
    (hgap : f xTil + (h xTil).toReal - f xStar - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ) (hdf : HasFDerivAt f (innerSL ℝ (df xStar)) xStar)
    (hdg : ∀ j : Fin m, HasFDerivAt (g j) (innerSL ℝ (dg j xStar)) xStar) :
    ∃ lamStar : Fin m → ℝ, ∃ α : Fin m → ℝ,
      let vh := -df xStar - ∑ k : Fin m, lamStar k • dg k xStar
      let yStarComp : Fin m → H := fun j ↦ vh + ((m : ℝ) * lamStar j) • dg j xStar
      (∀ k : Fin m, 0 ≤ lamStar k) ∧ (∀ k : Fin m, lamStar k * g k xStar = 0) ∧
      (∑ k : Fin m, lamStar k ≤ Btilde / ν) ∧
      vh ∈ TauCeti.subdifferential (innerₗ H) h xStar ∧
      (∀ x ∈ feasibleSet g, 0 ≤ ⟪df xStar + vh, x - xStar⟫_ℝ) ∧
      (∀ j : Fin m, α j ∈ Icc (0 : ℝ) 1) ∧
      (∀ j : Fin m, yStarComp j = vh + (γ * α j) • dg j xStar) ∧
      (∀ j : Fin m, yStarComp j ∈
        TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar) ∧
      ((m : ℝ)⁻¹ • (∑ j : Fin m, yStarComp j) ∈
        TauCeti.subdifferential (innerₗ H) (penaltyAvg h γ g) xStar) ∧
      (df xStar + (m : ℝ)⁻¹ • (∑ j : Fin m, yStarComp j) = 0) := by
  obtain ⟨lamStar, hlam_nn, hcompl, hlam_sum, hlag⟩ :=
    exists_slater_multipliers hf hh_prop hh_conv hg_conv hν hxTil_top hxTil_slater
      hxStar_feas hxStar_top hmin hgap
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hγ_nn : 0 ≤ γ :=
    (mul_nonneg hm_pos.le ((Finset.sum_nonneg fun j _ ↦ hlam_nn j).trans hlam_sum)).trans hγ
  have hmlam_le_γ (j : Fin m) : (m : ℝ) * lamStar j ≤ γ :=
    (mul_le_mul_of_nonneg_left
      ((Finset.single_le_sum (fun k _ ↦ hlam_nn k) (Finset.mem_univ j)).trans hlam_sum)
      hm_pos.le).trans hγ
  let vh : H := -df xStar - ∑ j : Fin m, lamStar j • dg j xStar
  have hvh : vh ∈ TauCeti.subdifferential (innerₗ H) h xStar :=
    neg_grad_lagrangian_mem_subdifferential hh_prop hh_conv hxStar_top hdf hdg hcompl hlag
  let α : Fin m → ℝ := fun j ↦ if γ = 0 then 0 else (m : ℝ) / γ * lamStar j
  let yStarComp : Fin m → H := fun j ↦ vh + ((m : ℝ) * lamStar j) • dg j xStar
  have hγα_eq (j : Fin m) : γ * α j = (m : ℝ) * lamStar j := by
    dsimp only [α]; split_ifs with hγ0
    · linarith [hγ0 ▸ hmlam_le_γ j, mul_nonneg hm_pos.le (hlam_nn j)]
    · field_simp [hγ0]
  have hα_mem (j : Fin m) : α j ∈ Icc (0 : ℝ) 1 := by
    dsimp only [α]; split_ifs with hγ0
    · exact ⟨le_rfl, zero_le_one⟩
    · have hγ_pos : 0 < γ := lt_of_le_of_ne hγ_nn (Ne.symm hγ0)
      exact ⟨mul_nonneg (div_nonneg hm_pos.le hγ_pos.le) (hlam_nn j),
        by rw [div_mul_eq_mul_div, div_le_one hγ_pos]; exact hmlam_le_γ j⟩
  have hy_eq (j : Fin m) : yStarComp j = vh + (γ * α j) • dg j xStar := by
    dsimp only [yStarComp]; rw [hγα_eq j]
  have hy_sub (j : Fin m) :
      yStarComp j ∈ TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar := by
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
      (isProper_penaltyComponent hh_prop γ g j).ne_bot
      (penaltyComponent_ne_top_iff.2 hxStar_top)).2 fun z hz_top ↦ ?_
    have hz_h_top : h z ≠ ⊤ := penaltyComponent_ne_top_iff.1 hz_top
    have hvh_ineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hvh hz_h_top
    rw [innerₗ_apply_apply] at hvh_ineq ⊢
    rw [penaltyComponent_eq_of_le_zero (mem_feasibleSet_iff.1 hxStar_feas j),
      penaltyComponent_toReal hz_h_top (hh_prop.ne_bot z), hy_eq j,
      inner_add_right, real_inner_smul_right, real_inner_comm (dg j xStar) (z - xStar)]
    have hγα_nn : 0 ≤ γ * α j := mul_nonneg hγ_nn (hα_mem j).1
    have hm1 := mul_le_mul_of_nonneg_left ((hg_conv j).add_inner_le_of_hasFDerivAt (hdg j) z) hγα_nn
    rw [mul_add, hγα_eq j, mul_assoc, hcompl j, mul_zero, zero_add, ← hγα_eq j] at hm1
    have hm2 := mul_le_mul_of_nonneg_left (le_hinge (g j z)) hγα_nn
    have hm3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hα_mem j).2 hγ_nn)
      (hinge_nonneg (g j z))
    linarith
  have hy_avg_sub : (m : ℝ)⁻¹ • (∑ j : Fin m, yStarComp j) ∈
      TauCeti.subdifferential (innerₗ H) (penaltyAvg h γ g) xStar := by
    refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H)
      (isProper_penaltyAvg hh_prop γ g).ne_bot (penaltyAvg_ne_top_iff.2 hxStar_top)).2
      fun z hz_top ↦ ?_
    have hz_h_top : h z ≠ ⊤ := penaltyAvg_ne_top_iff.1 hz_top
    rw [innerₗ_apply_apply, real_inner_smul_right, inner_sum]
    have hsum_ineq :
        ∑ j : Fin m, ((penaltyComponent h γ g j xStar).toReal + ⟪z - xStar, yStarComp j⟫_ℝ) ≤
          ∑ j : Fin m, (penaltyComponent h γ g j z).toReal :=
      Finset.sum_le_sum fun j _ ↦ by
        simpa only [innerₗ_apply_apply] using
          TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) (hy_sub j)
            (penaltyComponent_ne_top_iff.2 hz_h_top)
    have havg_xStar : (m : ℝ)⁻¹ * ∑ j : Fin m, (penaltyComponent h γ g j xStar).toReal =
        (penaltyAvg h γ g xStar).toReal := by
      rw [penaltyAvg_eq_of_mem_feasibleSet hxStar_feas]
      simp_rw [penaltyComponent_eq_of_le_zero (mem_feasibleSet_iff.1 hxStar_feas _)]
      simp [hm_pos.ne']
    have havg_z : (m : ℝ)⁻¹ * ∑ j : Fin m, (penaltyComponent h γ g j z).toReal =
        (penaltyAvg h γ g z).toReal := by
      rw [penaltyAvg_toReal hz_h_top (hh_prop.ne_bot z)]
      simp_rw [penaltyComponent_toReal hz_h_top (hh_prop.ne_bot z), Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      field_simp [hm_pos.ne']
    have hmul := mul_le_mul_of_nonneg_left hsum_ineq (inv_nonneg.2 hm_pos.le)
    rwa [Finset.sum_add_distrib, mul_add, havg_xStar, havg_z] at hmul
  have hkkt_zero : df xStar + (m : ℝ)⁻¹ • (∑ j : Fin m, yStarComp j) = 0 := by
    have hsum_y : ∑ j : Fin m, yStarComp j =
        (m : ℝ) • (vh + ∑ j : Fin m, lamStar j • dg j xStar) := by
      simp_rw [hy_eq, hγα_eq, mul_smul]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.smul_sum, smul_add]
    rw [hsum_y, inv_smul_smul₀ hm_pos.ne']; simp only [vh]; abel
  exact ⟨lamStar, α, hlam_nn, hcompl, hlam_sum, hvh,
    variational_ineq_of_compl hg_conv hdg hlam_nn hcompl,
    hα_mem, hy_eq, hy_sub, hy_avg_sub, hkkt_zero⟩
/-- **Slater-multiplier KKT penalty-component subgradients:** for `0 < m` and
`(m : ℝ) * (Btilde / ν) ≤ γ` under Slater's condition and Fréchet differentiability of `f` and
`g j` at a constrained minimizer `xStar`, there exist complementary Slater multipliers `lamStar`
(`0 ≤ lamStar k`, `lamStar k * g k xStar = 0`, `∑ k, lamStar k ≤ Btilde / ν`) such that
`vh := -df xStar - ∑ k, lamStar k • dg k xStar ∈ ∂h(xStar)` and
`yStarComp j := vh + ((m : ℝ) * lamStar j) • dg j xStar` satisfies `yStarComp j ∈ ∂φ_j(xStar)` and
`df xStar + (m : ℝ)⁻¹ • ∑ j, yStarComp j = 0`. -/
theorem exists_kkt_penaltyComponent_subgradients_slater {f : H → ℝ} {df : H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {ν Btilde γ : ℝ} {xTil xStar : H}
    (hm : 0 < m) (hf : ConvexOn ℝ univ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar)
    (hgap : f xTil + (h xTil).toReal - f xStar - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ) (hdf : HasFDerivAt f (innerSL ℝ (df xStar)) xStar)
    (hdg : ∀ j : Fin m, HasFDerivAt (g j) (innerSL ℝ (dg j xStar)) xStar) :
    ∃ lamStar : Fin m → ℝ,
      let vh := -df xStar - ∑ k : Fin m, lamStar k • dg k xStar
      let yStarComp : Fin m → H := fun j ↦ vh + ((m : ℝ) * lamStar j) • dg j xStar
      (∀ k : Fin m, 0 ≤ lamStar k) ∧ (∀ k : Fin m, lamStar k * g k xStar = 0) ∧
      (∑ k : Fin m, lamStar k ≤ Btilde / ν) ∧
      vh ∈ TauCeti.subdifferential (innerₗ H) h xStar ∧
      (∀ j : Fin m, yStarComp j ∈
        TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar) ∧
      (df xStar + (m : ℝ)⁻¹ • (∑ j : Fin m, yStarComp j) = 0) := by
  obtain ⟨lamStar, -, hlam_nn, hcompl, hlam_sum, hvh, -, -, -, hy_sub, -, hkkt_zero⟩ :=
    kkt_penaltyComponent_slater_core hm hf hh_prop hh_conv hg_conv hν hxTil_top hxTil_slater
      hxStar_feas hxStar_top hmin hgap hγ hdf hdg
  exact ⟨lamStar, hlam_nn, hcompl, hlam_sum, hvh, hy_sub, hkkt_zero⟩
/-- **KKT penalty-component subgradient decomposition and variance bounds (`\eqref{optgrad2}`,
`\eqref{phistarbound}`):** for `0 < m` and `(m : ℝ) * (Btilde / ν) ≤ γ` under Slater's condition
and Fréchet differentiability of `f` and `g j` at a constrained minimizer `xStar`, there exist
`vh ∈ ∂h(xStar)`, hinge weights `α : Fin m → ℝ` in `[0, 1]`, and component subgradients
`yStarComp : Fin m → H` satisfying the variational inequality, `yStarComp j ∈ ∂φ_j(xStar)`,
`(m : ℝ)⁻¹ • ∑ j, yStarComp j ∈ ∂φ(xStar)`, `df xStar + (m : ℝ)⁻¹ • ∑ j, yStarComp j = 0`, and
both PMF and uniform variance bounds. -/
theorem exists_kkt_penaltyComponent_subgradients {f : H → ℝ} {df : H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {ν Btilde γ : ℝ} {xTil xStar : H}
    (hm : 0 < m) (hf : ConvexOn ℝ univ f) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hν : 0 < ν) (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj f h) (feasibleSet g) xStar)
    (hgap : f xTil + (h xTil).toReal - f xStar - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ) (hdf : HasFDerivAt f (innerSL ℝ (df xStar)) xStar)
    (hdg : ∀ j : Fin m, HasFDerivAt (g j) (innerSL ℝ (dg j xStar)) xStar) :
    ∃ vh ∈ TauCeti.subdifferential (innerₗ H) h xStar, ∃ (α : Fin m → ℝ) (yStarComp : Fin m → H),
      (∀ x ∈ feasibleSet g, 0 ≤ ⟪df xStar + vh, x - xStar⟫_ℝ) ∧ (∀ j, α j ∈ Icc (0 : ℝ) 1) ∧
      (∀ j, yStarComp j = vh + (γ * α j) • dg j xStar) ∧
      (∀ j, yStarComp j ∈
        TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar) ∧
      ((m : ℝ)⁻¹ • (∑ j : Fin m, yStarComp j) ∈
        TauCeti.subdifferential (innerₗ H) (penaltyAvg h γ g) xStar) ∧
      (df xStar + (m : ℝ)⁻¹ • (∑ j : Fin m, yStarComp j) = 0) ∧
      (∀ q : PMF (Fin m),
        ∑ j : Fin m,
            (q j).toReal * ‖yStarComp j - ∑ k : Fin m, (q k).toReal • yStarComp k‖ ^ 2 ≤
          γ ^ 2 * ∑ j : Fin m, (q j).toReal * ‖dg j xStar‖ ^ 2) ∧
      ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - (m : ℝ)⁻¹ • ∑ k : Fin m, yStarComp k‖ ^ 2 ≤
        γ ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2)) := by
  obtain ⟨_, α, -, -, -, hvh, hvar, hα_mem, hy_eq, hy_sub, hy_avg_sub, hkkt_zero⟩ :=
    kkt_penaltyComponent_slater_core hm hf hh_prop hh_conv hg_conv hν hxTil_top hxTil_slater
      hxStar_feas hxStar_top hmin hgap hγ hdf hdg
  exact ⟨_, hvh, α, _, hvar, hα_mem, hy_eq, hy_sub, hy_avg_sub, hkkt_zero,
    kkt_penaltyComponent_pmf_variance_le hα_mem hy_eq,
    kkt_penaltyComponent_uniform_variance_le hm hα_mem hy_eq⟩

/-- Real subgradient inner-product bound for `h`: if `y ∈ ∂h(xStar)` and `h w ≠ ⊤`, then
`(h xStar).toReal - (h w).toReal ≤ ⟪y, xStar - w⟫_ℝ`. -/
theorem h_toReal_sub_le_inner {h : H → EReal} {xStar w y : H}
    (hy : y ∈ TauCeti.subdifferential (innerₗ H) h xStar) (hw : h w ≠ ⊤) :
    (h xStar).toReal - (h w).toReal ≤ ⟪y, xStar - w⟫_ℝ := by
  have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hy hw
  rw [innerₗ_apply_apply, show w - xStar = -(xStar - w) by abel, inner_neg_left,
    real_inner_comm y (xStar - w)] at hsub
  linarith
/-- Real subgradient inner-product bound for `penaltyComponent`: if
`y ∈ ∂(penaltyComponent h γ g j)(xStar)` and `h w ≠ ⊤`, then
`(penaltyComponent h γ g j xStar).toReal - (penaltyComponent h γ g j w).toReal ≤ ⟪y, xStar - w⟫_ℝ`.
-/
theorem penaltyComponent_toReal_sub_le_inner {h : H → EReal} {γ : ℝ} {g : Fin m → H → ℝ}
    {j : Fin m} {xStar w y : H}
    (hy : y ∈ TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar)
    (hw : h w ≠ ⊤) :
    (penaltyComponent h γ g j xStar).toReal - (penaltyComponent h γ g j w).toReal ≤
      ⟪y, xStar - w⟫_ℝ :=
  h_toReal_sub_le_inner hy (penaltyComponent_ne_top_iff.2 hw)
end FirstOrderOptimalityAndKKT

/-! ### Section 5: Hilbert Metric Projection and Linear Regularity -/

section HilbertProjectionDef
variable {H : Type*} [NormedAddCommGroup H]
/-- **Linear regularity:** for constraint family `g : Fin m → H → ℝ`, sampling
distribution `q : PMF (Fin m)`, and constant `r : ℝ`, the squared projection distance to the joint
feasible set `feasibleSet g` is controlled by the `q`-expected squared projection distance to the
individual constraint sets `constraintFeasibleSet g j`. -/
def HasLinearRegularity {m : ℕ} (g : Fin m → H → ℝ) (q : PMF (Fin m)) (r : ℝ) : Prop :=
  ∀ x : H, r * ‖x - Optimization.convexProj (feasibleSet g) x‖ ^ 2 ≤
    ∑ j : Fin m, (q j).toReal * ‖x - Optimization.convexProj (constraintFeasibleSet g j) x‖ ^ 2
/-- Defining condition for `HasLinearRegularity`. -/
theorem hasLinearRegularity_def {m : ℕ} (g : Fin m → H → ℝ) (q : PMF (Fin m)) (r : ℝ) :
    HasLinearRegularity g q r ↔
      ∀ x : H, r * ‖x - Optimization.convexProj (feasibleSet g) x‖ ^ 2 ≤
        ∑ j : Fin m,
          (q j).toReal * ‖x - Optimization.convexProj (constraintFeasibleSet g j) x‖ ^ 2 :=
  Iff.rfl
@[simp, grind =] theorem hasLinearRegularity_iff {m : ℕ} {g : Fin m → H → ℝ} {q : PMF (Fin m)}
    {r : ℝ} : HasLinearRegularity g q r ↔
      ∀ x : H, r * ‖x - Optimization.convexProj (feasibleSet g) x‖ ^ 2 ≤
        ∑ j : Fin m,
          (q j).toReal * ‖x - Optimization.convexProj (constraintFeasibleSet g j) x‖ ^ 2 :=
  Iff.rfl
end HilbertProjectionDef

section HilbertProjectionProperties
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
private lemma norm_sub_convexProj_sq_le {C : Set H} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) (x : H) {y : H} (hy : y ∈ C) :
    ‖x - Optimization.convexProj C x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  have hle := Optimization.norm_convexProj_sub_sq_add_norm_sq_le hC_ne hC_closed hC_conv x hy
  rw [norm_sub_rev x (Optimization.convexProj C x)]
  linarith [sq_nonneg ‖Optimization.convexProj C x - y‖]
private lemma norm_sub_convexProj_le {C : Set H} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) (x : H) {y : H} (hy : y ∈ C) :
    ‖x - Optimization.convexProj C x‖ ≤ ‖x - y‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
    (norm_sub_convexProj_sq_le hC_ne hC_conv hC_closed x hy)
/-- For any nonempty closed convex set `C ⊆ H`, `Metric.infDist x C` is attained by
`Optimization.convexProj`: `Metric.infDist x C = ‖x - Optimization.convexProj C x‖`. -/
theorem infDist_eq_norm_sub_convexProj {C : Set H} (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C)
    (hC_closed : IsClosed C) (x : H) :
    Metric.infDist x C = ‖x - Optimization.convexProj C x‖ :=
  le_antisymm
    (by simpa only [dist_eq_norm] using
      Metric.infDist_le_dist_of_mem (Optimization.convexProj_mem hC_ne hC_closed hC_conv x))
    ((Metric.le_infDist hC_ne).2 fun y hy ↦ by
      simpa only [dist_eq_norm] using norm_sub_convexProj_le hC_ne hC_conv hC_closed x hy)
/-- **Linear regularity bound against feasible constraint points (`\eqref{regbound}`):** if `g`
satisfies `HasLinearRegularity g q r` with convex continuous constraints `g j` and each `y j`
belongs to `constraintFeasibleSet g j`, then
`r * ‖x - Optimization.convexProj (feasibleSet g) x‖ ^ 2 ≤ ∑ j, (q j).toReal * ‖x - y j‖ ^ 2`.
-/
theorem HasLinearRegularity.mul_norm_sub_convexProj_sq_le {m : ℕ} {g : Fin m → H → ℝ}
    {q : PMF (Fin m)} {r : ℝ} (hreg : HasLinearRegularity g q r)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j)) (hg_cont : ∀ j : Fin m, Continuous (g j))
    (x : H) {y : Fin m → H} (hy : ∀ j : Fin m, y j ∈ constraintFeasibleSet g j) :
    r * ‖x - Optimization.convexProj (feasibleSet g) x‖ ^ 2 ≤
      ∑ j : Fin m, (q j).toReal * ‖x - y j‖ ^ 2 :=
  (hreg x).trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
    (norm_sub_convexProj_sq_le ⟨y j, hy j⟩ (convex_constraintFeasibleSet (hg_conv j))
      (isClosed_constraintFeasibleSet (hg_cont j)) x (hy j)) ENNReal.toReal_nonneg)
end HilbertProjectionProperties

end Papers.arxiv_2512_13017
