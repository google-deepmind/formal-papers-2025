module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "Clarke Differentials and the
   Envelope Theorem in Dynamic Programming", arXiv:2509.17103v4, https://arxiv.org/abs/2509.17103v4,
   DOI: https://doi.org/10.23952/cot.2027.1. Original paper copyright (c) 2025 Yuhki Hosoya,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17103.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ramsey–Cass–Koopmans Models, CRRA Utility, and Existence of Optimal Plans

Formalization of the Ramsey–Cass–Koopmans (RCK) reduced-form primitives, CRRA utility and
Cobb–Douglas / AK technologies (Section 3.1), existence and continuity of the value function and
policy correspondence (Proposition 8, Section 3.3, Appendix A.8), and the Section 3.3 verification
of concavity, interior optimality, and barrier conditions for Yuhki Hosoya, *Clarke Differentials
and the Envelope Theorem in Dynamic Programming* (`arXiv:2509.17103v4`, `sagara2.tex`).

## Main declarations

All declarations live inside `namespace Papers.arxiv_2509_17103`:

- RCK primitives: `rckStateSet`, `rckCorr`, `rckReward`, `rckProduction`.
- CRRA & Cobb–Douglas: `crraUtility`, `crraUtilityEReal`, `hasDerivAt_crraUtility`,
  `crraUtility_rra_ode`, `crraUtilityEReal_continuousOn`, `crraUtilityEReal_strictMonoOn`,
  `crraUtility_strictConcaveOn`, `cobbDouglas`, `akTech`,
  `cobbDouglas_rckProduction_prop7_hypotheses`.
- Proposition 8 & regularity: `rckCorr_upperHemicontinuousOn`, `rckCorr_lowerHemicontinuousOn`,
  `rck_exists_optimalPath`, `rck_valueFunction_continuousOn`,
  `rck_valueFunction_finite_of_gt_on_Ioc`, `rck_prop7`, `rck_policyCorr_nonempty_compact_uhc`,
  `rck_discountedUtility_not_continuousOn_log_cobbDouglas`.
- Concavity, interiority & barrier: `rck_valueFunction_concaveOn`,
  `rck_zero_notMem_policyCorr_of_bot`, `rck_prod_notMem_policyCorr_of_bot`,
  `rck_zero_notMem_policyCorr_of_inada`, `rck_prod_notMem_policyCorr_of_inada`, `rckBarrier`,
  `rckBarrier_nonpos_imp_mem`, `rck_interior_barrier_lt_zero`,
  `crra_log_cobbDouglas_prop7_witness`, `crra_sqrt_cobbDouglas_prop7_witness`.

## Source correspondence

- `sagara2.tex` (`arXiv:2509.17103`):
  - Section 3.1 (lines 269–303): RCK primitives, `crraUtilityEReal`, `crraUtility_rra_ode`,
    `cobbDouglas`, `akTech`.
  - Section 3.3 (`\label{prop7}`, lines 484–530; Appendix A.8, lines 700–755): `rck_prop7`,
    `rck_policyCorr_nonempty_compact_uhc`, `rck_valueFunction_concaveOn`, interior optimality,
    `rckBarrier`, `rck_interior_barrier_lt_zero`.

## Source notes

In `sagara2.tex` Appendix A.8 (lines 708–743), Step 2 of the proof of Proposition 8
(`\label{prop7}`)
asserts that the infinite-horizon discounted utility functional `U` is continuous on `Π^*` in the
product topology whenever `u : ℝ_+ → ℝ ∪ {-∞}` is continuous and increasing. When `u(0) = -∞` (such
as `u(c) = log c`), `U` is only upper semicontinuous on `Π^*`: if `(k^n)` follows a positive
interior stationary path `k^*` through period `n` and exhausts all output `k_{n+1}^n = F(k_n^*)` at
period `n`, then `k^n → k^*` coordinatewise while `U(k^n) = -∞` for every `n` and `U(k^*) > -∞`
(`rck_discountedUtility_not_continuousOn_log_cobbDouglas`). The statement of Proposition 8
remains completely valid: `U` is upper semicontinuous on `Π^*` (giving existence of an optimal
trajectory and upper semicontinuity of `V̄`), while lower semicontinuity of `V̄` holds directly by
perturbing only `k_0` when `u(0) = -∞` and by uniform geometric tail bounds when `u(0) > -∞`.
-/

@[expose] public section

namespace Papers.arxiv_2509_17103

noncomputable section

open Filter Set Topology
namespace DynamicProgramming
/-! ### Section 3.1: RCK Reduced-Form Primitives -/
section RCKPrimitives
/-- Open state space `W = ℝ_{++} = (0, ∞)` for the Ramsey–Cass–Koopmans (RCK) model. -/
def rckStateSet : Set ℝ := Set.Ioi (0 : ℝ)
/-- Definitional unfolding of `DynamicProgramming.rckStateSet`. -/
theorem rckStateSet_def : rckStateSet = Set.Ioi (0 : ℝ) := rfl
/-- The closure of `rckStateSet` in `ℝ` is `ℝ_+ = [0, ∞)`. -/
@[simp, grind =] theorem closure_rckStateSet : closure rckStateSet = Set.Ici (0 : ℝ) :=
  closure_Ioi (0 : ℝ)
/-- Feasible capital correspondence `Γ(k) = [0, F(k)]` in the RCK reduced-form model. -/
def rckCorr (F : ℝ → ℝ) (k : ℝ) : Set ℝ := Set.Icc 0 (F k)
/-- Definitional unfolding of `DynamicProgramming.rckCorr`. -/
theorem rckCorr_def (F : ℝ → ℝ) (k : ℝ) : rckCorr F k = Set.Icc 0 (F k) := rfl
@[simp, grind =] theorem mem_rckCorr_iff {F : ℝ → ℝ} {k k' : ℝ} :
    k' ∈ rckCorr F k ↔ 0 ≤ k' ∧ k' ≤ F k := Iff.rfl
/-- Reduced-form single-period reward `w(k, k') = u(F(k) - k')` for the RCK model. -/
def rckReward (u : ℝ → EReal) (F : ℝ → ℝ) : ℝ × ℝ → EReal := fun p ↦ u (F p.1 - p.2)
/-- Definitional unfolding of `DynamicProgramming.rckReward`. -/
theorem rckReward_def (u : ℝ → EReal) (F : ℝ → ℝ) : rckReward u F = fun p ↦ u (F p.1 - p.2) := rfl
@[simp, grind =] theorem rckReward_apply (u : ℝ → EReal) (F : ℝ → ℝ) (p : ℝ × ℝ) :
    rckReward u F p = u (F p.1 - p.2) := rfl
/-- Gross output `F(k) = f(k) + (1 - d) * k` from production `f` and depreciation rate `d`. -/
def rckProduction (f : ℝ → ℝ) (d : ℝ) (k : ℝ) : ℝ := f k + (1 - d) * k
/-- Definitional unfolding of `DynamicProgramming.rckProduction`. -/
theorem rckProduction_def (f : ℝ → ℝ) (d : ℝ) (k : ℝ) :
    rckProduction f d k = f k + (1 - d) * k := rfl
@[simp, grind =] theorem rckProduction_apply (f : ℝ → ℝ) (d : ℝ) (k : ℝ) :
    rckProduction f d k = f k + (1 - d) * k := rfl
/-- Characterization of feasible trajectories in the RCK model starting from `k ≥ 0`. -/
theorem mem_feasiblePaths_rck_iff {F : ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k) {π : ℕ → ℝ} :
    π ∈ feasiblePaths rckStateSet (rckCorr F) k ↔
      π 0 = k ∧ ∀ t, 0 ≤ π (t + 1) ∧ π (t + 1) ≤ F (π t) := by
  rw [mem_feasiblePaths_iff, closure_rckStateSet]
  refine ⟨fun ⟨h0, _, hstep⟩ ↦ ⟨h0, hstep⟩, fun ⟨h0, hstep⟩ ↦ ⟨h0, ?_, hstep⟩⟩
  rintro (_ | t); · simpa [h0] using hk
  · exact (hstep t).1
end RCKPrimitives
/-! ### Section 3.1: CRRA Utility and Production Technologies -/
section CRRAAndTechnologies
/-- Constant relative risk aversion (CRRA) real-valued utility function
`u_θ(c) = log c` if `θ = 1`, and `(c ^ (1 - θ) - 1) / (1 - θ)` if `θ ≠ 1`. -/
noncomputable def crraUtility (θ : ℝ) (c : ℝ) : ℝ :=
  if θ = 1 then Real.log c else (c ^ (1 - θ) - 1) / (1 - θ)
/-- Definitional unfolding of `DynamicProgramming.crraUtility`. -/
theorem crraUtility_def (θ c : ℝ) :
    crraUtility θ c = if θ = 1 then Real.log c else (c ^ (1 - θ) - 1) / (1 - θ) := rfl
@[simp, grind =] theorem crraUtility_one (c : ℝ) : crraUtility 1 c = Real.log c := by
  simp [crraUtility]
theorem crraUtility_of_ne_one {θ : ℝ} (hθ : θ ≠ 1) (c : ℝ) :
    crraUtility θ c = (c ^ (1 - θ) - 1) / (1 - θ) := ite_eq_right fun h ↦ absurd h hθ
/-- Normalization value `crraUtility θ 1 = 0` for every `θ : ℝ`. -/
@[simp] theorem crraUtility_one_val (θ : ℝ) : crraUtility θ 1 = 0 := by
  by_cases hθ : θ = 1 <;> simp [crraUtility, hθ]
/-- Extended-real CRRA utility `crraUtilityEReal θ : ℝ → EReal` taking value `⊥` at `c ≤ 0` when
`θ ≥ 1`, `-1 / (1 - θ)` at `c ≤ 0` when `θ < 1`, and `(crraUtility θ c : EReal)` for `c > 0`. -/
noncomputable def crraUtilityEReal (θ : ℝ) (c : ℝ) : EReal :=
  if c ≤ 0 then (if 1 ≤ θ then ⊥ else ((-1 / (1 - θ) : ℝ) : EReal)) else (crraUtility θ c : EReal)
/-- Definitional unfolding of `DynamicProgramming.crraUtilityEReal`. -/
theorem crraUtilityEReal_def (θ c : ℝ) : crraUtilityEReal θ c =
    if c ≤ 0 then (if 1 ≤ θ then ⊥ else ((-1 / (1 - θ) : ℝ) : EReal))
    else (crraUtility θ c : EReal) := rfl
@[simp, grind =] theorem crraUtilityEReal_of_pos (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    crraUtilityEReal θ c = (crraUtility θ c : EReal) := ite_eq_right fun h ↦ absurd h (not_le.2 hc)
@[simp] theorem crraUtilityEReal_of_nonpos_of_one_le {θ c : ℝ} (hc : c ≤ 0) (hθ : 1 ≤ θ) :
    crraUtilityEReal θ c = ⊥ := by simp [crraUtilityEReal, hc, hθ]
@[simp] theorem crraUtilityEReal_of_nonpos_of_lt_one {θ c : ℝ} (hc : c ≤ 0) (hθ : θ < 1) :
    crraUtilityEReal θ c = ((-1 / (1 - θ) : ℝ) : EReal) := by
  simp [crraUtilityEReal, hc, not_le.2 hθ]
/-- `crraUtilityEReal θ c` never attains `+∞` (`⊤`). -/
theorem crraUtilityEReal_ne_top (θ c : ℝ) : crraUtilityEReal θ c ≠ ⊤ := by
  rw [crraUtilityEReal_def]; split_ifs <;> simp
/-- First derivative of `crraUtility θ` at `c > 0`: `HasDerivAt (crraUtility θ) (c ^ (-θ)) c`. -/
theorem hasDerivAt_crraUtility (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (crraUtility θ) (c ^ (-θ)) c := by
  by_cases hθ : θ = 1
  · subst hθ; rw [show crraUtility 1 = Real.log from funext crraUtility_one, Real.rpow_neg_one]
    exact Real.hasDerivAt_log hc.ne'
  · have hsub := ((Real.hasDerivAt_rpow_const (x := c) (p := 1 - θ) (.inl hc.ne')).sub_const
      1).div_const (1 - θ)
    have hval : ((1 - θ) * c ^ (1 - θ - 1)) / (1 - θ) = c ^ (-θ) := by
      rw [mul_div_cancel_left₀ _ (sub_ne_zero.2 (Ne.symm hθ))]; congr 1; ring
    rw [hval] at hsub; rwa [show crraUtility θ = fun x ↦ (x ^ (1 - θ) - 1) / (1 - θ) from
      funext (crraUtility_of_ne_one hθ)]
/-- Derivative formula `deriv (crraUtility θ) c = c ^ (-θ)` for `c > 0`. -/
theorem deriv_crraUtility_eq (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    deriv (crraUtility θ) c = c ^ (-θ) := (hasDerivAt_crraUtility θ hc).deriv
/-- Normalization `deriv (crraUtility θ) 1 = 1` for every `θ : ℝ`. -/
@[simp]
theorem deriv_crraUtility_one (θ : ℝ) : deriv (crraUtility θ) 1 = 1 := by
  rw [deriv_crraUtility_eq θ zero_lt_one, Real.one_rpow]
/-- Second-derivative formula `HasDerivAt (deriv (crraUtility θ)) (-θ * c ^ (-θ - 1)) c`. -/
theorem hasDerivAt_deriv_crraUtility (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    HasDerivAt (deriv (crraUtility θ)) (-θ * c ^ (-θ - 1)) c := by
  refine (Real.hasDerivAt_rpow_const (.inl hc.ne')).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hc] with x hx; exact deriv_crraUtility_eq θ hx
/-- Relative risk aversion differential equation `-(c * u''(c)) / u'(c) = θ` on `(0, ∞)`. -/
theorem crraUtility_rra_ode (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    -(c * deriv (deriv (crraUtility θ)) c) / deriv (crraUtility θ) c = θ := by
  have hpow : c ^ (-θ - 1) = c ^ (-θ) * c⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add hc, Real.rpow_neg_one]
  rw [deriv_crraUtility_eq θ hc, (hasDerivAt_deriv_crraUtility θ hc).deriv, hpow]
  field_simp [hc.ne', (Real.rpow_pos_of_pos hc (-θ)).ne']
private lemma tendsto_rpow_neg_nhdsGT_zero {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ (-p)) (𝓝[>] 0) atTop := by
  have hpos : Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by
      have h0 : ContinuousAt (fun x : ℝ ↦ x ^ p) 0 := continuousAt_id.rpow_const (.inr hp.le)
      exact (by simpa [Real.zero_rpow hp.ne'] using h0.tendsto :
        Tendsto (fun x : ℝ ↦ x ^ p) (𝓝 0) (𝓝 0)).mono_left nhdsWithin_le_nhds, by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with x hx
    exact Real.rpow_pos_of_pos hx p⟩; refine (tendsto_inv_nhdsGT_zero.comp hpos).congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with x hx
  dsimp only [Function.comp_def]; rw [← Real.rpow_neg hx.le]

private lemma crraUtility_continuousOn_Ici_of_lt_one {θ : ℝ} (hθ₁ : θ < 1) :
    ContinuousOn (crraUtility θ) (Set.Ici 0) := by
  rw [show crraUtility θ = fun t ↦ (t ^ (1 - θ) - 1) / (1 - θ) from
    funext (crraUtility_of_ne_one hθ₁.ne)]
  exact (((continuous_id.rpow_const fun _ ↦ .inr (sub_pos.2 hθ₁).le).sub continuous_const).div_const
    (1 - θ)).continuousOn

/-- Continuity of `crraUtilityEReal θ` on `ℝ_+ = [0, ∞)` for every `θ > 0`. -/
theorem crraUtilityEReal_continuousOn {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (crraUtilityEReal θ) (Set.Ici 0) := by
  intro c hc; rcases eq_or_lt_of_le (Set.mem_Ici.1 hc) with rfl | hc_pos
  · rw [← Set.Ioi_union_left, Set.union_singleton, continuousWithinAt_insert_self]
    have hgt : Tendsto (fun x : ℝ ↦ (crraUtility θ x : EReal)) (𝓝[>] 0)
        (𝓝 (crraUtilityEReal θ 0)) := by
      rcases lt_trichotomy θ 1 with hlt | rfl | hgt_one
      · rw [crraUtilityEReal_of_nonpos_of_lt_one le_rfl hlt]
        have hval0 : crraUtility θ 0 = -1 / (1 - θ) := by
          rw [crraUtility_of_ne_one hlt.ne, Real.zero_rpow (sub_pos.2 hlt).ne']; ring
        exact (continuous_coe_real_ereal.tendsto _).comp (hval0 ▸
          ((crraUtility_continuousOn_Ici_of_lt_one hlt) 0 Set.self_mem_Ici).mono_left
            (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self))
      · rw [crraUtilityEReal_of_nonpos_of_one_le le_rfl le_rfl]
        have hfun : (fun x : ℝ ↦ (crraUtility 1 x : EReal)) = fun x ↦ (Real.log x : EReal) := by
          ext x; simp
        rw [hfun]; exact EReal.tendsto_coe_atBot.comp Real.tendsto_log_nhdsGT_zero
      · rw [crraUtilityEReal_of_nonpos_of_one_le le_rfl hgt_one.le, show crraUtility θ =
            fun x ↦ (x ^ (1 - θ) - 1) / (1 - θ) from funext (crraUtility_of_ne_one hgt_one.ne')]
        have hpow_inv : Tendsto (fun x : ℝ ↦ x ^ (1 - θ)) (𝓝[>] 0) atTop := by
          simpa [neg_sub] using tendsto_rpow_neg_nhdsGT_zero (sub_pos.2 hgt_one)
        have hsub : Tendsto (fun x : ℝ ↦ x ^ (1 - θ) - 1) (𝓝[>] 0) atTop := by
          simpa [sub_eq_add_neg] using
            (tendsto_atTop_add_const_right (𝓝[>] (0 : ℝ)) (-1 : ℝ) hpow_inv)
        have hu_bot : Tendsto (fun x : ℝ ↦ (x ^ (1 - θ) - 1) / (1 - θ)) (𝓝[>] 0) atBot := by
          simpa [div_eq_mul_inv] using hsub.atTop_mul_const_of_neg (inv_neg''.2 (sub_neg.2 hgt_one))
        exact EReal.tendsto_coe_atBot.comp hu_bot
    refine hgt.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with x hx
    exact (crraUtilityEReal_of_pos θ hx).symm
  · rw [ContinuousWithinAt, crraUtilityEReal_of_pos θ hc_pos]
    refine (((continuous_coe_real_ereal.tendsto _).comp
      (hasDerivAt_crraUtility θ hc_pos).continuousAt.tendsto).congr' ?_).mono_left
      nhdsWithin_le_nhds
    filter_upwards [Ioi_mem_nhds hc_pos] with x hx; exact (crraUtilityEReal_of_pos θ hx).symm

/-- Strict monotonicity of `crraUtilityEReal θ` on `ℝ_+ = [0, ∞)` for every `θ : ℝ`. -/
theorem crraUtilityEReal_strictMonoOn (θ : ℝ) : StrictMonoOn (crraUtilityEReal θ) (Set.Ici 0) := by
  have hmono_Ioi : StrictMonoOn (crraUtility θ) (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
      (fun _ hx ↦ (hasDerivAt_crraUtility θ hx).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ioi] at hx; rw [deriv_crraUtility_eq θ hx]; exact Real.rpow_pos_of_pos hx (-θ)
  intro x hx y hy hxy; rcases eq_or_lt_of_le (Set.mem_Ici.1 hx) with rfl | hx_pos
  · rw [crraUtilityEReal_of_pos θ hxy]
    by_cases hθ : 1 ≤ θ
    · rw [crraUtilityEReal_of_nonpos_of_one_le le_rfl hθ]; exact EReal.bot_lt_coe _
    · have hlt1 : θ < 1 := not_le.1 hθ
      rw [crraUtilityEReal_of_nonpos_of_lt_one le_rfl hlt1, EReal.coe_lt_coe_iff]
      have h0 : crraUtility θ 0 = -1 / (1 - θ) := by
        rw [crraUtility_of_ne_one hlt1.ne, Real.zero_rpow (sub_pos.2 hlt1).ne']; ring
      rw [← h0]; exact (strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ))
        (crraUtility_continuousOn_Ici_of_lt_one hlt1) fun z hz ↦ by
          rw [interior_Ici] at hz; rw [deriv_crraUtility_eq θ hz]
          exact Real.rpow_pos_of_pos hz (-θ)) Set.self_mem_Ici (Set.mem_Ici.2 hxy.le) hxy
  · rw [crraUtilityEReal_of_pos θ hx_pos, crraUtilityEReal_of_pos θ (hx_pos.trans hxy),
      EReal.coe_lt_coe_iff]; exact hmono_Ioi hx_pos (hx_pos.trans hxy) hxy

/-- Strict concavity of `crraUtility θ` on `(0, ∞)` for every `θ > 0`. -/
theorem crraUtility_strictConcaveOn {θ : ℝ} (hθ : 0 < θ) :
    StrictConcaveOn ℝ (Set.Ioi 0) (crraUtility θ) :=
  strictConcaveOn_of_deriv2_neg (convex_Ioi (0 : ℝ))
    (fun _ hx ↦ (hasDerivAt_crraUtility θ hx).continuousAt.continuousWithinAt) fun c hc ↦ by
      rw [interior_Ioi] at hc; change deriv (deriv (crraUtility θ)) c < 0
      rw [(hasDerivAt_deriv_crraUtility θ hc).deriv]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hθ) (Real.rpow_pos_of_pos hc _)

/-- When `0 < θ < 1`, `crraUtility θ` is strictly concave on all of `ℝ_+ = [0, ∞)`. -/
theorem crraUtility_strictConcaveOn_Ici {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    StrictConcaveOn ℝ (Set.Ici 0) (crraUtility θ) :=
  strictConcaveOn_of_deriv2_neg (convex_Ici (0 : ℝ))
    (crraUtility_continuousOn_Ici_of_lt_one hθ₁) fun c hc ↦ by
      rw [interior_Ici] at hc; change deriv (deriv (crraUtility θ)) c < 0
      rw [(hasDerivAt_deriv_crraUtility θ hc).deriv]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.2 hθ₀) (Real.rpow_pos_of_pos hc _)

/-- Extended-real concavity of `crraUtilityEReal θ` on `ℝ_+ = [0, ∞)` for every `θ > 0`. -/
theorem crraUtilityEReal_concave {θ : ℝ} (hθ : 0 < θ) :
    ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * crraUtilityEReal θ c₁ + (b : EReal) * crraUtilityEReal θ c₂ ≤
        crraUtilityEReal θ (a * c₁ + b * c₂) := fun c₁ hc₁ c₂ hc₂ a b ha hb hab ↦ by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  by_cases hθ1 : 1 ≤ θ
  · rcases eq_or_lt_of_le (Set.mem_Ici.1 hc₁) with rfl | hc₁_pos
    · rw [crraUtilityEReal_of_nonpos_of_one_le le_rfl hθ1,
        EReal.mul_bot_of_pos (EReal.coe_pos.2 ha_pos), EReal.bot_add]; exact bot_le
    rcases eq_or_lt_of_le (Set.mem_Ici.1 hc₂) with rfl | hc₂_pos
    · rw [crraUtilityEReal_of_nonpos_of_one_le le_rfl hθ1,
        EReal.mul_bot_of_pos (EReal.coe_pos.2 hb_pos), EReal.add_bot]; exact bot_le
    rw [crraUtilityEReal_of_pos θ hc₁_pos, crraUtilityEReal_of_pos θ hc₂_pos,
      crraUtilityEReal_of_pos θ (by nlinarith), ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    exact (crraUtility_strictConcaveOn hθ).concaveOn.2 hc₁_pos hc₂_pos ha hb hab
  · have hθ_lt : θ < 1 := not_le.1 hθ1
    have hcoe_eq : ∀ c ∈ Set.Ici (0 : ℝ), crraUtilityEReal θ c = (crraUtility θ c : EReal) :=
      fun c hc ↦ by
        rcases eq_or_lt_of_le (Set.mem_Ici.1 hc) with rfl | hc_pos
        · rw [crraUtilityEReal_of_nonpos_of_lt_one le_rfl hθ_lt,
            crraUtility_of_ne_one hθ_lt.ne, Real.zero_rpow (sub_pos.2 hθ_lt).ne']; simp [zero_sub]
        · exact crraUtilityEReal_of_pos θ hc_pos
    rw [hcoe_eq c₁ hc₁, hcoe_eq c₂ hc₂,
      hcoe_eq _ (Set.mem_Ici.2 (by nlinarith [Set.mem_Ici.1 hc₁, Set.mem_Ici.1 hc₂])),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact (crraUtility_strictConcaveOn_Ici hθ hθ_lt).concaveOn.2 hc₁ hc₂ ha hb hab

/-- Cobb–Douglas production technology `f(k) = k ^ a`. -/
noncomputable def cobbDouglas (a : ℝ) (k : ℝ) : ℝ := k ^ a
/-- Definitional unfolding of `DynamicProgramming.cobbDouglas`. -/
theorem cobbDouglas_def (a k : ℝ) : cobbDouglas a k = k ^ a := rfl
@[simp, grind =] theorem cobbDouglas_apply (a k : ℝ) : cobbDouglas a k = k ^ a := rfl
/-- AK linear production technology `f(k) = A * k`. -/
def akTech (A : ℝ) (k : ℝ) : ℝ := A * k
/-- Definitional unfolding of `DynamicProgramming.akTech`. -/
theorem akTech_def (A k : ℝ) : akTech A k = A * k := rfl
@[simp, grind =] theorem akTech_apply (A k : ℝ) : akTech A k = A * k := rfl

/-- Verification of all Proposition 8 and concavity hypotheses for the Cobb–Douglas technology
`F(k) = k ^ a + (1 - d) * k` with `0 < a < 1` and `0 < d ≤ 1`. -/
theorem cobbDouglas_rckProduction_prop7_hypotheses {a d : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hd₀ : 0 < d) (hd₁ : d ≤ 1) :
    ContinuousOn (rckProduction (cobbDouglas a) d) (Set.Ici 0) ∧
      MonotoneOn (rckProduction (cobbDouglas a) d) (Set.Ici 0) ∧
      rckProduction (cobbDouglas a) d 0 = 0 ∧
      Tendsto (fun k : ℝ ↦ rckProduction (cobbDouglas a) d k / k) atTop (𝓝 (1 - d)) ∧
      Filter.limsup (fun k : ℝ ↦ ((rckProduction (cobbDouglas a) d k / k : ℝ) : EReal)) atTop <
        1 ∧
      (∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < rckProduction (cobbDouglas a) d k) ∧
      ConcaveOn ℝ (Set.Ici 0) (rckProduction (cobbDouglas a) d) := by
  have hcd_cont : ContinuousOn (cobbDouglas a) (Set.Ici 0) :=
    (continuous_id.rpow_const fun _ ↦ .inr ha₀.le).continuousOn
  have htend : Tendsto (fun k : ℝ ↦ rckProduction (cobbDouglas a) d k / k) atTop (𝓝 (1 - d)) := by
    have hadd := (show Tendsto (fun k : ℝ ↦ k ^ (a - 1)) atTop (𝓝 0) by
      simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.2 ha₁)).add
      (tendsto_const_nhds (x := 1 - d))
    rw [zero_add] at hadd
    refine hadd.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun k hk ↦ ?_)
    simp only [rckProduction_apply, cobbDouglas_apply]
    have hdiv : k ^ a / k = k ^ (a - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add hk, Real.rpow_neg_one, div_eq_mul_inv]
    rw [← hdiv]; field_simp [hk.ne']
  refine ⟨hcd_cont.add (continuous_const.mul continuous_id).continuousOn,
    fun _ hx _ _ hxy ↦ add_le_add (Real.rpow_le_rpow hx hxy ha₀.le)
      (mul_le_mul_of_nonneg_left hxy (sub_nonneg.2 hd₁)),
    by simp [rckProduction, cobbDouglas, Real.zero_rpow ha₀.ne'], htend, ?_, ?_, ?_⟩
  · have htendE : Tendsto (fun k : ℝ ↦ ((rckProduction (cobbDouglas a) d k / k : ℝ) : EReal)) atTop
        (𝓝 ((1 - d : ℝ) : EReal)) := (continuous_coe_real_ereal.tendsto _).comp htend
    rw [htendE.limsup_eq, show (1 : EReal) = ((1 : ℝ) : EReal) by rfl, EReal.coe_lt_coe_iff]
    linarith
  · let εStar : ℝ := (1 / (2 * d)) ^ (1 / (1 - a))
    have h1a : 0 < 1 - a := sub_pos.2 ha₁
    refine ⟨εStar, Real.rpow_pos_of_pos (by positivity) _, fun k ⟨hk₀, hkε⟩ ↦ ?_⟩
    have hε_pow : εStar ^ (1 - a) = 1 / (2 * d) := by
      dsimp [εStar]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1a.ne', Real.rpow_one]
    have hpow_lt : k ^ (1 - a) < 1 / d :=
      (Real.rpow_le_rpow hk₀.le hkε h1a.le).trans_lt (hε_pow ▸ by
        rw [div_lt_div_iff₀ (by positivity) hd₀]; linarith)
    have hmul : d * k < k ^ a := by
      have hka_pos : 0 < k ^ a := Real.rpow_pos_of_pos hk₀ a
      have hk_split : k ^ a * k ^ (1 - a) = k := by
        rw [← Real.rpow_add hk₀, add_sub_cancel, Real.rpow_one]
      calc d * k = d * (k ^ a * k ^ (1 - a)) := by rw [hk_split]
        _ < d * (k ^ a * (1 / d)) := by gcongr
        _ = k ^ a := by field_simp [hd₀.ne']
    simp only [rckProduction_apply, cobbDouglas_apply]; linarith
  · refine (strictConcaveOn_of_deriv2_neg (convex_Ici (0 : ℝ)) hcd_cont fun k hk ↦ ?_).concaveOn.add
      ⟨convex_Ici (0 : ℝ), fun _ _ _ _ _ _ _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
    rw [interior_Ici] at hk
    have hd1 : deriv (cobbDouglas a) =ᶠ[𝓝 k] fun x ↦ a * x ^ (a - 1) := by
      filter_upwards [Ioi_mem_nhds hk] with x hx
      exact (Real.hasDerivAt_rpow_const (.inl hx.ne')).deriv
    change deriv (deriv (cobbDouglas a)) k < 0
    rw [(((Real.hasDerivAt_rpow_const (.inl hk.ne')).const_mul a).congr_of_eventuallyEq hd1).deriv]
    exact mul_neg_of_pos_of_neg ha₀ (mul_neg_of_neg_of_pos (sub_neg.2 ha₁)
      (Real.rpow_pos_of_pos hk _))

end CRRAAndTechnologies

/-! ### Section 3.3 & Appendix A.8: Proposition 8 — Existence and Value Continuity -/

section Prop7

/-- Upper hemicontinuity of `rckCorr F` on `[0, ∞)` when `F` is continuous and nonnegative on
`[0, ∞)`. -/
theorem rckCorr_upperHemicontinuousOn {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Ici 0))
    (hF_nonneg : ∀ k ≥ 0, 0 ≤ F k) : UpperHemicontinuousOn (rckCorr F) (Set.Ici 0) := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]; intro x hx U hUo hΓU
  obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUo (F x) (hΓU ⟨hF_nonneg x hx, le_rfl⟩)
  filter_upwards [(hF_cont x hx) (Metric.ball_mem_nhds (F x) hδpos), self_mem_nhdsWithin]
    with x' hx' _ y hy
  by_cases hyx : y ≤ F x; · exact hΓU ⟨hy.1, hyx⟩
  · refine hball (Metric.mem_ball.2 ?_)
    have hlt : |F x' - F x| < δ := by simpa [Real.dist_eq] using hx'
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(abs_lt.mp hlt).2, hy.2]

/-- Lower hemicontinuity of `rckCorr F` on `[0, ∞)` when `F` is continuous and nonnegative on
`[0, ∞)`. -/
theorem rckCorr_lowerHemicontinuousOn {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Ici 0))
    (hF_nonneg : ∀ k ≥ 0, 0 ≤ F k) : LowerHemicontinuousOn (rckCorr F) (Set.Ici 0) := by
  rw [lowerHemicontinuousOn_iff]; intro x hx; rw [lowerHemicontinuousWithinAt_iff]
  intro U hUo ⟨y, hyΓ, hyU⟩; obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hUo y hyU
  filter_upwards [(hF_cont x hx) (Metric.ball_mem_nhds (F x) hδpos), self_mem_nhdsWithin]
    with x' hx' hx'S
  refine ⟨min y (F x'), ⟨le_min hyΓ.1 (hF_nonneg x' hx'S), min_le_right _ _⟩,
    hball (Metric.mem_ball.2 ?_)⟩
  rw [Real.dist_eq]; rcases le_total y (F x') with hle | hle
  · rw [min_eq_left hle, sub_self, abs_zero]; exact hδpos
  · have hlt : |F x' - F x| < δ := by simpa [Real.dist_eq] using hx'
    rw [min_eq_right hle, abs_lt]; constructor <;> linarith [(abs_lt.mp hlt).1, hyΓ.2]

/-- From `limsup_{k → ∞} F(k) / k < 1`, there exists `KStar > 0` such that `F k ≤ k` for all
`k ≥ KStar`. -/
theorem exists_bound_of_limsup_div_lt_one {F : ℝ → ℝ}
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1) :
    ∃ KStar > (0 : ℝ), ∀ k ≥ KStar, F k ≤ k := by
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.1 (Filter.eventually_lt_of_limsup_lt hF_limsup)
  refine ⟨max K₀ 1, by positivity, fun k hk ↦ ?_⟩
  have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right K₀ 1) hk)
  exact ((div_lt_one hk_pos).1 (EReal.coe_lt_coe_iff.1
    (hK₀ k (le_trans (le_max_left K₀ 1) hk)))).le

private lemma rck_nonneg_of_mono_zero {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) {k : ℝ} (hk : 0 ≤ k) : 0 ≤ F k := by
  rw [← hF_zero]; exact hF_mono Set.self_mem_Ici (Set.mem_Ici.2 hk) hk

private lemma rck_nonempty_feasiblePaths {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0) {k : ℝ} (hk : 0 ≤ k) :
    (feasiblePaths rckStateSet (rckCorr F) k).Nonempty := nonempty_feasiblePaths
  (fun _ hz ↦ by rw [closure_rckStateSet] at hz ⊢; exact fun _ hy ↦ hy.1)
  (fun z hz ↦ by rw [closure_rckStateSet] at hz
                 exact ⟨0, le_rfl, rck_nonneg_of_mono_zero hF_mono hF_zero hz⟩)
  (by rw [closure_rckStateSet]; exact hk)

private lemma rck_feasiblePaths_subset_box {F : ℝ → ℝ} {KStar : ℝ}
    (hF_mono : MonotoneOn F (Set.Ici 0)) (hKStar : ∀ k ≥ KStar, F k ≤ k)
    {k : ℝ} (hk₀ : 0 ≤ k) (hkK : k ≤ KStar) {π : ℕ → ℝ}
    (hπ : π ∈ feasiblePaths rckStateSet (rckCorr F) k) (t : ℕ) : π t ∈ Set.Icc 0 KStar := by
  have hmem := (mem_feasiblePaths_rck_iff hk₀).1 hπ; induction t with
  | zero => simpa [hmem.1] using And.intro hk₀ hkK
  | succ t ih => exact ⟨(hmem.2 t).1, (hmem.2 t).2.trans
      ((hF_mono ih.1 (le_trans ih.1 ih.2) ih.2).trans (hKStar KStar le_rfl))⟩

private def rckFeasibleBox (F : ℝ → ℝ) (KStar : ℝ) : Set (ℕ → ℝ) :=
  {π : ℕ → ℝ | ∀ t, π t ∈ Set.Icc 0 KStar ∧ π (t + 1) ∈ rckCorr F (π t)}

private lemma isCompact_rckFeasibleBox {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Ici 0))
    (KStar : ℝ) : IsCompact (rckFeasibleBox F KStar) := by
  let F' : ℝ → ℝ := fun x ↦ F (max 0 x)
  have hF'_cont : Continuous F' :=
    hF_cont.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _
  have heq : rckFeasibleBox F KStar = (Set.univ.pi fun _ : ℕ ↦ Set.Icc 0 KStar) ∩
      ⋂ t : ℕ, {π : ℕ → ℝ | 0 ≤ π (t + 1) ∧ π (t + 1) ≤ F' (π t)} := by
    ext π; simp only [rckFeasibleBox, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_univ_pi,
      Set.mem_iInter, mem_rckCorr_iff]
    refine ⟨fun h ↦ ⟨fun t ↦ (h t).1, fun t ↦ ?_⟩, fun ⟨h1, h2⟩ t ↦ ⟨h1 t, ?_⟩⟩
    · simpa [F', max_eq_right (h t).1.1] using (h t).2
    · simpa [F', max_eq_right (h1 t).1] using h2 t
  rw [heq]; exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right (isClosed_iInter fun t ↦
    (isClosed_le continuous_const (continuous_apply (t + 1))).inter
      (isClosed_le (continuous_apply (t + 1)) (hF'_cont.comp (continuous_apply t))))

/-- Compactness of the set of feasible trajectories `feasiblePaths rckStateSet (rckCorr F) k` in
the product topology on `ℕ → ℝ`. -/
theorem rck_feasiblePaths_isCompact {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Ici 0))
    (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    {k : ℝ} (hk : 0 ≤ k) : IsCompact (feasiblePaths rckStateSet (rckCorr F) k) := by
  obtain ⟨K₀, _, hK₀⟩ := exists_bound_of_limsup_div_lt_one hF_limsup; let KStar : ℝ := max K₀ k
  have hKStar : ∀ z ≥ KStar, F z ≤ z := fun z hz ↦ hK₀ z (le_trans (le_max_left K₀ k) hz)
  have heq : feasiblePaths rckStateSet (rckCorr F) k =
      rckFeasibleBox F KStar ∩ {π : ℕ → ℝ | π 0 = k} := by
    ext π; rw [Set.mem_inter_iff, mem_feasiblePaths_rck_iff hk]
    refine ⟨fun ⟨h0, hstep⟩ ↦ ⟨fun t ↦ ?_, h0⟩, fun ⟨hbox, h0⟩ ↦ ⟨h0, fun t ↦ (hbox t).2⟩⟩
    exact ⟨rck_feasiblePaths_subset_box hF_mono hKStar hk (le_max_right K₀ k)
      ((mem_feasiblePaths_rck_iff hk).2 ⟨h0, hstep⟩) t, hstep t⟩
  rw [heq]; exact (isCompact_rckFeasibleBox hF_cont KStar).inter_right
    (isClosed_eq (continuous_apply 0) continuous_const)

private lemma rck_feasiblePaths_uhc {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Set.Ici 0))
    (hF_mono : MonotoneOn F (Set.Ici 0)) {KStar : ℝ} (hKStar : ∀ k ≥ KStar, F k ≤ k) :
    UpperHemicontinuousOn (feasiblePaths rckStateSet (rckCorr F)) (Set.Icc 0 KStar) := by
  rw [upperHemicontinuousOn_iff_forall_isOpen]; intro k hk U hUo hΓU
  let K_box := rckFeasibleBox F KStar
  have hK_cpt : IsCompact K_box := isCompact_rckFeasibleBox hF_cont KStar
  let G_rel : Set (ℝ × (ℕ → ℝ)) := (Set.Icc 0 KStar ×ˢ K_box) ∩ {p | p.2 0 = p.1}
  have hG_closed : IsClosed G_rel := (isClosed_Icc.prod hK_cpt.isClosed).inter
    (isClosed_eq ((continuous_apply 0).comp continuous_snd) continuous_fst)
  have hsub : ({k} : Set ℝ) ×ˢ (K_box \ U) ⊆ G_relᶜ := by
    rintro ⟨k', π⟩ ⟨hk', hπ⟩ hp; rcases Set.mem_singleton_iff.1 hk' with rfl
    exact hπ.2 (hΓU ((mem_feasiblePaths_rck_iff hk.1).2 ⟨hp.2, fun t ↦ (hp.1.2 t).2⟩))
  obtain ⟨W, V, hWo, _, hkW, hCV, hWV⟩ :=
    generalized_tube_lemma isCompact_singleton (hK_cpt.diff hUo) hG_closed.isOpen_compl hsub
  filter_upwards [nhdsWithin_le_nhds (hWo.mem_nhds (hkW (Set.mem_singleton k))),
    self_mem_nhdsWithin] with k' hk'W hk'S π hπ
  have hπ_box : π ∈ K_box := fun t ↦
    ⟨rck_feasiblePaths_subset_box hF_mono hKStar hk'S.1 hk'S.2 hπ t,
      ((mem_feasiblePaths_rck_iff hk'S.1).1 hπ).2 t⟩
  by_contra hnot; exact hWV (Set.mk_mem_prod hk'W (hCV ⟨hπ_box, hnot⟩))
    ⟨⟨hk'S, hπ_box⟩, ((mem_feasiblePaths_rck_iff hk'S.1).1 hπ).1⟩

private lemma continuousAt_ereal_pos_mul {c : ℝ} (hc : 0 < c) (z : EReal) :
    ContinuousAt (fun y : EReal ↦ (c : EReal) * y) z := by
  have hne0 : (c : EReal) ≠ 0 := by rw [ne_eq, EReal.coe_eq_zero]; exact hc.ne'
  exact (EReal.continuousAt_mul (.inl hne0) (.inl hne0) (.inl (EReal.coe_ne_bot _))
    (.inl (EReal.coe_ne_top _))).comp (continuousAt_const.prodMk continuousAt_id)

private lemma upperSemicontinuousOn_congr {α β : Type*} [TopologicalSpace α] [Preorder β]
    {s : Set α} {f g : α → β} (hf : UpperSemicontinuousOn f s) (hfg : ∀ x ∈ s, f x = g x) :
    UpperSemicontinuousOn g s := fun x hx b hb ↦ by
  have hfx : f x < b := by rw [hfg x hx]; exact hb
  filter_upwards [hf x hx b hfx, self_mem_nhdsWithin] with y hy hyS; rwa [← hfg y hyS]

section Prop7Core

variable {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}

private lemma rck_reward_le_box_top (hu_mono : MonotoneOn u (Set.Ici 0))
    (hF_mono : MonotoneOn F (Set.Ici 0)) (hF_zero : F 0 = 0) {KStar : ℝ} (hK : 0 ≤ KStar)
    {π : ℕ → ℝ} (hπ : π ∈ rckFeasibleBox F KStar) (t : ℕ) :
    rckReward u F (π t, π (t + 1)) ≤ u (F KStar) :=
  hu_mono (Set.mem_Ici.2 (sub_nonneg.2 (hπ t).2.2))
    (Set.mem_Ici.2 (rck_nonneg_of_mono_zero hF_mono hF_zero hK))
    (by linarith [hF_mono (hπ t).1.1 (Set.mem_Ici.2 hK) (hπ t).1.2, (hπ t).2.1])

private lemma rck_discountedPartialSum_continuousOn (hδ₀ : 0 < δ)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (KStar : ℝ) (N : ℕ) :
    ContinuousOn (fun π ↦ discountedPartialSum δ (rckReward u F) π N) (rckFeasibleBox F KStar) ∧
      ∀ π ∈ rckFeasibleBox F KStar, discountedPartialSum δ (rckReward u F) π N ≠ ⊤ := by
  induction N with
  | zero =>
    exact ⟨continuousOn_const.congr (fun _ _ ↦ discountedPartialSum_zero _ _ _), fun _ _ ↦ by simp⟩
  | succ n ih =>
    have hstep_cont : ContinuousOn (fun π ↦ stepReward δ (rckReward u F) π n)
        (rckFeasibleBox F KStar) := by
      have hFn : ContinuousOn (fun π : ℕ → ℝ ↦ F (π n)) (rckFeasibleBox F KStar) :=
        hF_cont.comp (continuous_apply n).continuousOn fun _ hπ ↦ (hπ n).1.1
      have hu_comp := hu_cont.comp (hFn.sub (continuous_apply (n + 1)).continuousOn)
        fun _ hπ ↦ Set.mem_Ici.2 (sub_nonneg.2 (hπ n).2.2)
      exact fun π hπ ↦
        (continuousAt_ereal_pos_mul (pow_pos hδ₀ n) _).comp_continuousWithinAt (hu_comp π hπ)
    have hstep_top : ∀ π ∈ rckFeasibleBox F KStar, stepReward δ (rckReward u F) π n ≠ ⊤ :=
      fun _ hπ ↦ (EReal.mul_ne_top _ _).2 ⟨.inl (EReal.coe_ne_bot _),
        .inl (EReal.coe_nonneg.2 (pow_nonneg hδ₀.le n)), .inl (EReal.coe_ne_top _),
        .inr (hu_top _ (sub_nonneg.2 (hπ n).2.2))⟩
    refine ⟨fun π hπ ↦ ?_, fun π hπ ↦ by
      rw [discountedPartialSum_succ]; exact EReal.add_ne_top (ih.2 π hπ) (hstep_top π hπ)⟩
    have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
        (discountedPartialSum δ (rckReward u F) π n, stepReward δ (rckReward u F) π n) :=
      EReal.continuousAt_add (.inl (ih.2 π hπ)) (.inr (hstep_top π hπ))
    change Tendsto _ _ (𝓝 (discountedPartialSum δ (rckReward u F) π (n + 1)))
    rw [discountedPartialSum_succ]
    exact (hadd.tendsto.comp ((ih.1 π hπ).prodMk_nhds (hstep_cont π hπ))).congr
      fun _ ↦ (discountedPartialSum_succ _ _ _ _).symm

private lemma rck_discountedUtility_upperSemicontinuousOn (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_mono : MonotoneOn u (Set.Ici 0)) (hF_cont : ContinuousOn F (Set.Ici 0))
    (hF_mono : MonotoneOn F (Set.Ici 0)) (hF_zero : F 0 = 0) {KStar : ℝ} (hK : 0 ≤ KStar) :
    UpperSemicontinuousOn (discountedUtility δ (rckReward u F)) (rckFeasibleBox F KStar) := by
  have hFK_nonneg : 0 ≤ F KStar := rck_nonneg_of_mono_zero hF_mono hF_zero hK
  rcases eq_or_ne (u (F KStar)) ⊥ with hbot | hne_bot
  · refine upperSemicontinuousOn_congr (continuousOn_const (c := (⊥ : EReal))).upperSemicontinuousOn
      fun π hπ ↦ ?_
    have hw0 : rckReward u F (π 0, π 1) = ⊥ :=
      le_bot_iff.1 ((rck_reward_le_box_top hu_mono hF_mono hF_zero hK hπ 0).trans_eq hbot)
    rw [discountedUtility_tailPath hδ₀ (by rw [hw0]; simp), hw0, EReal.bot_add]
  · let M : ℝ := (u (F KStar)).toReal
    have hM_eq : (M : EReal) = u (F KStar) := EReal.coe_toReal (hu_top _ hFK_nonneg) hne_bot
    have hwM : ∀ π ∈ rckFeasibleBox F KStar, ∀ t, rckReward u F (π t, π (t + 1)) ≤ (M : EReal) :=
      fun _ hπ t ↦ hM_eq ▸ rck_reward_le_box_top hu_mono hF_mono hF_zero hK hπ t
    let g : ℕ → (ℕ → ℝ) → EReal := fun N π ↦
      discountedPartialSum δ (rckReward u F) π N + ((δ ^ N * M / (1 - δ) : ℝ) : EReal)
    have hinf_eq : ∀ π ∈ rckFeasibleBox F KStar,
        ⨅ N : ℕ, g N π = discountedUtility δ (rckReward u F) π := fun π hπ ↦ by
      have hanti : Antitone (fun N ↦ g N π) := antitone_nat_of_succ_le fun N ↦ by
        dsimp only [g]; rw [discountedPartialSum_succ, add_assoc]
        refine add_le_add_right ?_ _
        have hmul : stepReward δ (rckReward u F) π N ≤ ((δ ^ N * M : ℝ) : EReal) := by
          rw [stepReward_def, EReal.coe_mul]
          exact mul_le_mul_of_nonneg_left (hwM π hπ N) (EReal.coe_nonneg.2 (pow_nonneg hδ₀.le N))
        have htail_eq : ((δ ^ N * M : ℝ) : EReal) + ((δ ^ (N + 1) * M / (1 - δ) : ℝ) : EReal) =
            ((δ ^ N * M / (1 - δ) : ℝ) : EReal) := by
          rw [← EReal.coe_add, EReal.coe_eq_coe_iff, pow_succ']
          field_simp [sub_ne_zero.2 hδ₁.ne']; ring
        exact (add_le_add_left hmul _).trans_eq htail_eq
      have htend_tail : Tendsto (fun N : ℕ ↦ ((δ ^ N * M / (1 - δ) : ℝ) : EReal)) atTop (𝓝 0) :=
        (continuous_coe_real_ereal.tendsto 0).comp (by
          simpa [zero_mul, zero_div] using
            ((tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀.le hδ₁).mul_const M).div_const (1 - δ))
      have htend_g : Tendsto (fun N ↦ g N π) atTop
          (𝓝 (discountedUtility δ (rckReward u F) π + 0)) :=
        (EReal.continuousAt_add (.inr EReal.zero_ne_bot) (.inr EReal.zero_ne_top)).tendsto.comp
          ((tendsto_discountedPartialSum_of_le_const hδ₀.le hδ₁ (hwM π hπ)).prodMk_nhds htend_tail)
      rw [add_zero] at htend_g
      exact tendsto_nhds_unique (tendsto_atTop_iInf hanti) htend_g
    refine upperSemicontinuousOn_congr (upperSemicontinuousOn_iInf fun N ↦
      ContinuousOn.upperSemicontinuousOn fun π hπ ↦ ?_) hinf_eq
    have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
        (discountedPartialSum δ (rckReward u F) π N, ((δ ^ N * M / (1 - δ) : ℝ) : EReal)) :=
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
    exact hadd.tendsto.comp (((rck_discountedPartialSum_continuousOn hδ₀ hu_top hu_cont hF_cont
      KStar N).1 π hπ).prodMk_nhds tendsto_const_nhds)

/-- Upper bound `V̄(k) < +∞` for every `k ≥ 0` in the RCK model. -/
theorem rck_valueFunction_lt_top (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hF_mono : MonotoneOn F (Set.Ici 0)) (hF_zero : F 0 = 0)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    {k : ℝ} (hk : 0 ≤ k) :
    valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k < ⊤ := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_bound_of_limsup_div_lt_one hF_limsup
  let KStar : ℝ := max K₀ k
  have hKStar_pos : 0 < KStar := lt_of_lt_of_le hK₀_pos (le_max_left K₀ k)
  have hKStar : ∀ z ≥ KStar, F z ≤ z := fun z hz ↦ hK₀ z (le_trans (le_max_left K₀ k) hz)
  have hsub : ∀ {π}, π ∈ feasiblePaths rckStateSet (rckCorr F) k → π ∈ rckFeasibleBox F KStar :=
    fun hπ t ↦ ⟨rck_feasiblePaths_subset_box hF_mono hKStar hk (le_max_right K₀ k) hπ t,
      ((mem_feasiblePaths_rck_iff hk).1 hπ).2 t⟩
  rcases eq_or_ne (u (F KStar)) ⊥ with hbot | hne_bot
  · refine (iSup₂_le fun π hπ ↦ ?_).trans_lt bot_lt_top
    have hw0 : rckReward u F (π 0, π 1) = ⊥ := le_bot_iff.1
      ((rck_reward_le_box_top hu_mono hF_mono hF_zero hKStar_pos.le (hsub hπ) 0).trans_eq hbot)
    rw [discountedUtility_tailPath hδ₀ (by rw [hw0]; simp), hw0, EReal.bot_add]
  · let M : ℝ := (u (F KStar)).toReal
    have hM_eq : (M : EReal) = u (F KStar) :=
      EReal.coe_toReal (hu_top _ (rck_nonneg_of_mono_zero hF_mono hF_zero hKStar_pos.le)) hne_bot
    refine (iSup₂_le fun _ hπ ↦ discountedUtility_le_of_le_const hδ₀.le hδ₁ fun t ↦
      hM_eq ▸ rck_reward_le_box_top hu_mono hF_mono hF_zero hKStar_pos.le (hsub hπ) t).trans_lt
      (EReal.coe_lt_top (M / (1 - δ)))

/-- Existence of an optimal trajectory `(k_t^*)` and finiteness above `V̄(k̄) < +∞` in the RCK
model under Proposition 8 hypotheses (with weak monotonicity of `u`). -/
theorem rck_exists_optimalPath (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_mono : MonotoneOn u (Set.Ici 0))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    {kBar : ℝ} (hkBar : 0 ≤ kBar) :
    (∃ kStar : ℕ → ℝ, IsOptimalPath rckStateSet (rckCorr F) δ (rckReward u F) kBar kStar) ∧
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar < ⊤ := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_bound_of_limsup_div_lt_one hF_limsup
  let KStar : ℝ := max K₀ kBar
  have hKStar : ∀ k ≥ KStar, F k ≤ k := fun k hk ↦ hK₀ k (le_trans (le_max_left K₀ kBar) hk)
  have husc : UpperSemicontinuousOn (discountedUtility δ (rckReward u F))
      (feasiblePaths rckStateSet (rckCorr F) kBar) :=
    (rck_discountedUtility_upperSemicontinuousOn hδ₀ hδ₁ hu_top hu_cont hu_mono hF_cont hF_mono
      hF_zero (lt_of_lt_of_le hK₀_pos (le_max_left K₀ kBar)).le).mono fun π hπ t ↦
        ⟨rck_feasiblePaths_subset_box hF_mono hKStar hkBar (le_max_right K₀ kBar) hπ t,
          ((mem_feasiblePaths_rck_iff hkBar).1 hπ).2 t⟩
  obtain ⟨kStar, hkStar_mem, hkStar_max⟩ := husc.exists_isMaxOn
    (rck_nonempty_feasiblePaths hF_mono hF_zero hkBar)
    (rck_feasiblePaths_isCompact hF_cont hF_mono hF_limsup hkBar)
  refine ⟨⟨kStar, hkStar_mem, le_antisymm (discountedUtility_le_valueFunction hkStar_mem)
      (by rw [valueFunction_def]; exact iSup₂_le fun _ hπ ↦ hkStar_max hπ)⟩,
    rck_valueFunction_lt_top hδ₀ hδ₁ hu_top hu_mono hF_mono hF_zero hF_limsup hkBar⟩

/-- Monotonicity of the RCK value function `V̄` on `[0, ∞)`. -/
theorem rck_valueFunction_monotoneOn (hδ₀ : 0 < δ)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hF_mono : MonotoneOn F (Set.Ici 0)) :
    MonotoneOn (valueFunction rckStateSet (rckCorr F) δ (rckReward u F)) (Set.Ici 0) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂; refine iSup₂_le fun π hπ ↦ ?_
  obtain ⟨hπ1, htail⟩ := tailPath_mem_feasiblePaths hπ
  have hπ1_corr : π 1 ∈ rckCorr F k₂ := ⟨hπ1.1, hπ1.2.trans (hF_mono hk₁ hk₂ hk₁₂)⟩
  have hut₁ : discountedUtility δ (rckReward u F) π = rckReward u F (k₁, π 1) +
      ((δ : ℝ) : EReal) * discountedUtility δ (rckReward u F) (tailPath π) := by
    conv_lhs => rw [← consPath_tailPath π, hπ.1]
    exact discountedUtility_consPath hδ₀ (by simpa using hu_top _ (sub_nonneg.2 hπ1.2))
  have hut₂ := discountedUtility_consPath (δ := δ) (w := rckReward u F) (x := k₂) (σ := tailPath π)
    hδ₀ (by simpa using hu_top _ (sub_nonneg.2 hπ1_corr.2))
  have hw_le : rckReward u F (k₁, π 1) ≤ rckReward u F (k₂, π 1) :=
    hu_mono (Set.mem_Ici.2 (sub_nonneg.2 hπ1.2)) (Set.mem_Ici.2 (sub_nonneg.2 hπ1_corr.2))
      (by linarith [hF_mono hk₁ hk₂ hk₁₂])
  exact (hut₁ ▸ add_le_add_left hw_le _).trans (hut₂ ▸ discountedUtility_le_valueFunction
    (consPath_mem_feasiblePaths (by rw [closure_rckStateSet]; exact hk₂) hπ1_corr htail))

private lemma nhdsWithin_Ici_le_Icc {k KStar : ℝ} (hlt : k < KStar) :
    𝓝[Set.Ici (0 : ℝ)] k ≤ 𝓝[Set.Icc 0 KStar] k := by
  rw [nhdsWithin_le_iff]
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with _ hz1 hz2
  exact ⟨hz2, hz1.le⟩

private lemma exists_mem_feasiblePaths_lt_of_lt_valueFunction {W : Set ℝ} {Γ : ℝ → Set ℝ}
    {w : ℝ × ℝ → EReal} {k : ℝ} {a : EReal} (ha : a < valueFunction W Γ δ w k) :
    ∃ π ∈ feasiblePaths W Γ k, a < discountedUtility δ w π := by
  rw [valueFunction_def, lt_iSup_iff] at ha
  obtain ⟨π, hπ⟩ := ha; rw [lt_iSup_iff] at hπ; obtain ⟨hmem, hlt⟩ := hπ; exact ⟨π, hmem, hlt⟩

private lemma discountedUtility_eq_partialSum_add_tail (hδ₀ : 0 < δ) {X : Type*}
    {w : X × X → EReal} {π : ℕ → X} (hw : ∀ t, w (π t, π (t + 1)) ≠ ⊤) (N : ℕ) :
    discountedUtility δ w π = discountedPartialSum δ w π N +
        ((δ ^ N : ℝ) : EReal) * discountedUtility δ w (tailPath^[N] π) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [ih, Function.iterate_succ_apply' tailPath n π]
    have ht1 : (tailPath^[n] π) 0 = π n := by simp
    have ht2 : (tailPath^[n] π) 1 = π (n + 1) := by rw [tailPath_iterate_apply, Nat.add_comm 1 n]
    have htail := discountedUtility_tailPath hδ₀ (w := w) (π := tailPath^[n] π)
      (by rw [ht1, ht2]; exact hw n)
    rw [htail, ht1, ht2, EReal.left_distrib_of_nonneg_of_ne_top
      (EReal.coe_nonneg.2 (pow_nonneg hδ₀.le n)) (EReal.coe_ne_top _),
      ← mul_assoc, ← EReal.coe_mul, ← pow_succ, discountedPartialSum_succ, stepReward_def,
      add_assoc]

private lemma rck_valueFunction_lsc_of_bot (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_mono : MonotoneOn u (Set.Ici 0)) (hu0 : u 0 = ⊥)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    {k : ℝ} (hk : 0 < k) {a : EReal}
    (ha : a < valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k) :
    ∀ᶠ k' in 𝓝[Set.Ici 0] k, a < valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k' := by
  obtain ⟨π, hπ, haπ⟩ := exists_mem_feasiblePaths_lt_of_lt_valueFunction ha
  obtain ⟨hπ1_mem, htail_feas⟩ := tailPath_mem_feasiblePaths hπ
  have hut := discountedUtility_tailPath hδ₀ (w := rckReward u F) (π := π) (by
    rw [rckReward_apply, hπ.1]; exact hu_top _ (sub_nonneg.2 hπ1_mem.2))
  have hc_pos : 0 < F k - π 1 := lt_of_le_of_ne (sub_nonneg.2 hπ1_mem.2) fun heq ↦
    ne_bot_of_gt haπ (by rw [rckReward_apply, hπ.1, ← heq, hu0, EReal.bot_add] at hut; exact hut)
  have htail_ne_bot : discountedUtility δ (rckReward u F) (tailPath π) ≠ ⊥ := fun hbot ↦
    ne_bot_of_gt haπ (by
      rw [hbot, EReal.mul_bot_of_pos (EReal.coe_pos.2 hδ₀), EReal.add_bot] at hut; exact hut)
  have htail_ne_top : discountedUtility δ (rckReward u F) (tailPath π) ≠ ⊤ :=
    ((discountedUtility_le_valueFunction htail_feas).trans_lt
      (rck_valueFunction_lt_top hδ₀ hδ₁ hu_top hu_mono hF_mono hF_zero hF_limsup hπ1_mem.1)).ne
  have hF_gt : ∀ᶠ k' in 𝓝[Set.Ici 0] k, π 1 < F k' := (hF_cont k hk.le) (Ioi_mem_nhds (by linarith))
  have htend_u : Tendsto (fun k' : ℝ ↦ u (F k' - π 1)) (𝓝[Set.Ici 0] k) (𝓝 (u (F k - π 1))) :=
    (hu_cont (F k - π 1) (Set.mem_Ici.2 hc_pos.le)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(hF_cont k hk.le).tendsto.sub tendsto_const_nhds,
        hF_gt.mono fun _ hk' ↦ Set.mem_Ici.2 (sub_nonneg.2 hk'.le)⟩)
  have htend_U : Tendsto (fun k' : ℝ ↦
      u (F k' - π 1) + ((δ : ℝ) : EReal) * discountedUtility δ (rckReward u F) (tailPath π))
      (𝓝[Set.Ici 0] k) (𝓝 (discountedUtility δ (rckReward u F) π)) := by
    have hadd : ContinuousAt (fun p : EReal × EReal ↦ p.1 + p.2)
        (u (F k - π 1), ((δ : ℝ) : EReal) * discountedUtility δ (rckReward u F) (tailPath π)) :=
      EReal.continuousAt_add
        (.inr ((EReal.mul_ne_bot _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inr htail_ne_bot,
          .inl (EReal.coe_ne_top _), .inl (EReal.coe_nonneg.2 hδ₀.le)⟩))
        (.inr ((EReal.mul_ne_top _ _).2 ⟨.inl (EReal.coe_ne_bot _),
          .inl (EReal.coe_nonneg.2 hδ₀.le), .inl (EReal.coe_ne_top _), .inr htail_ne_top⟩))
    have hlim := hadd.tendsto.comp (htend_u.prodMk_nhds tendsto_const_nhds)
    have hval : u (F k - π 1) + ((δ : ℝ) : EReal) *
        discountedUtility δ (rckReward u F) (tailPath π) =
        discountedUtility δ (rckReward u F) π := by rw [← hπ.1]; exact hut.symm
    rwa [hval] at hlim
  filter_upwards [htend_U.eventually (Ioi_mem_nhds haπ), hF_gt, self_mem_nhdsWithin]
    with k' hk'U hk'F hk'S
  have heq_U : discountedUtility δ (rckReward u F) (consPath k' (tailPath π)) =
      u (F k' - π 1) + ((δ : ℝ) : EReal) * discountedUtility δ (rckReward u F) (tailPath π) := by
    rw [discountedUtility_consPath hδ₀ (by
      simp only [tailPath_apply, rckReward_apply]; exact hu_top _ (sub_nonneg.2 hk'F.le))]; simp
  exact hk'U.trans_le (heq_U ▸ discountedUtility_le_valueFunction (consPath_mem_feasiblePaths
    (by rw [closure_rckStateSet]; exact hk'S) ⟨hπ1_mem.1, hk'F.le⟩ htail_feas))

private lemma rck_valueFunction_lsc_of_ne_bot (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_mono : MonotoneOn u (Set.Ici 0)) (hu0 : u 0 ≠ ⊥)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    {k : ℝ} (hk : 0 < k) {a : EReal}
    (ha : a < valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k) :
    ∀ᶠ k' in 𝓝[Set.Ici 0] k, a < valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k' := by
  obtain ⟨π, hπ, haπ⟩ := exists_mem_feasiblePaths_lt_of_lt_valueFunction ha
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_bound_of_limsup_div_lt_one hF_limsup
  let K_max : ℝ := max K₀ (k + 1)
  have hK_max_pos : 0 < K_max := lt_of_lt_of_le hK₀_pos (le_max_left K₀ (k + 1))
  have hK_max : ∀ z ≥ K_max, F z ≤ z := fun z hz ↦ hK₀ z (le_trans (le_max_left K₀ (k + 1)) hz)
  have hFK_nonneg : 0 ≤ F K_max := rck_nonneg_of_mono_zero hF_mono hF_zero hK_max_pos.le
  have hπ_in_box : π ∈ rckFeasibleBox F K_max := fun t ↦
    ⟨rck_feasiblePaths_subset_box hF_mono hK_max hk.le (by linarith [le_max_right K₀ (k + 1)]) hπ t,
      ((mem_feasiblePaths_rck_iff hk.le).1 hπ).2 t⟩
  let m : ℝ := (u 0).toReal; let M : ℝ := (u (F K_max)).toReal
  have hm_eq : (m : EReal) = u 0 := EReal.coe_toReal (hu_top 0 le_rfl) hu0
  have hM_eq : (M : EReal) = u (F K_max) := EReal.coe_toReal (hu_top _ hFK_nonneg)
    (ne_bot_of_le_ne_bot hu0 (hu_mono Set.self_mem_Ici (Set.mem_Ici.2 hFK_nonneg) hFK_nonneg))
  let Uπ : ℝ := (discountedUtility δ (rckReward u F) π).toReal
  have hUπ_eq : (Uπ : EReal) = discountedUtility δ (rckReward u F) π :=
    EReal.coe_toReal ((discountedUtility_le_valueFunction hπ).trans_lt
      (rck_valueFunction_lt_top hδ₀ hδ₁ hu_top hu_mono hF_mono hF_zero hF_limsup hk.le)).ne
      (ne_bot_of_gt haπ)
  obtain ⟨ε, hε, ha_lt⟩ : ∃ ε > (0 : ℝ), a < ((Uπ - ε : ℝ) : EReal) := by
    induction a using EReal.rec with
    | bot => exact ⟨1, zero_lt_one, EReal.bot_lt_coe _⟩
    | coe a₀ => rw [← hUπ_eq, EReal.coe_lt_coe_iff] at haπ
                exact ⟨(Uπ - a₀) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    | top => exact (not_lt_of_ge le_top haπ).elim
  obtain ⟨T, hT⟩ := ((show Tendsto (fun T : ℕ ↦ δ ^ (T + 1) * (M - m) / (1 - δ)) atTop (𝓝 0) by
    simpa [zero_mul, zero_div] using (((tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀.le hδ₁).comp
      (tendsto_add_atTop_nat 1)).mul_const (M - m)).div_const (1 - δ)).eventually
    (gt_mem_nhds (half_pos hε))).exists
  let π' : ℝ → ℕ → ℝ := fun k' ↦ Nat.rec k' fun t prev ↦ min (π (t + 1)) (F prev)
  have hπ'_feas : ∀ k' ∈ Set.Icc 0 K_max,
      π' k' ∈ feasiblePaths rckStateSet (rckCorr F) k' ∧ π' k' ∈ rckFeasibleBox F K_max := by
    intro k' hk'
    have hbox : ∀ t, π' k' t ∈ Set.Icc 0 K_max := fun t ↦ by
      induction t with
      | zero => exact hk'
      | succ t ih => exact ⟨le_min (hπ_in_box (t + 1)).1.1 (rck_nonneg_of_mono_zero hF_mono
          hF_zero ih.1), (min_le_left _ _).trans (hπ_in_box (t + 1)).1.2⟩
    have hstep : ∀ t, π' k' (t + 1) ∈ rckCorr F (π' k' t) := fun t ↦
      ⟨le_min (hπ_in_box (t + 1)).1.1 (rck_nonneg_of_mono_zero hF_mono hF_zero (hbox t).1),
        min_le_right _ _⟩
    exact ⟨(mem_feasiblePaths_rck_iff hk'.1).2 ⟨rfl, hstep⟩, fun t ↦ ⟨hbox t, hstep t⟩⟩
  have hπ'_tend : Tendsto π' (𝓝[Set.Icc 0 K_max] k) (𝓝 π) := by
    rw [tendsto_pi_nhds]; intro t; induction t with
    | zero =>
      have h0 : Tendsto (fun k' : ℝ ↦ k') (𝓝[Set.Icc 0 K_max] k) (𝓝 k) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa [π', hπ.1] using h0
    | succ t ih =>
      have hlim := (tendsto_const_nhds (x := π (t + 1))).min
        ((hF_cont (π t) (hπ_in_box t).1.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨ih, by
          filter_upwards [self_mem_nhdsWithin] with k' hk'; exact ((hπ'_feas k' hk').2 t).1.1⟩))
      rwa [min_eq_left (hπ_in_box t).2.2] at hlim
  have hps_tend := ((rck_discountedPartialSum_continuousOn hδ₀ hu_top hu_cont hF_cont K_max
    (T + 1)).1 π hπ_in_box).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hπ'_tend, by
      filter_upwards [self_mem_nhdsWithin] with k' hk'; exact (hπ'_feas k' hk').2⟩)
  let Sπ : ℝ := (discountedPartialSum δ (rckReward u F) π (T + 1)).toReal
  have hSπ_eq : (Sπ : EReal) = discountedPartialSum δ (rckReward u F) π (T + 1) :=
    EReal.coe_toReal
      (discountedPartialSum_ne_top hδ₀.le fun t _ ↦ hu_top _ (sub_nonneg.2 (hπ_in_box t).2.2))
      (discountedPartialSum_ne_bot hδ₀.le fun t _ ↦ ne_bot_of_le_ne_bot hu0
        (hu_mono Set.self_mem_Ici (Set.mem_Ici.2 (sub_nonneg.2 (hπ_in_box t).2.2))
          (sub_nonneg.2 (hπ_in_box t).2.2)))
  have hU_le : Uπ ≤ Sπ + δ ^ (T + 1) * M / (1 - δ) := by
    rw [← EReal.coe_le_coe_iff, EReal.coe_add, hUπ_eq, hSπ_eq]
    exact discountedUtility_le_discountedPartialSum_add_tail hδ₀.le hδ₁ (fun t ↦
      hM_eq ▸ rck_reward_le_box_top hu_mono hF_mono hF_zero hK_max_pos.le hπ_in_box t) (T + 1)
  have hps_ev_Icc : ∀ᶠ k' in 𝓝[Set.Icc 0 K_max] k, k' ∈ Set.Icc 0 K_max ∧
      ((Sπ - ε / 2 : ℝ) : EReal) < discountedPartialSum δ (rckReward u F) (π' k') (T + 1) := by
    have hlt : ((Sπ - ε / 2 : ℝ) : EReal) < discountedPartialSum δ (rckReward u F) π (T + 1) := by
      rw [← hSπ_eq, EReal.coe_lt_coe_iff]; linarith
    filter_upwards [self_mem_nhdsWithin, hps_tend.eventually (Ioi_mem_nhds hlt)] with _ h1 h2
    exact ⟨h1, h2⟩
  filter_upwards [hps_ev_Icc.filter_mono (nhdsWithin_Ici_le_Icc
    (lt_of_lt_of_le (by linarith) (le_max_right K₀ (k + 1))))] with k' ⟨hk'Icc, hk'ps⟩
  have hbox' := (hπ'_feas k' hk'Icc).2
  have htail_ge : ((m / (1 - δ) : ℝ) : EReal) ≤
      discountedUtility δ (rckReward u F) (tailPath^[T + 1] (π' k')) :=
    le_discountedUtility_of_ge_const hδ₀.le hδ₁ fun t ↦ by
      rw [rckReward_apply, hm_eq, tailPath_iterate_apply, tailPath_iterate_apply,
        show t + 1 + (T + 1) = (t + (T + 1)) + 1 by omega]
      exact hu_mono Set.self_mem_Ici (Set.mem_Ici.2 (sub_nonneg.2 (hbox' (t + (T + 1))).2.2))
        (sub_nonneg.2 (hbox' (t + (T + 1))).2.2)
  have hU'_ge : ((Sπ - ε / 2 + δ ^ (T + 1) * m / (1 - δ) : ℝ) : EReal) ≤
      discountedUtility δ (rckReward u F) (π' k') := by
    rw [discountedUtility_eq_partialSum_add_tail hδ₀ (fun t ↦ hu_top _ (sub_nonneg.2 (hbox' t).2.2))
      (T + 1), EReal.coe_add]
    exact add_le_add hk'ps.le ((mul_le_mul_of_nonneg_left htail_ge
      (EReal.coe_nonneg.2 (pow_nonneg hδ₀.le (T + 1)))).trans_eq' (by
      rw [← EReal.coe_mul, ← mul_div_assoc]))
  have hreal_gt : Uπ - ε < Sπ - ε / 2 + δ ^ (T + 1) * m / (1 - δ) := by
    have : δ ^ (T + 1) * M / (1 - δ) - δ ^ (T + 1) * m / (1 - δ) =
        δ ^ (T + 1) * (M - m) / (1 - δ) := by ring
    linarith
  exact ha_lt.trans ((EReal.coe_lt_coe_iff.2 hreal_gt).trans_le
    (hU'_ge.trans (discountedUtility_le_valueFunction (hπ'_feas k' hk'Icc).1)))

/-- Continuity of the RCK value function `V̄` on `ℝ_+ = [0, ∞)` under Proposition 8 hypotheses
(with weak monotonicity of `u`). -/
theorem rck_valueFunction_continuousOn (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_mono : MonotoneOn u (Set.Ici 0))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1) :
    ContinuousOn (valueFunction rckStateSet (rckCorr F) δ (rckReward u F)) (Set.Ici 0) := by
  refine continuousOn_iff_lower_upperSemicontinuousOn.2 ⟨fun k hk a ha ↦ ?_, fun k hk b hb ↦ ?_⟩
  · rcases eq_or_lt_of_le (Set.mem_Ici.1 hk) with rfl | hk_pos
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ici (0 : ℝ))] with k' hk'
      exact ha.trans_le
        (rck_valueFunction_monotoneOn hδ₀ hu_top hu_mono hF_mono Set.self_mem_Ici hk' hk')
    · by_cases hu0 : u 0 = ⊥
      · exact rck_valueFunction_lsc_of_bot hδ₀ hδ₁ hu_top hu_cont hu_mono hu0 hF_cont hF_mono
          hF_zero hF_limsup hk_pos ha
      · exact rck_valueFunction_lsc_of_ne_bot hδ₀ hδ₁ hu_top hu_cont hu_mono hu0 hF_cont hF_mono
          hF_zero hF_limsup hk_pos ha
  · obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_bound_of_limsup_div_lt_one hF_limsup
    let KStar : ℝ := max K₀ (k + 1)
    have hKStar : ∀ z ≥ KStar, F z ≤ z := fun z hz ↦ hK₀ z (le_trans (le_max_left K₀ (k + 1)) hz)
    have husc_Icc : UpperSemicontinuousOn (valueFunction rckStateSet (rckCorr F) δ (rckReward u F))
        (Set.Icc 0 KStar) :=
      upperSemicontinuousOn_erealCorrespondenceValue
        (fun _ hz ↦ rck_feasiblePaths_isCompact hF_cont hF_mono hF_limsup (Set.mem_Icc.1 hz).1)
        (rck_feasiblePaths_uhc hF_cont hF_mono hKStar)
        ((rck_discountedUtility_upperSemicontinuousOn hδ₀ hδ₁ hu_top hu_cont hu_mono hF_cont
          hF_mono hF_zero (lt_of_lt_of_le hK₀_pos (le_max_left K₀ (k + 1))).le).comp
          continuous_snd.continuousOn fun ⟨_, _⟩ ⟨hz, hπ⟩ t ↦
            ⟨rck_feasiblePaths_subset_box hF_mono hKStar hz.1 hz.2 hπ t,
              ((mem_feasiblePaths_rck_iff hz.1).1 hπ).2 t⟩)
    have hlt_K : k < KStar := lt_of_lt_of_le (by linarith) (le_max_right K₀ (k + 1))
    exact (husc_Icc k ⟨hk, hlt_K.le⟩ b hb).filter_mono (nhdsWithin_Ici_le_Icc hlt_K)

/-- Finiteness of the RCK value function on `(0, ∞)` when `u(c) > -∞` for `c > 0` and `F(k) > k`
on `(0, ε^*]` for some `ε^* > 0`. -/
theorem rck_valueFunction_finite_of_gt_on_Ioc (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_pos : ∀ c > 0, u c ≠ ⊥) (hF_mono : MonotoneOn F (Set.Ici 0)) (hF_zero : F 0 = 0)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k) {kBar : ℝ} (hkBar : 0 < kBar) :
    valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar ≠ ⊥ ∧
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar ≠ ⊤ := by
  refine ⟨?_,
    (rck_valueFunction_lt_top hδ₀ hδ₁ hu_top hu_mono hF_mono hF_zero hF_limsup hkBar.le).ne⟩
  obtain ⟨εStar, hε, hgt⟩ := hF_gt; let kPlus : ℝ := min εStar kBar
  have hkPlus_pos : 0 < kPlus := lt_min hε hkBar
  have hF_kPlus : kPlus < F kPlus := hgt kPlus ⟨hkPlus_pos, min_le_left _ _⟩
  have hF_kBar : kPlus < F kBar :=
    hF_kPlus.trans_le (hF_mono hkPlus_pos.le hkBar.le (min_le_right _ _))
  let σ : ℕ → ℝ := fun _ ↦ kPlus; let c2 : ℝ := (u (F kPlus - kPlus)).toReal
  have hc2_eq : (c2 : EReal) = u (F kPlus - kPlus) :=
    EReal.coe_toReal (hu_top _ (sub_pos.2 hF_kPlus).le) (hu_pos _ (sub_pos.2 hF_kPlus))
  have hπ_ge : u (F kBar - kPlus) + ((δ * (c2 / (1 - δ)) : ℝ) : EReal) ≤
      discountedUtility δ (rckReward u F) (consPath kBar σ) := by
    rw [discountedUtility_consPath hδ₀ (hu_top _ (sub_pos.2 hF_kBar).le), EReal.coe_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (le_discountedUtility_of_ge_const hδ₀.le hδ₁ fun _ ↦ by simp [rckReward_apply, σ, hc2_eq])
      (EReal.coe_nonneg.2 hδ₀.le)) _
  exact ne_bot_of_le_ne_bot
    (EReal.add_ne_bot_iff.2 ⟨hu_pos _ (sub_pos.2 hF_kBar), EReal.coe_ne_bot _⟩)
    (hπ_ge.trans (discountedUtility_le_valueFunction (consPath_mem_feasiblePaths
      (by rw [closure_rckStateSet]; exact hkBar.le) ⟨hkPlus_pos.le, hF_kBar.le⟩
      ((mem_feasiblePaths_rck_iff hkPlus_pos.le).2
        ⟨rfl, fun _ ↦ ⟨hkPlus_pos.le, hF_kPlus.le⟩⟩))))

/-- Existence of optimal trajectories, value continuity on `ℝ_+`, and real-valued finiteness on
`ℝ_{++}` for the Ramsey–Cass–Koopmans model (`arXiv:2509.17103v4`, Proposition 8). -/
theorem rck_prop7 (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_strictMono : StrictMonoOn u (Set.Ici 0))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1) :
    (∀ c > 0, u c ≠ ⊥) ∧
      (∀ kBar ≥ 0,
        (∃ kStar : ℕ → ℝ, IsOptimalPath rckStateSet (rckCorr F) δ (rckReward u F) kBar kStar) ∧
          valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar < ⊤) ∧
      ContinuousOn (valueFunction rckStateSet (rckCorr F) δ (rckReward u F)) (Set.Ici 0) ∧
      ((∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k) →
        ∀ kBar > 0,
          valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar ≠ ⊥ ∧
            valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar ≠ ⊤) := by
  have hu_pos : ∀ c > 0, u c ≠ ⊥ := fun c hc ↦
    ne_bot_of_gt (bot_le.trans_lt (hu_strictMono Set.self_mem_Ici (Set.mem_Ici.2 hc.le) hc))
  exact ⟨hu_pos, fun _ hkBar ↦ rck_exists_optimalPath hδ₀ hδ₁ hu_top hu_cont
      hu_strictMono.monotoneOn hF_cont hF_mono hF_zero hF_limsup hkBar,
    rck_valueFunction_continuousOn hδ₀ hδ₁ hu_top hu_cont hu_strictMono.monotoneOn hF_cont hF_mono
      hF_zero hF_limsup,
    fun hgt _ hkBar ↦ rck_valueFunction_finite_of_gt_on_Ioc hδ₀ hδ₁ hu_top
      hu_strictMono.monotoneOn hu_pos hF_mono hF_zero hF_limsup hgt hkBar⟩

/-- Under Proposition 8 hypotheses, the RCK policy correspondence `G` is nonempty-valued,
compact-valued, and upper hemicontinuous on `ℝ_+ = [0, ∞)`. -/
theorem rck_policyCorr_nonempty_compact_uhc (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_cont : ContinuousOn u (Set.Ici 0))
    (hu_mono : MonotoneOn u (Set.Ici 0))
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_zero : F 0 = 0)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1) :
    (∀ k ≥ 0, (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) k).Nonempty) ∧
      (∀ k ≥ 0, IsCompact (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) k)) ∧
      UpperHemicontinuousOn (policyCorr rckStateSet (rckCorr F) δ (rckReward u F)) (Set.Ici 0) := by
  have hF_nonneg : ∀ k ≥ 0, 0 ≤ F k := fun k hk ↦ rck_nonneg_of_mono_zero hF_mono hF_zero hk
  have hV_cont := rck_valueFunction_continuousOn hδ₀ hδ₁ hu_top hu_cont hu_mono hF_cont hF_mono
    hF_zero hF_limsup
  have hobj_cont : ContinuousOn
      (bellmanObj δ (rckReward u F) (valueFunction rckStateSet (rckCorr F) δ (rckReward u F)))
      (correspondenceGraph (Set.Ici 0) (rckCorr F)) := fun p hp ↦ by
    have hpg := mem_correspondenceGraph_iff.1 hp
    have hV_top := (rck_valueFunction_lt_top hδ₀ hδ₁ hu_top hu_mono hF_mono hF_zero hF_limsup
      (mem_rckCorr_iff.1 hpg.2).1).ne
    have hadd : ContinuousAt (fun q : EReal × EReal ↦ q.1 + q.2)
        (rckReward u F p, ((δ : ℝ) : EReal) *
          valueFunction rckStateSet (rckCorr F) δ (rckReward u F) p.2) :=
      EReal.continuousAt_add (.inl (hu_top _ (sub_nonneg.2 (mem_rckCorr_iff.1 hpg.2).2)))
        (.inr ((EReal.mul_ne_top _ _).2 ⟨.inl (EReal.coe_ne_bot _),
          .inl (EReal.coe_nonneg.2 hδ₀.le), .inl (EReal.coe_ne_top _), .inr hV_top⟩))
    have hu_c := (hu_cont.comp ((hF_cont.comp continuous_fst.continuousOn fun _ hq ↦
        (mem_correspondenceGraph_iff.1 hq).1).sub continuous_snd.continuousOn) fun _ hq ↦
      Set.mem_Ici.2 (sub_nonneg.2 (mem_rckCorr_iff.1 (mem_correspondenceGraph_iff.1 hq).2).2)) p hp
    have hV_c := (continuousAt_ereal_pos_mul hδ₀ _).comp_continuousWithinAt (hV_cont.comp
      continuous_snd.continuousOn (fun _ hq ↦
        (mem_rckCorr_iff.1 (mem_correspondenceGraph_iff.1 hq).2).1) p hp)
    exact hadd.tendsto.comp (hu_c.prodMk_nhds hV_c)
  have hslice_usc : ∀ k ≥ 0, UpperSemicontinuousOn
      (fun y ↦ bellmanObj δ (rckReward u F)
        (valueFunction rckStateSet (rckCorr F) δ (rckReward u F)) (k, y)) (rckCorr F k) :=
    fun k hk ↦ hobj_cont.upperSemicontinuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hy ↦ ⟨hk, hy⟩
  exact ⟨fun k hk ↦ nonempty_erealCorrespondenceArgmax ⟨0, le_rfl, hF_nonneg k hk⟩
      isCompact_Icc (hslice_usc k hk),
    fun k hk ↦ isCompact_erealCorrespondenceArgmax isCompact_Icc (hslice_usc k hk),
    upperHemicontinuousOn_erealCorrespondenceArgmax (fun _ _ ↦ isCompact_Icc)
      (rckCorr_upperHemicontinuousOn hF_cont hF_nonneg)
      (rckCorr_lowerHemicontinuousOn hF_cont hF_nonneg) hobj_cont⟩

end Prop7Core

/-- Counterexample showing that in Appendix A.8 Step 2 (`sagara2.tex` lines 708–743), the
infinite-horizon discounted utility functional `U` is not continuous on the compact feasible set
`Π^*` in the product topology when `u(0) = -∞` (`u = crraUtilityEReal 1`, `F = cobbDouglas (1/2)`,
`δ = 1/2`), even though all hypotheses of Proposition 7 hold. -/
theorem rck_discountedUtility_not_continuousOn_log_cobbDouglas :
    let u := crraUtilityEReal 1; let F := cobbDouglas (1 / 2)
    let piStar := {π : ℕ → ℝ | ∀ t, π t ∈ Set.Icc 0 1 ∧ π (t + 1) ∈ rckCorr F (π t)}
    ¬ ContinuousOn (discountedUtility (1 / 2) (rckReward u F)) piStar := by
  intro u F piStar hcont; let kStar : ℕ → ℝ := fun _ ↦ 1 / 4
  let kSeq : ℕ → ℕ → ℝ := fun n t ↦ if t ≤ n then 1 / 4 else if t = n + 1 then 1 / 2 else 0
  have hF_quarter : F (1 / 4) = 1 / 2 := by
    change (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2
    rw [← Real.sqrt_eq_rpow, show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hF_zero : F 0 = 0 := by change (0 : ℝ) ^ (1 / 2 : ℝ) = 0; rw [Real.zero_rpow (by norm_num)]
  have hkStar_mem : kStar ∈ piStar := fun _ ↦
    ⟨⟨by norm_num, by norm_num⟩, by rw [mem_rckCorr_iff, hF_quarter]; norm_num⟩
  have hkSeq_mem : ∀ n, kSeq n ∈ piStar := fun n t ↦ by
    refine ⟨by dsimp only [kSeq]; split_ifs <;> norm_num, ?_⟩
    rw [mem_rckCorr_iff]; dsimp only [kSeq]; split_ifs <;> try omega
    · rw [hF_quarter]; norm_num
    · rw [hF_quarter]; norm_num
    · exact ⟨le_rfl, Real.rpow_nonneg (by norm_num) _⟩
    · rw [hF_zero]; exact ⟨le_rfl, le_rfl⟩
  have hkSeq_tend : Tendsto kSeq atTop (𝓝[piStar] kStar) := tendsto_nhdsWithin_iff.2
    ⟨tendsto_pi_nhds.2 fun t ↦ tendsto_const_nhds.congr'
      ((eventually_ge_atTop t).mono fun n hn ↦ by simp [kSeq, kStar, hn]),
      Eventually.of_forall hkSeq_mem⟩
  have hU_seq : ∀ n, discountedUtility (1 / 2) (rckReward u F) (kSeq n) = ⊥ := fun n ↦
    discountedUtility_eq_of_tendsto (tendsto_const_nhds.congr'
      ((eventually_ge_atTop (n + 1)).mono fun N hN ↦ by
        have hterm : stepReward (1 / 2) (rckReward u F) (kSeq n) n = ⊥ := by
          rw [stepReward_def, rckReward_apply, show kSeq n n = 1 / 4 by simp [kSeq],
            show kSeq n (n + 1) = 1 / 2 by simp [kSeq], hF_quarter, sub_self,
            show u 0 = ⊥ from crraUtilityEReal_of_nonpos_of_one_le le_rfl le_rfl]
          exact EReal.mul_bot_of_pos (EReal.coe_pos.2 (pow_pos (by norm_num) n))
        rw [discountedPartialSum_def, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hN),
          hterm, EReal.bot_add]))
  have hU_star : discountedUtility (1 / 2) (rckReward u F) kStar =
      ((2 * Real.log (1 / 4) : ℝ) : EReal) := by
    have hreal : discountedUtility (1 / 2) (fun _ ↦ ((Real.log (1 / 4) : ℝ) : EReal)) kStar =
        ((2 * Real.log (1 / 4) : ℝ) : EReal) := by
      rw [discountedUtility_coe_eq_tsum_of_bounded (M := |Real.log (1 / 4)|)
        (by norm_num) (by norm_num) (fun _ ↦ le_rfl), tsum_mul_right,
        (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).tsum_eq]; congr 1; norm_num
    rw [← hreal, discountedUtility_def, discountedUtility_def]; congr 1; ext N
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hu_q : u (1 / 4) = ((Real.log (1 / 4) : ℝ) : EReal) := by
      change crraUtilityEReal 1 (1 / 4) = _; simp
    rw [stepReward_def, stepReward_def, rckReward_apply,
      show F (kStar t) - kStar (t + 1) = 1 / 4 by dsimp only [kStar]; rw [hF_quarter]; norm_num,
      hu_q]
  exact EReal.bot_ne_coe _ (hU_star ▸ tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦
    (hU_seq n).symm) ((hcont kStar hkStar_mem).tendsto.comp hkSeq_tend))
end Prop7
/-! ### Section 3.3: Concave RCK Models, Interior Optimality, Barrier Condition, and Witnesses -/
section ConcaveRCKAndBarrier
variable {δ : ℝ} {u : ℝ → EReal} {F : ℝ → ℝ}

/-- Concavity of the real-valued RCK value function `valueFunctionReal` on `ℝ_{++} = (0, ∞)` when
`u` and `F` are concave, `F` satisfies `limsup F(k)/k < 1`, and `V̄` is finite on `(0, ∞)`. -/
theorem rck_valueFunction_concaveOn (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_conc : ∀ c₁ ∈ Set.Ici (0 : ℝ), ∀ c₂ ∈ Set.Ici (0 : ℝ), ∀ a b : ℝ,
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * u c₁ + (b : EReal) * u c₂ ≤ u (a * c₁ + b * c₂))
    (hF_mono : MonotoneOn F (Set.Ici 0)) (hF_zero : F 0 = 0) (hF_conc : ConcaveOn ℝ (Set.Ici 0) F)
    (hF_limsup : Filter.limsup (fun k : ℝ ↦ ((F k / k : ℝ) : EReal)) atTop < 1)
    (hV_bot : ∀ k > 0, valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊥) :
    ConcaveOn ℝ (Set.Ioi 0) (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) := by
  refine ⟨convex_Ioi (0 : ℝ), fun k₁ hk₁ k₂ hk₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simp
  have hk₁_pos : 0 < k₁ := hk₁; have hk₂_pos : 0 < k₂ := hk₂
  have hk_pos : 0 < a * k₁ + b * k₂ := by nlinarith
  have hV_top : ∀ k ≥ 0, valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊤ :=
    fun _ hk ↦ (rck_valueFunction_lt_top hδ₀ hδ₁ hu_top hu_mono hF_mono hF_zero hF_limsup hk).ne
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := exists_bound_of_limsup_div_lt_one hF_limsup
  let K_max : ℝ := max K₀ (max k₁ k₂)
  have hK_max_pos : 0 < K_max := lt_of_lt_of_le hK₀_pos (le_max_left _ _)
  have hK_max : ∀ z ≥ K_max, F z ≤ z := fun z hz ↦ hK₀ z (le_trans (le_max_left _ _) hz)
  have hFK_nonneg : 0 ≤ F K_max := rck_nonneg_of_mono_zero hF_mono hF_zero hK_max_pos.le
  simp only [smul_eq_mul]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hex_path : ∀ k > 0, ∃ π ∈ feasiblePaths rckStateSet (rckCorr F) k,
      ((valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F) k - ε : ℝ) : EReal) <
        discountedUtility δ (rckReward u F) π := fun k hk ↦
    exists_mem_feasiblePaths_lt_of_lt_valueFunction (by
      rw [← coe_valueFunctionReal_eq (hV_bot k hk) (hV_top k hk.le), EReal.coe_lt_coe_iff]
      linarith)
  obtain ⟨π₁, hπ₁, hU₁_gt⟩ := hex_path k₁ hk₁_pos; obtain ⟨π₂, hπ₂, hU₂_gt⟩ := hex_path k₂ hk₂_pos
  let π : ℕ → ℝ := fun t ↦ a * π₁ t + b * π₂ t; have hbox1 : π₁ ∈ rckFeasibleBox F K_max := fun t ↦
    ⟨rck_feasiblePaths_subset_box hF_mono hK_max hk₁_pos.le
      (le_trans (le_max_left k₁ k₂) (le_max_right K₀ _)) hπ₁ t,
      ((mem_feasiblePaths_rck_iff hk₁_pos.le).1 hπ₁).2 t⟩
  have hbox2 : π₂ ∈ rckFeasibleBox F K_max := fun t ↦
    ⟨rck_feasiblePaths_subset_box hF_mono hK_max hk₂_pos.le
      (le_trans (le_max_right k₁ k₂) (le_max_right K₀ _)) hπ₂ t,
      ((mem_feasiblePaths_rck_iff hk₂_pos.le).1 hπ₂).2 t⟩
  have hπ_feas : π ∈ feasiblePaths rckStateSet (rckCorr F) (a * k₁ + b * k₂) :=
    (mem_feasiblePaths_rck_iff hk_pos.le).2 ⟨by simp [π, hπ₁.1, hπ₂.1], fun t ↦ by
      have hF_le := hF_conc.2 (hbox1 t).1.1 (hbox2 t).1.1 ha hb hab
      simp only [smul_eq_mul] at hF_le
      have := mul_le_mul_of_nonneg_left (hbox1 t).2.2 ha
      have := mul_le_mul_of_nonneg_left (hbox2 t).2.2 hb
      exact ⟨by dsimp [π]; nlinarith [(hbox1 t).2.1, (hbox2 t).2.1], by dsimp [π]; linarith⟩⟩
  have hbox : π ∈ rckFeasibleBox F K_max := fun t ↦
    ⟨rck_feasiblePaths_subset_box hF_mono hK_max hk_pos.le (by
      have := mul_le_mul_of_nonneg_left (le_max_left k₁ k₂) ha
      have := mul_le_mul_of_nonneg_left (le_max_right k₁ k₂) hb
      exact (by nlinarith : a * k₁ + b * k₂ ≤ max k₁ k₂).trans (le_max_right K₀ _)) hπ_feas t,
      ((mem_feasiblePaths_rck_iff hk_pos.le).1 hπ_feas).2 t⟩
  have hM_ne_bot : u (F K_max) ≠ ⊥ := fun hbot ↦ by
    have hw0 : rckReward u F (π₁ 0, π₁ 1) = ⊥ := le_bot_iff.1
      ((rck_reward_le_box_top hu_mono hF_mono hF_zero hK_max_pos.le hbox1 0).trans_eq hbot)
    exact ne_bot_of_gt hU₁_gt (by
      rw [discountedUtility_tailPath hδ₀ (by rw [hw0]; simp), hw0, EReal.bot_add])
  have hM_eq : (((u (F K_max)).toReal : ℝ) : EReal) = u (F K_max) :=
    EReal.coe_toReal (hu_top _ hFK_nonneg) hM_ne_bot
  have htend_box : ∀ {σ : ℕ → ℝ}, σ ∈ rckFeasibleBox F K_max →
      Tendsto (discountedPartialSum δ (rckReward u F) σ) atTop
        (𝓝 (discountedUtility δ (rckReward u F) σ)) := fun hσ ↦
    tendsto_discountedPartialSum_of_le_const hδ₀.le hδ₁ fun t ↦
      hM_eq ▸ rck_reward_le_box_top hu_mono hF_mono hF_zero hK_max_pos.le hσ t
  have hps_le : ∀ N, (a : EReal) * discountedPartialSum δ (rckReward u F) π₁ N +
      (b : EReal) * discountedPartialSum δ (rckReward u F) π₂ N ≤
      discountedPartialSum δ (rckReward u F) π N := fun N ↦ by induction N with
    | zero => simp
    | succ n ih =>
      rw [discountedPartialSum_succ, discountedPartialSum_succ, discountedPartialSum_succ,
        EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha) (EReal.coe_ne_top _),
        EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hb) (EReal.coe_ne_top _),
        add_add_add_comm]; refine add_le_add ih ?_
      rw [stepReward_def, stepReward_def, stepReward_def, ← mul_assoc, ← mul_assoc,
        mul_comm (a : EReal), mul_comm (b : EReal), mul_assoc, mul_assoc,
        ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.2 (pow_nonneg hδ₀.le n))
          (EReal.coe_ne_top _)]
      refine mul_le_mul_of_nonneg_left ?_ (EReal.coe_nonneg.2 (pow_nonneg hδ₀.le n))
      have hF_le := hF_conc.2 (hbox1 n).1.1 (hbox2 n).1.1 ha hb hab
      simp only [smul_eq_mul] at hF_le
      have hc1 : 0 ≤ F (π₁ n) - π₁ (n + 1) := sub_nonneg.2 (hbox1 n).2.2
      have hc2 : 0 ≤ F (π₂ n) - π₂ (n + 1) := sub_nonneg.2 (hbox2 n).2.2
      exact (hu_conc _ hc1 _ hc2 a b ha hb hab).trans
        (hu_mono (Set.mem_Ici.2 (by nlinarith)) (Set.mem_Ici.2 (sub_nonneg.2 (hbox n).2.2))
          (by dsimp [π]; linarith))
  have hsum_tend := (EReal.continuousAt_add
    (.inl ((EReal.mul_ne_top _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.2 ha),
      .inl (EReal.coe_ne_top _), .inr ((discountedUtility_le_valueFunction hπ₁).trans_lt
        (lt_top_iff_ne_top.2 (hV_top k₁ hk₁_pos.le))).ne⟩))
    (.inr ((EReal.mul_ne_top _ _).2 ⟨.inl (EReal.coe_ne_bot _), .inl (EReal.coe_nonneg.2 hb),
      .inl (EReal.coe_ne_top _), .inr ((discountedUtility_le_valueFunction hπ₂).trans_lt
        (lt_top_iff_ne_top.2 (hV_top k₂ hk₂_pos.le))).ne⟩))).tendsto.comp
    (((continuousAt_ereal_pos_mul ha_pos _).tendsto.comp (htend_box hbox1)).prodMk_nhds
      ((continuousAt_ereal_pos_mul hb_pos _).tendsto.comp (htend_box hbox2)))
  have hleE : ((a * valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F) k₁ +
      b * valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F) k₂ - ε : ℝ) : EReal) ≤
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) (a * k₁ + b * k₂) := by
    rw [show ((a * valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F) k₁ +
        b * valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F) k₂ - ε : ℝ) : EReal) =
        (a : EReal) *
          ((valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F) k₁ - ε : ℝ) : EReal) +
        (b : EReal) *
          ((valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F) k₂ - ε : ℝ) : EReal) by
        rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]; nlinarith]
    exact (add_le_add (mul_le_mul_of_nonneg_left hU₁_gt.le (EReal.coe_nonneg.2 ha))
      (mul_le_mul_of_nonneg_left hU₂_gt.le (EReal.coe_nonneg.2 hb))).trans
      ((le_of_tendsto_of_tendsto hsum_tend (htend_box hbox) (Eventually.of_forall hps_le)).trans
        (discountedUtility_le_valueFunction hπ_feas))
  rw [← coe_valueFunctionReal_eq (hV_bot _ hk_pos) (hV_top _ hk_pos.le),
    EReal.coe_le_coe_iff] at hleE; linarith

/-- When `u 0 = ⊥`, `F 0 = 0`, and `V̄(k̄)` is finite, zero capital is never optimal
(`0 ∉ G(k̄)`). -/
theorem rck_zero_notMem_policyCorr_of_bot (hδ₀ : 0 < δ)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu0 : u 0 = ⊥) (hF_zero : F 0 = 0)
    {kBar : ℝ} (hkBar : 0 ≤ kBar)
    (hV_bot : valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar ≠ ⊥)
    (hV_top : valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar ≠ ⊤) :
    (0 : ℝ) ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := fun h0 ↦ by
  have hV0 : valueFunction rckStateSet (rckCorr F) δ (rckReward u F) 0 = ⊥ := by
    refine le_bot_iff.1 (iSup₂_le fun π hπ ↦ ?_)
    have hstep0 := ((mem_feasiblePaths_rck_iff le_rfl).1 hπ).2 0
    have hw0 : rckReward u F (π 0, π 1) = ⊥ := by
      rw [rckReward_apply, hπ.1, le_antisymm (by rw [hπ.1, hF_zero] at hstep0; exact hstep0.2)
        hstep0.1, hF_zero, sub_self, hu0]
    rw [discountedUtility_tailPath hδ₀ (by rw [hw0]; simp), hw0, EReal.bot_add]
  exact (reward_ne_bot_and_valueFunction_ne_of_mem_policyCorr hδ₀
    (by rw [closure_rckStateSet]; exact hkBar)
    (fun z hz ↦ hu_top _ (sub_nonneg.2 (mem_rckCorr_iff.1 hz).2)) hV_bot hV_top h0).2.2.1 hV0

/-- When `u 0 = ⊥` and `V̄(k̄)` is finite, zero consumption (`k' = F(k̄)`) is never optimal:
`F(k̄) ∉ G(k̄)`. -/
theorem rck_prod_notMem_policyCorr_of_bot (hδ₀ : 0 < δ)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu0 : u 0 = ⊥) {kBar : ℝ} (hkBar : 0 ≤ kBar)
    (hV_bot : valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar ≠ ⊥)
    (hV_top : valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar ≠ ⊤) :
    F kBar ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := fun hF ↦
  (reward_ne_bot_and_valueFunction_ne_of_mem_policyCorr hδ₀
    (by rw [closure_rckStateSet]; exact hkBar)
    (fun z hz ↦ hu_top _ (sub_nonneg.2 (mem_rckCorr_iff.1 hz).2)) hV_bot hV_top hF).1
    (by simp [rckReward_apply, hu0])

/-- When `u 0 > -∞`, `u` is concave on `[0, ∞)` and differentiable on `(0, ∞)` satisfying the Inada
condition `u'(c) → +∞` as `c → 0⁺`, and `F(k) > k` near `0`, zero capital is never optimal:
`0 ∉ G(k̄)` for every `k̄ > 0`. -/
theorem rck_zero_notMem_policyCorr_of_inada (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_bot : u 0 ≠ ⊥) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_conc : ConcaveOn ℝ (Set.Ici 0) (fun c ↦ (u c).toReal))
    (hu_diff : ∀ c > 0, DifferentiableAt ℝ (fun c ↦ (u c).toReal) c)
    (hu_inada : Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop)
    (hF_cont : ContinuousOn F (Set.Ici 0)) (hF_mono : MonotoneOn F (Set.Ici 0)) (hF_zero : F 0 = 0)
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k) {kBar : ℝ} (hkBar : 0 < kBar) :
    (0 : ℝ) ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := by
  have hu_fin : ∀ c ≥ 0, u c ≠ ⊥ ∧ u c ≠ ⊤ := fun c hc ↦
    ⟨ne_bot_of_le_ne_bot hu_bot (hu_mono Set.self_mem_Ici (Set.mem_Ici.2 hc) hc), hu_top c hc⟩
  obtain ⟨εStar, hεStar, hgt⟩ := hF_gt; have hFkBar_pos : 0 < F kBar :=
    ((lt_min hεStar hkBar).trans (hgt _ ⟨lt_min hεStar hkBar, min_le_left _ _⟩)).trans_le
      (hF_mono (lt_min hεStar hkBar).le hkBar.le (min_le_right _ _))
  have hF_nhdsGT : Tendsto F (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨(by
      simpa [hF_zero] using (hF_cont 0 Set.self_mem_Ici).tendsto :
      Tendsto F (𝓝[≥] 0) (𝓝 0)).mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self), by
    filter_upwards [Ioo_mem_nhdsGT hεStar] with ε ⟨hε₀, hε₁⟩
    exact hε₀.trans (hgt ε ⟨hε₀, hε₁.le⟩)⟩
  let M : ℝ := deriv (fun c ↦ (u c).toReal) (F kBar / 2) / δ
  obtain ⟨ε, hε_gt, hε_pos, hε_lt⟩ := (((hu_inada.comp hF_nhdsGT).eventually
    (eventually_gt_atTop (max M 0))).and
    (Ioo_mem_nhdsGT (lt_min hεStar (half_pos hFkBar_pos)))).exists
  have hFε_gt : ε < F ε := hgt ε ⟨hε_pos, (hε_lt.trans_le (min_le_left _ _)).le⟩
  have hFε_pos : 0 < F ε := hε_pos.trans hFε_gt
  have hc_pos : 0 < F kBar - ε := by linarith [hε_lt.trans_le (min_le_right _ _)]
  have hderiv_gt : deriv (fun c ↦ (u c).toReal) (F kBar / 2) <
      δ * deriv (fun c ↦ (u c).toReal) (F ε) := by
    have hM : M < deriv (fun c ↦ (u c).toReal) (F ε) := lt_of_le_of_lt (le_max_left M 0) hε_gt
    dsimp only [M] at hM; rwa [div_lt_iff₀ hδ₀, mul_comm] at hM
  have hderiv_anti : deriv (fun c ↦ (u c).toReal) (F kBar - ε) ≤
      deriv (fun c ↦ (u c).toReal) (F kBar / 2) :=
    (hu_conc.subset Set.Ioi_subset_Ici_self (convex_Ioi (0 : ℝ))).antitoneOn_deriv
      (fun x hx ↦ hu_diff x hx) (half_pos hFkBar_pos) hc_pos
      (by linarith [hε_lt.trans_le (min_le_right _ _)])
  have hleft : (u (F kBar)).toReal - (u (F kBar - ε)).toReal ≤
      deriv (fun c ↦ (u c).toReal) (F kBar - ε) * ε := by
    have hs := hu_conc.slope_le_deriv (Set.mem_Ici.2 hc_pos.le) (Set.mem_Ici.2 hFkBar_pos.le)
      (by linarith) (hu_diff _ hc_pos)
    rwa [slope_def_field, show F kBar - (F kBar - ε) = ε by ring, div_le_iff₀ hε_pos] at hs
  have hright : deriv (fun c ↦ (u c).toReal) (F ε) * F ε ≤ (u (F ε)).toReal - (u 0).toReal := by
    have hs := hu_conc.deriv_le_slope Set.self_mem_Ici (Set.mem_Ici.2 hFε_pos.le) hFε_pos
      (hu_diff _ hFε_pos); rwa [slope_def_field, sub_zero, le_div_iff₀ hFε_pos] at hs
  have hstrict : (u (F kBar)).toReal - (u (F kBar - ε)).toReal <
      δ * ((u (F ε)).toReal - (u 0).toReal) :=
    calc (u (F kBar)).toReal - (u (F kBar - ε)).toReal
        ≤ deriv (fun c ↦ (u c).toReal) (F kBar - ε) * ε := hleft
      _ ≤ deriv (fun c ↦ (u c).toReal) (F kBar / 2) * ε :=
          mul_le_mul_of_nonneg_right hderiv_anti hε_pos.le
      _ < (δ * deriv (fun c ↦ (u c).toReal) (F ε)) * ε := mul_lt_mul_of_pos_right hderiv_gt hε_pos
      _ = δ * (deriv (fun c ↦ (u c).toReal) (F ε) * ε) := by ring
      _ ≤ δ * (deriv (fun c ↦ (u c).toReal) (F ε) * F ε) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hFε_gt.le (lt_of_le_of_lt (le_max_right M 0) hε_gt).le) hδ₀.le
      _ ≤ δ * ((u (F ε)).toReal - (u 0).toReal) := mul_le_mul_of_nonneg_left hright hδ₀.le
  have hV0 : valueFunction rckStateSet (rckCorr F) δ (rckReward u F) 0 =
      (((u 0).toReal / (1 - δ) : ℝ) : EReal) := by
    let z0 : ℕ → ℝ := fun _ ↦ 0
    have huniq : ∀ π ∈ feasiblePaths rckStateSet (rckCorr F) 0, π = z0 := fun π hπ ↦ by
      ext t; induction t with | zero => exact hπ.1 | succ t ih =>
        have hstep := ((mem_feasiblePaths_rck_iff le_rfl).1 hπ).2 t
        have hzt : π t = 0 := ih; rw [hzt, hF_zero] at hstep; exact le_antisymm hstep.2 hstep.1
    have hz0_U : discountedUtility δ (rckReward u F) z0 = (((u 0).toReal / (1 - δ) : ℝ) : EReal) :=
      le_antisymm (discountedUtility_le_of_le_const hδ₀.le hδ₁ fun _ ↦ by
        simp [rckReward_apply, z0, hF_zero, EReal.coe_toReal (hu_top 0 le_rfl) hu_bot])
        (le_discountedUtility_of_ge_const hδ₀.le hδ₁ fun _ ↦ by
        simp [rckReward_apply, z0, hF_zero, EReal.coe_toReal (hu_top 0 le_rfl) hu_bot])
    exact le_antisymm (iSup₂_le fun π hπ ↦ by rw [huniq π hπ, hz0_U])
      (hz0_U ▸ discountedUtility_le_valueFunction
        ((mem_feasiblePaths_rck_iff le_rfl).2 ⟨rfl, fun _ ↦ by simp [z0, hF_zero]⟩))
  have hVε_ge : u (F ε) + ((δ : ℝ) : EReal) *
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) 0 ≤
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) ε := by
    simpa [bellmanObj_apply, rckReward_apply] using le_valueFunction_bellman (W := rckStateSet)
      (Γ := rckCorr F) (δ := δ) (w := rckReward u F) (x := ε) (y := 0) hδ₀
      (by rw [closure_rckStateSet]; exact hε_pos.le) ⟨le_rfl, hFε_pos.le⟩
      (by simp only [rckReward_apply, sub_zero]; exact hu_top _ hFε_pos.le)
  intro h0_mem; have hmax := (mem_policyCorr_iff.1 h0_mem).2 ε ⟨hε_pos.le, by linarith⟩
  have hstep1 : rckReward u F (kBar, 0) +
      ((δ : ℝ) : EReal) * valueFunction rckStateSet (rckCorr F) δ (rckReward u F) 0 <
      rckReward u F (kBar, ε) + ((δ : ℝ) : EReal) * (u (F ε) + ((δ : ℝ) : EReal) *
        valueFunction rckStateSet (rckCorr F) δ (rckReward u F) 0) := by
    simp only [rckReward_apply, sub_zero, hV0]
    rw [← EReal.coe_toReal (hu_fin _ hFkBar_pos.le).2 (hu_fin _ hFkBar_pos.le).1,
      ← EReal.coe_toReal (hu_fin _ hc_pos.le).2 (hu_fin _ hc_pos.le).1,
      ← EReal.coe_toReal (hu_fin _ hFε_pos.le).2 (hu_fin _ hFε_pos.le).1]; norm_cast
    have hgeom : δ * ((u 0).toReal / (1 - δ)) =
        δ * (u 0).toReal + δ * (δ * ((u 0).toReal / (1 - δ))) := by
      field_simp [sub_ne_zero.2 hδ₁.ne']; ring
    linarith
  exact not_lt_of_ge hmax (hstep1.trans_le (add_le_add_right
    (mul_le_mul_of_nonneg_left hVε_ge (EReal.coe_nonneg.2 hδ₀.le)) _))

/-- When `u 0 > -∞`, `u` is concave on `[0, ∞)` and differentiable on `(0, ∞)` with Inada
condition `u'(c) → +∞` as `c → 0⁺`, `F(k) > k` near `0`, and `V̄` is finite and concave on
`(0, ∞)`, zero consumption (`k' = F(k̄)`) is never optimal: `F(k̄) ∉ G(k̄)` for every `k̄ > 0`. -/
theorem rck_prod_notMem_policyCorr_of_inada (hδ₀ : 0 < δ)
    (hu_top : ∀ c ≥ 0, u c ≠ ⊤) (hu_bot : u 0 ≠ ⊥) (hu_mono : MonotoneOn u (Set.Ici 0))
    (hu_conc : ConcaveOn ℝ (Set.Ici 0) (fun c ↦ (u c).toReal))
    (hu_diff : ∀ c > 0, DifferentiableAt ℝ (fun c ↦ (u c).toReal) c)
    (hu_inada : Tendsto (deriv (fun c ↦ (u c).toReal)) (𝓝[>] 0) atTop)
    (hF_mono : MonotoneOn F (Set.Ici 0))
    (hF_gt : ∃ εStar > (0 : ℝ), ∀ k ∈ Set.Ioc 0 εStar, k < F k)
    (hV_fin : ∀ k > 0, valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊥ ∧
      valueFunction rckStateSet (rckCorr F) δ (rckReward u F) k ≠ ⊤)
    (hV_conc : ConcaveOn ℝ (Set.Ioi 0)
      (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)))
    {kBar : ℝ} (hkBar : 0 < kBar) :
    F kBar ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar := by
  let VReal : ℝ → ℝ := valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)
  have hu_fin : ∀ c ≥ 0, u c ≠ ⊥ ∧ u c ≠ ⊤ := fun c hc ↦
    ⟨ne_bot_of_le_ne_bot hu_bot (hu_mono Set.self_mem_Ici (Set.mem_Ici.2 hc) hc), hu_top c hc⟩
  obtain ⟨εStar, hεStar, hgt⟩ := hF_gt; have hFkBar_pos : 0 < F kBar :=
    ((lt_min hεStar hkBar).trans (hgt _ ⟨lt_min hεStar hkBar, min_le_left _ _⟩)).trans_le
      (hF_mono (lt_min hεStar hkBar).le hkBar.le (min_le_right _ _))
  have hhalf_pos : 0 < F kBar / 2 := half_pos hFkBar_pos
  let L : ℝ := (VReal (F kBar) - VReal (F kBar / 2)) / (F kBar / 2)
  obtain ⟨ε', hε'_gt, hε'_pos, hε'_lt⟩ := ((hu_inada.eventually (eventually_gt_atTop (δ * L))).and
    (Ioo_mem_nhdsGT hhalf_pos)).exists
  have hrem_pos : 0 < F kBar - ε' := by linarith
  have hV_lip : VReal (F kBar) - VReal (F kBar - ε') ≤ L * ε' := by
    let t : ℝ := ε' / (F kBar / 2)
    have hc : t * VReal (F kBar / 2) + (1 - t) * VReal (F kBar) ≤ VReal (F kBar - ε') := by
      have h := hV_conc.2 hhalf_pos hFkBar_pos (div_nonneg hε'_pos.le hhalf_pos.le)
        (sub_nonneg.2 ((div_le_one hhalf_pos).2 hε'_lt.le)) (add_sub_cancel _ _)
      simp only [smul_eq_mul] at h; rwa [show t * (F kBar / 2) + (1 - t) * F kBar =
        F kBar - ε' by dsimp only [t]; field_simp [hhalf_pos.ne']; ring] at h
    have hcalc : L * ε' = t * (VReal (F kBar) - VReal (F kBar / 2)) := by dsimp only [L, t]; ring
    linarith
  have hu_ge : deriv (fun c ↦ (u c).toReal) ε' * ε' ≤ (u ε').toReal - (u 0).toReal := by
    have hs := hu_conc.deriv_le_slope Set.self_mem_Ici (Set.mem_Ici.2 hε'_pos.le) hε'_pos
      (hu_diff _ hε'_pos)
    rwa [slope_def_field, sub_zero, le_div_iff₀ hε'_pos] at hs
  have hstrict : (u 0).toReal + δ * VReal (F kBar) <
      (u ε').toReal + δ * VReal (F kBar - ε') := by
    have := mul_le_mul_of_nonneg_left hV_lip hδ₀.le
    have := mul_lt_mul_of_pos_right hε'_gt hε'_pos; linarith
  intro hF_mem
  have hmax := (mem_policyCorr_iff.1 hF_mem).2 (F kBar - ε') ⟨hrem_pos.le, by linarith⟩
  have hlt_obj : rckReward u F (kBar, F kBar) +
      ((δ : ℝ) : EReal) * valueFunction rckStateSet (rckCorr F) δ (rckReward u F) (F kBar) <
      rckReward u F (kBar, F kBar - ε') + ((δ : ℝ) : EReal) *
        valueFunction rckStateSet (rckCorr F) δ (rckReward u F) (F kBar - ε') := by
    simp only [rckReward_apply, sub_self, sub_sub_cancel]
    rw [← EReal.coe_toReal (hu_fin 0 le_rfl).2 (hu_fin 0 le_rfl).1,
      ← EReal.coe_toReal (hu_fin ε' hε'_pos.le).2 (hu_fin ε' hε'_pos.le).1,
      ← coe_valueFunctionReal_eq (hV_fin _ hFkBar_pos).1 (hV_fin _ hFkBar_pos).2,
      ← coe_valueFunctionReal_eq (hV_fin _ hrem_pos).1 (hV_fin _ hrem_pos).2]; norm_cast
  exact not_lt_of_ge hmax hlt_obj

/-- Barrier function `H(k, k') = -k' * (F(k) - k')` certifying interior optimality in the RCK
model (`sagara2.tex` Section 3.3, line 517). -/
def rckBarrier (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := -p.2 * (F p.1 - p.2)
/-- Definitional unfolding of `DynamicProgramming.rckBarrier`. -/
theorem rckBarrier_def (F : ℝ → ℝ) (p : ℝ × ℝ) : rckBarrier F p = -p.2 * (F p.1 - p.2) := rfl
@[simp, grind =] theorem rckBarrier_apply (F : ℝ → ℝ) (p : ℝ × ℝ) :
    rckBarrier F p = -p.2 * (F p.1 - p.2) := rfl
/-- Continuity of `rckBarrier F` on `Set.Ici 0 ×ˢ Set.univ` when `F` is continuous on `[0, ∞)`. -/
theorem rckBarrier_continuousOn (hF_cont : ContinuousOn F (Set.Ici 0)) :
    ContinuousOn (rckBarrier F) (Set.Ici 0 ×ˢ Set.univ) :=
  continuous_snd.neg.continuousOn.mul
    ((hF_cont.comp continuous_fst.continuousOn fun _ hp ↦ (Set.mem_prod.1 hp).1).sub
      continuous_snd.continuousOn)
/-- Nonpositivity of `H(k, k') ≤ 0` implies feasibility `k' ∈ [0, F(k)]` whenever `0 ≤ F k`. -/
theorem rckBarrier_nonpos_imp_mem {k k' : ℝ} (hF : 0 ≤ F k) (hH : rckBarrier F (k, k') ≤ 0) :
    k' ∈ rckCorr F k := by
  have hprod : 0 ≤ k' * (F k - k') := by simp only [rckBarrier_apply] at hH; linarith
  rcases mul_nonneg_iff.1 hprod with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, by linarith⟩
  · exact ⟨by linarith, by linarith⟩
/-- Whenever neither boundary endpoint `0` nor `F(k̄)` belongs to `G(k̄)`, the barrier function
`rckBarrier F` is strictly negative on `{k̄} × G(k̄)`. -/
theorem rck_interior_barrier_lt_zero {kBar : ℝ}
    (h0 : (0 : ℝ) ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar)
    (hF : F kBar ∉ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar) :
    ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
      rckBarrier F (kBar, k') < 0 := fun k' hk' ↦ by
  have hmem := policyCorr_subset rckStateSet (rckCorr F) δ (rckReward u F) kBar hk'
  have hk'_pos : 0 < k' := lt_of_le_of_ne hmem.1 fun heq ↦ h0 (heq ▸ hk')
  have hk'_lt : k' < F kBar := lt_of_le_of_ne hmem.2 fun heq ↦ hF (heq ▸ hk')
  simp only [rckBarrier_apply]; nlinarith

/-- End-to-end witness for the flagship logarithmic CRRA + Cobb–Douglas RCK model
(`u = crraUtilityEReal 1`, `F(k) = k^(1/2) + (1/2) * k`, `δ = 1/2`): verifies Proposition 8,
policy correspondence regularity, concavity of `V̄`, interior optimality (`0, F(k̄) ∉ G(k̄)`),
and strict negativity of the barrier `H(k̄, k') = -k' * (F(k̄) - k')` on `G(k̄)`. -/
theorem crra_log_cobbDouglas_prop7_witness :
    let u := crraUtilityEReal 1; let F := rckProduction (cobbDouglas (1 / 2)) (1 / 2)
    let δ : ℝ := 1 / 2
    (∀ kBar ≥ 0,
      (∃ kStar : ℕ → ℝ, IsOptimalPath rckStateSet (rckCorr F) δ (rckReward u F) kBar kStar) ∧
        valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar < ⊤) ∧
      ContinuousOn (valueFunction rckStateSet (rckCorr F) δ (rckReward u F)) (Set.Ici 0) ∧
      (∀ kBar > 0, valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar ≠ ⊥ ∧
        valueFunction rckStateSet (rckCorr F) δ (rckReward u F) kBar ≠ ⊤) ∧
      (∀ k ≥ 0, (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) k).Nonempty ∧
        IsCompact (policyCorr rckStateSet (rckCorr F) δ (rckReward u F) k)) ∧
      UpperHemicontinuousOn (policyCorr rckStateSet (rckCorr F) δ (rckReward u F)) (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) ∧
      ∀ kBar > 0, ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        rckBarrier F (kBar, k') < 0 := by
  intro u F δ; have hδ₀ : (0 : ℝ) < δ := by norm_num [δ]
  have hδ₁ : δ < 1 := by norm_num [δ]
  have hu_top : ∀ c ≥ 0, u c ≠ ⊤ := fun c _ ↦ crraUtilityEReal_ne_top 1 c
  have hu_smono : StrictMonoOn u (Set.Ici 0) := crraUtilityEReal_strictMonoOn 1
  obtain ⟨hF_cont, hF_mono, hF_zero, _, hF_limsup, hF_gt, hF_conc⟩ :=
    cobbDouglas_rckProduction_prop7_hypotheses (a := 1 / 2) (d := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, hex, hV_cont, hV_fin_imp⟩ := rck_prop7 hδ₀ hδ₁ hu_top
    (crraUtilityEReal_continuousOn zero_lt_one) hu_smono hF_cont hF_mono hF_zero hF_limsup
  have hV_fin := hV_fin_imp hF_gt
  obtain ⟨hG_ne, hG_cpt, hG_uhc⟩ := rck_policyCorr_nonempty_compact_uhc hδ₀ hδ₁ hu_top
    (crraUtilityEReal_continuousOn zero_lt_one) hu_smono.monotoneOn hF_cont hF_mono hF_zero
    hF_limsup
  have hu0 : u 0 = ⊥ := crraUtilityEReal_of_nonpos_of_one_le le_rfl le_rfl
  exact ⟨hex, hV_cont, hV_fin, fun k hk ↦ ⟨hG_ne k hk, hG_cpt k hk⟩, hG_uhc,
    rck_valueFunction_concaveOn hδ₀ hδ₁ hu_top hu_smono.monotoneOn
      (crraUtilityEReal_concave zero_lt_one) hF_mono hF_zero hF_conc hF_limsup
      fun k hk ↦ (hV_fin k hk).1,
    fun kBar hkBar ↦ rck_interior_barrier_lt_zero
      (rck_zero_notMem_policyCorr_of_bot hδ₀ hu_top hu0 hF_zero hkBar.le (hV_fin kBar hkBar).1
        (hV_fin kBar hkBar).2)
      (rck_prod_notMem_policyCorr_of_bot hδ₀ hu_top hu0 hkBar.le (hV_fin kBar hkBar).1
        (hV_fin kBar hkBar).2)⟩

/-- End-to-end witness for the finite-at-zero CRRA + Cobb–Douglas RCK model
(`u = crraUtilityEReal (1/2)`, `F(k) = k^(1/2) + (1/2) * k`, `δ = 1/2`), exercising the
`u 0 > -∞` Inada interior-optimality branch (`rck_zero_notMem_policyCorr_of_inada` and
`rck_prod_notMem_policyCorr_of_inada`). -/
theorem crra_sqrt_cobbDouglas_prop7_witness :
    let u := crraUtilityEReal (1 / 2); let F := rckProduction (cobbDouglas (1 / 2)) (1 / 2)
    let δ : ℝ := 1 / 2
    u 0 ≠ ⊥ ∧ ContinuousOn (valueFunction rckStateSet (rckCorr F) δ (rckReward u F)) (Set.Ici 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) (valueFunctionReal rckStateSet (rckCorr F) δ (rckReward u F)) ∧
      ∀ kBar > 0, ∀ k' ∈ policyCorr rckStateSet (rckCorr F) δ (rckReward u F) kBar,
        rckBarrier F (kBar, k') < 0 := by
  intro u F δ; have hθ₀ : (0 : ℝ) < 1 / 2 := by norm_num
  have hθ₁ : (1 / 2 : ℝ) < 1 := by norm_num
  have hδ₀ : (0 : ℝ) < δ := by norm_num [δ]
  have hδ₁ : δ < 1 := by norm_num [δ]
  have hu_top : ∀ c ≥ 0, u c ≠ ⊤ := fun c _ ↦ crraUtilityEReal_ne_top (1 / 2) c
  have hu0 : u 0 ≠ ⊥ := by rw [show u 0 = ((-1 / (1 - (1 / 2 : ℝ)) : ℝ) : EReal) from
    crraUtilityEReal_of_nonpos_of_lt_one le_rfl hθ₁]; exact EReal.coe_ne_bot _
  have hu_smono : StrictMonoOn u (Set.Ici 0) := crraUtilityEReal_strictMonoOn (1 / 2)
  obtain ⟨hF_cont, hF_mono, hF_zero, _, hF_limsup, hF_gt, hF_conc⟩ :=
    cobbDouglas_rckProduction_prop7_hypotheses (a := 1 / 2) (d := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, hV_cont, hV_fin_imp⟩ := rck_prop7 hδ₀ hδ₁ hu_top
    (crraUtilityEReal_continuousOn hθ₀) hu_smono hF_cont hF_mono hF_zero hF_limsup
  have hV_fin := hV_fin_imp hF_gt
  have hV_conc := rck_valueFunction_concaveOn hδ₀ hδ₁ hu_top hu_smono.monotoneOn
    (crraUtilityEReal_concave hθ₀) hF_mono hF_zero hF_conc hF_limsup fun k hk ↦ (hV_fin k hk).1
  have huReal_eq : ∀ c ≥ 0, (u c).toReal = crraUtility (1 / 2) c := fun c hc ↦ by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · rw [show u 0 = ((-1 / (1 - (1 / 2 : ℝ)) : ℝ) : EReal) from
        crraUtilityEReal_of_nonpos_of_lt_one le_rfl hθ₁, EReal.toReal_coe,
        crraUtility_of_ne_one hθ₁.ne, Real.zero_rpow (by norm_num)]; norm_num
    · rw [show u c = (crraUtility (1 / 2) c : EReal) from crraUtilityEReal_of_pos (1 / 2) hc_pos,
        EReal.toReal_coe]
  have huReal_conc : ConcaveOn ℝ (Set.Ici 0) (fun c ↦ (u c).toReal) :=
    (crraUtility_strictConcaveOn_Ici hθ₀ hθ₁).concaveOn.congr fun c hc ↦ (huReal_eq c hc).symm
  have huReal_ev : ∀ c > 0, (fun x ↦ (u x).toReal) =ᶠ[𝓝 c] crraUtility (1 / 2) := fun c hc ↦ by
    filter_upwards [Ioi_mem_nhds hc] with x hx; exact huReal_eq x hx.le
  have huReal_diff : ∀ c > 0, DifferentiableAt ℝ (fun x ↦ (u x).toReal) c := fun c hc ↦
    ((hasDerivAt_crraUtility (1 / 2) hc).congr_of_eventuallyEq (huReal_ev c hc)).differentiableAt
  have huReal_inada : Tendsto (deriv (fun x ↦ (u x).toReal)) (𝓝[>] 0) atTop := by
    refine (tendsto_rpow_neg_nhdsGT_zero hθ₀).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with c hc
    exact ((hasDerivAt_crraUtility (1 / 2) hc).congr_of_eventuallyEq (huReal_ev c hc)).deriv.symm
  exact ⟨hu0, hV_cont, hV_conc, fun kBar hkBar ↦ rck_interior_barrier_lt_zero
    (rck_zero_notMem_policyCorr_of_inada hδ₀ hδ₁ hu_top hu0 hu_smono.monotoneOn huReal_conc
      huReal_diff huReal_inada hF_cont hF_mono hF_zero hF_gt hkBar)
    (rck_prod_notMem_policyCorr_of_inada hδ₀ hu_top hu0 hu_smono.monotoneOn huReal_conc
      huReal_diff huReal_inada hF_mono hF_gt hV_fin hV_conc hkBar)⟩
end ConcaveRCKAndBarrier
end DynamicProgramming
end

end Papers.arxiv_2509_17103
