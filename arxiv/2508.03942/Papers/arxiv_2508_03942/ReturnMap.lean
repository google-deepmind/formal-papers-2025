module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kowalczyk, Jan Sieber, "Dynamics of
   singularly perturbed sliding flow in Filippov systems", arXiv:2508.03942,
   https://arxiv.org/abs/2508.03942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03942.Classification

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# General Return Map for the Repelling Sliding Case

Formalizes Lemma 4 and the skew-product Poincaré
return map `R = (R_x, R_y)` of Section 5 (`main.tex:791–928`) of
`arXiv:2508.03942` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact truncated flows and switching functionals**: explicit affine/exponential identities
   for `flowXPlus`, `flowXMinus`, `flowYPlus`, `flowYMinus`, `switchAlongPlus`, and
   `switchAlongMinus`, plus verification of the sign discrepancy in `main.tex:837`
   (`switchAlongMinus_deriv_zero_ne_printed`).
2. **First positive excursion times**: existence, positivity, strict sign on `(0, t_±)`, and
   first-return derivative inequalities for `tMinus` and `tPlus`.
3. **Skew-product return map (`Lemma 4`)**: `returnTimeMinus`,
   `returnTimePlus`, `returnMapX`, `returnMapY`, `returnMap`, invariance of `ℋ₀⁺` and
   `ℋ_{0,y}⁺`, and the explicit exponential representation `returnMapY_eq_formula`.

## Main declarations

* `Papers.arxiv_2508_03942.LinearizedSlowFast.switchAlongMinus_deriv_zero_ne_printed`.
* `Papers.arxiv_2508_03942.LinearizedSlowFast.tMinus`,
  `LinearizedSlowFast.tPlus`, `LinearizedSlowFast.returnTimeMinus`,
  `LinearizedSlowFast.returnTimePlus`, `LinearizedSlowFast.returnMapX`,
  `LinearizedSlowFast.returnMapY`, `LinearizedSlowFast.returnMap`,
  `LinearizedSlowFast.returnMap_mem_H0Plus`, `LinearizedSlowFast.mapsTo_returnMap`,
  `LinearizedSlowFast.mapsTo_returnMapY`, `LinearizedSlowFast.returnMapY_eq_formula`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 5 (`main.tex:791–928`): Lemma 4.

## Formalization notes

- In `main.tex:837` (Eq. (55)), `h_±(t; y)` is printed with `+` before
  `h_y^0 [g_y^0]^{-1} [e^{t g_y^0} - I][y - y_{sl,±}]`; the exact sign is `-`, proven in
  `LinearizedSlowFast.switchAlongMinus_deriv_zero_ne_printed`.
-/

public section

open Filter Set Topology

namespace Papers.arxiv_2508_03942

namespace LinearizedSlowFast

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### Explicit flow, switching, and first-zero helpers -/

omit [FiniteDimensional ℝ E] in
private lemma flowX_eq_of_hasDeriv {f : ℝ → E} {v : E} {x : E}
    (hf : ∀ s : ℝ, HasDerivAt f v s) (hf0 : f 0 = x) (t : ℝ) : f t = x + t • v := by
  let g : ℝ → E := fun s ↦ f s - (x + s • v)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ x + r • v) v s := by
      simpa [one_smul] using ((hasDerivAt_id s).smul_const v).const_add x
    exact ((hf s).fun_sub hlin).congr_deriv (sub_self v)
  exact sub_eq_zero.1 ((is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0).trans (by simp [g, hf0]))

theorem flowXPlus_eq (L : LinearizedSlowFast E F) (t : ℝ) (x : E) :
    L.flowXPlus t x = x + t • L.fPlus₀ :=
  flowX_eq_of_hasDeriv (L.hasDerivAt_flowXPlus x) (L.flowXPlus_zero x) t

theorem flowXMinus_eq (L : LinearizedSlowFast E F) (t : ℝ) (x : E) :
    L.flowXMinus t x = x + t • L.fMinus₀ :=
  flowX_eq_of_hasDeriv (L.hasDerivAt_flowXMinus x) (L.flowXMinus_zero x) t

private lemma flowY_eq_of_hasDeriv {f : ℝ → F} {A : F →L[ℝ] F} {ysl y : F}
    (hf : ∀ s : ℝ, HasDerivAt f (A (f s - ysl)) s) (hf0 : f 0 = y) (t : ℝ) :
    f t = ysl + NormedSpace.exp (t • A) (y - ysl) := by
  let g : ℝ → F := fun s ↦ NormedSpace.exp ((-s) • A) (f s - ysl)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
        (-(A * NormedSpace.exp ((-s) • A))) s := by
      have hexp := hasDerivAt_exp_smul_const' A (-s)
      have hcomp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp ((-r) • A))
          ((-1 : ℝ) • (A * NormedSpace.exp ((-s) • A))) s :=
        hexp.scomp s (hasDerivAt_neg s)
      simpa [neg_one_smul] using hcomp
    have h2 : HasDerivAt (fun r : ℝ ↦ f r - ysl) (A (f s - ysl)) s := (hf s).sub_const ysl
    have hclm := h1.clm_apply h2
    have hcomm : A (NormedSpace.exp ((-s) • A) (f s - ysl)) =
        NormedSpace.exp ((-s) • A) (A (f s - ysl)) := by
      have hc := (Commute.refl A).smul_left (-s) |>.exp_left.symm.eq
      have happ := congrArg (fun T : F →L[ℝ] F ↦ T (f s - ysl)) hc
      simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using happ
    refine hclm.congr_deriv ?_
    change -(A (NormedSpace.exp ((-s) • A) (f s - ysl))) +
      NormedSpace.exp ((-s) • A) (A (f s - ysl)) = 0
    rw [hcomm, neg_add_cancel]
  have hconst : g t = g 0 := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  have hg0 : g 0 = y - ysl := by
    simp [g, hf0]
  rw [hg0] at hconst
  have happly := congrArg (fun z : F ↦ NormedSpace.exp (t • A) z) hconst
  rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
    NormedSpace.exp_zero, one_apply_eq_self] at happly
  exact eq_add_of_sub_eq' happly

theorem flowYPlus_eq (L : LinearizedSlowFast E F) (t : ℝ) (y : F) :
    L.flowYPlus t y = L.yslPlus + NormedSpace.exp (t • L.gy₀) (y - L.yslPlus) :=
  flowY_eq_of_hasDeriv (fun s ↦ (L.hasDerivAt_flowYPlus y s).congr_deriv (by
    rw [map_sub, L.yslPlus_def, L.gy₀_gyInv])) (L.flowYPlus_zero y) t

theorem flowYMinus_eq (L : LinearizedSlowFast E F) (t : ℝ) (y : F) :
    L.flowYMinus t y = L.yslMinus + NormedSpace.exp (t • L.gy₀) (y - L.yslMinus) :=
  flowY_eq_of_hasDeriv (fun s ↦ (L.hasDerivAt_flowYMinus y s).congr_deriv (by
    rw [map_sub, L.yslMinus_def, L.gy₀_gyInv])) (L.flowYMinus_zero y) t

private lemma switchAlong_eq_of_flow (L : LinearizedSlowFast E F) {t h : ℝ} {v : E} {ysl y : F}
    (hh : ∀ x : E, L.switchFun (x + t • v) (ysl + NormedSpace.exp (t • L.gy₀) (y - ysl)) =
      L.switchFun x y + h) :
    h = t * L.hrdx₀ v - L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - ysl))) := by
  obtain ⟨x, hx⟩ := L.exists_switchFun_eq_zero y
  have h1 := hh x; rw [hx, zero_add] at h1; rw [← h1, switchFun_apply]
  have hy : ysl + NormedSpace.exp (t • L.gy₀) (y - ysl) =
      y + (NormedSpace.exp (t • L.gy₀) - 1) (y - ysl) := by
    simp only [sub_apply, one_apply_eq_self]; abel
  rw [hy, map_add, map_smul, smul_eq_mul, map_add, map_add]
  have hx0 : L.hrdx₀ x - L.hy₀ (L.gyInv y) = 0 := by simpa [switchFun_apply] using hx
  linarith

theorem switchAlongPlus_eq (L : LinearizedSlowFast E F) (t : ℝ) (y : F) :
    L.switchAlongPlus t y = t * L.hrdx₀ L.fPlus₀ -
      L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslPlus))) :=
  L.switchAlong_eq_of_flow fun x ↦ by
    simpa [L.flowXPlus_eq, L.flowYPlus_eq] using L.switchFun_flowPlus_eq x y t

theorem switchAlongMinus_eq (L : LinearizedSlowFast E F) (t : ℝ) (y : F) :
    L.switchAlongMinus t y = t * L.hrdx₀ L.fMinus₀ -
      L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslMinus))) :=
  L.switchAlong_eq_of_flow fun x ↦ by
    simpa [L.flowXMinus_eq, L.flowYMinus_eq] using L.switchFun_flowMinus_eq x y t

private lemma exists_pos_lt_zero_of_hasDerivAt {f : ℝ → ℝ} {c : ℝ}
    (hf0 : f 0 = 0) (hderiv : HasDerivAt f c 0) (hc : c < 0) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, f t < 0 := by
  have htend : Tendsto (fun t : ℝ ↦ (f t - f 0) / (t - 0)) (𝓝[≠] 0) (𝓝 c) :=
    (hasDerivAt_iff_tendsto_slope.1 hderiv).congr (fun s ↦ slope_def_field f 0 s)
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ, hδ, hball⟩ := htend (|c| / 2) (half_pos (abs_pos.2 hc.ne))
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hmem : t ∈ (({0}ᶜ) : Set ℝ) := Set.mem_compl_singleton_iff.2 (ne_of_gt ht.1)
  have hdist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2
  have hq := hball hmem hdist
  rw [Real.dist_eq, abs_lt] at hq
  have hneg : (f t - f 0) / (t - 0) < 0 := by
    have := abs_of_neg hc; linarith [hq.2]
  rwa [hf0, sub_zero, sub_zero, div_lt_iff₀ ht.1, zero_mul] at hneg

theorem nonpos_deriv_at_first_zero {f f' : ℝ → ℝ} {t₁ : ℝ}
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (ht₁ : 0 < t₁) (hft₁ : f t₁ = 0)
    (hlt : ∀ s ∈ Ioo 0 t₁, f s < 0) : 0 ≤ f' t₁ := by
  by_contra hgt; push Not at hgt
  have htend : Tendsto (fun s : ℝ ↦ (f s - f t₁) / (s - t₁)) (𝓝[≠] t₁) (𝓝 (f' t₁)) :=
    (hasDerivAt_iff_tendsto_slope.1 (hderiv t₁)).congr (fun s ↦ slope_def_field f t₁ s)
  rw [Metric.tendsto_nhdsWithin_nhds] at htend
  obtain ⟨δ', hδ', hball⟩ := htend (|f' t₁| / 2) (half_pos (abs_pos.2 hgt.ne))
  let s : ℝ := t₁ - min (t₁ / 2) (δ' / 2)
  have hs_pos : 0 < s := by have := min_le_left (t₁ / 2) (δ' / 2); dsimp [s]; linarith
  have hs_lt : s < t₁ := by
    have : 0 < min (t₁ / 2) (δ' / 2) := lt_min (by positivity) (by positivity)
    dsimp [s]; linarith
  have hdist : dist s t₁ < δ' := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs_lt)]
    have := min_le_right (t₁ / 2) (δ' / 2); dsimp [s]; linarith
  have hq := hball (Set.mem_compl_singleton_iff.2 (ne_of_lt hs_lt)) hdist
  rw [Real.dist_eq, abs_lt] at hq
  have hneg : (f s - f t₁) / (s - t₁) < 0 := by
    have := abs_of_neg hgt; linarith [hq.2]
  rw [hft₁, sub_zero, div_lt_iff_of_neg (sub_neg.2 hs_lt), zero_mul] at hneg
  exact not_lt_of_gt hneg (hlt s ⟨hs_pos, hs_lt⟩)

theorem continuous_sInf_pos_zero_eq {f : ℝ → ℝ} (hcont : Continuous f)
    (hne : {t : ℝ | 0 < t ∧ f t = 0}.Nonempty) (ht₁ : 0 < sInf {t : ℝ | 0 < t ∧ f t = 0}) :
    f (sInf {t : ℝ | 0 < t ∧ f t = 0}) = 0 := by
  let S : Set ℝ := {t : ℝ | 0 < t ∧ f t = 0}
  let t₁ : ℝ := sInf S
  have ht₁_pos : 0 < t₁ := ht₁
  have hbdd : BddBelow S := ⟨0, fun _ ht ↦ le_of_lt ht.1⟩
  have heq : S = Ici (t₁ / 2) ∩ f ⁻¹' {0} := by
    ext t; constructor
    · intro ht
      have hle : t₁ ≤ t := csInf_le hbdd ht
      exact ⟨show t₁ / 2 ≤ t by linarith, ht.2⟩
    · intro ⟨ht_ge, ht_zero⟩
      change t₁ / 2 ≤ t at ht_ge
      exact ⟨by linarith, ht_zero⟩
  have hmem : sInf (Ici (t₁ / 2) ∩ f ⁻¹' {0}) ∈ Ici (t₁ / 2) ∩ f ⁻¹' {0} :=
    (isClosed_Ici.inter (isClosed_singleton.preimage hcont)).csInf_mem
      (heq ▸ hne) ⟨0, fun _ ht ↦ by have hge : t₁ / 2 ≤ _ := ht.1; linarith⟩
  have ht₁_eq : t₁ = sInf (Ici (t₁ / 2) ∩ f ⁻¹' {0}) := congrArg sInf heq
  rw [← ht₁_eq] at hmem
  exact hmem.2

theorem first_pos_zero_properties {f f' : ℝ → ℝ} {c_inf : ℝ}
    (hf0 : f 0 = 0) (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hf'0 : f' 0 < 0)
    (htend : Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 c_inf)) (hc_inf : 0 < c_inf) :
    let t₁ := sInf {t : ℝ | 0 < t ∧ f t = 0}
    0 < t₁ ∧ f t₁ = 0 ∧ (∀ t ∈ Ioo 0 t₁, f t < 0) ∧ 0 ≤ f' t₁ := by
  dsimp only; set S : Set ℝ := {t : ℝ | 0 < t ∧ f t = 0}; set t₁ : ℝ := sInf S
  have hcont : Continuous f := continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt
  obtain ⟨δ, hδ, hneg⟩ := exists_pos_lt_zero_of_hasDerivAt hf0 (hderiv 0) hf'0
  have hne : S.Nonempty := by
    obtain ⟨M, hM⟩ := eventually_atTop.1 (htend.eventually (lt_mem_nhds hc_inf))
    let b : ℝ := max (δ + 1) (M + 1)
    have hab : δ / 2 ≤ b := (show δ / 2 ≤ δ + 1 by linarith).trans (le_max_left _ _)
    have hfb : 0 < f b := (div_pos_iff_of_pos_right (lt_of_lt_of_le (by positivity) hab)).1
      (hM b ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)))
    obtain ⟨t₀, ht₀, heq⟩ := intermediate_value_Icc hab hcont.continuousOn
      ⟨le_of_lt (hneg (δ / 2) ⟨by positivity, by linarith⟩), le_of_lt hfb⟩
    exact ⟨t₀, lt_of_lt_of_le (by positivity) ht₀.1, heq⟩
  have hbdd : BddBelow S := ⟨0, fun _ ht ↦ le_of_lt ht.1⟩
  have ht₁_pos : 0 < t₁ := lt_of_lt_of_le hδ (le_csInf hne fun t ht ↦ by
    by_contra hlt; push Not at hlt; exact ne_of_lt (hneg t ⟨ht.1, hlt⟩) ht.2)
  have hft₁ : f t₁ = 0 := continuous_sInf_pos_zero_eq hcont hne ht₁_pos
  have hlt_Ioo : ∀ t ∈ Ioo 0 t₁, f t < 0 := by
    intro t ht; by_contra hge; push Not at hge
    let a : ℝ := min (δ / 2) (t / 2)
    have ha_pos : 0 < a := lt_min (by positivity) (by linarith [ht.1])
    obtain ⟨s, hs, heq⟩ := intermediate_value_Icc ((min_le_right _ _).trans (by linarith [ht.1]))
      hcont.continuousOn ⟨le_of_lt (hneg a ⟨ha_pos, (min_le_left _ _).trans_lt (by linarith)⟩), hge⟩
    exact not_le_of_gt (lt_of_le_of_lt hs.2 ht.2)
      (csInf_le hbdd ⟨lt_of_lt_of_le ha_pos hs.1, heq⟩)
  exact ⟨ht₁_pos, hft₁, hlt_Ioo, nonpos_deriv_at_first_zero hderiv ht₁_pos hft₁ hlt_Ioo⟩

/-! ### 1. Sign discrepancy check and Lemma 4 -/

/-- Sign discrepancy check for `main.tex:837` (Eq. (55)): printing `+`
instead of `-` before `h_y^0 [g_y^0]^{-1} [e^{t g_y^0} - I][y - y_{sl,-}]` yields derivative at
`t = 0` equal to `T_- - 2 S_- + h_y^0 y`, which disagrees with `∂_t h_-(0; y) = T_- - h_y^0 y`
whenever `h_y^0 y ≠ S_-`. -/
theorem switchAlongMinus_deriv_zero_ne_printed (L : LinearizedSlowFast E F) (y : F)
    (hy : L.hy₀ y ≠ L.SMinus) :
    deriv (fun t : ℝ ↦ t * L.hrdx₀ L.fMinus₀ +
      L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslMinus)))) 0 ≠
      deriv (fun t : ℝ ↦ L.switchAlongMinus t y) 0 := by
  have happ : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • L.gy₀) - 1) (y - L.yslMinus))
      ((L.gy₀ * NormedSpace.exp ((0 : ℝ) • L.gy₀)) (y - L.yslMinus)) 0 := by
    simpa using ((hasDerivAt_exp_smul_const' L.gy₀ 0).sub_const 1).clm_apply
      (hasDerivAt_const (0 : ℝ) (y - L.yslMinus))
  have h1 : HasDerivAt (fun s : ℝ ↦ s * L.hrdx₀ L.fMinus₀) (L.hrdx₀ L.fMinus₀) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (L.hrdx₀ L.fMinus₀)
  have h2 : HasDerivAt
      (fun s : ℝ ↦ L.hy₀ (L.gyInv ((NormedSpace.exp (s • L.gy₀) - 1) (y - L.yslMinus))))
      ((L.hy₀.comp L.gyInv) ((L.gy₀ * NormedSpace.exp ((0 : ℝ) • L.gy₀)) (y - L.yslMinus))) 0 :=
    (L.hy₀.comp L.gyInv).hasFDerivAt.comp_hasDerivAt 0 happ
  have hsum : HasDerivAt
      (fun s : ℝ ↦ s * L.hrdx₀ L.fMinus₀ +
        L.hy₀ (L.gyInv ((NormedSpace.exp (s • L.gy₀) - 1) (y - L.yslMinus))))
      (L.hrdx₀ L.fMinus₀ +
        (L.hy₀.comp L.gyInv) ((L.gy₀ * NormedSpace.exp ((0 : ℝ) • L.gy₀)) (y - L.yslMinus))) 0 :=
    h1.add h2
  have hprinted : deriv (fun t : ℝ ↦ t * L.hrdx₀ L.fMinus₀ +
      L.hy₀ (L.gyInv ((NormedSpace.exp (t • L.gy₀) - 1) (y - L.yslMinus)))) 0 =
      L.TMinus - 2 * L.SMinus + L.hy₀ y := by
    rw [hsum.deriv]
    change L.hrdx₀ L.fMinus₀ +
      L.hy₀ (L.gyInv (L.gy₀ ((NormedSpace.exp ((0 : ℝ) • L.gy₀)) (y - L.yslMinus)))) = _
    rw [L.gyInv_gy₀, zero_smul, NormedSpace.exp_zero, one_apply_eq_self,
      L.hrdx₀_fMinus₀_eq, map_sub, ← L.SMinus_def]; ring
  have hexact : deriv (fun t : ℝ ↦ L.switchAlongMinus t y) 0 = L.TMinus - L.hy₀ y := by
    simpa using (L.hasDerivAt_switchAlongMinus y 0).deriv
  rw [hprinted, hexact]; intro heq; exact hy (by linarith)

/-- First positive return time `t_-(y₀) > 0` to `ℋ₀` along `F_-` starting from `(x₀, y₀) ∈ ℋ₀`
with `h_y^0 y₀ > T_-` (Lemma 4, `main.tex:848, 921`). -/
noncomputable def tMinus (L : LinearizedSlowFast E F) (y₀ : F) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ L.switchAlongMinus t y₀ = 0}

theorem tMinus_def (L : LinearizedSlowFast E F) (y₀ : F) :
    L.tMinus y₀ = sInf {t : ℝ | 0 < t ∧ L.switchAlongMinus t y₀ = 0} := by dsimp [tMinus]

/-- First positive return time `t_+(y₁) > 0` to `ℋ₀` along `F_+` starting from `(x₁, y₁) ∈ ℋ₀`
with `h_y^0 y₁ < T_+` (Lemma 4, `main.tex:851, 922`). -/
noncomputable def tPlus (L : LinearizedSlowFast E F) (y₁ : F) : ℝ :=
  sInf {t : ℝ | 0 < t ∧ L.switchAlongPlus t y₁ = 0}

theorem tPlus_def (L : LinearizedSlowFast E F) (y₁ : F) :
    L.tPlus y₁ = sInf {t : ℝ | 0 < t ∧ L.switchAlongPlus t y₁ = 0} := by dsimp [tPlus]

private lemma tMinus_props (L : LinearizedSlowFast E F) {y₀ : F} (hy₀ : L.TMinus < L.hy₀ y₀) :
    0 < L.tMinus y₀ ∧ L.switchAlongMinus (L.tMinus y₀) y₀ = 0 ∧
      (∀ t ∈ Ioo 0 (L.tMinus y₀), L.switchAlongMinus t y₀ < 0) ∧
      L.hy₀ (L.flowYMinus (L.tMinus y₀) y₀) ≤ L.TMinus := by
  have h := first_pos_zero_properties (L.switchAlongMinus_zero y₀)
    (L.hasDerivAt_switchAlongMinus y₀) (by simpa using sub_lt_zero.2 hy₀)
    (L.tendsto_switchAlongMinus_div y₀) (sub_pos.2 L.SMinus_lt_TMinus)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩; rw [tMinus_def]; linarith [h.2.2.2]

private lemma tPlus_props (L : LinearizedSlowFast E F) {y₁ : F} (hy₁ : L.hy₀ y₁ < L.TPlus) :
    0 < L.tPlus y₁ ∧ L.switchAlongPlus (L.tPlus y₁) y₁ = 0 ∧
      (∀ t ∈ Ioo 0 (L.tPlus y₁), 0 < L.switchAlongPlus t y₁) ∧
      L.TPlus ≤ L.hy₀ (L.flowYPlus (L.tPlus y₁) y₁) := by
  have h := first_pos_zero_properties (f := fun t ↦ -L.switchAlongPlus t y₁)
    (f' := fun t ↦ -(L.TPlus - L.hy₀ (L.flowYPlus t y₁)))
    (by simp) (fun t ↦ (L.hasDerivAt_switchAlongPlus y₁ t).neg)
    (by simpa using sub_pos.2 hy₁)
    (by simpa [neg_div] using (L.tendsto_switchAlongPlus_div y₁).neg)
    (by linarith [L.TPlus_lt_SPlus])
  have hset : {t : ℝ | 0 < t ∧ -L.switchAlongPlus t y₁ = 0} =
      {t : ℝ | 0 < t ∧ L.switchAlongPlus t y₁ = 0} := by ext t; simp [neg_eq_zero]
  rw [hset] at h
  refine ⟨h.1, neg_eq_zero.1 h.2.1, fun t ht ↦ neg_lt_zero.1 (h.2.2.1 t ht), ?_⟩
  rw [tPlus_def]; linarith [h.2.2.2]

theorem tMinus_pos (L : LinearizedSlowFast E F) {y₀ : F} (hy₀ : L.TMinus < L.hy₀ y₀) :
    0 < L.tMinus y₀ := (L.tMinus_props hy₀).1

theorem switchAlongMinus_tMinus (L : LinearizedSlowFast E F) {y₀ : F} (hy₀ : L.TMinus < L.hy₀ y₀) :
    L.switchAlongMinus (L.tMinus y₀) y₀ = 0 := (L.tMinus_props hy₀).2.1

theorem switchAlongMinus_neg_of_mem_Ioo (L : LinearizedSlowFast E F) {y₀ : F}
    (hy₀ : L.TMinus < L.hy₀ y₀) {t : ℝ} (ht : t ∈ Ioo 0 (L.tMinus y₀)) :
    L.switchAlongMinus t y₀ < 0 := (L.tMinus_props hy₀).2.2.1 t ht

theorem hy₀_flowYMinus_tMinus_le (L : LinearizedSlowFast E F) {y₀ : F} (hy₀ : L.TMinus < L.hy₀ y₀) :
    L.hy₀ (L.flowYMinus (L.tMinus y₀) y₀) ≤ L.TMinus := (L.tMinus_props hy₀).2.2.2

theorem tPlus_pos (L : LinearizedSlowFast E F) {y₁ : F} (hy₁ : L.hy₀ y₁ < L.TPlus) :
    0 < L.tPlus y₁ := (L.tPlus_props hy₁).1

theorem switchAlongPlus_tPlus (L : LinearizedSlowFast E F) {y₁ : F} (hy₁ : L.hy₀ y₁ < L.TPlus) :
    L.switchAlongPlus (L.tPlus y₁) y₁ = 0 := (L.tPlus_props hy₁).2.1

theorem switchAlongPlus_pos_of_mem_Ioo (L : LinearizedSlowFast E F) {y₁ : F}
    (hy₁ : L.hy₀ y₁ < L.TPlus) {t : ℝ} (ht : t ∈ Ioo 0 (L.tPlus y₁)) :
    0 < L.switchAlongPlus t y₁ := (L.tPlus_props hy₁).2.2.1 t ht

theorem TPlus_le_hy₀_flowYPlus_tPlus (L : LinearizedSlowFast E F) {y₁ : F}
    (hy₁ : L.hy₀ y₁ < L.TPlus) :
    L.TPlus ≤ L.hy₀ (L.flowYPlus (L.tPlus y₁) y₁) := (L.tPlus_props hy₁).2.2.2

/-- Negative-side excursion travel time `t_-(y₀)` along `F_-` (`main.tex:921`). -/
noncomputable def returnTimeMinus (L : LinearizedSlowFast E F) (y₀ : F) : ℝ := L.tMinus y₀

/-- Positive-side excursion travel time `t_+(y₀) = t_+(Y_-^{t_-(y₀)}(y₀))` along `F_+`
(`main.tex:922`). -/
noncomputable def returnTimePlus (L : LinearizedSlowFast E F) (y₀ : F) : ℝ :=
  L.tPlus (L.flowYMinus (L.tMinus y₀) y₀)

/-- Slow-variable component `R_x(x₀, y₀) = x₀ + t_-(y₀) f_-^0 + t_+(y₀) f_+^0` of the return map
(Eq. (57)). -/
noncomputable def returnMapX (L : LinearizedSlowFast E F) (x₀ : E) (y₀ : F) : E :=
  x₀ + L.returnTimeMinus y₀ • L.fMinus₀ + L.returnTimePlus y₀ • L.fPlus₀

/-- Fast-variable component `R_y(y₀) = Y_+^{t_+(y₀)}(Y_-^{t_-(y₀)}(y₀))` of the return map
(`main.tex:816–817`). -/
noncomputable def returnMapY (L : LinearizedSlowFast E F) (y₀ : F) : F :=
  L.flowYPlus (L.returnTimePlus y₀) (L.flowYMinus (L.returnTimeMinus y₀) y₀)

/-- Skew-product Poincaré return map `R(x, y) = (R_x(x, y), R_y(y))` on `ℋ₀⁺` (`main.tex:915`). -/
noncomputable def returnMap (L : LinearizedSlowFast E F) (p : E × F) : E × F :=
  (L.returnMapX p.1 p.2, L.returnMapY p.2)

@[simp] theorem returnTimeMinus_apply (L : LinearizedSlowFast E F) (y₀ : F) :
    L.returnTimeMinus y₀ = L.tMinus y₀ := by dsimp [returnTimeMinus]

@[simp] theorem returnTimePlus_apply (L : LinearizedSlowFast E F) (y₀ : F) :
    L.returnTimePlus y₀ = L.tPlus (L.flowYMinus (L.tMinus y₀) y₀) := by dsimp [returnTimePlus]

@[simp] theorem returnMapX_apply (L : LinearizedSlowFast E F) (x₀ : E) (y₀ : F) :
    L.returnMapX x₀ y₀ =
      x₀ + L.returnTimeMinus y₀ • L.fMinus₀ + L.returnTimePlus y₀ • L.fPlus₀ := by
  dsimp [returnMapX]

@[simp] theorem returnMapY_apply (L : LinearizedSlowFast E F) (y₀ : F) :
    L.returnMapY y₀ =
      L.flowYPlus (L.returnTimePlus y₀) (L.flowYMinus (L.returnTimeMinus y₀) y₀) := by
  dsimp [returnMapY]

@[simp] theorem returnMap_apply (L : LinearizedSlowFast E F) (p : E × F) :
    L.returnMap p = (L.returnMapX p.1 p.2, L.returnMapY p.2) := by dsimp [returnMap]

theorem returnTimeMinus_pos (L : LinearizedSlowFast E F) (hrep : L.IsRepellingSlidingCase)
    {y₀ : F} (hy₀ : L.TPlus ≤ L.hy₀ y₀) : 0 < L.returnTimeMinus y₀ := by
  rw [L.isRepellingSlidingCase_def] at hrep; exact L.tMinus_pos (lt_of_lt_of_le hrep.2.1 hy₀)

theorem returnTimePlus_pos (L : LinearizedSlowFast E F) (hrep : L.IsRepellingSlidingCase)
    {y₀ : F} (hy₀ : L.TPlus ≤ L.hy₀ y₀) : 0 < L.returnTimePlus y₀ := by
  rw [L.isRepellingSlidingCase_def] at hrep
  have hy₀_gt : L.TMinus < L.hy₀ y₀ := lt_of_lt_of_le hrep.2.1 hy₀
  exact L.tPlus_pos (lt_of_le_of_lt (L.hy₀_flowYMinus_tMinus_le hy₀_gt) hrep.2.1)

theorem returnTimeMinus_nonneg (L : LinearizedSlowFast E F) (y : F) :
    0 ≤ L.returnTimeMinus y := by
  rw [returnTimeMinus_apply, tMinus_def]; exact Real.sInf_nonneg fun _ ht ↦ le_of_lt ht.1

theorem returnTimePlus_nonneg (L : LinearizedSlowFast E F) (y : F) :
    0 ≤ L.returnTimePlus y := by
  rw [returnTimePlus_apply, tPlus_def]; exact Real.sInf_nonneg fun _ ht ↦ le_of_lt ht.1

/-- **Lemma 4**: In the repelling sliding case,
`R` maps `ℋ₀⁺ = {(x, y) ∈ ℋ₀ : h_y^0 y ≥ T_+}` into itself (`main.tex:806–928`). -/
theorem returnMap_mem_H0Plus (L : LinearizedSlowFast E F) (hrep : L.IsRepellingSlidingCase)
    {p : E × F} (hp : L.switchFun p.1 p.2 = 0 ∧ L.TPlus ≤ L.hy₀ p.2) :
    L.switchFun (L.returnMap p).1 (L.returnMap p).2 = 0 ∧ L.TPlus ≤ L.hy₀ (L.returnMap p).2 := by
  rw [L.isRepellingSlidingCase_def] at hrep
  rcases p with ⟨x₀, y₀⟩; obtain ⟨hH0, hy₀_ge⟩ := hp
  have hy₀_gt : L.TMinus < L.hy₀ y₀ := lt_of_lt_of_le hrep.2.1 hy₀_ge
  let t₁ := L.tMinus y₀; let x₁ := L.flowXMinus t₁ x₀; let y₁ := L.flowYMinus t₁ y₀
  have h1_H0 : L.switchFun x₁ y₁ = 0 := by
    rw [L.switchFun_flowMinus_eq, hH0, zero_add]; exact L.switchAlongMinus_tMinus hy₀_gt
  have hy₁_lt : L.hy₀ y₁ < L.TPlus := lt_of_le_of_lt (L.hy₀_flowYMinus_tMinus_le hy₀_gt) hrep.2.1
  let t₂ := L.tPlus y₁
  have hx_eq : L.returnMapX x₀ y₀ = L.flowXPlus t₂ x₁ := by
    simp only [returnMapX_apply, returnTimeMinus_apply, returnTimePlus_apply,
      L.flowXPlus_eq, L.flowXMinus_eq, x₁, y₁, t₁, t₂, add_assoc]
  have hy_eq : L.returnMapY y₀ = L.flowYPlus t₂ y₁ := by
    simp only [returnMapY_apply, returnTimeMinus_apply, returnTimePlus_apply, t₁, t₂, y₁]
  refine ⟨?_, ?_⟩
  · simp only [returnMap_apply, hx_eq, hy_eq]
    rw [L.switchFun_flowPlus_eq, h1_H0, zero_add]; exact L.switchAlongPlus_tPlus hy₁_lt
  · simp only [returnMap_apply, hy_eq]; exact L.TPlus_le_hy₀_flowYPlus_tPlus hy₁_lt

theorem mapsTo_returnMap (L : LinearizedSlowFast E F) (hrep : L.IsRepellingSlidingCase) :
    MapsTo L.returnMap
      {p : E × F | L.switchFun p.1 p.2 = 0 ∧ L.TPlus ≤ L.hy₀ p.2}
      {p : E × F | L.switchFun p.1 p.2 = 0 ∧ L.TPlus ≤ L.hy₀ p.2} :=
  fun _ hp ↦ L.returnMap_mem_H0Plus hrep hp

theorem mapsTo_returnMapY (L : LinearizedSlowFast E F) (hrep : L.IsRepellingSlidingCase) :
    MapsTo L.returnMapY {y : F | L.TPlus ≤ L.hy₀ y} {y : F | L.TPlus ≤ L.hy₀ y} := by
  intro y₀ hy₀; obtain ⟨x₀, hx₀⟩ := L.exists_switchFun_eq_zero y₀
  exact (L.returnMap_mem_H0Plus hrep (p := (x₀, y₀)) ⟨hx₀, hy₀⟩).2

/-- Explicit exponential formula for `R_y(y₀)` (`main.tex:816–817`). -/
theorem returnMapY_eq_formula (L : LinearizedSlowFast E F) (y₀ : F) :
    L.returnMapY y₀ =
      NormedSpace.exp ((L.returnTimeMinus y₀ + L.returnTimePlus y₀) • L.gy₀) y₀ +
        (NormedSpace.exp (L.returnTimePlus y₀ • L.gy₀) -
          NormedSpace.exp ((L.returnTimeMinus y₀ + L.returnTimePlus y₀) • L.gy₀)) L.yslMinus +
        (1 - NormedSpace.exp (L.returnTimePlus y₀ • L.gy₀)) L.yslPlus := by
  let t₁ := L.returnTimeMinus y₀; let t₂ := L.returnTimePlus y₀
  have hcomp (v : F) : NormedSpace.exp (t₂ • L.gy₀) (NormedSpace.exp (t₁ • L.gy₀) v) =
      NormedSpace.exp ((t₁ + t₂) • L.gy₀) v := by
    rw [add_comm t₁ t₂, ContinuousLinearMap.exp_add_smul_apply]
  rw [returnMapY_apply, L.flowYPlus_eq, L.flowYMinus_eq]
  change L.yslPlus + NormedSpace.exp (t₂ • L.gy₀)
    ((L.yslMinus + NormedSpace.exp (t₁ • L.gy₀) (y₀ - L.yslMinus)) - L.yslPlus) = _
  simp only [map_add, map_sub, sub_apply, one_apply_eq_self, hcomp]; abel

end General

end LinearizedSlowFast

end Papers.arxiv_2508_03942
