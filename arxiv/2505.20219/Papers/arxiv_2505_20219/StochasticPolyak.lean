module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Orabona, Ryan D'Orazio, "New
   Perspectives on the Polyak Stepsize: Surrogate Functions and Negative Results",
   arXiv:2505.20219 (v2), https://arxiv.org/abs/2505.20219v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2505_20219.GeneralizedSurrogate

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic Generalized Polyak Stepsize, `SPS` Variants, and Convergence Bounds

Formalizes Section 5.1 (`sec:stoch`) and Appendix C (`sec:proofs_stoch_surrogate`) of Orabona and
D'Orazio (`arXiv:2505.20219v2`): measurability, history-prefix independence, and conditional
expectation factorization for Algorithm 1 (`genPolyakIter`); Theorem 3 (`thm:generalized_polyak`)
in the `L`-self-bounded, `G`-Lipschitz, and `μ`-quadratic-growth regimes (including the
counterexample and sharp repair for bullet 3); the `SPS_max`, `SPS_max^ℓ`, and `SPS_+` algorithmic
specializations; and Remarks 1 and 2.

## Main declarations

* `Papers.arxiv_2505_20219.expectedObj`, `Papers.arxiv_2505_20219.expectedObj_def`:
  expected objective `H(x) = ∫ s, h x s ∂D`.
* `Papers.arxiv_2505_20219.genPolyakIter_measurable`,
  `Papers.arxiv_2505_20219.genPolyakIter_indepFun`,
  `Papers.arxiv_2505_20219.genPolyakIter_expectation_eq_of_quad_domination`:
  measurability, independence `x_t ⟂ᵢ[P] ξ_t`, automatic integrability, and `E[h(x_t, ξ_t)] =
  E[H(x_t)]`.
* `Papers.arxiv_2505_20219.genPolyak_stoch_selfBounded_avg`,
  `Papers.arxiv_2505_20219.genPolyak_stoch_selfBounded_sum_var`,
  `Papers.arxiv_2505_20219.genPolyak_stoch_lipschitz_avg`:
  Theorem 3 bullets 1 and 2.
* `Papers.arxiv_2505_20219.not_genPolyak_stoch_quadGrowth_literal`,
  `Papers.arxiv_2505_20219.mu_le_four_mul_of_expected_quadGrowth`,
  `Papers.arxiv_2505_20219.genPolyak_stoch_quadGrowth_one_step`,
  `Papers.arxiv_2505_20219.genPolyak_stoch_quadGrowth`:
  Theorem 3 bullet 3 counterexample, automatic `μ ≤ 4 * L` bound, one-step contraction, and
  sharp `(1 - a) ^ T` closed-form guarantee.
* `Papers.arxiv_2505_20219.spsMaxTransform`, `Papers.arxiv_2505_20219.spsMaxLowerTransform`,
  `Papers.arxiv_2505_20219.spsPlusTransform`: `SPS_max`, `SPS_max^ℓ`, and `SPS_+` transforms and
  their bridges to `TauCeti.spsStep`.
* `Papers.arxiv_2505_20219.norm_genPolyakStep_sub_le_of_eq_zero`,
  `Papers.arxiv_2505_20219.norm_genPolyakIter_sub_le_of_forall_eq_zero`,
  `Papers.arxiv_2505_20219.remark2_nonconvex_component_witness`:
  Remarks 1 and 2 (`f₁ = -|x|`, `f₂ = 2|x|`).

## Source correspondence & errata

Read against `main.tex` (`arXiv:2505.20219v2`, lines 441–537 and
1057–1230). Theorem 3 bullet 3 (`main.tex:495, 1097, 1227`) writes `a ^ {T + 1}` and `(1 - a)` in
the denominator when unrolling `E_{t+1} ≤ (1 - a) E_t + b H(xStar)`; this is disproved by
`not_genPolyak_stoch_quadGrowth_literal` and repaired in `genPolyak_stoch_quadGrowth` (logged in
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2505_20219

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

/-! ### Pointwise Bochner-integral linearity helpers -/

section IntegralHelpers

private lemma integrable_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {T : ℕ} (hf : ∀ t < T, Integrable (f t) μ) :
    Integrable (fun ω ↦ ∑ t ∈ Finset.range T, f t ω) μ := by
  induction T with
  | zero => simp
  | succ k ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)).add (hf k (Nat.lt_succ_self k))

private lemma integral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : ℕ → α → ℝ} {T : ℕ} (hf : ∀ t < T, Integrable (f t) μ) :
    ∫ ω, (∑ t ∈ Finset.range T, f t ω) ∂μ = ∑ t ∈ Finset.range T, ∫ ω, f t ω ∂μ := by
  induction T with
  | zero => simp
  | succ k ih =>
    have hsum : Integrable (fun ω ↦ ∑ t ∈ Finset.range k, f t ω) μ :=
      integrable_sum_range fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hsum (hf k (Nat.lt_succ_self k)),
      ih (fun t ht ↦ hf t (Nat.lt_succ_of_lt ht)), ← Finset.sum_range_succ]

end IntegralHelpers

/-! ### Expected objective and quadratic growth bounds for self-bounded losses -/

section ExpectedObjective

/-- Expected objective `H(x) = ∫ s, h x s ∂D` over sample distribution `D`. -/
noncomputable def expectedObj {H S : Type*} [MeasurableSpace S] (h : H → S → ℝ)
    (D : Measure S) (x : H) : ℝ :=
  ∫ s, h x s ∂D

/-- Defining formula for `expectedObj`. -/
theorem expectedObj_def {H S : Type*} [MeasurableSpace S] (h : H → S → ℝ)
    (D : Measure S) (x : H) :
    expectedObj h D x = ∫ s, h x s ∂D := by
  rfl

/-- Evaluation formula for `expectedObj`. -/
@[simp] theorem expectedObj_apply {H S : Type*} [MeasurableSpace S] (h : H → S → ℝ)
    (D : Measure S) (x : H) :
    expectedObj h D x = ∫ s, h x s ∂D := by
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every nonnegative `L`-self-bounded function `φ : H → ℝ` with a subgradient `g ∈ ∂φ(x)`
satisfies the global quadratic upper bound `φ x ≤ 2 * φ xStar + 2 * L * ‖x - xStar‖ ^ 2` relative
to any reference point `xStar` (even when `xStar` does not minimize `φ`). -/
theorem apply_le_two_mul_add_two_mul_norm_sq_of_selfBounded {φ : H → ℝ} {L : ℝ} {x xStar g : H}
    (hsb : IsSelfBounded φ L) (hnonneg : ∀ y : H, 0 ≤ φ y)
    (hg : g ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (φ y : EReal)) x) :
    φ x ≤ 2 * φ xStar + 2 * L * ‖x - xStar‖ ^ 2 := by
  set u : ℝ := φ x
  set v : ℝ := φ xStar
  set d : ℝ := ‖x - xStar‖
  have hu : 0 ≤ u := hnonneg x
  have hv : 0 ≤ v := hnonneg xStar
  have hd : 0 ≤ d := norm_nonneg _
  have hL : 0 ≤ L := hsb.nonneg
  by_contra! hgt
  have huv_pos : 0 < u - v := by nlinarith
  have hsub : u - v ≤ ‖g‖ * d := by
    have h1 := apply_add_inner_le_of_mem_subdifferential hg xStar
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right] at h1
    exact (by dsimp only [u, v]; linarith : u - v ≤ ⟪g, x - xStar⟫).trans (real_inner_le_norm _ _)
  have hsq1 : (u - v) ^ 2 ≤ ‖g‖ ^ 2 * d ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ huv_pos.le hsub 2
  have hinf_nonneg : 0 ≤ sInf (range φ) :=
    le_csInf (range_nonempty φ) fun _ ⟨y, hy⟩ ↦ hy ▸ hnonneg y
  have hgn : ‖g‖ ^ 2 ≤ 2 * L * u :=
    (hsb.norm_sq_le hg).trans
      (mul_le_mul_of_nonneg_left (by dsimp only [u]; linarith) (by linarith))
  have hsq2 : (u - v) ^ 2 ≤ (2 * L * d ^ 2) * u := by
    have hm := mul_le_mul_of_nonneg_right hgn (sq_nonneg d)
    linarith
  nlinarith [sq_nonneg v]

/-- On a nontrivial real inner product space, if each component `h(·, s)` is nonnegative and
`L`-self-bounded with nonempty subdifferentials and `H(x) = E_D[h(x, s)]` satisfies `μ`-quadratic
growth around `xStar`, then `μ ≤ 4 * L` (`main.tex:1223`). -/
theorem mu_le_four_mul_of_expected_quadGrowth [Nontrivial H] {S : Type*} [MeasurableSpace S]
    {D : Measure S} [IsProbabilityMeasure D] {h : H → S → ℝ} {G : H → S → H} {xStar : H}
    {L μ : ℝ} (hsb : ∀ s : S, IsSelfBounded (fun y ↦ h y s) L)
    (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hG : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y)
    (hint : ∀ y : H, Integrable (fun s ↦ h y s) D)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ expectedObj h D y - expectedObj h D xStar) :
    μ ≤ 4 * L := by
  by_contra! hlt
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hu_sq : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hdiff_pos : 0 < μ / 2 - 2 * L := by linarith
  have hHx_nonneg : 0 ≤ expectedObj h D xStar :=
    integral_nonneg fun s ↦ hnonneg xStar s
  set R : ℝ := Real.sqrt ((expectedObj h D xStar + 1) / ((μ / 2 - 2 * L) * ‖u‖ ^ 2))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  set y : H := xStar + R • u
  have hpt : ∀ s : S, h y s ≤ 2 * h xStar s + 2 * L * ‖y - xStar‖ ^ 2 := fun s ↦
    apply_le_two_mul_add_two_mul_norm_sq_of_selfBounded (hsb s) (fun z ↦ hnonneg z s) (hG y s)
  have hint_rhs : Integrable (fun s : S ↦ 2 * h xStar s + 2 * L * ‖y - xStar‖ ^ 2) D :=
    ((hint xStar).const_mul 2).add (integrable_const _)
  have hH_le : expectedObj h D y ≤ 2 * expectedObj h D xStar + 2 * L * ‖y - xStar‖ ^ 2 := by
    have hm := integral_mono (hint y) hint_rhs hpt
    rw [integral_add ((hint xStar).const_mul 2) (integrable_const _), integral_const_mul,
      integral_const] at hm
    simpa [probReal_univ] using hm
  have hqg_y := hqg y
  have hnorm_sq : ‖y - xStar‖ ^ 2 = (expectedObj h D xStar + 1) / (μ / 2 - 2 * L) := by
    dsimp only [y, R]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hR_nonneg, mul_pow,
      Real.sq_sqrt (div_nonneg (by positivity) (by positivity))]
    field_simp [hu_sq.ne', hdiff_pos.ne']
  have hcomb : (μ / 2 - 2 * L) * ‖y - xStar‖ ^ 2 ≤ expectedObj h D xStar := by linarith
  rw [hnorm_sq, mul_div_cancel₀ _ hdiff_pos.ne'] at hcomb
  linarith

end ExpectedObjective

/-! ### Measurability, prefix independence, and conditional expectation of `genPolyakIter` -/

section StochasticMachinery

private noncomputable def iterPrefixMap {H S : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (γ : ℝ) (h : H → S → ℝ) (G : H → S → H) (x₀ : H) : (t : ℕ) → (Fin t → S) → H
  | 0, _ => x₀
  | t + 1, p =>
      let x := iterPrefixMap γ h G x₀ t (Fin.init p)
      let s := p (Fin.last t)
      genPolyakStep γ (fun y ↦ h y s) (G x s) x

private lemma genPolyakIter_eq_iterPrefixMap {H S : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] (γ : ℝ) (h : H → S → ℝ) (G : H → S → H) (ξ_seq : ℕ → S) (x₀ : H) (t : ℕ) :
    genPolyakIter γ h G ξ_seq x₀ t = iterPrefixMap γ h G x₀ t (fun i : Fin t ↦ ξ_seq i.val) := by
  induction t with
  | zero => rw [genPolyakIter_zero]; rfl
  | succ k ih => rw [genPolyakIter_succ, ih]; rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {S : Type*} [MeasurableSpace S]

omit [InnerProductSpace ℝ H] [SecondCountableTopology H] in
/-- Joint measurability of `genPolyakStepsize` on `H × S`. -/
theorem measurable_genPolyakStepsize (γ : ℝ) {h : H → S → ℝ} {G : H → S → H}
    (hh : Measurable (Function.uncurry h)) (hG : Measurable (Function.uncurry G)) :
    Measurable (fun p : H × S ↦ genPolyakStepsize γ (fun y ↦ h y p.2) (G p.1 p.2) p.1) := by
  classical
  have heq : (fun p : H × S ↦ genPolyakStepsize γ (fun y ↦ h y p.2) (G p.1 p.2) p.1) =
      fun p : H × S ↦ if G p.1 p.2 = 0 then 0
        else min (1 / ‖G p.1 p.2‖ ^ 2) (γ / h p.1 p.2) := by
    ext p; exact genPolyakStepsize_def γ (fun y ↦ h y p.2) (G p.1 p.2) p.1
  rw [heq]
  have hset : MeasurableSet {p : H × S | G p.1 p.2 = 0} := hG isClosed_singleton.measurableSet
  have hm1 : Measurable (fun p : H × S ↦ 1 / ‖G p.1 p.2‖ ^ 2) :=
    measurable_const.div ((continuous_norm.measurable.comp hG).pow_const 2)
  have hm2 : Measurable (fun p : H × S ↦ γ / h p.1 p.2) := measurable_const.div hh
  exact Measurable.ite hset measurable_const (hm1.min hm2)

/-- Joint measurability of `genPolyakStep` on `H × S`. -/
theorem measurable_genPolyakStep (γ : ℝ) {h : H → S → ℝ} {G : H → S → H}
    (hh : Measurable (Function.uncurry h)) (hG : Measurable (Function.uncurry G)) :
    Measurable (fun p : H × S ↦ genPolyakStep γ (fun y ↦ h y p.2) (G p.1 p.2) p.1) := by
  simp_rw [genPolyakStep_def]
  exact measurable_fst.sub (((measurable_genPolyakStepsize γ hh hG).mul hh).smul hG)

private lemma measurable_iterPrefixMap (γ : ℝ) {h : H → S → ℝ} {G : H → S → H}
    (hh : Measurable (Function.uncurry h)) (hG : Measurable (Function.uncurry G)) (x₀ : H)
    (t : ℕ) : Measurable (iterPrefixMap γ h G x₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ k ih =>
    have hinit : Measurable (fun p : Fin (k + 1) → S ↦ Fin.init p) :=
      Measurable.of_eval fun (i : Fin k) ↦ measurable_pi_apply i.castSucc
    have hlast : Measurable (fun p : Fin (k + 1) → S ↦ p (Fin.last k)) :=
      measurable_pi_apply (Fin.last k)
    exact (measurable_genPolyakStep γ hh hG).comp ((ih.comp hinit).prodMk hlast)

/-- Measurability of the `t`-th iterate of Algorithm 1 (`genPolyakIter`). -/
theorem genPolyakIter_measurable {Ω : Type*} [MeasurableSpace Ω] (γ : ℝ) {h : H → S → ℝ}
    {G : H → S → H} {ξ : ℕ → Ω → S} (hh : Measurable (Function.uncurry h))
    (hG : Measurable (Function.uncurry G)) (hξ : ∀ k : ℕ, Measurable (ξ k)) (x₀ : H) (t : ℕ) :
    Measurable (fun ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t) := by
  have heq : (fun ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t) =
      fun ω ↦ iterPrefixMap γ h G x₀ t (fun i : Fin t ↦ ξ i.val ω) :=
    funext fun ω ↦ genPolyakIter_eq_iterPrefixMap γ h G (fun k ↦ ξ k ω) x₀ t
  rw [heq]
  exact (measurable_iterPrefixMap γ hh hG x₀ t).comp
    (Measurable.of_eval fun (i : Fin t) ↦ hξ i.val)

/-- Independence of the `t`-th Algorithm 1 iterate `x_t` from the fresh sample `ξ_t` under
mutually independent samples `iIndepFun ξ P`. -/
theorem genPolyakIter_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (γ : ℝ)
    {h : H → S → ℝ} {G : H → S → H} {ξ : ℕ → Ω → S} (hh : Measurable (Function.uncurry h))
    (hG : Measurable (Function.uncurry G)) (hξ : ∀ k : ℕ, Measurable (ξ k))
    (hindep : iIndepFun ξ P) (x₀ : H) (t : ℕ) :
    (fun ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t) ⟂ᵢ[P] (ξ t) := by
  let A : Finset ℕ := Finset.range t
  let B : Finset ℕ := {t}
  have hdisj : Disjoint A B := Finset.disjoint_singleton_right.mpr (by simp [A])
  have hAB := hindep.indepFun_finset A B hdisj hξ
  let φ : (A → S) → H := fun f ↦
    iterPrefixMap γ h G x₀ t (fun i : Fin t ↦ f ⟨i.val, Finset.mem_range.mpr i.isLt⟩)
  let ψ : (B → S) → S := fun g ↦ g ⟨t, Finset.mem_singleton_self t⟩
  have hφ : Measurable φ := (measurable_iterPrefixMap γ hh hG x₀ t).comp
    (Measurable.of_eval fun (i : Fin t) ↦
      measurable_pi_apply (⟨i.val, Finset.mem_range.mpr i.isLt⟩ : A))
  have hψ : Measurable ψ := measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : B)
  have hcomp := hAB.comp hφ hψ
  have heqL : φ ∘ (fun ω (i : A) ↦ ξ i ω) =
      fun ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t :=
    funext fun ω ↦ (genPolyakIter_eq_iterPrefixMap γ h G (fun k ↦ ξ k ω) x₀ t).symm
  have heqR : ψ ∘ (fun ω (j : B) ↦ ξ j ω) = ξ t := rfl
  rwa [heqL, heqR] at hcomp

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] [MeasurableSpace S] in
/-- Pathwise quadratic distance bound for `genPolyakIter`: for every `t`,
`‖x_t - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 + 2 * γ * ∑ k < t, h xStar (ξ_k)`. -/
theorem genPolyakIter_norm_sub_sq_le {γ : ℝ} {h : H → S → ℝ} {G : H → S → H} {ξ_seq : ℕ → S}
    {x₀ xStar : H} (hγ : 0 ≤ γ) (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hG : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y)
    (t : ℕ) :
    ‖genPolyakIter γ h G ξ_seq x₀ t - xStar‖ ^ 2 ≤
      ‖x₀ - xStar‖ ^ 2 + 2 * γ * ∑ k ∈ Finset.range t, h xStar (ξ_seq k) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [genPolyakIter_succ, Finset.sum_range_succ, mul_add]
    have hstep := genPolyak_pathwise_step_sq_le (xStar := xStar) hγ
      (hnonneg (genPolyakIter γ h G ξ_seq x₀ k) (ξ_seq k)) (hnonneg xStar (ξ_seq k))
      (hG (genPolyakIter γ h G ξ_seq x₀ k) (ξ_seq k))
    have hnn : 0 ≤ genPolyakStepsize γ (fun y ↦ h y (ξ_seq k))
        (G (genPolyakIter γ h G ξ_seq x₀ k) (ξ_seq k))
        (genPolyakIter γ h G ξ_seq x₀ k) *
        (h (genPolyakIter γ h G ξ_seq x₀ k) (ξ_seq k)) ^ 2 :=
      mul_nonneg (genPolyakStepsize_nonneg _ hγ (hnonneg _ _)) (sq_nonneg _)
    linarith

/-- Unified integrability and tower-property identity `E[h(x_t, ξ_t)] = E[H(x_t)]` for
`genPolyakIter` whenever `h y s ≤ A * h xStar s + B * ‖y - xStar‖ ^ 2 + C` (`A, B, C ≥ 0`) and
`s ↦ h xStar s` is `D`-integrable. -/
theorem genPolyakIter_expectation_eq_of_quad_domination {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {D : Measure S} [IsProbabilityMeasure D]
    {γ : ℝ} {h : H → S → ℝ} {G : H → S → H} {ξ : ℕ → Ω → S} {x₀ xStar : H}
    (hγ : 0 ≤ γ) (hh_meas : Measurable (Function.uncurry h))
    (hG_meas : Measurable (Function.uncurry G)) (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hG_sub : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y)
    (hξ_meas : ∀ k : ℕ, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hlaw : ∀ k : ℕ, HasLaw (ξ k) D P) (hint_star : Integrable (fun s ↦ h xStar s) D)
    (hdom : ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (y : H) (s : S), h y s ≤ A * h xStar s + B * ‖y - xStar‖ ^ 2 + C) :
    (∀ y : H, Integrable (fun s ↦ h y s) D) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ ‖genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t - xStar‖ ^ 2) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ h (genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t) (ξ t ω)) P) ∧
    (∀ t : ℕ, Integrable (fun ω ↦ expectedObj h D (genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t)) P) ∧
    (∀ t : ℕ, ∫ ω, h (genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t) (ξ t ω) ∂P =
      ∫ ω, expectedObj h D (genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t) ∂P) := by
  obtain ⟨A, B, C, _, _, _, hdom_le⟩ := hdom
  have hint_y : ∀ y : H, Integrable (fun s ↦ h y s) D := fun y ↦ by
    have hdom_y : Integrable (fun s : S ↦ A * h xStar s + (B * ‖y - xStar‖ ^ 2 + C)) D :=
      (hint_star.const_mul A).add (integrable_const _)
    refine Integrable.mono' hdom_y
      (hh_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (hnonneg y s)]
    linarith [hdom_le y s]
  have hint_star_ξ : ∀ k : ℕ, Integrable (fun ω ↦ h xStar (ξ k ω)) P := fun k ↦
    (hlaw k).integrable_comp hint_star
  have hint_norm_sq : ∀ t : ℕ,
      Integrable (fun ω ↦ ‖genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t - xStar‖ ^ 2) P := fun t ↦ by
    have hX_meas := genPolyakIter_measurable γ hh_meas hG_meas hξ_meas x₀ t
    have hmeas_sq : Measurable (fun ω ↦ ‖genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t - xStar‖ ^ 2) :=
      (continuous_norm.measurable.comp (hX_meas.sub measurable_const)).pow_const 2
    have hdom_norm : Integrable (fun ω ↦
        ‖x₀ - xStar‖ ^ 2 + 2 * γ * ∑ k ∈ Finset.range t, h xStar (ξ k ω)) P :=
      (integrable_const _).add
        ((integrable_sum_range fun k _ ↦ hint_star_ξ k).const_mul (2 * γ))
    refine Integrable.mono' hdom_norm hmeas_sq.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact genPolyakIter_norm_sub_sq_le hγ hnonneg hG_sub t
  have hprod_all : ∀ t : ℕ,
      let X : Ω → H := fun ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t
      Integrable (Function.uncurry h) ((P.map X).prod D) ∧
      Integrable (fun ω ↦ h (X ω) (ξ t ω)) P ∧
      Integrable (fun ω ↦ expectedObj h D (X ω)) P ∧
      ∫ ω, h (X ω) (ξ t ω) ∂P = ∫ ω, expectedObj h D (X ω) ∂P := fun t ↦ by
    set X : Ω → H := fun ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t
    have hX_meas : Measurable X := genPolyakIter_measurable γ hh_meas hG_meas hξ_meas x₀ t
    have hX_law : HasLaw X (P.map X) P := hasLaw_map hX_meas.aemeasurable
    have hmap_prob : IsProbabilityMeasure (P.map X) :=
      (Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr ‹_›
    have hnorm_map : Integrable (fun y : H ↦ ‖y - xStar‖ ^ 2) (P.map X) := by
      have hcont_sq : Continuous (fun y : H ↦ ‖y - xStar‖ ^ 2) :=
        (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
      exact (integrable_map_measure hcont_sq.measurable.aestronglyMeasurable
        hX_meas.aemeasurable).mpr (hint_norm_sq t)
    have hdom_prod : Integrable
        (fun p : H × S ↦ A * h xStar p.2 + B * ‖p.1 - xStar‖ ^ 2 + C) ((P.map X).prod D) :=
      (((hint_star.const_mul A).comp_snd (P.map X)).add
        ((hnorm_map.const_mul B).comp_fst D)).add (integrable_const C)
    have hint_prod : Integrable (Function.uncurry h) ((P.map X).prod D) := by
      refine Integrable.mono' hdom_prod hh_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ ?_)
      change ‖h p.1 p.2‖ ≤ A * h xStar p.2 + B * ‖p.1 - xStar‖ ^ 2 + C
      rw [Real.norm_of_nonneg (hnonneg p.1 p.2)]
      exact hdom_le p.1 p.2
    have hindep_t : X ⟂ᵢ[P] (ξ t) := genPolyakIter_indepFun γ hh_meas hG_meas hξ_meas hindep x₀ t
    have hjoint_law : HasLaw (fun ω ↦ (X ω, ξ t ω)) ((P.map X).prod D) P :=
      hindep_t.hasLaw_prod hX_law (hlaw t)
    have hint_sample : Integrable (fun ω ↦ h (X ω) (ξ t ω)) P :=
      hjoint_law.integrable_comp hint_prod
    have hint_H_map : Integrable (expectedObj h D) (P.map X) :=
      hint_prod.integral_prod_left
    have hint_H : Integrable (fun ω ↦ expectedObj h D (X ω)) P :=
      hX_law.integrable_comp hint_H_map
    have hH_meas : StronglyMeasurable (expectedObj h D) :=
      hh_meas.stronglyMeasurable.integral_prod_right
    have heq : ∫ ω, h (X ω) (ξ t ω) ∂P = ∫ ω, expectedObj h D (X ω) ∂P := by
      calc ∫ ω, h (X ω) (ξ t ω) ∂P
          = ∫ p, Function.uncurry h p ∂((P.map X).prod D) :=
            hjoint_law.integral_comp hh_meas.stronglyMeasurable.aestronglyMeasurable
        _ = ∫ y, (∫ s, h y s ∂D) ∂(P.map X) := integral_prod (Function.uncurry h) hint_prod
        _ = ∫ ω, expectedObj h D (X ω) ∂P :=
            (hX_law.integral_comp hH_meas.aestronglyMeasurable).symm
    exact ⟨hint_prod, hint_sample, hint_H, heq⟩
  exact ⟨hint_y, hint_norm_sq, fun t ↦ (hprod_all t).2.1, fun t ↦ (hprod_all t).2.2.1,
    fun t ↦ (hprod_all t).2.2.2⟩

end StochasticMachinery

/-! ### Theorem 3: Generalized Polyak Stepsize Convergence -/

private lemma quad_domination_of_selfBounded {H S : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L : ℝ} {h : H → S → ℝ} {G : H → S → H} {xStar : H} (hL : 0 ≤ L)
    (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hsb : ∀ s : S, IsSelfBounded (fun y ↦ h y s) L)
    (hG_sub : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (y : H) (s : S), h y s ≤ A * h xStar s + B * ‖y - xStar‖ ^ 2 + C :=
  ⟨2, 2 * L, 0, zero_le_two, mul_nonneg zero_le_two hL, le_rfl, fun y s ↦ by
    simpa using apply_le_two_mul_add_two_mul_norm_sq_of_selfBounded (xStar := xStar)
      (hsb s) (fun z ↦ hnonneg z s) (hG_sub y s)⟩

private lemma hasLaw_integrable_and_integral_star {H S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {D : Measure S} {h : H → S → ℝ} {ξ : ℕ → Ω → S}
    {xStar : H} (hlaw : ∀ k : ℕ, HasLaw (ξ k) D P)
    (hint_star : Integrable (fun s ↦ h xStar s) D) :
    (∀ t : ℕ, Integrable (fun ω ↦ h xStar (ξ t ω)) P) ∧
      (∀ t : ℕ, ∫ ω, h xStar (ξ t ω) ∂P = expectedObj h D xStar) :=
  ⟨fun t ↦ (hlaw t).integrable_comp hint_star,
    fun t ↦ (hlaw t).integral_comp hint_star.aestronglyMeasurable⟩

section TheoremThree

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
variable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]

/-- **Theorem 3, Bullet 1a (`thm:generalized_polyak`, `main.tex:477-481`):** average suboptimality
guarantee for `genPolyakIter` when each `h(·, s)` is nonnegative and `L`-self-bounded (`0 < L`,
`0 ≤ γ`, `0 < T`). -/
theorem genPolyak_stoch_selfBounded_avg {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure S} [IsProbabilityMeasure D] {L γ : ℝ} {h : H → S → ℝ} {G : H → S → H}
    {ξ : ℕ → Ω → S} {x₀ xStar : H} {T : ℕ} (hL : 0 < L) (hγ : 0 ≤ γ) (hT : 0 < T)
    (hh_meas : Measurable (Function.uncurry h)) (hG_meas : Measurable (Function.uncurry G))
    (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hsb : ∀ s : S, IsSelfBounded (fun y ↦ h y s) L)
    (hG_sub : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y)
    (hξ_meas : ∀ k : ℕ, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hlaw : ∀ k : ℕ, HasLaw (ξ k) D P) (hint_star : Integrable (fun s ↦ h xStar s) D) :
    let x := fun t ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        min (1 / (2 * L)) γ * (∫ ω, expectedObj h D (x t ω) ∂P) ≤
      ‖x₀ - xStar‖ ^ 2 / (T : ℝ) + 2 * γ * expectedObj h D xStar := by
  intro x
  obtain ⟨_, _, hint_sample, _, hexp_eq⟩ :=
    genPolyakIter_expectation_eq_of_quad_domination (x₀ := x₀) hγ hh_meas hG_meas hnonneg hG_sub
      hξ_meas hindep hlaw hint_star
      (quad_domination_of_selfBounded (xStar := xStar) hL.le hnonneg hsb hG_sub)
  obtain ⟨hint_star_ξ, hexp_star⟩ := hasLaw_integrable_and_integral_star hlaw hint_star
  have hpath : ∀ ω : Ω,
      ∑ t ∈ Finset.range T, min (1 / (2 * L)) γ * h (x t ω) (ξ t ω) ≤
        ‖x₀ - xStar‖ ^ 2 + 2 * γ * ∑ t ∈ Finset.range T, h xStar (ξ t ω) := fun ω ↦ by
    have hp := genPolyak_pathwise_selfBounded_sum_one (T := T) (x := fun t ↦ x t ω)
      (g := fun t ↦ G (x t ω) (ξ t ω)) (h := fun t y ↦ h y (ξ t ω)) (xStar := xStar)
      hL hγ (fun t _ ↦ hsb (ξ t ω)) (fun t _ y ↦ hnonneg y (ξ t ω))
      (fun t _ ↦ hG_sub (x t ω) (ξ t ω))
      (fun t _ ↦ genPolyakIter_succ γ h G (fun k ↦ ξ k ω) x₀ t)
    simpa only [x, genPolyakIter_zero] using hp
  have hint_lhs : Integrable
      (fun ω ↦ ∑ t ∈ Finset.range T, min (1 / (2 * L)) γ * h (x t ω) (ξ t ω)) P :=
    integrable_sum_range fun t _ ↦ (hint_sample t).const_mul _
  have hint_sum_star : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, h xStar (ξ t ω)) P :=
    integrable_sum_range fun t _ ↦ hint_star_ξ t
  have hint_rhs : Integrable
      (fun ω ↦ ‖x₀ - xStar‖ ^ 2 + 2 * γ * ∑ t ∈ Finset.range T, h xStar (ξ t ω)) P :=
    (integrable_const _).add (hint_sum_star.const_mul _)
  have hint_ineq := integral_mono hint_lhs hint_rhs hpath
  rw [integral_sum_range (fun t _ ↦ (hint_sample t).const_mul _),
    integral_add (integrable_const _) (hint_sum_star.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sum_range (fun t _ ↦ hint_star_ξ t)] at hint_ineq
  have hlhs_eq : ∑ t ∈ Finset.range T, ∫ ω, min (1 / (2 * L)) γ * h (x t ω) (ξ t ω) ∂P =
      ∑ t ∈ Finset.range T, min (1 / (2 * L)) γ * ∫ ω, expectedObj h D (x t ω) ∂P :=
    Finset.sum_congr rfl fun t _ ↦ by rw [integral_const_mul, hexp_eq t]
  have hrhs_eq : ∑ t ∈ Finset.range T, ∫ ω, h xStar (ξ t ω) ∂P =
      (T : ℝ) * expectedObj h D xStar := by
    rw [Finset.sum_congr rfl fun t _ ↦ hexp_star t, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [hlhs_eq, hrhs_eq] at hint_ineq
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hdiv := mul_le_mul_of_nonneg_left hint_ineq (by positivity : 0 ≤ 1 / (T : ℝ))
  calc (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        min (1 / (2 * L)) γ * ∫ ω, expectedObj h D (x t ω) ∂P
      ≤ (1 / (T : ℝ)) * (‖x₀ - xStar‖ ^ 2 + 2 * γ * ((T : ℝ) * expectedObj h D xStar)) := hdiv
    _ = ‖x₀ - xStar‖ ^ 2 / (T : ℝ) + 2 * γ * expectedObj h D xStar := by field_simp [hT_pos.ne']

/-- **Theorem 3, Bullet 1b (`thm:generalized_polyak`, `main.tex:484-486`):** variance-form summed
guarantee preserving `γ ^ 2 * E[‖g_t‖ ^ 2]` when each `h(·, s)` is nonnegative and
`L`-self-bounded (`0 < L`, `0 ≤ γ`). -/
theorem genPolyak_stoch_selfBounded_sum_var {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure S} [IsProbabilityMeasure D] {L γ : ℝ} {h : H → S → ℝ} {G : H → S → H}
    {ξ : ℕ → Ω → S} {x₀ xStar : H} {T : ℕ} (hL : 0 < L) (hγ : 0 ≤ γ)
    (hh_meas : Measurable (Function.uncurry h)) (hG_meas : Measurable (Function.uncurry G))
    (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hsb : ∀ s : S, IsSelfBounded (fun y ↦ h y s) L)
    (hG_sub : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y)
    (hξ_meas : ∀ k : ℕ, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hlaw : ∀ k : ℕ, HasLaw (ξ k) D P) (hint_star : Integrable (fun s ↦ h xStar s) D) :
    let x := fun t ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t
    ∑ t ∈ Finset.range T, min (1 / (2 * L)) γ * (∫ ω, expectedObj h D (x t ω) ∂P) -
        γ * ∑ _t ∈ Finset.range T, expectedObj h D xStar ≤
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, γ ^ 2 * ∫ ω, ‖G (x t ω) (ξ t ω)‖ ^ 2 ∂P := by
  intro x
  obtain ⟨_, _, hint_sample, _, hexp_eq⟩ :=
    genPolyakIter_expectation_eq_of_quad_domination (x₀ := x₀) hγ hh_meas hG_meas hnonneg hG_sub
      hξ_meas hindep hlaw hint_star
      (quad_domination_of_selfBounded (xStar := xStar) hL.le hnonneg hsb hG_sub)
  obtain ⟨hint_star_ξ, hexp_star⟩ := hasLaw_integrable_and_integral_star hlaw hint_star
  have hint_grad : ∀ t : ℕ, Integrable (fun ω ↦ ‖G (x t ω) (ξ t ω)‖ ^ 2) P := fun t ↦ by
    have hX_meas := genPolyakIter_measurable γ hh_meas hG_meas hξ_meas x₀ t
    have hg_m : Measurable (fun ω ↦ ‖G (x t ω) (ξ t ω)‖ ^ 2) :=
      (continuous_norm.measurable.comp (hG_meas.comp (hX_meas.prodMk (hξ_meas t)))).pow_const 2
    refine Integrable.mono' ((hint_sample t).const_mul (2 * L)) hg_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hinf : 0 ≤ sInf (range fun y ↦ h y (ξ t ω)) :=
      le_csInf (range_nonempty _) fun _ ⟨y, hy⟩ ↦ hy ▸ hnonneg y (ξ t ω)
    exact ((hsb (ξ t ω)).norm_sq_le (hG_sub (x t ω) (ξ t ω))).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hpath : ∀ ω : Ω,
      ∑ t ∈ Finset.range T, min (1 / (2 * L)) γ * h (x t ω) (ξ t ω) -
          γ * ∑ t ∈ Finset.range T, h xStar (ξ t ω) ≤
        (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ t ∈ Finset.range T, γ ^ 2 * ‖G (x t ω) (ξ t ω)‖ ^ 2 := fun ω ↦ by
    have hp := genPolyak_pathwise_selfBounded_sum_two (T := T) (x := fun t ↦ x t ω)
      (g := fun t ↦ G (x t ω) (ξ t ω)) (h := fun t y ↦ h y (ξ t ω)) (xStar := xStar)
      hL hγ (fun t _ ↦ hsb (ξ t ω)) (fun t _ y ↦ hnonneg y (ξ t ω))
      (fun t _ ↦ hG_sub (x t ω) (ξ t ω))
      (fun t _ ↦ genPolyakIter_succ γ h G (fun k ↦ ξ k ω) x₀ t)
    simpa only [x, genPolyakIter_zero] using hp
  have hint_l1 : Integrable
      (fun ω ↦ ∑ t ∈ Finset.range T, min (1 / (2 * L)) γ * h (x t ω) (ξ t ω)) P :=
    integrable_sum_range fun t _ ↦ (hint_sample t).const_mul _
  have hint_l2 : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, h xStar (ξ t ω)) P :=
    integrable_sum_range fun t _ ↦ hint_star_ξ t
  have hint_r2 : Integrable
      (fun ω ↦ ∑ t ∈ Finset.range T, γ ^ 2 * ‖G (x t ω) (ξ t ω)‖ ^ 2) P :=
    integrable_sum_range fun t _ ↦ (hint_grad t).const_mul _
  have hint_ineq := integral_mono (hint_l1.sub (hint_l2.const_mul γ))
    ((integrable_const _).add (hint_r2.const_mul _)) hpath
  simp only [Pi.add_apply, Pi.sub_apply] at hint_ineq
  rw [integral_sub hint_l1 (hint_l2.const_mul γ),
    integral_sum_range (fun t _ ↦ (hint_sample t).const_mul _),
    integral_const_mul, integral_sum_range (fun t _ ↦ hint_star_ξ t),
    integral_add (integrable_const _) (hint_r2.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_sum_range (fun t _ ↦ (hint_grad t).const_mul _)] at hint_ineq
  have hl1 : ∑ t ∈ Finset.range T, ∫ ω, min (1 / (2 * L)) γ * h (x t ω) (ξ t ω) ∂P =
      ∑ t ∈ Finset.range T, min (1 / (2 * L)) γ * ∫ ω, expectedObj h D (x t ω) ∂P :=
    Finset.sum_congr rfl fun t _ ↦ by rw [integral_const_mul, hexp_eq t]
  have hl2 : ∑ t ∈ Finset.range T, ∫ ω, h xStar (ξ t ω) ∂P =
      ∑ _t ∈ Finset.range T, expectedObj h D xStar :=
    Finset.sum_congr rfl fun t _ ↦ hexp_star t
  have hr1 : ∑ t ∈ Finset.range T, ∫ ω, γ ^ 2 * ‖G (x t ω) (ξ t ω)‖ ^ 2 ∂P =
      ∑ t ∈ Finset.range T, γ ^ 2 * ∫ ω, ‖G (x t ω) (ξ t ω)‖ ^ 2 ∂P :=
    Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
  rwa [hl1, hl2, hr1] at hint_ineq

private lemma integrable_sqrt_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ_nn : ∀ ω : Ω, 0 ≤ Z ω) (hZ_int : Integrable Z P) :
    Integrable (fun ω ↦ Real.sqrt (Z ω)) P := by
  have hm_meas : AEStronglyMeasurable (fun ω ↦ Real.sqrt (Z ω)) P :=
    Real.continuous_sqrt.comp_aestronglyMeasurable hZ_int.aestronglyMeasurable
  refine Integrable.mono' (hZ_int.add (integrable_const 1)) hm_meas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [sq_nonneg (Real.sqrt (Z ω) - 1 / 2), Real.sq_sqrt (hZ_nn ω)]

private lemma integral_sqrt_le_sqrt_integral {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hZ_nn : ∀ ω : Ω, 0 ≤ Z ω) (hZ_int : Integrable Z P) :
    ∫ ω, Real.sqrt (Z ω) ∂P ≤ Real.sqrt (∫ ω, Z ω ∂P) := by
  set m : ℝ := ∫ ω, Real.sqrt (Z ω) ∂P
  have hm_nn : 0 ≤ m := integral_nonneg fun ω ↦ Real.sqrt_nonneg _
  rcases hm_nn.eq_or_lt with hm0 | _
  · rw [← hm0]; exact Real.sqrt_nonneg _
  · have hsqrt_int := integrable_sqrt_of_nonneg hZ_nn hZ_int
    have hpt : ∀ ω : Ω, 2 * m * Real.sqrt (Z ω) - m ^ 2 ≤ Z ω := fun ω ↦ by
      nlinarith [sq_nonneg (Real.sqrt (Z ω) - m), Real.sq_sqrt (hZ_nn ω)]
    have hineq := integral_mono ((hsqrt_int.const_mul (2 * m)).sub (integrable_const _)) hZ_int hpt
    simp only [Pi.sub_apply] at hineq
    rw [integral_sub (hsqrt_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul] at hineq
    have hm_sq : m ^ 2 ≤ ∫ ω, Z ω ∂P := by dsimp only [m] at hineq; nlinarith
    exact (Real.sqrt_sq hm_nn).symm.trans_le (Real.sqrt_le_sqrt hm_sq)

/-- **Theorem 3, Bullet 2 (`thm:generalized_polyak`, `main.tex:487-491`):** average suboptimality
guarantee for `genPolyakIter` when each `h(·, s)` is nonnegative and `G_lip`-Lipschitz (`0 < G_lip`,
`0 < γ`, `0 < T`). -/
theorem genPolyak_stoch_lipschitz_avg {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure S} [IsProbabilityMeasure D] {G_lip γ : ℝ} {h : H → S → ℝ} {G : H → S → H}
    {ξ : ℕ → Ω → S} {x₀ xStar : H} {T : ℕ} (hG_lip : 0 < G_lip) (hγ : 0 < γ) (hT : 0 < T)
    (hh_meas : Measurable (Function.uncurry h)) (hG_meas : Measurable (Function.uncurry G))
    (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hlip : ∀ (s : S) (y z : H), |h y s - h z s| ≤ G_lip * ‖y - z‖)
    (hG_sub : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y)
    (hξ_meas : ∀ k : ℕ, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hlaw : ∀ k : ℕ, HasLaw (ξ k) D P) (hint_star : Integrable (fun s ↦ h xStar s) D) :
    let x := fun t ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t
    (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, expectedObj h D (x t ω) ∂P ≤
      ‖x₀ - xStar‖ ^ 2 / (γ * T) + 2 * expectedObj h D xStar +
        G_lip * ‖x₀ - xStar‖ / Real.sqrt T +
        G_lip * Real.sqrt (2 * γ * expectedObj h D xStar) := by
  intro x
  have hdom : ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (y : H) (s : S), h y s ≤ A * h xStar s + B * ‖y - xStar‖ ^ 2 + C :=
    ⟨1, G_lip, G_lip, zero_le_one, hG_lip.le, hG_lip.le, fun y s ↦ by
      have hl := (le_abs_self (h y s - h xStar s)).trans (hlip s y xStar)
      have hn : ‖y - xStar‖ ≤ ‖y - xStar‖ ^ 2 + 1 := by
        nlinarith [sq_nonneg (‖y - xStar‖ - 1 / 2)]
      nlinarith [mul_le_mul_of_nonneg_left hn hG_lip.le]⟩
  obtain ⟨_, _, hint_sample, _, hexp_eq⟩ :=
    genPolyakIter_expectation_eq_of_quad_domination (x₀ := x₀) hγ.le hh_meas hG_meas hnonneg
      hG_sub hξ_meas hindep hlaw hint_star hdom
  obtain ⟨hint_star_ξ, hexp_star⟩ := hasLaw_integrable_and_integral_star hlaw hint_star
  have hint_sum_star : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, h xStar (ξ t ω)) P :=
    integrable_sum_range fun t _ ↦ hint_star_ξ t
  set Z : Ω → ℝ := fun ω ↦ 2 * γ / (T : ℝ) * ∑ t ∈ Finset.range T, h xStar (ξ t ω)
  have hZ_nn : ∀ ω : Ω, 0 ≤ Z ω := fun ω ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ hnonneg xStar (ξ t ω))
  have hZ_int : Integrable Z P := hint_sum_star.const_mul (2 * γ / (T : ℝ))
  have hsqrt_Z_int : Integrable (fun ω ↦ Real.sqrt (Z ω)) P :=
    integrable_sqrt_of_nonneg hZ_nn hZ_int
  set c₀ : ℝ := ‖x₀ - xStar‖ ^ 2 / (γ * T) + G_lip * ‖x₀ - xStar‖ / Real.sqrt T
  have hpath : ∀ ω : Ω,
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, h (x t ω) (ξ t ω) ≤
        c₀ + (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h xStar (ξ t ω) +
          G_lip * Real.sqrt (Z ω) := fun ω ↦ by
    have hp := genPolyak_pathwise_lipschitz_avg (T := T) (x := fun t ↦ x t ω)
      (g := fun t ↦ G (x t ω) (ξ t ω)) (h := fun t y ↦ h y (ξ t ω)) (xStar := xStar)
      hG_lip hγ hT (fun t _ y ↦ hnonneg y (ξ t ω)) (fun t _ y z ↦ hlip (ξ t ω) y z)
      (fun t _ ↦ hG_sub (x t ω) (ξ t ω))
      (fun t _ ↦ genPolyakIter_succ γ h G (fun k ↦ ξ k ω) x₀ t)
    have hx0 : x 0 ω = x₀ := genPolyakIter_zero γ h G (fun k ↦ ξ k ω) x₀
    rw [hx0] at hp
    dsimp only [c₀, Z]; linarith
  have hint_sum_sample : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, h (x t ω) (ξ t ω)) P :=
    integrable_sum_range fun t _ ↦ hint_sample t
  have hint_mid : Integrable
      (fun ω ↦ (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h xStar (ξ t ω)) P :=
    hint_sum_star.const_mul _
  have hint_12 : Integrable
      (fun ω ↦ c₀ + (2 / (T : ℝ)) * ∑ t ∈ Finset.range T, h xStar (ξ t ω)) P :=
    (integrable_const c₀).add hint_mid
  have hineq := integral_mono (hint_sum_sample.const_mul _)
    (hint_12.add (hsqrt_Z_int.const_mul G_lip)) hpath
  simp only [Pi.add_apply] at hineq
  rw [integral_const_mul, integral_sum_range (fun t _ ↦ hint_sample t),
    integral_add hint_12 (hsqrt_Z_int.const_mul G_lip),
    integral_add (integrable_const c₀) hint_mid, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_sum_range (fun t _ ↦ hint_star_ξ t),
    integral_const_mul] at hineq
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum_star : ∑ t ∈ Finset.range T, ∫ ω, h xStar (ξ t ω) ∂P =
      (T : ℝ) * expectedObj h D xStar := by
    rw [Finset.sum_congr rfl fun t _ ↦ hexp_star t, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  have hZ_exp : ∫ ω, Z ω ∂P = 2 * γ * expectedObj h D xStar := by
    dsimp only [Z]
    rw [integral_const_mul, integral_sum_range (fun t _ ↦ hint_star_ξ t), hsum_star]
    field_simp [hT_pos.ne']
  have hjensen : G_lip * ∫ ω, Real.sqrt (Z ω) ∂P ≤
      G_lip * Real.sqrt (2 * γ * expectedObj h D xStar) :=
    hZ_exp ▸ mul_le_mul_of_nonneg_left (integral_sqrt_le_sqrt_integral hZ_nn hZ_int) hG_lip.le
  have hlhs_eq : ∑ t ∈ Finset.range T, ∫ ω, h (x t ω) (ξ t ω) ∂P =
      ∑ t ∈ Finset.range T, ∫ ω, expectedObj h D (x t ω) ∂P :=
    Finset.sum_congr rfl fun t _ ↦ hexp_eq t
  have hmid_eq : (2 / (T : ℝ)) * ((T : ℝ) * expectedObj h D xStar) =
      2 * expectedObj h D xStar := by field_simp [hT_pos.ne']
  rw [hlhs_eq, hsum_star, hmid_eq] at hineq
  dsimp only [c₀] at hineq
  linarith

/-- **Counterexample for the literal statement of Theorem 3, Bullet 3 (`main.tex:495, 1097`):**
`h(x, _) = x ^ 2 / 20` on `ℝ` with `D = P = Measure.dirac ()`, `L = 1`, `μ = 1 / 10`, `γ = 10`,
`x₀ = 2`, `xStar = 0`, and `T = 1` satisfies all standing and local hypotheses of Theorem 3
bullet 3 (`a = 1 / 40`), yet `‖x_1 - xStar‖ ^ 2 = 1` strictly exceeds both `‖x_0 - xStar‖ ^ 2 *
a ^ (T + 1) = 1 / 400` and `‖x_0 - xStar‖ ^ 2 * a ^ T = 1 / 10`. -/
theorem not_genPolyak_stoch_quadGrowth_literal :
    let h : ℝ → Unit → ℝ := fun x _ ↦ x ^ 2 / 20
    let G : ℝ → Unit → ℝ := fun x _ ↦ x / 10
    let D : Measure Unit := Measure.dirac ()
    let P : Measure Unit := Measure.dirac ()
    let ξ : ℕ → Unit → Unit := fun _ _ ↦ ()
    let L : ℝ := 1
    let μ : ℝ := 1 / 10
    let γ : ℝ := 10
    let a : ℝ := (μ / 2) * min (1 / (2 * L)) γ
    let b : ℝ := 2 * γ - min (1 / (2 * L)) γ
    (∀ s : Unit, ConvexOn ℝ univ (fun x ↦ h x s)) ∧
    (∀ (x : ℝ) (s : Unit), 0 ≤ h x s) ∧
    (∀ s : Unit, IsSelfBounded (fun x ↦ h x s) L) ∧
    IsMinOn (expectedObj h D) univ (0 : ℝ) ∧
    (∀ x : ℝ, (μ / 2) * ‖x - 0‖ ^ 2 ≤ expectedObj h D x - expectedObj h D 0) ∧
    (∀ (x : ℝ) (s : Unit),
      G x s ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (h z s : EReal)) x) ∧
    iIndepFun ξ P ∧ (∀ k : ℕ, HasLaw (ξ k) D P) ∧
    (let x₁ := fun ω ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) (2 : ℝ) 1
     ¬ (∫ ω, ‖x₁ ω - (0 : ℝ)‖ ^ 2 ∂P ≤
          (∫ _ : Unit, ‖(2 : ℝ) - 0‖ ^ 2 ∂P) * a ^ (1 + 1) +
            b * ((1 - a ^ (1 + 1)) / (1 - a)) * expectedObj h D 0) ∧
     ¬ (∫ ω, ‖x₁ ω - (0 : ℝ)‖ ^ 2 ∂P ≤
          (∫ _ : Unit, ‖(2 : ℝ) - 0‖ ^ 2 ∂P) * a ^ 1 +
            b * ((1 - a ^ 1) / (1 - a)) * expectedObj h D 0)) := by
  intro h G D P ξ L μ γ a b
  have hconv : ∀ s : Unit, ConvexOn ℝ univ (fun x ↦ h x s) := fun _ ↦ by
    refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
    dsimp only [h]; simp only [smul_eq_mul]
    have hdiff : u * (x ^ 2 / 20) + v * (y ^ 2 / 20) - (u * x + v * y) ^ 2 / 20 =
        u * v * (x - y) ^ 2 / 20 := by
      calc u * (x ^ 2 / 20) + v * (y ^ 2 / 20) - (u * x + v * y) ^ 2 / 20
          = (u + v) * (u * x ^ 2 + v * y ^ 2) / 20 - (u * x + v * y) ^ 2 / 20 := by
              rw [huv]; ring
        _ = u * v * (x - y) ^ 2 / 20 := by ring
    linarith [show 0 ≤ u * v * (x - y) ^ 2 / 20 by positivity]
  have hnn : ∀ (x : ℝ) (s : Unit), 0 ≤ h x s := fun x _ ↦ by dsimp only [h]; positivity
  have hG_sub : ∀ (x : ℝ) (s : Unit),
      G x s ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (h z s : EReal)) x := fun x _ ↦ by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]; dsimp only [h, G]
    nlinarith [sq_nonneg (z - x)]
  have hsb : ∀ s : Unit, IsSelfBounded (fun x ↦ h x s) L := fun _ ↦ by
    have hbdd : BddBelow (range fun x : ℝ ↦ x ^ 2 / 20) :=
      ⟨0, fun _ ⟨x, hx⟩ ↦ by subst hx; positivity⟩
    have hinf : sInf (range fun x : ℝ ↦ x ^ 2 / 20) = 0 :=
      le_antisymm (csInf_le hbdd ⟨0, by norm_num⟩)
        (le_csInf (range_nonempty _) fun _ ⟨x, hx⟩ ↦ by subst hx; positivity)
    rw [isSelfBounded_iff]
    refine ⟨by norm_num [L], hbdd, fun x g hg ↦ ?_⟩
    have hineq := apply_add_inner_le_of_mem_subdifferential hg (x + 10 * (g - x / 10))
    rw [add_sub_cancel_left, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real] at hineq
    dsimp only [h] at hineq
    have hgx : g = x / 10 := by nlinarith [sq_nonneg (g - x / 10)]
    rw [hgx, hinf, Real.norm_eq_abs, sq_abs]
    dsimp only [h, L]
    nlinarith [sq_nonneg x]
  have hH_eq : ∀ x : ℝ, expectedObj h D x = x ^ 2 / 20 := fun x ↦ by
    simp [D, h]
  have hmin : IsMinOn (expectedObj h D) univ (0 : ℝ) := fun x _ ↦ by
    change expectedObj h D 0 ≤ expectedObj h D x
    rw [hH_eq 0, hH_eq x]; norm_num; positivity
  have hqg : ∀ x : ℝ, (μ / 2) * ‖x - 0‖ ^ 2 ≤ expectedObj h D x - expectedObj h D 0 := fun x ↦ by
    rw [hH_eq x, hH_eq 0, sub_zero, Real.norm_eq_abs, sq_abs]; dsimp only [μ]; linarith
  have hindep : iIndepFun ξ P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hmem : ∀ i ∈ S, () ∈ sets i
    · have hinter : (⋂ i ∈ S, ξ i ⁻¹' sets i) = univ := by
        ext u; cases u
        simp only [mem_iInter, mem_preimage, mem_univ, iff_true]
        exact hmem
      rw [hinter, show P univ = 1 by simp [P]]
      symm; refine Finset.prod_eq_one fun i hi ↦ ?_
      have hp : ξ i ⁻¹' sets i = univ := by
        ext u; cases u
        simpa [ξ] using hmem i hi
      simp [hp, P]
    · push Not at hmem; obtain ⟨i₀, hi₀, hnot⟩ := hmem
      have hinter : (⋂ i ∈ S, ξ i ⁻¹' sets i) = ∅ := by
        ext u; cases u; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false,
          not_forall]; exact ⟨i₀, hi₀, hnot⟩
      rw [hinter, measure_empty]; symm
      refine Finset.prod_eq_zero hi₀ ?_
      have hp : ξ i₀ ⁻¹' sets i₀ = ∅ := by ext u; cases u; simpa [ξ] using hnot
      simp [hp]
  have hlaw : ∀ k : ℕ, HasLaw (ξ k) D P := fun k ↦
    ⟨measurable_const.aemeasurable, by simp [P, D, ξ]⟩
  refine ⟨hconv, hnn, hsb, hmin, hqg, hG_sub, hindep, hlaw, ?_⟩
  have hx1_val : genPolyakIter γ h G (fun _ ↦ ()) (2 : ℝ) 1 = 1 := by
    rw [genPolyakIter_succ, genPolyakIter_zero, genPolyakStep_def,
      genPolyakStepsize_of_ne_zero _ _ _ (by norm_num [G])]
    dsimp only [h, G, γ]; rw [Real.norm_eq_abs]; norm_num
  have ha_val : a = 1 / 40 := by
    dsimp only [a, μ, L, γ]
    rw [min_eq_left (by norm_num)]; norm_num
  simp only [P, integral_dirac, hx1_val, hH_eq 0, sub_zero, Real.norm_eq_abs, ha_val]
  norm_num

/-- **Theorem 3, Bullet 3 one-step contraction (`main.tex:1218-1222`):** for `0 < L` and `0 ≤ γ`,
under `L`-self-boundedness of `h(·, s)` and `μ`-quadratic growth of `H = expectedObj h D`,
`E[‖x_{t+1} - xStar‖ ^ 2] ≤ (1 - a) * E[‖x_t - xStar‖ ^ 2] + b * H(xStar)` with
`a = (μ / 2) * min (1 / (2 * L)) γ` and `b = 2 * γ - min (1 / (2 * L)) γ`. -/
theorem genPolyak_stoch_quadGrowth_one_step {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure S} [IsProbabilityMeasure D] {L μ γ : ℝ} {h : H → S → ℝ} {G : H → S → H}
    {ξ : ℕ → Ω → S} {x₀ xStar : H} (hL : 0 < L) (hγ : 0 ≤ γ)
    (hh_meas : Measurable (Function.uncurry h)) (hG_meas : Measurable (Function.uncurry G))
    (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hsb : ∀ s : S, IsSelfBounded (fun y ↦ h y s) L)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ expectedObj h D y - expectedObj h D xStar)
    (hG_sub : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y)
    (hξ_meas : ∀ k : ℕ, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hlaw : ∀ k : ℕ, HasLaw (ξ k) D P) (hint_star : Integrable (fun s ↦ h xStar s) D) (t : ℕ) :
    let x := fun k ω ↦ genPolyakIter γ h G (fun j ↦ ξ j ω) x₀ k
    let a : ℝ := (μ / 2) * min (1 / (2 * L)) γ
    let b : ℝ := 2 * γ - min (1 / (2 * L)) γ
    ∫ ω, ‖x (t + 1) ω - xStar‖ ^ 2 ∂P ≤
      (1 - a) * (∫ ω, ‖x t ω - xStar‖ ^ 2 ∂P) + b * expectedObj h D xStar := by
  intro x a b
  obtain ⟨_, hint_norm_sq, hint_sample, hint_H, hexp_eq⟩ :=
    genPolyakIter_expectation_eq_of_quad_domination (x₀ := x₀) hγ hh_meas hG_meas hnonneg hG_sub
      hξ_meas hindep hlaw hint_star
      (quad_domination_of_selfBounded (xStar := xStar) hL.le hnonneg hsb hG_sub)
  have hint_star_ξ : Integrable (fun ω ↦ h xStar (ξ t ω)) P := (hlaw t).integrable_comp hint_star
  have hexp_star : ∫ ω, h xStar (ξ t ω) ∂P = expectedObj h D xStar :=
    (hlaw t).integral_comp
      (hh_meas.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable.aestronglyMeasurable
  set c : ℝ := min (1 / (2 * L)) γ
  have hc_nn : 0 ≤ c := le_min (by positivity) hγ
  have hint_diff : Integrable (fun ω ↦ h (x t ω) (ξ t ω) - h xStar (ξ t ω)) P :=
    (hint_sample t).sub hint_star_ξ
  have hstep_pt : ∀ ω : Ω,
      ‖x (t + 1) ω - xStar‖ ^ 2 + c * (h (x t ω) (ξ t ω) - h xStar (ξ t ω)) ≤
        ‖x t ω - xStar‖ ^ 2 + b * h xStar (ξ t ω) := fun ω ↦ by
    have hs := genPolyakStep_selfBounded_sq_le (xStar := xStar) hL hγ (hsb (ξ t ω))
      (fun y ↦ hnonneg y (ξ t ω)) (hG_sub (x t ω) (ξ t ω))
    dsimp only [x, c, b] at hs ⊢
    rw [genPolyakIter_succ]; linarith
  have hineq := integral_mono ((hint_norm_sq (t + 1)).add (hint_diff.const_mul c))
    ((hint_norm_sq t).add (hint_star_ξ.const_mul b)) hstep_pt
  simp only [Pi.add_apply] at hineq
  have hdiff_int_eq : ∫ ω, (h (x t ω) (ξ t ω) - h xStar (ξ t ω)) ∂P =
      (∫ ω, expectedObj h D (x t ω) ∂P) - expectedObj h D xStar := by
    rw [integral_sub (hint_sample t) hint_star_ξ, hexp_eq t, hexp_star]
  rw [integral_add (hint_norm_sq (t + 1)) (hint_diff.const_mul c), integral_const_mul,
    hdiff_int_eq, integral_add (hint_norm_sq t) (hint_star_ξ.const_mul b), integral_const_mul,
    hexp_star] at hineq
  have hqg_int : (μ / 2) * (∫ ω, ‖x t ω - xStar‖ ^ 2 ∂P) ≤
      (∫ ω, expectedObj h D (x t ω) ∂P) - expectedObj h D xStar := by
    have hm := integral_mono ((hint_norm_sq t).const_mul (μ / 2))
      ((hint_H t).sub (integrable_const (expectedObj h D xStar))) (fun ω ↦ hqg (x t ω))
    simp only [Pi.sub_apply] at hm
    rw [integral_const_mul, integral_sub (hint_H t) (integrable_const (expectedObj h D xStar)),
      integral_const, probReal_univ, one_smul] at hm
    exact hm
  have hmul_qg := mul_le_mul_of_nonneg_left hqg_int hc_nn
  have ha_eq : c * ((μ / 2) * ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂P) =
      a * ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂P := by dsimp only [a, c]; ring
  linarith

/-- **Repaired Theorem 3, Bullet 3 (`thm:generalized_polyak`, `main.tex:492-498`):** on a nontrivial
space `H` (`0 < L`, `0 < μ`, `0 < γ`), `0 < a ≤ 1` holds automatically (`μ ≤ 4 * L`), and unrolling
the one-step contraction over `T` steps yields the sharp closed-form bound
`E[‖x_T - xStar‖ ^ 2] ≤ ‖x₀ - xStar‖ ^ 2 * (1 - a) ^ T + b * ((1 - (1 - a) ^ T) / a) * H(xStar)`. -/
theorem genPolyak_stoch_quadGrowth [Nontrivial H] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Measure S} [IsProbabilityMeasure D] {L μ γ : ℝ} {h : H → S → ℝ} {G : H → S → H}
    {ξ : ℕ → Ω → S} {x₀ xStar : H} (hL : 0 < L) (hμ : 0 < μ) (hγ : 0 < γ)
    (hh_meas : Measurable (Function.uncurry h)) (hG_meas : Measurable (Function.uncurry G))
    (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hsb : ∀ s : S, IsSelfBounded (fun y ↦ h y s) L)
    (hqg : ∀ y : H, (μ / 2) * ‖y - xStar‖ ^ 2 ≤ expectedObj h D y - expectedObj h D xStar)
    (hG_sub : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y)
    (hξ_meas : ∀ k : ℕ, Measurable (ξ k)) (hindep : iIndepFun ξ P)
    (hlaw : ∀ k : ℕ, HasLaw (ξ k) D P) (hint_star : Integrable (fun s ↦ h xStar s) D) (T : ℕ) :
    let x := fun k ω ↦ genPolyakIter γ h G (fun j ↦ ξ j ω) x₀ k
    let a : ℝ := (μ / 2) * min (1 / (2 * L)) γ
    let b : ℝ := 2 * γ - min (1 / (2 * L)) γ
    0 < a ∧ a ≤ 1 ∧
      ∫ ω, ‖x T ω - xStar‖ ^ 2 ∂P ≤
        (∫ _ : Ω, ‖x₀ - xStar‖ ^ 2 ∂P) * (1 - a) ^ T +
          b * ((1 - (1 - a) ^ T) / a) * expectedObj h D xStar := by
  intro x a b
  obtain ⟨hint_y, _, _, _, _⟩ :=
    genPolyakIter_expectation_eq_of_quad_domination (x₀ := x₀) hγ.le hh_meas hG_meas hnonneg
      hG_sub hξ_meas hindep hlaw hint_star
      (quad_domination_of_selfBounded (xStar := xStar) hL.le hnonneg hsb hG_sub)
  have hμ_le : μ ≤ 4 * L :=
    mu_le_four_mul_of_expected_quadGrowth hsb hnonneg hG_sub hint_y hqg
  have ha_pos : 0 < a := mul_pos (half_pos hμ) (lt_min (by positivity) hγ)
  have ha_le : a ≤ 1 := by
    have hm : min (1 / (2 * L)) γ ≤ 1 / (2 * L) := min_le_left _ _
    have h1 : a ≤ (μ / 2) * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hm (by positivity)
    have h2 : (μ / 2) * (1 / (2 * L)) ≤ 1 := by
      rw [show (μ / 2) * (1 / (2 * L)) = μ / (4 * L) by ring, div_le_one (by positivity)]
      exact hμ_le
    exact h1.trans h2
  have h1ma_nn : 0 ≤ 1 - a := sub_nonneg.mpr ha_le
  refine ⟨ha_pos, ha_le, ?_⟩
  induction T with
  | zero =>
    simp only [x, genPolyakIter_zero, pow_zero, mul_one, sub_self, zero_div, mul_zero, zero_mul,
      add_zero, le_rfl]
  | succ k ih =>
    have hstep : ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂P ≤
        (1 - a) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P) + b * expectedObj h D xStar :=
      genPolyak_stoch_quadGrowth_one_step (P := P) (D := D) (x₀ := x₀) hL hγ.le
        hh_meas hG_meas hnonneg hsb hqg hG_sub hξ_meas hindep hlaw hint_star k
    have hmul := mul_le_mul_of_nonneg_left ih h1ma_nn
    have halg : (1 - a) * ((∫ _ : Ω, ‖x₀ - xStar‖ ^ 2 ∂P) * (1 - a) ^ k +
          b * ((1 - (1 - a) ^ k) / a) * expectedObj h D xStar) +
        b * expectedObj h D xStar =
      (∫ _ : Ω, ‖x₀ - xStar‖ ^ 2 ∂P) * (1 - a) ^ (k + 1) +
        b * ((1 - (1 - a) ^ (k + 1)) / a) * expectedObj h D xStar := by
      rw [pow_succ]
      field_simp [ha_pos.ne']
      ring
    exact hstep.trans (by linarith)

end TheoremThree

/-! ### `SPS_max`, `SPS_max^ℓ`, `SPS_+` transforms and Remarks 1–2 -/

section VariantsAndRemarks

/-- `SPS_max` transform `h(x, s) = f(x, s) - inf_z f(z, s)` (`main.tex:504`). -/
noncomputable def spsMaxTransform {H S : Type*} (f : H → S → ℝ) (x : H) (s : S) : ℝ :=
  f x s - sInf (range fun z ↦ f z s)

theorem spsMaxTransform_def {H S : Type*} (f : H → S → ℝ) (x : H) (s : S) :
    spsMaxTransform f x s = f x s - sInf (range fun z ↦ f z s) := by
  rfl

theorem spsMaxTransform_nonneg {H S : Type*} {f : H → S → ℝ} {s : S}
    (hbdd : BddBelow (range fun z ↦ f z s)) (x : H) :
    0 ≤ spsMaxTransform f x s :=
  spsMaxTransform_def f x s ▸ sub_nonneg.mpr (csInf_le hbdd ⟨x, rfl⟩)

/-- `SPS_max^ℓ` transform `h(x, s) = f(x, s) - q(s)` (`main.tex:505`). -/
def spsMaxLowerTransform {H S : Type*} (f : H → S → ℝ) (q : S → ℝ) (x : H) (s : S) : ℝ :=
  f x s - q s

theorem spsMaxLowerTransform_def {H S : Type*} (f : H → S → ℝ) (q : S → ℝ) (x : H) (s : S) :
    spsMaxLowerTransform f q x s = f x s - q s := by
  rfl

theorem spsMaxLowerTransform_nonneg {H S : Type*} {f : H → S → ℝ} {q : S → ℝ} {s : S}
    (hq : ∀ z : H, q s ≤ f z s) (x : H) :
    0 ≤ spsMaxLowerTransform f q x s :=
  spsMaxLowerTransform_def f q x s ▸ sub_nonneg.mpr (hq x)

/-- Exact step equivalence between `genPolyakStep` on `spsMaxLowerTransform f q` and
`TauCeti.spsStep 1 γ (q s)` (covering `SPS_max` as `q s = sInf (range (f · s))`). -/
theorem genPolyakStep_spsMaxLowerTransform_eq_spsStep {H S : Type*} [SeminormedAddCommGroup H]
    [NormedSpace ℝ H] {γ : ℝ} {f : H → S → ℝ} {q : S → ℝ} {s : S} (g : H) {x : H}
    (hγ : 0 ≤ γ) (hq : q s ≤ f x s) :
    genPolyakStep γ (fun y ↦ spsMaxLowerTransform f q y s) g x =
      TauCeti.spsStep 1 γ (q s) (fun y ↦ f y s) g x := by
  have hx : 0 ≤ spsMaxLowerTransform f q x s :=
    spsMaxLowerTransform_def f q x s ▸ sub_nonneg.mpr hq
  rw [genPolyakStep_eq_spsStep g hγ hx, TauCeti.spsStep_def, TauCeti.spsStep_def]
  congr 2
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  · rw [TauCeti.spsStepsize_of_ne_zero 1 γ 0 _ x hg,
      TauCeti.spsStepsize_of_ne_zero 1 γ (q s) _ x hg,
      TauCeti.spsUncappedStepsize_def, TauCeti.spsUncappedStepsize_def,
      spsMaxLowerTransform_def, sub_zero]

/-- `SPS_+` transform `h(x, s) = max (f(x, s) - f(xStar, s)) 0` (`main.tex:506`). -/
def spsPlusTransform {H S : Type*} (f : H → S → ℝ) (xStar x : H) (s : S) : ℝ :=
  max (f x s - f xStar s) 0

theorem spsPlusTransform_def {H S : Type*} (f : H → S → ℝ) (xStar x : H) (s : S) :
    spsPlusTransform f xStar x s = max (f x s - f xStar s) 0 := by
  rfl

@[simp] theorem spsPlusTransform_self {H S : Type*} (f : H → S → ℝ) (xStar : H) (s : S) :
    spsPlusTransform f xStar xStar s = 0 := by
  simp [spsPlusTransform_def]

theorem spsPlusTransform_nonneg {H S : Type*} (f : H → S → ℝ) (xStar x : H) (s : S) :
    0 ≤ spsPlusTransform f xStar x s :=
  spsPlusTransform_def f xStar x s ▸ le_max_right _ 0

/-- For `SPS_+`, `H(xStar) = 0` and `F(x) - F(xStar) ≤ H(x)` (`main.tex:506`). -/
theorem expectedObj_spsPlusTransform_bounds {H S : Type*} [MeasurableSpace S] {D : Measure S}
    {f : H → S → ℝ} {xStar x : H} (hf_x : Integrable (fun s ↦ f x s) D)
    (hf_star : Integrable (fun s ↦ f xStar s) D) :
    expectedObj (spsPlusTransform f xStar) D xStar = 0 ∧
      expectedObj f D x - expectedObj f D xStar ≤ expectedObj (spsPlusTransform f xStar) D x := by
  refine ⟨by simp, ?_⟩
  rw [expectedObj_def, expectedObj_def, ← integral_sub hf_x hf_star, expectedObj_def]
  have hint_pos : Integrable (fun s ↦ spsPlusTransform f xStar x s) D := by
    simpa only [spsPlusTransform_def, Pi.sub_apply] using (hf_x.sub hf_star).pos_part
  exact integral_mono (hf_x.sub hf_star) hint_pos fun s ↦ by
    rw [spsPlusTransform_def]; exact le_max_left _ 0

/-- **Remark 1 (`main.tex:509-516`):** if `h_t xStar = 0` and `0 ≤ h_t x_t`, then a single step of
Algorithm 1 satisfies `‖genPolyakStep γ h_t g_t x_t - xStar‖ ≤ ‖x_t - xStar‖`. -/
theorem norm_genPolyakStep_sub_le_of_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ} {h_t : H → ℝ} {xStar x_t g_t : H} (hγ : 0 ≤ γ)
    (hx : 0 ≤ h_t x_t) (hxStar : h_t xStar = 0)
    (hg : g_t ∈ TauCeti.subdifferential (innerₗ H) (fun y ↦ (h_t y : EReal)) x_t) :
    ‖genPolyakStep γ h_t g_t x_t - xStar‖ ≤ ‖x_t - xStar‖ := by
  have hxStar_nn : 0 ≤ h_t xStar := by rw [hxStar]
  have hsq := genPolyak_pathwise_step_sq_le hγ hx hxStar_nn hg
  rw [hxStar, mul_zero, add_zero] at hsq
  have hnn : 0 ≤ genPolyakStepsize γ h_t g_t x_t * (h_t x_t) ^ 2 :=
    mul_nonneg (genPolyakStepsize_nonneg g_t hγ hx) (sq_nonneg _)
  have hle : ‖genPolyakStep γ h_t g_t x_t - xStar‖ ^ 2 ≤ ‖x_t - xStar‖ ^ 2 := by linarith
  by_contra! hlt
  nlinarith [norm_nonneg (genPolyakStep γ h_t g_t x_t - xStar), norm_nonneg (x_t - xStar)]

/-- **Remark 1 iterate invariance (`main.tex:510-515`):** if `h xStar (ξ_t) = 0` for all `t`, then
`‖x_{t+1} - xStar‖ ≤ ‖x_t - xStar‖` and every iterate stays in `Metric.closedBall xStar
‖x₀ - xStar‖`; in particular this holds for `h(x, ξ) = max (f(x, ξ) - a) 0` whenever
`∀ ξ, f xStar ξ ≤ a`. -/
theorem norm_genPolyakIter_sub_le_of_forall_eq_zero {H S : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {γ : ℝ} {h : H → S → ℝ} {G : H → S → H} {ξ_seq : ℕ → S}
    {x₀ xStar : H} (hγ : 0 ≤ γ) (hnonneg : ∀ (y : H) (s : S), 0 ≤ h y s)
    (hzero : ∀ t : ℕ, h xStar (ξ_seq t) = 0)
    (hG : ∀ (y : H) (s : S),
      G y s ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (h z s : EReal)) y) :
    let x := genPolyakIter γ h G ξ_seq x₀
    (∀ t : ℕ, ‖x (t + 1) - xStar‖ ≤ ‖x t - xStar‖) ∧
      (∀ t : ℕ, x t ∈ Metric.closedBall xStar ‖x₀ - xStar‖) := by
  intro x
  have hstep : ∀ t : ℕ, ‖x (t + 1) - xStar‖ ≤ ‖x t - xStar‖ := fun t ↦ by
    dsimp only [x]
    rw [genPolyakIter_succ]
    exact norm_genPolyakStep_sub_le_of_eq_zero (h_t := fun y ↦ h y (ξ_seq t)) hγ
      (hnonneg _ (ξ_seq t)) (hzero t) (hG _ (ξ_seq t))
  refine ⟨hstep, fun t ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  induction t with
  | zero => simp [x]
  | succ k ih => exact (hstep k).trans ih

/-- Thresholded surrogate `h(x, s) = max (f(x, s) - a) 0` with `∀ s, f xStar s ≤ a` satisfies
`h(xStar, s) = 0` and `expectedObj h D xStar = 0` (`main.tex:515`). -/
theorem expectedObj_posPart_sub_eq_zero_of_le {H S : Type*} [MeasurableSpace S] (D : Measure S)
    {f : H → S → ℝ} {xStar : H} {a : ℝ} (ha : ∀ s : S, f xStar s ≤ a) :
    (∀ s : S, max (f xStar s - a) 0 = 0) ∧
      expectedObj (fun x s ↦ max (f x s - a) 0) D xStar = 0 := by
  have h0 : ∀ s : S, max (f xStar s - a) 0 = 0 := fun s ↦ max_eq_right (sub_nonpos.mpr (ha s))
  exact ⟨h0, by simp [h0]⟩

/-- **Remark 2 (`main.tex:518-525`):** explicit two-component stochastic objective where
`f₁(x) = -|x|` is non-convex and `f₂(x) = 2 * |x|`, yet `F(x) = (1 / 2) * |x|` has global
minimizer `xStar = 0` and `SPS_+` transforms `h₁(x) = 0` and `h₂(x) = 2 * |x|` are convex,
`2`-Lipschitz, and yield `O(1 / √T)` convergence of `(1 / T) ∑ E[F(x_t) - F(0)]` on the i.i.d.
Bernoulli space `Measure.infinitePi`. -/
theorem remark2_nonconvex_component_witness :
    let f : ℝ → Bool → ℝ := fun x b ↦ if b then -|x| else 2 * |x|
    let h : ℝ → Bool → ℝ := spsPlusTransform f 0
    let G : ℝ → Bool → ℝ := fun x b ↦ if b then 0 else if 0 ≤ x then 2 else -2
    let D : Measure Bool := (2⁻¹ : ENNReal) • Measure.dirac true +
      (2⁻¹ : ENNReal) • Measure.dirac false
    let P : Measure (ℕ → Bool) := Measure.infinitePi (fun _ : ℕ ↦ D)
    let ξ : ℕ → (ℕ → Bool) → Bool := fun k ω ↦ ω k
    ¬ ConvexOn ℝ univ (fun x ↦ f x true) ∧
    (∀ x : ℝ, h x true = 0 ∧ h x false = 2 * |x|) ∧
    (∀ b : Bool, ConvexOn ℝ univ (fun x ↦ h x b)) ∧
    IsProbabilityMeasure D ∧ IsProbabilityMeasure P ∧
    (∀ x : ℝ, expectedObj f D x = (1 / 2 : ℝ) * |x|) ∧
    IsMinOn (expectedObj f D) univ (0 : ℝ) ∧
    expectedObj h D 0 = 0 ∧
    (∀ x : ℝ, expectedObj f D x - expectedObj f D 0 ≤ expectedObj h D x) ∧
    (∀ (γ : ℝ) (x₀ : ℝ) (T : ℕ), 0 < γ → 0 < T →
      let x := fun t (ω : ℕ → Bool) ↦ genPolyakIter γ h G (fun k ↦ ξ k ω) x₀ t
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          (∫ ω, expectedObj f D (x t ω) ∂P - expectedObj f D 0) ≤
        ‖x₀ - (0 : ℝ)‖ ^ 2 / (γ * T) + 2 * ‖x₀ - (0 : ℝ)‖ / Real.sqrt T) := by
  intro f h G D P ξ
  have hnot_conv : ¬ ConvexOn ℝ univ (fun x ↦ f x true) := by
    intro hc
    have hmid := hc.2 (mem_univ (-1 : ℝ)) (mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [f, ↓reduceIte, smul_eq_mul] at hmid
    norm_num at hmid
  have hh_vals : ∀ x : ℝ, h x true = 0 ∧ h x false = 2 * |x| := fun x ↦ by
    dsimp only [h]
    rw [spsPlusTransform_def, spsPlusTransform_def]
    dsimp only [f]
    constructor
    · simp only [↓reduceIte, abs_zero, neg_zero, sub_zero, max_eq_right_iff, Left.neg_nonpos_iff,
        abs_nonneg]
    · simp only [Bool.false_eq_true, ↓reduceIte, abs_zero, mul_zero, sub_zero, max_eq_left_iff]
      positivity
  have hh_conv : ∀ b : Bool, ConvexOn ℝ univ (fun x ↦ h x b) := fun b ↦ by
    cases b
    · refine ⟨convex_univ, fun x _ y _ u v hu hv _ ↦ ?_⟩
      simp only [(hh_vals _).2, smul_eq_mul]
      calc 2 * |u * x + v * y| ≤ 2 * (|u * x| + |v * y|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two
        _ = u * (2 * |x|) + v * (2 * |y|) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]; ring
    · refine ⟨convex_univ, fun x _ y _ u v _ _ _ ↦ ?_⟩
      simp [(hh_vals _).1]
  have hD_prob : IsProbabilityMeasure D := by
    refine ⟨?_⟩
    dsimp only [D]
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Measure.dirac_apply' _ MeasurableSet.univ]
    simp only [indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two
  have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  have hint_bool : ∀ g : Bool → ℝ, Integrable g D := fun _ ↦ Integrable.of_finite
  have hint_D : ∀ g : Bool → ℝ, ∫ b, g b ∂D = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := by
    intro g
    have hfin_t : IsFiniteMeasure ((2⁻¹ : ENNReal) • Measure.dirac true) :=
      ⟨by simp [ENNReal.inv_lt_top]⟩
    have hfin_f : IsFiniteMeasure ((2⁻¹ : ENNReal) • Measure.dirac false) :=
      ⟨by simp [ENNReal.inv_lt_top]⟩
    dsimp only [D]
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  have hF_eq : ∀ x : ℝ, expectedObj f D x = (1 / 2 : ℝ) * |x| := fun x ↦ by
    rw [expectedObj_def, hint_D]
    have hft : f x true = -|x| := rfl
    have hff : f x false = 2 * |x| := rfl
    rw [hft, hff]; ring
  have hH_eq : ∀ x : ℝ, expectedObj h D x = |x| := fun x ↦ by
    rw [expectedObj_def, hint_D, (hh_vals x).1, (hh_vals x).2]; ring
  have hF_min : IsMinOn (expectedObj f D) univ (0 : ℝ) := fun x _ ↦ by
    change expectedObj f D 0 ≤ expectedObj f D x
    rw [hF_eq 0, hF_eq x, abs_zero, mul_zero]; positivity
  have hbounds := fun x : ℝ ↦ expectedObj_spsPlusTransform_bounds (D := D) (f := f) (xStar := 0)
    (x := x) (hint_bool _) (hint_bool _)
  have hh_meas : Measurable (Function.uncurry h) := by
    have heq : Function.uncurry h = fun p : ℝ × Bool ↦ if p.2 then (0 : ℝ) else 2 * |p.1| := by
      ext ⟨x, b⟩; cases b
      · exact (hh_vals x).2
      · exact (hh_vals x).1
    rw [heq]
    exact Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const
      (measurable_const.mul (continuous_abs.measurable.comp measurable_fst))
  have hG_meas : Measurable (Function.uncurry G) := by
    dsimp only [Function.uncurry, G]
    refine Measurable.ite (measurable_snd (measurableSet_singleton true)) measurable_const ?_
    exact Measurable.ite (measurable_fst measurableSet_Ici) measurable_const measurable_const
  have hG_sub : ∀ (x : ℝ) (b : Bool),
      G x b ∈ TauCeti.subdifferential (innerₗ ℝ) (fun z ↦ (h z b : EReal)) x := fun x b ↦ by
    rw [TauCeti.mem_subdifferential_coe_iff]; intro z
    rw [innerₗ_apply_apply, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial,
      RCLike.re_to_real]
    cases b
    · simp only [(hh_vals _).2, G, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hx
      · rw [abs_of_nonneg hx]; linarith [le_abs_self z]
      · rw [abs_of_neg (not_le.mp hx)]; linarith [neg_abs_le z]
    · simp [(hh_vals _).1, G]
  have hlip : ∀ (b : Bool) (y z : ℝ), |h y b - h z b| ≤ 2 * ‖y - z‖ := fun b y z ↦ by
    cases b
    · rw [(hh_vals y).2, (hh_vals z).2, ← mul_sub, abs_mul, show |(2 : ℝ)| = 2 by norm_num,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub y z) zero_le_two
    · rw [(hh_vals y).1, (hh_vals z).1, sub_self, abs_zero]; positivity
  have hξ_meas : ∀ k : ℕ, Measurable (ξ k) := fun k ↦ measurable_pi_apply k
  have hindep : iIndepFun ξ P := by
    dsimp only [ξ, P]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ D) (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
  have hlaw : ∀ k : ℕ, HasLaw (ξ k) D P := fun k ↦
    ⟨(hξ_meas k).aemeasurable, by
      dsimp only [ξ, P]; exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ D) k⟩
  refine ⟨hnot_conv, hh_vals, hh_conv, hD_prob, hP_prob, hF_eq, hF_min, (hbounds 0).1,
    fun x ↦ (hbounds x).2, fun γ x₀ T hγ hT ↦ ?_⟩
  intro x
  have hthm : (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, expectedObj h D (x t ω) ∂P ≤
      ‖x₀ - (0 : ℝ)‖ ^ 2 / (γ * T) + 2 * ‖x₀ - (0 : ℝ)‖ / Real.sqrt T := by
    have ht := genPolyak_stoch_lipschitz_avg (P := P) (D := D) (x₀ := x₀) (xStar := (0 : ℝ))
      (G_lip := 2) zero_lt_two hγ hT hh_meas hG_meas (fun y b ↦ spsPlusTransform_nonneg f 0 y b)
      hlip hG_sub hξ_meas hindep hlaw (hint_bool _)
    dsimp only at ht
    rwa [(hbounds 0).1, mul_zero, mul_zero, Real.sqrt_zero, mul_zero, add_zero, add_zero] at ht
  have hdom : ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧
      ∀ (y : ℝ) (b : Bool), h y b ≤ A * h 0 b + B * ‖y - (0 : ℝ)‖ ^ 2 + C :=
    ⟨1, 2, 2, zero_le_one, zero_le_two, zero_le_two, fun y b ↦ by
      have hl := (le_abs_self (h y b - h 0 b)).trans (hlip b y 0)
      nlinarith [sq_nonneg (‖y - (0 : ℝ)‖ - 1 / 2)]⟩
  obtain ⟨_, _, _, hint_H, _⟩ := genPolyakIter_expectation_eq_of_quad_domination (P := P) (D := D)
    (x₀ := x₀) (xStar := (0 : ℝ)) hγ.le hh_meas hG_meas
    (fun y b ↦ spsPlusTransform_nonneg f 0 y b) hG_sub hξ_meas hindep hlaw (hint_bool _) hdom
  have hF_int : ∀ t : ℕ, Integrable (fun ω ↦ expectedObj f D (x t ω)) P := fun t ↦ by
    have heq : (fun ω ↦ expectedObj f D (x t ω)) = fun ω ↦ (1 / 2 : ℝ) * expectedObj h D (x t ω) :=
      funext fun ω ↦ by rw [hF_eq, hH_eq]
    rw [heq]; exact (hint_H t).const_mul _
  have hsum_le : ∑ t ∈ Finset.range T, (∫ ω, expectedObj f D (x t ω) ∂P - expectedObj f D 0) ≤
      ∑ t ∈ Finset.range T, ∫ ω, expectedObj h D (x t ω) ∂P := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hc : expectedObj f D 0 = ∫ _ : ℕ → Bool, expectedObj f D 0 ∂P := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hc, ← integral_sub (hF_int t) (integrable_const _)]
    exact integral_mono ((hF_int t).sub (integrable_const _)) (hint_H t) fun ω ↦
      (hbounds (x t ω)).2
  exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans hthm

end VariantsAndRemarks

end Papers.arxiv_2505_20219

end
