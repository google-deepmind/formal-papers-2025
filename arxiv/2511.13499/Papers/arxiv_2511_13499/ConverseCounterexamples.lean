module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Alan, Bart De Schutter, "Uniform
   Feasibility For Smoothed Backup Control Barrier Functions", arXiv:2511.13499,
   https://arxiv.org/abs/2511.13499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13499.ConverseSafety
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Converse Safety Counterexamples and Unbounded-Set Obstructions

Formalization of the Section II counterexamples and Remark 1 obstruction from Anil Alan and
Bart De Schutter, "Uniform Feasibility For Smoothed Backup Control Barrier Functions"
(`arXiv:2511.13499v2`), proved in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Literal class-$\mathcal{K}_\infty\mathcal{K}$ discrepancy counterexamples**:
   `not_exists_isClassKKLiteral` (the literal definition is uninhabited) and
   `counterexample_converse_literal_eCBF` (even restricting strict monotonicity in the norm argument
   to positive barrier values fails the converse eCBF theorem on a compact nonempty
   `EuclideanSpace ℝ (Fin 1)` safe set with `C¹` dynamics `f : E1 → ℝ → E1`, nonempty
   `Uset : Set ℝ`, and admissible controller `k : E1 → ℝ`).
2. **Unbounded-set CBF obstruction (Remark 1 / Mestres et al., Example IV.1)**:
   `not_isCBF_of_tendsto_lieDeriv_atBot_on_levelSet` (if the Lie derivative along a level set
   `h x = c ≥ 0` becomes arbitrarily negative, no class-$\mathcal{K}$ CBF can hold) and
   `witness_converse_general_unbounded` (explicit 2D unbounded half-plane safe set `h x = x 1`
   with `Uset = Icc (-1 : ℝ) 1` and `C¹` control-affine dynamics
   `f x u = (0, -(x 0)^2 * x 1 + u)` whose `u = 0` feedback is safe and satisfies
   `IsECBF f Uset h` via `converse_general`, yet `¬ IsCBF f Uset h`).

## Main declarations

* `Papers.arxiv_2511_13499.not_exists_isClassKKLiteral`
* `Papers.arxiv_2511_13499.counterexample_converse_literal_eCBF`
* `Papers.arxiv_2511_13499.not_isCBF_of_tendsto_lieDeriv_atBot_on_levelSet`
* `Papers.arxiv_2511_13499.witness_converse_general_unbounded`

## Source correspondence

- Source file: `ECC2025.tex`, Section II.A--II.B
  (lines 194–270, including Remark 1 / Example IV.1 of Mestres et al.).

## Formalization Notes

- **Class-$\mathcal{K}_\infty\mathcal{K}$ second-argument condition**: the literal requirement
  `∀ r ≥ 0, ODE.IsClassK (fun s ↦ γ r s)` forces `s ↦ γ 0 s` to be strictly increasing while
  `γ 0 s = 0` for all `s ≥ 0` (`not_exists_isClassKKLiteral`). Relaxing to `r > 0` still leaves
  `γ r 0 = 0` for `r > 0`, which refutes the converse eCBF statement at `x = 0`
  (`counterexample_converse_literal_eCBF`).
-/

public section

open Filter Metric Set Topology

namespace Papers.arxiv_2511_13499

/-! ## 1. Counterexamples for Literal Class-$\mathcal{K}_\infty\mathcal{K}$ -/

section LiteralClassKKCounterexamples

/-- **Literal class-$\mathcal{K}_\infty\mathcal{K}$ is empty**: requiring `s ↦ γ r s` to be
class-$\mathcal{K}$ for all `r ≥ 0` forces `s ↦ γ 0 s` to be both identically `0` and strictly
increasing on `[0, ∞)`. -/
theorem not_exists_isClassKKLiteral : ¬ ∃ γ : ℝ → ℝ → ℝ, IsClassKKLiteral γ := by
  rintro ⟨γ, _, hKinf, hK⟩
  have h00 : γ 0 0 = 0 := (hKinf 0 le_rfl).isClassK.map_zero
  have h01 : γ 0 1 = 0 := (hKinf 1 zero_le_one).isClassK.map_zero
  have hlt : γ 0 0 < γ 0 1 := (hK 0 le_rfl).strictMonoOn le_rfl zero_le_one zero_lt_one
  linarith

/-- **Refutation of the literal converse eCBF statement on a compact `EuclideanSpace ℝ (Fin 1)`
safe set**: for `h x = 1 - (x 0 + 1 / 2) ^ 2`, `f x _ = (1 / 4 - x 0) • single 0 1`, `Uset = {0}`,
and `k _ = 0`, `safeSet h` is compact and nonempty, `h` is `C¹` with regular value `0`, `Uset` is
nonempty with `∀ x ∈ safeSet h, k x ∈ Uset`, `f` is jointly `C¹`, `x ↦ f x (k x)` is `C¹` and
strictly safe (hence safe) on `safeSet h`, yet no `γ` satisfying `∀ r > 0, γ r 0 = 0` (in
particular, no `γ` with `∀ r > 0, ODE.IsClassK (fun s ↦ γ r s)`) can satisfy the eCBF inequality
at `x = 0`. -/
theorem counterexample_converse_literal_eCBF :
    ∃ (h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (Uset : Set ℝ) (k : EuclideanSpace ℝ (Fin 1) → ℝ),
      (safeSet h).Nonempty ∧
      IsCompact (safeSet h) ∧ ContDiff ℝ 1 h ∧ RegularValue h 0 ∧
      Uset.Nonempty ∧ (∀ x ∈ safeSet h, k x ∈ Uset) ∧
      ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ f p.1 p.2) ∧
      ContDiff ℝ 1 (fun x ↦ f x (k x)) ∧
      IsStrictlySafe (fun x ↦ f x (k x)) (safeSet h) ∧
      IsSafe (fun x ↦ f x (k x)) (safeSet h) ∧
      ¬ ∃ γ : ℝ → ℝ → ℝ,
        (∀ r > 0, γ r 0 = 0) ∧
        ∀ x ∈ safeSet h, ∀ ε > 0, ∃ u ∈ Uset, -γ (h x) ‖x‖ - ε < lieDeriv h (f x u) x := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let e₀ : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let p₀ : E1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have he0 : p₀ e₀ = 1 := by
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1
    simp
  have he0_norm : ‖e₀‖ = 1 := by
    dsimp [e₀]
    rw [PiLp.norm_single, norm_one]
  let h : E1 → ℝ := fun x ↦ 1 - (x 0 + 1 / 2) ^ 2
  let F : E1 → E1 := fun x ↦ (1 / 4 - x 0) • e₀
  let f : E1 → ℝ → E1 := fun x _ ↦ F x
  let Uset : Set ℝ := {0}
  let k : E1 → ℝ := fun _ ↦ 0
  have hh_eq : h = fun x ↦ 1 - (p₀ x + 1 / 2) ^ 2 := rfl
  have hh_c1 : ContDiff ℝ 1 h := by
    rw [hh_eq]
    exact contDiff_const.sub ((p₀.contDiff.add contDiff_const).pow 2)
  have hF_c1 : ContDiff ℝ 1 (fun x ↦ f x (k x)) := by
    change ContDiff ℝ 1 (fun x : E1 ↦ ((1 / 4 : ℝ) - p₀ x) • e₀)
    exact (contDiff_const.sub p₀.contDiff).smul contDiff_const
  have hf_c1 : ContDiff ℝ 1 (fun p : E1 × ℝ ↦ f p.1 p.2) := hF_c1.comp contDiff_fst
  have hp₀_fderiv : ∀ x : E1, fderiv ℝ h x = (-(2 * (x 0 + 1 / 2))) • p₀ := fun x ↦ by
    have h1 : HasFDerivAt (fun y : E1 ↦ p₀ y + 1 / 2) p₀ x := p₀.hasFDerivAt.add_const (1 / 2)
    have h2 : HasFDerivAt (fun y : E1 ↦ (p₀ y + 1 / 2) ^ 2)
        ((2 * (p₀ x + 1 / 2)) • p₀) x := by
      convert h1.pow 2 using 1
      ext v
      simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one, pow_one, nsmul_eq_mul]
      ring
    have h3 : HasFDerivAt (fun y : E1 ↦ 1 - (p₀ y + 1 / 2) ^ 2)
        ((-(2 * (p₀ x + 1 / 2))) • p₀) x := by
      convert h2.const_sub 1 using 1
      ext v
      simp
    rw [hh_eq]
    exact h3.fderiv
  have hsafe_coord : ∀ x : E1, x ∈ safeSet h ↔ -3 / 2 ≤ x 0 ∧ x 0 ≤ 1 / 2 := fun x ↦ by
    rw [mem_safeSet_iff]
    change 0 ≤ 1 - (x 0 + 1 / 2) ^ 2 ↔ _
    constructor <;> intro hx
    · have hsq : (x 0 + 1 / 2) ^ 2 ≤ 1 ^ 2 := by linarith
      have habs : |x 0 + 1 / 2| ≤ 1 := abs_le_of_sq_le_sq hsq (by norm_num)
      rw [abs_le] at habs
      constructor <;> linarith
    · have habs : |x 0 + 1 / 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hsq : (x 0 + 1 / 2) ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by simpa using habs)
      linarith
  have hcomp : IsCompact (safeSet h) := by
    refine (isCompact_closedBall (0 : E1) (3 / 2)).of_isClosed_subset
      (isClosed_safeSet hh_c1.continuous) fun x hx ↦ ?_
    obtain ⟨hlo, hhi⟩ := (hsafe_coord x).mp hx
    rw [mem_closedBall_zero_iff]
    have hsq : ‖x‖ ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x 0)]
    exact le_of_sq_le_sq hsq (by norm_num)
  have hreg : RegularValue h 0 := fun x hx hgrad ↦ by
    have h0 : fderiv ℝ h x e₀ = 0 := by
      rw [← lieDeriv_eq_fderiv, lieDeriv_def, hgrad, inner_zero_left]
    rw [hp₀_fderiv x] at h0
    have hmul : -(2 * (x 0 + 1 / 2)) = 0 := by simpa [he0] using h0
    have hsq : (x 0 + 1 / 2) ^ 2 = 1 := by linarith [show 0 = 1 - (x 0 + 1 / 2) ^ 2 from hx.symm]
    have hx_eq : x 0 + 1 / 2 = 0 := by linarith
    rw [hx_eq] at hsq
    norm_num at hsq
  have hss : IsStrictlySafe F (safeSet h) := by
    intro x₀ hx₀
    let x : ℝ → E1 := fun t ↦ (1 / 4 + (x₀ 0 - 1 / 4) * Real.exp (-t)) • e₀
    have hx_coord : ∀ t : ℝ, x t 0 = 1 / 4 + (x₀ 0 - 1 / 4) * Real.exp (-t) := fun t ↦ by
      change (1 / 4 + (x₀ 0 - 1 / 4) * Real.exp (-t)) * p₀ e₀ = _
      rw [he0, mul_one]
    have hx_sol : ODE.IsGlobalForwardODESol F univ x₀ x := by
      refine ⟨?_, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
      · ext i
        fin_cases i
        change (1 / 4 + (x₀ 0 - 1 / 4) * Real.exp (-0)) * p₀ e₀ = x₀ 0
        rw [he0, mul_one, neg_zero, Real.exp_zero, mul_one]
        ring
      · have hscalar : HasDerivAt (fun s : ℝ ↦ 1 / 4 + (x₀ 0 - 1 / 4) * Real.exp (-s))
            (1 / 4 - x t 0) t := by
          have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
            simpa using ((hasDerivAt_id t).neg).exp
          have hd := ((hexp.const_mul (x₀ 0 - 1 / 4)).const_add (1 / 4))
          refine hd.congr_deriv ?_
          rw [hx_coord t]; ring
        have hF_eq : F (x t) = (1 / 4 - x t 0) • e₀ := rfl
        rw [hF_eq]
        exact (hscalar.smul_const e₀).hasDerivWithinAt
    have hF_lip : LocallyLipschitzOn univ F := by
      have hlip : LipschitzWith 1 F := LipschitzWith.of_dist_le_mul fun a b ↦ by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
        have hsub : F a - F b = (b 0 - a 0) • e₀ := by
          dsimp [F]; rw [← sub_smul]; congr 1; ring
        rw [hsub, norm_smul, Real.norm_eq_abs, he0_norm, mul_one, abs_sub_comm]
        have hle := PiLp.norm_apply_le (a - b) (0 : Fin 1)
        rwa [PiLp.sub_apply, Real.norm_eq_abs] at hle
      exact hlip.locallyLipschitz.locallyLipschitzOn
    refine ⟨⟨x, hx_sol⟩, fun y hy t ht ↦ ?_⟩
    have hy_eq : y t = x t := ODE.eqOn_Ici_of_locallyLipschitzOn hF_lip hy hx_sol ht.le
    rw [hy_eq, interior_safeSet_eq hh_c1 hreg]
    change 0 < 1 - (x t 0 + 1 / 2) ^ 2
    obtain ⟨hlo, hhi⟩ := (hsafe_coord x₀).mp hx₀
    have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
    have hexp_lt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hlo_t : -3 / 2 < x t 0 := by
      rw [hx_coord t]
      rcases le_total 0 (x₀ 0 - 1 / 4) with hpos | hneg
      · nlinarith
      · rcases eq_or_lt_of_le hneg with h0 | hlt0
        · rw [h0]; linarith
        · have : x₀ 0 - 1 / 4 < (x₀ 0 - 1 / 4) * Real.exp (-t) := by
            simpa using mul_lt_mul_of_neg_left hexp_lt hlt0
          linarith
    have hhi_t : x t 0 < 1 / 2 := by
      rw [hx_coord t]
      rcases le_total (x₀ 0 - 1 / 4) 0 with hneg | hpos
      · have : (x₀ 0 - 1 / 4) * Real.exp (-t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hexp_pos.le
        linarith
      · rcases eq_or_lt_of_le hpos with h0 | hgt0
        · rw [← h0]; linarith
        · have : (x₀ 0 - 1 / 4) * Real.exp (-t) < x₀ 0 - 1 / 4 := by
            simpa using mul_lt_mul_of_pos_left hexp_lt hgt0
          linarith
    have habs : |x t 0 + 1 / 2| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hsq : (x t 0 + 1 / 2) ^ 2 < 1 ^ 2 := sq_lt_sq.mpr (by simpa using habs)
    linarith
  have hsafe_ne : (safeSet h).Nonempty := ⟨0, (hsafe_coord 0).mpr (by norm_num)⟩
  have hU_ne : Uset.Nonempty := ⟨0, rfl⟩
  have hk_mem : ∀ x ∈ safeSet h, k x ∈ Uset := fun _ _ ↦ rfl
  refine ⟨h, f, Uset, k, hsafe_ne, hcomp, hh_c1, hreg, hU_ne, hk_mem, hf_c1, hF_c1, hss,
    hss.isSafe, ?_⟩
  rintro ⟨γ, hγ0, hspec⟩
  have h0_mem : (0 : E1) ∈ safeSet h := (hsafe_coord 0).mpr (by norm_num)
  obtain ⟨u, _, hlt⟩ := hspec 0 h0_mem (1 / 8) (by norm_num)
  have hval : h (0 : E1) = 3 / 4 := by norm_num [h]
  have hnorm0 : ‖(0 : E1)‖ = 0 := norm_zero
  have hγ_val : γ (h 0) ‖(0 : E1)‖ = 0 := by
    rw [hval, hnorm0]
    exact hγ0 (3 / 4) (by norm_num)
  have hlie0 : lieDeriv h (f 0 u) 0 = -1 / 4 := by
    rw [lieDeriv_eq_fderiv, hp₀_fderiv 0]
    have hFu : f 0 u = (1 / 4 : ℝ) • e₀ := by simp [f, F]
    rw [hFu]
    simp [he0]
    norm_num
  linarith

end LiteralClassKKCounterexamples

/-! ## 2. Unbounded-Set Obstruction for Class-$\mathcal{K}$ CBFs (Remark 1) -/

section UnboundedObstruction

/-- **Level-set obstruction to class-$\mathcal{K}$ CBFs (Remark 1)**: if on a constant level set
`h x = c` inside `safeSet h` the Lie derivative `lieDeriv h (f x u) x` becomes arbitrarily
negative uniformly over `u ∈ Uset`, then `h` cannot be a CBF for `(f, Uset)`. -/
theorem not_isCBF_of_tendsto_lieDeriv_atBot_on_levelSet
    {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → U → E} {Uset : Set U} {h : E → ℝ} {c : ℝ}
    (hunb : ∀ B : ℝ, ∃ x ∈ safeSet h, h x = c ∧ ∀ u ∈ Uset, lieDeriv h (f x u) x < B) :
    ¬ IsCBF f Uset h := by
  rintro ⟨_, α, _, hspec⟩
  obtain ⟨x, hxS, hxc, hlie⟩ := hunb (-(α c) - 1)
  obtain ⟨u, hu, hlt⟩ := hspec x hxS 1 one_pos
  have hu_lt := hlie u hu
  rw [hxc] at hlt
  change -α c - 1 < lieDeriv h (f x u) x at hlt
  linarith

/-- **Unbounded converse-safety witness separating `IsECBF` and `IsCBF` (Remark 1 / Mestres et al.,
Example IV.1)**: on `EuclideanSpace ℝ (Fin 2)` with `h x = x 1`, `Uset = Icc (-1 : ℝ) 1`, and
`C¹` control-affine dynamics `f x u = (0, -(x 0) ^ 2 * x 1 + u)`, the safe set `safeSet h` is
unbounded, `h` is `C¹` with regular value `0`, the feedback `u = 0 ∈ Uset` renders `safeSet h`
safe (with trajectories `(x₀ 0, x₀ 1 * exp(-(x₀ 0)^2 * t))`), `converse_general` certifies
`IsECBF f Uset h`, yet `¬ IsCBF f Uset h`. -/
theorem witness_converse_general_unbounded :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let h : E2 → ℝ := fun x ↦ x 1
    let f : E2 → ℝ → E2 := fun x u ↦ WithLp.toLp 2 ![0, -(x 0 ^ 2) * x 1 + u]
    let Uset : Set ℝ := Set.Icc (-1 : ℝ) 1
    ContDiff ℝ 1 h ∧ RegularValue h 0 ∧ ¬ Bornology.IsBounded (safeSet h) ∧
      ContDiff ℝ 1 (fun x ↦ f x 0) ∧ IsSafe (fun x ↦ f x 0) (safeSet h) ∧
      IsECBF f Uset h ∧ ¬ IsCBF f Uset h := by
  dsimp only
  let E2 := EuclideanSpace ℝ (Fin 2)
  let h : E2 → ℝ := fun x ↦ x 1
  let f : E2 → ℝ → E2 := fun x u ↦ WithLp.toLp 2 ![0, -(x 0 ^ 2) * x 1 + u]
  let Uset : Set ℝ := Set.Icc (-1 : ℝ) 1
  let p₀ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : E2 →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let e₁ : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he1_0 : e₁ 0 = 0 := by
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 0 = 0
    simp
  have he1_1 : e₁ 1 = 1 := by
    change (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)).ofLp 1 = 1
    simp
  have hF_eq : ∀ x : E2, f x 0 = (-(p₀ x ^ 2 * p₁ x)) • e₁ := fun x ↦ by
    ext i
    fin_cases i
    · change (0 : ℝ) = (-(x 0 ^ 2 * x 1)) * e₁ 0
      rw [he1_0, mul_zero]
    · change -(x 0 ^ 2) * x 1 + 0 = (-(x 0 ^ 2 * x 1)) * e₁ 1
      rw [he1_1, mul_one]
      ring
  have hh_c1 : ContDiff ℝ 1 h := p₁.contDiff
  have hp₁_fderiv : ∀ x : E2, fderiv ℝ h x = p₁ := fun x ↦ p₁.hasFDerivAt.fderiv
  have hreg : RegularValue h 0 := fun x _ hgrad ↦ by
    have h0 : fderiv ℝ h x e₁ = 0 := by
      rw [← lieDeriv_eq_fderiv, lieDeriv_def, hgrad, inner_zero_left]
    rw [hp₁_fderiv x] at h0
    have h1 : e₁ 1 = 0 := h0
    linarith [he1_1]
  have hunb_set : ¬ Bornology.IsBounded (safeSet h) := by
    intro hbd
    rw [Metric.isBounded_iff] at hbd
    obtain ⟨C, hC⟩ := hbd
    let xR : E2 := WithLp.toLp 2 ![max C 0 + 1, 0]
    have hxR : xR ∈ safeSet h := by
      rw [mem_safeSet_iff]
      change 0 ≤ (0 : ℝ)
      exact le_rfl
    have h0_mem : (0 : E2) ∈ safeSet h := by
      rw [mem_safeSet_iff]
      change 0 ≤ (0 : ℝ)
      exact le_rfl
    have hdist_le : dist xR 0 ≤ C := hC hxR h0_mem
    have h0_le_norm : |xR 0| ≤ ‖xR‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le xR (0 : Fin 2)
    have hxR0 : xR 0 = max C 0 + 1 := rfl
    rw [dist_zero_right] at hdist_le
    rw [hxR0, abs_of_nonneg (by linarith [le_max_right C 0])] at h0_le_norm
    linarith [le_max_left C 0]
  have hF_c1 : ContDiff ℝ 1 (fun x ↦ f x 0) := by
    have hfun : (fun x : E2 ↦ f x 0) = fun x ↦ (-(p₀ x ^ 2 * p₁ x)) • e₁ := funext hF_eq
    rw [hfun]
    exact ((p₀.contDiff.pow 2).mul p₁.contDiff).neg.smul contDiff_const
  have hsafe : IsSafe (fun x ↦ f x 0) (safeSet h) := by
    intro x₀ hx₀
    let x : ℝ → E2 := fun t ↦ WithLp.toLp 2 ![x₀ 0, x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * t))]
    refine ⟨1, zero_lt_one, x, ?_, fun t ht ↦ ?_⟩
    · ext i
      fin_cases i
      · rfl
      · change x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * 0)) = x₀ 1
        simp
    · refine ⟨?_, ?_⟩
      · have hx_vec : x = fun s : ℝ ↦
            x₀ 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
              (x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * s))) • e₁ := by
          ext s i
          fin_cases i
          · change x₀ 0 = x₀ 0 * 1 + (x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * s))) * e₁ 0
            rw [he1_0, mul_zero, mul_one, add_zero]
          · change x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * s)) =
              x₀ 0 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)).ofLp 1 +
                (x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * s))) * e₁ 1
            simp [he1_1]
        have hcoord1 : HasDerivAt (fun s : ℝ ↦ x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * s)))
            (-(x₀ 0 ^ 2) * (x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * t)))) t := by
          have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(x₀ 0 ^ 2 * s)))
              ((-(x₀ 0 ^ 2)) * Real.exp (-(x₀ 0 ^ 2 * t))) t := by
            have hlin : HasDerivAt (fun s : ℝ ↦ -(x₀ 0 ^ 2 * s)) (-(x₀ 0 ^ 2)) t := by
              simpa using ((hasDerivAt_id t).const_mul (x₀ 0 ^ 2)).fun_neg
            simpa [mul_comm] using hlin.exp
          simpa [mul_assoc, mul_left_comm] using hexp.const_mul (x₀ 1)
        have htot : HasDerivAt x
            ((-(x₀ 0 ^ 2) * (x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * t)))) • e₁) t := by
          rw [hx_vec]
          have hconst := hasDerivAt_const t (x₀ 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
          simpa using hconst.fun_add (hcoord1.smul_const e₁)
        have hfx : f (x t) 0 = (-(x₀ 0 ^ 2) * (x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * t)))) • e₁ := by
          rw [hF_eq (x t)]
          have hx0 : p₀ (x t) = x₀ 0 := rfl
          have hx1 : p₁ (x t) = x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * t)) := rfl
          rw [hx0, hx1]
          ring_nf
        dsimp only
        rw [hfx]
        exact htot.hasDerivWithinAt
      · rw [mem_safeSet_iff]
        change 0 ≤ x₀ 1 * Real.exp (-(x₀ 0 ^ 2 * t))
        exact mul_nonneg (mem_safeSet_iff.mp hx₀) (Real.exp_pos _).le
  have hk_mem : ∀ x ∈ safeSet h, (0 : ℝ) ∈ Uset := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hecbf : IsECBF f Uset h :=
    converse_general hh_c1 hreg (fun _ ↦ 0) hk_mem hF_c1.continuous.continuousOn hsafe
  have hnot_cbf : ¬ IsCBF f Uset h := by
    refine not_isCBF_of_tendsto_lieDeriv_atBot_on_levelSet (c := 1) fun B ↦ ?_
    let R : ℝ := max (|B| + 2) 1
    let xR : E2 := WithLp.toLp 2 ![R, 1]
    refine ⟨xR, ?_, rfl, fun u hu ↦ ?_⟩
    · rw [mem_safeSet_iff]
      change 0 ≤ (1 : ℝ)
      exact zero_le_one
    · rw [lieDeriv_eq_fderiv, hp₁_fderiv xR]
      change (f xR u) 1 < B
      have hfx1 : (f xR u) 1 = -(R ^ 2) * 1 + u := rfl
      rw [hfx1, mul_one]
      have hu_le : u ≤ 1 := hu.2
      have hR_ge : |B| + 2 ≤ R := le_max_left _ _
      have hR_ge1 : 1 ≤ R := le_max_right _ _
      have hR_sq : R ≤ R ^ 2 := le_self_pow₀ hR_ge1 (by norm_num)
      linarith [neg_abs_le B]
  exact ⟨hh_c1, hreg, hunb_set, hF_c1, hsafe, hecbf, hnot_cbf⟩

end UnboundedObstruction

end Papers.arxiv_2511_13499
