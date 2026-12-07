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

public import Papers.arxiv_2511_13499.BackupCBF
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Topology.Order.IntermediateValue

/-!
# Backup CBF Witnesses and Counterexamples (`EuclideanSpace ℝ (Fin 2)` and `Fin 1`)

Counterexamples and non-vacuity witnesses accompanying Section IV (`ECC2025.tex`,
Corollary 1 and Remark 6) of Anil Alan and Bart
De Schutter, "Uniform Feasibility For Smoothed Backup Control Barrier Functions"
(`arXiv:2511.13499v2`), proved in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Compact 2D double-integrator non-vacuity witness**:
   `witness_smoothedBackupCBF_fin2` jointly instantiates all hypotheses of
   `isCBF_smoothedBackupBarrier_of_regularValue` on a 2D double integrator with compact target
   safe set $\mathcal{S} = \{x \mid x_0^2 + x_1^2 \le 4\}$, terminal backup set
   $\mathcal{S}_b = \{x \mid x_0^2 + (x_0 + x_1)^2 \le 1\}$, closed-form two-sided flow on
   $[-1, 1]$, and $N = 3$ grid points.
2. **Unbounded target safe set witness (Remark 6)**:
   `witness_smoothedBackupCBF_unbounded_target_fin2` shows that `isCBF_smoothedBackupBarrier`
   applies even when $\mathcal{S} = \{x \mid x_0 + 2 \ge 0\}$ is unbounded, since compactness of
   $\mathcal{S}_b$ alone suffices for compactness of $\mathcal{B}_N$ and $\hat{\mathcal{B}}$.
3. **Necessity of `RegularValue h 0`**:
   `counterexample_backupCBF_without_regularValue` constructs a 1D system where all other
   hypotheses of Corollary 1 hold (including `ContDiff ℝ 1`, `IsCompact (safeSet h_b)`,
   `RegularValue h_b 0`, `IsFlowOn`, `IsStrictlySafe`, strict boundary positivity on
   $\partial \mathcal{S}_b$, and vacuously `BackupBoundaryCondition`), yet $0$ is not a regular
   value of $h(x) = x_0^2$, and `smoothedBackupBarrier` fails `IsCBF` for every $\theta \ge 4$.

## Main declarations

* `Papers.arxiv_2511_13499.witness_smoothedBackupCBF_fin2`
* `Papers.arxiv_2511_13499.witness_smoothedBackupCBF_unbounded_target_fin2`
* `Papers.arxiv_2511_13499.counterexample_backupCBF_without_regularValue`

## Source correspondence

* Source file: `ECC2025.tex`.
* Section IV (Corollary 1 and Remark 6,
  lines 866–933): `witness_smoothedBackupCBF_fin2`,
  `witness_smoothedBackupCBF_unbounded_target_fin2`, and
  `counterexample_backupCBF_without_regularValue`.

## Formalization Notes

Corollary 1 in `ECC2025.tex` omits the explicit regular-value
assumption `RegularValue h 0` in its statement, using only `0` as a regular value of `h_b`
and `C¹` regularity of `h`. As shown by `counterexample_backupCBF_without_regularValue` (with
`h x = (x 0) ^ 2` so `safeSet h = univ`, `frontier (safeSet h) = ∅`, and
`BackupBoundaryCondition` holding vacuously), without `RegularValue h 0` an interior zero
$h(0) = 0$ can produce a zero-level crossing of $\tilde{b}_\theta$ with strictly negative Lie
derivative for arbitrarily large $\theta$. Conversely, Remark 6
observes that $\mathcal{S}$ itself need not be compact
(`witness_smoothedBackupCBF_unbounded_target_fin2`).
-/

public section

namespace Papers.arxiv_2511_13499

open Filter InnerProductSpace Metric Set Topology

/-! ## 1. Non-Degenerate Joint Non-Vacuity Witness (`EuclideanSpace ℝ (Fin 2)`) -/

section NonVacuityWitness

private noncomputable def witnessDyn (x : EuclideanSpace ℝ (Fin 2)) (u : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, u]

private noncomputable def witnessKb (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -x 0 - 2 * x 1

private noncomputable def witnessH (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 - (x 0 ^ 2 + x 1 ^ 2)

private noncomputable def witnessHb (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - (x 0 ^ 2 + (x 0 + x 1) ^ 2)

private noncomputable def witnessPhi (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.exp (-τ) • ((1 + τ) • x + τ • WithLp.toLp 2 ![x 1, -x 0 - 2 * x 1])

private lemma witnessDyn_contDiff :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ witnessDyn p.1 p.2) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hp1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ witnessDyn p.1 p.2) =
      fun p ↦ p.1 1 • e₀ + p.2 • e₁ := by
    ext p i
    fin_cases i <;> simp [witnessDyn, e₀, e₁]
  rw [heq]
  exact (hp1.smul contDiff_const).add (contDiff_snd.smul contDiff_const)

private lemma witnessKb_contDiff : ContDiff ℝ 1 witnessKb := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact hp0.neg.sub (contDiff_const.mul hp1)

private lemma witnessH_contDiff : ContDiff ℝ 1 witnessH := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact contDiff_const.sub ((hp0.pow 2).add (hp1.pow 2))

private lemma witnessHb_contDiff : ContDiff ℝ 1 witnessHb := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact contDiff_const.sub ((hp0.pow 2).add ((hp0.add hp1).pow 2))

private lemma witnessH_hasFDerivAt (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessH
      (-((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
        (2 * y 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) y := by
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) ((2 * y 0) • p0) y := by
    have h := (p0.hasFDerivAt (x := y)).pow 2
    refine h.congr_fderiv ?_
    ext w
    simp [p0]
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2) ((2 * y 1) • p1) y := by
    have h := (p1.hasFDerivAt (x := y)).pow 2
    refine h.congr_fderiv ?_
    ext w
    simp [p1]
  have h := (hasFDerivAt_const (4 : ℝ) y).sub (hd0.add hd1)
  refine h.congr_fderiv ?_
  ext w
  simp [p0, p1]

private lemma witnessH_lieDeriv (y : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv witnessH (witnessDyn y (witnessKb y)) y = 4 * y 1 ^ 2 := by
  rw [lieDeriv_eq_fderiv, (witnessH_hasFDerivAt y).fderiv]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]
  change -(2 * y 0 * (witnessDyn y (witnessKb y)) 0 +
    2 * y 1 * (witnessDyn y (witnessKb y)) 1) = 4 * y 1 ^ 2
  have hv0 : (witnessDyn y (witnessKb y)) 0 = y 1 := rfl
  have hv1 : (witnessDyn y (witnessKb y)) 1 = -y 0 - 2 * y 1 := rfl
  rw [hv0, hv1]
  ring

private lemma witnessHb_lieDeriv (y : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv witnessHb (witnessDyn y (witnessKb y)) y =
      (y 0 + y 1) ^ 2 + y 0 ^ 2 + y 1 ^ 2 := by
  rw [lieDeriv_eq_fderiv]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let p1 := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)
  have hd0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) ((2 * y 0) • p0) y := by
    have h := (p0.hasFDerivAt (x := y)).pow 2
    refine h.congr_fderiv ?_
    ext w
    simp [p0]
  have hsum : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 + z 1) (p0 + p1) y :=
    (p0.hasFDerivAt (x := y)).add (p1.hasFDerivAt (x := y))
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 + z 1) ^ 2)
      ((2 * (y 0 + y 1)) • (p0 + p1)) y := by
    have h := hsum.pow 2
    refine h.congr_fderiv ?_
    ext w
    simp [p0, p1]
    ring
  have hd : HasFDerivAt witnessHb
      (-((2 * y 0) • p0 + (2 * (y 0 + y 1)) • (p0 + p1))) y := by
    have h := (hasFDerivAt_const (1 : ℝ) y).sub (hd0.add hd1)
    refine h.congr_fderiv ?_
    ext w
    simp
  rw [hd.fderiv]
  simp only [neg_apply, add_apply, smul_apply, smul_eq_mul, p0, p1]
  change -(2 * y 0 * (witnessDyn y (witnessKb y)) 0 +
    2 * (y 0 + y 1) * ((witnessDyn y (witnessKb y)) 0 + (witnessDyn y (witnessKb y)) 1)) =
    (y 0 + y 1) ^ 2 + y 0 ^ 2 + y 1 ^ 2
  have hv0 : (witnessDyn y (witnessKb y)) 0 = y 1 := rfl
  have hv1 : (witnessDyn y (witnessKb y)) 1 = -y 0 - 2 * y 1 := rfl
  rw [hv0, hv1]
  ring

private lemma witnessPhi_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (witnessPhi x τ) 0 = Real.exp (-τ) * (x 0 + (x 0 + x 1) * τ) := by
  have hp0 : (WithLp.toLp 2 ![x 1, -x 0 - 2 * x 1] : EuclideanSpace ℝ (Fin 2)) 0 = x 1 := rfl
  change Real.exp (-τ) * ((1 + τ) * x 0 +
    τ * (WithLp.toLp 2 ![x 1, -x 0 - 2 * x 1] : EuclideanSpace ℝ (Fin 2)) 0) = _
  rw [hp0]
  ring

private lemma witnessPhi_apply_one (x : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    (witnessPhi x τ) 1 = Real.exp (-τ) * (x 1 - (x 0 + x 1) * τ) := by
  have hp1 : (WithLp.toLp 2 ![x 1, -x 0 - 2 * x 1] : EuclideanSpace ℝ (Fin 2)) 1 =
      -x 0 - 2 * x 1 := rfl
  change Real.exp (-τ) * ((1 + τ) * x 1 +
    τ * (WithLp.toLp 2 ![x 1, -x 0 - 2 * x 1] : EuclideanSpace ℝ (Fin 2)) 1) = _
  rw [hp1]
  ring

private lemma witnessPhi_isFlowOn :
    IsFlowOn (fun x ↦ witnessDyn x (witnessKb x)) 1 witnessPhi := by
  intro x
  refine ⟨?_, fun τ _ ↦ ?_⟩
  · simp [witnessPhi]
  · let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 1, -x 0 - 2 * x 1]
    have hlin : HasDerivAt (fun s : ℝ ↦ (1 + s) • x + s • v) (x + v) τ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) • x) ((1 : ℝ) • x) τ :=
        ((hasDerivAt_id' τ).const_add (1 : ℝ)).smul_const x
      have h2 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) τ :=
        (hasDerivAt_id' τ).smul_const v
      simpa only [one_smul] using h1.fun_add h2
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
      simpa using ((hasDerivAt_id' τ).neg).exp
    have hprod : HasDerivAt (witnessPhi x)
        (Real.exp (-τ) • (x + v) + -Real.exp (-τ) • ((1 + τ) • x + τ • v)) τ :=
      hexp.smul hlin
    refine hprod.hasDerivWithinAt.congr_deriv ?_
    ext i
    fin_cases i
    · have hv0 : v 0 = x 1 := rfl
      have hdyn0 : (witnessDyn (witnessPhi x τ) (witnessKb (witnessPhi x τ))) 0 =
          (witnessPhi x τ) 1 := rfl
      change Real.exp (-τ) * (x 0 + v 0) + -Real.exp (-τ) * ((1 + τ) * x 0 + τ * v 0) =
        (witnessDyn (witnessPhi x τ) (witnessKb (witnessPhi x τ))) 0
      rw [hv0, hdyn0, witnessPhi_apply_one]
      ring
    · have hv1 : v 1 = -x 0 - 2 * x 1 := rfl
      have hdyn1 : (witnessDyn (witnessPhi x τ) (witnessKb (witnessPhi x τ))) 1 =
          -(witnessPhi x τ) 0 - 2 * (witnessPhi x τ) 1 := rfl
      change Real.exp (-τ) * (x 1 + v 1) + -Real.exp (-τ) * ((1 + τ) * x 1 + τ * v 1) =
        (witnessDyn (witnessPhi x τ) (witnessKb (witnessPhi x τ))) 1
      rw [hv1, hdyn1, witnessPhi_apply_zero, witnessPhi_apply_one]
      ring

private lemma witness_exp_neg_one_sq_bounds :
    (1 / 16 : ℝ) < (Real.exp (-1)) ^ 2 ∧ (Real.exp (-1)) ^ 2 < 1 / 5 := by
  have h13 : (2 / 3 : ℝ) ≤ Real.exp (-(1 / 3 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 3 : ℝ))]
  have hpos13 : 0 < Real.exp (1 / 3 : ℝ) := Real.exp_pos _
  have hle13 : Real.exp (1 / 3 : ℝ) ≤ 3 / 2 := by
    rw [Real.exp_neg] at h13
    have hmul := mul_le_mul_of_nonneg_right h13 hpos13.le
    rw [inv_mul_cancel₀ hpos13.ne'] at hmul
    linarith
  have hexp1_le : Real.exp 1 ≤ 27 / 8 := by
    have h1 : (1 : ℝ) = 1 / 3 + (1 / 3 + 1 / 3) := by norm_num
    rw [h1, Real.exp_add, Real.exp_add]
    have hnn : 0 ≤ Real.exp (1 / 3 : ℝ) := hpos13.le
    have hsq : Real.exp (1 / 3 : ℝ) * Real.exp (1 / 3 : ℝ) ≤ 9 / 4 := by nlinarith
    nlinarith
  have h12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hexp1_ge : 9 / 4 ≤ Real.exp 1 := by
    have h1 : (1 : ℝ) = 1 / 2 + 1 / 2 := by norm_num
    rw [h1, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  rw [Real.exp_neg, inv_pow, ← one_div]
  refine ⟨?_, ?_⟩
  · exact one_div_lt_one_div_of_lt (sq_pos_of_pos hexp1_pos) (by nlinarith)
  · exact one_div_lt_one_div_of_lt (by norm_num) (by nlinarith)

private lemma witnessHb_isCompact : IsCompact (safeSet witnessHb) := by
  have hclosed : IsClosed (safeSet witnessHb) := isClosed_safeSet witnessHb_contDiff.continuous
  have hsub : safeSet witnessHb ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    intro x hx
    rw [mem_safeSet_iff] at hx
    rw [mem_closedBall_zero_iff]
    have hquad : x 0 ^ 2 + x 1 ^ 2 ≤ 3 * (x 0 ^ 2 + (x 0 + x 1) ^ 2) := by
      nlinarith [sq_nonneg (2 * x 0 + x 1), sq_nonneg (x 0 + x 1)]
    have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      dsimp [witnessHb] at hx
      linarith
    nlinarith [norm_nonneg x]
  exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2).of_isClosed_subset hclosed hsub

private lemma witnessHb_lieDeriv_pos :
    ∀ y : EuclideanSpace ℝ (Fin 2),
      witnessHb y = 0 → 0 < lieDeriv witnessHb (witnessDyn y (witnessKb y)) y := by
  intro y hy
  rw [witnessHb_lieDeriv]
  dsimp [witnessHb] at hy
  nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 0), sq_nonneg (y 1)]

/-- **Non-degenerate joint non-vacuity witness (`EuclideanSpace ℝ (Fin 2)`, `N = 3`, `T = 1`)**:
for the 2D double integrator $\dot{x} = (x_1, u)$ with backup controller $k_b(x) = -x_0 - 2 x_1$,
target barrier $h(x) = 4 - (x_0^2 + x_1^2)$, terminal backup barrier
$h_b(x) = 1 - (x_0^2 + (x_0 + x_1)^2)$, and closed-form two-sided flow $\phi$ on $[-1, 1]$,
the backup-reachable boundary $\mathcal{C} = \partial \mathcal{S} \cap \mathcal{B}_N$ is nonempty
(containing $(-6/5, 8/5)$ while excluding $(\pm 2, 0)$ where $L_{F_b} h = 0$) and all hypotheses
of `isCBF_smoothedBackupBarrier_of_regularValue` hold jointly, certifying
`smoothedBackupBarrier h h_b ϕ 1 3 θ` as a CBF for all sufficiently large `θ`. -/
theorem witness_smoothedBackupCBF_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ WithLp.toLp 2 ![x 1, u]
    let k_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0 - 2 * x 1
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 4 - (x 0 ^ 2 + x 1 ^ 2)
    let h_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - (x 0 ^ 2 + (x 0 + x 1) ^ 2)
    let ϕ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x τ ↦ Real.exp (-τ) • ((1 + τ) • x + τ • WithLp.toLp 2 ![x 1, k_b x])
    (backupReachableBoundary h h_b ϕ 1).Nonempty ∧
      ∃ θ_star > (0 : ℝ), ∀ θ ≥ θ_star,
        IsCBF f univ (smoothedBackupBarrier h h_b ϕ 1 3 θ) := by
  dsimp only
  change (backupReachableBoundary witnessH witnessHb witnessPhi 1).Nonempty ∧
    ∃ θ_star > (0 : ℝ), ∀ θ ≥ θ_star,
      IsCBF witnessDyn univ (smoothedBackupBarrier witnessH witnessHb witnessPhi 1 3 θ)
  have hcomp_b : IsCompact (safeSet witnessHb) := witnessHb_isCompact
  have hreg : RegularValue witnessH 0 := by
    intro y hy hgrad
    have hlie := witnessH_lieDeriv y
    rw [lieDeriv_def, hgrad, inner_zero_left] at hlie
    dsimp [witnessH] at hy
    have hy1_zero : y 1 = 0 := by nlinarith
    have hy0_zero : y 0 = 0 := by
      have hy0_sq : y 0 ^ 2 = 4 := by linarith [show y 1 ^ 2 = 0 by rw [hy1_zero]; ring]
      have hfd : fderiv ℝ witnessH y y = 0 := by
        rw [← inner_gradient_left, hgrad, inner_zero_left]
      have hfd_val : fderiv ℝ witnessH y y = -(2 * y 0 * y 0 + 2 * y 1 * y 1) := by
        rw [(witnessH_hasFDerivAt y).fderiv]
        simp only [neg_apply, add_apply, smul_apply, smul_eq_mul]
        change -(2 * y 0 * y 0 + 2 * y 1 * y 1) = _
        rfl
      linarith
    linarith [show y 0 ^ 2 + y 1 ^ 2 = 0 by rw [hy0_zero, hy1_zero]; ring]
  have hpos_b := witnessHb_lieDeriv_pos
  have hreg_b : RegularValue witnessHb 0 := regularValue_zero_of_lieDeriv_pos_zeroSet hpos_b
  have hss_b : IsStrictlySafe (fun x ↦ witnessDyn x (witnessKb x)) (safeSet witnessHb) :=
    isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet
      (witnessDyn_contDiff.comp (contDiff_id.prodMk witnessKb_contDiff)).locallyLipschitz
      witnessHb_contDiff hcomp_b hpos_b
  have hbdry_b : ∀ y ∈ frontier (safeSet witnessHb),
      0 < lieDeriv witnessHb (witnessDyn y (witnessKb y)) y := by
    intro y hy
    rw [frontier_safeSet_eq witnessHb_contDiff hreg_b] at hy
    exact hpos_b y hy
  have hbc : BackupBoundaryCondition witnessH witnessHb
      (fun x ↦ witnessDyn x (witnessKb x)) witnessPhi 1 := by
    intro y hy
    rw [mem_backupReachableBoundary_iff, frontier_safeSet_eq witnessH_contDiff hreg,
      mem_backwardReachableSet_iff] at hy
    have hy0 : witnessH y = 0 := hy.1
    have hyBN : 0 ≤ witnessHb (witnessPhi y 1) := hy.2
    rw [Dynamics.lieDeriv_def, ← lieDeriv_eq_fderiv, witnessH_lieDeriv]
    by_cases hy1 : y 1 = 0
    · exfalso
      have hy0_sq : y 0 ^ 2 = 4 := by
        dsimp [witnessH] at hy0
        linarith [show y 1 ^ 2 = 0 by rw [hy1]; ring]
      have hquad_phi : (witnessPhi y 1) 0 ^ 2 + ((witnessPhi y 1) 0 + (witnessPhi y 1) 1) ^ 2 =
          20 * (Real.exp (-1)) ^ 2 := by
        rw [witnessPhi_apply_zero, witnessPhi_apply_one, hy1]
        linear_combination 5 * (Real.exp (-1)) ^ 2 * hy0_sq
      have hexp_lb := witness_exp_neg_one_sq_bounds.1
      dsimp [witnessHb] at hyBN
      linarith
    · exact mul_pos (by norm_num) (sq_pos_of_ne_zero hy1)
  refine ⟨⟨WithLp.toLp 2 ![-(6 / 5 : ℝ), (8 / 5 : ℝ)], ?_⟩,
    isCBF_smoothedBackupBarrier_of_regularValue (by decide) zero_lt_one
      witnessDyn_contDiff witnessKb_contDiff (fun _ _ ↦ mem_univ _)
      witnessH_contDiff witnessHb_contDiff hcomp_b hreg hreg_b
      witnessPhi_isFlowOn hss_b hbdry_b hbc⟩
  rw [mem_backupReachableBoundary_iff, frontier_safeSet_eq witnessH_contDiff hreg,
    mem_backwardReachableSet_iff]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-(6 / 5 : ℝ), (8 / 5 : ℝ)]
  have hy₀_0 : y₀ 0 = -(6 / 5 : ℝ) := rfl
  have hy₀_1 : y₀ 1 = (8 / 5 : ℝ) := rfl
  refine ⟨?_, ?_⟩
  · change 4 - (y₀ 0 ^ 2 + y₀ 1 ^ 2) = 0
    rw [hy₀_0, hy₀_1]
    norm_num
  · have hquad : (witnessPhi y₀ 1) 0 ^ 2 + ((witnessPhi y₀ 1) 0 + (witnessPhi y₀ 1) 1) ^ 2 =
        (4 / 5 : ℝ) * (Real.exp (-1)) ^ 2 := by
      rw [witnessPhi_apply_zero, witnessPhi_apply_one, hy₀_0, hy₀_1]
      ring
    have hexp_ub := witness_exp_neg_one_sq_bounds.2
    dsimp [witnessHb]
    linarith

end NonVacuityWitness

/-! ## 2. Unbounded Target Safe Set Witness (Remark 6) -/

section UnboundedTargetWitness

private noncomputable def witnessHUnb (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  x 0 + 2

private lemma witnessHUnb_contDiff : ContDiff ℝ 1 witnessHUnb :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add contDiff_const

private lemma witnessHUnb_hasFDerivAt (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt witnessHUnb (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)).add_const (2 : ℝ)

private lemma witnessHUnb_regularValue : RegularValue witnessHUnb 0 := by
  intro y _ hgrad
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have h1 : lieDeriv witnessHUnb e₀ y = 1 := by
    rw [lieDeriv_eq_fderiv, (witnessHUnb_hasFDerivAt y).fderiv]
    rfl
  rw [lieDeriv_def, hgrad, inner_zero_left] at h1
  norm_num at h1

private lemma witnessHUnb_lieDeriv (y : EuclideanSpace ℝ (Fin 2)) :
    lieDeriv witnessHUnb (witnessDyn y (witnessKb y)) y = y 1 := by
  rw [lieDeriv_eq_fderiv, (witnessHUnb_hasFDerivAt y).fderiv]
  rfl

/-- **Unbounded target safe set witness (Remark 6)**:
for the same 2D double integrator $\dot{x} = (x_1, u)$, backup controller $k_b(x) = -x_0 - 2 x_1$,
terminal backup safe set $\mathcal{S}_b = \{x \mid x_0^2 + (x_0 + x_1)^2 \le 1\}$, and $N = 3$,
$T = 1$, replacing the target safe set by the unbounded half-space
$\mathcal{S} = \{x \mid x_0 + 2 \ge 0\}$ preserves `BackupBoundaryCondition` and all hypotheses
of `isCBF_smoothedBackupBarrier_of_regularValue`, yielding a uniform CBF threshold $\theta^* > 0$.
-/
theorem witness_smoothedBackupCBF_unbounded_target_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x u ↦ WithLp.toLp 2 ![x 1, u]
    let k_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ -x 0 - 2 * x 1
    let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ x 0 + 2
    let h_b : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 1 - (x 0 ^ 2 + (x 0 + x 1) ^ 2)
    let ϕ : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x τ ↦ Real.exp (-τ) • ((1 + τ) • x + τ • WithLp.toLp 2 ![x 1, k_b x])
    ¬ Bornology.IsBounded (safeSet h) ∧
      (backupReachableBoundary h h_b ϕ 1).Nonempty ∧
      ∃ θ_star > (0 : ℝ), ∀ θ ≥ θ_star,
        IsCBF f univ (smoothedBackupBarrier h h_b ϕ 1 3 θ) := by
  dsimp only
  change ¬ Bornology.IsBounded (safeSet witnessHUnb) ∧
    (backupReachableBoundary witnessHUnb witnessHb witnessPhi 1).Nonempty ∧
    ∃ θ_star > (0 : ℝ), ∀ θ ≥ θ_star,
      IsCBF witnessDyn univ (smoothedBackupBarrier witnessHUnb witnessHb witnessPhi 1 3 θ)
  have hunb : ¬ Bornology.IsBounded (safeSet witnessHUnb) := by
    intro hbdd
    obtain ⟨C, hC⟩ := hbdd.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![max C 0 + 1, 0]
    have hx0 : x 0 = max C 0 + 1 := rfl
    have hx1 : x 1 = 0 := rfl
    have hx_mem : x ∈ safeSet witnessHUnb := by
      rw [mem_safeSet_iff]
      change x 0 + 2 ≥ 0
      rw [hx0]
      linarith [le_max_right C 0]
    have hx_ball := hC hx_mem
    rw [mem_closedBall_zero_iff] at hx_ball
    have hnorm_sq : ‖x‖ ^ 2 = (max C 0 + 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [hx0, hx1, Real.norm_eq_abs, sq_abs, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
    have hpos : 0 < max C 0 + 1 := by linarith [le_max_right C 0]
    have hnorm_eq : ‖x‖ = max C 0 + 1 := by
      nlinarith [norm_nonneg x]
    linarith [le_max_left C 0]
  have hcomp_b : IsCompact (safeSet witnessHb) := witnessHb_isCompact
  have hpos_b := witnessHb_lieDeriv_pos
  have hreg_b : RegularValue witnessHb 0 := regularValue_zero_of_lieDeriv_pos_zeroSet hpos_b
  have hss_b : IsStrictlySafe (fun x ↦ witnessDyn x (witnessKb x)) (safeSet witnessHb) :=
    isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet
      (witnessDyn_contDiff.comp (contDiff_id.prodMk witnessKb_contDiff)).locallyLipschitz
      witnessHb_contDiff hcomp_b hpos_b
  have hbdry_b : ∀ y ∈ frontier (safeSet witnessHb),
      0 < lieDeriv witnessHb (witnessDyn y (witnessKb y)) y := by
    intro y hy
    rw [frontier_safeSet_eq witnessHb_contDiff hreg_b] at hy
    exact hpos_b y hy
  have hbc : BackupBoundaryCondition witnessHUnb witnessHb
      (fun x ↦ witnessDyn x (witnessKb x)) witnessPhi 1 := by
    intro y hy
    rw [mem_backupReachableBoundary_iff,
      frontier_safeSet_eq witnessHUnb_contDiff witnessHUnb_regularValue,
      mem_backwardReachableSet_iff] at hy
    have hy_eq : y 0 + 2 = 0 := hy.1
    have hy0 : y 0 = -2 := by linarith
    have hyBN : 0 ≤ witnessHb (witnessPhi y 1) := hy.2
    rw [Dynamics.lieDeriv_def, ← lieDeriv_eq_fderiv, witnessHUnb_lieDeriv]
    by_contra hle
    push Not at hle
    have hphi0 : (witnessPhi y 1) 0 = Real.exp (-1) * (y 1 - 4) := by
      rw [witnessPhi_apply_zero, hy0]
      ring
    have hphi01 : (witnessPhi y 1) 0 + (witnessPhi y 1) 1 = Real.exp (-1) * (y 1 - 2) := by
      rw [witnessPhi_apply_zero, witnessPhi_apply_one, hy0]
      ring
    have hquad_phi : (witnessPhi y 1) 0 ^ 2 + ((witnessPhi y 1) 0 + (witnessPhi y 1) 1) ^ 2 =
        ((y 1 - 4) ^ 2 + (y 1 - 2) ^ 2) * (Real.exp (-1)) ^ 2 := by
      rw [hphi01, hphi0]
      ring
    have hsq_ge : (20 : ℝ) ≤ (y 1 - 4) ^ 2 + (y 1 - 2) ^ 2 := by
      nlinarith
    have hexp_lb := witness_exp_neg_one_sq_bounds.1
    have hmul_gt : 1 < ((y 1 - 4) ^ 2 + (y 1 - 2) ^ 2) * (Real.exp (-1)) ^ 2 := by
      nlinarith
    dsimp [witnessHb] at hyBN
    linarith
  refine ⟨hunb, ⟨WithLp.toLp 2 ![-2, 3], ?_⟩,
    isCBF_smoothedBackupBarrier_of_regularValue (by decide) zero_lt_one
      witnessDyn_contDiff witnessKb_contDiff (fun _ _ ↦ mem_univ _)
      witnessHUnb_contDiff witnessHb_contDiff hcomp_b witnessHUnb_regularValue hreg_b
      witnessPhi_isFlowOn hss_b hbdry_b hbc⟩
  rw [mem_backupReachableBoundary_iff,
    frontier_safeSet_eq witnessHUnb_contDiff witnessHUnb_regularValue,
    mem_backwardReachableSet_iff]
  let y₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 3]
  have hy₀_0 : y₀ 0 = -2 := rfl
  have hy₀_1 : y₀ 1 = 3 := rfl
  refine ⟨?_, ?_⟩
  · change y₀ 0 + 2 = 0
    rw [hy₀_0]
    norm_num
  · have hquad : (witnessPhi y₀ 1) 0 ^ 2 + ((witnessPhi y₀ 1) 0 + (witnessPhi y₀ 1) 1) ^ 2 =
        2 * (Real.exp (-1)) ^ 2 := by
      rw [witnessPhi_apply_zero, witnessPhi_apply_one, hy₀_0, hy₀_1]
      ring
    have hexp_ub := witness_exp_neg_one_sq_bounds.2
    dsimp [witnessHb]
    linarith

end UnboundedTargetWitness

/-! ## 3. Counterexample to Literal Corollary 1 without `RegularValue h 0` -/

section RegularValueCounterexample

private noncomputable def ceRegDyn (x : EuclideanSpace ℝ (Fin 1)) (_ : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  -x

private noncomputable def ceRegKb (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 0

private noncomputable def ceRegH (x : EuclideanSpace ℝ (Fin 1)) : ℝ := (x 0) ^ 2

private noncomputable def ceRegHb (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 1 - (x 0) ^ 2

private noncomputable def ceRegPhi (x : EuclideanSpace ℝ (Fin 1)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin 1) :=
  Real.exp (-τ) • x

private lemma ceRegH_contDiff : ContDiff ℝ 1 ceRegH :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2

private lemma ceRegHb_contDiff : ContDiff ℝ 1 ceRegHb :=
  contDiff_const.sub ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2)

private lemma ceRegHb_lieDeriv (y : EuclideanSpace ℝ (Fin 1)) :
    lieDeriv ceRegHb (-y) y = 2 * (y 0) ^ 2 := by
  rw [lieDeriv_eq_fderiv]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hd : HasFDerivAt ceRegHb ((-(2 * y 0)) • p0) y := by
    have h0 := (p0.hasFDerivAt (x := y)).pow 2
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0 ^ 2) ((2 * y 0) • p0) y := by
      refine h0.congr_fderiv ?_
      ext w
      simp [p0]
    exact ((hasFDerivAt_const (1 : ℝ) y).sub h1).congr_fderiv (by ext w; simp [p0])
  rw [hd.fderiv]
  simp only [smul_apply, smul_eq_mul, p0]
  change -(2 * y 0) * (-y) 0 = 2 * y 0 ^ 2
  have hy_neg : (-y) 0 = -y 0 := rfl
  rw [hy_neg]
  ring

private lemma ceReg_exp_neg_two_lt_one : Real.exp (-2 : ℝ) < 1 :=
  Real.exp_lt_one_iff.mpr (by norm_num)

private lemma ceReg_subconstraint_zero (x : EuclideanSpace ℝ (Fin 1)) :
    backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 0 x = (x 0) ^ 2 := by
  rw [backupSubconstraint_of_ne ceRegH ceRegHb ceRegPhi 1 (by decide)]
  rw [uniformTimeGrid_zero]
  simp [ceRegPhi, ceRegH]

private lemma ceReg_subconstraint_one (x : EuclideanSpace ℝ (Fin 1)) :
    backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 1 x =
      1 - Real.exp (-2 : ℝ) * (x 0) ^ 2 := by
  rw [backupSubconstraint_of_last ceRegH ceRegHb ceRegPhi 1 (by decide)]
  change 1 - (Real.exp (-1) * x 0) ^ 2 = 1 - Real.exp (-2 : ℝ) * (x 0) ^ 2
  rw [mul_pow, ← Real.exp_nat_mul]
  norm_num

private lemma ceReg_subconstraint_contDiff (i : Fin 2) :
    ContDiff ℝ 1 (backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 i) := by
  fin_cases i
  · change ContDiff ℝ 1 (backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 0)
    have heq : backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 0 = ceRegH :=
      funext ceReg_subconstraint_zero
    rw [heq]
    exact ceRegH_contDiff
  · change ContDiff ℝ 1 (backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 1)
    have heq : backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 1 =
        fun x ↦ 1 - Real.exp (-2 : ℝ) * (x 0) ^ 2 :=
      funext ceReg_subconstraint_one
    rw [heq]
    exact contDiff_const.sub
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.pow 2))

private lemma ceReg_inner_grad_sub0 (x v : EuclideanSpace ℝ (Fin 1)) :
    ⟪gradient (backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 0) x, v⟫_ℝ =
      2 * x 0 * v 0 := by
  rw [inner_gradient_left]
  have heq : backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 0 = ceRegH :=
    funext ceReg_subconstraint_zero
  rw [heq]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have hd : HasFDerivAt ceRegH ((2 * x 0) • p0) x := by
    refine ((p0.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
    ext w
    simp [p0]
  rw [hd.fderiv]
  simp [p0]

private lemma ceReg_inner_grad_sub1 (x v : EuclideanSpace ℝ (Fin 1)) :
    ⟪gradient (backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 1) x, v⟫_ℝ =
      -(2 * Real.exp (-2 : ℝ) * x 0) * v 0 := by
  rw [inner_gradient_left]
  have heq : backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 1 =
      fun y ↦ 1 - Real.exp (-2 : ℝ) * (y 0) ^ 2 :=
    funext ceReg_subconstraint_one
  rw [heq]
  let p0 := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 2) ((2 * x 0) • p0) x := by
    refine ((p0.hasFDerivAt (x := x)).pow 2).congr_fderiv ?_
    ext w
    simp [p0]
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ 1 - Real.exp (-2 : ℝ) * (y 0) ^ 2)
      ((-(2 * Real.exp (-2 : ℝ) * x 0)) • p0) x := by
    refine ((hasFDerivAt_const (1 : ℝ) x).sub (h0.const_mul (Real.exp (-2 : ℝ)))).congr_fderiv ?_
    ext w
    simp [p0]
    ring
  rw [hd.fderiv]
  simp [p0]

/-- **Counterexample to literal Corollary 1 without `RegularValue h 0`**:
on `EuclideanSpace ℝ (Fin 1)` with scalar control `U = ℝ`, `Uset = {0}`, `f x _ = -x`,
`k_b _ = 0`, `h x = (x 0) ^ 2`, `h_b x = 1 - (x 0) ^ 2`, `ϕ x τ = exp (-τ) • x`, `T = 1`,
and `N = 2`, every hypothesis of `isCBF_smoothedBackupBarrier_of_regularValue` holds except
`RegularValue h 0` (note `safeSet h = univ`, so `frontier (safeSet h) = ∅` and
`BackupBoundaryCondition` holds vacuously), yet `smoothedBackupBarrier h h_b ϕ 1 2 θ` fails
`IsCBF f {0}` for every `θ ≥ 4`, and hence no threshold `θ_star > 0` works. -/
theorem counterexample_backupCBF_without_regularValue :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) := fun x _ ↦ -x
    let k_b : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (x 0) ^ 2
    let h_b : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ 1 - (x 0) ^ 2
    let ϕ : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x τ ↦ Real.exp (-τ) • x
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ f p.1 p.2) ∧
    ContDiff ℝ 1 k_b ∧
    (∀ x, k_b x ∈ ({0} : Set ℝ)) ∧
    ContDiff ℝ 1 h ∧
    ContDiff ℝ 1 h_b ∧
    IsCompact (safeSet h_b) ∧
    RegularValue h_b 0 ∧
    IsFlowOn (fun x ↦ f x (k_b x)) 1 ϕ ∧
    IsStrictlySafe (fun x ↦ f x (k_b x)) (safeSet h_b) ∧
    (∀ y ∈ frontier (safeSet h_b), 0 < lieDeriv h_b (f y (k_b y)) y) ∧
    BackupBoundaryCondition h h_b (fun x ↦ f x (k_b x)) ϕ 1 ∧
    (∀ θ ≥ (4 : ℝ), ¬ IsCBF f ({0} : Set ℝ) (smoothedBackupBarrier h h_b ϕ 1 2 θ)) ∧
    ¬ ∃ θ_star > (0 : ℝ), ∀ θ ≥ θ_star,
      IsCBF f ({0} : Set ℝ) (smoothedBackupBarrier h h_b ϕ 1 2 θ) := by
  dsimp only
  change ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ceRegDyn p.1 p.2) ∧
    ContDiff ℝ 1 ceRegKb ∧
    (∀ x, ceRegKb x ∈ ({0} : Set ℝ)) ∧
    ContDiff ℝ 1 ceRegH ∧
    ContDiff ℝ 1 ceRegHb ∧
    IsCompact (safeSet ceRegHb) ∧
    RegularValue ceRegHb 0 ∧
    IsFlowOn (fun x ↦ ceRegDyn x (ceRegKb x)) 1 ceRegPhi ∧
    IsStrictlySafe (fun x ↦ ceRegDyn x (ceRegKb x)) (safeSet ceRegHb) ∧
    (∀ y ∈ frontier (safeSet ceRegHb), 0 < lieDeriv ceRegHb (ceRegDyn y (ceRegKb y)) y) ∧
    BackupBoundaryCondition ceRegH ceRegHb (fun x ↦ ceRegDyn x (ceRegKb x)) ceRegPhi 1 ∧
    (∀ θ ≥ (4 : ℝ), ¬ IsCBF ceRegDyn ({0} : Set ℝ)
      (smoothedBackupBarrier ceRegH ceRegHb ceRegPhi 1 2 θ)) ∧
    ¬ ∃ θ_star > (0 : ℝ), ∀ θ ≥ θ_star,
      IsCBF ceRegDyn ({0} : Set ℝ) (smoothedBackupBarrier ceRegH ceRegHb ceRegPhi 1 2 θ)
  have hf_c1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin 1) × ℝ ↦ ceRegDyn p.1 p.2) :=
    contDiff_fst.neg
  have hkb_c1 : ContDiff ℝ 1 ceRegKb := contDiff_const
  have hkb_mem : ∀ x, ceRegKb x ∈ ({0} : Set ℝ) := fun _ ↦ rfl
  have hcomp_b : IsCompact (safeSet ceRegHb) := by
    have hclosed : IsClosed (safeSet ceRegHb) := isClosed_safeSet ceRegHb_contDiff.continuous
    have hsub : safeSet ceRegHb ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      intro x hx
      rw [mem_safeSet_iff] at hx
      rw [mem_closedBall_zero_iff]
      have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
        simp only [Real.norm_eq_abs, sq_abs]
        dsimp [ceRegHb] at hx
        linarith
      nlinarith [norm_nonneg x]
    exact (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset hclosed hsub
  have hpos_b : ∀ y : EuclideanSpace ℝ (Fin 1),
      ceRegHb y = 0 → 0 < lieDeriv ceRegHb (ceRegDyn y (ceRegKb y)) y := by
    intro y hy
    change 0 < lieDeriv ceRegHb (-y) y
    rw [ceRegHb_lieDeriv]
    dsimp [ceRegHb] at hy
    linarith
  have hreg_b : RegularValue ceRegHb 0 := regularValue_zero_of_lieDeriv_pos_zeroSet hpos_b
  have hphi_flow : IsFlowOn (fun x ↦ ceRegDyn x (ceRegKb x)) 1 ceRegPhi := by
    intro x
    refine ⟨by simp [ceRegPhi], fun τ _ ↦ ?_⟩
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-τ)) τ := by
      simpa using ((hasDerivAt_id' τ).neg).exp
    refine (hexp.smul_const x).hasDerivWithinAt.congr_deriv ?_
    simp [ceRegDyn, ceRegPhi, neg_smul]
  have hss_b : IsStrictlySafe (fun x ↦ ceRegDyn x (ceRegKb x)) (safeSet ceRegHb) :=
    isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet
      (contDiff_id.neg (𝕜 := ℝ) (n := 1)).locallyLipschitz ceRegHb_contDiff hcomp_b hpos_b
  have hbdry_b : ∀ y ∈ frontier (safeSet ceRegHb),
      0 < lieDeriv ceRegHb (ceRegDyn y (ceRegKb y)) y := by
    intro y hy
    rw [frontier_safeSet_eq ceRegHb_contDiff hreg_b] at hy
    exact hpos_b y hy
  have hbc : BackupBoundaryCondition ceRegH ceRegHb
      (fun x ↦ ceRegDyn x (ceRegKb x)) ceRegPhi 1 := by
    intro y hy
    rw [mem_backupReachableBoundary_iff] at hy
    have huniv : safeSet ceRegH = univ := by
      ext z
      simp only [mem_safeSet_iff, mem_univ, iff_true]
      exact sq_nonneg (z 0)
    have hfront_empty : frontier (safeSet ceRegH) = ∅ := by
      rw [huniv, frontier_univ]
    rw [hfront_empty] at hy
    exact False.elim hy.1
  have hnot_cbf :
      ∀ θ ≥ (4 : ℝ), ¬ IsCBF ceRegDyn ({0} : Set ℝ)
        (smoothedBackupBarrier ceRegH ceRegHb ceRegPhi 1 2 θ) := by
    intro θ hθ ⟨_, α, hα, hspec⟩
    have hθ_pos : 0 < θ := by linarith
    let b := backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have he₀_coord : ∀ s : ℝ, (s • e₀) 0 = s := fun s ↦ by
      change s * (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = s
      simp
    let φ : ℝ → ℝ := fun s ↦ smoothedBackupBarrier ceRegH ceRegHb ceRegPhi 1 2 θ (s • e₀)
    have hφ_cont : ContinuousOn φ (Icc 0 (1 / 2)) :=
      ((continuous_softMin (fun i ↦ (ceReg_subconstraint_contDiff i).continuous) θ).comp
        (continuous_id.smul continuous_const)).continuousOn
    have hφ0_neg : φ 0 < 0 := by
      have hφ0_eq : φ 0 = softMin b θ 0 := by
        change smoothedBackupBarrier ceRegH ceRegHb ceRegPhi 1 2 θ ((0 : ℝ) • e₀) = softMin b θ 0
        rw [zero_smul, smoothedBackupBarrier_apply]
      rw [hφ0_eq, softMin_def, Fin.sum_univ_two,
        show b 0 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 from ceReg_subconstraint_zero 0,
        show b 1 0 = 1 - Real.exp (-2 : ℝ) * (0 : EuclideanSpace ℝ (Fin 1)) 0 ^ 2 from
          ceReg_subconstraint_one 0]
      have hzero0 : (0 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := rfl
      rw [hzero0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        Real.exp_zero, sub_zero, mul_one]
      exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (one_div_pos.mpr hθ_pos))
        (Real.log_pos (by linarith [Real.exp_pos (-θ)]))
    have htwo_lt_exp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hlog2_lt_one : Real.log 2 < 1 :=
      (Real.log_lt_log (by norm_num) htwo_lt_exp1).trans_eq (Real.log_exp 1)
    have hφhalf_pos : 0 < φ (1 / 2) := by
      let x₁ : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • e₀
      have hx₁0 : x₁ 0 = 1 / 2 := he₀_coord (1 / 2)
      have hv0 : b 0 x₁ = 1 / 4 := by
        change backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 0 x₁ = 1 / 4
        rw [ceReg_subconstraint_zero, hx₁0]
        norm_num
      have hv1 : 3 / 4 < b 1 x₁ := by
        change 3 / 4 < backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 1 x₁
        rw [ceReg_subconstraint_one, hx₁0]
        nlinarith [ceReg_exp_neg_two_lt_one]
      have hmin_eq : pointwiseMin b x₁ = 1 / 4 := by
        rw [← hv0]
        refine le_antisymm (pointwiseMin_le b x₁ 0) (le_pointwiseMin_iff _ _ _ |>.mpr fun i ↦ ?_)
        fin_cases i
        · exact le_rfl
        · change b 0 x₁ ≤ b 1 x₁
          linarith
      have hlb := pointwiseMin_sub_log_div_le_softMin hθ_pos b x₁
      have hdiv_le : Real.log 2 / θ ≤ Real.log 2 / 4 :=
        div_le_div_of_nonneg_left (Real.log_pos one_lt_two).le (by norm_num) hθ
      change 0 < softMin b θ x₁
      linarith
    obtain ⟨t, ht_Icc, ht_eq⟩ :=
      intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hφ_cont ⟨hφ0_neg.le, hφhalf_pos.le⟩
    have ht_pos : 0 < t := lt_of_le_of_ne ht_Icc.1 fun h0 ↦ by rw [← h0] at ht_eq; linarith
    have ht_lt : t < 1 / 2 := lt_of_le_of_ne ht_Icc.2 fun h12 ↦ by rw [h12] at ht_eq; linarith
    let x : EuclideanSpace ℝ (Fin 1) := t • e₀
    have hx_coord : x 0 = t := he₀_coord t
    have hx_soft0 : smoothedBackupBarrier ceRegH ceRegHb ceRegPhi 1 2 θ x = 0 := ht_eq
    have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have ht_sq_lt : t ^ 2 < 1 / 4 := by nlinarith
    have hgap_gt : 1 / 2 < b 1 x - b 0 x := by
      change 1 / 2 < backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 1 x -
        backupSubconstraint (N := 2) ceRegH ceRegHb ceRegPhi 1 0 x
      rw [ceReg_subconstraint_one, ceReg_subconstraint_zero, hx_coord]
      nlinarith [ceReg_exp_neg_two_lt_one]
    have hexp2_lt : (4 : ℝ) < Real.exp (θ * (b 1 x - b 0 x)) := by
      have h4 : (4 : ℝ) < Real.exp 2 := by
        have hp := pow_lt_pow_left₀ htwo_lt_exp1 (by norm_num) (by decide : 2 ≠ 0)
        rw [← Real.exp_nat_mul] at hp
        norm_num at hp ⊢
        exact hp
      exact h4.trans (Real.exp_lt_exp.mpr (by nlinarith))
    have hw_lt : softMinWeight b θ 1 x < (1 / 4) * softMinWeight b θ 0 x := by
      rw [softMinWeight_def, softMinWeight_def]
      have hden_pos : 0 < ∑ j : Fin 2, Real.exp (-θ * b j x) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
      have hexp_mul : 4 * Real.exp (-θ * b 1 x) < Real.exp (-θ * b 0 x) := by
        have h1 := mul_lt_mul_of_pos_right hexp2_lt (Real.exp_pos (-θ * b 1 x))
        rw [← Real.exp_add, show θ * (b 1 x - b 0 x) + -θ * b 1 x = -θ * b 0 x by ring] at h1
        exact h1
      rw [mul_div_assoc', div_lt_div_iff_of_pos_right hden_pos]
      linarith
    have hlie_neg :
        lieDeriv (smoothedBackupBarrier ceRegH ceRegHb ceRegPhi 1 2 θ) (-x) x < 0 := by
      have hsb_eq : smoothedBackupBarrier ceRegH ceRegHb ceRegPhi 1 2 θ = softMin b θ := rfl
      rw [lieDeriv_def, hsb_eq,
        gradient_softMin hθ_pos.ne'
          (fun i ↦ (ceReg_subconstraint_contDiff i).differentiable one_ne_zero x),
        sum_inner, Fin.sum_univ_two]
      simp_rw [real_inner_smul_left]
      change softMinWeight b θ 0 x * ⟪gradient (b 0) x, -x⟫_ℝ +
          softMinWeight b θ 1 x * ⟪gradient (b 1) x, -x⟫_ℝ < 0
      rw [ceReg_inner_grad_sub0, ceReg_inner_grad_sub1]
      have hneg0 : (-x) 0 = -t := by change -(x 0) = -t; rw [hx_coord]
      rw [hx_coord, hneg0]
      have hL0 : 2 * t * -t = -2 * t ^ 2 := by ring
      have hL1 : -(2 * Real.exp (-2 : ℝ) * t) * -t < 2 * t ^ 2 := by
        have : -(2 * Real.exp (-2 : ℝ) * t) * -t = 2 * Real.exp (-2 : ℝ) * t ^ 2 := by ring
        rw [this]
        nlinarith [ceReg_exp_neg_two_lt_one]
      rw [hL0]
      set w₀ := softMinWeight b θ 0 x
      have hw₀_pos : 0 < w₀ := softMinWeight_pos b θ 0 x
      have hterm1_le : softMinWeight b θ 1 x * (-(2 * Real.exp (-2 : ℝ) * t) * -t) ≤
          softMinWeight b θ 1 x * (2 * t ^ 2) :=
        mul_le_mul_of_nonneg_left hL1.le (softMinWeight_pos b θ 1 x).le
      have hterm1_lt : softMinWeight b θ 1 x * (2 * t ^ 2) < ((1 / 4) * w₀) * (2 * t ^ 2) :=
        mul_lt_mul_of_pos_right hw_lt (by positivity)
      have hwt_pos : 0 < w₀ * t ^ 2 := mul_pos hw₀_pos ht_sq_pos
      linarith
    obtain ⟨u, _, hlt⟩ :=
      hspec x (mem_safeSet_iff.mpr hx_soft0.ge)
        (-lieDeriv (smoothedBackupBarrier ceRegH ceRegHb ceRegPhi 1 2 θ) (-x) x)
        (neg_pos.mpr hlie_neg)
    have hfu : ceRegDyn x u = -x := rfl
    rw [Dynamics.lieDeriv_def, hx_soft0, hα.map_zero, hfu, ← lieDeriv_eq_fderiv] at hlt
    linarith
  refine ⟨hf_c1, hkb_c1, hkb_mem, ceRegH_contDiff, ceRegHb_contDiff, hcomp_b, hreg_b,
    hphi_flow, hss_b, hbdry_b, hbc, hnot_cbf, ?_⟩
  rintro ⟨θ_star, _, hfor⟩
  exact hnot_cbf (max θ_star 4) (le_max_right _ _) (hfor (max θ_star 4) (le_max_left _ _))

end RegularValueCounterexample

end Papers.arxiv_2511_13499
