module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Martin, Ian R. Manchester, Luca
   Furieri, "Learning to optimize with guarantees: a complete characterization of linearly
   convergent algorithms", arXiv:2508.00775 (v2), https://arxiv.org/abs/2508.00775. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Papers.arxiv_2508_00775.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complete Characterization of Linearly Convergent Optimization Algorithms

This module formalizes the sufficiency and completeness characterization of linearly convergent
augmented optimization algorithms, the subsampled periodic perturbation analysis, the asymptotic
rate-recovery properties, and the neural polynomial-exponential update parameterization from Andrea
Martin, Ian R. Manchester, and Luca Furieri, *Learning to Optimize with Guarantees: A Complete
Characterization of Linearly Convergent Algorithms* (`arXiv:2508.00775v2`), in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2508.00775».infDist_augmented_le_pow_mul_add_sum` and
  `Papers.«arxiv-2508.00775».infDist_augmented_mem_expDecaySeq_of_step_contraction`: discrete
  perturbation convolution bound $\delta_t \le \gamma^t (\delta_0 + \gamma^{-1} \sum_{k < t} p(k))$
  and membership $\mathrm{dist}(\bm{\xi}, s) \in \ell_{\mathrm{exp}}(m + 1, \gamma)$ for any
  one-step $\gamma$-contractive map perturbed by $\mathbf{v} \in \ell_{\mathrm{exp}}(m, \gamma)$.
* `Papers.«arxiv-2508.00775».infDist_augmentedAlg_mem_expDecaySeq_of_memExp`,
  `Papers.«arxiv-2508.00775».infDist_augmentedAlg_constAug_mem_expDecaySeq_of_memExp`,
  `Papers.«arxiv-2508.00775».augmentedAlg_memPExp_of_memExp_of_scaled`, and
  `Papers.«arxiv-2508.00775».augmentedAlg_memPExpHat_of_memExp_of_scaled`: trajectory-level
  exponential decay and initial-distance-scaled uniform $\mathtt{pExp}(m + 1, \gamma)$ /
  $\widehat{\mathtt{pExp}}(\gamma)$ guarantees for augmented monotonic baselines
  $\pi \in \mathtt{Exp}^\pi_{\mathcal{F}}(\gamma)$.
* `Papers.«arxiv-2508.00775».fixedPointSet_iterate_eq`: equality of fixed-point sets
  $\mathrm{Fix}_{\pi^N} = \mathrm{Fix}_\pi$ for closed fixed-point sets of linearly convergent
  baselines ($N \ge 1$).
* `Papers.«arxiv-2508.00775».sufficiency_polyexp_general`,
  `Papers.«arxiv-2508.00775».sufficiency_polyexp_of_lt_pow`,
  `Papers.«arxiv-2508.00775».sufficiency_polyexp_memPExp_general`, and
  `Papers.«arxiv-2508.00775».sufficiency_polyexp_memPExp_of_lt_pow`: linear convergence guarantees
  for $N$-periodic perturbations of general polynomial-exponential baselines
  $\pi \in \mathtt{pExp}^\pi_{\mathcal{F}}(m, \gamma)$ at degraded rates $\sqrt[N]{p(N)}\,\gamma$
  and $\tau \gamma$.
* `Papers.«arxiv-2508.00775».tendsto_rpow_poly_inv_atTop_one` and
  `Papers.«arxiv-2508.00775».exists_pos_nat_eval_lt_pow`: asymptotic rate recovery
  $\lim_{N \to \infty} p(N)^{1/N} = 1$ and existence of $N \ge 1$ with $p(N) < \tau^N$ for every
  $p \in \mathcal{P}_m$ and $\tau > 1$.
* `Papers.«arxiv-2508.00775».matchingAug_mem_expDecaySeq`,
  `Papers.«arxiv-2508.00775».exists_matching_aug_of_isRegularAlg`, and
  `Papers.«arxiv-2508.00775».necessity_completeness`: completeness of exponentially decaying
  augmentations of Lipschitz baselines for all regular algorithms
  $\bm{\sigma} \in \mathtt{pExp}^\pi_{\mathcal{F}}(m, \gamma)$, paired with sufficiency for
  $\pi \in \mathtt{Exp}^\pi_{\mathcal{F}}(\gamma)$.
* `Papers.«arxiv-2508.00775».counterexample_theorem2_unscaled_not_memPExpHat`: concrete
  counterexample on `EuclideanSpace ℝ (Fin d)` ($d > 0$) showing that an unscaled open-loop
  perturbation $\mathbf{v} \in \ell_{\mathrm{exp}}(0, 1/2)$ preserves trajectory decay
  $\mathrm{dist}(\bm{\xi}, \mathrm{Fix}_\pi) \in \ell_{\mathrm{exp}}(1, 1/2)$ from $\xi_0 = 0$
  while violating uniform $\widehat{\mathtt{pExp}}^\pi_{\{F_0\}}(1/2)$ scaling at $\xi_0 = 0$.
* `Papers.«arxiv-2508.00775».vecTanh`, `Papers.«arxiv-2508.00775».norm_vecTanh_le`,
  `Papers.«arxiv-2508.00775».neuralDecayAug`,
  `Papers.«arxiv-2508.00775».neuralDecayAug_mem_expDecaySeq`, and
  `Papers.«arxiv-2508.00775».infDist_augmentedAlg_neuralDecayAug_mem_expDecaySeq`: coordinatewise
  hyperbolic tangent map bounded in Euclidean norm by $\sqrt{n}$ and the neural
  polynomial-exponential augmentation architecture guaranteeing decay in
  $\ell_{\mathrm{exp}}(\overline{m}, \overline{\gamma})$ for arbitrary direction networks.

## Source correspondence

* Section 3, Theorem 1, rate-recovery remarks, and Appendix A (`main.tex`, lines 151–173, 273,
  510–562): `infDist_augmented_le_pow_mul_add_sum`,
  `infDist_augmented_mem_expDecaySeq_of_step_contraction`,
  `infDist_augmentedAlg_mem_expDecaySeq_of_memExp`,
  `infDist_augmentedAlg_constAug_mem_expDecaySeq_of_memExp`,
  `augmentedAlg_memPExp_of_memExp_of_scaled`, `fixedPointSet_iterate_eq`,
  `sufficiency_polyexp_general`, `sufficiency_polyexp_of_lt_pow`,
  `sufficiency_polyexp_memPExp_general`, `sufficiency_polyexp_memPExp_of_lt_pow`,
  `tendsto_rpow_poly_inv_atTop_one`, and `exists_pos_nat_eval_lt_pow`.
* Section 3, Theorem 2 and Appendix B (`main.tex`, lines 186–190, 563–582):
  `matchingAug_mem_expDecaySeq`, `exists_matching_aug_of_isRegularAlg`,
  `necessity_completeness`, and `counterexample_theorem2_unscaled_not_memPExpHat`.
* Section 4.1, equation (22) (`main.tex`, lines 401–407): `vecTanh`, `norm_vecTanh_le`,
  `neuralDecayAug`, `neuralDecayAug_mem_expDecaySeq`, and
  `infDist_augmentedAlg_neuralDecayAug_mem_expDecaySeq`.
-/

@[expose] public section

namespace Papers.arxiv_2508_00775

/-! ### Monotonic baseline perturbation bounds -/

/-- For a polynomial `p ∈ PolyClass m`, the partial sum `∑ k ∈ Finset.range t, p.eval k` is bounded
above by `t * p.eval t`. -/
private theorem sum_range_eval_le_mul_eval {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m)
    (t : ℕ) : ∑ k ∈ Finset.range t, p.eval (k : ℝ) ≤ (t : ℝ) * p.eval (t : ℝ) := by
  calc ∑ k ∈ Finset.range t, p.eval (k : ℝ)
      ≤ ∑ _k ∈ Finset.range t, p.eval (t : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkt : (k : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
        exact PolyClass.eval_mono hp (Nat.cast_nonneg k) hkt
    _ = (t : ℝ) * p.eval (t : ℝ) := by simp

/-- Discrete Gronwall-type convolution bound for perturbed contractions: if `f` contracts distance
to a nonempty set `s` by `γ > 0`, `ξ (t + 1) = f (ξ t) + vSeq t`, and
`‖vSeq t‖ ≤ pv.eval t * γ ^ t`, then
`Metric.infDist (ξ t) s ≤ γ ^ t * (Metric.infDist (ξ 0) s + (1 / γ) * ∑ k < t, pv.eval k)`. -/
theorem infDist_augmented_le_pow_mul_add_sum {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {s : Set Ξ} (hs : s.Nonempty) {f : Ξ → Ξ} {γ : ℝ} (hγ : 0 < γ)
    (hstep : ∀ x : Ξ, Metric.infDist (f x) s ≤ γ * Metric.infDist x s)
    {ξ vSeq : ℕ → Ξ} (hrec : ∀ t : ℕ, ξ (t + 1) = f (ξ t) + vSeq t)
    {pv : Polynomial ℝ} (hv : ∀ t : ℕ, ‖vSeq t‖ ≤ pv.eval (t : ℝ) * γ ^ t) (t : ℕ) :
    Metric.infDist (ξ t) s ≤
      γ ^ t * (Metric.infDist (ξ 0) s + (1 / γ) * ∑ k ∈ Finset.range t, pv.eval (k : ℝ)) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  induction t with
  | zero => simp
  | succ t ih =>
    calc Metric.infDist (ξ (t + 1)) s
        = Metric.infDist (f (ξ t) + vSeq t) s := by rw [hrec t]
      _ ≤ Metric.infDist (f (ξ t)) s + ‖vSeq t‖ := infDist_add_le (f (ξ t)) (vSeq t) hs
      _ ≤ γ * Metric.infDist (ξ t) s + pv.eval (t : ℝ) * γ ^ t :=
          add_le_add (hstep (ξ t)) (hv t)
      _ ≤ γ * (γ ^ t * (Metric.infDist (ξ 0) s +
            (1 / γ) * ∑ k ∈ Finset.range t, pv.eval (k : ℝ))) + pv.eval (t : ℝ) * γ ^ t :=
          add_le_add (mul_le_mul_of_nonneg_left ih hγ.le) le_rfl
      _ = γ ^ (t + 1) * (Metric.infDist (ξ 0) s +
            (1 / γ) * ∑ k ∈ Finset.range (t + 1), pv.eval (k : ℝ)) := by
          rw [Finset.sum_range_succ]
          field_simp [hγ0]
          ring

/-- Multiplicative discrete convolution bound when the perturbation norm is scaled by a nonnegative
factor `d₀`: if `‖vSeq t‖ ≤ pv.eval t * γ ^ t * d₀` and `Metric.infDist (ξ 0) s ≤ d₀`, then
`Metric.infDist (ξ t) s ≤ γ ^ t * d₀ * (1 + (1 / γ) * ∑ k < t, pv.eval k)`. -/
private theorem infDist_augmented_le_pow_mul_scaled_sum {Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {s : Set Ξ} (hs : s.Nonempty) {f : Ξ → Ξ} {γ d₀ : ℝ} (hγ : 0 < γ)
    (hstep : ∀ x : Ξ, Metric.infDist (f x) s ≤ γ * Metric.infDist x s)
    {ξ vSeq : ℕ → Ξ} (hrec : ∀ t : ℕ, ξ (t + 1) = f (ξ t) + vSeq t)
    (hd₀ : Metric.infDist (ξ 0) s ≤ d₀) {pv : Polynomial ℝ}
    (hv : ∀ t : ℕ, ‖vSeq t‖ ≤ pv.eval (t : ℝ) * γ ^ t * d₀) (t : ℕ) :
    Metric.infDist (ξ t) s ≤
      γ ^ t * d₀ * (1 + (1 / γ) * ∑ k ∈ Finset.range t, pv.eval (k : ℝ)) := by
  have hγ0 : γ ≠ 0 := hγ.ne'
  induction t with
  | zero => simpa using hd₀
  | succ t ih =>
    calc Metric.infDist (ξ (t + 1)) s
        = Metric.infDist (f (ξ t) + vSeq t) s := by rw [hrec t]
      _ ≤ Metric.infDist (f (ξ t)) s + ‖vSeq t‖ := infDist_add_le (f (ξ t)) (vSeq t) hs
      _ ≤ γ * Metric.infDist (ξ t) s + pv.eval (t : ℝ) * γ ^ t * d₀ :=
          add_le_add (hstep (ξ t)) (hv t)
      _ ≤ γ * (γ ^ t * d₀ * (1 + (1 / γ) * ∑ k ∈ Finset.range t, pv.eval (k : ℝ))) +
            pv.eval (t : ℝ) * γ ^ t * d₀ :=
          add_le_add (mul_le_mul_of_nonneg_left ih hγ.le) le_rfl
      _ = γ ^ (t + 1) * d₀ * (1 + (1 / γ) * ∑ k ∈ Finset.range (t + 1), pv.eval (k : ℝ)) := by
          rw [Finset.sum_range_succ]
          field_simp [hγ0]
          ring

/-- If `f : Ξ → Ξ` contracts distance to a nonempty set `s` by `γ ∈ (0, 1)` and `ξ` evolves via
`ξ (t + 1) = f (ξ t) + vSeq t` with `vSeq ∈ ExpDecaySeq Ξ m γ`, then the distance sequence
`fun t ↦ Metric.infDist (ξ t) s` belongs to `ExpDecaySeq ℝ (m + 1) γ`. -/
theorem infDist_augmented_mem_expDecaySeq_of_step_contraction {Ξ : Type*}
    [SeminormedAddCommGroup Ξ] {s : Set Ξ} (hs : s.Nonempty) {f : Ξ → Ξ} {m : ℕ} {γ : ℝ}
    (hstep : ∀ ξ : Ξ, Metric.infDist (f ξ) s ≤ γ * Metric.infDist ξ s)
    {ξ vSeq : ℕ → Ξ} (hrec : ∀ t : ℕ, ξ (t + 1) = f (ξ t) + vSeq t)
    (hv : vSeq ∈ ExpDecaySeq Ξ m γ) :
    (fun t ↦ Metric.infDist (ξ t) s) ∈ ExpDecaySeq ℝ (m + 1) γ := by
  rcases mem_expDecaySeq_iff.mp hv with ⟨hγ, pv, hpv, hv_bound⟩
  let c : ℝ := max 1 (Metric.infDist (ξ 0) s)
  let a : ℝ := 1 / γ
  have hc1 : 1 ≤ c := le_max_left 1 _
  have hc0 : Metric.infDist (ξ 0) s ≤ c := le_max_right 1 _
  have ha : 0 ≤ a := div_nonneg zero_le_one hγ.1.le
  let r : Polynomial ℝ := Polynomial.C c + Polynomial.C a * Polynomial.X * pv
  refine mem_expDecaySeq_iff.mpr ⟨hγ, r, PolyClass.const_add_mul_X_mul hpv hc1 ha, fun t ↦ ?_⟩
  rw [Real.norm_of_nonneg Metric.infDist_nonneg]
  have hconv := infDist_augmented_le_pow_mul_add_sum hs hγ.1 hstep hrec hv_bound t
  have hsum := sum_range_eval_le_mul_eval hpv t
  have hpow_nonneg : 0 ≤ γ ^ t := pow_nonneg hγ.1.le t
  have dinner : Metric.infDist (ξ 0) s + (1 / γ) * ∑ k ∈ Finset.range t, pv.eval (k : ℝ) ≤
      c + a * ((t : ℝ) * pv.eval (t : ℝ)) :=
    add_le_add hc0 (mul_le_mul_of_nonneg_left hsum ha)
  calc Metric.infDist (ξ t) s
      ≤ γ ^ t * (Metric.infDist (ξ 0) s + (1 / γ) * ∑ k ∈ Finset.range t, pv.eval (k : ℝ)) :=
        hconv
    _ ≤ γ ^ t * (c + a * ((t : ℝ) * pv.eval (t : ℝ))) :=
        mul_le_mul_of_nonneg_left dinner hpow_nonneg
    _ = r.eval (t : ℝ) * γ ^ t := by
        simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        ring

/-- For a monotonically linearly convergent baseline `MemExp π ℱ γ (ofBaseline π)`, if along the
trajectory from `(F, ξ₀)` (`F ∈ ℱ`) the realized augmentation sequence belongs to
`ExpDecaySeq Ξ m γ`, then the fixed-point distance trajectory belongs to
`ExpDecaySeq ℝ (m + 1) γ`. -/
theorem infDist_augmentedAlg_mem_expDecaySeq_of_memExp {Prob Ξ : Type*}
    [SeminormedAddCommGroup Ξ] {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {m : ℕ} {γ : ℝ}
    (hExp : MemExp π ℱ γ (ofBaseline π)) {v : Alg Prob Ξ} {F : Prob} (hF : F ∈ ℱ) (ξ₀ : Ξ)
    (hv : (fun t ↦ v t F (iterateHistory (augmentedAlg π v) F ξ₀ t)) ∈ ExpDecaySeq Ξ m γ) :
    (fun t ↦ Metric.infDist (iterates (augmentedAlg π v) F ξ₀ t) (fixedPointSet π F)) ∈
      ExpDecaySeq ℝ (m + 1) γ := by
  rcases (memExp_ofBaseline_iff π ℱ γ).mp hExp with ⟨_, hne, hstep⟩
  exact infDist_augmented_mem_expDecaySeq_of_step_contraction (hne F hF) (hstep F hF)
    (iterates_augmentedAlg_succ π v F ξ₀) hv

/-- Open-loop specialization: augmenting `ofBaseline π` in `MemExp π ℱ γ (ofBaseline π)` by
`constAug vSeq` with `vSeq ∈ ExpDecaySeq Ξ m γ` yields fixed-point distance decay in
`ExpDecaySeq ℝ (m + 1) γ` for every `F ∈ ℱ` and `ξ₀ : Ξ`. -/
theorem infDist_augmentedAlg_constAug_mem_expDecaySeq_of_memExp {Prob Ξ : Type*}
    [SeminormedAddCommGroup Ξ] {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {m : ℕ} {γ : ℝ}
    (hExp : MemExp π ℱ γ (ofBaseline π)) {vSeq : ℕ → Ξ} (hv : vSeq ∈ ExpDecaySeq Ξ m γ)
    {F : Prob} (hF : F ∈ ℱ) (ξ₀ : Ξ) :
    (fun t ↦ Metric.infDist (iterates (augmentedAlg π (constAug vSeq)) F ξ₀ t)
      (fixedPointSet π F)) ∈ ExpDecaySeq ℝ (m + 1) γ := by
  refine infDist_augmentedAlg_mem_expDecaySeq_of_memExp hExp hF ξ₀ ?_
  simpa only [constAug_apply] using hv

/-- Initial-distance-scaled sufficiency for monotonic baselines: if `MemExp π ℱ γ (ofBaseline π)`,
`pv ∈ PolyClass m`, and `‖v t F hist‖ ≤ pv.eval t * γ ^ t * Metric.infDist (hist 0)
(fixedPointSet π F)` uniformly over `F ∈ ℱ`, then `augmentedAlg π v` belongs to
`MemPExp π ℱ (m + 1) γ (augmentedAlg π v)`. -/
theorem augmentedAlg_memPExp_of_memExp_of_scaled {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {m : ℕ} {γ : ℝ} {pv : Polynomial ℝ} {v : Alg Prob Ξ}
    (hExp : MemExp π ℱ γ (ofBaseline π)) (hpv : pv ∈ PolyClass m)
    (hscale : ∀ F ∈ ℱ, ∀ (t : ℕ) (hist : Fin (t + 1) → Ξ),
      ‖v t F hist‖ ≤ pv.eval (t : ℝ) * γ ^ t * Metric.infDist (hist 0) (fixedPointSet π F)) :
    MemPExp π ℱ (m + 1) γ (augmentedAlg π v) := by
  rcases (memExp_ofBaseline_iff π ℱ γ).mp hExp with ⟨hγ, hne, hstep⟩
  have ha : 0 ≤ 1 / γ := div_nonneg zero_le_one hγ.1.le
  let r : Polynomial ℝ := Polynomial.C 1 + Polynomial.C (1 / γ) * Polynomial.X * pv
  refine memPExp_iff.mpr ⟨r, certifiesPExp_iff.mpr
    ⟨hγ, PolyClass.const_add_mul_X_mul hpv le_rfl ha, hne, fun F hF ξ₀ t ↦ ?_⟩⟩
  let s := fixedPointSet π F
  let d₀ := Metric.infDist ξ₀ s
  have hv_traj : ∀ k : ℕ, ‖v k F (iterateHistory (augmentedAlg π v) F ξ₀ k)‖ ≤
      pv.eval (k : ℝ) * γ ^ k * d₀ := by
    intro k
    have h0 : iterateHistory (augmentedAlg π v) F ξ₀ k 0 = ξ₀ := by
      rw [iterateHistory_apply, Fin.val_zero, iterates_zero]
    simpa only [h0] using hscale F hF k (iterateHistory (augmentedAlg π v) F ξ₀ k)
  have hd0_le : Metric.infDist (iterates (augmentedAlg π v) F ξ₀ 0) s ≤ d₀ := by
    rw [iterates_zero]
  have hconv := infDist_augmented_le_pow_mul_scaled_sum (hne F hF) hγ.1 (hstep F hF)
    (iterates_augmentedAlg_succ π v F ξ₀) hd0_le hv_traj t
  have hsum := sum_range_eval_le_mul_eval hpv t
  have hfac : 0 ≤ γ ^ t * d₀ := mul_nonneg (pow_nonneg hγ.1.le t) Metric.infDist_nonneg
  calc Metric.infDist (iterates (augmentedAlg π v) F ξ₀ t) s
      ≤ γ ^ t * d₀ * (1 + (1 / γ) * ∑ k ∈ Finset.range t, pv.eval (k : ℝ)) := hconv
    _ ≤ γ ^ t * d₀ * (1 + (1 / γ) * ((t : ℝ) * pv.eval (t : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum ha)) hfac
    _ = r.eval (t : ℝ) * γ ^ t * d₀ := by
        simp only [r, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_X]
        ring

/-- Rate-focused corollary of `augmentedAlg_memPExp_of_memExp_of_scaled`: under initial-distance
scaling, `augmentedAlg π v` belongs to `MemPExpHat π ℱ γ (augmentedAlg π v)`. -/
theorem augmentedAlg_memPExpHat_of_memExp_of_scaled {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {m : ℕ} {γ : ℝ} {pv : Polynomial ℝ} {v : Alg Prob Ξ}
    (hExp : MemExp π ℱ γ (ofBaseline π)) (hpv : pv ∈ PolyClass m)
    (hscale : ∀ F ∈ ℱ, ∀ (t : ℕ) (hist : Fin (t + 1) → Ξ),
      ‖v t F hist‖ ≤ pv.eval (t : ℝ) * γ ^ t * Metric.infDist (hist 0) (fixedPointSet π F)) :
    MemPExpHat π ℱ γ (augmentedAlg π v) :=
  (augmentedAlg_memPExp_of_memExp_of_scaled hExp hpv hscale).memPExpHat

/-! ### General periodic perturbation sufficiency and asymptotic rate recovery -/

/-- For a linearly convergent baseline `CertifiesPExp π ℱ p m γ (ofBaseline π)` whose fixed-point
set `fixedPointSet π F` (`F ∈ ℱ`) is closed, the fixed-point set of any positive iterate
`(π F)^[N]` (`0 < N`) coincides with `fixedPointSet π F`. -/
theorem fixedPointSet_iterate_eq {Prob Ξ : Type*} [PseudoMetricSpace Ξ] {π : Prob → Ξ → Ξ}
    {ℱ : Set Prob} {p : Polynomial ℝ} {m : ℕ} {γ : ℝ}
    (hcert : CertifiesPExp π ℱ p m γ (ofBaseline π)) {F : Prob} (hF : F ∈ ℱ)
    (hclosed : IsClosed (fixedPointSet π F)) {N : ℕ} (hN : 0 < N) :
    Function.fixedPoints ((π F)^[N]) = fixedPointSet π F := by
  rcases certifiesPExp_iff.mp hcert with ⟨hγ, _, hne, hbound⟩
  refine Set.Subset.antisymm (fun ζ hζ ↦ ?_) (fun ξ hξ ↦ ?_)
  · have hfixN : Function.IsFixedPt ((π F)^[N]) ζ := hζ
    have hsub_atTop : Filter.Tendsto (fun k : ℕ ↦ N * k) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b, fun k hk ↦ ?_⟩
      calc b ≤ 1 * k := by omega
        _ ≤ N * k := Nat.mul_le_mul_right k hN
    have htend : Filter.Tendsto
        (fun k : ℕ ↦ p.eval ((N * k : ℕ) : ℝ) * γ ^ (N * k) *
          Metric.infDist ζ (fixedPointSet π F))
        Filter.atTop (nhds 0) := by
      simpa only [zero_mul, Function.comp_apply] using
        ((tendsto_eval_mul_pow_atTop_zero p hγ.1.le hγ.2).comp hsub_atTop).mul_const
          (Metric.infDist ζ (fixedPointSet π F))
    have hle_zero : Metric.infDist ζ (fixedPointSet π F) ≤ 0 := by
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun k ↦ ?_
      have hiter : iterates (ofBaseline π) F ζ (N * k) = ζ := by
        rw [iterates_ofBaseline, Function.iterate_mul]
        exact hfixN.iterate k
      simpa only [hiter] using hbound F hF ζ (N * k)
    have hzero : Metric.infDist ζ (fixedPointSet π F) = 0 :=
      le_antisymm hle_zero Metric.infDist_nonneg
    exact (hclosed.mem_iff_infDist_zero (hne F hF)).mpr hzero
  · have hfix : Function.IsFixedPt (π F) ξ := mem_fixedPointSet_iff.mp hξ
    exact hfix.iterate N

/-- Unified periodic perturbation decay lemma: if `CertifiesPExp π ℱ p m γ (ofBaseline π)`,
`0 < N`, `γ ≤ β`, `β < 1`, `p.eval N * γ ^ N ≤ β ^ N`, and `w ∈ ExpDecaySeq Ξ m (β ^ N)`, then
for every `F ∈ ℱ` and `ξ₀ : Ξ` the trajectory under `periodicSignal N w` has fixed-point distance
in `ExpDecaySeq ℝ (m + 1) β`. -/
private theorem infDist_periodicSignal_mem_expDecaySeq_of_pow_ge {Prob Ξ : Type*}
    [SeminormedAddCommGroup Ξ] {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {p : Polynomial ℝ}
    {m N : ℕ} {γ β : ℝ} (hcert : CertifiesPExp π ℱ p m γ (ofBaseline π)) (hN : 0 < N)
    (hγβ : γ ≤ β) (hβ1 : β < 1) (hpN : p.eval (N : ℝ) * γ ^ N ≤ β ^ N) {w : ℕ → Ξ}
    (hw : w ∈ ExpDecaySeq Ξ m (β ^ N)) {F : Prob} (hF : F ∈ ℱ) (ξ₀ : Ξ) :
    (fun t ↦ Metric.infDist
      (iterates (augmentedAlg π (constAug (periodicSignal N w))) F ξ₀ t) (fixedPointSet π F)) ∈
      ExpDecaySeq ℝ (m + 1) β := by
  rcases certifiesPExp_iff.mp hcert with ⟨hγ, hp, hne, hbound⟩
  have hβ0 : 0 < β := hγ.1.trans_le hγβ
  let s := fixedPointSet π F
  let ξ := iterates (augmentedAlg π (constAug (periodicSignal N w))) F ξ₀
  have hstepN : ∀ x : Ξ, Metric.infDist ((π F)^[N] x) s ≤ β ^ N * Metric.infDist x s := by
    intro x
    have hb : Metric.infDist ((π F)^[N] x) s ≤ p.eval (N : ℝ) * γ ^ N * Metric.infDist x s := by
      simpa only [iterates_ofBaseline] using hbound F hF x N
    exact hb.trans (mul_le_mul_of_nonneg_right hpN Metric.infDist_nonneg)
  have hsub_decay : (fun k ↦ Metric.infDist (ξ (N * k)) s) ∈ ExpDecaySeq ℝ (m + 1) (β ^ N) :=
    infDist_augmented_mem_expDecaySeq_of_step_contraction (hne F hF) hstepN
      (iterates_periodicSignal_mul_succ π hN w F ξ₀) hw
  rcases mem_expDecaySeq_iff.mp hsub_decay with ⟨_, q, hq, hq_bound⟩
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq1N_pos : 0 < q.eval (1 / (N : ℝ)) := PolyClass.eval_pos hq (by positivity)
  have hpN_pos : 0 < p.eval (N : ℝ) := PolyClass.eval_pos hp (Nat.cast_nonneg N)
  let K : ℝ := max (p.eval (N : ℝ)) (1 / q.eval (1 / (N : ℝ)))
  have hK_pos : 0 < K := hpN_pos.trans_le (le_max_left _ _)
  have hK1 : 1 ≤ K * q.eval (1 / (N : ℝ)) := by
    have hle : 1 / q.eval (1 / (N : ℝ)) ≤ K := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hq1N_pos.le
    rwa [one_div_mul_cancel hq1N_pos.ne'] at hmul
  let R : Polynomial ℝ := Polynomial.C K * q.comp (Polynomial.C (1 / (N : ℝ)) * Polynomial.X)
  refine mem_expDecaySeq_iff.mpr
    ⟨⟨hβ0, hβ1⟩, R, PolyClass.comp_div_nat hq hN hK_pos hK1, fun t ↦ ?_⟩
  rw [Real.norm_of_nonneg Metric.infDist_nonneg, eval_C_mul_comp_div_nat]
  let k := t / N
  let r := t % N
  have hr_lt : r < N := Nat.mod_lt t hN
  have hdiv_mod : N * k + r = t := Nat.div_add_mod t N
  have hξ_eq : ξ t = (π F)^[r] (ξ (N * k)) := by
    rw [← hdiv_mod]
    exact iterates_periodicSignal_add_of_lt π w F ξ₀ k hr_lt
  have hstep_r :
      Metric.infDist (ξ t) s ≤ p.eval (r : ℝ) * γ ^ r * Metric.infDist (ξ (N * k)) s := by
    rw [hξ_eq, ← iterates_ofBaseline π F (ξ (N * k)) r]
    exact hbound F hF (ξ (N * k)) r
  have hζ_k : Metric.infDist (ξ (N * k)) s ≤ q.eval (k : ℝ) * (β ^ N) ^ k := by
    simpa only [Real.norm_of_nonneg Metric.infDist_nonneg] using hq_bound k
  have hpr_pos : 0 ≤ p.eval (r : ℝ) * γ ^ r :=
    mul_nonneg (PolyClass.eval_nonneg hp (Nat.cast_nonneg r)) (pow_nonneg hγ.1.le r)
  have hpr_le : p.eval (r : ℝ) ≤ K :=
    (PolyClass.eval_mono hp (Nat.cast_nonneg r) (Nat.cast_le.mpr hr_lt.le)).trans
      (le_max_left _ _)
  have hqk_le : q.eval (k : ℝ) ≤ q.eval ((t : ℝ) / (N : ℝ)) :=
    PolyClass.eval_mono hq (Nat.cast_nonneg k) (Nat.cast_div_le (m := t) (n := N))
  have hpow_r : γ ^ r ≤ β ^ r := pow_le_pow_left₀ hγ.1.le hγβ r
  have hpow_comb : (β ^ N) ^ k * γ ^ r ≤ β ^ t := by
    calc (β ^ N) ^ k * γ ^ r
        ≤ (β ^ N) ^ k * β ^ r :=
          mul_le_mul_of_nonneg_left hpow_r (pow_nonneg (pow_nonneg hβ0.le N) k)
      _ = β ^ (N * k + r) := by rw [← pow_mul, ← pow_add]
      _ = β ^ t := by rw [hdiv_mod]
  have hqk_pos : 0 ≤ q.eval (k : ℝ) := PolyClass.eval_nonneg hq (Nat.cast_nonneg k)
  have hprod1 : p.eval (r : ℝ) * q.eval (k : ℝ) ≤ K * q.eval ((t : ℝ) / (N : ℝ)) :=
    mul_le_mul hpr_le hqk_le hqk_pos hK_pos.le
  calc Metric.infDist (ξ t) s
      ≤ p.eval (r : ℝ) * γ ^ r * (q.eval (k : ℝ) * (β ^ N) ^ k) :=
        hstep_r.trans (mul_le_mul_of_nonneg_left hζ_k hpr_pos)
    _ = (p.eval (r : ℝ) * q.eval (k : ℝ)) * ((β ^ N) ^ k * γ ^ r) := by ring
    _ ≤ (K * q.eval ((t : ℝ) / (N : ℝ))) * β ^ t :=
        mul_le_mul hprod1 hpow_comb
          (mul_nonneg (pow_nonneg (pow_nonneg hβ0.le N) k) (pow_nonneg hγ.1.le r))
          (mul_nonneg hK_pos.le
            (PolyClass.eval_nonneg hq (div_nonneg (Nat.cast_nonneg t) hNR.le)))

/-- Periodic perturbation sufficiency for general polynomial-exponential baselines: if
`CertifiesPExp π ℱ p m γ (ofBaseline π)`, `0 < N`, `p.eval N * γ ^ N < 1`, and
`w ∈ ExpDecaySeq Ξ m (p.eval N * γ ^ N)`, then for every `F ∈ ℱ` and `ξ₀ : Ξ` the augmented
trajectory under `constAug (periodicSignal N w)` satisfies fixed-point distance decay in
`ExpDecaySeq ℝ (m + 1) ((p.eval N) ^ (1 / N) * γ)`. -/
theorem sufficiency_polyexp_general {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {p : Polynomial ℝ} {m N : ℕ} {γ : ℝ}
    (hcert : CertifiesPExp π ℱ p m γ (ofBaseline π)) (hN : 0 < N)
    (hpN : p.eval (N : ℝ) * γ ^ N < 1) {w : ℕ → Ξ}
    (hw : w ∈ ExpDecaySeq Ξ m (p.eval (N : ℝ) * γ ^ N)) {F : Prob} (hF : F ∈ ℱ) (ξ₀ : Ξ) :
    (fun t ↦ Metric.infDist
      (iterates (augmentedAlg π (constAug (periodicSignal N w))) F ξ₀ t) (fixedPointSet π F)) ∈
      ExpDecaySeq ℝ (m + 1) ((p.eval (N : ℝ)) ^ (1 / (N : ℝ)) * γ) := by
  rcases certifiesPExp_iff.mp hcert with ⟨hγ, hp, _, _⟩
  have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hp1 : 1 ≤ p.eval (N : ℝ) := PolyClass.one_le_eval hp h1N
  have hp_pos : 0 < p.eval (N : ℝ) := zero_lt_one.trans_le hp1
  have hNR : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  let α : ℝ := (p.eval (N : ℝ)) ^ (1 / (N : ℝ))
  have hα1 : 1 ≤ α := Real.one_le_rpow hp1 (by positivity)
  have hα_pow : α ^ N = p.eval (N : ℝ) := by
    rw [← Real.rpow_natCast α N, ← Real.rpow_mul hp_pos.le, one_div_mul_cancel hNR, Real.rpow_one]
  have hβ_pow : (α * γ) ^ N = p.eval (N : ℝ) * γ ^ N := by rw [mul_pow, hα_pow]
  have hγβ : γ ≤ α * γ := by
    calc γ = 1 * γ := (one_mul γ).symm
      _ ≤ α * γ := mul_le_mul_of_nonneg_right hα1 hγ.1.le
  have hβ1 : α * γ < 1 := by
    by_contra! hle
    have hpow : 1 ≤ (α * γ) ^ N := one_le_pow₀ hle
    linarith [hβ_pow]
  have hw' : w ∈ ExpDecaySeq Ξ m ((α * γ) ^ N) := by rwa [hβ_pow]
  exact infDist_periodicSignal_mem_expDecaySeq_of_pow_ge hcert hN hγβ hβ1 hβ_pow.symm.le hw' hF ξ₀

/-- Target-degradation-factor form of periodic perturbation sufficiency: if
`CertifiesPExp π ℱ p m γ (ofBaseline π)`, `0 < N`, `1 < τ`, `τ * γ < 1`, `p.eval N ≤ τ ^ N`, and
`w ∈ ExpDecaySeq Ξ m ((τ * γ) ^ N)`, then for every `F ∈ ℱ` and `ξ₀ : Ξ` the augmented trajectory
under `constAug (periodicSignal N w)` has fixed-point distance in
`ExpDecaySeq ℝ (m + 1) (τ * γ)`. -/
theorem sufficiency_polyexp_of_lt_pow {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {p : Polynomial ℝ} {m N : ℕ} {γ τ : ℝ}
    (hcert : CertifiesPExp π ℱ p m γ (ofBaseline π)) (hN : 0 < N) (hτ : 1 < τ)
    (hτγ : τ * γ < 1) (hpN : p.eval (N : ℝ) ≤ τ ^ N) {w : ℕ → Ξ}
    (hw : w ∈ ExpDecaySeq Ξ m ((τ * γ) ^ N)) {F : Prob} (hF : F ∈ ℱ) (ξ₀ : Ξ) :
    (fun t ↦ Metric.infDist
      (iterates (augmentedAlg π (constAug (periodicSignal N w))) F ξ₀ t) (fixedPointSet π F)) ∈
      ExpDecaySeq ℝ (m + 1) (τ * γ) := by
  rcases certifiesPExp_iff.mp hcert with ⟨hγ, _, _, _⟩
  have hγβ : γ ≤ τ * γ := by
    calc γ = 1 * γ := (one_mul γ).symm
      _ ≤ τ * γ := mul_le_mul_of_nonneg_right hτ.le hγ.1.le
  have hpN_mul : p.eval (N : ℝ) * γ ^ N ≤ (τ * γ) ^ N := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hpN (pow_nonneg hγ.1.le N)
  exact infDist_periodicSignal_mem_expDecaySeq_of_pow_ge hcert hN hγβ hτγ hpN_mul hw hF ξ₀

/-- Unified initial-distance-scaled `MemPExp` periodic perturbation lemma: if a causal augmentation
`v : Alg Prob Ξ` vanishes whenever `¬ N ∣ t + 1` and satisfies
`‖v (N * (k + 1) - 1) F hist‖ ≤ pw.eval k * (β ^ N) ^ k * Metric.infDist (hist 0)
(fixedPointSet π F)` for `pw ∈ PolyClass m`, then `augmentedAlg π v` belongs to
`MemPExp π ℱ (m + 1) β (augmentedAlg π v)`. -/
private theorem memPExp_periodic_of_pow_ge_of_scaled {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {p pw : Polynomial ℝ} {m N : ℕ} {γ β : ℝ} {v : Alg Prob Ξ}
    (hcert : CertifiesPExp π ℱ p m γ (ofBaseline π)) (hN : 0 < N) (hγβ : γ ≤ β) (hβ1 : β < 1)
    (hpN : p.eval (N : ℝ) * γ ^ N ≤ β ^ N) (hpw : pw ∈ PolyClass m)
    (hzero : ∀ F ∈ ℱ, ∀ (t : ℕ) (hist : Fin (t + 1) → Ξ), ¬ N ∣ t + 1 → v t F hist = 0)
    (hscale : ∀ F ∈ ℱ, ∀ (k : ℕ) (hist : Fin (N * (k + 1) - 1 + 1) → Ξ),
      ‖v (N * (k + 1) - 1) F hist‖ ≤
        pw.eval (k : ℝ) * (β ^ N) ^ k * Metric.infDist (hist 0) (fixedPointSet π F)) :
    MemPExp π ℱ (m + 1) β (augmentedAlg π v) := by
  rcases certifiesPExp_iff.mp hcert with ⟨hγ, hp, hne, hbound⟩
  have hβ0 : 0 < β := hγ.1.trans_le hγβ
  have hρ0 : 0 < β ^ N := pow_pos hβ0 N
  have ha : 0 ≤ 1 / β ^ N := div_nonneg zero_le_one hρ0.le
  let q : Polynomial ℝ := Polynomial.C 1 + Polynomial.C (1 / β ^ N) * Polynomial.X * pw
  have hq : q ∈ PolyClass (m + 1) := PolyClass.const_add_mul_X_mul hpw le_rfl ha
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq1N_pos : 0 < q.eval (1 / (N : ℝ)) := PolyClass.eval_pos hq (by positivity)
  have hpN_pos : 0 < p.eval (N : ℝ) := PolyClass.eval_pos hp (Nat.cast_nonneg N)
  let K : ℝ := max (p.eval (N : ℝ)) (1 / q.eval (1 / (N : ℝ)))
  have hK_pos : 0 < K := hpN_pos.trans_le (le_max_left _ _)
  have hK1 : 1 ≤ K * q.eval (1 / (N : ℝ)) := by
    have hle : 1 / q.eval (1 / (N : ℝ)) ≤ K := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_right hle hq1N_pos.le
    rwa [one_div_mul_cancel hq1N_pos.ne'] at hmul
  let R : Polynomial ℝ := Polynomial.C K * q.comp (Polynomial.C (1 / (N : ℝ)) * Polynomial.X)
  refine memPExp_iff.mpr ⟨R, certifiesPExp_iff.mpr
    ⟨⟨hβ0, hβ1⟩, PolyClass.comp_div_nat hq hN hK_pos hK1, hne, fun F hF ξ₀ t ↦ ?_⟩⟩
  let s := fixedPointSet π F
  let ξ := iterates (augmentedAlg π v) F ξ₀
  let ζ : ℕ → Ξ := fun k ↦ ξ (N * k)
  let wTraj : ℕ → Ξ := fun k ↦
    v (N * (k + 1) - 1) F (iterateHistory (augmentedAlg π v) F ξ₀ (N * (k + 1) - 1))
  let d₀ := Metric.infDist ξ₀ s
  have hbetween : ∀ (k : ℕ) {r : ℕ}, r < N → ξ (N * k + r) = (π F)^[r] (ζ k) := by
    intro k r
    induction r with
    | zero => intro _; simp [ζ]
    | succ r ih =>
      intro hr
      have hr' : r < N := Nat.lt_of_succ_lt hr
      have hndvd : ¬ N ∣ (N * k + r) + 1 := by
        intro hdvd
        have hmod0 : (N * k + (r + 1)) % N = 0 := by
          simpa [Nat.add_assoc] using Nat.mod_eq_zero_of_dvd hdvd
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr] at hmod0
        omega
      have hih : iterates (augmentedAlg π v) F ξ₀ (N * k + r) = (π F)^[r] (ζ k) := ih hr'
      change iterates (augmentedAlg π v) F ξ₀ (N * k + (r + 1)) = (π F)^[r + 1] (ζ k)
      rw [← Nat.add_assoc, iterates_augmentedAlg_succ,
        hzero F hF (N * k + r) _ hndvd, add_zero, hih, Function.iterate_succ_apply']
  have hmul_succ : ∀ k : ℕ, ζ (k + 1) = (π F)^[N] (ζ k) + wTraj k := by
    intro k
    have hsub_lt : N - 1 < N := Nat.sub_lt hN zero_lt_one
    have hpos : 1 ≤ N * (k + 1) := Nat.mul_pos hN (Nat.succ_pos k)
    have ht0_succ : (N * (k + 1) - 1) + 1 = N * (k + 1) := Nat.sub_add_cancel hpos
    have ht0_eq : N * (k + 1) - 1 = N * k + (N - 1) := by
      calc N * (k + 1) - 1 = (N * k + N) - 1 := by rw [Nat.mul_succ]
        _ = N * k + (N - 1) := Nat.add_sub_assoc hN (N * k)
    have hξ_idx : iterates (augmentedAlg π v) F ξ₀ (N * (k + 1) - 1) = (π F)^[N - 1] (ζ k) := by
      change ξ (N * (k + 1) - 1) = (π F)^[N - 1] (ζ k)
      rw [ht0_eq]
      exact hbetween k hsub_lt
    have hiter : (π F) ((π F)^[N - 1] (ζ k)) = (π F)^[N] (ζ k) := by
      have h := (Function.iterate_succ_apply' (π F) (N - 1) (ζ k)).symm
      rwa [Nat.succ_eq_add_one, Nat.sub_add_cancel hN] at h
    change iterates (augmentedAlg π v) F ξ₀ (N * (k + 1)) = (π F)^[N] (ζ k) + wTraj k
    rw [← ht0_succ, iterates_augmentedAlg_succ, hξ_idx, hiter]
  have hstepN : ∀ x : Ξ, Metric.infDist ((π F)^[N] x) s ≤ β ^ N * Metric.infDist x s := by
    intro x
    have hb : Metric.infDist ((π F)^[N] x) s ≤ p.eval (N : ℝ) * γ ^ N * Metric.infDist x s := by
      simpa only [iterates_ofBaseline] using hbound F hF x N
    exact hb.trans (mul_le_mul_of_nonneg_right hpN Metric.infDist_nonneg)
  have hw_scaled : ∀ k : ℕ, ‖wTraj k‖ ≤ pw.eval (k : ℝ) * (β ^ N) ^ k * d₀ := by
    intro k
    have h0 : iterateHistory (augmentedAlg π v) F ξ₀ (N * (k + 1) - 1) 0 = ξ₀ := by
      rw [iterateHistory_apply, Fin.val_zero, iterates_zero]
    simpa only [wTraj, h0] using
      hscale F hF k (iterateHistory (augmentedAlg π v) F ξ₀ (N * (k + 1) - 1))
  have hζ_bound : ∀ k : ℕ, Metric.infDist (ζ k) s ≤ q.eval (k : ℝ) * (β ^ N) ^ k * d₀ := by
    intro k
    have hζ0 : Metric.infDist (ζ 0) s ≤ d₀ := by simp [ζ, ξ, d₀]
    have hconv := infDist_augmented_le_pow_mul_scaled_sum (hne F hF) hρ0 hstepN hmul_succ
      hζ0 hw_scaled k
    have hsum := sum_range_eval_le_mul_eval hpw k
    have hfac : 0 ≤ (β ^ N) ^ k * d₀ := mul_nonneg (pow_nonneg hρ0.le k) Metric.infDist_nonneg
    calc Metric.infDist (ζ k) s
        ≤ (β ^ N) ^ k * d₀ * (1 + (1 / β ^ N) * ∑ j ∈ Finset.range k, pw.eval (j : ℝ)) := hconv
      _ ≤ (β ^ N) ^ k * d₀ * (1 + (1 / β ^ N) * ((k : ℝ) * pw.eval (k : ℝ))) :=
          mul_le_mul_of_nonneg_left
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum ha)) hfac
      _ = q.eval (k : ℝ) * (β ^ N) ^ k * d₀ := by
          simp only [q, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X]
          ring
  rw [eval_C_mul_comp_div_nat]
  let k := t / N
  let r := t % N
  have hr_lt : r < N := Nat.mod_lt t hN
  have hdiv_mod : N * k + r = t := Nat.div_add_mod t N
  have hξ_eq : ξ t = (π F)^[r] (ζ k) := by
    rw [← hdiv_mod]
    exact hbetween k hr_lt
  have hstep_r :
      Metric.infDist (ξ t) s ≤ p.eval (r : ℝ) * γ ^ r * Metric.infDist (ζ k) s := by
    rw [hξ_eq, ← iterates_ofBaseline π F (ζ k) r]
    exact hbound F hF (ζ k) r
  have hpr_pos : 0 ≤ p.eval (r : ℝ) * γ ^ r :=
    mul_nonneg (PolyClass.eval_nonneg hp (Nat.cast_nonneg r)) (pow_nonneg hγ.1.le r)
  have hpr_le : p.eval (r : ℝ) ≤ K :=
    (PolyClass.eval_mono hp (Nat.cast_nonneg r) (Nat.cast_le.mpr hr_lt.le)).trans
      (le_max_left _ _)
  have hqk_le : q.eval (k : ℝ) ≤ q.eval ((t : ℝ) / (N : ℝ)) :=
    PolyClass.eval_mono hq (Nat.cast_nonneg k) (Nat.cast_div_le (m := t) (n := N))
  have hpow_r : γ ^ r ≤ β ^ r := pow_le_pow_left₀ hγ.1.le hγβ r
  have hpow_comb : (β ^ N) ^ k * γ ^ r ≤ β ^ t := by
    calc (β ^ N) ^ k * γ ^ r
        ≤ (β ^ N) ^ k * β ^ r :=
          mul_le_mul_of_nonneg_left hpow_r (pow_nonneg hρ0.le k)
      _ = β ^ (N * k + r) := by rw [← pow_mul, ← pow_add]
      _ = β ^ t := by rw [hdiv_mod]
  have hqk_pos : 0 ≤ q.eval (k : ℝ) := PolyClass.eval_nonneg hq (Nat.cast_nonneg k)
  have hprod1 : p.eval (r : ℝ) * q.eval (k : ℝ) ≤ K * q.eval ((t : ℝ) / (N : ℝ)) :=
    mul_le_mul hpr_le hqk_le hqk_pos hK_pos.le
  have hmain : (p.eval (r : ℝ) * q.eval (k : ℝ)) * ((β ^ N) ^ k * γ ^ r) ≤
      (K * q.eval ((t : ℝ) / (N : ℝ))) * β ^ t :=
    mul_le_mul hprod1 hpow_comb
      (mul_nonneg (pow_nonneg hρ0.le k) (pow_nonneg hγ.1.le r))
      (mul_nonneg hK_pos.le (PolyClass.eval_nonneg hq (div_nonneg (Nat.cast_nonneg t) hNR.le)))
  calc Metric.infDist (ξ t) s
      ≤ p.eval (r : ℝ) * γ ^ r * (q.eval (k : ℝ) * (β ^ N) ^ k * d₀) :=
        hstep_r.trans (mul_le_mul_of_nonneg_left (hζ_bound k) hpr_pos)
    _ = (p.eval (r : ℝ) * q.eval (k : ℝ)) * ((β ^ N) ^ k * γ ^ r) * d₀ := by ring
    _ ≤ (K * q.eval ((t : ℝ) / (N : ℝ))) * β ^ t * d₀ :=
        mul_le_mul_of_nonneg_right hmain Metric.infDist_nonneg

/-- Initial-distance-scaled `MemPExp` periodic perturbation sufficiency at exact rate
`(p.eval N) ^ (1 / N) * γ`: if `CertifiesPExp π ℱ p m γ (ofBaseline π)`, `0 < N`,
`p.eval N * γ ^ N < 1`, `pw ∈ PolyClass m`, and `w : Prob → Ξ → ℕ → Ξ` satisfies
`‖w F ξ₀ k‖ ≤ pw.eval k * (p.eval N * γ ^ N) ^ k * Metric.infDist ξ₀ (fixedPointSet π F)`, then
augmenting `π` by `fun t F hist ↦ periodicSignal N (w F (hist 0)) t` belongs to
`MemPExp π ℱ (m + 1) ((p.eval N) ^ (1 / N) * γ)`. -/
theorem sufficiency_polyexp_memPExp_general {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {p pw : Polynomial ℝ} {m N : ℕ} {γ : ℝ}
    {w : Prob → Ξ → ℕ → Ξ} (hcert : CertifiesPExp π ℱ p m γ (ofBaseline π)) (hN : 0 < N)
    (hpN : p.eval (N : ℝ) * γ ^ N < 1) (hpw : pw ∈ PolyClass m)
    (hw : ∀ F ∈ ℱ, ∀ (ξ₀ : Ξ) (k : ℕ),
      ‖w F ξ₀ k‖ ≤ pw.eval (k : ℝ) * (p.eval (N : ℝ) * γ ^ N) ^ k *
        Metric.infDist ξ₀ (fixedPointSet π F)) :
    MemPExp π ℱ (m + 1) ((p.eval (N : ℝ)) ^ (1 / (N : ℝ)) * γ)
      (augmentedAlg π (fun t F hist ↦ periodicSignal N (w F (hist 0)) t)) := by
  rcases certifiesPExp_iff.mp hcert with ⟨hγ, hp, _, _⟩
  have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hp1 : 1 ≤ p.eval (N : ℝ) := PolyClass.one_le_eval hp h1N
  have hp_pos : 0 < p.eval (N : ℝ) := zero_lt_one.trans_le hp1
  have hNR : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  let α : ℝ := (p.eval (N : ℝ)) ^ (1 / (N : ℝ))
  have hα1 : 1 ≤ α := Real.one_le_rpow hp1 (by positivity)
  have hα_pow : α ^ N = p.eval (N : ℝ) := by
    rw [← Real.rpow_natCast α N, ← Real.rpow_mul hp_pos.le, one_div_mul_cancel hNR, Real.rpow_one]
  have hβ_pow : (α * γ) ^ N = p.eval (N : ℝ) * γ ^ N := by rw [mul_pow, hα_pow]
  have hγβ : γ ≤ α * γ := by
    calc γ = 1 * γ := (one_mul γ).symm
      _ ≤ α * γ := mul_le_mul_of_nonneg_right hα1 hγ.1.le
  have hβ1 : α * γ < 1 := by
    by_contra! hle
    have hpow : 1 ≤ (α * γ) ^ N := one_le_pow₀ hle
    linarith [hβ_pow]
  refine memPExp_periodic_of_pow_ge_of_scaled hcert hN hγβ hβ1 hβ_pow.symm.le hpw
    (fun _ _ _ hist hdvd ↦ periodicSignal_of_not_dvd (w _ (hist 0)) hdvd)
    (fun F hF k hist ↦ ?_)
  rw [periodicSignal_mul_succ_sub_one hN (w F (hist 0)) k, hβ_pow]
  exact hw F hF (hist 0) k

/-- Initial-distance-scaled `MemPExp` periodic perturbation sufficiency at degraded rate `τ * γ`:
if `CertifiesPExp π ℱ p m γ (ofBaseline π)`, `0 < N`, `1 < τ`, `τ * γ < 1`, `p.eval N ≤ τ ^ N`,
`pw ∈ PolyClass m`, and `w : Prob → Ξ → ℕ → Ξ` satisfies
`‖w F ξ₀ k‖ ≤ pw.eval k * ((τ * γ) ^ N) ^ k * Metric.infDist ξ₀ (fixedPointSet π F)`, then
augmenting `π` by `fun t F hist ↦ periodicSignal N (w F (hist 0)) t` belongs to
`MemPExp π ℱ (m + 1) (τ * γ)` (and hence `MemPExpHat π ℱ (τ * γ)`). -/
theorem sufficiency_polyexp_memPExp_of_lt_pow {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {p pw : Polynomial ℝ} {m N : ℕ} {γ τ : ℝ}
    {w : Prob → Ξ → ℕ → Ξ} (hcert : CertifiesPExp π ℱ p m γ (ofBaseline π)) (hN : 0 < N)
    (hτ : 1 < τ) (hτγ : τ * γ < 1) (hpN : p.eval (N : ℝ) ≤ τ ^ N) (hpw : pw ∈ PolyClass m)
    (hw : ∀ F ∈ ℱ, ∀ (ξ₀ : Ξ) (k : ℕ),
      ‖w F ξ₀ k‖ ≤ pw.eval (k : ℝ) * ((τ * γ) ^ N) ^ k *
        Metric.infDist ξ₀ (fixedPointSet π F)) :
    MemPExp π ℱ (m + 1) (τ * γ)
      (augmentedAlg π (fun t F hist ↦ periodicSignal N (w F (hist 0)) t)) := by
  rcases certifiesPExp_iff.mp hcert with ⟨hγ, _, _, _⟩
  have hγβ : γ ≤ τ * γ := by
    calc γ = 1 * γ := (one_mul γ).symm
      _ ≤ τ * γ := mul_le_mul_of_nonneg_right hτ.le hγ.1.le
  have hpN_mul : p.eval (N : ℝ) * γ ^ N ≤ (τ * γ) ^ N := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hpN (pow_nonneg hγ.1.le N)
  refine memPExp_periodic_of_pow_ge_of_scaled hcert hN hγβ hτγ hpN_mul hpw
    (fun _ _ _ hist hdvd ↦ periodicSignal_of_not_dvd (w _ (hist 0)) hdvd)
    (fun F hF k hist ↦ ?_)
  rw [periodicSignal_mul_succ_sub_one hN (w F (hist 0)) k]
  exact hw F hF (hist 0) k

/-- Asymptotic rate recovery: for every polynomial `p ∈ PolyClass m`, `(p.eval N) ^ (1 / N)`
converges to `1` as `N → ∞`. -/
theorem tendsto_rpow_poly_inv_atTop_one {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m) :
    Filter.Tendsto (fun N : ℕ ↦ (p.eval (N : ℝ)) ^ (1 / (N : ℝ))) Filter.atTop (nhds 1) := by
  let M : ℝ := max 1 (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|)
  have hM1 : 1 ≤ M := le_max_left 1 _
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have h1_div : Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hM_rpow : Filter.Tendsto (fun N : ℕ ↦ M ^ ((1 : ℝ) / (N : ℝ))) Filter.atTop (nhds 1) := by
    have hexp : Filter.Tendsto (fun N : ℕ ↦ Real.exp (Real.log M * ((1 : ℝ) / (N : ℝ))))
        Filter.atTop (nhds 1) := by
      simpa only [mul_zero, Real.exp_zero, Function.comp_def] using
        Real.continuous_exp.continuousAt.tendsto.comp (h1_div.const_mul (Real.log M))
    exact hexp.congr fun N ↦ (Real.rpow_def_of_pos hM_pos ((1 : ℝ) / (N : ℝ))).symm
  have hN_rpow : Filter.Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ ((1 : ℝ) / (N : ℝ))) ^ p.natDegree)
      Filter.atTop (nhds 1) := by
    have hbase : Filter.Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ((1 : ℝ) / (N : ℝ)))
        Filter.atTop (nhds 1) := by
      simpa only [Function.comp_def] using tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
    simpa only [one_pow] using hbase.pow p.natDegree
  have hupper_tendsto : Filter.Tendsto
      (fun N : ℕ ↦
        M ^ ((1 : ℝ) / (N : ℝ)) * (((N : ℝ) ^ ((1 : ℝ) / (N : ℝ))) ^ p.natDegree))
      Filter.atTop (nhds 1) := by
    simpa only [mul_one] using hM_rpow.mul hN_rpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_tendsto ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    exact Real.one_le_rpow (PolyClass.one_le_eval hp h1N) (by positivity)
  · refine Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩
    have h1N : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := zero_le_one.trans h1N
    have heval_le : p.eval (N : ℝ) ≤ M * (N : ℝ) ^ p.natDegree := by
      calc p.eval (N : ℝ)
          = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * (N : ℝ) ^ i :=
            Polynomial.eval_eq_sum_range (N : ℝ)
        _ ≤ ∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i| * (N : ℝ) ^ p.natDegree := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            calc p.coeff i * (N : ℝ) ^ i
                ≤ |p.coeff i| * (N : ℝ) ^ i :=
                  mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hN0 i)
              _ ≤ |p.coeff i| * (N : ℝ) ^ p.natDegree :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1N hi_le) (abs_nonneg _)
        _ = (∑ i ∈ Finset.range (p.natDegree + 1), |p.coeff i|) * (N : ℝ) ^ p.natDegree :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ M * (N : ℝ) ^ p.natDegree :=
            mul_le_mul_of_nonneg_right (le_max_right 1 _) (pow_nonneg hN0 _)
    have hp0 : 0 ≤ p.eval (N : ℝ) := PolyClass.eval_nonneg hp hN0
    calc (p.eval (N : ℝ)) ^ ((1 : ℝ) / (N : ℝ))
        ≤ (M * (N : ℝ) ^ p.natDegree) ^ ((1 : ℝ) / (N : ℝ)) :=
          Real.rpow_le_rpow hp0 heval_le (by positivity)
      _ = M ^ ((1 : ℝ) / (N : ℝ)) * ((N : ℝ) ^ p.natDegree) ^ ((1 : ℝ) / (N : ℝ)) :=
          Real.mul_rpow hM_pos.le (pow_nonneg hN0 _)
      _ = M ^ ((1 : ℝ) / (N : ℝ)) *
            (((N : ℝ) ^ ((1 : ℝ) / (N : ℝ))) ^ p.natDegree) := by
          congr 1
          rw [← Real.rpow_natCast (N : ℝ) p.natDegree, ← Real.rpow_mul hN0,
            mul_comm (p.natDegree : ℝ), Real.rpow_mul hN0, Real.rpow_natCast]

/-- For every polynomial `p ∈ PolyClass m` and every factor `1 < τ`, there exists a positive
period `N : ℕ` (`0 < N`) such that `p.eval N < τ ^ N`. -/
theorem exists_pos_nat_eval_lt_pow {m : ℕ} {p : Polynomial ℝ} (hp : p ∈ PolyClass m)
    {τ : ℝ} (hτ : 1 < τ) : ∃ N : ℕ, 0 < N ∧ p.eval (N : ℝ) < τ ^ N := by
  have htend := tendsto_rpow_poly_inv_atTop_one hp
  rcases Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hτ)) with ⟨N₀, hN₀⟩
  let N : ℕ := max 1 N₀
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left 1 N₀)
  refine ⟨N, hN_pos, ?_⟩
  have hrpow_lt : (p.eval (N : ℝ)) ^ (1 / (N : ℝ)) < τ := hN₀ N (le_max_right 1 N₀)
  have hp_pos : 0 < p.eval (N : ℝ) := PolyClass.eval_pos hp (Nat.cast_nonneg N)
  have hNR : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
  have hpow_eq : ((p.eval (N : ℝ)) ^ (1 / (N : ℝ))) ^ N = p.eval (N : ℝ) := by
    rw [← Real.rpow_natCast _ N, ← Real.rpow_mul hp_pos.le, one_div_mul_cancel hNR, Real.rpow_one]
  have hrpow_nonneg : 0 ≤ (p.eval (N : ℝ)) ^ (1 / (N : ℝ)) := Real.rpow_nonneg hp_pos.le _
  calc p.eval (N : ℝ) = ((p.eval (N : ℝ)) ^ (1 / (N : ℝ))) ^ N := hpow_eq.symm
    _ < τ ^ N := pow_lt_pow_left₀ hrpow_lt hrpow_nonneg hN_pos.ne'

/-! ### Completeness characterization and counterexample to unscaled `MemPExpHat` -/

/-- Trajectory-matching decay: if `π F` is Lipschitz continuous for every `F ∈ ℱ` and a target
algorithm `σ` satisfies `MemPExp π ℱ m γ σ` and `IsRegularAlg m γ ℱ σ`, then along every trajectory
of `augmentedAlg π (matchingAug π σ)` (`F ∈ ℱ`, `χ₀ : Ξ`), the realized augmentation sequence
`matchingAug π σ` belongs to `ExpDecaySeq Ξ m γ`. -/
theorem matchingAug_mem_expDecaySeq {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {m : ℕ} {γ : ℝ} {σ : Alg Prob Ξ}
    (hLip : ∀ F ∈ ℱ, ∃ K : NNReal, LipschitzWith K (π F))
    (hσ : MemPExp π ℱ m γ σ) (hReg : IsRegularAlg m γ ℱ σ)
    {F : Prob} (hF : F ∈ ℱ) (χ₀ : Ξ) :
    (fun t ↦ matchingAug π σ t F (iterateHistory (augmentedAlg π (matchingAug π σ)) F χ₀ t)) ∈
      ExpDecaySeq Ξ m γ := by
  rcases memPExp_iff.mp hσ with ⟨p, hcert⟩
  rcases certifiesPExp_iff.mp hcert with ⟨hγ, hp, hne, hbound⟩
  rcases hLip F hF with ⟨K, hK⟩
  let χ : ℕ → Ξ := iterates σ F χ₀
  have href : (fun t : ℕ ↦ p.eval (t : ℝ) * γ ^ t) ∈ ExpDecaySeq ℝ m γ := by
    refine mem_expDecaySeq_iff.mpr ⟨hγ, p, hp, fun t ↦ ?_⟩
    have hnonneg : 0 ≤ p.eval (t : ℝ) * γ ^ t :=
      mul_nonneg (PolyClass.eval_nonneg hp (Nat.cast_nonneg t)) (pow_nonneg hγ.1.le t)
    rw [Real.norm_of_nonneg hnonneg]
  have hC : 0 ≤ ((K : ℝ) + 1) * Metric.infDist χ₀ (fixedPointSet π F) :=
    mul_nonneg (by positivity) Metric.infDist_nonneg
  have hdisp : (fun t : ℕ ↦ π F (χ t) - χ t) ∈ ExpDecaySeq Ξ m γ := by
    refine mem_expDecaySeq_of_norm_le href hC fun t ↦ ?_
    have hnonneg : 0 ≤ p.eval (t : ℝ) * γ ^ t :=
      mul_nonneg (PolyClass.eval_nonneg hp (Nat.cast_nonneg t)) (pow_nonneg hγ.1.le t)
    rw [Real.norm_of_nonneg hnonneg]
    have hne_fp : (Function.fixedPoints (π F)).Nonempty := by
      rw [← fixedPointSet_def]
      exact hne F hF
    calc ‖π F (χ t) - χ t‖
        ≤ ((K : ℝ) + 1) * Metric.infDist (χ t) (Function.fixedPoints (π F)) :=
          norm_apply_sub_self_le_of_lipschitzWith hK hne_fp (χ t)
      _ = ((K : ℝ) + 1) * Metric.infDist (χ t) (fixedPointSet π F) := by
          rw [fixedPointSet_def]
      _ ≤ ((K : ℝ) + 1) * (p.eval (t : ℝ) * γ ^ t * Metric.infDist χ₀ (fixedPointSet π F)) :=
          mul_le_mul_of_nonneg_left (hbound F hF χ₀ t) (by positivity)
      _ = ((K : ℝ) + 1) * Metric.infDist χ₀ (fixedPointSet π F) * (p.eval (t : ℝ) * γ ^ t) := by
          ring
  have hupd : updateSeq σ F χ₀ ∈ ExpDecaySeq Ξ m γ := (isRegularAlg_iff.mp hReg) F hF χ₀
  have hsum := add_mem_expDecaySeq (neg_mem_expDecaySeq hdisp) hupd
  have heq : (fun t ↦ matchingAug π σ t F
        (iterateHistory (augmentedAlg π (matchingAug π σ)) F χ₀ t)) =
      -(fun t ↦ π F (χ t) - χ t) + updateSeq σ F χ₀ := by
    ext t
    rw [augmentedAlg_matchingAug, matchingAug_apply, iterateHistory_apply, Fin.val_last,
      ← iterates_succ σ F χ₀ t, Pi.add_apply, Pi.neg_apply, updateSeq_apply]
    change -π F (χ t) + χ (t + 1) = -(π F (χ t) - χ t) + (χ (t + 1) - χ t)
    abel
  rwa [heq]

/-- Existential representation of any regular target algorithm `σ` in `MemPExp π ℱ m γ σ` as an
exponentially decaying augmentation of a Lipschitz baseline `π`. -/
theorem exists_matching_aug_of_isRegularAlg {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {m : ℕ} {γ : ℝ} {σ : Alg Prob Ξ}
    (hLip : ∀ F ∈ ℱ, ∃ K : NNReal, LipschitzWith K (π F))
    (hσ : MemPExp π ℱ m γ σ) (hReg : IsRegularAlg m γ ℱ σ) :
    ∃ v : Alg Prob Ξ,
      (∀ (F : Prob) (ξ₀ : Ξ), iterates (augmentedAlg π v) F ξ₀ = iterates σ F ξ₀) ∧
      (∀ F ∈ ℱ, ∀ χ₀ : Ξ,
        (fun t ↦ v t F (iterateHistory (augmentedAlg π v) F χ₀ t)) ∈ ExpDecaySeq Ξ m γ) :=
  ⟨matchingAug π σ, iterates_augmentedAlg_matchingAug π σ,
    fun _ hF χ₀ ↦ matchingAug_mem_expDecaySeq hLip hσ hReg hF χ₀⟩

/-- Complete characterization of linearly convergent augmentations for a Lipschitz monotonically
linearly convergent baseline `π` (`MemExp π ℱ γ (ofBaseline π)`):
1. (**Completeness**): Every regular target algorithm `σ` in `MemPExp π ℱ m γ σ` is reproduced
   identically by `augmentedAlg π (matchingAug π σ)` with realized augmentation sequences in
   `ExpDecaySeq Ξ m γ` for all `F ∈ ℱ` and `χ₀ : Ξ`.
2. (**Trajectory-decay sufficiency**): Every causal augmentation `v` whose realized trajectory lies
   in `ExpDecaySeq Ξ m γ` produces fixed-point distances in `ExpDecaySeq ℝ (m + 1) γ`.
3. (**Uniform `MemPExpHat` sufficiency**): Every causal augmentation `v` scaled by initial
   fixed-point distance `Metric.infDist (hist 0) (fixedPointSet π F)` yields
   `MemPExpHat π ℱ γ (augmentedAlg π v)`. -/
theorem necessity_completeness {Prob Ξ : Type*} [SeminormedAddCommGroup Ξ]
    {π : Prob → Ξ → Ξ} {ℱ : Set Prob} {γ : ℝ}
    (hExp : MemExp π ℱ γ (ofBaseline π))
    (hLip : ∀ F ∈ ℱ, ∃ K : NNReal, LipschitzWith K (π F)) :
    (∀ (m : ℕ) (σ : Alg Prob Ξ), MemPExp π ℱ m γ σ → IsRegularAlg m γ ℱ σ →
      (∀ (F : Prob) (ξ₀ : Ξ),
        iterates (augmentedAlg π (matchingAug π σ)) F ξ₀ = iterates σ F ξ₀) ∧
      (∀ F ∈ ℱ, ∀ χ₀ : Ξ,
        (fun t ↦ matchingAug π σ t F
          (iterateHistory (augmentedAlg π (matchingAug π σ)) F χ₀ t)) ∈ ExpDecaySeq Ξ m γ)) ∧
    (∀ (m : ℕ) (v : Alg Prob Ξ), ∀ F ∈ ℱ, ∀ ξ₀ : Ξ,
      (fun t ↦ v t F (iterateHistory (augmentedAlg π v) F ξ₀ t)) ∈ ExpDecaySeq Ξ m γ →
      (fun t ↦ Metric.infDist (iterates (augmentedAlg π v) F ξ₀ t) (fixedPointSet π F)) ∈
        ExpDecaySeq ℝ (m + 1) γ) ∧
    (∀ (m : ℕ) (pv : Polynomial ℝ) (v : Alg Prob Ξ), pv ∈ PolyClass m →
      (∀ F ∈ ℱ, ∀ (t : ℕ) (hist : Fin (t + 1) → Ξ),
        ‖v t F hist‖ ≤ pv.eval (t : ℝ) * γ ^ t * Metric.infDist (hist 0) (fixedPointSet π F)) →
      MemPExpHat π ℱ γ (augmentedAlg π v)) :=
  ⟨fun _ σ hσ hReg ↦ ⟨iterates_augmentedAlg_matchingAug π σ,
      fun _ hF χ₀ ↦ matchingAug_mem_expDecaySeq hLip hσ hReg hF χ₀⟩,
    fun _ _ _ hF ξ₀ hv ↦ infDist_augmentedAlg_mem_expDecaySeq_of_memExp hExp hF ξ₀ hv,
    fun _ _ _ hpv hscale ↦ augmentedAlg_memPExpHat_of_memExp_of_scaled hExp hpv hscale⟩

/-- Concrete counterexample on `EuclideanSpace ℝ (Fin d)` (`0 < d`): for the quadratic objective
`F₀ x = (1 / 2) * ‖x‖ ^ 2`, contraction baseline `π _ x = (1 / 2) • x` (gradient descent with step
size `1 / 2` and unique fixed point `0`), and nonzero exponentially decaying open-loop sequence
`vSeq t = ((1 / 2) ^ t) • EuclideanSpace.single ⟨0, hd⟩ 1`:
1. `MemExp π {F₀} (1 / 2) (ofBaseline π)` holds,
2. `π F₀` is `(1 / 2)`-Lipschitz continuous,
3. `vSeq ∈ ExpDecaySeq (EuclideanSpace ℝ (Fin d)) 0 (1 / 2)`,
4. the fixed-point distance trajectory from `0` belongs to `ExpDecaySeq ℝ 1 (1 / 2)`,
5. yet `augmentedAlg π (constAug vSeq)` does **not** belong to `MemPExpHat π {F₀} (1 / 2)` because
   at `ξ₀ = 0 ∈ fixedPointSet π F₀` we have `Metric.infDist ξ₀ (fixedPointSet π F₀) = 0` while
   `Metric.infDist (ξ 1) (fixedPointSet π F₀) = 1`. -/
theorem counterexample_theorem2_unscaled_not_memPExpHat {d : ℕ} (hd : 0 < d) :
    let F₀ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let π : (EuclideanSpace ℝ (Fin d) → ℝ) →
        EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun _ x ↦ (1 / 2 : ℝ) • x
    let vSeq : ℕ → EuclideanSpace ℝ (Fin d) :=
      fun t ↦ ((1 / 2 : ℝ) ^ t) • EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)
    MemExp π {F₀} (1 / 2) (ofBaseline π) ∧
      LipschitzWith (Real.toNNReal (1 / 2)) (π F₀) ∧
      vSeq ∈ ExpDecaySeq (EuclideanSpace ℝ (Fin d)) 0 (1 / 2) ∧
      (fun t ↦ Metric.infDist (iterates (augmentedAlg π (constAug vSeq)) F₀ 0 t)
        (fixedPointSet π F₀)) ∈ ExpDecaySeq ℝ 1 (1 / 2) ∧
      ¬ MemPExpHat π {F₀} (1 / 2) (augmentedAlg π (constAug vSeq)) := by
  intro F₀ π vSeq
  have hfix : ∀ F : EuclideanSpace ℝ (Fin d) → ℝ,
      fixedPointSet π F = ({0} : Set (EuclideanSpace ℝ (Fin d))) := by
    intro F
    ext x
    rw [mem_fixedPointSet_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      have hsub : x - (1 / 2 : ℝ) • x = 0 := sub_eq_zero.mpr hx.symm
      have hhalf : (1 / 2 : ℝ) • x = 0 := by
        calc (1 / 2 : ℝ) • x = (1 - (1 / 2 : ℝ)) • x := by norm_num
          _ = (1 : ℝ) • x - (1 / 2 : ℝ) • x := sub_smul 1 (1 / 2 : ℝ) x
          _ = x - (1 / 2 : ℝ) • x := by rw [one_smul]
          _ = 0 := hsub
      rcases smul_eq_zero.mp hhalf with h0 | hx0
      · norm_num at h0
      · exact hx0
    · rintro rfl
      exact smul_zero (1 / 2 : ℝ)
  have hExp : MemExp π {F₀} (1 / 2) (ofBaseline π) := by
    refine (memExp_ofBaseline_iff π {F₀} (1 / 2)).mpr ⟨by norm_num, ?_, ?_⟩
    · intro F _
      rw [hfix F]
      exact Set.singleton_nonempty 0
    · intro F _ ξ
      rw [hfix F, Metric.infDist_singleton, Metric.infDist_singleton, dist_zero_right,
        dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hLip : LipschitzWith (Real.toNNReal (1 / 2)) (π F₀) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hcoe : ((Real.toNNReal (1 / 2) : NNReal) : ℝ) = 1 / 2 :=
      Real.coe_toNNReal (1 / 2) (by positivity)
    rw [hcoe, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by positivity)]
  have hvSeq : vSeq ∈ ExpDecaySeq (EuclideanSpace ℝ (Fin d)) 0 (1 / 2) := by
    refine mem_expDecaySeq_iff.mpr ⟨by norm_num, 1, one_mem_polyClass 0, fun t ↦ ?_⟩
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ t := pow_nonneg (by positivity) t
    simp only [vSeq, norm_smul, Real.norm_of_nonneg hpow, PiLp.norm_single, norm_one, mul_one,
      Polynomial.eval_one, one_mul, le_refl]
  have htraj : (fun t ↦ Metric.infDist (iterates (augmentedAlg π (constAug vSeq)) F₀ 0 t)
      (fixedPointSet π F₀)) ∈ ExpDecaySeq ℝ 1 (1 / 2) :=
    infDist_augmentedAlg_constAug_mem_expDecaySeq_of_memExp hExp hvSeq (Set.mem_singleton F₀) 0
  refine ⟨hExp, hLip, hvSeq, htraj, ?_⟩
  intro hHat
  rcases memPExpHat_iff.mp hHat with ⟨m, hP⟩
  rcases memPExp_iff.mp hP with ⟨p, hcert⟩
  rcases certifiesPExp_iff.mp hcert with ⟨_, _, _, hbound⟩
  have hb := hbound F₀ (Set.mem_singleton F₀) 0 1
  have hd0 : Metric.infDist (0 : EuclideanSpace ℝ (Fin d)) (fixedPointSet π F₀) = 0 := by
    rw [hfix F₀, Metric.infDist_singleton, dist_self]
  have hiter1 : iterates (augmentedAlg π (constAug vSeq)) F₀ 0 1 =
      EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ) := by
    rw [iterates_augmentedAlg_succ, iterates_zero, constAug_apply]
    simp [π, vSeq]
  have hd1 : Metric.infDist (iterates (augmentedAlg π (constAug vSeq)) F₀ 0 1)
      (fixedPointSet π F₀) = 1 := by
    rw [hiter1, hfix F₀, Metric.infDist_singleton, dist_zero_right, PiLp.norm_single, norm_one]
  rw [hd0, hd1, mul_zero] at hb
  linarith

/-! ### Neural `tanh` polynomial-exponential augmentation parameterization -/

/-- Coordinatewise hyperbolic tangent activation on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def vecTanh {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ Real.tanh (z.ofLp i))

/-- Unfolding equation for `vecTanh`. -/
theorem vecTanh_def {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    vecTanh z = WithLp.toLp 2 (fun i : Fin n ↦ Real.tanh (z.ofLp i)) := rfl

/-- Coordinate evaluation of `vecTanh`. -/
@[simp, grind =]
theorem vecTanh_apply {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (vecTanh z).ofLp i = Real.tanh (z.ofLp i) := rfl

/-- The Euclidean norm of `vecTanh z` on `EuclideanSpace ℝ (Fin n)` is bounded above by `√n`. -/
theorem norm_vecTanh_le {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) :
    ‖vecTanh z‖ ≤ Real.sqrt (n : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖vecTanh z i‖ ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have habs : ‖vecTanh z i‖ ≤ 1 := by
          change |Real.tanh (z.ofLp i)| ≤ 1
          exact (Real.abs_tanh_lt_one (z.ofLp i)).le
        exact pow_le_pow_left₀ (norm_nonneg _) habs 2
    _ = (n : ℝ) := by simp

/-- Neural polynomial-exponential augmentation rule
`v_t(F, hist) = ((∑_{s=0}^{mBar} α_s t^s) γBar^t) • vecTanh (D_t(F, hist))`. -/
noncomputable def neuralDecayAug {Prob : Type*} {n mBar : ℕ} (α : Fin (mBar + 1) → ℝ) (γBar : ℝ)
    (D : Alg Prob (EuclideanSpace ℝ (Fin n))) : Alg Prob (EuclideanSpace ℝ (Fin n)) :=
  fun t F hist ↦ ((∑ s : Fin (mBar + 1), α s * (t : ℝ) ^ (s : ℕ)) * γBar ^ t) •
    vecTanh (D t F hist)

/-- Unfolding equation for `neuralDecayAug`. -/
theorem neuralDecayAug_def {Prob : Type*} {n mBar : ℕ} (α : Fin (mBar + 1) → ℝ) (γBar : ℝ)
    (D : Alg Prob (EuclideanSpace ℝ (Fin n))) :
    neuralDecayAug α γBar D =
      fun (t : ℕ) F hist ↦ ((∑ s : Fin (mBar + 1), α s * (t : ℝ) ^ (s : ℕ)) * γBar ^ t) •
        vecTanh (D t F hist) := rfl

/-- Pointwise evaluation of `neuralDecayAug`. -/
@[simp, grind =]
theorem neuralDecayAug_apply {Prob : Type*} {n mBar : ℕ} (α : Fin (mBar + 1) → ℝ) (γBar : ℝ)
    (D : Alg Prob (EuclideanSpace ℝ (Fin n))) (t : ℕ) (F : Prob)
    (hist : Fin (t + 1) → EuclideanSpace ℝ (Fin n)) :
    neuralDecayAug α γBar D t F hist =
      ((∑ s : Fin (mBar + 1), α s * (t : ℝ) ^ (s : ℕ)) * γBar ^ t) •
        vecTanh (D t F hist) := rfl

/-- Polynomial evaluation commutes with finite sums. -/
private theorem eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) (x : ℝ) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.sum_insert ha, Polynomial.eval_add, ih, Finset.sum_insert ha]

/-- Any polynomial of the form `1 + ∑ s : Fin (m + 1), C (β s) * X ^ s` with nonnegative
coefficients `0 ≤ β s` belongs to `PolyClass m`. -/
private theorem one_add_sum_C_mul_X_pow_mem_polyClass {m : ℕ} {β : Fin (m + 1) → ℝ}
    (hβ : ∀ s : Fin (m + 1), 0 ≤ β s) :
    1 + ∑ s : Fin (m + 1), Polynomial.C (β s) * Polynomial.X ^ (s : ℕ) ∈ PolyClass m := by
  refine mem_polyClass_iff.mpr ⟨?_, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun s _ ↦ ?_)
    calc (Polynomial.C (β s) * Polynomial.X ^ (s : ℕ)).natDegree
        ≤ (Polynomial.X ^ (s : ℕ)).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ (s : ℕ) := Polynomial.natDegree_X_pow_le (s : ℕ)
      _ ≤ m := Nat.lt_succ_iff.mp s.2
  · intro x hx
    simp only [Polynomial.eval_add, Polynomial.eval_one, eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hsum : 0 ≤ ∑ s : Fin (m + 1), β s * x ^ (s : ℕ) :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (hβ s) (pow_nonneg hx (s : ℕ))
    linarith
  · intro x hx y _ hxy
    change (1 + ∑ s : Fin (m + 1), Polynomial.C (β s) * Polynomial.X ^ (s : ℕ)).eval x ≤
      (1 + ∑ s : Fin (m + 1), Polynomial.C (β s) * Polynomial.X ^ (s : ℕ)).eval y
    simp only [Polynomial.eval_add, Polynomial.eval_one, eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    refine add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy (s : ℕ)) (hβ s)
  · simp only [Polynomial.eval_add, Polynomial.eval_one, eval_finset_sum,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      mul_one]
    have hsum : 0 ≤ ∑ s : Fin (m + 1), β s := Finset.sum_nonneg fun s _ ↦ hβ s
    linarith

/-- By-design exponential decay of `neuralDecayAug`: for any rate `γBar ∈ (0, 1)`, any nonnegative
polynomial weights `∀ s, 0 ≤ α s`, any direction network `D`, any problem `F`, and any trajectory
of histories `histSeq`, the sequence `fun t ↦ neuralDecayAug α γBar D t F (histSeq t)` belongs to
`ExpDecaySeq (EuclideanSpace ℝ (Fin n)) mBar γBar`. -/
theorem neuralDecayAug_mem_expDecaySeq {Prob : Type*} {n mBar : ℕ}
    {α : Fin (mBar + 1) → ℝ} {γBar : ℝ} (hγBar : γBar ∈ Set.Ioo 0 1)
    (hα : ∀ s : Fin (mBar + 1), 0 ≤ α s) (D : Alg Prob (EuclideanSpace ℝ (Fin n)))
    (F : Prob) (histSeq : ∀ t : ℕ, Fin (t + 1) → EuclideanSpace ℝ (Fin n)) :
    (fun t ↦ neuralDecayAug α γBar D t F (histSeq t)) ∈
      ExpDecaySeq (EuclideanSpace ℝ (Fin n)) mBar γBar := by
  let β : Fin (mBar + 1) → ℝ := fun s ↦ Real.sqrt (n : ℝ) * α s
  have hβ : ∀ s : Fin (mBar + 1), 0 ≤ β s := fun s ↦ mul_nonneg (Real.sqrt_nonneg _) (hα s)
  let p : Polynomial ℝ := 1 + ∑ s : Fin (mBar + 1), Polynomial.C (β s) * Polynomial.X ^ (s : ℕ)
  refine mem_expDecaySeq_iff.mpr ⟨hγBar, p, one_add_sum_C_mul_X_pow_mem_polyClass hβ, fun t ↦ ?_⟩
  have hsum_nonneg : 0 ≤ ∑ s : Fin (mBar + 1), α s * (t : ℝ) ^ (s : ℕ) :=
    Finset.sum_nonneg fun s _ ↦ mul_nonneg (hα s) (pow_nonneg (Nat.cast_nonneg t) (s : ℕ))
  have hpow_nonneg : 0 ≤ γBar ^ t := pow_nonneg hγBar.1.le t
  have hscal_nonneg : 0 ≤ (∑ s : Fin (mBar + 1), α s * (t : ℝ) ^ (s : ℕ)) * γBar ^ t :=
    mul_nonneg hsum_nonneg hpow_nonneg
  calc ‖neuralDecayAug α γBar D t F (histSeq t)‖
      = ((∑ s : Fin (mBar + 1), α s * (t : ℝ) ^ (s : ℕ)) * γBar ^ t) *
          ‖vecTanh (D t F (histSeq t))‖ := by
        rw [neuralDecayAug_apply, norm_smul, Real.norm_of_nonneg hscal_nonneg]
    _ ≤ ((∑ s : Fin (mBar + 1), α s * (t : ℝ) ^ (s : ℕ)) * γBar ^ t) * Real.sqrt (n : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_vecTanh_le _) hscal_nonneg
    _ = (∑ s : Fin (mBar + 1), β s * (t : ℝ) ^ (s : ℕ)) * γBar ^ t := by
        have hdist : Real.sqrt (n : ℝ) * ∑ s : Fin (mBar + 1), α s * (t : ℝ) ^ (s : ℕ) =
            ∑ s : Fin (mBar + 1), β s * (t : ℝ) ^ (s : ℕ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun s _ ↦ by simp only [β, mul_assoc]
        calc ((∑ s : Fin (mBar + 1), α s * (t : ℝ) ^ (s : ℕ)) * γBar ^ t) * Real.sqrt (n : ℝ)
            = (Real.sqrt (n : ℝ) * ∑ s : Fin (mBar + 1), α s * (t : ℝ) ^ (s : ℕ)) *
                γBar ^ t := by
              ring
          _ = (∑ s : Fin (mBar + 1), β s * (t : ℝ) ^ (s : ℕ)) * γBar ^ t := by rw [hdist]
    _ ≤ (1 + ∑ s : Fin (mBar + 1), β s * (t : ℝ) ^ (s : ℕ)) * γBar ^ t :=
        mul_le_mul_of_nonneg_right (by linarith) hpow_nonneg
    _ = p.eval (t : ℝ) * γBar ^ t := by
        simp only [p, Polynomial.eval_add, Polynomial.eval_one, eval_finset_sum,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Closed-loop convergence guarantee for `neuralDecayAug`: when `MemExp π ℱ γBar (ofBaseline π)`
holds and `∀ s, 0 ≤ α s`, augmenting `π` with `neuralDecayAug α γBar D` guarantees that the
fixed-point distance trajectory belongs to `ExpDecaySeq ℝ (mBar + 1) γBar` for every `F ∈ ℱ`,
every initial condition `ξ₀`, and every direction network `D`. -/
theorem infDist_augmentedAlg_neuralDecayAug_mem_expDecaySeq {Prob : Type*} {n mBar : ℕ}
    {π : Prob → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {ℱ : Set Prob}
    {α : Fin (mBar + 1) → ℝ} {γBar : ℝ} (hExp : MemExp π ℱ γBar (ofBaseline π))
    (hα : ∀ s : Fin (mBar + 1), 0 ≤ α s) (D : Alg Prob (EuclideanSpace ℝ (Fin n)))
    {F : Prob} (hF : F ∈ ℱ) (ξ₀ : EuclideanSpace ℝ (Fin n)) :
    (fun t ↦ Metric.infDist
      (iterates (augmentedAlg π (neuralDecayAug α γBar D)) F ξ₀ t) (fixedPointSet π F)) ∈
      ExpDecaySeq ℝ (mBar + 1) γBar := by
  have hγBar : γBar ∈ Set.Ioo 0 1 := ((memExp_ofBaseline_iff π ℱ γBar).mp hExp).1
  exact infDist_augmentedAlg_mem_expDecaySeq_of_memExp hExp hF ξ₀
    (neuralDecayAug_mem_expDecaySeq hγBar hα D F
      (iterateHistory (augmentedAlg π (neuralDecayAug α γBar D)) F ξ₀))

end Papers.arxiv_2508_00775
