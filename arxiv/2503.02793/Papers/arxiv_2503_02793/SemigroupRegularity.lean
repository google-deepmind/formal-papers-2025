module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Salez, Pierre Youssef, "Intrinsic
   regularity in the discrete log-Sobolev inequality", arXiv:2503.02793v1,
   https://arxiv.org/abs/2503.02793v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02793.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Semigroup Regularity, Approximate Chain Rule, and Discrete Curvatures

Semigroup regularity estimates, reversible Dirichlet-form bounds, the Pedrotti–Salez approximate
chain rule, and the Bakry–Émery and Ollivier–Ricci curvature theories for finite-state Markov
chains under standard Lean axioms, formalizing the analytical ingredients of Justin Salez and
Pierre Youssef, *Intrinsic regularity in the discrete log-Sobolev inequality* (`arXiv:2503.02793`):

1. **Semigroup log-Lipschitz regularity**: uniform step-iterate ratio bound
   $T^n f(x) \le d e^{\mathrm{Lip}(\log f)} T^n f(y)$ across positive transitions and its Poisson
   continuation $\mathrm{Lip}(\log P_t f) \le \mathrm{Lip}(\log f) + \log d$.
2. **Upper bound on the Dirichlet form**: reversible polarization identity
   $\mathcal{E}(f^2, g) = 2 \mathbf{E}_\pi[f \Gamma(f, g)]$ and Cauchy–Schwarz estimate
   $\mathcal{E}(f^2, g) \le 2 \sqrt{\mathcal{E}(f)\,\mathbf{E}_\pi[f^2 \Gamma g]}$.
3. **Pedrotti–Salez approximate chain rule**: pointwise logarithmic convexity bound and reversible
   integrated estimate $\mathbf{E}_\pi[f \Gamma \log f] \le
   (1 + \mathrm{Lip}(\log f))\,\mathcal{E}(f, \log f)$.
4. **Bakry–Émery curvature and entropy dissipation**: sub-commutation predicate
   $\Gamma(P_t f) \le e^{-2\kappa t} P_t(\Gamma f)$ and supremum curvature $\kappa(T)$, universal
   lower bound $\kappa(T) \ge -1$, ergodic convergence $P_t f \to \mathbf{E}_\pi[f]$ and
   $\mathrm{Ent}_\pi(P_t f) \to 0$, positive-curvature Poincaré inequality
   $\mathrm{Var}_\pi(f) \le \frac{1}{\kappa}\mathcal{E}(f)$, attainment $\kappa(T) \in [-1, 2]$ on
   nontrivial state spaces, entropy dissipation derivative
   $\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Ent}_\pi(P_t f) = -\mathcal{E}(P_t f, \log P_t f)$,
   exponential decay of $\mathcal{E}(P_t f, \log P_t f)$, and the integrated entropy-energy bound
   $\mathrm{Ent}_\pi(f) \le
   \frac{2}{\kappa}(1 + \log d + \mathrm{Lip}(\log f))\mathcal{E}(\sqrt{f})$.
5. **Ollivier–Ricci curvature**: Lipschitz contraction predicate
   $\mathrm{Lip}(P_t f) \le e^{-\tilde{\kappa} t} \mathrm{Lip}(f)$ and supremum curvature
   $\tilde{\kappa}(T)$, universal lower bound $\tilde{\kappa}(T) \ge -2$, attainment
   $\tilde{\kappa}(T) \in [-2, 2]$ on nontrivial irreducible state spaces, and rank-one positive
   curvature witnesses.

## Main declarations

* `Papers.arxiv_2503_02793.stepIter_le_sparsityParam_mul_exp_lipConst`,
  `Papers.arxiv_2503_02793.semigroup_le_sparsityParam_mul_exp_lipConst`,
  `Papers.arxiv_2503_02793.lipConst_log_semigroup_le`.
* `Papers.arxiv_2503_02793.dirichletForm_sq_eq_two_mul_expectation`,
  `Papers.arxiv_2503_02793.dirichletForm_sq_le_of_nonneg`,
  `Papers.arxiv_2503_02793.dirichletForm_sq_le`.
* `Papers.arxiv_2503_02793.add_mul_sq_log_sub_le`,
  `Papers.arxiv_2503_02793.expectation_mul_carreDuChamp_log_le_of_nonneg`,
  `Papers.arxiv_2503_02793.expectation_mul_carreDuChamp_log_le`.
* `Papers.arxiv_2503_02793.HasBakryEmeryCurvature`,
  `Papers.arxiv_2503_02793.bakryEmeryCurvature`,
  `Papers.arxiv_2503_02793.hasBakryEmeryCurvature_neg_one`,
  `Papers.arxiv_2503_02793.tendsto_semigroup_expectation`,
  `Papers.arxiv_2503_02793.tendsto_entropy_semigroup_zero`,
  `Papers.arxiv_2503_02793.l2Var_le_inv_mul_dirichletEnergy_of_hasBakryEmeryCurvature`,
  `Papers.arxiv_2503_02793.isGreatest_bakryEmeryCurvature`,
  `Papers.arxiv_2503_02793.hasDerivAt_entropy_semigroup`,
  `Papers.arxiv_2503_02793.dirichletForm_semigroup_log_le`,
  `Papers.arxiv_2503_02793.entropy_le_of_hasBakryEmeryCurvature`.
* `Papers.arxiv_2503_02793.HasOllivierRicciCurvature`,
  `Papers.arxiv_2503_02793.ollivierRicciCurvature`,
  `Papers.arxiv_2503_02793.lipConst_stepIter_le`,
  `Papers.arxiv_2503_02793.hasOllivierRicciCurvature_neg_two`,
  `Papers.arxiv_2503_02793.isGreatest_ollivierRicciCurvature`,
  `Papers.arxiv_2503_02793.hasBakryEmeryCurvature_rankOne_half`,
  `Papers.arxiv_2503_02793.hasOllivierRicciCurvature_rankOne_one`.

## Source correspondence

* `main.tex`, Section 1 (lines 123–162): Bakry–Émery curvature
  (equation (9)), rank-one chain remark, and Ollivier–Ricci curvature
  (equation (11)).
* `main.tex`, Section 2.3 (lines 263–344): Lemma 3, Lemma 4, Lemma 5,
  entropy dissipation bounds (lines 320–338), and Bakry–Émery Poincaré inequality (line 343).
-/

public section

open scoped BigOperators ENNReal Matrix NNReal Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2503_02793

/-! ### 1. Semigroup log-Lipschitz regularity -/

section SemigroupLogRegularity

private lemma mul_le_mul_exp_lipConst_of_nonneg {X : Type*} [Finite X] {T : Matrix X X ℝ}
    (hT_nn : ∀ x y, 0 ≤ T x y) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) (z w : X) :
    T z w * f w ≤ T z w * (Real.exp (lipConst T (fun u ↦ Real.log (f u))) * f z) := by
  by_cases hzw : 0 < T z w
  · have hlog : Real.log (f w) - Real.log (f z) ≤ lipConst T (fun u ↦ Real.log (f u)) := by
      have habs := abs_sub_le_lipConst (fun u ↦ Real.log (f u)) hzw
      rw [abs_sub_comm] at habs; exact (le_abs_self _).trans habs
    have hfw : f w ≤ Real.exp (lipConst T (fun u ↦ Real.log (f u))) * f z := by
      rw [← Real.exp_log (hf_pos w), ← Real.exp_log (hf_pos z), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    exact mul_le_mul_of_nonneg_left hfw (hT_nn z w)
  · rw [le_antisymm (not_lt.mp hzw) (hT_nn z w), zero_mul, zero_mul]

variable {X : Type*} [Fintype X]

private lemma stepIter_succ_le_exp_lipConst {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) (n : ℕ) (x : X) :
    stepIter T (n + 1) f x ≤
      Real.exp (lipConst T (fun z ↦ Real.log (f z))) * stepIter T n f x := by
  set ℓ := lipConst T (fun z ↦ Real.log (f z))
  have hone (z : X) : ∑ w : X, T z w * f w ≤ (Real.exp ℓ • f) z := by
    calc ∑ w : X, T z w * f w
        ≤ ∑ w : X, T z w * (Real.exp ℓ * f z) :=
          Finset.sum_le_sum fun w _ ↦ mul_le_mul_exp_lipConst_of_nonneg hT.nonneg hf_pos z w
      _ = (Real.exp ℓ • f) z := by
          rw [← Finset.sum_mul, hT.row_sum z, one_mul, Pi.smul_apply, smul_eq_mul]
  rw [stepIter_succ]
  calc stepIter T n (fun z ↦ ∑ y : X, T z y * f y) x
      ≤ stepIter T n (Real.exp ℓ • f) x := stepIter_mono hT.nonneg n hone x
    _ = Real.exp ℓ * stepIter T n f x := by rw [stepIter_smul, Pi.smul_apply, smul_eq_mul]

/-- Uniform discrete-time ratio bound across a positive transition:
$T^n f(x) \le d e^{\mathrm{Lip}_T(\log f)} T^n f(y)$ for all $n \in \mathbb{N}$ whenever
$T(x, y) > 0$ and $f > 0$. -/
theorem stepIter_le_sparsityParam_mul_exp_lipConst
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) {x y : X} (hxy : 0 < T x y) (n : ℕ) :
    stepIter T n f x ≤
      sparsityParam T * Real.exp (lipConst T (fun z ↦ Real.log (f z))) * stepIter T n f y := by
  set ℓ := lipConst T (fun z ↦ Real.log (f z))
  have : Nonempty X := ⟨x⟩
  have hd1 : 1 ≤ sparsityParam T := one_le_sparsityParam hT
  have hd_pos : 0 < sparsityParam T := zero_lt_one.trans_le hd1
  have hyx : 0 < T y x := hasSymmetricSupport_of_reversible hT hIrr hπ hrev x y hxy
  cases n with
  | zero =>
    simp only [stepIter_zero]
    have hlog : Real.log (f x) - Real.log (f y) ≤ ℓ :=
      (le_abs_self _).trans (abs_sub_le_lipConst (fun z ↦ Real.log (f z)) hxy)
    have hfx : f x ≤ Real.exp ℓ * f y := by
      rw [← Real.exp_log (hf_pos x), ← Real.exp_log (hf_pos y), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc f x ≤ 1 * (Real.exp ℓ * f y) := by rw [one_mul]; exact hfx
      _ ≤ sparsityParam T * (Real.exp ℓ * f y) :=
          mul_le_mul_of_nonneg_right hd1 (mul_nonneg (Real.exp_nonneg _) (hf_pos y).le)
      _ = sparsityParam T * Real.exp ℓ * f y := by ring
  | succ k =>
    have hupper := stepIter_succ_le_exp_lipConst hT hf_pos k x
    have hk_nn := stepIter_nonneg hT.nonneg k (fun z ↦ (hf_pos z).le)
    have hlower : (sparsityParam T)⁻¹ * stepIter T k f x ≤ stepIter T (k + 1) f y := by
      rw [stepIter_succ']
      calc (sparsityParam T)⁻¹ * stepIter T k f x
          ≤ T y x * stepIter T k f x :=
            mul_le_mul_of_nonneg_right (inv_sparsityParam_le_of_pos hyx) (hk_nn x)
        _ ≤ ∑ z : X, T y z * stepIter T k f z :=
            Finset.single_le_sum (fun z _ ↦ mul_nonneg (hT.nonneg y z) (hk_nn z)) (mem_univ x)
    have hk_le : stepIter T k f x ≤ sparsityParam T * stepIter T (k + 1) f y := by
      have hmul := mul_le_mul_of_nonneg_left hlower hd_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hd_pos.ne', one_mul] at hmul
    calc stepIter T (k + 1) f x
        ≤ Real.exp ℓ * stepIter T k f x := hupper
      _ ≤ Real.exp ℓ * (sparsityParam T * stepIter T (k + 1) f y) :=
          mul_le_mul_of_nonneg_left hk_le (Real.exp_nonneg _)
      _ = sparsityParam T * Real.exp ℓ * stepIter T (k + 1) f y := by ring

/-- Continuous-time ratio bound across a positive transition:
$P_t f(x) \le d e^{\mathrm{Lip}_T(\log f)} P_t f(y)$ for all $t \ge 0$ whenever $T(x, y) > 0$ and
$f > 0$. -/
theorem semigroup_le_sparsityParam_mul_exp_lipConst
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) {x y : X} (hxy : 0 < T x y) {t : ℝ} (ht : 0 ≤ t) :
    semigroup T t f x ≤
      sparsityParam T * Real.exp (lipConst T (fun z ↦ Real.log (f z))) * semigroup T t f y := by
  set C := sparsityParam T * Real.exp (lipConst T (fun z ↦ Real.log (f z)))
  rw [semigroup_apply, semigroup_apply, mul_left_comm C (Real.exp (-t))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
  exact hasSum_le (fun n ↦ by
    calc (t ^ n / (n.factorial : ℝ)) * stepIter T n f x
        ≤ (t ^ n / (n.factorial : ℝ)) * (C * stepIter T n f y) :=
          mul_le_mul_of_nonneg_left
            (stepIter_le_sparsityParam_mul_exp_lipConst hT hIrr hπ hrev hf_pos hxy n)
            (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _))
      _ = C * ((t ^ n / (n.factorial : ℝ)) * stepIter T n f y) := by ring)
    (summable_semigroup_series T t f x).hasSum
    ((summable_semigroup_series T t f y).hasSum.mul_left C)

/-- Uniform log-Lipschitz regularity along the continuous-time Markov semigroup:
$\mathrm{Lip}_T(\log P_t f) \le \mathrm{Lip}_T(\log f) + \log d$ for every strictly positive
observable $f$ and every $t \ge 0$. -/
theorem lipConst_log_semigroup_le
    {T : Matrix X X ℝ} (hT : ProbabilityTheory.IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : ProbabilityTheory.IsProbDist π)
    (hrev : ProbabilityTheory.IsReversibleMeasure T π) {f : X → ℝ}
    (hf_pos : ∀ x, 0 < f x) {t : ℝ} (ht : 0 ≤ t) :
    lipConst T (fun x ↦ Real.log (semigroup T t f x)) ≤
      lipConst T (fun x ↦ Real.log (f x)) + Real.log (sparsityParam T) := by
  set ℓ := lipConst T (fun x ↦ Real.log (f x))
  have : Nonempty X := hπ.nonempty
  have hd1 : 1 ≤ sparsityParam T := one_le_sparsityParam hT
  have hd_pos : 0 < sparsityParam T := zero_lt_one.trans_le hd1
  have hsym : T.HasSymmetricSupport := hasSymmetricSupport_of_reversible hT hIrr hπ hrev
  rw [lipConst_le_iff (add_nonneg (lipConst_nonneg T _) (Real.log_nonneg hd1))]
  intro x y hxy
  have hpos_x : 0 < semigroup T t f x := semigroup_pos_of_pos hT.nonneg ht hf_pos x
  have hpos_y : 0 < semigroup T t f y := semigroup_pos_of_pos hT.nonneg ht hf_pos y
  have hlog1 := Real.log_le_log hpos_x
    (semigroup_le_sparsityParam_mul_exp_lipConst hT hIrr hπ hrev hf_pos hxy ht)
  have hlog2 := Real.log_le_log hpos_y
    (semigroup_le_sparsityParam_mul_exp_lipConst hT hIrr hπ hrev hf_pos (hsym x y hxy) ht)
  rw [Real.log_mul (mul_pos hd_pos (Real.exp_pos ℓ)).ne' hpos_y.ne',
    Real.log_mul hd_pos.ne' (Real.exp_pos ℓ).ne', Real.log_exp] at hlog1
  rw [Real.log_mul (mul_pos hd_pos (Real.exp_pos ℓ)).ne' hpos_x.ne',
    Real.log_mul hd_pos.ne' (Real.exp_pos ℓ).ne', Real.log_exp] at hlog2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end SemigroupLogRegularity

/-! ### 2. Reversible upper bound on the Dirichlet form -/

section DirichletUpperBound
variable {X : Type*} [Fintype X]

/-- Under detailed balance, $\mathcal{E}(f^2, g) = 2 \mathbf{E}_\pi[f\,\Gamma(f, g)]$. -/
theorem dirichletForm_sq_eq_two_mul_expectation
    {T : Matrix X X ℝ} {π : X → ℝ} (hrev : IsReversibleMeasure T π) (f g : X → ℝ) :
    dirichletForm T π (fun x ↦ f x ^ 2) g =
      2 * expectation π (fun x ↦ f x * carreDuChampBilin T f g x) := by
  have hswap : ∑ x : X, ∑ y : X, π x * T x y * f y * (f y - f x) * (g y - g x) =
      ∑ x : X, ∑ y : X, π x * T x y * f x * (f y - f x) * (g y - g x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    calc π y * T y x * f x * (f x - f y) * (g x - g y)
        = (π y * T y x) * f x * (f x - f y) * (g x - g y) := by ring
      _ = (π x * T x y) * f x * (f x - f y) * (g x - g y) := by rw [hrev y x]
      _ = π x * T x y * f x * (f y - f x) * (g y - g x) := by ring
  have hlhs : dirichletForm T π (fun x ↦ f x ^ 2) g =
      (1 / 2 : ℝ) * ((∑ x : X, ∑ y : X, π x * T x y * f x * (f y - f x) * (g y - g x)) +
        ∑ x : X, ∑ y : X, π x * T x y * f y * (f y - f x) * (g y - g x)) := by
    rw [dirichletForm_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← mul_assoc, mul_comm (π x) (1 / 2 : ℝ), mul_assoc]
    refine congrArg _ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hrhs : 2 * expectation π (fun x ↦ f x * carreDuChampBilin T f g x) =
      ∑ x : X, ∑ y : X, π x * T x y * f x * (f y - f x) * (g y - g x) := by
    rw [expectation_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [carreDuChampBilin_apply]
    calc 2 * (π x * (f x * (1 / 2 * ∑ y : X, T x y * (f y - f x) * (g y - g x))))
        = π x * f x * ∑ y : X, T x y * (f y - f x) * (g y - g x) := by ring
      _ = ∑ y : X, π x * T x y * f x * (f y - f x) * (g y - g x) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hswap, hrhs]; ring

/-- Cauchy–Schwarz upper bound $\mathcal{E}(f^2, g) \le
2 \sqrt{\mathcal{E}(f)\,\mathbf{E}_\pi[f^2 \Gamma g]}$ under entrywise nonnegative $T$, $\pi$,
and detailed balance. -/
theorem dirichletForm_sq_le_of_nonneg
    {T : Matrix X X ℝ} (hT_nn : ∀ x y, 0 ≤ T x y) {π : X → ℝ} (hπ_nn : ∀ x, 0 ≤ π x)
    (hrev : IsReversibleMeasure T π) (f g : X → ℝ) :
    dirichletForm T π (fun x ↦ f x ^ 2) g ≤
      2 * Real.sqrt (dirichletEnergy T π f *
        expectation π (fun x ↦ f x ^ 2 * carreDuChamp T g x)) := by
  rw [dirichletForm_sq_eq_two_mul_expectation hrev]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  have hpt : ∀ x : X, f x * carreDuChampBilin T f g x ≤
      Real.sqrt (carreDuChamp T f x) * (|f x| * Real.sqrt (carreDuChamp T g x)) := fun x ↦ by
    calc f x * carreDuChampBilin T f g x
        ≤ |f x * carreDuChampBilin T f g x| := le_abs_self _
      _ = |f x| * |carreDuChampBilin T f g x| := abs_mul _ _
      _ ≤ |f x| * Real.sqrt (carreDuChamp T f x * carreDuChamp T g x) :=
          mul_le_mul_of_nonneg_left (abs_carreDuChampBilin_le_sqrt (hT_nn x) f g) (abs_nonneg _)
      _ = Real.sqrt (carreDuChamp T f x) * (|f x| * Real.sqrt (carreDuChamp T g x)) := by
          rw [Real.sqrt_mul (carreDuChamp_nonneg (hT_nn x) f)]; ring
  calc expectation π (fun x ↦ f x * carreDuChampBilin T f g x)
      ≤ expectation π
          (fun x ↦ Real.sqrt (carreDuChamp T f x) * (|f x| * Real.sqrt (carreDuChamp T g x))) :=
        expectation_mono hπ_nn hpt
    _ ≤ Real.sqrt (expectation π (fun x ↦ Real.sqrt (carreDuChamp T f x) ^ 2) *
          expectation π (fun x ↦ (|f x| * Real.sqrt (carreDuChamp T g x)) ^ 2)) :=
        expectation_mul_le_sqrt hπ_nn _ _
    _ = Real.sqrt (dirichletEnergy T π f *
          expectation π (fun x ↦ f x ^ 2 * carreDuChamp T g x)) := by
        congr 1
        have h1 : (fun x ↦ Real.sqrt (carreDuChamp T f x) ^ 2) = carreDuChamp T f :=
          funext fun x ↦ Real.sq_sqrt (carreDuChamp_nonneg (hT_nn x) f)
        have h2 : (fun x ↦ (|f x| * Real.sqrt (carreDuChamp T g x)) ^ 2) =
            fun x ↦ f x ^ 2 * carreDuChamp T g x :=
          funext fun x ↦ by rw [mul_pow, sq_abs, Real.sq_sqrt (carreDuChamp_nonneg (hT_nn x) g)]
        rw [h1, h2, dirichletEnergy_apply]

/-- Reversible Cauchy–Schwarz upper bound $\mathcal{E}(f^2, g) \le
2 \sqrt{\mathcal{E}(f)\,\mathbf{E}_\pi[f^2 \Gamma g]}$ for a reversible Markov chain. -/
theorem dirichletForm_sq_le
    {T : Matrix X X ℝ} (hT : ProbabilityTheory.IsStochasticMatrix T)
    {π : X → ℝ} (hπ : ProbabilityTheory.IsProbDist π)
    (hrev : ProbabilityTheory.IsReversibleMeasure T π) (f g : X → ℝ) :
    dirichletForm T π (fun x ↦ f x ^ 2) g ≤
      2 * Real.sqrt (dirichletEnergy T π f *
        expectation π (fun x ↦ f x ^ 2 * carreDuChamp T g x)) :=
  dirichletForm_sq_le_of_nonneg hT.nonneg hπ.nonneg hrev f g

end DirichletUpperBound

/-! ### 3. Pedrotti–Salez approximate chain rule -/

section ApproximateChainRule
variable {X : Type*} [Fintype X]

/-- Pointwise scalar inequality underlying the Pedrotti–Salez approximate chain rule:
for $a, b > 0$ with $|\log b - \log a| \le L$,
$(a + b)(\log b - \log a)^2 \le 2(1 + L)(b - a)(\log b - \log a)$. -/
theorem add_mul_sq_log_sub_le {a b L : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : |Real.log b - Real.log a| ≤ L) :
    (a + b) * (Real.log b - Real.log a) ^ 2 ≤
      2 * (1 + L) * (b - a) * (Real.log b - Real.log a) := by
  have haux (u v : ℝ) (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v)
      (huvL : Real.log v - Real.log u ≤ L) :
      (u + v) * (Real.log v - Real.log u) ^ 2 ≤
        2 * (1 + L) * (v - u) * (Real.log v - Real.log u) := by
    set r := Real.log v - Real.log u
    have hr_nn : 0 ≤ r := sub_nonneg.mpr (Real.log_le_log hu huv)
    have hv_eq : v = u * Real.exp r := by
      dsimp only [r]; rw [Real.exp_sub, Real.exp_log hv, Real.exp_log hu, mul_div_cancel₀ _ hu.ne']
    have hexp : 1 + r ≤ Real.exp r := by linarith [Real.add_one_le_exp r]
    have hstep1 : r * (1 + Real.exp r) ≤ 2 * (1 + r) * (Real.exp r - 1) := by
      have hmul := mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ 2 + r)
      nlinarith [sq_nonneg r]
    have hstep2 : 2 * (1 + r) * (Real.exp r - 1) ≤ 2 * (1 + L) * (Real.exp r - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hmul_ur := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (mul_nonneg hu.le hr_nn)
    rw [hv_eq]
    linarith [show (u + u * Real.exp r) * r ^ 2 = u * r * (r * (1 + Real.exp r)) by ring,
      show 2 * (1 + L) * (u * Real.exp r - u) * r = u * r * (2 * (1 + L) * (Real.exp r - 1)) by
        ring]
  rcases le_total a b with hab | hba
  · exact haux a b ha hb hab ((le_abs_self _).trans hL)
  · rw [abs_sub_comm] at hL
    linarith [haux b a hb ha hba ((le_abs_self _).trans hL),
      show (a + b) * (Real.log b - Real.log a) ^ 2 = (b + a) * (Real.log a - Real.log b) ^ 2 by
        ring,
      show 2 * (1 + L) * (b - a) * (Real.log b - Real.log a) =
        2 * (1 + L) * (a - b) * (Real.log a - Real.log b) by ring]

/-- Minimal-hypothesis Pedrotti–Salez approximate chain rule under entrywise nonnegative $T$, $\pi$,
and detailed balance. -/
theorem expectation_mul_carreDuChamp_log_le_of_nonneg
    {T : Matrix X X ℝ} (hT_nn : ∀ x y, 0 ≤ T x y) {π : X → ℝ} (hπ_nn : ∀ x, 0 ≤ π x)
    (hrev : IsReversibleMeasure T π) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) :
    expectation π (fun x ↦ f x * carreDuChamp T (fun y ↦ Real.log (f y)) x) ≤
      (1 + lipConst T (fun x ↦ Real.log (f x))) *
        dirichletForm T π f (fun x ↦ Real.log (f x)) := by
  set g : X → ℝ := fun y ↦ Real.log (f y)
  set L : ℝ := lipConst T g
  have hswap : ∑ x : X, ∑ y : X, π x * T x y * f y * (g y - g x) ^ 2 =
      ∑ x : X, ∑ y : X, π x * T x y * f x * (g y - g x) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    calc π y * T y x * f x * (g x - g y) ^ 2
        = (π y * T y x) * f x * (g x - g y) ^ 2 := by ring
      _ = (π x * T x y) * f x * (g x - g y) ^ 2 := by rw [hrev y x]
      _ = π x * T x y * f x * (g y - g x) ^ 2 := by ring
  have hlhs : expectation π (fun x ↦ f x * carreDuChamp T g x) =
      (1 / 4 : ℝ) * ∑ x : X, ∑ y : X, π x * T x y * (f x + f y) * (g y - g x) ^ 2 := by
    have hexp : expectation π (fun x ↦ f x * carreDuChamp T g x) =
        (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, π x * T x y * f x * (g y - g x) ^ 2 := by
      rw [expectation_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [carreDuChamp_apply]
      calc π x * (f x * (1 / 2 * ∑ y : X, T x y * (g y - g x) ^ 2))
          = (1 / 2 : ℝ) * ((π x * f x) * ∑ y : X, T x y * (g y - g x) ^ 2) := by ring
        _ = (1 / 2 : ℝ) * ∑ y : X, π x * T x y * f x * (g y - g x) ^ 2 := by
            refine congrArg _ ?_; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hsum : ∑ x : X, ∑ y : X, π x * T x y * (f x + f y) * (g y - g x) ^ 2 =
        (∑ x : X, ∑ y : X, π x * T x y * f x * (g y - g x) ^ 2) +
          ∑ x : X, ∑ y : X, π x * T x y * f y * (g y - g x) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, hsum, hswap]; ring
  have hrhs : (1 + L) * dirichletForm T π f g =
      (1 / 4 : ℝ) * ∑ x : X, ∑ y : X, π x * T x y * (2 * (1 + L) * (f y - f x) * (g y - g x)) := by
    rw [dirichletForm_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc (1 + L) * (π x * (1 / 2 * ∑ y : X, T x y * (f y - f x) * (g y - g x)))
        = (1 / 4 : ℝ) * ((2 * (1 + L) * π x) * ∑ y : X, T x y * (f y - f x) * (g y - g x)) := by
          ring
      _ = (1 / 4 : ℝ) * ∑ y : X, π x * T x y * (2 * (1 + L) * (f y - f x) * (g y - g x)) := by
          refine congrArg ((1 / 4 : ℝ) * ·) ?_; rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, hrhs]
  refine mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_) (by norm_num)
  by_cases hxy : 0 < T x y
  · have hlip : |g y - g x| ≤ L := by rw [abs_sub_comm]; exact abs_sub_le_lipConst g hxy
    have hpt := add_mul_sq_log_sub_le (hf_pos x) (hf_pos y) hlip
    calc π x * T x y * (f x + f y) * (g y - g x) ^ 2
        = (π x * T x y) * ((f x + f y) * (g y - g x) ^ 2) := by ring
      _ ≤ (π x * T x y) * (2 * (1 + L) * (f y - f x) * (g y - g x)) :=
          mul_le_mul_of_nonneg_left hpt (mul_nonneg (hπ_nn x) (hT_nn x y))
  · rw [le_antisymm (not_lt.mp hxy) (hT_nn x y)]; simp

/-- Pedrotti–Salez discrete approximate chain rule:
$\mathbf{E}_\pi[f\,\Gamma \log f] \le (1 + \mathrm{Lip}_T(\log f))\,\mathcal{E}(f, \log f)$ for
every strictly positive observable $f$ on a reversible Markov chain. -/
theorem expectation_mul_carreDuChamp_log_le
    {T : Matrix X X ℝ} (hT : ProbabilityTheory.IsStochasticMatrix T)
    {π : X → ℝ} (hπ : ProbabilityTheory.IsProbDist π)
    (hrev : ProbabilityTheory.IsReversibleMeasure T π) {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) :
    expectation π (fun x ↦ f x * carreDuChamp T (fun y ↦ Real.log (f y)) x) ≤
      (1 + lipConst T (fun x ↦ Real.log (f x))) *
        dirichletForm T π f (fun x ↦ Real.log (f x)) :=
  expectation_mul_carreDuChamp_log_le_of_nonneg hT.nonneg hπ.nonneg hrev hf_pos

end ApproximateChainRule

/-! ### 4. Bakry–Émery curvature, ergodic convergence, and entropy dissipation -/

section BakryEmeryAndEntropy
variable {X : Type*} [Fintype X]

/-- Sub-commutation predicate $\Gamma(P_t f)(x) \le e^{-2\kappa t} (P_t \Gamma f)(x)$ for all
$t \ge 0$, $f : X \to \mathbb{R}$, and $x \in X$. -/
@[expose, nolint defsWithUnderscore]
def HasBakryEmeryCurvature (T : Matrix X X ℝ) (κ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ f : X → ℝ, ∀ x : X,
    carreDuChamp T (semigroup T t f) x ≤ Real.exp (-2 * κ * t) * semigroup T t (carreDuChamp T f) x

lemma hasBakryEmeryCurvature_def (T : Matrix X X ℝ) (κ : ℝ) :
    HasBakryEmeryCurvature T κ = ∀ t : ℝ, 0 ≤ t → ∀ f : X → ℝ, ∀ x : X,
      carreDuChamp T (semigroup T t f) x ≤
        Real.exp (-2 * κ * t) * semigroup T t (carreDuChamp T f) x := rfl

@[simp, grind =] lemma hasBakryEmeryCurvature_iff (T : Matrix X X ℝ) (κ : ℝ) :
    HasBakryEmeryCurvature T κ ↔ ∀ t : ℝ, 0 ≤ t → ∀ f : X → ℝ, ∀ x : X,
      carreDuChamp T (semigroup T t f) x ≤
        Real.exp (-2 * κ * t) * semigroup T t (carreDuChamp T f) x := Iff.rfl

/-- Downward monotonicity in the curvature parameter: if $\kappa_1 \le \kappa_2$ and $T$ has
nonnegative entries, then `HasBakryEmeryCurvature T κ₂` implies `HasBakryEmeryCurvature T κ₁`. -/
theorem HasBakryEmeryCurvature.mono {T : Matrix X X ℝ} (hT_nn : ∀ x y, 0 ≤ T x y)
    {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂) (hBE : HasBakryEmeryCurvature T κ₂) :
    HasBakryEmeryCurvature T κ₁ := fun t ht f x ↦
  (hBE t ht f x).trans <| mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
    (semigroup_nonneg hT_nn ht (fun y ↦ carreDuChamp_nonneg (hT_nn y) f) x)

/-- Bakry–Émery curvature $\kappa(T) = \sup\{\kappa \in \mathbb{R} :
\mathrm{HasBakryEmeryCurvature}\ T\ \kappa\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bakryEmeryCurvature (T : Matrix X X ℝ) : ℝ :=
  sSup {κ : ℝ | HasBakryEmeryCurvature T κ}

lemma bakryEmeryCurvature_def (T : Matrix X X ℝ) :
    bakryEmeryCurvature T = sSup {κ : ℝ | HasBakryEmeryCurvature T κ} := rfl

private lemma hasDerivAt_semigroup_time_dep {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    {F : ℝ → X → ℝ} {F' : X → ℝ} {s₀ : ℝ}
    (hF : ∀ y : X, HasDerivAt (fun s ↦ F s y) (F' y) s₀) (x : X) :
    HasDerivAt (fun s ↦ semigroup T s (F s) x)
      (semigroup T s₀ (fun y ↦ generator T (F s₀) y + F' y) x) s₀ := by
  classical
  let Q : Matrix X X ℝ := T - 1
  have hmat := Matrix.hasDerivAt_exp_smul_left Q s₀
  have hentry (y : X) : HasDerivAt (fun s ↦ NormedSpace.exp (s • Q) x y)
      ((NormedSpace.exp (s₀ • Q) * Q) x y) s₀ := by
    rw [Matrix.exp_smul_mul_self Q s₀]
    exact HasFDerivAtFilter.of_isLittleOTVS ((hmat.isLittleOTVS.proj x).proj y)
  have hsum := HasDerivAt.fun_sum fun y (_ : y ∈ Finset.univ) ↦ (hentry y).mul (hF y)
  have hfn : (fun s : ℝ ↦
      ∑ y : X, ((fun r : ℝ ↦ NormedSpace.exp (r • Q) x y) * fun r : ℝ ↦ F r y) s) =
      fun s ↦ semigroup T s (F s) x :=
    funext fun s ↦ (semigroup_eq_exp_sub_one_mulVec_apply T s (F s) x).symm
  have hQgen (g : X → ℝ) : Q *ᵥ g = generator T g := by
    ext z; rw [generator_eq_sub hT, Matrix.sub_mulVec, Matrix.one_mulVec]; rfl
  have hval : (∑ y : X, ((NormedSpace.exp (s₀ • Q) * Q) x y * F s₀ y +
      NormedSpace.exp (s₀ • Q) x y * F' y)) =
      semigroup T s₀ (fun y ↦ generator T (F s₀) y + F' y) x := by
    rw [Finset.sum_add_distrib]
    have h1 : (∑ y : X, (NormedSpace.exp (s₀ • Q) * Q) x y * F s₀ y) =
        semigroup T s₀ (generator T (F s₀)) x := by
      change ((NormedSpace.exp (s₀ • Q) * Q) *ᵥ F s₀) x = _
      rw [← Matrix.mulVec_mulVec, hQgen, ← semigroup_eq_exp_sub_one_mulVec_apply]
    have h2 : (∑ y : X, NormedSpace.exp (s₀ • Q) x y * F' y) = semigroup T s₀ F' x :=
      (semigroup_eq_exp_sub_one_mulVec_apply T s₀ F' x).symm
    rw [h1, h2, ← Pi.add_apply, ← semigroup_add_fun]; rfl
  rwa [hfn, hval] at hsum

private lemma hasDerivAt_semigroup_sub {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (t s₀ : ℝ) (f : X → ℝ) (z : X) :
    HasDerivAt (fun s ↦ semigroup T (t - s) f z) (-generator T (semigroup T (t - s₀) f) z) s₀ :=
  ((hasDerivAt_semigroup hT (t - s₀) f z).comp s₀
    ((hasDerivAt_const s₀ t).sub (hasDerivAt_id s₀))).congr_deriv (by ring)

private lemma hasDerivAt_semigroup_sq_interp {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (t s₀ : ℝ) (f : X → ℝ) (x : X) :
    HasDerivAt (fun s ↦ semigroup T s (fun z ↦ (semigroup T (t - s) f z) ^ 2) x)
      (2 * semigroup T s₀ (carreDuChamp T (semigroup T (t - s₀) f)) x) s₀ := by
  let u : ℝ → X → ℝ := fun s ↦ semigroup T (t - s) f
  have hF (y : X) : HasDerivAt (fun s ↦ (u s y) ^ 2) (-2 * u s₀ y * generator T (u s₀) y) s₀ :=
    ((hasDerivAt_semigroup_sub hT t s₀ f y).pow 2).congr_deriv (by dsimp only [u]; ring)
  have hd := hasDerivAt_semigroup_time_dep hT (F := fun s y ↦ (u s y) ^ 2) hF x
  have hid : (fun y ↦ generator T (fun z ↦ (u s₀ z) ^ 2) y + (-2 * u s₀ y * generator T (u s₀) y)) =
      (2 : ℝ) • carreDuChamp T (u s₀) := by
    ext y; simp only [generator_apply, Pi.smul_apply, smul_eq_mul, carreDuChamp_apply]
    have hsum : (∑ z : X, T y z * ((u s₀ z) ^ 2 - (u s₀ y) ^ 2)) -
        2 * u s₀ y * ∑ z : X, T y z * (u s₀ z - u s₀ y) =
        ∑ z : X, T y z * (u s₀ z - u s₀ y) ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rwa [hid, semigroup_smul, Pi.smul_apply, smul_eq_mul] at hd

private lemma hasDerivAt_semigroup_carreDuChamp_interp {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (t s₀ : ℝ) (f : X → ℝ) (x : X) :
    HasDerivAt (fun s ↦ semigroup T s (carreDuChamp T (semigroup T (t - s) f)) x)
      (semigroup T s₀ (fun y ↦ generator T (carreDuChamp T (semigroup T (t - s₀) f)) y -
        2 * carreDuChampBilin T (semigroup T (t - s₀) f)
          (generator T (semigroup T (t - s₀) f)) y) x) s₀ := by
  let u : ℝ → X → ℝ := fun s ↦ semigroup T (t - s) f
  have hF (y : X) : HasDerivAt (fun s ↦ carreDuChamp T (u s) y)
      (-2 * carreDuChampBilin T (u s₀) (generator T (u s₀)) y) s₀ := by
    have hterm (z : X) : HasDerivAt (fun s ↦ T y z * (u s z - u s y) ^ 2)
        (T y z * (2 * (u s₀ z - u s₀ y) * (-generator T (u s₀) z + generator T (u s₀) y))) s₀ := by
      have hdiff := (hasDerivAt_semigroup_sub hT t s₀ f z).sub
        (hasDerivAt_semigroup_sub hT t s₀ f y)
      exact ((hdiff.pow 2).const_mul (T y z)).congr_deriv (by simp only [Pi.sub_apply, u]; ring)
    have hsum := (HasDerivAt.fun_sum fun z (_ : z ∈ Finset.univ) ↦ hterm z).const_mul (1 / 2 : ℝ)
    have hfn : (fun s ↦ (1 / 2 : ℝ) * ∑ z : X, T y z * (u s z - u s y) ^ 2) =
        fun s ↦ carreDuChamp T (u s) y := funext fun s ↦ (carreDuChamp_apply T (u s) y).symm
    rw [hfn] at hsum; refine hsum.congr_deriv ?_; rw [carreDuChampBilin_apply]
    have h1 : ∑ z : X, T y z * (2 * (u s₀ z - u s₀ y) *
        (-generator T (u s₀) z + generator T (u s₀) y)) =
        (-2 : ℝ) * ∑ z : X, T y z * (u s₀ z - u s₀ y) *
          (generator T (u s₀) z - generator T (u s₀) y) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1]; ring
  have hd := hasDerivAt_semigroup_time_dep hT (F := fun s ↦ carreDuChamp T (u s)) hF x
  exact hd.congr_deriv <| congrArg (fun g ↦ semigroup T s₀ g x) (funext fun _ ↦ by ring)

private lemma two_mul_carreDuChamp_add_gamma2_nonneg {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (g : X → ℝ) (y : X) :
    0 ≤ 2 * carreDuChamp T g y + generator T (carreDuChamp T g) y -
      2 * carreDuChampBilin T g (generator T g) y := by
  have hL := generator_eq_sub hT (carreDuChamp T g) y
  have hbilin : 2 * carreDuChampBilin T g (generator T g) y =
      (∑ z : X, T y z * (g z - g y) * generator T g z) - (generator T g y) ^ 2 := by
    rw [carreDuChampBilin_apply]
    have hsplit : ∑ z : X, T y z * (g z - g y) * (generator T g z - generator T g y) =
        (∑ z : X, T y z * (g z - g y) * generator T g z) -
          generator T g y * ∑ z : X, T y z * (g z - g y) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, ← generator_apply T g y]; ring
  have hsum : 2 * carreDuChamp T g y + generator T (carreDuChamp T g) y -
      2 * carreDuChampBilin T g (generator T g) y =
      (generator T g y) ^ 2 + ∑ z : X, T y z *
        (carreDuChamp T g z + (1 / 2 : ℝ) * (g z - g y) ^ 2 - (g z - g y) * generator T g z) := by
    rw [hL, hbilin, carreDuChamp_apply T g y]
    have hcomb : (∑ z : X, T y z * carreDuChamp T g z) +
        (1 / 2 : ℝ) * (∑ z : X, T y z * (g z - g y) ^ 2) -
        (∑ z : X, T y z * (g z - g y) * generator T g z) =
        ∑ z : X, T y z * (carreDuChamp T g z + (1 / 2 : ℝ) * (g z - g y) ^ 2 -
          (g z - g y) * generator T g z) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rw [hsum]
  refine add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun z _ ↦ mul_nonneg (hT.nonneg y z) ?_)
  nlinarith [sq_generator_le_two_mul_carreDuChamp hT g z, sq_nonneg (generator T g z - (g z - g y))]

/-- Universal Bakry–Émery curvature lower bound: every finite row-stochastic matrix $T$ satisfies
`HasBakryEmeryCurvature T (-1)`, i.e. $\Gamma(P_t f) \le e^{2 t} P_t(\Gamma f)$ for all $t \ge 0$.
-/
theorem hasBakryEmeryCurvature_neg_one {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) :
    HasBakryEmeryCurvature T (-1) := by
  intro t ht f x
  let Φ : ℝ → ℝ := fun s ↦
    Real.exp (2 * s) * semigroup T s (carreDuChamp T (semigroup T (t - s) f)) x
  have hderiv (s : ℝ) : HasDerivAt Φ
      (Real.exp (2 * s) * semigroup T s
        (fun y ↦ 2 * carreDuChamp T (semigroup T (t - s) f) y +
          generator T (carreDuChamp T (semigroup T (t - s) f)) y -
          2 * carreDuChampBilin T (semigroup T (t - s) f)
            (generator T (semigroup T (t - s) f)) y) x) s := by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (2 * r)) (2 * Real.exp (2 * s)) s := by
      have hd : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by simpa using (hasDerivAt_id s).const_mul 2
      exact hd.exp.congr_deriv (by ring)
    refine (hexp.mul (hasDerivAt_semigroup_carreDuChamp_interp hT t s f x)).congr_deriv ?_
    let u := semigroup T (t - s) f
    have hfn : (fun y ↦ 2 * carreDuChamp T u y +
        generator T (carreDuChamp T u) y - 2 * carreDuChampBilin T u (generator T u) y) =
        (2 : ℝ) • carreDuChamp T u + fun y ↦
          generator T (carreDuChamp T u) y - 2 * carreDuChampBilin T u (generator T u) y :=
      funext fun y ↦ by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hfn, semigroup_add_fun, semigroup_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hmono : MonotoneOn Φ (Set.Icc 0 t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [(hderiv s).deriv]
        exact mul_nonneg (Real.exp_nonneg _)
          (semigroup_nonneg hT.nonneg (interior_subset hs).1
            (two_mul_carreDuChamp_add_gamma2_nonneg hT _) x)
  have h0t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [Φ] at h0t
  rwa [mul_zero, Real.exp_zero, one_mul, sub_zero, semigroup_zero, sub_self, semigroup_zero,
    show 2 * t = -2 * (-1 : ℝ) * t by ring] at h0t

/-- Pointwise ergodic convergence of the continuous-time Markov semigroup:
$\lim_{t \to \infty} (P_t f)(x) = \mathbf{E}_\pi[f]$ for every observable $f : X \to \mathbb{R}$
and state $x \in X$ of an irreducible reversible Markov chain. -/
theorem tendsto_semigroup_expectation
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    (f : X → ℝ) (x : X) :
    Tendsto (fun t : ℝ ↦ semigroup T t f x) atTop (𝓝 (expectation π f)) := by
  classical
  let _ : MeasurableSpace X := ⊤
  have : DiscreteMeasurableSpace X := ⟨fun _ ↦ trivial⟩
  have := hT.isMarkovKernel_toKernel
  have : Nonempty X := hπ.nonempty
  have hπ_pos := prob_pos hT hIrr hπ hrev
  have hπ_eq : π = T.stationaryDist := stationary_eq_stationaryDist hT hIrr hπ hrev
  let μ : Measure X := (Matrix.isProbDist_stationaryDist hIrr).toPMF.toMeasure
  have : IsProbabilityMeasure μ := PMF.toMeasure.isProbabilityMeasure _
  have hinv : hT.toKernel.Invariant μ :=
    (hT.invariant_toKernel_iff (Matrix.isProbDist_stationaryDist hIrr)).mpr
      (Matrix.isStationaryMeasure_stationaryDist hT)
  have hreal : ∀ z : X, μ.real {z} = π z := fun z ↦ by
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z),
      IsProbDist.toPMF_apply, ENNReal.toReal_ofReal (Matrix.stationaryDist_pos hIrr z).le, hπ_eq]
  have hγ_pos : 0 < hT.toKernel.spectralGap μ := by
    rw [← Matrix.poincareConst_eq_spectralGap hT hIrr]
    exact Matrix.poincareConst_pos_of_isIrreducible hT hIrr
  set γ := hT.toKernel.spectralGap μ
  have hsq_le : ∀ t : ℝ, 0 ≤ t → (semigroup T t f x - expectation π f) ^ 2 ≤
      (Kernel.stationaryVar μ f / π x) * Real.exp (-2 * γ * t) := fun t ht ↦ by
    have hvar := stationaryVar_poissonSemigroup_le hinv f ht
    rw [← semigroup_eq_poissonSemigroup hT t f] at hvar
    have hmean : Kernel.stationaryMean μ (semigroup T t f) = expectation π f := by
      rw [Kernel.stationaryMean_def]; simp_rw [hreal]; exact expectation_semigroup hT hrev t f
    have hsingle : π x * (semigroup T t f x - expectation π f) ^ 2 ≤
        Kernel.stationaryVar μ (semigroup T t f) := by
      rw [Kernel.stationaryVar_def, hmean]; simp_rw [hreal]
      exact Finset.single_le_sum
        (f := fun z : X ↦ π z * (semigroup T t f z - expectation π f) ^ 2)
        (fun z _ ↦ mul_nonneg (hπ.nonneg z) (sq_nonneg _)) (Finset.mem_univ x)
    rw [div_mul_eq_mul_div, le_div_iff₀ (hπ_pos x)]; linarith [hsingle.trans hvar]
  have hexp_zero : Tendsto (fun t : ℝ ↦
      (Kernel.stationaryVar μ f / π x) * Real.exp (-2 * γ * t)) atTop (𝓝 0) := by
    have hatBot : Tendsto (fun t : ℝ ↦ -2 * γ * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hatBot).const_mul (Kernel.stationaryVar μ f / π x)
  have hsq_zero : Tendsto (fun t : ℝ ↦ (semigroup T t f x - expectation π f) ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      ((eventually_ge_atTop (0 : ℝ)).mono hsq_le) hexp_zero
  have habs_zero : Tendsto (fun t : ℝ ↦ |semigroup T t f x - expectation π f|) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
    rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun _ ↦ Real.sqrt_sq_eq_abs _
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_zero)

/-- Ergodic decay of functional entropy along the continuous-time Markov semigroup:
$\lim_{t \to \infty} \mathrm{Ent}_\pi(P_t f) = 0$ for every $f : X \to \mathbb{R}$. -/
theorem tendsto_entropy_semigroup_zero
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) (f : X → ℝ) :
    Tendsto (fun t : ℝ ↦ entropy π (semigroup T t f)) atTop (𝓝 0) := by
  have hpi : Tendsto (fun t : ℝ ↦ semigroup T t f) atTop (𝓝 (fun _ : X ↦ expectation π f)) :=
    tendsto_pi_nhds.mpr fun x ↦ tendsto_semigroup_expectation hT hIrr hπ hrev f x
  have hcomp := ((continuous_entropy π).tendsto (fun _ : X ↦ expectation π f)).comp hpi
  rwa [entropy_const hπ (expectation π f)] at hcomp

/-- Classical Bakry–Émery stationary Poincaré inequality: if `HasBakryEmeryCurvature T κ` holds
with $\kappa > 0$, then $\mathrm{Var}_\pi(f) \le \frac{1}{\kappa}\,\mathcal{E}(f)$ for every
$f : X \to \mathbb{R}$. -/
theorem l2Var_le_inv_mul_dirichletEnergy_of_hasBakryEmeryCurvature
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {κ : ℝ} (hBE : HasBakryEmeryCurvature T κ) (hκ : 0 < κ) (f : X → ℝ) :
    l2Var π f ≤ (1 / κ) * dirichletEnergy T π f := by
  obtain ⟨x₀⟩ := hπ.nonempty
  have hloc : ∀ t : ℝ, 0 ≤ t → semigroup T t (fun z ↦ f z ^ 2) x₀ - (semigroup T t f x₀) ^ 2 ≤
      (1 / κ) * semigroup T t (carreDuChamp T f) x₀ := fun t ht ↦ by
    let Θ : ℝ → ℝ := fun s ↦
      (Real.exp (-2 * κ * (t - s)) / κ) * semigroup T t (carreDuChamp T f) x₀ -
        semigroup T s (fun z ↦ (semigroup T (t - s) f z) ^ 2) x₀
    have hderiv (s : ℝ) : HasDerivAt Θ
        (2 * Real.exp (-2 * κ * (t - s)) * semigroup T t (carreDuChamp T f) x₀ -
          2 * semigroup T s (carreDuChamp T (semigroup T (t - s) f)) x₀) s := by
      have hlin : HasDerivAt (fun r : ℝ ↦ -2 * κ * (t - r)) (2 * κ) s :=
        (((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-2 * κ)).congr_deriv (by ring)
      have hexp := ((hlin.exp.div_const κ).mul_const (semigroup T t (carreDuChamp T f) x₀))
      refine (hexp.sub (hasDerivAt_semigroup_sq_interp hT t s f x₀)).congr_deriv ?_
      have hne : κ ≠ 0 := hκ.ne'; field_simp [hne]
    have hmono : MonotoneOn Θ (Set.Icc 0 t) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
        (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hderiv s).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs_mem := interior_subset hs; rw [(hderiv s).deriv]
          have hstep := semigroup_mono hT.nonneg hs_mem.1
            (fun y ↦ hBE (t - s) (sub_nonneg.mpr hs_mem.2) f y) x₀
          have hrhs : semigroup T s (fun y ↦ Real.exp (-2 * κ * (t - s)) *
              semigroup T (t - s) (carreDuChamp T f) y) x₀ =
              Real.exp (-2 * κ * (t - s)) * semigroup T t (carreDuChamp T f) x₀ := by
            change semigroup T s (Real.exp (-2 * κ * (t - s)) •
              semigroup T (t - s) (carreDuChamp T f)) x₀ = _
            rw [semigroup_smul, Pi.smul_apply, smul_eq_mul, ← semigroup_add, add_sub_cancel]
          rw [hrhs] at hstep; linarith
    have h0t := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    dsimp only [Θ] at h0t
    rw [sub_zero, semigroup_zero, sub_self, mul_zero, Real.exp_zero] at h0t
    simp_rw [semigroup_zero] at h0t
    have hΓ_nn : 0 ≤ (Real.exp (-2 * κ * t) / κ) * semigroup T t (carreDuChamp T f) x₀ :=
      mul_nonneg (div_nonneg (Real.exp_nonneg _) hκ.le)
        (semigroup_nonneg hT.nonneg ht (fun y ↦ carreDuChamp_nonneg (hT.nonneg y) f) x₀)
    linarith
  have hlhs_lim : Tendsto
      (fun t : ℝ ↦ semigroup T t (fun z ↦ f z ^ 2) x₀ - (semigroup T t f x₀) ^ 2)
      atTop (𝓝 (l2Var π f)) := by
    have h1 := tendsto_semigroup_expectation hT hIrr hπ hrev (fun z ↦ f z ^ 2) x₀
    have h2 := (tendsto_semigroup_expectation hT hIrr hπ hrev f x₀).pow 2
    have hvar_eq : expectation π (fun z ↦ f z ^ 2) - (expectation π f) ^ 2 = l2Var π f := by
      rw [l2Var_def, l2Inner_def, l2Inner_def, expectation_apply, expectation_apply]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact hvar_eq ▸ (h1.sub h2)
  have hrhs_lim : Tendsto (fun t : ℝ ↦ (1 / κ) * semigroup T t (carreDuChamp T f) x₀)
      atTop (𝓝 ((1 / κ) * dirichletEnergy T π f)) := by
    rw [dirichletEnergy_apply]
    exact (tendsto_semigroup_expectation hT hIrr hπ hrev (carreDuChamp T f) x₀).const_mul (1 / κ)
  exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim ((eventually_ge_atTop (0 : ℝ)).mono hloc)

private lemma dirichletEnergy_le_two_mul_l2Var {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) (f : X → ℝ) :
    dirichletEnergy T π f ≤ 2 * l2Var π f := by
  let m : ℝ := l2Inner π f (fun _ ↦ 1)
  let g : X → ℝ := fun x ↦ f x - m
  have hE : dirichletEnergy T π f = dirichletEnergy T π g := by
    simp only [dirichletEnergy_apply, expectation_apply, carreDuChamp_apply, g,
      sub_sub_sub_cancel_right]
  have hV : l2Var π f = ∑ x : X, π x * g x ^ 2 := by
    rw [l2Var_eq_l2Inner_sub_mean hπ f, l2Inner_def]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [g, m]; ring
  have hsum1 : ∑ x : X, ∑ y : X, π x * T x y * g y ^ 2 = ∑ y : X, π y * g y ^ 2 := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    calc ∑ x : X, π x * T x y * g y ^ 2
        = ∑ x : X, π y * T y x * g y ^ 2 := Finset.sum_congr rfl fun x _ ↦ by
            rw [show π x * T x y * g y ^ 2 = (π x * T x y) * g y ^ 2 by ring, hrev x y, mul_assoc]
      _ = π y * (∑ x : X, T y x) * g y ^ 2 := by rw [Finset.mul_sum, Finset.sum_mul]
      _ = π y * g y ^ 2 := by rw [hT.row_sum y, mul_one]
  have hsum2 : ∑ x : X, ∑ y : X, π x * T x y * g x ^ 2 = ∑ x : X, π x * g x ^ 2 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, hT.row_sum x, mul_one]
  rw [hE, hV, dirichletEnergy_apply, expectation_apply]
  calc ∑ x : X, π x * carreDuChamp T g x
      = (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, π x * T x y * (g y - g x) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        calc π x * carreDuChamp T g x
            = (1 / 2 : ℝ) * (π x * ∑ y : X, T x y * (g y - g x) ^ 2) := by
              rw [carreDuChamp_apply]; ring
          _ = (1 / 2 : ℝ) * ∑ y : X, π x * T x y * (g y - g x) ^ 2 := by
              refine congrArg _ ?_; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ (1 / 2 : ℝ) * ∑ x : X, ∑ y : X, π x * T x y * (2 * (g y ^ 2 + g x ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hπ.nonneg x) (hT.nonneg x y))) (by norm_num)
        nlinarith [sq_nonneg (g y + g x)]
    _ = (∑ x : X, ∑ y : X, π x * T x y * g y ^ 2) +
          ∑ x : X, ∑ y : X, π x * T x y * g x ^ 2 := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = 2 * ∑ x : X, π x * g x ^ 2 := by rw [hsum1, hsum2]; ring

private lemma le_two_of_hasBakryEmeryCurvature [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {κ : ℝ} (hBE : HasBakryEmeryCurvature T κ) : κ ≤ 2 := by
  by_cases hκ : 0 < κ
  · classical
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    let f : X → ℝ := fun z ↦ if z = a then 1 else 0
    have hnc : ¬ ∃ c : ℝ, f = fun _ ↦ c := by
      rintro ⟨c, hc⟩
      have ha := congrFun hc a; have hb := congrFun hc b
      simp [f, hab.symm] at ha hb; linarith
    have hvar_ne := mt (l2Var_eq_zero_iff_const hπ (prob_pos hT hIrr hπ hrev) f).mp hnc
    have hvar_pos : 0 < l2Var π f := lt_of_le_of_ne (l2Var_nonneg hπ f) (Ne.symm hvar_ne)
    have hpoinc := l2Var_le_inv_mul_dirichletEnergy_of_hasBakryEmeryCurvature
      hT hIrr hπ hrev hBE hκ f
    have hmul : κ * l2Var π f ≤ dirichletEnergy T π f := by
      have hm := mul_le_mul_of_nonneg_left hpoinc hκ.le
      rwa [← mul_assoc, mul_one_div_cancel hκ.ne', one_mul] at hm
    exact le_of_mul_le_mul_right (hmul.trans (dirichletEnergy_le_two_mul_l2Var hT hπ hrev f))
      hvar_pos
  · linarith

/-- On a nontrivial finite state space, the set of valid Bakry–Émery curvature lower bounds of an
irreducible reversible Markov chain has `bakryEmeryCurvature T` as its greatest element. -/
theorem isGreatest_bakryEmeryCurvature [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    IsGreatest {κ : ℝ | HasBakryEmeryCurvature T κ} (bakryEmeryCurvature T) := by
  have hne : {κ : ℝ | HasBakryEmeryCurvature T κ}.Nonempty :=
    ⟨-1, hasBakryEmeryCurvature_neg_one hT⟩
  have hbdd : BddAbove {κ : ℝ | HasBakryEmeryCurvature T κ} :=
    ⟨2, fun _ hκ ↦ le_two_of_hasBakryEmeryCurvature hT hIrr hπ hrev hκ⟩
  have hclosed : IsClosed {κ : ℝ | HasBakryEmeryCurvature T κ} := by
    have heq : {κ : ℝ | HasBakryEmeryCurvature T κ} =
        ⋂ (t : ℝ) (_ : 0 ≤ t) (f : X → ℝ) (x : X),
          {κ : ℝ | carreDuChamp T (semigroup T t f) x ≤
            Real.exp (-2 * κ * t) * semigroup T t (carreDuChamp T f) x} := by ext κ; simp
    rw [heq]
    refine isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun f ↦ isClosed_iInter fun x ↦ isClosed_le continuous_const ?_
    exact (Real.continuous_exp.comp ((continuous_const.mul continuous_id).mul
      continuous_const)).mul continuous_const
  rw [bakryEmeryCurvature_def]
  exact ⟨hclosed.csSup_mem hne hbdd, fun _ hκ ↦ le_csSup hbdd hκ⟩

/-- Attainment of `bakryEmeryCurvature T` on a nontrivial irreducible reversible Markov chain. -/
theorem hasBakryEmeryCurvature_bakryEmeryCurvature [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    HasBakryEmeryCurvature T (bakryEmeryCurvature T) :=
  (isGreatest_bakryEmeryCurvature hT hIrr hπ hrev).1

/-- Universal lower bound `-1 ≤ bakryEmeryCurvature T` on a nontrivial irreducible reversible
Markov chain. -/
theorem neg_one_le_bakryEmeryCurvature [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    -1 ≤ bakryEmeryCurvature T :=
  (isGreatest_bakryEmeryCurvature hT hIrr hπ hrev).2 (hasBakryEmeryCurvature_neg_one hT)

/-- Universal upper bound `bakryEmeryCurvature T ≤ 2` on a nontrivial irreducible reversible
Markov chain. -/
theorem bakryEmeryCurvature_le_two [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    bakryEmeryCurvature T ≤ 2 :=
  le_two_of_hasBakryEmeryCurvature hT hIrr hπ hrev
    (isGreatest_bakryEmeryCurvature hT hIrr hπ hrev).1

/-- Equivalence `κ ≤ bakryEmeryCurvature T ↔ HasBakryEmeryCurvature T κ` on a nontrivial
irreducible reversible Markov chain. -/
theorem le_bakryEmeryCurvature_iff [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) (κ : ℝ) :
    κ ≤ bakryEmeryCurvature T ↔ HasBakryEmeryCurvature T κ :=
  ⟨fun hle ↦ (isGreatest_bakryEmeryCurvature hT hIrr hπ hrev).1.mono hT.nonneg hle,
    fun h ↦ (isGreatest_bakryEmeryCurvature hT hIrr hπ hrev).2 h⟩

/-- Entropy dissipation identity along the continuous-time Markov semigroup:
$\frac{\mathrm{d}}{\mathrm{d}s}\mathrm{Ent}_\pi(P_s f)\big|_{s=t} =
-\mathcal{E}(P_t f, \log P_t f)$ for every strictly positive observable $f$ and $t \ge 0$. -/
theorem hasDerivAt_entropy_semigroup
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) {π : X → ℝ} (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ entropy π (semigroup T s f))
      (-dirichletForm T π (semigroup T t f) (fun x ↦ Real.log (semigroup T t f x))) t := by
  let u : ℝ → X → ℝ := fun s ↦ semigroup T s f
  have hu_pos (x : X) : 0 < u t x := semigroup_pos_of_pos hT.nonneg ht hf_pos x
  have hterm (x : X) : HasDerivAt (fun s ↦ π x * (u s x * Real.log (u s x)))
      (π x * ((Real.log (u t x) + 1) * generator T (u t) x)) t := by
    have hu := hasDerivAt_semigroup hT t f x
    refine ((hu.mul (hu.log (hu_pos x).ne')).const_mul (π x)).congr_deriv ?_
    have hne : u t x ≠ 0 := (hu_pos x).ne'; dsimp only [u] at hne ⊢; field_simp [hne]
  have hsum := HasDerivAt.fun_sum fun x (_ : x ∈ Finset.univ) ↦ hterm x
  have hent_eq : (fun s ↦ entropy π (u s)) =
      fun s ↦ (∑ x : X, π x * (u s x * Real.log (u s x))) -
        expectation π f * Real.log (expectation π f) := by
    ext s; rw [entropy_def, expectation_semigroup hT hrev s f, expectation_apply]
  rw [hent_eq]; refine (hsum.sub_const _).congr_deriv ?_
  have hsplit : (∑ x : X, π x * ((Real.log (u t x) + 1) * generator T (u t) x)) =
      expectation π (fun x ↦ Real.log (u t x) * generator T (u t) x) +
        expectation π (fun x ↦ (1 : ℝ) * generator T (u t) x) := by
    rw [expectation_apply, expectation_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hzero : expectation π (fun x ↦ (1 : ℝ) * generator T (u t) x) = 0 := by
    rw [expectation_mul_generator_comm hrev (fun _ ↦ (1 : ℝ)) (u t), generator_const]
    simp [expectation_apply]
  have hlog_ibp : expectation π (fun x ↦ Real.log (u t x) * generator T (u t) x) =
      -dirichletForm T π (u t) (fun x ↦ Real.log (u t x)) := by
    rw [expectation_mul_generator_comm hrev (fun x ↦ Real.log (u t x)) (u t),
      dirichletForm_eq_neg_expectation_mul_generator hrev, neg_neg, expectation_apply,
      expectation_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, hzero, add_zero, hlog_ibp]

/-- Exponential decay estimate on the logarithmic Dirichlet form along the semigroup under
Bakry–Émery curvature $\kappa \in \mathbb{R}$:
$\mathcal{E}(P_t f, \log P_t f) \le
4 e^{-2 \kappa t} (1 + \log d + \mathrm{Lip}_T(\log f))\,\mathcal{E}(\sqrt{f})$. -/
theorem dirichletForm_semigroup_log_le
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {κ : ℝ} (hBE : HasBakryEmeryCurvature T κ)
    {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) {t : ℝ} (ht : 0 ≤ t) :
    dirichletForm T π (semigroup T t f) (fun x ↦ Real.log (semigroup T t f x)) ≤
      4 * Real.exp (-2 * κ * t) *
        (1 + Real.log (sparsityParam T) + lipConst T (fun x ↦ Real.log (f x))) *
          dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := by
  let u : X → ℝ := semigroup T t f
  let g : X → ℝ := fun x ↦ Real.log (u x)
  have hu_pos : ∀ x, 0 < u x := semigroup_pos_of_pos hT.nonneg ht hf_pos
  have : Nonempty X := hπ.nonempty
  have hlogd_nn : 0 ≤ Real.log (sparsityParam T) := Real.log_nonneg (one_le_sparsityParam hT)
  have hf_sq : f = fun x ↦ (Real.sqrt (f x)) ^ 2 :=
    funext fun x ↦ (Real.sq_sqrt (hf_pos x).le).symm
  have hstep1 : dirichletForm T π u g ≤
      2 * Real.sqrt (dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) *
        expectation π (fun x ↦ f x * carreDuChamp T (semigroup T t g) x)) := by
    rw [dirichletForm_semigroup_left hT hrev t f g]; conv_lhs => rw [hf_sq]
    exact (dirichletForm_sq_le hT hπ hrev (fun x ↦ Real.sqrt (f x)) (semigroup T t g)).trans_eq
      (by simp_rw [Real.sq_sqrt (hf_pos _).le])
  have hD_nn : 0 ≤ dirichletForm T π u g := dirichletForm_log_nonneg hT.nonneg hπ.nonneg hu_pos
  have hE_nn : 0 ≤ dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) :=
    dirichletEnergy_nonneg hT.nonneg hπ.nonneg _
  have hstep2 : expectation π (fun x ↦ f x * carreDuChamp T (semigroup T t g) x) ≤
      Real.exp (-2 * κ * t) *
        (1 + Real.log (sparsityParam T) + lipConst T (fun x ↦ Real.log (f x))) *
          dirichletForm T π u g := by
    have hbe_exp : expectation π (fun x ↦ f x * carreDuChamp T (semigroup T t g) x) ≤
        Real.exp (-2 * κ * t) * expectation π (fun x ↦ u x * carreDuChamp T g x) := by
      calc expectation π (fun x ↦ f x * carreDuChamp T (semigroup T t g) x)
          ≤ expectation π
              (fun x ↦ f x * (Real.exp (-2 * κ * t) * semigroup T t (carreDuChamp T g) x)) :=
            expectation_mono hπ.nonneg fun x ↦
              mul_le_mul_of_nonneg_left (hBE t ht g x) (hf_pos x).le
        _ = Real.exp (-2 * κ * t) *
              expectation π (fun x ↦ f x * semigroup T t (carreDuChamp T g) x) := by
            rw [← expectation_const_mul]; exact congrArg (expectation π) (funext fun _ ↦ by ring)
        _ = Real.exp (-2 * κ * t) * expectation π (fun x ↦ u x * carreDuChamp T g x) := by
            rw [expectation_mul_semigroup_comm hrev t f (carreDuChamp T g)]
    have hchain := expectation_mul_carreDuChamp_log_le hT hπ hrev hu_pos
    have hreg := lipConst_log_semigroup_le hT hIrr hπ hrev hf_pos ht
    have h1 : expectation π (fun x ↦ u x * carreDuChamp T g x) ≤
        (1 + Real.log (sparsityParam T) + lipConst T (fun x ↦ Real.log (f x))) *
          dirichletForm T π u g :=
      hchain.trans <| mul_le_mul_of_nonneg_right (by dsimp only [g, u] at hreg ⊢; linarith) hD_nn
    exact (hbe_exp.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _))).trans_eq (by ring)
  set M := Real.exp (-2 * κ * t) *
    (1 + Real.log (sparsityParam T) + lipConst T (fun x ↦ Real.log (f x)))
  have hM_nn : 0 ≤ M := mul_nonneg (Real.exp_nonneg _)
    (by linarith [lipConst_nonneg T (fun x ↦ Real.log (f x))])
  have hcomb : dirichletForm T π u g ≤
      2 * Real.sqrt (dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) *
        (M * dirichletForm T π u g)) :=
    hstep1.trans <| mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hstep2 hE_nn)) zero_le_two
  rcases hD_nn.eq_or_lt with hD0 | hD_pos
  · rw [← hD0]; exact mul_nonneg (by dsimp only [M] at hM_nn; linarith) hE_nn
  · have hsq : (dirichletForm T π u g) ^ 2 ≤
        (4 * M * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))) * dirichletForm T π u g := by
      have hp := pow_le_pow_left₀ hD_nn hcomb 2
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hE_nn (mul_nonneg hM_nn hD_nn))] at hp; linarith
    have hcancel : dirichletForm T π u g ≤
        4 * M * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := by
      rw [sq] at hsq
      exact le_of_mul_le_mul_right hsq hD_pos
    exact hcancel.trans_eq (by dsimp only [M]; ring)

/-- Integrated entropy-energy bound under strictly positive Bakry–Émery curvature $\kappa > 0$:
$\mathrm{Ent}_\pi(f) \le
\frac{2}{\kappa}(1 + \log d + \mathrm{Lip}_T(\log f))\,\mathcal{E}(\sqrt{f})$ for every strictly
positive observable $f : X \to (0, \infty)$. -/
theorem entropy_le_of_hasBakryEmeryCurvature
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {κ : ℝ} (hBE : HasBakryEmeryCurvature T κ) (hκ : 0 < κ)
    {f : X → ℝ} (hf_pos : ∀ x, 0 < f x) :
    entropy π f ≤
      (2 / κ) * (1 + Real.log (sparsityParam T) + lipConst T (fun x ↦ Real.log (f x))) *
        dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := by
  set C := (1 + Real.log (sparsityParam T) + lipConst T (fun x ↦ Real.log (f x))) *
    dirichletEnergy T π (fun x ↦ Real.sqrt (f x))
  have : Nonempty X := hπ.nonempty
  have hC_nn : 0 ≤ C := mul_nonneg
    (by linarith [Real.log_nonneg (one_le_sparsityParam hT),
      lipConst_nonneg T (fun x ↦ Real.log (f x))])
    (dirichletEnergy_nonneg hT.nonneg hπ.nonneg _)
  let Ψ : ℝ → ℝ := fun s ↦ entropy π (semigroup T s f) - (2 / κ) * Real.exp (-2 * κ * s) * C
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivAt Ψ
      (-dirichletForm T π (semigroup T s f) (fun x ↦ Real.log (semigroup T s f x)) +
        4 * Real.exp (-2 * κ * s) * C) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -2 * κ * r) (-2 * κ) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 * κ)
    refine ((hasDerivAt_entropy_semigroup hT hrev hf_pos hs).sub
      ((hlin.exp.const_mul (2 / κ)).mul_const C)).congr_deriv ?_
    have hne : κ ≠ 0 := hκ.ne'; field_simp [hne]
    rw [show -(2 * κ * s) = -2 * κ * s by ring]; ring
  have hmono : MonotoneOn Ψ (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s hs ↦ (hderiv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hderiv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs0 : (0 : ℝ) ≤ s := interior_subset hs; rw [(hderiv s hs0).deriv]
        have hbd := dirichletForm_semigroup_log_le hT hIrr hπ hrev hBE hf_pos hs0
        dsimp only [C]; linarith
  have hle_ent : ∀ s : ℝ, 0 ≤ s → entropy π f - (2 / κ) * C ≤ entropy π (semigroup T s f) := by
    intro s hs
    have h0s := hmono Set.self_mem_Ici hs hs
    dsimp only [Ψ] at h0s; rw [semigroup_zero, mul_zero, Real.exp_zero, mul_one] at h0s
    have hterm_nn : 0 ≤ (2 / κ) * Real.exp (-2 * κ * s) * C :=
      mul_nonneg (mul_nonneg (div_nonneg zero_le_two hκ.le) (Real.exp_nonneg _)) hC_nn
    linarith
  have hsub_le_zero : entropy π f - (2 / κ) * C ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_entropy_semigroup_zero hT hIrr hπ hrev f)
      ((eventually_ge_atTop (0 : ℝ)).mono hle_ent)
  dsimp only [C] at hsub_le_zero; linarith

end BakryEmeryAndEntropy

/-! ### 5. Ollivier–Ricci curvature and positive-curvature witnesses -/

section OllivierRicciCurvature
variable {X : Type*} [Fintype X]

/-- Semigroup Lipschitz contraction predicate $\mathrm{Lip}_T(P_t f) \le e^{-\kappa t}
\mathrm{Lip}_T(f)$ for all $t \ge 0$ and $f : X \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def HasOllivierRicciCurvature (T : Matrix X X ℝ) (κ : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ f : X → ℝ, lipConst T (semigroup T t f) ≤ Real.exp (-κ * t) * lipConst T f

lemma hasOllivierRicciCurvature_def (T : Matrix X X ℝ) (κ : ℝ) :
    HasOllivierRicciCurvature T κ = ∀ t : ℝ, 0 ≤ t → ∀ f : X → ℝ,
      lipConst T (semigroup T t f) ≤ Real.exp (-κ * t) * lipConst T f := rfl

@[simp, grind =] lemma hasOllivierRicciCurvature_iff (T : Matrix X X ℝ) (κ : ℝ) :
    HasOllivierRicciCurvature T κ ↔ ∀ t : ℝ, 0 ≤ t → ∀ f : X → ℝ,
      lipConst T (semigroup T t f) ≤ Real.exp (-κ * t) * lipConst T f := Iff.rfl

/-- Downward monotonicity in the Ollivier–Ricci curvature parameter: $\kappa_1 \le \kappa_2$
implies `HasOllivierRicciCurvature T κ₂ → HasOllivierRicciCurvature T κ₁`. -/
theorem HasOllivierRicciCurvature.mono {T : Matrix X X ℝ} {κ₁ κ₂ : ℝ} (hκ : κ₁ ≤ κ₂)
    (hOR : HasOllivierRicciCurvature T κ₂) : HasOllivierRicciCurvature T κ₁ := fun t ht f ↦
  (hOR t ht f).trans <| mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
    (lipConst_nonneg T f)

/-- Ollivier–Ricci curvature $\tilde{\kappa}(T) = \sup\{\kappa \in \mathbb{R} :
\mathrm{HasOllivierRicciCurvature}\ T\ \kappa\}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ollivierRicciCurvature (T : Matrix X X ℝ) : ℝ :=
  sSup {κ : ℝ | HasOllivierRicciCurvature T κ}

lemma ollivierRicciCurvature_def (T : Matrix X X ℝ) :
    ollivierRicciCurvature T = sSup {κ : ℝ | HasOllivierRicciCurvature T κ} := rfl

/-- Discrete-time $n$-step Lipschitz growth bound $\mathrm{Lip}_T(T^n f) \le 3^n \mathrm{Lip}_T(f)$
for any row-stochastic matrix $T$. -/
theorem lipConst_stepIter_le {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (n : ℕ) (f : X → ℝ) :
    lipConst T (stepIter T n f) ≤ 3 ^ n * lipConst T f := by
  have hone : ∀ g : X → ℝ, lipConst T (stepIter T 1 g) ≤ 3 * lipConst T g := fun g ↦ by
    set L := lipConst T g
    have hself (u : X) : |stepIter T 1 g u - g u| ≤ L := by
      rw [stepIter_succ', stepIter_zero, ← generator_eq_sub hT g u, generator_apply]
      calc |∑ z : X, T u z * (g z - g u)|
          ≤ ∑ z : X, |T u z * (g z - g u)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ z : X, T u z * |g z - g u| := Finset.sum_congr rfl fun z _ ↦ by
            rw [abs_mul, abs_of_nonneg (hT.nonneg u z)]
        _ ≤ ∑ z : X, T u z * L := Finset.sum_le_sum fun z _ ↦ by
            by_cases huz : 0 < T u z
            · rw [abs_sub_comm]
              exact mul_le_mul_of_nonneg_left (abs_sub_le_lipConst g huz) (hT.nonneg u z)
            · rw [le_antisymm (not_lt.mp huz) (hT.nonneg u z), zero_mul, zero_mul]
        _ = L := by rw [← Finset.sum_mul, hT.row_sum u, one_mul]
    rw [lipConst_le_iff (mul_nonneg (by norm_num) (lipConst_nonneg T g))]
    intro x y hxy
    have h := abs_sub_le_lipConst g hxy
    have hx := hself x; have hy := hself y
    calc |stepIter T 1 g x - stepIter T 1 g y|
        = |(stepIter T 1 g x - g x) + (g x - g y) + (g y - stepIter T 1 g y)| := by ring_nf
      _ ≤ |stepIter T 1 g x - g x| + |g x - g y| + |g y - stepIter T 1 g y| := by
          linarith [abs_add_le (stepIter T 1 g x - g x + (g x - g y)) (g y - stepIter T 1 g y),
            abs_add_le (stepIter T 1 g x - g x) (g x - g y)]
      _ ≤ 3 * L := by rw [abs_sub_comm (g y) (stepIter T 1 g y)]; linarith
  induction n generalizing f with
  | zero => simp
  | succ k ih =>
    have hsucc : stepIter T (k + 1) f = stepIter T k (stepIter T 1 f) :=
      funext fun x ↦ stepIter_succ T k f x
    rw [hsucc, pow_succ]
    calc lipConst T (stepIter T k (stepIter T 1 f))
        ≤ 3 ^ k * lipConst T (stepIter T 1 f) := ih (stepIter T 1 f)
      _ ≤ 3 ^ k * (3 * lipConst T f) :=
          mul_le_mul_of_nonneg_left (hone f) (pow_nonneg (by norm_num) k)
      _ = 3 ^ k * 3 * lipConst T f := by ring

/-- Universal Ollivier–Ricci curvature lower bound: every finite row-stochastic matrix $T$
satisfies `HasOllivierRicciCurvature T (-2)`, i.e. $\mathrm{Lip}_T(P_t f) \le e^{2 t}
\mathrm{Lip}_T(f)$ for all $t \ge 0$. -/
theorem hasOllivierRicciCurvature_neg_two {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) :
    HasOllivierRicciCurvature T (-2) := by
  intro t ht f
  rw [lipConst_le_iff (mul_nonneg (Real.exp_nonneg _) (lipConst_nonneg T f))]
  intro x y hxy
  have hsub : semigroup T t f x - semigroup T t f y =
      Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) *
        (stepIter T n f x - stepIter T n f y) := by
    rw [semigroup_apply, semigroup_apply, ← mul_sub,
      ← (summable_semigroup_series T t f x).tsum_sub (summable_semigroup_series T t f y)]
    exact congrArg _ (tsum_congr fun _ ↦ by ring)
  let a : ℕ → ℝ := fun n ↦ (t ^ n / (n.factorial : ℝ)) * (stepIter T n f x - stepIter T n f y)
  let b : ℕ → ℝ := fun n ↦ ((3 * t) ^ n / (n.factorial : ℝ)) * lipConst T f
  have hsa : HasSum a (∑' n : ℕ, a n) :=
    (((summable_semigroup_series T t f x).sub (summable_semigroup_series T t f y)).congr
      fun _ ↦ by dsimp only [a]; ring).hasSum
  have hsb : HasSum b (Real.exp (3 * t) * lipConst T f) := by
    have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (3 * t)).mul_right (lipConst T f)
    rw [← Real.exp_eq_exp_ℝ] at h1
    exact h1.congr_fun fun n ↦ by dsimp only [b]; simp only [smul_eq_mul]; ring
  have hab : ∀ n : ℕ, |a n| ≤ b n := fun n ↦ by
    dsimp only [a, b]
    have hw_nn : 0 ≤ t ^ n / (n.factorial : ℝ) := div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)
    rw [abs_mul, abs_of_nonneg hw_nn]
    calc (t ^ n / (n.factorial : ℝ)) * |stepIter T n f x - stepIter T n f y|
        ≤ (t ^ n / (n.factorial : ℝ)) * (3 ^ n * lipConst T f) :=
          mul_le_mul_of_nonneg_left
            ((abs_sub_le_lipConst (stepIter T n f) hxy).trans (lipConst_stepIter_le hT n f)) hw_nn
      _ = ((3 * t) ^ n / (n.factorial : ℝ)) * lipConst T f := by rw [mul_pow]; ring
  have habs_tsum : |∑' n : ℕ, a n| ≤ Real.exp (3 * t) * lipConst T f :=
    abs_le.mpr ⟨hasSum_le (fun n ↦ (abs_le.mp (hab n)).1) hsb.neg hsa,
      hasSum_le (fun n ↦ (abs_le.mp (hab n)).2) hsa hsb⟩
  rw [hsub, abs_mul, abs_of_pos (Real.exp_pos (-t))]
  calc Real.exp (-t) * |∑' n : ℕ, a n|
      ≤ Real.exp (-t) * (Real.exp (3 * t) * lipConst T f) :=
        mul_le_mul_of_nonneg_left habs_tsum (Real.exp_nonneg _)
    _ = Real.exp (-(-2 : ℝ) * t) * lipConst T f := by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma le_two_of_hasOllivierRicciCurvature [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible)
    {κ : ℝ} (hOR : HasOllivierRicciCurvature T κ) : κ ≤ 2 := by
  by_contra! hgt
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  have hleast := isLeast_graphDist hIrr a b
  have hn_ne : graphDist T a b ≠ 0 := fun h0 ↦ by
    have hp := hleast.1; rw [h0] at hp; simp [hab] at hp
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn_ne
  have hpow : 0 < (T ^ (k + 1)) a b := by have hp := hleast.1; rwa [hk] at hp
  rw [pow_succ', Matrix.mul_apply] at hpow
  obtain ⟨y, _, hy_mul⟩ := (Finset.sum_pos_iff_of_nonneg fun z _ ↦
    mul_nonneg (hT.nonneg a z) (Matrix.pow_apply_nonneg hT.nonneg k z b)).mp hpow
  have hay : 0 < T a y := by
    by_contra! hle; simp [le_antisymm hle (hT.nonneg a y)] at hy_mul
  have hy_pow : 0 < (T ^ k) y b := by
    by_contra! hle; simp [le_antisymm hle (Matrix.pow_apply_nonneg hT.nonneg k y b)] at hy_mul
  have hya : y ≠ a := fun h ↦ by subst h; have := hleast.2 hy_pow; omega
  let f : X → ℝ := fun z ↦ if z = a then 1 else 0
  have hlip_le : lipConst T f ≤ 1 :=
    (lipConst_le_iff zero_le_one).mpr fun _ _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hκ_pos : 0 < κ := by linarith
  let t : ℝ := min (1 / 4) ((κ - 2) / (4 * κ))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
  have ht_quarter : t ≤ 1 / 4 := min_le_left _ _
  have ht_frac : t ≤ (κ - 2) / (4 * κ) := min_le_right _ _
  have hf_nn : ∀ z : X, 0 ≤ f z := fun _ ↦ by dsimp only [f]; split_ifs <;> norm_num
  have hsa : Real.exp (-t) ≤ semigroup T t f a := by
    simpa [f] using exp_neg_mul_le_semigroup hT.nonneg ht_pos.le hf_nn a
  have hsy : Real.exp (-t) ≤ 1 - semigroup T t f y := by
    have hg_nn : ∀ z : X, 0 ≤ ((fun _ : X ↦ (1 : ℝ)) - f) z := fun _ ↦ by
      simp only [Pi.sub_apply, f]; split_ifs <;> norm_num
    have hg := exp_neg_mul_le_semigroup hT.nonneg ht_pos.le hg_nn y
    rw [semigroup_sub, semigroup_const hT] at hg; simpa [f, hya] using hg
  have hdiff_le : 1 - 2 * t ≤ Real.exp (-κ * t) := by
    calc 1 - 2 * t ≤ 2 * Real.exp (-t) - 1 := by linarith [Real.add_one_le_exp (-t)]
      _ ≤ semigroup T t f a - semigroup T t f y := by linarith
      _ ≤ lipConst T (semigroup T t f) :=
          (le_abs_self _).trans (abs_sub_le_lipConst (semigroup T t f) hay)
      _ ≤ Real.exp (-κ * t) * lipConst T f := hOR t ht_pos.le f
      _ ≤ Real.exp (-κ * t) := by
          simpa using mul_le_mul_of_nonneg_left hlip_le (Real.exp_nonneg _)
  have hprod_le : (1 - 2 * t) * (1 + κ * t) ≤ 1 := by
    calc (1 - 2 * t) * (1 + κ * t)
        ≤ (1 - 2 * t) * Real.exp (κ * t) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (κ * t)]) (by linarith)
      _ ≤ Real.exp (-κ * t) * Real.exp (κ * t) :=
          mul_le_mul_of_nonneg_right hdiff_le (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, show -κ * t + κ * t = 0 by ring, Real.exp_zero]
  have hkt : 2 * κ * t ≤ (κ - 2) / 2 := by
    calc 2 * κ * t ≤ 2 * κ * ((κ - 2) / (4 * κ)) :=
          mul_le_mul_of_nonneg_left ht_frac (by positivity)
      _ = (κ - 2) / 2 := by field_simp [hκ_pos.ne']; ring
  nlinarith

/-- On a nontrivial finite state space, the set of valid Ollivier–Ricci curvature lower bounds of an
irreducible row-stochastic matrix $T$ has `ollivierRicciCurvature T` as its greatest element. -/
theorem isGreatest_ollivierRicciCurvature [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) :
    IsGreatest {κ : ℝ | HasOllivierRicciCurvature T κ} (ollivierRicciCurvature T) := by
  have hne : {κ : ℝ | HasOllivierRicciCurvature T κ}.Nonempty :=
    ⟨-2, hasOllivierRicciCurvature_neg_two hT⟩
  have hbdd : BddAbove {κ : ℝ | HasOllivierRicciCurvature T κ} :=
    ⟨2, fun _ hκ ↦ le_two_of_hasOllivierRicciCurvature hT hIrr hκ⟩
  have hclosed : IsClosed {κ : ℝ | HasOllivierRicciCurvature T κ} := by
    have heq : {κ : ℝ | HasOllivierRicciCurvature T κ} =
        ⋂ (t : ℝ) (_ : 0 ≤ t) (f : X → ℝ),
          {κ : ℝ | lipConst T (semigroup T t f) ≤ Real.exp (-κ * t) * lipConst T f} := by
      ext κ; simp
    rw [heq]
    refine isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun f ↦ isClosed_le continuous_const ?_
    exact (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const)).mul
      continuous_const
  rw [ollivierRicciCurvature_def]
  exact ⟨hclosed.csSup_mem hne hbdd, fun _ hκ ↦ le_csSup hbdd hκ⟩

/-- Attainment of `ollivierRicciCurvature T` on a nontrivial irreducible Markov chain. -/
theorem hasOllivierRicciCurvature_ollivierRicciCurvature [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) :
    HasOllivierRicciCurvature T (ollivierRicciCurvature T) :=
  (isGreatest_ollivierRicciCurvature hT hIrr).1

/-- Universal lower bound `-2 ≤ ollivierRicciCurvature T` on a nontrivial irreducible Markov chain.
-/
theorem neg_two_le_ollivierRicciCurvature [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) :
    -2 ≤ ollivierRicciCurvature T :=
  (isGreatest_ollivierRicciCurvature hT hIrr).2 (hasOllivierRicciCurvature_neg_two hT)

/-- Universal upper bound `ollivierRicciCurvature T ≤ 2` on a nontrivial irreducible Markov chain.
-/
theorem ollivierRicciCurvature_le_two [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) :
    ollivierRicciCurvature T ≤ 2 :=
  le_two_of_hasOllivierRicciCurvature hT hIrr (isGreatest_ollivierRicciCurvature hT hIrr).1

/-- Equivalence `κ ≤ ollivierRicciCurvature T ↔ HasOllivierRicciCurvature T κ` on a nontrivial
irreducible Markov chain. -/
theorem le_ollivierRicciCurvature_iff [Nontrivial X]
    {T : Matrix X X ℝ} (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) (κ : ℝ) :
    κ ≤ ollivierRicciCurvature T ↔ HasOllivierRicciCurvature T κ :=
  ⟨fun hle ↦ (isGreatest_ollivierRicciCurvature hT hIrr).1.mono hle,
    fun h ↦ (isGreatest_ollivierRicciCurvature hT hIrr).2 h⟩

private lemma semigroup_rankOne_apply {π : X → ℝ} (hπ : IsProbDist π) (t : ℝ) (f : X → ℝ)
    (x : X) :
    semigroup (Matrix.of fun _ y ↦ π y) t f x =
      Real.exp (-t) * f x + (1 - Real.exp (-t)) * expectation π f := by
  let T : Matrix X X ℝ := Matrix.of fun _ y ↦ π y
  have hT : IsStochasticMatrix T := ⟨fun _ y ↦ hπ.nonneg y, fun _ ↦ hπ.sum_eq_one⟩
  have hiter : ∀ k : ℕ, stepIter T (k + 1) f = fun _ ↦ expectation π f := fun k ↦ by
    induction k with
    | zero => ext z; rw [stepIter_succ', stepIter_zero]; rfl
    | succ m ih => ext z; rw [stepIter_succ', ih]; simp_rw [← Finset.sum_mul, hT.row_sum z, one_mul]
  have hdiff : stepIter T 0 (fun z ↦ f z - expectation π f) x = f x - expectation π f ∧
      ∀ k : ℕ, stepIter T (k + 1) (fun z ↦ f z - expectation π f) x = 0 := by
    refine ⟨rfl, fun k ↦ ?_⟩
    have hsub : (fun z ↦ f z - expectation π f) = f + (-1 : ℝ) • fun _ ↦ expectation π f :=
      funext fun _ ↦ by simp [sub_eq_add_neg]
    rw [hsub, stepIter_add_fun, stepIter_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hiter k, stepIter_const hT (k + 1) (expectation π f) x]; ring
  have hg : semigroup T t (fun z ↦ f z - expectation π f) x =
      Real.exp (-t) * (f x - expectation π f) := by
    rw [semigroup_apply, ← (summable_semigroup_series T t _ x).sum_add_tsum_nat_add 1]
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
      hdiff.1, hdiff.2, mul_zero, tsum_zero, add_zero]
  have hsplit : f = (fun z ↦ f z - expectation π f) + fun _ ↦ expectation π f :=
    funext fun _ ↦ by simp
  conv_lhs => rw [hsplit]
  rw [semigroup_add_fun, Pi.add_apply, hg, semigroup_const hT t (expectation π f)]; ring

/-- Non-vacuity positive-curvature witness: for any probability distribution $\pi$, the rank-one
transition matrix $T(x, y) = \pi(y)$ satisfies `HasBakryEmeryCurvature` with $\kappa = 1 / 2 > 0$.
-/
theorem hasBakryEmeryCurvature_rankOne_half {π : X → ℝ} (hπ : IsProbDist π) :
    HasBakryEmeryCurvature (Matrix.of fun _ y ↦ π y) (1 / 2) := by
  let T : Matrix X X ℝ := Matrix.of fun _ y ↦ π y
  intro t ht f x
  have hexp2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hlhs : carreDuChamp T (semigroup T t f) x = Real.exp (-2 * t) * carreDuChamp T f x := by
    rw [carreDuChamp_apply, carreDuChamp_apply, ← mul_assoc, mul_comm (Real.exp (-2 * t)),
      mul_assoc, Finset.mul_sum (a := Real.exp (-2 * t))]
    refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun y _ ↦ ?_)
    rw [semigroup_rankOne_apply hπ t f y, semigroup_rankOne_apply hπ t f x, hexp2]; ring
  rw [hlhs, semigroup_rankOne_apply hπ t (carreDuChamp T f) x,
    show -2 * (1 / 2 : ℝ) * t = -t by ring, hexp2, mul_add]
  have h1 : 0 ≤ 1 - Real.exp (-t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have h2 : 0 ≤ expectation π (carreDuChamp T f) :=
    expectation_nonneg hπ.nonneg fun _ ↦ carreDuChamp_nonneg (fun w ↦ hπ.nonneg w) f
  linarith [mul_nonneg (Real.exp_nonneg (-t)) (mul_nonneg h1 h2)]

/-- Non-vacuity positive-curvature witness: for any probability distribution $\pi$, the rank-one
transition matrix $T(x, y) = \pi(y)$ satisfies `HasOllivierRicciCurvature` with $\kappa = 1 > 0$. -/
theorem hasOllivierRicciCurvature_rankOne_one {π : X → ℝ} (hπ : IsProbDist π) :
    HasOllivierRicciCurvature (Matrix.of fun _ y ↦ π y) 1 := by
  let T : Matrix X X ℝ := Matrix.of fun _ y ↦ π y
  intro t _ f
  have hfn : semigroup T t f =
      fun x ↦ Real.exp (-t) * f x + (1 - Real.exp (-t)) * expectation π f :=
    funext fun x ↦ semigroup_rankOne_apply hπ t f x
  rw [hfn, lipConst_add_const, lipConst_const_mul, abs_of_pos (Real.exp_pos (-t)), neg_one_mul]

end OllivierRicciCurvature

end Papers.arxiv_2503_02793

end
