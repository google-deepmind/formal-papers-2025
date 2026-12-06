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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Functional Inequality Constants, Discrete Herbst, Extremizers, and Regularity Theorems

Optimal functional-inequality constants, sub-Gaussian concentration under the modified log-Sobolev
inequality, graph-diameter bounds, Euler–Lagrange structure and existence of log-Sobolev
extremizers, two-state swap rigidity, and the intrinsic regularity and LSI/MLSI equivalence theorems
under standard Lean axioms, formalizing Justin Salez and Pierre Youssef, *Intrinsic regularity in
the discrete log-Sobolev inequality* (`arXiv:2503.02793`):

1. **Optimal functional-inequality constants**: $\mathrm{t}_{\mathrm{LS}}$,
   $\mathrm{t}_{\mathrm{MLS}}$, and $\mathrm{t}_{\mathrm{rel}}$, their finiteness, `IsLeast`
   attainment, continuous extension of LSI to nonnegative observables, subsingleton vanishing,
   strict positivity on nontrivial spaces, comparison with `Matrix.poincareConst` and
   `Matrix.spectralGap`, universal chain $2\mathrm{t}_{\mathrm{rel}} \le 4\mathrm{t}_{\mathrm{MLS}}
   \le \mathrm{t}_{\mathrm{LS}}$, and the Dirac-mass bound
   $\log(1 / \pi(x)) \le \mathrm{t}_{\mathrm{LS}}$.
2. **Discrete Herbst concentration and graph diameter**: exponential convexity bound, sub-Gaussian
   MGF and tail bounds under MLSI, Lipschitz oscillation bound, and the diameter estimate
   $\mathrm{diam} \le \sqrt{2}\,\mathrm{t}_{\mathrm{LS}}$.
3. **Structure and existence of LSI extremizers, and two-state swap rigidity**: Euler–Lagrange
   equation $\mathrm{t}_{\mathrm{LS}}\,\mathcal{L} g + 2 g \log g = 0$, compactness-and-support
   existence of non-constant strictly positive extremizers whenever
   $2\mathrm{t}_{\mathrm{rel}} < \mathrm{t}_{\mathrm{LS}}$, and exact evaluation and extremizer
   constancy on two-state swap chains.
4. **Intrinsic regularity and LSI/MLSI equivalence**: $\mathrm{Lip}(\log f) \le 14 \log d$ for
   every positive LSI extremizer $f$, and $4\mathrm{t}_{\mathrm{MLS}} \le \mathrm{t}_{\mathrm{LS}}
   \le 15\mathrm{t}_{\mathrm{MLS}} \log d$ whenever $2 \le d$ (plus the `max d 2` and
   `3 ≤ |X|` forms).

## Main declarations

* `Papers.arxiv_2503_02793.invLogSobolevConst`,
  `Papers.arxiv_2503_02793.invModLogSobolevConst`,
  `Papers.arxiv_2503_02793.relaxationTime`,
  `Papers.arxiv_2503_02793.isLeast_invLogSobolevConst`,
  `Papers.arxiv_2503_02793.isLeast_invModLogSobolevConst`,
  `Papers.arxiv_2503_02793.isLeast_relaxationTime`.
* `Papers.arxiv_2503_02793.relaxationTime_le_two_mul_invModLogSobolevConst`,
  `Papers.arxiv_2503_02793.four_mul_invModLogSobolevConst_le_invLogSobolevConst`,
  `Papers.arxiv_2503_02793.two_mul_relaxationTime_le_invLogSobolevConst`,
  `Papers.arxiv_2503_02793.log_inv_prob_le_invLogSobolevConst`.
* `Papers.arxiv_2503_02793.expectation_exp_mul_le_of_lipConst_le_one`,
  `Papers.arxiv_2503_02793.graphDiam_le_sqrt_two_mul_invLogSobolevConst`.
* `Papers.arxiv_2503_02793.lsi_extremizer_euler_lagrange`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_eq_of_no_nonconst_extremizer`,
  `Papers.arxiv_2503_02793.const_of_lsi_extremizer_of_isTwoStateSwap`.
* `Papers.arxiv_2503_02793.lipConst_log_le_of_lsi_extremizer`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_bounds`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_bounds_max_two`,
  `Papers.arxiv_2503_02793.invLogSobolevConst_bounds_of_three_le_card`.

## Source correspondence

* `main.tex`, Section 1 (lines 75–94, 110–120): definitions of
  $\mathrm{t}_{\mathrm{LS}}$ and $\mathrm{t}_{\mathrm{MLS}}$, equation (6),
  Theorem 1, and Theorem 2.
* `main.tex`, Section 2.1 (lines 180–244) and Section 2.2
  (lines 246–261): Lemma 1, Lemma 2, equation (14), and proofs of Theorems 1 and 2.
-/

public section

open scoped BigOperators Matrix NNReal Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2503_02793

private lemma tendsto_finset_sum_nat {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ) (l : ι → ℝ)
    (hu : ∀ i ∈ s, Tendsto (u i) atTop (𝓝 (l i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, u i n) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  revert hu
  refine Finset.induction_on s ?_ ?_
  · intro _; simp
  · intro a s' ha ih hu
    simp_rw [Finset.sum_insert ha]
    exact (hu a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

/-! ### 1. Optimal functional-inequality constants -/

section FunctionalConstants

variable {X : Type*} [Fintype X]

/-- Inverse log-Sobolev constant $\mathrm{t}_{\mathrm{LS}}(T, \pi)$, defined as the infimum of
nonnegative $c$ such that $\mathrm{Ent}_\pi(f) \le c\,\mathcal{E}(\sqrt{f})$ for all positive
$f : X \to (0, \infty)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def invLogSobolevConst (T : Matrix X X ℝ) (π : X → ℝ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
    entropy π f ≤ c * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))}

/-- Definitional unfolding of `invLogSobolevConst`. -/
lemma invLogSobolevConst_def (T : Matrix X X ℝ) (π : X → ℝ) :
    invLogSobolevConst T π =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
        entropy π f ≤ c * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))} := rfl

/-- Inverse modified log-Sobolev constant $\mathrm{t}_{\mathrm{MLS}}(T, \pi)$, defined as the
infimum of nonnegative $c$ such that
$\mathrm{Ent}_\pi(f) \le c\,\mathcal{E}^{\mathrm{gen}}_T(f, \log f) =
-c\,\mathbf{E}_\pi[(\mathcal{L}_T f)\log f]$ for all positive $f : X \to (0, \infty)$
(which coincides with `dirichletForm T π f (Real.log ∘ f)` under reversibility). -/
@[expose, nolint defsWithUnderscore]
noncomputable def invModLogSobolevConst (T : Matrix X X ℝ) (π : X → ℝ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
    entropy π f ≤ c * genDirichletForm T π f (fun x ↦ Real.log (f x))}

/-- Definitional unfolding of `invModLogSobolevConst`. -/
lemma invModLogSobolevConst_def (T : Matrix X X ℝ) (π : X → ℝ) :
    invModLogSobolevConst T π =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
        entropy π f ≤ c * genDirichletForm T π f (fun x ↦ Real.log (f x))} := rfl

/-- Relaxation time (Poincaré constant) $\mathrm{t}_{\mathrm{rel}}(T, \pi)$, defined as the
infimum of nonnegative $c$ such that $\mathrm{Var}_\pi(f) \le c\,\mathcal{E}(f)$ for all
$f : X \to \mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def relaxationTime (T : Matrix X X ℝ) (π : X → ℝ) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, l2Var π f ≤ c * dirichletEnergy T π f}

/-- Definitional unfolding of `relaxationTime`. -/
lemma relaxationTime_def (T : Matrix X X ℝ) (π : X → ℝ) :
    relaxationTime T π =
      sInf {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, l2Var π f ≤ c * dirichletEnergy T π f} := rfl

private lemma dirichletEnergy_const_mul (T : Matrix X X ℝ) (π : X → ℝ) (c : ℝ) (f : X → ℝ) :
    dirichletEnergy T π (fun x ↦ c * f x) = c ^ 2 * dirichletEnergy T π f := by
  rw [dirichletEnergy_def, dirichletForm_def,
    show (fun x ↦ c * f x) = c • f from rfl, carreDuChampBilin_smul_left,
    carreDuChampBilin_smul_right, expectation_smul, expectation_smul, ← mul_assoc, ← sq]
  rfl

private lemma dirichletEnergy_add_const {T : Matrix X X ℝ} (π : X → ℝ) (f : X → ℝ) (c : ℝ) :
    dirichletEnergy T π (fun x ↦ f x + c) = dirichletEnergy T π f := by
  simp only [dirichletEnergy_apply, carreDuChamp_apply, expectation_apply, add_sub_add_right_eq_sub]

private lemma dirichletEnergy_sub_const' (T : Matrix X X ℝ) (π : X → ℝ) (f : X → ℝ) (c : ℝ) :
    dirichletEnergy T π (fun x ↦ f x - c) = dirichletEnergy T π f := by
  simp only [sub_eq_add_neg, dirichletEnergy_add_const]

private lemma continuous_dirichletEnergy (T : Matrix X X ℝ) (π : X → ℝ) :
    Continuous (dirichletEnergy T π) := by
  have heq : dirichletEnergy T π =
      fun f ↦ ∑ x : X, π x * ((1 / 2 : ℝ) * ∑ y : X, T x y * (f y - f x) ^ 2) := by
    ext f; simp [dirichletEnergy_apply, expectation_apply, carreDuChamp_apply]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun x _ ↦
    continuous_const.mul (continuous_const.mul (continuous_finsetSum Finset.univ fun y _ ↦
      continuous_const.mul (((continuous_apply y).sub (continuous_apply x)).pow 2)))

private lemma continuous_expectation (π : X → ℝ) : Continuous (expectation π) :=
  continuous_finsetSum Finset.univ fun x _ ↦ continuous_const.mul (continuous_apply x)

private lemma l2Var_eq_expectation_sub_sq {π : X → ℝ} (hπ : IsProbDist π) (f : X → ℝ) :
    l2Var π f = expectation π (fun x ↦ (f x - expectation π f) ^ 2) := by
  rw [l2Var_eq_l2Inner_sub_mean hπ, l2Inner_def, expectation_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hmean : l2Inner π f (fun _ ↦ 1) = expectation π f := by
    simp [l2Inner_def, expectation_apply]
  rw [hmean, sq]

private lemma l2Var_eq_expectation_sq_sub_sq (π : X → ℝ) (f : X → ℝ) :
    l2Var π f = expectation π (fun x ↦ f x ^ 2) - expectation π f ^ 2 := by
  rw [l2Var_def, l2Inner_def, l2Inner_def, expectation_apply, expectation_apply]
  simp_rw [mul_one, sq]

private lemma expectation_sq_pos_of_pos {π : X → ℝ} (hpos : ∀ x, 0 < π x)
    {g : X → ℝ} (hg : ∃ x, g x ≠ 0) : 0 < expectation π (fun x ↦ g x ^ 2) := by
  rcases hg with ⟨x₀, hx₀⟩
  rw [expectation_apply]
  exact (mul_pos (hpos x₀) (sq_pos_of_ne_zero hx₀)).trans_le
    (Finset.single_le_sum (fun x _ ↦ mul_nonneg (hpos x).le (sq_nonneg (g x)))
      (Finset.mem_univ x₀))

private lemma l2Var_const_mul (π : X → ℝ) (c : ℝ) (f : X → ℝ) :
    l2Var π (fun x ↦ c * f x) = c ^ 2 * l2Var π f :=
  l2Var_smul π c f

private lemma one_add_mul_log_ge_self {s : ℝ} (hs : 0 ≤ s) :
    s ≤ (1 + s) * Real.log (1 + s) := by
  let F : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t
  have hd (t : ℝ) (ht : 0 ≤ t) : HasDerivAt F (Real.log (1 + t)) t := by
    have h1 : 0 < 1 + t := by linarith
    have hd1 : HasDerivAt (fun u ↦ 1 + u) 1 t := by simpa using (hasDerivAt_id t).const_add 1
    have hd2 : HasDerivAt (fun u ↦ Real.log (1 + u)) ((1 + t)⁻¹ * 1) t :=
      (Real.hasDerivAt_log h1.ne').comp t hd1
    refine ((hd1.mul hd2).sub (hasDerivAt_id t)).congr_deriv ?_
    field_simp [h1.ne']; ring
  have hmono : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hd t ht0).deriv]
        exact Real.log_nonneg (by linarith)
  have h0 : F 0 ≤ F s := hmono Set.self_mem_Ici hs hs
  dsimp only [F] at h0
  simp only [add_zero, Real.log_one, mul_zero, sub_zero] at h0
  linarith

private lemma two_mul_sq_add_one_mul_log_le {t : ℝ} (ht : -1 < t) :
    2 * (1 + t) ^ 2 * Real.log (1 + t) ≤ 2 * t + 3 * t ^ 2 + (2 / 3 : ℝ) * t ^ 3 := by
  let g : ℝ → ℝ := fun u ↦ 2 * u + 3 * u ^ 2 + (2 / 3 : ℝ) * u ^ 3 -
    2 * (1 + u) ^ 2 * Real.log (1 + u)
  let g' : ℝ → ℝ := fun u ↦ 4 * u + 2 * u ^ 2 - 4 * (1 + u) * Real.log (1 + u)
  have hg_deriv (u : ℝ) (hu : -1 < u) : HasDerivAt g (g' u) u := by
    have h1 : 0 < 1 + u := by linarith
    have hd1 : HasDerivAt (fun v ↦ 1 + v) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hdlog : HasDerivAt (fun v ↦ Real.log (1 + v)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log h1.ne').comp u hd1
    have hdpow : HasDerivAt (fun v ↦ 2 * (1 + v) ^ 2) (4 * (1 + u)) u := by
      have hsq : HasDerivAt (fun v ↦ (1 + v) ^ 2) (2 * (1 + u) ^ 1 * 1) u :=
        (hasDerivAt_pow 2 (1 + u)).comp u hd1
      exact (hsq.const_mul 2).congr_deriv (by ring)
    have hdpoly : HasDerivAt (fun v ↦ 2 * v + 3 * v ^ 2 + (2 / 3 : ℝ) * v ^ 3)
        (2 + 6 * u + 2 * u ^ 2) u := by
      have h1' : HasDerivAt (fun v : ℝ ↦ 2 * v) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      have h2' : HasDerivAt (fun v : ℝ ↦ 3 * v ^ 2) (6 * u) u :=
        ((hasDerivAt_pow 2 u).const_mul 3).congr_deriv (by ring)
      have h3' : HasDerivAt (fun v : ℝ ↦ (2 / 3 : ℝ) * v ^ 3) (2 * u ^ 2) u :=
        ((hasDerivAt_pow 3 u).const_mul (2 / 3 : ℝ)).congr_deriv (by ring)
      exact (h1'.add h2').add h3'
    refine (hdpoly.sub (hdpow.mul hdlog)).congr_deriv ?_
    dsimp only [g']; field_simp [h1.ne']; ring
  have hg'_deriv (u : ℝ) (hu : -1 < u) : HasDerivAt g' (4 * (u - Real.log (1 + u))) u := by
    have h1 : 0 < 1 + u := by linarith
    have hd1 : HasDerivAt (fun v ↦ 1 + v) 1 u := by simpa using (hasDerivAt_id u).const_add 1
    have hdlog : HasDerivAt (fun v ↦ Real.log (1 + v)) ((1 + u)⁻¹ * 1) u :=
      (Real.hasDerivAt_log h1.ne').comp u hd1
    have hdpoly : HasDerivAt (fun v ↦ 4 * v + 2 * v ^ 2) (4 + 4 * u) u := by
      have h1' : HasDerivAt (fun v : ℝ ↦ 4 * v) 4 u := by simpa using (hasDerivAt_id u).const_mul 4
      have h2' : HasDerivAt (fun v : ℝ ↦ 2 * v ^ 2) (4 * u) u :=
        ((hasDerivAt_pow 2 u).const_mul 2).congr_deriv (by ring)
      exact h1'.add h2'
    have hdp : HasDerivAt (fun v ↦ 4 * (1 + v) * Real.log (1 + v))
        (4 * Real.log (1 + u) + 4) u := by
      have hc : HasDerivAt (fun v ↦ 4 * (1 + v)) 4 u := by
        simpa using (hd1.const_mul 4)
      refine (hc.mul hdlog).congr_deriv ?_
      field_simp [h1.ne']
    exact (hdpoly.sub hdp).congr_deriv (by ring)
  have hg'_nonneg (u : ℝ) (hu : -1 < u) : 0 ≤ deriv g' u := by
    rw [(hg'_deriv u hu).deriv]
    have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + u)
    linarith
  have hg'_mono : MonotoneOn g' (Set.Ioi (-1)) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi (-1))
      (fun u hu ↦ (hg'_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ (hg'_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      fun u hu ↦ hg'_nonneg u (interior_subset hu)
  have hg'0 : g' 0 = 0 := by simp [g']
  have hg_nonneg : ∀ u : ℝ, -1 < u → 0 ≤ g u := by
    have hg0 : g 0 = 0 := by simp [g]
    intro u hu
    rcases le_total 0 u with hu0 | hu0
    · have hmono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun v hv ↦ (hg_deriv v
            (by linarith [Set.mem_Ici.mp hv])).continuousAt.continuousWithinAt)
          (fun v hv ↦ (hg_deriv v (by
            have hv0 : 0 ≤ v := interior_subset hv
            linarith [show (-1 : ℝ) < 0 by norm_num])).differentiableAt.differentiableWithinAt)
          fun v hv ↦ by
            have hv0 : 0 ≤ v := interior_subset hv
            have hvm1 : (-1 : ℝ) < v := by linarith [show (-1 : ℝ) < 0 by norm_num, hv0]
            rw [(hg_deriv v hvm1).deriv, ← hg'0]
            exact hg'_mono (by norm_num : (-1 : ℝ) < 0) hvm1 hv0
      have hle : g 0 ≤ g u := hmono Set.self_mem_Ici hu0 hu0
      linarith
    · have hanti : AntitoneOn g (Set.Ioc (-1) 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc (-1) 0)
          (fun v hv ↦ (hg_deriv v hv.1).continuousAt.continuousWithinAt)
          (fun v hv ↦ (hg_deriv v (interior_subset hv).1).differentiableAt.differentiableWithinAt)
          fun v hv ↦ by
            have hvm : v ∈ Set.Ioc (-1) 0 := interior_subset hv
            rw [(hg_deriv v hvm.1).deriv, ← hg'0]
            exact hg'_mono hvm.1 (by norm_num : (-1 : ℝ) < 0) hvm.2
      have hle : g 0 ≤ g u := hanti ⟨hu, hu0⟩ ⟨by norm_num, le_rfl⟩ hu0
      linarith
  have hgt0 := hg_nonneg t ht
  dsimp only [g] at hgt0; linarith

private lemma entropy_one_add_sq_le {π : X → ℝ} (hπ : IsProbDist π) {u : X → ℝ}
    (hu_mean : expectation π u = 0) (hu_gt : ∀ x, -1 < u x)
    {M : ℝ} (hu_le : ∀ x, u x ≤ M) :
    entropy π (fun x ↦ (1 + u x) ^ 2) ≤
      (2 + (2 / 3 : ℝ) * M) * expectation π (fun x ↦ u x ^ 2) := by
  have hsq_mean : expectation π (fun x ↦ (1 + u x) ^ 2) = 1 + expectation π (fun x ↦ u x ^ 2) := by
    simp only [expectation_apply]
    have hpt : ∑ x : X, π x * (1 + u x) ^ 2 =
        ((∑ x : X, π x) + 2 * (∑ x : X, π x * u x)) + ∑ x : X, π x * u x ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpt, hπ.sum_eq_one, show ∑ x : X, π x * u x = expectation π u from rfl, hu_mean]; ring
  have hlog_sq (x : X) :
      (1 + u x) ^ 2 * Real.log ((1 + u x) ^ 2) = 2 * (1 + u x) ^ 2 * Real.log (1 + u x) := by
    rw [Real.log_pow]; push_cast; ring
  have hpt_bound (x : X) : (1 + u x) ^ 2 * Real.log ((1 + u x) ^ 2) ≤
      2 * u x + (3 + (2 / 3 : ℝ) * M) * u x ^ 2 := by
    rw [hlog_sq x]
    have h1 := two_mul_sq_add_one_mul_log_le (hu_gt x)
    have h2 : u x ^ 3 ≤ M * u x ^ 2 := by
      calc u x ^ 3 = u x ^ 2 * u x := by ring
        _ ≤ u x ^ 2 * M := mul_le_mul_of_nonneg_left (hu_le x) (sq_nonneg _)
        _ = M * u x ^ 2 := by ring
    linarith
  have hsum1 : expectation π (fun x ↦ (1 + u x) ^ 2 * Real.log ((1 + u x) ^ 2)) ≤
      (3 + (2 / 3 : ℝ) * M) * expectation π (fun x ↦ u x ^ 2) := by
    calc expectation π (fun x ↦ (1 + u x) ^ 2 * Real.log ((1 + u x) ^ 2))
        ≤ expectation π (fun x ↦ 2 * u x + (3 + (2 / 3 : ℝ) * M) * u x ^ 2) :=
          expectation_mono hπ.nonneg hpt_bound
      _ = 2 * expectation π u + (3 + (2 / 3 : ℝ) * M) * expectation π (fun x ↦ u x ^ 2) := by
          simp only [expectation_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (3 + (2 / 3 : ℝ) * M) * expectation π (fun x ↦ u x ^ 2) := by rw [hu_mean]; ring
  have hs_nn : 0 ≤ expectation π (fun x ↦ u x ^ 2) :=
    expectation_nonneg hπ.nonneg fun x ↦ sq_nonneg _
  have hsum2 := one_add_mul_log_ge_self hs_nn
  rw [entropy_def, hsq_mean]
  linarith

private lemma two_mul_le_exp_sub_neg {u : ℝ} (hu : 0 ≤ u) :
    2 * u ≤ Real.exp u - Real.exp (-u) := by
  let G : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hd (t : ℝ) : HasDerivAt G (Real.exp t + Real.exp (-t) - 2) t := by
    have hd2 : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    have hd3 : HasDerivAt (fun s ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    exact (((Real.hasDerivAt_exp t).sub hd2).sub hd3).congr_deriv (by ring)
  have hmono : Monotone G := monotone_of_deriv_nonneg (fun t ↦ (hd t).differentiableAt) fun t ↦ by
    rw [(hd t).deriv]
    have hsq : 0 ≤ (Real.exp (t / 2) - Real.exp (-(t / 2))) ^ 2 := sq_nonneg _
    have h1 : Real.exp (t / 2) ^ 2 = Real.exp t := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : Real.exp (-(t / 2)) ^ 2 = Real.exp (-t) := by rw [← Real.exp_nat_mul]; ring_nf
    have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  have h0 : G 0 ≤ G u := hmono hu
  dsimp only [G] at h0
  simp only [neg_zero, Real.exp_zero, sub_self, mul_zero] at h0
  linarith

/-- Finiteness of `relaxationTime T π` for an irreducible reversible Markov chain. -/
private lemma bddBelow_relaxationTime_nonempty {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, l2Var π f ≤ c * dirichletEnergy T π f}.Nonempty := by
  have : Nonempty X := hπ.nonempty
  have hγ_pos : 0 < T.poincareConst := Matrix.poincareConst_pos_of_isIrreducible hT hIrr
  refine ⟨(T.poincareConst)⁻¹, (inv_pos.mpr hγ_pos).le, fun f ↦ ?_⟩
  have hvar : T.matrixVar f = l2Var π f := by
    rw [Matrix.matrixVar_def, ← stationary_eq_stationaryDist hT hIrr hπ hrev,
      l2Var_eq_expectation_sub_sq hπ, expectation_apply, expectation_apply]
  have hdir : T.matrixDirichlet f = dirichletEnergy T π f := by
    rw [Matrix.matrixDirichlet_def, ← stationary_eq_stationaryDist hT hIrr hπ hrev,
      dirichletEnergy_apply, expectation_apply, Finset.mul_sum]
    refine Finset.sum_congr (f := fun x : X ↦ (1 / 2 : ℝ) * ∑ y : X, π x * T x y * (f x - f y) ^ 2)
      (g := fun x : X ↦ π x * carreDuChamp T f x) rfl fun x _ ↦ ?_
    rw [carreDuChamp_apply]
    calc (1 / 2 : ℝ) * ∑ y : X, π x * T x y * (f x - f y) ^ 2
        = π x * ((1 / 2 : ℝ) * ∑ y : X, T x y * (f y - f x) ^ 2) := by
          rw [← mul_assoc, mul_comm (π x) (1 / 2 : ℝ), mul_assoc]; congr 1
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = _ := rfl
  have hmul := Matrix.poincareConst_mul_sum_sq_le hT hIrr f
  change T.poincareConst * T.matrixVar f ≤ T.matrixDirichlet f at hmul
  rw [hvar, hdir] at hmul
  rw [inv_mul_eq_div, le_div_iff₀' hγ_pos]
  linarith

/-- Optimal attainment `IsLeast` for `relaxationTime T π`. -/
theorem isLeast_relaxationTime {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, l2Var π f ≤ c * dirichletEnergy T π f}
      (relaxationTime T π) := by
  let S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, l2Var π f ≤ c * dirichletEnergy T π f}
  have hclosed : IsClosed S := by
    have heq : S = Set.Ici 0 ∩ ⋂ f : X → ℝ, {c : ℝ | l2Var π f ≤ c * dirichletEnergy T π f} := by
      ext c; simp [S]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_iInter fun f ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  exact hclosed.isLeast_csInf (bddBelow_relaxationTime_nonempty hT hIrr hπ hrev) ⟨0, fun _ h ↦ h.1⟩

/-- Pointwise evaluation of the Poincaré inequality with `relaxationTime T π`. -/
theorem l2Var_le_relaxationTime_mul {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    (f : X → ℝ) : l2Var π f ≤ relaxationTime T π * dirichletEnergy T π f :=
  (isLeast_relaxationTime hT hIrr hπ hrev).1.2 f

/-- Nonnegativity `0 ≤ relaxationTime T π`. -/
theorem relaxationTime_nonneg {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    0 ≤ relaxationTime T π :=
  (isLeast_relaxationTime hT hIrr hπ hrev).1.1

private lemma compact_unitL2NonnegSphere {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    IsCompact {g : X → ℝ | (∀ x, 0 ≤ g x) ∧ expectation π (fun x ↦ g x ^ 2) = 1} := by
  have hpos := prob_pos hT hIrr hπ hrev
  let B : Set (X → ℝ) := Set.univ.pi fun x ↦ Set.Icc 0 (1 / Real.sqrt (π x))
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  let K : Set (X → ℝ) := {g : X → ℝ | (∀ x, 0 ≤ g x) ∧ expectation π (fun x ↦ g x ^ 2) = 1}
  have hsub : K ⊆ B := fun g ⟨hg0, hg1⟩ x _ ↦ by
    refine ⟨hg0 x, ?_⟩
    have hxsq : g x ^ 2 ≤ 1 / π x := by
      have hterm : π x * g x ^ 2 ≤ 1 := by
        rw [← hg1, expectation_apply]
        exact Finset.single_le_sum (fun y _ ↦ mul_nonneg (hpos y).le (sq_nonneg _))
          (Finset.mem_univ x)
      exact (le_div_iff₀' (hpos x)).mpr hterm
    calc g x = Real.sqrt (g x ^ 2) := (Real.sqrt_sq (hg0 x)).symm
      _ ≤ Real.sqrt (1 / π x) := Real.sqrt_le_sqrt hxsq
      _ = 1 / Real.sqrt (π x) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  have hclosed : IsClosed K := by
    have heq : K = (⋂ x : X, {g : X → ℝ | 0 ≤ g x}) ∩
        {g : X → ℝ | expectation π (fun x ↦ g x ^ 2) = 1} := by
      ext g; simp [K]
    rw [heq]
    refine (isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)).inter ?_
    refine isClosed_eq ?_ continuous_const
    exact continuous_finsetSum Finset.univ fun x _ ↦
      continuous_const.mul ((continuous_apply x).pow 2)
  exact hB.of_isClosed_subset hclosed hsub

private lemma lsi_upper_constant_exists {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
      entropy π f ≤ c * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))}.Nonempty := by
  have hpos := prob_pos hT hIrr hπ hrev
  let K : Set (X → ℝ) := {g : X → ℝ | (∀ x, 0 ≤ g x) ∧ expectation π (fun x ↦ g x ^ 2) = 1}
  let Sfar : Set (X → ℝ) :=
    {g ∈ K | ∃ x : X, (1 / 2 : ℝ) * expectation π g ≤ |g x - expectation π g|}
  have hK_cp : IsCompact K := compact_unitL2NonnegSphere hT hIrr hπ hrev
  have hSfar_closed : IsClosed {g : X → ℝ |
      ∃ x : X, (1 / 2 : ℝ) * expectation π g ≤ |g x - expectation π g|} := by
    have heq : {g : X → ℝ | ∃ x : X, (1 / 2 : ℝ) * expectation π g ≤ |g x - expectation π g|} =
        ⋃ x : X, {g : X → ℝ | (1 / 2 : ℝ) * expectation π g ≤ |g x - expectation π g|} := by
      ext g; simp
    rw [heq]
    exact isClosed_iUnion_of_finite fun x ↦
      isClosed_le (continuous_const.mul (continuous_expectation π))
        ((continuous_apply x).sub (continuous_expectation π)).abs
  have hSfar_cp : IsCompact Sfar := hK_cp.inter_right hSfar_closed
  have hSfar_pos : ∀ g ∈ Sfar, 0 < dirichletEnergy T π g := fun g ⟨⟨hg0, hg1⟩, x, hx⟩ ↦ by
    refine lt_of_le_of_ne (dirichletEnergy_nonneg hT.nonneg hπ.nonneg g) (Ne.symm fun h0 ↦ ?_)
    obtain ⟨c, rfl⟩ := (dirichletEnergy_eq_zero_iff_const hT hIrr hπ hrev g).mp h0
    have hmean : expectation π (fun _ ↦ c) = c := expectation_const hπ c
    have hc1 : c = 1 := by
      have hsq : c ^ 2 = 1 := by
        rw [expectation_const hπ (c ^ 2)] at hg1; exact hg1
      nlinarith [hg0 x]
    rw [hmean, hc1] at hx
    norm_num at hx
  let ratio : (X → ℝ) → ℝ := fun g ↦ entropy π (fun x ↦ g x ^ 2) / dirichletEnergy T π g
  have hratio_cont : ContinuousOn ratio Sfar := by
    refine ContinuousOn.div ?_ (continuous_dirichletEnergy T π).continuousOn
      fun g hg ↦ (hSfar_pos g hg).ne'
    exact ((continuous_entropy π).comp
      (continuous_pi fun x ↦ (continuous_apply x).pow 2)).continuousOn
  obtain ⟨Mfar, hMfar_nn, hMfar_ge⟩ : ∃ Mfar : ℝ, 0 ≤ Mfar ∧ ∀ g ∈ Sfar, ratio g ≤ Mfar := by
    by_cases hne : Sfar.Nonempty
    · obtain ⟨gmax, hgmax, hmax⟩ := hSfar_cp.exists_isMaxOn hne hratio_cont
      have hnn : 0 ≤ ratio gmax := div_nonneg
        (entropy_nonneg hπ fun x ↦ sq_nonneg _) (dirichletEnergy_nonneg hT.nonneg hπ.nonneg gmax)
      exact ⟨ratio gmax, hnn, fun g hg ↦ hmax hg⟩
    · exact ⟨0, le_rfl, fun g hg ↦ absurd ⟨g, hg⟩ hne⟩
  let C : ℝ := max (3 * relaxationTime T π) Mfar
  have hC_nn : 0 ≤ C := le_max_of_le_right hMfar_nn
  refine ⟨C, hC_nn, fun f hf_pos ↦ ?_⟩
  let g : X → ℝ := fun x ↦ Real.sqrt (f x)
  have hg_sq (x : X) : g x ^ 2 = f x := Real.sq_sqrt (hf_pos x).le
  have hN_pos : 0 < expectation π (fun x ↦ g x ^ 2) := by
    obtain ⟨x₀⟩ := hπ.nonempty
    exact expectation_sq_pos_of_pos hpos ⟨x₀, (Real.sqrt_pos.mpr (hf_pos x₀)).ne'⟩
  let N : ℝ := Real.sqrt (expectation π (fun x ↦ g x ^ 2))
  have hN_sq : N ^ 2 = expectation π (fun x ↦ g x ^ 2) := Real.sq_sqrt hN_pos.le
  have hN_gt0 : 0 < N := Real.sqrt_pos.mpr hN_pos
  let g₀ : X → ℝ := fun x ↦ N⁻¹ * g x
  have hg₀_mem : g₀ ∈ K := by
    refine ⟨fun x ↦ mul_nonneg (inv_nonneg.mpr hN_gt0.le) (Real.sqrt_nonneg _), ?_⟩
    have hpt (x : X) : g₀ x ^ 2 = (N ^ 2)⁻¹ * g x ^ 2 := by simp only [g₀]; ring
    simp_rw [hpt]
    rw [expectation_const_mul, ← hN_sq, inv_mul_cancel₀ (sq_pos_of_pos hN_gt0).ne']
  have hg₀_lsi : entropy π (fun x ↦ g₀ x ^ 2) ≤ C * dirichletEnergy T π g₀ := by
    by_cases hfar : g₀ ∈ Sfar
    · have h1 := hMfar_ge g₀ hfar
      rw [div_le_iff₀ (hSfar_pos g₀ hfar)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (dirichletEnergy_nonneg hT.nonneg hπ.nonneg g₀))
    · have hnear : ∀ x : X, |g₀ x - expectation π g₀| < (1 / 2 : ℝ) * expectation π g₀ := by
        by_contra! hnot
        exact hfar ⟨hg₀_mem, hnot⟩
      have hm_pos : 0 < expectation π g₀ := by
        obtain ⟨x₀⟩ := hπ.nonempty
        linarith [abs_nonneg (g₀ x₀ - expectation π g₀), hnear x₀]
      let m : ℝ := expectation π g₀
      let u : X → ℝ := fun x ↦ g₀ x / m - 1
      have hu_mean : expectation π u = 0 := by
        have hfn : u = (fun x ↦ m⁻¹ * g₀ x) - fun _ ↦ (1 : ℝ) := by
          ext x; simp [u, div_eq_inv_mul]
        rw [hfn, expectation_sub, expectation_const_mul, expectation_const hπ 1,
          show expectation π g₀ = m from rfl, inv_mul_cancel₀ hm_pos.ne', sub_self]
      have hu_abs (x : X) : |u x| < 1 / 2 := by
        have h1 : |u x| = |g₀ x - m| / m := by
          rw [show u x = (g₀ x - m) / m by dsimp only [u]; rw [div_sub_one hm_pos.ne'], abs_div,
            abs_of_pos hm_pos]
        rw [h1, div_lt_iff₀ hm_pos]
        linarith [hnear x]
      have hu_gt (x : X) : -1 < u x := by linarith [(abs_lt.mp (hu_abs x)).1]
      have hu_le (x : X) : u x ≤ 1 / 2 := (abs_lt.mp (hu_abs x)).2.le
      have hg₀_eq (x : X) : g₀ x ^ 2 = m ^ 2 * (1 + u x) ^ 2 := by
        have h : g₀ x = m * (1 + u x) := by
          dsimp only [u]; rw [add_sub_cancel, mul_div_cancel₀ _ hm_pos.ne']
        rw [h]; ring
      have hu_sq_eq : m ^ 2 * expectation π (fun x ↦ u x ^ 2) = l2Var π g₀ := by
        rw [l2Var_eq_expectation_sub_sq hπ, ← expectation_const_mul]
        congr 1; ext x
        have h : m * u x = g₀ x - m := by
          dsimp only [u]; rw [mul_sub, mul_div_cancel₀ _ hm_pos.ne', mul_one]
        calc m ^ 2 * u x ^ 2 = (m * u x) ^ 2 := by ring
          _ = (g₀ x - m) ^ 2 := by rw [h]
      simp_rw [hg₀_eq]
      rw [entropy_const_mul π (sq_nonneg m)]
      calc m ^ 2 * entropy π (fun x ↦ (1 + u x) ^ 2)
          ≤ m ^ 2 * ((2 + (2 / 3 : ℝ) * (1 / 2 : ℝ)) * expectation π (fun x ↦ u x ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (entropy_one_add_sq_le hπ hu_mean hu_gt hu_le) (sq_nonneg m)
        _ ≤ 3 * (m ^ 2 * expectation π (fun x ↦ u x ^ 2)) := by
            nlinarith [expectation_nonneg hπ.nonneg fun x ↦ sq_nonneg (u x), sq_nonneg m]
        _ = 3 * l2Var π g₀ := by rw [hu_sq_eq]
        _ ≤ 3 * (relaxationTime T π * dirichletEnergy T π g₀) :=
            mul_le_mul_of_nonneg_left (l2Var_le_relaxationTime_mul hT hIrr hπ hrev g₀) (by norm_num)
        _ ≤ C * dirichletEnergy T π g₀ := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _)
              (dirichletEnergy_nonneg hT.nonneg hπ.nonneg g₀)
  have hf_eq (x : X) : f x = N ^ 2 * g₀ x ^ 2 := by
    rw [← hg_sq x]; simp only [g₀]; field_simp [hN_gt0.ne']
  have hg_eq : g = fun x ↦ N * g₀ x := by ext x; simp only [g₀]; field_simp [hN_gt0.ne']
  have hE_eq : dirichletEnergy T π g = N ^ 2 * dirichletEnergy T π g₀ := by
    rw [hg_eq]; exact dirichletEnergy_const_mul T π N g₀
  calc entropy π f
      = N ^ 2 * entropy π (fun x ↦ g₀ x ^ 2) := by
        rw [show f = fun x ↦ N ^ 2 * g₀ x ^ 2 from funext hf_eq]
        exact entropy_const_mul π (sq_nonneg N) _
    _ ≤ N ^ 2 * (C * dirichletEnergy T π g₀) := mul_le_mul_of_nonneg_left hg₀_lsi (sq_nonneg N)
    _ = C * (N ^ 2 * dirichletEnergy T π g₀) := by ring
    _ = C * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := by
        change C * (N ^ 2 * dirichletEnergy T π g₀) = C * dirichletEnergy T π g
        rw [hE_eq]

/-- Optimal attainment `IsLeast` for `invLogSobolevConst T π`. -/
theorem isLeast_invLogSobolevConst {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
      entropy π f ≤ c * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))}
      (invLogSobolevConst T π) := by
  let S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
    entropy π f ≤ c * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))}
  have hclosed : IsClosed S := by
    have heq : S = Set.Ici 0 ∩ ⋂ (f : X → ℝ) (_ : ∀ x, 0 < f x),
        {c : ℝ | entropy π f ≤ c * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))} := by
      ext c; simp [S]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  exact hclosed.isLeast_csInf (lsi_upper_constant_exists hT hIrr hπ hrev) ⟨0, fun _ h ↦ h.1⟩

/-- Pointwise evaluation of the log-Sobolev inequality with `invLogSobolevConst T π` for
strictly positive `f`. -/
theorem entropy_le_invLogSobolevConst_mul {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    entropy π f ≤ invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) :=
  (isLeast_invLogSobolevConst hT hIrr hπ hrev).1.2 f hf

/-- Nonnegativity `0 ≤ invLogSobolevConst T π`. -/
theorem invLogSobolevConst_nonneg {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    0 ≤ invLogSobolevConst T π :=
  (isLeast_invLogSobolevConst hT hIrr hπ hrev).1.1

/-- Continuous extension of the log-Sobolev inequality to all nonnegative functions `0 ≤ f`. -/
theorem entropy_le_invLogSobolevConst_mul_of_nonneg {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hf : ∀ x, 0 ≤ f x) :
    entropy π f ≤ invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)) := by
  let fseq : ℕ → X → ℝ := fun n x ↦ f x + 1 / ((n : ℝ) + 1)
  have hfseq_pos (n : ℕ) (x : X) : 0 < fseq n x := by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith [hf x]
  have hle (n : ℕ) :
      entropy π (fseq n) ≤
        invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (fseq n x)) :=
    entropy_le_invLogSobolevConst_mul hT hIrr hπ hrev (hfseq_pos n)
  have hinv_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hfseq_tend : Tendsto fseq atTop (𝓝 f) := by
    rw [tendsto_pi_nhds]
    intro x
    simpa only [fseq, add_zero] using tendsto_const_nhds.add hinv_tend
  have hsqrt_tend : Tendsto (fun n x ↦ Real.sqrt (fseq n x)) atTop
      (𝓝 fun x ↦ Real.sqrt (f x)) := by
    rw [tendsto_pi_nhds]
    intro x
    exact Real.continuous_sqrt.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hfseq_tend) x)
  have hlhs_tend : Tendsto (fun n ↦ entropy π (fseq n)) atTop (𝓝 (entropy π f)) :=
    (continuous_entropy π).continuousAt.tendsto.comp hfseq_tend
  have hrhs_tend :
      Tendsto (fun n ↦ invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (fseq n x)))
        atTop (𝓝 (invLogSobolevConst T π * dirichletEnergy T π (fun x ↦ Real.sqrt (f x)))) :=
    tendsto_const_nhds.mul ((continuous_dirichletEnergy T π).continuousAt.tendsto.comp hsqrt_tend)
  exact le_of_tendsto_of_tendsto' hlhs_tend hrhs_tend hle

/-- Optimal attainment `IsLeast` for `invModLogSobolevConst T π`. -/
theorem isLeast_invModLogSobolevConst {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    IsLeast {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
      entropy π f ≤ c * dirichletForm T π f (fun x ↦ Real.log (f x))}
      (invModLogSobolevConst T π) := by
  let S : Set ℝ := {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
    entropy π f ≤ c * dirichletForm T π f (fun x ↦ Real.log (f x))}
  have hne : S.Nonempty := by
    refine ⟨invLogSobolevConst T π / 4,
      div_nonneg (invLogSobolevConst_nonneg hT hIrr hπ hrev) (by norm_num), fun f hf ↦ ?_⟩
    have hlsi := entropy_le_invLogSobolevConst_mul hT hIrr hπ hrev hf
    have h4 := four_mul_dirichletEnergy_sqrt_le hT.nonneg hπ.nonneg hf
    have ht_nn := invLogSobolevConst_nonneg hT hIrr hπ hrev
    nlinarith
  have hclosed : IsClosed S := by
    have heq : S = Set.Ici 0 ∩ ⋂ (f : X → ℝ) (_ : ∀ x, 0 < f x),
        {c : ℝ | entropy π f ≤ c * dirichletForm T π f (fun x ↦ Real.log (f x))} := by
      ext c; simp [S]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_iInter fun f ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_id.mul continuous_const))
  have hdef : invModLogSobolevConst T π = sInf S := by
    rw [invModLogSobolevConst_def]
    congr 1; ext c
    simp only [S, Set.mem_ofPred_eq, genDirichletForm_eq_dirichletForm_of_reversible hrev]
  rw [hdef]
  exact hclosed.isLeast_csInf hne ⟨0, fun _ h ↦ h.1⟩

/-- Pointwise evaluation of the modified log-Sobolev inequality with `invModLogSobolevConst T π`.
-/
theorem entropy_le_invModLogSobolevConst_mul {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π)
    {f : X → ℝ} (hf : ∀ x, 0 < f x) :
    entropy π f ≤ invModLogSobolevConst T π * dirichletForm T π f (fun x ↦ Real.log (f x)) :=
  (isLeast_invModLogSobolevConst hT hIrr hπ hrev).1.2 f hf

/-- Nonnegativity `0 ≤ invModLogSobolevConst T π`. -/
theorem invModLogSobolevConst_nonneg {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    0 ≤ invModLogSobolevConst T π :=
  (isLeast_invModLogSobolevConst hT hIrr hπ hrev).1.1

/-- On a subsingleton state space, `relaxationTime T π = 0`. -/
theorem relaxationTime_of_subsingleton [Subsingleton X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) : relaxationTime T π = 0 := by
  have h0 : (0 : ℝ) ∈ {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, l2Var π f ≤ c * dirichletEnergy T π f} :=
    ⟨le_rfl, fun f ↦ by rw [l2Var_of_subsingleton hπ f, zero_mul]⟩
  exact le_antisymm ((isLeast_relaxationTime hT hIrr hπ hrev).2 h0)
    (relaxationTime_nonneg hT hIrr hπ hrev)

/-- On a subsingleton state space, `invModLogSobolevConst T π = 0`. -/
theorem invModLogSobolevConst_of_subsingleton [Subsingleton X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) : invModLogSobolevConst T π = 0 := by
  obtain ⟨x₀⟩ := hπ.nonempty
  have h0 : (0 : ℝ) ∈ {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
      entropy π f ≤ c * dirichletForm T π f (fun x ↦ Real.log (f x))} :=
    ⟨le_rfl, fun f _ ↦ by
      rw [show f = fun _ ↦ f x₀ from funext fun x ↦ congrArg f (Subsingleton.elim x x₀),
        entropy_const hπ, zero_mul]⟩
  exact le_antisymm ((isLeast_invModLogSobolevConst hT hIrr hπ hrev).2 h0)
    (invModLogSobolevConst_nonneg hT hIrr hπ hrev)

/-- On a subsingleton state space, `invLogSobolevConst T π = 0`. -/
theorem invLogSobolevConst_of_subsingleton [Subsingleton X] {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) : invLogSobolevConst T π = 0 := by
  obtain ⟨x₀⟩ := hπ.nonempty
  have h0 : (0 : ℝ) ∈ {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
      entropy π f ≤ c * dirichletEnergy T π (fun x ↦ Real.sqrt (f x))} :=
    ⟨le_rfl, fun f _ ↦ by
      rw [show f = fun _ ↦ f x₀ from funext fun x ↦ congrArg f (Subsingleton.elim x x₀),
        entropy_const hπ, zero_mul]⟩
  exact le_antisymm ((isLeast_invLogSobolevConst hT hIrr hπ hrev).2 h0)
    (invLogSobolevConst_nonneg hT hIrr hπ hrev)

/-- On a nontrivial state space, `0 < relaxationTime T π`. -/
theorem relaxationTime_pos [Nontrivial X] {T : Matrix X X ℝ} (hT : IsStochasticMatrix T)
    (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π) (hrev : IsReversibleMeasure T π) :
    0 < relaxationTime T π := by
  classical
  obtain ⟨x₀, x₁, hne⟩ := exists_pair_ne X
  let f : X → ℝ := fun x ↦ if x = x₀ then 1 else 0
  have hnonconst : ¬ ∃ c : ℝ, f = fun _ ↦ c := fun ⟨c, hc⟩ ↦ by
    have h0 := congrFun hc x₀; have h1 := congrFun hc x₁
    simp only [f, ↓reduceIte, hne.symm] at h0 h1; linarith
  have hvar_pos : 0 < l2Var π f :=
    lt_of_le_of_ne (l2Var_nonneg hπ f) (Ne.symm fun h0 ↦ hnonconst
      ((l2Var_eq_zero_iff_const hπ (prob_pos hT hIrr hπ hrev) f).mp h0))
  have hle := l2Var_le_relaxationTime_mul hT hIrr hπ hrev f
  by_contra! hnonpos
  have hrt0 : relaxationTime T π = 0 := le_antisymm hnonpos (relaxationTime_nonneg hT hIrr hπ hrev)
  rw [hrt0, zero_mul] at hle
  linarith

/-- Equation (6) (Section 1): $4\mathrm{t}_{\mathrm{MLS}}(T, \pi) \le
\mathrm{t}_{\mathrm{LS}}(T, \pi)$. -/
theorem four_mul_invModLogSobolevConst_le_invLogSobolevConst {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) :
    4 * invModLogSobolevConst T π ≤ invLogSobolevConst T π := by
  have ht_nn := invLogSobolevConst_nonneg hT hIrr hπ hrev
  have hmem : invLogSobolevConst T π / 4 ∈ {c : ℝ | 0 ≤ c ∧ ∀ f : X → ℝ, (∀ x, 0 < f x) →
      entropy π f ≤ c * dirichletForm T π f (fun x ↦ Real.log (f x))} := by
    refine ⟨div_nonneg ht_nn (by norm_num), fun f hf ↦ ?_⟩
    have hlsi := entropy_le_invLogSobolevConst_mul hT hIrr hπ hrev hf
    have h4 := four_mul_dirichletEnergy_sqrt_le hT.nonneg hπ.nonneg hf
    nlinarith
  linarith [(isLeast_invModLogSobolevConst hT hIrr hπ hrev).2 hmem]

/-- Linearization bound $\mathrm{t}_{\mathrm{rel}}(T, \pi) \le 2\mathrm{t}_{\mathrm{MLS}}(T, \pi)$
obtained by evaluating the modified log-Sobolev inequality at $f_\varepsilon = 1 + \varepsilon h$
as $\varepsilon \to 0^+$. -/
theorem relaxationTime_le_two_mul_invModLogSobolevConst {T : Matrix X X ℝ}
    (hT : IsStochasticMatrix T) (hIrr : T.IsIrreducible) {π : X → ℝ} (hπ : IsProbDist π)
    (hrev : IsReversibleMeasure T π) :
    relaxationTime T π ≤ 2 * invModLogSobolevConst T π := by
  have hc_nn : 0 ≤ 2 * invModLogSobolevConst T π :=
    mul_nonneg (by norm_num) (invModLogSobolevConst_nonneg hT hIrr hπ hrev)
  refine (isLeast_relaxationTime hT hIrr hπ hrev).2 ⟨hc_nn, fun f ↦ ?_⟩
  let h : X → ℝ := fun x ↦ f x - expectation π f
  have hh_mean : expectation π h = 0 := by
    simp only [h]
    rw [show (fun x ↦ f x - expectation π f) = f - fun _ ↦ expectation π f from rfl,
      expectation_sub, expectation_const hπ, sub_self]
  have hl2_eq : l2Var π f = expectation π (fun x ↦ h x ^ 2) := by
    rw [l2Var_eq_expectation_sub_sq hπ]
  have hE_eq : dirichletEnergy T π f = dirichletEnergy T π h :=
    (dirichletEnergy_sub_const' T π f (expectation π f)).symm
  let M : ℝ := ∑ x : X, |h x|
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun x _ ↦ abs_nonneg _
  have hh_abs (x : X) : |h x| ≤ M :=
    Finset.single_le_sum (fun y _ ↦ abs_nonneg (h y)) (Finset.mem_univ x)
  have hε_pos (n : ℕ) : (0 : ℝ) < (2 * (M + 1) * ((n : ℝ) + 1))⁻¹ := by positivity
  let ε : ℕ → ℝ := fun n ↦ (2 * (M + 1) * ((n : ℝ) + 1))⁻¹
  have hε_mul (n : ℕ) (x : X) : |ε n * h x| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (hε_pos n)]
    calc ε n * |h x| ≤ (2 * (M + 1) * ((n : ℝ) + 1))⁻¹ * M :=
          mul_le_mul_of_nonneg_left (hh_abs x) (hε_pos n).le
      _ ≤ (2 * (M + 1) * 1)⁻¹ * (M + 1) := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have h2 : 2 * (M + 1) * 1 ≤ 2 * (M + 1) * ((n : ℝ) + 1) := by nlinarith
          have hinv : (2 * (M + 1) * ((n : ℝ) + 1))⁻¹ ≤ (2 * (M + 1) * 1)⁻¹ :=
            inv_anti₀ (by positivity) h2
          calc (2 * (M + 1) * ((n : ℝ) + 1))⁻¹ * M
              ≤ (2 * (M + 1) * 1)⁻¹ * M := mul_le_mul_of_nonneg_right hinv hM_nn
            _ ≤ (2 * (M + 1) * 1)⁻¹ * (M + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / 2 := by field_simp [show (0 : ℝ) < M + 1 by linarith]
  have hstep (n : ℕ) :
      entropy π (fun x ↦ 1 + ε n * h x) / (ε n) ^ 2 ≤
        invModLogSobolevConst T π *
          (dirichletForm T π (fun x ↦ 1 + ε n * h x) (fun x ↦ Real.log (1 + ε n * h x)) /
            (ε n) ^ 2) := by
    have hf_pos (x : X) : 0 < 1 + ε n * h x := by linarith [(abs_le.mp (hε_mul n x)).1]
    have hmlsi := entropy_le_invModLogSobolevConst_mul hT hIrr hπ hrev hf_pos
    exact (div_le_div_of_nonneg_right hmlsi (sq_nonneg (ε n))).trans_eq (by ring)
  have hε_tend : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (2 * (M + 1))⁻¹ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 * (M + 1))⁻¹)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact h1.congr fun n ↦ by simp only [ε, one_div, mul_inv]
  have hlog_deriv (x : X) : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t * h x)) (h x) (0 : ℝ) := by
    have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t * h x) (h x) (0 : ℝ) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (h x)).const_add 1
    have hd2 : HasDerivAt Real.log (1 + (0 : ℝ) * h x)⁻¹ (1 + (0 : ℝ) * h x) := by
      convert Real.hasDerivAt_log one_ne_zero using 1 <;> ring
    refine (hd2.comp (0 : ℝ) hd1).congr_deriv ?_
    simp
  have hlog_slope (x : X) :
      Tendsto (fun n : ℕ ↦ Real.log (1 + ε n * h x) / ε n) atTop (𝓝 (h x)) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp (hlog_deriv x)).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hε_tend, Eventually.of_forall fun n ↦ (hε_pos n).ne'⟩)
    exact h.congr fun n ↦ by simp [slope_def_field]
  have hrhs_tend :
      Tendsto (fun n : ℕ ↦ dirichletForm T π (fun x ↦ 1 + ε n * h x)
          (fun x ↦ Real.log (1 + ε n * h x)) / (ε n) ^ 2)
        atTop (𝓝 (dirichletEnergy T π h)) := by
    have hpt_eq (n : ℕ) :
        dirichletForm T π (fun x ↦ 1 + ε n * h x) (fun x ↦ Real.log (1 + ε n * h x)) / (ε n) ^ 2 =
          (1 / 2 : ℝ) * ∑ x : X, π x * ∑ y : X, T x y * (h y - h x) *
            (Real.log (1 + ε n * h y) / ε n - Real.log (1 + ε n * h x) / ε n) := by
      rw [dirichletForm_apply, div_eq_inv_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ ?_
      have hne := (hε_pos n).ne'
      have he2 : (ε n ^ 2)⁻¹ * ε n = (ε n)⁻¹ := by field_simp [hne]
      have hsum_eq :
          (ε n ^ 2)⁻¹ * ∑ y : X, T x y * (1 + ε n * h y - (1 + ε n * h x)) *
              (Real.log (1 + ε n * h y) - Real.log (1 + ε n * h x)) =
            ∑ y : X, T x y * (h y - h x) *
              (Real.log (1 + ε n * h y) / ε n - Real.log (1 + ε n * h x) / ε n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) ↦ ?_
        calc (ε n ^ 2)⁻¹ * (T x y * (1 + ε n * h y - (1 + ε n * h x)) *
                (Real.log (1 + ε n * h y) - Real.log (1 + ε n * h x)))
            = ((ε n ^ 2)⁻¹ * ε n) * (T x y * (h y - h x) *
                (Real.log (1 + ε n * h y) - Real.log (1 + ε n * h x))) := by ring
          _ = (ε n)⁻¹ * (T x y * (h y - h x) *
                (Real.log (1 + ε n * h y) - Real.log (1 + ε n * h x))) := by rw [he2]
          _ = T x y * (h y - h x) *
                (Real.log (1 + ε n * h y) / ε n - Real.log (1 + ε n * h x) / ε n) := by
              simp only [div_eq_mul_inv]; ring
      calc (ε n ^ 2)⁻¹ * (π x * ((1 / 2 : ℝ) * ∑ y : X, T x y *
              (1 + ε n * h y - (1 + ε n * h x)) *
              (Real.log (1 + ε n * h y) - Real.log (1 + ε n * h x))))
          = (1 / 2 : ℝ) * (π x * ((ε n ^ 2)⁻¹ * ∑ y : X, T x y *
              (1 + ε n * h y - (1 + ε n * h x)) *
              (Real.log (1 + ε n * h y) - Real.log (1 + ε n * h x)))) := by ring
        _ = (1 / 2 : ℝ) * (π x * ∑ y : X, T x y * (h y - h x) *
              (Real.log (1 + ε n * h y) / ε n - Real.log (1 + ε n * h x) / ε n)) := by
            rw [hsum_eq]
    simp_rw [hpt_eq]
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ∑ x : X, π x * ∑ y : X, T x y * (h y - h x) *
        (Real.log (1 + ε n * h y) / ε n - Real.log (1 + ε n * h x) / ε n)) atTop
        (𝓝 ((1 / 2 : ℝ) * ∑ x : X, π x * ∑ y : X, T x y * (h y - h x) * (h y - h x))) := by
      refine tendsto_const_nhds.mul (tendsto_finset_sum_nat Finset.univ
        (fun x n ↦ π x * ∑ y : X, T x y * (h y - h x) *
          (Real.log (1 + ε n * h y) / ε n - Real.log (1 + ε n * h x) / ε n))
        (fun x ↦ π x * ∑ y : X, T x y * (h y - h x) * (h y - h x))
        fun x _ ↦ tendsto_const_nhds.mul (tendsto_finset_sum_nat Finset.univ
          (fun y n ↦ T x y * (h y - h x) *
            (Real.log (1 + ε n * h y) / ε n - Real.log (1 + ε n * h x) / ε n))
          (fun y ↦ T x y * (h y - h x) * (h y - h x))
          fun y _ ↦ tendsto_const_nhds.mul ((hlog_slope y).sub (hlog_slope x))))
    convert hlim using 2
    rw [dirichletEnergy_apply, expectation_apply, Finset.mul_sum]
    congr 1; ext x
    rw [carreDuChamp_apply]
    calc π x * ((1 / 2 : ℝ) * ∑ y : X, T x y * (h y - h x) ^ 2)
        = (1 / 2 : ℝ) * (π x * ∑ y : X, (T x y * (h y - h x) * (h y - h x))) := by
          rw [← mul_assoc, mul_comm (π x) (1 / 2 : ℝ), mul_assoc]; congr 2
          exact Finset.sum_congr (f := fun y : X ↦ T x y * (h y - h x) ^ 2)
            (g := fun y : X ↦ T x y * (h y - h x) * (h y - h x)) rfl fun y _ ↦ by ring
      _ = _ := rfl
  have hlhs_tend :
      Tendsto (fun n : ℕ ↦ entropy π (fun x ↦ 1 + ε n * h x) / (ε n) ^ 2)
        atTop (𝓝 ((1 / 2 : ℝ) * l2Var π f)) := by
    have hsq_mean (n : ℕ) : expectation π (fun x ↦ 1 + ε n * h x) = 1 := by
      rw [show (fun x ↦ 1 + ε n * h x) = (fun _ ↦ (1 : ℝ)) + ε n • h from rfl,
        expectation_add, expectation_const hπ 1, expectation_smul, hh_mean, mul_zero, add_zero]
    have hlog_deriv2_at (t₀ : ℝ) (ht₀ : |t₀| ≤ 1 / (2 * (M + 1))) (x : X) :
        HasDerivAt (fun t : ℝ ↦ (1 + t * h x) * Real.log (1 + t * h x))
          (h x * (Real.log (1 + t₀ * h x) + 1)) t₀ := by
      have hpos : 0 < 1 + t₀ * h x := by
        have habs : |t₀ * h x| ≤ 1 / 2 := by
          rw [abs_mul]
          calc |t₀| * |h x| ≤ (1 / (2 * (M + 1))) * M :=
                mul_le_mul ht₀ (hh_abs x) (abs_nonneg _) (by positivity)
            _ ≤ 1 / 2 := by
                rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith [(abs_le.mp habs).1]
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + t * h x) (h x) t₀ := by
        simpa using ((hasDerivAt_id t₀).mul_const (h x)).const_add 1
      have hd2 := (Real.hasDerivAt_log hpos.ne').comp t₀ hd1
      refine (hd1.mul hd2).congr_deriv ?_
      dsimp only [Function.comp_def]
      calc h x * Real.log (1 + t₀ * h x) + (1 + t₀ * h x) * ((1 + t₀ * h x)⁻¹ * h x)
          = h x * Real.log (1 + t₀ * h x) + ((1 + t₀ * h x) * (1 + t₀ * h x)⁻¹) * h x := by ring
        _ = h x * (Real.log (1 + t₀ * h x) + 1) := by rw [mul_inv_cancel₀ hpos.ne']; ring
    have hpt_lim (x : X) :
        Tendsto (fun n : ℕ ↦ ((1 + ε n * h x) * Real.log (1 + ε n * h x) - ε n * h x) / (ε n) ^ 2)
          atTop (𝓝 ((1 / 2 : ℝ) * h x ^ 2)) := by
      have hquad (n : ℕ) :
          ∃ c ∈ Set.Ioo (0 : ℝ) (ε n),
            ((1 + ε n * h x) * Real.log (1 + ε n * h x) - ε n * h x) / (ε n) ^ 2 =
              (1 / 2 : ℝ) * h x * (Real.log (1 + c * h x) / c) := by
        let φ : ℝ → ℝ := fun t ↦ (1 + t * h x) * Real.log (1 + t * h x) - t * h x
        let ψ : ℝ → ℝ := fun t ↦ t ^ 2
        have hφ_cont : ContinuousOn φ (Set.Icc 0 (ε n)) := by
          intro t ht
          have htc : |t| ≤ 1 / (2 * (M + 1)) := by
            rw [abs_of_nonneg ht.1]
            calc t ≤ ε n := ht.2
              _ ≤ 1 / (2 * (M + 1)) := by
                  dsimp only [ε]; rw [one_div]; refine inv_anti₀ (by positivity) ?_
                  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                  nlinarith
          exact ((hlog_deriv2_at t htc x).sub
            ((hasDerivAt_id t).mul_const (h x))).continuousAt.continuousWithinAt
        have hφ_diff : ∀ t ∈ Set.Ioo 0 (ε n),
            HasDerivAt φ (h x * Real.log (1 + t * h x)) t := fun t ht ↦ by
          have htc : |t| ≤ 1 / (2 * (M + 1)) := by
            rw [abs_of_nonneg ht.1.le]
            calc t ≤ ε n := ht.2.le
              _ ≤ 1 / (2 * (M + 1)) := by
                  dsimp only [ε]; rw [one_div]; refine inv_anti₀ (by positivity) ?_
                  have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                  nlinarith
          refine ((hlog_deriv2_at t htc x).sub ((hasDerivAt_id t).mul_const (h x))).congr_deriv ?_
          ring
        have hψ_diff : ∀ t ∈ Set.Ioo 0 (ε n), HasDerivAt ψ (2 * t) t := fun t _ ↦ by
          simpa using hasDerivAt_pow 2 t
        obtain ⟨c, hc, hcmv⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ
          (fun t ↦ h x * Real.log (1 + t * h x)) (hε_pos n) hφ_cont hφ_diff
          ψ (fun t ↦ 2 * t) (continuous_pow 2).continuousOn hψ_diff
        refine ⟨c, hc, ?_⟩
        have hφ0 : φ 0 = 0 := by simp [φ]
        have hψ0 : ψ 0 = 0 := by simp [ψ]
        rw [hφ0, hψ0, sub_zero, sub_zero] at hcmv
        have hc_ne : c ≠ 0 := hc.1.ne'
        have he_ne : ε n ≠ 0 := (hε_pos n).ne'
        have hdiv : φ (ε n) / ψ (ε n) = (h x * Real.log (1 + c * h x)) / (2 * c) := by
          rw [div_eq_div_iff (pow_ne_zero 2 he_ne) (mul_ne_zero (by norm_num) hc_ne)]
          linarith [show φ (ε n) * (2 * c) = (2 * c) * φ (ε n) by ring,
            show (h x * Real.log (1 + c * h x)) * ψ (ε n) =
              ψ (ε n) * (h x * Real.log (1 + c * h x)) by ring]
        dsimp only [φ, ψ] at hdiv
        rw [hdiv]; field_simp [hc_ne]
      choose c hc_mem hc_eq using hquad
      have hc_tend : Tendsto c atTop (𝓝 0) :=
        squeeze_zero (fun n ↦ (hc_mem n).1.le) (fun n ↦ (hc_mem n).2.le) hε_tend
      have hc_slope : Tendsto (fun n : ℕ ↦ Real.log (1 + c n * h x) / c n) atTop (𝓝 (h x)) := by
        have h := (hasDerivAt_iff_tendsto_slope.mp (hlog_deriv x)).comp
          (tendsto_nhdsWithin_iff.mpr ⟨hc_tend, Eventually.of_forall fun n ↦ (hc_mem n).1.ne'⟩)
        exact h.congr fun n ↦ by simp [slope_def_field]
      have hprod := (tendsto_const_nhds (x := (1 / 2 : ℝ) * h x)).mul hc_slope
      rw [show (1 / 2 : ℝ) * h x * h x = (1 / 2 : ℝ) * h x ^ 2 by ring] at hprod
      exact hprod.congr fun n ↦ (hc_eq n).symm
    have hent_eq (n : ℕ) :
        entropy π (fun x ↦ 1 + ε n * h x) / (ε n) ^ 2 =
          ∑ x : X,
            π x * (((1 + ε n * h x) * Real.log (1 + ε n * h x) - ε n * h x) / (ε n) ^ 2) := by
      rw [entropy_def, hsq_mean n, Real.log_one, mul_zero, sub_zero, expectation_apply,
        div_eq_inv_mul]
      have hzero : ∑ x : X, π x * (ε n * h x) = 0 := by
        calc ∑ x : X, π x * (ε n * h x) = ε n * expectation π h := by
              rw [expectation_apply, Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = 0 := by rw [hh_mean, mul_zero]
      have hsub_sum :
          (∑ x : X, π x * ((1 + ε n * h x) * Real.log (1 + ε n * h x))) =
            ∑ x : X, π x * ((1 + ε n * h x) * Real.log (1 + ε n * h x) - ε n * h x) := by
        have hd : (∑ x : X, π x * ((1 + ε n * h x) * Real.log (1 + ε n * h x))) -
            ∑ x : X, π x * (ε n * h x) =
            ∑ x : X, π x * ((1 + ε n * h x) * Real.log (1 + ε n * h x) - ε n * h x) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      rw [hsub_sum, Finset.mul_sum (s := Finset.univ)]
      refine Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ by ring
    simp_rw [hent_eq]
    have hsum_lim := tendsto_finset_sum_nat Finset.univ
      (fun x n ↦
        π x * (((1 + ε n * h x) * Real.log (1 + ε n * h x) - ε n * h x) / (ε n) ^ 2))
      (fun x ↦ π x * ((1 / 2 : ℝ) * h x ^ 2))
      fun x _ ↦ tendsto_const_nhds.mul (hpt_lim x)
    convert hsum_lim using 2
    rw [hl2_eq, expectation_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) ↦ by ring
  have hlim_ineq : (1 / 2 : ℝ) * l2Var π f ≤
      invModLogSobolevConst T π * dirichletEnergy T π h :=
    le_of_tendsto_of_tendsto' hlhs_tend (tendsto_const_nhds.mul hrhs_tend) hstep
  rw [← hE_eq] at hlim_ineq
  linarith

end FunctionalConstants

end Papers.arxiv_2503_02793

end
