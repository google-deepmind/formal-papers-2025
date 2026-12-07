module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Lazar, "A lattice point counting
   approach for the study of the number of self-avoiding walks on $\mathbb{Z}^{d}$",
   arXiv:2504.13093v2, https://arxiv.org/abs/2504.13093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BallFourier
public import Papers.arxiv_2504_13093.BumpMollifier
public import Papers.arxiv_2504_13093.UnimodularTransform

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mean Squared Displacement of the Endpoint of a Self-Avoiding Walk

Formalization under standard Lean axioms of Section 5 of Youssef Lazar's preprint
`arXiv:2504.13093v2` (*"A lattice point counting approach for the study of the number of
self-avoiding walks on $\mathbb{Z}^{d}$"*), generalized across arbitrary dimension $d$ and
walk length $n$.

## Main declarations

- **Endpoint squared displacement and exact evaluations**:
  `sawEndNormSqSum`, `sawMeanSqDisplacement`, `sawMeanSqDisplacement_zero`,
  `sawMeanSqDisplacement_one`, `sawMeanSqDisplacement_two_two`, `srwEndNormSqSum`,
  `srwMeanSqDisplacement`, `srwEndNormSqSum_eq`, `srwMeanSqDisplacement_eq_self`.
- **Lattice-sum representations and the weighted box function**:
  `sawEndNormSqSum_eq_tsum_step_indicators`, `sawEndNormSqSum_eq_tsum_vertex_indicators`,
  `sawEndNormSqSum_eq_tsum_sigma`, `psiWeight`, `measurable_psiWeight`,
  `hasCompactSupport_psiWeight`, `norm_psiWeight_le`, `integrable_psiWeight`,
  `memLp_two_psiWeight`, `integrable_psiWeight_mul_psiProd`, `memLp_two_psiWeight_mul_psiProd`,
  `sawEndNormSqSum_eq_tsum_psiWeight_mul_psiProd`.
- **Closed-form Fourier transform of `psiWeight` and Section 5 counterexamples**:
  `psiWeightPrefixFourier`, `psiWeightFourierFormula`, `fourierIntegral_psiWeight`,
  `fourierIntegral_psiWeight_eq_trig`, `fourierIntegral_psiWeight_eq_deriv`,
  `fourierIntegral_psiWeight_two`, `fourierIntegral_psiWeight_at_zero`,
  `fourierIntegral_psiWeight_two_one_zero`, `paperPsiOneFourier`, `paperPsiOneFourier_zero`,
  `paperPsiOneFourier_zero_ne_fourierIntegral_psiWeight`, `paperPsiOneFourier_one_eq_four`,
  `fourierIntegral_psiWeight_two_one_one`, `paperPsiOneFourier_one_ne_fourierIntegral_psiWeight`.
- **Mollified Poisson summation, iterated frequency convolution, and exact limits**:
  `fourierIntegral_psiWeight_mul_psiProd`,
  `fourierIntegral_psiWeight_mul_psiProd_eq_iteratedConvFin`,
  `tsum_mollify_psiWeight_mul_psiProd_eq_tsum_fourier`,
  `tsum_mollified_fourier_psiProd_eq_sawCount`,
  `tendsto_tsum_mollified_fourier_psiWeight_mul_psiProd`,
  `tendsto_mollified_ratio_eq_sawMeanSqDisplacement`.

## Source correspondence

- **Section 5 (Definitions and SRW comparison)**: `sawEndNormSqSum`, `sawMeanSqDisplacement`,
  `sawMeanSqDisplacement_zero`, `sawMeanSqDisplacement_one`, `sawMeanSqDisplacement_two_two`,
  `srwMeanSqDisplacement`, `srwMeanSqDisplacement_eq_self`.
- **Section 5 (Lattice-sum rewritings and $\psi_n$)**: `sawEndNormSqSum_eq_tsum_vertex_indicators`,
  `sawEndNormSqSum_eq_tsum_step_indicators`, `sawEndNormSqSum_eq_tsum_sigma`, `psiWeight`,
  `sawEndNormSqSum_eq_tsum_psiWeight_mul_psiProd`.
- **Section 5 ($\widehat{\psi_n}$, mollified Poisson summation, and ratio limit)**:
  `psiWeightFourierFormula`, `fourierIntegral_psiWeight`, `fourierIntegral_psiWeight_two`,
  `fourierIntegral_psiWeight_mul_psiProd_eq_iteratedConvFin`,
  `tendsto_tsum_mollified_fourier_psiWeight_mul_psiProd`,
  `tendsto_mollified_ratio_eq_sawMeanSqDisplacement`.

## Formalization Notes

- In Section 5 of `arXiv:2504.13093v2` (p. 11), the prose states that for a simple random walk of
  length $n$ on the square lattice, the mean squared displacement is of order $\sqrt{n}$ (which is
  the root-mean-square displacement). `srwMeanSqDisplacement_eq_self` proves that the exact mean
  squared displacement of an $n$-step simple random walk on $\mathbb{Z}^d$ ($d \ge 1$) equals $n$.
- In Section 5 of `arXiv:2504.13093v2` (p. 12), the displayed formula for $\widehat{\psi_n}(\xi)$
  omits the cross-coordinate factor $2n\,\mathrm{sinc}(2\pi n \xi_{2n})$ (and symmetrically for
  $\xi_n$), the prefactor $-(4\pi^2)^{-1}$, and the box amplitudes $2l$ with separated arguments
  $2\pi l \xi_l$ and $2\pi l \xi_{l+n}$. The corrected formula is proved in
  `fourierIntegral_psiWeight` and `fourierIntegral_psiWeight_two`, and the literal $n = 1$
  expression `paperPsiOneFourier` disagrees with $\mathcal{F}(\psi_1)$ at both $\xi = 0$
  (`paperPsiOneFourier_zero_ne_fourierIntegral_psiWeight`, $-2\pi^2 / 3$ vs. $8 / 3$) and
  $\xi = (1, 1)$ (`paperPsiOneFourier_one_ne_fourierIntegral_psiWeight`, $4$ vs. $0$).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped Convolution ENNReal FourierTransform Real RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2504_13093

/-! ### Part 1: Endpoint Squared Displacement Definitions and Exact Small-Step Checks -/

/-- Sum of squared Euclidean endpoint norms $\sum_{w \in \Omega_n} \|w_n\|_2^2$ over all `n`-step
self-avoiding walks on $\mathbb{Z}^d$. -/
noncomputable def sawEndNormSqSum (d n : ℕ) : ℝ :=
  ∑ w : Combinatorics.SelfAvoidingWalk d n, ∑ a : Fin d, ((w (Fin.last n) a : ℤ) : ℝ) ^ 2

/-- Definitional unfolding lemma for `sawEndNormSqSum`. -/
theorem sawEndNormSqSum_def (d n : ℕ) :
    sawEndNormSqSum d n =
      ∑ w : Combinatorics.SelfAvoidingWalk d n, ∑ a : Fin d, ((w (Fin.last n) a : ℤ) : ℝ) ^ 2 :=
  rfl

/-- Nonnegativity of `sawEndNormSqSum d n`. -/
theorem sawEndNormSqSum_nonneg (d n : ℕ) : 0 ≤ sawEndNormSqSum d n :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Mean squared displacement $\langle \|w_n\|^2 \rangle = c_d(n)^{-1} \sum_{w \in \Omega_n}
\|w_n\|_2^2$ of a uniformly random `n`-step self-avoiding walk on $\mathbb{Z}^d$. -/
noncomputable def sawMeanSqDisplacement (d n : ℕ) : ℝ :=
  sawEndNormSqSum d n / (Combinatorics.sawCount d n : ℝ)

/-- Definitional unfolding lemma for `sawMeanSqDisplacement`. -/
theorem sawMeanSqDisplacement_def (d n : ℕ) :
    sawMeanSqDisplacement d n = sawEndNormSqSum d n / (Combinatorics.sawCount d n : ℝ) :=
  rfl

/-- Nonnegativity of `sawMeanSqDisplacement d n`. -/
theorem sawMeanSqDisplacement_nonneg (d n : ℕ) : 0 ≤ sawMeanSqDisplacement d n :=
  div_nonneg (sawEndNormSqSum_nonneg d n) (Nat.cast_nonneg _)

/-- At `n = 0`, every walk stays at the origin, so `sawMeanSqDisplacement d 0 = 0`. -/
@[simp]
theorem sawMeanSqDisplacement_zero (d : ℕ) : sawMeanSqDisplacement d 0 = 0 := by
  have hsum : sawEndNormSqSum d 0 = 0 :=
    Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero fun a _ ↦ by
      rw [show Fin.last 0 = (0 : Fin 1) from rfl, w.apply_zero_coord a]; simp
  rw [sawMeanSqDisplacement_def, hsum, zero_div]

/-- At `n = 1` in dimension `d ≥ 1`, every self-avoiding walk ends at distance `1`, so
`sawMeanSqDisplacement d 1 = 1`. -/
theorem sawMeanSqDisplacement_one {d : ℕ} (hd : 1 ≤ d) : sawMeanSqDisplacement d 1 = 1 := by
  have hwalk : ∀ w : Combinatorics.SelfAvoidingWalk d 1,
      (∑ a : Fin d, ((w (Fin.last 1) a : ℤ) : ℝ) ^ 2) = 1 := fun w ↦ by
    have hz : ∑ a : Fin d, (w (Fin.last 1) a) ^ 2 = 1 := by
      have hstep := w.stepVector_sq_sum 0
      simp only [Combinatorics.stepVector_apply, show (0 : Fin 1).succ = Fin.last 1 from rfl,
        show (0 : Fin 1).castSucc = (0 : Fin 2) from rfl, w.apply_zero_coord, sub_zero] at hstep
      exact hstep
    simpa only [Int.cast_sum, Int.cast_pow, Int.cast_one] using congrArg (Int.cast : ℤ → ℝ) hz
  have hsum : sawEndNormSqSum d 1 = (Combinatorics.sawCount d 1 : ℝ) := by
    rw [sawEndNormSqSum_def, Finset.sum_congr rfl fun w _ ↦ hwalk w, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, ← Combinatorics.sawCount_def]
  have hcnt : (Combinatorics.sawCount d 1 : ℝ) ≠ 0 := by
    rw [Combinatorics.sawCount_one]; push_cast
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    positivity
  rw [sawMeanSqDisplacement_def, hsum, div_self hcnt]

/-- On $\mathbb{Z}^2$, the exact mean squared displacement at step `n = 2` is `8 / 3`. -/
theorem sawMeanSqDisplacement_two_two : sawMeanSqDisplacement 2 2 = 8 / 3 := by
  have hsum_int :
      (∑ w : Combinatorics.SelfAvoidingWalk 2 2,
        ∑ a : Fin 2, (w (Fin.last 2) a) ^ 2) = (32 : ℤ) := by
    rw [Fintype.sum_equiv (Combinatorics.selfAvoidingWalkTwoEquiv 2)
      (fun w ↦ ∑ a : Fin 2, (w (Fin.last 2) a) ^ 2)
      (fun s ↦ ∑ a : Fin 2, (Combinatorics.signedWalkFun s.1 (Fin.last 2) a) ^ 2)
      (fun w ↦ Finset.sum_congr rfl fun a _ ↦ by
        have hval : ((Combinatorics.selfAvoidingWalkTwoEquiv 2).symm
            (Combinatorics.selfAvoidingWalkTwoEquiv 2 w)) (Fin.last 2) a = w (Fin.last 2) a := by
          rw [(Combinatorics.selfAvoidingWalkTwoEquiv 2).symm_apply_apply w]
        exact congrArg (· ^ 2) hval.symm)]
    decide
  have hsum : sawEndNormSqSum 2 2 = 32 := by
    simpa only [sawEndNormSqSum_def, Int.cast_sum, Int.cast_pow, Int.cast_ofNat] using
      congrArg (Int.cast : ℤ → ℝ) hsum_int
  rw [sawMeanSqDisplacement_def, hsum, Combinatorics.sawCount_two_two]; norm_num

/-- Sum of squared Euclidean endpoint norms over all `(2 * d) ^ n` simple random walks of length
`n` on $\mathbb{Z}^d$. -/
noncomputable def srwEndNormSqSum (d n : ℕ) : ℝ :=
  ∑ s : Fin n → Fin d × Bool,
    ∑ a : Fin d, ((Combinatorics.signedWalkFun s (Fin.last n) a : ℤ) : ℝ) ^ 2

/-- Definitional unfolding lemma for `srwEndNormSqSum`. -/
theorem srwEndNormSqSum_def (d n : ℕ) :
    srwEndNormSqSum d n =
      ∑ s : Fin n → Fin d × Bool,
        ∑ a : Fin d, ((Combinatorics.signedWalkFun s (Fin.last n) a : ℤ) : ℝ) ^ 2 :=
  rfl

/-- Mean squared displacement of a uniformly random `n`-step simple random walk on
$\mathbb{Z}^d$. -/
noncomputable def srwMeanSqDisplacement (d n : ℕ) : ℝ :=
  srwEndNormSqSum d n / ((2 * d : ℝ) ^ n)

/-- Definitional unfolding lemma for `srwMeanSqDisplacement`. -/
theorem srwMeanSqDisplacement_def (d n : ℕ) :
    srwMeanSqDisplacement d n = srwEndNormSqSum d n / ((2 * d : ℝ) ^ n) :=
  rfl

private def stepSnocEquiv (d n : ℕ) :
    (Fin (n + 1) → Fin d × Bool) ≃ (Fin n → Fin d × Bool) × (Fin d × Bool) where
  toFun s := (fun i ↦ s i.castSucc, s (Fin.last n))
  invFun p := Fin.snoc p.1 p.2
  left_inv s := funext fun i ↦ by cases i using Fin.lastCases <;> simp
  right_inv p := by ext <;> simp

private lemma signedWalkFun_snoc_last (d n : ℕ) (s : Fin n → Fin d × Bool) (p : Fin d × Bool)
    (a : Fin d) :
    Combinatorics.signedWalkFun (Fin.snoc s p) (Fin.last (n + 1)) a =
      Combinatorics.signedWalkFun s (Fin.last n) a + Combinatorics.signedBasis d p a := by
  have h1 : ∀ m (t : Fin m → Fin d × Bool),
      Combinatorics.signedWalkFun t (Fin.last m) a =
        ∑ i : Fin m, Combinatorics.signedBasis d (t i) a :=
    fun m t ↦ Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
  rw [h1 (n + 1) (Fin.snoc s p), h1 n s, Fin.sum_univ_castSucc]; simp

/-- Exact total squared endpoint norm of all `(2 * d) ^ n` simple random walks of length `n` on
$\mathbb{Z}^d$: `srwEndNormSqSum d n = n * (2 * d) ^ n`. -/
theorem srwEndNormSqSum_eq (d n : ℕ) : srwEndNormSqSum d n = (n : ℝ) * (2 * d : ℝ) ^ n := by
  induction n with
  | zero =>
    rw [srwEndNormSqSum_def, Nat.cast_zero, zero_mul]
    exact Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun a _ ↦ by
      rw [show Fin.last 0 = (0 : Fin 1) from rfl, Combinatorics.signedWalkFun_zero]; simp
  | succ n ih =>
    rw [srwEndNormSqSum_def, Fintype.sum_equiv (stepSnocEquiv d n) _
      (fun q ↦ ∑ a : Fin d, ((Combinatorics.signedWalkFun q.1 (Fin.last n) a +
        Combinatorics.signedBasis d q.2 a : ℤ) : ℝ) ^ 2)
      (fun s ↦ Finset.sum_congr rfl fun a _ ↦ by
        have hsnoc : Fin.snoc ((stepSnocEquiv d n) s).1 ((stepSnocEquiv d n) s).2 = s :=
          (stepSnocEquiv d n).left_inv s
        rw [← signedWalkFun_snoc_last, hsnoc]), Fintype.sum_prod_type]
    have hexpand : ∀ s : Fin n → Fin d × Bool,
        (∑ p : Fin d × Bool, ∑ a : Fin d, ((Combinatorics.signedWalkFun s (Fin.last n) a +
            Combinatorics.signedBasis d p a : ℤ) : ℝ) ^ 2) =
          (2 * d : ℝ) * (∑ a : Fin d,
            ((Combinatorics.signedWalkFun s (Fin.last n) a : ℤ) : ℝ) ^ 2) + (2 * d : ℝ) := by
      intro s
      have hterm : ∀ p : Fin d × Bool,
          (∑ a : Fin d, ((Combinatorics.signedWalkFun s (Fin.last n) a +
              Combinatorics.signedBasis d p a : ℤ) : ℝ) ^ 2) =
            (∑ a : Fin d, ((Combinatorics.signedWalkFun s (Fin.last n) a : ℤ) : ℝ) ^ 2) +
              (∑ a : Fin d, 2 * ((Combinatorics.signedWalkFun s (Fin.last n) a : ℤ) : ℝ) *
                ((Combinatorics.signedBasis d p a : ℤ) : ℝ)) + 1 := fun p ↦ by
        have hsq1 : (∑ a : Fin d, ((Combinatorics.signedBasis d p a : ℤ) : ℝ) ^ 2) = 1 := by
          simpa only [Int.cast_sum, Int.cast_pow, Int.cast_one] using
            congrArg (Int.cast : ℤ → ℝ) (Combinatorics.signedBasis_sq_sum d p)
        rw [← hsq1, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun a _ ↦ by push_cast; ring
      have hcross : (∑ p : Fin d × Bool, ∑ a : Fin d,
          2 * ((Combinatorics.signedWalkFun s (Fin.last n) a : ℤ) : ℝ) *
            ((Combinatorics.signedBasis d p a : ℤ) : ℝ)) = 0 := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_eq_zero fun b _ ↦ by
          rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
          exact Finset.sum_eq_zero fun a _ ↦ by by_cases hab : a = b <;> simp [hab]
      have hcard : (Fintype.card (Fin d × Bool) : ℝ) = 2 * (d : ℝ) := by
        simp [Fintype.card_prod, mul_comm]
      simp_rw [hterm, Finset.sum_add_distrib]
      rw [hcross, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard]
    have hcard_w : (Fintype.card (Fin n → Fin d × Bool) : ℝ) = (2 * d : ℝ) ^ n := by
      simp [Fintype.card_prod, mul_comm]
    simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum, ← srwEndNormSqSum_def, ih]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_w]; push_cast; ring

/-- **Exact mean squared displacement of a simple random walk**: for `d ≥ 1` and all `n : ℕ`,
`srwMeanSqDisplacement d n = n` (not of order `√n`, which is the root-mean-square displacement). -/
theorem srwMeanSqDisplacement_eq_self {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    srwMeanSqDisplacement d n = n := by
  have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  rw [srwMeanSqDisplacement_def, srwEndNormSqSum_eq, mul_div_cancel_right₀ _ (by positivity)]

/-! ### Part 2: Exact Lattice-Sum Representations and the Weighted Box Function `psiWeight` -/

private lemma stepPairProd_eq_domainE_indicator (d n : ℕ) (x : IntegerLatticeConfig d n) :
    (∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
      if j < k then
        Set.indicator (Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
          (∑ a : Fin d, (((walkVertexFromSteps x k a : ℤ) : ℝ) -
            ((walkVertexFromSteps x j a : ℤ) : ℝ)) ^ 2)
      else 1) = (domainE d n).indicator (fun _ ↦ (1 : ℝ)) (latticeEmbed d n x) := by
  have hquad : ∀ j k : Fin (n + 1),
      (∑ a : Fin d, (((walkVertexFromSteps x k a : ℤ) : ℝ) -
        ((walkVertexFromSteps x j a : ℤ) : ℝ)) ^ 2) =
        pairStepQuadForm d n j k (latticeEmbed d n x) := fun j k ↦ by
    change _ = ∑ a : Fin d,
      (walkVertexFromSteps (latticeEmbed d n x) k a -
        walkVertexFromSteps (latticeEmbed d n x) j a) ^ 2
    simp only [walkVertexFromSteps, Int.cast_sum]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (· ^ 2) ?_
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  simp_rw [hquad]
  by_cases hx : latticeEmbed d n x ∈ domainE d n
  · rw [Set.indicator_of_mem hx]
    refine Finset.prod_eq_one fun j _ ↦ Finset.prod_eq_one fun k _ ↦ ?_
    split_ifs with hjk
    · exact Set.indicator_of_mem (Set.mem_Icc.mpr (((mem_domainE_iff d n _).mp hx).2 j k hjk)) _
    · rfl
  · rw [Set.indicator_of_notMem hx]
    by_cases hcube : latticeEmbed d n x ∈ unitHypercube d n
    · have hnot : ¬ ∀ j k : Fin (n + 1), j < k →
          1 ≤ pairStepQuadForm d n j k (latticeEmbed d n x) ∧
            pairStepQuadForm d n j k (latticeEmbed d n x) ≤ ((k : ℝ) - j) ^ 2 :=
        fun h ↦ hx ((mem_domainE_iff d n _).mpr ⟨hcube, h⟩)
      push Not at hnot; rcases hnot with ⟨j₀, k₀, hjk₀, hbad⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) (Finset.prod_eq_zero (Finset.mem_univ k₀) ?_)
      simp only [hjk₀, reduceIte]
      exact Set.indicator_of_notMem (s := Set.Icc (1 : ℝ) (((k₀ : ℝ) - j₀) ^ 2))
        (fun hm ↦ not_le.mpr (hbad (Set.mem_Icc.mp hm).1) (Set.mem_Icc.mp hm).2) _
    · simp only [mem_unitHypercube_iff, latticeEmbed_apply, Set.mem_Icc, not_forall, not_and,
        not_le] at hcube
      rcases hcube with ⟨⟨a₀, i₀⟩, hbad⟩
      refine Finset.prod_eq_zero (Finset.mem_univ i₀.castSucc)
        (Finset.prod_eq_zero (Finset.mem_univ i₀.succ) ?_)
      simp only [Fin.castSucc_lt_succ, reduceIte]
      refine Set.indicator_of_notMem (fun hm ↦ ?_) _
      have hbound : ((i₀.succ : ℝ) - i₀.castSucc) ^ 2 = 1 := by simp [Fin.val_castSucc]
      have hstep : pairStepQuadForm d n i₀.castSucc i₀.succ (latticeEmbed d n x) =
          ∑ a : Fin d, (x (a, i₀) : ℝ) ^ 2 := by
        change ∑ a : Fin d,
          (walkVertexFromSteps (latticeEmbed d n x) i₀.succ a -
            walkVertexFromSteps (latticeEmbed d n x) i₀.castSucc a) ^ 2 = _
        simp [walkVertexFromSteps_succ, latticeEmbed_apply]
      have ha₀ : (x (a₀, i₀) : ℝ) ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun a _ ↦ sq_nonneg (x (a, i₀) : ℝ))
          (Finset.mem_univ a₀)).trans (by linarith [hm.2])
      have habs : |(x (a₀, i₀) : ℝ)| ≤ 1 := by
        nlinarith [abs_nonneg (x (a₀, i₀) : ℝ), sq_abs (x (a₀, i₀) : ℝ)]
      exact absurd (abs_le.mp habs).2 (not_le.mpr (hbad (abs_le.mp habs).1))

/-- Exact step-coordinate series representation of `sawEndNormSqSum d n` over $\mathbb{Z}^{dn}$. -/
theorem sawEndNormSqSum_eq_tsum_step_indicators (d n : ℕ) :
    sawEndNormSqSum d n =
      ∑' x : IntegerLatticeConfig d n,
        (∑ a : Fin d, ((walkVertexFromSteps x (Fin.last n) a : ℤ) : ℝ) ^ 2) *
          ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
            if j < k then
              Set.indicator (Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
                (∑ a : Fin d, (((walkVertexFromSteps x k a : ℤ) : ℝ) -
                  ((walkVertexFromSteps x j a : ℤ) : ℝ)) ^ 2)
            else 1 := by
  classical
  simp_rw [stepPairProd_eq_domainE_indicator]
  let box : Finset (IntegerLatticeConfig d n) :=
    Fintype.piFinset (fun _ : Fin d × Fin n ↦ Finset.Icc (-1 : ℤ) 1)
  have hmem_box : ∀ x, latticeEmbed d n x ∈ domainE d n → x ∈ box := fun x hx ↦
    Fintype.mem_piFinset.mpr fun p ↦ by
      have hp := ((mem_domainE_iff d n _).mp hx).1 p; rw [latticeEmbed_apply, Set.mem_Icc] at hp
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hp.1, by exact_mod_cast hp.2⟩
  rw [tsum_eq_sum (s := box) fun x hx ↦ by
    rw [Set.indicator_of_notMem (fun hm ↦ hx (hmem_box x hm)), mul_zero]]
  have hfilter :
      (∑ x ∈ box, (∑ a : Fin d, ((walkVertexFromSteps x (Fin.last n) a : ℤ) : ℝ) ^ 2) *
        (domainE d n).indicator (fun _ ↦ (1 : ℝ)) (latticeEmbed d n x)) =
      ∑ x ∈ box.filter (fun x ↦ latticeEmbed d n x ∈ domainE d n),
        ∑ a : Fin d, ((walkVertexFromSteps x (Fin.last n) a : ℤ) : ℝ) ^ 2 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun x _ ↦ by
      by_cases hx : latticeEmbed d n x ∈ domainE d n <;> simp [hx]
  rw [hfilter, sawEndNormSqSum_def]
  refine Finset.sum_bij (fun w _ ↦ (sawEquivDomainELattice d n w).1)
    (fun w _ ↦ Finset.mem_filter.mpr
      ⟨hmem_box _ (sawEquivDomainELattice d n w).2, (sawEquivDomainELattice d n w).2⟩)
    (fun _ _ _ _ h ↦ (sawEquivDomainELattice d n).injective (Subtype.ext h))
    (fun x hx ↦ ⟨(sawEquivDomainELattice d n).symm ⟨x, (Finset.mem_filter.mp hx).2⟩,
      Finset.mem_univ _,
      congrArg Subtype.val ((sawEquivDomainELattice d n).apply_symm_apply ⟨x, _⟩)⟩)
    (fun w _ ↦ Finset.sum_congr rfl fun a _ ↦ by
      change ((w (Fin.last n) a : ℤ) : ℝ) ^ 2 =
        ((walkVertexFromSteps (fun p ↦ w.stepVector p.2 p.1) (Fin.last n) a : ℤ) : ℝ) ^ 2
      rw [walkVertexFromSteps_stepVector w])

/-- Exact vertex-coordinate series representation of `sawEndNormSqSum d n` over
$\mathbb{Z}^{dn}$. -/
theorem sawEndNormSqSum_eq_tsum_vertex_indicators (d n : ℕ) :
    sawEndNormSqSum d n =
      ∑' w : IntegerLatticeConfig d n,
        (∑ a : Fin d, ((intVertexAt w (Fin.last n) a : ℤ) : ℝ) ^ 2) *
          ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
            if j < k then
              Set.indicator (Set.Icc (1 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
                (∑ a : Fin d, ((intVertexAt w k a : ℝ) - (intVertexAt w j a : ℝ)) ^ 2)
            else 1 := by
  rw [sawEndNormSqSum_eq_tsum_step_indicators d n, ← (partialSumIntEquiv d n).toEquiv.symm.tsum_eq]
  refine tsum_congr fun w ↦ ?_
  have hwalk : ∀ (k : Fin (n + 1)) (a : Fin d),
      walkVertexFromSteps ((partialSumIntEquiv d n).toEquiv.symm w) k a = intVertexAt w k a := by
    intro k a
    change walkVertexFromSteps (invPartialSumFun w) k a = coordVertexAt (R := ℤ) w k a
    rw [← coordVertexAt_partialSumFun_eq_walkVertexFromSteps, partialSumFun_invPartialSumFun]
  simp_rw [hwalk]

private lemma indicator_half_eq_indicator_one_of_int (S : ℤ) (R : ℝ) :
    Set.indicator (Set.Icc (1 / 2 : ℝ) R) (fun _ ↦ (1 : ℝ)) (S : ℝ) =
      Set.indicator (Set.Icc (1 : ℝ) R) (fun _ ↦ (1 : ℝ)) (S : ℝ) := by
  by_cases hS : (1 : ℝ) ≤ (S : ℝ)
  · by_cases hR : (S : ℝ) ≤ R
    · rw [Set.indicator_of_mem (Set.mem_Icc.mpr ⟨by linarith, hR⟩),
        Set.indicator_of_mem (Set.mem_Icc.mpr ⟨hS, hR⟩)]
    · rw [Set.indicator_of_notMem (fun h ↦ hR (Set.mem_Icc.mp h).2),
        Set.indicator_of_notMem (fun h ↦ hR (Set.mem_Icc.mp h).2)]
  · have hS_lt : S < 1 := by exact_mod_cast not_le.mp hS
    have hS_le : (S : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one hS_lt
    rw [Set.indicator_of_notMem (fun h ↦ by linarith [(Set.mem_Icc.mp h).1]),
      Set.indicator_of_notMem (fun h ↦ hS (Set.mem_Icc.mp h).1)]

/-- Exact cumulative $\sigma$-coordinate series representation of `sawEndNormSqSum d n` over
$\mathbb{Z}^{dn}$. -/
theorem sawEndNormSqSum_eq_tsum_sigma (d n : ℕ) :
    sawEndNormSqSum d n =
      ∑' σ : IntegerLatticeConfig d n,
        if sigmaBoxPred d n σ then
          (∑ a : Fin d, ((coordVertexAt (R := ℤ) σ (Fin.last n) a : ℤ) : ℝ) ^ 2) *
            ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
              if j < k then
                Set.indicator (Set.Icc (1 / 2 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℝ))
                  (∑ a : Fin d, ((coordVertexAt (R := ℤ) σ k a : ℝ) -
                    (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2)
              else 1
        else 0 := by
  rw [sawEndNormSqSum_eq_tsum_vertex_indicators d n]
  refine tsum_congr fun σ ↦ ?_
  split_ifs with hbox
  · congr 1
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    split_ifs with hjk
    · have hcast : (∑ a : Fin d, ((intVertexAt σ k a : ℝ) - (intVertexAt σ j a : ℝ)) ^ 2) =
          ((∑ a : Fin d, (coordVertexAt (R := ℤ) σ k a -
            coordVertexAt (R := ℤ) σ j a) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
      rw [hcast, ← indicator_half_eq_indicator_one_of_int, ← hcast]; rfl
    · rfl
  · by_contra hne; apply hbox
    let x : IntegerLatticeConfig d n := (partialSumIntEquiv d n).symm σ
    have hwalk : ∀ (k : Fin (n + 1)) (a : Fin d),
        walkVertexFromSteps x k a = intVertexAt σ k a := fun k a ↦ by
      change walkVertexFromSteps (invPartialSumFun σ) k a = coordVertexAt (R := ℤ) σ k a
      rw [← coordVertexAt_partialSumFun_eq_walkVertexFromSteps, partialSumFun_invPartialSumFun]
    have hdom : latticeEmbed d n x ∈ domainE d n := by
      by_contra hndom; apply (mul_ne_zero_iff.mp hne).2
      simp_rw [← hwalk]; rw [stepPairProd_eq_domainE_indicator, Set.indicator_of_notMem hndom]
    let w := (sawEquivDomainELattice d n).symm ⟨x, hdom⟩
    intro a l
    have hwa : w l.succ a = σ (a, l) := by
      rw [sawEquivDomainELattice_symm_apply, hwalk, intVertexAt_succ]
    simpa [hwa] using w.abs_apply_le l.succ a

/-- Weighted $\delta$-dilated box function $\psi_n^{(\delta)}(\sigma) =
\bigl(\sum_{a=1}^d \sigma_{a, n-1}^2\bigr) \prod_{l, a} \mathbf{1}_{[-(l+1+\delta), l+1+\delta]}
(\sigma_{a, l})$ on `EuclideanLatticeConfig d n` (and `0` when `n = 0`). -/
noncomputable def psiWeight (d n : ℕ) (δ : ℝ) (σ : EuclideanLatticeConfig d n) : ℂ :=
  if hn : 1 ≤ n then
    (((∑ a : Fin d, σ (a, ⟨n - 1, by omega⟩) ^ 2 : ℝ) : ℂ)) *
      ∏ l : Fin n, ∏ a : Fin d,
        (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator
          (fun _ ↦ (1 : ℂ)) (σ (a, l))
  else 0

/-- Definitional unfolding lemma for `psiWeight`. -/
theorem psiWeight_def (d n : ℕ) (δ : ℝ) (σ : EuclideanLatticeConfig d n) :
    psiWeight d n δ σ =
      if hn : 1 ≤ n then
        (((∑ a : Fin d, σ (a, ⟨n - 1, by omega⟩) ^ 2 : ℝ) : ℂ)) *
          ∏ l : Fin n, ∏ a : Fin d,
            (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator
              (fun _ ↦ (1 : ℂ)) (σ (a, l))
      else 0 :=
  rfl

/-- Measurability of `psiWeight d n δ`. -/
theorem measurable_psiWeight (d n : ℕ) (δ : ℝ) : Measurable (psiWeight d n δ) := by
  by_cases hn : 1 ≤ n
  · have heq : psiWeight d n δ = fun σ ↦
        (((∑ a : Fin d, σ (a, ⟨n - 1, by omega⟩) ^ 2 : ℝ) : ℂ)) *
          ∏ l : Fin n, ∏ a : Fin d,
            (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator
              (fun _ ↦ (1 : ℂ)) (σ (a, l)) := by ext σ; simp [psiWeight, hn]
    rw [heq]
    exact (Complex.continuous_ofReal.measurable.comp
      (Finset.measurable_sum Finset.univ fun a _ ↦
        ((PiLp.continuous_apply 2 (fun _ : Fin d × Fin n ↦ ℝ)
          (a, ⟨n - 1, by omega⟩)).pow 2).measurable)).mul
      (Finset.measurable_prod Finset.univ fun l _ ↦ Finset.measurable_prod Finset.univ fun a _ ↦
        (measurable_const.indicator measurableSet_Icc).comp
          (PiLp.continuous_apply 2 (fun _ : Fin d × Fin n ↦ ℝ) (a, l)).measurable)
  · have heq : psiWeight d n δ = fun _ ↦ 0 := by ext σ; simp [psiWeight, hn]
    rw [heq]; exact measurable_const

/-- `AEStronglyMeasurable` property of `psiWeight d n δ` with respect to Lebesgue measure. -/
theorem aestronglyMeasurable_psiWeight (d n : ℕ) (δ : ℝ) :
    AEStronglyMeasurable (psiWeight d n δ) volume :=
  (measurable_psiWeight d n δ).aestronglyMeasurable

private lemma coord_abs_le_of_psiWeight_ne_zero (d n : ℕ) (δ : ℝ) (σ : EuclideanLatticeConfig d n)
    (hσ : psiWeight d n δ σ ≠ 0) (p : Fin d × Fin n) :
    |σ p| ≤ (p.2 : ℝ) + 1 + δ := by
  have hn : 1 ≤ n := by by_contra h; exact hσ (by simp [psiWeight, h])
  simp only [psiWeight, hn, reduceDIte] at hσ
  have hmem : σ (p.1, p.2) ∈ Set.Icc (-((p.2 : ℝ) + 1 + δ)) ((p.2 : ℝ) + 1 + δ) := by
    by_contra hnmem
    exact (mul_ne_zero_iff.mp hσ).2 (Finset.prod_eq_zero (Finset.mem_univ p.2)
      (Finset.prod_eq_zero (Finset.mem_univ p.1) (Set.indicator_of_notMem hnmem _)))
  exact abs_le.mpr (Set.mem_Icc.mp hmem)

/-- `psiWeight d n δ` has compact support for all `d, n : ℕ` and `0 ≤ δ`. -/
theorem hasCompactSupport_psiWeight (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    HasCompactSupport (psiWeight d n δ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanLatticeConfig d n) (√((d * n : ℝ) * ((n : ℝ) + δ) ^ 2)))
    fun σ hσ ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ p : Fin d × Fin n, σ p ^ 2
      ≤ ∑ _ : Fin d × Fin n, ((n : ℝ) + δ) ^ 2 := Finset.sum_le_sum fun p _ ↦ by
        have h1 := coord_abs_le_of_psiWeight_ne_zero d n δ σ (Function.mem_support.mp hσ) p
        have hp2 : (p.2 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.2.isLt
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (σ p)]) (by linarith)
    _ = (d * n : ℝ) * ((n : ℝ) + δ) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

/-- Explicit pointwise norm bound `‖psiWeight d n δ σ‖ ≤ d * (n + δ) ^ 2` for `0 ≤ δ`. -/
theorem norm_psiWeight_le (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (σ : EuclideanLatticeConfig d n) :
    ‖psiWeight d n δ σ‖ ≤ (d : ℝ) * ((n : ℝ) + δ) ^ 2 := by
  by_cases h0 : psiWeight d n δ σ = 0
  · rw [h0, norm_zero]; positivity
  · have hn : 1 ≤ n := by by_contra h; exact h0 (by simp [psiWeight, h])
    have hbox1 : (∏ l : Fin n, ∏ a : Fin d,
        (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator
          (fun _ ↦ (1 : ℂ)) (σ (a, l))) = 1 :=
      Finset.prod_eq_one fun l _ ↦ Finset.prod_eq_one fun a _ ↦
        Set.indicator_of_mem (Set.mem_Icc.mpr
          (abs_le.mp (coord_abs_le_of_psiWeight_ne_zero d n δ σ h0 (a, l)))) _
    simp only [psiWeight, hn, reduceDIte, hbox1, mul_one, Complex.norm_real]
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    calc ∑ a : Fin d, σ (a, ⟨n - 1, by omega⟩) ^ 2
        ≤ ∑ _ : Fin d, ((n : ℝ) + δ) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
          have h1 := coord_abs_le_of_psiWeight_ne_zero d n δ σ h0 (a, ⟨n - 1, by omega⟩)
          have hlast : (((⟨n - 1, by omega⟩ : Fin n) : ℕ) : ℝ) + 1 = (n : ℝ) := by
            simp [Nat.cast_sub hn]
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (σ (a, ⟨n - 1, by omega⟩))])
            (by linarith)
      _ = (d : ℝ) * ((n : ℝ) + δ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Uniform boundedness of `psiWeight d n δ` for `0 ≤ δ`. -/
theorem exists_bound_norm_psiWeight (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C, ∀ σ : EuclideanLatticeConfig d n, ‖psiWeight d n δ σ‖ ≤ C :=
  ⟨(d : ℝ) * ((n : ℝ) + δ) ^ 2, norm_psiWeight_le d n δ hδ⟩

/-- `psiWeight d n δ` is Lebesgue integrable for all `d, n : ℕ` and `0 ≤ δ`. -/
theorem integrable_psiWeight (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    Integrable (psiWeight d n δ) volume :=
  integrable_of_hasCompactSupport_bdd (aestronglyMeasurable_psiWeight d n δ)
    (hasCompactSupport_psiWeight d n δ hδ) (exists_bound_norm_psiWeight d n δ hδ)

/-- `psiWeight d n δ` belongs to $L^2$ for all `d, n : ℕ` and `0 ≤ δ`. -/
theorem memLp_two_psiWeight (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    MemLp (psiWeight d n δ) 2 volume :=
  memLp_two_of_hasCompactSupport_bdd (aestronglyMeasurable_psiWeight d n δ)
    (hasCompactSupport_psiWeight d n δ hδ) (exists_bound_norm_psiWeight d n δ hδ)

/-- Measurability of `fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ`. -/
theorem measurable_psiWeight_mul_psiProd (d n : ℕ) (δ : ℝ) :
    Measurable (fun σ : EuclideanLatticeConfig d n ↦ psiWeight d n δ σ * psiProd d n δ σ) :=
  (measurable_psiWeight d n δ).mul (measurable_psiProd d n δ)

/-- `AEStronglyMeasurable` property of `fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ`. -/
theorem aestronglyMeasurable_psiWeight_mul_psiProd (d n : ℕ) (δ : ℝ) :
    AEStronglyMeasurable (fun σ : EuclideanLatticeConfig d n ↦
      psiWeight d n δ σ * psiProd d n δ σ) volume :=
  (measurable_psiWeight_mul_psiProd d n δ).aestronglyMeasurable

/-- Compact support of `fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ` for `0 ≤ δ`. -/
theorem hasCompactSupport_psiWeight_mul_psiProd (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    HasCompactSupport (fun σ : EuclideanLatticeConfig d n ↦ psiWeight d n δ σ * psiProd d n δ σ) :=
  (hasCompactSupport_psiWeight d n δ hδ).mul_right

/-- Pointwise norm bound for `psiWeight d n δ σ * psiProd d n δ σ` when `0 ≤ δ`. -/
theorem norm_psiWeight_mul_psiProd_le (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (σ : EuclideanLatticeConfig d n) :
    ‖psiWeight d n δ σ * psiProd d n δ σ‖ ≤ (d : ℝ) * ((n : ℝ) + δ) ^ 2 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (norm_psiProd_le_one d n δ σ)).trans
    (norm_psiWeight_le d n δ hδ σ)

/-- Lebesgue integrability of `fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ` for `0 ≤ δ`. -/
theorem integrable_psiWeight_mul_psiProd (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    Integrable (fun σ : EuclideanLatticeConfig d n ↦ psiWeight d n δ σ * psiProd d n δ σ) volume :=
  integrable_of_hasCompactSupport_bdd (aestronglyMeasurable_psiWeight_mul_psiProd d n δ)
    (hasCompactSupport_psiWeight_mul_psiProd d n δ hδ)
    ⟨(d : ℝ) * ((n : ℝ) + δ) ^ 2, norm_psiWeight_mul_psiProd_le d n δ hδ⟩

/-- $L^2$ membership of `fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ` for `0 ≤ δ`. -/
theorem memLp_two_psiWeight_mul_psiProd (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    MemLp (fun σ : EuclideanLatticeConfig d n ↦ psiWeight d n δ σ * psiProd d n δ σ) 2 volume :=
  memLp_two_of_hasCompactSupport_bdd (aestronglyMeasurable_psiWeight_mul_psiProd d n δ)
    (hasCompactSupport_psiWeight_mul_psiProd d n δ hδ)
    ⟨(d : ℝ) * ((n : ℝ) + δ) ^ 2, norm_psiWeight_mul_psiProd_le d n δ hδ⟩

private lemma delta_lt_half_of_lt_sqrt_sub' {n : ℕ} (hn : 1 ≤ n) {δ : ℝ}
    (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) : δ < 1 / 2 := by
  have hlt : √((n : ℝ) ^ 2 + 1) < (n : ℝ) + 1 / 2 := by
    refine (Real.sqrt_lt' (by positivity)).mpr ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  linarith

private lemma lattice_annulus_mem_iff' (d n : ℕ) (hn : 1 ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) (j k : Fin (n + 1)) (hjk : j < k)
    (σ : IntegerLatticeConfig d n) :
    sigmaVec (latticeEmbed d n σ) k - sigmaVec (latticeEmbed d n σ) j ∈
        annulusSet d (1 / 2 - δ) ((k : ℝ) - j + δ) ↔
      (∑ a : Fin d, ((coordVertexAt (R := ℤ) σ k a : ℝ) -
        (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2) ∈ Set.Icc (1 / 2 : ℝ) (((k : ℝ) - j) ^ 2) := by
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub' hn hδ1
  let S : ℤ := ∑ a : Fin d, (coordVertexAt (R := ℤ) σ k a - coordVertexAt (R := ℤ) σ j a) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_r : (∑ a : Fin d, ((coordVertexAt (R := ℤ) σ k a : ℝ) -
      (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2) = (S : ℝ) := by simp [S]
  have hnorm :
      ‖sigmaVec (latticeEmbed d n σ) k - sigmaVec (latticeEmbed d n σ) j‖ = √(S : ℝ) := by
    have hsq :
        ‖sigmaVec (latticeEmbed d n σ) k - sigmaVec (latticeEmbed d n σ) j‖ ^ 2 = (S : ℝ) := by
      rw [norm_sq_sigmaVec_sub, ← hS_r]
      refine Finset.sum_congr rfl fun a _ ↦ congrArg (· ^ 2) ?_
      congr 1 <;> [cases k using Fin.cases <;> simp; cases j using Fin.cases <;> simp]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [mem_annulusSet_iff, hnorm, hS_r, Set.mem_Icc]
  refine and_congr ?_ ?_
  · rw [← Real.sqrt_sq (by linarith : 0 ≤ (1 / 2 : ℝ) - δ),
      Real.sqrt_le_sqrt_iff (by exact_mod_cast hS_nn)]
    have hsq_lt : (1 / 2 - δ) ^ 2 < 1 := by nlinarith
    refine ⟨fun hle ↦ by
        by_contra hnle; have hlt : S < 1 := by exact_mod_cast (by linarith : (S : ℝ) < 1)
        have : (S : ℝ) ≤ 0 := by exact_mod_cast Int.le_of_lt_add_one hlt
        nlinarith,
      fun hh ↦ by
        have : (0 : ℤ) < S := by exact_mod_cast (by linarith : (0 : ℝ) < (S : ℝ))
        have : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast this
        linarith⟩
  · let m : ℕ := (k : ℕ) - (j : ℕ)
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m ≤ n)
    have hkj : (k : ℝ) - j = (m : ℝ) := by simp [m, Nat.cast_sub (le_of_lt hjk)]
    rw [hkj, ← Real.sqrt_sq (by positivity : 0 ≤ (m : ℝ) + δ),
      Real.sqrt_le_sqrt_iff (by positivity)]
    have hnd : ((n : ℝ) + δ) ^ 2 < (n : ℝ) ^ 2 + 1 := by
      have h2 := sq_lt_sq' (a := (n : ℝ) + δ) (b := √((n : ℝ) ^ 2 + 1)) (by linarith) (by linarith)
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hrem : 2 * (m : ℝ) * δ + δ ^ 2 < 1 := by nlinarith
    rw [show ((m : ℝ) + δ) ^ 2 = (m : ℝ) ^ 2 + (2 * (m : ℝ) * δ + δ ^ 2) by ring]
    refine ⟨fun hle ↦ by
        by_contra hnle
        have hgt : ((m : ℤ) ^ 2 : ℤ) < S := by exact_mod_cast not_le.mp hnle
        have hge : (((m : ℤ) ^ 2 + 1 : ℤ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast hgt
        push_cast at hge; linarith,
      fun hle ↦ by nlinarith⟩

private lemma prod_orderedPair_eq_double_prod' {α : Type*} [CommMonoid α]
    (n : ℕ) (f : Fin (n + 1) → Fin (n + 1) → α) :
    (∏ p : OrderedPair n, f p.1.1 p.1.2) =
      ∏ j : Fin (n + 1), ∏ k : Fin (n + 1), if j < k then f j k else 1 := by
  classical
  rw [← Fintype.prod_prod_type', ← Finset.prod_filter_mul_prod_filter_not
    (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))) (fun p ↦ p.1 < p.2)]
  have hnot : (∏ p ∈ Finset.univ.filter (fun p : Fin (n + 1) × Fin (n + 1) ↦ ¬ p.1 < p.2),
      if p.1 < p.2 then f p.1 p.2 else 1) = 1 :=
    Finset.prod_eq_one fun p hp ↦ by simp [(Finset.mem_filter.mp hp).2]
  rw [hnot, mul_one]
  exact Finset.prod_bij (fun p _ ↦ p.1) (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩)
    (fun p _ ↦ by simp [p.2])

/-- **Exact weighted lattice-sum identity** (Section 5): for `1 ≤ n` and
`0 ≤ δ < √(n^2 + 1) - n`, summing `psiWeight d n δ * psiProd d n δ` over $\mathbb{Z}^{dn}$
recovers `sawEndNormSqSum d n`. -/
theorem sawEndNormSqSum_eq_tsum_psiWeight_mul_psiProd (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    ((sawEndNormSqSum d n : ℝ) : ℂ) =
      ∑' σ : IntegerLatticeConfig d n,
        psiWeight d n δ (latticeEmbed d n σ) * psiProd d n δ (latticeEmbed d n σ) := by
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub' hn hδ1
  have hreal := congrArg ((↑) : ℝ → ℂ) (sawEndNormSqSum_eq_tsum_sigma d n)
  rw [Complex.ofReal_tsum] at hreal
  refine hreal.trans (tsum_congr fun σ ↦ ?_)
  split_ifs with hbox
  · have hbox_mem : ∀ (l : Fin n) (a : Fin d),
        latticeEmbed d n σ (a, l) ∈ Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ) := fun l a ↦ by
      have habs := abs_le.mp (hbox a l)
      have h1 : -((l : ℝ) + 1) ≤ (σ (a, l) : ℝ) := by exact_mod_cast habs.1
      have h2 : (σ (a, l) : ℝ) ≤ (l : ℝ) + 1 := by exact_mod_cast habs.2
      rw [latticeEmbed_apply, Set.mem_Icc]; exact ⟨by linarith, by linarith⟩
    have hwt : psiWeight d n δ (latticeEmbed d n σ) =
        (((∑ a : Fin d, ((coordVertexAt (R := ℤ) σ (Fin.last n) a : ℤ) : ℝ) ^ 2) : ℝ) : ℂ) := by
      simp only [psiWeight, hn, reduceDIte]
      rw [Finset.prod_eq_one (fun l _ ↦ Finset.prod_eq_one fun a _ ↦
        Set.indicator_of_mem (hbox_mem l a) _), mul_one]
      refine congrArg ((↑) : ℝ → ℂ) (Finset.sum_congr rfl fun a _ ↦ ?_)
      have hlast_fin : Fin.last n = (⟨n - 1, by omega⟩ : Fin n).succ := Fin.ext (by simp; omega)
      rw [hlast_fin, coordVertexAt_succ, latticeEmbed_apply]
    have hprod : psiProd d n δ (latticeEmbed d n σ) =
        ∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
          if j < k then
            Set.indicator (Set.Icc (1 / 2 : ℝ) (((k : ℝ) - j) ^ 2)) (fun _ ↦ (1 : ℂ))
              (∑ a : Fin d, ((coordVertexAt (R := ℤ) σ k a : ℝ) -
                (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2)
          else 1 := by
      trans (∏ j : Fin (n + 1), ∏ k : Fin (n + 1),
        if j < k then psiFactor d n δ j k (latticeEmbed d n σ) else 1)
      · exact prod_orderedPair_eq_double_prod' n
          (fun j k ↦ psiFactor d n δ j k (latticeEmbed d n σ))
      refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
      split_ifs with hjk
      · rw [psiFactor_def, ite_eq_left hjk, Finset.prod_eq_one (fun l _ ↦ by
            split_ifs
            · rfl
            · exact Finset.prod_eq_one fun a _ ↦ Set.indicator_of_mem (hbox_mem l a) _), mul_one]
        have hiff := lattice_annulus_mem_iff' d n hn hδ0 hδ1 j k hjk σ
        by_cases hm : (∑ a : Fin d, ((coordVertexAt (R := ℤ) σ k a : ℝ) -
            (coordVertexAt (R := ℤ) σ j a : ℝ)) ^ 2) ∈ Set.Icc (1 / 2 : ℝ) (((k : ℝ) - j) ^ 2)
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hiff.mpr hm)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hiff.mp hm)]
      · rfl
    rw [hwt, hprod, Complex.ofReal_mul]
    congr 1; rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Complex.ofReal_prod]
    exact Finset.prod_congr rfl fun k _ ↦ by simp only [Set.indicator_apply]; split_ifs <;> simp
  · simp only [Complex.ofReal_zero]
    have hnot : ∃ (a : Fin d) (l : Fin n), (l : ℤ) + 1 < |σ (a, l)| := by
      by_contra hall; push Not at hall; exact hbox hall
    rcases hnot with ⟨a₀, l₀, hbad⟩
    have hnmem : latticeEmbed d n σ (a₀, l₀) ∉
        Set.Icc (-((l₀ : ℝ) + 1 + δ)) ((l₀ : ℝ) + 1 + δ) := fun hm ↦ by
      rw [latticeEmbed_apply, Set.mem_Icc] at hm
      have habs : |(σ (a₀, l₀) : ℝ)| ≤ (l₀ : ℝ) + 1 + δ := abs_le.mpr hm
      have hge : (((l₀ : ℤ) + 2 : ℤ) : ℝ) ≤ (|σ (a₀, l₀)| : ℝ) := by
        exact_mod_cast (by omega : (l₀ : ℤ) + 2 ≤ |σ (a₀, l₀)|)
      push_cast at hge; linarith
    have hwt0 : psiWeight d n δ (latticeEmbed d n σ) = 0 := by
      simp only [psiWeight, hn, reduceDIte]
      rw [Finset.prod_eq_zero (Finset.mem_univ l₀)
        (Finset.prod_eq_zero (Finset.mem_univ a₀) (Set.indicator_of_notMem hnmem _)), mul_zero]
    rw [hwt0, zero_mul]

/-! ### Part 3: Closed-Form Fourier Transform of `psiWeight` and Section 5 Counterexamples -/

/-- Fourier transform of the non-endpoint box slices `l ≠ n - 1` appearing in `psiWeight d n δ`. -/
noncomputable def psiWeightPrefixFourier (d n : ℕ) (δ : ℝ)
    (ξ : EuclideanLatticeConfig d n) : ℂ :=
  if hn : 1 ≤ n then
    let lastIdx : Fin n := ⟨n - 1, by omega⟩
    ∏ l : Fin n, if l = lastIdx then 1 else
      ∏ a : Fin d, ((2 * ((l : ℝ) + 1 + δ) *
        Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) * ξ (a, l)) : ℝ) : ℂ)
  else 0

/-- Definitional unfolding lemma for `psiWeightPrefixFourier`. -/
theorem psiWeightPrefixFourier_def (d n : ℕ) (δ : ℝ) (ξ : EuclideanLatticeConfig d n) :
    psiWeightPrefixFourier d n δ ξ =
      if hn : 1 ≤ n then
        let lastIdx : Fin n := ⟨n - 1, by omega⟩
        ∏ l : Fin n, if l = lastIdx then 1 else
          ∏ a : Fin d, ((2 * ((l : ℝ) + 1 + δ) *
            Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) * ξ (a, l)) : ℝ) : ℂ)
      else 0 :=
  rfl

/-- Closed-form Fourier transform formula for `psiWeight d n δ` on `EuclideanLatticeConfig d n`. -/
noncomputable def psiWeightFourierFormula (d n : ℕ) (δ : ℝ)
    (ξ : EuclideanLatticeConfig d n) : ℂ :=
  if hn : 1 ≤ n then
    let lastIdx : Fin n := ⟨n - 1, by omega⟩
    (∏ l : Fin n, if l = lastIdx then 1 else
      ∏ a : Fin d, ((2 * ((l : ℝ) + 1 + δ) *
        Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) * ξ (a, l)) : ℝ) : ℂ)) *
    ∑ b : Fin d,
      ((∏ a : Fin d, if a = b then 1 else
          ((2 * ((n : ℝ) + δ) *
            Real.sinc (2 * Real.pi * ((n : ℝ) + δ) * ξ (a, lastIdx)) : ℝ) : ℂ)) *
       𝓕 (Set.indicator (Set.Icc (-((n : ℝ) + δ)) ((n : ℝ) + δ))
           (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ))) (ξ (b, lastIdx)))
  else 0

/-- Definitional unfolding lemma for `psiWeightFourierFormula`. -/
theorem psiWeightFourierFormula_def (d n : ℕ) (δ : ℝ) (ξ : EuclideanLatticeConfig d n) :
    psiWeightFourierFormula d n δ ξ =
      if hn : 1 ≤ n then
        let lastIdx : Fin n := ⟨n - 1, by omega⟩
        (∏ l : Fin n, if l = lastIdx then 1 else
          ∏ a : Fin d, ((2 * ((l : ℝ) + 1 + δ) *
            Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) * ξ (a, l)) : ℝ) : ℂ)) *
        ∑ b : Fin d,
          ((∏ a : Fin d, if a = b then 1 else
              ((2 * ((n : ℝ) + δ) *
                Real.sinc (2 * Real.pi * ((n : ℝ) + δ) * ξ (a, lastIdx)) : ℝ) : ℂ)) *
           𝓕 (Set.indicator (Set.Icc (-((n : ℝ) + δ)) ((n : ℝ) + δ))
               (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ))) (ξ (b, lastIdx)))
      else 0 :=
  rfl

private lemma fourierIntegral_fintype_prod {ι : Type*} [Fintype ι]
    (g : ι → ℝ → ℂ) (ξ : EuclideanSpace ℝ ι) :
    𝓕 (fun σ : EuclideanSpace ℝ ι ↦ ∏ i : ι, g i (σ i)) ξ = ∏ i : ι, 𝓕 (g i) (ξ i) := by
  rw [Real.fourier_eq]
  have hchar : ∀ σ : EuclideanSpace ℝ ι,
      𝐞 (-⟪σ, ξ⟫) • (∏ i : ι, g i (σ i)) = ∏ i : ι, (𝐞 (-⟪σ i, ξ i⟫) • g i (σ i)) := fun σ ↦ by
    simp only [Circle.smul_def, smul_eq_mul]; rw [Finset.prod_mul_distrib]; congr 1
    rw [PiLp.inner_apply, ← Finset.sum_neg_distrib]
    simp only [Real.fourierChar_apply]; rw [← Complex.exp_sum]; congr 1
    rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [hchar]
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).integral_comp'
    (fun x : ι → ℝ ↦ ∏ i : ι, 𝐞 (-⟪x i, ξ i⟫) • g i (x i))
  change (∫ x : EuclideanSpace ℝ ι,
      ∏ i : ι, 𝐞 (-⟪(MeasurableEquiv.toLp 2 (ι → ℝ)).symm x i, ξ i⟫) •
        g i ((MeasurableEquiv.toLp 2 (ι → ℝ)).symm x i)) = _
  rw [hmp, MeasureTheory.integral_fintype_prod_volume_eq_prod
    (f := fun i (y : ℝ) ↦ 𝐞 (-⟪y, ξ i⟫) • g i y)]
  exact Finset.prod_congr rfl fun i _ ↦ (Real.fourier_eq (g i) (ξ i)).symm

/-- **Closed-form Fourier transform of `psiWeight`** (repaired Section 5 identity): for `1 ≤ n`
and `0 ≤ δ`, `𝓕 (psiWeight d n δ) ξ = psiWeightFourierFormula d n δ ξ`. -/
theorem fourierIntegral_psiWeight (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 ≤ δ)
    (ξ : EuclideanLatticeConfig d n) :
    𝓕 (psiWeight d n δ) ξ = psiWeightFourierFormula d n δ ξ := by
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hlast_rad : (lastIdx : ℝ) + 1 + δ = (n : ℝ) + δ := by simp [lastIdx, Nat.cast_sub hn]
  let boxInd : Fin n → ℝ → ℂ := fun l x ↦
    (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator (fun _ ↦ (1 : ℂ)) x
  let g : Fin d → (Fin d × Fin n) → ℝ → ℂ := fun b p x ↦
    if p = (b, lastIdx) then
      Set.indicator (Set.Icc (-((n : ℝ) + δ)) ((n : ℝ) + δ)) (fun t : ℝ ↦ ((t ^ 2 : ℝ) : ℂ)) x
    else boxInd p.2 x
  let term : Fin d → EuclideanLatticeConfig d n → ℂ := fun b σ ↦ ∏ p : Fin d × Fin n, g b p (σ p)
  have hsplit : ∀ σ : EuclideanLatticeConfig d n, psiWeight d n δ σ = ∑ b : Fin d, term b σ := by
    intro σ
    simp only [psiWeight, hn, reduceDIte, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change ((σ (b, lastIdx) ^ 2 : ℝ) : ℂ) * (∏ l : Fin n, ∏ a : Fin d, boxInd l (σ (a, l))) =
      ∏ p : Fin d × Fin n, g b p (σ p)
    rw [Fintype.prod_prod_type_right,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b)]
    have hother : (∏ l ∈ Finset.univ.erase lastIdx, ∏ a : Fin d, boxInd l (σ (a, l))) =
        ∏ l ∈ Finset.univ.erase lastIdx, ∏ a : Fin d, g b (a, l) (σ (a, l)) :=
      Finset.prod_congr rfl fun l hl ↦ Finset.prod_congr rfl fun a _ ↦ by
        have hne : (a, l) ≠ (b, lastIdx) := fun h ↦
          (Finset.mem_erase.mp hl).1 (congrArg Prod.snd h)
        simp only [g, hne, reduceIte]
    have hother_a : (∏ a ∈ Finset.univ.erase b, boxInd lastIdx (σ (a, lastIdx))) =
        ∏ a ∈ Finset.univ.erase b, g b (a, lastIdx) (σ (a, lastIdx)) :=
      Finset.prod_congr rfl fun a ha ↦ by
        have hne : (a, lastIdx) ≠ (b, lastIdx) := fun h ↦
          (Finset.mem_erase.mp ha).1 (congrArg Prod.fst h)
        simp only [g, hne, reduceIte]
    have hself : ((σ (b, lastIdx) ^ 2 : ℝ) : ℂ) * boxInd lastIdx (σ (b, lastIdx)) =
        g b (b, lastIdx) (σ (b, lastIdx)) := by
      simp only [g, boxInd, reduceIte, hlast_rad]
      by_cases hm : σ (b, lastIdx) ∈ Set.Icc (-((n : ℝ) + δ)) ((n : ℝ) + δ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm, mul_one]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm, mul_zero]
    rw [hother, hother_a, ← mul_assoc, ← mul_assoc, hself]
  have hterm_int : ∀ b : Fin d,
      Integrable (fun σ : EuclideanLatticeConfig d n ↦ 𝐞 (-⟪σ, ξ⟫) • term b σ) volume := fun b ↦ by
    have hg_int : ∀ p : Fin d × Fin n, Integrable (g b p) volume := fun p ↦ by
      dsimp only [g, boxInd]; split_ifs
      · exact ((by fun_prop : Continuous fun t : ℝ ↦
          ((t ^ 2 : ℝ) : ℂ)).integrableOn_Icc).integrable_indicator measurableSet_Icc
      · exact (integrableOn_const (by simp : volume (Set.Icc (-((p.2 : ℝ) + 1 + δ))
          ((p.2 : ℝ) + 1 + δ)) ≠ ⊤)).integrable_indicator measurableSet_Icc
    have htb : Integrable (term b) volume :=
      ((PiLp.volume_preserving_ofLp (Fin d × Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin d × Fin n → ℝ)).symm.measurableEmbedding).mpr
        (Integrable.fintype_prod (f := g b) hg_int)
    exact (htb.bdd_mul (by fun_prop : Continuous fun σ : EuclideanLatticeConfig d n ↦
      (𝐞 (-⟪σ, ξ⟫) : ℂ)).aestronglyMeasurable (c := 1) (.of_forall fun _ ↦ by simp)).congr
      (.of_forall fun _ ↦ by simp [Circle.smul_def])
  have hF_sum : 𝓕 (psiWeight d n δ) ξ = ∑ b : Fin d, 𝓕 (term b) ξ := by
    rw [Real.fourier_eq]; simp_rw [hsplit, Finset.smul_sum]
    rw [MeasureTheory.integral_finsetSum _ fun b _ ↦ hterm_int b]
    exact Finset.sum_congr rfl fun b _ ↦ (Real.fourier_eq (term b) ξ).symm
  rw [hF_sum, psiWeightFourierFormula_def, dite_eq_left hn]; dsimp only; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [fourierIntegral_fintype_prod (g b) ξ, Fintype.prod_prod_type_right,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx)]
  have hother_l : (∏ l ∈ Finset.univ.erase lastIdx, ∏ a : Fin d, 𝓕 (g b (a, l)) (ξ (a, l))) =
      ∏ l : Fin n, if l = lastIdx then 1 else
        ∏ a : Fin d, ((2 * ((l : ℝ) + 1 + δ) *
          Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) * ξ (a, l)) : ℝ) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx), ite_eq_left rfl, one_mul]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    have hne_l : l ≠ lastIdx := (Finset.mem_erase.mp hl).1
    rw [ite_eq_right hne_l]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    have hne : (a, l) ≠ (b, lastIdx) := fun h ↦ hne_l (congrArg Prod.snd h)
    simp only [g, boxInd, hne, reduceIte]
    exact MeasureTheory.fourierIntegral_indicator_Icc_eq_sinc (by positivity) (ξ (a, l))
  have hlast_l : (∏ a : Fin d, 𝓕 (g b (a, lastIdx)) (ξ (a, lastIdx))) =
      (∏ a : Fin d, if a = b then 1 else ((2 * ((n : ℝ) + δ) *
          Real.sinc (2 * Real.pi * ((n : ℝ) + δ) * ξ (a, lastIdx)) : ℝ) : ℂ)) *
        𝓕 (Set.indicator (Set.Icc (-((n : ℝ) + δ)) ((n : ℝ) + δ))
          (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ))) (ξ (b, lastIdx)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b),
      ← Finset.mul_prod_erase Finset.univ (fun a : Fin d ↦ if a = b then 1 else _)
        (Finset.mem_univ b), ite_eq_left rfl, one_mul, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun a ha ↦ ?_
      have hne_a : a ≠ b := (Finset.mem_erase.mp ha).1
      have hne : (a, lastIdx) ≠ (b, lastIdx) := fun h ↦ hne_a (congrArg Prod.fst h)
      simp only [g, boxInd, hne, hne_a, reduceIte, hlast_rad]
      exact MeasureTheory.fourierIntegral_indicator_Icc_eq_sinc (by positivity) (ξ (a, lastIdx))
    · simp only [g, reduceIte]
  rw [hother_l, hlast_l, mul_comm]

/-- Explicit trigonometric closed form for `𝓕 (psiWeight d n δ) ξ` when `1 ≤ n` and `0 ≤ δ`. -/
theorem fourierIntegral_psiWeight_eq_trig (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 ≤ δ)
    (ξ : EuclideanLatticeConfig d n) :
    𝓕 (psiWeight d n δ) ξ =
      let lastIdx : Fin n := ⟨n - 1, by omega⟩
      let R : ℝ := (n : ℝ) + δ
      psiWeightPrefixFourier d n δ ξ *
        ∑ b : Fin d,
          ((∏ a : Fin d, if a = b then 1 else
              ((2 * R * Real.sinc (2 * Real.pi * R * ξ (a, lastIdx)) : ℝ) : ℂ)) *
           if ξ (b, lastIdx) = 0 then ((2 * R ^ 3 / 3 : ℝ) : ℂ)
           else ((R ^ 2 * Real.sin (2 * Real.pi * R * ξ (b, lastIdx)) /
               (Real.pi * ξ (b, lastIdx)) +
             R * Real.cos (2 * Real.pi * R * ξ (b, lastIdx)) /
               (Real.pi ^ 2 * ξ (b, lastIdx) ^ 2) -
             Real.sin (2 * Real.pi * R * ξ (b, lastIdx)) /
               (2 * Real.pi ^ 3 * ξ (b, lastIdx) ^ 3) : ℝ) : ℂ)) := by
  rw [fourierIntegral_psiWeight d n hn δ hδ ξ, psiWeightFourierFormula_def,
    psiWeightPrefixFourier_def, dite_eq_left hn, dite_eq_left hn]
  dsimp only; congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [MeasureTheory.fourierIntegral_sq_mul_indicator_Icc_eq_trig (by positivity)]

/-- Second-derivative form of `𝓕 (psiWeight d n δ) ξ` for `1 ≤ n` and `0 ≤ δ`, showing the exact
prefactor `-(4 * π ^ 2)⁻¹` and cross-coordinate `sinc` factors. -/
theorem fourierIntegral_psiWeight_eq_deriv (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 ≤ δ)
    (ξ : EuclideanLatticeConfig d n) :
    𝓕 (psiWeight d n δ) ξ =
      let lastIdx : Fin n := ⟨n - 1, by omega⟩
      let R : ℝ := (n : ℝ) + δ
      psiWeightPrefixFourier d n δ ξ *
        ∑ b : Fin d,
          ((∏ a : Fin d, if a = b then 1 else
              ((2 * R * Real.sinc (2 * Real.pi * R * ξ (a, lastIdx)) : ℝ) : ℂ)) *
           if ξ (b, lastIdx) = 0 then ((2 * R ^ 3 / 3 : ℝ) : ℂ)
           else -((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
             deriv (deriv (fun η : ℝ ↦
               ((2 * R * Real.sinc (2 * Real.pi * R * η) : ℝ) : ℂ))) (ξ (b, lastIdx))) := by
  rw [fourierIntegral_psiWeight d n hn δ hδ ξ, psiWeightFourierFormula_def,
    psiWeightPrefixFourier_def, dite_eq_left hn, dite_eq_left hn]
  dsimp only; congr 1
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [MeasureTheory.fourierIntegral_sq_mul_indicator_Icc (by positivity)]

/-- Two-dimensional specialization (`d = 2`) of `fourierIntegral_psiWeight`, explicitly displaying
the cross-coordinate factors for both `ξ (0, lastIdx)` and `ξ (1, lastIdx)`. -/
theorem fourierIntegral_psiWeight_two (n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 ≤ δ)
    (ξ : EuclideanLatticeConfig 2 n) :
    𝓕 (psiWeight 2 n δ) ξ =
      let lastIdx : Fin n := ⟨n - 1, by omega⟩
      (∏ l : Fin n, if l = lastIdx then 1 else
        ((2 * ((l : ℝ) + 1 + δ) *
          Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) * ξ (0, l)) : ℝ) : ℂ) *
        ((2 * ((l : ℝ) + 1 + δ) *
          Real.sinc (2 * Real.pi * ((l : ℝ) + 1 + δ) * ξ (1, l)) : ℝ) : ℂ)) *
      (((2 * ((n : ℝ) + δ) *
          Real.sinc (2 * Real.pi * ((n : ℝ) + δ) * ξ (1, lastIdx)) : ℝ) : ℂ) *
        𝓕 (Set.indicator (Set.Icc (-((n : ℝ) + δ)) ((n : ℝ) + δ))
            (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ))) (ξ (0, lastIdx)) +
       ((2 * ((n : ℝ) + δ) *
          Real.sinc (2 * Real.pi * ((n : ℝ) + δ) * ξ (0, lastIdx)) : ℝ) : ℂ) *
        𝓕 (Set.indicator (Set.Icc (-((n : ℝ) + δ)) ((n : ℝ) + δ))
            (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ))) (ξ (1, lastIdx))) := by
  rw [fourierIntegral_psiWeight 2 n hn δ hδ ξ, psiWeightFourierFormula_def, dite_eq_left hn]
  dsimp only; congr 1
  · exact Finset.prod_congr rfl fun l _ ↦ by split_ifs <;> [rfl; rw [Fin.prod_univ_two]]
  · rw [Fin.sum_univ_two]; simp [Fin.prod_univ_two]

/-- Origin evaluation of `𝓕 (psiWeight d n δ)` for `1 ≤ n` and `0 ≤ δ`:
`d * (n + δ) ^ 2 / 3 * ∏ l : Fin n, (2 * (l + 1 + δ)) ^ d`. -/
theorem fourierIntegral_psiWeight_at_zero (d n : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 ≤ δ) :
    𝓕 (psiWeight d n δ) 0 =
      (((d : ℝ) * ((n : ℝ) + δ) ^ 2 / 3 *
        ∏ l : Fin n, (2 * ((l : ℝ) + 1 + δ)) ^ d : ℝ) : ℂ) := by
  rw [fourierIntegral_psiWeight_eq_trig d n hn δ hδ 0, psiWeightPrefixFourier_def, dite_eq_left hn]
  dsimp only
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hlast_rad : (lastIdx : ℝ) + 1 + δ = (n : ℝ) + δ := by simp [lastIdx, Nat.cast_sub hn]
  have h0 : ∀ p : Fin d × Fin n, (0 : EuclideanLatticeConfig d n) p = 0 := fun _ ↦ rfl
  simp only [h0, mul_zero, Real.sinc_zero, mul_one, reduceIte]
  have hl_prod :
      (∏ l : Fin n, if l = lastIdx then (1 : ℂ) else
        ∏ _ : Fin d, ((2 * ((l : ℝ) + 1 + δ) : ℝ) : ℂ)) =
      ∏ l ∈ Finset.univ.erase lastIdx, (((2 * ((l : ℝ) + 1 + δ)) ^ d : ℝ) : ℂ) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx), ite_eq_left rfl, one_mul]
    refine Finset.prod_congr rfl fun l hl ↦ ?_
    rw [ite_eq_right (Finset.mem_erase.mp hl).1, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Complex.ofReal_pow]
  have hsum_b :
      (∑ b : Fin d, (∏ a : Fin d, if a = b then (1 : ℂ) else ((2 * ((n : ℝ) + δ) : ℝ) : ℂ)) *
        ((2 * ((n : ℝ) + δ) ^ 3 / 3 : ℝ) : ℂ)) =
      (((d : ℝ) * ((n : ℝ) + δ) ^ 2 / 3 * (2 * ((n : ℝ) + δ)) ^ d : ℝ) : ℂ) := by
    cases d with
    | zero => simp
    | succ d' =>
      have hterm : ∀ b : Fin (d' + 1),
          (∏ a : Fin (d' + 1), if a = b then (1 : ℂ) else ((2 * ((n : ℝ) + δ) : ℝ) : ℂ)) =
            (((2 * ((n : ℝ) + δ)) ^ d' : ℝ) : ℂ) := fun b ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), ite_eq_left rfl, one_mul,
          Finset.prod_congr rfl (fun a ha ↦ ite_eq_right (Finset.mem_erase.mp ha).1),
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
          Fintype.card_fin, Nat.add_sub_cancel, Complex.ofReal_pow]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  have hfull : (∏ l : Fin n, (2 * ((l : ℝ) + 1 + δ)) ^ d) =
      (2 * ((n : ℝ) + δ)) ^ d * ∏ l ∈ Finset.univ.erase lastIdx, (2 * ((l : ℝ) + 1 + δ)) ^ d := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ lastIdx), hlast_rad]
  rw [hl_prod, hsum_b, hfull, ← Complex.ofReal_prod]; push_cast; ring

/-- At `d = 2, n = 1, δ = 0, ξ = 0`, the exact Fourier transform `𝓕 (psiWeight 2 1 0) 0` equals
`8 / 3`. -/
theorem fourierIntegral_psiWeight_two_one_zero :
    𝓕 (psiWeight 2 1 0) 0 = ((8 / 3 : ℝ) : ℂ) := by
  rw [fourierIntegral_psiWeight_at_zero 2 1 le_rfl 0 le_rfl]; norm_num

/-- Literal formula displayed in Section 5 of `arXiv:2504.13093v2` (p. 12) for
$\widehat{\psi_n}(\xi)$ specialized at `d = 2, n = 1`. -/
noncomputable def paperPsiOneFourier (ξ : EuclideanLatticeConfig 2 1) : ℂ :=
  deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) (ξ (0, 0)) +
    deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) (ξ (1, 0))

/-- Definitional unfolding lemma for `paperPsiOneFourier`. -/
theorem paperPsiOneFourier_def (ξ : EuclideanLatticeConfig 2 1) :
    paperPsiOneFourier ξ =
      deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) (ξ (0, 0)) +
        deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) (ξ (1, 0)) :=
  rfl

private lemma sinc_pi_mul_eq_intervalIntegral (x : ℝ) :
    Real.sinc (Real.pi * x) = ∫ t in (-1 / 2 : ℝ)..(1 / 2), Real.cos (2 * Real.pi * t * x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp; norm_num
  · have hne : 2 * Real.pi * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hx
    have hderiv : ∀ t ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun s : ℝ ↦ Real.sin (2 * Real.pi * s * x) / (2 * Real.pi * x))
          (Real.cos (2 * Real.pi * t * x)) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * s * x) (2 * Real.pi * x) t := by
        convert ((hasDerivAt_id' t).const_mul (2 * Real.pi)).mul_const x using 1; ring
      exact ((Real.hasDerivAt_sin _).comp t hlin |>.div_const _).congr_deriv (by field_simp [hne])
    have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cos (2 * Real.pi * t * x)) volume
        (-1 / 2 : ℝ) (1 / 2) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Real.cos (2 * Real.pi * t * x)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
      Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx),
      show 2 * Real.pi * (1 / 2 : ℝ) * x = Real.pi * x by ring,
      show 2 * Real.pi * (-1 / 2 : ℝ) * x = -(Real.pi * x) by ring, Real.sin_neg]
    field_simp [Real.pi_ne_zero, hx]; ring

private lemma deriv_deriv_sinc_pi_mul_zero :
    deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) 0 =
      ((-Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ Real.cos (2 * Real.pi * t * x)
  let F' : ℝ → ℝ → ℝ := fun x t ↦ -(2 * Real.pi * t) * Real.sin (2 * Real.pi * t * x)
  let F'' : ℝ → ℝ → ℝ := fun x t ↦ -(2 * Real.pi * t) ^ 2 * Real.cos (2 * Real.pi * t * x)
  have hlin : ∀ t y : ℝ, HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * t * s) (2 * Real.pi * t) y :=
    fun t y ↦ by simpa using (hasDerivAt_id' y).const_mul (2 * Real.pi * t)
  have hderiv1 : ∀ x : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sinc (Real.pi * s))
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), F' x t) x := fun x ↦
    ((intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := F') (bound := fun t ↦ |2 * Real.pi * t|) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun y ↦ (by fun_prop : Continuous (F y)).aestronglyMeasurable)
      ((by fun_prop : Continuous (F x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (F' x)).aestronglyMeasurable)
      (.of_forall fun t _ y _ ↦ by
        simp only [F', Real.norm_eq_abs, abs_mul, abs_neg]; rw [← abs_mul, ← abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      ((by fun_prop : Continuous fun t : ℝ ↦ |2 * Real.pi * t|).intervalIntegrable _ _)
      (.of_forall fun t _ y _ ↦
        ((Real.hasDerivAt_cos _).comp y (hlin t y)).congr_deriv (by ring))).2).congr_of_eventuallyEq
      (Eventually.of_forall sinc_pi_mul_eq_intervalIntegral)
  have hderiv2 : HasDerivAt (fun x : ℝ ↦ ∫ t in (-1 / 2 : ℝ)..(1 / 2), F' x t)
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), F'' 0 t) 0 :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F') (F' := F'') (bound := fun t ↦ (2 * Real.pi * t) ^ 2) (s := Set.univ) Filter.univ_mem
      (Eventually.of_forall fun y ↦ (by fun_prop : Continuous (F' y)).aestronglyMeasurable)
      ((by fun_prop : Continuous (F' 0)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (F'' 0)).aestronglyMeasurable)
      (.of_forall fun t _ y _ ↦ by
        simp only [F'', Real.norm_eq_abs, abs_mul, abs_neg, abs_sq]
        exact mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _))
      ((by fun_prop : Continuous fun t : ℝ ↦ (2 * Real.pi * t) ^ 2).intervalIntegrable _ _)
      (.of_forall fun t _ y _ ↦
        (((Real.hasDerivAt_sin _).comp y (hlin t y)).const_mul (-(2 * Real.pi * t))).congr_deriv
          (by ring))).2
  have heval : (∫ t in (-1 / 2 : ℝ)..(1 / 2), F'' 0 t) = -Real.pi ^ 2 / 3 := by
    have hcongr : (fun t : ℝ ↦ F'' 0 t) = fun t : ℝ ↦ -(4 * Real.pi ^ 2) * t ^ 2 :=
      funext fun t ↦ by dsimp only [F'']; simp; ring
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; ring
  have h1c : deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ)) =
      fun x : ℝ ↦ ((∫ t in (-1 / 2 : ℝ)..(1 / 2), F' x t : ℝ) : ℂ) :=
    funext fun x ↦ (hderiv1 x).ofReal_comp.deriv
  rw [h1c, hderiv2.ofReal_comp.deriv, heval]

/-- Evaluation of `paperPsiOneFourier` at the origin: `paperPsiOneFourier 0 = -2 * π ^ 2 / 3`. -/
theorem paperPsiOneFourier_zero :
    paperPsiOneFourier 0 = ((-2 * Real.pi ^ 2 / 3 : ℝ) : ℂ) := by
  rw [paperPsiOneFourier_def]
  change deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) 0 +
      deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) 0 = _
  rw [deriv_deriv_sinc_pi_mul_zero]; push_cast; ring

/-- **Origin counterexample to Section 5 of `arXiv:2504.13093v2` (p. 12)**: at `d = 2, n = 1, δ = 0`
and `ξ = 0`, `paperPsiOneFourier 0 = -2 * π ^ 2 / 3 ≠ 8 / 3 = 𝓕 (psiWeight 2 1 0) 0`. -/
theorem paperPsiOneFourier_zero_ne_fourierIntegral_psiWeight :
    paperPsiOneFourier 0 ≠ 𝓕 (psiWeight 2 1 0) 0 := by
  rw [paperPsiOneFourier_zero, fourierIntegral_psiWeight_two_one_zero]
  intro h; have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre; linarith [sq_pos_of_pos Real.pi_pos]

/-- Evaluation of `paperPsiOneFourier` at `ξ = (1, 1)`: equals `4`. -/
theorem paperPsiOneFourier_one_eq_four :
    paperPsiOneFourier ((WithLp.equiv 2 (Fin 2 × Fin 1 → ℝ)).symm (fun _ ↦ 1)) = 4 := by
  have h1 : deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) 1 = 2 := by
    have htrig := MeasureTheory.fourierIntegral_sq_mul_indicator_Icc_eq_trig
      (a := 1 / 2) (by norm_num) 1
    have hder := MeasureTheory.fourierIntegral_sq_mul_indicator_Icc (a := 1 / 2) (by norm_num) 1
    have hfun : (fun η : ℝ ↦ ((2 * (1 / 2 : ℝ) * Real.sinc (2 * Real.pi * (1 / 2) * η) : ℝ) : ℂ)) =
        fun η : ℝ ↦ (Real.sinc (Real.pi * η) : ℂ) := funext fun η ↦ by congr 1; ring_nf
    rw [hfun] at hder
    have heq := hder.symm.trans htrig
    simp only [one_ne_zero, reduceIte] at heq
    have hval : (((1 / 2 : ℝ) ^ 2 * Real.sin (2 * Real.pi * (1 / 2) * 1) / (Real.pi * 1) +
        (1 / 2 : ℝ) * Real.cos (2 * Real.pi * (1 / 2) * 1) / (Real.pi ^ 2 * 1 ^ 2) -
        Real.sin (2 * Real.pi * (1 / 2) * 1) / (2 * Real.pi ^ 3 * 1 ^ 3) : ℝ) : ℂ) =
        ((-1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) := by
      congr 1; rw [show 2 * Real.pi * (1 / 2 : ℝ) * 1 = Real.pi by ring, Real.sin_pi, Real.cos_pi]
      ring
    rw [hval] at heq
    have hpi : ((4 * Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (4 * Real.pi ^ 2 : ℝ) ≠ 0)
    calc deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) 1
        = -((4 * Real.pi ^ 2 : ℝ) : ℂ) * (-((4 * Real.pi ^ 2 : ℝ) : ℂ)⁻¹ *
            deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) 1) := by field_simp [hpi]
      _ = -((4 * Real.pi ^ 2 : ℝ) : ℂ) * ((-1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) :=
            congrArg (fun z : ℂ ↦ -((4 * Real.pi ^ 2 : ℝ) : ℂ) * z) heq
      _ = 2 := by push_cast; field_simp [Real.pi_ne_zero]; ring
  rw [paperPsiOneFourier_def]
  change deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) 1 +
      deriv (deriv (fun t : ℝ ↦ (Real.sinc (Real.pi * t) : ℂ))) 1 = 4
  rw [h1]; norm_num

/-- At `d = 2, n = 1, δ = 0` and `ξ = (1, 1)`, the true Fourier transform vanishes because the
cross-coordinate factor `2 * Real.sinc (2 * π)` is `0`. -/
theorem fourierIntegral_psiWeight_two_one_one :
    𝓕 (psiWeight 2 1 0) ((WithLp.equiv 2 (Fin 2 × Fin 1 → ℝ)).symm (fun _ ↦ 1)) = 0 := by
  rw [fourierIntegral_psiWeight_two 1 le_rfl 0 le_rfl]; dsimp only
  have hsinc : Real.sinc (2 * Real.pi) = 0 := by
    rw [Real.sinc_of_ne_zero Real.two_pi_pos.ne', Real.sin_two_pi, zero_div]
  simp [hsinc]

/-- **Nonzero-frequency counterexample to Section 5 of `arXiv:2504.13093v2` (p. 12)**: at
`ξ = (1, 1)`, `paperPsiOneFourier ξ = 4 ≠ 0 = 𝓕 (psiWeight 2 1 0) ξ`. -/
theorem paperPsiOneFourier_one_ne_fourierIntegral_psiWeight :
    paperPsiOneFourier ((WithLp.equiv 2 (Fin 2 × Fin 1 → ℝ)).symm (fun _ ↦ 1)) ≠
      𝓕 (psiWeight 2 1 0) ((WithLp.equiv 2 (Fin 2 × Fin 1 → ℝ)).symm (fun _ ↦ 1)) := by
  rw [paperPsiOneFourier_one_eq_four, fourierIntegral_psiWeight_two_one_one]; norm_num

/-! ### Part 4: Mollified Poisson Summation, Frequency Convolution, and Quotient Limits -/

/-- Binary product-to-convolution identity on `L¹ ∩ L²`:
`𝓕 (psiWeight d n δ * psiProd d n δ) v = freqConv (𝓕 (psiWeight d n δ)) (𝓕 (psiProd d n δ)) v`. -/
theorem fourierIntegral_psiWeight_mul_psiProd (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (v : EuclideanLatticeConfig d n) :
    𝓕 (fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ) v =
      freqConv (𝓕 (psiWeight d n δ)) (𝓕 (psiProd d n δ)) v :=
  MeasureTheory.fourierIntegral_mul_eq_convolution
    (integrable_psiWeight d n δ hδ) (memLp_two_psiWeight d n δ hδ)
    (integrable_psiProd d n δ hδ) (memLp_two_psiProd d n δ hδ) v

/-- Iterated frequency-convolution representation of `𝓕 (psiWeight d n δ * psiProd d n δ)` with
`𝓕 (psiWeight d n δ)` at the front, for any `Fin (M + 1)` enumeration of `OrderedPair n`. -/
theorem fourierIntegral_psiWeight_mul_psiProd_eq_iteratedConvFin (d n M : ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (e : Fin (M + 1) ≃ OrderedPair n)
    (v : EuclideanLatticeConfig d n) :
    𝓕 (fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ) v =
      iteratedConvFin
        (Fin.cons (𝓕 (psiWeight d n δ))
          (fun i : Fin M ↦ 𝓕 (psiFactor d n δ (e i.castSucc).1.1 (e i.castSucc).1.2)))
        (𝓕 (psiFactor d n δ (e (Fin.last M)).1.1 (e (Fin.last M)).1.2)) v := by
  let f : Fin (M + 1) → EuclideanLatticeConfig d n → ℂ :=
    Fin.cons (psiWeight d n δ)
      (fun i : Fin M ↦ psiFactor d n δ (e i.castSucc).1.1 (e i.castSucc).1.2)
  let g : EuclideanLatticeConfig d n → ℂ :=
    psiFactor d n δ (e (Fin.last M)).1.1 (e (Fin.last M)).1.2
  have hprod_eq : (fun σ : EuclideanLatticeConfig d n ↦ psiWeight d n δ σ * psiProd d n δ σ) =
      fun σ ↦ (∏ i : Fin (M + 1), f i σ) * g σ := funext fun σ ↦ by
    rw [Fin.prod_univ_succ, mul_assoc]
    simp only [f, g, Fin.cons_zero, Fin.cons_succ]
    rw [psiProd_def, ← e.prod_comp (fun p : OrderedPair n ↦ psiFactor d n δ p.1.1 p.1.2 σ),
      Fin.prod_univ_castSucc]
  rw [hprod_eq, fourierIntegral_prod_eq_iteratedConvFin_of_hasCompactSupport f g
    (fun i ↦ Fin.cases (aestronglyMeasurable_psiWeight d n δ)
      (fun _ ↦ aestronglyMeasurable_psiFactor d n δ _ _) i)
    (fun i ↦ Fin.cases (hasCompactSupport_psiWeight d n δ hδ)
      (fun j ↦ hasCompactSupport_psiFactor d n δ hδ _ _ (e j.castSucc).2) i)
    (fun i ↦ Fin.cases (exists_bound_norm_psiWeight d n δ hδ)
      (fun _ ↦ ⟨1, norm_psiFactor_le_one d n δ _ _⟩) i)
    (aestronglyMeasurable_psiFactor d n δ _ _)
    (hasCompactSupport_psiFactor d n δ hδ _ _ (e (Fin.last M)).2)
    ⟨1, norm_psiFactor_le_one d n δ _ _⟩ v]
  exact iteratedConvFin_congr (fun i _ ↦ by cases i using Fin.cases <;> simp [f]) (fun _ ↦ rfl) v

private noncomputable def configLatticeEquiv (d n : ℕ) :
    IntegerLatticeConfig d n ≃
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d × Fin n) ℝ).toBasis) :=
  ((EuclideanSpace.basisFun (Fin d × Fin n) ℝ).toBasis.restrictScalars ℤ).equivFun.symm.toEquiv

private lemma coe_configLatticeEquiv (d n : ℕ) (z : IntegerLatticeConfig d n) :
    ((configLatticeEquiv d n z :
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin d × Fin n) ℝ).toBasis)) :
      EuclideanLatticeConfig d n) = latticePt z := by
  let o := EuclideanSpace.basisFun (Fin d × Fin n) ℝ
  apply o.repr.injective
  refine PiLp.ext fun p ↦ ?_
  rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ,
    ← Module.Basis.equivFun_apply]
  change (((o.toBasis.restrictScalars ℤ).equivFun
    ((o.toBasis.restrictScalars ℤ).equivFun.symm z) p : ℤ) : ℝ) = latticePt z p
  rw [LinearEquiv.apply_symm_apply, latticePt_apply]

/-- **Finite-`ε` mollified Poisson summation identity** for `psiWeight d n δ * psiProd d n δ` on
$\mathbb{Z}^{dn}$. -/
theorem tsum_mollify_psiWeight_mul_psiProd_eq_tsum_fourier (d n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ)
    (ε : ℝ) (hε : 0 < ε) :
    ∑' z : IntegerLatticeConfig d n,
      mollifyComplex (EuclideanLatticeConfig d n) ε hε
        (fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ) (latticePt z) =
      ∑' v : IntegerLatticeConfig d n,
        𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε) (latticePt v) *
          𝓕 (fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ) (latticePt v) := by
  classical
  let E := EuclideanLatticeConfig d n
  let f : E → ℂ := fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ
  have hf : Integrable f := integrable_psiWeight_mul_psiProd d n δ hδ
  let o := EuclideanSpace.basisFun (Fin d × Fin n) ℝ
  let g := mollifySchwartz E ε hε (hasCompactSupport_psiWeight_mul_psiProd d n δ hδ) hf
  have hpoisson := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis g o 0
  rw [← o.coe_toBasis, ← (configLatticeEquiv d n).tsum_eq,
    ← (configLatticeEquiv d n).tsum_eq (fun m : Submodule.span ℤ (Set.range o.toBasis) ↦
      𝓕 (g : E → ℂ) m * Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : E), (m : E)⟫))] at hpoisson
  have hlhs : (∑' z : IntegerLatticeConfig d n, g (0 + (configLatticeEquiv d n z : E))) =
      ∑' z : IntegerLatticeConfig d n, mollifyComplex E ε hε f (latticePt z) :=
    tsum_congr fun z ↦ by rw [zero_add, coe_configLatticeEquiv]; rfl
  have hrhs : (∑' v : IntegerLatticeConfig d n, 𝓕 (g : E → ℂ) (configLatticeEquiv d n v) *
      Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : E), (configLatticeEquiv d n v : E)⟫)) =
      ∑' v : IntegerLatticeConfig d n,
        𝓕 (complexMollifier E ε hε) (latticePt v) * 𝓕 f (latticePt v) :=
    tsum_congr fun v ↦ by
      rw [coe_configLatticeEquiv, inner_zero_left, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one]
      exact fourierIntegral_mollifyComplex E ε hε hf (latticePt v)
  exact hlhs.symm.trans (hpoisson.trans hrhs)

private lemma continuousAt_psiWeight_mul_psiProd_lattice (d n : ℕ) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) (z : IntegerLatticeConfig d n) :
    ContinuousAt (fun σ : EuclideanLatticeConfig d n ↦ psiWeight d n δ σ * psiProd d n δ σ)
      (latticePt z) := by
  let x : EuclideanLatticeConfig d n := latticePt z
  let r : ℝ := latticeMargin n δ
  have hr_pos : 0 < r := latticeMargin_pos n hn δ hδ0 hδ1
  have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub' hn hδ1
  have hr_le : r ≤ δ / 2 := min_le_left _ _
  let C : ℂ :=
    (∏ l : Fin n, ∏ a : Fin d,
      (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator (fun _ ↦ (1 : ℂ)) (x (a, l))) *
    psiProd d n δ x
  let g : EuclideanLatticeConfig d n → ℂ :=
    fun σ ↦ (((∑ a : Fin d, σ (a, ⟨n - 1, by omega⟩) ^ 2 : ℝ) : ℂ)) * C
  have hg_cont : Continuous g :=
    (Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun a _ ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d × Fin n ↦ ℝ) (a, ⟨n - 1, by omega⟩)).pow 2)).mul
      continuous_const
  have hev : (fun σ : EuclideanLatticeConfig d n ↦ psiWeight d n δ σ * psiProd d n δ σ) =ᶠ[𝓝 x]
      g := by
    filter_upwards [Metric.ball_mem_nhds x hr_pos] with y hy
    have hpsiProd : psiProd d n δ y = psiProd d n δ x :=
      locallyConstant_at_lattice_psiProd d n hn δ hδ0 hδ1 z y hy
    have hbox : (∏ l : Fin n, ∏ a : Fin d,
        (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator (fun _ ↦ (1 : ℂ)) (y (a, l))) =
        ∏ l : Fin n, ∏ a : Fin d,
          (Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)).indicator
            (fun _ ↦ (1 : ℂ)) (x (a, l)) := by
      refine Finset.prod_congr rfl fun l _ ↦ Finset.prod_congr rfl fun a _ ↦ ?_
      have hdiff : |y (a, l) - x (a, l)| < r := lt_of_le_of_lt
        (by simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - x) (a, l))
        (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
      have htri1 : |y (a, l)| ≤ |x (a, l)| + |y (a, l) - x (a, l)| := by
        simpa using abs_add_le (x (a, l)) (y (a, l) - x (a, l))
      have htri2 : |x (a, l)| ≤ |y (a, l)| + |y (a, l) - x (a, l)| := by
        simpa [abs_sub_comm] using abs_add_le (y (a, l)) (x (a, l) - y (a, l))
      have hgap : (l : ℤ) + 1 < |z (a, l)| → (l : ℝ) + 2 ≤ |x (a, l)| := fun hlt ↦ by
        simpa [x, latticePt_apply] using (by exact_mod_cast (by omega : (l : ℤ) + 2 ≤ |z (a, l)|) :
          ((l : ℤ) + 2 : ℝ) ≤ (|z (a, l)| : ℝ))
      have hiff : |y (a, l)| ≤ (l : ℝ) + 1 + δ ↔ |x (a, l)| ≤ (l : ℝ) + 1 + δ := by
        rcases le_or_gt |z (a, l)| ((l : ℤ) + 1) with hle | hlt
        · have hx_tight : |x (a, l)| ≤ (l : ℝ) + 1 := by
            simpa [x, latticePt_apply] using (by exact_mod_cast hle : (|z (a, l)| : ℝ) ≤ _)
          exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
        · have hx_ge := hgap hlt
          exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      have hmem_iff : (y (a, l) ∈ Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)) ↔
          (x (a, l) ∈ Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)) := by
        rw [Set.mem_Icc, Set.mem_Icc, ← abs_le, ← abs_le]; exact hiff
      by_cases hm : x (a, l) ∈ Set.Icc (-((l : ℝ) + 1 + δ)) ((l : ℝ) + 1 + δ)
      · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem_iff.mpr hm)]
      · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hmem_iff.mp hm)]
    simp only [psiWeight, hn, reduceDIte, g, C, hbox, hpsiProd, mul_assoc]
  exact hg_cont.continuousAt.congr hev.symm

private lemma mollifyComplex_tendsto_of_continuousAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {f : E → ℂ} (hf_meas : AEStronglyMeasurable f volume) {x₀ : E} (hcont : ContinuousAt f x₀) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then mollifyComplex E ε hε f x₀ else 0)
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (f x₀)) := by
  let φ : ℝ → ContDiffBump (0 : E) := fun ε ↦
    if h : 0 < ε then radialBump E ε h else radialBump E 1 zero_lt_one
  have hrOut : Tendsto (fun ε : ℝ ↦ (φ ε).rOut) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr'
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); simp [φ, hε])
  have htend := ContDiffBump.convolution_tendsto_right (μ := volume) hrOut
    (Eventually.of_forall fun _ ↦ hf_meas) (hcont.tendsto.comp tendsto_snd) tendsto_const_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [φ, hε, reduceDIte, convolution_lsmul]
  rw [← integral_sub_left_eq_self (μ := volume)
    (fun y ↦ ((radialBump E ε hε).normed volume y) • f (x₀ - y)) x₀]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  change ((radialBump E ε hε).normed volume (x₀ - y) : ℝ) • f (x₀ - (x₀ - y)) =
    (((radialBump E ε hε).normed volume (x₀ - y) : ℝ) : ℂ) * f y
  rw [sub_sub_cancel, Complex.real_smul]

/-- **Exact finite-`ε` denominator identity**: for `n ≥ 1`,
`0 < δ < √(n^2 + 1) - n`, and `0 < ε ≤ latticeMargin n δ`, the mollified Poisson sum of
`𝓕 (psiProd d n δ)` equals `Combinatorics.sawCount d n` exactly. -/
theorem tsum_mollified_fourier_psiProd_eq_sawCount (d n : ℕ) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n)
    (ε : ℝ) (hε : 0 < ε) (hε_le : ε ≤ latticeMargin n δ) :
    (∑' v : IntegerLatticeConfig d n,
      𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε) (latticePt v) *
        𝓕 (psiProd d n δ) (latticePt v)) = ((Combinatorics.sawCount d n : ℕ) : ℂ) :=
  (tsum_lattice_eq_tsum_fourier_mollified (ι := Fin d × Fin n) ε hε
    (hasCompactSupport_psiProd d n δ hδ0.le) (integrable_psiProd d n δ hδ0.le)
    (fun z y hy ↦ locallyConstant_at_lattice_psiProd d n hn δ hδ0 hδ1 z y
      (Metric.ball_subset_ball hε_le hy))).symm.trans
    (sawCount_eq_tsum_psiProd d n δ hδ0.le hδ1).symm

/-- **Exact mollified Poisson-convolution limit for `sawEndNormSqSum d n`** (Section 5):
for `1 ≤ n` and `0 < δ < √(n^2 + 1) - n`, as `ε → 0⁺`, the mollified Fourier lattice series of
`psiWeight d n δ * psiProd d n δ` converges to `sawEndNormSqSum d n`. -/
theorem tendsto_tsum_mollified_fourier_psiWeight_mul_psiProd (d n : ℕ) (hn : 1 ≤ n)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    Filter.Tendsto
      (fun ε : ℝ ↦ if hε : 0 < ε then
        ∑' v : IntegerLatticeConfig d n,
          𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε) (latticePt v) *
            𝓕 (fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ) (latticePt v)
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((sawEndNormSqSum d n : ℝ) : ℂ)) := by
  rcases Nat.eq_zero_or_pos d with rfl | _hd
  · have hzero_wt : psiWeight 0 n δ = 0 := funext fun _ ↦ by simp [psiWeight]
    rw [show sawEndNormSqSum 0 n = 0 by simp [sawEndNormSqSum], Complex.ofReal_zero]
    exact tendsto_const_nhds.congr fun ε ↦ by split_ifs <;> simp [hzero_wt, Real.fourier_eq]
  · let E := EuclideanLatticeConfig d n
    let f : E → ℂ := fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ
    have hδ_half : δ < 1 / 2 := delta_lt_half_of_lt_sqrt_sub' hn hδ1
    let S : Finset (IntegerLatticeConfig d n) :=
      Fintype.piFinset (fun _ : Fin d × Fin n ↦ Finset.Icc (-(n + 2 : ℤ)) (n + 2 : ℤ))
    have hvanish_f : ∀ z : IntegerLatticeConfig d n, z ∉ S → f (latticePt z) = 0 := fun z hz ↦ by
      by_contra hne; apply hz
      refine Fintype.mem_piFinset.mpr fun p ↦ ?_
      have hle := coord_abs_le_of_psiWeight_ne_zero d n δ (latticePt z) (mul_ne_zero_iff.mp hne).1 p
      rw [latticePt_apply] at hle
      have hp2 : (p.2 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.2.isLt
      have habs : |z p| ≤ (n + 2 : ℤ) := by
        exact_mod_cast (by push_cast; linarith : |(z p : ℝ)| ≤ ((n + 2 : ℤ) : ℝ))
      exact Finset.mem_Icc.mpr (abs_le.mp habs)
    have hvanish_moll : ∀ (ε : ℝ) (hε : 0 < ε), ε < 1 →
        ∀ z : IntegerLatticeConfig d n, z ∉ S → mollifyComplex E ε hε f (latticePt z) = 0 := by
      intro ε hε hε1 z hz
      have hcoord : ∃ p : Fin d × Fin n, (n + 2 : ℤ) < |z p| := by
        by_contra hall; push Not at hall
        exact hz (Fintype.mem_piFinset.mpr fun p ↦ Finset.mem_Icc.mpr (abs_le.mp (hall p)))
      rcases hcoord with ⟨p, hp⟩
      have hge_z : ((n : ℝ) + 3) ≤ |(z p : ℝ)| := by
        have h1 : ((n + 3 : ℤ) : ℝ) ≤ (|z p| : ℝ) := by
          exact_mod_cast (by omega : (n + 3 : ℤ) ≤ |z p|)
        push_cast at h1; linarith
      have hball : ∀ y ∈ Metric.ball (latticePt z) ε, f y = f (latticePt z) := fun y hy ↦ by
        rw [hvanish_f z hz]
        have hdiff : |y p - (z p : ℝ)| < 1 := by
          have h1 : |(y - latticePt z) p| ≤ ‖y - latticePt z‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - latticePt z) p
          have hsub : (y - latticePt z) p = y p - (z p : ℝ) := rfl
          rw [hsub] at h1
          have h2 : ‖y - latticePt z‖ < ε := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          linarith
        have htri : |(z p : ℝ)| ≤ |y p| + |y p - (z p : ℝ)| := by
          simpa [abs_sub_comm] using abs_add_le (y p) ((z p : ℝ) - y p)
        have hp2 : (p.2 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast p.2.isLt
        by_contra hne
        linarith [coord_abs_le_of_psiWeight_ne_zero d n δ y (mul_ne_zero_iff.mp hne).1 p]
      rw [mollifyComplex_eq_of_eq_on_ball E ε hε hball, hvanish_f z hz]
    have hsum_target : ((sawEndNormSqSum d n : ℝ) : ℂ) = ∑ z ∈ S, f (latticePt z) := by
      rw [sawEndNormSqSum_eq_tsum_psiWeight_mul_psiProd d n hn δ hδ0.le hδ1]
      exact tsum_eq_sum hvanish_f
    rw [hsum_target]
    have htend_fin :
        Tendsto (fun ε : ℝ ↦ ∑ z ∈ S,
            if hε : 0 < ε then mollifyComplex E ε hε f (latticePt z) else 0)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (∑ z ∈ S, f (latticePt z))) :=
      tendsto_finsetSum S fun z _ ↦
        mollifyComplex_tendsto_of_continuousAt
          (aestronglyMeasurable_psiWeight_mul_psiProd d n δ)
          (continuousAt_psiWeight_mul_psiProd_lattice d n hn δ hδ0 hδ1 z)
    refine htend_fin.congr' ?_
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
      self_mem_nhdsWithin] with ε hε_mem
    rcases hε_mem with ⟨hε1, hε0⟩
    have hε : 0 < ε := hε0
    simp only [hε, reduceDIte]
    rw [← tsum_mollify_psiWeight_mul_psiProd_eq_tsum_fourier d n δ hδ0.le ε hε]
    exact (tsum_eq_sum (hvanish_moll ε hε hε1)).symm

/-- **Exact mollified Poisson-convolution quotient limit for `sawMeanSqDisplacement d n`**
(Section 5): for `d ≥ 1`, `n ≥ 1`, and `0 < δ < √(n^2 + 1) - n`, the ratio of mollified Fourier
lattice series converges to `sawMeanSqDisplacement d n` as `ε → 0⁺`. -/
theorem tendsto_mollified_ratio_eq_sawMeanSqDisplacement (d n : ℕ) (hd : 1 ≤ d)
    (hn : 1 ≤ n) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < √((n : ℝ) ^ 2 + 1) - n) :
    Filter.Tendsto
      (fun ε : ℝ ↦ if hε : 0 < ε then
        (∑' v : IntegerLatticeConfig d n,
          𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε) (latticePt v) *
            𝓕 (fun σ ↦ psiWeight d n δ σ * psiProd d n δ σ) (latticePt v)) /
        (∑' v : IntegerLatticeConfig d n,
          𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε) (latticePt v) *
            𝓕 (psiProd d n δ) (latticePt v))
        else 0)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((sawMeanSqDisplacement d n : ℝ) : ℂ)) := by
  have hden_ne : ((Combinatorics.sawCount d n : ℕ) : ℂ) ≠ 0 := by
    have hpos : 0 < Combinatorics.sawCount d n :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero (pow_ne_zero n (by omega)))
        (Combinatorics.pow_le_sawCount d n)
    exact_mod_cast hpos.ne'
  have hden :
      Filter.Tendsto
        (fun ε : ℝ ↦ if hε : 0 < ε then
          ∑' v : IntegerLatticeConfig d n,
            𝓕 (complexMollifier (EuclideanLatticeConfig d n) ε hε) (latticePt v) *
              𝓕 (psiProd d n δ) (latticePt v)
          else 0)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((Combinatorics.sawCount d n : ℕ) : ℂ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.inter_mem (nhdsWithin_le_nhds (Iio_mem_nhds
      (latticeMargin_pos n hn δ hδ0 hδ1))) self_mem_nhdsWithin] with ε hε_mem
    rcases hε_mem with ⟨hε_lt, hε_pos⟩
    have hε : 0 < ε := hε_pos
    simp only [hε, reduceDIte]
    exact (tsum_mollified_fourier_psiProd_eq_sawCount d n hn δ hδ0 hδ1 ε hε hε_lt.le).symm
  have hdiv :=
    (tendsto_tsum_mollified_fourier_psiWeight_mul_psiProd d n hn δ hδ0 hδ1).div hden hden_ne
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← sawMeanSqDisplacement_def] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Pi.div_apply, hε, reduceDIte]

end Papers.arxiv_2504_13093
