module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uwe D. Hanebeck, "Newton-Flow Particle
   Filters based on Generalized Cramér Distance", arXiv:2509.00182 (v2),
   https://arxiv.org/abs/2509.00182. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2509_00182.Defs
public import Papers.arxiv_2509_00182.ParticleFlowODE
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Papers.arxiv_2509_00182.CramerCalculus
import Papers.arxiv_2509_00182.HomotopyAndFlow

/-!
# Hessian Positivity, Concrete Non-Vacuity, and Counterexamples

Formalizes symmetry, positive definiteness conditions, intended-domain non-vacuity, and sharp
statement-discrepancy counterexamples for the recursive and general Cramér-von Mises Hessian
matrices in Uwe D. Hanebeck, *Newton-Flow Particle Filters based on Generalized Cramér Distance*
(`arXiv:2509.00182v2`, `DistanceMeasure.tex` §5.3 and `Appendix.tex` A.1, A.3):

- **Positive results**: Unconditional symmetry `recHessMatrix_isSymm`, single-particle positivity
  `recHessMatrix_posDef_of_one_particle` (`K > 2 log(d_min^2)`), two-particle uniform positivity
  `recHessMatrix_posDef_of_two_uniform` (for distinct particles `x 0 ≠ x 1`, `d_min ≠ 0`, and
  sufficiently large `K`), large-`K` nonnegativity and positivity of `generalizedCramerDist` /
  `generalizedCramerDistSqrt` (`generalizedCramerDist_nonneg_of_large_K`,
  `generalizedCramerDist_pos_of_large_K`, `generalizedCramerDistSqrt_pos_witness`), and the joint
  `N ≥ 1, L = 2` non-vacuity witness `nonvacuous_gaussian_recursive_flow_witness`.
- **Counterexamples**: Singularity and non-positivity of `recHessMatrix` whenever two particles
  coincide (`not_recHessMatrix_posDef_of_coincident`), failure of positive definiteness for small
  `K` in both `cramerHessMatrix` and `recHessMatrix`, even with distinct particles and
  `0 < d_min < 1` (`not_cramerHessMatrix_posDef_small_d_min_counterexample`,
  `not_recHessMatrix_posDef_small_K_counterexample`,
  `not_recHessMatrix_posDef_two_distinct_small_K_counterexample`,
  `not_recHessMatrix_posDef_for_any_K`, `not_cramerHessMatrix_posDef_for_any_K`), and negativity of
  `generalizedCramerDist` for small `K` or sufficiently separated particles
  (`not_generalizedCramerDist_nonneg_counterexample`,
  `not_generalizedCramerDistSqrt_sq_eq_counterexample`,
  `not_generalizedCramerDist_nonneg_for_any_K`).
-/

namespace Papers.arxiv_2509_00182

open scoped BigOperators InnerProductSpace Matrix
open MeasureTheory InnerProductSpace Matrix

public section

/-- Unconditional symmetry of the recursive particle flow Hessian matrix `recHessMatrix`
(`DistanceMeasure.tex`, Eqs. (242), (252); `Appendix.tex`, line 217). -/
theorem recHessMatrix_isSymm {N L : ℕ} (K d_min : ℝ)
    (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N)) :
    (recHessMatrix K d_min w x).IsSymm := by
  rw [← cramerHessMatrix_self_eq_recHessMatrix]
  exact cramerHessMatrix_isSymm K d_min w x w x

/-- Positive definiteness of `recHessMatrix` for a single particle (`L = 1`) whenever
`w 0 ≠ 0` and `2 * log(d_min^2) < K` (`DistanceMeasure.tex`, Eq. (242)). -/
theorem recHessMatrix_posDef_of_one_particle {N : ℕ} {K d_min : ℝ}
    (w : Fin 1 → ℝ) (x : Fin 1 → EuclideanSpace ℝ (Fin N))
    (hw : w 0 ≠ 0) (hK : 2 * Real.log (d_min ^ 2) < K) :
    (recHessMatrix K d_min w x).PosDef := by
  refine ⟨recHessMatrix_isSymm K d_min w x, fun v hv => ?_⟩
  let c : ℝ := 2 * w 0 ^ 2 * (K - 2 * Real.log (d_min ^ 2))
  have hc : 0 < c := by
    have hsq : 0 < w 0 ^ 2 := sq_pos_of_ne_zero hw
    have hdiff : 0 < K - 2 * Real.log (d_min ^ 2) := sub_pos.mpr hK
    dsimp [c]
    exact mul_pos (mul_pos (by norm_num) hsq) hdiff
  have hsum : (v.sum fun i xi => v.sum fun j xj =>
      star xi * recHessMatrix K d_min w x i j * xj) =
      c * ∑ p : Fin 1 × Fin N, v p ^ 2 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [star_trivial, Finset.mul_sum]
    have hinner : ∀ i : Fin 1 × Fin N,
        (v.sum fun j xj =>
          v i * recHessMatrix K d_min w x i j * xj) =
          c * v i ^ 2 := by
      intro ⟨k, a⟩
      obtain rfl : k = 0 := Subsingleton.elim k 0
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      rw [Finset.sum_eq_single (0, a)]
      · simp [recHessMatrix_apply, recHessBlock_self, recHessDiagBlock_def, c]; ring
      · rintro ⟨l, b⟩ _ hne
        obtain rfl : l = 0 := Subsingleton.elim l 0
        have hab : a ≠ b := fun h => hne (by subst h; rfl)
        simp [recHessMatrix_apply, recHessBlock_self, recHessDiagBlock_def, hab]
      · intro hmem; exact (hmem (Finset.mem_univ (0, a))).elim
    simp_rw [hinner]
  rw [hsum]
  obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr hv
  have hp₀_ne : v p₀ ≠ 0 := Finsupp.mem_support_iff.mp hp₀
  have hsq_pos : 0 < ∑ p : Fin 1 × Fin N, v p ^ 2 :=
    Finset.sum_pos' (fun p _ => sq_nonneg (v p))
      ⟨p₀, Finset.mem_univ p₀, sq_pos_of_ne_zero hp₀_ne⟩
  exact mul_pos hc hsq_pos

/-- Positive definiteness of `recHessMatrix` for `L = 2` uniformly weighted distinct particles
(`w i = 1 / 2`, `x 0 ≠ x 1`, `d_min ≠ 0`) when `K` exceeds `log(d_min^2)` plus the `ℓ¹`
entrywise norm of `cramerKernelHess d_min (x 0 - x 1)` (`DistanceMeasure.tex`, Eqs. (242),
(252)). -/
theorem recHessMatrix_posDef_of_two_uniform {N : ℕ} {K d_min : ℝ} (hd : d_min ≠ 0)
    (w : Fin 2 → ℝ) (hw : ∀ i, w i = 1 / 2)
    (x : Fin 2 → EuclideanSpace ℝ (Fin N)) (hx : x 0 ≠ x 1)
    (hK : Real.log (d_min ^ 2) +
        ∑ a : Fin N, ∑ b : Fin N, |cramerKernelHess d_min (x 0 - x 1) a b| < K) :
    (recHessMatrix K d_min w x).PosDef := by
  refine ⟨recHessMatrix_isSymm K d_min w x, fun v hv => ?_⟩
  let d : EuclideanSpace ℝ (Fin N) := x 0 - x 1
  let Hker : Matrix (Fin N) (Fin N) ℝ := cramerKernelHess d_min d
  let u₀ : Fin N → ℝ := fun a => v (0, a)
  let u₁ : Fin N → ℝ := fun a => v (1, a)
  let s : Fin N → ℝ := fun a => u₀ a + u₁ a
  let t : Fin N → ℝ := fun a => u₀ a - u₁ a
  have hsum_v :
      (v.sum fun p xp => v.sum fun q xq => star xp * recHessMatrix K d_min w x p q * xq) =
        ∑ p : Fin 2 × Fin N,
          ∑ q : Fin 2 × Fin N, v p * recHessMatrix K d_min w x p q * v q := by
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp only [star_trivial]
  have hquad_eq :
      (v.sum fun p xp => v.sum fun q xq => star xp * recHessMatrix K d_min w x p q * xq) =
        (1 / 2 : ℝ) *
          ((K - Real.log (d_min ^ 2)) * (∑ a : Fin N, s a ^ 2) - dotProduct s (Hker *ᵥ s)) +
        (1 / 2 : ℝ) *
          (dotProduct t (Hker *ᵥ t) - Real.log (d_min ^ 2) * (∑ a : Fin N, t a ^ 2)) := by
    rw [hsum_v]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, recHessMatrix_apply,
      recHessBlock_self, recHessBlock_of_ne _ _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      recHessBlock_of_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      recHessDiagBlock_def, cramerHessOffDiagBlock_def, hw 0, hw 1,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    have hker_pos : ∀ a b : Fin N,
        cramerKernelHess d_min (x 0 - x 1) a b = Hker a b := fun _ _ => rfl
    have hneg : x 1 - x 0 = -d := (neg_sub (x 0) (x 1)).symm
    have hker_symm : ∀ a b : Fin N, Hker b a = Hker a b := by
      intro a b
      have hs := congrFun (congrFun (cramerKernelHess_isSymm d_min d) a) b
      simpa [Hker, Matrix.transpose_apply] using hs
    have hker_neg : ∀ a b : Fin N,
        cramerKernelHess d_min (x 1 - x 0) a b = Hker a b := by
      intro a b
      rw [hneg, cramerKernelHess_neg]
    have hv0 : ∀ a : Fin N, v (0, a) = u₀ a := fun _ => rfl
    have hv1 : ∀ a : Fin N, v (1, a) = u₁ a := fun _ => rfl
    simp_rw [hker_pos, hker_neg, hv0, hv1]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hsum_ab : ∀ (c₁ c₂ : Fin N → ℝ),
        (∑ a : Fin N, ∑ b : Fin N, c₁ a * (Hker a b * c₂ b)) =
          ∑ a : Fin N, c₁ a * ∑ b : Fin N, Hker a b * c₂ b := fun c₁ c₂ => by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
    have hsymm_cross : (∑ a : Fin N, u₀ a * ∑ b : Fin N, Hker a b * u₁ b) =
        ∑ a : Fin N, u₁ a * ∑ b : Fin N, Hker a b * u₀ b := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
      rw [hker_symm a b]
      ring
    have hdiag_one : ∀ c : Fin N → ℝ,
        (∑ a : Fin N, ∑ b : Fin N,
          c a * (2 * (1 / 2 : ℝ) ^ 2 * (K - 2 * Real.log (d_min ^ 2)) *
            (if a = b then (1 : ℝ) else 0)) * c b) =
          (1 / 2 : ℝ) * (K - 2 * Real.log (d_min ^ 2)) * ∑ a : Fin N, c a ^ 2 := by
      intro c
      have hterm : ∀ a : Fin N,
          (∑ b : Fin N, c a * (2 * (1 / 2 : ℝ) ^ 2 * (K - 2 * Real.log (d_min ^ 2)) *
            (if a = b then (1 : ℝ) else 0)) * c b) =
            (1 / 2 : ℝ) * (K - 2 * Real.log (d_min ^ 2)) * c a ^ 2 := by
        intro a
        rw [Finset.sum_eq_single a]
        · simp; ring
        · intro b _ hba; simp [Ne.symm hba]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      simp_rw [hterm, ← Finset.mul_sum]
    have hoff_one : ∀ c₁ c₂ : Fin N → ℝ,
        (∑ a : Fin N, ∑ b : Fin N,
          c₁ a * (2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) *
            ((K * if a = b then (1 : ℝ) else 0) - 2 * Hker a b)) * c₂ b) =
          (1 / 2 : ℝ) * K * (∑ a : Fin N, c₁ a * c₂ a) -
            ∑ a : Fin N, ∑ b : Fin N, c₁ a * (Hker a b * c₂ b) := by
      intro c₁ c₂
      have hterm : ∀ a : Fin N,
          (∑ b : Fin N, c₁ a * (2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) *
            ((K * if a = b then (1 : ℝ) else 0) - 2 * Hker a b)) * c₂ b) =
            (1 / 2 : ℝ) * K * (c₁ a * c₂ a) -
              ∑ b : Fin N, c₁ a * (Hker a b * c₂ b) := by
        intro a
        have hsub : ∀ b : Fin N,
            c₁ a * (2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) *
              ((K * if a = b then (1 : ℝ) else 0) - 2 * Hker a b)) * c₂ b =
              (1 / 2 : ℝ) * K * (c₁ a * (if a = b then (1 : ℝ) else 0) * c₂ b) -
                c₁ a * (Hker a b * c₂ b) := fun b => by ring
        simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_eq_single a]
        · simp
        · intro b _ hba; simp [Ne.symm hba]
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_add_distrib]
    rw [hdiag_one u₀, hdiag_one u₁, hoff_one u₀ u₁, hoff_one u₁ u₀]
    dsimp only [s, t]
    simp only [hsum_ab] at hsymm_cross ⊢
    simp only [← Finset.mul_sum]
    have hsplit_s :
        (∑ a : Fin N, (u₀ a + u₁ a) * ∑ b : Fin N, Hker a b * (u₀ b + u₁ b)) =
          (∑ a : Fin N, u₀ a * ∑ b : Fin N, Hker a b * u₀ b) +
          (∑ a : Fin N, u₀ a * ∑ b : Fin N, Hker a b * u₁ b) +
          (∑ a : Fin N, u₁ a * ∑ b : Fin N, Hker a b * u₀ b) +
          (∑ a : Fin N, u₁ a * ∑ b : Fin N, Hker a b * u₁ b) := by
      have hs1 : ∀ a : Fin N,
          (u₀ a + u₁ a) * ∑ b : Fin N, Hker a b * (u₀ b + u₁ b) =
            (u₀ a * ∑ b : Fin N, Hker a b * u₀ b) +
            (u₀ a * ∑ b : Fin N, Hker a b * u₁ b) +
            (u₁ a * ∑ b : Fin N, Hker a b * u₀ b) +
            (u₁ a * ∑ b : Fin N, Hker a b * u₁ b) := by
        intro a
        have hb : (∑ b : Fin N, Hker a b * (u₀ b + u₁ b)) =
            (∑ b : Fin N, Hker a b * u₀ b) + (∑ b : Fin N, Hker a b * u₁ b) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
        rw [hb]; ring
      simp_rw [hs1, Finset.sum_add_distrib]
    have hsplit_t :
        (∑ a : Fin N, (u₀ a - u₁ a) * ∑ b : Fin N, Hker a b * (u₀ b - u₁ b)) =
          (∑ a : Fin N, u₀ a * ∑ b : Fin N, Hker a b * u₀ b) -
          (∑ a : Fin N, u₀ a * ∑ b : Fin N, Hker a b * u₁ b) -
          (∑ a : Fin N, u₁ a * ∑ b : Fin N, Hker a b * u₀ b) +
          (∑ a : Fin N, u₁ a * ∑ b : Fin N, Hker a b * u₁ b) := by
      have ht1 : ∀ a : Fin N,
          (u₀ a - u₁ a) * ∑ b : Fin N, Hker a b * (u₀ b - u₁ b) =
            (u₀ a * ∑ b : Fin N, Hker a b * u₀ b) -
            (u₀ a * ∑ b : Fin N, Hker a b * u₁ b) -
            (u₁ a * ∑ b : Fin N, Hker a b * u₀ b) +
            (u₁ a * ∑ b : Fin N, Hker a b * u₁ b) := by
        intro a
        have hb : (∑ b : Fin N, Hker a b * (u₀ b - u₁ b)) =
            (∑ b : Fin N, Hker a b * u₀ b) - (∑ b : Fin N, Hker a b * u₁ b) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hb]; ring
      simp_rw [ht1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have h_quad_sq :
        (1 / 2 : ℝ) * ((K - Real.log (d_min ^ 2)) * ∑ a : Fin N, (u₀ a + u₁ a) ^ 2) +
          (1 / 2 : ℝ) * (-Real.log (d_min ^ 2) * ∑ a : Fin N, (u₀ a - u₁ a) ^ 2) =
        (1 / 2 : ℝ) * (K - 2 * Real.log (d_min ^ 2)) * (∑ a : Fin N, u₀ a ^ 2) +
          (1 / 2 : ℝ) * (K - 2 * Real.log (d_min ^ 2)) * (∑ a : Fin N, u₁ a ^ 2) +
          (1 / 2 : ℝ) * K * (∑ a : Fin N, u₀ a * u₁ a) +
          (1 / 2 : ℝ) * K * (∑ a : Fin N, u₁ a * u₀ a) := by
      have hp : ∑ a : Fin N, (u₀ a + u₁ a) ^ 2 =
          (∑ a : Fin N, u₀ a ^ 2) + 2 * (∑ a : Fin N, u₀ a * u₁ a) +
            (∑ a : Fin N, u₁ a ^ 2) := by
        have hx1 : ∀ a : Fin N,
            (u₀ a + u₁ a) ^ 2 = u₀ a ^ 2 + 2 * (u₀ a * u₁ a) + u₁ a ^ 2 :=
          fun a => by ring
        simp_rw [hx1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hm : ∑ a : Fin N, (u₀ a - u₁ a) ^ 2 =
          (∑ a : Fin N, u₀ a ^ 2) - 2 * (∑ a : Fin N, u₀ a * u₁ a) +
            (∑ a : Fin N, u₁ a ^ 2) := by
        have hx1 : ∀ a : Fin N,
            (u₀ a - u₁ a) ^ 2 = u₀ a ^ 2 - 2 * (u₀ a * u₁ a) + u₁ a ^ 2 :=
          fun a => by ring
        simp_rw [hx1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hcomm : ∑ a : Fin N, u₁ a * u₀ a = ∑ a : Fin N, u₀ a * u₁ a := by
        refine Finset.sum_congr rfl fun a _ => mul_comm _ _
      rw [hp, hm, hcomm]
      ring
    simp only [hsplit_s, hsplit_t, hsymm_cross]
    linarith [h_quad_sq]
  let B : ℝ := ∑ a : Fin N, ∑ b : Fin N, |Hker a b|
  have hs_bound : (K - Real.log (d_min ^ 2) - B) * (∑ a : Fin N, s a ^ 2) ≤
      (K - Real.log (d_min ^ 2)) * (∑ a : Fin N, s a ^ 2) - dotProduct s (Hker *ᵥ s) := by
    have hmul_s : |dotProduct s (Hker *ᵥ s)| ≤ B * (∑ a : Fin N, s a ^ 2) := by
      have h2 : ∀ a b : Fin N, 2 * |s a * s b| ≤ s a ^ 2 + s b ^ 2 := by
        intro a b
        rw [abs_mul]
        nlinarith [sq_nonneg (|s a| - |s b|), sq_abs (s a), sq_abs (s b)]
      calc |dotProduct s (Hker *ᵥ s)|
          = |∑ a : Fin N, ∑ b : Fin N, s a * (Hker a b * s b)| := by
              simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
        _ ≤ ∑ a : Fin N, ∑ b : Fin N, |s a * (Hker a b * s b)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ a : Fin N, ∑ b : Fin N, |Hker a b| * ((s a ^ 2 + s b ^ 2) / 2) := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              have heq : |s a * (Hker a b * s b)| = |Hker a b| * |s a * s b| := by
                rw [abs_mul, abs_mul, abs_mul]; ring
              rw [heq]
              exact mul_le_mul_of_nonneg_left (by linarith [h2 a b]) (abs_nonneg _)
        _ ≤ B * (∑ a : Fin N, s a ^ 2) := by
              have hle : ∀ a b : Fin N, (s a ^ 2 + s b ^ 2) / 2 ≤ ∑ c : Fin N, s c ^ 2 := by
                intro a b
                have ha := Finset.single_le_sum (fun c _ => sq_nonneg (s c)) (Finset.mem_univ a)
                have hb := Finset.single_le_sum (fun c _ => sq_nonneg (s c)) (Finset.mem_univ b)
                linarith
              calc ∑ a : Fin N, ∑ b : Fin N, |Hker a b| * ((s a ^ 2 + s b ^ 2) / 2)
                  ≤ ∑ a : Fin N, ∑ b : Fin N, |Hker a b| * (∑ c : Fin N, s c ^ 2) :=
                    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
                      mul_le_mul_of_nonneg_left (hle a b) (abs_nonneg _)
                _ = B * (∑ c : Fin N, s c ^ 2) := by
                    simp only [B, ← Finset.sum_mul]
    linarith [le_abs_self (dotProduct s (Hker *ᵥ s))]
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
  have hdmin_pos : 0 < d_min ^ 2 := sq_pos_of_ne_zero hd
  have hden_pos : 0 < d_min ^ 2 + ‖d‖ ^ 2 := add_pos hdmin_pos hd_pos
  let c_minus : ℝ := ‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) +
      Real.log ((d_min ^ 2 + ‖d‖ ^ 2) / d_min ^ 2)
  have hc_minus_pos : 0 < c_minus := by
    have h1 : 0 < ‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) := div_pos hd_pos hden_pos
    have h2 : 0 < Real.log ((d_min ^ 2 + ‖d‖ ^ 2) / d_min ^ 2) :=
      Real.log_pos ((one_lt_div hdmin_pos).mpr (lt_add_of_pos_right _ hd_pos))
    exact add_pos h1 h2
  have ht_bound : c_minus * (∑ a : Fin N, t a ^ 2) ≤
      dotProduct t (Hker *ᵥ t) - Real.log (d_min ^ 2) * (∑ a : Fin N, t a ^ 2) := by
    have hdot_t : dotProduct t (Hker *ᵥ t) =
        2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) *
            (∑ a : Fin N, d.ofLp a * t a) ^ 2 +
          (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) *
            (∑ a : Fin N, t a ^ 2) := by
      simp only [Hker, cramerKernelHess_def, dotProduct, Matrix.mulVec, Matrix.add_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.one_apply, smul_eq_mul]
      have hterm : ∀ a : Fin N,
          t a * ∑ b : Fin N,
              ((2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) *
                  (d.ofLp a * d.ofLp b) +
                (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) *
                  (if a = b then (1 : ℝ) else 0)) * t b) =
            2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) *
                (d.ofLp a * t a) * (∑ b : Fin N, d.ofLp b * t b) +
              (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) +
                Real.log (d_min ^ 2 + ‖d‖ ^ 2)) * t a ^ 2 := by
        intro a
        have hsub : ∀ b : Fin N,
            (2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) *
                (d.ofLp a * d.ofLp b) +
              (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) *
                (if a = b then (1 : ℝ) else 0)) * t b =
              2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) *
                  (d.ofLp a * d.ofLp b) * t b +
                (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) *
                  (if a = b then (1 : ℝ) else 0) * t b := fun b => by ring
        simp_rw [hsub, Finset.sum_add_distrib]
        have h1 : (∑ b : Fin N,
              2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) *
                (d.ofLp a * d.ofLp b) * t b) =
            2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) * d.ofLp a *
              ∑ b : Fin N, d.ofLp b * t b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        have h2 : (∑ b : Fin N,
              (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) *
                (if a = b then (1 : ℝ) else 0) * t b) =
            (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) +
              Real.log (d_min ^ 2 + ‖d‖ ^ 2)) * t a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _ hba; simp [Ne.symm hba]
          · intro ha; exact (ha (Finset.mem_univ a)).elim
        rw [h1, h2]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
      ring
    have hrk : 0 ≤ 2 * ((2 * d_min ^ 2 + ‖d‖ ^ 2) / (d_min ^ 2 + ‖d‖ ^ 2) ^ 2) *
        (∑ a : Fin N, d.ofLp a * t a) ^ 2 := by
      positivity
    have hlog_eq : Real.log (d_min ^ 2 + ‖d‖ ^ 2) - Real.log (d_min ^ 2) =
        Real.log ((d_min ^ 2 + ‖d‖ ^ 2) / d_min ^ 2) :=
      (Real.log_div (ne_of_gt hden_pos) (ne_of_gt hdmin_pos)).symm
    have hcoeff : c_minus ≤
        (‖d‖ ^ 2 / (d_min ^ 2 + ‖d‖ ^ 2) + Real.log (d_min ^ 2 + ‖d‖ ^ 2)) -
          Real.log (d_min ^ 2) := by
      dsimp [c_minus]
      linarith [hlog_eq]
    have ht_nn : 0 ≤ ∑ a : Fin N, t a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
    rw [hdot_t]
    nlinarith [mul_le_mul_of_nonneg_right hcoeff ht_nn]
  have hc_plus_pos : 0 < K - Real.log (d_min ^ 2) - B := by
    have hK' : Real.log (d_min ^ 2) + B < K := hK
    linarith
  have hs_nonneg : 0 ≤ ∑ a : Fin N, s a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have ht_nonneg : 0 ≤ ∑ a : Fin N, t a ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have hpos_st : (0 < ∑ a : Fin N, s a ^ 2) ∨ (0 < ∑ a : Fin N, t a ^ 2) := by
    by_contra hnone
    push Not at hnone
    have hs0 : ∑ a : Fin N, s a ^ 2 = 0 := le_antisymm hnone.1 hs_nonneg
    have ht0 : ∑ a : Fin N, t a ^ 2 = 0 := le_antisymm hnone.2 ht_nonneg
    apply hv
    ext ⟨k, a⟩
    have hsa : s a = 0 := by
      have h1 : s a ^ 2 ≤ ∑ b : Fin N, s b ^ 2 :=
        Finset.single_le_sum (fun b _ => sq_nonneg (s b)) (Finset.mem_univ a)
      exact sq_eq_zero_iff.mp (le_antisymm (h1.trans hs0.le) (sq_nonneg _))
    have hta : t a = 0 := by
      have h1 : t a ^ 2 ≤ ∑ b : Fin N, t b ^ 2 :=
        Finset.single_le_sum (fun b _ => sq_nonneg (t b)) (Finset.mem_univ a)
      exact sq_eq_zero_iff.mp (le_antisymm (h1.trans ht0.le) (sq_nonneg _))
    fin_cases k
    · change u₀ a = 0
      dsimp [s, t] at hsa hta
      linarith
    · change u₁ a = 0
      dsimp [s, t] at hsa hta
      linarith
  rw [hquad_eq]
  rcases hpos_st with hsp | htp
  · have h1 : 0 < (K - Real.log (d_min ^ 2) - B) * (∑ a : Fin N, s a ^ 2) :=
      mul_pos hc_plus_pos hsp
    have h2 : 0 ≤ c_minus * (∑ a : Fin N, t a ^ 2) := mul_nonneg hc_minus_pos.le ht_nonneg
    linarith
  · have h1 : 0 ≤ (K - Real.log (d_min ^ 2) - B) * (∑ a : Fin N, s a ^ 2) :=
      mul_nonneg hc_plus_pos.le hs_nonneg
    have h2 : 0 < c_minus * (∑ a : Fin N, t a ^ 2) := mul_pos hc_minus_pos htp
    linarith

/-- Non-vacuity witness on `ℝ^N` (`N ≥ 1`, `L = 2`) simultaneously realizing a uniform
`DiracMixture`, an additive Gaussian progressive likelihood, positive definiteness and invertibility
of `recHessMatrix`, and existence of an explicit recursive particle-flow velocity solving
`IsRecursiveParticleFlowODE` (`Homotopy.tex`, Eq. (91); `DistanceMeasure.tex`, §5.3). -/
theorem nonvacuous_gaussian_recursive_flow_witness {N : ℕ} (hN : 0 < N)
    [MeasurableSpace (EuclideanSpace ℝ (Fin N))] :
    ∃ (dm : DiracMixture N 2) (K d_min : ℝ)
      (h : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (C_inv : Matrix (Fin N) (Fin N) ℝ)
      (y : EuclideanSpace ℝ (Fin N)),
      IsProbabilityMeasure dm.toMeasure ∧
      IsProgressiveLikelihood
        (fun x => gaussianProgressiveLikelihood h C_inv y x 1)
        (gaussianProgressiveLikelihood h C_inv y) ∧
      (recHessMatrix K d_min dm.weights dm.locations).PosDef ∧
      IsUnit (recHessMatrix K d_min dm.weights dm.locations).det ∧
      ∃ x' : ℝ → Fin 2 → EuclideanSpace ℝ (Fin N),
        IsRecursiveParticleFlowODE K d_min
          (gaussianProgressiveLikelihood h C_inv y)
          (fun z t => -(1 / 2) * inner ℝ (y - h z) (Matrix.toEuclideanLin C_inv (y - h z)) *
            gaussianProgressiveLikelihood h C_inv y z t)
          dm.weights (fun _ => dm.locations) x' 0 := by
  let x₀ : EuclideanSpace ℝ (Fin N) := 0
  let x₁ : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ : Fin N => (1 : ℝ)
  have hx01 : x₀ ≠ x₁ := by
    intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin N) => z ⟨0, hN⟩) heq
    simp [x₀, x₁] at h0
  let dm : DiracMixture N 2 :=
    { weights := fun _ => 1 / 2
      locations := ![x₀, x₁]
      weights_pos := fun _ => by norm_num
      weights_sum := by simp }
  let d_min : ℝ := 1 / 2
  let K : ℝ := Real.log (d_min ^ 2) +
    ∑ a : Fin N, ∑ b : Fin N, |cramerKernelHess d_min (dm.locations 0 - dm.locations 1) a b| + 1
  have hpos : (recHessMatrix K d_min dm.weights dm.locations).PosDef :=
    recHessMatrix_posDef_of_two_uniform (by norm_num [d_min]) dm.weights (fun _ => rfl)
      dm.locations (by simp only [dm, Matrix.cons_val_zero, Matrix.cons_val_one]; exact hx01)
      (by dsimp [K]; linarith)
  have hunit : IsUnit (recHessMatrix K d_min dm.weights dm.locations).det :=
    isUnit_iff_ne_zero.mpr hpos.det_pos.ne'
  refine ⟨dm, K, d_min, id, 1, x₀, dm.isProbabilityMeasure,
    gaussianProgressiveLikelihood_isProgressive id 1 x₀, hpos, hunit, ?_⟩
  let f_prog := gaussianProgressiveLikelihood (N := N) (M := N) id 1 x₀
  let f_prog' : EuclideanSpace ℝ (Fin N) → ℝ → ℝ := fun z t =>
    -(1 / 2) * inner ℝ (x₀ - id z) (Matrix.toEuclideanLin 1 (x₀ - id z)) *
      gaussianProgressiveLikelihood id 1 x₀ z t
  let x_path : ℝ → Fin 2 → EuclideanSpace ℝ (Fin N) := fun _ => dm.locations
  let J0 := recFlowJBlock K d_min dm.weights dm.locations
    (recFlowWeightDeriv f_prog f_prog' dm.locations 0)
  let v := -Matrix.toEuclideanLin (recHessMatrix K d_min dm.weights dm.locations)⁻¹
    (packParticles J0)
  refine ⟨fun _ => unpackParticles v, ?_⟩
  exact (isRecursiveParticleFlowODE_iff_explicit K d_min f_prog f_prog' dm.weights
    x_path (fun _ => unpackParticles v) 0 hunit).mpr (packParticles_unpackParticles v)

/-- Counterexample showing that for any `N ≥ 1`, `L ≥ 2`, any penalty `K`, and any `d_min`,
whenever two particles occupy the same location (`x i = x j`, `i ≠ j`) and
`w i ≠ 0 ∨ w j ≠ 0` (for example in any `DiracMixture`), `recHessMatrix` has a nontrivial
kernel, is singular (`det = 0`), and fails to be positive definite (`Appendix.tex`, line 217). -/
theorem not_recHessMatrix_posDef_of_coincident {N L : ℕ} (hN : 0 < N)
    (K d_min : ℝ) (w : Fin L → ℝ) (x : Fin L → EuclideanSpace ℝ (Fin N))
    {i j : Fin L} (hij : i ≠ j) (hx : x i = x j) (hw : w i ≠ 0 ∨ w j ≠ 0) :
    ¬ (recHessMatrix K d_min w x).PosDef ∧
      (recHessMatrix K d_min w x).det = 0 := by
  let a₀ : Fin N := ⟨0, hN⟩
  let v : Fin L × Fin N → ℝ := fun p =>
    if p = (i, a₀) then w j else if p = (j, a₀) then -w i else 0
  have hv_ne : v ≠ 0 := by
    intro h0
    rcases hw with hwi | hwj
    · have hj0 : v (j, a₀) = 0 := congrFun h0 (j, a₀)
      have hne : (j, a₀) ≠ (i, a₀) := fun h => hij (congrArg Prod.fst h).symm
      simp only [v, hne, ↓reduceIte] at hj0
      exact hwi (neg_eq_zero.mp hj0)
    · have hi0 : v (i, a₀) = 0 := congrFun h0 (i, a₀)
      simp only [v, ↓reduceIte] at hi0
      exact hwj hi0
  have hmul : recHessMatrix K d_min w x *ᵥ v = 0 := by
    ext ⟨k, a⟩
    simp only [Matrix.mulVec, dotProduct, recHessMatrix_apply, Pi.zero_apply]
    have hsplit : (∑ q : Fin L × Fin N, recHessBlock K d_min w x k q.1 a q.2 * v q) =
        recHessBlock K d_min w x k i a a₀ * w j -
          recHessBlock K d_min w x k j a a₀ * w i := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ l : Fin L,
          (∑ b : Fin N, recHessBlock K d_min w x k l a b * v (l, b)) =
            if l = i then recHessBlock K d_min w x k i a a₀ * w j
            else if l = j then -(recHessBlock K d_min w x k j a a₀ * w i)
            else 0 := by
        intro l
        by_cases hli : l = i
        · subst hli
          rw [Finset.sum_eq_single a₀]
          · simp [v]
          · intro b _ hba; simp [v, hba]
          · intro ha; exact (ha (Finset.mem_univ a₀)).elim
        · by_cases hlj : l = j
          · subst hlj
            rw [Finset.sum_eq_single a₀]
            · simp [v, hij.symm]
            · intro b _ hba; simp [v, hli, hba]
            · intro ha; exact (ha (Finset.mem_univ a₀)).elim
          · simp [v, hli, hlj]
      simp_rw [hrow]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hj_mem : j ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem]
      have hrest : (∑ l ∈ (Finset.univ.erase i).erase j,
          if l = i then recHessBlock K d_min w x k i a a₀ * w j
          else if l = j then -(recHessBlock K d_min w x k j a a₀ * w i) else 0) = 0 := by
        refine Finset.sum_eq_zero fun l hl => ?_
        have hlj : l ≠ j := Finset.ne_of_mem_erase hl
        have hli : l ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
        simp [hli, hlj]
      simp only [↓reduceIte, hij.symm, hrest, add_zero]
      ring
    rw [hsplit]
    by_cases hki : k = i
    · subst hki
      simp only [recHessBlock_self, recHessBlock_of_ne K d_min w x hij, recHessDiagBlock_def,
        cramerHessOffDiagBlock_def, hx, sub_self, cramerKernelHess_zero, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      ring
    · by_cases hkj : k = j
      · subst hkj
        simp only [recHessBlock_self, recHessBlock_of_ne K d_min w x hij.symm,
          recHessDiagBlock_def, cramerHessOffDiagBlock_def, hx, sub_self, cramerKernelHess_zero,
          Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        ring
      · simp only [recHessBlock_of_ne K d_min w x hki, recHessBlock_of_ne K d_min w x hkj,
          cramerHessOffDiagBlock_def, hx, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        ring
  have hdet0 : (recHessMatrix K d_min w x).det = 0 :=
    (Matrix.exists_mulVec_eq_zero_iff).mp ⟨v, hv_ne, hmul⟩
  refine ⟨fun hpos => ?_, hdet0⟩
  exact hpos.det_pos.ne' hdet0

/-- Counterexample showing `cramerHessMatrix` fails positive definiteness even for small
`0 < d_min < 1` and distinct particles (`x 0 ≠ x_ref 0`) when `K` is too small
(`Appendix.tex`, line 217). -/
theorem not_cramerHessMatrix_posDef_small_d_min_counterexample :
    let dm_ref : DiracMixture 1 1 :=
      { weights := fun _ => 1
        locations := fun _ => 0
        weights_pos := fun _ => zero_lt_one
        weights_sum := by simp }
    let dm : DiracMixture 1 1 :=
      { weights := fun _ => 1
        locations := fun _ => WithLp.toLp 2 fun _ => (10 : ℝ)
        weights_pos := fun _ => zero_lt_one
        weights_sum := by simp }
    ¬ (cramerHessMatrix (1 : ℝ) (1 / 2 : ℝ) dm_ref.weights dm_ref.locations
        dm.weights dm.locations).PosDef := by
  intro dm_ref dm hpos
  have hdiag := hpos.diag_pos (i := (0, 0))
  have hx0 : dm.locations 0 - dm_ref.locations 0 =
      WithLp.toLp 2 (fun _ : Fin 1 => (10 : ℝ)) := by
    ext i; simp [dm, dm_ref]
  have hnorm_sq : ‖dm.locations 0 - dm_ref.locations 0‖ ^ 2 = 100 := by
    rw [hx0, PiLp.norm_sq_eq_of_L2]
    norm_num
  have hd_entry : (dm.locations 0 - dm_ref.locations 0).ofLp 0 = 10 := by
    rw [hx0]
  have hexp : (4 : ℝ) < Real.log ((1 / 2 : ℝ) ^ 2 + 100) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have he4 : Real.exp 4 = (Real.exp 1) ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he4]
    have hpow : (Real.exp 1) ^ 4 < 3 ^ 4 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
    linarith [show (3 : ℝ) ^ 4 < (1 / 2 : ℝ) ^ 2 + 100 by norm_num]
  have hker0 : cramerKernelHess (1 / 2 : ℝ) (dm.locations 0 - dm_ref.locations 0) 0 0 =
      2 * ((2 * (1 / 2 : ℝ) ^ 2 + 100) / ((1 / 2 : ℝ) ^ 2 + 100) ^ 2) * 100 +
        (100 / ((1 / 2 : ℝ) ^ 2 + 100) + Real.log ((1 / 2 : ℝ) ^ 2 + 100)) := by
    rw [cramerKernelHess_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply]
    simp only [↓reduceIte, smul_eq_mul, hnorm_sq, hd_entry]
    ring
  have hentry :
      cramerHessMatrix (1 : ℝ) (1 / 2 : ℝ) dm_ref.weights dm_ref.locations
          dm.weights dm.locations (0, 0) (0, 0) =
        2 * 1 * 1 ^ 2 - 4 * 1 * (1 * cramerKernelHess (1 / 2 : ℝ)
          (dm.locations 0 - dm_ref.locations 0) 0 0) := by
    simp only [cramerHessMatrix_apply, cramerHessBlock_self, cramerHessDiagBlock_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton, Finset.sum_empty,
      Finset.sum_singleton, zero_sub, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      show dm.weights 0 = 1 from rfl, show dm_ref.weights 0 = 1 from rfl]
    ring
  rw [hentry, hker0] at hdiag
  nlinarith

/-- Counterexample showing the generalized Cramér-von Mises quadratic expression `D(f̃, f)` in
`Appendix.tex` Eq. `Eq_CvD` (line 54) is not unconditionally nonnegative for small `K` (even for
`L = M = 1` and `d_min = 1 / 2`), so `√D` (`Appendix.tex`, line 51) requires `K` sufficiently
large relative to particle separation. -/
theorem not_generalizedCramerDist_nonneg_counterexample :
    let dm_ref : DiracMixture 1 1 :=
      { weights := fun _ => 1
        locations := fun _ => 0
        weights_pos := fun _ => zero_lt_one
        weights_sum := by simp }
    let dm : DiracMixture 1 1 :=
      { weights := fun _ => 1
        locations := fun _ => WithLp.toLp 2 fun _ => (2 : ℝ)
        weights_pos := fun _ => zero_lt_one
        weights_sum := by simp }
    generalizedCramerDist (1 : ℝ) (1 / 2 : ℝ)
      dm_ref.weights dm_ref.locations dm.weights dm.locations < 0 := by
  intro dm_ref dm
  have hnorm : ‖dm.locations 0 - dm_ref.locations 0‖ ^ 2 = 4 := by
    have hdiff : dm.locations 0 - dm_ref.locations 0 =
        WithLp.toLp 2 (fun _ : Fin 1 => (2 : ℝ)) := by
      ext i; simp [dm, dm_ref]
    rw [hdiff, PiLp.norm_sq_eq_of_L2]
    norm_num
  have hpen : cramerMeanPenalty dm.weights dm.locations dm_ref.weights dm_ref.locations = 4 := by
    simp only [cramerMeanPenalty_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      show dm.weights 0 = 1 from rfl, show dm_ref.weights 0 = 1 from rfl, one_smul]
    exact hnorm
  have hcross : cramerDistCross (1 / 2 : ℝ) dm.weights dm.locations
      dm_ref.weights dm_ref.locations = 4 * Real.log (17 / 4) := by
    simp only [cramerDistCross_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      show dm.weights 0 = 1 from rfl, show dm_ref.weights 0 = 1 from rfl, one_mul,
      cramerKernel_apply, hnorm]
    norm_num
  have hself1 : cramerDistCross (1 / 2 : ℝ) dm_ref.weights dm_ref.locations
      dm_ref.weights dm_ref.locations = 0 := by
    simp [cramerDistCross_def]
  have hself2 : cramerDistCross (1 / 2 : ℝ) dm.weights dm.locations
      dm.weights dm.locations = 0 := by
    simp [cramerDistCross_def]
  have hlog : 1 < Real.log (17 / 4 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  rw [generalizedCramerDist_def, hself1, hself2, hcross, hpen]
  linarith

/-- When the mean-difference penalty `D_E` is strictly positive, `generalizedCramerDist` is
nonnegative for all `K` at or above the kernel-difference threshold (`Appendix.tex`, Eq. (48)). -/
theorem generalizedCramerDist_nonneg_of_large_K {N L M : ℕ} {K d_min : ℝ}
    {w_ref : Fin M → ℝ} {x_ref : Fin M → EuclideanSpace ℝ (Fin N)}
    {w : Fin L → ℝ} {x : Fin L → EuclideanSpace ℝ (Fin N)}
    (hpen : 0 < cramerMeanPenalty w x w_ref x_ref)
    (hK : (2 * cramerDistCross d_min w x w_ref x_ref -
        cramerDistCross d_min w_ref x_ref w_ref x_ref -
        cramerDistCross d_min w x w x) / cramerMeanPenalty w x w_ref x_ref ≤ K) :
    0 ≤ generalizedCramerDist K d_min w_ref x_ref w x := by
  have hmul := (div_le_iff₀ hpen).mp hK
  rw [generalizedCramerDist_def]
  linarith

/-- Strict positivity of `generalizedCramerDist` and `generalizedCramerDistSqrt` when `D_E > 0`
and `K` strictly exceeds the kernel-difference threshold (`Appendix.tex`, line 51 and Eq. (48)). -/
theorem generalizedCramerDist_pos_of_large_K {N L M : ℕ} {K d_min : ℝ}
    {w_ref : Fin M → ℝ} {x_ref : Fin M → EuclideanSpace ℝ (Fin N)}
    {w : Fin L → ℝ} {x : Fin L → EuclideanSpace ℝ (Fin N)}
    (hpen : 0 < cramerMeanPenalty w x w_ref x_ref)
    (hK : (2 * cramerDistCross d_min w x w_ref x_ref -
        cramerDistCross d_min w_ref x_ref w_ref x_ref -
        cramerDistCross d_min w x w x) / cramerMeanPenalty w x w_ref x_ref < K) :
    0 < generalizedCramerDist K d_min w_ref x_ref w x ∧
      0 < generalizedCramerDistSqrt K d_min w_ref x_ref w x := by
  have hmul := (div_lt_iff₀ hpen).mp hK
  have hD : 0 < generalizedCramerDist K d_min w_ref x_ref w x := by
    rw [generalizedCramerDist_def]
    linarith
  exact ⟨hD, Real.sqrt_pos.mpr hD⟩

/-- Non-collapse and non-vacuity witness for `generalizedCramerDistSqrt` and its gradient
`hasGradientAt_generalizedCramerDistSqrt_update` on distinct `L = M = 2` Dirac mixtures with
`d_min = 1` and `K = 20` (`Appendix.tex`, line 51 and Eqs. (48), `Eq_Gradient`). -/
theorem generalizedCramerDistSqrt_pos_witness :
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (1 : ℝ)
    let x₂ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (2 : ℝ)
    let x₃ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (3 : ℝ)
    let dm_ref : DiracMixture 1 2 :=
      ⟨fun _ => 1 / 2, ![x₀, x₁], fun _ => by norm_num, by simp⟩
    let dm : DiracMixture 1 2 :=
      ⟨fun _ => 1 / 2, ![x₂, x₃], fun _ => by norm_num, by simp⟩
    0 < generalizedCramerDist (20 : ℝ) (1 : ℝ)
        dm_ref.weights dm_ref.locations dm.weights dm.locations ∧
      0 < generalizedCramerDistSqrt (20 : ℝ) (1 : ℝ)
          dm_ref.weights dm_ref.locations dm.weights dm.locations ∧
      generalizedCramerDistSqrt (20 : ℝ) (1 : ℝ)
          dm_ref.weights dm_ref.locations dm.weights dm.locations ^ 2 =
        generalizedCramerDist (20 : ℝ) (1 : ℝ)
          dm_ref.weights dm_ref.locations dm.weights dm.locations ∧
      HasGradientAt
        (fun z => generalizedCramerDistSqrt (20 : ℝ) (1 : ℝ)
          dm_ref.weights dm_ref.locations dm.weights (Function.update dm.locations 0 z))
        ((1 / (2 * generalizedCramerDistSqrt (20 : ℝ) (1 : ℝ)
            dm_ref.weights dm_ref.locations dm.weights dm.locations)) •
          cramerGradBlock (20 : ℝ) (1 : ℝ)
            dm_ref.weights dm_ref.locations dm.weights dm.locations 0)
        (dm.locations 0) := by
  intro x₀ x₁ x₂ x₃ dm_ref dm
  have hker_nn : ∀ d : EuclideanSpace ℝ (Fin 1), 0 ≤ cramerKernel (1 : ℝ) d := fun d => by
    rw [cramerKernel_apply]
    exact mul_nonneg (sq_nonneg _) (Real.log_nonneg (by linarith [sq_nonneg ‖d‖]))
  have hker_le : ∀ d : EuclideanSpace ℝ (Fin 1), cramerKernel (1 : ℝ) d ≤ ‖d‖ ^ 4 := fun d => by
    rw [cramerKernel_apply]
    have hlog : Real.log (1 ^ 2 + ‖d‖ ^ 2) ≤ ‖d‖ ^ 2 := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 ^ 2 + ‖d‖ ^ 2)
      linarith
    calc ‖d‖ ^ 2 * Real.log (1 ^ 2 + ‖d‖ ^ 2) ≤ ‖d‖ ^ 2 * ‖d‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hlog (sq_nonneg _)
      _ = ‖d‖ ^ 4 := by ring
  have hself1 : 0 ≤ cramerDistCross (1 : ℝ) dm_ref.weights dm_ref.locations
      dm_ref.weights dm_ref.locations := by
    rw [cramerDistCross_def]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (dm_ref.weights_pos i).le (dm_ref.weights_pos j).le) (hker_nn _)
  have hself2 : 0 ≤ cramerDistCross (1 : ℝ) dm.weights dm.locations
      dm.weights dm.locations := by
    rw [cramerDistCross_def]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (dm.weights_pos i).le (dm.weights_pos j).le) (hker_nn _)
  have hnorm_sq : ∀ a b : ℝ,
      ‖WithLp.toLp 2 (fun _ : Fin 1 => a) - WithLp.toLp 2 (fun _ : Fin 1 => b)‖ ^ 2 =
        (a - b) ^ 2 := fun a b => by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs]
  have hker_pt : ∀ a b : ℝ,
      cramerKernel (1 : ℝ)
          (WithLp.toLp 2 (fun _ : Fin 1 => a) - WithLp.toLp 2 (fun _ : Fin 1 => b)) ≤
        (a - b) ^ 4 := fun a b => by
    have h1 := hker_le (WithLp.toLp 2 (fun _ : Fin 1 => a) - WithLp.toLp 2 (fun _ : Fin 1 => b))
    have hn := hnorm_sq a b
    have h4 : ‖WithLp.toLp 2 (fun _ : Fin 1 => a) -
        WithLp.toLp 2 (fun _ : Fin 1 => b)‖ ^ 4 = (a - b) ^ 4 := by
      calc ‖WithLp.toLp 2 (fun _ : Fin 1 => a) -
              WithLp.toLp 2 (fun _ : Fin 1 => b)‖ ^ 4
          = (‖WithLp.toLp 2 (fun _ : Fin 1 => a) -
              WithLp.toLp 2 (fun _ : Fin 1 => b)‖ ^ 2) ^ 2 := by ring
        _ = ((a - b) ^ 2) ^ 2 := by rw [hn]
        _ = (a - b) ^ 4 := by ring
    linarith
  have hx0_eq : x₀ = WithLp.toLp 2 (fun _ : Fin 1 => (0 : ℝ)) := by ext i; simp [x₀]
  have hcross_le : cramerDistCross (1 : ℝ) dm.weights dm.locations
      dm_ref.weights dm_ref.locations ≤ 57 / 2 := by
    rw [cramerDistCross_def]
    simp_rw [Fin.sum_univ_two]
    have h00 : cramerKernel (1 : ℝ) (dm.locations 0 - dm_ref.locations 0) ≤ 16 := by
      simpa [dm, dm_ref, hx0_eq] using (hker_pt 2 0).trans_eq (by norm_num)
    have h01 : cramerKernel (1 : ℝ) (dm.locations 0 - dm_ref.locations 1) ≤ 1 := by
      simpa [dm, dm_ref] using (hker_pt 2 1).trans_eq (by norm_num)
    have h10 : cramerKernel (1 : ℝ) (dm.locations 1 - dm_ref.locations 0) ≤ 81 := by
      simpa [dm, dm_ref, hx0_eq] using (hker_pt 3 0).trans_eq (by norm_num)
    have h11 : cramerKernel (1 : ℝ) (dm.locations 1 - dm_ref.locations 1) ≤ 16 := by
      simpa [dm, dm_ref] using (hker_pt 3 1).trans_eq (by norm_num)
    have hw : ∀ i j : Fin 2, dm.weights i * dm_ref.weights j = 1 / 4 := by
      intro i j; fin_cases i <;> fin_cases j <;> norm_num [dm, dm_ref]
    simp_rw [hw]
    linarith
  have hpen : cramerMeanPenalty dm.weights dm.locations dm_ref.weights dm_ref.locations = 4 := by
    rw [cramerMeanPenalty_def, Fin.sum_univ_two, Fin.sum_univ_two]
    have hmean :
        (dm.weights 0 • dm.locations 0 + dm.weights 1 • dm.locations 1) -
          (dm_ref.weights 0 • dm_ref.locations 0 + dm_ref.weights 1 • dm_ref.locations 1) =
          WithLp.toLp 2 fun _ : Fin 1 => (2 : ℝ) := by
      ext i
      simp only [dm, dm_ref, Matrix.cons_val_zero, Matrix.cons_val_one, x₀, x₁, x₂, x₃,
        PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
      norm_num
    rw [hmean, PiLp.norm_sq_eq_of_L2]
    norm_num
  have hD_pos : 0 < generalizedCramerDist (20 : ℝ) (1 : ℝ)
      dm_ref.weights dm_ref.locations dm.weights dm.locations := by
    rw [generalizedCramerDist_def, hpen]
    linarith
  have hsqrt_pos : 0 < generalizedCramerDistSqrt (20 : ℝ) (1 : ℝ)
      dm_ref.weights dm_ref.locations dm.weights dm.locations :=
    Real.sqrt_pos.mpr hD_pos
  refine ⟨hD_pos, hsqrt_pos, generalizedCramerDistSqrt_sq_of_nonneg hD_pos.le, ?_⟩
  exact hasGradientAt_generalizedCramerDistSqrt_update (one_ne_zero)
    dm_ref.weights dm_ref.locations dm.weights dm.locations 0 hD_pos


/-- At the small-`K` counterexample of `not_generalizedCramerDist_nonneg_counterexample`,
`Real.sqrt` totalizes the negative quadratic `D` to `0`, so `(√D)^2 ≠ D` (`Appendix.tex`,
line 51 and Eq. (48)). -/
theorem not_generalizedCramerDistSqrt_sq_eq_counterexample :
    let dm_ref : DiracMixture 1 1 := ⟨fun _ => 1, fun _ => 0, fun _ => zero_lt_one, by simp⟩
    let dm : DiracMixture 1 1 :=
      ⟨fun _ => 1, fun _ => WithLp.toLp 2 fun _ => (2 : ℝ), fun _ => zero_lt_one, by simp⟩
    generalizedCramerDistSqrt (1 : ℝ) (1 / 2 : ℝ)
        dm_ref.weights dm_ref.locations dm.weights dm.locations = 0 ∧
      generalizedCramerDistSqrt (1 : ℝ) (1 / 2 : ℝ)
        dm_ref.weights dm_ref.locations dm.weights dm.locations ^ 2 ≠
      generalizedCramerDist (1 : ℝ) (1 / 2 : ℝ)
        dm_ref.weights dm_ref.locations dm.weights dm.locations := by
  intro dm_ref dm
  have hlt := not_generalizedCramerDist_nonneg_counterexample
  have hsqrt : generalizedCramerDistSqrt (1 : ℝ) (1 / 2 : ℝ)
      dm_ref.weights dm_ref.locations dm.weights dm.locations = 0 := by
    rw [generalizedCramerDistSqrt_def]
    exact Real.sqrt_eq_zero_of_nonpos hlt.le
  refine ⟨hsqrt, ?_⟩
  rw [hsqrt]
  norm_num
  exact hlt.ne'

/-- Counterexample showing `recHessMatrix` fails positive definiteness for small `K` even when
`L = 1` (`Appendix.tex`, line 217; `DistanceMeasure.tex`, line 242). -/
theorem not_recHessMatrix_posDef_small_K_counterexample :
    let dm : DiracMixture 1 1 :=
      { weights := fun _ => 1
        locations := fun _ => 0
        weights_pos := fun _ => zero_lt_one
        weights_sum := by simp }
    ¬ (recHessMatrix (1 : ℝ) (2 : ℝ) dm.weights dm.locations).PosDef := by
  intro dm
  rw [← cramerHessMatrix_self_eq_recHessMatrix]
  exact not_cramerHessMatrix_posDef_counterexample

/-- Counterexample showing `recHessMatrix` fails positive definiteness for `L = 2` uniformly
weighted distinct particles and `0 < d_min < 1` when `K` is too small (`Appendix.tex`, line 217;
`DistanceMeasure.tex`, lines 242 and 252). -/
theorem not_recHessMatrix_posDef_two_distinct_small_K_counterexample :
    let x₀ : EuclideanSpace ℝ (Fin 1) := 0
    let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => (10 : ℝ)
    let dm : DiracMixture 1 2 :=
      { weights := fun _ => 1 / 2
        locations := ![x₀, x₁]
        weights_pos := fun _ => by norm_num
        weights_sum := by simp }
    ¬ (recHessMatrix (1 : ℝ) (1 / 2 : ℝ) dm.weights dm.locations).PosDef := by
  intro x₀ x₁ dm hpos
  let v : (Fin 2 × Fin 1) →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun _ => 1)
  have hv_ne : v ≠ 0 := by
    intro h0
    have h1 : v (0, 0) = 0 := by rw [h0]; simp
    simp [v] at h1
  have hquad_pos := hpos.2 hv_ne
  have hdiff : dm.locations 0 - dm.locations 1 =
      WithLp.toLp 2 (fun _ : Fin 1 => (-10 : ℝ)) := by
    ext i; simp [dm, x₀, x₁]
  have hnorm_sq : ‖dm.locations 0 - dm.locations 1‖ ^ 2 = 100 := by
    rw [hdiff, PiLp.norm_sq_eq_of_L2]
    norm_num
  have hd_entry : (dm.locations 0 - dm.locations 1).ofLp 0 = -10 := by
    rw [hdiff]
  have hker0 : cramerKernelHess (1 / 2 : ℝ) (dm.locations 0 - dm.locations 1) 0 0 =
      2 * ((2 * (1 / 2 : ℝ) ^ 2 + 100) / ((1 / 2 : ℝ) ^ 2 + 100) ^ 2) * 100 +
        (100 / ((1 / 2 : ℝ) ^ 2 + 100) + Real.log ((1 / 2 : ℝ) ^ 2 + 100)) := by
    rw [cramerKernelHess_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply]
    simp only [↓reduceIte, smul_eq_mul, hnorm_sq, hd_entry]
    ring
  have hker_sym : cramerKernelHess (1 / 2 : ℝ) (dm.locations 1 - dm.locations 0) 0 0 =
      cramerKernelHess (1 / 2 : ℝ) (dm.locations 0 - dm.locations 1) 0 0 := by
    rw [show dm.locations 1 - dm.locations 0 = -(dm.locations 0 - dm.locations 1) from
      (neg_sub _ _).symm, cramerKernelHess_neg]
  have hquad_eq :
      (v.sum fun p xp => v.sum fun q xq =>
        star xp * recHessMatrix (1 : ℝ) (1 / 2 : ℝ) dm.weights dm.locations p q * xq) =
      2 - 2 * Real.log ((1 / 2 : ℝ) ^ 2) -
        2 * cramerKernelHess (1 / 2 : ℝ) (dm.locations 0 - dm.locations 1) 0 0 := by
    have hv_val : ∀ p : Fin 2 × Fin 1, v p = 1 := fun _ => rfl
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
    have hinner : ∀ p : Fin 2 × Fin 1,
        (v.sum fun q xq =>
            star (v p) * recHessMatrix (1 : ℝ) (1 / 2 : ℝ) dm.weights dm.locations p q * xq) =
          ∑ q : Fin 2 × Fin 1,
            recHessMatrix (1 : ℝ) (1 / 2 : ℝ) dm.weights dm.locations p q := by
      intro p
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [star_trivial, hv_val p, hv_val q, one_mul, mul_one]
    simp_rw [hinner, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one]
    simp only [recHessMatrix_apply, recHessBlock_self,
      recHessBlock_of_ne _ _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      recHessBlock_of_ne _ _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      recHessDiagBlock_def, cramerHessOffDiagBlock_def, hker_sym,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      show dm.weights 0 = 1 / 2 from rfl, show dm.weights 1 = 1 / 2 from rfl]
    ring
  have hexp3 : Real.exp 3 < 401 / 16 := by
    have he1 : Real.exp 1 < 2.72 := Real.exp_one_lt_d9.trans (by norm_num)
    have he3 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he3]
    have hpow : (Real.exp 1) ^ 3 < (2.72 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
    linarith [show (2.72 : ℝ) ^ 3 < 401 / 16 by norm_num]
  have hlog_comb : 3 < Real.log ((1 / 2 : ℝ) ^ 2 + 100) + Real.log ((1 / 2 : ℝ) ^ 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), Real.lt_log_iff_exp_lt (by norm_num)]
    linarith
  rw [hquad_eq, hker0] at hquad_pos
  linarith

/-- Sharpness of the large-`K` requirement for `generalizedCramerDist` (`Appendix.tex`, lines 51,
100 and Eq. (48)): for any fixed penalty `K` and any `d_min ≠ 0`, there exist one-component Dirac
mixtures with distinct locations for which `D < 0`, `√D = 0`, and `(√D)^2 ≠ D`. -/
theorem not_generalizedCramerDist_nonneg_for_any_K (K d_min : ℝ) (_hd : d_min ≠ 0) :
    ∃ (dm_ref dm : DiracMixture 1 1),
      dm_ref.locations 0 ≠ dm.locations 0 ∧
      generalizedCramerDist K d_min dm_ref.weights dm_ref.locations dm.weights dm.locations < 0 ∧
      generalizedCramerDistSqrt K d_min
          dm_ref.weights dm_ref.locations dm.weights dm.locations = 0 ∧
      generalizedCramerDistSqrt K d_min
          dm_ref.weights dm_ref.locations dm.weights dm.locations ^ 2 ≠
        generalizedCramerDist K d_min
          dm_ref.weights dm_ref.locations dm.weights dm.locations := by
  let R : ℝ := Real.exp (|K| / 2 + 1)
  have hR_pos : 0 < R := Real.exp_pos _
  let dm_ref : DiracMixture 1 1 :=
    { weights := fun _ => 1
      locations := fun _ => 0
      weights_pos := fun _ => by norm_num
      weights_sum := by simp }
  let dm : DiracMixture 1 1 :=
    { weights := fun _ => 1
      locations := fun _ => WithLp.toLp 2 fun _ => R
      weights_pos := fun _ => by norm_num
      weights_sum := by simp }
  have hne : dm_ref.locations 0 ≠ dm.locations 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp [dm_ref, dm] at h0
    linarith
  have hlog : |K| + 2 ≤ Real.log (d_min ^ 2 + R ^ 2) := by
    have h1 : Real.exp (|K| + 2) ≤ d_min ^ 2 + R ^ 2 := by
      have hR2 : R ^ 2 = Real.exp (|K| + 2) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      nlinarith [sq_nonneg d_min]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hD_neg :
      generalizedCramerDist K d_min
        dm_ref.weights dm_ref.locations dm.weights dm.locations < 0 := by
    simp only [generalizedCramerDist_def, cramerDistCross_def, cramerMeanPenalty_def,
      Fin.sum_univ_one, dm_ref, dm, sub_self, sub_zero, one_mul, one_smul, cramerKernel_apply,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_sub,
      add_zero]
    have hnorm' : ‖(WithLp.toLp 2 fun _ : Fin 1 => R)‖ ^ 2 = R ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp
    rw [hnorm']
    have hR2_pos : 0 < R ^ 2 := by positivity
    have hsub : K - 2 * Real.log (d_min ^ 2 + R ^ 2) < 0 := by
      linarith [le_abs_self K, abs_nonneg K, hlog]
    have hprod : R ^ 2 * (K - 2 * Real.log (d_min ^ 2 + R ^ 2)) < 0 :=
      mul_neg_of_pos_of_neg hR2_pos hsub
    calc -(2 * (R ^ 2 * Real.log (d_min ^ 2 + R ^ 2))) + K * R ^ 2
        = R ^ 2 * (K - 2 * Real.log (d_min ^ 2 + R ^ 2)) := by ring
      _ < 0 := hprod
  have hsqrt0 :
      generalizedCramerDistSqrt K d_min
        dm_ref.weights dm_ref.locations dm.weights dm.locations = 0 := by
    rw [generalizedCramerDistSqrt_def]
    exact Real.sqrt_eq_zero_of_nonpos hD_neg.le
  refine ⟨dm_ref, dm, hne, hD_neg, hsqrt0, ?_⟩
  rw [hsqrt0]
  norm_num
  exact hD_neg.ne'

/-- Sharpness for `cramerHessMatrix` (`Appendix.tex`, line 217): for any fixed penalty `K` and
any `d_min ≠ 0`, there exist one-component Dirac mixtures with distinct locations for which
`cramerHessMatrix` fails positive definiteness. -/
theorem not_cramerHessMatrix_posDef_for_any_K (K d_min : ℝ) (_hd : d_min ≠ 0) :
    ∃ (dm_ref dm : DiracMixture 1 1),
      dm_ref.locations 0 ≠ dm.locations 0 ∧
      ¬ (cramerHessMatrix K d_min
          dm_ref.weights dm_ref.locations dm.weights dm.locations).PosDef := by
  let R : ℝ := Real.exp ((|K| + 1) / 2)
  have hR_pos : 0 < R := Real.exp_pos _
  let dm_ref : DiracMixture 1 1 :=
    { weights := fun _ => 1
      locations := fun _ => 0
      weights_pos := fun _ => by norm_num
      weights_sum := by simp }
  let dm : DiracMixture 1 1 :=
    { weights := fun _ => 1
      locations := fun _ => WithLp.toLp 2 fun _ => R
      weights_pos := fun _ => by norm_num
      weights_sum := by simp }
  have hne : dm_ref.locations 0 ≠ dm.locations 0 := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp [dm_ref, dm] at h0
    linarith
  refine ⟨dm_ref, dm, hne, fun hpos => ?_⟩
  have hdiag := hpos.diag_pos (i := (0, 0))
  have hx0 : dm.locations 0 - dm_ref.locations 0 =
      WithLp.toLp 2 (fun _ : Fin 1 => R) := by
    ext i; simp [dm, dm_ref]
  have hnorm_sq : ‖dm.locations 0 - dm_ref.locations 0‖ ^ 2 = R ^ 2 := by
    rw [hx0, PiLp.norm_sq_eq_of_L2]
    simp
  have hd_entry : (dm.locations 0 - dm_ref.locations 0).ofLp 0 = R := by
    rw [hx0]
  have hker0 : cramerKernelHess d_min (dm.locations 0 - dm_ref.locations 0) 0 0 =
      2 * ((2 * d_min ^ 2 + R ^ 2) / (d_min ^ 2 + R ^ 2) ^ 2) * (R * R) +
        (R ^ 2 / (d_min ^ 2 + R ^ 2) + Real.log (d_min ^ 2 + R ^ 2)) := by
    rw [cramerKernelHess_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply]
    simp only [↓reduceIte, smul_eq_mul, hnorm_sq, hd_entry]
    ring
  have hentry :
      cramerHessMatrix K d_min dm_ref.weights dm_ref.locations
          dm.weights dm.locations (0, 0) (0, 0) =
        2 * K - 4 * cramerKernelHess d_min (dm.locations 0 - dm_ref.locations 0) 0 0 := by
    simp only [cramerHessMatrix_apply, cramerHessBlock_self, cramerHessDiagBlock_def,
      Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton, Finset.sum_empty,
      Finset.sum_singleton, zero_sub, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      Matrix.one_apply, ↓reduceIte, smul_eq_mul,
      show dm.weights 0 = 1 from rfl, show dm_ref.weights 0 = 1 from rfl]
    ring
  have hlog : |K| + 1 ≤ Real.log (d_min ^ 2 + R ^ 2) := by
    have h1 : Real.exp (|K| + 1) ≤ d_min ^ 2 + R ^ 2 := by
      have hR2 : R ^ 2 = Real.exp (|K| + 1) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      nlinarith [sq_nonneg d_min]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hnonneg :
      0 ≤ 2 * ((2 * d_min ^ 2 + R ^ 2) / (d_min ^ 2 + R ^ 2) ^ 2) * (R * R) +
        R ^ 2 / (d_min ^ 2 + R ^ 2) := by
    positivity
  have hK_le : K ≤ |K| := le_abs_self K
  rw [hentry, hker0] at hdiag
  linarith [abs_nonneg K]

/-- Sharpness for `recHessMatrix` (`Appendix.tex`, line 217; `DistanceMeasure.tex`,
lines 241–256): for any fixed penalty `K` and any `d_min ≠ 0`, there exists a uniformly weighted
`L = 2` Dirac mixture with distinct particles for which `recHessMatrix` fails positive
definiteness. -/
theorem not_recHessMatrix_posDef_for_any_K (K d_min : ℝ) (_hd : d_min ≠ 0) :
    ∃ (dm : DiracMixture 1 2),
      (∀ i, dm.weights i = 1 / 2) ∧
      dm.locations 0 ≠ dm.locations 1 ∧
      ¬ (recHessMatrix K d_min dm.weights dm.locations).PosDef := by
  let R : ℝ := Real.exp ((|K| + |Real.log (d_min ^ 2)| + 2) / 2)
  have hR_pos : 0 < R := Real.exp_pos _
  let x₀ : EuclideanSpace ℝ (Fin 1) := 0
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ => R
  have hxne : x₀ ≠ x₁ := by
    intro h
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h
    simp [x₀, x₁] at h0
    linarith
  let dm : DiracMixture 1 2 :=
    { weights := fun _ => 1 / 2
      locations := ![x₀, x₁]
      weights_pos := fun _ => by norm_num
      weights_sum := by simp }
  refine ⟨dm, fun _ => rfl, hxne, fun hPD => ?_⟩
  let v : Fin 2 × Fin 1 → ℝ := fun _ => 1
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h (0, 0)
    norm_num [v] at h0
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hPD).2 hv
  have hnorm : ‖x₀ - x₁‖ ^ 2 = R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [x₀, x₁]
  have hnorm' : ‖x₁ - x₀‖ ^ 2 = R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [x₀, x₁]
  have hlog : |K| + |Real.log (d_min ^ 2)| + 2 ≤ Real.log (d_min ^ 2 + R ^ 2) := by
    have h1 : Real.exp (|K| + |Real.log (d_min ^ 2)| + 2) ≤ d_min ^ 2 + R ^ 2 := by
      have hR2 : R ^ 2 = Real.exp (|K| + |Real.log (d_min ^ 2)| + 2) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      nlinarith [sq_nonneg d_min]
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hq_nonneg :
      0 ≤ 2 * ((2 * d_min ^ 2 + R ^ 2) / (d_min ^ 2 + R ^ 2) ^ 2) * (R * R) +
        R ^ 2 / (d_min ^ 2 + R ^ 2) := by
    positivity
  have hker0 :
      cramerKernelHess d_min (x₀ - x₁) 0 0 =
        2 * ((2 * d_min ^ 2 + R ^ 2) / (d_min ^ 2 + R ^ 2) ^ 2) * (R * R) +
          (R ^ 2 / (d_min ^ 2 + R ^ 2) + Real.log (d_min ^ 2 + R ^ 2)) := by
    rw [cramerKernelHess_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, Matrix.one_apply]
    have h0 : (x₀ - x₁).ofLp 0 = -R := by simp [x₀, x₁]
    simp only [↓reduceIte, smul_eq_mul, hnorm, h0]
    ring
  have hker1 :
      cramerKernelHess d_min (x₁ - x₀) 0 0 = cramerKernelHess d_min (x₀ - x₁) 0 0 := by
    rw [show x₁ - x₀ = -(x₀ - x₁) from (neg_sub _ _).symm, cramerKernelHess_neg]
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
    Fin.sum_univ_one, v, one_mul, mul_one, recHessMatrix_apply, recHessBlock_self,
    recHessBlock_of_ne K d_min dm.weights dm.locations (by decide : (0 : Fin 2) ≠ 1),
    recHessBlock_of_ne K d_min dm.weights dm.locations (by decide : (1 : Fin 2) ≠ 0),
    recHessDiagBlock_def, cramerHessOffDiagBlock_def,
    show dm.weights 0 = 1 / 2 from rfl, show dm.weights 1 = 1 / 2 from rfl,
    show dm.locations 0 = x₀ from rfl, show dm.locations 1 = x₁ from rfl,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul] at hpos
  simp only [hker1, hker0, nsmul_eq_mul, Nat.cast_ofNat] at hpos
  have hK_le : K ≤ |K| := le_abs_self K
  have hlogd_le : -Real.log (d_min ^ 2) ≤ |Real.log (d_min ^ 2)| := neg_le_abs _
  linarith [abs_nonneg K, abs_nonneg (Real.log (d_min ^ 2))]

end

end Papers.arxiv_2509_00182
