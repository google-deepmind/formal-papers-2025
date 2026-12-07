module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.SubmodularMultilinear
public import Papers.arxiv_2510_19122.SubmodularRounding

import PaperLib.Optimization.IntegerProgramming.TotalUnimodularity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Papers.arxiv_2510_19122.ExactFormulations

/-!
# Monte Carlo Continuous Greedy and Cap-SW Approximation Guarantee

Formalization of Step 2 (Monte Carlo continuous-greedy over the down-monotone fractional polytope
`P_θ`), Algorithm 1 (`capSWAlgorithm`, Cap-SW), and Proposition 6 (`prop_capSW`) of Liu, Liu, and
Qi (`arXiv:2510.19122v3`, Sections 4.1.2, EC.1.14, EC.2.1) under standard Lean axioms:

1. **Exact LP linear oracle (`capSWLinearOracle`)**: using total unimodularity of the bipartite
   matching matrix (`isTotallyUnimodular_bipartiteInc`) and Hoffman–Kruskal integer-hull
   exactness (`integerHull_box_inter_eq`), maximizing any linear functional over the binary set
   `capSWBinaryCands` solves the linear program over `IsFeasibleFrac θ` exactly
   (`capSWLinearOracle_isOptimalFrac`).
2. **Algorithm 1 (`capSWAlgorithm`)**: finite uniform probability spaces `(CapSWAlgSpace T M D S,
   capSWMeasure T M D S)` drawing `M` independent `Fin T` threshold samplers per coordinate at each
   of `T` steps, computing empirical marginal differences `capSWMarginalEst`, stepping by
   `(1 / T) * capSWLinearOracle`, and finishing with lossless rounding `roundFrac`
   (`capSWAlgorithm_isFeasibleRec`).
3. **Unbiasedness, variance/`L^1` concentration, discretization, and Proposition 6 (`prop_capSW`)**:
   exact unbiasedness (`capSWMarginalEst_unbiased`), `O(OPT / √M)` empirical gradient error
   (`capSWMarginalEst_l1_error`), polymatroid gradient inequality
   (`objE_sub_multilinearObj_le_gradient`), discrete step progress (`multilinearObj_step_progress`),
   `(1 - 1/e - ε)` approximation (`capSWAlgorithm_approx`, `prop_capSW`), and explicit polynomial
   iteration/sample/query/rounding bounds (`capSWT_le`, `capSWM_le`, `capSWCGLinearQueries_def`,
   `capSWCGValueEvals_le`, `capSWRoundSteps_le`) in the value-oracle and linear-oracle model.

## Source correspondence

- Section 4.1.2: Proposition 6.
- Section EC.1.14: Proof of Proposition 6, Step 2.
- Section EC.2.1: Algorithm 1 (`Cap-SW`).

## Formalization Notes

None in this module.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory Matrix ENNReal

namespace Papers.arxiv_2510_19122

universe u v w

/-! ### Exact LP linear oracle over `P_θ` via bipartite total unimodularity -/

section LinearOracle

variable {D S : Type*}

/-- Finite set of Boolean matrices encoding binary feasible recommendations `IsFeasibleRec θ`. -/
noncomputable def capSWBinaryCands (D S : Type*) [Fintype D] [Fintype S] (θ : ℕ) :
    Finset (D → S → Bool) := by
  classical
  exact Finset.univ.filter (fun b ↦ IsFeasibleRec θ (boolToRealMat b))

lemma capSWBinaryCands_def (D S : Type*) [Fintype D] [Fintype S] (θ : ℕ) :
    capSWBinaryCands D S θ =
      @Finset.filter (D → S → Bool) (fun b ↦ IsFeasibleRec θ (boolToRealMat b))
        (Classical.decPred _)
        (@Finset.univ (D → S → Bool)
          (@Pi.instFintype D _ (Classical.decEq D) _
            fun _ ↦ @Pi.instFintype S _ (Classical.decEq S) _ _)) := rfl

@[simp]
lemma mem_capSWBinaryCands_iff [Fintype D] [Fintype S] {θ : ℕ} {b : D → S → Bool} :
    b ∈ capSWBinaryCands D S θ ↔ IsFeasibleRec θ (boolToRealMat b) := by
  classical
  simp [capSWBinaryCands_def]

/-- `capSWBinaryCands` is always nonempty since the all-false matrix is feasible. -/
theorem capSWBinaryCands_nonempty (D S : Type*) [Fintype D] [Fintype S] (θ : ℕ) :
    (capSWBinaryCands D S θ).Nonempty := by
  refine ⟨fun _ _ ↦ false, mem_capSWBinaryCands_iff.mpr ?_⟩
  have h0 : boolToRealMat (fun (_ : D) (_ : S) ↦ false) = (0 : D → S → ℝ) := by
    ext i j; simp [boolToRealMat_apply]
  rw [h0]; exact isFeasibleRec_zero θ

/-- Exact binary linear optimization oracle over `P_θ = IsFeasibleFrac θ`. -/
noncomputable def capSWLinearOracle [Fintype D] [Fintype S] (θ : ℕ)
    (g : D → S → ℝ) : D → S → ℝ :=
  boolToRealMat (Classical.choose (Finset.exists_max_image (capSWBinaryCands D S θ)
    (fun b ↦ ∑ i : D, ∑ j : S, g i j * boolToRealMat b i j)
    (capSWBinaryCands_nonempty D S θ)))

lemma capSWLinearOracle_def [Fintype D] [Fintype S] (θ : ℕ) (g : D → S → ℝ) :
    capSWLinearOracle θ g =
      boolToRealMat (Classical.choose (Finset.exists_max_image (capSWBinaryCands D S θ)
        (fun b ↦ ∑ i : D, ∑ j : S, g i j * boolToRealMat b i j)
        (capSWBinaryCands_nonempty D S θ))) := rfl

/-- `capSWLinearOracle θ g` returns a binary feasible recommendation matrix. -/
theorem capSWLinearOracle_isFeasibleRec [Fintype D] [Fintype S] (θ : ℕ)
    (g : D → S → ℝ) : IsFeasibleRec θ (capSWLinearOracle θ g) := by
  rw [capSWLinearOracle_def, ← mem_capSWBinaryCands_iff]
  exact (Classical.choose_spec (Finset.exists_max_image (capSWBinaryCands D S θ)
    (fun b ↦ ∑ i : D, ∑ j : S, g i j * boolToRealMat b i j)
    (capSWBinaryCands_nonempty D S θ))).1

/-- `capSWLinearOracle θ g` belongs to the fractional polytope `P_θ`. -/
theorem capSWLinearOracle_isFeasibleFrac [Fintype D] [Fintype S] (θ : ℕ)
    (g : D → S → ℝ) : IsFeasibleFrac θ (capSWLinearOracle θ g) :=
  (capSWLinearOracle_isFeasibleRec θ g).to_isFeasibleFrac

/-- `capSWLinearOracle θ g` maximizes `∑ i j, g i j * v i j` over all binary feasible matrices. -/
theorem capSWLinearOracle_le_of_isFeasibleRec [Fintype D] [Fintype S] (θ : ℕ)
    (g : D → S → ℝ) {v' : D → S → ℝ} (hv' : IsFeasibleRec θ v') :
    ∑ i : D, ∑ j : S, g i j * v' i j ≤
      ∑ i : D, ∑ j : S, g i j * capSWLinearOracle θ g i j := by
  have hmax := (Classical.choose_spec (Finset.exists_max_image (capSWBinaryCands D S θ)
    (fun b ↦ ∑ i : D, ∑ j : S, g i j * boolToRealMat b i j)
    (capSWBinaryCands_nonempty D S θ))).2
  let b' := realToBoolMat v'
  have hb'_eq : boolToRealMat b' = v' := boolToRealMat_realToBoolMat hv'.1
  rw [capSWLinearOracle_def, ← hb'_eq]
  exact hmax b' (mem_capSWBinaryCands_iff.mpr (by rwa [hb'_eq]))

private noncomputable def bipartiteMatchMatrix (D S : Type*) : Matrix (D ⊕ S) (D × S) ℤ := by
  classical
  exact Matrix.of fun row col ↦ match row with
    | Sum.inl i => if col.1 = i then 1 else 0
    | Sum.inr j => if col.2 = j then 1 else 0

private lemma bipartiteMatchMatrix_isTotallyUnimodular (D S : Type*) :
    (bipartiteMatchMatrix D S).IsTotallyUnimodular := by
  classical
  refine isTotallyUnimodular_bipartiteInc ?_ ?_ ?_
  · rintro (i | j) ⟨a, b⟩ <;>
      · simp only [bipartiteMatchMatrix, Matrix.of_apply]; split_ifs <;> simp
  · rintro ⟨a, b⟩ i₁ i₂ h1 h2
    simp only [bipartiteMatchMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at h1 h2; exact h1.symm.trans h2
  · rintro ⟨a, b⟩ j₁ j₂ h1 h2
    simp only [bipartiteMatchMatrix, Matrix.of_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at h1 h2; exact h1.symm.trans h2

private lemma bipartiteMatchMatrix_mulVec_inl [Fintype D] [Fintype S] (v : D × S → ℝ) (i : D) :
    ((bipartiteMatchMatrix D S).map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inl i) = ∑ j : S, v (i, j) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, bipartiteMatchMatrix, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun _ _ ha ↦ by simp [ha])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simp

private lemma bipartiteMatchMatrix_mulVec_inr [Fintype D] [Fintype S] (v : D × S → ℝ) (j : S) :
    ((bipartiteMatchMatrix D S).map (Int.cast : ℤ → ℝ) *ᵥ v) (Sum.inr j) = ∑ i : D, v (i, j) := by
  classical
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, bipartiteMatchMatrix, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j (fun _ _ hb ↦ by simp [hb])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))]; simp

/-- **Exact LP optimality of `capSWLinearOracle` over `P_θ`**: by total unimodularity of the
bipartite matching incidence matrix and Hoffman–Kruskal integer-hull exactness, the binary
maximizer is optimal over the entire fractional polytope `IsFeasibleFrac θ`. -/
theorem capSWLinearOracle_isOptimalFrac [Fintype D] [Fintype S] (θ : ℕ)
    (g : D → S → ℝ) {v' : D → S → ℝ} (hv' : IsFeasibleFrac θ v') :
    ∑ i : D, ∑ j : S, g i j * v' i j ≤
      ∑ i : D, ∑ j : S, g i j * capSWLinearOracle θ g i j := by
  classical
  let A := bipartiteMatchMatrix D S; let A_ℝ := A.map (Int.cast : ℤ → ℝ)
  let b₂ : D ⊕ S → ℤ := Sum.elim (fun _ ↦ (θ : ℤ)) (fun _ ↦ 1)
  let P : Set (D × S → ℝ) :=
    {v | (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ v ∧ v ≤ (fun _ ↦ ((1 : ℤ) : ℝ)) ∧
      (fun _ ↦ ((0 : ℤ) : ℝ)) ≤ A_ℝ *ᵥ v ∧ A_ℝ *ᵥ v ≤ (fun k ↦ (b₂ k : ℝ))}
  have hP_hull : integerHull P = P :=
    (bipartiteMatchMatrix_isTotallyUnimodular D S).integerHull_box_inter_eq 0 1 0 b₂
  let opt : ℝ := ∑ i : D, ∑ j : S, g i j * capSWLinearOracle θ g i j
  let H : Set (D × S → ℝ) := {v | ∑ p : D × S, g p.1 p.2 * v p ≤ opt}
  have hH_conv : Convex ℝ H := by
    rw [convex_iff_add_mem]; intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    change ∑ p : D × S, g p.1 p.2 * (a • v₁ + b • v₂) p ≤ opt
    have h1 := mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hv₁) ha
    have h2 := mul_le_mul_of_nonneg_left (Set.mem_ofPred_eq.mp hv₂) hb
    calc ∑ p : D × S, g p.1 p.2 * (a • v₁ + b • v₂) p
        = a * (∑ p : D × S, g p.1 p.2 * v₁ p) + b * (∑ p : D × S, g p.1 p.2 * v₂ p) := by
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
              Finset.mul_sum]; congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ a * opt + b * opt := add_le_add h1 h2
      _ = opt := by rw [← add_mul, hab, one_mul]
  have hsub : P ∩ intPoints (D × S) ⊆ H := by
    rintro v ⟨hvP, hvZ⟩
    rcases Set.mem_ofPred_eq.mp hvP with ⟨h0, h1, -, hrow⟩
    have hv_rec : IsFeasibleRec θ (fun i j ↦ v (i, j)) := by
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hvZ (i, j)
        have hlo : 0 ≤ z := by exact_mod_cast (hz.symm ▸ h0 (i, j) : ((0 : ℤ) : ℝ) ≤ (z : ℝ))
        have hhi : z ≤ 1 := by exact_mod_cast (hz.symm ▸ h1 (i, j) : (z : ℝ) ≤ ((1 : ℤ) : ℝ))
        rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp [← hz]
      · simpa [A_ℝ, A, bipartiteMatchMatrix_mulVec_inl, b₂] using hrow (Sum.inl i)
      · simpa [A_ℝ, A, bipartiteMatchMatrix_mulVec_inr, b₂] using hrow (Sum.inr j)
    change ∑ p : D × S, g p.1 p.2 * v p ≤ opt
    rw [Fintype.sum_prod_type]; exact capSWLinearOracle_le_of_isFeasibleRec θ g hv_rec
  have hP_sub_H : P ⊆ H := by rw [← hP_hull, integerHull_def]; exact convexHull_min hsub hH_conv
  have hv'_mem : (fun p : D × S ↦ v' p.1 p.2) ∈ P := by
    refine ⟨fun p ↦ by simpa using (hv'.1 p.1 p.2).1,
      fun p ↦ by simpa using (hv'.1 p.1 p.2).2, ?_, ?_⟩
    · rintro (i | j)
      · simpa [A_ℝ, A, bipartiteMatchMatrix_mulVec_inl] using
          Finset.sum_nonneg fun j _ ↦ (hv'.1 i j).1
      · simpa [A_ℝ, A, bipartiteMatchMatrix_mulVec_inr] using
          Finset.sum_nonneg fun i _ ↦ (hv'.1 i j).1
    · rintro (i | j)
      · simpa [A_ℝ, A, bipartiteMatchMatrix_mulVec_inl, b₂] using hv'.2.1 i
      · simpa [A_ℝ, A, bipartiteMatchMatrix_mulVec_inr, b₂] using hv'.2.2 j
  have hmemH := Set.mem_ofPred_eq.mp (hP_sub_H hv'_mem)
  rwa [Fintype.sum_prod_type] at hmemH

end LinearOracle

/-! ### Finite algorithm probability space and Cap-SW algorithm -/

section CapSWAlgorithmDefs

variable {D S Ω : Type*}

/-- One step of randomness for Cap-SW: `M` independent uniform threshold draws in `Fin T` per
demand-supply pair `(i, j)`. -/
abbrev CapSWStepSpace (M : ℕ) (D S : Type*) (T : ℕ) := Fin M → D → S → Fin T

/-- Full finite probability space for the `T` continuous-greedy iterations of Cap-SW. -/
abbrev CapSWAlgSpace (T M : ℕ) (D S : Type*) := Fin T → CapSWStepSpace M D S T

/-- Uniform probability mass function on a single step space `CapSWStepSpace M D S T`. -/
noncomputable def capSWStepPMF (T M : ℕ) (hT : 0 < T) (D S : Type*) [Fintype D] [Fintype S] :
    PMF (CapSWStepSpace M D S T) := by
  classical
  have hne : Nonempty (CapSWStepSpace M D S T) := ⟨fun _ _ _ ↦ ⟨0, hT⟩⟩
  exact PMF.ofFintype (fun _ ↦ ((Fintype.card (CapSWStepSpace M D S T) : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)])

/-- Uniform probability measure on a single step space `CapSWStepSpace M D S T`. -/
noncomputable def capSWStepMeasure (T M : ℕ) (hT : 0 < T) (D S : Type*) [Fintype D] [Fintype S] :
    Measure (CapSWStepSpace M D S T) := (capSWStepPMF T M hT D S).toMeasure

lemma capSWStepMeasure_def (T M : ℕ) (hT : 0 < T) (D S : Type*) [Fintype D] [Fintype S] :
    capSWStepMeasure T M hT D S = (capSWStepPMF T M hT D S).toMeasure := rfl

instance instIsProbabilityMeasureCapSWStepMeasure (T M : ℕ) (hT : 0 < T) (D S : Type*)
    [Fintype D] [Fintype S] : IsProbabilityMeasure (capSWStepMeasure T M hT D S) :=
  PMF.toMeasure.isProbabilityMeasure (capSWStepPMF T M hT D S)

/-- Uniform probability mass function on `k`-step prefixes `Fin k → CapSWStepSpace M D S T`. -/
noncomputable def capSWPrefixPMF (T M k : ℕ) (hT : 0 < T) (D S : Type*)
    [Fintype D] [Fintype S] : PMF (Fin k → CapSWStepSpace M D S T) := by
  classical
  have hne : Nonempty (Fin k → CapSWStepSpace M D S T) := ⟨fun _ _ _ _ ↦ ⟨0, hT⟩⟩
  exact PMF.ofFintype (fun _ ↦ ((Fintype.card (Fin k → CapSWStepSpace M D S T) : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)])

/-- Uniform probability measure on `k`-step prefixes `Fin k → CapSWStepSpace M D S T`. -/
noncomputable def capSWPrefixMeasure (T M k : ℕ) (hT : 0 < T) (D S : Type*)
    [Fintype D] [Fintype S] : Measure (Fin k → CapSWStepSpace M D S T) :=
  (capSWPrefixPMF T M k hT D S).toMeasure

lemma capSWPrefixMeasure_def (T M k : ℕ) (hT : 0 < T) (D S : Type*) [Fintype D] [Fintype S] :
    capSWPrefixMeasure T M k hT D S = (capSWPrefixPMF T M k hT D S).toMeasure := rfl

instance instIsProbabilityMeasureCapSWPrefixMeasure (T M k : ℕ) (hT : 0 < T) (D S : Type*)
    [Fintype D] [Fintype S] : IsProbabilityMeasure (capSWPrefixMeasure T M k hT D S) :=
  PMF.toMeasure.isProbabilityMeasure (capSWPrefixPMF T M k hT D S)

/-- Uniform probability mass function on `CapSWAlgSpace T M D S`. -/
noncomputable def capSWPMF (T M : ℕ) (D S : Type*) [Fintype D] [Fintype S] :
    PMF (CapSWAlgSpace T M D S) := by
  classical
  have hne : Nonempty (CapSWAlgSpace T M D S) := by
    by_cases hT : 0 < T
    · exact ⟨fun _ _ _ _ ↦ ⟨0, hT⟩⟩
    · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT; subst hT0; exact ⟨fun t ↦ Fin.elim0 t⟩
  exact PMF.ofFintype (fun _ ↦ ((Fintype.card (CapSWAlgSpace T M D S) : ℝ≥0∞))⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)])

/-- Uniform probability measure on `CapSWAlgSpace T M D S`. -/
noncomputable def capSWMeasure (T M : ℕ) (D S : Type*) [Fintype D] [Fintype S] :
    Measure (CapSWAlgSpace T M D S) := (capSWPMF T M D S).toMeasure

lemma capSWMeasure_def (T M : ℕ) (D S : Type*) [Fintype D] [Fintype S] :
    capSWMeasure T M D S = (capSWPMF T M D S).toMeasure := rfl

instance instIsProbabilityMeasureCapSWMeasure (T M : ℕ) (D S : Type*) [Fintype D] [Fintype S] :
    IsProbabilityMeasure (capSWMeasure T M D S) :=
  PMF.toMeasure.isProbabilityMeasure (capSWPMF T M D S)

lemma capSWMeasure_eq_prefix (T M : ℕ) (hT : 0 < T) (D S : Type*) [Fintype D] [Fintype S] :
    capSWMeasure T M D S = capSWPrefixMeasure T M T hT D S := by
  classical
  rw [capSWMeasure_def, capSWPrefixMeasure_def]
  exact congrArg PMF.toMeasure (PMF.ext fun _ ↦ by
    simp only [capSWPMF, capSWPrefixPMF, PMF.ofFintype_apply])

/-- Random supplier subset `R_{x, i} = {j ∈ S | u_{ij} / T < x_{ij}}` sampled at fractional iterate
`x`. -/
noncomputable def capSWSampleSet [Fintype S] (T : ℕ) (x : D → S → ℝ)
    (sampleω : D → S → Fin T) (i : D) : Finset S := by
  classical
  exact Finset.univ.filter (fun j ↦ (sampleω i j : ℝ) / (T : ℝ) < x i j)

lemma capSWSampleSet_def [Fintype S] (T : ℕ) (x : D → S → ℝ)
    (sampleω : D → S → Fin T) (i : D) :
    capSWSampleSet T x sampleω i =
      @Finset.filter S (fun j ↦ (sampleω i j : ℝ) / (T : ℝ) < x i j)
        (Classical.decPred _) Finset.univ := rfl

@[simp]
lemma mem_capSWSampleSet_iff [Fintype S] {T : ℕ} {x : D → S → ℝ}
    {sampleω : D → S → Fin T} {i : D} {j : S} :
    j ∈ capSWSampleSet T x sampleω i ↔ (sampleω i j : ℝ) / (T : ℝ) < x i j := by
  classical
  simp [capSWSampleSet_def]

/-- Empirical marginal gain `\hat g_{ij}` computed from `M` Monte Carlo samples in Algorithm 1. -/
noncomputable def capSWMarginalEst [Fintype S] [MeasurableSpace Ω]
    (T M : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) (stepω : CapSWStepSpace M D S T) (i : D) (j : S) : ℝ := by
  classical
  exact (1 / (M : ℝ)) * ∑ m : Fin M,
    (subsetValE u ξ μ (insert j (capSWSampleSet T x (stepω m) i)) i -
      subsetValE u ξ μ ((capSWSampleSet T x (stepω m) i).erase j) i)

private lemma capSWMarginalEst_eq_sum [Fintype S] [MeasurableSpace Ω]
    (T M : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) (stepω : CapSWStepSpace M D S T) [DecidableEq S] (i : D) (j : S) :
    capSWMarginalEst T M u ξ μ x stepω i j =
      (1 / (M : ℝ)) * ∑ m : Fin M,
        (subsetValE u ξ μ (insert j (capSWSampleSet T x (stepω m) i)) i -
          subsetValE u ξ μ ((capSWSampleSet T x (stepω m) i).erase j) i) := by
  simp only [capSWMarginalEst]; congr!

/-- Single step of Monte Carlo continuous greedy: `x + (1 / T) * capSWLinearOracle θ g_hat`. -/
noncomputable def capSWStep [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (T M θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) (stepω : CapSWStepSpace M D S T) : D → S → ℝ :=
  fun i j ↦ x i j + (1 / (T : ℝ)) * capSWLinearOracle θ (capSWMarginalEst T M u ξ μ x stepω) i j

lemma capSWStep_def [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (T M θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (x : D → S → ℝ) (stepω : CapSWStepSpace M D S T) :
    capSWStep T M θ u ξ μ x stepω = fun i j ↦
      x i j + (1 / (T : ℝ)) * capSWLinearOracle θ (capSWMarginalEst T M u ξ μ x stepω) i j := rfl

/-- Continuous-greedy trajectory `x_k` after `k` steps (`0 ≤ k ≤ T`) starting from `x_0 = 0`. -/
noncomputable def capSWTraj [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (T M θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) :
    ∀ k : ℕ, (Fin k → CapSWStepSpace M D S T) → D → S → ℝ
  | 0, _ => 0
  | k + 1, ω =>
    capSWStep T M θ u ξ μ (capSWTraj T M θ u ξ μ k (Fin.init ω)) (ω (Fin.last k))

@[simp]
lemma capSWTraj_zero [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (T M θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (ω : Fin 0 → CapSWStepSpace M D S T) : capSWTraj T M θ u ξ μ 0 ω = 0 := rfl

lemma capSWTraj_succ [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (T M θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (k : ℕ)
    (ω : Fin (k + 1) → CapSWStepSpace M D S T) :
    capSWTraj T M θ u ξ μ (k + 1) ω =
      capSWStep T M θ u ξ μ (capSWTraj T M θ u ξ μ k (Fin.init ω)) (ω (Fin.last k)) := rfl

lemma capSWTraj_succ_snoc [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (T M θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (k : ℕ)
    (ω' : Fin k → CapSWStepSpace M D S T) (s : CapSWStepSpace M D S T) :
    capSWTraj T M θ u ξ μ (k + 1) (Fin.snoc ω' s) =
      capSWStep T M θ u ξ μ (capSWTraj T M θ u ξ μ k ω') s := by
  rw [capSWTraj_succ, Fin.init_snoc, Fin.snoc_last]

/-- Every entry along `capSWTraj` at step `k` lies on the `1/T` lattice `{c / T | c ≤ k}`. -/
theorem capSWTraj_grid [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {T M θ : ℕ} (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (k : ℕ) (ω : Fin k → CapSWStepSpace M D S T) (i : D) (j : S) :
    ∃ c : ℕ, c ≤ k ∧ capSWTraj T M θ u ξ μ k ω i j = (c : ℝ) / (T : ℝ) := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨c, hc_le, hc_eq⟩ := ih (Fin.init ω)
    rw [capSWTraj_succ, capSWStep_def]; dsimp only
    let g := capSWMarginalEst T M u ξ μ (capSWTraj T M θ u ξ μ k (Fin.init ω)) (ω (Fin.last k))
    rcases (capSWLinearOracle_isFeasibleRec (D := D) (S := S) θ g).1 i j with h0 | h1
    · exact ⟨c, Nat.le_succ_of_le hc_le, by rw [hc_eq, h0, mul_zero, add_zero]⟩
    · exact ⟨c + 1, Nat.succ_le_succ hc_le, by
        rw [hc_eq, h1, mul_one, Nat.cast_add, Nat.cast_one]; ring⟩

private lemma capSWTraj_scaled_bounds [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {T M θ : ℕ} (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (k : ℕ) (ω : Fin k → CapSWStepSpace M D S T) :
    (∀ i j, 0 ≤ capSWTraj T M θ u ξ μ k ω i j ∧
        capSWTraj T M θ u ξ μ k ω i j ≤ (k : ℝ) / (T : ℝ)) ∧
      (∀ i, ∑ j : S, capSWTraj T M θ u ξ μ k ω i j ≤ (k : ℝ) / (T : ℝ) * (θ : ℝ)) ∧
      (∀ j, ∑ i : D, capSWTraj T M θ u ξ μ k ω i j ≤ (k : ℝ) / (T : ℝ)) := by
  induction k with
  | zero => simp [capSWTraj_zero]
  | succ k ih =>
    obtain ⟨hbox, hrow, hcol⟩ := ih (Fin.init ω)
    let x := capSWTraj T M θ u ξ μ k (Fin.init ω)
    let v := capSWLinearOracle θ (capSWMarginalEst T M u ξ μ x (ω (Fin.last k)))
    have hv : IsFeasibleRec θ v := capSWLinearOracle_isFeasibleRec θ _
    have hT_nn : 0 ≤ (1 / (T : ℝ)) := by positivity
    have hstep : ∀ i j, capSWTraj T M θ u ξ μ (k + 1) ω i j = x i j + (1 / (T : ℝ)) * v i j :=
      fun _ _ ↦ rfl
    have hadd : ∀ {a b r : ℝ}, a ≤ (k : ℝ) / (T : ℝ) * r → b ≤ r →
        a + (1 / (T : ℝ)) * b ≤ ((k + 1 : ℕ) : ℝ) / (T : ℝ) * r := fun ha hb ↦
      (add_le_add ha (mul_le_mul_of_nonneg_left hb hT_nn)).trans_eq (by push_cast; ring)
    refine ⟨fun i j ↦ ⟨add_nonneg (hbox i j).1 (mul_nonneg hT_nn (hv.nonneg i j)), ?_⟩,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [hstep]; simpa using hadd (r := 1) (by simpa using (hbox i j).2) (hv.le_one i j)
    · simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]; exact hadd (hrow i) (hv.2.1 i)
    · simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum]
      simpa using hadd (r := 1) (by simpa using hcol j) (hv.2.2 j)

/-- Every iterate `k ≤ T` along `capSWTraj` belongs to the fractional polytope `P_θ`. -/
theorem capSWTraj_isFeasibleFrac [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {T M θ : ℕ} (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    {k : ℕ} (hk : k ≤ T) (ω : Fin k → CapSWStepSpace M D S T) :
    IsFeasibleFrac θ (capSWTraj T M θ u ξ μ k ω) := by
  by_cases hT : 0 < T
  · obtain ⟨hbox, hrow, hcol⟩ := capSWTraj_scaled_bounds u ξ μ k ω
    have hfrac_le : (k : ℝ) / (T : ℝ) ≤ 1 :=
      (div_le_one (by exact_mod_cast hT : (0 : ℝ) < T)).mpr (by exact_mod_cast hk)
    refine ⟨fun i j ↦ ⟨(hbox i j).1, (hbox i j).2.trans hfrac_le⟩,
      fun i ↦ (hrow i).trans (mul_le_of_le_one_left (Nat.cast_nonneg θ) hfrac_le),
      fun j ↦ (hcol j).trans hfrac_le⟩
  · have hT0 : T = 0 := Nat.eq_zero_of_not_pos hT; have hk0 : k = 0 := by omega
    subst hk0; rw [capSWTraj_zero]; exact (isFeasibleRec_zero (D := D) (S := S) θ).to_isFeasibleFrac

/-- **Algorithm 1 (`Cap-SW`, Section EC.2.1)**: runs `T` Monte Carlo continuous-greedy steps and
rounds the resulting fractional point `x^{CG}_T` via lossless rounding `roundFrac`. -/
noncomputable def capSWAlgorithm [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (T M θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (ω : CapSWAlgSpace T M D S) : D → S → ℝ :=
  roundFrac u ξ μ (capSWTraj T M θ u ξ μ T ω)

lemma capSWAlgorithm_def [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (T M θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (ω : CapSWAlgSpace T M D S) :
    capSWAlgorithm T M θ u ξ μ ω = roundFrac u ξ μ (capSWTraj T M θ u ξ μ T ω) := rfl

/-- `capSWAlgorithm` always returns a binary feasible recommendation `IsFeasibleRec θ`. -/
theorem capSWAlgorithm_isFeasibleRec [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (T M θ : ℕ) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    (ω : CapSWAlgSpace T M D S) :
    IsFeasibleRec θ (capSWAlgorithm T M θ u ξ μ ω) :=
  roundFrac_isFeasibleRec (capSWTraj_isFeasibleFrac u ξ μ le_rfl ω)

end CapSWAlgorithmDefs

/-! ### Finite product expectations, unbiasedness, and `L^1` gradient concentration -/

section GradientConcentration

variable {D S Ω : Type*}

private noncomputable def finAvg (A : Type*) [Fintype A] (f : A → ℝ) : ℝ :=
  ((Fintype.card A : ℝ))⁻¹ * ∑ a : A, f a

private lemma finAvg_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    finAvg A (fun _ ↦ c) = c := by simp [finAvg, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
private lemma finAvg_add {A : Type*} [Fintype A] (f g : A → ℝ) :
    finAvg A (fun a ↦ f a + g a) = finAvg A f + finAvg A g := by
  simp only [finAvg, Finset.sum_add_distrib, mul_add]
private lemma finAvg_sub {A : Type*} [Fintype A] (f g : A → ℝ) :
    finAvg A (fun a ↦ f a - g a) = finAvg A f - finAvg A g := by
  simp only [finAvg, Finset.sum_sub_distrib, mul_sub]
private lemma finAvg_const_mul {A : Type*} [Fintype A] (c : ℝ) (f : A → ℝ) :
    finAvg A (fun a ↦ c * f a) = c * finAvg A f := by simp only [finAvg, ← Finset.mul_sum]; ring
private lemma finAvg_le_finAvg {A : Type*} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) :
    finAvg A f ≤ finAvg A g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ h a) (by positivity)
private lemma finAvg_nonneg {A : Type*} [Fintype A] {f : A → ℝ} (h : ∀ a, 0 ≤ f a) :
    0 ≤ finAvg A f := mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ ↦ h a)
private lemma finAvg_sum {A ι : Type*} [Fintype A] (s : Finset ι) (f : ι → A → ℝ) :
    finAvg A (fun a ↦ ∑ k ∈ s, f k a) = ∑ k ∈ s, finAvg A (f k) := by
  simp only [finAvg, Finset.mul_sum]; exact Finset.sum_comm
private lemma finAvg_equiv {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) :
    finAvg A (fun a ↦ f (e a)) = finAvg B f := by
  simp only [finAvg, Fintype.card_congr e, Fintype.sum_equiv e _ f (fun _ ↦ rfl)]
private lemma finAvg_prod {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    finAvg (A × B) f = finAvg A (fun a ↦ finAvg B (fun b ↦ f (a, b))) := by
  simp only [finAvg, Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma finAvg_pi_snoc {α : Type*} [Fintype α] (k : ℕ) (F : (Fin (k + 1) → α) → ℝ) :
    finAvg (Fin (k + 1) → α) F =
      finAvg (Fin k → α) (fun ω' ↦ finAvg α (fun s ↦ F (Fin.snoc ω' s))) := by
  rw [← finAvg_equiv ((Equiv.prodComm (Fin k → α) α).trans (Fin.snocEquiv (fun _ ↦ α))) F,
    finAvg_prod]; rfl

private def funSplitEquiv {ι B : Type*} [DecidableEq ι] (k₀ : ι) :
    B × ({k : ι // k ≠ k₀} → B) ≃ (ι → B) where
  toFun p k := if h : k = k₀ then p.1 else p.2 ⟨k, h⟩
  invFun x := (x k₀, fun k ↦ x k.1)
  left_inv _ := Prod.ext (by simp) (funext fun k ↦ by simp [k.2])
  right_inv _ := funext fun k ↦ by by_cases h : k = k₀ <;> simp [h]

private lemma finAvg_fun_split {ι B : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]
    (k₀ : ι) (φ : B → ℝ) (ψ : ({k : ι // k ≠ k₀} → B) → ℝ) :
    finAvg (ι → B) (fun x ↦ φ (x k₀) * ψ (fun k ↦ x k.1)) =
      finAvg B φ * finAvg ({k : ι // k ≠ k₀} → B) ψ := by
  rw [← finAvg_equiv (funSplitEquiv k₀) _, finAvg_prod]
  simp only [funSplitEquiv, Equiv.coe_fn_mk, dite_true]
  simp_rw [show ∀ (a : B) (r : {k : ι // k ≠ k₀} → B),
      (fun k : {k : ι // k ≠ k₀} ↦ if h : k.1 = k₀ then a else r ⟨k.1, h⟩) = r from
    fun _ r ↦ funext fun k ↦ by simp [k.2], finAvg_const_mul]
  rw [finAvg, ← Finset.sum_mul, ← mul_assoc]; rfl

private lemma finAvg_fun_coord {ι B : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]
    [Nonempty B] (k₀ : ι) (φ : B → ℝ) :
    finAvg (ι → B) (fun x ↦ φ (x k₀)) = finAvg B φ := by
  simpa only [mul_one, finAvg_const] using finAvg_fun_split k₀ φ (fun _ ↦ 1)

private lemma finAvg_fun_two_coords {ι B : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]
    [Nonempty B] {k₁ k₂ : ι} (hne : k₁ ≠ k₂) (φ₁ : B → ℝ) (φ₂ : B → ℝ) :
    finAvg (ι → B) (fun x ↦ φ₁ (x k₁) * φ₂ (x k₂)) = finAvg B φ₁ * finAvg B φ₂ := by
  have h := finAvg_fun_split k₁ φ₁ (fun (r : {k : ι // k ≠ k₁} → B) ↦ φ₂ (r ⟨k₂, hne.symm⟩))
  change finAvg (ι → B) (fun x ↦ φ₁ (x k₁) * φ₂ (x k₂)) = _ at h
  rw [h, finAvg_fun_coord (⟨k₂, hne.symm⟩ : {k : ι // k ≠ k₁}) φ₂]

private lemma finAvg_fun_splitAt_dep {ι B : Type*} [Fintype ι] [DecidableEq ι] [Fintype B]
    [Nonempty B] (k₀ : ι) (φ : B → ℝ) (ψ : (ι → B) → ℝ)
    (hψ : ∀ x y : ι → B, (∀ k ≠ k₀, x k = y k) → ψ x = ψ y) :
    finAvg (ι → B) (fun x ↦ φ (x k₀) * ψ x) = finAvg B φ * finAvg (ι → B) ψ := by
  let ψ' : ({k : ι // k ≠ k₀} → B) → ℝ := fun r ↦
    ψ (fun k ↦ if h : k = k₀ then Classical.arbitrary B else r ⟨k, h⟩)
  have hψ_eq : ∀ x : ι → B, ψ x = ψ' (fun k ↦ x k.1) := fun x ↦ hψ x _ fun _ hk ↦ by simp [hk]
  simp_rw [hψ_eq]
  have h1 := finAvg_fun_split k₀ (fun _ ↦ (1 : ℝ)) ψ'
  simp only [one_mul, finAvg_const] at h1
  rw [finAvg_fun_split k₀ φ ψ', ← h1]; simp_rw [← hψ_eq]

private lemma finAvg_sq_le_finAvg_sq {A : Type*} [Fintype A] [Nonempty A] (f : A → ℝ) :
    (finAvg A f) ^ 2 ≤ finAvg A (fun a ↦ f a ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset A) (fun _ ↦ (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hN : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  rw [finAvg, finAvg, mul_pow, inv_pow]
  refine (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq ?_; field_simp [hN.ne']

private lemma integral_uniform_eq_finAvg {α : Type*} [Fintype α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (p : PMF α)
    (hp : ∀ a, p a = ((Fintype.card α : ℝ≥0∞))⁻¹) (f : α → ℝ) :
    ∫ a, f a ∂p.toMeasure = finAvg α f := by
  rw [PMF.integral_eq_sum]
  simp only [hp, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum, finAvg]

private lemma integral_capSWStepMeasure [Fintype D] [Fintype S] {T M : ℕ} (hT : 0 < T)
    [Fintype (CapSWStepSpace M D S T)] (f : CapSWStepSpace M D S T → ℝ) :
    ∫ stepω, f stepω ∂(capSWStepMeasure T M hT D S) = finAvg (CapSWStepSpace M D S T) f := by
  classical
  refine integral_uniform_eq_finAvg (capSWStepPMF T M hT D S) (fun _ ↦ ?_) f
  simp only [capSWStepPMF, PMF.ofFintype_apply]; congr!

private lemma integral_capSWPrefixMeasure [Fintype D] [Fintype S] {T M k : ℕ} (hT : 0 < T)
    [Fintype (Fin k → CapSWStepSpace M D S T)] (f : (Fin k → CapSWStepSpace M D S T) → ℝ) :
    ∫ ω, f ω ∂(capSWPrefixMeasure T M k hT D S) =
      finAvg (Fin k → CapSWStepSpace M D S T) f := by
  classical
  refine integral_uniform_eq_finAvg (capSWPrefixPMF T M k hT D S) (fun _ ↦ ?_) f
  simp only [capSWPrefixPMF, PMF.ofFintype_apply]; congr!

/-- Exact multilinear partial derivative `\partial_j \bar f(y) = \bar f(y|_{j \leftarrow 1}) -
\bar f(y|_{j \leftarrow 0})`. -/
noncomputable def multilinearPartial [Fintype S] (f : Finset S → ℝ) (y : S → ℝ) (j : S) : ℝ := by
  classical
  exact multilinearExt f (Function.update y j 1) - multilinearExt f (Function.update y j 0)

lemma multilinearPartial_def [Fintype S] (f : Finset S → ℝ) (y : S → ℝ) (j : S) :
    multilinearPartial f y j =
      multilinearExt f (@Function.update S (fun _ ↦ ℝ) (Classical.decEq S) y j 1) -
        multilinearExt f (@Function.update S (fun _ ↦ ℝ) (Classical.decEq S) y j 0) := rfl

private lemma multilinearPartial_eq [Fintype S] [DecidableEq S] (f : Finset S → ℝ)
    (y : S → ℝ) (j : S) :
    multilinearPartial f y j =
      multilinearExt f (Function.update y j 1) - multilinearExt f (Function.update y j 0) := by
  classical
  simp only [multilinearPartial_def]; congr!

private lemma sum_fin_lt_eq {T c : ℕ} (hc : c ≤ T) :
    (∑ u : Fin T, if u.1 < c then (1 : ℝ) else 0) = (c : ℝ) := by
  rw [Finset.sum_boole, Finset.card_bij (fun u hu ↦ (⟨u.1, (Finset.mem_filter.mp hu).2⟩ : Fin c))
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun s _ ↦ ⟨Fin.castLE hc s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, s.2⟩, rfl⟩),
    Finset.card_univ, Fintype.card_fin]

private lemma sum_fin_not_lt_eq {T c : ℕ} (hc : c ≤ T) :
    (∑ u : Fin T, if ¬ u.1 < c then (1 : ℝ) else 0) = (T : ℝ) - (c : ℝ) := by
  simp_rw [show ∀ u : Fin T, (if ¬ u.1 < c then (1 : ℝ) else 0) =
      1 - if u.1 < c then (1 : ℝ) else 0 from fun _ ↦ by split_ifs <;> ring,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sum_fin_lt_eq hc]

private lemma sum_fin_Ico_eq {T c v : ℕ} (hcv : c + v ≤ T) :
    (∑ u : Fin T, if c ≤ u.1 ∧ u.1 < c + v then (1 : ℝ) else 0) = (v : ℝ) := by
  rw [Finset.sum_boole, Finset.card_bij
    (fun u hu ↦ (⟨u.1 - c, by have := (Finset.mem_filter.mp hu).2; omega⟩ : Fin v))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ ha _ hb h ↦ by
      have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
    (fun s _ ↦ ⟨⟨c + s.1, by omega⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Nat.le_add_right _ _, Nat.add_lt_add_left s.2 c⟩,
      Fin.ext (by dsimp; omega)⟩), Finset.card_univ, Fintype.card_fin]

private lemma multilinearExt_eq_sum_prod [Fintype S] [DecidableEq S]
    (f : Finset S → ℝ) (y : S → ℝ) :
    multilinearExt f y = ∑ A : Finset S, (∏ k : S, if k ∈ A then y k else 1 - y k) * f A := by
  rw [multilinearExt_eq_sum]; refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.prod_ite]; congr 2 <;> exact Finset.prod_congr (by ext k; simp) fun _ _ ↦ rfl

private lemma finAvg_sample_subset_eq [Fintype S] [DecidableEq S] {T : ℕ} (hT : 0 < T)
    (f : Finset S → ℝ) (c : S → ℕ) (hc : ∀ k, c k ≤ T) :
    finAvg (S → Fin T) (fun u ↦ f (Finset.univ.filter (fun k ↦ (u k).1 < c k))) =
      multilinearExt f (fun k ↦ (c k : ℝ) / (T : ℝ)) := by
  have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have hcard : ((Fintype.card (S → Fin T) : ℝ))⁻¹ = ∏ _k : S, ((T : ℝ)⁻¹) := by
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ← inv_pow,
      ← Finset.card_univ, ← Finset.prod_const]
  let ind : S → Fin T → Finset S → ℝ := fun k uk A ↦
    if k ∈ A then (if uk.1 < c k then 1 else 0) else (if ¬ uk.1 < c k then 1 else 0)
  have hpoint : ∀ u : S → Fin T, f (Finset.univ.filter (fun k ↦ (u k).1 < c k)) =
      ∑ A : Finset S, (∏ k : S, ind k (u k) A) * f A := fun u ↦ by
    let R := Finset.univ.filter (fun k ↦ (u k).1 < c k)
    rw [Finset.sum_eq_single R]
    · rw [Finset.prod_eq_one fun k _ ↦ by by_cases hk : (u k).1 < c k <;> simp [ind, R, hk],
        one_mul]
    · intro A _ hAR
      have hex : ∃ k : S, (k ∈ A ∧ ¬ (u k).1 < c k) ∨ (k ∉ A ∧ (u k).1 < c k) := by
        by_contra hno; push Not at hno; apply hAR; ext k
        simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hkA ↦ (hno k).1 hkA,
          fun hlt ↦ by_contra fun hkA ↦ absurd hlt (not_lt.mpr ((hno k).2 hkA))⟩
      obtain ⟨k₀, ⟨hkA, hlt⟩ | ⟨hkA, hlt⟩⟩ := hex <;>
        rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [ind, hkA, hlt]), zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ R))
  rw [finAvg]; simp_rw [hpoint]
  rw [Finset.sum_comm, Finset.mul_sum, multilinearExt_eq_sum_prod]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [← Finset.sum_mul, hcard, ← mul_assoc,
    ← Fintype.prod_sum (fun k (uk : Fin T) ↦ ind k uk A), ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun k _ ↦ ?_
  by_cases hk : k ∈ A
  · simp only [ind, hk, ↓reduceIte, sum_fin_lt_eq (hc k), div_eq_inv_mul]
  · simp only [ind, hk, ↓reduceIte, sum_fin_not_lt_eq (hc k)]
    rw [mul_sub, inv_mul_cancel₀ hT_ne, div_eq_inv_mul]

private lemma finAvg_sample_insert_erase [Fintype S] [DecidableEq S] {T : ℕ} (hT : 0 < T)
    (f : Finset S → ℝ) (c : S → ℕ) (hc : ∀ k, c k ≤ T) (j : S) :
    finAvg (S → Fin T) (fun u ↦ f (insert j (Finset.univ.filter (fun k ↦ (u k).1 < c k)))) =
      multilinearExt f (Function.update (fun k ↦ (c k : ℝ) / (T : ℝ)) j 1) ∧
    finAvg (S → Fin T) (fun u ↦ f ((Finset.univ.filter (fun k ↦ (u k).1 < c k)).erase j)) =
      multilinearExt f (Function.update (fun k ↦ (c k : ℝ) / (T : ℝ)) j 0) := by
  have hT_ne : (T : ℝ) ≠ 0 := by positivity
  let c1 := Function.update c j T; let c0 := Function.update c j 0
  have hins : ∀ u : S → Fin T, insert j (Finset.univ.filter (fun k ↦ (u k).1 < c k)) =
      Finset.univ.filter (fun k ↦ (u k).1 < c1 k) := fun u ↦ by
    ext k; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, c1]
    by_cases hkj : k = j
    · subst hkj; simp [(u k).2]
    · simp [hkj]
  have her : ∀ u : S → Fin T, (Finset.univ.filter (fun k ↦ (u k).1 < c k)).erase j =
      Finset.univ.filter (fun k ↦ (u k).1 < c0 k) := fun u ↦ by
    ext k; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, c0]
    by_cases hkj : k = j <;> simp [hkj]
  have hupd1 : (fun k ↦ (c1 k : ℝ) / (T : ℝ)) = Function.update (fun k ↦ (c k : ℝ) / (T : ℝ)) j 1 :=
    funext fun k ↦ by by_cases hkj : k = j <;> simp [c1, hkj, div_self hT_ne]
  have hupd0 : (fun k ↦ (c0 k : ℝ) / (T : ℝ)) = Function.update (fun k ↦ (c k : ℝ) / (T : ℝ)) j 0 :=
    funext fun k ↦ by by_cases hkj : k = j <;> simp [c0, hkj]
  exact ⟨by simp_rw [hins, finAvg_sample_subset_eq hT f c1 (fun k ↦ by
      by_cases hkj : k = j <;> simp [c1, hkj, hc]), hupd1],
    by simp_rw [her, finAvg_sample_subset_eq hT f c0 (fun k ↦ by
      by_cases hkj : k = j <;> simp [c0, hkj, hc]), hupd0]⟩

private lemma capSWSampleSet_eq_filter [Fintype S] {T : ℕ} (hT : 0 < T)
    {x : D → S → ℝ} {i : D} {c : S → ℕ} (hx : ∀ k, x i k = (c k : ℝ) / (T : ℝ))
    (sampleω : D → S → Fin T) :
    capSWSampleSet T x sampleω i = Finset.univ.filter (fun k ↦ (sampleω i k).1 < c k) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  ext k; rw [mem_capSWSampleSet_iff, Finset.mem_filter, hx k]
  simp only [Finset.mem_univ, true_and, div_lt_div_iff_of_pos_right hT_pos, Nat.cast_lt]

private lemma finAvg_sample_marginal_eq [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
    [MeasurableSpace Ω] {T : ℕ} (hT : 0 < T) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    {x : D → S → ℝ} (i : D) (j : S) {c : S → ℕ} (hc : ∀ k, c k ≤ T)
    (hx : ∀ k, x i k = (c k : ℝ) / (T : ℝ)) :
    finAvg (D → S → Fin T) (fun sampleω ↦
        subsetValE u ξ μ (insert j (capSWSampleSet T x sampleω i)) i -
          subsetValE u ξ μ ((capSWSampleSet T x sampleω i).erase j) i) =
      multilinearPartial (fun A ↦ subsetValE u ξ μ A i) (x i) j := by
  have : Nonempty (S → Fin T) := ⟨fun _ ↦ ⟨0, hT⟩⟩
  have h_eq : (fun sampleω : D → S → Fin T ↦
      subsetValE u ξ μ (insert j (capSWSampleSet T x sampleω i)) i -
        subsetValE u ξ μ ((capSWSampleSet T x sampleω i).erase j) i) =
      fun sampleω ↦
        subsetValE u ξ μ (insert j (Finset.univ.filter (fun k ↦ (sampleω i k).1 < c k))) i -
          subsetValE u ξ μ ((Finset.univ.filter (fun k ↦ (sampleω i k).1 < c k)).erase j) i :=
    funext fun sampleω ↦ by simp_rw [capSWSampleSet_eq_filter hT hx sampleω]
  rw [h_eq, finAvg_fun_coord i (fun y : S → Fin T ↦
      subsetValE u ξ μ (insert j (Finset.univ.filter (fun k ↦ (y k).1 < c k))) i -
        subsetValE u ξ μ ((Finset.univ.filter (fun k ↦ (y k).1 < c k)).erase j) i), finAvg_sub]
  obtain ⟨h1, h0⟩ := finAvg_sample_insert_erase hT (fun A ↦ subsetValE u ξ μ A i) c hc j
  rw [h1, h0, ← multilinearPartial_eq, show (fun k ↦ (c k : ℝ) / (T : ℝ)) = x i from
    funext fun k ↦ (hx k).symm]

/-- Exact unbiasedness of each Monte Carlo marginal estimator `capSWMarginalEst` at grid iterates
`x i k = c k / T`. -/
theorem capSWMarginalEst_unbiased [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {T M : ℕ} (hT : 0 < T) (hM : 0 < M) (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω)
    {x : D → S → ℝ} (i : D) (j : S) {c : S → ℕ} (hc : ∀ k, c k ≤ T)
    (hx : ∀ k, x i k = (c k : ℝ) / (T : ℝ)) :
    ∫ stepω, capSWMarginalEst T M u ξ μ x stepω i j ∂(capSWStepMeasure T M hT D S) =
      multilinearPartial (fun A ↦ subsetValE u ξ μ A i) (x i) j := by
  classical
  rw [integral_capSWStepMeasure]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have : Nonempty (D → S → Fin T) := ⟨fun _ _ ↦ ⟨0, hT⟩⟩
  simp_rw [capSWMarginalEst_eq_sum]; rw [finAvg_const_mul, finAvg_sum]
  have hterm : ∀ m : Fin M,
      finAvg (CapSWStepSpace M D S T) (fun stepω ↦
        subsetValE u ξ μ (insert j (capSWSampleSet T x (stepω m) i)) i -
          subsetValE u ξ μ ((capSWSampleSet T x (stepω m) i).erase j) i) =
      multilinearPartial (fun A ↦ subsetValE u ξ μ A i) (x i) j := fun m ↦ by
    rw [finAvg_fun_coord m (fun sampleω ↦
        subsetValE u ξ μ (insert j (capSWSampleSet T x sampleω i)) i -
          subsetValE u ξ μ ((capSWSampleSet T x sampleω i).erase j) i)]
    exact finAvg_sample_marginal_eq hT u ξ μ i j hc hx
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, one_div, inv_mul_cancel₀ hM_ne, one_mul]

private lemma objE_nonneg [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (x : D → S → ℝ) :
    0 ≤ objE u ξ μ x := by
  rw [objE_def]; exact Finset.sum_nonneg fun i _ ↦ by
    rw [valE_eq_subsetValE, subsetValE_def]
    exact integral_nonneg fun ω ↦ subsetMaxUtil_nonneg _ _ _ _ _

private lemma subsetValE_marginal_bounds [Fintype D] [Fintype S] [DecidableEq S]
    [MeasurableSpace Ω] {θ : ℕ} (hθ : 1 ≤ θ) {u : D → S → ℝ} {ξ : D → S → Ω → ℝ}
    {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star)
    (i : D) (j : S) (R : Finset S) :
    0 ≤ subsetValE u ξ μ (insert j R) i - subsetValE u ξ μ (R.erase j) i ∧
      subsetValE u ξ μ (insert j R) i - subsetValE u ξ μ (R.erase j) i ≤ objE u ξ μ x_star := by
  classical
  have hmono := monotone_subsetValE (u := u) (hLaw i)
    ((Finset.erase_subset j R).trans (Finset.subset_insert j R))
  refine ⟨sub_nonneg.mpr hmono, ?_⟩
  have hsub := (isSubmodular_subsetValE (u := u) (hLaw i)).apply {j} (R.erase j)
  rw [show ({j} ⊔ R.erase j : Finset S) = insert j R from by
    ext k; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, Finset.mem_insert]
    tauto, show ({j} ⊓ R.erase j : Finset S) = ∅ from by ext k; simp,
    subsetValE_empty, add_zero] at hsub
  have hle_sing : subsetValE u ξ μ (insert j R) i - subsetValE u ξ μ (R.erase j) i ≤
      subsetValE u ξ μ {j} i := by linarith
  let e : D → S → ℝ := fun i' j' ↦ if i' = i ∧ j' = j then 1 else 0
  have he_feas : IsFeasibleRec θ e := by
    refine ⟨fun i' j' ↦ by dsimp only [e]; split_ifs <;> simp, fun i' ↦ ?_, fun j' ↦ ?_⟩
    · dsimp only [e]; by_cases hi : i' = i
      · subst hi; simp [show (1 : ℝ) ≤ (θ : ℝ) by exact_mod_cast hθ]
      · simp [hi]
    · dsimp only [e]; by_cases hj : j' = j <;> simp [hj]
  have he_obj : objE u ξ μ e = subsetValE u ξ μ {j} i := by
    rw [objE_def, Finset.sum_eq_single i]
    · rw [valE_eq_subsetValE]; congr 1; ext k; simp [e, mem_activeSupSet_iff]
    · intro i' _ hi'; rw [valE_eq_subsetValE, show activeSupSet e i' = ∅ from by
        ext k; simp [e, hi', mem_activeSupSet_iff], subsetValE_empty]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  exact hle_sing.trans (he_obj ▸ hx_star.2 e he_feas)

private lemma finAvg_emp_mean_l1_le {α : Type*} [Fintype α] [Nonempty α]
    {M : ℕ} (hM : 0 < M) (Y : α → ℝ) {g_bar opt : ℝ}
    (hmean : finAvg α Y = g_bar) (hY : ∀ a, 0 ≤ Y a ∧ Y a ≤ opt) :
    finAvg (Fin M → α) (fun s ↦ |(1 / (M : ℝ)) * ∑ m : Fin M, Y (s m) - g_bar|) ≤
      opt / Real.sqrt (M : ℝ) := by
  let Z : α → ℝ := fun a ↦ Y a - g_bar
  have hg_nn : 0 ≤ g_bar := hmean ▸ finAvg_nonneg fun a ↦ (hY a).1
  have hg_le : g_bar ≤ opt :=
    hmean ▸ (finAvg_le_finAvg fun a ↦ (hY a).2).trans_eq (finAvg_const _)
  have hopt_nn : 0 ≤ opt := hg_nn.trans hg_le
  have hZ_mean : finAvg α Z = 0 := by simp [Z, finAvg_sub, hmean, finAvg_const]
  have hZ_sq : ∀ a, Z a ^ 2 ≤ opt ^ 2 := fun a ↦ by
    rw [sq_le_sq, abs_of_nonneg hopt_nn, abs_le]; dsimp only [Z]
    exact ⟨by linarith [(hY a).1, hg_le], by linarith [(hY a).2, hg_nn]⟩
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  let d : (Fin M → α) → ℝ := fun s ↦ (1 / (M : ℝ)) * ∑ m : Fin M, Y (s m) - g_bar
  have hsq : ∀ s, d s ^ 2 =
      (1 / (M : ℝ) ^ 2) * ∑ m₁ : Fin M, ∑ m₂ : Fin M, Z (s m₁) * Z (s m₂) := fun s ↦ by
    have hdiff : d s = (1 / (M : ℝ)) * ∑ m : Fin M, Z (s m) := by
      simp only [d, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; field_simp [hM_ne]
    rw [hdiff, mul_pow]; congr 1
    · ring
    · rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hvar : finAvg (Fin M → α) (fun s ↦ d s ^ 2) ≤ opt ^ 2 / (M : ℝ) := by
    simp_rw [hsq]; rw [finAvg_const_mul, finAvg_sum]; simp_rw [finAvg_sum]
    have hcross : ∀ m₁ m₂ : Fin M,
        finAvg (Fin M → α) (fun s ↦ Z (s m₁) * Z (s m₂)) ≤ if m₁ = m₂ then opt ^ 2 else 0 :=
      fun m₁ m₂ ↦ by
        by_cases hm : m₁ = m₂
        · subst hm; simp only [↓reduceIte]; simp_rw [← sq]
          exact (finAvg_le_finAvg fun (s : Fin M → α) ↦ hZ_sq (s m₁)).trans_eq (finAvg_const _)
        · simp only [hm, ↓reduceIte]; rw [finAvg_fun_two_coords hm Z Z, hZ_mean, mul_zero]
    calc (1 / (M : ℝ) ^ 2) * ∑ m₁, ∑ m₂, finAvg (Fin M → α) (fun s ↦ Z (s m₁) * Z (s m₂))
        ≤ (1 / (M : ℝ) ^ 2) * ((M : ℝ) * opt ^ 2) := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ hcross m₁ m₂).trans_eq
              (by simp)) (by positivity)
      _ = opt ^ 2 / (M : ℝ) := by field_simp [hM_ne]
  have hcs : (finAvg (Fin M → α) (fun s ↦ |d s|)) ^ 2 ≤ finAvg (Fin M → α) (fun s ↦ d s ^ 2) := by
    simpa only [sq_abs] using finAvg_sq_le_finAvg_sq (fun s ↦ |d s|)
  exact le_of_sq_le_sq (by rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg M)]; exact hcs.trans hvar)
    (div_nonneg hopt_nn (Real.sqrt_nonneg _))

/-- `L^1` concentration bound for the `M`-sample Monte Carlo marginal estimator:
`𝔼[|\hat g_{ij} - \partial_{ij} \bar f(x)|] ≤ OPT / √M`. -/
theorem capSWMarginalEst_l1_error [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {T M θ : ℕ} (hT : 0 < T) (hM : 0 < M) (hθ : 1 ≤ θ)
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star)
    {x : D → S → ℝ} (i : D) (j : S) {c : S → ℕ} (hc : ∀ k, c k ≤ T)
    (hx : ∀ k, x i k = (c k : ℝ) / (T : ℝ)) :
    ∫ stepω, |capSWMarginalEst T M u ξ μ x stepω i j -
        multilinearPartial (fun A ↦ subsetValE u ξ μ A i) (x i) j|
        ∂(capSWStepMeasure T M hT D S) ≤
      objE u ξ μ x_star / Real.sqrt (M : ℝ) := by
  classical
  rw [integral_capSWStepMeasure]
  have : Nonempty (D → S → Fin T) := ⟨fun _ _ ↦ ⟨0, hT⟩⟩
  let Y : (D → S → Fin T) → ℝ := fun sampleω ↦
    subsetValE u ξ μ (insert j (capSWSampleSet T x sampleω i)) i -
      subsetValE u ξ μ ((capSWSampleSet T x sampleω i).erase j) i
  simpa only [capSWMarginalEst_eq_sum] using finAvg_emp_mean_l1_le hM Y
    (finAvg_sample_marginal_eq hT u ξ μ i j hc hx)
    fun sampleω ↦ subsetValE_marginal_bounds hθ hLaw hx_star i j _

end GradientConcentration

/-! ### Polymatroid gradient bound, discretization step progress, and Proposition 6 -/

section Proposition6

variable {D S Ω : Type*}

private lemma sum_finset_split_one [Fintype S] [DecidableEq S] (j : S) (H : Finset S → ℝ) :
    ∑ A : Finset S, H A =
      ∑ R ∈ Finset.univ.filter (fun R : Finset S ↦ j ∉ R), (H R + H (insert j R)) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun A : Finset S ↦ j ∉ A)]
  have h2 : ∑ A ∈ Finset.univ.filter (fun A : Finset S ↦ ¬ j ∉ A), H A =
      ∑ R ∈ Finset.univ.filter (fun R : Finset S ↦ j ∉ R), H (insert j R) :=
    (Finset.sum_bij (fun R _ ↦ insert j R) (fun _ _ ↦ by simp)
      (fun _ h1 _ h2 heq ↦ by
        simpa [Finset.erase_insert (Finset.mem_filter.mp h1).2,
          Finset.erase_insert (Finset.mem_filter.mp h2).2] using congrArg (Finset.erase · j) heq)
      (fun A hA ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, not_not, true_and] at hA
        exact ⟨A.erase j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase _ _⟩,
          Finset.insert_erase hA⟩) (fun _ _ ↦ rfl)).symm
  rw [h2, Finset.sum_add_distrib]

private lemma multilinearPartial_eq_sum_marginal [Fintype S] [DecidableEq S]
    (f : Finset S → ℝ) (y : S → ℝ) (j : S) :
    multilinearPartial f y j =
      ∑ A : Finset S,
        (∏ k : S, if k ∈ A then y k else 1 - y k) * (f (insert j A) - f (A.erase j)) := by
  let w : (S → ℝ) → Finset S → ℝ := fun z A ↦ ∏ k : S, if k ∈ A then z k else 1 - z k
  let wRest : Finset S → ℝ := fun R ↦ ∏ k ∈ Finset.univ.erase j, if k ∈ R then y k else 1 - y k
  have hw_R : ∀ (z : S → ℝ) (R : Finset S), j ∉ R →
      w z R = (1 - z j) * ∏ k ∈ Finset.univ.erase j, if k ∈ R then z k else 1 - z k :=
    fun z R hjR ↦ by
      dsimp only [w]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]; simp [hjR]
  have hw_ins : ∀ (z : S → ℝ) (R : Finset S),
      w z (insert j R) = z j * ∏ k ∈ Finset.univ.erase j, if k ∈ R then z k else 1 - z k :=
    fun z R ↦ by
      dsimp only [w]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1; · simp
      · exact Finset.prod_congr rfl fun k hk ↦ by simp [(Finset.mem_erase.mp hk).1]
  have hext_upd : ∀ b : ℝ, multilinearExt f (Function.update y j b) =
      ∑ R ∈ Finset.univ.filter (fun R : Finset S ↦ j ∉ R),
        ((1 - b) * wRest R * f R + b * wRest R * f (insert j R)) := fun b ↦ by
    rw [multilinearExt_eq_sum_prod, sum_finset_split_one j]
    refine Finset.sum_congr rfl fun R hR ↦ ?_
    have hjR : j ∉ R := (Finset.mem_filter.mp hR).2
    have hru : (∏ k ∈ Finset.univ.erase j,
        if k ∈ R then Function.update y j b k else 1 - Function.update y j b k) = wRest R :=
      Finset.prod_congr rfl fun k hk ↦ by simp [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    change w (Function.update y j b) R * f R +
        w (Function.update y j b) (insert j R) * f (insert j R) = _
    rw [hw_R _ R hjR, hw_ins _ R, hru, Function.update_self]
  rw [multilinearPartial_eq, hext_upd 1, hext_upd 0, ← Finset.sum_sub_distrib,
    sum_finset_split_one j]
  refine Finset.sum_congr rfl fun R hR ↦ ?_
  have hjR : j ∉ R := (Finset.mem_filter.mp hR).2
  change ((1 - 1) * wRest R * f R + 1 * wRest R * f (insert j R)) -
      ((1 - 0) * wRest R * f R + 0 * wRest R * f (insert j R)) =
    w y R * (f (insert j R) - f (R.erase j)) +
      w y (insert j R) * (f (insert j (insert j R)) - f ((insert j R).erase j))
  rw [Finset.erase_eq_of_notMem hjR, Finset.insert_idem, Finset.erase_insert hjR,
    hw_R y R hjR, hw_ins y R]
  change _ = (1 - y j) * wRest R * (f (insert j R) - f R) +
    y j * wRest R * (f (insert j R) - f R); ring

private lemma multilinearExt_sub_le_sum_partial [Fintype S] [DecidableEq S]
    {f : Finset S → ℝ} (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f)
    {y : S → ℝ} (hy : ∀ k, 0 ≤ y k ∧ y k ≤ 1) (T_star : Finset S) :
    f T_star - multilinearExt f y ≤ ∑ j ∈ T_star, multilinearPartial f y j := by
  let w : Finset S → ℝ := fun A ↦ ∏ k : S, if k ∈ A then y k else 1 - y k
  have hw_nonneg : ∀ A, 0 ≤ w A := fun A ↦ Finset.prod_nonneg fun k _ ↦ by
    split_ifs <;> [exact (hy k).1; exact sub_nonneg.mpr (hy k).2]
  have hw_sum : ∑ A : Finset S, w A = 1 := by
    rw [← show (∏ k : S, (y k + (1 - y k))) = 1 from by simp, Fintype.prod_add]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [w, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.compl_eq_univ_sdiff]
    congr 1; exact Finset.prod_congr (by ext k; simp) fun _ _ ↦ rfl
  have hpoint : ∀ A : Finset S,
      f T_star - f A ≤ ∑ j ∈ T_star, (f (insert j A) - f (A.erase j)) := fun A ↦ by
    have h1 := sub_le_sub_right (hf_mono (Finset.subset_union_left : T_star ⊆ T_star ∪ A)) (f A)
    have h2 : f (T_star ∪ A) - f A ≤ ∑ j ∈ T_star, (f (insert j A) - f A) := by
      simpa only [contractSetFn_def, Finset.singleton_union] using
        submodular_le_sum_singleton (contractSetFn_empty_right f A) (hf_sub.contractSetFn A) T_star
    have h3 : ∑ j ∈ T_star, (f (insert j A) - f A) ≤
        ∑ j ∈ T_star, (f (insert j A) - f (A.erase j)) :=
      Finset.sum_le_sum fun j _ ↦ sub_le_sub_left (hf_mono (Finset.erase_subset j A)) _
    exact h1.trans (h2.trans h3)
  calc f T_star - multilinearExt f y
      = (∑ A, w A) * f T_star - ∑ A, w A * f A := by
          rw [hw_sum, one_mul, multilinearExt_eq_sum_prod]
    _ = ∑ A, w A * (f T_star - f A) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ A, w A * ∑ j ∈ T_star, (f (insert j A) - f (A.erase j)) :=
          Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (hpoint A) (hw_nonneg A)
    _ = ∑ j ∈ T_star, ∑ A, w A * (f (insert j A) - f (A.erase j)) := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ = ∑ j ∈ T_star, multilinearPartial f y j :=
          Finset.sum_congr rfl fun j _ ↦ (multilinearPartial_eq_sum_marginal f y j).symm

/-- Polymatroid gradient lower bound (`Step 2`): for any `x ∈ [0, 1]^{D × S}` and binary
`x_star ∈ IsFeasibleRec θ`,
`objE u ξ μ x_star - multilinearObj u ξ μ x ≤ ∑ i j, grad_{ij}(x) * x_star_{ij}`. -/
theorem objE_sub_multilinearObj_le_gradient [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x : D → S → ℝ} (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1)
    {x_star : D → S → ℝ} (hx_star : IsFeasibleRec θ x_star) :
    objE u ξ μ x_star - multilinearObj u ξ μ x ≤
      ∑ i : D, ∑ j : S,
        multilinearPartial (fun A ↦ subsetValE u ξ μ A i) (x i) j * x_star i j := by
  classical
  rw [objE_def, multilinearObj_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [valE_eq_subsetValE]
  refine (multilinearExt_sub_le_sum_partial (monotone_subsetValE (u := u) (hLaw i))
    (isSubmodular_subsetValE (u := u) (hLaw i)) (hx i) (activeSupSet x_star i)).trans_eq ?_
  rw [← Finset.sum_subset (Finset.subset_univ (activeSupSet x_star i))]
  · exact Finset.sum_congr rfl fun j hj ↦ by rw [mem_activeSupSet_iff.mp hj, mul_one]
  · intro j _ hj; rcases hx_star.1 i j with h0 | h1
    · rw [h0, mul_zero]
    · exact False.elim (hj (mem_activeSupSet_iff.mpr h1))

private lemma sum_offdiag_ite_mem_eq [Fintype S] [DecidableEq S] (B : Finset S) :
    (∑ j : S, ∑ k ∈ Finset.univ.erase j,
        (if j ∈ B then (1 : ℝ) else 0) * (if k ∈ B then (1 : ℝ) else 0)) =
      (B.card : ℝ) * ((B.card : ℝ) - 1) := by
  simp_rw [ite_mul, one_mul, zero_mul]
  calc ∑ j : S, ∑ k ∈ Finset.univ.erase j, (if j ∈ B then if k ∈ B then (1 : ℝ) else 0 else 0)
      = ∑ j ∈ B, ∑ k ∈ Finset.univ.erase j, (if k ∈ B then (1 : ℝ) else 0) := by
        rw [← Finset.sum_subset (Finset.subset_univ B)]
        · exact Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hj]
        · intro j _ hj; simp [hj]
    _ = ∑ j ∈ B, ((B.erase j).card : ℝ) := Finset.sum_congr rfl fun j _ ↦ by
        rw [Finset.sum_boole, show (Finset.univ.erase j).filter (· ∈ B) = B.erase j from by
          ext k; simp [Finset.mem_erase, and_comm]]
    _ = ∑ _j ∈ B, ((B.card : ℝ) - 1) := Finset.sum_congr rfl fun j hj ↦ by
        rw [Finset.card_erase_of_mem hj, Nat.cast_sub (Finset.card_pos.mpr ⟨j, hj⟩), Nat.cast_one]
    _ = (B.card : ℝ) * ((B.card : ℝ) - 1) := by rw [Finset.sum_const, nsmul_eq_mul]

private lemma single_step_coupling_ineq [Fintype S] [DecidableEq S] {T : ℕ} (hT : 0 < T)
    (f : Finset S → ℝ) (hf_mono : Monotone f) {opt : ℝ}
    (hbound : ∀ A j, f (insert j A) - f (A.erase j) ≤ opt) (hopt_nn : 0 ≤ opt)
    (c v_nat : S → ℕ) (hcv : ∀ k, c k + v_nat k ≤ T)
    (vsum : ℝ) (hv_sum : (∑ k : S, (v_nat k : ℝ)) ≤ vsum) :
    multilinearExt f (fun k ↦ (c k : ℝ) / (T : ℝ) + (1 / (T : ℝ)) * (v_nat k : ℝ)) -
        multilinearExt f (fun k ↦ (c k : ℝ) / (T : ℝ)) ≥
      (1 / (T : ℝ)) *
          ∑ j : S, multilinearPartial f (fun k ↦ (c k : ℝ) / (T : ℝ)) j * (v_nat j : ℝ) -
        (vsum ^ 2 / (T : ℝ) ^ 2) * opt := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hc_le : ∀ k, c k ≤ T := fun k ↦ Nat.le_trans (Nat.le_add_right _ _) (hcv k)
  let A_set : (S → Fin T) → Finset S := fun u ↦ Finset.univ.filter (fun k ↦ (u k).1 < c k)
  let B_set : (S → Fin T) → Finset S :=
    fun u ↦ Finset.univ.filter (fun k ↦ c k ≤ (u k).1 ∧ (u k).1 < c k + v_nat k)
  let I_ind : S → (S → Fin T) → ℝ :=
    fun j u ↦ if c j ≤ (u j).1 ∧ (u j).1 < c j + v_nat j then 1 else 0
  have hAB_union : ∀ u : S → Fin T,
      A_set u ∪ B_set u = Finset.univ.filter (fun k ↦ (u k).1 < c k + v_nat k) := fun u ↦ by
    ext k; simp only [A_set, B_set, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hI_mem : ∀ u k, I_ind k u = if k ∈ B_set u then 1 else 0 := fun u k ↦ by simp [I_ind, B_set]
  have hpoint : ∀ u : S → Fin T,
      (∑ j ∈ B_set u, (f (insert j (A_set u)) - f ((A_set u).erase j))) -
        (∑ j : S, ∑ k ∈ Finset.univ.erase j, I_ind j u * I_ind k u) * opt ≤
      f (A_set u ∪ B_set u) - f (A_set u) := fun u ↦ by
    by_cases hB2 : 2 ≤ (B_set u).card
    · have hmono_diff : 0 ≤ f (A_set u ∪ B_set u) - f (A_set u) :=
        sub_nonneg.mpr (hf_mono Finset.subset_union_left)
      have hsum_bd : ∑ j ∈ B_set u, (f (insert j (A_set u)) - f ((A_set u).erase j)) ≤
          ((B_set u).card : ℝ) * opt :=
        (Finset.sum_le_sum fun j _ ↦ hbound (A_set u) j).trans_eq (by simp)
      have hcard_le : ((B_set u).card : ℝ) ≤
          ∑ j : S, ∑ k ∈ Finset.univ.erase j, I_ind j u * I_ind k u := by
        simp_rw [hI_mem u, sum_offdiag_ite_mem_eq]
        nlinarith [show (2 : ℝ) ≤ (B_set u).card from by exact_mod_cast hB2]
      nlinarith
    · have hind_nn : 0 ≤ ∑ j : S, ∑ k ∈ Finset.univ.erase j, I_ind j u * I_ind k u :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by
          dsimp only [I_ind]; split_ifs <;> norm_num
      have hexact : ∑ j ∈ B_set u, (f (insert j (A_set u)) - f ((A_set u).erase j)) =
          f (A_set u ∪ B_set u) - f (A_set u) := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : (B_set u).card ≤ 1) with h0 | h1
        · rw [Finset.card_eq_zero.mp h0]; simp
        · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1; rw [hj₀, Finset.sum_singleton]
          have hj₀_notA : j₀ ∉ A_set u := by
            have hm : j₀ ∈ B_set u := by rw [hj₀]; exact Finset.mem_singleton_self j₀
            simp only [A_set, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            exact (Finset.mem_filter.mp hm).2.1
          rw [Finset.erase_eq_of_notMem hj₀_notA, Finset.union_singleton]
      rw [hexact]; nlinarith
  have hLHS1 : finAvg (S → Fin T) (fun u ↦ f (A_set u ∪ B_set u)) =
      multilinearExt f (fun k ↦ (c k : ℝ) / (T : ℝ) + (1 / (T : ℝ)) * (v_nat k : ℝ)) := by
    simp_rw [hAB_union]; rw [finAvg_sample_subset_eq hT f (fun k ↦ c k + v_nat k) hcv]
    congr 1; ext k; push_cast; ring
  have hLHS2 : finAvg (S → Fin T) (fun u ↦ f (A_set u)) =
      multilinearExt f (fun k ↦ (c k : ℝ) / (T : ℝ)) := finAvg_sample_subset_eq hT f c hc_le
  have hRHS1 :
      finAvg (S → Fin T) (fun u ↦ ∑ j ∈ B_set u, (f (insert j (A_set u)) - f ((A_set u).erase j))) =
        (1 / (T : ℝ)) *
          ∑ j : S, multilinearPartial f (fun k ↦ (c k : ℝ) / (T : ℝ)) j * (v_nat j : ℝ) := by
    have hrew : ∀ u : S → Fin T,
        (∑ j ∈ B_set u, (f (insert j (A_set u)) - f ((A_set u).erase j))) =
          ∑ j : S, I_ind j u * (f (insert j (A_set u)) - f ((A_set u).erase j)) := fun u ↦ by
      rw [← Finset.sum_subset (Finset.subset_univ (B_set u))]
      · exact Finset.sum_congr rfl fun j hj ↦ by simp [hI_mem u j, hj]
      · intro j _ hj; simp [hI_mem u j, hj]
    simp_rw [hrew]; rw [finAvg_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    have hsplit_j := finAvg_fun_splitAt_dep j
      (fun uj : Fin T ↦ if c j ≤ uj.1 ∧ uj.1 < c j + v_nat j then 1 else 0)
      (fun u ↦ f (insert j (A_set u)) - f ((A_set u).erase j)) fun u₁ u₂ hu ↦ by
        rw [show insert j (A_set u₁) = insert j (A_set u₂) from by
            ext k; by_cases hkj : k = j <;> simp [A_set, hkj, hu],
          show (A_set u₁).erase j = (A_set u₂).erase j from by
            ext k; by_cases hkj : k = j <;> simp [A_set, hkj, hu]]
    have hprob_j : finAvg (Fin T)
        (fun uj : Fin T ↦ if c j ≤ uj.1 ∧ uj.1 < c j + v_nat j then 1 else 0) =
        (v_nat j : ℝ) / (T : ℝ) := by rw [finAvg, Fintype.card_fin, sum_fin_Ico_eq (hcv j)]; ring
    obtain ⟨h1, h0⟩ := finAvg_sample_insert_erase hT f c hc_le j
    rw [hsplit_j, hprob_j, finAvg_sub, h1, h0, ← multilinearPartial_eq]; ring
  have hRHS2 :
      finAvg (S → Fin T) (fun u ↦ ∑ j : S, ∑ k ∈ Finset.univ.erase j, I_ind j u * I_ind k u) ≤
        vsum ^ 2 / (T : ℝ) ^ 2 := by
    rw [finAvg_sum]; simp_rw [finAvg_sum]
    have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
    have hterm : ∀ j : S, ∀ k ∈ Finset.univ.erase j,
        finAvg (S → Fin T) (fun u ↦ I_ind j u * I_ind k u) =
          ((v_nat j : ℝ) / (T : ℝ)) * ((v_nat k : ℝ) / (T : ℝ)) := fun j k hk ↦ by
      rw [finAvg_fun_two_coords (Finset.mem_erase.mp hk).1.symm
        (fun uj : Fin T ↦ if c j ≤ uj.1 ∧ uj.1 < c j + v_nat j then 1 else 0)
        (fun uk : Fin T ↦ if c k ≤ uk.1 ∧ uk.1 < c k + v_nat k then 1 else 0)]
      simp only [finAvg, Fintype.card_fin, sum_fin_Ico_eq (hcv j), sum_fin_Ico_eq (hcv k)]; ring
    rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k hk ↦ hterm j k hk]
    calc ∑ j : S, ∑ k ∈ Finset.univ.erase j, ((v_nat j : ℝ) / (T : ℝ)) * ((v_nat k : ℝ) / (T : ℝ))
        ≤ ∑ j : S, ∑ k : S, ((v_nat j : ℝ) / (T : ℝ)) * ((v_nat k : ℝ) / (T : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.erase_subset j Finset.univ) fun _ _ _ ↦ by positivity
      _ = ((∑ j : S, (v_nat j : ℝ)) / (T : ℝ)) ^ 2 := by
          rw [Finset.sum_div, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ ≤ (vsum / (T : ℝ)) ^ 2 := pow_le_pow_left₀
          (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) hT_pos.le)
          (div_le_div_of_nonneg_right hv_sum hT_pos.le) 2
      _ = vsum ^ 2 / (T : ℝ) ^ 2 := by rw [div_pow]
  have havg := finAvg_le_finAvg hpoint
  rw [finAvg_sub, finAvg_sub, hLHS1, hLHS2, hRHS1] at havg
  simp_rw [mul_comm _ opt] at havg; rw [finAvg_const_mul] at havg
  have hmul := mul_le_mul_of_nonneg_right hRHS2 hopt_nn; linarith

/-- **Discrete step-size progress (`Step 2`)**: advancing from a grid point `x = c / T` (`c < T`)
along a binary feasible direction `v ∈ IsFeasibleRec θ` increases `multilinearObj` by at least
`(1 / T) * ∑ i j, grad_{ij}(x) * v_{ij} - (|D| * θ^2 / T^2) * OPT`. -/
theorem multilinearObj_step_progress [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {T θ : ℕ} (hT : 0 < T) (hθ : 1 ≤ θ)
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star)
    {x : D → S → ℝ} {c : D → S → ℕ} (hc : ∀ i j, c i j < T)
    (hx : ∀ i j, x i j = (c i j : ℝ) / (T : ℝ))
    {v : D → S → ℝ} (hv : IsFeasibleRec θ v) :
    (1 / (T : ℝ)) * (∑ i : D, ∑ j : S,
        multilinearPartial (fun A ↦ subsetValE u ξ μ A i) (x i) j * v i j) -
      ((Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / (T : ℝ) ^ 2) * objE u ξ μ x_star ≤
      multilinearObj u ξ μ (fun i j ↦ x i j + (1 / (T : ℝ)) * v i j) -
        multilinearObj u ξ μ x := by
  classical
  let v_nat : D → S → ℕ := fun i j ↦ if v i j = 1 then 1 else 0
  have hv_eq : ∀ i j, v i j = (v_nat i j : ℝ) := fun i j ↦ by
    rcases hv.1 i j with h | h <;> simp [v_nat, h]
  have hrow : ∀ i : D,
      (1 / (T : ℝ)) * ∑ j : S,
          multilinearPartial (fun A ↦ subsetValE u ξ μ A i) (x i) j * v i j -
        ((θ : ℝ) ^ 2 / (T : ℝ) ^ 2) * objE u ξ μ x_star ≤
      multilinearExt (fun A ↦ subsetValE u ξ μ A i) (fun j ↦ x i j + (1 / (T : ℝ)) * v i j) -
        multilinearExt (fun A ↦ subsetValE u ξ μ A i) (x i) := fun i ↦ by
    have hv1 : ∀ k : S, v_nat i k ≤ 1 := fun k ↦ by dsimp only [v_nat]; split_ifs <;> omega
    have hcoup := single_step_coupling_ineq hT (fun A ↦ subsetValE u ξ μ A i)
      (monotone_subsetValE (u := u) (hLaw i))
      (fun A j ↦ (subsetValE_marginal_bounds hθ hLaw hx_star i j A).2)
      (objE_nonneg u ξ μ x_star) (c i) (v_nat i)
      (fun k ↦ by have := hc i k; have := hv1 k; omega) (θ : ℝ)
      (by simp_rw [← hv_eq i]; exact hv.2.1 i)
    rw [show (fun k ↦ (c i k : ℝ) / (T : ℝ)) = x i from funext fun k ↦ (hx i k).symm,
      show (fun k ↦ (c i k : ℝ) / (T : ℝ) + (1 / (T : ℝ)) * (v_nat i k : ℝ)) =
        fun k ↦ x i k + (1 / (T : ℝ)) * v i k from
        funext fun k ↦ by rw [← hx i k, ← hv_eq i k]] at hcoup
    simp_rw [← hv_eq i] at hcoup; exact hcoup
  rw [multilinearObj_def, multilinearObj_def]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum
  exact hsum.trans_eq' (by ring)

private lemma capSWTraj_one_step_gap [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {T M θ : ℕ} (hT : 0 < T) (hM : 0 < M) (hθ : 1 ≤ θ)
    [Fintype (CapSWStepSpace M D S T)]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star)
    {k : ℕ} (hk : k + 1 ≤ T) (ω' : Fin k → CapSWStepSpace M D S T) :
    objE u ξ μ x_star - finAvg (CapSWStepSpace M D S T) (fun s ↦
        multilinearObj u ξ μ (capSWStep T M θ u ξ μ (capSWTraj T M θ u ξ μ k ω') s)) ≤
      (1 - 1 / (T : ℝ)) * (objE u ξ μ x_star - multilinearObj u ξ μ (capSWTraj T M θ u ξ μ k ω')) +
        (1 / (T : ℝ)) * (((Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / (T : ℝ) +
          (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / Real.sqrt (M : ℝ)) *
          objE u ξ μ x_star) := by
  classical
  have : Nonempty (CapSWStepSpace M D S T) := ⟨fun _ _ _ ↦ ⟨0, hT⟩⟩
  let opt := objE u ξ μ x_star; let x := capSWTraj T M θ u ξ μ k ω'
  have hx_feas : IsFeasibleFrac θ x := capSWTraj_isFeasibleFrac u ξ μ (Nat.le_of_succ_le hk) ω'
  choose c hc_le hc_eq using fun i j ↦ capSWTraj_grid u ξ μ k ω' i j
  have hc_lt : ∀ i j, c i j < T := fun i j ↦ Nat.lt_of_le_of_lt (hc_le i j) hk
  let g : D → S → ℝ := fun i j ↦ multilinearPartial (fun A ↦ subsetValE u ξ μ A i) (x i) j
  have hpoint : ∀ s : CapSWStepSpace M D S T,
      multilinearObj u ξ μ (capSWStep T M θ u ξ μ x s) - multilinearObj u ξ μ x ≥
        (1 / (T : ℝ)) * (opt - multilinearObj u ξ μ x) -
          (1 / (T : ℝ)) * ∑ i : D, ∑ j : S, |capSWMarginalEst T M u ξ μ x s i j - g i j| -
          ((Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / (T : ℝ) ^ 2) * opt := fun s ↦ by
    let g_hat := capSWMarginalEst T M u ξ μ x s; let v := capSWLinearOracle θ g_hat
    have hv_rec : IsFeasibleRec θ v := capSWLinearOracle_isFeasibleRec θ g_hat
    have hprog := multilinearObj_step_progress hT hθ hLaw hx_star hc_lt hc_eq hv_rec
    have hopt_v := capSWLinearOracle_isOptimalFrac θ g_hat hx_star.1.to_isFeasibleFrac
    have hdiff_vx : ∑ i : D, ∑ j : S, g i j * x_star i j - ∑ i : D, ∑ j : S, g i j * v i j ≤
        ∑ i : D, ∑ j : S, |g_hat i j - g i j| := by
      have hid : ∑ i : D, ∑ j : S, (g i j - g_hat i j) * (x_star i j - v i j) =
          (∑ i : D, ∑ j : S, g i j * x_star i j - ∑ i : D, ∑ j : S, g i j * v i j) +
            (∑ i : D, ∑ j : S, g_hat i j * v i j - ∑ i : D, ∑ j : S, g_hat i j * x_star i j) := by
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have h1 : ∑ i : D, ∑ j : S, g i j * x_star i j - ∑ i : D, ∑ j : S, g i j * v i j ≤
          ∑ i : D, ∑ j : S, (g i j - g_hat i j) * (x_star i j - v i j) := by linarith
      refine h1.trans (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
      have hxv : |x_star i j - v i j| ≤ 1 := abs_le.mpr ⟨by
        linarith [hx_star.1.nonneg i j, hv_rec.le_one i j],
        by linarith [hx_star.1.le_one i j, hv_rec.nonneg i j]⟩
      exact (le_abs_self _).trans (by
        rw [abs_mul, abs_sub_comm (g i j)]
        exact mul_le_of_le_one_right (abs_nonneg _) hxv)
    have hgrad := objE_sub_multilinearObj_le_gradient (u := u) hLaw hx_feas.1 hx_star.1
    have hmul := mul_le_mul_of_nonneg_left (show (opt - multilinearObj u ξ μ x) -
        ∑ i : D, ∑ j : S, |g_hat i j - g i j| ≤ ∑ i : D, ∑ j : S, g i j * v i j by linarith)
      (by positivity : 0 ≤ 1 / (T : ℝ))
    change multilinearObj u ξ μ (capSWStep T M θ u ξ μ x s) - multilinearObj u ξ μ x ≥ _
    rw [capSWStep_def]; rw [mul_sub] at hmul; exact (sub_le_sub_right hmul _).trans hprog
  have havg_point := finAvg_le_finAvg hpoint
  rw [finAvg_sub, finAvg_sub, finAvg_sub, finAvg_const, finAvg_const, finAvg_const,
    finAvg_const_mul, finAvg_sum] at havg_point
  simp_rw [finAvg_sum] at havg_point
  have herr_ij : ∀ (i : D) (j : S),
      finAvg (CapSWStepSpace M D S T) (fun s ↦ |capSWMarginalEst T M u ξ μ x s i j - g i j|) ≤
        opt / Real.sqrt (M : ℝ) := fun i j ↦ by
    have hl1 := capSWMarginalEst_l1_error hT hM hθ hLaw hx_star i j
      (fun k ↦ (hc_lt i k).le) (hc_eq i)
    rw [integral_capSWStepMeasure] at hl1; exact hl1
  have herr_sum :
      ∑ i : D, ∑ j : S, finAvg (CapSWStepSpace M D S T)
          (fun s ↦ |capSWMarginalEst T M u ξ μ x s i j - g i j|) ≤
        (Fintype.card D : ℝ) * (Fintype.card S : ℝ) * (opt / Real.sqrt (M : ℝ)) :=
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ herr_ij i j).trans_eq
      (by simp [mul_assoc])
  have herr_mul := mul_le_mul_of_nonneg_left herr_sum (by positivity : 0 ≤ 1 / (T : ℝ))
  have hsub := (sub_le_sub_right
    (sub_le_sub_left herr_mul (1 / (T : ℝ) * (opt - multilinearObj u ξ μ x)))
    (((Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / (T : ℝ) ^ 2) * opt)).trans havg_point
  calc opt - finAvg (CapSWStepSpace M D S T) (fun s ↦
        multilinearObj u ξ μ (capSWStep T M θ u ξ μ x s))
      = (opt - multilinearObj u ξ μ x) - ((finAvg (CapSWStepSpace M D S T) fun s ↦
          multilinearObj u ξ μ (capSWStep T M θ u ξ μ x s)) - multilinearObj u ξ μ x) := by ring
    _ ≤ (opt - multilinearObj u ξ μ x) -
          ((1 / (T : ℝ) * (opt - multilinearObj u ξ μ x) -
            1 / (T : ℝ) * ((Fintype.card D : ℝ) * (Fintype.card S : ℝ) *
              (opt / Real.sqrt (M : ℝ)))) -
            ((Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / (T : ℝ) ^ 2) * opt) :=
        sub_le_sub_left hsub (opt - multilinearObj u ξ μ x)
    _ = _ := by ring

/-- Inductive expectation gap bound after `t ≤ T` steps of `capSWTraj`. -/
theorem capSWTraj_multilinear_gap [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {T M θ : ℕ} (hT : 0 < T) (hM : 0 < M) (hθ : 1 ≤ θ)
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star)
    {t : ℕ} (ht : t ≤ T) :
    objE u ξ μ x_star -
        ∫ ω, multilinearObj u ξ μ (capSWTraj T M θ u ξ μ t ω)
          ∂(capSWPrefixMeasure T M t hT D S) ≤
      (1 - 1 / (T : ℝ)) ^ t * objE u ξ μ x_star +
        ((Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / (T : ℝ) +
          (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / Real.sqrt (M : ℝ)) *
          objE u ξ μ x_star := by
  classical
  rw [integral_capSWPrefixMeasure]
  let opt := objE u ξ μ x_star
  let err := ((Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / (T : ℝ) +
      (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / Real.sqrt (M : ℝ)) * opt
  have hr_nn : 0 ≤ 1 - 1 / (T : ℝ) :=
    sub_nonneg.mpr ((div_le_one (by exact_mod_cast hT)).mpr (by exact_mod_cast hT))
  have herr_nn : 0 ≤ err := mul_nonneg (by positivity) (objE_nonneg u ξ μ x_star)
  have hrec : ∀ k ≤ T,
      opt - finAvg (Fin k → CapSWStepSpace M D S T)
          (fun ω ↦ multilinearObj u ξ μ (capSWTraj T M θ u ξ μ k ω)) ≤
        (1 - 1 / (T : ℝ)) ^ k * opt + (1 - (1 - 1 / (T : ℝ)) ^ k) * err := by
    intro k hk
    induction k with
    | zero =>
      have hm0 : multilinearObj u ξ μ (0 : D → S → ℝ) = 0 := by
        rw [multilinearObj_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [show (0 : D → S → ℝ) i = (fun _ ↦ 0) from rfl,
          multilinearExt_eq_of_binary _ (fun _ ↦ Or.inl rfl)]; simp [subsetValE_empty]
      simp_rw [capSWTraj_zero, hm0, finAvg_const]
      rw [sub_zero, pow_zero, one_mul, sub_self, zero_mul, add_zero]
    | succ k ih =>
      have ih_k := ih (Nat.le_of_succ_le hk)
      have : Nonempty (CapSWStepSpace M D S T) := ⟨fun _ _ _ ↦ ⟨0, hT⟩⟩
      have havg_k := finAvg_le_finAvg fun ω' ↦ capSWTraj_one_step_gap hT hM hθ hLaw hx_star hk ω'
      rw [finAvg_sub, finAvg_const, finAvg_add, finAvg_const_mul, finAvg_sub, finAvg_const,
        finAvg_const] at havg_k
      have hmul_k := mul_le_mul_of_nonneg_left ih_k hr_nn
      rw [finAvg_pi_snoc]; simp_rw [capSWTraj_succ_snoc]
      have hring : (1 - 1 / (T : ℝ)) * ((1 - 1 / (T : ℝ)) ^ k * opt +
          (1 - (1 - 1 / (T : ℝ)) ^ k) * err) + (1 / (T : ℝ)) * err =
          (1 - 1 / (T : ℝ)) ^ (k + 1) * opt + (1 - (1 - 1 / (T : ℝ)) ^ (k + 1)) * err := by ring
      change opt - finAvg (Fin k → CapSWStepSpace M D S T) (fun ω' ↦
          finAvg (CapSWStepSpace M D S T) (fun s ↦
            multilinearObj u ξ μ (capSWStep T M θ u ξ μ (capSWTraj T M θ u ξ μ k ω') s))) ≤ _
      linarith
  exact (hrec t ht).trans (add_le_add le_rfl (mul_le_of_le_one_left herr_nn
    (by have := pow_nonneg hr_nn t; linarith)))

/-- Continuous-greedy `(1 - 1/e - err)` expectation guarantee on `capSWTraj` at `t = T`. -/
theorem capSWTraj_exp_bound [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {T M θ : ℕ} (hT : 0 < T) (hM : 0 < M) (hθ : 1 ≤ θ)
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x_star : D → S → ℝ} (hx_star : IsOptimalSP θ u ξ μ x_star) :
    (1 - Real.exp (-1) -
        ((Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / (T : ℝ) +
          (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / Real.sqrt (M : ℝ))) *
        objE u ξ μ x_star ≤
      ∫ ω, multilinearObj u ξ μ (capSWTraj T M θ u ξ μ T ω) ∂(capSWMeasure T M D S) := by
  have hgap := capSWTraj_multilinear_gap hT hM hθ hLaw hx_star le_rfl
  rw [← capSWMeasure_eq_prefix T M hT D S] at hgap
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT
  have hr_nn : 0 ≤ 1 - 1 / (T : ℝ) :=
    sub_nonneg.mpr ((div_le_one hT_pos).mpr (by exact_mod_cast hT))
  have hexp_step : 1 - 1 / (T : ℝ) ≤ Real.exp (-1 / (T : ℝ)) := by
    have hexp := Real.add_one_le_exp (-1 / (T : ℝ)); rw [neg_div] at hexp ⊢; linarith
  have hexp_pow : (1 - 1 / (T : ℝ)) ^ T ≤ Real.exp (-1) := by
    calc (1 - 1 / (T : ℝ)) ^ T ≤ (Real.exp (-1 / (T : ℝ))) ^ T := pow_le_pow_left₀ hr_nn hexp_step T
      _ = Real.exp ((T : ℝ) * (-1 / (T : ℝ))) := (Real.exp_nat_mul (-1 / (T : ℝ)) T).symm
      _ = Real.exp (-1) := by congr 1; field_simp [hT_pos.ne']
  have hmul := mul_le_mul_of_nonneg_right hexp_pow (objE_nonneg u ξ μ x_star)
  linarith

/-- Explicit polynomial iteration count `T = max 1 ⌈2 |D| θ^2 / ε⌉` for Algorithm 1. -/
noncomputable def capSWT (D : Type*) [Fintype D] (θ : ℕ) (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil (2 * (Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / ε))

lemma capSWT_def (D : Type*) [Fintype D] (θ : ℕ) (ε : ℝ) :
    capSWT D θ ε = max 1 (Nat.ceil (2 * (Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / ε)) := rfl

/-- Explicit polynomial Monte Carlo sample count `M = max 1 ⌈(2 |D| |S| / ε)^2⌉` per step. -/
noncomputable def capSWM (D S : Type*) [Fintype D] [Fintype S] (ε : ℝ) : ℕ :=
  max 1 (Nat.ceil ((2 * (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / ε) ^ 2))

lemma capSWM_def (D S : Type*) [Fintype D] [Fintype S] (ε : ℝ) :
    capSWM D S ε = max 1 (Nat.ceil ((2 * (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / ε) ^ 2)) :=
  rfl

lemma capSWT_pos (D : Type*) [Fintype D] (θ : ℕ) (ε : ℝ) : 0 < capSWT D θ ε :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

lemma capSWM_pos (D S : Type*) [Fintype D] [Fintype S] (ε : ℝ) : 0 < capSWM D S ε :=
  Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 _)

private lemma max_one_ceil_le {r : ℝ} (hr : 0 ≤ r) : ((max 1 (Nat.ceil r) : ℕ) : ℝ) ≤ r + 1 := by
  by_cases h1 : 1 ≤ Nat.ceil r
  · rw [max_eq_right h1]; exact (Nat.ceil_lt_add_one hr).le
  · rw [max_eq_left (by omega : Nat.ceil r ≤ 1), Nat.cast_one]; linarith

/-- Polynomial upper bound on `capSWT D θ ε`: `T ≤ 2 |D| θ^2 / ε + 1`. -/
theorem capSWT_le (D : Type*) [Fintype D] (θ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (capSWT D θ ε : ℝ) ≤ 2 * (Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / ε + 1 := by
  rw [capSWT_def]; exact max_one_ceil_le (by positivity)

/-- Polynomial upper bound on `capSWM D S ε`: `M ≤ (2 |D| |S| / ε)^2 + 1`. -/
theorem capSWM_le (D S : Type*) [Fintype D] [Fintype S] (ε : ℝ) :
    (capSWM D S ε : ℝ) ≤ (2 * (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / ε) ^ 2 + 1 := by
  rw [capSWM_def]; exact max_one_ceil_le (sq_nonneg _)

/-- Total number of bipartite linear-oracle calls in the continuous-greedy phase of Algorithm 1. -/
noncomputable def capSWCGLinearQueries (D : Type*) [Fintype D] (θ : ℕ) (ε : ℝ) : ℕ :=
  capSWT D θ ε

lemma capSWCGLinearQueries_def (D : Type*) [Fintype D] (θ : ℕ) (ε : ℝ) :
    capSWCGLinearQueries D θ ε = capSWT D θ ε := rfl

/-- Total number of set-function evaluations `subsetValE` (`insert j R` and `R.erase j` across
`T` steps, `M` samples, and `|D| * |S|` edges) in the continuous-greedy phase of Algorithm 1. -/
noncomputable def capSWCGValueEvals (D S : Type*) [Fintype D] [Fintype S]
    (θ : ℕ) (ε : ℝ) : ℕ :=
  2 * capSWT D θ ε * capSWM D S ε * Fintype.card D * Fintype.card S

lemma capSWCGValueEvals_def (D S : Type*) [Fintype D] [Fintype S] (θ : ℕ) (ε : ℝ) :
    capSWCGValueEvals D S θ ε =
      2 * capSWT D θ ε * capSWM D S ε * Fintype.card D * Fintype.card S := rfl

/-- Explicit polynomial upper bound on total continuous-greedy value-oracle evaluations
`capSWCGValueEvals D S θ ε` in `|D|`, `|S|`, `θ`, and `1 / ε`. -/
theorem capSWCGValueEvals_le (D S : Type*) [Fintype D] [Fintype S] (θ : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    (capSWCGValueEvals D S θ ε : ℝ) ≤
      2 * (2 * (Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / ε + 1) *
        ((2 * (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / ε) ^ 2 + 1) *
        (Fintype.card D : ℝ) * (Fintype.card S : ℝ) := by
  rw [capSWCGValueEvals_def]; push_cast
  have hTM := mul_le_mul (capSWT_le D θ hε) (capSWM_le D S ε) (Nat.cast_nonneg _) (by positivity)
  have h2TM : 2 * (capSWT D θ ε : ℝ) * (capSWM D S ε : ℝ) ≤
      2 * (2 * (Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / ε + 1) *
        ((2 * (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / ε) ^ 2 + 1) := by nlinarith
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h2TM (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- At most `|D| * |S|` fractional edges exist at the start of lossless rounding, bounding the
number of rounding iterations (`roundStep` strictly reduces `(fracEdges ·).card`). -/
theorem capSWRoundSteps_le [Fintype D] [Fintype S] (x : D → S → ℝ) :
    (fracEdges x).card ≤ Fintype.card D * Fintype.card S :=
  (Finset.card_le_univ (fracEdges x)).trans_eq (Fintype.card_prod D S)

private lemma div_le_half_eps {a b ε : ℝ} (hε : 0 < ε) (hb : 0 < b) (h : 2 * a / ε ≤ b) :
    a / b ≤ ε / 2 := by
  rw [div_le_div_iff₀ hb (by norm_num)]
  have hmul := mul_le_mul_of_nonneg_left h hε.le
  rw [mul_div_cancel₀ _ hε.ne'] at hmul; linarith

/-- Explicit approximation guarantee for `capSWAlgorithm` at `(capSWT D θ ε, capSWM D S ε)` over
the uniform finite space `(CapSWAlgSpace (capSWT D θ ε) (capSWM D S ε) D S, capSWMeasure ...)`. -/
theorem capSWAlgorithm_approx [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {ε : ℝ} (hε : 0 < ε) :
    let T := capSWT D θ ε
    let M := capSWM D S ε
    let μ_alg := capSWMeasure T M D S
    let xS := capSWAlgorithm T M θ u ξ μ
    IsProbabilityMeasure μ_alg ∧
      (∀ ω, IsFeasibleRec θ (xS ω)) ∧
      Integrable (fun ω ↦ objE u ξ μ (xS ω)) μ_alg ∧
      ∀ x_star, IsOptimalSP θ u ξ μ x_star →
        (1 - Real.exp (-1) - ε) * objE u ξ μ x_star ≤ ∫ ω, objE u ξ μ (xS ω) ∂μ_alg := by
  intro T M μ_alg xS
  refine ⟨instIsProbabilityMeasureCapSWMeasure T M D S,
    fun ω ↦ capSWAlgorithm_isFeasibleRec T M θ u ξ μ ω, Integrable.of_finite,
    fun x_star hx_star ↦ ?_⟩
  have hint_nonneg : 0 ≤ ∫ ω, objE u ξ μ (xS ω) ∂μ_alg :=
    integral_nonneg fun ω ↦ objE_nonneg u ξ μ (xS ω)
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hx_zero : ∀ i j, x_star i j = 0 := fun i j ↦ by
      rcases hx_star.1.1 i j with h0 | h1
      · exact h0
      · have hsum : ∑ k : S, x_star i k ≤ 0 := by simpa using hx_star.1.2.1 i
        have := Finset.single_le_sum (fun k _ ↦ hx_star.1.nonneg i k) (Finset.mem_univ j)
        linarith
    have hx_obj0 : objE u ξ μ x_star = 0 := by
      rw [objE_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [valE_eq_subsetValE, show activeSupSet x_star i = ∅ from by
        ext k; simp [mem_activeSupSet_iff, hx_zero i k], subsetValE_empty]
    rw [hx_obj0, mul_zero]; exact hint_nonneg
  · have hθ : 1 ≤ θ := Nat.pos_of_ne_zero hθ0
    have hT_pos : 0 < T := capSWT_pos D θ ε; have hM_pos : 0 < M := capSWM_pos D S ε
    have hT_bound : (Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / (T : ℝ) ≤ ε / 2 :=
      div_le_half_eps hε (by exact_mod_cast hT_pos) (by
        have h := (Nat.le_ceil (2 * (Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / ε)).trans
          (Nat.cast_le.mpr (le_max_right 1 _))
        simpa only [T, capSWT_def, mul_assoc] using h)
    have hM_bound : (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / Real.sqrt (M : ℝ) ≤ ε / 2 :=
      div_le_half_eps hε (Real.sqrt_pos.mpr (by exact_mod_cast hM_pos)) (Real.le_sqrt_of_sq_le (by
        have h := (Nat.le_ceil ((2 * (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / ε) ^ 2)).trans
          (Nat.cast_le.mpr (le_max_right 1 _))
        simpa only [M, capSWM_def, mul_assoc] using h))
    have hexp := capSWTraj_exp_bound hT_pos hM_pos hθ hLaw hx_star
    have hcoeff : 1 - Real.exp (-1) - ε ≤ 1 - Real.exp (-1) -
        ((Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / (T : ℝ) +
          (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / Real.sqrt (M : ℝ)) := by linarith
    exact ((mul_le_mul_of_nonneg_right hcoeff (objE_nonneg u ξ μ x_star)).trans hexp).trans
      (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
        multilinearObj_le_objE_roundFrac (capSWTraj_isFeasibleFrac u ξ μ le_rfl ω)
          (fun i j ↦ hLaw i j))

/-- **Proposition 6**: for every finite recommend-to-match instance with marginal Bernoulli
acceptance probabilities `p_{ij}` and every prescribed tolerance `ε > 0`, `capSWAlgorithm` on
`(CapSWAlgSpace (capSWT D θ ε) (capSWM D S ε) D S, capSWMeasure ...)` returns a binary feasible
recommendation `x^S` achieving `𝔼[Obj^E(x^S)] ≥ (1 - 1/e - ε) * Obj^E(x^★)`, using polynomially
many continuous-greedy steps `T`, Monte Carlo samples `M`, bipartite TU linear-oracle calls,
set-function value-oracle evaluations (`subsetValE`), and lossless rounding iterations. -/
theorem prop_capSW {D : Type u} {S : Type v} {Ω : Type w}
    [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {ε : ℝ} (hε : 0 < ε) :
    let T := capSWT D θ ε
    let M := capSWM D S ε
    let μ_alg := capSWMeasure T M D S
    let xS := capSWAlgorithm T M θ u ξ μ
    IsProbabilityMeasure μ_alg ∧
      (∀ ω, IsFeasibleRec θ (xS ω)) ∧
      Integrable (fun ω ↦ objE u ξ μ (xS ω)) μ_alg ∧
      (T : ℝ) ≤ 2 * (Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / ε + 1 ∧
      (M : ℝ) ≤ (2 * (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / ε) ^ 2 + 1 ∧
      capSWCGLinearQueries D θ ε = T ∧
      (capSWCGValueEvals D S θ ε : ℝ) ≤
        2 * (2 * (Fintype.card D : ℝ) * (θ : ℝ) ^ 2 / ε + 1) *
          ((2 * (Fintype.card D : ℝ) * (Fintype.card S : ℝ) / ε) ^ 2 + 1) *
          (Fintype.card D : ℝ) * (Fintype.card S : ℝ) ∧
      (∀ ω, (fracEdges (capSWTraj T M θ u ξ μ T ω)).card ≤ Fintype.card D * Fintype.card S) ∧
      ∀ x_star, IsOptimalSP θ u ξ μ x_star →
        (1 - Real.exp (-1) - ε) * objE u ξ μ x_star ≤ ∫ ω, objE u ξ μ (xS ω) ∂μ_alg := by
  let T := capSWT D θ ε
  let M := capSWM D S ε
  obtain ⟨hprob, hfeas, hint, happrox⟩ := capSWAlgorithm_approx hLaw hε
  exact ⟨hprob, hfeas, hint, capSWT_le D θ hε, capSWM_le D S ε,
    capSWCGLinearQueries_def D θ ε, capSWCGValueEvals_le D S θ hε,
    fun ω ↦ capSWRoundSteps_le (capSWTraj T M θ u ξ μ T ω), happrox⟩

end Proposition6

end Papers.arxiv_2510_19122
