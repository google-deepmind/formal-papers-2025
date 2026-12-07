module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Casals, Kenton Ke, "Boundedness
   criteria for real quivers of rank 3", arXiv:2505.16955 (v3),
   https://arxiv.org/abs/2505.16955, DOI: https://doi.org/10.5802/alco.481. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2505_16955.GeodesicReflectionRealization

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step 3(c) Errata Counterexamples and Complete Geometric Boundedness Proof

Completes Section 3 (`main.tex` lines 645--722) of `arXiv:2505.16955v3` under standard Lean axioms,
without relying on the analytical proof in `MainCriteria.lean`:

1. **Hyperbolic reflection weight identity and Step 3(c) errata counterexamples**:
   - `spacelikeNormalWeight_spacelikeReflect_eq`: verifies the exact hyperbolic geodesic reflection
     pairing `2 * lorentzForm (spacelikeReflect u₂ u₁) u₃ = 2 * lorentzForm u₁ u₃ - 4 * ...`
     (giving Equation (4) `\label{eq:angle_identity}` in `main.tex` lines 715--717).
   - `step3c_rational_triangle_finiteness_counterexample`: refutes `main.tex` lines 717--719 (*"only
     finitely many triangles with three rational angles in which a reflection would yield another
     triangle with three rational angles"*) via the infinite distinct family
     `cyclicQuiverMatrix 1 (2 * Real.cos (Real.pi / N)) (2 * Real.cos (Real.pi / N))` (`7 ≤ N`),
     whose explicit hyperbolic geodesic realizations in `hyperboloid (EuclideanSpace ℝ (Fin 2))`
     have pairwise intersecting geodesics at rational angles `π / 3, π / N, π / N` (`4 < C`),
     mutate/reflect at vertex `1` to rational angles `π / 3, π / N, π / 2`, and solve Equation (4)
     via the vanishing proper subsum `Real.cos (Real.pi / 2) = 0`.
   - `step3c_irrational_reduction_counterexample`: refutes `main.tex` lines 719--720 (*"there must
     exist some triangle in the geometric realization in which not all of the angles are rational
     multiples of π. This reduces to case (b) above"*) on
     `acyclicQuiverMatrix (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)` (angles `(π/4, π/4, π/4)`,
     connected, `markovConstant = 6 + 2 * √2 > 4`): by Galois conjugation `a + b√2 ↦ a - b√2` on
     `ℤ[√2]`, every quiver in its mutation class either is acyclic with all three weights equal to
     `√2` (every pairwise geodesic angle in `{π / 4, 3 * π / 4}`) or has `2 < B'.quiverNorm`
     (ultraparallel Step 3(a), bypassing Step 3(b) completely).
2. **Complete geometric proofs of Theorem 1.1 and Proposition 1.2 (`main.tex` lines 646, 722)**:
   - `isMutationBounded_iff_isMutationAcyclic_and_markovConstant_le_four_geometric`
   - `isMutationBounded_iff_quiverNorm_le_two_and_markovConstant_le_four_geometric`

## Main declarations

- `Papers.arxiv_2505_16955.spacelikeNormalWeight_spacelikeReflect_eq`
- `Papers.arxiv_2505_16955.step3c_rational_triangle_finiteness_counterexample`
- `Papers.arxiv_2505_16955.step3c_irrational_reduction_counterexample`
- `isMutationBounded_iff_isMutationAcyclic_and_markovConstant_le_four_geometric`
- `isMutationBounded_iff_quiverNorm_le_two_and_markovConstant_le_four_geometric`

## Source correspondence

- `main.tex` lines 645--722 (Section 3 complete geometric proof of Theorem 1.1 and Proposition 1.2,
  and Step 3(c) claims at lines 706--720).

## Formalization Notes

Documents and proves compiling counterexamples for Item 3 of `README.md#formalization-notes`
(`main.tex` lines 717--720, Conway--Jones vanishing-subsum omission and missing irrational-angle
triangle on `acyclicQuiverMatrix √2 √2 √2`).
-/

public section

namespace Papers.arxiv_2505_16955

open Matrix Set TauCeti TauCeti.Hyperboloid
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Hyperbolic Geodesic Reflection Identity and Infinite Rational-Triangle Family -/

/-- Under Lorentz geodesic reflection of `u₁` across `u₂`, the pairing weight with `u₃` satisfies
the four-cosine hyperbolic reflection identity behind Equation (4) (`main.tex` lines 708--717). -/
theorem spacelikeNormalWeight_spacelikeReflect_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u₁ u₂ u₃ : ℝ × E) :
    spacelikeNormalWeight (spacelikeReflect u₂ u₁) u₃ =
      |2 * lorentzForm u₁ u₃ - (2 * lorentzForm u₁ u₂) * (2 * lorentzForm u₂ u₃)| := by
  rw [spacelikeNormalWeight_def, spacelikeReflect_def, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul]
  congr 1
  ring

private lemma strictAnti_cos_pi_div_nat :
    StrictMonoOn (fun N : ℕ ↦ 2 * Real.cos (Real.pi / (N : ℝ))) {N : ℕ | 2 ≤ N} := by
  intro m hm n hn hmn
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hm
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hn
  have hpi_n : 0 ≤ Real.pi / (n : ℝ) := div_nonneg Real.pi_pos.le hn0.le
  have hpi_m : Real.pi / (m : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hm0]
    have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  have hlt : Real.pi / (n : ℝ) < Real.pi / (m : ℝ) :=
    div_lt_div_of_pos_left Real.pi_pos hm0 (by exact_mod_cast hmn)
  linarith [Real.strictAntiOn_cos ⟨hpi_n, hlt.le.trans hpi_m⟩
    ⟨hpi_n.trans hlt.le, hpi_m⟩ hlt]

private lemma cos_pi_div_gt_sqrt_three_div_two {N : ℕ} (hN : 7 ≤ N) :
    Real.sqrt 3 / 2 < Real.cos (Real.pi / (N : ℝ)) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
  have hlt : Real.pi / (N : ℝ) < Real.pi / 6 := by
    refine div_lt_div_of_pos_left Real.pi_pos (by norm_num) ?_
    exact_mod_cast (by omega : 6 < N)
  have hnonneg : 0 ≤ Real.pi / (N : ℝ) := div_nonneg Real.pi_pos.le hN0.le
  have hpi6 : Real.pi / 6 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos := Real.strictAntiOn_cos ⟨hnonneg, hlt.le.trans hpi6⟩ ⟨by positivity, hpi6⟩ hlt
  rwa [Real.cos_pi_div_six] at hcos

/-- Step 3(c) rational-triangle finiteness counterexample (`main.tex` lines 717--719):
for every `N ≥ 7`, the connected cyclic quiver
`B N := cyclicQuiverMatrix 1 (2 * Real.cos (Real.pi / N)) (2 * Real.cos (Real.pi / N))`
satisfies `B Nᵀ = -B N`, `4 < markovConstant (B N)`, pairwise distinctness `M < N → B M ≠ B N`,
and admits an explicit Lorentz geodesic realization `U : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2)`
whose geodesics all pairwise intersect on `hyperboloid ℝ²` at rational multiples of `π`
(`π / 3, π / N, π / N`), whose reflection at vertex `1` yields `B N`'s mutation at `1` with
pairwise intersecting geodesics at rational angles `(π / 3, π / N, π / 2)` solving Equation (4)
with the vanishing subsum `Real.cos (Real.pi / 2) = 0`. -/
theorem step3c_rational_triangle_finiteness_counterexample :
    let B : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun N ↦
      cyclicQuiverMatrix 1 (2 * Real.cos (Real.pi / (N : ℝ))) (2 * Real.cos (Real.pi / (N : ℝ)))
    (∀ ⦃M N : ℕ⦄, 7 ≤ M → M < N → B M ≠ B N) ∧
      ∀ ⦃N : ℕ⦄, 7 ≤ N →
        (B N)ᵀ = -B N ∧ (B N).IsConnectedWeightedQuiver ∧ (B N).IsCyclicWeightedQuiver ∧
          4 < markovConstant (B N) ∧
          ∃ U : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2),
            LinearIndependent ℝ U ∧ IsLorentzQuiverRealization U (B N) ∧
            (∀ a b : Fin 3,
              (hyperboloidGeodesic (U a) ∩ hyperboloidGeodesic (U b)).Nonempty) ∧
            |lorentzForm (U 0) (U 1)| = Real.cos (Real.pi / 3) ∧
            |lorentzForm (U 1) (U 2)| = Real.cos (Real.pi / (N : ℝ)) ∧
            |lorentzForm (U 2) (U 0)| = Real.cos (Real.pi / (N : ℝ)) ∧
            let U' := Function.update U 2 (spacelikeReflect (U 1) (U 2))
            IsLorentzQuiverRealization U' ((B N).orderedMatrixMutation 1) ∧
              (∀ a b : Fin 3,
                (hyperboloidGeodesic (U' a) ∩ hyperboloidGeodesic (U' b)).Nonempty) ∧
              |lorentzForm (U' 0) (U' 1)| = Real.cos (Real.pi / 3) ∧
              |lorentzForm (U' 1) (U' 2)| = Real.cos (Real.pi / (N : ℝ)) ∧
              |lorentzForm (U' 2) (U' 0)| = Real.cos (Real.pi / 2) ∧
              Real.cos (Real.pi / 2) - Real.cos (Real.pi / 3 - Real.pi / (N : ℝ)) -
                Real.cos (Real.pi / 3 + Real.pi / (N : ℝ)) + Real.cos (Real.pi / (N : ℝ)) = 0 := by
  dsimp only
  let B : ℕ → Matrix (Fin 3) (Fin 3) ℝ := fun N ↦
    cyclicQuiverMatrix 1 (2 * Real.cos (Real.pi / (N : ℝ))) (2 * Real.cos (Real.pi / (N : ℝ)))
  refine ⟨fun M N hM hMN hEq ↦ ?_, fun N hN ↦ ?_⟩
  · have h12 := congr_arg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 1 2) hEq
    simp only [cyclicQuiverMatrix_one_two] at h12
    have hlt := strictAnti_cos_pi_div_nat (by omega : 2 ≤ M) (by omega : 2 ≤ N) hMN
    linarith
  · have hcos_gt : Real.sqrt 3 / 2 < Real.cos (Real.pi / (N : ℝ)) :=
      cos_pi_div_gt_sqrt_three_div_two hN
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hc_pos : 0 < Real.cos (Real.pi / (N : ℝ)) := lt_trans (by positivity) hcos_gt
    have hc_lt1 : Real.cos (Real.pi / (N : ℝ)) < 1 := by
      have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
      have hlt0 : 0 < Real.pi / (N : ℝ) := div_pos Real.pi_pos hN0
      have hle_pi : Real.pi / (N : ℝ) ≤ Real.pi := by
        rw [div_le_iff₀ hN0]
        nlinarith [Real.pi_pos, show (1 : ℝ) ≤ (N : ℝ) by exact_mod_cast (by omega : 1 ≤ N)]
      simpa using Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hlt0.le, hle_pi⟩ hlt0
    have hskew : (B N)ᵀ = -B N := skewSymm_cyclicQuiverMatrix _ _ _
    have hcyc : (B N).IsCyclicWeightedQuiver :=
      isCyclicWeightedQuiver_cyclicQuiverMatrix (by norm_num) (by linarith) (by linarith)
    have hconn : (B N).IsConnectedWeightedQuiver := by
      rw [isConnectedWeightedQuiver_fin_three_iff hskew]
      simp only [midWeight_def, maxWeight_def, minWeight_def, B, cyclicQuiverMatrix_zero_one,
        cyclicQuiverMatrix_one_two, cyclicQuiverMatrix_two_zero, abs_one, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_pos hc_pos]
      have hlt2 : 1 < 2 * Real.cos (Real.pi / (N : ℝ)) := by nlinarith
      rw [max_self, max_eq_right hlt2.le, min_self, min_eq_left hlt2.le]
      linarith
    have hC4 : 4 < markovConstant (B N) := by
      rw [markovConstant_of_isCyclic hcyc, cyclicMarkov_def]
      simp only [B, cyclicQuiverMatrix_zero_one, cyclicQuiverMatrix_one_two,
        cyclicQuiverMatrix_two_zero, abs_one, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
        abs_of_pos hc_pos]
      have hc2 : 3 / 4 < Real.cos (Real.pi / (N : ℝ)) ^ 2 := by nlinarith [hs3_sq]
      nlinarith
    refine ⟨hskew, hconn, hcyc, hC4, ?_⟩
    set c := Real.cos (Real.pi / (N : ℝ))
    set s := Real.sin (Real.pi / (N : ℝ))
    have hs_pos : 0 < s := by
      have hN0 : (0 : ℝ) < (N : ℝ) := by positivity
      exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hN0)
        (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < N)))
    have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
      simp [c, s]
    have ht_pos : 0 < 4 * c ^ 2 / 3 - 1 := by nlinarith [hs3_sq]
    set t₂ := Real.sqrt (4 * c ^ 2 / 3 - 1)
    have ht_sq : t₂ ^ 2 = 4 * c ^ 2 / 3 - 1 := Real.sq_sqrt ht_pos.le
    let u₀ : ℝ × EuclideanSpace ℝ (Fin 2) := (0, WithLp.toLp 2 ![1, 0])
    let u₁ : ℝ × EuclideanSpace ℝ (Fin 2) := (0, WithLp.toLp 2 ![1 / 2, Real.sqrt 3 / 2])
    let u₂ : ℝ × EuclideanSpace ℝ (Fin 2) := (t₂, WithLp.toLp 2 ![-c, -c / Real.sqrt 3])
    let U : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2) := ![u₀, u₁, u₂]
    have hu0 : lorentzForm u₀ u₀ = 1 := by
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [u₀]
    have hu1 : lorentzForm u₁ u₁ = 1 := by
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [u₁, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      nlinarith [hs3_sq]
    have hu2 : lorentzForm u₂ u₂ = 1 := by
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [u₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
      field_simp [hs3_pos.ne']
      nlinarith [hs3_sq, ht_sq]
    have hl01 : lorentzForm u₀ u₁ = 1 / 2 := by
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [u₀, u₁]
    have hl12 : lorentzForm u₁ u₂ = -c := by
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        conj_trivial, zero_mul, sub_zero]
      field_simp [hs3_pos.ne']
      ring
    have hl20 : lorentzForm u₂ u₀ = -c := by
      rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [u₀, u₂]
    have hli : LinearIndependent ℝ U := by
      refine (four_lt_markov_lorentz_iff_linearIndependent (isSpacelikeUnit_iff.mpr hu0)
        (isSpacelikeUnit_iff.mpr hu1) (isSpacelikeUnit_iff.mpr hu2)).2.1.mp ?_
      rw [hl01, hl12, hl20, cyclicMarkov_def]
      have : 3 / 4 < c ^ 2 := by nlinarith [hs3_sq]
      nlinarith
    have hreal : IsLorentzQuiverRealization U (B N) := by
      rw [isLorentzQuiverRealization_def, isUnitFormRealization_iff]
      refine ⟨fun i ↦ by fin_cases i <;> dsimp [U] <;> assumption,
        by dsimp [U, B]; rw [hl01]; simp,
        by dsimp [U, B]; rw [hl12]; simp [c],
        by dsimp [U, B]; rw [hl20]; simp [c],
        fun _ ↦ by
          dsimp [U]; rw [hl01, hl12, hl20]
          have : 0 < c ^ 2 := sq_pos_of_pos hc_pos
          linarith,
        fun hacyc ↦ absurd hcyc (not_isCyclicWeightedQuiver_iff.mpr hacyc)⟩
    let p₀₁ : hyperboloid (EuclideanSpace ℝ (Fin 2)) := parametrization 0
    have hp₀₁_u0 : p₀₁ ∈ hyperboloidGeodesic u₀ := by
      rw [mem_hyperboloidGeodesic, lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [p₀₁, coe_parametrization, u₀]
    have hp₀₁_u1 : p₀₁ ∈ hyperboloidGeodesic u₁ := by
      rw [mem_hyperboloidGeodesic, lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [p₀₁, coe_parametrization, u₁]
    let p₀₂ : hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
      ⟨(c / (Real.sqrt 3 * s), WithLp.toLp 2 ![0, -t₂ / s]), mem_hyperboloid.mpr ⟨by positivity, by
        rw [minkowskiNormSq_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        field_simp [hs3_pos.ne', hs_pos.ne']
        rw [hs3_sq, ht_sq]
        linarith [hcs_sq]⟩⟩
    have hp₀₂_u0 : p₀₂ ∈ hyperboloidGeodesic u₀ := by
      rw [mem_hyperboloidGeodesic, lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [p₀₂, u₀]
    have hp₀₂_u2 : p₀₂ ∈ hyperboloidGeodesic u₂ := by
      rw [mem_hyperboloidGeodesic, lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [p₀₂, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        conj_trivial]
      field_simp [hs3_pos.ne', hs_pos.ne']; ring
    let p₁₂ : hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
      ⟨(c / (Real.sqrt 3 * s),
        WithLp.toLp 2 ![-Real.sqrt 3 * t₂ / (2 * s), t₂ / (2 * s)]),
        mem_hyperboloid.mpr ⟨by positivity, by
          rw [minkowskiNormSq_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
            Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
          field_simp [hs3_pos.ne', hs_pos.ne']
          rw [hs3_sq, ht_sq]
          linarith [hcs_sq]⟩⟩
    have hp₁₂_u1 : p₁₂ ∈ hyperboloidGeodesic u₁ := by
      rw [mem_hyperboloidGeodesic, lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [p₁₂, u₁, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        conj_trivial, mul_zero, sub_zero]
      field_simp [hs_pos.ne']; ring
    have hp₁₂_u2 : p₁₂ ∈ hyperboloidGeodesic u₂ := by
      rw [mem_hyperboloidGeodesic, lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [p₁₂, u₂, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
        conj_trivial]
      field_simp [hs3_pos.ne', hs_pos.ne']
      rw [hs3_sq]; ring
    have hU_inter : ∀ a b : Fin 3,
        (hyperboloidGeodesic (U a) ∩ hyperboloidGeodesic (U b)).Nonempty := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> dsimp [U]
      · exact ⟨p₀₁, hp₀₁_u0, hp₀₁_u0⟩
      · exact ⟨p₀₁, hp₀₁_u0, hp₀₁_u1⟩
      · exact ⟨p₀₂, hp₀₂_u0, hp₀₂_u2⟩
      · exact ⟨p₀₁, hp₀₁_u1, hp₀₁_u0⟩
      · exact ⟨p₀₁, hp₀₁_u1, hp₀₁_u1⟩
      · exact ⟨p₁₂, hp₁₂_u1, hp₁₂_u2⟩
      · exact ⟨p₀₂, hp₀₂_u2, hp₀₂_u0⟩
      · exact ⟨p₁₂, hp₁₂_u2, hp₁₂_u1⟩
      · exact ⟨p₀₂, hp₀₂_u2, hp₀₂_u2⟩
    let U' := Function.update U 2 (spacelikeReflect (U 1) (U 2))
    have hU'0 : U' 0 = u₀ := by simp [U', U]
    have hU'1 : U' 1 = u₁ := by simp [U', U]
    have hU'2 : U' 2 = spacelikeReflect u₁ u₂ := by simp [U', U]
    have hl'01 : lorentzForm (U' 0) (U' 1) = 1 / 2 := by rw [hU'0, hU'1, hl01]
    have hl'12 : lorentzForm (U' 1) (U' 2) = c := by
      rw [hU'1, hU'2, spacelikeReflect_def, map_sub, map_smul, smul_eq_mul,
        lorentzForm_comm u₂ u₁, hl12, hu1]
      ring
    have hl'20 : lorentzForm (U' 2) (U' 0) = 0 := by
      rw [hU'2, hU'0, spacelikeReflect_def]
      simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul]
      rw [hl20, lorentzForm_comm u₂ u₁, hl12, lorentzForm_comm u₁ u₀, hl01]
      ring
    have hU'_real : IsLorentzQuiverRealization U' ((B N).orderedMatrixMutation 1) := by
      have hmut_eq : (B N).orderedMatrixMutation 1 = signedQuiverMatrix (-1) (-(2 * c)) 0 := by
        rw [orderedMatrixMutation_cyclicQuiverMatrix_one (by norm_num) (by positivity)]
        congr 1; ring
      have hunit' : ∀ i, lorentzForm (U' i) (U' i) = 1 := fun i ↦ by
        fin_cases i
        · simpa [hU'0] using hu0
        · simpa [hU'1] using hu1
        · simpa [hU'2] using isSpacelikeUnit_iff.mp (isSpacelikeUnit_spacelikeReflect
            (isSpacelikeUnit_iff.mpr hu1) (isSpacelikeUnit_iff.mpr hu2))
      have hnotcyc : ¬ ((B N).orderedMatrixMutation 1).IsCyclicWeightedQuiver := by
        rw [hmut_eq, isCyclicWeightedQuiver_fin_three_iff (skewSymm_signedQuiverMatrix _ _ _)]
        simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
          signedQuiverMatrix_two_zero]
        rintro (⟨h1, _, _⟩ | ⟨_, _, h3⟩) <;> linarith
      rw [isLorentzQuiverRealization_def, isUnitFormRealization_iff]
      refine ⟨hunit', by rw [hmut_eq, signedQuiverMatrix_zero_one, hl'01]; norm_num,
        by rw [hmut_eq, signedQuiverMatrix_one_two, hl'12]; simp [abs_of_pos hc_pos],
        by rw [hmut_eq, signedQuiverMatrix_two_zero, hl'20]; norm_num,
        fun hc ↦ absurd hc hnotcyc, fun _ ↦ by
          rw [hl'01, hl'12, hl'20, mul_zero]⟩
    have hp₁₂_u2' : p₁₂ ∈ hyperboloidGeodesic (spacelikeReflect u₁ u₂) := by
      rw [mem_hyperboloidGeodesic, spacelikeReflect_def]
      simp only [map_sub, map_smul, smul_eq_mul, mem_hyperboloidGeodesic.mp hp₁₂_u2,
        mem_hyperboloidGeodesic.mp hp₁₂_u1, mul_zero, sub_zero]
    let p₀₂' : hyperboloid (EuclideanSpace ℝ (Fin 2)) :=
      ⟨(2 / Real.sqrt 3 * c, WithLp.toLp 2 ![0, t₂]), mem_hyperboloid.mpr ⟨by positivity, by
        rw [minkowskiNormSq_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
        have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
        field_simp
        nlinarith [hs3_sq, ht_sq]⟩⟩
    have hp₀₂'_u0 : p₀₂' ∈ hyperboloidGeodesic u₀ := by
      rw [mem_hyperboloidGeodesic, lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp [p₀₂', u₀]
    have hp₀₂'_u2' : p₀₂' ∈ hyperboloidGeodesic (spacelikeReflect u₁ u₂) := by
      rw [mem_hyperboloidGeodesic, spacelikeReflect_def]
      simp only [map_sub, map_smul, smul_eq_mul, lorentzForm_comm u₂ u₁, hl12]
      have hp_u2 : lorentzForm (p₀₂' : ℝ × EuclideanSpace ℝ (Fin 2)) u₂ =
          t₂ * (-c / Real.sqrt 3) - (2 / Real.sqrt 3 * c) * t₂ := by
        rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp [p₀₂', u₂]; ring
      have hp_u1 : lorentzForm (p₀₂' : ℝ × EuclideanSpace ℝ (Fin 2)) u₁ =
          t₂ * (Real.sqrt 3 / 2) := by
        rw [lorentzForm_apply, PiLp.inner_apply, Fin.sum_univ_two]
        simp [p₀₂', u₁]; ring
      rw [hp_u2, hp_u1]
      field_simp [hs3_pos.ne']
      rw [hs3_sq]; ring
    have hU'_inter : ∀ a b : Fin 3,
        (hyperboloidGeodesic (U' a) ∩ hyperboloidGeodesic (U' b)).Nonempty := fun a b ↦ by
      fin_cases a <;> fin_cases b <;> dsimp
      · exact ⟨p₀₁, hU'0 ▸ hp₀₁_u0, hU'0 ▸ hp₀₁_u0⟩
      · exact ⟨p₀₁, hU'0 ▸ hp₀₁_u0, hU'1 ▸ hp₀₁_u1⟩
      · exact ⟨p₀₂', hU'0 ▸ hp₀₂'_u0, hU'2 ▸ hp₀₂'_u2'⟩
      · exact ⟨p₀₁, hU'1 ▸ hp₀₁_u1, hU'0 ▸ hp₀₁_u0⟩
      · exact ⟨p₀₁, hU'1 ▸ hp₀₁_u1, hU'1 ▸ hp₀₁_u1⟩
      · exact ⟨p₁₂, hU'1 ▸ hp₁₂_u1, hU'2 ▸ hp₁₂_u2'⟩
      · exact ⟨p₀₂', hU'2 ▸ hp₀₂'_u2', hU'0 ▸ hp₀₂'_u0⟩
      · exact ⟨p₁₂, hU'2 ▸ hp₁₂_u2', hU'1 ▸ hp₁₂_u1⟩
      · exact ⟨p₀₂', hU'2 ▸ hp₀₂'_u2', hU'2 ▸ hp₀₂'_u2'⟩
    have heq4 : Real.cos (Real.pi / 2) - Real.cos (Real.pi / 3 - Real.pi / (N : ℝ)) -
        Real.cos (Real.pi / 3 + Real.pi / (N : ℝ)) + Real.cos (Real.pi / (N : ℝ)) = 0 := by
      rw [Real.cos_pi_div_two, Real.cos_sub, Real.cos_add, Real.cos_pi_div_three]; ring
    exact ⟨U, hli, hreal, hU_inter, by dsimp [U]; rw [hl01, Real.cos_pi_div_three]; norm_num,
      by dsimp [U]; rw [hl12, abs_neg, abs_of_pos hc_pos],
      by dsimp [U]; rw [hl20, abs_neg, abs_of_pos hc_pos],
      hU'_real, hU'_inter, by rw [hl'01, Real.cos_pi_div_three]; norm_num,
      by rw [hl'12, abs_of_pos hc_pos], by rw [hl'20, Real.cos_pi_div_two, abs_zero], heq4⟩

/-! ### 2. Irrational-Angle Counterexample (`acyclicQuiverMatrix √2 √2 √2`) -/

private noncomputable def q2Val (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) + (p.2 : ℝ) * Real.sqrt 2

private noncomputable def q2Conj (p : ℤ × ℤ) : ℝ := (p.1 : ℝ) - (p.2 : ℝ) * Real.sqrt 2

private def q2Mul (p q : ℤ × ℤ) : ℤ × ℤ :=
  (p.1 * q.1 + 2 * p.2 * q.2, p.1 * q.2 + p.2 * q.1)

private lemma q2Val_neg (p : ℤ × ℤ) : q2Val (-p) = -q2Val p := by
  simp only [q2Val, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

private lemma q2Conj_neg (p : ℤ × ℤ) : q2Conj (-p) = -q2Conj p := by
  simp only [q2Conj, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; ring

private lemma q2Val_add (p q : ℤ × ℤ) : q2Val (p + q) = q2Val p + q2Val q := by
  simp only [q2Val, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

private lemma q2Val_sub (p q : ℤ × ℤ) : q2Val (p - q) = q2Val p - q2Val q := by
  simp only [q2Val, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring

private lemma q2Conj_add (p q : ℤ × ℤ) : q2Conj (p + q) = q2Conj p + q2Conj q := by
  simp only [q2Conj, Prod.fst_add, Prod.snd_add, Int.cast_add]; ring

private lemma q2Conj_sub (p q : ℤ × ℤ) : q2Conj (p - q) = q2Conj p - q2Conj q := by
  simp only [q2Conj, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]; ring

private lemma q2Val_mul (p q : ℤ × ℤ) : q2Val (q2Mul p q) = q2Val p * q2Val q := by
  simp only [q2Val, q2Mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -(p.2 : ℝ) * (q.2 : ℝ) * hs

private lemma q2Conj_mul (p q : ℤ × ℤ) : q2Conj (q2Mul p q) = q2Conj p * q2Conj q := by
  simp only [q2Conj, q2Mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -(p.2 : ℝ) * (q.2 : ℝ) * hs

private lemma q2Conj_markov_eq (u v w : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hC : u ^ 2 + v ^ 2 + w ^ 2 + s * u * v * w = 6 + 2 * Real.sqrt 2)
    (pu pv pw : ℤ × ℤ) (hu : q2Val pu = u) (hv : q2Val pv = v) (hw : q2Val pw = w) :
    q2Conj pu ^ 2 + q2Conj pv ^ 2 + q2Conj pw ^ 2 + s * q2Conj pu * q2Conj pv * q2Conj pw =
      6 - 2 * Real.sqrt 2 := by
  set S : ℤ × ℤ := q2Mul pu pu + q2Mul pv pv + q2Mul pw pw
  set P : ℤ × ℤ := q2Mul pu (q2Mul pv pw)
  have hS_val : q2Val S = u ^ 2 + v ^ 2 + w ^ 2 := by
    simp only [S, q2Val_add, q2Val_mul, hu, hv, hw]; ring
  have hP_val : q2Val P = u * v * w := by
    simp only [P, q2Val_mul, hu, hv, hw]; ring
  have hS_conj : q2Conj S = q2Conj pu ^ 2 + q2Conj pv ^ 2 + q2Conj pw ^ 2 := by
    simp only [S, q2Conj_add, q2Conj_mul]; ring
  have hP_conj : q2Conj P = q2Conj pu * q2Conj pv * q2Conj pw := by
    simp only [P, q2Conj_mul]; ring
  have hrat : ∀ (a b : ℤ), (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
    by_cases hb : b = 0
    · subst hb; norm_num at hab; exact ⟨hab, rfl⟩
    · exfalso
      have heq : Real.sqrt 2 = ((-a : ℚ) / (b : ℚ) : ℚ) := by
        have hb' : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb
        push_cast; field_simp; linarith
      exact hirr.ne_rat ((-a : ℚ) / (b : ℚ)) heq
  rcases hs with rfl | rfl
  · have hlin : (((S.1 + P.1 - 6 : ℤ) : ℝ) + ((S.2 + P.2 - 2 : ℤ) : ℝ) * Real.sqrt 2) = 0 := by
      push_cast
      have hS_eq : (S.1 : ℝ) + (S.2 : ℝ) * Real.sqrt 2 = u ^ 2 + v ^ 2 + w ^ 2 := hS_val
      have hP_eq : (P.1 : ℝ) + (P.2 : ℝ) * Real.sqrt 2 = u * v * w := hP_val
      linarith
    obtain ⟨h1, h2⟩ := hrat _ _ hlin
    rw [← hS_conj]
    have hPc : q2Conj P = q2Conj pu * q2Conj pv * q2Conj pw := hP_conj
    simp only [q2Conj] at hPc ⊢
    have c1 : (S.1 : ℝ) + (P.1 : ℝ) = 6 := by exact_mod_cast (by omega : S.1 + P.1 = 6)
    have c2 : (S.2 : ℝ) + (P.2 : ℝ) = 2 := by exact_mod_cast (by omega : S.2 + P.2 = 2)
    linear_combination c1 - Real.sqrt 2 * c2 - hPc
  · have hlin : (((S.1 - P.1 - 6 : ℤ) : ℝ) + ((S.2 - P.2 - 2 : ℤ) : ℝ) * Real.sqrt 2) = 0 := by
      push_cast
      have hS_eq : (S.1 : ℝ) + (S.2 : ℝ) * Real.sqrt 2 = u ^ 2 + v ^ 2 + w ^ 2 := hS_val
      have hP_eq : (P.1 : ℝ) + (P.2 : ℝ) * Real.sqrt 2 = u * v * w := hP_val
      linarith
    obtain ⟨h1, h2⟩ := hrat _ _ hlin
    rw [← hS_conj]
    have hPc : q2Conj P = q2Conj pu * q2Conj pv * q2Conj pw := hP_conj
    simp only [q2Conj] at hPc ⊢
    have c1 : (S.1 : ℝ) - (P.1 : ℝ) = 6 := by exact_mod_cast (by omega : S.1 - P.1 = 6)
    have c2 : (S.2 : ℝ) - (P.2 : ℝ) = 2 := by exact_mod_cast (by omega : S.2 - P.2 = 2)
    linear_combination c1 - Real.sqrt 2 * c2 + hPc

private lemma abs_q2Conj_lt_two_step {sx sy sz : ℝ} (hz : |sz| < 2)
    (h1 : sx ^ 2 + sy ^ 2 + sz ^ 2 - sx * sy * sz = 6 - 2 * Real.sqrt 2) :
    |sx * sy - sz| < 2 := by
  set w := sx * sy - sz
  have hs2_gt : 2 < 2 * Real.sqrt 2 := by
    have : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have f2 : (2 - sz) * (2 - w) = (sx - sy) ^ 2 + (2 * Real.sqrt 2 - 2) := by
    dsimp [w]; linear_combination -h1
  have fm2 : (-2 - sz) * (-2 - w) = (sx + sy) ^ 2 + (2 * Real.sqrt 2 - 2) := by
    dsimp [w]; linear_combination -h1
  have hp1 : 0 < (2 - sz) * (2 - w) := by rw [f2]; nlinarith [sq_nonneg (sx - sy)]
  have hp2 : 0 < (-2 - sz) * (-2 - w) := by rw [fm2]; nlinarith [sq_nonneg (sx + sy)]
  obtain ⟨hzl, hzu⟩ := abs_lt.mp hz
  have hw_lt : w < 2 := by
    by_contra hle; push Not at hle
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 - sz) (by linarith : 2 - w ≤ 0)
    linarith
  have hw_gt : -2 < w := by
    by_contra hle; push Not at hle
    have := mul_nonpos_of_nonpos_of_nonneg (by linarith : -2 - sz ≤ 0) (by linarith : 0 ≤ -2 - w)
    linarith
  exact abs_lt.mpr ⟨hw_gt, hw_lt⟩

private lemma sqrt_two_orbit_invariant {B' : Matrix (Fin 3) (Fin 3) ℝ}
    (hmem : B' ∈ (acyclicQuiverMatrix (Real.sqrt 2) (Real.sqrt 2)
      (Real.sqrt 2)).orderedMutationClass) :
    ∃ pu pv pw : ℤ × ℤ,
      q2Val pu = B' 0 1 ∧ q2Val pv = B' 1 2 ∧ q2Val pw = B' 2 0 ∧
      pu.1 % 2 = 0 ∧ Int.natAbs pu.2 % 2 = 1 ∧
      pv.1 % 2 = 0 ∧ Int.natAbs pv.2 % 2 = 1 ∧
      pw.1 % 2 = 0 ∧ Int.natAbs pw.2 % 2 = 1 ∧
      |q2Conj pu| < 2 ∧ |q2Conj pv| < 2 ∧ |q2Conj pw| < 2 := by
  let B₀ := acyclicQuiverMatrix (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
  have hB₀_skew : B₀ᵀ = -B₀ := skewSymm_acyclicQuiverMatrix _ _ _
  have hC₀ : markovConstant B₀ = 6 + 2 * Real.sqrt 2 := by
    have hacyc : B₀.IsAcyclicWeightedQuiver :=
      isAcyclicWeightedQuiver_acyclicQuiverMatrix (Real.sqrt_nonneg 2) (Real.sqrt_nonneg 2)
        (Real.sqrt 2)
    rw [markovConstant_of_isAcyclic hacyc, acyclicMarkov_def]
    simp only [B₀, acyclicQuiverMatrix_zero_one, acyclicQuiverMatrix_one_two,
      acyclicQuiverMatrix_two_zero, abs_neg, abs_of_nonneg (Real.sqrt_nonneg 2)]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcube : Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 = 2 * Real.sqrt 2 := by
      rw [← sq, hs]
    nlinarith [hs, hcube]
  have hstep1 : ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = -A → markovConstant A = 6 + 2 * Real.sqrt 2 →
      (∃ pu pv pw : ℤ × ℤ,
        q2Val pu = A 0 1 ∧ q2Val pv = A 1 2 ∧ q2Val pw = A 2 0 ∧
        pu.1 % 2 = 0 ∧ Int.natAbs pu.2 % 2 = 1 ∧
        pv.1 % 2 = 0 ∧ Int.natAbs pv.2 % 2 = 1 ∧
        pw.1 % 2 = 0 ∧ Int.natAbs pw.2 % 2 = 1 ∧
        |q2Conj pu| < 2 ∧ |q2Conj pv| < 2 ∧ |q2Conj pw| < 2) →
      ∃ pu pv pw : ℤ × ℤ,
        q2Val pu = (A.orderedMatrixMutation 1) 0 1 ∧
        q2Val pv = (A.orderedMatrixMutation 1) 1 2 ∧
        q2Val pw = (A.orderedMatrixMutation 1) 2 0 ∧
        pu.1 % 2 = 0 ∧ Int.natAbs pu.2 % 2 = 1 ∧
        pv.1 % 2 = 0 ∧ Int.natAbs pv.2 % 2 = 1 ∧
        pw.1 % 2 = 0 ∧ Int.natAbs pw.2 % 2 = 1 ∧
        |q2Conj pu| < 2 ∧ |q2Conj pv| < 2 ∧ |q2Conj pw| < 2 := by
    rintro A hA hCA ⟨pu, pv, pw, hu, hv, hw, pu1, pu2, pv1, pv2, pw1, pw2, hcu, hcv, hcw⟩
    have hm101 : (A.orderedMatrixMutation 1) 0 1 = -A 0 1 := by simp
    have hm112 : (A.orderedMatrixMutation 1) 1 2 = -A 1 2 := by simp
    have h02 : A 0 2 = -A 2 0 := congr_fun (congr_fun hA 2) 0
    have hskew1 : (A.orderedMatrixMutation 1)ᵀ = -A.orderedMatrixMutation 1 :=
      skewSymm_orderedMatrixMutation hA 1
    have h20' : (A.orderedMatrixMutation 1) 2 0 = -(A.orderedMatrixMutation 1) 0 2 :=
      congr_fun (congr_fun hskew1 0) 2
    have hmul_even : ∀ a b : ℤ × ℤ, a.1 % 2 = 0 → b.1 % 2 = 0 →
        (q2Mul a b).1 % 2 = 0 ∧ Int.natAbs (q2Mul a b).2 % 2 = 0 := fun a b ha hb ↦ by
      obtain ⟨ka, hka⟩ := Int.dvd_of_emod_eq_zero ha
      obtain ⟨kb, hkb⟩ := Int.dvd_of_emod_eq_zero hb
      have hf : (q2Mul a b).1 = 2 * (2 * ka * kb + a.2 * b.2) := by
        simp only [q2Mul, hka, hkb]; ring
      refine ⟨Int.emod_eq_zero_of_dvd ⟨2 * ka * kb + a.2 * b.2, hf⟩, ?_⟩
      have hev : (q2Mul a b).2 = 2 * (ka * b.2 + a.2 * kb) := by
        simp only [q2Mul, hka, hkb]; ring
      have hdvd : (2 : ℕ) ∣ Int.natAbs (q2Mul a b).2 := by
        rw [hev, Int.natAbs_mul]; exact dvd_mul_right _ _
      exact Nat.mod_eq_zero_of_dvd hdvd
    have hC_alt : ∀ (x y z : ℝ), (x > 0 ∧ y > 0) →
        x ^ 2 + y ^ 2 + z ^ 2 - x * y * z = markovConstant (signedQuiverMatrix x y (-z)) := by
      intro x y z ⟨hx, hy⟩
      have hss := skewSymm_signedQuiverMatrix x y (-z)
      rcases lt_or_ge 0 z with hz | hz
      · have hc : (signedQuiverMatrix x y (-z)).IsCyclicWeightedQuiver :=
          (isCyclicWeightedQuiver_fin_three_iff hss).mpr
            (Or.inl ⟨by simpa using hx, by simpa using hy, by simpa using hz⟩)
        rw [markovConstant_of_isCyclic hc, cyclicMarkov_def]
        simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
          signedQuiverMatrix_two_zero, neg_neg, abs_of_pos hx, abs_of_pos hy, abs_of_pos hz]
      · have ha : (signedQuiverMatrix x y (-z)).IsAcyclicWeightedQuiver := by
          rw [← not_isCyclicWeightedQuiver_iff, isCyclicWeightedQuiver_fin_three_iff hss]
          simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
            signedQuiverMatrix_two_zero, neg_neg]
          rintro (⟨_, _, hz'⟩ | ⟨hx', _, _⟩) <;> linarith
        rw [markovConstant_of_isAcyclic ha, acyclicMarkov_def]
        simp only [signedQuiverMatrix_zero_one, signedQuiverMatrix_one_two,
          signedQuiverMatrix_two_zero, neg_neg, abs_of_pos hx, abs_of_pos hy, abs_of_nonpos hz]
        ring
    rcases lt_trichotomy (A 0 1) 0 with hx | hx | hx <;>
      rcases lt_trichotomy (A 1 2) 0 with hy | hy | hy
    · have hc_eq : (-A 0 1) ^ 2 + (-A 1 2) ^ 2 + (-A 2 0) ^ 2 -
          (-A 0 1) * (-A 1 2) * (-A 2 0) = 6 + 2 * Real.sqrt 2 := by
        have hneg_eq : signedQuiverMatrix (-A 0 1) (-A 1 2) (-(-A 2 0)) = -A := by
          have hnegA : (-A)ᵀ = -(-A) := by simp [hA]
          rw [eq_signedQuiverMatrix_of_skewSymm hnegA]
          simp [h02]
        rw [hC_alt (-A 0 1) (-A 1 2) (-A 2 0) ⟨by linarith, by linarith⟩, hneg_eq,
          markovConstant_neg hA, hCA]
      have hconj := q2Conj_markov_eq (A 0 1) (A 1 2) (A 2 0) 1 (Or.inl rfl)
        (by linear_combination hc_eq) pu pv pw hu hv hw
      have hm20 : (A.orderedMatrixMutation 1) 2 0 = A 2 0 + A 0 1 * A 1 2 := by
        rw [h20', A.orderedMatrixMutation_apply_of_ne (by decide) (by decide), h02,
          posPart_eq_zero.mpr hx.le, negPart_eq_neg.mpr hx.le, negPart_eq_neg.mpr hy.le]
        ring
      have hcu' : |q2Conj (-pu)| < 2 := by rwa [q2Conj_neg, abs_neg]
      have hcv' : |q2Conj (-pv)| < 2 := by rwa [q2Conj_neg, abs_neg]
      have hcw' : |q2Conj (pw + q2Mul pu pv)| < 2 := by
        rw [q2Conj_add, q2Conj_mul]
        have heq := abs_q2Conj_lt_two_step (sz := -q2Conj pw) (sx := -q2Conj pu)
          (sy := -q2Conj pv) (by rwa [abs_neg]) (by linear_combination hconj)
        have harg : -q2Conj pu * -q2Conj pv - -q2Conj pw =
            q2Conj pw + q2Conj pu * q2Conj pv := by ring
        rwa [harg] at heq
      obtain ⟨m1, m2⟩ := hmul_even pu pv pu1 pv1
      have hsnd : Int.natAbs (pw + q2Mul pu pv).2 % 2 = 1 := by
        rw [Prod.snd_add]
        have hm2' : (2 : ℤ) ∣ (q2Mul pu pv).2 := by
          rw [← Int.natAbs_dvd_natAbs]; exact_mod_cast Nat.dvd_of_mod_eq_zero m2
        have hpw' : pw.2 % 2 = 1 := by omega
        omega
      exact ⟨-pu, -pv, pw + q2Mul pu pv, by rw [q2Val_neg, hu, hm101],
        by rw [q2Val_neg, hv, hm112], by rw [q2Val_add, q2Val_mul, hu, hv, hw, hm20],
        by simp; omega, by simp [pu2], by simp; omega, by simp [pv2],
        by simp; omega, hsnd, hcu', hcv', hcw'⟩
    · have hm20 : (A.orderedMatrixMutation 1) 2 0 = A 2 0 := by
        rw [h20', A.orderedMatrixMutation_apply_of_ne (by decide) (by decide), h02, hy,
          posPart_zero, negPart_zero, mul_zero, mul_zero, add_zero, sub_zero, neg_neg]
      exact ⟨-pu, -pv, pw, by rw [q2Val_neg, hu, hm101], by rw [q2Val_neg, hv, hm112],
        by rw [hw, hm20], by simp; omega, by simp [pu2], by simp; omega, by simp [pv2],
        pw1, pw2, by rwa [q2Conj_neg, abs_neg], by rwa [q2Conj_neg, abs_neg], hcw⟩
    · have hm20 : (A.orderedMatrixMutation 1) 2 0 = A 2 0 := by
        rw [h20', A.orderedMatrixMutation_apply_of_ne (by decide) (by decide), h02,
          posPart_eq_zero.mpr hx.le, negPart_eq_zero.mpr hy.le, zero_mul, mul_zero, add_zero,
          sub_zero, neg_neg]
      exact ⟨-pu, -pv, pw, by rw [q2Val_neg, hu, hm101], by rw [q2Val_neg, hv, hm112],
        by rw [hw, hm20], by simp; omega, by simp [pu2], by simp; omega, by simp [pv2],
        pw1, pw2, by rwa [q2Conj_neg, abs_neg], by rwa [q2Conj_neg, abs_neg], hcw⟩
    · have hm20 : (A.orderedMatrixMutation 1) 2 0 = A 2 0 := by
        rw [h20', A.orderedMatrixMutation_apply_of_ne (by decide) (by decide), h02, hx,
          posPart_zero, negPart_zero, zero_mul, zero_mul, add_zero, sub_zero, neg_neg]
      exact ⟨-pu, -pv, pw, by rw [q2Val_neg, hu, hm101], by rw [q2Val_neg, hv, hm112],
        by rw [hw, hm20], by simp; omega, by simp [pu2], by simp; omega, by simp [pv2],
        pw1, pw2, by rwa [q2Conj_neg, abs_neg], by rwa [q2Conj_neg, abs_neg], hcw⟩
    · have hm20 : (A.orderedMatrixMutation 1) 2 0 = A 2 0 := by
        rw [h20', A.orderedMatrixMutation_apply_of_ne (by decide) (by decide), h02, hx, hy,
          posPart_zero, negPart_zero, zero_mul, add_zero, sub_zero, neg_neg]
      exact ⟨-pu, -pv, pw, by rw [q2Val_neg, hu, hm101], by rw [q2Val_neg, hv, hm112],
        by rw [hw, hm20], by simp; omega, by simp [pu2], by simp; omega, by simp [pv2],
        pw1, pw2, by rwa [q2Conj_neg, abs_neg], by rwa [q2Conj_neg, abs_neg], hcw⟩
    · have hm20 : (A.orderedMatrixMutation 1) 2 0 = A 2 0 := by
        rw [h20', A.orderedMatrixMutation_apply_of_ne (by decide) (by decide), h02, hx,
          posPart_zero, negPart_zero, zero_mul, zero_mul, add_zero, sub_zero, neg_neg]
      exact ⟨-pu, -pv, pw, by rw [q2Val_neg, hu, hm101], by rw [q2Val_neg, hv, hm112],
        by rw [hw, hm20], by simp; omega, by simp [pu2], by simp; omega, by simp [pv2],
        pw1, pw2, by rwa [q2Conj_neg, abs_neg], by rwa [q2Conj_neg, abs_neg], hcw⟩
    · have hm20 : (A.orderedMatrixMutation 1) 2 0 = A 2 0 := by
        rw [h20', A.orderedMatrixMutation_apply_of_ne (by decide) (by decide), h02,
          posPart_eq_zero.mpr hy.le, negPart_eq_zero.mpr hx.le, mul_zero, zero_mul, add_zero,
          sub_zero, neg_neg]
      exact ⟨-pu, -pv, pw, by rw [q2Val_neg, hu, hm101], by rw [q2Val_neg, hv, hm112],
        by rw [hw, hm20], by simp; omega, by simp [pu2], by simp; omega, by simp [pv2],
        pw1, pw2, by rwa [q2Conj_neg, abs_neg], by rwa [q2Conj_neg, abs_neg], hcw⟩
    · have hm20 : (A.orderedMatrixMutation 1) 2 0 = A 2 0 := by
        rw [h20', A.orderedMatrixMutation_apply_of_ne (by decide) (by decide), h02, hy,
          posPart_zero, negPart_zero, mul_zero, mul_zero, add_zero, sub_zero, neg_neg]
      exact ⟨-pu, -pv, pw, by rw [q2Val_neg, hu, hm101], by rw [q2Val_neg, hv, hm112],
        by rw [hw, hm20], by simp; omega, by simp [pu2], by simp; omega, by simp [pv2],
        pw1, pw2, by rwa [q2Conj_neg, abs_neg], by rwa [q2Conj_neg, abs_neg], hcw⟩
    · have hc_eq : A 0 1 ^ 2 + A 1 2 ^ 2 + A 2 0 ^ 2 - A 0 1 * A 1 2 * A 2 0 =
          6 + 2 * Real.sqrt 2 := by
        rw [hC_alt (A 0 1) (A 1 2) (A 2 0) ⟨hx, hy⟩,
          show signedQuiverMatrix (A 0 1) (A 1 2) (-A 2 0) = A by
            rw [← h02, ← eq_signedQuiverMatrix_of_skewSymm hA], hCA]
      have hconj := q2Conj_markov_eq (A 0 1) (A 1 2) (A 2 0) (-1) (Or.inr rfl)
        (by linear_combination hc_eq) pu pv pw hu hv hw
      have hm20 : (A.orderedMatrixMutation 1) 2 0 = A 2 0 - A 0 1 * A 1 2 := by
        rw [h20', A.orderedMatrixMutation_apply_of_ne (by decide) (by decide), h02,
          posPart_eq_self.mpr hx.le, posPart_eq_self.mpr hy.le, negPart_eq_zero.mpr hx.le]
        ring
      have hcu' : |q2Conj (-pu)| < 2 := by rwa [q2Conj_neg, abs_neg]
      have hcv' : |q2Conj (-pv)| < 2 := by rwa [q2Conj_neg, abs_neg]
      have hcw' : |q2Conj (pw - q2Mul pu pv)| < 2 := by
        rw [q2Conj_sub, q2Conj_mul]
        have heq := abs_q2Conj_lt_two_step (sx := q2Conj pu) (sy := q2Conj pv) (sz := q2Conj pw)
          hcw (by linear_combination hconj)
        simpa [abs_sub_comm] using heq
      obtain ⟨m1, m2⟩ := hmul_even pu pv pu1 pv1
      have hsnd : Int.natAbs (pw - q2Mul pu pv).2 % 2 = 1 := by
        rw [Prod.snd_sub]
        have hm2' : (2 : ℤ) ∣ (q2Mul pu pv).2 := by
          rw [← Int.natAbs_dvd_natAbs]; exact_mod_cast Nat.dvd_of_mod_eq_zero m2
        have hpw' : pw.2 % 2 = 1 := by omega
        omega
      exact ⟨-pu, -pv, pw - q2Mul pu pv, by rw [q2Val_neg, hu, hm101],
        by rw [q2Val_neg, hv, hm112], by rw [q2Val_sub, q2Val_mul, hu, hv, hw, hm20],
        by simp; omega, by simp [pu2], by simp; omega, by simp [pv2],
        by simp; omega, hsnd, hcu', hcv', hcw'⟩
  have hstep : ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3),
      Aᵀ = -A → markovConstant A = 6 + 2 * Real.sqrt 2 →
      (∃ pu pv pw : ℤ × ℤ,
        q2Val pu = A 0 1 ∧ q2Val pv = A 1 2 ∧ q2Val pw = A 2 0 ∧
        pu.1 % 2 = 0 ∧ Int.natAbs pu.2 % 2 = 1 ∧
        pv.1 % 2 = 0 ∧ Int.natAbs pv.2 % 2 = 1 ∧
        pw.1 % 2 = 0 ∧ Int.natAbs pw.2 % 2 = 1 ∧
        |q2Conj pu| < 2 ∧ |q2Conj pv| < 2 ∧ |q2Conj pw| < 2) →
      ∃ pu pv pw : ℤ × ℤ,
        q2Val pu = (A.orderedMatrixMutation k) 0 1 ∧
        q2Val pv = (A.orderedMatrixMutation k) 1 2 ∧
        q2Val pw = (A.orderedMatrixMutation k) 2 0 ∧
        pu.1 % 2 = 0 ∧ Int.natAbs pu.2 % 2 = 1 ∧
        pv.1 % 2 = 0 ∧ Int.natAbs pv.2 % 2 = 1 ∧
        pw.1 % 2 = 0 ∧ Int.natAbs pw.2 % 2 = 1 ∧
        |q2Conj pu| < 2 ∧ |q2Conj pv| < 2 ∧ |q2Conj pw| < 2 := by
    intro A k hA hCA hinv
    rcases hinv with ⟨pu, pv, pw, hu, hv, hw, pu1, pu2, pv1, pv2, pw1, pw2, hcu, hcv, hcw⟩
    fin_cases k
    · let Aσ := A.submatrix perm201 perm201
      have hAσ : Aσᵀ = -Aσ := by rw [transpose_submatrix, hA]; rfl
      have hCAσ : markovConstant Aσ = 6 + 2 * Real.sqrt 2 := by
        simpa only [Aσ, markovConstant_submatrix_equiv hA perm201] using hCA
      have hp0 : perm201 0 = 2 := rfl
      have hp1 : perm201 1 = 0 := rfl
      have hp2 : perm201 2 = 1 := rfl
      have hinvσ : ∃ p1 p2 p3 : ℤ × ℤ,
          q2Val p1 = Aσ 0 1 ∧ q2Val p2 = Aσ 1 2 ∧ q2Val p3 = Aσ 2 0 ∧
          p1.1 % 2 = 0 ∧ Int.natAbs p1.2 % 2 = 1 ∧
          p2.1 % 2 = 0 ∧ Int.natAbs p2.2 % 2 = 1 ∧
          p3.1 % 2 = 0 ∧ Int.natAbs p3.2 % 2 = 1 ∧
          |q2Conj p1| < 2 ∧ |q2Conj p2| < 2 ∧ |q2Conj p3| < 2 :=
        ⟨pw, pu, pv, by simp only [Aσ, submatrix_apply, hp0, hp1, hw],
          by simp only [Aσ, submatrix_apply, hp1, hp2, hu],
          by simp only [Aσ, submatrix_apply, hp2, hp0, hv],
          pw1, pw2, pu1, pu2, pv1, pv2, hcw, hcu, hcv⟩
      obtain ⟨p1, p2, p3, e1, e2, e3, o1, o2, o3, o4, o5, o6, c1, c2, c3⟩ :=
        hstep1 Aσ hAσ hCAσ hinvσ
      have hmut_eq := orderedMatrixMutation_submatrix_equiv perm201 A 1
      rw [hp1] at hmut_eq
      have e1' : q2Val p1 = ((A.orderedMatrixMutation 0).submatrix perm201 perm201) 0 1 := by
        simpa only [Aσ, hmut_eq] using e1
      have e2' : q2Val p2 = ((A.orderedMatrixMutation 0).submatrix perm201 perm201) 1 2 := by
        simpa only [Aσ, hmut_eq] using e2
      have e3' : q2Val p3 = ((A.orderedMatrixMutation 0).submatrix perm201 perm201) 2 0 := by
        simpa only [Aσ, hmut_eq] using e3
      simp only [submatrix_apply, hp0, hp1, hp2] at e1' e2' e3'
      exact ⟨p2, p3, p1, e2', e3', e1', o3, o4, o5, o6, o1, o2, c2, c3, c1⟩
    · exact hstep1 A hA hCA ⟨pu, pv, pw, hu, hv, hw, pu1, pu2, pv1, pv2, pw1, pw2, hcu, hcv, hcw⟩
    · let Aσ := A.submatrix perm120 perm120
      have hAσ : Aσᵀ = -Aσ := by rw [transpose_submatrix, hA]; rfl
      have hCAσ : markovConstant Aσ = 6 + 2 * Real.sqrt 2 := by
        simpa only [Aσ, markovConstant_submatrix_equiv hA perm120] using hCA
      have hp0 : perm120 0 = 1 := rfl
      have hp1 : perm120 1 = 2 := rfl
      have hp2 : perm120 2 = 0 := rfl
      have hinvσ : ∃ p1 p2 p3 : ℤ × ℤ,
          q2Val p1 = Aσ 0 1 ∧ q2Val p2 = Aσ 1 2 ∧ q2Val p3 = Aσ 2 0 ∧
          p1.1 % 2 = 0 ∧ Int.natAbs p1.2 % 2 = 1 ∧
          p2.1 % 2 = 0 ∧ Int.natAbs p2.2 % 2 = 1 ∧
          p3.1 % 2 = 0 ∧ Int.natAbs p3.2 % 2 = 1 ∧
          |q2Conj p1| < 2 ∧ |q2Conj p2| < 2 ∧ |q2Conj p3| < 2 :=
        ⟨pv, pw, pu, by simp only [Aσ, submatrix_apply, hp0, hp1, hv],
          by simp only [Aσ, submatrix_apply, hp1, hp2, hw],
          by simp only [Aσ, submatrix_apply, hp2, hp0, hu],
          pv1, pv2, pw1, pw2, pu1, pu2, hcv, hcw, hcu⟩
      obtain ⟨p1, p2, p3, e1, e2, e3, o1, o2, o3, o4, o5, o6, c1, c2, c3⟩ :=
        hstep1 Aσ hAσ hCAσ hinvσ
      have hmut_eq := orderedMatrixMutation_submatrix_equiv perm120 A 1
      rw [hp1] at hmut_eq
      have e1' : q2Val p1 = ((A.orderedMatrixMutation 2).submatrix perm120 perm120) 0 1 := by
        simpa only [Aσ, hmut_eq] using e1
      have e2' : q2Val p2 = ((A.orderedMatrixMutation 2).submatrix perm120 perm120) 1 2 := by
        simpa only [Aσ, hmut_eq] using e2
      have e3' : q2Val p3 = ((A.orderedMatrixMutation 2).submatrix perm120 perm120) 2 0 := by
        simpa only [Aσ, hmut_eq] using e3
      simp only [submatrix_apply, hp0, hp1, hp2] at e1' e2' e3'
      exact ⟨p3, p1, p2, e3', e1', e2', o5, o6, o1, o2, o3, o4, c3, c1, c2⟩
  have hbase : ∃ pu pv pw : ℤ × ℤ,
      q2Val pu = B₀ 0 1 ∧ q2Val pv = B₀ 1 2 ∧ q2Val pw = B₀ 2 0 ∧
      pu.1 % 2 = 0 ∧ Int.natAbs pu.2 % 2 = 1 ∧
      pv.1 % 2 = 0 ∧ Int.natAbs pv.2 % 2 = 1 ∧
      pw.1 % 2 = 0 ∧ Int.natAbs pw.2 % 2 = 1 ∧
      |q2Conj pu| < 2 ∧ |q2Conj pv| < 2 ∧ |q2Conj pw| < 2 := by
    have hlt2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
    have hsqrt_abs : |Real.sqrt 2| < 2 := by
      rwa [abs_of_pos (Real.sqrt_pos.mpr (by norm_num))]
    refine ⟨(0, 1), (0, 1), (0, -1), by simp [B₀, q2Val], by simp [B₀, q2Val],
      by simp [B₀, q2Val], by decide, by decide, by decide, by decide, by decide, by decide,
      by simpa [q2Conj] using hsqrt_abs,
      by simpa [q2Conj] using hsqrt_abs,
      by simpa [q2Conj] using hsqrt_abs⟩
  suffices ∀ (w : List (Fin 3)) (A : Matrix (Fin 3) (Fin 3) ℝ),
      Aᵀ = -A → markovConstant A = 6 + 2 * Real.sqrt 2 →
      (∃ pu pv pw : ℤ × ℤ,
        q2Val pu = A 0 1 ∧ q2Val pv = A 1 2 ∧ q2Val pw = A 2 0 ∧
        pu.1 % 2 = 0 ∧ Int.natAbs pu.2 % 2 = 1 ∧
        pv.1 % 2 = 0 ∧ Int.natAbs pv.2 % 2 = 1 ∧
        pw.1 % 2 = 0 ∧ Int.natAbs pw.2 % 2 = 1 ∧
        |q2Conj pu| < 2 ∧ |q2Conj pv| < 2 ∧ |q2Conj pw| < 2) →
      ∃ pu pv pw : ℤ × ℤ,
        q2Val pu = (A.orderedMatrixAtWord w) 0 1 ∧
        q2Val pv = (A.orderedMatrixAtWord w) 1 2 ∧
        q2Val pw = (A.orderedMatrixAtWord w) 2 0 ∧
        pu.1 % 2 = 0 ∧ Int.natAbs pu.2 % 2 = 1 ∧
        pv.1 % 2 = 0 ∧ Int.natAbs pv.2 % 2 = 1 ∧
        pw.1 % 2 = 0 ∧ Int.natAbs pw.2 % 2 = 1 ∧
        |q2Conj pu| < 2 ∧ |q2Conj pv| < 2 ∧ |q2Conj pw| < 2 by
    rcases mem_orderedMutationClass_iff.mp hmem with ⟨w, rfl⟩
    exact this w B₀ hB₀_skew hC₀ hbase
  intro w
  induction w with
  | nil => intro A _ _ h; simpa using h
  | cons k w ih =>
    intro A hA hCA hinv
    rw [orderedMatrixAtWord_cons]
    exact ih _ (skewSymm_orderedMatrixMutation hA k)
      ((markovConstant_orderedMatrixMutation hA k).trans hCA) (hstep A k hA hCA hinv)

private lemma abs_q2Val_eq_sqrt_two_of_le_two {p : ℤ × ℤ} (hp1 : p.1 % 2 = 0)
    (hp2 : Int.natAbs p.2 % 2 = 1) (hval : |q2Val p| ≤ 2) (hconj : |q2Conj p| < 2) :
    |q2Val p| = Real.sqrt 2 := by
  have ha2 : |(2 * (p.1 : ℝ))| < 4 := by
    have heq : 2 * (p.1 : ℝ) = q2Val p + q2Conj p := by simp [q2Val, q2Conj]; ring
    rw [heq]
    exact lt_of_le_of_lt (abs_add_le _ _) (by linarith)
  have ha0 : p.1 = 0 := by
    have hp1_abs : |p.1| < 2 := by
      have hreal : (|p.1| : ℝ) < 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at ha2
        simpa [Int.cast_abs] using (by linarith : |(p.1 : ℝ)| < 2)
      exact_mod_cast hreal
    obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero hp1
    have hlt : -2 < p.1 ∧ p.1 < 2 := abs_lt.mp hp1_abs
    omega
  have hb_sq : (p.2 : ℝ) ^ 2 * 2 ≤ 4 := by
    have hsq : q2Val p ^ 2 ≤ 4 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg (q2Val p)]
    rw [q2Val, ha0, Int.cast_zero, zero_add] at hsq
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [hs, mul_pow (p.2 : ℝ) (Real.sqrt 2) 2]
  have hb_abs : Int.natAbs p.2 = 1 := by
    have hnat_sq : Int.natAbs p.2 ^ 2 ≤ 2 := by
      have hcast : ((Int.natAbs p.2 : ℝ) ^ 2) = (p.2 : ℝ) ^ 2 := by
        have hz : ((Int.natAbs p.2 : ℤ) ^ 2) = p.2 ^ 2 := Int.natAbs_sq p.2
        have hre : (((Int.natAbs p.2 : ℤ) ^ 2 : ℤ) : ℝ) = ((p.2 ^ 2 : ℤ) : ℝ) :=
          congrArg Int.cast hz
        simpa only [Int.cast_pow, Int.cast_natCast] using hre
      have hreal : (Int.natAbs p.2 : ℝ) ^ 2 ≤ 2 := by linarith
      exact_mod_cast hreal
    have hlt2 : Int.natAbs p.2 < 2 := by nlinarith
    omega
  rw [q2Val, ha0, Int.cast_zero, zero_add, abs_mul]
  have hpb : |(p.2 : ℝ)| = (Int.natAbs p.2 : ℝ) := by
    have hz : |p.2| = (p.2.natAbs : ℤ) := Int.abs_eq_natAbs p.2
    have hre : ((|p.2| : ℤ) : ℝ) = ((p.2.natAbs : ℤ) : ℝ) := congrArg Int.cast hz
    simp only [Int.cast_abs, Int.cast_natCast] at hre
    exact hre
  rw [hpb, hb_abs, Nat.cast_one, one_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- Step 3(c) irrational-angle-reduction counterexample (`main.tex` lines 719--720):
`B₀ := acyclicQuiverMatrix (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)` is connected,
skew-symmetric, and mutation-acyclic with `markovConstant B₀ = 6 + 2 * Real.sqrt 2 > 4`
(realized by the hyperbolic triangle with rational angles `(π / 4, π / 4, π / 4)`), and every
quiver `B' ∈ B₀.orderedMutationClass` satisfies either:
- `B'.IsAcyclicWeightedQuiver ∧ |B' 0 1| = √2 ∧ |B' 1 2| = √2 ∧ |B' 2 0| = √2` (so in any
  Lorentz geodesic realization `U` of `B'`, all three geodesic pairs intersect at rational angles
  `π / 4` or `3 * π / 4`, never an irrational multiple of `π`), or
- `2 < B'.quiverNorm` (so every Lorentz realization already has an ultraparallel pair in Case 3(a),
  bypassing Case 3(b) altogether). -/
theorem step3c_irrational_reduction_counterexample :
    let B₀ := acyclicQuiverMatrix (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
    B₀ᵀ = -B₀ ∧ B₀.IsConnectedWeightedQuiver ∧ B₀.IsMutationAcyclic ∧
      4 < markovConstant B₀ ∧
      (∀ B' ∈ B₀.orderedMutationClass,
        (B'.IsAcyclicWeightedQuiver ∧
          |B' 0 1| = Real.sqrt 2 ∧ |B' 1 2| = Real.sqrt 2 ∧ |B' 2 0| = Real.sqrt 2) ∨
        2 < B'.quiverNorm) ∧
      (∀ B' ∈ B₀.orderedMutationClass, ∀ U : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2),
        IsLorentzQuiverRealization U B' → B'.quiverNorm ≤ 2 →
          ∀ i j : Fin 3, i ≠ j →
            |lorentzForm (U i) (U j)| = Real.cos (Real.pi / 4) ∧
            (lorentzForm (U i) (U j) = Real.cos (Real.pi / 4) ∨
              lorentzForm (U i) (U j) = Real.cos (3 * Real.pi / 4)) ∧
            ¬ Irrational (Real.arccos (lorentzForm (U i) (U j)) / Real.pi)) := by
  dsimp only
  let B₀ := acyclicQuiverMatrix (Real.sqrt 2) (Real.sqrt 2) (Real.sqrt 2)
  have hskew : B₀ᵀ = -B₀ := skewSymm_acyclicQuiverMatrix _ _ _
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hacyc : B₀.IsAcyclicWeightedQuiver :=
    isAcyclicWeightedQuiver_acyclicQuiverMatrix hs2_pos.le hs2_pos.le (Real.sqrt 2)
  have hconn : B₀.IsConnectedWeightedQuiver := by
    rw [isConnectedWeightedQuiver_fin_three_iff hskew]
    simp [midWeight_def, maxWeight_def, minWeight_def, B₀, abs_of_pos hs2_pos, hs2_pos]
  have hC4 : 4 < markovConstant B₀ := by
    rw [markovConstant_of_isAcyclic hacyc, acyclicMarkov_def]
    simp only [B₀, acyclicQuiverMatrix_zero_one, acyclicQuiverMatrix_one_two,
      acyclicQuiverMatrix_two_zero, abs_neg, abs_of_pos hs2_pos]
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 2]
  have hdich : ∀ B' ∈ B₀.orderedMutationClass,
      (B'.IsAcyclicWeightedQuiver ∧
        |B' 0 1| = Real.sqrt 2 ∧ |B' 1 2| = Real.sqrt 2 ∧ |B' 2 0| = Real.sqrt 2) ∨
      2 < B'.quiverNorm := by
    intro B' hB'
    by_cases hnorm : B'.quiverNorm ≤ 2
    · left
      have hB'_skew : B'ᵀ = -B' := skewSymm_of_mem_orderedMutationClass hskew hB'
      obtain ⟨pu, pv, pw, hu, hv, hw, pu1, pu2, pv1, pv2, pw1, pw2, hcu, hcv, hcw⟩ :=
        sqrt_two_orbit_invariant hB'
      have e01 : |B' 0 1| = Real.sqrt 2 := by
        rw [← hu]
        exact abs_q2Val_eq_sqrt_two_of_le_two pu1 pu2
          (by rw [hu]; exact (B'.abs_apply_le_quiverNorm 0 1).trans hnorm) hcu
      have e12 : |B' 1 2| = Real.sqrt 2 := by
        rw [← hv]
        exact abs_q2Val_eq_sqrt_two_of_le_two pv1 pv2
          (by rw [hv]; exact (B'.abs_apply_le_quiverNorm 1 2).trans hnorm) hcv
      have e20 : |B' 2 0| = Real.sqrt 2 := by
        rw [← hw]
        exact abs_q2Val_eq_sqrt_two_of_le_two pw1 pw2
          (by rw [hw]; exact (B'.abs_apply_le_quiverNorm 2 0).trans hnorm) hcw
      have hacyc' : B'.IsAcyclicWeightedQuiver := by
        rw [← not_isCyclicWeightedQuiver_iff]
        intro hcyc'
        have hC_eq : markovConstant B' = markovConstant B₀ :=
          markovConstant_of_mem_orderedMutationClass hskew hB'
        rw [markovConstant_of_isCyclic hcyc', cyclicMarkov_def, e01, e12, e20] at hC_eq
        have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hcube : Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 = 2 * Real.sqrt 2 := by
          rw [← sq, hs]
        have hC_b0 : markovConstant B₀ = 6 + 2 * Real.sqrt 2 := by
          rw [markovConstant_of_isAcyclic hacyc, acyclicMarkov_def]
          simp only [B₀, acyclicQuiverMatrix_zero_one, acyclicQuiverMatrix_one_two,
            acyclicQuiverMatrix_two_zero, abs_neg, abs_of_pos hs2_pos]
          nlinarith [hs, hcube]
        have h_eq : Real.sqrt 2 ^ 2 + Real.sqrt 2 ^ 2 + Real.sqrt 2 ^ 2 -
            Real.sqrt 2 * Real.sqrt 2 * Real.sqrt 2 = 6 - 2 * Real.sqrt 2 := by
          nlinarith [hs, hcube]
        linarith
      exact ⟨hacyc', e01, e12, e20⟩
    · exact Or.inr (lt_of_not_ge hnorm)
  refine ⟨hskew, hconn, hacyc.isMutationAcyclic, hC4, hdich, fun B' hB' U hreal hnorm i j hij ↦ ?_⟩
  have hB'_skew : B'ᵀ = -B' := skewSymm_of_mem_orderedMutationClass hskew hB'
  obtain ⟨_, e01, e12, e20⟩ := (hdich B' hB').resolve_right (not_lt.mpr hnorm)
  have habs_bij : |B' i j| = Real.sqrt 2 := by
    have s10 : B' 1 0 = -B' 0 1 := congr_fun (congr_fun hB'_skew 0) 1
    have s21 : B' 2 1 = -B' 1 2 := congr_fun (congr_fun hB'_skew 1) 2
    have s02 : B' 0 2 = -B' 2 0 := congr_fun (congr_fun hB'_skew 2) 0
    fin_cases i <;> fin_cases j <;> dsimp at hij ⊢ <;>
      first | exact absurd rfl hij | simp [s10, s21, s02, e01, e12, e20]
  have habs_l : |lorentzForm (U i) (U j)| = Real.cos (Real.pi / 4) := by
    have hw := hreal.abs_apply_eq hB'_skew hij
    rw [habs_bij, spacelikeNormalWeight_def, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hw
    rw [Real.cos_pi_div_four]
    linarith
  have hcos3 : Real.cos (3 * Real.pi / 4) = -Real.cos (Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub]
  have hdisj : lorentzForm (U i) (U j) = Real.cos (Real.pi / 4) ∨
      lorentzForm (U i) (U j) = Real.cos (3 * Real.pi / 4) := by
    rcases abs_choice (lorentzForm (U i) (U j)) with h | h
    · left; linarith
    · right; rw [hcos3]; linarith
  have hnot_irr : ¬ Irrational (Real.arccos (lorentzForm (U i) (U j)) / Real.pi) := by
    intro hirr
    rcases hdisj with heq | heq
    · have harc : Real.arccos (lorentzForm (U i) (U j)) = Real.pi / 4 := by
        rw [heq]; exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
      rw [harc, show (Real.pi / 4) / Real.pi = ((1 / 4 : ℚ) : ℝ) by
        field_simp [Real.pi_ne_zero]; norm_num] at hirr
      exact Rat.not_irrational (1 / 4) hirr
    · have harc : Real.arccos (lorentzForm (U i) (U j)) = 3 * Real.pi / 4 := by
        rw [heq]; exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
      rw [harc, show (3 * Real.pi / 4) / Real.pi = ((3 / 4 : ℚ) : ℝ) by
        push_cast; field_simp [Real.pi_ne_zero]] at hirr
      exact Rat.not_irrational (3 / 4) hirr
  exact ⟨habs_l, hdisj, hnot_irr⟩

/-! ### 3. Assembled Alternative Geometric Proofs of Proposition 1.2 and Theorem 1.1 -/

/-- Alternative geometric proof of Proposition 1.2 (`main.tex` lines 645--722): assembled purely
from the Section 3 geometric models (`MutationCyclicRealization` + Cases 1--3 of
`GeodesicReflectionRealization`), without importing `MainCriteria`. -/
theorem isMutationBounded_iff_isMutationAcyclic_and_markovConstant_le_four_geometric
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver)
    (hnM : ¬ IsMarkovQuiver B) :
    B.IsMutationBounded ↔ B.IsMutationAcyclic ∧ markovConstant B ≤ 4 := by
  by_cases hacyc : B.IsMutationAcyclic
  · rcases lt_trichotomy (markovConstant B) 4 with hC_lt | hC_eq | hC_gt
    · exact ⟨fun _ ↦ ⟨hacyc, hC_lt.le⟩,
        fun _ ↦ (isMutationBounded_of_markovConstant_lt_four_geometric hB hacyc hC_lt).2⟩
    · exact ⟨fun _ ↦ ⟨hacyc, hC_eq.le⟩,
        fun _ ↦ (isMutationBounded_of_markovConstant_eq_four_geometric hB hacyc hC_eq).2⟩
    · have hunbdd := not_isMutationBounded_of_four_lt_markovConstant_geometric hB hconn hC_gt
      exact ⟨fun hbdd ↦ absurd hbdd hunbdd, fun ⟨_, hle⟩ ↦ absurd hle (not_le_of_gt hC_gt)⟩
  · have hm := (isMutationBounded_iff_of_not_isMutationAcyclic_geometric hB hacyc).1
    exact ⟨fun hbdd ↦ absurd (hm.mp hbdd) hnM, fun ⟨ha, _⟩ ↦ absurd ha hacyc⟩

/-- Alternative geometric proof of Theorem 1.1 (`main.tex` lines 645--722):
assembled purely from the Section 3 geometric models (`MutationCyclicRealization` + Cases 1--3 of
`GeodesicReflectionRealization`), without importing `MainCriteria`. -/
theorem isMutationBounded_iff_quiverNorm_le_two_and_markovConstant_le_four_geometric
    {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : Bᵀ = -B) (hconn : B.IsConnectedWeightedQuiver) :
    B.IsMutationBounded ↔ B.quiverNorm ≤ 2 ∧ markovConstant B ≤ 4 := by
  by_cases hacyc : B.IsMutationAcyclic
  · rcases lt_trichotomy (markovConstant B) 4 with hC_lt | hC_eq | hC_gt
    · obtain ⟨hmcn, hbdd⟩ := isMutationBounded_of_markovConstant_lt_four_geometric hB hacyc hC_lt
      have hnorm : B.quiverNorm ≤ 2 := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        exact B.ennreal_ofReal_quiverNorm_le_mutationClassNorm.trans hmcn
      exact ⟨fun _ ↦ ⟨hnorm, hC_lt.le⟩, fun _ ↦ hbdd⟩
    · obtain ⟨hmcn, hbdd⟩ := isMutationBounded_of_markovConstant_eq_four_geometric hB hacyc hC_eq
      have hnorm : B.quiverNorm ≤ 2 := by
        rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        exact B.ennreal_ofReal_quiverNorm_le_mutationClassNorm.trans hmcn
      exact ⟨fun _ ↦ ⟨hnorm, hC_eq.le⟩, fun _ ↦ hbdd⟩
    · have hunbdd := not_isMutationBounded_of_four_lt_markovConstant_geometric hB hconn hC_gt
      exact ⟨fun hbdd ↦ absurd hbdd hunbdd, fun ⟨_, hle⟩ ↦ absurd hle (not_le_of_gt hC_gt)⟩
  · exact (isMutationBounded_iff_of_not_isMutationAcyclic_geometric hB hacyc).2

end Papers.arxiv_2505_16955
