module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slade Sanderson, "Superoptimal continued
   fractions", arXiv:2508.19743v2, https://arxiv.org/abs/2508.19743, DOI:
   https://doi.org/10.1090/proc/17626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Cylinders
public import Papers.arxiv_2508_19743.Superoptimal

import Mathlib.RingTheory.Int.Basic

/-!
# Jump Continued Fractions and Fibonacci Continued Fractions

Formalizes Section 3.1 (`\label{Jump continued fractions}`) and Section 3.1.1
(`\label{Fibonacci continued fractions}`) of S. Sanderson, *Superoptimal continued fractions*
(`arXiv:2508.19743v2`), with the 1D factor dynamics and generalized `J_A` theorem in `JumpFactor`
and Example 3.2 (`\label{eg: jump}`) in `JumpExample`:

1. **Jump regions and `(1 / b, log 2 / log (1 + 1 / b))`-superoptimality**: defines the jump strip
   `jumpRegion b = [0, 1) × [0, 1 / b]`, computes its `nakadaMeasure`, verifies null frontier and
   approximation-coefficient inclusion, derives almost-everywhere superoptimality from
   `ae_isSuperoptimal_inducedContraction`, and proves the strict speed improvement
   `log 2 / log (3 / 2) > log 2 / log φ` over Bosma's optimal continued fraction for `b = 2`.
2. **Symbolic word notation and jump partition regions (`\eqref{Delta_W}`, `\eqref{Delta_W(a)}`)**:
   defines `IsJumpWord`, `wordNum`, `wordDen`, `jumpRegionWord`, and `jumpRegionWordDigit`; proves
   rational evaluation `finEvalList 0 W = wordNum W / wordDen W`, coprimality, block-matrix
   identification, nesting inclusions, and exact symbolic digit characterizations.
3. **Induced dynamics and GCF coefficients (`\eqref{G_Delta,M_Delta}`,
   `\eqref{alpha_Delta,beta_Delta-fib}`)**: evaluates `hittingTime`, `inducedNakadaMap`,
   `inducedMatrix`, `inducedAlpha`, and `inducedBeta` on `jumpRegionWordDigit b W a` under the
   sharp initial-coordinate guard repairing Source Erratum 2.
4. **One-dimensional factor measure**: identifies the first-coordinate pushforward
   `Measure.map Prod.fst (inducedNakadaMeasure (jumpRegion b))` as the generalized Gauss measure
   with density `1 / (log (1 + 1 / b) * (b + x))` on `[0, 1)`.
5. **Fibonacci continued fractions (`b = 2`, `\eqref{M_Delta-fib}`–`\eqref{Delta_W(a)-fib}`)**:
   specializes to `fibWord n = List.replicate n 1`, proves the Fibonacci matrix-power identity,
   explicit region interval formulas, the floor characterization
   `⌊(F_{n-1} - F_n x) / (F_{n+1} x - F_n)⌋ = a`, and the domain characterization
   `EntersInfinitelyOften (jumpRegion 2) (x, 0) ↔ ∀ n, gaussMap^[n] x ≠ φ⁻¹` together with its
   consequence for every transcendental `x ∈ (0, 1)`.

## Main declarations

- **Jump strip & superoptimality**: `jumpRegion`, `jumpRegion_def`,
  `measurableSet_jumpRegion`, `jumpRegion_subset_nakadaDomain`,
  `nakadaMeasure_frontier_jumpRegion`,
  `nakadaMeasure_real_jumpRegion`,
  `jumpRegion_subset_approxFunc_preimage`,
  `ae_isSuperoptimal_jumpCF`, `jumpCF_two_faster_than_optimalCF`.
- **Symbolic words & partition regions**: `IsJumpWord`, `wordNum`,
  `wordDen`, `wordNum_div_wordDen_eq_finEvalList`,
  `coprime_wordNum_wordDen`, `wordDen_pos`,
  `cfBlockMatrix_eq_wordMatrix`, `jumpRegionWord`,
  `jumpRegionWordDigit`, `jumpRegionWordDigit_subset_jumpRegionWord`,
  `jumpRegionWord_subset_jumpRegion`,
  `mem_jumpRegionWord_iff_of_irrational`,
  `mem_jumpRegionWordDigit_iff_of_irrational`,
  `cfDigit_of_mem_jumpRegionWordDigit`.
- **Induced jump dynamics & factor measure**: `hittingTime_jumpRegion_eq`,
  `inducedNakadaMap_jumpRegion_eq`, `inducedMatrix_jumpRegion_eq`,
  `inducedAlpha_jumpRegion_eq`, `inducedBeta_jumpRegion_eq`,
  `map_fst_inducedNakadaMeasure_jumpRegion`.
- **Fibonacci continued fractions**: `fibWord`, `fibRegion`,
  `fibRegionDigit`, `fibPrev`, `wordNum_fibWord`,
  `wordDen_fibWord`, `wordNum_fibWord_append`,
  `wordDen_fibWord_append`, `fibStepMatrix_pow_mul`,
  `inducedMatrix_fib_eq`, `fibRegion_eq_even`,
  `fibRegion_eq_odd`, `fibRegionDigit_eq_even`,
  `fibRegionDigit_eq_odd`, `fibRegionDigit_eq_floor`,
  `entersInfinitelyOften_fib_iff_not_preimage_inv_goldenRatio`,
  `entersInfinitelyOften_fib_of_transcendental`.
- **Witnesses**: `jumpCF_erratum_guard_witness`,
  `fibCF_joint_nonvacuity_witness`.

## Source correspondence

From `superoptimal_continued_fractions.tex`:

- `\label{Jump continued fractions}` (lines 404–459): `jumpRegion`,
  `ae_isSuperoptimal_jumpCF`, `jumpCF_two_faster_than_optimalCF`,
  `IsJumpWord`, `wordNum`, `wordDen`,
  `jumpRegionWord` (`\label{Delta_W}`),
  `jumpRegionWordDigit` (`\label{Delta_W(a)}`),
  `hittingTime_jumpRegion_eq` / `inducedNakadaMap_jumpRegion_eq` /
  `inducedMatrix_jumpRegion_eq` (`\label{G_Delta,M_Delta}`),
  `inducedAlpha_jumpRegion_eq` / `inducedBeta_jumpRegion_eq`
  (`\label{alpha_Delta,beta_Delta-fib}`),
  `map_fst_inducedNakadaMeasure_jumpRegion` (1D factor remark).
- `\label{Fibonacci continued fractions}` (lines 462–514): `fibWord`,
  `fibRegion`, `fibRegionDigit`,
  `inducedMatrix_fib_eq` (`\label{M_Delta-fib}`),
  `fibRegion_eq_even` / `fibRegion_eq_odd` (`\label{Delta_n-fib}`),
  `fibRegionDigit_eq_even` / `fibRegionDigit_eq_odd` /
  `fibRegionDigit_eq_floor` (`\label{Delta_W(a)-fib}`),
  `entersInfinitelyOften_fib_iff_not_preimage_inv_goldenRatio`,
  `entersInfinitelyOften_fib_of_transcendental`.
-/

@[expose] public section

open Filter Function GenContFract MeasureTheory Set Topology
open scoped ENNReal Matrix Polynomial

namespace Papers.arxiv_2508_19743

/-! ### 1. Jump Region `Δ = [0, 1) × [0, 1 / b]` and Superoptimality -/

section JumpRegion

/-- The jump-transformation inducing strip `Δ = [0, 1) × [0, 1 / b]` for integer parameter `b`. -/
noncomputable def jumpRegion (b : ℕ) : Set (ℝ × ℝ) :=
  Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / (b : ℝ))

/-- Definitional unfolding of `jumpRegion`. -/
theorem jumpRegion_def (b : ℕ) :
    jumpRegion b = Ico (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / (b : ℝ)) := rfl

@[simp, grind =]
theorem mem_jumpRegion_iff {b : ℕ} {z : ℝ × ℝ} :
    z ∈ jumpRegion b ↔ (0 ≤ z.1 ∧ z.1 < 1) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1 / (b : ℝ)) := by
  simp [jumpRegion_def]

/-- Borel measurability of `jumpRegion b`. -/
theorem measurableSet_jumpRegion (b : ℕ) : MeasurableSet (jumpRegion b) :=
  measurableSet_Ico.prod measurableSet_Icc

/-- For `1 ≤ b`, `jumpRegion b` is contained in Nakada's domain `Ω = [0, 1) × [0, 1]`. -/
theorem jumpRegion_subset_nakadaDomain {b : ℕ} (hb : 1 ≤ b) : jumpRegion b ⊆ nakadaDomain := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  exact prod_mono Subset.rfl (Icc_subset_Icc_right (div_le_one_of_le₀ hb1 (by positivity)))

/-- The topological frontier of `jumpRegion b` is null for `nakadaMeasure`. -/
theorem nakadaMeasure_frontier_jumpRegion (b : ℕ) :
    nakadaMeasure (frontier (jumpRegion b)) = 0 := by
  rw [nakadaMeasure_eq_zero_iff]
  refine measure_mono_null inter_subset_left ?_
  rw [jumpRegion_def, frontier_prod_eq, closure_Ico zero_lt_one.ne, isClosed_Icc.closure_eq,
    frontier_Ico zero_lt_one]
  have hfr_y : (volume : Measure ℝ) (frontier (Icc (0 : ℝ) (1 / (b : ℝ)))) = 0 := by
    by_cases h0 : (0 : ℝ) ≤ 1 / (b : ℝ)
    · rw [frontier_Icc h0]
      exact ((Set.countable_singleton (1 / (b : ℝ))).insert 0).measure_zero volume
    · rw [Icc_eq_empty h0, frontier_empty, measure_empty]
  have hfr_x : (volume : Measure ℝ) ({0, 1} : Set ℝ) = 0 :=
    ((Set.countable_singleton (1 : ℝ)).insert 0).measure_zero volume
  refine measure_union_null ?_ ?_
  · rw [Measure.volume_eq_prod, Measure.prod_prod, hfr_y, mul_zero]
  · rw [Measure.volume_eq_prod, Measure.prod_prod, hfr_x, zero_mul]

/-- Exact Nakada measure `ν̄_G(jumpRegion b) = log (1 + 1 / b) / log 2` for `1 ≤ b`. -/
theorem nakadaMeasure_real_jumpRegion {b : ℕ} (hb : 1 ≤ b) :
    nakadaMeasure.real (jumpRegion b) = Real.log (1 + 1 / (b : ℝ)) / Real.log 2 := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  rw [jumpRegion_def,
    nakadaMeasure_real_Ico_prod_Icc zero_le_one le_rfl (by positivity)
      (div_le_one_of_le₀ hb1 (by positivity)), one_mul]

/-- Every point of `jumpRegion b` satisfies `0 ≤ approxFunc z ≤ 1 / b`. -/
theorem jumpRegion_subset_approxFunc_preimage (b : ℕ) :
    jumpRegion b ⊆ approxFunc ⁻¹' Icc (0 : ℝ) (1 / (b : ℝ)) := fun _ hz ↦
  ⟨approxFunc_nonneg hz.1.1 hz.2.1, (approxFunc_le_snd hz.1.1 hz.2.1).trans hz.2.2⟩

/-- **Jump continued-fraction superoptimality**: for every integer `b > 1` and Lebesgue-almost
every `x ∈ (0, 1)`, the orbit of `(x, 0)` enters `jumpRegion b` infinitely often and its induced
contraction is `(1 / b, log 2 / log (1 + 1 / b))`-superoptimal. -/
theorem ae_isSuperoptimal_jumpCF {b : ℕ} (hb : 1 < b) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      EntersInfinitelyOften (jumpRegion b) (x, 0) ∧
        IsSuperoptimal (1 / (b : ℝ)) (Real.log 2 / Real.log (1 + 1 / (b : ℝ))) x
          (inducedContraction (jumpRegion b) x) := by
  have hb1 : 1 ≤ b := le_of_lt hb
  have hb_pos : (0 : ℝ) < b := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.log (1 + 1 / (b : ℝ)) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hmeas := nakadaMeasure_real_jumpRegion hb1
  exact ae_isSuperoptimal_inducedContraction (div_pos hlog2 hlogb)
    (nakadaMeasure_frontier_jumpRegion b) (jumpRegion_subset_approxFunc_preimage b)
    (hmeas ▸ div_pos hlogb hlog2) (by rw [hmeas, one_div_div])

/-- **Speed comparison with Bosma's optimal continued fraction**: for `b = 2`, the jump continued
fraction converges strictly faster than the optimal continued fraction (`log 2 / log (3 / 2) >
log 2 / log φ`). -/
theorem jumpCF_two_faster_than_optimalCF :
    Real.log 2 / Real.log (3 / 2 : ℝ) > Real.log 2 / Real.log Real.goldenRatio := by
  have h4 : (2 : ℝ) < √5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h32_lt_phi : (3 / 2 : ℝ) < Real.goldenRatio := by rw [Real.goldenRatio]; linarith
  exact div_lt_div_of_pos_left (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
    (Real.log_lt_log (by norm_num) h32_lt_phi)

end JumpRegion

/-! ### 2. Symbolic Words, `p(W)`, `q(W)`, and Jump Partition Regions -/

section SymbolicWords

/-- Predicate asserting that `W` belongs to the jump alphabet `𝒲_b = {1, …, b - 1}^*`. -/
def IsJumpWord (b : ℕ) (W : List ℕ) : Prop :=
  ∀ w ∈ W, 1 ≤ w ∧ w < b

/-- Definitional unfolding of `IsJumpWord`. -/
theorem isJumpWord_def (b : ℕ) (W : List ℕ) :
    IsJumpWord b W ↔ ∀ w ∈ W, 1 ≤ w ∧ w < b := Iff.rfl

@[simp]
theorem isJumpWord_nil (b : ℕ) : IsJumpWord b [] := by simp [isJumpWord_def]

@[simp, grind =]
theorem isJumpWord_cons {b w : ℕ} {W : List ℕ} :
    IsJumpWord b (w :: W) ↔ (1 ≤ w ∧ w < b) ∧ IsJumpWord b W := by simp [isJumpWord_def]

/-- Reduced numerator `p(W)` of `[0; W]`, with `p([]) = 0` and `p(w :: t) = K(t)`. -/
def wordNum : List ℕ → ℕ
  | [] => 0
  | _ :: t => continuant t

/-- Definitional unfolding of `wordNum`. -/
theorem wordNum_def (W : List ℕ) :
    wordNum W = match W with | [] => 0 | _ :: t => continuant t := by cases W <;> rfl

@[simp, grind =] theorem wordNum_nil : wordNum [] = 0 := rfl
@[simp, grind =] theorem wordNum_cons (w : ℕ) (t : List ℕ) : wordNum (w :: t) = continuant t := rfl
@[grind =] theorem wordNum_singleton (w : ℕ) : wordNum [w] = 1 := by simp [wordNum_cons]

/-- Reduced denominator `q(W)` of `[0; W]`, equal to the Euler continuant `K(W)`. -/
def wordDen (W : List ℕ) : ℕ := continuant W

/-- Definitional unfolding of `wordDen`. -/
theorem wordDen_def (W : List ℕ) : wordDen W = continuant W := rfl

@[simp, grind =] theorem wordDen_nil : wordDen [] = 1 := by simp [wordDen_def]
@[simp, grind =] theorem wordDen_singleton (w : ℕ) : wordDen [w] = w := by simp [wordDen_def]

/-- Positivity `0 < wordDen W` for any word `W` of positive integers. -/
theorem wordDen_pos {W : List ℕ} (hW : ∀ w ∈ W, 1 ≤ w) : 0 < wordDen W := continuant_pos hW

/-- Right-append recurrence `q(W ++ [a, c]) = c * q(W ++ [a]) + q(W)`. -/
theorem wordDen_append_two (W : List ℕ) (a c : ℕ) :
    wordDen (W ++ [a, c]) = c * wordDen (W ++ [a]) + wordDen W := by
  rw [wordDen_def, wordDen_def, wordDen_def, continuant_concat_two, mul_comm]

/-- Right-append recurrence `p(W ++ [a, c]) = c * p(W ++ [a]) + p(W)`. -/
theorem wordNum_append_two (W : List ℕ) (a c : ℕ) :
    wordNum (W ++ [a, c]) = c * wordNum (W ++ [a]) + wordNum W := by
  cases W with
  | nil => simp [wordNum_def]
  | cons w t => simp only [List.cons_append, wordNum_cons, continuant_concat_two, mul_comm]

private lemma natCast_continuant {R : Type*} [CommSemiring R] (l : List ℕ) :
    ((continuant l : ℕ) : R) = continuant (l.map (Nat.cast : ℕ → R)) := by
  simpa [Function.comp_def] using map_continuant (Nat.castRingHom R) l

/-- Exact rational evaluation `wordNum W / wordDen W = finEvalList 0 W` for positive-digit words. -/
theorem wordNum_div_wordDen_eq_finEvalList {W : List ℕ} (hW : ∀ w ∈ W, 1 ≤ w) :
    (wordNum W : ℝ) / (wordDen W : ℝ) = finEvalList 0 W := by
  rw [finEvalList_eq_div_continuant 0 hW, Int.cast_zero, wordDen_def, natCast_continuant (R := ℝ)]
  congr 1
  cases W with
  | nil => simp
  | cons w t =>
    rw [wordNum_cons, List.map_cons, continuant_cons_cons, zero_mul, zero_add,
      natCast_continuant (R := ℝ)]

/-- Universal coprimality `Nat.Coprime (wordNum W) (wordDen W)` for every word `W`. -/
theorem coprime_wordNum_wordDen (W : List ℕ) : Nat.Coprime (wordNum W) (wordDen W) := by
  cases W with
  | nil => simp
  | cons w t =>
    rw [wordNum_cons, wordDen_def]
    have hcop : IsCoprime ((continuant (w :: t) : ℕ) : ℤ) ((continuant t : ℕ) : ℤ) := by
      rw [natCast_continuant (R := ℤ), natCast_continuant (R := ℤ), List.map_cons]
      exact isCoprime_continuant_cons (w : ℤ) (t.map (Nat.cast : ℕ → ℤ))
    have hnat := Int.isCoprime_iff_nat_coprime.mp hcop.symm
    simpa only [Int.natAbs_natCast] using hnat

private def wordSeq (W : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => W.getD i 1

private lemma wordSeq_getD {W : List ℕ} {i : ℕ} (hi : i < W.length) :
    wordSeq W (i + 1) = W[i] := by simp [wordSeq, hi]

private lemma list_Ico_one_eq_map (n : ℕ) :
    List.Ico 1 (n + 1) = (List.range n).map (· + 1) := by
  rw [show List.Ico 1 (n + 1) = List.Ico (0 + 1) (n + 1) from rfl,
    ← List.Ico.map_add, List.Ico.zero_bot]
  simp [add_comm]

private lemma cfDenSeq_eq_wordDen {f : ℕ → ℕ} {W : List ℕ}
    (hf : ∀ i (hi : i < W.length), f (i + 1) = W[i]) :
    cfDenSeq f W.length = wordDen W := by
  rw [cfDenSeq_eq_continuant, wordDen_def]
  congr 1
  refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  have hi : i < W.length := by simpa using h1
  simpa using hf i hi

private lemma cfNumSeqInt_zero_eq_wordNum {f : ℕ → ℕ} {W : List ℕ}
    (hf : ∀ i (hi : i < W.length), f (i + 1) = W[i]) :
    cfNumSeqInt 0 f W.length = (wordNum W : ℤ) := by
  rw [cfNumSeqInt_eq_continuant]
  cases W with
  | nil => simp
  | cons w t =>
    have hmap : (List.range (w :: t).length).map (fun i ↦ (f (i + 1) : ℤ)) =
        (w : ℤ) :: t.map (Nat.cast : ℕ → ℤ) := by
      refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
      have hi : i < (w :: t).length := by simpa using h1
      simp only [List.getElem_map, List.getElem_range]
      rw [hf i hi]
      cases i with | zero => rfl | succ _ => simp
    rw [hmap, continuant_cons_cons, zero_mul, zero_add, wordNum_cons, natCast_continuant (R := ℤ)]

private lemma cfMatrixProd_word_eq (W : List ℕ) (a : ℕ) :
    cfMatrixProd ((W ++ [a]).map (Nat.cast : ℕ → ℤ)) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (wordNum W : ℤ)
        | 0, 1 => (wordNum (W ++ [a]) : ℤ)
        | 1, 0 => (wordDen W : ℤ)
        | 1, 1 => (wordDen (W ++ [a]) : ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply]
  · cases W with
    | nil => simp
    | cons w t =>
      rw [List.cons_append, List.map_cons, List.map_append, List.map_singleton,
        ← List.cons_append, cfMatrixProd_zero_zero, wordNum_cons, natCast_continuant (R := ℤ)]
  · cases W with
    | nil => simp
    | cons w t =>
      rw [List.cons_append, List.map_cons, cfMatrixProd_zero_one, wordNum_cons,
        natCast_continuant (R := ℤ)]
  · rw [List.map_append, List.map_singleton, cfMatrixProd_one_zero, wordDen_def,
      natCast_continuant (R := ℤ)]
  · rw [cfMatrixProd_one_one, wordDen_def, natCast_continuant (R := ℤ)]

/-- Word-matrix formula: for any digit sequence `f : ℕ → ℕ` whose first `W.length + 1` digits
agree with `W ++ [a]`, the block matrix `cfBlockMatrix (fun i ↦ (f i : ℤ)) 1 (W.length + 1)`
equals `[[p(W), p(W ++ [a])], [q(W), q(W ++ [a])]]`. -/
theorem cfBlockMatrix_eq_wordMatrix {f : ℕ → ℕ} {W : List ℕ} {a : ℕ}
    (hW : ∀ i (hi : i < W.length), f (i + 1) = W[i]) (ha : f (W.length + 1) = a) :
    cfBlockMatrix (fun i ↦ (f i : ℤ)) 1 (W.length + 1) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (wordNum W : ℤ)
        | 0, 1 => (wordNum (W ++ [a]) : ℤ)
        | 1, 0 => (wordDen W : ℤ)
        | 1, 1 => (wordDen (W ++ [a]) : ℤ) := by
  have hlist : (List.Ico 1 (W.length + 1 + 1)).map (fun i ↦ (f i : ℤ)) =
      (W ++ [a]).map (Nat.cast : ℕ → ℤ) := by
    rw [list_Ico_one_eq_map (W.length + 1), List.map_map]
    refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
    have hi : i < W.length + 1 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, Function.comp_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [List.getElem_append_left hlt, hW i hlt]
    · simp [ha]
  rw [cfBlockMatrix_def, hlist, cfMatrixProd_word_eq]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Word partition region `Δ_W = (p(W) / q(W), p(W ++ [b]) / q(W ++ [b])] × [0, 1 / b]` (even `|W|`)
or `[p(W ++ [b]) / q(W ++ [b]), p(W) / q(W)) × [0, 1 / b]` (odd `|W|`) inside `jumpRegion b`. -/
noncomputable def jumpRegionWord (b : ℕ) (W : List ℕ) : Set (ℝ × ℝ) :=
  if Even W.length then
    Ioc ((wordNum W : ℝ) / wordDen W) ((wordNum (W ++ [b]) : ℝ) / wordDen (W ++ [b])) ×ˢ
      Icc (0 : ℝ) (1 / (b : ℝ))
  else
    Ico ((wordNum (W ++ [b]) : ℝ) / wordDen (W ++ [b])) ((wordNum W : ℝ) / wordDen W) ×ˢ
      Icc (0 : ℝ) (1 / (b : ℝ))

/-- Definitional unfolding of `jumpRegionWord`. -/
theorem jumpRegionWord_def (b : ℕ) (W : List ℕ) :
    jumpRegionWord b W =
      if Even W.length then
        Ioc ((wordNum W : ℝ) / wordDen W) ((wordNum (W ++ [b]) : ℝ) / wordDen (W ++ [b])) ×ˢ
          Icc (0 : ℝ) (1 / (b : ℝ))
      else
        Ico ((wordNum (W ++ [b]) : ℝ) / wordDen (W ++ [b])) ((wordNum W : ℝ) / wordDen W) ×ˢ
          Icc (0 : ℝ) (1 / (b : ℝ)) := rfl

/-- Refined word-and-digit partition region `Δ_W(a)` inside `Δ_W` (`jumpRegionWord b W`). -/
noncomputable def jumpRegionWordDigit (b : ℕ) (W : List ℕ) (a : ℕ) : Set (ℝ × ℝ) :=
  if Even W.length then
    Ioc ((wordNum (W ++ [a + 1]) : ℝ) / wordDen (W ++ [a + 1]))
        ((wordNum (W ++ [a]) : ℝ) / wordDen (W ++ [a])) ×ˢ
      Icc (0 : ℝ) (1 / (b : ℝ))
  else
    Ico ((wordNum (W ++ [a]) : ℝ) / wordDen (W ++ [a]))
        ((wordNum (W ++ [a + 1]) : ℝ) / wordDen (W ++ [a + 1])) ×ˢ
      Icc (0 : ℝ) (1 / (b : ℝ))

/-- Definitional unfolding of `jumpRegionWordDigit`. -/
theorem jumpRegionWordDigit_def (b : ℕ) (W : List ℕ) (a : ℕ) :
    jumpRegionWordDigit b W a =
      if Even W.length then
        Ioc ((wordNum (W ++ [a + 1]) : ℝ) / wordDen (W ++ [a + 1]))
            ((wordNum (W ++ [a]) : ℝ) / wordDen (W ++ [a])) ×ˢ
          Icc (0 : ℝ) (1 / (b : ℝ))
      else
        Ico ((wordNum (W ++ [a]) : ℝ) / wordDen (W ++ [a]))
            ((wordNum (W ++ [a + 1]) : ℝ) / wordDen (W ++ [a + 1])) ×ˢ
          Icc (0 : ℝ) (1 / (b : ℝ)) := rfl

private lemma cylinderParamEval_wordSeq_zero (W : List ℕ) :
    cylinderParamEval (wordSeq W) W.length 0 = (wordNum W : ℝ) / wordDen W := by
  have hm : ∀ i (hi : i < W.length), wordSeq W (i + 1) = W[i] := fun _ hi ↦ wordSeq_getD hi
  rw [cylinderParamEval_at_zero, cfNumSeqInt_zero_eq_wordNum hm, cfDenSeq_eq_wordDen hm,
    Int.cast_natCast]

private lemma cylinderParamEval_wordSeq_inv {W : List ℕ} {a : ℕ} (ha : 1 ≤ a) :
    cylinderParamEval (wordSeq W) W.length (1 / (a : ℝ)) =
      (wordNum (W ++ [a]) : ℝ) / wordDen (W ++ [a]) := by
  have hcongr : cylinderParamEval (wordSeq W) W.length (1 / (a : ℝ)) =
      cylinderParamEval (wordSeq (W ++ [a])) W.length (1 / (a : ℝ)) :=
    cylinderParamEval_congr (fun j hj1 hjn ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      rw [wordSeq_getD (by omega), wordSeq_getD (by simp; omega),
        List.getElem_append_left (by omega)]) _
  have ha_val : wordSeq (W ++ [a]) (W.length + 1) = a := by rw [wordSeq_getD (by simp)]; simp
  have hsucc := cylinderParamEval_succ (wordSeq (W ++ [a])) W.length
    (by rw [ha_val, add_zero]; positivity)
  rw [ha_val, gaussBranch_eq_inv, add_zero, ← one_div] at hsucc
  rw [hcongr, ← hsucc, show W.length + 1 = (W ++ [a]).length by simp,
    cylinderParamEval_wordSeq_zero]

private lemma wordSeq_pos {W : List ℕ} (hW : ∀ w ∈ W, 1 ≤ w) :
    ∀ j, 1 ≤ j → j ≤ W.length → 1 ≤ wordSeq W j := fun j hj1 hjn ↦ by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [wordSeq_getD (by omega)]; exact hW _ (List.getElem_mem (by omega))

private lemma wordSeq_append_eq_update (W : List ℕ) (a : ℕ) :
    ∀ j, 1 ≤ j → j ≤ W.length + 1 →
      wordSeq (W ++ [a]) j = Function.update (wordSeq W) (W.length + 1) a j := by
  intro j hj1 hjn
  rcases lt_or_eq_of_le hjn with hlt | rfl
  · rw [Function.update_of_ne (by omega)]
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
    rw [wordSeq_getD (by simp; omega), List.getElem_append_left (by omega),
      wordSeq_getD (by omega)]
  · rw [Function.update_self, wordSeq_getD (by simp)]; simp

private lemma jumpRegionWord_eq_cylinderTailUnion_prod {b : ℕ} (hb : 1 ≤ b) {W : List ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w) :
    jumpRegionWord b W = cylinderTailUnion (wordSeq W) W.length b ×ˢ Icc (0 : ℝ) (1 / (b : ℝ)) := by
  have hpos := wordSeq_pos hW
  rw [jumpRegionWord_def]
  rcases Nat.even_or_odd W.length with he | ho
  · rw [ite_eq_left he, cylinderTailUnion_of_even hpos he hb,
      cylinderParamEval_wordSeq_zero, cylinderParamEval_wordSeq_inv hb]
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho),
      cylinderTailUnion_of_odd hpos ho hb, cylinderParamEval_wordSeq_zero,
      cylinderParamEval_wordSeq_inv hb]

private lemma jumpRegionWordDigit_eq_cylinder_prod {b : ℕ} {W : List ℕ} {a : ℕ} (ha : 1 ≤ a) :
    jumpRegionWordDigit b W a =
      cylinder (wordSeq (W ++ [a])) (W.length + 1) ×ˢ Icc (0 : ℝ) (1 / (b : ℝ)) := by
  have h0 : cylinderParamEval (wordSeq (W ++ [a])) (W.length + 1) 0 =
      (wordNum (W ++ [a]) : ℝ) / wordDen (W ++ [a]) := by
    rw [show W.length + 1 = (W ++ [a]).length by simp, cylinderParamEval_wordSeq_zero]
  have h1 : cylinderParamEval (wordSeq (W ++ [a])) (W.length + 1) 1 =
      (wordNum (W ++ [a + 1]) : ℝ) / wordDen (W ++ [a + 1]) := by
    have hcongrW : ∀ j, 1 ≤ j → j ≤ W.length → wordSeq (W ++ [a]) j = wordSeq W j :=
      fun j hj1 hjn ↦ by
        rw [wordSeq_append_eq_update W a j hj1 (by omega), Function.update_of_ne (by omega)]
    have ha_val : wordSeq (W ++ [a]) (W.length + 1) = a := by rw [wordSeq_getD (by simp)]; simp
    rw [cylinderParamEval_succ (wordSeq (W ++ [a])) W.length (by rw [ha_val]; positivity),
      ha_val, gaussBranch_eq_inv, cylinderParamEval_congr hcongrW,
      show ((a : ℝ) + 1)⁻¹ = 1 / ((a + 1 : ℕ) : ℝ) by push_cast; rw [one_div],
      cylinderParamEval_wordSeq_inv (by omega)]
  have hcyl : cylinder (wordSeq (W ++ [a])) (W.length + 1) =
      if Even W.length then
        Ioc ((wordNum (W ++ [a + 1]) : ℝ) / wordDen (W ++ [a + 1]))
            ((wordNum (W ++ [a]) : ℝ) / wordDen (W ++ [a]))
      else
        Ico ((wordNum (W ++ [a]) : ℝ) / wordDen (W ++ [a]))
            ((wordNum (W ++ [a + 1]) : ℝ) / wordDen (W ++ [a + 1])) := by
    rw [cylinder_def]
    rcases Nat.even_or_odd W.length with he | ho
    · have ho' : Odd (W.length + 1) := he.add_one
      rw [ite_eq_right (Nat.not_even_iff_odd.mpr ho'), ite_eq_left he,
        cylinderLeft_of_odd _ ho', cylinderRight_of_odd _ ho',
        ← cylinderParamEval_at_one, ← cylinderParamEval_at_zero, h1, h0]
    · have he' : Even (W.length + 1) := ho.add_one
      rw [ite_eq_left he', ite_eq_right (Nat.not_even_iff_odd.mpr ho),
        cylinderLeft_of_even _ he', cylinderRight_of_even _ he',
        ← cylinderParamEval_at_zero, ← cylinderParamEval_at_one, h0, h1]
  rw [jumpRegionWordDigit_def, hcyl]
  split_ifs <;> rfl

/-- Inclusion `Δ_W(a) ⊆ Δ_W` for `1 ≤ b`, `b ≤ a`, and positive-digit word `W`. -/
theorem jumpRegionWordDigit_subset_jumpRegionWord {b : ℕ} (hb : 1 ≤ b) {W : List ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w) {a : ℕ} (ha : b ≤ a) :
    jumpRegionWordDigit b W a ⊆ jumpRegionWord b W := by
  rw [jumpRegionWordDigit_eq_cylinder_prod (hb.trans ha),
    jumpRegionWord_eq_cylinderTailUnion_prod hb hW]
  refine prod_mono ?_ Subset.rfl
  rw [cylinderTailUnion_def]
  exact subset_iUnion_of_subset a (subset_iUnion_of_subset ha
    (cylinder_congr (wordSeq_append_eq_update W a)).subset)

/-- Inclusion `Δ_W ⊆ jumpRegion b` for `1 < b` and positive-digit word `W`. -/
theorem jumpRegionWord_subset_jumpRegion {b : ℕ} (hb : 1 < b) {W : List ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w) :
    jumpRegionWord b W ⊆ jumpRegion b := by
  rw [jumpRegionWord_eq_cylinderTailUnion_prod (le_of_lt hb) hW, jumpRegion_def]
  refine prod_mono (fun x hx ↦ ?_) Subset.rfl
  rw [cylinderTailUnion_def, mem_iUnion] at hx
  obtain ⟨m, hm⟩ := hx
  rw [mem_iUnion] at hm
  obtain ⟨hm_ge, hx_cyl⟩ := hm
  have hpos : ∀ j, 1 ≤ j → j ≤ W.length + 1 →
      1 ≤ Function.update (wordSeq W) (W.length + 1) m j := fun j hj1 hjn ↦ by
    rcases eq_or_ne j (W.length + 1) with rfl | hne
    · rw [Function.update_self]; omega
    · rw [Function.update_of_ne hne]; exact wordSeq_pos hW j hj1 (by omega)
  refine (cylinder_subset_Ico_zero_one_iff hpos).mpr ?_ hx_cyl
  by_cases h0 : W.length = 0
  · right; rw [h0, Function.update_self]; omega
  · left; omega

/-- Digit extraction on `jumpRegionWordDigit b W a`: for `1 < b`, `b ≤ a`, and positive-digit `W`,
every `z ∈ Δ_W(a)` lies in `jumpRegion b` and its first `W.length + 1` regular continued-fraction
digits are `W ++ [a]`. -/
theorem cfDigit_of_mem_jumpRegionWordDigit {b : ℕ} (hb : 1 < b) {W : List ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w) {a : ℕ} (ha : b ≤ a) {z : ℝ × ℝ}
    (hz : z ∈ jumpRegionWordDigit b W a) :
    z ∈ jumpRegion b ∧
      (∀ i (hi : i < W.length), cfDigit z.1 (i + 1) = W[i]) ∧
      cfDigit z.1 (W.length + 1) = a := by
  have hzJ : z ∈ jumpRegion b := jumpRegionWord_subset_jumpRegion hb hW
    (jumpRegionWordDigit_subset_jumpRegionWord (le_of_lt hb) hW ha hz)
  rw [jumpRegionWordDigit_eq_cylinder_prod (by omega)] at hz
  have hWa_pos : ∀ w ∈ W ++ [a], 1 ≤ w := fun w hw ↦ by
    rcases List.mem_append.mp hw with hwW | hwa
    · exact hW w hwW
    · simp only [List.mem_singleton] at hwa; omega
  have hpos : ∀ j, 1 ≤ j → j ≤ W.length + 1 → 1 ≤ wordSeq (W ++ [a]) j := by
    simpa [List.length_append] using wordSeq_pos hWa_pos
  have ha2 : 2 ≤ wordSeq (W ++ [a]) (W.length + 1) := by
    rw [wordSeq_getD (by simp)]; simp; omega
  have hdig := (cfDigit_eq_of_mem_cylinder_of_two_le (Nat.succ_pos W.length) hpos ha2 hz.1).2
  refine ⟨hzJ, fun i hi ↦ ?_, ?_⟩
  · rw [hdig (i + 1) (by omega) (by omega), wordSeq_getD (by simp; omega),
      List.getElem_append_left hi]
  · rw [hdig (W.length + 1) (by omega) le_rfl, wordSeq_getD (by simp)]; simp

/-- **Exact symbolic characterization of `Δ_W(a)` for irrational `z.1`**: for `1 < b`, `b ≤ a`,
and positive-digit `W`, a point `z ∈ jumpRegion b` with irrational `z.1` lies in `Δ_W(a)` if and
only if its first `W.length + 1` digits are `W ++ [a]`. -/
theorem mem_jumpRegionWordDigit_iff_of_irrational {b : ℕ} (hb : 1 < b) {W : List ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w) {a : ℕ} (ha : b ≤ a) {z : ℝ × ℝ}
    (hz : z ∈ jumpRegion b) (hirr : Irrational z.1) :
    z ∈ jumpRegionWordDigit b W a ↔
      (∀ i (hi : i < W.length), cfDigit z.1 (i + 1) = W[i]) ∧ cfDigit z.1 (W.length + 1) = a := by
  refine ⟨fun h ↦ (cfDigit_of_mem_jumpRegionWordDigit hb hW ha h).2, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [jumpRegionWordDigit_eq_cylinder_prod (by omega)]
  refine ⟨?_, hz.2⟩
  have hWa_pos : ∀ w ∈ W ++ [a], 1 ≤ w := fun w hw ↦ by
    rcases List.mem_append.mp hw with hwW | hwa
    · exact hW w hwW
    · simp only [List.mem_singleton] at hwa; omega
  have hpos : ∀ j, 1 ≤ j → j ≤ W.length + 1 → 1 ≤ wordSeq (W ++ [a]) j := by
    simpa [List.length_append] using wordSeq_pos hWa_pos
  rw [mem_cylinder_iff_of_irrational hz.1 hirr hpos]
  intro k hk1 hkn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  rcases Nat.lt_succ_iff_lt_or_eq.mp (show i < W.length + 1 by omega) with hlt | rfl
  · rw [wordSeq_getD (by simp; omega), List.getElem_append_left hlt]; exact h1 i hlt
  · rw [wordSeq_getD (by simp)]; simpa using h2

/-- **Exact symbolic characterization of `Δ_W` for irrational `z.1`**: for `1 < b` and
positive-digit `W`, a point `z ∈ jumpRegion b` with irrational `z.1` lies in `Δ_W` if and only if
its first `W.length` digits are `W` and its `(W.length + 1)`-st digit is at least `b`. -/
theorem mem_jumpRegionWord_iff_of_irrational {b : ℕ} (hb : 1 < b) {W : List ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w) {z : ℝ × ℝ} (hz : z ∈ jumpRegion b) (hirr : Irrational z.1) :
    z ∈ jumpRegionWord b W ↔
      (∀ i (hi : i < W.length), cfDigit z.1 (i + 1) = W[i]) ∧ b ≤ cfDigit z.1 (W.length + 1) := by
  constructor
  · intro hzW
    rw [jumpRegionWord_eq_cylinderTailUnion_prod (le_of_lt hb) hW] at hzW
    have hmem := hzW.1
    rw [cylinderTailUnion_def, mem_iUnion] at hmem
    obtain ⟨a, ha⟩ := hmem
    rw [mem_iUnion] at ha
    obtain ⟨ha_ge, hcyl⟩ := ha
    have hzWa : z ∈ jumpRegionWordDigit b W a := by
      rw [jumpRegionWordDigit_eq_cylinder_prod (by omega)]
      exact ⟨(cylinder_congr (wordSeq_append_eq_update W a)).symm ▸ hcyl, hz.2⟩
    obtain ⟨h1, h2⟩ := (cfDigit_of_mem_jumpRegionWordDigit hb hW ha_ge hzWa).2
    exact ⟨h1, h2 ▸ ha_ge⟩
  · rintro ⟨h1, h2⟩
    exact jumpRegionWordDigit_subset_jumpRegionWord (le_of_lt hb) hW h2
      ((mem_jumpRegionWordDigit_iff_of_irrational hb hW h2 hz hirr).mpr ⟨h1, rfl⟩)

end SymbolicWords

/-! ### 3. Induced Jump Map, Matrix, and GCF Coefficients (`\eqref{G_Delta,M_Delta}`,
`\eqref{alpha_Delta,beta_Delta-fib}`) -/

section JumpDynamics

private lemma iterate_nakadaMap_snd_succ_eq_inv {z : ℝ × ℝ} (hx : z.1 ∈ Ico (0 : ℝ) 1) {k : ℕ}
    (hk : gaussMap^[k] z.1 ≠ 0) :
    (nakadaMap^[k + 1] z).2 = ((cfDigit z.1 (k + 1) : ℝ) + (nakadaMap^[k] z).2)⁻¹ := by
  have hne : (nakadaMap^[k] z).1 ≠ 0 := by rw [iterate_nakadaMap_fst]; exact hk
  rw [Function.iterate_succ_apply', nakadaMap_snd_eq_gaussBranch hne, gaussBranch_eq_inv,
    iterate_nakadaMap_fst, ← cfDigit_succ_cast_real hx k]

private lemma snd_strict_gt_inv_b_before_hit {b : ℕ} (hb : 1 < b) {W : List ℕ}
    (hW : IsJumpWord b W) {z : ℝ × ℝ} (hz : z ∈ jumpRegion b)
    (hdigW : ∀ i (hi : i < W.length), cfDigit z.1 (i + 1) = W[i])
    (hgz : ∀ k < W.length, gaussMap^[k] z.1 ≠ 0)
    (hy_guard : 0 < z.2 ∨ ¬ (2 ≤ W.length ∧ W[0]? = some 1 ∧ W[1]? = some (b - 1))) :
    ∀ m, 1 ≤ m → m ≤ W.length → 1 / (b : ℝ) < (nakadaMap^[m] z).2 := by
  have hz_dom := jumpRegion_subset_nakadaDomain (le_of_lt hb) hz
  have hb_pos : (0 : ℝ) < b := by positivity
  have hstep : ∀ k < W.length, (1 : ℝ) ≤ cfDigit z.1 (k + 1) ∧
      (cfDigit z.1 (k + 1) : ℝ) ≤ (b : ℝ) - 1 := fun k hk ↦ by
    rw [hdigW k hk]; obtain ⟨h1, hlt⟩ := hW _ (List.getElem_mem hk)
    have : (W[k] : ℝ) + 1 ≤ b := by exact_mod_cast hlt
    exact ⟨by exact_mod_cast h1, by linarith⟩
  have hy_lt1 : ∀ k, 2 ≤ k → k ≤ W.length → (nakadaMap^[k] z).2 < 1 := fun k hk2 hkW ↦ by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' hk2
    have hpos : 0 < (nakadaMap^[s + 1] z).2 := by
      rw [iterate_nakadaMap_snd_succ_eq_inv hz.1 (hgz s (by omega))]
      exact inv_pos.mpr (by linarith [(hstep s (by omega)).1,
        (iterate_nakadaMap_mem_nakadaDomain hz_dom s).2.1])
    rw [show s + 2 = (s + 1) + 1 from rfl,
      iterate_nakadaMap_snd_succ_eq_inv hz.1 (hgz (s + 1) (by omega)), inv_lt_one_iff₀]
    exact Or.inr (by linarith [(hstep (s + 1) (by omega)).1])
  intro m hm1 hmW
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm1
  rw [iterate_nakadaMap_snd_succ_eq_inv hz.1 (hgz k (by omega))]
  obtain ⟨hd1, hd_le⟩ := hstep k (by omega)
  have hknn := (iterate_nakadaMap_mem_nakadaDomain hz_dom k).2.1
  rw [one_div, inv_lt_inv₀ hb_pos (by linarith)]
  rcases k with _ | _ | r
  · have hzb : z.2 < 1 := hz.2.2.trans_lt ((div_lt_one hb_pos).mpr (by exact_mod_cast hb))
    simp only [Function.iterate_zero_apply]; linarith
  · by_cases hlt1 : (nakadaMap^[1] z).2 < 1
    · linarith
    · have hy1_eq : (nakadaMap^[1] z).2 = ((cfDigit z.1 1 : ℝ) + z.2)⁻¹ :=
        iterate_nakadaMap_snd_succ_eq_inv hz.1 (hgz 0 (by omega))
      have hge1 : (1 : ℝ) ≤ ((cfDigit z.1 1 : ℝ) + z.2)⁻¹ := by
        rw [← hy1_eq]; exact le_of_not_gt hlt1
      have hsum1 : (cfDigit z.1 1 : ℝ) + z.2 ≤ 1 := by
        have hpos : (0 : ℝ) < (cfDigit z.1 1 : ℝ) + z.2 := by
          linarith [(hstep 0 (by omega)).1, hz.2.1]
        have := (le_inv_comm₀ zero_lt_one hpos).mp (by simpa using hge1)
        linarith
      have hy0 : z.2 = 0 := by linarith [(hstep 0 (by omega)).1, hz.2.1]
      have hd1_eq : cfDigit z.1 1 = 1 := by
        exact_mod_cast (by linarith [(hstep 0 (by omega)).1, hz.2.1] : (cfDigit z.1 1 : ℝ) = 1)
      have hW1_lt : W[1]'(by omega) < b - 1 := by
        have hlt_b := (hW _ (List.getElem_mem (by omega : 1 < W.length))).2
        by_contra hge
        rcases hy_guard with hypos | hng
        · linarith
        · exact hng ⟨by omega,
            by rw [List.getElem?_eq_getElem (by omega), ← hdigW 0 (by omega), hd1_eq],
            by rw [List.getElem?_eq_getElem (by omega), show W[1]'(by omega) = b - 1 by omega]⟩
      have hd2_le : (cfDigit z.1 2 : ℝ) ≤ (b : ℝ) - 2 := by
        rw [hdigW 1 (by omega)]
        have : (W[1]'(by omega) : ℝ) + 2 ≤ b := by
          exact_mod_cast (by omega : W[1]'(by omega) + 2 ≤ b)
        linarith
      linarith [(iterate_nakadaMap_mem_nakadaDomain hz_dom 1).2.2]
  · linarith [hy_lt1 (r + 2) (by omega) (by omega)]

private lemma iterate_gaussMap_ne_zero_of_mem_jumpRegionWordDigit {b : ℕ} (hb : 1 < b)
    {W : List ℕ} (hW : ∀ w ∈ W, 1 ≤ w) {a : ℕ} (ha : b ≤ a) {z : ℝ × ℝ}
    (hz : z ∈ jumpRegionWordDigit b W a) :
    ∀ k ≤ W.length, gaussMap^[k] z.1 ≠ 0 := by
  obtain ⟨hzJ, _, hdigA⟩ := cfDigit_of_mem_jumpRegionWordDigit hb hW ha hz
  have hpos : 0 < gaussMap^[W.length] z.1 := by
    rw [← one_le_cfDigit_succ_iff hzJ.1, hdigA]; omega
  have h0 : ∀ d : ℕ, gaussMap^[d] (0 : ℝ) = 0 := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => rw [Function.iterate_succ_apply', ih, gaussMap_zero]
  intro k hk hzk
  rw [show W.length = (W.length - k) + k by omega, Function.iterate_add_apply, hzk, h0] at hpos
  exact hpos.ne' rfl

private lemma mem_jumpRegionWord_exists_digit {b : ℕ} (hb : 1 ≤ b) {W : List ℕ}
    (hW : ∀ w ∈ W, 1 ≤ w) {z : ℝ × ℝ} (hz : z ∈ jumpRegionWord b W) :
    ∃ a ≥ b, z ∈ jumpRegionWordDigit b W a := by
  rw [jumpRegionWord_eq_cylinderTailUnion_prod hb hW] at hz
  have hx := hz.1
  rw [cylinderTailUnion_def, mem_iUnion] at hx
  obtain ⟨a, ha⟩ := hx
  rw [mem_iUnion] at ha
  obtain ⟨ha_ge, hcyl⟩ := ha
  refine ⟨a, ha_ge, ?_⟩
  rw [jumpRegionWordDigit_eq_cylinder_prod (hb.trans ha_ge)]
  exact ⟨(cylinder_congr (wordSeq_append_eq_update W a)).symm ▸ hcyl, hz.2⟩

/-- **Hitting time on `Δ_W(a)`** with sharp initial-coordinate guard: for `1 < b`, `W ∈ 𝒲_b`,
`b ≤ a`, and `z ∈ Δ_W(a)` satisfying
`0 < z.2 ∨ ¬ (2 ≤ W.length ∧ W[0]? = some 1 ∧ W[1]? = some (b - 1))`,
`hittingTime (jumpRegion b) z = W.length + 1`. -/
theorem hittingTime_jumpRegion_eq {b : ℕ} (hb : 1 < b) {W : List ℕ} (hW : IsJumpWord b W)
    {a : ℕ} (ha : b ≤ a) {z : ℝ × ℝ} (hz : z ∈ jumpRegionWordDigit b W a)
    (hy_guard : 0 < z.2 ∨ ¬ (2 ≤ W.length ∧ W[0]? = some 1 ∧ W[1]? = some (b - 1))) :
    hittingTime (jumpRegion b) z = ((W.length + 1 : ℕ) : ℕ∞) := by
  have hW1 : ∀ w ∈ W, 1 ≤ w := fun w hw ↦ (hW w hw).1
  obtain ⟨hzJ, hdigW, hdigA⟩ := cfDigit_of_mem_jumpRegionWordDigit hb hW1 ha hz
  have hgz := iterate_gaussMap_ne_zero_of_mem_jumpRegionWordDigit hb hW1 ha hz
  have hz_dom : z ∈ nakadaDomain := jumpRegion_subset_nakadaDomain (le_of_lt hb) hzJ
  refine hittingTime_eq_nat_iff.mpr ⟨Nat.succ_pos W.length, ?_, fun m hm1 hmlt hm_mem ↦ ?_⟩
  · rw [mem_jumpRegion_iff, iterate_nakadaMap_fst,
      iterate_nakadaMap_snd_succ_eq_inv hzJ.1 (hgz W.length le_rfl), hdigA]
    have hnn : 0 ≤ (nakadaMap^[W.length] z).2 :=
      (iterate_nakadaMap_mem_nakadaDomain hz_dom W.length).2.1
    have hb_pos : (0 : ℝ) < b := by positivity
    have ha_ge : (b : ℝ) ≤ a := by exact_mod_cast ha
    exact ⟨iterate_gaussMap_mem_Ico hzJ.1 _, inv_nonneg.mpr (by linarith),
      by rw [one_div]; exact inv_anti₀ hb_pos (by linarith)⟩
  · exact not_le_of_gt (snd_strict_gt_inv_b_before_hit hb hW hzJ hdigW
      (fun k hk ↦ hgz k hk.le) hy_guard m hm1 (Nat.lt_succ_iff.mp hmlt)) hm_mem.2.2

/-- **Induced jump map on `Δ_W(a)`** with sharp initial-coordinate guard:
`inducedNakadaMap (jumpRegion b) z = nakadaMap^[W.length + 1] z`. -/
theorem inducedNakadaMap_jumpRegion_eq {b : ℕ} (hb : 1 < b) {W : List ℕ} (hW : IsJumpWord b W)
    {a : ℕ} (ha : b ≤ a) {z : ℝ × ℝ} (hz : z ∈ jumpRegionWordDigit b W a)
    (hy_guard : 0 < z.2 ∨ ¬ (2 ≤ W.length ∧ W[0]? = some 1 ∧ W[1]? = some (b - 1))) :
    inducedNakadaMap (jumpRegion b) z = nakadaMap^[W.length + 1] z :=
  inducedNakadaMap_of_hittingTime_eq_nat (hittingTime_jumpRegion_eq hb hW ha hz hy_guard)

/-- **Induced jump matrix on `Δ_W(a)`** with sharp initial-coordinate guard:
`inducedMatrix (jumpRegion b) z = [[p(W), p(W ++ [a])], [q(W), q(W ++ [a])]]`. -/
theorem inducedMatrix_jumpRegion_eq {b : ℕ} (hb : 1 < b) {W : List ℕ} (hW : IsJumpWord b W)
    {a : ℕ} (ha : b ≤ a) {z : ℝ × ℝ} (hz : z ∈ jumpRegionWordDigit b W a)
    (hy_guard : 0 < z.2 ∨ ¬ (2 ≤ W.length ∧ W[0]? = some 1 ∧ W[1]? = some (b - 1))) :
    inducedMatrix (jumpRegion b) z =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (wordNum W : ℤ)
        | 0, 1 => (wordNum (W ++ [a]) : ℤ)
        | 1, 0 => (wordDen W : ℤ)
        | 1, 1 => (wordDen (W ++ [a]) : ℤ) := by
  obtain ⟨_, hdigW, hdigA⟩ := cfDigit_of_mem_jumpRegionWordDigit hb (fun w hw ↦ (hW w hw).1) ha hz
  rw [inducedMatrix_def, hittingTime_jumpRegion_eq hb hW ha hz hy_guard, ENat.toNat_natCast]
  exact cfBlockMatrix_eq_wordMatrix hdigW hdigA

private lemma inducedNakadaMap_jumpRegion_snd_pos {b : ℕ} (hb : 1 < b) {W : List ℕ}
    (hW : IsJumpWord b W) {a : ℕ} (ha : b ≤ a) {z : ℝ × ℝ}
    (hz : z ∈ jumpRegionWordDigit b W a)
    (hy_guard : 0 < z.2 ∨ ¬ (2 ≤ W.length ∧ W[0]? = some 1 ∧ W[1]? = some (b - 1))) :
    0 < (inducedNakadaMap (jumpRegion b) z).2 := by
  have hW1 : ∀ w ∈ W, 1 ≤ w := fun w hw ↦ (hW w hw).1
  obtain ⟨hzJ, _, hdigA⟩ := cfDigit_of_mem_jumpRegionWordDigit hb hW1 ha hz
  have hgz := iterate_gaussMap_ne_zero_of_mem_jumpRegionWordDigit hb hW1 ha hz
  have hz_dom : z ∈ nakadaDomain := jumpRegion_subset_nakadaDomain (le_of_lt hb) hzJ
  rw [inducedNakadaMap_jumpRegion_eq hb hW ha hz hy_guard,
    iterate_nakadaMap_snd_succ_eq_inv hzJ.1 (hgz W.length le_rfl), hdigA]
  have hnn : 0 ≤ (nakadaMap^[W.length] z).2 :=
    (iterate_nakadaMap_mem_nakadaDomain hz_dom W.length).2.1
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  exact inv_pos.mpr (by linarith)

/-- **Induced partial numerator `α_Δ(z)` on `Δ_W(a) ∩ 𝒢_Δ⁻¹(Δ_{W'})`**: `0 < (𝒢_Δ(z)).2`
holds automatically, so no second height guard is required. -/
theorem inducedAlpha_jumpRegion_eq {b : ℕ} (hb : 1 < b) {W W' : List ℕ}
    (hW : IsJumpWord b W) (hW' : IsJumpWord b W') {a : ℕ} (ha : b ≤ a)
    {z : ℝ × ℝ} (hz : z ∈ jumpRegionWordDigit b W a)
    (hz' : inducedNakadaMap (jumpRegion b) z ∈ jumpRegionWord b W')
    (hy_guard : 0 < z.2 ∨ ¬ (2 ≤ W.length ∧ W[0]? = some 1 ∧ W[1]? = some (b - 1))) :
    inducedAlpha (jumpRegion b) z =
      (-1 : ℚ) ^ W'.length * (wordDen W : ℚ) / (wordDen W' : ℚ) := by
  obtain ⟨a', ha', hz'd⟩ :=
    mem_jumpRegionWord_exists_digit (le_of_lt hb) (fun w hw ↦ (hW' w hw).1) hz'
  have hy'_pos := inducedNakadaMap_jumpRegion_snd_pos hb hW ha hz hy_guard
  have hht' := hittingTime_jumpRegion_eq hb hW' ha' hz'd (Or.inl hy'_pos)
  have hM := inducedMatrix_jumpRegion_eq hb hW ha hz hy_guard
  have hM' := inducedMatrix_jumpRegion_eq hb hW' ha' hz'd (Or.inl hy'_pos)
  have hS : inducedS (jumpRegion b) z = (wordDen W : ℤ) := by rw [inducedS_def, hM]; rfl
  have hS' : inducedS (jumpRegion b) (inducedNakadaMap (jumpRegion b) z) = (wordDen W' : ℤ) := by
    rw [inducedS_def, hM']; rfl
  rw [inducedAlpha_def, hht', ENat.toNat_natCast, hS, hS', Int.cast_natCast, Int.cast_natCast,
    show W'.length + 1 + 1 = W'.length + 2 by omega, pow_add,
    show (-1 : ℚ) ^ 2 = 1 by norm_num, mul_one]

/-- **Induced partial denominator `β_Δ(z)` on `Δ_W(a) ∩ 𝒢_Δ⁻¹(Δ_{W'})`**:
`β_Δ(z) = q(W ++ [a]) + q(W) * p(W') / q(W')`. -/
theorem inducedBeta_jumpRegion_eq {b : ℕ} (hb : 1 < b) {W W' : List ℕ}
    (hW : IsJumpWord b W) (hW' : IsJumpWord b W') {a : ℕ} (ha : b ≤ a)
    {z : ℝ × ℝ} (hz : z ∈ jumpRegionWordDigit b W a)
    (hz' : inducedNakadaMap (jumpRegion b) z ∈ jumpRegionWord b W')
    (hy_guard : 0 < z.2 ∨ ¬ (2 ≤ W.length ∧ W[0]? = some 1 ∧ W[1]? = some (b - 1))) :
    inducedBeta (jumpRegion b) z =
      (wordDen (W ++ [a]) : ℚ) + (wordDen W : ℚ) * (wordNum W' : ℚ) / (wordDen W' : ℚ) := by
  obtain ⟨a', ha', hz'd⟩ :=
    mem_jumpRegionWord_exists_digit (le_of_lt hb) (fun w hw ↦ (hW' w hw).1) hz'
  have hy'_pos := inducedNakadaMap_jumpRegion_snd_pos hb hW ha hz hy_guard
  have hM := inducedMatrix_jumpRegion_eq hb hW ha hz hy_guard
  have hM' := inducedMatrix_jumpRegion_eq hb hW' ha' hz'd (Or.inl hy'_pos)
  have hQ : inducedQ (jumpRegion b) z = (wordDen (W ++ [a]) : ℤ) := by rw [inducedQ_def, hM]; rfl
  have hS : inducedS (jumpRegion b) z = (wordDen W : ℤ) := by rw [inducedS_def, hM]; rfl
  have hR' : inducedR (jumpRegion b) (inducedNakadaMap (jumpRegion b) z) = (wordNum W' : ℤ) := by
    rw [inducedR_def, hM']; rfl
  have hS' : inducedS (jumpRegion b) (inducedNakadaMap (jumpRegion b) z) = (wordDen W' : ℤ) := by
    rw [inducedS_def, hM']; rfl
  rw [inducedBeta_def, hQ, hS, hR', hS', Int.cast_natCast, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast]

end JumpDynamics

/-! ### 4. One-Dimensional Factor Measure `π_*(ν̄_Δ)` -/

section FactorMeasure

/-- **First-coordinate pushforward of `inducedNakadaMeasure (jumpRegion b)`**: for every `1 ≤ b`,
the marginal `π_*(ν̄_Δ)` has density `1 / (log (1 + 1 / b) * (b + x))` on `[0, 1)`. -/
theorem map_fst_inducedNakadaMeasure_jumpRegion {b : ℕ} (hb : 1 ≤ b) :
    Measure.map Prod.fst (inducedNakadaMeasure (jumpRegion b)) =
      (volume.restrict (Ico (0 : ℝ) 1)).withDensity
        fun x ↦ ENNReal.ofReal (1 / (Real.log (1 + 1 / (b : ℝ)) * ((b : ℝ) + x))) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : 0 < Real.log (1 + 1 / (b : ℝ)) :=
    Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hΔ_real := nakadaMeasure_real_jumpRegion hb
  have hΔ_pos : 0 < nakadaMeasure.real (jumpRegion b) := hΔ_real ▸ div_pos hlogb hlog2
  have hΔ_ne0 : nakadaMeasure (jumpRegion b) ≠ 0 := fun h0 ↦ by
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hΔ_pos; exact lt_irrefl 0 hΔ_pos
  have hΔ_eq : nakadaMeasure (jumpRegion b) =
      ENNReal.ofReal (Real.log (1 + 1 / (b : ℝ)) / Real.log 2) := by
    rw [← hΔ_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have : IsProbabilityMeasure (inducedNakadaMeasure (jumpRegion b)) :=
    isProbabilityMeasure_inducedNakadaMeasure hΔ_ne0
  have : IsFiniteMeasure (Measure.map Prod.fst (inducedNakadaMeasure (jumpRegion b))) :=
    Measure.isFiniteMeasure_map _ Prod.fst
  rw [show ((volume.restrict (Ico (0 : ℝ) 1)).withDensity fun x ↦
        ENNReal.ofReal (1 / (Real.log (1 + 1 / (b : ℝ)) * ((b : ℝ) + x)))) =
      genGaussMeasure (b : ℝ) by
    rw [genGaussMeasure_def, Measure.restrict_congr_set Ico_ae_eq_Icc]
    exact withDensity_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [genGaussDensity_eq, one_div])]
  refine Measure.ext_of_Iic _ _ fun a ↦ ?_
  rw [Measure.map_apply measurable_fst measurableSet_Iic,
    inducedNakadaMeasure_apply (measurableSet_jumpRegion b) (Prod.fst ⁻¹' Iic a)]
  rcases lt_or_ge a 0 with ha_neg | ha0
  · have hemp : jumpRegion b ∩ Prod.fst ⁻¹' Iic a = ∅ := by
      ext ⟨x, y⟩; simp only [mem_inter_iff, mem_jumpRegion_iff, mem_preimage, mem_Iic,
        mem_empty_iff_false, iff_false, not_and]; intro hx hxa; linarith [hx.1.1]
    rw [hemp, measure_empty, mul_zero, genGaussMeasure_Iic_of_neg (b : ℝ) ha_neg]
  rcases le_or_gt 1 a with ha1 | ha_lt1
  · have hsub : jumpRegion b ⊆ Prod.fst ⁻¹' Iic a := fun z hz ↦ hz.1.2.le.trans ha1
    rw [inter_eq_left.mpr hsub, ENNReal.inv_mul_cancel hΔ_ne0 (measure_ne_top _ _),
      genGaussMeasure_Iic_of_one_le hb_pos ha1]
  · have hinter : jumpRegion b ∩ Prod.fst ⁻¹' Iic a =
        Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) (1 / (b : ℝ)) := by
      ext ⟨x, y⟩
      simp only [mem_inter_iff, mem_jumpRegion_iff, mem_preimage, mem_Iic, mem_prod, mem_Icc]
      exact ⟨fun ⟨⟨⟨hx0, _⟩, hy⟩, hxa⟩ ↦ ⟨⟨hx0, hxa⟩, hy⟩,
        fun ⟨⟨hx0, hxa⟩, hy⟩ ↦ ⟨⟨⟨hx0, hxa.trans_lt ha_lt1⟩, hy⟩, hxa⟩⟩
    have hnum_real : nakadaMeasure.real (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) (1 / (b : ℝ))) =
        Real.log (1 + a / (b : ℝ)) / Real.log 2 := by
      rw [nakadaMeasure_real_Icc_prod_Icc ha0 ha_lt1.le (by positivity)
        (div_le_one_of_le₀ hb1 (by positivity)), mul_one_div]
    have hnum_eq : nakadaMeasure (Icc (0 : ℝ) a ×ˢ Icc (0 : ℝ) (1 / (b : ℝ))) =
        ENNReal.ofReal (Real.log (1 + a / (b : ℝ)) / Real.log 2) := by
      rw [← hnum_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rw [hinter, hΔ_eq, hnum_eq, genGaussMeasure_Iic hb_pos ⟨ha0, ha_lt1.le⟩, genGaussCDF_def,
      ← ENNReal.ofReal_inv_of_pos (div_pos hlogb hlog2),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (div_pos hlogb hlog2).le)]
    congr 1; field_simp [hlog2.ne', hlogb.ne']

end FactorMeasure

/-! ### 5. Fibonacci Continued Fractions (`b = 2`, Section 3.1.1) -/

section FibonacciCF

/-- The `n`-th Fibonacci jump word `1^n = List.replicate n 1 ∈ 𝒲_2`. -/
def fibWord (n : ℕ) : List ℕ := List.replicate n 1

/-- Definitional unfolding of `fibWord`. -/
theorem fibWord_def (n : ℕ) : fibWord n = List.replicate n 1 := rfl

@[simp, grind =] theorem length_fibWord (n : ℕ) : (fibWord n).length = n := by simp [fibWord_def]

/-- Every `fibWord n` belongs to the jump alphabet `𝒲_2 = {1}^*`. -/
theorem isJumpWord_fibWord (n : ℕ) : IsJumpWord 2 (fibWord n) := fun w hw ↦ by
  rw [fibWord_def, List.mem_replicate] at hw; omega

/-- The `n`-th Fibonacci jump region `Δ_n = Δ_{1^n}` for `b = 2`. -/
noncomputable def fibRegion (n : ℕ) : Set (ℝ × ℝ) := jumpRegionWord 2 (fibWord n)

/-- Definitional unfolding of `fibRegion`. -/
theorem fibRegion_def (n : ℕ) : fibRegion n = jumpRegionWord 2 (fibWord n) := rfl

/-- The `(n, a)`-th Fibonacci jump region `Δ_n(a) = Δ_{1^n}(a)` for `b = 2`. -/
noncomputable def fibRegionDigit (n a : ℕ) : Set (ℝ × ℝ) := jumpRegionWordDigit 2 (fibWord n) a

/-- Definitional unfolding of `fibRegionDigit`. -/
theorem fibRegionDigit_def (n a : ℕ) :
    fibRegionDigit n a = jumpRegionWordDigit 2 (fibWord n) a := rfl

/-- Shifted Fibonacci predecessor `F_{n - 1}` with `F_{-1} = 1`, `F_0 = 0`, `F_1 = 1`, …. -/
def fibPrev (n : ℕ) : ℕ := if n = 0 then 1 else Nat.fib (n - 1)

/-- Definitional unfolding of `fibPrev`. -/
theorem fibPrev_def (n : ℕ) : fibPrev n = if n = 0 then 1 else Nat.fib (n - 1) := rfl

@[simp, grind =] theorem fibPrev_zero : fibPrev 0 = 1 := rfl
@[simp, grind =] theorem fibPrev_succ (n : ℕ) : fibPrev (n + 1) = Nat.fib n := by simp [fibPrev_def]

/-- Exact numerator `p(1^n) = F_n`. -/
@[simp, grind =]
theorem wordNum_fibWord (n : ℕ) : wordNum (fibWord n) = Nat.fib n := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [fibWord_def, List.replicate_succ, wordNum_cons, continuant_replicate_one, Nat.cast_id]

/-- Exact denominator `q(1^n) = F_{n + 1}`. -/
@[simp, grind =]
theorem wordDen_fibWord (n : ℕ) : wordDen (fibWord n) = Nat.fib (n + 1) := by
  rw [wordDen_def, fibWord_def, continuant_replicate_one, Nat.cast_id]

/-- Exact numerator `p(1^n ++ [a]) = a * F_n + F_{n - 1}`. -/
@[simp, grind =]
theorem wordNum_fibWord_append (n a : ℕ) :
    wordNum (fibWord n ++ [a]) = a * Nat.fib n + fibPrev n := by
  rcases n with _ | _ | k
  · simp [fibWord_def]
  · simp [fibWord_def]
  · have hrep : fibWord (k + 2) ++ [a] = 1 :: (fibWord k ++ [1, a]) := by
      rw [fibWord_def, List.replicate_succ, List.cons_append, List.replicate_succ',
        List.append_assoc, List.singleton_append, fibWord_def]
    have h1 : fibWord k ++ [1] = fibWord (k + 1) := by simp [fibWord_def, List.replicate_succ']
    rw [hrep, wordNum_cons, continuant_concat_two, mul_comm, ← wordDen_def, ← wordDen_def,
      h1, wordDen_fibWord, wordDen_fibWord, fibPrev_succ]

/-- Exact denominator `q(1^n ++ [a]) = a * F_{n + 1} + F_n`. -/
@[simp, grind =]
theorem wordDen_fibWord_append (n a : ℕ) :
    wordDen (fibWord n ++ [a]) = a * Nat.fib (n + 1) + Nat.fib n := by
  cases n with
  | zero => simp [fibWord_def]
  | succ k =>
    have hrep : fibWord (k + 1) ++ [a] = fibWord k ++ [1, a] := by
      simp [fibWord_def, List.replicate_succ']
    have h1 : fibWord k ++ [1] = fibWord (k + 1) := by simp [fibWord_def, List.replicate_succ']
    rw [hrep, wordDen_append_two, h1, wordDen_fibWord, wordDen_fibWord]

/-- **Matrix-power Fibonacci identity**:
`[[0, 1], [1, 1]] ^ n * [[0, 1], [1, a]]` equals
`[[F_n, a F_n + F_{n - 1}], [F_{n + 1}, a F_{n + 1} + F_n]]`. -/
theorem fibStepMatrix_pow_mul (n a : ℕ) :
    (cfStepMatrix (1 : ℤ)) ^ n * cfStepMatrix (a : ℤ) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (Nat.fib n : ℤ)
        | 0, 1 => ((a * Nat.fib n + fibPrev n : ℕ) : ℤ)
        | 1, 0 => (Nat.fib (n + 1) : ℤ)
        | 1, 1 => ((a * Nat.fib (n + 1) + Nat.fib n : ℕ) : ℤ) := by
  have hpow : (cfStepMatrix (1 : ℤ)) ^ n = cfMatrixProd (List.replicate n (1 : ℤ)) := by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ', ih, List.replicate_succ, cfMatrixProd_cons]
  have hrep : List.replicate n (1 : ℤ) ++ [(a : ℤ)] =
      (fibWord n ++ [a]).map (Nat.cast : ℕ → ℤ) := by
    simp [fibWord_def, List.map_replicate]
  rw [hpow, ← cfMatrixProd_singleton, ← cfMatrixProd_append, hrep, cfMatrixProd_word_eq,
    wordNum_fibWord, wordNum_fibWord_append, wordDen_fibWord, wordDen_fibWord_append]
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- **Fibonacci induced matrix** with sharp initial-coordinate guard: for `a ≥ 2` and `z ∈ Δ_n(a)`
satisfying `0 < z.2 ∨ n < 2`,
`inducedMatrix (jumpRegion 2) z = [[F_n, a F_n + F_{n - 1}], [F_{n + 1}, a F_{n + 1} + F_n]]`. -/
theorem inducedMatrix_fib_eq {n a : ℕ} (ha : 2 ≤ a) {z : ℝ × ℝ} (hz : z ∈ fibRegionDigit n a)
    (hy_guard : 0 < z.2 ∨ n < 2) :
    inducedMatrix (jumpRegion 2) z =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => (Nat.fib n : ℤ)
        | 0, 1 => ((a * Nat.fib n + fibPrev n : ℕ) : ℤ)
        | 1, 0 => (Nat.fib (n + 1) : ℤ)
        | 1, 1 => ((a * Nat.fib (n + 1) + Nat.fib n : ℕ) : ℤ) := by
  have hg : 0 < z.2 ∨
      ¬ (2 ≤ (fibWord n).length ∧ (fibWord n)[0]? = some 1 ∧ (fibWord n)[1]? = some (2 - 1)) :=
    hy_guard.imp_right fun hlt h ↦ by simp only [length_fibWord] at h; omega
  have hM := inducedMatrix_jumpRegion_eq (by omega : 1 < 2) (isJumpWord_fibWord n) ha hz hg
  simpa only [wordNum_fibWord, wordNum_fibWord_append, wordDen_fibWord,
    wordDen_fibWord_append] using hM

private lemma two_mul_fib_add_fibPrev (n : ℕ) :
    2 * Nat.fib n + fibPrev n = Nat.fib (n + 2) := by
  cases n with
  | zero => decide
  | succ k =>
    rw [fibPrev_succ, show k + 1 + 2 = (k + 1) + 2 from rfl, Nat.fib_add_two, Nat.fib_add_two]
    omega

private lemma two_mul_fib_succ_add_fib (n : ℕ) :
    2 * Nat.fib (n + 1) + Nat.fib n = Nat.fib (n + 3) := by
  rw [show n + 3 = (n + 1) + 2 from rfl, Nat.fib_add_two, Nat.fib_add_two]; omega

/-- **Fibonacci partition cell (even `n`)**:
`Δ_n = (F_n / F_{n + 1}, F_{n + 2} / F_{n + 3}] × [0, 1 / 2]`. -/
theorem fibRegion_eq_even {n : ℕ} (hn : Even n) :
    fibRegion n =
      Ioc ((Nat.fib n : ℝ) / Nat.fib (n + 1)) ((Nat.fib (n + 2) : ℝ) / Nat.fib (n + 3)) ×ˢ
        Icc (0 : ℝ) (1 / 2) := by
  rw [fibRegion_def, jumpRegionWord_def, length_fibWord, ite_eq_left hn,
    wordNum_fibWord, wordDen_fibWord, wordNum_fibWord_append, wordDen_fibWord_append,
    two_mul_fib_add_fibPrev, two_mul_fib_succ_add_fib]
  norm_num

/-- **Fibonacci partition cell (odd `n`)**:
`Δ_n = [F_{n + 2} / F_{n + 3}, F_n / F_{n + 1}) × [0, 1 / 2]`. -/
theorem fibRegion_eq_odd {n : ℕ} (hn : Odd n) :
    fibRegion n =
      Ico ((Nat.fib (n + 2) : ℝ) / Nat.fib (n + 3)) ((Nat.fib n : ℝ) / Nat.fib (n + 1)) ×ˢ
        Icc (0 : ℝ) (1 / 2) := by
  rw [fibRegion_def, jumpRegionWord_def, length_fibWord,
    ite_eq_right (Nat.not_even_iff_odd.mpr hn), wordNum_fibWord,
    wordDen_fibWord, wordNum_fibWord_append, wordDen_fibWord_append,
    two_mul_fib_add_fibPrev, two_mul_fib_succ_add_fib]
  norm_num

/-- **Refined Fibonacci partition cell (even `n`)**: explicit interval formula for `Δ_n(a)`. -/
theorem fibRegionDigit_eq_even {n : ℕ} (hn : Even n) (a : ℕ) :
    fibRegionDigit n a =
      Ioc ((((a + 1 : ℕ) : ℝ) * Nat.fib n + fibPrev n) /
              (((a + 1 : ℕ) : ℝ) * Nat.fib (n + 1) + Nat.fib n))
          (((a : ℝ) * Nat.fib n + fibPrev n) /
              ((a : ℝ) * Nat.fib (n + 1) + Nat.fib n)) ×ˢ
        Icc (0 : ℝ) (1 / 2) := by
  rw [fibRegionDigit_def, jumpRegionWordDigit_def, length_fibWord,
    ite_eq_left hn, wordNum_fibWord_append, wordDen_fibWord_append,
    wordNum_fibWord_append, wordDen_fibWord_append]
  push_cast; norm_num

/-- **Refined Fibonacci partition cell (odd `n`)**: explicit interval formula for `Δ_n(a)`. -/
theorem fibRegionDigit_eq_odd {n : ℕ} (hn : Odd n) (a : ℕ) :
    fibRegionDigit n a =
      Ico (((a : ℝ) * Nat.fib n + fibPrev n) /
              ((a : ℝ) * Nat.fib (n + 1) + Nat.fib n))
          ((((a + 1 : ℕ) : ℝ) * Nat.fib n + fibPrev n) /
              (((a + 1 : ℕ) : ℝ) * Nat.fib (n + 1) + Nat.fib n)) ×ˢ
        Icc (0 : ℝ) (1 / 2) := by
  rw [fibRegionDigit_def, jumpRegionWordDigit_def, length_fibWord,
    ite_eq_right (Nat.not_even_iff_odd.mpr hn), wordNum_fibWord_append,
    wordDen_fibWord_append, wordNum_fibWord_append, wordDen_fibWord_append]
  push_cast; norm_num

private lemma fib_cassini_real (n : ℕ) :
    (fibPrev n : ℝ) * (Nat.fib (n + 1) : ℝ) - (Nat.fib n : ℝ) * (Nat.fib n : ℝ) =
      (-1 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    cases k with
    | zero => norm_num
    | succ m =>
      rw [fibPrev_succ] at ih
      have hfib : (Nat.fib (m + 2) : ℝ) = (Nat.fib m : ℝ) + (Nat.fib (m + 1) : ℝ) := by
        rw [Nat.fib_add_two]; push_cast; rfl
      have hfib3 : (Nat.fib (m + 3) : ℝ) = (Nat.fib (m + 1) : ℝ) + (Nat.fib (m + 2) : ℝ) := by
        rw [show m + 3 = (m + 1) + 2 from rfl, Nat.fib_add_two]; push_cast; rfl
      rw [fibPrev_succ, show m + 1 + 1 + 1 = m + 3 from rfl, show m + 1 + 1 = m + 2 from rfl,
        pow_succ]
      rw [show m + 1 + 1 = m + 2 from rfl] at ih
      linear_combination -ih + (Nat.fib (m + 1) : ℝ) * hfib3 - (Nat.fib (m + 2) : ℝ) * hfib

/-- **Floor characterization of `Δ_n(a)`**: for all `n : ℕ`, `a ≥ 2`, and `z = (x, y) ∈ ℝ × ℝ`,
`z ∈ Δ_n(a)` if and only if `z ∈ Δ_n` and `⌊(F_{n - 1} - F_n x) / (F_{n + 1} x - F_n)⌋ = a`. -/
theorem fibRegionDigit_eq_floor {n a : ℕ} (ha : 2 ≤ a) (z : ℝ × ℝ) :
    z ∈ fibRegionDigit n a ↔
      z ∈ fibRegion n ∧
        ⌊((fibPrev n : ℝ) - (Nat.fib n : ℝ) * z.1) /
            ((Nat.fib (n + 1) : ℝ) * z.1 - (Nat.fib n : ℝ))⌋ = (a : ℤ) := by
  have hFn1_pos : (0 : ℝ) < Nat.fib (n + 1) := Nat.cast_pos.mpr (Nat.fib_pos.mpr (Nat.succ_pos n))
  have hFn_nn : (0 : ℝ) ≤ Nat.fib n := Nat.cast_nonneg _
  have hcas := fib_cassini_real n
  have ha_ge2 : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have hden_a : (0 : ℝ) < (a : ℝ) * Nat.fib (n + 1) + Nat.fib n := by nlinarith
  have hden_a1 : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) * Nat.fib (n + 1) + Nat.fib n := by
    push_cast; nlinarith
  have hden_2 : (0 : ℝ) < 2 * (Nat.fib (n + 1) : ℝ) + Nat.fib n := by nlinarith
  have hF2 : (Nat.fib (n + 2) : ℝ) = 2 * (Nat.fib n : ℝ) + (fibPrev n : ℝ) := by
    exact_mod_cast (two_mul_fib_add_fibPrev n).symm
  have hF3 : (Nat.fib (n + 3) : ℝ) = 2 * (Nat.fib (n + 1) : ℝ) + (Nat.fib n : ℝ) := by
    exact_mod_cast (two_mul_fib_succ_add_fib n).symm
  rcases Nat.even_or_odd n with he | ho
  · have hcas1 :
        (fibPrev n : ℝ) * (Nat.fib (n + 1) : ℝ) - (Nat.fib n : ℝ) * (Nat.fib n : ℝ) = 1 := by
      simpa [he.neg_one_pow] using hcas
    rw [fibRegionDigit_eq_even he a, fibRegion_eq_even he, mem_prod, mem_prod, mem_Ioc, mem_Ioc,
      Int.floor_eq_iff, Int.cast_natCast]
    have hlt_left : (Nat.fib n : ℝ) / Nat.fib (n + 1) <
        (((a + 1 : ℕ) : ℝ) * Nat.fib n + fibPrev n) /
          (((a + 1 : ℕ) : ℝ) * Nat.fib (n + 1) + Nat.fib n) := by
      rw [div_lt_div_iff₀ hFn1_pos hden_a1]; nlinarith
    have hle_right : ((a : ℝ) * Nat.fib n + fibPrev n) / ((a : ℝ) * Nat.fib (n + 1) + Nat.fib n) ≤
        (Nat.fib (n + 2) : ℝ) / Nat.fib (n + 3) := by
      rw [hF2, hF3, div_le_div_iff₀ hden_a hden_2]; nlinarith
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hy⟩
      have hlin_pos : 0 < (Nat.fib (n + 1) : ℝ) * z.1 - (Nat.fib n : ℝ) := by
        have := (div_lt_iff₀ hFn1_pos).mp (hlt_left.trans hx1); linarith
      refine ⟨⟨⟨hlt_left.trans hx1, hx2.trans hle_right⟩, hy⟩, ?_, ?_⟩
      · rw [le_div_iff₀ hlin_pos]; have := (le_div_iff₀ hden_a).mp hx2; nlinarith
      · rw [div_lt_iff₀ hlin_pos]
        have := (div_lt_iff₀ hden_a1).mp hx1; push_cast at this; nlinarith
    · rintro ⟨⟨⟨hx0, _⟩, hy⟩, hfl1, hfl2⟩
      have hlin_pos : 0 < (Nat.fib (n + 1) : ℝ) * z.1 - (Nat.fib n : ℝ) := by
        have := (div_lt_iff₀ hFn1_pos).mp hx0; linarith
      refine ⟨⟨?_, ?_⟩, hy⟩
      · rw [div_lt_iff₀ hden_a1]; have := (div_lt_iff₀ hlin_pos).mp hfl2; push_cast; nlinarith
      · rw [le_div_iff₀ hden_a]; have := (le_div_iff₀ hlin_pos).mp hfl1; nlinarith
  · have hcas1 :
        (fibPrev n : ℝ) * (Nat.fib (n + 1) : ℝ) - (Nat.fib n : ℝ) * (Nat.fib n : ℝ) = -1 := by
      simpa [ho.neg_one_pow] using hcas
    rw [fibRegionDigit_eq_odd ho a, fibRegion_eq_odd ho, mem_prod, mem_prod, mem_Ico, mem_Ico,
      Int.floor_eq_iff, Int.cast_natCast]
    have hle_left : (Nat.fib (n + 2) : ℝ) / Nat.fib (n + 3) ≤
        ((a : ℝ) * Nat.fib n + fibPrev n) / ((a : ℝ) * Nat.fib (n + 1) + Nat.fib n) := by
      rw [hF2, hF3, div_le_div_iff₀ hden_2 hden_a]; nlinarith
    have hlt_right : (((a + 1 : ℕ) : ℝ) * Nat.fib n + fibPrev n) /
          (((a + 1 : ℕ) : ℝ) * Nat.fib (n + 1) + Nat.fib n) <
        (Nat.fib n : ℝ) / Nat.fib (n + 1) := by
      rw [div_lt_div_iff₀ hden_a1 hFn1_pos]; nlinarith
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hy⟩
      have hlin_neg : (Nat.fib (n + 1) : ℝ) * z.1 - (Nat.fib n : ℝ) < 0 := by
        have := (lt_div_iff₀ hFn1_pos).mp (hx2.trans hlt_right); linarith
      refine ⟨⟨⟨hle_left.trans hx1, hx2.trans hlt_right⟩, hy⟩, ?_, ?_⟩
      · rw [le_div_iff_of_neg hlin_neg]; have := (div_le_iff₀ hden_a).mp hx1; nlinarith
      · rw [div_lt_iff_of_neg hlin_neg]
        have := (lt_div_iff₀ hden_a1).mp hx2; push_cast at this; nlinarith
    · rintro ⟨⟨⟨_, hx0⟩, hy⟩, hfl1, hfl2⟩
      have hlin_neg : (Nat.fib (n + 1) : ℝ) * z.1 - (Nat.fib n : ℝ) < 0 := by
        have := (lt_div_iff₀ hFn1_pos).mp hx0; linarith
      refine ⟨⟨?_, ?_⟩, hy⟩
      · rw [div_le_iff₀ hden_a]; have := (le_div_iff_of_neg hlin_neg).mp hfl1; nlinarith
      · rw [lt_div_iff₀ hden_a1]; have := (div_lt_iff_of_neg hlin_neg).mp hfl2; push_cast; nlinarith

private lemma inv_goldenRatio_eq : (Real.goldenRatio)⁻¹ = (√5 - 1) / 2 := by
  rw [Real.inv_goldenRatio, Real.goldenConj]; ring

private lemma iterate_gaussMap_eq_inv_goldenRatio_iff {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) (n : ℕ) :
    gaussMap^[n] x = (Real.goldenRatio)⁻¹ ↔ ∀ k, n < k → cfDigit x k = 1 := by
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  have hd_all : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j :=
    (irrational_iff_forall_one_le_cfDigit hx_ico).mp hx_irr
  obtain ⟨heval, _, _, _, _, hdig_gr⟩ := golden_ratio_infEval_witness
  have hx_inf : x = infEvalInt 0 (cfDigit x) := eq_infEvalInt_of_one_le_cfDigit hx_ico hd_all
  have hgm_eq : gaussMap^[n] x = infEvalInt 0 (fun i ↦ cfDigit x (n + i)) := by
    conv_lhs => rw [hx_inf]
    exact iterate_gaussMap_infEvalInt_zero hd_all n
  constructor
  · intro heq k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show n + 1 ≤ k by omega)
    have hshift : cfDigit x (n + (m + 1)) = cfDigit (gaussMap^[n] x) (m + 1) := by
      rw [hgm_eq, cfDigit_infEvalInt_zero (fun i hi ↦ hd_all (n + i) (by omega)) (Nat.succ_pos m)]
    rw [show m + (n + 1) = n + (m + 1) by omega, hshift, heq, inv_goldenRatio_eq]
    exact hdig_gr (m + 1) (Nat.succ_pos m)
  · intro hones
    rw [hgm_eq, inv_goldenRatio_eq, ← heval, infEvalInt_def, infEvalInt_def]
    congr 1; funext m
    rw [finEvalInt_def, finEvalInt_def]
    congr 1; refine List.map_congr_left fun i _ ↦ hones (n + (i + 1)) (by omega)

private lemma eventually_snd_gt_half_of_ones {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hx_irr : Irrational x) {N : ℕ} (hones : ∀ k, N < k → cfDigit x k = 1) :
    ∀ m, N + 3 ≤ m → 1 / (2 : ℝ) < (nakadaMap^[m] (x, 0)).2 := by
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  have hgz : ∀ k : ℕ, gaussMap^[k] x ≠ 0 := fun k ↦ by
    simpa [Int.fract_eq_self.mpr hx_ico] using Irrational.iterate_gaussMap_fract_ne_zero hx_irr k
  have hd_all : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j :=
    (irrational_iff_forall_one_le_cfDigit hx_ico).mp hx_irr
  intro m hm
  rw [iterate_nakadaMap_zero_snd_eq_div hx_ico (by omega) fun k _ ↦ hgz k]
  have hqm_pos : (0 : ℝ) < cfDenSeq (cfDigit x) m :=
    Nat.cast_pos.mpr (cfDenSeq_pos fun j hj _ ↦ hd_all j hj)
  rw [div_lt_div_iff₀ (by norm_num) hqm_pos, one_mul]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hq_rec1 : cfDenSeq (cfDigit x) (r + (N + 3)) =
      cfDenSeq (cfDigit x) (r + (N + 2)) + cfDenSeq (cfDigit x) (r + (N + 1)) := by
    have hstep := cfDenSeq_add_two (cfDigit x) (r + (N + 1))
    rw [show r + (N + 1) + 2 = r + (N + 3) by omega,
      show r + (N + 1) + 1 = r + (N + 2) by omega, hones (r + (N + 3)) (by omega), one_mul] at hstep
    exact hstep
  have hq_rec0 : cfDenSeq (cfDigit x) (r + (N + 2)) =
      cfDenSeq (cfDigit x) (r + (N + 1)) + cfDenSeq (cfDigit x) (r + N) := by
    have hstep := cfDenSeq_add_two (cfDigit x) (r + N)
    rw [show r + N + 2 = r + (N + 2) by omega, show r + N + 1 = r + (N + 1) by omega,
      hones (r + (N + 2)) (by omega), one_mul] at hstep
    exact hstep
  have hq_pos0 : 0 < cfDenSeq (cfDigit x) (r + N) := cfDenSeq_pos fun j hj _ ↦ hd_all j hj
  rw [show r + (N + 3) - 1 = r + (N + 2) by omega]
  exact_mod_cast (by omega : cfDenSeq (cfDigit x) (r + (N + 3)) <
    cfDenSeq (cfDigit x) (r + (N + 2)) * 2)

/-- **Domain characterization for Fibonacci continued fractions**: for an irrational
`x ∈ (0, 1)`, the Nakada orbit of `(x, 0)` enters `jumpRegion 2` infinitely often if and only if
`gaussMap^[n] x ≠ (Real.goldenRatio)⁻¹` for every `n : ℕ`. -/
theorem entersInfinitelyOften_fib_iff_not_preimage_inv_goldenRatio {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x) :
    EntersInfinitelyOften (jumpRegion 2) (x, 0) ↔
      ∀ n : ℕ, gaussMap^[n] x ≠ (Real.goldenRatio)⁻¹ := by
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx
  have hgz : ∀ k : ℕ, gaussMap^[k] x ≠ 0 := fun k ↦ by
    simpa [Int.fract_eq_self.mpr hx_ico] using Irrational.iterate_gaussMap_fract_ne_zero hx_irr k
  have hd_all : ∀ j, 1 ≤ j → 1 ≤ cfDigit x j :=
    (irrational_iff_forall_one_le_cfDigit hx_ico).mp hx_irr
  constructor
  · intro hinf n hpre
    obtain ⟨m, hm_gt, hm_mem⟩ := hinf (n + 3)
    have hgt := eventually_snd_gt_half_of_ones hx hx_irr
      ((iterate_gaussMap_eq_inv_goldenRatio_iff hx hx_irr n).mp hpre) m (by omega)
    have hle : (nakadaMap^[m] (x, 0)).2 ≤ 1 / (2 : ℝ) := by simpa using hm_mem.2.2
    linarith
  · intro hnot M
    have hnot_tail : ¬ ∀ k, M < k → cfDigit x k = 1 := fun hones ↦
      hnot M ((iterate_gaussMap_eq_inv_goldenRatio_iff hx hx_irr M).mpr hones)
    push Not at hnot_tail
    obtain ⟨k, hk_gt, hk_ne1⟩ := hnot_tail
    have hk_ge2 : 2 ≤ cfDigit x k := by have := hd_all k (by omega); omega
    refine ⟨k, hk_gt, ?_⟩
    rw [mem_jumpRegion_iff, iterate_nakadaMap_fst]
    refine ⟨iterate_gaussMap_mem_Ico hx_ico k, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
    rw [iterate_nakadaMap_snd_succ_eq_inv hx_ico (hgz m)]
    have hnn : 0 ≤ (nakadaMap^[m] (x, 0)).2 :=
      (iterate_nakadaMap_mem_nakadaDomain ⟨hx_ico, le_rfl, zero_le_one⟩ m).2.1
    have h2 : (2 : ℝ) ≤ cfDigit x (m + 1) := by exact_mod_cast hk_ge2
    exact ⟨inv_nonneg.mpr (by linarith), by
      rw [Nat.cast_ofNat, one_div]; exact inv_anti₀ (by norm_num) (by linarith)⟩

private lemma isAlgebraic_of_iterate_gaussMap_eq_inv_goldenRatio {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hx_irr : Irrational x) {n : ℕ}
    (hpre : gaussMap^[n] x = (Real.goldenRatio)⁻¹) : IsAlgebraic ℚ x := by
  have hx_ico := Ioo_subset_Ico_self hx
  have hd_all := (irrational_iff_forall_one_le_cfDigit hx_ico).mp hx_irr
  have hphi_sq : ((Real.goldenRatio)⁻¹) ^ 2 + (Real.goldenRatio)⁻¹ - 1 = 0 := by
    rw [inv_goldenRatio_eq]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  cases n with
  | zero =>
    rw [Function.iterate_zero_apply] at hpre
    refine ⟨Polynomial.X ^ 2 + Polynomial.X - 1, fun h0 ↦ ?_, ?_⟩
    · have h2 := congrArg (fun p : ℚ[X] ↦ p.coeff 2) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_zero] at h2
      norm_num at h2
    · simp only [map_sub, map_add, map_pow, Polynomial.aeval_X, map_one, hpre]; exact hphi_sq
  | succ m =>
    have hmob := eq_mobius_gaussMap hx_ico (n := m + 1) (Nat.succ_pos m) fun k hk _ ↦ hd_all k hk
    rw [Nat.add_sub_cancel, hpre] at hmob
    set p1 : ℤ := (cfNumSeq (cfDigit x) (m + 1) : ℤ); set p0 : ℤ := (cfNumSeq (cfDigit x) m : ℤ)
    set q1 : ℤ := (cfDenSeq (cfDigit x) (m + 1) : ℤ); set q0 : ℤ := (cfDenSeq (cfDigit x) m : ℤ)
    have hq1_pos : (0 : ℝ) < q1 := by
      simpa [q1] using Nat.cast_pos (α := ℝ).mpr (cfDenSeq_pos fun j hj _ ↦ hd_all j hj)
    have hq0_nn : (0 : ℝ) ≤ q0 := by simp [q0]
    have hden_pos : 0 < (q1 : ℝ) + (Real.goldenRatio)⁻¹ * q0 := by
      nlinarith [inv_pos.mpr Real.goldenRatio_pos]
    have hmob' : x = ((p1 : ℝ) + (Real.goldenRatio)⁻¹ * p0) /
        ((q1 : ℝ) + (Real.goldenRatio)⁻¹ * q0) := by
      simpa only [p1, p0, q1, q0, Int.cast_natCast] using hmob
    have hlin : ((q0 : ℝ) * x - p0) * (Real.goldenRatio)⁻¹ = (p1 : ℝ) - q1 * x := by
      have h := (eq_div_iff hden_pos.ne').mp hmob'; linarith
    let A : ℚ[X] := Polynomial.C (p1 : ℚ) - Polynomial.C (q1 : ℚ) * Polynomial.X
    let B : ℚ[X] := Polynomial.C (q0 : ℚ) * Polynomial.X - Polynomial.C (p0 : ℚ)
    let P : ℚ[X] := A ^ 2 + A * B - B ^ 2
    refine ⟨P, fun hP0 ↦ ?_, ?_⟩
    · let c2 : ℚ := (q1 : ℚ) ^ 2 - q1 * q0 - q0 ^ 2
      let c1 : ℚ := -2 * p1 * q1 + p1 * q0 + p0 * q1 + 2 * p0 * q0
      let c0 : ℚ := (p1 : ℚ) ^ 2 - p1 * p0 - p0 ^ 2
      have hP_exp : P = Polynomial.C c2 * Polynomial.X ^ 2 + Polynomial.C c1 * Polynomial.X +
          Polynomial.C c0 := by
        simp only [P, A, B, c2, c1, c0, map_sub, map_add, map_mul, map_pow, map_neg, map_ofNat]
        ring
      have h0 : (q1 : ℚ) ^ 2 - q1 * q0 - q0 ^ 2 = 0 := by
        have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 2) (hP_exp.symm.trans hP0)
        rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
          ite_eq_left rfl, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          Polynomial.coeff_zero] at hc
        simpa [c2] using hc
      rcases eq_or_ne q0 0 with hq0_zero | hq0_ne
      · exact hq1_pos.ne' (by exact_mod_cast sq_eq_zero_iff.mp (by simpa [hq0_zero] using h0))
      · have hq0R : (q0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq0_ne
        have h0R : (q1 : ℝ) ^ 2 - q1 * q0 - q0 ^ 2 = 0 := by exact_mod_cast h0
        have hr_pos : 0 < (q1 : ℝ) / q0 := div_pos hq1_pos (lt_of_le_of_ne hq0_nn hq0R.symm)
        have hratio : ((q1 : ℝ) / q0) ^ 2 - (q1 : ℝ) / q0 - 1 = 0 := by field_simp [hq0R]; linarith
        have hsqrt5 : 2 * ((q1 : ℝ) / q0) - 1 = √5 := by
          rw [← Real.sqrt_sq (by nlinarith : 0 ≤ 2 * ((q1 : ℝ) / q0) - 1)]
          exact congrArg Real.sqrt (by nlinarith)
        exact Real.goldenRatio_irrational ⟨(q1 : ℚ) / q0, by
          rw [Real.goldenRatio, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]; linarith⟩
    · simp only [P, A, B, map_sub, map_add, map_pow, map_mul, Polynomial.aeval_C,
        Polynomial.aeval_X, eq_ratCast, Rat.cast_intCast]
      rw [← hlin]; linear_combination ((q0 : ℝ) * x - p0) ^ 2 * hphi_sq

/-- Every transcendental real number `x ∈ (0, 1)` enters `jumpRegion 2` infinitely often under
`nakadaMap`, so its Fibonacci continued-fraction expansion is always well-defined. -/
theorem entersInfinitelyOften_fib_of_transcendental {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (htr : Transcendental ℚ x) : EntersInfinitelyOften (jumpRegion 2) (x, 0) := by
  have hx_irr : Irrational x := fun ⟨q, hq⟩ ↦
    htr ⟨Polynomial.X - Polynomial.C q, Polynomial.X_sub_C_ne_zero q, by simp [← hq]⟩
  rw [entersInfinitelyOften_fib_iff_not_preimage_inv_goldenRatio hx hx_irr]
  intro n hpre
  exact htr (isAlgebraic_of_iterate_gaussMap_eq_inv_goldenRatio hx hx_irr hpre)

end FibonacciCF

/-! ### 6. Domain-Authentic Erratum-Sharpness and Joint Non-Vacuity Witnesses -/

section Witnesses

/-- **Height-guard sharpness witness**: for `b = 2`, `W = [1, 1]`, `a = 2`, the irrational point
`x = [0; 1, 1, 2, 1, 1, …]` satisfies `(x, 0) ∈ Δ_{[1, 1]}(2)`, yet
`hittingTime (jumpRegion 2) (x, 0) = 2 ≠ 3 = W.length + 1` because `(𝒢^2(x, 0)).2 = 1 / 2`. -/
theorem jumpCF_erratum_guard_witness :
    let d : ℕ → ℕ := fun k ↦ if k = 3 then 2 else 1
    let x : ℝ := infEvalInt 0 d
    (x, (0 : ℝ)) ∈ fibRegionDigit 2 2 ∧
      Irrational x ∧
      hittingTime (jumpRegion 2) (x, 0) = 2 ∧
      hittingTime (jumpRegion 2) (x, 0) ≠ (((fibWord 2).length + 1 : ℕ) : ℕ∞) := by
  let d : ℕ → ℕ := fun k ↦ if k = 3 then 2 else 1
  let x : ℝ := infEvalInt 0 d
  have hd : ∀ i, 1 ≤ i → 1 ≤ d i := fun i _ ↦ by dsimp [d]; split_ifs <;> omega
  have hx_irr : Irrational x := irrational_infEvalInt 0 hd
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := ⟨(infEvalInt_zero_pos hd).le, infEvalInt_zero_lt_one hd⟩
  have hdig : ∀ k, 1 ≤ k → cfDigit x k = d k := fun k hk ↦ cfDigit_infEvalInt_zero hd hk
  have hxJ : (x, (0 : ℝ)) ∈ jumpRegion 2 := by
    rw [mem_jumpRegion_iff]; exact ⟨hx_ico, le_rfl, by norm_num⟩
  have hmem : (x, (0 : ℝ)) ∈ fibRegionDigit 2 2 := by
    rw [fibRegionDigit_def,
      mem_jumpRegionWordDigit_iff_of_irrational (by omega : 1 < 2)
        (fun w hw ↦ (isJumpWord_fibWord 2 w hw).1) le_rfl hxJ hx_irr]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [length_fibWord] at hi; rw [hdig (i + 1) (by omega)]; interval_cases i <;> rfl
    · rw [length_fibWord, hdig 3 (by omega)]; rfl
  have hgz : ∀ k : ℕ, gaussMap^[k] x ≠ 0 := fun k ↦ by
    simpa [Int.fract_eq_self.mpr hx_ico] using Irrational.iterate_gaussMap_fract_ne_zero hx_irr k
  have hy1 : (nakadaMap^[1] (x, 0)).2 = 1 := by
    rw [iterate_nakadaMap_snd_succ_eq_inv hx_ico (hgz 0), hdig 1 le_rfl]; simp [d]
  have hy2 : (nakadaMap^[2] (x, 0)).2 = 1 / 2 := by
    rw [iterate_nakadaMap_snd_succ_eq_inv hx_ico (hgz 1), hy1, hdig 2 (by omega)]; norm_num [d]
  have hht : hittingTime (jumpRegion 2) (x, 0) = ((2 : ℕ) : ℕ∞) := by
    refine hittingTime_eq_nat_iff.mpr ⟨by omega, ?_, fun m hm1 hmlt hm ↦ ?_⟩
    · rw [mem_jumpRegion_iff, iterate_nakadaMap_fst, hy2]
      exact ⟨iterate_gaussMap_mem_Ico hx_ico 2, by norm_num⟩
    · obtain rfl : m = 1 := by omega
      rw [mem_jumpRegion_iff, hy1] at hm; norm_num at hm
  exact ⟨hmem, hx_irr, hht, by rw [hht, length_fibWord]; decide⟩

/-- **Joint intended-domain non-vacuity witness for Fibonacci continued fractions**: for the
irrational point `x = [0; 1, 2, 1, 2, …] ∈ (0, 1)`, `(x, 0)` lies in `Δ_1(2)` (satisfying the sharp
guard `1 < 2`), enters `jumpRegion 2` infinitely often with exact hitting time `2`, induced matrix
`[[1, 2], [1, 3]]`, and exact induced GCF coefficients `α_Δ(x, 0) = -1` and `β_Δ(x, 0) = 4`. -/
theorem fibCF_joint_nonvacuity_witness :
    let d : ℕ → ℕ := fun k ↦ if Odd k then 1 else 2
    let x : ℝ := infEvalInt 0 d
    (x, (0 : ℝ)) ∈ fibRegionDigit 1 2 ∧
      inducedNakadaMap (jumpRegion 2) (x, 0) ∈ fibRegionDigit 1 2 ∧
      EntersInfinitelyOften (jumpRegion 2) (x, 0) ∧
      hittingTime (jumpRegion 2) (x, 0) = 2 ∧
      inducedMatrix (jumpRegion 2) (x, 0) =
        Matrix.of (fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => (1 : ℤ) | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 3) ∧
      inducedAlpha (jumpRegion 2) (x, 0) = -1 ∧
      inducedBeta (jumpRegion 2) (x, 0) = 4 := by
  let d : ℕ → ℕ := fun k ↦ if Odd k then 1 else 2
  let x : ℝ := infEvalInt 0 d
  have hd : ∀ i, 1 ≤ i → 1 ≤ d i := fun i _ ↦ by dsimp [d]; split_ifs <;> omega
  have hx_irr : Irrational x := irrational_infEvalInt 0 hd
  have hx_oo : x ∈ Ioo (0 : ℝ) 1 := ⟨infEvalInt_zero_pos hd, infEvalInt_zero_lt_one hd⟩
  have hx_ico : x ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hx_oo
  have hdig : ∀ k, 1 ≤ k → cfDigit x k = d k := fun k hk ↦ cfDigit_infEvalInt_zero hd hk
  have hgz : ∀ k : ℕ, gaussMap^[k] x ≠ 0 := fun k ↦ by
    simpa [Int.fract_eq_self.mpr hx_ico] using Irrational.iterate_gaussMap_fract_ne_zero hx_irr k
  have hxJ : (x, (0 : ℝ)) ∈ jumpRegion 2 := by
    rw [mem_jumpRegion_iff]; exact ⟨hx_ico, le_rfl, by norm_num⟩
  have hmem0 : (x, (0 : ℝ)) ∈ fibRegionDigit 1 2 := by
    rw [fibRegionDigit_def,
      mem_jumpRegionWordDigit_iff_of_irrational (by omega : 1 < 2)
        (fun w hw ↦ (isJumpWord_fibWord 1 w hw).1) le_rfl hxJ hx_irr]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rw [length_fibWord] at hi; obtain rfl : i = 0 := by omega
      rw [hdig 1 le_rfl]; simp [d, fibWord_def]
    · rw [length_fibWord, hdig 2 (by omega)]; simp [d]
  have hguard : 0 < ((x, (0 : ℝ)).2) ∨
      ¬ (2 ≤ (fibWord 1).length ∧ (fibWord 1)[0]? = some 1 ∧ (fibWord 1)[1]? = some (2 - 1)) :=
    Or.inr fun h ↦ by simp [length_fibWord] at h
  have hht : hittingTime (jumpRegion 2) (x, 0) = ((2 : ℕ) : ℕ∞) := by
    simpa [length_fibWord] using hittingTime_jumpRegion_eq (by omega : 1 < 2) (isJumpWord_fibWord 1)
      le_rfl hmem0 hguard
  have hgm2 : gaussMap^[2] x = x := by
    have hshift : (fun i ↦ d (2 + i)) = d := funext fun i ↦ by
      dsimp [d]
      have hiff : Odd (2 + i) ↔ Odd i :=
        ⟨fun ⟨r, hr⟩ ↦ ⟨r - 1, by omega⟩, fun ⟨r, hr⟩ ↦ ⟨r + 1, by omega⟩⟩
      simp [hiff]
    change gaussMap^[2] (infEvalInt 0 d) = infEvalInt 0 d
    rw [iterate_gaussMap_infEvalInt_zero hd 2, hshift]
  have hfst1 : (inducedNakadaMap (jumpRegion 2) (x, 0)).1 = x := by
    rw [inducedNakadaMap_of_hittingTime_eq_nat hht, iterate_nakadaMap_fst, hgm2]
  have hmem1_J : inducedNakadaMap (jumpRegion 2) (x, 0) ∈ jumpRegion 2 :=
    inducedNakadaMap_mem_of_ne_top (by rw [hht]; exact ENat.natCast_ne_top 2)
  have hmem1 : inducedNakadaMap (jumpRegion 2) (x, 0) ∈ fibRegionDigit 1 2 := by
    have hirr1 : Irrational (inducedNakadaMap (jumpRegion 2) (x, 0)).1 := by
      rw [hfst1]; exact hx_irr
    rw [fibRegionDigit_def,
      mem_jumpRegionWordDigit_iff_of_irrational (by omega : 1 < 2)
        (fun w hw ↦ (isJumpWord_fibWord 1 w hw).1) le_rfl hmem1_J hirr1, hfst1]
    exact (mem_jumpRegionWordDigit_iff_of_irrational (by omega : 1 < 2)
      (fun w hw ↦ (isJumpWord_fibWord 1 w hw).1) le_rfl hxJ hx_irr).mp hmem0
  have hmem1_word : inducedNakadaMap (jumpRegion 2) (x, 0) ∈ jumpRegionWord 2 (fibWord 1) :=
    jumpRegionWordDigit_subset_jumpRegionWord (by omega)
      (fun w hw ↦ (isJumpWord_fibWord 1 w hw).1) le_rfl hmem1
  have hinf : EntersInfinitelyOften (jumpRegion 2) (x, 0) := by
    rw [entersInfinitelyOften_fib_iff_not_preimage_inv_goldenRatio hx_oo hx_irr]
    intro n hpre
    have h2 := (iterate_gaussMap_eq_inv_goldenRatio_iff hx_oo hx_irr n).mp hpre
      (2 * (n + 1)) (by omega)
    rw [hdig (2 * (n + 1)) (by omega)] at h2
    have hnot_odd : ¬ Odd (2 * (n + 1)) := by rintro ⟨r, hr⟩; omega
    simp [d, hnot_odd] at h2
  have hmat : inducedMatrix (jumpRegion 2) (x, 0) =
      Matrix.of (fun i j : Fin 2 ↦ match i, j with
        | 0, 0 => (1 : ℤ) | 0, 1 => 2 | 1, 0 => 1 | 1, 1 => 3) := by
    rw [inducedMatrix_fib_eq (n := 1) (a := 2) le_rfl hmem0 (Or.inr (by omega))]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have halpha : inducedAlpha (jumpRegion 2) (x, 0) = -1 := by
    rw [inducedAlpha_jumpRegion_eq (by omega : 1 < 2) (isJumpWord_fibWord 1) (isJumpWord_fibWord 1)
      le_rfl hmem0 hmem1_word hguard, length_fibWord, wordDen_fibWord]
    norm_num [Nat.fib_two]
  have hbeta : inducedBeta (jumpRegion 2) (x, 0) = 4 := by
    rw [inducedBeta_jumpRegion_eq (by omega : 1 < 2) (isJumpWord_fibWord 1) (isJumpWord_fibWord 1)
      le_rfl hmem0 hmem1_word hguard, wordDen_fibWord_append, wordDen_fibWord, wordNum_fibWord]
    norm_num [Nat.fib_two]
  exact ⟨hmem0, hmem1, hinf, hht, hmat, halpha, hbeta⟩

end Witnesses

end Papers.arxiv_2508_19743
