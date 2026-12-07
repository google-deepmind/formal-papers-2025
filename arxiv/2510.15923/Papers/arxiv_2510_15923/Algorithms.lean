module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2510_15923.Basic
public import Papers.arxiv_2510_15923.SpectralBinet
public import Papers.arxiv_2510_15923.VectorRep

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small Steps and Large Steps Vector Zeckendorf Algorithms

This module formalizes in Lean with standard axioms the Small Steps and Large Steps decomposition
algorithms for multidimensional $k$-bonacci vector Zeckendorf representations, their index upper
bounds $j_{\mathrm{ssb}}$ and $j_{\mathrm{lsb}}$, concrete worked examples for $k = 3$, the
geometric and spectral proof of the logarithmic bound on $j_{\mathrm{lsb}}$ for $k = 3$, and the
general logarithmic bound conjecture for $k \ge 3$.

## Main declarations

- **Norms and list bound**: `maxKbonacciIndex_list_sum_le`, `vecNormSq`, `vecEuclidNorm`,
  `vecEuclidNorm_eq_euclideanNorm`, `vecInfNorm`, `vecInfNorm_le_vecEuclidNorm`,
  `vecEuclidNorm_le_sqrt_mul_vecInfNorm`.
- **Small Steps**: `smallStepsDecomp`, `sum_smallStepsDecomp`, `smallStepsBound`,
  `maxKbonacciIndex_le_smallStepsBound`, `vecZeckendorfGreedy_smallStepsBound`,
  `smallStepsBound_le_mul_vecInfNorm`, `smallSteps_example_two_neg_two`,
  `smallSteps_example_three_zero`.
- **Large Steps**: `closestKbonacciIndex`, `one_le_closestKbonacciIndex`,
  `vecNormSq_sub_closestKbonacciIndex_le`, `largeStepsDecomp`, `sum_largeStepsDecomp`,
  `largeStepsBound`, `maxKbonacciIndex_le_largeStepsBound`, `vecZeckendorfGreedy_largeStepsBound`,
  `largeSteps_example_two_neg_two`, `largeSteps_example_three_zero`.
- **$k = 3$ analysis and conjecture**: `kbonacciVec_three_complex`,
  `norm_tribonacciNegComplex_eq_vecEuclidNorm`, `exists_tribonacciNegComplex_in_cone`,
  `exists_kbonacciVec_three_in_cone`, `exists_kbonacciVec_three_contraction`,
  `exists_largeStepsBound_le_log_k3`, `exists_largeStepsBound_le_log_vecInfNorm_k3`,
  `exists_largeStepsBound_le_mul_log_vecInfNorm_k3`, `largeStepsBound_sup_euclid_isBigO_log_k3`,
  `largeStepsBound_sup_inf_isBigO_log_k3`, `LargeStepsLogBoundConjecture`,
  `largeStepsLogBoundConjecture_three`, `largeStepsBound_sup_inf_isBigO_of_conjecture`.

## Source correspondence

- Definitions 1.15 and 1.17, Theorem 1.16, and Examples 2.3, 2.4, 2.6, 2.7: `smallStepsDecomp`,
  `smallStepsBound`, `closestKbonacciIndex`, `largeStepsDecomp`, `largeStepsBound`,
  `maxKbonacciIndex_le_smallStepsBound`, `smallSteps_example_two_neg_two`,
  `smallSteps_example_three_zero`, `largeSteps_example_two_neg_two`,
  `largeSteps_example_three_zero`.
- Theorem 1.18, Section 2.3 (1)–(3), and Conjecture 1.19: `exists_kbonacciVec_three_in_cone`,
  `exists_kbonacciVec_three_contraction`, `exists_largeStepsBound_le_log_k3`,
  `largeStepsBound_sup_inf_isBigO_log_k3`, `LargeStepsLogBoundConjecture`,
  `largeStepsLogBoundConjecture_three`, `largeStepsBound_sup_inf_isBigO_of_conjecture`.
-/

public section
noncomputable section

open scoped Real

namespace Papers.arxiv_2510_15923

/-! ### 1. List Decomposition Support Bound and Canonical Vector Norms -/

private theorem foldr_max_zero_ge_of_mem {L : List ℕ} {x : ℕ} (hx : x ∈ L) :
    x ≤ L.foldr max 0 := by
  induction L with
  | nil => cases hx
  | cons a L ih =>
    rcases List.mem_cons.mp hx with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

private theorem foldr_max_zero_le_of_forall {L : List ℕ} {B : ℕ} (h : ∀ x ∈ L, x ≤ B) :
    L.foldr max 0 ≤ B := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    exact max_le (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem cast_foldr_max_zero_le {L : List ℕ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x ∈ L, (x : ℝ) ≤ B) : (((L.foldr max 0 : ℕ) : ℝ)) ≤ B := by
  induction L with
  | nil => simpa using hB
  | cons a L ih =>
    simp only [List.foldr_cons, Nat.cast_max]
    exact max_le (h a List.mem_cons_self) (ih fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private theorem list_map_sum_eq_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L : List ℕ) :
    (L.map f).sum = ∑ r ∈ Finset.Icc 1 L.length, f (L.getD (r - 1) 0) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [Icc_insert_left (by omega), Finset.sum_insert (by simp), Nat.sub_self, List.getD_cons_zero]
    congr 1; rw [ih, sum_Icc_shift 1 L.length 1]; refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by have := (Finset.mem_Icc.mp ht).1; omega⟩
    simp

/-- Support bound for any nonempty list of positive $k$-bonacci vector indices: if
`v = ∑_{m ∈ L} X_{-m}` with `L ≠ []` and all `m ≥ 1`, then
`J(v) ≤ k * (L.length - 1) + max_{m ∈ L} m`. -/
theorem maxKbonacciIndex_list_sum_le {k : ℕ} (hk : 2 ≤ k) {L : List ℕ} (hL : L ≠ [])
    (hpos : ∀ m ∈ L, 1 ≤ m) :
    maxKbonacciIndex k hk ((L.map fun m : ℕ ↦ kbonacciVec k (-(m : ℤ))).sum) ≤
      k * (L.length - 1) + L.foldr max 0 := by
  have hlen : 1 ≤ L.length := Nat.one_le_iff_ne_zero.mpr (List.length_pos_iff.mpr hL).ne'
  let idx : ℕ → ℕ := fun r ↦ L.getD (r - 1) 0
  have hmem : ∀ r ∈ Finset.Icc 1 L.length, idx r ∈ L := fun r hr ↦ by
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr; have hlt : r - 1 < L.length := by omega
    simp [idx, List.getD_eq_getElem?_getD, hlt]
  rw [list_map_sum_eq_sum_Icc (fun m : ℕ ↦ kbonacciVec k (-(m : ℤ))) L]
  refine (maxKbonacciIndex_sum_le hk hlen idx fun r hr ↦ hpos _ (hmem r hr)).trans ?_
  exact Nat.add_le_add_left (Finset.sup_le fun r hr ↦ foldr_max_zero_ge_of_mem (hmem r hr)) _

/-- Squared Euclidean norm `∑ i, |v i|^2` of an integer vector `v : Fin m → ℤ`. -/
def vecNormSq {m : ℕ} (v : Fin m → ℤ) : ℕ := ∑ i : Fin m, (v i).natAbs ^ 2

/-- Unfolding equation for `vecNormSq`. -/
theorem vecNormSq_def {m : ℕ} (v : Fin m → ℤ) :
    vecNormSq v = ∑ i : Fin m, (v i).natAbs ^ 2 := by rfl

@[simp, grind =] theorem vecNormSq_zero (m : ℕ) : vecNormSq (0 : Fin m → ℤ) = 0 := by
  simp [vecNormSq]
@[simp, grind =] theorem vecNormSq_neg {m : ℕ} (v : Fin m → ℤ) : vecNormSq (-v) = vecNormSq v := by
  simp [vecNormSq]

@[simp, grind =] theorem vecNormSq_eq_zero_iff {m : ℕ} {v : Fin m → ℤ} :
    vecNormSq v = 0 ↔ v = 0 := by
  rw [vecNormSq_def, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ by simpa using h i (Finset.mem_univ i), fun hv i _ ↦ by simp [hv]⟩

theorem vecNormSq_pos_iff {m : ℕ} {v : Fin m → ℤ} : 0 < vecNormSq v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, vecNormSq_eq_zero_iff]

/-- Real cast of `vecNormSq v` as the sum of squared real coordinates `∑ i, (v i : ℝ)^2`. -/
theorem coe_vecNormSq {m : ℕ} (v : Fin m → ℤ) :
    (vecNormSq v : ℝ) = ∑ i : Fin m, (v i : ℝ) ^ 2 := by
  rw [vecNormSq_def, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs]

/-- Real Euclidean ($L^2$) norm `√(∑ i, (v i)^2)` of an integer vector `v : Fin m → ℤ`. -/
def vecEuclidNorm {m : ℕ} (v : Fin m → ℤ) : ℝ := √(vecNormSq v : ℝ)

/-- Unfolding equation for `vecEuclidNorm`. -/
theorem vecEuclidNorm_def {m : ℕ} (v : Fin m → ℤ) : vecEuclidNorm v = √(vecNormSq v : ℝ) := by rfl

/-- `vecEuclidNorm v` agrees with the canonical `EuclideanSpace ℝ (Fin m)` (`PiLp 2`) norm. -/
theorem vecEuclidNorm_eq_euclideanNorm {m : ℕ} (v : Fin m → ℤ) :
    vecEuclidNorm v = ‖WithLp.toLp 2 (fun i : Fin m ↦ (v i : ℝ))‖ := by
  rw [vecEuclidNorm_def, coe_vecNormSq, EuclideanSpace.norm_eq]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, sq_abs]

@[simp, grind =] theorem vecEuclidNorm_zero (m : ℕ) : vecEuclidNorm (0 : Fin m → ℤ) = 0 := by
  simp [vecEuclidNorm]
/-- Nonnegativity of `vecEuclidNorm v`. -/
theorem vecEuclidNorm_nonneg {m : ℕ} (v : Fin m → ℤ) : 0 ≤ vecEuclidNorm v := Real.sqrt_nonneg _
@[simp, grind =] theorem sq_vecEuclidNorm {m : ℕ} (v : Fin m → ℤ) :
    vecEuclidNorm v ^ 2 = (vecNormSq v : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
theorem vecEuclidNorm_pos_iff {m : ℕ} {v : Fin m → ℤ} : 0 < vecEuclidNorm v ↔ v ≠ 0 := by
  rw [vecEuclidNorm_def, Real.sqrt_pos, Nat.cast_pos, vecNormSq_pos_iff]

/-- Every nonzero integer vector `v : Fin m → ℤ` satisfies `1 ≤ vecEuclidNorm v`. -/
theorem one_le_vecEuclidNorm_of_ne_zero {m : ℕ} {v : Fin m → ℤ} (hv : v ≠ 0) :
    1 ≤ vecEuclidNorm v := by
  rw [vecEuclidNorm_def, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (by exact_mod_cast (vecNormSq_pos_iff.mpr hv))

private theorem vecEuclidNorm_sub_le {m : ℕ} (u w : Fin m → ℤ) :
    vecEuclidNorm (u - w) ≤ vecEuclidNorm u + vecEuclidNorm w := by
  rw [vecEuclidNorm_eq_euclideanNorm, vecEuclidNorm_eq_euclideanNorm,
    vecEuclidNorm_eq_euclideanNorm, show WithLp.toLp 2 (fun i : Fin m ↦ ((u - w) i : ℝ)) =
      WithLp.toLp 2 (fun i : Fin m ↦ (u i : ℝ)) - WithLp.toLp 2 (fun i : Fin m ↦ (w i : ℝ)) by
      ext i; simp]
  exact norm_sub_le _ _

private theorem vecEuclidNorm_le_add_sub {m : ℕ} (u w : Fin m → ℤ) :
    vecEuclidNorm w ≤ vecEuclidNorm u + vecEuclidNorm (u - w) := by
  conv_lhs => rw [show w = u - (u - w) by ext i; simp]
  exact vecEuclidNorm_sub_le u (u - w)

/-- Supremum ($L^\infty$) norm `‖fun i ↦ (v i : ℝ)‖` of an integer vector `v : Fin m → ℤ`. -/
def vecInfNorm {m : ℕ} (v : Fin m → ℤ) : ℝ := ‖fun i : Fin m ↦ (v i : ℝ)‖

/-- Unfolding equation for `vecInfNorm`. -/
theorem vecInfNorm_def {m : ℕ} (v : Fin m → ℤ) :
    vecInfNorm v = ‖fun i : Fin m ↦ (v i : ℝ)‖ := by rfl

@[simp, grind =] theorem vecInfNorm_zero (m : ℕ) : vecInfNorm (0 : Fin m → ℤ) = 0 := by
  rw [vecInfNorm_def, show (fun i : Fin m ↦ ((0 : Fin m → ℤ) i : ℝ)) = 0 by ext; simp, norm_zero]
/-- Nonnegativity of `vecInfNorm v`. -/
theorem vecInfNorm_nonneg {m : ℕ} (v : Fin m → ℤ) : 0 ≤ vecInfNorm v := norm_nonneg _
/-- Coordinatewise bound `|(v i : ℝ)| ≤ vecInfNorm v`. -/
theorem abs_le_vecInfNorm {m : ℕ} (v : Fin m → ℤ) (i : Fin m) : |(v i : ℝ)| ≤ vecInfNorm v := by
  simpa [vecInfNorm_def, Real.norm_eq_abs] using norm_le_pi_norm (fun j : Fin m ↦ (v j : ℝ)) i

/-- Every nonzero integer vector `v : Fin m → ℤ` satisfies `1 ≤ vecInfNorm v`. -/
theorem one_le_vecInfNorm_of_ne_zero {m : ℕ} {v : Fin m → ℤ} (hv : v ≠ 0) : 1 ≤ vecInfNorm v := by
  obtain ⟨i, hi⟩ : ∃ i : Fin m, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  exact (by exact_mod_cast Int.one_le_abs hi : (1 : ℝ) ≤ |(v i : ℝ)|).trans (abs_le_vecInfNorm v i)

/-- Lower Lipschitz bound `‖v‖_∞ ≤ ‖v‖_2` between the $L^\infty$ and $L^2$ norms on `Fin m → ℤ`. -/
theorem vecInfNorm_le_vecEuclidNorm {m : ℕ} (v : Fin m → ℤ) : vecInfNorm v ≤ vecEuclidNorm v := by
  rw [vecInfNorm_def, pi_norm_le_iff_of_nonneg (vecEuclidNorm_nonneg v)]; intro i
  rw [Real.norm_eq_abs, vecEuclidNorm_def, ← Real.sqrt_sq_eq_abs, coe_vecNormSq]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j : ℝ))
    (Finset.mem_univ i))

/-- Upper Lipschitz bound `‖v‖_2 ≤ √m * ‖v‖_∞` between the $L^2$ and $L^\infty$ norms on
`Fin m → ℤ`. -/
theorem vecEuclidNorm_le_sqrt_mul_vecInfNorm {m : ℕ} (v : Fin m → ℤ) :
    vecEuclidNorm v ≤ √(m : ℝ) * vecInfNorm v := by
  rw [vecEuclidNorm_def, ← Real.sqrt_sq (vecInfNorm_nonneg v), ← Real.sqrt_mul (Nat.cast_nonneg m),
    coe_vecNormSq]
  have hsum : ∑ i : Fin m, (v i : ℝ) ^ 2 ≤ ∑ _ : Fin m, vecInfNorm v ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_vecInfNorm v i) 2
  exact Real.sqrt_le_sqrt (hsum.trans_eq (by simp))

/-! ### 2. Small Steps Decomposition and Bound (`j_{ssb}`) -/

private theorem inf'_univ_lt_zero_iff {m : ℕ} (hm : 0 < m) (v : Fin m → ℤ) :
    Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ v < 0 ↔ ∃ i : Fin m, v i < 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ lt_of_le_of_lt (Finset.inf'_le v (Finset.mem_univ i)) hi⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ v; exact ⟨i, hi ▸ h⟩

private theorem list_flatMap_map_sum {α M : Type*} [AddCommMonoid M] (f : α → List ℕ)
    (g : ℕ → M) : ∀ l : List α, ((l.flatMap f).map g).sum = (l.map fun a ↦ ((f a).map g).sum).sum
  | [] => by simp
  | a :: l => by simp [List.flatMap_cons, list_flatMap_map_sum f g l]

private theorem length_flatMap_finRange_replicate {m : ℕ} (c : Fin m → ℕ) :
    ((List.finRange m).flatMap fun i ↦ List.replicate (c i) (i.1 + 1)).length = ∑ i : Fin m, c i :=
  by rw [List.length_flatMap]; simp only [List.length_replicate, Fin.sum_univ_def]

/-- Small Steps index list decomposing `v ∈ ℤ^{k-1}` (`2 ≤ k`) into positive indices in
`{1, ..., k}`: if some coordinate is negative, `|v_m|` copies of `k` followed by `v_i - v_m`
copies of `i + 1` for each coordinate `i`; otherwise `v_i` copies of `i + 1` for each `i`. -/
def smallStepsDecomp (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : List ℕ :=
  let vm := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v
  if ∃ i : Fin (k - 1), v i < 0 then
    List.replicate (-vm).toNat k ++
      (List.finRange (k - 1)).flatMap fun i ↦ List.replicate (v i - vm).toNat (i.1 + 1)
  else (List.finRange (k - 1)).flatMap fun i ↦ List.replicate (v i).toNat (i.1 + 1)

/-- Unfolding equation for `smallStepsDecomp`. -/
theorem smallStepsDecomp_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    smallStepsDecomp k hk v =
      let vm := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v
      if ∃ i : Fin (k - 1), v i < 0 then
        List.replicate (-vm).toNat k ++
          (List.finRange (k - 1)).flatMap fun i ↦ List.replicate (v i - vm).toNat (i.1 + 1)
      else (List.finRange (k - 1)).flatMap fun i ↦ List.replicate (v i).toNat (i.1 + 1) := by rfl

/-- Every index in `smallStepsDecomp k hk v` lies in `{1, ..., k}`. -/
theorem mem_smallStepsDecomp_bounds {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) {n : ℕ}
    (hn : n ∈ smallStepsDecomp k hk v) : 1 ≤ n ∧ n ≤ k := by
  rw [smallStepsDecomp_def] at hn; dsimp only at hn; split_ifs at hn with hneg
  · rcases List.mem_append.mp hn with h1 | h2
    · rw [(List.mem_replicate.mp h1).2]; omega
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h2; rw [(List.mem_replicate.mp hi).2]
      have := i.2; omega
  · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hn; rw [(List.mem_replicate.mp hi).2]
    have := i.2; omega

/-- The $k$-bonacci vectors indexed by `smallStepsDecomp k hk v` sum to `v`. -/
@[simp, grind =] theorem sum_smallStepsDecomp {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    ((smallStepsDecomp k hk v).map fun n : ℕ ↦ kbonacciVec k (-(n : ℤ))).sum = v := by
  have hbasis : ∀ c : Fin (k - 1) → ℕ,
      (((List.finRange (k - 1)).flatMap fun i ↦ List.replicate (c i) (i.1 + 1)).map
        fun n : ℕ ↦ kbonacciVec k (-(n : ℤ))).sum = fun r : Fin (k - 1) ↦ (c r : ℤ) := by
    intro c; rw [list_flatMap_map_sum]
    have hterm : ∀ i : Fin (k - 1),
        ((List.replicate (c i) (i.1 + 1)).map fun n : ℕ ↦ kbonacciVec k (-(n : ℤ))).sum =
          (c i : ℤ) • Pi.single i (1 : ℤ) := fun i ↦ by
      rw [List.map_replicate, List.sum_replicate,
        kbonacciVec_neg_of_mem_Icc (by omega) (by have := i.2; omega),
        show (⟨i.1 + 1 - 1, by omega⟩ : Fin (k - 1)) = i from Fin.ext (by simp), natCast_zsmul]
    simp_rw [hterm, ← Fin.sum_univ_def]; ext r; simp [Finset.sum_apply, Pi.single_apply]
  rw [smallStepsDecomp_def]; dsimp only; split_ifs with hneg
  · set vm := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v
    rw [List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      kbonacciVec_neg_self hk, hbasis (fun i ↦ (v i - vm).toNat)]
    have hvm_lt : vm < 0 := (inf'_univ_lt_zero_iff (by omega) v).mpr hneg
    ext r; simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    have hle : vm ≤ v r := Finset.inf'_le v (Finset.mem_univ r)
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -vm), Int.toNat_of_nonneg (by omega : 0 ≤ v r - vm)]
    ring
  · rw [hbasis (fun i ↦ (v i).toNat)]; push Not at hneg; ext r; exact Int.toNat_of_nonneg (hneg r)

/-- Small Steps upper bound `j_{ssb}` on the maximal $k$-bonacci index `J(v)`. -/
def smallStepsBound (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  let vm := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v
  if ∃ i : Fin (k - 1), v i < 0 then (-vm).toNat * k + ∑ i : Fin (k - 1), (v i - vm).toNat * k
  else k * (∑ i : Fin (k - 1), (v i).toNat) - 1

/-- Unfolding equation for `smallStepsBound`. -/
theorem smallStepsBound_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    smallStepsBound k hk v =
      let vm := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v
      if ∃ i : Fin (k - 1), v i < 0 then (-vm).toNat * k + ∑ i : Fin (k - 1), (v i - vm).toNat * k
      else k * (∑ i : Fin (k - 1), (v i).toNat) - 1 := by rfl

/-- Small Steps upper bound theorem: for every `2 ≤ k` and every nonzero `v ∈ ℤ^{k-1}`,
`J(v) ≤ j_{ssb}(v)`. -/
theorem maxKbonacciIndex_le_smallStepsBound {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hv : v ≠ 0) : maxKbonacciIndex k hk v ≤ smallStepsBound k hk v := by
  have hv_sum := sum_smallStepsDecomp hk v
  have hne : smallStepsDecomp k hk v ≠ [] := fun hemp ↦ hv (by rw [← hv_sum, hemp]; simp)
  have hle := maxKbonacciIndex_list_sum_le hk hne fun m hm ↦
    (mem_smallStepsDecomp_bounds hk v hm).1
  rw [hv_sum] at hle; refine hle.trans ?_
  rw [smallStepsDecomp_def, smallStepsBound_def]; dsimp only; split_ifs with hneg
  · set vm := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v
    have hvm_lt : vm < 0 := (inf'_univ_lt_zero_iff (by omega) v).mpr hneg
    have hvm_pos : 1 ≤ (-vm).toNat := by omega
    rw [List.length_append, List.length_replicate, length_flatMap_finRange_replicate]
    have hmax_le : (List.replicate (-vm).toNat k ++
        (List.finRange (k - 1)).flatMap fun i ↦ List.replicate (v i - vm).toNat (i.1 + 1)).foldr
        max 0 ≤ k := foldr_max_zero_le_of_forall fun x hx ↦ by
      rcases List.mem_append.mp hx with h1 | h2
      · rw [(List.mem_replicate.mp h1).2]
      · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h2; rw [(List.mem_replicate.mp hi).2]
        have := i.2; omega
    set S := ∑ i : Fin (k - 1), (v i - vm).toNat
    have hmul : k * ((-vm).toNat + S - 1) + k = (-vm).toNat * k + ∑ i : Fin (k - 1),
        (v i - vm).toNat * k := by
      rw [← Finset.sum_mul, ← Nat.add_mul, mul_comm _ k]
      obtain ⟨t, ht⟩ : ∃ t, (-vm).toNat + S = t + 1 := ⟨(-vm).toNat + S - 1, by omega⟩
      rw [ht]; simp [Nat.mul_add]
    omega
  · push Not at hneg; rw [length_flatMap_finRange_replicate]
    have hmax_le : ((List.finRange (k - 1)).flatMap fun i ↦
        List.replicate (v i).toNat (i.1 + 1)).foldr max 0 ≤ k - 1 :=
      foldr_max_zero_le_of_forall fun x hx ↦ by
        obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hx; rw [(List.mem_replicate.mp hi).2]
        have := i.2; omega
    set S := ∑ i : Fin (k - 1), (v i).toNat
    have hS_pos : 1 ≤ S := by
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv (funext hall)
      have hi_pos : 1 ≤ (v i).toNat := by have := hneg i; omega
      exact hi_pos.trans (Finset.single_le_sum (f := fun j : Fin (k - 1) ↦ (v j).toNat)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    obtain ⟨t, ht⟩ : ∃ t, S = t + 1 := ⟨S - 1, by omega⟩
    rw [ht, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]; omega

/-- Running `vecZeckendorfGreedy` at `smallStepsBound k hk v` recovers `satisfyingRep k hk v` for
all nonzero `v ∈ ℤ^{k-1}`. -/
theorem vecZeckendorfGreedy_smallStepsBound {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hv : v ≠ 0) : vecZeckendorfGreedy k v (smallStepsBound k hk v) = satisfyingRep k hk v :=
  vecZeckendorfGreedy_eq_satisfyingRep hk v (maxKbonacciIndex_le_smallStepsBound hk hv)

/-- Linear growth bound `j_{ssb}(v) ≤ 2 k^2 ‖v‖_∞` on the Small Steps bound (`2 ≤ k`). -/
theorem smallStepsBound_le_mul_vecInfNorm {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    (smallStepsBound k hk v : ℝ) ≤ 2 * (k : ℝ) ^ 2 * vecInfNorm v := by
  rw [smallStepsBound_def]; dsimp only
  set vm := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v
  have hvm_abs : -(vecInfNorm v) ≤ (vm : ℝ) := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ v
    have hcast : (vm : ℝ) = (v i : ℝ) := by exact_mod_cast hi
    linarith [(abs_le.mp (abs_le_vecInfNorm v i)).1]
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  split_ifs with hneg
  · have hvm_lt : vm < 0 := (inf'_univ_lt_zero_iff (by omega) v).mpr hneg
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
    have h1 : ((-vm).toNat : ℝ) ≤ vecInfNorm v := by
      have hcast : ((-vm).toNat : ℝ) = -(vm : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ -vm)
      linarith
    have h2 : ∀ i : Fin (k - 1),
        (((v i - vm).toNat * k : ℕ) : ℝ) ≤ 2 * vecInfNorm v * (k : ℝ) := fun i ↦ by
      push_cast; have hle_i : vm ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
      have hcast : ((v i - vm).toNat : ℝ) = (v i : ℝ) - (vm : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ v i - vm)
      exact mul_le_mul_of_nonneg_right
        (by linarith [(abs_le.mp (abs_le_vecInfNorm v i)).2]) (Nat.cast_nonneg k)
    calc ((-vm).toNat : ℝ) * (k : ℝ) + ∑ i : Fin (k - 1), ↑((v i - vm).toNat * k)
        ≤ vecInfNorm v * (k : ℝ) + ∑ _ : Fin (k - 1), 2 * vecInfNorm v * (k : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg k))
            (Finset.sum_le_sum fun i _ ↦ h2 i)
      _ = (k : ℝ) * (1 + 2 * ((k - 1 : ℕ) : ℝ)) * vecInfNorm v := by simp; ring
      _ ≤ 2 * (k : ℝ) ^ 2 * vecInfNorm v := mul_le_mul_of_nonneg_right
          (by rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; nlinarith) (vecInfNorm_nonneg v)
  · push Not at hneg; refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ?_
    rw [Nat.cast_mul, Nat.cast_sum]
    have hsum : ∑ i : Fin (k - 1), ((v i).toNat : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * vecInfNorm v := by
      refine (Finset.sum_le_sum (g := fun _ ↦ vecInfNorm v) fun i _ ↦ ?_).trans_eq (by simp)
      have hcast : ((v i).toNat : ℝ) = (v i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (hneg i)
      linarith [(abs_le.mp (abs_le_vecInfNorm v i)).2]
    refine (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k)).trans ?_
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right
      (by rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; nlinarith) (vecInfNorm_nonneg v)

private theorem eq_sr_and_max_three {v : Fin 2 → ℤ} {c : ℕ →₀ ℕ} {J : ℕ}
    (hsr : IsSatisfyingRep 3 c) (heval : vecRepEval 3 c = v)
    (hJ_mem : c J ≠ 0) (hJ_top : ∀ i, c i ≠ 0 → i ≤ J) :
    satisfyingRep 3 (by decide) v = c ∧ maxKbonacciIndex 3 (by decide) v = J := by
  have hsr_eq := (eq_satisfyingRep_of_isSatisfyingRepOf (by decide : 2 ≤ 3) ⟨hsr, heval⟩).symm
  refine ⟨hsr_eq, le_antisymm ?_ ?_⟩
  · rw [maxKbonacciIndex_le_iff (by decide), hsr_eq]
    exact fun i hi ↦ hJ_top i (Finsupp.mem_support_iff.mp hi)
  · rw [maxKbonacciIndex_def, hsr_eq]
    exact Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hJ_mem)

/-- Concrete Small Steps verification for `k = 3` and `v = (2, -2)`: `smallStepsBound` equals `18`,
and the satisfying representation is `X_{-2} + X_{-3} + X_{-6} + X_{-7}`. -/
theorem smallSteps_example_two_neg_two :
    smallStepsBound 3 (by decide) ![2, -2] = 18 ∧
      satisfyingRep 3 (by decide) ![2, -2] =
        Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 6 1 + Finsupp.single 7 1 ∧
      maxKbonacciIndex 3 (by decide) ![2, -2] = 7 := by
  have hssb : smallStepsBound 3 (by decide) ![2, -2] = 18 := by
    rw [smallStepsBound_def]; dsimp only
    have hneg : ∃ i : Fin 2, (![2, -2] : Fin 2 → ℤ) i < 0 := ⟨1, by decide⟩
    have hinf : Finset.univ.inf' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ (![2, -2] : Fin 2 → ℤ) = -2 :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ 1))
        (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> decide)
    rw [hinf, ite_eq_left_iff.mpr fun h ↦ absurd hneg h, Fin.sum_univ_two]; decide
  obtain ⟨_, hx2, hx3, _, _, hx6, hx7, _⟩ := kbonacciVec_three_examples
  let c : ℕ →₀ ℕ :=
    Finsupp.single 2 1 + Finsupp.single 3 1 + Finsupp.single 6 1 + Finsupp.single 7 1
  have hc_apply : ∀ i : ℕ, c i = if i = 2 ∨ i = 3 ∨ i = 6 ∨ i = 7 then 1 else 0 := fun i ↦ by
    change Finsupp.single 2 1 i + Finsupp.single 3 1 i + Finsupp.single 6 1 i +
      Finsupp.single 7 1 i = _
    simp only [Finsupp.single_apply]; split_ifs <;> omega
  have hsr : IsSatisfyingRep 3 c := by
    refine ⟨fun i hi ↦ ?_, fun i ↦ by rw [hc_apply]; split_ifs <;> omega, fun m _ hall ↦ ?_⟩
    · have hne := Finsupp.mem_support_iff.mp hi; rw [hc_apply] at hne; split_ifs at hne <;> omega
    · have h0 := hall 0 (by decide); have h1 := hall 1 (by decide); have h2 := hall 2 (by decide)
      rw [hc_apply] at h0 h1 h2; split_ifs at h0 h1 h2; omega
  have heval : vecRepEval 3 c = ![2, -2] := by
    dsimp [c]; simp only [vecRepEval_add, vecRepEval_single, Nat.cast_one, Nat.cast_ofNat, one_smul]
    rw [hx2, hx3, hx6, hx7]; ext r; fin_cases r <;> decide
  exact ⟨hssb, eq_sr_and_max_three hsr heval (by rw [hc_apply]; decide) fun i hi ↦ by
    rw [hc_apply] at hi; split_ifs at hi <;> omega⟩

/-- Concrete Small Steps verification for `k = 3` and `v = (3, 0)`: `smallStepsBound` equals `8`,
and the satisfying representation is `X_{-1} + X_{-4}`. -/
theorem smallSteps_example_three_zero :
    smallStepsBound 3 (by decide) ![3, 0] = 8 ∧
      satisfyingRep 3 (by decide) ![3, 0] = Finsupp.single 1 1 + Finsupp.single 4 1 ∧
      maxKbonacciIndex 3 (by decide) ![3, 0] = 4 := by
  have hssb : smallStepsBound 3 (by decide) ![3, 0] = 8 := by
    rw [smallStepsBound_def]; dsimp only
    have hnoneg : ¬ ∃ i : Fin 2, (![3, 0] : Fin 2 → ℤ) i < 0 := by
      rintro ⟨i, hi⟩; fin_cases i <;> revert hi <;> decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnoneg, Fin.sum_univ_two]; decide
  obtain ⟨hx1, _, _, hx4, _⟩ := kbonacciVec_three_examples
  let c : ℕ →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 4 1
  have hc_apply : ∀ i : ℕ, c i = if i = 1 ∨ i = 4 then 1 else 0 := fun i ↦ by
    change Finsupp.single 1 1 i + Finsupp.single 4 1 i = _
    simp only [Finsupp.single_apply]; split_ifs <;> omega
  have hsr : IsSatisfyingRep 3 c := by
    refine ⟨fun i hi ↦ ?_, fun i ↦ by rw [hc_apply]; split_ifs <;> omega, fun m _ hall ↦ ?_⟩
    · have hne := Finsupp.mem_support_iff.mp hi; rw [hc_apply] at hne; split_ifs at hne <;> omega
    · have h0 := hall 0 (by decide); have h1 := hall 1 (by decide)
      rw [hc_apply] at h0 h1; split_ifs at h0 h1; omega
  have heval : vecRepEval 3 c = ![3, 0] := by
    dsimp [c]; simp only [vecRepEval_add, vecRepEval_single, Nat.cast_one, Nat.cast_ofNat, one_smul]
    rw [hx1, hx4]; ext r; fin_cases r <;> decide
  exact ⟨hssb, eq_sr_and_max_three hsr heval (by rw [hc_apply]; decide) fun i hi ↦ by
    rw [hc_apply] at hi; split_ifs at hi <;> omega⟩

/-! ### 3. Closest $k$-bonacci Vector, Large Steps Algorithm, and Bound (`j_{lsb}`) -/

/-- Existence of a positive index achieving the minimum squared Euclidean distance to `v`. -/
theorem exists_min_vecNormSq_sub (k : ℕ) (v : Fin (k - 1) → ℤ) :
    ∃ n : ℕ, 1 ≤ n ∧ vecNormSq (v - kbonacciVec k (-(n : ℤ))) =
      sInf {d : ℕ | ∃ m : ℕ, 1 ≤ m ∧ vecNormSq (v - kbonacciVec k (-(m : ℤ))) = d} :=
  Nat.sInf_mem (s := {d : ℕ | ∃ m : ℕ, 1 ≤ m ∧ vecNormSq (v - kbonacciVec k (-(m : ℤ))) = d})
    ⟨vecNormSq (v - kbonacciVec k (-1)), 1, le_rfl, rfl⟩

/-- Least positive index `n ≥ 1` minimizing `‖v - X_{-n}‖_2` among all $k$-bonacci vectors. -/
def closestKbonacciIndex (k : ℕ) (v : Fin (k - 1) → ℤ) : ℕ :=
  Nat.find (exists_min_vecNormSq_sub k v)

/-- Unfolding equation for `closestKbonacciIndex`. -/
theorem closestKbonacciIndex_def (k : ℕ) (v : Fin (k - 1) → ℤ) :
    closestKbonacciIndex k v = Nat.find (exists_min_vecNormSq_sub k v) := by rfl

/-- `closestKbonacciIndex k v` is always at least `1`. -/
theorem one_le_closestKbonacciIndex (k : ℕ) (v : Fin (k - 1) → ℤ) : 1 ≤ closestKbonacciIndex k v :=
  (Nat.find_spec (exists_min_vecNormSq_sub k v)).1

/-- Squared-norm minimality of `closestKbonacciIndex k v` among all indices `m ≥ 1`. -/
theorem vecNormSq_sub_closestKbonacciIndex_le (k : ℕ) (v : Fin (k - 1) → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    vecNormSq (v - kbonacciVec k (-(closestKbonacciIndex k v : ℤ))) ≤
      vecNormSq (v - kbonacciVec k (-(m : ℤ))) := by
  rw [closestKbonacciIndex_def, (Nat.find_spec (exists_min_vecNormSq_sub k v)).2]
  exact Nat.sInf_le ⟨m, hm, rfl⟩

/-- Euclidean-norm minimality of `closestKbonacciIndex k v` among all indices `m ≥ 1`. -/
theorem vecEuclidNorm_sub_closestKbonacciIndex_le (k : ℕ) (v : Fin (k - 1) → ℤ) {m : ℕ}
    (hm : 1 ≤ m) :
    vecEuclidNorm (v - kbonacciVec k (-(closestKbonacciIndex k v : ℤ))) ≤
      vecEuclidNorm (v - kbonacciVec k (-(m : ℤ))) := by
  rw [vecEuclidNorm_def, vecEuclidNorm_def]
  exact Real.sqrt_le_sqrt (by exact_mod_cast vecNormSq_sub_closestKbonacciIndex_le k v hm)

/-- Least-index tie-breaking property of `closestKbonacciIndex k v`. -/
theorem closestKbonacciIndex_le_of_vecNormSq_le {k : ℕ} {v : Fin (k - 1) → ℤ} {m : ℕ}
    (hm : 1 ≤ m) (hle : vecNormSq (v - kbonacciVec k (-(m : ℤ))) ≤
      vecNormSq (v - kbonacciVec k (-(closestKbonacciIndex k v : ℤ)))) :
    closestKbonacciIndex k v ≤ m := by
  have hspec := (Nat.find_spec (exists_min_vecNormSq_sub k v)).2
  rw [← closestKbonacciIndex_def] at hspec
  have hge := Nat.sInf_le (s := {d : ℕ | ∃ r : ℕ, 1 ≤ r ∧
    vecNormSq (v - kbonacciVec k (-(r : ℤ))) = d}) ⟨m, hm, rfl⟩
  exact Nat.find_min' (exists_min_vecNormSq_sub k v) ⟨hm, by omega⟩

/-- Large Steps index list decomposing `v ∈ ℤ^{k-1}` (`2 ≤ k`): greedily subtracts `X_{-n_i}`
where `n_i = closestKbonacciIndex k v_i` while `‖v_i - X_{-n_i}‖_2 < ‖v_i‖_2`, and finishes any
remaining vector with `smallStepsDecomp`. -/
def largeStepsDecomp (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : List ℕ :=
  if v = 0 then []
  else
    let n₁ := closestKbonacciIndex k v; let v' := v - kbonacciVec k (-(n₁ : ℤ))
    if vecNormSq v' < vecNormSq v then n₁ :: largeStepsDecomp k hk v'
    else smallStepsDecomp k hk v
termination_by vecNormSq v
decreasing_by assumption

/-- Unfolding equation for `largeStepsDecomp`. -/
theorem largeStepsDecomp_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    largeStepsDecomp k hk v =
      if v = 0 then []
      else
        let n₁ := closestKbonacciIndex k v; let v' := v - kbonacciVec k (-(n₁ : ℤ))
        if vecNormSq v' < vecNormSq v then n₁ :: largeStepsDecomp k hk v'
        else smallStepsDecomp k hk v := by rw [largeStepsDecomp]

@[simp, grind =] theorem largeStepsDecomp_zero (k : ℕ) (hk : 2 ≤ k) :
    largeStepsDecomp k hk 0 = [] := by rw [largeStepsDecomp_def]; simp

/-- Every index in `largeStepsDecomp k hk v` is at least `1`. -/
theorem one_le_of_mem_largeStepsDecomp {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    ∀ {m : ℕ}, m ∈ largeStepsDecomp k hk v → 1 ≤ m := by
  generalize hs : vecNormSq v = s
  induction s using Nat.strongRecOn generalizing v with
  | ind s ih =>
    intro m hm; rw [largeStepsDecomp_def] at hm; by_cases hv : v = 0
    · simp [hv] at hm
    · simp only [hv, ↓reduceIte] at hm
      set n₁ := closestKbonacciIndex k v; set v' := v - kbonacciVec k (-(n₁ : ℤ))
      by_cases hdec : vecNormSq v' < vecNormSq v
      · simp only [hdec, ↓reduceIte, List.mem_cons] at hm; rcases hm with rfl | hm'
        · exact one_le_closestKbonacciIndex k v
        · exact ih (vecNormSq v') (hs ▸ hdec) v' rfl hm'
      · simp only [hdec, ↓reduceIte] at hm; exact (mem_smallStepsDecomp_bounds hk v hm).1

/-- The $k$-bonacci vectors indexed by `largeStepsDecomp k hk v` sum to `v`. -/
@[simp, grind =] theorem sum_largeStepsDecomp {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    ((largeStepsDecomp k hk v).map fun n : ℕ ↦ kbonacciVec k (-(n : ℤ))).sum = v := by
  generalize hs : vecNormSq v = s
  induction s using Nat.strongRecOn generalizing v with
  | ind s ih =>
    rw [largeStepsDecomp_def]; by_cases hv : v = 0
    · simp [hv]
    · simp only [hv, ↓reduceIte]
      set n₁ := closestKbonacciIndex k v; set v' := v - kbonacciVec k (-(n₁ : ℤ))
      by_cases hdec : vecNormSq v' < vecNormSq v
      · simp only [hdec, ↓reduceIte, List.map_cons, List.sum_cons]
        rw [ih (vecNormSq v') (hs ▸ hdec) v' rfl]; dsimp [v']; abel
      · simp only [hdec, ↓reduceIte, sum_smallStepsDecomp]

@[simp, grind =] theorem largeStepsDecomp_eq_nil_iff {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} :
    largeStepsDecomp k hk v = [] ↔ v = 0 :=
  ⟨fun h ↦ by rw [← sum_largeStepsDecomp hk v, h]; simp, fun hv ↦ hv ▸ largeStepsDecomp_zero k hk⟩

/-- Large Steps upper bound `j_{lsb} = k * (N - 1) + max_i n_i` on `J(v)`. -/
def largeStepsBound (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  k * ((largeStepsDecomp k hk v).length - 1) + (largeStepsDecomp k hk v).foldr max 0

/-- Unfolding equation for `largeStepsBound`. -/
theorem largeStepsBound_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    largeStepsBound k hk v =
      k * ((largeStepsDecomp k hk v).length - 1) + (largeStepsDecomp k hk v).foldr max 0 := by rfl

@[simp, grind =] theorem largeStepsBound_zero (k : ℕ) (hk : 2 ≤ k) :
    largeStepsBound k hk 0 = 0 := by simp [largeStepsBound]

/-- Large Steps upper bound theorem: for every `2 ≤ k` and every nonzero `v ∈ ℤ^{k-1}`,
`J(v) ≤ j_{lsb}(v)`. -/
theorem maxKbonacciIndex_le_largeStepsBound {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hv : v ≠ 0) : maxKbonacciIndex k hk v ≤ largeStepsBound k hk v := by
  have hle := maxKbonacciIndex_list_sum_le hk ((largeStepsDecomp_eq_nil_iff hk).not.mpr hv)
    fun m hm ↦ one_le_of_mem_largeStepsDecomp hk v hm
  rwa [sum_largeStepsDecomp hk v, ← largeStepsBound_def] at hle

/-- Running `vecZeckendorfGreedy` at `largeStepsBound k hk v` recovers `satisfyingRep k hk v` for
all nonzero `v ∈ ℤ^{k-1}`. -/
theorem vecZeckendorfGreedy_largeStepsBound {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hv : v ≠ 0) : vecZeckendorfGreedy k v (largeStepsBound k hk v) = satisfyingRep k hk v :=
  vecZeckendorfGreedy_eq_satisfyingRep hk v (maxKbonacciIndex_le_largeStepsBound hk hv)

/-! ### 4. Complex Bridge for $k = 3$ and Concrete Large Steps Examples -/

/-- Complex isomorphism `X_{-n, 0} + i X_{-n, 1} = tribonacciNegComplex n` for all `n : ℕ`. -/
theorem kbonacciVec_three_complex (n : ℕ) :
    (kbonacciVec 3 (-(n : ℤ)) 0 : ℂ) + Complex.I * (kbonacciVec 3 (-(n : ℤ)) 1 : ℂ) =
      tribonacciNegComplex n := by
  obtain ⟨hx1, hx2, _⟩ := kbonacciVec_three_examples
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp [kbonacciVec_zero]
    | 1 => rw [show (-(1 : ℕ) : ℤ) = -1 by rfl, hx1, tribonacciNegComplex_one]; simp
    | 2 => rw [show (-(2 : ℕ) : ℤ) = -2 by rfl, hx2, tribonacciNegComplex_two]; simp
    | m + 3 =>
      have hrec := kbonacciVec_recurrence (by decide : 2 ≤ 3) (-(m : ℤ))
      rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide] at hrec
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton] at hrec
      have hsub : ∀ r : Fin 2, kbonacciVec 3 (-((m + 3 : ℕ) : ℤ)) r =
          kbonacciVec 3 (-(m : ℤ)) r - kbonacciVec 3 (-((m + 1 : ℕ) : ℤ)) r -
            kbonacciVec 3 (-((m + 2 : ℕ) : ℤ)) r := fun r ↦ by
        have hr := congrFun hrec r
        simp only [Pi.add_apply, show -(m : ℤ) - (1 : ℕ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
          show -(m : ℤ) - (2 : ℕ) = -((m + 2 : ℕ) : ℤ) by push_cast; ring,
          show -(m : ℤ) - (3 : ℕ) = -((m + 3 : ℕ) : ℤ) by push_cast; ring] at hr
        linarith
      rw [tribonacciNegComplex_add_three, ← ih m (by omega), ← ih (m + 1) (by omega),
        ← ih (m + 2) (by omega), hsub 0, hsub 1]; push_cast; ring

private theorem norm_complex_pair_eq_sqrt (a b : ℝ) :
    ‖(a : ℂ) + Complex.I * (b : ℂ)‖ = √(a ^ 2 + b ^ 2) := by
  have hsq : ‖(a : ℂ) + Complex.I * (b : ℂ)‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- For all `n : ℕ`, `‖tribonacciNegComplex n‖ = vecEuclidNorm (kbonacciVec 3 (-n))`. -/
theorem norm_tribonacciNegComplex_eq_vecEuclidNorm (n : ℕ) :
    ‖tribonacciNegComplex n‖ = vecEuclidNorm (kbonacciVec 3 (-(n : ℤ))) := by
  rw [← kbonacciVec_three_complex n,
    show (kbonacciVec 3 (-(n : ℤ)) 0 : ℂ) = ((kbonacciVec 3 (-(n : ℤ)) 0 : ℝ) : ℂ) by simp,
    show (kbonacciVec 3 (-(n : ℤ)) 1 : ℂ) = ((kbonacciVec 3 (-(n : ℤ)) 1 : ℝ) : ℂ) by simp,
    norm_complex_pair_eq_sqrt, vecEuclidNorm_def, coe_vecNormSq, Fin.sum_univ_two]

private theorem tribonacciNorm_exp_envelopes {m : ℕ} (hm : 9 ≤ m) :
    0.486 * tribonacciRad ^ m ≤ ‖tribonacciNegComplex m‖ ∧
      ‖tribonacciNegComplex m‖ ≤ 0.621 * tribonacciRad ^ m := by
  obtain ⟨hlo, hhi⟩ := tribonacciNorm_bounds m
  obtain ⟨hA_lo, hA_hi, hB_lo, hB_hi, _, hC_hi⟩ := tribonacciCoeff_norm_bounds
  obtain ⟨heps_lo, heps_hi⟩ := tribonacciEps_bounds; obtain ⟨hrad_lo, _⟩ := tribonacciRad_bounds
  have hrad_pos : 0 < tribonacciRad := by linarith
  have heps_pos : 0 < tribonacciEps := by linarith
  have hrm_pos : 0 < tribonacciRad ^ m := pow_pos hrad_pos m
  have hrat_hi : tribonacciEps / tribonacciRad ≤ 0.54370 / 1.35620 :=
    ((div_lt_div_iff₀ hrad_pos (by norm_num)).mpr (by nlinarith)).le
  have hrat_nn : 0 ≤ tribonacciEps / tribonacciRad := div_nonneg heps_pos.le hrad_pos.le
  have hpow9 : (tribonacciEps / tribonacciRad) ^ m ≤ (0.54370 / 1.35620 : ℝ) ^ 9 :=
    (pow_le_pow_of_le_one hrat_nn (by linarith) hm).trans (pow_le_pow_left₀ hrat_nn hrat_hi 9)
  have heps_m : tribonacciEps ^ m ≤ (0.54370 / 1.35620 : ℝ) ^ 9 * tribonacciRad ^ m := by
    have heq : (tribonacciEps / tribonacciRad) ^ m * tribonacciRad ^ m = tribonacciEps ^ m := by
      rw [div_pow, div_mul_cancel₀ _ hrm_pos.ne']
    nlinarith
  have hC_term : ‖tribonacciCoeffC‖ * tribonacciEps ^ m ≤ 0.0002 * tribonacciRad ^ m := by
    have hc9 : (0.61843 : ℝ) * (0.54370 / 1.35620 : ℝ) ^ 9 < 0.0002 := by norm_num
    nlinarith [pow_nonneg heps_pos.le m]
  exact ⟨by nlinarith, by nlinarith⟩

private def tribonacciTable : ℕ → Fin 2 → ℤ
  | 1 => ![1, 0] | 2 => ![0, 1] | 3 => ![-1, -1] | 4 => ![2, 0] | 5 => ![-1, 2]
  | 6 => ![-2, -3] | 7 => ![5, 1] | 8 => ![-4, 4] | 9 => ![-3, -8] | _ => 0

private theorem kbonacciVec_three_eq_table {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) :
    kbonacciVec 3 (-(m : ℤ)) = tribonacciTable m := by
  obtain ⟨hx1, hx2, hx3, hx4, hx5, hx6, hx7, _⟩ := kbonacciVec_three_examples
  have hstep : ∀ n : ℤ,
      kbonacciVec 3 n = kbonacciVec 3 (n - 1) + kbonacciVec 3 (n - 2) + kbonacciVec 3 (n - 3) := by
    intro n; rw [kbonacciVec_recurrence (by decide : 2 ≤ 3) n,
      show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]; simp [Finset.sum_insert, add_assoc]
  have hx8 : kbonacciVec 3 (-8) = ![-4, 4] := by
    have h := hstep (-5); rw [show (-5 : ℤ) - 1 = -6 by ring, show (-5 : ℤ) - 2 = -7 by ring,
      show (-5 : ℤ) - 3 = -8 by ring, hx5, hx6, hx7] at h
    ext r; have hr := congrFun h r; fin_cases r <;> (dsimp at hr ⊢; linarith)
  have hx9 : kbonacciVec 3 (-9) = ![-3, -8] := by
    have h := hstep (-6); rw [show (-6 : ℤ) - 1 = -7 by ring, show (-6 : ℤ) - 2 = -8 by ring,
      show (-6 : ℤ) - 3 = -9 by ring, hx6, hx7, hx8] at h
    ext r; have hr := congrFun h r; fin_cases r <;> (dsimp at hr ⊢; linarith)
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 := by
    omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simpa [tribonacciTable]

private def tableDistSq (a b : ℤ) (m : ℕ) : ℕ :=
  (a - tribonacciTable m 0).natAbs ^ 2 + (b - tribonacciTable m 1).natAbs ^ 2
private theorem vecNormSq_sub_eq_tableDistSq (a b : ℤ) {m : ℕ} (hm1 : 1 ≤ m) (hm9 : m ≤ 9) :
    vecNormSq (![a, b] - kbonacciVec 3 (-(m : ℤ))) = tableDistSq a b m := by
  rw [kbonacciVec_three_eq_table hm1 hm9, vecNormSq_def, Fin.sum_univ_two]; rfl

private theorem closestKbonacciIndex_three_pair {a b : ℤ} {n₀ : ℕ}
    (hn₀1 : 1 ≤ n₀) (hn₀9 : n₀ ≤ 9) (hv_small : a.natAbs ^ 2 + b.natAbs ^ 2 ≤ 9)
    (hbest_small : tableDistSq a b n₀ ≤ 9)
    (hbefore : ∀ m ∈ Finset.Ico 1 n₀, tableDistSq a b n₀ < tableDistSq a b m)
    (hafter : ∀ m ∈ Finset.Icc (n₀ + 1) 9, tableDistSq a b n₀ ≤ tableDistSq a b m) :
    closestKbonacciIndex 3 ![a, b] = n₀ := by
  set v : Fin 2 → ℤ := ![a, b]
  have hv_sq : vecNormSq v ≤ 9 := by rw [vecNormSq_def, Fin.sum_univ_two]; exact hv_small
  have hall : ∀ m : ℕ, 1 ≤ m →
      vecNormSq (v - kbonacciVec 3 (-(n₀ : ℤ))) ≤ vecNormSq (v - kbonacciVec 3 (-(m : ℤ))) := by
    intro m hm; by_cases hm9 : m ≤ 9
    · rw [vecNormSq_sub_eq_tableDistSq a b hn₀1 hn₀9, vecNormSq_sub_eq_tableDistSq a b hm hm9]
      rcases lt_trichotomy m n₀ with hlt | rfl | hgt
      · exact (hbefore m (Finset.mem_Ico.mpr ⟨hm, hlt⟩)).le
      · exact le_rfl
      · exact hafter m (Finset.mem_Icc.mpr ⟨by omega, hm9⟩)
    · have henv := (tribonacciNorm_exp_envelopes (by omega : 9 ≤ m)).1
      rw [norm_tribonacciNegComplex_eq_vecEuclidNorm] at henv
      obtain ⟨hrad_lo, _⟩ := tribonacciRad_bounds
      have hpow10 : (1.35620 : ℝ) ^ 10 ≤ tribonacciRad ^ m :=
        (pow_le_pow_left₀ (by norm_num) hrad_lo.le 10).trans
          (pow_le_pow_right₀ (by linarith) (by omega : 10 ≤ m))
      have hXm : 10 < vecEuclidNorm (kbonacciVec 3 (-(m : ℤ))) := by
        have : (10 : ℝ) < 0.486 * (1.35620 : ℝ) ^ 10 := by norm_num
        linarith
      have hv_eu : vecEuclidNorm v ≤ 3 := by
        rw [vecEuclidNorm_def, show (3 : ℝ) = √(3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hv_sq)
      have hdiff : 7 < vecEuclidNorm (v - kbonacciVec 3 (-(m : ℤ))) := by
        linarith [vecEuclidNorm_le_add_sub v (kbonacciVec 3 (-(m : ℤ)))]
      have hsq : 49 < (vecNormSq (v - kbonacciVec 3 (-(m : ℤ))) : ℝ) := by
        rw [← sq_vecEuclidNorm]; nlinarith
      have h49 : 49 < vecNormSq (v - kbonacciVec 3 (-(m : ℤ))) := by exact_mod_cast hsq
      have hb9 : vecNormSq (v - kbonacciVec 3 (-(n₀ : ℤ))) ≤ 9 := by
        rwa [vecNormSq_sub_eq_tableDistSq a b hn₀1 hn₀9]
      omega
  have hle_n₀ : closestKbonacciIndex 3 v ≤ n₀ :=
    closestKbonacciIndex_le_of_vecNormSq_le hn₀1 (hall _ (one_le_closestKbonacciIndex 3 v))
  by_contra hne; have hmin := vecNormSq_sub_closestKbonacciIndex_le 3 v hn₀1
  rw [vecNormSq_sub_eq_tableDistSq a b (one_le_closestKbonacciIndex 3 v) (by omega),
    vecNormSq_sub_eq_tableDistSq a b hn₀1 hn₀9] at hmin
  have := hbefore _ (Finset.mem_Ico.mpr ⟨one_le_closestKbonacciIndex 3 v, by omega⟩); omega

private theorem largeStepsDecomp_three_step {a b : ℤ} {n₀ : ℕ}
    (hne : (![a, b] : Fin 2 → ℤ) ≠ 0) (hn₀1 : 1 ≤ n₀) (hn₀9 : n₀ ≤ 9)
    (hc : closestKbonacciIndex 3 ![a, b] = n₀)
    (hdec : tableDistSq a b n₀ < a.natAbs ^ 2 + b.natAbs ^ 2) :
    largeStepsDecomp 3 (by decide) ![a, b] =
      n₀ :: largeStepsDecomp 3 (by decide)
        ![a - tribonacciTable n₀ 0, b - tribonacciTable n₀ 1] := by
  rw [largeStepsDecomp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; dsimp only; rw [hc]
  have hdec' : vecNormSq (![a, b] - kbonacciVec 3 (-(n₀ : ℤ))) < vecNormSq ![a, b] := by
    rw [vecNormSq_sub_eq_tableDistSq a b hn₀1 hn₀9, vecNormSq_def, Fin.sum_univ_two]; exact hdec
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hdec' h, kbonacciVec_three_eq_table hn₀1 hn₀9]
  congr 2; ext i; fin_cases i <;> rfl

/-- Concrete Large Steps verification for `k = 3` and `v = (2, -2)`: `largeStepsDecomp` produces
`[4, 3, 1, 3, 1]` (`X_{-4} + 2 X_{-3} + 2 X_{-1}`) and `largeStepsBound = 16`. -/
theorem largeSteps_example_two_neg_two :
    largeStepsDecomp 3 (by decide) ![2, -2] = [4, 3, 1, 3, 1] ∧
      largeStepsBound 3 (by decide) ![2, -2] = 16 := by
  have hc1 : closestKbonacciIndex 3 ![2, -2] = 4 := closestKbonacciIndex_three_pair
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc2 : closestKbonacciIndex 3 ![0, -2] = 3 := closestKbonacciIndex_three_pair
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc3 : closestKbonacciIndex 3 ![1, -1] = 1 := closestKbonacciIndex_three_pair
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc4 : closestKbonacciIndex 3 ![0, -1] = 3 := closestKbonacciIndex_three_pair
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hss4 : smallStepsDecomp 3 (by decide) ![0, -1] = [3, 1] := by
    rw [smallStepsDecomp_def]; dsimp only
    have hneg : ∃ i : Fin 2, (![0, -1] : Fin 2 → ℤ) i < 0 := ⟨1, by decide⟩
    have hinf : Finset.univ.inf' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ (![0, -1] : Fin 2 → ℤ) = -1 :=
      le_antisymm (Finset.inf'_le _ (Finset.mem_univ 1))
        (Finset.le_inf' _ _ fun i _ ↦ by fin_cases i <;> decide)
    rw [hinf, ite_eq_left_iff.mpr fun h ↦ absurd hneg h]; decide
  have hl4 : largeStepsDecomp 3 (by decide) ![0, -1] = [3, 1] := by
    have hne : (![0, -1] : Fin 2 → ℤ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
    rw [largeStepsDecomp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; dsimp only; rw [hc4]
    have hndec : ¬ (vecNormSq (![0, -1] - kbonacciVec 3 (-(3 : ℕ))) < vecNormSq ![0, -1]) := by
      rw [vecNormSq_sub_eq_tableDistSq 0 (-1) (by decide) (by decide), vecNormSq_def,
        Fin.sum_univ_two]; decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hndec, hss4]
  have hl3 : largeStepsDecomp 3 (by decide) ![1, -1] = [1, 3, 1] := by
    rw [largeStepsDecomp_three_step (fun h ↦ by simpa using congrFun h 0) (by decide) (by decide)
      hc3 (by decide)]; simpa [tribonacciTable] using hl4
  have hl2 : largeStepsDecomp 3 (by decide) ![0, -2] = [3, 1, 3, 1] := by
    rw [largeStepsDecomp_three_step (fun h ↦ by simpa using congrFun h 1) (by decide) (by decide)
      hc2 (by decide)]; simpa [tribonacciTable] using hl3
  have hl1 : largeStepsDecomp 3 (by decide) ![2, -2] = [4, 3, 1, 3, 1] := by
    rw [largeStepsDecomp_three_step (fun h ↦ by simpa using congrFun h 0) (by decide) (by decide)
      hc1 (by decide)]; simpa [tribonacciTable] using hl2
  exact ⟨hl1, by rw [largeStepsBound_def, hl1]; decide⟩

/-- Concrete Large Steps verification for `k = 3` and `v = (3, 0)`: `largeStepsDecomp` produces
`[4, 1]` (`X_{-4} + X_{-1}`) and `largeStepsBound = 7`. -/
theorem largeSteps_example_three_zero :
    largeStepsDecomp 3 (by decide) ![3, 0] = [4, 1] ∧
      largeStepsBound 3 (by decide) ![3, 0] = 7 := by
  have hc1 : closestKbonacciIndex 3 ![3, 0] = 4 := closestKbonacciIndex_three_pair
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hc2 : closestKbonacciIndex 3 ![1, 0] = 1 := closestKbonacciIndex_three_pair
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hl2 : largeStepsDecomp 3 (by decide) ![1, 0] = [1] := by
    rw [largeStepsDecomp_three_step (fun h ↦ by simpa using congrFun h 0) (by decide) (by decide)
      hc2 (by decide), show (![1 - tribonacciTable 1 0, 0 - tribonacciTable 1 1] : Fin 2 → ℤ) = 0
        by ext i; fin_cases i <;> decide, largeStepsDecomp_zero]
  have hl1 : largeStepsDecomp 3 (by decide) ![3, 0] = [4, 1] := by
    rw [largeStepsDecomp_three_step (fun h ↦ by simpa using congrFun h 0) (by decide) (by decide)
      hc1 (by decide)]; simpa [tribonacciTable] using hl2
  exact ⟨hl1, by rw [largeStepsBound_def, hl1]; decide⟩

/-! ### 5. Geometric Analysis for $k = 3$ and Logarithmic Bound -/

private theorem re_mul_conj_ge_cos_of_norm_sub_le_sin {w e : ℂ} {β : ℝ} (he : ‖e‖ = 1)
    (hβ0 : 0 ≤ β) (hβ_hi : β < π / 2) (hdist : ‖w - e‖ ≤ Real.sin β) :
    0 < ‖w‖ ∧ Real.cos β * ‖w‖ ≤ (w * starRingEnd ℂ e).re := by
  have hsin_lt1 : Real.sin β < 1 := by
    rw [← Real.sin_pi_div_two]
    exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], hβ_hi.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ hβ_hi
  have hsin_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)
  have hcos_pos : 0 < Real.cos β := Real.cos_pos_of_mem_Ioo ⟨by linarith, hβ_hi⟩
  set z := w * starRingEnd ℂ e; have hz_norm : ‖z‖ = ‖w‖ := by simp [z, he]
  have he_mul : e * starRingEnd ℂ e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, he, one_pow, Complex.ofReal_one]
  have hz_sub : ‖z - 1‖ = ‖w - e‖ := by
    calc ‖z - 1‖ = ‖(w - e) * starRingEnd ℂ e‖ := by rw [sub_mul, he_mul]
      _ = ‖w - e‖ := by simp [he]
  set x := z.re; set y := z.im
  have hxy : x ^ 2 + y ^ 2 = ‖w‖ ^ 2 := by
    rw [← hz_norm, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hdisk : (x - 1) ^ 2 + y ^ 2 ≤ Real.sin β ^ 2 := by
    rw [show (x - 1) ^ 2 + y ^ 2 = ‖z - 1‖ ^ 2 by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [x, y, sq], hz_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) hdist 2
  have hx_pos : 0 < x := by
    have habs : |x - 1| ≤ Real.sin β := by
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hsin_nn] using
        Real.sqrt_le_sqrt (by linarith [sq_nonneg y] : (x - 1) ^ 2 ≤ Real.sin β ^ 2)
    linarith [(abs_le.mp habs).1]
  have hcs : Real.sin β ^ 2 + Real.cos β ^ 2 = 1 := Real.sin_sq_add_cos_sq β
  have hx_sq : Real.cos β ^ 2 * ‖w‖ ^ 2 ≤ x ^ 2 := by
    have hid : x ^ 2 - Real.cos β ^ 2 * (x ^ 2 + y ^ 2) =
        (x - Real.cos β ^ 2) ^ 2 + Real.cos β ^ 2 * (Real.sin β ^ 2 - ((x - 1) ^ 2 + y ^ 2)) := by
      linear_combination -Real.cos β ^ 2 * hcs
    have hnn := mul_nonneg (sq_nonneg (Real.cos β))
      (by linarith : 0 ≤ Real.sin β ^ 2 - ((x - 1) ^ 2 + y ^ 2))
    rw [← hxy]; linarith [sq_nonneg (x - Real.cos β ^ 2)]
  have hw_pos : 0 < ‖w‖ := by
    have : x ≤ ‖w‖ := by
      simpa [Real.sqrt_sq hx_pos.le, Real.sqrt_sq (norm_nonneg w)] using
        Real.sqrt_le_sqrt (by linarith [sq_nonneg y] : x ^ 2 ≤ ‖w‖ ^ 2)
    linarith
  have hsqrt := Real.sqrt_le_sqrt hx_sq
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcos_pos.le, Real.sqrt_sq hw_pos.le,
    Real.sqrt_sq hx_pos.le] at hsqrt
  exact ⟨hw_pos, hsqrt⟩

private theorem re_mul_conj_ge_cos_add {u e w : ℂ} {δ β : ℝ} (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    (hw : 0 < ‖w‖) (hδ0 : 0 ≤ δ) (hδ_hi : δ ≤ π / 2) (hβ0 : 0 ≤ β) (hβ_hi : β ≤ π / 2)
    (hue : Real.cos δ ≤ (u * starRingEnd ℂ e).re)
    (hwe : Real.cos β * ‖w‖ ≤ (w * starRingEnd ℂ e).re) :
    Real.cos (δ + β) * ‖w‖ ≤ (u * starRingEnd ℂ w).re := by
  set a := u * starRingEnd ℂ e; set b := (w / (‖w‖ : ℂ)) * starRingEnd ℂ e
  have ha_norm : a.re ^ 2 + a.im ^ 2 = 1 := by
    have ha1 : ‖a‖ = 1 := by simp [a, hu, he]
    rw [← one_pow 2, ← ha1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hb_norm : b.re ^ 2 + b.im ^ 2 = 1 := by
    have hb1 : ‖b‖ = 1 := by simp [b, he, hw.ne']
    rw [← one_pow 2, ← hb1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hb_re : Real.cos β ≤ b.re := by
    rw [show b.re = (w * starRingEnd ℂ e).re / ‖w‖ by simp [b, div_mul_eq_mul_div,
      Complex.div_ofReal_re], le_div_iff₀ hw]; exact hwe
  have hcosδ_nn : 0 ≤ Real.cos δ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hδ_hi⟩
  have hcosβ_nn : 0 ≤ Real.cos β := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hβ_hi⟩
  have hsinδ_nn : 0 ≤ Real.sin δ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  have hsinβ_nn : 0 ≤ Real.sin β := Real.sin_nonneg_of_nonneg_of_le_pi hβ0 (by linarith)
  have ha_im : |a.im| ≤ Real.sin δ := by
    have h1 := pow_le_pow_left₀ hcosδ_nn hue 2
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hsinδ_nn] using
      Real.sqrt_le_sqrt (by linarith [Real.sin_sq_add_cos_sq δ] : a.im ^ 2 ≤ Real.sin δ ^ 2)
  have hb_im : |b.im| ≤ Real.sin β := by
    have h1 := pow_le_pow_left₀ hcosβ_nn hb_re 2
    simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hsinβ_nn] using
      Real.sqrt_le_sqrt (by linarith [Real.sin_sq_add_cos_sq β] : b.im ^ 2 ≤ Real.sin β ^ 2)
  have hab_eq : a * starRingEnd ℂ b = u * starRingEnd ℂ (w / (‖w‖ : ℂ)) := by
    dsimp [a, b]; rw [map_mul, RingHomCompTriple.comp_apply]
    have he1 : starRingEnd ℂ e * e = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he, one_pow, Complex.ofReal_one]
    calc u * starRingEnd ℂ e * (starRingEnd ℂ (w / (‖w‖ : ℂ)) * e)
        = u * (starRingEnd ℂ e * e) * starRingEnd ℂ (w / (‖w‖ : ℂ)) := by ring
      _ = u * starRingEnd ℂ (w / (‖w‖ : ℂ)) := by rw [he1, mul_one]
  have hab_re : Real.cos (δ + β) ≤ (a * starRingEnd ℂ b).re := by
    rw [Real.cos_add]; have hre : (a * starRingEnd ℂ b).re = a.re * b.re + a.im * b.im := by simp
    have hprod_re := mul_le_mul hue hb_re hcosβ_nn (hcosδ_nn.trans hue)
    have hprod_im := mul_le_mul ha_im hb_im (abs_nonneg _) hsinδ_nn
    have him_ge : -(|a.im| * |b.im|) ≤ a.im * b.im := by rw [← abs_mul]; exact neg_abs_le _
    linarith
  rw [show (a * starRingEnd ℂ b).re = (u * starRingEnd ℂ w).re / ‖w‖ by
    rw [hab_eq, map_div₀, Complex.conj_ofReal, ← mul_div_assoc, Complex.div_ofReal_re],
    le_div_iff₀ hw] at hab_re
  exact hab_re

private theorem exists_offset_angle_approx (γ : ℝ) :
    ∃ d : ℕ, d ≤ 8 ∧ ∃ k : ℤ, |γ - (d : ℝ) * tribonacciAngle - (k : ℝ) * (2 * π)| ≤ 0.845 := by
  obtain ⟨hth_lo, hth_hi⟩ := tribonacciAngle_bounds
  have hpi_lo : (3.141592 : ℝ) < π := Real.pi_gt_d6
  have hpi_hi : π < (3.141593 : ℝ) := Real.pi_lt_d6
  have h2pi_pos : 0 < 2 * π := by linarith
  let q : ℤ := ⌊γ / (2 * π)⌋; set r : ℝ := γ - (q : ℝ) * (2 * π)
  have hr0 : 0 ≤ r := by
    have h := mul_le_mul_of_nonneg_right (Int.floor_le (γ / (2 * π))) h2pi_pos.le
    rw [div_mul_cancel₀ _ h2pi_pos.ne'] at h; linarith
  have hr_hi : r < 2 * π := by
    have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (γ / (2 * π))) h2pi_pos
    rw [div_mul_cancel₀ _ h2pi_pos.ne'] at h; linarith
  set t1 : ℝ := 6 * tribonacciAngle - 2 * (2 * π); set t2 : ℝ := 1 * tribonacciAngle
  set t3 : ℝ := 7 * tribonacciAngle - 2 * (2 * π); set t4 : ℝ := 2 * tribonacciAngle
  set t5 : ℝ := 8 * tribonacciAngle - 2 * (2 * π)
  have hmid : ∀ (a b : ℝ), a ≤ r → r ≤ b → b - a ≤ 2 * 0.845 →
      |r - a| ≤ 0.845 ∨ |r - b| ≤ 0.845 := fun a b h1 h2 hgap ↦ by
    by_cases hm : r ≤ (a + b) / 2
    · left; rw [abs_le]; constructor <;> linarith
    · right; rw [abs_le]; constructor <;> linarith
  by_cases h1 : r ≤ t1
  · rcases hmid 0 t1 hr0 h1 (by linarith) with ha | hb
    · exact ⟨0, by decide, q, by convert ha using 2; push_cast; ring⟩
    · exact ⟨6, by decide, q - 2, by convert hb using 2; dsimp [r, t1]; push_cast; ring⟩
  · by_cases h2 : r ≤ t2
    · rcases hmid t1 t2 (by linarith) h2 (by linarith) with ha | hb
      · exact ⟨6, by decide, q - 2, by convert ha using 2; dsimp [r, t1]; push_cast; ring⟩
      · exact ⟨1, by decide, q, by convert hb using 2; dsimp [r, t2]; push_cast; ring⟩
    · by_cases h3 : r ≤ t3
      · rcases hmid t2 t3 (by linarith) h3 (by linarith) with ha | hb
        · exact ⟨1, by decide, q, by convert ha using 2; dsimp [r, t2]; push_cast; ring⟩
        · exact ⟨7, by decide, q - 2, by convert hb using 2; dsimp [r, t3]; push_cast; ring⟩
      · by_cases h4 : r ≤ t4
        · rcases hmid t3 t4 (by linarith) h4 (by linarith) with ha | hb
          · exact ⟨7, by decide, q - 2, by convert ha using 2; dsimp [r, t3]; push_cast; ring⟩
          · exact ⟨2, by decide, q, by convert hb using 2; dsimp [r, t4]; ring⟩
        · by_cases h5 : r ≤ t5
          · rcases hmid t4 t5 (by linarith) h5 (by linarith) with ha | hb
            · exact ⟨2, by decide, q, by convert ha using 2; dsimp [r, t4]; ring⟩
            · exact ⟨8, by decide, q - 2, by convert hb using 2; dsimp [r, t5]; push_cast; ring⟩
          · rcases hmid t5 (2 * π) (by linarith) hr_hi.le (by linarith) with ha | hb
            · exact ⟨8, by decide, q - 2, by convert ha using 2; dsimp [r, t5]; push_cast; ring⟩
            · exact ⟨0, by decide, q + 1, by convert hb using 2; dsimp [r]; push_cast; ring⟩

/-- Complex wedge coverage for $k = 3$ (`P = M = 9`): for every `n ≥ 9` and every nonzero `z : ℂ`,
one of the nine consecutive values `tribonacciNegComplex m` (`n ≤ m ≤ n + 8`) lies within angle
`π / 3` of `z`, i.e., `(z * conj (Z_{-m})).re ≥ (1 / 2) * ‖z‖ * ‖Z_{-m}‖`. -/
theorem exists_tribonacciNegComplex_in_cone {n : ℕ} (hn : 9 ≤ n) {z : ℂ} (hz : z ≠ 0) :
    ∃ m ∈ Finset.Icc n (n + 8),
      (1 / 2 : ℝ) * ‖z‖ * ‖tribonacciNegComplex m‖ ≤
        (z * starRingEnd ℂ (tribonacciNegComplex m)).re := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  obtain ⟨hA_lo, _, _, _, _, _⟩ := tribonacciCoeff_norm_bounds
  have hA_pos : 0 < ‖tribonacciCoeffA‖ := by linarith
  have hrad_pos : 0 < tribonacciRad := tribonacciRad_sq_mul_eps.1
  let φ := Complex.arg z; let ψ := Complex.arg tribonacciCoeffA
  obtain ⟨d, hd8, k, hk_approx⟩ :=
    exists_offset_angle_approx (φ - ψ - (n : ℝ) * tribonacciAngle)
  let m := n + d; have hm9 : 9 ≤ m := by omega
  refine ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
  let u := Complex.exp ((φ : ℂ) * Complex.I); let α := ψ + (m : ℝ) * tribonacciAngle
  let e := Complex.exp ((α : ℂ) * Complex.I)
  have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hz_eq : z = (‖z‖ : ℂ) * u := (Complex.norm_mul_exp_arg_mul_I z).symm
  have hA_eq : tribonacciCoeffA = (‖tribonacciCoeffA‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I tribonacciCoeffA).symm
  have hue_re : Real.cos 0.845 ≤ (u * starRingEnd ℂ e).re := by
    have hconj : starRingEnd ℂ e = Complex.exp (((-α : ℝ) : ℂ) * Complex.I) := by
      dsimp [e]; rw [← Complex.exp_conj]; simp
    have hmul : u * starRingEnd ℂ e = Complex.exp (((φ - α : ℝ) : ℂ) * Complex.I) := by
      rw [hconj, ← Complex.exp_add]; congr 1; push_cast; ring
    have hre : (u * starRingEnd ℂ e).re = Real.cos (φ - α) := by
      rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im]; ring
    rw [hre, show Real.cos (φ - α) = Real.cos |φ - α - (k : ℝ) * (2 * π)| by
      rw [Real.cos_abs, show φ - α - (k : ℝ) * (2 * π) = (φ - α) - k • (2 * π) by simp]
      exact (Real.cos_periodic.sub_zsmul_eq k).symm]
    have habs_le : |φ - α - (k : ℝ) * (2 * π)| ≤ 0.845 := by
      convert hk_approx using 2; dsimp [α, m]; push_cast; ring
    exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.pi_gt_three]⟩
      ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ habs_le
  set scale : ℝ := ‖tribonacciCoeffA‖ * tribonacciRad ^ m
  have hscale_pos : 0 < scale := mul_pos hA_pos (pow_pos hrad_pos m)
  set w : ℂ := tribonacciNegComplex m / (scale : ℂ)
  have hw_dist : ‖w - e‖ ≤ Real.sin 0.121 := by
    have htA : tribonacciCoeffA * (tribonacciRad : ℂ) ^ m *
        Complex.exp (Complex.I * (m : ℂ) * (tribonacciAngle : ℂ)) = (scale : ℂ) * e := by
      rw [hA_eq, show (‖tribonacciCoeffA‖ : ℂ) * Complex.exp ((ψ : ℂ) * Complex.I) *
          (tribonacciRad : ℂ) ^ m * Complex.exp (Complex.I * (m : ℂ) * (tribonacciAngle : ℂ)) =
          (scale : ℂ) * (Complex.exp ((ψ : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (m : ℂ) * (tribonacciAngle : ℂ))) by
        dsimp [scale]; push_cast; ring, ← Complex.exp_add]
      dsimp [e, α]; congr 2; push_cast; ring
    have hexp := tribonacciNegComplex_eq_exp_mul m; rw [htA] at hexp
    set tB := tribonacciCoeffB * (tribonacciRad : ℂ) ^ m *
      Complex.exp (-Complex.I * (m : ℂ) * (tribonacciAngle : ℂ))
    set tC := tribonacciCoeffC * (tribonacciEps : ℂ) ^ m
    have hdiff : w - e = (tB + tC) / (scale : ℂ) := by
      dsimp [w]; rw [hexp]; field_simp [hscale_pos.ne']; ring
    rw [hdiff, norm_div, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le]
    have heps_nn : 0 ≤ tribonacciEps := by linarith [tribonacciEps_bounds.1]
    have hn1 : ‖tB‖ = ‖tribonacciCoeffB‖ * tribonacciRad ^ m := by
      dsimp [tB]; rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg
        hrad_pos.le, show -Complex.I * (m : ℂ) * (tribonacciAngle : ℂ) =
          ((-(m : ℝ) * tribonacciAngle : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hn2 : ‖tC‖ = ‖tribonacciCoeffC‖ * tribonacciEps ^ m := by
      dsimp [tC]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg heps_nn]
    have hnum_le := (norm_add_le tB tC).trans_eq (by rw [hn1, hn2])
    have hquot : (‖tribonacciCoeffB‖ * tribonacciRad ^ m +
        ‖tribonacciCoeffC‖ * tribonacciEps ^ m) / scale =
        (‖tribonacciCoeffB‖ + ‖tribonacciCoeffC‖ * (tribonacciEps / tribonacciRad) ^ m) /
          ‖tribonacciCoeffA‖ := by
      dsimp [scale]; rw [div_pow]; field_simp [hA_pos.ne', (pow_pos hrad_pos m).ne']
    exact ((div_le_div_iff_of_pos_right hscale_pos).mpr hnum_le).trans
      (hquot ▸ (tribonacciAngle_error_lt hm9).1.le)
  obtain ⟨hw_pos, hwe_re⟩ := re_mul_conj_ge_cos_of_norm_sub_le_sin he_norm (by norm_num)
    (by linarith [Real.pi_gt_three]) hw_dist
  have huw := re_mul_conj_ge_cos_add hu_norm he_norm hw_pos (by norm_num)
    (by linarith [Real.pi_gt_three]) (by norm_num) (by linarith [Real.pi_gt_three]) hue_re hwe_re
  have hcos_half : (1 / 2 : ℝ) ≤ Real.cos (0.845 + 0.121) := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos.antitoneOn ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
      ⟨by positivity, by linarith [Real.pi_gt_three]⟩ (by linarith [Real.pi_gt_three])
  have huw' := (mul_le_mul_of_nonneg_right hcos_half hw_pos.le).trans huw
  have hw_eq : tribonacciNegComplex m = (scale : ℂ) * w := by dsimp [w]; field_simp [hscale_pos.ne']
  have hnorm_Z : ‖tribonacciNegComplex m‖ = scale * ‖w‖ := by
    rw [hw_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hscale_pos.le]
  have hre_Z : (z * starRingEnd ℂ (tribonacciNegComplex m)).re =
      ‖z‖ * scale * (u * starRingEnd ℂ w).re := by
    conv_lhs => rw [hz_eq, hw_eq]
    rw [map_mul, Complex.conj_ofReal, show (‖z‖ : ℂ) * u * ((scale : ℂ) * starRingEnd ℂ w) =
      ((‖z‖ * scale : ℝ) : ℂ) * (u * starRingEnd ℂ w) by push_cast; ring, Complex.re_ofReal_mul]
  rw [hnorm_Z, hre_Z]; nlinarith [mul_pos hz_pos hscale_pos]

/-- Euclidean wedge coverage for $k = 3$ (`P = M = 9`): for every `n ≥ 9` and every nonzero vector
`u : EuclideanSpace ℝ (Fin 2)`, one of the nine consecutive $3$-bonacci vectors `X_{-m}`
(`n ≤ m ≤ n + 8`) lies in the closed cone of semiangle `π / 3` around `u`. -/
theorem exists_kbonacciVec_three_in_cone {n : ℕ} (hn : 9 ≤ n) {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ 0) :
    ∃ m ∈ Finset.Icc n (n + 8),
      (1 / 2 : ℝ) * ‖u‖ *
          ‖WithLp.toLp 2 (fun i : Fin 2 ↦ (kbonacciVec 3 (-(m : ℤ)) i : ℝ))‖ ≤
        inner ℝ u (WithLp.toLp 2 (fun i : Fin 2 ↦ (kbonacciVec 3 (-(m : ℤ)) i : ℝ))) := by
  let z : ℂ := (u 0 : ℂ) + Complex.I * (u 1 : ℂ)
  have hz_norm : ‖z‖ = ‖u‖ := by
    rw [norm_complex_pair_eq_sqrt, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  obtain ⟨m, hm_mem, hm_re⟩ := exists_tribonacciNegComplex_in_cone hn
    (norm_ne_zero_iff.mp (hz_norm ▸ norm_ne_zero_iff.mpr hu))
  refine ⟨m, hm_mem, ?_⟩
  rw [← hz_norm, ← vecEuclidNorm_eq_euclideanNorm, ← norm_tribonacciNegComplex_eq_vecEuclidNorm]
  convert hm_re using 1
  rw [← kbonacciVec_three_complex m, PiLp.inner_apply, Fin.sum_univ_two]; dsimp [z]; simp; ring

/-- Uniform Euclidean contraction for $k = 3$: there exist `λ ∈ (0, 1)` and `R > 0` such that for
every `v ∈ ℤ²` with `vecEuclidNorm v ≥ R`, there exists `n ≥ 1` with
`vecEuclidNorm (v - X_{-n}) ≤ λ * vecEuclidNorm v` (and hence `closestKbonacciIndex 3 v` contracts
by at least `λ`). -/
theorem exists_kbonacciVec_three_contraction :
    ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ v : Fin 2 → ℤ, R ≤ vecEuclidNorm v →
      (∃ n : ℕ, 1 ≤ n ∧ vecEuclidNorm (v - kbonacciVec 3 (-(n : ℤ))) ≤ lam * vecEuclidNorm v) ∧
        vecEuclidNorm (v - kbonacciVec 3 (-(closestKbonacciIndex 3 v : ℤ))) ≤
          lam * vecEuclidNorm v := by
  obtain ⟨hrad_lo, hrad_hi⟩ := tribonacciRad_bounds
  have hrad_gt1 : 1 < tribonacciRad := by linarith
  let γ : ℝ := 0.486 / (2 * 0.621 * (1.35621 : ℝ) ^ 9)
  have hγ_pos : 0 < γ := by positivity
  have hγ_lt : γ < 1 / 2 := by dsimp [γ]; norm_num
  let lam : ℝ := √(1 - γ / 2); have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
  have hlam_lt1 : lam < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  let R : ℝ := max 2 (2 * (0.621 * tribonacciRad ^ 17))
  have hR_ge2 : (2 : ℝ) ≤ R := le_max_left _ _
  refine ⟨lam, hlam_pos, hlam_lt1, R, by linarith, fun v hvR ↦ ?_⟩
  suffices hex : ∃ m : ℕ, 1 ≤ m ∧
      vecEuclidNorm (v - kbonacciVec 3 (-(m : ℤ))) ≤ lam * vecEuclidNorm v by
    obtain ⟨m, hm1, hm_le⟩ := hex
    exact ⟨⟨m, hm1, hm_le⟩, (vecEuclidNorm_sub_closestKbonacciIndex_le 3 v hm1).trans hm_le⟩
  have hv_pos : 0 < vecEuclidNorm v := by linarith
  have hex_big : ∃ n : ℕ, (1 / 2 : ℝ) * vecEuclidNorm v < 0.621 * tribonacciRad ^ n := by
    let N : ℕ := ⌈((1 / 2 : ℝ) * vecEuclidNorm v / 0.621) / (tribonacciRad - 1)⌉₊ + 1
    have hbern : 1 + (N : ℝ) * (tribonacciRad - 1) ≤ tribonacciRad ^ N := by
      simpa using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ tribonacciRad - 1) N
    have hN_gt : ((1 / 2 : ℝ) * vecEuclidNorm v / 0.621) / (tribonacciRad - 1) < N := by
      dsimp [N]; push_cast; linarith [Nat.le_ceil
        (((1 / 2 : ℝ) * vecEuclidNorm v / 0.621) / (tribonacciRad - 1))]
    have hmul := mul_lt_mul_of_pos_right hN_gt (by linarith : 0 < tribonacciRad - 1)
    rw [div_mul_cancel₀ _ (by linarith)] at hmul
    exact ⟨N, (div_lt_iff₀' (by norm_num : (0 : ℝ) < 0.621)).mp (by linarith)⟩
  classical
  let n := Nat.find hex_big
  have hn_spec : (1 / 2 : ℝ) * vecEuclidNorm v < 0.621 * tribonacciRad ^ n := Nat.find_spec hex_big
  have hn18 : 18 ≤ n := by
    by_contra hlt; have hpow := pow_le_pow_right₀ hrad_gt1.le (by omega : n ≤ 17)
    linarith [(le_max_right _ _).trans hvR]
  have hn_prev : 0.621 * tribonacciRad ^ (n - 1) ≤ (1 / 2 : ℝ) * vecEuclidNorm v := by
    by_contra hgt; push Not at hgt; exact Nat.find_min hex_big (by omega : n - 1 < n) hgt
  let u_lp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ (v i : ℝ))
  have hu_norm : ‖u_lp‖ = vecEuclidNorm v := (vecEuclidNorm_eq_euclideanNorm v).symm
  obtain ⟨m, hm_Icc, hm_cone⟩ := exists_kbonacciVec_three_in_cone (n := n - 9) (by omega)
    (norm_ne_zero_iff.mp (hu_norm ▸ hv_pos.ne'))
  rw [show n - 9 + 8 = n - 1 by omega] at hm_Icc
  obtain ⟨hm_lo, hm_hi⟩ := Finset.mem_Icc.mp hm_Icc
  obtain ⟨henv_lo, henv_hi⟩ := tribonacciNorm_exp_envelopes (by omega : 9 ≤ m)
  rw [norm_tribonacciNegComplex_eq_vecEuclidNorm] at henv_lo henv_hi
  let x_lp : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun i : Fin 2 ↦ (kbonacciVec 3 (-(m : ℤ)) i : ℝ))
  have hx_norm : ‖x_lp‖ = vecEuclidNorm (kbonacciVec 3 (-(m : ℤ))) :=
    (vecEuclidNorm_eq_euclideanNorm _).symm
  have hx_upper : ‖x_lp‖ ≤ (1 / 2 : ℝ) * ‖u_lp‖ := by
    rw [hx_norm, hu_norm]; exact henv_hi.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hrad_gt1.le hm_hi) (by norm_num)).trans hn_prev)
  have hx_lower : γ * ‖u_lp‖ ≤ ‖x_lp‖ := by
    rw [hx_norm, hu_norm]
    have hpow_m : tribonacciRad ^ n ≤ (1.35621 : ℝ) ^ 9 * tribonacciRad ^ m :=
      (pow_le_pow_right₀ hrad_gt1.le (by omega : n ≤ 9 + m)).trans
        ((pow_add _ 9 m).trans_le (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by linarith) hrad_hi.le 9) (pow_nonneg (by linarith) m)))
    dsimp [γ]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hsub_sq : ‖u_lp - x_lp‖ ^ 2 ≤ (lam * ‖u_lp‖) ^ 2 := by
    rw [norm_sub_sq_real]; change (1 / 2 : ℝ) * ‖u_lp‖ * ‖x_lp‖ ≤ inner ℝ u_lp x_lp at hm_cone
    have hprod : (γ / 2) * ‖u_lp‖ ^ 2 ≤ ‖x_lp‖ * (‖u_lp‖ - ‖x_lp‖) := by
      rw [show (γ / 2) * ‖u_lp‖ ^ 2 = (γ * ‖u_lp‖) * ((1 / 2 : ℝ) * ‖u_lp‖) by ring]
      exact mul_le_mul hx_lower (by linarith) (by positivity) (norm_nonneg x_lp)
    rw [mul_pow, Real.sq_sqrt (by linarith)]; nlinarith
  refine ⟨m, by omega, ?_⟩
  rw [show vecEuclidNorm (v - kbonacciVec 3 (-(m : ℤ))) = ‖u_lp - x_lp‖ by
    rw [vecEuclidNorm_eq_euclideanNorm]; congr 1; ext i; simp [u_lp, x_lp], ← hu_norm]
  have hsqrt := Real.sqrt_le_sqrt hsub_sq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

private theorem length_smallStepsDecomp_three_le (u : Fin 2 → ℤ) :
    (smallStepsDecomp 3 (by decide) u).length ≤ 5 * vecNormSq u := by
  have hcoord : ∀ i : Fin 2, (u i).natAbs ≤ vecNormSq u := fun i ↦ by
    have hsq : (u i).natAbs ≤ (u i).natAbs ^ 2 := by
      rcases eq_or_ne (u i).natAbs 0 with h0 | hne
      · simp [h0]
      · have := Nat.one_le_iff_ne_zero.mpr hne; nlinarith
    rw [vecNormSq_def]
    exact hsq.trans (Finset.single_le_sum (f := fun j : Fin 2 ↦ (u j).natAbs ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  rw [smallStepsDecomp_def]; dsimp only
  set um := Finset.univ.inf' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ u
  have hum_abs : (-um).toNat ≤ vecNormSq u := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ u
    have hc := hcoord i; rw [← hi] at hc; omega
  have h0 := hcoord 0; have h1 := hcoord 1; split_ifs with hneg
  · rw [List.length_append, List.length_replicate, length_flatMap_finRange_replicate,
      Fin.sum_univ_two]
    have := Finset.inf'_le u (Finset.mem_univ 0); have := Finset.inf'_le u (Finset.mem_univ 1)
    have := (inf'_univ_lt_zero_iff (by decide) u).mpr hneg; omega
  · rw [length_flatMap_finRange_replicate, Fin.sum_univ_two]; omega

private theorem length_largeStepsDecomp_three_le_six_mul (u : Fin 2 → ℤ) :
    (largeStepsDecomp 3 (by decide) u).length ≤ 6 * vecNormSq u := by
  generalize hs : vecNormSq u = s
  induction s using Nat.strongRecOn generalizing u with
  | ind s ih =>
    rw [largeStepsDecomp_def]; by_cases hu : u = 0
    · simp [hu]
    · simp only [hu, ↓reduceIte]
      set n₁ := closestKbonacciIndex 3 u; set u' := u - kbonacciVec 3 (-(n₁ : ℤ))
      by_cases hdec : vecNormSq u' < vecNormSq u
      · simp only [hdec, ↓reduceIte, List.length_cons]
        have := ih (vecNormSq u') (hs ▸ hdec) u' rfl; omega
      · simp only [hdec, ↓reduceIte]; have := length_smallStepsDecomp_three_le u; omega

private theorem mem_largeStepsDecomp_three_norm_le (v : Fin 2 → ℤ) :
    ∀ {m : ℕ}, m ∈ largeStepsDecomp 3 (by decide) v →
      m ≤ 9 ∨ ‖tribonacciNegComplex m‖ ≤ 2 * vecEuclidNorm v := by
  generalize hs : vecNormSq v = s
  induction s using Nat.strongRecOn generalizing v with
  | ind s ih =>
    intro m hm; rw [largeStepsDecomp_def] at hm; by_cases hv : v = 0
    · simp [hv] at hm
    · simp only [hv, ↓reduceIte] at hm
      set n₁ := closestKbonacciIndex 3 v; set v' := v - kbonacciVec 3 (-(n₁ : ℤ))
      by_cases hdec : vecNormSq v' < vecNormSq v
      · simp only [hdec, ↓reduceIte, List.mem_cons] at hm
        have hv'_le : vecEuclidNorm v' ≤ vecEuclidNorm v := by
          rw [vecEuclidNorm_def, vecEuclidNorm_def]
          exact Real.sqrt_le_sqrt (by exact_mod_cast hdec.le)
        rcases hm with rfl | hm'
        · right; rw [norm_tribonacciNegComplex_eq_vecEuclidNorm]
          linarith [vecEuclidNorm_le_add_sub v (kbonacciVec 3 (-(n₁ : ℤ)))]
        · exact (ih (vecNormSq v') (hs ▸ hdec) v' rfl hm').imp id fun h ↦ h.trans (by linarith)
      · simp only [hdec, ↓reduceIte] at hm
        exact Or.inl ((mem_smallStepsDecomp_bounds (k := 3) (by decide) v hm).2.trans (by decide))

/-- Logarithmic upper bound on `largeStepsBound` for $k = 3$: there exist `c₃, d₃ > 0` such that
for all nonzero `v ∈ ℤ²`, `j_{lsb}(v) ≤ c₃ log ‖v‖_2 + d₃`. -/
theorem exists_largeStepsBound_le_log_k3 :
    ∃ c₃ > 0, ∃ d₃ > 0, ∀ v : Fin 2 → ℤ, v ≠ 0 →
      (largeStepsBound 3 (by decide) v : ℝ) ≤ c₃ * Real.log (vecEuclidNorm v) + d₃ := by
  obtain ⟨lam, hlam_pos, hlam_lt1, R, hR_ge1, hcontr⟩ := exists_kbonacciVec_three_contraction
  obtain ⟨hrad_lo, _⟩ := tribonacciRad_bounds
  have hlog_rad_pos : 0 < Real.log tribonacciRad := Real.log_pos (by linarith)
  have hlog_lam_pos : 0 < Real.log (1 / lam) := Real.log_pos ((one_lt_div hlam_pos).mpr hlam_lt1)
  have hR_pos : 0 < R := by linarith
  let K₀ : ℝ := 6 * (⌈R ^ 2⌉₊ : ℝ)
  let B_len : (Fin 2 → ℤ) → ℝ := fun u ↦
    Real.log (max 1 (vecEuclidNorm u / R)) / Real.log (1 / lam) + (K₀ + 1)
  have hsmall_len : ∀ u : Fin 2 → ℤ, vecEuclidNorm u < R →
      ((largeStepsDecomp 3 (by decide) u).length : ℝ) ≤ K₀ := fun u hsmall ↦ by
    have hsq_lt : (vecNormSq u : ℝ) ≤ (⌈R ^ 2⌉₊ : ℝ) := by
      rw [← sq_vecEuclidNorm]
      exact (pow_le_pow_left₀ (vecEuclidNorm_nonneg u) hsmall.le 2).trans (Nat.le_ceil _)
    have h6 : ((largeStepsDecomp 3 (by decide) u).length : ℝ) ≤ 6 * (vecNormSq u : ℝ) := by
      exact_mod_cast length_largeStepsDecomp_three_le_six_mul u
    dsimp [K₀]; linarith
  have hlen_bound : ∀ u : Fin 2 → ℤ,
      ((largeStepsDecomp 3 (by decide) u).length : ℝ) ≤ B_len u := by
    intro u; generalize hs : vecNormSq u = s
    induction s using Nat.strongRecOn generalizing u with
    | ind s ih =>
      have hdiv_nn : 0 ≤ Real.log (max 1 (vecEuclidNorm u / R)) / Real.log (1 / lam) :=
        div_nonneg (Real.log_nonneg (le_max_left _ _)) hlog_lam_pos.le
      by_cases hsmall : vecEuclidNorm u < R
      · dsimp [B_len]; linarith [hsmall_len u hsmall]
      · push Not at hsmall; have hu_ne : u ≠ 0 := vecEuclidNorm_pos_iff.mp (by linarith)
        have hstep := (hcontr u hsmall).2
        set n₁ := closestKbonacciIndex 3 u; set u' := u - kbonacciVec 3 (-(n₁ : ℤ))
        have hu'_lt_u := hstep.trans_lt (mul_lt_of_lt_one_left (by linarith) hlam_lt1)
        have hdec : vecNormSq u' < vecNormSq u := by
          have hsq : (vecNormSq u' : ℝ) < (vecNormSq u : ℝ) := by
            rw [← sq_vecEuclidNorm, ← sq_vecEuclidNorm]
            exact pow_lt_pow_left₀ hu'_lt_u (vecEuclidNorm_nonneg u') (by decide)
          exact_mod_cast hsq
        rw [largeStepsDecomp_def, ite_eq_right_iff.mpr fun h ↦ absurd h hu_ne]; dsimp only
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hdec h, List.length_cons, Nat.cast_add, Nat.cast_one]
        by_cases hu'_small : vecEuclidNorm u' < R
        · dsimp [B_len]; linarith [hsmall_len u' hu'_small]
        · push Not at hu'_small; have hih := ih (vecNormSq u') (hs ▸ hdec) u' rfl
          have hmax_u := max_eq_right ((one_le_div hR_pos).mpr hsmall)
          have hmax_u' := max_eq_right ((one_le_div hR_pos).mpr hu'_small)
          have hq_pos : 0 < vecEuclidNorm u' / R := div_pos (by linarith) hR_pos
          have hprod : (1 / lam) * (vecEuclidNorm u' / R) ≤ vecEuclidNorm u / R := by
            have h1 := (div_le_iff₀' hlam_pos).mpr hstep
            rw [show (1 / lam) * (vecEuclidNorm u' / R) = (vecEuclidNorm u' / lam) / R by ring]
            exact div_le_div_of_nonneg_right h1 hR_pos.le
          have hlog_le : Real.log (1 / lam) + Real.log (vecEuclidNorm u' / R) ≤
              Real.log (vecEuclidNorm u / R) := by
            rw [← Real.log_mul (by positivity) hq_pos.ne']
            exact Real.log_le_log (mul_pos (by positivity) hq_pos) hprod
          have hdiv_le := (div_le_div_iff_of_pos_right hlog_lam_pos).mpr hlog_le
          rw [add_div, div_self hlog_lam_pos.ne'] at hdiv_le
          dsimp [B_len] at hih ⊢; rw [hmax_u'] at hih; rw [hmax_u]; linarith
  let B_max : ℝ := 9 + Real.log (2 / 0.486) / Real.log tribonacciRad
  have hB_max_pos : 0 < B_max := by
    dsimp [B_max]; have : 0 < Real.log (2 / 0.486) := Real.log_pos (by norm_num); positivity
  have hmax_bound : ∀ v : Fin 2 → ℤ, v ≠ 0 →
      (((largeStepsDecomp 3 (by decide) v).foldr max 0 : ℕ) : ℝ) ≤
        Real.log (vecEuclidNorm v) / Real.log tribonacciRad + B_max := by
    intro v hv; have hv1 : 1 ≤ vecEuclidNorm v := one_le_vecEuclidNorm_of_ne_zero hv
    have h9_le : 9 ≤ Real.log (vecEuclidNorm v) / Real.log tribonacciRad + B_max := by
      have := div_nonneg (Real.log_pos (by norm_num : (1 : ℝ) < 2 / 0.486)).le hlog_rad_pos.le
      have := div_nonneg (Real.log_nonneg hv1) hlog_rad_pos.le; dsimp [B_max]; linarith
    refine cast_foldr_max_zero_le (by linarith) fun m hm ↦ ?_
    rcases mem_largeStepsDecomp_three_norm_le v hm with h9 | hnorm
    · have : (m : ℝ) ≤ 9 := by exact_mod_cast h9
      linarith
    · by_cases hm8 : m < 9
      · have : (m : ℝ) ≤ 9 := by exact_mod_cast hm8.le
        linarith
      · have henv := (tribonacciNorm_exp_envelopes (by omega : 9 ≤ m)).1
        have hpow_le : tribonacciRad ^ m ≤ (2 / 0.486) * vecEuclidNorm v := by linarith
        have hlog_m : (m : ℝ) * Real.log tribonacciRad ≤
            Real.log (2 / 0.486) + Real.log (vecEuclidNorm v) := by
          rw [← Real.log_pow, ← Real.log_mul (by norm_num) (by linarith)]
          exact Real.log_le_log (pow_pos (by linarith) m) hpow_le
        have hdiv := (div_le_div_iff_of_pos_right hlog_rad_pos).mpr hlog_m
        rw [mul_div_cancel_right₀ _ hlog_rad_pos.ne', add_div] at hdiv; dsimp [B_max]; linarith
  let c₃ : ℝ := 3 / Real.log (1 / lam) + 1 / Real.log tribonacciRad
  let d₃ : ℝ := 3 * (K₀ + 1) + B_max
  refine ⟨c₃, by dsimp [c₃]; positivity, d₃, by dsimp [d₃, K₀]; positivity, fun v hv ↦ ?_⟩
  have hv1 : 1 ≤ vecEuclidNorm v := one_le_vecEuclidNorm_of_ne_zero hv
  have hlog_max_le : Real.log (max 1 (vecEuclidNorm v / R)) ≤ Real.log (vecEuclidNorm v) :=
    Real.log_le_log (by positivity) (max_le hv1 (div_le_self (by linarith) hR_ge1))
  have hlen_v := hlen_bound v
  have hlen_cast : (((largeStepsDecomp 3 (by decide) v).length - 1 : ℕ) : ℝ) ≤
      Real.log (vecEuclidNorm v) / Real.log (1 / lam) + (K₀ + 1) := by
    have hsub : (((largeStepsDecomp 3 (by decide) v).length - 1 : ℕ) : ℝ) ≤
        ((largeStepsDecomp 3 (by decide) v).length : ℝ) := by exact_mod_cast Nat.sub_le _ _
    dsimp [B_len] at hlen_v; linarith [div_le_div_of_nonneg_right hlog_max_le hlog_lam_pos.le]
  have hmax_v := hmax_bound v hv
  rw [largeStepsBound_def, Nat.cast_add, Nat.cast_mul]; push_cast
  rw [show c₃ * Real.log (vecEuclidNorm v) =
    3 * (Real.log (vecEuclidNorm v) / Real.log (1 / lam)) +
      Real.log (vecEuclidNorm v) / Real.log tribonacciRad by dsimp [c₃]; ring]
  dsimp [d₃]; linarith

/-! ### 6. $L^\infty$ / Big-$O$ Consequences and General Logarithmic Bound Conjecture -/

/-- Conjecture that for every `k ≥ 3`, `largeStepsBound k` is bounded by `c log ‖v‖_2 + d` for
constants `c, d > 0` depending only on `k`. -/
def LargeStepsLogBoundConjecture (k : ℕ) : Prop :=
  ∀ hk : 3 ≤ k, ∃ c > 0, ∃ d > 0, ∀ v : Fin (k - 1) → ℤ, v ≠ 0 →
    (largeStepsBound k (by omega) v : ℝ) ≤ c * Real.log (vecEuclidNorm v) + d

/-- Unfolding characterization of `LargeStepsLogBoundConjecture`. -/
theorem largeStepsLogBoundConjecture_def (k : ℕ) :
    LargeStepsLogBoundConjecture k ↔ ∀ hk : 3 ≤ k, ∃ c > 0, ∃ d > 0,
      ∀ v : Fin (k - 1) → ℤ, v ≠ 0 →
        (largeStepsBound k (by omega) v : ℝ) ≤ c * Real.log (vecEuclidNorm v) + d := by rfl

/-- `LargeStepsLogBoundConjecture` holds unconditionally at `k = 3`. -/
theorem largeStepsLogBoundConjecture_three : LargeStepsLogBoundConjecture 3 :=
  fun _ ↦ exists_largeStepsBound_le_log_k3

private theorem log_inf_bounds_of_euclid_log_bound {k : ℕ} (hk : 3 ≤ k) {c d : ℝ} (hc : 0 < c)
    (hd : 0 < d) (hb : ∀ v : Fin (k - 1) → ℤ, v ≠ 0 →
      (largeStepsBound k (by omega) v : ℝ) ≤ c * Real.log (vecEuclidNorm v) + d) :
    (∃ d' > 0, ∀ v : Fin (k - 1) → ℤ, v ≠ 0 →
      (largeStepsBound k (by omega) v : ℝ) ≤ c * Real.log (vecInfNorm v) + d') ∧
    (∃ C > 0, ∀ v : Fin (k - 1) → ℤ, 2 ≤ vecInfNorm v →
      (largeStepsBound k (by omega) v : ℝ) ≤ C * Real.log (vecInfNorm v)) := by
  have hm_ge1 : (1 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - 1)
  have hsqrt_ge1 : 1 ≤ √((k - 1 : ℕ) : ℝ) := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hm_ge1
  let d' : ℝ := c * Real.log (√((k - 1 : ℕ) : ℝ)) + d
  have hd'_pos : 0 < d' := by dsimp [d']; linarith [mul_nonneg hc.le (Real.log_nonneg hsqrt_ge1)]
  have hpart1 : ∀ v : Fin (k - 1) → ℤ, v ≠ 0 →
      (largeStepsBound k (by omega) v : ℝ) ≤ c * Real.log (vecInfNorm v) + d' := fun v hv ↦ by
    have hv_pos : 0 < vecEuclidNorm v := vecEuclidNorm_pos_iff.mpr hv
    have hinf_ge1 : 1 ≤ vecInfNorm v := one_le_vecInfNorm_of_ne_zero hv
    have hlog_le : Real.log (vecEuclidNorm v) ≤
        Real.log (√((k - 1 : ℕ) : ℝ)) + Real.log (vecInfNorm v) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      exact Real.log_le_log hv_pos (vecEuclidNorm_le_sqrt_mul_vecInfNorm v)
    dsimp [d']; linarith [hb v hv, mul_le_mul_of_nonneg_left hlog_le hc.le]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨⟨d', hd'_pos, hpart1⟩, ⟨c + d' / Real.log 2, by positivity, fun v hv2 ↦ ?_⟩⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv2; linarith
  have hd'_le : d' ≤ (d' / Real.log 2) * Real.log (vecInfNorm v) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by norm_num) hv2) hd'_pos.le
  linarith [hpart1 v hv_ne]

/-- Logarithmic upper bound on `largeStepsBound` for $k = 3$ in terms of `vecInfNorm`. -/
theorem exists_largeStepsBound_le_log_vecInfNorm_k3 :
    ∃ c₃ > 0, ∃ d₃ > 0, ∀ v : Fin 2 → ℤ, v ≠ 0 →
      (largeStepsBound 3 (by decide) v : ℝ) ≤ c₃ * Real.log (vecInfNorm v) + d₃ := by
  obtain ⟨c₃, hc₃, d₃, hd₃, hb⟩ := exists_largeStepsBound_le_log_k3
  obtain ⟨⟨d₃', hd₃', hb'⟩, _⟩ := log_inf_bounds_of_euclid_log_bound (by decide : 3 ≤ 3) hc₃ hd₃ hb
  exact ⟨c₃, hc₃, d₃', hd₃', hb'⟩

/-- Pure multiplicative logarithmic bound `largeStepsBound 3 _ v ≤ C * log ‖v‖_∞` for all
`v ∈ ℤ²` with `2 ≤ vecInfNorm v`. -/
theorem exists_largeStepsBound_le_mul_log_vecInfNorm_k3 :
    ∃ C > 0, ∀ v : Fin 2 → ℤ, 2 ≤ vecInfNorm v →
      (largeStepsBound 3 (by decide) v : ℝ) ≤ C * Real.log (vecInfNorm v) := by
  obtain ⟨c₃, hc₃, d₃, hd₃, hb⟩ := exists_largeStepsBound_le_log_k3
  exact (log_inf_bounds_of_euclid_log_bound (by decide : 3 ≤ 3) hc₃ hd₃ hb).2

private theorem sSup_shell_isBigO_log {α : Type*} (f : α → ℕ) (N : α → ℝ) (P : α → Prop)
    (h1 : ∀ u, P u → 1 ≤ N u) (hex : ∃ u₀, P u₀ ∧ N u₀ ≤ 1) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hb : ∀ u, P u → (f u : ℝ) ≤ c * Real.log (N u) + d) :
    IsBigOReal (fun x : ℝ ↦ sSup {(f u : ℝ) | u ∈ {u : α | P u ∧ N u ≤ x}}) Real.log := by
  obtain ⟨u₀, hu₀P, hu₀N⟩ := hex; have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [isBigOReal_def]; refine ⟨c + d / Real.log 2, by positivity, 2, fun x hx ↦ ?_⟩
  let S : Set ℝ := {(f u : ℝ) | u ∈ {u : α | P u ∧ N u ≤ x}}
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hupper : ∀ y ∈ S, y ≤ (c + d / Real.log 2) * Real.log x := by
    rintro _ ⟨u, ⟨huP, hux⟩, rfl⟩; have hu_ge1 : 1 ≤ N u := h1 u huP
    have hlog_u : Real.log (N u) ≤ Real.log x := Real.log_le_log (by positivity) hux
    have hd_le : d ≤ (d / Real.log 2) * Real.log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogx_ge hd.le
    linarith [hb u huP, mul_le_mul_of_nonneg_left hlog_u hc.le]
  have hsSup_nn : 0 ≤ sSup S := le_csSup_of_le ⟨(c + d / Real.log 2) * Real.log x, hupper⟩
    ⟨u₀, ⟨hu₀P, by linarith⟩, rfl⟩ (Nat.cast_nonneg _)
  rw [abs_of_nonneg hsSup_nn, abs_of_pos (hlog2_pos.trans_le hlogx_ge)]
  exact csSup_le ⟨_, u₀, ⟨hu₀P, by linarith⟩, rfl⟩ hupper

/-- Worst-case `largeStepsBound` over the Euclidean ball `{v ≠ 0 | ‖v‖_2 ≤ x}` is `O(log x)` for
$k = 3$. -/
theorem largeStepsBound_sup_euclid_isBigO_log_k3 :
    IsBigOReal (fun x : ℝ ↦ sSup {(largeStepsBound 3 (by decide) v : ℝ) | v ∈
      {u : Fin 2 → ℤ | u ≠ 0 ∧ vecEuclidNorm u ≤ x}}) Real.log := by
  obtain ⟨c₃, hc₃, d₃, hd₃, hb⟩ := exists_largeStepsBound_le_log_k3
  refine sSup_shell_isBigO_log (largeStepsBound 3 (by decide)) vecEuclidNorm (· ≠ 0)
    (fun _ ↦ one_le_vecEuclidNorm_of_ne_zero) ⟨![1, 0], fun h ↦ by simpa using congrFun h 0, ?_⟩
    hc₃ hd₃ hb
  rw [vecEuclidNorm_def, vecNormSq_def, Fin.sum_univ_two]; simp

/-- Conditional Big-$O$ bound on `largeStepsBound` over $L^\infty$-balls `{v ≠ 0 | ‖v‖_∞ ≤ x}`
for any `k ≥ 3` satisfying `LargeStepsLogBoundConjecture k`. -/
theorem largeStepsBound_sup_inf_isBigO_of_conjecture {k : ℕ} (hk : 3 ≤ k)
    (hconj : LargeStepsLogBoundConjecture k) :
    IsBigOReal (fun x : ℝ ↦ sSup {(largeStepsBound k (by omega) v : ℝ) | v ∈
      {u : Fin (k - 1) → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}}) Real.log := by
  obtain ⟨c, hc, d, hd, hb⟩ := hconj hk
  obtain ⟨⟨d', hd', hb_inf⟩, _⟩ := log_inf_bounds_of_euclid_log_bound hk hc hd hb
  refine sSup_shell_isBigO_log (largeStepsBound k (by omega)) vecInfNorm (· ≠ 0)
    (fun _ ↦ one_le_vecInfNorm_of_ne_zero) ⟨Pi.single ⟨0, by omega⟩ 1, fun h ↦ ?_, ?_⟩ hc hd' hb_inf
  · have := congrFun h ⟨0, by omega⟩; simp at this
  · rw [vecInfNorm_def, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; rw [Pi.single_apply]; split_ifs <;> simp

/-- Unconditional Big-$O$ bound on `largeStepsBound` over $L^\infty$-balls `{v ≠ 0 | ‖v‖_∞ ≤ x}`
for $k = 3$. -/
theorem largeStepsBound_sup_inf_isBigO_log_k3 :
    IsBigOReal (fun x : ℝ ↦ sSup {(largeStepsBound 3 (by decide) v : ℝ) | v ∈
      {u : Fin 2 → ℤ | u ≠ 0 ∧ vecInfNorm u ≤ x}}) Real.log :=
  largeStepsBound_sup_inf_isBigO_of_conjecture (by decide) largeStepsLogBoundConjecture_three

end Papers.arxiv_2510_15923

end
