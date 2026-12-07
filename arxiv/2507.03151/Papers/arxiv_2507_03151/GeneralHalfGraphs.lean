module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil S. Mande, Swagato Sanyal, Viktor
   Zamaraev, "Complexity of learning matchings and half graphs via edge queries",
   arXiv:2507.03151 (v2), https://arxiv.org/abs/2507.03151. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.ComparisonSorting
public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2507_03151.SearchSubroutines

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# General Half Graphs: QuickSort Upper Bounds and Tight Quantum Complexity

This module formalizes Section 4.3 (`\label{subsec:row-column-permuted-half-graph-learning}`),
Algorithm 1 (`\label{algo:qqrowpermutation}`), Lemma 4.6 (`\label{lem:quantum-lower-half-graphs}`),
and Theorem 1.3 (`\label{thm-general-half-graphs}`) of Mande, Sanyal, and Zamaraev
(`arXiv:2507.03151v2`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_03151.permCompSet_subset_halfGraphFamily`,
  `Papers.arxiv_2507_03151.quantumGraphComplexity_halfGraphFamily_logb_lower`,
  `Papers.arxiv_2507_03151.lem_quantum_lower_half_graphs`,
  `Papers.arxiv_2507_03151.halfGraph_det_rand_log_lower_bound`: tight $\Omega(n \log_2 n)$
  quantum, deterministic, and randomized lower bounds on learning $\mathcal{H}_n$.
- `Papers.arxiv_2507_03151.quantumQuickSortRows`,
  `Papers.arxiv_2507_03151.classicalQuickSortRowsSeeded`,
  `Papers.arxiv_2507_03151.quantumHalfGraphAlg`,
  `Papers.arxiv_2507_03151.classicalHalfGraphAlg`: zero-error expected-time quantum and
  randomized QuickSort algorithms for recovering row permutations and full half graphs in
  $\mathcal{H}_n$.
- `Papers.arxiv_2507_03151.thm_general_half_graphs`: randomized $O(n \log_2^2 n)$ and tight
  quantum $\Theta(n \log_2 n)$ edge-query complexities for $\mathcal{H}_n$.
- `Papers.arxiv_2507_03151.halfGraph_nonvacuity_n4`: concrete $n = 4$ non-vacuity and
  cost-bound witness.

## Source correspondence

Anchored to `main-journal.tex` (`arXiv:2507.03151v2`):

- `\label{lem:quantum-lower-half-graphs}` (lines 735–741): `lem_quantum_lower_half_graphs`,
  `quantumGraphComplexity_halfGraphFamily_logb_lower`.
- `\label{algo:qqrowpermutation}` (lines 613–647): `quantumQuickSortRows`,
  `classicalQuickSortRowsSeeded`.
- `\label{eqn: recurrence}` and `\label{eq:T_n-eneq}` (lines 696–731): `quantumQuickSortRows_spec`,
  `classicalQuickSortRowsSeeded_spec`.
- `\label{thm-general-half-graphs}` (lines 271–274, 609–731): `quantumHalfGraphAlg`,
  `classicalHalfGraphAlg`, `thm_general_half_graphs`.
-/

public section

namespace Papers.arxiv_2507_03151

open QuantumQuery (AdaptiveQuantumAlg)

/-! ### Quantum, Deterministic, and Randomized Lower Bounds for $\mathcal{H}_n$ -/

private lemma permCompOracle_eq_halfGraphOfPerms (n : ℕ) (π : Equiv.Perm (Fin n)) :
    QuantumQuery.permCompOracle n π = halfGraphOfPerms π π := by
  ext ⟨i, j⟩; simp [QuantumQuery.permCompOracle_apply, halfGraphOfPerms_apply]

/-- Every comparison-sorting oracle lies in the half-graph family $\mathcal{H}_n$. -/
theorem permCompSet_subset_halfGraphFamily (n : ℕ) :
    QuantumQuery.permCompSet n ⊆ halfGraphFamily n := by
  rintro M hM; obtain ⟨π, rfl⟩ := (QuantumQuery.mem_permCompSet n _).mp hM
  exact mem_halfGraphFamily_iff.mpr ⟨π, π, (permCompOracle_eq_halfGraphOfPerms n π).symm⟩

/-- Explicit $\Omega(n \log_2 n)$ quantum edge-query lower bound for learning $\mathcal{H}_n$ for
all $n \ge 4$. -/
theorem quantumGraphComplexity_halfGraphFamily_logb_lower {n : ℕ} (hn : 4 ≤ n) :
    (((1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 64) * Real.log 2) *
        ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤
      (quantumGraphComplexity (halfGraphFamily n) : ℝ) := by
  classical
  have _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have _ : Nonempty (halfGraphFamily n) := (halfGraphFamily_nonempty n).to_subtype
  have h1 : QuantumQuery.permCompOracle n 1 ∈ QuantumQuery.permCompSet n :=
    (QuantumQuery.mem_permCompSet n _).mpr ⟨1, rfl⟩
  let proj : halfGraphFamily n → QuantumQuery.permCompSet n := fun y ↦
    if hy : y.1 ∈ QuantumQuery.permCompSet n then ⟨y.1, hy⟩
    else ⟨QuantumQuery.permCompOracle n 1, h1⟩
  have hcoord : ∀ y : QuantumQuery.permCompSet n,
      QuantumQuery.coordOrConstEmbed
        (Sum.inl : Fin n × Fin n → (Fin n × Fin n) ⊕ Bool) y.1 = y.1 := fun y ↦ by
    ext p; simp [QuantumQuery.coordOrConstEmbed_apply]
  have hsim : QuantumQuery.bitQueryComplexity (1 / 3) (QuantumQuery.permCompSet n) id ≤
      quantumGraphComplexity (halfGraphFamily n) := by
    rw [quantumGraphComplexity_def, quantumComplexity_def]
    refine QuantumQuery.le_bitQueryComplexity_of_simulation (θ := 1 / 3) (by norm_num)
      proj (Sum.inl : Fin n × Fin n → (Fin n × Fin n) ⊕ Bool) (fun x ↦ ?_) (fun x ↦ ?_)
    · rw [hcoord x]; exact permCompSet_subset_halfGraphFamily n x.2
    · apply Subtype.ext
      change (proj ⟨QuantumQuery.coordOrConstEmbed Sum.inl x.1, _⟩).1 = x.1
      simp only [proj, hcoord x, x.2, ↓reduceDIte]
  have hlog_eq : Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := by
    rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne']
  calc _ = ((1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 64) *
          ((n : ℝ) * Real.log (n : ℝ)) := by rw [hlog_eq]; ring
    _ ≤ (QuantumQuery.bitQueryComplexity (1 / 3) (QuantumQuery.permCompSet n) id : ℝ) :=
        QuantumQuery.quantum_sorting_bitQuery_log_lower_bound hn
    _ ≤ _ := Nat.cast_le.mpr hsim

/-- Asymptotic $\Omega(n \log_2 n)$ quantum edge-query lower bound for learning $\mathcal{H}_n$.
-/
theorem lem_quantum_lower_half_graphs :
    (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (quantumGraphComplexity (halfGraphFamily n) : ℝ)) := by
  let c : ℝ := ((1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 64) * Real.log 2
  have h1 : 2 * Real.sqrt (1 / 3 * (1 - 1 / 3)) < 1 := by
    have hsq : (2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (1 / 3 * (1 - 1 / 3))]
  have hc_pos : 0 < c :=
    mul_pos (div_pos (sub_pos.mpr h1) (by norm_num)) (Real.log_pos (by norm_num))
  rw [Asymptotics.isBigO_iff]
  refine ⟨c⁻¹, Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
  have hlogb_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    (Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))).le
  rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogb_nonneg),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  calc (n : ℝ) * Real.logb 2 (n : ℝ)
      = c⁻¹ * (c * ((n : ℝ) * Real.logb 2 (n : ℝ))) := by field_simp [hc_pos.ne']
    _ ≤ c⁻¹ * (quantumGraphComplexity (halfGraphFamily n) : ℝ) :=
        mul_le_mul_of_nonneg_left (quantumGraphComplexity_halfGraphFamily_logb_lower hn)
          (inv_nonneg.mpr hc_pos.le)

/-- Surjective range-counting $\Omega(n \log_2 n)$ deterministic and randomized lower bounds on
learning $\mathcal{H}_n$ from $|\mathcal{H}_n| = (n!)^2$. -/
theorem halfGraph_det_rand_log_lower_bound {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (detGraphComplexity (halfGraphFamily n) : ℝ) ∧
      (1 / 2 : ℝ) * ((n : ℝ) * Real.logb 2 (n : ℝ)) ≤
        (randGraphComplexity (halfGraphFamily n) : ℝ) := by
  classical
  let _ : Fintype (halfGraphFamily n) := Fintype.ofFinite (halfGraphFamily n)
  have hcard : Fintype.card (halfGraphFamily n) = n.factorial ^ 2 := by
    rw [← Nat.card_eq_fintype_card, card_halfGraphFamily]
  have hfac_sq : n ^ n ≤ n.factorial ^ 2 := by
    have hprod : ∏ _i ∈ Finset.Icc 1 n, n ≤ ∏ i ∈ Finset.Icc 1 n, i * (n + 1 - i) :=
      Finset.prod_le_prod fun i hi ↦ by
        rw [Finset.mem_Icc] at hi
        have h2 : (i - 1) * (n - i) + n = i * (n + 1 - i) := by
          zify [hi.1, hi.2, (show i ≤ n + 1 by omega)]; ring
        omega
    have h1 : ∏ i ∈ Finset.Icc 1 n, i = n.factorial := by
      rw [show Finset.Icc 1 n = Finset.Ico 1 (n + 1) from rfl, Finset.prod_Ico_id_eq_factorial]
    have h2 : ∏ i ∈ Finset.Icc 1 n, (n + 1 - i) = n.factorial := by
      rw [← h1]
      exact Finset.prod_bij (fun i _ ↦ n + 1 - i)
        (fun i hi ↦ by rw [Finset.mem_Icc] at hi ⊢; omega)
        (fun i₁ hi₁ i₂ hi₂ h ↦ by rw [Finset.mem_Icc] at hi₁ hi₂; omega)
        (fun j hj ↦ ⟨n + 1 - j, by rw [Finset.mem_Icc] at hj ⊢; omega,
          by rw [Finset.mem_Icc] at hj; omega⟩) (fun _ _ ↦ rfl)
    rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel, Finset.prod_mul_distrib, h1, h2, ← sq]
      at hprod
    exact hprod
  have hlogb_le : (n : ℝ) * Real.logb 2 (n : ℝ) ≤
      Real.logb 2 (Fintype.card (halfGraphFamily n) : ℝ) := by
    rw [hcard, ← Real.logb_pow (b := 2) (x := (n : ℝ)) n]
    exact (Real.logb_le_logb (by norm_num) (by positivity) (by positivity)).mpr
      (by exact_mod_cast hfac_sq)
  rw [detGraphComplexity_def, randGraphComplexity_def]
  exact ⟨hlogb_le.trans (logb_card_le_detComplexity Function.surjective_id),
    (mul_le_mul_of_nonneg_left hlogb_le (by norm_num)).trans
      (half_logb_card_le_randComplexity Function.surjective_id)⟩

/-! ### QuickSort Subproblem Invariant and Combinatorial Helpers -/

/-- Subproblem invariant for QuickSort row sorting: `R` and `C` form contiguous rank blocks
starting at offset `a` under `π_R` and `π_C`, with `R.card ≤ C.card ≤ R.card + 1` and
`a + R.card ≤ n`. -/
def SubproblemSpec {n : ℕ} (π_R π_C : Equiv.Perm (Fin n)) (a : ℕ)
    (R C : Finset (Fin n)) : Prop :=
  (∀ x : Fin n, x ∈ R ↔ a ≤ (π_R x).val ∧ (π_R x).val < a + R.card) ∧
  (∀ y : Fin n, y ∈ C ↔ a ≤ (π_C y).val ∧ (π_C y).val < a + C.card) ∧
  R.card ≤ C.card ∧ C.card ≤ R.card + 1 ∧ a + R.card ≤ n

private lemma subproblemSpec_univ {n : ℕ} (π_R π_C : Equiv.Perm (Fin n)) :
    SubproblemSpec π_R π_C 0 Finset.univ Finset.univ :=
  ⟨fun x ↦ by simp [Finset.card_univ, (π_R x).isLt],
   fun y ↦ by simp [Finset.card_univ, (π_C y).isLt], le_rfl, Nat.le_succ _, by simp⟩

private lemma subproblemSpec_bound {n : ℕ} {π_R π_C : Equiv.Perm (Fin n)} {a : ℕ}
    {R C : Finset (Fin n)} (hspec : SubproblemSpec π_R π_C a R C) :
    a + C.card ≤ n := by
  have hle_ico : C.card ≤ n - a := by
    have hinj : Set.InjOn (fun y : Fin n ↦ (π_C y).val) ↑C :=
      fun _ _ _ _ h ↦ π_C.injective (Fin.ext h)
    calc C.card = (C.image (fun y ↦ (π_C y).val)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Ico a n).card := Finset.card_le_card fun m hm ↦ by
          rcases Finset.mem_image.mp hm with ⟨y, hy, rfl⟩
          exact Finset.mem_Ico.mpr ⟨((hspec.2.1 y).mp hy).1, (π_C y).isLt⟩
      _ = n - a := Nat.card_Ico a n
  have ha : a ≤ n := by have := hspec.2.2.2.2; omega
  omega

/-- Target sorted list of rows in a rank block `[a, a + r)` under `π_R`, indexed by `Fin r`. -/
def targetRowFun {n : ℕ} (π_R : Equiv.Perm (Fin n)) (a r : ℕ) (h : a + r ≤ n) :
    Fin r → Fin n :=
  fun t ↦ π_R.symm ⟨a + t.val, by omega⟩

private lemma targetRowFun_of_card_le_one {n : ℕ} {π_R π_C : Equiv.Perm (Fin n)} {a : ℕ}
    {R C : Finset (Fin n)} (hspec : SubproblemSpec π_R π_C a R C) (hr : R.card ≤ 1)
    (h : a + R.card ≤ n) :
    (fun t : Fin R.card ↦ (R.orderEmbOfFin rfl) t) = targetRowFun π_R a R.card h := by
  funext t
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with hr0 | hr1
  · exact absurd t.isLt (by omega)
  · have ht0 : t = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst ht0
    have hm1 : (R.orderEmbOfFin rfl) ⟨0, by omega⟩ ∈ R := Finset.orderEmbOfFin_mem R rfl _
    have hm2 : targetRowFun π_R a R.card h ⟨0, by omega⟩ ∈ R := by
      rw [hspec.1]; simp [targetRowFun, hr1]
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp hr1
    have huniq : ∀ z ∈ R, z = x₀ := fun z hz ↦ Finset.mem_singleton.mp (hx₀ ▸ hz)
    exact (huniq _ hm1).trans (huniq _ hm2).symm

/-- Concatenate sorted left block, pivot, and sorted right block as a `Fin m → Fin n` map
when `k + 1 + g = m`. -/
def joinParts {n k g m : ℕ} (fL : Fin k → Fin n) (piv : Fin n) (fG : Fin g → Fin n)
    (hsum : k + 1 + g = m) : Fin m → Fin n :=
  fun t ↦
    if h1 : t.val < k then fL ⟨t.val, h1⟩
    else if h2 : t.val = k then piv
    else fG ⟨t.val - (k + 1), by omega⟩

/-- Partition a column finset `C` according to a bitvector `v : Fin C.card → Bool` matching
boolean value `b`. -/
def colFilterByVec {n : ℕ} (C : Finset (Fin n)) (v : Fin C.card → Bool) (b : Bool) :
    Finset (Fin n) :=
  (Finset.univ.filter fun t : Fin C.card ↦ v t = b).image (fun t ↦ (C.orderEmbOfFin rfl) t)

private lemma mem_colFilterByVec_iff {n : ℕ} {C : Finset (Fin n)} {v : Fin C.card → Bool}
    {b : Bool} {M : BipartiteAdj n} {piv : Fin n}
    (hv : v = fun t : Fin C.card ↦ M (piv, (C.orderEmbOfFin rfl) t)) (y : Fin n) :
    y ∈ colFilterByVec C v b ↔ y ∈ C ∧ M (piv, y) = b := by
  rw [colFilterByVec, Finset.mem_image]
  refine ⟨fun ⟨t, ht, h⟩ ↦ h ▸ ⟨Finset.orderEmbOfFin_mem C rfl t, by
      have ht2 := (Finset.mem_filter.mp ht).2; rwa [hv] at ht2⟩,
    fun ⟨hyC, hyM⟩ ↦ ?_⟩
  obtain ⟨t, rfl⟩ := (Finset.range_orderEmbOfFin C rfl ▸ hyC : y ∈ Set.range ⇑(C.orderEmbOfFin rfl))
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hv] using hyM⟩, rfl⟩

private lemma subproblemSpec_row_dist {n : ℕ} {π_R π_C : Equiv.Perm (Fin n)} {a : ℕ}
    {R C : Finset (Fin n)} (hspec : SubproblemSpec π_R π_C a R C)
    {x₁ x₂ : Fin n} (hx₁ : x₁ ∈ R) (hx₂ : x₂ ∈ R) (hne : x₁ ≠ x₂) :
    let u₁ : Fin C.card → Bool :=
      fun t ↦ halfGraphOfPerms π_R π_C (x₁, (C.orderEmbOfFin rfl) t)
    let u₂ : Fin C.card → Bool :=
      fun t ↦ halfGraphOfPerms π_R π_C (x₂, (C.orderEmbOfFin rfl) t)
    u₁ ≠ u₂ ∧ ((∀ t, u₁ t ≤ u₂ t) ∨ (∀ t, u₂ t ≤ u₁ t)) ∧
    (((π_R x₁).val < (π_R x₂).val) → ∀ t, u₁ t ≤ u₂ t) ∧
    (((π_R x₂).val < (π_R x₁).val) → ∀ t, u₂ t ≤ u₁ t) ∧
    hammingWeight (bitXor u₁ u₂) = Int.natAbs ((π_R x₁).val - (π_R x₂).val : ℤ) := by
  intro u₁ u₂
  have h1 := (hspec.1 x₁).mp hx₁; have h2 := (hspec.1 x₂).mp hx₂
  have hmono : ∀ a₁ a₂ : Fin n, (π_R a₁).val ≤ (π_R a₂).val →
      ∀ t : Fin C.card, halfGraphOfPerms π_R π_C (a₁, (C.orderEmbOfFin rfl) t) ≤
        halfGraphOfPerms π_R π_C (a₂, (C.orderEmbOfFin rfl) t) := fun a₁ a₂ hle t ↦ by
    rw [halfGraphOfPerms_apply, halfGraphOfPerms_apply, Bool.le_iff_imp,
      decide_eq_true_eq, decide_eq_true_eq, Fin.le_def, Fin.le_def]
    exact fun h ↦ h.trans hle
  have hcmp := (Nat.le_total (π_R x₁).val (π_R x₂).val).imp (hmono x₁ x₂) (hmono x₂ x₁)
  have hbound := subproblemSpec_bound hspec
  have hhw : hammingWeight (bitXor u₁ u₂) = Int.natAbs ((π_R x₁).val - (π_R x₂).val : ℤ) := by
    have hct : ∀ x : Fin n, ∀ t : Fin C.card,
        halfGraphOfPerms π_R π_C (x, (C.orderEmbOfFin rfl) t) =
          decide ((π_C ((C.orderEmbOfFin rfl) t)).val ≤ (π_R x).val) := fun x t ↦ by
      rw [halfGraphOfPerms_apply, decide_eq_decide]; exact Fin.le_def
    have hxor : ∀ t : Fin C.card, bitXor u₁ u₂ t = true ↔
        (min (π_R x₁).val (π_R x₂).val < (π_C ((C.orderEmbOfFin rfl) t)).val ∧
         (π_C ((C.orderEmbOfFin rfl) t)).val ≤ max (π_R x₁).val (π_R x₂).val) := fun t ↦ by
      rw [bitXor_apply, show u₁ t = _ from hct x₁ t, show u₂ t = _ from hct x₂ t]
      by_cases p1 : (π_C ((C.orderEmbOfFin rfl) t)).val ≤ (π_R x₁).val <;>
        by_cases p2 : (π_C ((C.orderEmbOfFin rfl) t)).val ≤ (π_R x₂).val <;>
        simp [p1, p2] <;> omega
    let lo := min (π_R x₁).val (π_R x₂).val; let hi := max (π_R x₁).val (π_R x₂).val
    have hbij : (Finset.univ.filter fun t : Fin C.card ↦ bitXor u₁ u₂ t = true).card =
        (Finset.Ioc lo hi).card :=
      Finset.card_bij (fun t _ ↦ (π_C ((C.orderEmbOfFin rfl) t)).val)
        (fun t ht ↦ Finset.mem_Ioc.mpr ((hxor t).mp (Finset.mem_filter.mp ht).2))
        (fun _ _ _ _ h ↦ (C.orderEmbOfFin rfl).injective (π_C.injective (Fin.ext h)))
        fun m hm ↦ by
          rw [Finset.mem_Ioc] at hm; have hrc := hspec.2.2.1
          have hm1 : a ≤ m := by have := le_min h1.1 h2.1; omega
          have hm2 : m < a + C.card := by have := max_lt h1.2 h2.2; omega
          let y : Fin n := π_C.symm ⟨m, by omega⟩
          have hyC : y ∈ C := (hspec.2.1 y).mpr ⟨by simp [y, hm1], by simp [y, hm2]⟩
          have hy_range : y ∈ Set.range ⇑(C.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin C rfl]; exact hyC
          obtain ⟨t, ht⟩ := hy_range
          have hval : (π_C ((C.orderEmbOfFin rfl) t)).val = m := by rw [ht]; simp [y]
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hxor t).mpr (hval ▸ hm)⟩, hval⟩
    rw [hammingWeight_def, hbij, Nat.card_Ioc]; dsimp only [lo, hi]; omega
  have hne_val : (π_R x₁).val ≠ (π_R x₂).val := fun h ↦ hne (π_R.injective (Fin.ext h))
  exact ⟨by rw [← hammingWeight_bitXor_pos_iff, hhw]; omega,
    hcmp, fun hlt ↦ hmono x₁ x₂ hlt.le, fun hgt ↦ hmono x₂ x₁ hgt.le, hhw⟩

private lemma card_perm_block {n : ℕ} (π : Equiv.Perm (Fin n)) {lo hi : ℕ}
    (hhi : hi ≤ n) (S : Finset (Fin n))
    (hS : ∀ z : Fin n, z ∈ S ↔ lo ≤ (π z).val ∧ (π z).val < hi) : S.card = hi - lo := by
  have hbij : S.card = (Finset.Ico lo hi).card :=
    Finset.card_bij (fun z _ ↦ (π z).val) (fun z hz ↦ Finset.mem_Ico.mpr ((hS z).mp hz))
      (fun _ _ _ _ h ↦ π.injective (Fin.ext h)) fun m hm ↦ by
        rw [Finset.mem_Ico] at hm
        exact ⟨π.symm ⟨m, by omega⟩, (hS _).mpr ⟨by simp [hm.1], by simp [hm.2]⟩, by simp⟩
  rw [hbij, Nat.card_Ico]

private lemma subproblemSpec_pivot_split {n : ℕ} {π_R π_C : Equiv.Perm (Fin n)} {a : ℕ}
    {R C : Finset (Fin n)} (hspec : SubproblemSpec π_R π_C a R C)
    {piv : Fin n} (hpiv : piv ∈ R) :
    let M := halfGraphOfPerms π_R π_C
    let k := (π_R piv).val - a
    let C₁ := colFilterByVec C (fun t ↦ M (piv, (C.orderEmbOfFin rfl) t)) true
    let C₀ := colFilterByVec C (fun t ↦ M (piv, (C.orderEmbOfFin rfl) t)) false
    let L := (R.erase piv).filter (fun j ↦ (π_R j).val < (π_R piv).val)
    let G := (R.erase piv).filter (fun j ↦ (π_R piv).val < (π_R j).val)
    k < R.card ∧ (π_R piv).val = a + k ∧ L.card = k ∧ G.card = R.card - 1 - k ∧
    C₁.card = k + 1 ∧ SubproblemSpec π_R π_C a L C₁ ∧ SubproblemSpec π_R π_C (a + k + 1) G C₀ := by
  intro M k C₁ C₀ L G
  have hp := (hspec.1 piv).mp hpiv
  have hbound := subproblemSpec_bound hspec; have hrc := hspec.2.2.1; have hR := hspec.2.2.2.2
  have hL_iff : ∀ x : Fin n, x ∈ L ↔ a ≤ (π_R x).val ∧ (π_R x).val < a + k := fun x ↦ by
    simp only [L, Finset.mem_filter, Finset.mem_erase, hspec.1]
    exact ⟨fun ⟨⟨_, hx1, _⟩, _⟩ ↦ ⟨hx1, by omega⟩,
      fun ⟨hx1, _⟩ ↦ ⟨⟨fun h ↦ by subst h; omega, hx1, by omega⟩, by omega⟩⟩
  have hG_iff : ∀ x : Fin n, x ∈ G ↔ a + k + 1 ≤ (π_R x).val ∧ (π_R x).val < a + R.card :=
    fun x ↦ by
      simp only [G, Finset.mem_filter, Finset.mem_erase, hspec.1]
      exact ⟨fun ⟨⟨_, _, hx2⟩, _⟩ ↦ ⟨by omega, hx2⟩,
        fun ⟨_, hx2⟩ ↦ ⟨⟨fun h ↦ by subst h; omega, by omega, hx2⟩, by omega⟩⟩
  have hC₁_iff : ∀ y : Fin n, y ∈ C₁ ↔ a ≤ (π_C y).val ∧ (π_C y).val < a + k + 1 := fun y ↦ by
    rw [mem_colFilterByVec_iff rfl, hspec.2.1]
    simp only [M, halfGraphOfPerms_apply, decide_eq_true_eq, Fin.le_def]
    exact ⟨fun ⟨⟨hy1, _⟩, _⟩ ↦ ⟨hy1, by omega⟩, fun ⟨hy1, _⟩ ↦ ⟨⟨hy1, by omega⟩, by omega⟩⟩
  have hC₀_iff : ∀ y : Fin n, y ∈ C₀ ↔ a + k + 1 ≤ (π_C y).val ∧ (π_C y).val < a + C.card :=
    fun y ↦ by
      rw [mem_colFilterByVec_iff rfl, hspec.2.1]
      simp only [M, halfGraphOfPerms_apply, decide_eq_false_iff_not, Fin.le_def]
      exact ⟨fun ⟨⟨_, hy2⟩, _⟩ ↦ ⟨by omega, hy2⟩, fun ⟨_, hy2⟩ ↦ ⟨⟨by omega, hy2⟩, by omega⟩⟩
  have hL_c : L.card = k := by
    simpa [Nat.add_sub_cancel_left] using card_perm_block π_R (by omega) L hL_iff
  have hG_c : G.card = R.card - 1 - k := by
    have := card_perm_block π_R (by omega) G hG_iff; omega
  have hC₁_c : C₁.card = k + 1 := by
    have := card_perm_block π_C (by omega) C₁ hC₁_iff; omega
  have hC₀_c : C₀.card = C.card - (k + 1) := by
    have := card_perm_block π_C hbound C₀ hC₀_iff; omega
  refine ⟨by omega, by omega, hL_c, hG_c, hC₁_c,
    ⟨fun x ↦ by rw [hL_iff, hL_c], fun y ↦ by rw [hC₁_iff, hC₁_c]; rfl,
      by omega, by omega, by omega⟩,
    ⟨fun x ↦ by
      rw [hG_iff, hG_c]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩,
     fun y ↦ by
      rw [hC₀_iff, hC₀_c]; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by omega⟩⟩,
     by omega, by have := hspec.2.2.2.1; omega, by omega⟩⟩

/-! ### Algorithm 1: Quantum and Classical Row-QuickSort -/

private lemma allEval_congr {I O : Type} {A B : FinitelySeededRandTree I O} (h : A = B)
    {x : I → Bool} {v : O} (hB : ∀ ω : B.Seed, (B.tree ω).eval x = v) :
    ∀ ω : A.Seed, (A.tree ω).eval x = v := by subst h; exact hB

private lemma allEval_map {I O₁ O₂ : Type} (g : O₁ → O₂) (A : FinitelySeededRandTree I O₁)
    {x : I → Bool} {v : O₁} (hA : ∀ ω : A.Seed, (A.tree ω).eval x = v) :
    ∀ ω : (A.map g).Seed, ((A.map g).tree ω).eval x = g v := fun ω ↦
  (FinitelySeededRandTree.eval_map g A ω x).trans (congrArg g (hA ω))

private lemma allEval_comap_map {I₁ I₂ O₁ O₂ : Type} (u : I₁ → I₂) (g : O₁ → O₂)
    (A : FinitelySeededRandTree I₁ O₁) (ω : ((A.map g).comap u).Seed) (x : I₂ → Bool) :
    (((A.map g).comap u).tree ω).eval x = g ((A.tree ω).eval (x ∘ u)) :=
  (FinitelySeededRandTree.eval_comap u (A.map g) ω x).trans
    (FinitelySeededRandTree.eval_map g A ω (x ∘ u))

private lemma allEval_bind_eq {I G₁ G₂ : Type} [Fintype G₁] [DecidableEq G₁]
    {A : FinitelySeededRandTree I G₁} {K : G₁ → FinitelySeededRandTree I G₂}
    {x : I → Bool} {v₁ : G₁} {v₂ : G₂}
    (hA : ∀ ω : A.Seed, (A.tree ω).eval x = v₁)
    (hK : ∀ ω : (K v₁).Seed, ((K v₁).tree ω).eval x = v₂) :
    ∀ p : (A.bind K).Seed, ((A.bind K).tree p).eval x = v₂ := fun p ↦ by
  rw [FinitelySeededRandTree.eval_bind, hA p.1]; exact hK _

private lemma expectedCost_bind_det {I G₁ G₂ : Type} [Fintype G₁] [DecidableEq G₁]
    (A : FinitelySeededRandTree I G₁) (K : G₁ → FinitelySeededRandTree I G₂)
    {x : I → Bool} {v₁ : G₁} (hA : ∀ ω : A.Seed, (A.tree ω).eval x = v₁) :
    (A.bind K).expectedCost x = A.expectedCost x + (K v₁).expectedCost x := by
  have _ : Fintype A.Seed := A.fintypeSeed
  have _ : Nonempty A.Seed := A.nonemptySeed
  rw [FinitelySeededRandTree.expectedCost_bind]
  simp_rw [hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card A.Seed : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hne]

private noncomputable def partitionRowsQ {n : ℕ} [NeZero n] (piv : Fin n) (C : Finset (Fin n)) :
    List (Fin n) → AdaptiveQuantumAlg (Fin n × Fin n) (Finset (Fin n) × Finset (Fin n))
  | [] => .ret (∅, ∅)
  | j :: rest =>
      if _hC : 1 ≤ C.card then
        have _ : NeZero C.card := ⟨by omega⟩
        let cmp : AdaptiveQuantumAlg (Fin n × Fin n) Bool :=
          ((quantumMonotoneCompareAlg C.card).map Prod.fst).comap
            (Sum.elim (fun t : Fin C.card ↦ (j, (C.orderEmbOfFin rfl) t))
              (fun t : Fin C.card ↦ (piv, (C.orderEmbOfFin rfl) t)))
        cmp.bind fun b ↦ (partitionRowsQ piv C rest).map fun ⟨L, G⟩ ↦
          if b then (insert j L, G) else (L, insert j G)
      else .ret (∅, ∅)

private lemma partition_step_sets {n : ℕ} (π_R : Equiv.Perm (Fin n)) (piv j : Fin n)
    (hj_ne_piv : j ≠ piv) (rest : List (Fin n)) :
    let tb := decide ((π_R j).val < (π_R piv).val)
    (j :: rest).toFinset.filter (fun x ↦ (π_R x).val < (π_R piv).val) =
      (if tb then insert j (rest.toFinset.filter fun x ↦ (π_R x).val < (π_R piv).val)
        else rest.toFinset.filter fun x ↦ (π_R x).val < (π_R piv).val) ∧
    (j :: rest).toFinset.filter (fun x ↦ (π_R piv).val < (π_R x).val) =
      (if tb then rest.toFinset.filter fun x ↦ (π_R piv).val < (π_R x).val
        else insert j (rest.toFinset.filter fun x ↦ (π_R piv).val < (π_R x).val)) := by
  have hne : (π_R j).val ≠ (π_R piv).val := fun h ↦ hj_ne_piv (π_R.injective (Fin.ext h))
  intro tb; rw [List.toFinset_cons, Finset.filter_insert, Finset.filter_insert]
  by_cases hlt : (π_R j).val < (π_R piv).val
  · have hnot : ¬ (π_R piv).val < (π_R j).val := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
    simp only [tb, decide_eq_true hlt, ↓reduceIte, and_self]
  · have hgt : (π_R piv).val < (π_R j).val := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt), ite_eq_left_iff.mpr (fun h ↦ absurd hgt h)]
    simp only [tb, decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, and_self]

private lemma validMonotoneComparison_fst_eq {n : ℕ} {π_R : Equiv.Perm (Fin n)} {m : ℕ}
    {u₁ u₂ : Fin m → Bool} {j piv : Fin n} (hj_ne_piv : j ≠ piv)
    (h1 : (π_R j).val < (π_R piv).val → ∀ t, u₁ t ≤ u₂ t)
    (h2 : (π_R piv).val < (π_R j).val → ∀ t, u₂ t ≤ u₁ t)
    {out : Bool × Fin m} (hout : ValidMonotoneComparison u₁ u₂ out) :
    out.1 = decide ((π_R j).val < (π_R piv).val) := by
  rw [validMonotoneComparison_def] at hout
  rcases hout with ⟨ht, _, hjf, hpivt⟩ | ⟨hf, _, hjt, hpivf⟩
  · have hjlt : (π_R j).val < (π_R piv).val := by
      by_contra hnot
      have hgt : (π_R piv).val < (π_R j).val :=
        lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hj_ne_piv (π_R.injective (Fin.ext h.symm))
      have hu21 := h2 hgt out.2; rw [hjf, hpivt] at hu21; exact absurd hu21 (by decide)
    simp [ht, hjlt]
  · have hpivlt : (π_R piv).val < (π_R j).val := by
      by_contra hnot
      have hlt : (π_R j).val < (π_R piv).val :=
        lt_of_le_of_ne (not_lt.mp hnot) fun h ↦ hj_ne_piv (π_R.injective (Fin.ext h))
      have hu12 := h1 hlt out.2; rw [hjt, hpivf] at hu12; exact absurd hu12 (by decide)
    have hnot : ¬ (π_R j).val < (π_R piv).val := by omega
    rw [hf, decide_eq_false hnot]

private lemma partitionRowsQ_spec {n : ℕ} [NeZero n] {π_R π_C : Equiv.Perm (Fin n)} {a : ℕ}
    {R C : Finset (Fin n)} (hspec : SubproblemSpec π_R π_C a R C) (hC : 1 ≤ C.card)
    {piv : Fin n} (hpiv : piv ∈ R) :
    ∀ (rest : List (Fin n)) (_hnodup : rest.Nodup)
      (_hsub : ∀ j ∈ rest, j ∈ R.erase piv),
      let M := halfGraphOfPerms π_R π_C
      let L₀ := rest.toFinset.filter fun j ↦ (π_R j).val < (π_R piv).val
      let G₀ := rest.toFinset.filter fun j ↦ (π_R piv).val < (π_R j).val
      (partitionRowsQ piv C rest).prob M {(L₀, G₀)} = 1 ∧
      (partitionRowsQ piv C rest).expectedQueries M ≤ ∑ j ∈ rest.toFinset,
        801 * Real.sqrt ((C.card : ℝ) / (Int.natAbs ((π_R j).val - (π_R piv).val : ℤ) : ℝ))
  | [], _, _ => by
    simp [partitionRowsQ, AdaptiveQuantumAlg.prob_ret_of_mem,
      AdaptiveQuantumAlg.expectedQueries_ret]
  | j :: rest, hnodup, hsub => by
    have _ : NeZero C.card := ⟨by omega⟩
    have hj_mem := hsub j (by simp)
    have hj_ne_piv : j ≠ piv := (Finset.mem_erase.mp hj_mem).1
    have hnotmem : j ∉ rest.toFinset := by simpa using (List.nodup_cons.mp hnodup).1
    have hdist := subproblemSpec_row_dist hspec (Finset.mem_of_mem_erase hj_mem) hpiv hj_ne_piv
    have hcmp_spec := quantumMonotoneCompareAlg_spec hdist.1 hdist.2.1
    let targetBool := decide ((π_R j).val < (π_R piv).val)
    let cmp : AdaptiveQuantumAlg (Fin n × Fin n) Bool :=
      ((quantumMonotoneCompareAlg C.card).map Prod.fst).comap
        (Sum.elim (fun t : Fin C.card ↦ (j, (C.orderEmbOfFin rfl) t))
          (fun t : Fin C.card ↦ (piv, (C.orderEmbOfFin rfl) t)))
    have hcomp_eq : (halfGraphOfPerms π_R π_C) ∘
        Sum.elim (fun t : Fin C.card ↦ (j, (C.orderEmbOfFin rfl) t))
          (fun t : Fin C.card ↦ (piv, (C.orderEmbOfFin rfl) t)) = Sum.elim
        (fun t : Fin C.card ↦ halfGraphOfPerms π_R π_C (j, (C.orderEmbOfFin rfl) t))
        (fun t : Fin C.card ↦ halfGraphOfPerms π_R π_C (piv, (C.orderEmbOfFin rfl) t)) := by
      ext s; rcases s with t | t <;> rfl
    have hcmp_prob : cmp.prob (halfGraphOfPerms π_R π_C) {targetBool} = 1 := by
      dsimp only [cmp]; rw [AdaptiveQuantumAlg.prob_comap, AdaptiveQuantumAlg.prob_map, hcomp_eq]
      exact le_antisymm (AdaptiveQuantumAlg.prob_le_one _ _ _)
        (hcmp_spec.1.symm.trans_le (AdaptiveQuantumAlg.prob_mono _ _ fun out hout ↦
          validMonotoneComparison_fst_eq hj_ne_piv hdist.2.2.1 hdist.2.2.2.1 hout))
    have hcmp_exp : cmp.expectedQueries (halfGraphOfPerms π_R π_C) ≤
        801 * Real.sqrt ((C.card : ℝ) / (Int.natAbs ((π_R j).val - (π_R piv).val : ℤ) : ℝ)) := by
      dsimp only [cmp]; rw [AdaptiveQuantumAlg.expectedQueries_comap,
        AdaptiveQuantumAlg.expectedQueries_map, hcomp_eq, ← hdist.2.2.2.2]
      exact hcmp_spec.2
    have ih := partitionRowsQ_spec hspec hC hpiv rest (List.nodup_cons.mp hnodup).2
      fun x hx ↦ hsub x (by simp [hx])
    obtain ⟨hsetL, hsetG⟩ := partition_step_sets π_R piv j hj_ne_piv rest
    let K : Bool → AdaptiveQuantumAlg (Fin n × Fin n) (Finset (Fin n) × Finset (Fin n)) :=
      fun b ↦ (partitionRowsQ piv C rest).map fun ⟨L, G⟩ ↦
        if b then (insert j L, G) else (L, insert j G)
    have hpart_eq : partitionRowsQ piv C (j :: rest) = cmp.bind K := by
      rw [partitionRowsQ, dite_eq_left hC]
    refine ⟨?_, ?_⟩
    · rw [hpart_eq, AdaptiveQuantumAlg.prob_bind_of_det _ _ hcmp_prob]
      dsimp only [K]; rw [AdaptiveQuantumAlg.prob_map]
      refine le_antisymm (AdaptiveQuantumAlg.prob_le_one _ _ _)
        (ih.1.symm.trans_le (AdaptiveQuantumAlg.prob_mono _ _ fun p hp ↦ ?_))
      rw [Set.mem_singleton_iff] at hp; subst hp
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hsetL, hsetG]
      cases htb : decide ((π_R j).val < (π_R piv).val) <;> simp [targetBool, htb]
    · rw [hpart_eq, AdaptiveQuantumAlg.expectedQueries_bind_of_det _ _ hcmp_prob]
      dsimp only [K]; rw [AdaptiveQuantumAlg.expectedQueries_map, List.toFinset_cons,
        Finset.sum_insert hnotmem]
      exact add_le_add hcmp_exp ih.2

/-- Quantum row-QuickSort algorithm for recovering the sorted row order of a subset `R` using
columns `C`, bounded by recursion depth `fuel`. -/
noncomputable def quantumQuickSortRows (n : ℕ) [NeZero n] :
    (fuel : ℕ) → (R C : Finset (Fin n)) →
      AdaptiveQuantumAlg (Fin n × Fin n) (Fin R.card → Fin n)
  | 0, R, _ => .ret (fun t ↦ (R.orderEmbOfFin rfl) t)
  | fuel + 1, R, C =>
      if hRC : 2 ≤ R.card ∧ 1 ≤ C.card then
        (AdaptiveQuantumAlg.coinFlip R.card (by omega)).bind fun idx ↦
          let piv : Fin n := (R.orderEmbOfFin rfl) idx
          (AdaptiveQuantumAlg.queryVec (fun t : Fin C.card ↦ (piv, (C.orderEmbOfFin rfl) t))).bind
            fun v ↦ (partitionRowsQ piv C ((R.erase piv).sort (· ≤ ·))).bind fun (L, G) ↦
              if hsum : L.card + 1 + G.card = R.card then
                (quantumQuickSortRows n fuel L (colFilterByVec C v true)).bind fun fL ↦
                  (quantumQuickSortRows n fuel G (colFilterByVec C v false)).map fun fG ↦
                    joinParts fL piv fG hsum
              else .ret (fun t ↦ (R.orderEmbOfFin rfl) t)
      else .ret (fun t ↦ (R.orderEmbOfFin rfl) t)

private noncomputable def partitionRowsC {n : ℕ} [NeZero n] (piv : Fin n) (C : Finset (Fin n)) :
    List (Fin n) → FinitelySeededRandTree (Fin n × Fin n) (Finset (Fin n) × Finset (Fin n))
  | [] => FinitelySeededRandTree.ret (∅, ∅)
  | j :: rest =>
      if _hC : 1 ≤ C.card then
        have _ : NeZero C.card := ⟨by omega⟩
        let cmp : FinitelySeededRandTree (Fin n × Fin n) Bool :=
          ((classicalMonotoneCompareSeeded C.card).map Prod.fst).comap
            (Sum.elim (fun t : Fin C.card ↦ (j, (C.orderEmbOfFin rfl) t))
              (fun t : Fin C.card ↦ (piv, (C.orderEmbOfFin rfl) t)))
        cmp.bind fun b ↦ (partitionRowsC piv C rest).map fun ⟨L, G⟩ ↦
          if b then (insert j L, G) else (L, insert j G)
      else FinitelySeededRandTree.ret (∅, ∅)

private lemma partitionRowsC_spec {n : ℕ} [NeZero n] {π_R π_C : Equiv.Perm (Fin n)} {a : ℕ}
    {R C : Finset (Fin n)} (hspec : SubproblemSpec π_R π_C a R C) (hC : 1 ≤ C.card)
    {piv : Fin n} (hpiv : piv ∈ R) :
    ∀ (rest : List (Fin n)) (_hnodup : rest.Nodup)
      (_hsub : ∀ j ∈ rest, j ∈ R.erase piv),
      let M := halfGraphOfPerms π_R π_C
      let L₀ := rest.toFinset.filter fun j ↦ (π_R j).val < (π_R piv).val
      let G₀ := rest.toFinset.filter fun j ↦ (π_R piv).val < (π_R j).val
      (∀ ω : (partitionRowsC piv C rest).Seed,
        ((partitionRowsC piv C rest).tree ω).eval M = (L₀, G₀)) ∧
      (partitionRowsC piv C rest).expectedCost M ≤ ∑ j ∈ rest.toFinset,
        5 * ((C.card : ℝ) / (Int.natAbs ((π_R j).val - (π_R piv).val : ℤ) : ℝ))
  | [], _, _ => by simp [partitionRowsC]
  | j :: rest, hnodup, hsub => by
    have _ : NeZero C.card := ⟨by omega⟩
    have hj_mem := hsub j (by simp)
    have hj_ne_piv : j ≠ piv := (Finset.mem_erase.mp hj_mem).1
    have hnotmem : j ∉ rest.toFinset := by simpa using (List.nodup_cons.mp hnodup).1
    have hdist := subproblemSpec_row_dist hspec (Finset.mem_of_mem_erase hj_mem) hpiv hj_ne_piv
    have hcmp_spec := classicalMonotoneCompareSeeded_spec hdist.1 hdist.2.1
    let targetBool := decide ((π_R j).val < (π_R piv).val)
    let cmp : FinitelySeededRandTree (Fin n × Fin n) Bool :=
      ((classicalMonotoneCompareSeeded C.card).map Prod.fst).comap
        (Sum.elim (fun t : Fin C.card ↦ (j, (C.orderEmbOfFin rfl) t))
          (fun t : Fin C.card ↦ (piv, (C.orderEmbOfFin rfl) t)))
    have hcomp_eq : (halfGraphOfPerms π_R π_C) ∘
        Sum.elim (fun t : Fin C.card ↦ (j, (C.orderEmbOfFin rfl) t))
          (fun t : Fin C.card ↦ (piv, (C.orderEmbOfFin rfl) t)) = Sum.elim
        (fun t : Fin C.card ↦ halfGraphOfPerms π_R π_C (j, (C.orderEmbOfFin rfl) t))
        (fun t : Fin C.card ↦ halfGraphOfPerms π_R π_C (piv, (C.orderEmbOfFin rfl) t)) := by
      ext s; rcases s with t | t <;> rfl
    have hcmp_eval : ∀ ω : cmp.Seed, (cmp.tree ω).eval (halfGraphOfPerms π_R π_C) = targetBool :=
      fun ω ↦ by
        rw [allEval_comap_map, hcomp_eq]
        exact validMonotoneComparison_fst_eq hj_ne_piv hdist.2.2.1 hdist.2.2.2.1 (hcmp_spec.1 ω)
    have hcmp_exp : cmp.expectedCost (halfGraphOfPerms π_R π_C) ≤
        5 * ((C.card : ℝ) / (Int.natAbs ((π_R j).val - (π_R piv).val : ℤ) : ℝ)) := by
      dsimp only [cmp]; rw [FinitelySeededRandTree.expectedCost_comap,
        FinitelySeededRandTree.expectedCost_map, hcomp_eq, ← hdist.2.2.2.2]
      exact hcmp_spec.2
    have ih := partitionRowsC_spec hspec hC hpiv rest (List.nodup_cons.mp hnodup).2
      fun x hx ↦ hsub x (by simp [hx])
    obtain ⟨hsetL, hsetG⟩ := partition_step_sets π_R piv j hj_ne_piv rest
    let K : Bool → FinitelySeededRandTree (Fin n × Fin n) (Finset (Fin n) × Finset (Fin n)) :=
      fun b ↦ (partitionRowsC piv C rest).map fun ⟨L, G⟩ ↦
        if b then (insert j L, G) else (L, insert j G)
    have hbind_eq : partitionRowsC piv C (j :: rest) = cmp.bind K := by
      rw [partitionRowsC, dite_eq_left hC]
    have hK_eval : ∀ ω : (K targetBool).Seed, ((K targetBool).tree ω).eval
        (halfGraphOfPerms π_R π_C) =
          ((j :: rest).toFinset.filter (fun j ↦ (π_R j).val < (π_R piv).val),
           (j :: rest).toFinset.filter (fun j ↦ (π_R piv).val < (π_R j).val)) := by
      intro ω; rw [allEval_map _ _ ih.1 ω, hsetL, hsetG]
      cases htb : decide ((π_R j).val < (π_R piv).val) <;> simp [targetBool, htb]
    refine ⟨allEval_congr hbind_eq (allEval_bind_eq hcmp_eval hK_eval), ?_⟩
    rw [hbind_eq, expectedCost_bind_det cmp K hcmp_eval]; dsimp only [K]
    rw [FinitelySeededRandTree.expectedCost_map, List.toFinset_cons, Finset.sum_insert hnotmem]
    exact add_le_add hcmp_exp ih.2

/-- Finitely-seeded randomized row-QuickSort algorithm for recovering the sorted row order of a
subset `R` using columns `C`, bounded by recursion depth `fuel`. -/
noncomputable def classicalQuickSortRowsSeeded (n : ℕ) [NeZero n] :
    (fuel : ℕ) → (R C : Finset (Fin n)) →
      FinitelySeededRandTree (Fin n × Fin n) (Fin R.card → Fin n)
  | 0, R, _ => FinitelySeededRandTree.ret (fun t ↦ (R.orderEmbOfFin rfl) t)
  | fuel + 1, R, C =>
      if hRC : 2 ≤ R.card ∧ 1 ≤ C.card then
        have _ : NeZero R.card := ⟨by omega⟩
        (FinitelySeededRandTree.coinFlip (Fin n × Fin n) R.card).bind fun idx ↦
          let piv : Fin n := (R.orderEmbOfFin rfl) idx
          let vecC : Fin C.card → Fin n × Fin n := fun t ↦ (piv, (C.orderEmbOfFin rfl) t)
          (FinitelySeededRandTree.queryVec vecC).bind fun v ↦
            (partitionRowsC piv C ((R.erase piv).sort (· ≤ ·))).bind fun (L, G) ↦
              if hsum : L.card + 1 + G.card = R.card then
                (classicalQuickSortRowsSeeded n fuel L (colFilterByVec C v true)).bind fun fL ↦
                  (classicalQuickSortRowsSeeded n fuel G (colFilterByVec C v false)).map fun fG ↦
                    joinParts fL piv fG hsum
              else FinitelySeededRandTree.ret (fun t ↦ (R.orderEmbOfFin rfl) t)
      else FinitelySeededRandTree.ret (fun t ↦ (R.orderEmbOfFin rfl) t)

/-! ### Elementary Harmonic, Square-Root, and QuickSort Recurrence Bounds -/

private lemma log_diff_bounds {r : ℕ} (hr : 1 ≤ r) :
    1 / ((r : ℝ) + 1) ≤ Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) ∧
      Real.log ((r : ℝ) + 1) - Real.log (r : ℝ) ≤ 1 / (r : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hr_pos hr1_pos)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hr1_pos hr_pos)
  rw [Real.log_div hr_pos.ne' hr1_pos.ne'] at h1
  rw [Real.log_div hr1_pos.ne' hr_pos.ne'] at h2
  exact ⟨by have : 1 - (r : ℝ) / ((r : ℝ) + 1) = 1 / ((r : ℝ) + 1) := by field_simp; ring
            linarith,
         by have : ((r : ℝ) + 1) / (r : ℝ) - 1 = 1 / (r : ℝ) := by field_simp; ring
            linarith⟩

private lemma sum_inv_sqrt_le (r : ℕ) :
    ∑ j ∈ Finset.Icc 1 r, 1 / Real.sqrt (j : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hsq : Real.sqrt ((r : ℝ) + 1) ^ 2 = (r : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hsq0 : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt (Nat.cast_nonneg r)
    have hpos : 0 < Real.sqrt ((r : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hsum_pos : 0 < Real.sqrt ((r : ℝ) + 1) + Real.sqrt (r : ℝ) := by positivity
    have hid : 2 * (Real.sqrt ((r : ℝ) + 1) - Real.sqrt (r : ℝ)) =
        2 / (Real.sqrt ((r : ℝ) + 1) + Real.sqrt (r : ℝ)) := by
      field_simp [hsum_pos.ne']; nlinarith [hsq, hsq0]
    have hfrac : 1 / Real.sqrt ((r : ℝ) + 1) ≤
        2 / (Real.sqrt ((r : ℝ) + 1) + Real.sqrt (r : ℝ)) := by
      rw [div_le_div_iff₀ hpos hsum_pos]
      linarith [Real.sqrt_le_sqrt (by linarith : (r : ℝ) ≤ (r : ℝ) + 1)]
    push_cast; linarith

private lemma sum_inv_le {r : ℕ} (hr : 1 ≤ r) :
    ∑ j ∈ Finset.Icc 1 r, 1 / (j : ℝ) ≤ 1 + Real.log (r : ℝ) := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]; push_cast; linarith [(log_diff_bounds hr).1]

private lemma sum_mul_log_le (r : ℕ) (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc 1 (r - 1), (k : ℝ) * Real.log (k : ℝ) ≤
      ((r : ℝ) ^ 2 / 2) * Real.log (r : ℝ) - ((r : ℝ) ^ 2 - 1) / 4 := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hsplit : Finset.Icc 1 ((r + 1) - 1) = insert r (Finset.Icc 1 (r - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega)]
    have hlog_nonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
    have h1 : ((r : ℝ) + 1) / 2 ≤
        (((r : ℝ) + 1) ^ 2 / 2) * (Real.log ((r : ℝ) + 1) - Real.log (r : ℝ)) :=
      calc ((r : ℝ) + 1) / 2 = (((r : ℝ) + 1) ^ 2 / 2) * (1 / ((r : ℝ) + 1)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (log_diff_bounds hr).1 (by positivity)
    push_cast; linarith

private lemma sum_mul_log_sq_le (r : ℕ) (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc 1 (r - 1), (k : ℝ) * (Real.log (k : ℝ)) ^ 2 ≤
      ((r : ℝ) ^ 2 / 2) * (Real.log (r : ℝ)) ^ 2 - ((r : ℝ) ^ 2 / 3) * Real.log (r : ℝ) +
        (r : ℝ) ^ 2 / 3 := by
  induction r, hr using Nat.le_induction with
  | base => simp
  | succ r hr ih =>
    have hsplit : Finset.Icc 1 ((r + 1) - 1) = insert r (Finset.Icc 1 (r - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega)]
    have hlog := log_diff_bounds hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hlog_nonneg : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
    let L := Real.log (r : ℝ); let L1 := Real.log ((r : ℝ) + 1); let d := L1 - L
    have hcoeff_L : 0 ≤ ((r : ℝ) + 1) ^ 2 * d - (2 * (r : ℝ) + 1) / 3 := by
      have h1 : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 * d :=
        calc (r : ℝ) + 1 = ((r : ℝ) + 1) ^ 2 * (1 / ((r : ℝ) + 1)) := by field_simp
          _ ≤ ((r : ℝ) + 1) ^ 2 * d := mul_le_mul_of_nonneg_left hlog.1 (by positivity)
      linarith
    have hterm_L : 0 ≤ (((r : ℝ) + 1) ^ 2 * d - (2 * (r : ℝ) + 1) / 3) * L :=
      mul_nonneg hcoeff_L hlog_nonneg
    have hquad : (((r : ℝ) + 1) ^ 2 / 2) * d ^ 2 - (((r : ℝ) + 1) ^ 2 / 3) * d +
        (2 * (r : ℝ) + 1) / 3 ≥ 0 := by
      have h1 : 1 / 2 ≤ (((r : ℝ) + 1) ^ 2 / 2) * d ^ 2 :=
        calc (1 / 2 : ℝ) = (((r : ℝ) + 1) ^ 2 / 2) * (1 / ((r : ℝ) + 1)) ^ 2 := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hlog.1 2) (by positivity)
      have h2 : (((r : ℝ) + 1) ^ 2 / 3) * d ≤ (((r : ℝ) + 1) ^ 2 / 3) * (1 / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog.2 (by positivity)
      have h3 : -(1 / (3 : ℝ)) ≤ (2 * (r : ℝ) + 1) / 3 -
          (((r : ℝ) + 1) ^ 2 / 3) * (1 / (r : ℝ)) := by
        rw [show (2 * (r : ℝ) + 1) / 3 - (((r : ℝ) + 1) ^ 2 / 3) * (1 / (r : ℝ)) =
            ((r : ℝ) ^ 2 - (r : ℝ) - 1) / (3 * (r : ℝ)) by field_simp; ring]
        rw [le_div_iff₀ (by positivity)]
        have hsq : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by nlinarith [(by exact_mod_cast hr : (1 : ℝ) ≤ r)]
        linarith
      linarith
    have hL1 : L1 = L + d := by dsimp [d]; ring
    have hL2 : 0 ≤ (1 / 2 : ℝ) * L ^ 2 := by positivity
    have hstep : ((r : ℝ) ^ 2 / 2) * L ^ 2 - ((r : ℝ) ^ 2 / 3) * L + (r : ℝ) ^ 2 / 3 +
        (r : ℝ) * L ^ 2 ≤
        (((r : ℝ) + 1) ^ 2 / 2) * L1 ^ 2 - (((r : ℝ) + 1) ^ 2 / 3) * L1 +
          ((r : ℝ) + 1) ^ 2 / 3 := by
      rw [hL1]; linarith
    push_cast; linarith

private lemma sum_natAbs_sub_branch {n : ℕ} (π : Equiv.Perm (Fin n)) (p : Fin n)
    {R S : Finset (Fin n)} (a : ℕ)
    (hR : ∀ x : Fin n, x ∈ R ↔ a ≤ (π x).val ∧ (π x).val < a + R.card)
    (hp : p ∈ R) (hS : S ⊆ R.erase p)
    (hdir : (∀ j ∈ S, (π j).val < (π p).val) ∨ (∀ j ∈ S, (π p).val < (π j).val))
    (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) :
    ∑ j ∈ S, f (Int.natAbs ((π j).val - (π p).val : ℤ)) ≤
      ∑ m ∈ Finset.Icc 1 R.card, f m := by
  let g : Fin n → ℕ := fun j ↦ Int.natAbs ((π j).val - (π p).val : ℤ)
  have hp' := (hR p).mp hp
  have hdiff1 : ∀ j, (π j).val < (π p).val → g j = (π p).val - (π j).val := fun j h ↦ by
    dsimp [g]; rw [show ((π j).val : ℤ) - (π p).val =
      -(((π p).val - (π j).val : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
  have hdiff2 : ∀ j, (π p).val < (π j).val → g j = (π j).val - (π p).val := fun j h ↦ by
    dsimp [g]; rw [show ((π j).val : ℤ) - (π p).val =
      (((π j).val - (π p).val : ℕ) : ℤ) by omega, Int.natAbs_natCast]
  have hsub : S.image g ⊆ Finset.Icc 1 R.card := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨j, hj, rfl⟩
    have hjR := (hR j).mp (Finset.mem_of_mem_erase (hS hj))
    rcases hdir with hlt | hgt
    · have := hlt j hj; rw [hdiff1 j this]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · have := hgt j hj; rw [hdiff2 j this]; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hinj : Set.InjOn g ↑S := fun j₁ hj₁ j₂ hj₂ h ↦ by
    rcases hdir with hlt | hgt
    · have := hlt j₁ hj₁; have := hlt j₂ hj₂
      rw [hdiff1 j₁ (hlt j₁ hj₁), hdiff1 j₂ (hlt j₂ hj₂)] at h
      exact π.injective (Fin.ext (by omega))
    · have := hgt j₁ hj₁; have := hgt j₂ hj₂
      rw [hdiff2 j₁ (hgt j₁ hj₁), hdiff2 j₂ (hgt j₂ hj₂)] at h
      exact π.injective (Fin.ext (by omega))
  calc ∑ j ∈ S, f (g j) = ∑ m ∈ S.image g, f m :=
        (Finset.sum_image fun x hx y hy h ↦ hinj hx hy h).symm
    _ ≤ ∑ m ∈ Finset.Icc 1 R.card, f m :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _

private lemma pivot_dist_sum_le {n : ℕ} {π_R : Equiv.Perm (Fin n)} {a : ℕ}
    {R : Finset (Fin n)} (hR : ∀ x : Fin n, x ∈ R ↔ a ≤ (π_R x).val ∧ (π_R x).val < a + R.card)
    {piv : Fin n} (hpiv : piv ∈ R) (f : ℕ → ℝ) (hf_nonneg : ∀ m, 0 ≤ f m) :
    ∑ j ∈ R.erase piv, f (Int.natAbs ((π_R j).val - (π_R piv).val : ℤ)) ≤
      2 * ∑ m ∈ Finset.Icc 1 R.card, f m := by
  let L := (R.erase piv).filter fun j ↦ (π_R j).val < (π_R piv).val
  let G := (R.erase piv).filter fun j ↦ (π_R piv).val < (π_R j).val
  have hsplit : R.erase piv = L ∪ G := by
    ext j; simp only [L, G, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    refine ⟨fun ⟨hne, hjR⟩ ↦ ?_, fun h ↦ h.elim (fun x ↦ x.1) (fun x ↦ x.1)⟩
    have hne' : (π_R j).val ≠ (π_R piv).val := fun h ↦ hne (π_R.injective (Fin.ext h))
    exact (lt_or_gt_of_ne hne').elim (fun h ↦ Or.inl ⟨⟨hne, hjR⟩, h⟩)
      (fun h ↦ Or.inr ⟨⟨hne, hjR⟩, h⟩)
  have hL := sum_natAbs_sub_branch π_R piv a hR hpiv (Finset.filter_subset _ _)
    (Or.inl fun j hj ↦ (Finset.mem_filter.mp hj).2) f hf_nonneg
  have hG := sum_natAbs_sub_branch π_R piv a hR hpiv (Finset.filter_subset _ _)
    (Or.inr fun j hj ↦ (Finset.mem_filter.mp hj).2) f hf_nonneg
  rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    rw [Finset.mem_filter] at h1 h2; omega)]
  linarith

private lemma pivot_sum_sqrt_le {n : ℕ} {π_R : Equiv.Perm (Fin n)} {a : ℕ}
    {R C : Finset (Fin n)} (hR : ∀ x : Fin n, x ∈ R ↔ a ≤ (π_R x).val ∧ (π_R x).val < a + R.card)
    (hC_le : C.card ≤ R.card + 1) (hr : 2 ≤ R.card) {piv : Fin n} (hpiv : piv ∈ R) :
    (C.card : ℝ) + ∑ j ∈ (R.erase piv),
        801 * Real.sqrt ((C.card : ℝ) / (Int.natAbs ((π_R j).val - (π_R piv).val : ℤ) : ℝ)) ≤
      6410 * (R.card : ℝ) := by
  let r := R.card
  have hC_bound : (C.card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : C.card ≤ 2 * r)
  have hsplit := pivot_dist_sum_le hR hpiv
    (fun d ↦ 801 * Real.sqrt ((C.card : ℝ) / (d : ℝ))) (fun _ ↦ by positivity)
  have hsum_m : ∑ m ∈ Finset.Icc 1 r, 801 * Real.sqrt ((C.card : ℝ) / (m : ℝ)) ≤
      801 * Real.sqrt (2 * (r : ℝ)) * ∑ m ∈ Finset.Icc 1 r, 1 / Real.sqrt (m : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Real.sqrt_div (Nat.cast_nonneg C.card), mul_div_assoc', mul_one_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hC_bound) (by norm_num)) (by positivity)
  have hsqrt_prod : Real.sqrt (2 * (r : ℝ)) * Real.sqrt (r : ℝ) ≤ 2 * (r : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact (Real.sqrt_le_sqrt (by have : 0 ≤ (r : ℝ) := Nat.cast_nonneg r; nlinarith)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hterm2 : 801 * Real.sqrt (2 * (r : ℝ)) * (2 * ∑ m ∈ Finset.Icc 1 r, 1 / Real.sqrt (m : ℝ)) ≤
      6408 * (r : ℝ) :=
    calc _ ≤ 801 * Real.sqrt (2 * (r : ℝ)) * (4 * Real.sqrt (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith [sum_inv_sqrt_le r]) (by positivity)
      _ = 3204 * (Real.sqrt (2 * (r : ℝ)) * Real.sqrt (r : ℝ)) := by ring
      _ ≤ 3204 * (2 * (r : ℝ)) := mul_le_mul_of_nonneg_left hsqrt_prod (by norm_num)
      _ = 6408 * (r : ℝ) := by ring
  linarith

private lemma pivot_sum_inv_le {n : ℕ} {π_R : Equiv.Perm (Fin n)} {a : ℕ}
    {R C : Finset (Fin n)} (hR : ∀ x : Fin n, x ∈ R ↔ a ≤ (π_R x).val ∧ (π_R x).val < a + R.card)
    (hC_le : C.card ≤ R.card + 1) (hr : 2 ≤ R.card) {piv : Fin n} (hpiv : piv ∈ R) :
    (C.card : ℝ) + ∑ j ∈ (R.erase piv),
        5 * ((C.card : ℝ) / (Int.natAbs ((π_R j).val - (π_R piv).val : ℤ) : ℝ)) ≤
      53 * (R.card : ℝ) * Real.log (R.card : ℝ) := by
  let r := R.card
  have hC_bound : (C.card : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (by omega : C.card ≤ 2 * r)
  have hsplit := pivot_dist_sum_le hR hpiv
    (fun d ↦ 5 * ((C.card : ℝ) / (d : ℝ))) (fun _ ↦ by positivity)
  have hsum_m : ∑ m ∈ Finset.Icc 1 r, 5 * ((C.card : ℝ) / (m : ℝ)) ≤
      5 * (2 * (r : ℝ)) * ∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [mul_div_assoc', mul_one_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC_bound (by norm_num)) (by positivity)
  have hlog_ge : (0.693 : ℝ) ≤ Real.log (r : ℝ) := by
    linarith [Real.log_le_log (by norm_num) (by exact_mod_cast hr : (2 : ℝ) ≤ r),
      Real.log_two_gt_d9]
  have hC_log : (C.card : ℝ) ≤ 3 * (r : ℝ) * Real.log (r : ℝ) := by
    have : 2 ≤ 3 * Real.log (r : ℝ) := by linarith
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hterm2 : 2 * (5 * (2 * (r : ℝ)) * ∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ)) ≤
      50 * (r : ℝ) * Real.log (r : ℝ) :=
    calc _ = 20 * (r : ℝ) * ∑ m ∈ Finset.Icc 1 r, 1 / (m : ℝ) := by ring
      _ ≤ 20 * (r : ℝ) * (1 + Real.log (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_le (by omega)) (by positivity)
      _ ≤ 20 * (r : ℝ) * (2.5 * Real.log (r : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 50 * (r : ℝ) * Real.log (r : ℝ) := by ring
  linarith

private lemma sum_symm_range (r : ℕ) (T : ℕ → ℝ) :
    ∑ k : Fin r, (T k.val + T (r - 1 - k.val)) = 2 * ∑ k ∈ Finset.range r, T k := by
  rw [Finset.sum_add_distrib, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range]
  have h1 : (∑ i ∈ Finset.range r, if h : i < r then T i else 0) = ∑ i ∈ Finset.range r, T i :=
    Finset.sum_congr rfl fun i hi ↦ dite_eq_left (Finset.mem_range.mp hi)
  have heq : (∑ i ∈ Finset.range r, if h : i < r then T (r - 1 - i) else 0) =
      ∑ i ∈ Finset.range r, T (r - 1 - i) :=
    Finset.sum_congr rfl fun i hi ↦ dite_eq_left (Finset.mem_range.mp hi)
  have h2 : ∑ i ∈ Finset.range r, T (r - 1 - i) = ∑ i ∈ Finset.range r, T i :=
    Finset.sum_bij (fun i _ ↦ r - 1 - i)
      (fun i hi ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun i₁ hi₁ i₂ hi₂ h ↦ by
        have := Finset.mem_range.mp hi₁; have := Finset.mem_range.mp hi₂; omega)
      (fun j hj ↦ ⟨r - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩) (fun _ _ ↦ rfl)
  rw [h1, heq, h2]; ring

private lemma sum_icc_one_pred (r : ℕ) (hr : 1 ≤ r) :
    ∑ k ∈ Finset.Icc 1 (r - 1), (k : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
  have hnat : ∑ k ∈ Finset.Icc 1 (r - 1), k = r * (r - 1) / 2 := by
    have hset : Finset.range r = insert 0 (Finset.Icc 1 (r - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [← Finset.sum_range_id r, hset, Finset.sum_insert (by simp), zero_add]
  have hcast : ((2 * ∑ k ∈ Finset.Icc 1 (r - 1), k : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) :=
    congrArg Nat.cast (by rw [hnat]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub hr,
    Nat.cast_one] at hcast; linarith

private noncomputable def qBound (r : ℕ) : ℝ :=
  2 * 6410 * (r : ℝ) * Real.log (max (r : ℝ) 1) + 6410 * (r : ℝ)

private noncomputable def cBound (r : ℕ) : ℝ :=
  2 * 53 * (r : ℝ) * (Real.log (max (r : ℝ) 1)) ^ 2 + 400 * (r : ℝ)

private lemma recurrence_step_quantum {r : ℕ} (hr : 2 ≤ r) :
    6410 * (r : ℝ) + ((r : ℝ)⁻¹ * ∑ k : Fin r, (qBound k.val + qBound (r - 1 - k.val))) ≤
      qBound r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hset : Finset.range r = insert 0 (Finset.Icc 1 (r - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hcongr : ∑ k ∈ Finset.Icc 1 (r - 1), qBound k =
      2 * 6410 * ∑ k ∈ Finset.Icc 1 (r - 1), (k : ℝ) * Real.log (k : ℝ) +
        6410 * ∑ k ∈ Finset.Icc 1 (r - 1), (k : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      simp only [qBound, max_eq_left hk1, mul_assoc]
  have hbound_sum : ∑ k ∈ Finset.range r, qBound k ≤
      2 * 6410 * (((r : ℝ) ^ 2 / 2) * Real.log (r : ℝ) - ((r : ℝ) ^ 2 - 1) / 4) +
        6410 * ((r : ℝ) * ((r : ℝ) - 1) / 2) := by
    rw [hset, Finset.sum_insert (by simp), show qBound 0 = 0 by simp [qBound], zero_add, hcongr]
    nlinarith [sum_icc_one_pred r (by omega), sum_mul_log_le r (by omega)]
  rw [sum_symm_range]
  have h1 : (r : ℝ)⁻¹ * (2 * ∑ k ∈ Finset.range r, qBound k) ≤
      (r : ℝ)⁻¹ * (2 * (2 * 6410 * (((r : ℝ) ^ 2 / 2) * Real.log (r : ℝ) - ((r : ℝ) ^ 2 - 1) / 4) +
        6410 * ((r : ℝ) * ((r : ℝ) - 1) / 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr_pos.le)
  have h2 : 6410 * (r : ℝ) + (r : ℝ)⁻¹ *
      (2 * (2 * 6410 * (((r : ℝ) ^ 2 / 2) * Real.log (r : ℝ) - ((r : ℝ) ^ 2 - 1) / 4) +
        6410 * ((r : ℝ) * ((r : ℝ) - 1) / 2))) =
      2 * 6410 * (r : ℝ) * Real.log (r : ℝ) + 6410 * (r : ℝ) - 6410 * (1 - 1 / (r : ℝ)) := by
    field_simp; ring
  have hrem : 0 ≤ 6410 * (1 - 1 / (r : ℝ)) := by
    have : 1 / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hr_ge1; linarith
  rw [qBound, max_eq_left hr_ge1]; linarith

private lemma recurrence_step_classical {r : ℕ} (hr : 2 ≤ r) :
    53 * (r : ℝ) * Real.log (r : ℝ) +
        ((r : ℝ)⁻¹ * ∑ k : Fin r, (cBound k.val + cBound (r - 1 - k.val))) ≤
      cBound r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hset : Finset.range r = insert 0 (Finset.Icc 1 (r - 1)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hcongr : ∑ k ∈ Finset.Icc 1 (r - 1), cBound k =
      2 * 53 * ∑ k ∈ Finset.Icc 1 (r - 1), (k : ℝ) * (Real.log (k : ℝ)) ^ 2 +
        400 * ∑ k ∈ Finset.Icc 1 (r - 1), (k : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk ↦ by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      simp only [cBound, max_eq_left hk1, mul_assoc]
  have hbound_sum : ∑ k ∈ Finset.range r, cBound k ≤
      2 * 53 * (((r : ℝ) ^ 2 / 2) * (Real.log (r : ℝ)) ^ 2 -
        ((r : ℝ) ^ 2 / 3) * Real.log (r : ℝ) + (r : ℝ) ^ 2 / 3) +
        400 * ((r : ℝ) * ((r : ℝ) - 1) / 2) := by
    rw [hset, Finset.sum_insert (by simp), show cBound 0 = 0 by simp [cBound], zero_add, hcongr]
    nlinarith [sum_icc_one_pred r (by omega), sum_mul_log_sq_le r (by omega)]
  rw [sum_symm_range]
  have h1 : (r : ℝ)⁻¹ * (2 * ∑ k ∈ Finset.range r, cBound k) ≤
      (r : ℝ)⁻¹ * (2 * (2 * 53 * (((r : ℝ) ^ 2 / 2) * (Real.log (r : ℝ)) ^ 2 -
        ((r : ℝ) ^ 2 / 3) * Real.log (r : ℝ) + (r : ℝ) ^ 2 / 3) +
        400 * ((r : ℝ) * ((r : ℝ) - 1) / 2))) :=
    mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr_pos.le)
  have h2 : 53 * (r : ℝ) * Real.log (r : ℝ) + (r : ℝ)⁻¹ *
      (2 * (2 * 53 * (((r : ℝ) ^ 2 / 2) * (Real.log (r : ℝ)) ^ 2 -
        ((r : ℝ) ^ 2 / 3) * Real.log (r : ℝ) + (r : ℝ) ^ 2 / 3) +
        400 * ((r : ℝ) * ((r : ℝ) - 1) / 2))) =
      2 * 53 * (r : ℝ) * (Real.log (r : ℝ)) ^ 2 + 400 * (r : ℝ) -
        ((53 / 3 : ℝ) * (r : ℝ) * (Real.log (r : ℝ) - 4) + 400) := by
    field_simp; ring
  have hdiff_pos : 0 ≤ (53 / 3 : ℝ) * (r : ℝ) * (Real.log (r : ℝ) - 4) + 400 := by
    have hlog_bound := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos 3) hr_pos)
    rw [Real.log_div (Real.exp_pos 3).ne' hr_pos.ne', Real.log_exp] at hlog_bound
    have hmul : (r : ℝ) * (3 - Real.log (r : ℝ)) ≤ Real.exp 3 - (r : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_bound hr_pos.le
      have hrw : (r : ℝ) * (Real.exp 3 / (r : ℝ) - 1) = Real.exp 3 - (r : ℝ) := by field_simp
      linarith
    have hexp3 : Real.exp 3 ≤ 21 := by
      have h1 := Real.exp_one_lt_d9; have hexp0 : 0 < Real.exp 1 := Real.exp_pos 1
      have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp 1 ^ 2 < 2.7182818286 ^ 2 := by nlinarith
      nlinarith
    linarith
  rw [cBound, max_eq_left hr_ge1]; linarith

/-! ### Correctness and Expected-Query Proofs for QuickSort -/

private lemma joinParts_pivot_split {n a r l g : ℕ} {π_R : Equiv.Perm (Fin n)} {piv : Fin n}
    (hpiv : (π_R piv).val = a + l) (hsum : l + 1 + g = r) (hr : a + r ≤ n)
    (hL_bound : a + l ≤ n) (hG_bound : a + ((π_R piv).val - a) + 1 + g ≤ n) :
    joinParts (targetRowFun π_R a l hL_bound) piv
      (targetRowFun π_R (a + ((π_R piv).val - a) + 1) g hG_bound) hsum =
      targetRowFun π_R a r hr := by
  ext t; dsimp only [joinParts, targetRowFun]
  split_ifs with h1 h2
  · rfl
  · rw [show (⟨a + t.val, by omega⟩ : Fin n) = π_R piv from Fin.ext (by dsimp; omega),
      π_R.symm_apply_apply]
  · congr 1; exact congrArg π_R.symm (Fin.ext (by dsimp; omega))

private lemma quicksort_reindex_sum {n : ℕ} {π_R : Equiv.Perm (Fin n)} {a : ℕ}
    {R : Finset (Fin n)} (hR : ∀ x : Fin n, x ∈ R ↔ a ≤ (π_R x).val ∧ (π_R x).val < a + R.card)
    (hr : 1 ≤ R.card) (c : ℝ) (T : ℕ → ℝ) :
    (R.card : ℝ)⁻¹ * ∑ idx : Fin R.card,
        (c + T ((π_R ((R.orderEmbOfFin rfl) idx)).val - a) +
          T (R.card - 1 - ((π_R ((R.orderEmbOfFin rfl) idx)).val - a))) =
      c + (R.card : ℝ)⁻¹ * ∑ k : Fin R.card, (T k.val + T (R.card - 1 - k.val)) := by
  let e : Fin R.card ≃ Fin R.card :=
    Equiv.ofBijective (fun idx ↦ ⟨(π_R ((R.orderEmbOfFin rfl) idx)).val - a, by
        have := (hR ((R.orderEmbOfFin rfl) idx)).mp (Finset.orderEmbOfFin_mem R rfl idx); omega⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i₁ i₂ h ↦ by
        have hmem1 := (hR ((R.orderEmbOfFin rfl) i₁)).mp (Finset.orderEmbOfFin_mem R rfl i₁)
        have hmem2 := (hR ((R.orderEmbOfFin rfl) i₂)).mp (Finset.orderEmbOfFin_mem R rfl i₂)
        have hval := congrArg Fin.val h
        exact (R.orderEmbOfFin rfl).injective (π_R.injective (Fin.ext (by dsimp at hval; omega))),
        rfl⟩)
  have hsum_eq : ∑ idx : Fin R.card,
        (c + T ((π_R ((R.orderEmbOfFin rfl) idx)).val - a) +
          T (R.card - 1 - ((π_R ((R.orderEmbOfFin rfl) idx)).val - a))) =
      (R.card : ℝ) * c + ∑ k : Fin R.card, (T k.val + T (R.card - 1 - k.val)) := by
    have hcomp := Equiv.sum_comp e fun k : Fin R.card ↦ T k.val + T (R.card - 1 - k.val)
    simp_rw [Finset.sum_add_distrib] at hcomp ⊢
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_assoc]
    exact congrArg ((R.card : ℝ) * c + ·) hcomp
  rw [hsum_eq, mul_add]; congr 1; field_simp [Nat.cast_ne_zero.mpr (by omega : R.card ≠ 0)]

private lemma quantumQuickSortRows_spec {n : ℕ} [NeZero n] :
    ∀ (fuel : ℕ) {π_R π_C : Equiv.Perm (Fin n)} {a : ℕ} {R C : Finset (Fin n)}
      (hspec : SubproblemSpec π_R π_C a R C), R.card ≤ fuel →
      (quantumQuickSortRows n fuel R C).prob (halfGraphOfPerms π_R π_C)
          {targetRowFun π_R a R.card hspec.2.2.2.2} = 1 ∧
        (quantumQuickSortRows n fuel R C).expectedQueries (halfGraphOfPerms π_R π_C) ≤
          qBound R.card
  | 0, π_R, π_C, a, R, C, hspec, hfuel => by
    have hr0 : R.card = 0 := by omega
    refine ⟨?_, ?_⟩
    · simp only [quantumQuickSortRows]
      rw [targetRowFun_of_card_le_one hspec (by omega) hspec.2.2.2.2,
        AdaptiveQuantumAlg.prob_ret_of_mem _ (Set.mem_singleton _)]
    · simp only [quantumQuickSortRows, AdaptiveQuantumAlg.expectedQueries_ret, hr0, qBound,
        Nat.cast_zero, mul_zero, add_zero, max_eq_right zero_le_one, Real.log_one, le_refl]
  | fuel + 1, π_R, π_C, a, R, C, hspec, hfuel => by
    by_cases hRC : 2 ≤ R.card ∧ 1 ≤ C.card
    · let M := halfGraphOfPerms π_R π_C
      let target := targetRowFun π_R a R.card hspec.2.2.2.2
      let stepBody (idx : Fin R.card) :
          AdaptiveQuantumAlg (Fin n × Fin n) (Fin R.card → Fin n) :=
        let piv := (R.orderEmbOfFin rfl) idx
        (AdaptiveQuantumAlg.queryVec (fun t : Fin C.card ↦ (piv, (C.orderEmbOfFin rfl) t))).bind
          fun v ↦ (partitionRowsQ piv C ((R.erase piv).sort (· ≤ ·))).bind fun (L, G) ↦
            if hsum : L.card + 1 + G.card = R.card then
              (quantumQuickSortRows n fuel L (colFilterByVec C v true)).bind fun fL ↦
                (quantumQuickSortRows n fuel G (colFilterByVec C v false)).map fun fG ↦
                  joinParts fL piv fG hsum
            else .ret (fun t ↦ (R.orderEmbOfFin rfl) t)
      have hbranch : ∀ idx : Fin R.card,
          let k := (π_R ((R.orderEmbOfFin rfl) idx)).val - a
          (stepBody idx).prob M {target} = 1 ∧ (stepBody idx).expectedQueries M ≤
            6410 * (R.card : ℝ) + qBound k + qBound (R.card - 1 - k) := by
        intro idx
        let piv := (R.orderEmbOfFin rfl) idx
        let vecC : Fin C.card → Fin n × Fin n := fun t ↦ (piv, (C.orderEmbOfFin rfl) t)
        have hpiv : piv ∈ R := Finset.orderEmbOfFin_mem R rfl idx
        have hsplit := subproblemSpec_pivot_split hspec hpiv
        let v₀ : Fin C.card → Bool := fun t ↦ M (vecC t)
        let L₀ := (R.erase piv).filter fun j ↦ (π_R j).val < (π_R piv).val
        let G₀ := (R.erase piv).filter fun j ↦ (π_R piv).val < (π_R j).val
        have hpart := partitionRowsQ_spec hspec hRC.2 hpiv ((R.erase piv).sort (· ≤ ·))
          (Finset.sort_nodup _ _) fun j hj ↦ (Finset.mem_sort _).mp hj
        have htoFin : ((R.erase piv).sort (· ≤ ·)).toFinset = R.erase piv := by
          ext j; rw [List.mem_toFinset, Finset.mem_sort]
        have hpart_prob := by simpa only [htoFin] using hpart.1
        have hpart_exp := by simpa only [htoFin] using hpart.2
        have hsum_ok : L₀.card + 1 + G₀.card = R.card := by
          rw [hsplit.2.2.1, hsplit.2.2.2.1]; omega
        have ihL := quantumQuickSortRows_spec fuel hsplit.2.2.2.2.2.1 (by omega)
        have ihG := quantumQuickSortRows_spec fuel hsplit.2.2.2.2.2.2 (by omega)
        have hjoin := joinParts_pivot_split
          (by rw [hsplit.2.2.1]; exact hsplit.2.1) hsum_ok hspec.2.2.2.2
          hsplit.2.2.2.2.2.1.2.2.2.2 hsplit.2.2.2.2.2.2.2.2.2.2
        refine ⟨?_, ?_⟩
        · dsimp only [stepBody]
          rw [AdaptiveQuantumAlg.prob_bind_of_det _ _ (AdaptiveQuantumAlg.prob_queryVec vecC M),
            AdaptiveQuantumAlg.prob_bind_of_det _ _ hpart_prob]
          dsimp only; rw [dite_eq_left_of_eq_true (eq_true hsum_ok),
            AdaptiveQuantumAlg.prob_bind_of_det _ _ ihL.1, AdaptiveQuantumAlg.prob_map]
          refine le_antisymm (AdaptiveQuantumAlg.prob_le_one _ _ _)
            (ihG.1.symm.trans_le (AdaptiveQuantumAlg.prob_mono _ _ fun fG hfG ↦ ?_))
          rw [Set.mem_singleton_iff] at hfG; subst hfG; exact Set.mem_singleton_iff.mpr hjoin
        · dsimp only [stepBody]
          rw [AdaptiveQuantumAlg.expectedQueries_bind_of_det _ _
              (AdaptiveQuantumAlg.prob_queryVec vecC M),
            AdaptiveQuantumAlg.expectedQueries_bind_of_det _ _ hpart_prob]
          dsimp only; rw [dite_eq_left_of_eq_true (eq_true hsum_ok),
            AdaptiveQuantumAlg.expectedQueries_bind_of_det _ _ ihL.1,
            AdaptiveQuantumAlg.expectedQueries_map, AdaptiveQuantumAlg.expectedQueries_queryVec]
          have hloc := pivot_sum_sqrt_le hspec.1 hspec.2.2.2.1 hRC.1 hpiv
          have ihL_exp := ihL.2.trans_eq (congrArg qBound hsplit.2.2.1)
          have ihG_exp := ihG.2.trans_eq (congrArg qBound hsplit.2.2.2.1)
          linarith
      have hq_eq : quantumQuickSortRows n (fuel + 1) R C =
          (AdaptiveQuantumAlg.coinFlip R.card (by omega)).bind stepBody := by
        rw [quantumQuickSortRows, dite_eq_left hRC]
      refine ⟨?_, ?_⟩
      · rw [hq_eq, AdaptiveQuantumAlg.prob_bind]
        have hsum1 : (∑ idx : Fin R.card, (AdaptiveQuantumAlg.coinFlip R.card (by omega) :
              AdaptiveQuantumAlg (Fin n × Fin n) (Fin R.card)).prob M {idx} *
            (stepBody idx).prob M {target}) = ∑ _idx : Fin R.card, (R.card : ℝ)⁻¹ * 1 :=
          Finset.sum_congr rfl fun idx _ ↦ by
            rw [AdaptiveQuantumAlg.prob_coinFlip_singleton, (hbranch idx).1]
        rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
      · rw [hq_eq, AdaptiveQuantumAlg.expectedQueries_bind,
          AdaptiveQuantumAlg.expectedQueries_coinFlip, zero_add]
        have hsum_le : (∑ idx : Fin R.card, (AdaptiveQuantumAlg.coinFlip R.card (by omega) :
              AdaptiveQuantumAlg (Fin n × Fin n) (Fin R.card)).prob M {idx} *
            (stepBody idx).expectedQueries M) ≤ (R.card : ℝ)⁻¹ * ∑ idx : Fin R.card,
              (6410 * (R.card : ℝ) + qBound ((π_R ((R.orderEmbOfFin rfl) idx)).val - a) +
                qBound (R.card - 1 - ((π_R ((R.orderEmbOfFin rfl) idx)).val - a))) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun idx _ ↦ ?_
          rw [AdaptiveQuantumAlg.prob_coinFlip_singleton]
          exact mul_le_mul_of_nonneg_left (hbranch idx).2 (by positivity)
        exact hsum_le.trans ((le_of_eq (quicksort_reindex_sum hspec.1 (by omega)
          (6410 * (R.card : ℝ)) qBound)).trans (recurrence_step_quantum hRC.1))
    · have hr1 : R.card ≤ 1 := by have := hspec.2.2.1; omega
      refine ⟨?_, ?_⟩
      · simp only [quantumQuickSortRows, hRC, ↓reduceDIte]
        rw [targetRowFun_of_card_le_one hspec hr1 hspec.2.2.2.2,
          AdaptiveQuantumAlg.prob_ret_of_mem _ (Set.mem_singleton _)]
      · simp only [quantumQuickSortRows, hRC, ↓reduceDIte, AdaptiveQuantumAlg.expectedQueries_ret,
          qBound]
        have hlog0 : 0 ≤ Real.log (max (R.card : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
        positivity

private lemma classicalQuickSortRowsSeeded_spec {n : ℕ} [NeZero n] :
    ∀ (fuel : ℕ) {π_R π_C : Equiv.Perm (Fin n)} {a : ℕ} {R C : Finset (Fin n)}
      (hspec : SubproblemSpec π_R π_C a R C), R.card ≤ fuel →
      (∀ ω : (classicalQuickSortRowsSeeded n fuel R C).Seed,
        ((classicalQuickSortRowsSeeded n fuel R C).tree ω).eval (halfGraphOfPerms π_R π_C) =
          targetRowFun π_R a R.card hspec.2.2.2.2) ∧
      (classicalQuickSortRowsSeeded n fuel R C).expectedCost (halfGraphOfPerms π_R π_C) ≤
        cBound R.card
  | 0, π_R, π_C, a, R, C, hspec, hfuel => by
    have hr0 : R.card = 0 := by omega
    have h0_eq : classicalQuickSortRowsSeeded n 0 R C =
        FinitelySeededRandTree.ret (fun t ↦ (R.orderEmbOfFin rfl) t) := rfl
    refine ⟨allEval_congr h0_eq fun ω ↦ (FinitelySeededRandTree.eval_ret _ ω _).trans
      (targetRowFun_of_card_le_one hspec (by omega) hspec.2.2.2.2), ?_⟩
    rw [h0_eq, FinitelySeededRandTree.expectedCost_ret, hr0]; simp [cBound]
  | fuel + 1, π_R, π_C, a, R, C, hspec, hfuel => by
    by_cases hRC : 2 ≤ R.card ∧ 1 ≤ C.card
    · have _ : NeZero R.card := ⟨by omega⟩
      let M := halfGraphOfPerms π_R π_C
      let target := targetRowFun π_R a R.card hspec.2.2.2.2
      let stepBody (idx : Fin R.card) :
          FinitelySeededRandTree (Fin n × Fin n) (Fin R.card → Fin n) :=
        let piv := (R.orderEmbOfFin rfl) idx
        (FinitelySeededRandTree.queryVec (fun t : Fin C.card ↦ (piv, (C.orderEmbOfFin rfl) t))).bind
          fun v ↦ (partitionRowsC piv C ((R.erase piv).sort (· ≤ ·))).bind fun (L, G) ↦
            if hsum : L.card + 1 + G.card = R.card then
              (classicalQuickSortRowsSeeded n fuel L (colFilterByVec C v true)).bind fun fL ↦
                (classicalQuickSortRowsSeeded n fuel G (colFilterByVec C v false)).map fun fG ↦
                  joinParts fL piv fG hsum
            else FinitelySeededRandTree.ret (fun t ↦ (R.orderEmbOfFin rfl) t)
      have hbranch : ∀ idx : Fin R.card,
          let k := (π_R ((R.orderEmbOfFin rfl) idx)).val - a
          (∀ ω : (stepBody idx).Seed, ((stepBody idx).tree ω).eval M = target) ∧
          (stepBody idx).expectedCost M ≤
            53 * (R.card : ℝ) * Real.log (R.card : ℝ) + cBound k + cBound (R.card - 1 - k) := by
        intro idx
        let piv := (R.orderEmbOfFin rfl) idx
        let vecC : Fin C.card → Fin n × Fin n := fun t ↦ (piv, (C.orderEmbOfFin rfl) t)
        have hpiv : piv ∈ R := Finset.orderEmbOfFin_mem R rfl idx
        have hsplit := subproblemSpec_pivot_split hspec hpiv
        let v₀ : Fin C.card → Bool := fun t ↦ M (vecC t)
        let L₀ := (R.erase piv).filter fun j ↦ (π_R j).val < (π_R piv).val
        let G₀ := (R.erase piv).filter fun j ↦ (π_R piv).val < (π_R j).val
        have hpart := partitionRowsC_spec hspec hRC.2 hpiv ((R.erase piv).sort (· ≤ ·))
          (Finset.sort_nodup _ _) fun j hj ↦ (Finset.mem_sort _).mp hj
        have htoFin : ((R.erase piv).sort (· ≤ ·)).toFinset = R.erase piv := by
          ext j; rw [List.mem_toFinset, Finset.mem_sort]
        have hpart_eval : ∀ ω : (partitionRowsC piv C ((R.erase piv).sort (· ≤ ·))).Seed,
            ((partitionRowsC piv C ((R.erase piv).sort (· ≤ ·))).tree ω).eval M = (L₀, G₀) := by
          simpa only [htoFin] using hpart.1
        have hpart_exp := by simpa only [htoFin] using hpart.2
        have hsum_ok : L₀.card + 1 + G₀.card = R.card := by
          rw [hsplit.2.2.1, hsplit.2.2.2.1]; omega
        have ihL := classicalQuickSortRowsSeeded_spec fuel hsplit.2.2.2.2.2.1 (by omega)
        have ihG := classicalQuickSortRowsSeeded_spec fuel hsplit.2.2.2.2.2.2 (by omega)
        have hjoin := joinParts_pivot_split
          (by rw [hsplit.2.2.1]; exact hsplit.2.1) hsum_ok hspec.2.2.2.2
          hsplit.2.2.2.2.2.1.2.2.2.2 hsplit.2.2.2.2.2.2.2.2.2.2
        have hK_eq : (if hsum : L₀.card + 1 + G₀.card = R.card then
              (classicalQuickSortRowsSeeded n fuel L₀ (colFilterByVec C v₀ true)).bind fun fL ↦
                (classicalQuickSortRowsSeeded n fuel G₀ (colFilterByVec C v₀ false)).map
                  fun fG ↦ joinParts fL piv fG hsum
            else FinitelySeededRandTree.ret (fun t ↦ (R.orderEmbOfFin rfl) t)) =
            (classicalQuickSortRowsSeeded n fuel L₀ (colFilterByVec C v₀ true)).bind fun fL ↦
              (classicalQuickSortRowsSeeded n fuel G₀ (colFilterByVec C v₀ false)).map
                fun fG ↦ joinParts fL piv fG hsum_ok := dite_eq_left hsum_ok
        refine ⟨?_, ?_⟩
        · refine allEval_bind_eq (FinitelySeededRandTree.eval_queryVec vecC M)
            (allEval_bind_eq hpart_eval (allEval_congr hK_eq
              (allEval_bind_eq ihL.1 fun ω ↦ (allEval_map _ _ ihG.1 ω).trans hjoin)))
        · dsimp only [stepBody]
          rw [expectedCost_bind_det _ _ (FinitelySeededRandTree.eval_queryVec vecC M),
            FinitelySeededRandTree.expectedCost_queryVec, expectedCost_bind_det _ _ hpart_eval]
          dsimp only; rw [hK_eq, expectedCost_bind_det _ _ ihL.1,
            FinitelySeededRandTree.expectedCost_map]
          have hloc := pivot_sum_inv_le hspec.1 hspec.2.2.2.1 hRC.1 hpiv
          have ihL_exp := ihL.2.trans_eq (congrArg cBound hsplit.2.2.1)
          have ihG_exp := ihG.2.trans_eq (congrArg cBound hsplit.2.2.2.1)
          linarith
      have hq_eq : classicalQuickSortRowsSeeded n (fuel + 1) R C =
          (FinitelySeededRandTree.coinFlip (Fin n × Fin n) R.card).bind stepBody := by
        rw [classicalQuickSortRowsSeeded, dite_eq_left hRC]
      refine ⟨allEval_congr hq_eq fun p ↦ ?_, ?_⟩
      · rw [FinitelySeededRandTree.eval_bind]; exact (hbranch _).1 _
      · rw [hq_eq, FinitelySeededRandTree.expectedCost_coinFlip_bind]
        have hsum_le : (R.card : ℝ)⁻¹ * ∑ idx : Fin R.card, (stepBody idx).expectedCost M ≤
            (R.card : ℝ)⁻¹ * ∑ idx : Fin R.card,
              (53 * (R.card : ℝ) * Real.log (R.card : ℝ) +
                cBound ((π_R ((R.orderEmbOfFin rfl) idx)).val - a) +
                cBound (R.card - 1 - ((π_R ((R.orderEmbOfFin rfl) idx)).val - a))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun idx _ ↦ (hbranch idx).2) (by positivity)
        exact hsum_le.trans ((le_of_eq (quicksort_reindex_sum hspec.1 (by omega)
          (53 * (R.card : ℝ) * Real.log (R.card : ℝ)) cBound)).trans
          (recurrence_step_classical hRC.1))
    · have hr1 : R.card ≤ 1 := by have := hspec.2.2.1; omega
      have hbase_eq : classicalQuickSortRowsSeeded n (fuel + 1) R C =
          FinitelySeededRandTree.ret (fun t ↦ (R.orderEmbOfFin rfl) t) := by
        rw [classicalQuickSortRowsSeeded, dite_eq_right hRC]
      refine ⟨allEval_congr hbase_eq fun ω ↦ (FinitelySeededRandTree.eval_ret _ ω _).trans
        (targetRowFun_of_card_le_one hspec hr1 hspec.2.2.2.2), ?_⟩
      rw [hbase_eq, FinitelySeededRandTree.expectedCost_ret]
      have hlog0 : 0 ≤ Real.log (max (R.card : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
      dsimp only [cBound]; positivity

/-! ### Full Half-Graph Recovery via Transpose Symmetry and Main Theorem -/

private noncomputable def permFromSorted {n : ℕ}
    (f : Fin (Finset.univ : Finset (Fin n)).card → Fin n) : Equiv.Perm (Fin n) :=
  let g : Fin n → Fin n := fun t ↦ f ⟨t.val, by simp [t.isLt]⟩
  if h : Function.Bijective g then (Equiv.ofBijective g h).symm else 1

private lemma permFromSorted_targetRowFun {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permFromSorted (targetRowFun π 0 (Finset.univ : Finset (Fin n)).card (by simp)) = π := by
  let g : Fin n → Fin n := fun t ↦
    targetRowFun π 0 (Finset.univ : Finset (Fin n)).card (by simp) ⟨t.val, by simp [t.isLt]⟩
  have hg : g = π.symm := by ext t; simp [g, targetRowFun]
  have hbij : Function.Bijective g := by rw [hg]; exact π.symm.bijective
  change (if h : Function.Bijective g then (Equiv.ofBijective g h).symm else 1) = π
  rw [dite_eq_left (c := Function.Bijective g) hbij]
  ext i; change ((Equiv.ofBijective g hbij).symm i).val = (π i).val
  congr 1; rw [Equiv.symm_apply_eq]; change i = g (π i); rw [hg]; exact (π.symm_apply_apply i).symm

private lemma halfGraphOfPerms_comp_swap {n : ℕ} (π_R π_C : Equiv.Perm (Fin n)) :
    halfGraphOfPerms π_R π_C ∘ Prod.swap =
      halfGraphOfPerms (π_C.trans Fin.revPerm) (π_R.trans Fin.revPerm) := by
  ext ⟨j, i⟩; simp [halfGraphOfPerms_apply, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_le_rev]

private noncomputable def reconstructHalfGraph {n : ℕ}
    (fR fC : Fin (Finset.univ : Finset (Fin n)).card → Fin n) : BipartiteAdj n :=
  halfGraphOfPerms (permFromSorted fR) ((permFromSorted fC).trans Fin.revPerm)

private lemma reconstructHalfGraph_eq {n : ℕ} (π_R π_C : Equiv.Perm (Fin n)) :
    reconstructHalfGraph
        (targetRowFun π_R 0 (Finset.univ : Finset (Fin n)).card (by simp))
        (targetRowFun (π_C.trans Fin.revPerm) 0 (Finset.univ : Finset (Fin n)).card (by simp)) =
      halfGraphOfPerms π_R π_C := by
  dsimp only [reconstructHalfGraph]
  rw [permFromSorted_targetRowFun π_R, permFromSorted_targetRowFun (π_C.trans Fin.revPerm)]
  have hrev : ((π_C.trans Fin.revPerm).trans Fin.revPerm) = π_C := by
    ext j; simp [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]
  rw [hrev]

/-- Zero-error expected-time quantum QuickSort algorithm learning an unknown bipartite adjacency
matrix in $\mathcal{H}_n$ by running `quantumQuickSortRows` on $M$ and $M^{\mathsf{T}}$. -/
noncomputable def quantumHalfGraphAlg (n : ℕ) [NeZero n] :
    AdaptiveQuantumAlg (Fin n × Fin n) (BipartiteAdj n) :=
  (quantumQuickSortRows n n Finset.univ Finset.univ).bind fun fR ↦
    ((quantumQuickSortRows n n Finset.univ Finset.univ).comap Prod.swap).map fun fC ↦
      reconstructHalfGraph fR fC

/-- Zero-error finitely-seeded classical QuickSort algorithm learning an unknown bipartite
adjacency matrix in $\mathcal{H}_n$. -/
noncomputable def classicalHalfGraphSeeded (n : ℕ) [NeZero n] :
    FinitelySeededRandTree (Fin n × Fin n) (BipartiteAdj n) :=
  (classicalQuickSortRowsSeeded n n Finset.univ Finset.univ).bind fun fR ↦
    ((classicalQuickSortRowsSeeded n n Finset.univ Finset.univ).comap Prod.swap).map fun fC ↦
      reconstructHalfGraph fR fC

/-- Canonical `QueryComplexity.RandDTree` for zero-error learning of $\mathcal{H}_n$ via classical
row/column QuickSort. -/
noncomputable def classicalHalfGraphAlg (n : ℕ) [NeZero n] :
    QueryComplexity.RandDTree (Fin n × Fin n) Bool (BipartiteAdj n) :=
  (classicalHalfGraphSeeded n).toRandDTree

/-- Correctness and expected-query bounds for `quantumHalfGraphAlg` and `classicalHalfGraphAlg`
across all $M \in \mathcal{H}_n$. -/
theorem halfGraphAlgs_spec (n : ℕ) [NeZero n] {M : BipartiteAdj n} (hM : M ∈ halfGraphFamily n) :
    (quantumHalfGraphAlg n).prob M {M} = 1 ∧
    (quantumHalfGraphAlg n).expectedQueries M ≤
      4 * (6410 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 2 * (6410 : ℝ) * (n : ℝ) ∧
    (∀ T ∈ (classicalHalfGraphAlg n).dist.support, T.eval M = M) ∧
    (classicalHalfGraphAlg n).expectedCost M ≤
      4 * (53 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2 * (400 : ℝ) * (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos n)
  rcases mem_halfGraphFamily_iff.mp hM with ⟨π_R, π_C, rfl⟩
  have hQ1 := quantumQuickSortRows_spec n (subproblemSpec_univ π_R π_C) (by simp)
  have hQ2 := quantumQuickSortRows_spec n
    (subproblemSpec_univ (π_C.trans Fin.revPerm) (π_R.trans Fin.revPerm)) (by simp)
  have hC1 := classicalQuickSortRowsSeeded_spec n (subproblemSpec_univ π_R π_C) (by simp)
  have hC2 := classicalQuickSortRowsSeeded_spec n
    (subproblemSpec_univ (π_C.trans Fin.revPerm) (π_R.trans Fin.revPerm)) (by simp)
  let fC₀ := targetRowFun (π_C.trans Fin.revPerm) 0 (Finset.univ : Finset (Fin n)).card (by simp)
  have hrec := reconstructHalfGraph_eq π_R π_C
  have hQ2_prob : (((quantumQuickSortRows n n Finset.univ Finset.univ).comap Prod.swap).prob
      (halfGraphOfPerms π_R π_C) {fC₀}) = 1 := by
    rw [AdaptiveQuantumAlg.prob_comap, halfGraphOfPerms_comp_swap]; exact hQ2.1
  have hC2_eval : ∀ ω :
      ((classicalQuickSortRowsSeeded n n Finset.univ Finset.univ).comap Prod.swap).Seed,
      (((classicalQuickSortRowsSeeded n n Finset.univ Finset.univ).comap Prod.swap).tree ω).eval
        (halfGraphOfPerms π_R π_C) = fC₀ := fun ω ↦ by
    rw [FinitelySeededRandTree.eval_comap, halfGraphOfPerms_comp_swap]; exact hC2.1 ω
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [quantumHalfGraphAlg]
    rw [AdaptiveQuantumAlg.prob_bind_of_det _ _ hQ1.1, AdaptiveQuantumAlg.prob_map]
    refine le_antisymm (AdaptiveQuantumAlg.prob_le_one _ _ _)
      (hQ2_prob.symm.trans_le (AdaptiveQuantumAlg.prob_mono _ _ fun fC hfC ↦ ?_))
    rw [Set.mem_singleton_iff] at hfC; subst hfC; exact Set.mem_singleton_iff.mpr hrec
  · dsimp only [quantumHalfGraphAlg]
    rw [AdaptiveQuantumAlg.expectedQueries_bind_of_det _ _ hQ1.1,
      AdaptiveQuantumAlg.expectedQueries_map, AdaptiveQuantumAlg.expectedQueries_comap,
      halfGraphOfPerms_comp_swap]
    have h12 : (quantumQuickSortRows n n Finset.univ Finset.univ).expectedQueries
          (halfGraphOfPerms π_R π_C) +
        (quantumQuickSortRows n n Finset.univ Finset.univ).expectedQueries
          (halfGraphOfPerms (π_C.trans Fin.revPerm) (π_R.trans Fin.revPerm)) ≤
        qBound n + qBound n := by
      simpa [Finset.card_univ] using add_le_add hQ1.2 hQ2.2
    dsimp only [qBound] at h12; rw [max_eq_left hn1] at h12; linarith
  · intro T hT
    obtain ⟨ω, rfl⟩ := (FinitelySeededRandTree.mem_support_toRandDTree _).mp hT
    exact allEval_congr rfl (allEval_bind_eq hC1.1 fun ω₂ ↦
      (allEval_map _ _ hC2_eval ω₂).trans hrec) ω
  · dsimp only [classicalHalfGraphAlg, classicalHalfGraphSeeded]
    rw [FinitelySeededRandTree.expectedCost_toRandDTree, expectedCost_bind_det _ _ hC1.1,
      FinitelySeededRandTree.expectedCost_map, FinitelySeededRandTree.expectedCost_comap,
      halfGraphOfPerms_comp_swap]
    have h12 : (classicalQuickSortRowsSeeded n n Finset.univ Finset.univ).expectedCost
          (halfGraphOfPerms π_R π_C) +
        (classicalQuickSortRowsSeeded n n Finset.univ Finset.univ).expectedCost
          (halfGraphOfPerms (π_C.trans Fin.revPerm) (π_R.trans Fin.revPerm)) ≤
        cBound n + cBound n := by
      simpa [Finset.card_univ] using add_le_add hC1.2 hC2.2
    dsimp only [cBound] at h12; rw [max_eq_left hn1] at h12; linarith

private noncomputable def coerceHalfGraph {n : ℕ} (dflt : halfGraphFamily n)
    (M : BipartiteAdj n) : halfGraphFamily n := by
  classical
  exact if h : M ∈ halfGraphFamily n then ⟨M, h⟩ else dflt

private lemma coerceHalfGraph_mem {n : ℕ} (dflt : halfGraphFamily n)
    (M : halfGraphFamily n) : coerceHalfGraph dflt M.1 = M := by
  classical
  exact dite_eq_left_of_eq_true (eq_true M.2)

/-- Randomized $O(n \log_2^2 n)$ and tight quantum $\Theta(n \log_2 n)$ edge-query complexities
for learning the general half-graph family $\mathcal{H}_n$. -/
theorem thm_general_half_graphs :
    (∀ (n : ℕ) [NeZero n],
      ∃ (Q : AdaptiveQuantumAlg (Fin n × Fin n) (BipartiteAdj n))
        (R : QueryComplexity.RandDTree (Fin n × Fin n) Bool (BipartiteAdj n)),
        (∀ M ∈ halfGraphFamily n,
          Q.prob M {M} = 1 ∧
          Q.expectedQueries M ≤
            4 * (6410 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 2 * (6410 : ℝ) * (n : ℝ)) ∧
        (∀ M ∈ halfGraphFamily n,
          (∀ T ∈ R.dist.support, T.eval M = M) ∧
          R.expectedCost M ≤
            4 * (53 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2 * (400 : ℝ) * (n : ℝ))) ∧
    ((fun n : ℕ ↦ (randGraphComplexity (halfGraphFamily n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2)) ∧
    ((fun n : ℕ ↦ (quantumGraphComplexity (halfGraphFamily n) : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_eq : ∀ n : ℕ, Real.log (n : ℝ) = Real.log 2 * Real.logb 2 (n : ℝ) := fun n ↦ by
    rw [Real.logb, mul_div_cancel₀ _ hlog2_pos.ne']
  have hlogb_ge1 : ∀ {n : ℕ}, 4 ≤ n → (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := fun {n} hn ↦
    (Real.le_logb_iff_rpow_le (by norm_num) (by positivity)).mpr
      (by exact_mod_cast (by omega : 2 ≤ n))
  have hrand_O : (fun n : ℕ ↦ (randGraphComplexity (halfGraphFamily n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3 * (4 * 53 * (Real.log 2) ^ 2 + 2400), Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
    have _ : NeZero n := ⟨by omega⟩
    have _ : Nonempty (halfGraphFamily n) := (halfGraphFamily_nonempty n).to_subtype
    let dflt := Classical.arbitrary (halfGraphFamily n)
    let Eq_c : ℝ := 4 * (53 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 + 2 * (400 : ℝ) * (n : ℝ)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    let R_sub := ((classicalHalfGraphSeeded n).map (coerceHalfGraph dflt)).toRandDTree
    have hrand_nat : randGraphComplexity (halfGraphFamily n) ≤ ⌊3 * Eq_c⌋₊ := by
      rw [randGraphComplexity_def]
      refine randComplexity_le_of_expected (A_tree := R_sub) (by positivity) (fun M ↦ ?_)
        (fun M ↦ ?_)
      · intro T hT
        obtain ⟨ω, rfl⟩ := (FinitelySeededRandTree.mem_support_toRandDTree _).mp hT
        have hmem : (classicalHalfGraphSeeded n).tree ω ∈ (classicalHalfGraphAlg n).dist.support :=
          (FinitelySeededRandTree.mem_support_toRandDTree _).mpr ⟨ω, rfl⟩
        rw [FinitelySeededRandTree.eval_map, (halfGraphAlgs_spec n M.2).2.2.1 _ hmem,
          coerceHalfGraph_mem]; rfl
      · dsimp only [R_sub]
        rw [FinitelySeededRandTree.expectedCost_toRandDTree,
          FinitelySeededRandTree.expectedCost_map,
          ← FinitelySeededRandTree.expectedCost_toRandDTree]
        simpa [classicalHalfGraphAlg, Eq_c] using (halfGraphAlgs_spec n M.2).2.2.2
    have hcast_le : (randGraphComplexity (halfGraphFamily n) : ℝ) ≤ 3 * Eq_c :=
      (Nat.cast_le.mpr hrand_nat).trans (Nat.floor_le (by positivity))
    have h1_le_logb2 : (1 : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith [hlogb_ge1 hn]
    have hterm1 : 4 * (53 : ℝ) * (n : ℝ) * (Real.log (n : ℝ)) ^ 2 =
        4 * 53 * (Real.log 2) ^ 2 * ((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) := by
      rw [hlog_eq n]; ring
    have hterm2 : 2 * (400 : ℝ) * (n : ℝ) ≤ 2400 * ((n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
    dsimp only [Eq_c] at hcast_le; linarith
  have hquant_O : (fun n : ℕ ↦ (quantumGraphComplexity (halfGraphFamily n) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.logb 2 (n : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨3 * (4 * 6410 * Real.log 2 + 2 * 6410), Filter.eventually_atTop.mpr ⟨4, fun n hn ↦ ?_⟩⟩
    have _ : NeZero n := ⟨by omega⟩
    have _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
    have _ : Nonempty (halfGraphFamily n) := (halfGraphFamily_nonempty n).to_subtype
    let dflt := Classical.arbitrary (halfGraphFamily n)
    let Eq_q : ℝ := 4 * (6410 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 2 * (6410 : ℝ) * (n : ℝ)
    have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    let Q_sub := (quantumHalfGraphAlg n).map (coerceHalfGraph dflt)
    have hquant_nat : quantumGraphComplexity (halfGraphFamily n) ≤ ⌊3 * Eq_q⌋₊ := by
      rw [quantumGraphComplexity_def]
      refine quantumComplexity_le_of_expected Q_sub (by positivity) (fun M ↦ ?_) (fun M ↦ ?_)
      · dsimp only [Q_sub]; rw [AdaptiveQuantumAlg.prob_map]
        refine le_antisymm (AdaptiveQuantumAlg.prob_le_one _ _ _)
          ((halfGraphAlgs_spec n M.2).1.symm.trans_le
            (AdaptiveQuantumAlg.prob_mono _ _ fun x hx ↦ ?_))
        rw [Set.mem_singleton_iff] at hx; subst hx
        exact Set.mem_singleton_iff.mpr (coerceHalfGraph_mem _ _)
      · dsimp only [Q_sub]; rw [AdaptiveQuantumAlg.expectedQueries_map]
        simpa [Eq_q] using (halfGraphAlgs_spec n M.2).2.1
    have hcast_le : (quantumGraphComplexity (halfGraphFamily n) : ℝ) ≤ 3 * Eq_q :=
      (Nat.cast_le.mpr hquant_nat).trans (Nat.floor_le (by positivity))
    have hterm1 : 4 * (6410 : ℝ) * (n : ℝ) * Real.log (n : ℝ) =
        4 * 6410 * Real.log 2 * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by rw [hlog_eq n]; ring
    have hterm2 : 2 * (6410 : ℝ) * (n : ℝ) ≤ 2 * 6410 * ((n : ℝ) * Real.logb 2 (n : ℝ)) := by
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; nlinarith [hlogb_ge1 hn]
    have hprod_nonneg : 0 ≤ (n : ℝ) * Real.logb 2 (n : ℝ) :=
      mul_nonneg (Nat.cast_nonneg n) (by linarith [hlogb_ge1 hn])
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hprod_nonneg]
    dsimp only [Eq_q] at hcast_le; linarith
  exact ⟨fun n _ ↦ ⟨quantumHalfGraphAlg n, classicalHalfGraphAlg n,
      fun _ hM ↦ ⟨(halfGraphAlgs_spec n hM).1, (halfGraphAlgs_spec n hM).2.1⟩,
      fun _ hM ↦ ⟨(halfGraphAlgs_spec n hM).2.2.1, (halfGraphAlgs_spec n hM).2.2.2⟩⟩,
    hrand_O, hquant_O.antisymm lem_quantum_lower_half_graphs⟩

/-- Concrete $n = 4$ non-vacuity and quantitative bound check for learning $\mathcal{H}_4$: the
comparison-sorting embedding holds, `halfGraphAlgs_spec` applies to `modelHalfGraphAdj 4`, and the
explicit $\Omega(n \log_2 n)$ lower bounds hold at $n = 4$. -/
theorem halfGraph_nonvacuity_n4 :
    modelHalfGraphAdj 4 ∈ halfGraphFamily 4 ∧
    (quantumHalfGraphAlg 4).prob (modelHalfGraphAdj 4) {modelHalfGraphAdj 4} = 1 ∧
    (∀ T ∈ (classicalHalfGraphAlg 4).dist.support, T.eval (modelHalfGraphAdj 4) =
      modelHalfGraphAdj 4) ∧
    (4 : ℝ) * Real.logb 2 4 ≤ (detGraphComplexity (halfGraphFamily 4) : ℝ) ∧
    (((1 - 2 * Real.sqrt (1 / 3 * (1 - 1 / 3))) / 64) * Real.log 2) * ((4 : ℝ) * Real.logb 2 4) ≤
      (quantumGraphComplexity (halfGraphFamily 4) : ℝ) := by
  have hmem := modelHalfGraphAdj_mem_halfGraphFamily 4
  have hspec := halfGraphAlgs_spec 4 hmem
  exact ⟨hmem, hspec.1, hspec.2.2.1, (halfGraph_det_rand_log_lower_bound (by norm_num)).1,
    quantumGraphComplexity_halfGraphFamily_logb_lower (by norm_num)⟩

end Papers.arxiv_2507_03151

end
