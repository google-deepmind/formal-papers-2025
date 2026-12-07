module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Ohad Elishco, Ryan
   Gabrys, Anina Gruica, Itzhak Tamo, Eitan Yaakobi, "Making It to First: The Random Access
   Problem in DNA Storage", arXiv:2501.12274, https://arxiv.org/abs/2501.12274, DOI:
   https://doi.org/10.1109/tit.2026.3699871. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2501_12274.Defs
public import Papers.arxiv_2501_12274.GkConstruction

import PaperLib.Combinatorics.LabeledTree.Cayley
import PaperLib.Probability.CoveringHittingTimes.MeanHitting
import PaperLib.Probability.CoveringHittingTimes.MonotoneFamily
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2501_12274.HittingFormula
import Papers.arxiv_2501_12274.RecoveryGraph

/-!
# General-`k` Tree Decomposition and Series Bound for `G_k(x, y)`

Formalizes the closed-form asymptotic bound expression (`generalStrandBound`), the negated-binomial
and Case (i)/(ii) series identities, and the finite-`(x, y)` tree-decomposition upper bound on
`TmaxMatrix (gkRepMatrix β exps y)` from the first half of Section 4.2.3
(Theorem 3, `main.tex:1005-1023`) of Boruchovsky et al.,
"Making It to First: The Random Access Problem in DNA Storage" (`arXiv:2501.12274v2`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_12274.caseIExp`, `Papers.arxiv_2501_12274.caseIIU`,
  `Papers.arxiv_2501_12274.caseIIExp`, `Papers.arxiv_2501_12274.generalStrandBound`:
  closed-form Theorem 3 expressions.
* `Papers.arxiv_2501_12274.tsum_choose_add_pow`,
  `Papers.arxiv_2501_12274.tsum_caseIExp_eq`, `Papers.arxiv_2501_12274.tsum_caseIIExp_eq`:
  negated-binomial and Case (i)/(ii) infinite series identities.
* `Papers.arxiv_2501_12274.toReal_tauExpMatrix_gkRep_le_generalStrandBound_add`,
  `Papers.arxiv_2501_12274.toReal_TmaxMatrix_gkRep_le_generalStrandBound_add`: finite-`(x, y)`
  tree-decomposition upper bounds including the explicit `M ≥ l + 1` geometric excess tail.
-/

public section

namespace Papers.arxiv_2501_12274

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Closed-form Theorem 3 expressions -/

/-- Closed-form Case (i) contribution `(1 - (k - 1) * p - P)^2 / ((k - 1) * p + P)` to the
general-`k` strand expectation bound. -/
noncomputable def caseIExp (k : ℕ) (p P : ℝ) : ℝ :=
  (1 - (k - 1 : ℝ) * p - P) ^ 2 / ((k - 1 : ℝ) * p + P)

/-- Definitional expansion of `caseIExp`. -/
theorem caseIExp_def (k : ℕ) (p P : ℝ) :
    caseIExp k p P = (1 - (k - 1 : ℝ) * p - P) ^ 2 / ((k - 1 : ℝ) * p + P) := by rfl

/-- Off-tree probability `u_l = (k - l - 1).choose 2 * p + (k - l - 1) * P` for Case (ii) when
vertex `i` lies in a tree of `l + 1` vertices. -/
noncomputable def caseIIU (k l : ℕ) (p P : ℝ) : ℝ :=
  ((k - l - 1).choose 2 : ℝ) * p + (k - l - 1 : ℝ) * P

/-- Definitional expansion of `caseIIU`. -/
theorem caseIIU_def (k l : ℕ) (p P : ℝ) :
    caseIIU k l p P = ((k - l - 1).choose 2 : ℝ) * p + (k - l - 1 : ℝ) * P := by rfl

/-- Closed-form Case (ii) contribution to the general-`k` strand expectation bound, splitting
`l = 1` from `2 ≤ l < k`. -/
noncomputable def caseIIExp (k : ℕ) (p P : ℝ) : ℝ :=
  let v := caseIIU k 1 p P
  (k - 1 : ℝ) * p * (v * (2 - v) / (1 - v) ^ 2) +
    ∑ l ∈ Finset.Ico 2 k,
      ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) * p ^ l /
        (1 - caseIIU k l p P) ^ (l + 1)

/-- Definitional expansion of `caseIIExp`. -/
theorem caseIIExp_def (k : ℕ) (p P : ℝ) :
    caseIIExp k p P =
      let v := caseIIU k 1 p P
      (k - 1 : ℝ) * p * (v * (2 - v) / (1 - v) ^ 2) +
        ∑ l ∈ Finset.Ico 2 k,
          ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) * p ^ l /
            (1 - caseIIU k l p P) ^ (l + 1) := by rfl

/-- Closed-form Theorem 3 upper bound on the asymptotic random-access expectation for `k`
strands. -/
noncomputable def generalStrandBound (k : ℕ) (p P : ℝ) : ℝ :=
  1 + (1 - P) + caseIExp k p P + caseIIExp k p P

/-- Definitional expansion of `generalStrandBound`. -/
theorem generalStrandBound_def (k : ℕ) (p P : ℝ) :
    generalStrandBound k p P = 1 + (1 - P) + caseIExp k p P + caseIIExp k p P := by rfl

/-- For `l < k`, the real subtraction `(k - l - 1 : ℝ)` in `caseIIU` coincides with the natural
subtraction `((k - l - 1 : ℕ) : ℝ)`. -/
theorem caseIIU_eq_natCast {k l : ℕ} (hl : l < k) (p P : ℝ) :
    caseIIU k l p P = ((k - l - 1).choose 2 : ℝ) * p + ((k - l - 1 : ℕ) : ℝ) * P := by
  rw [caseIIU_def, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]

private lemma caseI_denom_pos {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    (k : ℝ)⁻¹ ≤ (k - 1 : ℝ) * p + P := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hch : (k.choose 2 : ℝ) ≤ (k : ℝ) * (k - 1 : ℝ) := by
    have hnat : k.choose 2 ≤ k * (k - 1) := by
      rw [Nat.choose_two_right]; exact Nat.div_le_self _ 2
    have hcast : ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) * (k - 1 : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
    exact hcast ▸ Nat.cast_le.mpr hnat
  have hmul : 1 ≤ ((k - 1 : ℝ) * p + P) * (k : ℝ) := by
    calc (1 : ℝ) = (k : ℝ) * P + (k.choose 2 : ℝ) * p := hsum.symm
      _ ≤ (k : ℝ) * P + ((k : ℝ) * (k - 1 : ℝ)) * p := by gcongr
      _ = ((k - 1 : ℝ) * p + P) * (k : ℝ) := by ring
  exact (inv_le_iff_one_le_mul₀ hk_pos).mpr hmul

private lemma caseI_denom_le_one {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    (k - 1 : ℝ) * p + P ≤ 1 := by
  have h1k : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hch : (k - 1 : ℝ) ≤ (k.choose 2 : ℝ) := by
    have hnat : k - 1 ≤ k.choose 2 := by
      rw [Nat.choose_two_right]
      have hk2 : 2 * (k - 1) ≤ k * (k - 1) := Nat.mul_le_mul_right _ hk
      omega
    have hcast : ((k - 1 : ℕ) : ℝ) = (k - 1 : ℝ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact hcast ▸ Nat.cast_le.mpr hnat
  calc (k - 1 : ℝ) * p + P
      ≤ (k.choose 2 : ℝ) * p + (k : ℝ) * P :=
        add_le_add (mul_le_mul_of_nonneg_right hch hp) (le_mul_of_one_le_left hP h1k)
    _ = 1 := by linarith

/-- Nonnegativity of `caseIIU k l p P` when `l < k` and `0 ≤ p, 0 ≤ P`. -/
theorem caseIIU_nonneg {k l : ℕ} (hl : l < k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) :
    0 ≤ caseIIU k l p P := by
  rw [caseIIU_eq_natCast hl]; positivity

/-- Lower bound `1 / k ≤ 1 - caseIIU k l p P` for `1 ≤ l < k` on the probability simplex
`k * P + (k.choose 2) * p = 1`. -/
theorem inv_le_one_sub_caseIIU {k l : ℕ} (hk : 2 ≤ k) (hl1 : 1 ≤ l) (hlk : l < k)
    {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    (k : ℝ)⁻¹ ≤ 1 - caseIIU k l p P := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hmono : caseIIU k l p P ≤ caseIIU k 1 p P := by
    rw [caseIIU_eq_natCast hlk, caseIIU_eq_natCast (by omega : 1 < k)]
    have hch := Nat.choose_le_choose 2 (by omega : k - l - 1 ≤ k - 1 - 1)
    gcongr
  have h1 : (k : ℝ)⁻¹ ≤ 1 - caseIIU k 1 p P := by
    rw [caseIIU_eq_natCast (by omega : 1 < k)]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 2 := ⟨k - 2, by omega⟩
    rw [show m + 2 - 1 - 1 = m by omega]
    have hch_eq : (m + 2).choose 2 = m.choose 2 + (2 * m + 1) := by
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_succ_succ m 1,
        Nat.choose_one_right, Nat.choose_one_right]
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd]; omega
    have hdiff : 1 - ((m.choose 2 : ℝ) * p + (m : ℝ) * P) =
        ((2 * m + 1 : ℕ) : ℝ) * p + 2 * P := by
      have hcast_ch : ((m + 2).choose 2 : ℝ) = (m.choose 2 : ℝ) + ((2 * m + 1 : ℕ) : ℝ) := by
        exact_mod_cast hch_eq
      have hcast_k : ((m + 2 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      rw [hcast_ch, hcast_k] at hsum; linarith
    rw [hdiff, inv_le_iff_one_le_mul₀ hk_pos]
    have hnat_mul : (m + 2).choose 2 ≤ (m + 2) * (2 * m + 1) := by
      rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega]
      exact Nat.div_le_of_le_mul (by nlinarith)
    have hcast_mul : ((m + 2).choose 2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat_mul
    have hk2 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * 2 := by
      have : (0 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by positivity
      linarith
    calc (1 : ℝ) = ((m + 2 : ℕ) : ℝ) * P + ((m + 2).choose 2 : ℝ) * p := hsum.symm
      _ ≤ ((m + 2 : ℕ) : ℝ) * 2 * P + ((m + 2 : ℕ) : ℝ) * ((2 * m + 1 : ℕ) : ℝ) * p := by
          gcongr
      _ = (((2 * m + 1 : ℕ) : ℝ) * p + 2 * P) * ((m + 2 : ℕ) : ℝ) := by ring
  linarith

/-- Strict upper bound `caseIIU k l p P < 1` for `1 ≤ l < k` on the probability simplex. -/
theorem caseIIU_lt_one {k l : ℕ} (hk : 2 ≤ k) (hl1 : 1 ≤ l) (hlk : l < k)
    {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    caseIIU k l p P < 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hle := inv_le_one_sub_caseIIU hk hl1 hlk hp hP hsum
  linarith

/-! ### Negated-binomial and Case (i)/(ii) series identities -/

/-- Negated-binomial infinite series identity: for `0 ≤ u < 1` and every `l : ℕ`,
`∑' m : ℕ, ((m + l).choose l : ℝ) * u ^ m = (1 - u)⁻¹ ^ (l + 1)`. -/
theorem tsum_choose_add_pow {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) (l : ℕ) :
    HasSum (fun m : ℕ ↦ ((m + l).choose l : ℝ) * u ^ m) ((1 - u)⁻¹ ^ (l + 1)) := by
  induction l with
  | zero => simpa using hasSum_geometric_of_lt_one hu0 hu1
  | succ l ih =>
    let f : ℕ → ℝ := fun m ↦ ((m + l).choose l : ℝ) * u ^ m
    let g : ℕ → ℝ := fun m ↦ u ^ m
    have hg : HasSum g (1 - u)⁻¹ := hasSum_geometric_of_lt_one hu0 hu1
    have hf_norm : Summable fun m ↦ ‖f m‖ := by
      have hnn : ∀ m, ‖f m‖ = f m := fun m ↦ Real.norm_of_nonneg (by dsimp [f]; positivity)
      simpa [hnn] using ih.summable
    have hg_norm : Summable fun m ↦ ‖g m‖ := by
      have hnn : ∀ m, ‖g m‖ = g m := fun m ↦ Real.norm_of_nonneg (by dsimp [g]; positivity)
      simpa [hnn] using hg.summable
    have hprod := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [ih.tsum_eq, hg.tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun m ↦ ?_
    symm
    calc (∑ a ∈ Finset.range (m + 1), f a * g (m - a))
        = ∑ a ∈ Finset.range (m + 1), ((a + l).choose l : ℝ) * u ^ m := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have ham : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          dsimp [f, g]; rw [mul_assoc, ← pow_add, Nat.add_sub_of_le ham]
      _ = (∑ a ∈ Finset.range (m + 1), ((a + l).choose l : ℝ)) * u ^ m := by rw [Finset.sum_mul]
      _ = ((m + (l + 1)).choose (l + 1) : ℝ) * u ^ m := by
          rw [← Nat.cast_sum, Nat.sum_range_add_choose m l, Nat.add_assoc]

/-- `HasSum` form of the Case (i) geometric tail series. -/
theorem hasSum_caseIExp {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    HasSum (fun r : ℕ ↦ if 2 ≤ r then (1 - (k - 1 : ℝ) * p - P) ^ r else 0)
      (caseIExp k p P) := by
  let q : ℝ := 1 - (k - 1 : ℝ) * p - P
  have hdenom_pos : 0 < (k - 1 : ℝ) * p + P :=
    lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) (caseI_denom_pos hk hp hsum)
  have hq0 : 0 ≤ q := by have := caseI_denom_le_one hk hp hP hsum; dsimp [q]; linarith
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hshift : HasSum (fun m : ℕ ↦ q ^ (m + 2)) (caseIExp k p P) := by
    have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (q ^ 2)
    have hval : q ^ 2 * (1 - q)⁻¹ = caseIExp k p P := by
      rw [caseIExp_def, show 1 - q = (k - 1 : ℝ) * p + P by dsimp [q]; ring, div_eq_mul_inv]
    rw [hval] at hgeom
    exact hgeom.congr_fun fun m ↦ by rw [pow_add, mul_comm (q ^ m) (q ^ 2)]
  simpa [Finset.sum_range_succ] using
    hshift.sum_range_add (k := 2) (f := fun r : ℕ ↦ if 2 ≤ r then q ^ r else 0)

/-- `tsum` form of the Case (i) geometric tail series (`tsum_caseIExp_eq`). -/
theorem tsum_caseIExp_eq {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    ∑' r : ℕ, (if 2 ≤ r then (1 - (k - 1 : ℝ) * p - P) ^ r else 0) = caseIExp k p P :=
  (hasSum_caseIExp hk hp hP hsum).tsum_eq

private lemma hasSum_caseII_l1 {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    HasSum (fun r : ℕ ↦ if 2 ≤ r then (r : ℝ) * v ^ (r - 1) else 0)
      (v * (2 - v) / (1 - v) ^ 2) := by
  have hbase := tsum_choose_add_pow hv0 hv1 1
  have hshift1 : HasSum (fun m : ℕ ↦ ((m + 2 : ℕ) : ℝ) * v ^ (m + 1))
      ((1 - v)⁻¹ ^ 2 - 1) := by
    have h := (hasSum_nat_add_iff' 1 (f := fun m : ℕ ↦ ((m + 1).choose 1 : ℝ) * v ^ m)
      (g := (1 - v)⁻¹ ^ 2)).mpr hbase
    have h' : HasSum (fun m : ℕ ↦ ((m + 1 + 1).choose 1 : ℝ) * v ^ (m + 1))
        ((1 - v)⁻¹ ^ 2 - 1) := by simpa [Finset.sum_range_one] using h
    refine h'.congr_fun fun m ↦ ?_
    rw [Nat.choose_one_right]
  have hval : (1 - v)⁻¹ ^ 2 - 1 = v * (2 - v) / (1 - v) ^ 2 := by
    field_simp [sub_ne_zero.mpr hv1.ne']; ring
  rw [hval] at hshift1
  simpa [Finset.sum_range_succ] using
    hshift1.sum_range_add (k := 2) (f := fun r : ℕ ↦ if 2 ≤ r then (r : ℝ) * v ^ (r - 1) else 0)

private lemma hasSum_caseII_ge2 {k l : ℕ} (hk : 2 ≤ k) (hl2 : 2 ≤ l) (hlk : l < k)
    {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    HasSum
      (fun r : ℕ ↦ if 2 ≤ r then
        ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) *
          (r.choose l : ℝ) * p ^ l * (caseIIU k l p P) ^ (r - l)
      else 0)
      (((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) * p ^ l /
        (1 - caseIIU k l p P) ^ (l + 1)) := by
  let u := caseIIU k l p P
  have hu0 : 0 ≤ u := caseIIU_nonneg hlk hp hP
  have hu1 : u < 1 := caseIIU_lt_one hk (by omega) hlk hp hP hsum
  let c : ℝ := ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) * p ^ l
  have hbase := (tsum_choose_add_pow hu0 hu1 l).mul_left c
  rw [show c * (1 - u)⁻¹ ^ (l + 1) = c / (1 - u) ^ (l + 1) by rw [inv_pow, div_eq_mul_inv]] at hbase
  let f : ℕ → ℝ := fun r ↦ if 2 ≤ r then c * (r.choose l : ℝ) * u ^ (r - l) else 0
  have hshift : HasSum (fun m : ℕ ↦ f (m + l)) (c / (1 - u) ^ (l + 1)) := by
    refine hbase.congr_fun fun m ↦ ?_
    dsimp [f]; rw [ite_eq_left_iff.mpr (fun h ↦ (h (by omega)).elim), Nat.add_sub_cancel]; ring
  have hzero : ∑ r ∈ Finset.range l, f r = 0 := Finset.sum_eq_zero fun r hr ↦ by
    dsimp [f]; split_ifs with hr2
    · rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]; simp
    · rfl
  have hres := hshift.sum_range_add (k := l) (f := f)
  rw [hzero, zero_add] at hres
  refine hres.congr_fun fun r ↦ ?_
  dsimp [f, c]; split_ifs <;> ring

/-- `HasSum` form of the Case (ii) series identity (`main.tex:1042`). -/
theorem hasSum_caseIIExp {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    HasSum
      (fun r : ℕ ↦ if 2 ≤ r then
        ∑ l ∈ Finset.Ico 1 k,
          ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) *
            (r.choose l : ℝ) * p ^ l * (caseIIU k l p P) ^ (r - l)
      else 0)
      (caseIIExp k p P) := by
  let term : ℕ → ℕ → ℝ := fun l r ↦
    if 2 ≤ r then
      ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) *
        (r.choose l : ℝ) * p ^ l * (caseIIU k l p P) ^ (r - l)
    else 0
  have hl1 : HasSum (term 1)
      ((k - 1 : ℝ) * p * (caseIIU k 1 p P * (2 - caseIIU k 1 p P) /
        (1 - caseIIU k 1 p P) ^ 2)) := by
    have hv0 : 0 ≤ caseIIU k 1 p P := caseIIU_nonneg (by omega : 1 < k) hp hP
    have hv1 : caseIIU k 1 p P < 1 := caseIIU_lt_one hk le_rfl (by omega) hp hP hsum
    refine ((hasSum_caseII_l1 hv0 hv1).mul_left ((k - 1 : ℝ) * p)).congr_fun fun r ↦ ?_
    dsimp [term]
    split_ifs with hr2
    · rw [Nat.choose_one_right, Nat.choose_one_right, Nat.cast_sub (by omega), Nat.cast_one]
      simp [pow_one]; ring
    · rw [mul_zero]
  have hge2 : HasSum (fun r : ℕ ↦ ∑ l ∈ Finset.Ico 2 k, term l r)
      (∑ l ∈ Finset.Ico 2 k,
        ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) * p ^ l /
          (1 - caseIIU k l p P) ^ (l + 1)) := by
    refine hasSum_sum fun l hl ↦ ?_
    rw [Finset.mem_Ico] at hl
    exact hasSum_caseII_ge2 hk hl.1 hl.2 hp hP hsum
  have htot := hl1.add hge2
  rw [← caseIIExp_def] at htot
  refine htot.congr_fun fun r ↦ ?_
  have hsplit : Finset.Ico 1 k = insert 1 (Finset.Ico 2 k) := by
    ext l; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
  split_ifs with hr2
  · rw [hsplit, Finset.sum_insert (by simp)]; dsimp [term]; simp [hr2]
  · simp [term, hr2]

/-- `tsum` form of the Case (ii) series identity (`tsum_caseIIExp_eq`). -/
theorem tsum_caseIIExp_eq {k : ℕ} (hk : 2 ≤ k) {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P)
    (hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1) :
    ∑' r : ℕ, (if 2 ≤ r then
      ∑ l ∈ Finset.Ico 1 k,
        ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) *
          (r.choose l : ℝ) * p ^ l * (caseIIU k l p P) ^ (r - l)
      else 0) = caseIIExp k p P :=
  (hasSum_caseIIExp hk hp hP hsum).tsum_eq

/-! ### Tail probability representation for `tauExpMatrix (gkRepMatrix β exps y) i` -/

private def imgCols {k x y r : ℕ} (ω : Fin r → Fin (k * y + k.choose 2 * x)) :
    Finset (Fin (k * y + k.choose 2 * x)) :=
  Finset.univ.image ω

private lemma mem_imgCols {k x y r : ℕ} (ω : Fin r → Fin (k * y + k.choose 2 * x)) (t : Fin r) :
    ω t ∈ imgCols ω :=
  Finset.mem_image_of_mem _ (Finset.mem_univ t)

private noncomputable def badTuples (k x y r : ℕ) (i : Fin k) :
    Finset (Fin r → Fin (k * y + k.choose 2 * x)) := by
  classical
  exact Finset.univ.filter fun ω ↦ ¬ HasRecoveryCycle (imgCols ω) i

private lemma mem_badTuples {k x y r : ℕ} {i : Fin k}
    {ω : Fin r → Fin (k * y + k.choose 2 * x)} :
    ω ∈ badTuples k x y r i ↔ ¬ HasRecoveryCycle (imgCols ω) i := by
  classical
  simp [badTuples]

private lemma iidUniformMeasure_not_hasRecoveryCycle {k x y : ℕ}
    [NeZero (k * y + k.choose 2 * x)] (i : Fin k) (r : ℕ) :
    MeasureTheory.iidUniformMeasure (Fin (k * y + k.choose 2 * x))
      {ω : ℕ → Fin (k * y + k.choose 2 * x) | ¬ HasRecoveryCycle ((Finset.range r).image ω) i} =
        ((badTuples k x y r i).card : ℝ≥0∞) * ((k * y + k.choose 2 * x : ℕ) : ℝ≥0∞)⁻¹ ^ r := by
  classical
  let N := k * y + k.choose 2 * x
  let I : Finset ℕ := Finset.range r
  let e : Fin r ≃ I :=
    { toFun := fun t ↦ ⟨t.1, Finset.mem_range.mpr t.2⟩
      invFun := fun s ↦ ⟨s.1, Finset.mem_range.mp s.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  let E : Set (I → Fin N) := {f | ¬ HasRecoveryCycle (imgCols fun t : Fin r ↦ f (e t)) i}
  have himg_eq : ∀ ω : ℕ → Fin N,
      (Finset.range r).image ω = imgCols (fun t : Fin r ↦ I.restrict ω (e t)) := by
    intro ω; ext c
    simp only [imgCols, Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and,
      Finset.restrict]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨⟨a, ha⟩, h⟩, fun ⟨t, h⟩ ↦ ⟨t.1, t.2, h⟩⟩
  have hpre : {ω : ℕ → Fin N | ¬ HasRecoveryCycle ((Finset.range r).image ω) i} =
      I.restrict ⁻¹' E := by ext ω; simp [E, himg_eq ω]
  have hmap : MeasureTheory.iidUniformMeasure (Fin N) (I.restrict ⁻¹' E) =
      (Measure.pi fun _ : I ↦ uniformOn (Set.univ : Set (Fin N))) E := by
    rw [MeasureTheory.iidUniformMeasure_def,
      ← Measure.map_apply (Finset.measurable_restrict I) (Set.toFinite E).measurableSet,
      Measure.infinitePiNat_map_restrict (fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin N))) I]
  have hsing : ∀ f : I → Fin N,
      (Measure.pi fun _ : I ↦ uniformOn (Set.univ : Set (Fin N))) ({f} : Set (I → Fin N)) =
        (N : ℝ≥0∞)⁻¹ ^ r := fun f ↦ by
    have hpi : ({f} : Set (I → Fin N)) = Set.univ.pi fun a : I ↦ ({f a} : Set (Fin N)) := by
      ext g; simp [funext_iff]
    rw [hpi, Measure.pi_pi]
    have hterm : ∀ a : I, uniformOn (Set.univ : Set (Fin N)) {f a} = (N : ℝ≥0∞)⁻¹ := fun a ↦ by
      rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_fin, one_div]
    simp [hterm, I]
  let Efin : Finset (I → Fin N) := Finset.univ.filter fun f ↦ f ∈ E
  have hE_eq : E = ⋃ f ∈ Efin, ({f} : Set (I → Fin N)) := by ext f; simp [Efin]
  have hmeas_pi : (Measure.pi fun _ : I ↦ uniformOn (Set.univ : Set (Fin N))) E =
      (Efin.card : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ ^ r := by
    rw [hE_eq, measure_biUnion_finset (fun _ _ _ _ h ↦ Set.disjoint_singleton.mpr h)
      (fun f _ ↦ measurableSet_singleton f)]
    simp [hsing]
  have hcard : Efin.card = (badTuples k x y r i).card := by
    refine Finset.card_bij (fun f _ t ↦ f (e t)) ?_ ?_ ?_
    · intro f hf
      simp only [Efin, Finset.mem_filter, Finset.mem_univ, true_and, E] at hf
      exact mem_badTuples.mpr hf
    · intro f₁ _ f₂ _ h; funext a; simpa using congrFun h (e.symm a)
    · intro ω hω; rw [mem_badTuples] at hω
      refine ⟨fun a ↦ ω (e.symm a), ?_, by ext t; simp⟩
      simp [Efin, E, hω]
  rw [hpre, hmap, hmeas_pi, hcard]

private lemma toReal_tauExpMatrix_eq_tsum_badTuples {F : Type*} [Field F] {k x y : ℕ}
    (hk : 1 ≤ k) (hy : 1 ≤ y) {β : F} (hβ : β ≠ 0) {exps : PairIdx k × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y)) (i : Fin k) :
    let N := k * y + k.choose 2 * x
    (tauExpMatrix (gkRepMatrix β exps y) i).toReal =
      ∑' r : ℕ, ((badTuples k x y r i).card : ℝ) / (N : ℝ) ^ r ∧
    Summable fun r : ℕ ↦ ((badTuples k x y r i).card : ℝ) / (N : ℝ) ^ r := by
  intro N
  have hNpos : 0 < N := by have := Nat.mul_pos hk hy; omega
  have : NeZero N := ⟨hNpos.ne'⟩
  let G := gkRepMatrix β exps y
  have hrank : G.rank = k := rank_gkRepMatrix_of_pos β exps hy
  have hlint : tauExpMatrix G i =
      ∑' r : ℕ, MeasureTheory.iidUniformMeasure (Fin N)
        {ω : ℕ → Fin N | ¬ HasRecoveryCycle ((Finset.range r).image ω) i} := by
    rw [tauExpMatrix_eq_lintegral_familyHittingTime G i,
      MeasureTheory.lintegral_toENNReal_eq_tsum_measure_ge_succ _
        (MeasureTheory.measurable_familyHittingTime _)]
    refine tsum_congr fun r ↦ congrArg (MeasureTheory.iidUniformMeasure (Fin N)) ?_
    ext ω
    simp only [Set.mem_ofPred_eq, MeasureTheory.coe_succ_le_familyHittingTime_iff
      (isUpperSet_recoveryFamilyMatrix G i), MeasureTheory.prefixFinset_def]
    rw [mem_recoveryFamilyMatrix_gkRepMatrix_iff hβ hrc]
    rfl
  have hterm : ∀ r : ℕ,
      (MeasureTheory.iidUniformMeasure (Fin N)
        {ω : ℕ → Fin N | ¬ HasRecoveryCycle ((Finset.range r).image ω) i}).toReal =
          ((badTuples k x y r i).card : ℝ) / (N : ℝ) ^ r := fun r ↦ by
    rw [iidUniformMeasure_not_hasRecoveryCycle i r, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      inv_pow, div_eq_mul_inv]
  have hsum_enn : (∑' r : ℕ, MeasureTheory.iidUniformMeasure (Fin N)
      {ω : ℕ → Fin N | ¬ HasRecoveryCycle ((Finset.range r).image ω) i}) ≠ ⊤ := by
    rw [← hlint]; exact tauExpMatrix_ne_top_of_rank_eq hrank i
  refine ⟨?_, ?_⟩
  · rw [hlint, ENNReal.tsum_toReal_eq (fun r ↦ measure_ne_top _ _)]
    exact tsum_congr hterm
  · simpa [hterm] using ENNReal.summable_toReal hsum_enn

private lemma badTuples_zero_card (k x y : ℕ) (i : Fin k) :
    (badTuples k x y 0 i).card = 1 := by
  have huniq : badTuples k x y 0 i = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro ω
    rw [mem_badTuples]
    have himg : imgCols ω = ∅ := by simp [imgCols]
    rw [himg, hasRecoveryCycle_iff]
    simp only [hasVertexInSubset_iff, hasDoubleEdge_iff]
    rintro (⟨w, _, _, hw⟩ | ⟨u, v, _, _, _, _, _, _, h1, _⟩ | ⟨u, c, _, hc⟩)
    · simp at hw
    · simp at h1
    · have hlen := hc.three_le_length
      cases c with
      | nil => simp at hlen
      | cons hadj _ =>
        rw [colSubsetGraph_adj] at hadj; rcases hadj with ⟨_, _, hmem⟩; simp at hmem
  simp [huniq]

private lemma not_hasRecoveryCycle_singleton_iff {k x y : ℕ} (i : Fin k)
    (c : Fin (k * y + k.choose 2 * x)) :
    ¬ HasRecoveryCycle ({c} : Finset _) i ↔
      ¬ ∃ s : Fin y, gkColEquiv k x y (Sum.inr (i, s)) = c := by
  simp only [hasRecoveryCycle_iff, hasVertexInSubset_iff, hasDoubleEdge_iff]
  constructor
  · rintro hnot ⟨s, rfl⟩
    exact hnot (Or.inl ⟨i, SimpleGraph.Reachable.refl i, s, Finset.mem_singleton_self _⟩)
  · rintro hnot (⟨w, hw, s, hs⟩ | ⟨u, v, _, _, _, r₁, r₂, hne, h1, h2⟩ | ⟨u, c', _, hc'⟩)
    · rw [Finset.mem_singleton] at hs
      have hnoedge : ∀ a b : Fin k, ¬ (colSubsetGraph ({c} : Finset _)).Adj a b := by
        intro a b hadj
        rw [colSubsetGraph_adj] at hadj; rcases hadj with ⟨_, r, hr⟩
        rw [Finset.mem_singleton] at hr
        exact Sum.inr_ne_inl ((gkColEquiv k x y).injective (hs.trans hr.symm))
      have hiw : i = w := by
        obtain ⟨p⟩ := hw
        cases p with
        | nil => rfl
        | cons hadj _ => exact False.elim (hnoedge _ _ hadj)
      exact hnot ⟨s, hiw ▸ hs⟩
    · rw [Finset.mem_singleton] at h1 h2
      exact hne (Prod.mk.inj (Sum.inl.inj ((gkColEquiv k x y).injective (h1.trans h2.symm)))).2
    · have hlen := hc'.three_le_length
      cases c' with
      | nil => simp at hlen
      | @cons _ b₁ _ hadj₁ q₁ =>
        cases q₁ with
        | nil => simp at hlen
        | @cons _ b₂ _ hadj₂ q₂ =>
          have hnodup := hc'.isTrail.edges_nodup
          rw [colSubsetGraph_adj] at hadj₁ hadj₂
          rcases hadj₁ with ⟨hu1, r₁, hr1⟩
          rcases hadj₂ with ⟨h12, r₂, hr2⟩
          rw [Finset.mem_singleton] at hr1 hr2
          have hpair : PairIdx.pair u b₁ hu1 = PairIdx.pair b₁ b₂ h12 :=
            (Prod.mk.inj (Sum.inl.inj ((gkColEquiv k x y).injective (hr1.trans hr2.symm)))).1
          have hs_eq : s(u, b₁) = s(b₁, b₂) := by
            rcases (PairIdx.pair_eq_pair_iff hu1 h12).mp hpair with ⟨ha, _⟩ | ⟨ha, hb⟩
            · exact absurd ha hu1
            · rw [ha, hb, Sym2.eq_swap]
          simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnodup
          exact hnodup.1 (Or.inl hs_eq)

private lemma badTuples_one_card {k x y : ℕ} (i : Fin k) :
    (badTuples k x y 1 i).card = k * y + k.choose 2 * x - y := by
  let N := k * y + k.choose 2 * x
  let hit : Finset (Fin N) := Finset.univ.image fun s : Fin y ↦ gkColEquiv k x y (Sum.inr (i, s))
  have hhit_card : hit.card = y := by
    rw [Finset.card_image_of_injective]
    · exact Fintype.card_fin y
    · intro s₁ s₂ h; exact (Prod.mk.inj (Sum.inr.inj ((gkColEquiv k x y).injective h))).2
  have hbij : (badTuples k x y 1 i).card = (Finset.univ \ hit).card := by
    refine Finset.card_bij (fun ω _ ↦ ω 0) ?_ ?_ ?_
    · intro ω hω
      rw [mem_badTuples] at hω
      have himg : imgCols ω = {ω 0} := by ext c; simp [imgCols, Fin.eq_zero]
      rw [himg, not_hasRecoveryCycle_singleton_iff] at hω
      simpa [hit] using hω
    · intro ω₁ _ ω₂ _ h; ext t; rw [Fin.eq_zero t]; exact congrArg Fin.val h
    · intro c hc
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, hit, Finset.mem_image] at hc
      refine ⟨fun _ ↦ c, ?_, rfl⟩
      rw [mem_badTuples]
      have himg : imgCols (fun _ : Fin 1 ↦ c) = {c} := by ext z; simp [imgCols]
      rw [himg, not_hasRecoveryCycle_singleton_iff]; exact hc
  rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ hit), Finset.card_fin, hhit_card]

/-! ### Tree decomposition of non-recovering draws for `r ≥ 2` -/

private noncomputable def compVerts {k x y r : ℕ} (i : Fin k)
    (ω : Fin r → Fin (k * y + k.choose 2 * x)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun w ↦ (colSubsetGraph (imgCols ω)).Reachable i w

private lemma mem_compVerts {k x y r : ℕ} {i w : Fin k}
    {ω : Fin r → Fin (k * y + k.choose 2 * x)} :
    w ∈ compVerts i ω ↔ (colSubsetGraph (imgCols ω)).Reachable i w := by
  classical
  simp [compVerts]

private lemma mem_compVerts_self {k x y r : ℕ} (i : Fin k)
    (ω : Fin r → Fin (k * y + k.choose 2 * x)) : i ∈ compVerts i ω :=
  mem_compVerts.mpr (SimpleGraph.Reachable.refl i)

private noncomputable def safeColsII {k : ℕ} (x y : ℕ) (W : Finset (Fin k)) :
    Finset (Fin (k * y + k.choose 2 * x)) := by
  classical
  exact Finset.univ.filter fun c ↦ match (gkColEquiv k x y).symm c with
    | Sum.inr (v, _) => v ∉ W
    | Sum.inl (q, _) => q.1.1 ∉ W ∧ q.1.2 ∉ W

private lemma mem_safeColsII {k x y : ℕ} {W : Finset (Fin k)}
    {c : Fin (k * y + k.choose 2 * x)} :
    c ∈ safeColsII x y W ↔ match (gkColEquiv k x y).symm c with
      | Sum.inr (v, _) => v ∉ W
      | Sum.inl (q, _) => q.1.1 ∉ W ∧ q.1.2 ∉ W := by
  classical
  simp [safeColsII]

private lemma safeColsII_card {k : ℕ} (x y : ℕ) (W : Finset (Fin k)) :
    (safeColsII x y W).card = (k - W.card).choose 2 * x + (k - W.card) * y := by
  classical
  let N := k * y + k.choose 2 * x
  let U : Finset (Fin k) := Finset.univ \ W
  have hU_card : U.card = k - W.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ W), Finset.card_fin]
  let P_out : Finset (PairIdx k) := Finset.univ.filter fun q ↦ q.1.1 ∉ W ∧ q.1.2 ∉ W
  have hP_card : P_out.card = (k - W.card).choose 2 := by
    rw [← hU_card, ← Finset.card_powersetCard 2 U]
    refine Finset.card_bij (fun q _ ↦ {q.1.1, q.1.2}) ?_ ?_ ?_
    · intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      rw [Finset.mem_powersetCard]
      refine ⟨fun z hz ↦ ?_, Finset.card_pair q.2.ne⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [U, hq']
    · intro q₁ _ q₂ _ heq
      have hlt1 : q₁.1.1 < q₁.1.2 := q₁.2
      have hlt2 : q₂.1.1 < q₂.1.2 := q₂.2
      have hmem1 : q₁.1.1 ∈ ({q₂.1.1, q₂.1.2} : Finset (Fin k)) := by rw [← heq]; simp
      have hmem2 : q₁.1.2 ∈ ({q₂.1.1, q₂.1.2} : Finset (Fin k)) := by rw [← heq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      ext <;> omega
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs.2
      have haU : a ∉ W := (Finset.mem_sdiff.mp (hs.1 (by simp))).2
      have hbU : b ∉ W := (Finset.mem_sdiff.mp (hs.1 (by simp))).2
      refine ⟨PairIdx.pair a b hab, ?_, ?_⟩
      · simp only [P_out, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · simp [PairIdx.pair_of_lt hlt, haU, hbU]
        · simp [PairIdx.pair_of_gt hgt, haU, hbU]
      · rcases lt_or_gt_of_ne hab with hlt | hgt
        · simp [PairIdx.pair_of_lt hlt]
        · simp [PairIdx.pair_of_gt hgt, Finset.pair_comm]
  let E_out : Finset (Fin N) :=
    (P_out ×ˢ (Finset.univ : Finset (Fin x))).image fun p ↦ gkColEquiv k x y (Sum.inl p)
  let V_out : Finset (Fin N) :=
    (U ×ˢ (Finset.univ : Finset (Fin y))).image fun p ↦ gkColEquiv k x y (Sum.inr p)
  have hE_card : E_out.card = (k - W.card).choose 2 * x := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Sum.inl.inj ((gkColEquiv k x y).injective h)),
      Finset.card_product, Finset.card_fin, hP_card]
  have hV_card : V_out.card = (k - W.card) * y := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Sum.inr.inj ((gkColEquiv k x y).injective h)),
      Finset.card_product, Finset.card_fin, hU_card]
  have hdisj : Disjoint E_out V_out := by
    rw [Finset.disjoint_left]; intro c hcE hcV
    rcases Finset.mem_image.mp hcE with ⟨p₁, _, rfl⟩
    rcases Finset.mem_image.mp hcV with ⟨p₂, _, h⟩
    exact Sum.inr_ne_inl ((gkColEquiv k x y).injective h)
  have heq : safeColsII x y W = E_out ∪ V_out := by
    ext c
    simp only [mem_safeColsII, Finset.mem_union, E_out, V_out, Finset.mem_image,
      Finset.mem_product, P_out, U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, and_true]
    obtain ⟨a, rfl⟩ := (gkColEquiv k x y).surjective c
    simp only [Equiv.symm_apply_apply]
    cases a with
    | inl qs =>
      dsimp only
      constructor
      · intro hq; exact Or.inl ⟨qs, hq, rfl⟩
      · rintro (⟨p', hp', h⟩ | ⟨p', _, h⟩)
        · obtain rfl := Sum.inl.inj ((gkColEquiv k x y).injective h); exact hp'
        · exact absurd ((gkColEquiv k x y).injective h) Sum.inr_ne_inl
    | inr vs =>
      dsimp only
      constructor
      · intro hv; exact Or.inr ⟨vs, hv, rfl⟩
      · rintro (⟨p', _, h⟩ | ⟨p', hp', h⟩)
        · exact absurd ((gkColEquiv k x y).injective h) Sum.inl_ne_inr
        · obtain rfl := Sum.inr.inj ((gkColEquiv k x y).injective h); exact hp'
  rw [heq, Finset.card_union_of_disjoint hdisj, hE_card, hV_card]

private lemma safeColsII_singleton_card {k : ℕ} (hk : 1 ≤ k) (x y : ℕ) (i : Fin k) :
    (safeColsII x y {i}).card = k * y + k.choose 2 * x - ((k - 1) * x + y) := by
  rw [safeColsII_card, Finset.card_singleton]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  have hch : (m + 1).choose 2 = m.choose 2 + m := by
    rw [Nat.choose_succ_succ m 1, Nat.choose_one_right]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd]; omega
  rw [show m + 1 - 1 = m by omega, hch]
  have heq : (m + 1) * y + (m.choose 2 + m) * x = m.choose 2 * x + m * y + (m * x + y) := by ring
  rw [heq, Nat.add_sub_cancel]

private lemma badCaseI_card_le {k x y r : ℕ} (i : Fin k) :
    ((badTuples k x y r i).filter fun ω ↦ (compVerts i ω).card = 1).card ≤
      (safeColsII x y {i}).card ^ r := by
  classical
  have hsub : ((badTuples k x y r i).filter fun ω ↦ (compVerts i ω).card = 1) ⊆
      Fintype.piFinset (fun _ : Fin r ↦ safeColsII x y {i}) := by
    intro ω hω
    simp only [Finset.mem_filter, mem_badTuples] at hω
    rcases hω with ⟨hnot, hcard1⟩
    rw [Fintype.mem_piFinset]
    intro t
    have hW1 : compVerts i ω = {i} := by
      rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw⟩
      have hiw : i ∈ ({w} : Finset (Fin k)) := hw ▸ mem_compVerts_self i ω
      rw [Finset.mem_singleton] at hiw; rw [hw, hiw]
    have hmemS : ω t ∈ imgCols ω := mem_imgCols ω t
    rw [mem_safeColsII]
    obtain ⟨a, ha⟩ := (gkColEquiv k x y).surjective (ω t)
    rw [← ha, Equiv.symm_apply_apply]
    cases a with
    | inr vs =>
      dsimp only; rcases vs with ⟨v, s⟩
      rw [Finset.mem_singleton]; intro hv
      exact hnot ((hasRecoveryCycle_iff _ _).mpr
        (Or.inl ⟨i, .refl i, (hasVertexInSubset_iff _ _).mpr ⟨s, by rw [← hv, ha]; exact hmemS⟩⟩))
    | inl qs =>
      dsimp only; rcases qs with ⟨q, s⟩
      have hadj : (colSubsetGraph (imgCols ω)).Adj q.1.1 q.1.2 := by
        rw [colSubsetGraph_adj]; exact ⟨q.2.ne, s, by rw [PairIdx.pair_fst_snd, ha]; exact hmemS⟩
      simp only [Finset.mem_singleton]
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · have hmemW : q.1.2 ∈ ({i} : Finset (Fin k)) :=
          hW1 ▸ mem_compVerts.mpr (h1 ▸ hadj.reachable)
        rw [Finset.mem_singleton] at hmemW; exact q.2.ne (h1.trans hmemW.symm)
      · have hmemW : q.1.1 ∈ ({i} : Finset (Fin k)) :=
          hW1 ▸ mem_compVerts.mpr (h2 ▸ hadj.symm.reachable)
        rw [Finset.mem_singleton] at hmemW; exact q.2.ne (hmemW.trans h2.symm)
  refine (Finset.card_le_card hsub).trans_eq ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin]

private lemma induce_isTree_of_not_hasRecoveryCycle {k x y r : ℕ} (i : Fin k)
    {ω : Fin r → Fin (k * y + k.choose 2 * x)}
    (hnot : ¬ HasRecoveryCycle (imgCols ω) i)
    {W : Finset (Fin k)} (hW : W = compVerts i ω) :
    ((colSubsetGraph (imgCols ω)).induce (W : Set (Fin k))).IsTree := by
  have hacyc : ((colSubsetGraph (imgCols ω)).induce (W : Set (Fin k))).IsAcyclic := by
    intro u c hc
    apply hnot
    rw [hasRecoveryCycle_iff]
    let emb := SimpleGraph.Embedding.induce (G := colSubsetGraph (imgCols ω)) (W : Set (Fin k))
    have hu : u.1 ∈ compVerts i ω := by rw [← hW]; exact u.2
    refine Or.inr (Or.inr ⟨u.1, c.map emb.toHom, mem_compVerts.mp hu, hc.map emb.injective⟩)
  have hconn : ((colSubsetGraph (imgCols ω)).induce (W : Set (Fin k))).Connected := by
    have : Nonempty ↥(W : Set (Fin k)) := ⟨⟨i, hW ▸ mem_compVerts_self i ω⟩⟩
    refine ⟨fun u v ↦ ?_⟩
    have huW : u.1 ∈ compVerts i ω := by rw [← hW]; exact u.2
    have hvW : v.1 ∈ compVerts i ω := by rw [← hW]; exact v.2
    obtain ⟨pu⟩ := mem_compVerts.mp huW
    obtain ⟨pv⟩ := mem_compVerts.mp hvW
    have hp_supp : ∀ z ∈ (pu.reverse.append pv).support, z ∈ (W : Set (Fin k)) := by
      intro z hz
      rw [SimpleGraph.Walk.mem_support_append_iff] at hz
      have hreach : (colSubsetGraph (imgCols ω)).Reachable i z := by
        rcases hz with h1 | h2
        · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1; exact ⟨pu.takeUntil z h1⟩
        · exact ⟨pv.takeUntil z h2⟩
      exact hW ▸ mem_compVerts.mpr hreach
    have walkInduce : ∀ {a b : Fin k} (q : (colSubsetGraph (imgCols ω)).Walk a b),
        (∀ z ∈ q.support, z ∈ (W : Set (Fin k))) →
        (ha : a ∈ (W : Set (Fin k))) → (hb : b ∈ (W : Set (Fin k))) →
        ((colSubsetGraph (imgCols ω)).induce (W : Set (Fin k))).Walk ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro _ _ _; exact .nil
      | @cons a c b hadj q' ih =>
        intro hq ha hb
        have hc : c ∈ (W : Set (Fin k)) := hq c (List.mem_cons_of_mem _ q'.start_mem_support)
        have hadj' : ((colSubsetGraph (imgCols ω)).induce (W : Set (Fin k))).Adj
            ⟨a, ha⟩ ⟨c, hc⟩ := hadj
        exact .cons (v := ⟨c, hc⟩) hadj'
          (ih (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) hc hb)
    exact ⟨walkInduce (pu.reverse.append pv) hp_supp u.2 v.2⟩
  exact ⟨hconn, hacyc⟩

private noncomputable def treePairs {k : ℕ} (W : Finset (Fin k))
    (T : SimpleGraph ↥(W : Set (Fin k))) : Finset (PairIdx k) := by
  classical
  exact Finset.univ.filter fun q : PairIdx k ↦
    ∃ (h1 : q.1.1 ∈ W) (h2 : q.1.2 ∈ W), T.Adj ⟨q.1.1, h1⟩ ⟨q.1.2, h2⟩

private lemma mem_treePairs {k : ℕ} {W : Finset (Fin k)}
    {T : SimpleGraph ↥(W : Set (Fin k))} {q : PairIdx k} :
    q ∈ treePairs W T ↔
      ∃ (h1 : q.1.1 ∈ W) (h2 : q.1.2 ∈ W), T.Adj ⟨q.1.1, h1⟩ ⟨q.1.2, h2⟩ := by
  classical
  simp [treePairs]

private lemma treePairs_card {k : ℕ} (W : Finset (Fin k)) (T : SimpleGraph ↥(W : Set (Fin k)))
    (hT : T.IsTree) : (treePairs W T).card = W.card - 1 := by
  classical
  have hbij : (treePairs W T).card = T.edgeFinset.card := by
    refine Finset.card_bij
      (fun q hq ↦ let h := mem_treePairs.mp hq; s(⟨q.1.1, h.choose⟩, ⟨q.1.2, h.choose_spec.choose⟩))
      ?_ ?_ ?_
    · intro q hq
      rw [SimpleGraph.mem_edgeFinset]
      exact (mem_treePairs.mp hq).choose_spec.choose_spec
    · intro q₁ _ q₂ _ heq
      dsimp only at heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext (Prod.ext (congrArg Subtype.val h1) (congrArg Subtype.val h2))
      · exfalso
        have hlt1 : q₁.1.1 < q₁.1.2 := q₁.2
        have hlt2 : q₂.1.1 < q₂.1.2 := q₂.2
        have ha : q₁.1.1 = q₂.1.2 := congrArg Subtype.val h1
        have hb : q₁.1.2 = q₂.1.1 := congrArg Subtype.val h2
        omega
    · intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u.1 ≠ v.1 := fun h ↦ T.ne_of_adj he (Subtype.ext h)
        refine ⟨PairIdx.pair u.1 v.1 huv, ?_, ?_⟩
        · rw [mem_treePairs]
          rcases lt_or_gt_of_ne huv with hlt | hgt
          · rw [PairIdx.pair_of_lt hlt]; exact ⟨u.2, v.2, he⟩
          · rw [PairIdx.pair_of_gt hgt]; exact ⟨v.2, u.2, he.symm⟩
        · rcases lt_or_gt_of_ne huv with hlt | hgt
          · simp [PairIdx.pair_of_lt hlt]
          · simp [PairIdx.pair_of_gt hgt, Sym2.eq_swap]
  have hedge := hT.card_edgeFinset
  have hcardW : Fintype.card ↥(W : Set (Fin k)) = W.card := by simp
  rw [hcardW] at hedge; omega

private noncomputable def badTreeFiber {k : ℕ} (x y r : ℕ) (i : Fin k) (W : Finset (Fin k))
    (T : SimpleGraph ↥(W : Set (Fin k))) : Finset (Fin r → Fin (k * y + k.choose 2 * x)) := by
  classical
  exact (badTuples k x y r i).filter fun ω ↦
    compVerts i ω = W ∧ (colSubsetGraph (imgCols ω)).induce (W : Set (Fin k)) = T

private lemma mem_badTreeFiber {k x y r : ℕ} {i : Fin k} {W : Finset (Fin k)}
    {T : SimpleGraph ↥(W : Set (Fin k))} {ω : Fin r → Fin (k * y + k.choose 2 * x)} :
    ω ∈ badTreeFiber x y r i W T ↔
      ¬ HasRecoveryCycle (imgCols ω) i ∧ compVerts i ω = W ∧
        (colSubsetGraph (imgCols ω)).induce (W : Set (Fin k)) = T := by
  classical
  simp [badTreeFiber, mem_badTuples]

private lemma badTreeFiber_props {k x y r : ℕ} {i : Fin k} {W : Finset (Fin k)}
    {T : SimpleGraph ↥(W : Set (Fin k))}
    {ω : Fin r → Fin (k * y + k.choose 2 * x)}
    (hω : ω ∈ badTreeFiber x y r i W T) :
    (∀ t : Fin r, ω t ∈ safeColsII x y W ∨
      ∃ q ∈ treePairs W T, ∃ s : Fin x, ω t = gkColEquiv k x y (Sum.inl (q, s))) ∧
    (∀ q ∈ treePairs W T, ∃ s : Fin x, ∃ t : Fin r, ω t = gkColEquiv k x y (Sum.inl (q, s))) ∧
    (∀ q ∈ treePairs W T, ∀ (s₁ s₂ : Fin x) (t₁ t₂ : Fin r),
      ω t₁ = gkColEquiv k x y (Sum.inl (q, s₁)) →
      ω t₂ = gkColEquiv k x y (Sum.inl (q, s₂)) → s₁ = s₂) := by
  rw [mem_badTreeFiber] at hω
  rcases hω with ⟨hnot, hW, hT⟩
  refine ⟨?_, ?_, ?_⟩
  · intro t
    have hmemS : ω t ∈ imgCols ω := mem_imgCols ω t
    obtain ⟨a, ha⟩ := (gkColEquiv k x y).surjective (ω t)
    cases a with
    | inr vs =>
      rcases vs with ⟨v, s⟩; left
      rw [mem_safeColsII, ← ha, Equiv.symm_apply_apply]; dsimp only
      intro hvW
      exact hnot ((hasRecoveryCycle_iff _ _).mpr
        (Or.inl ⟨v, mem_compVerts.mp (hW.symm ▸ hvW),
          (hasVertexInSubset_iff _ _).mpr ⟨s, ha.symm ▸ hmemS⟩⟩))
    | inl qs =>
      rcases qs with ⟨q, s⟩
      have hadj : (colSubsetGraph (imgCols ω)).Adj q.1.1 q.1.2 := by
        rw [colSubsetGraph_adj]; exact ⟨q.2.ne, s, by rw [PairIdx.pair_fst_snd, ha]; exact hmemS⟩
      by_cases hu : q.1.1 ∈ W
      · have hv : q.1.2 ∈ W :=
          hW ▸ mem_compVerts.mpr ((mem_compVerts.mp (hW.symm ▸ hu)).trans hadj.reachable)
        right; refine ⟨q, mem_treePairs.mpr ⟨hu, hv, ?_⟩, s, ha.symm⟩
        rw [← hT]; exact hadj
      · left; rw [mem_safeColsII, ← ha, Equiv.symm_apply_apply]; dsimp only
        refine ⟨hu, fun hv ↦ hu ?_⟩
        exact hW ▸ mem_compVerts.mpr ((mem_compVerts.mp (hW.symm ▸ hv)).trans hadj.symm.reachable)
  · intro q hq
    rcases mem_treePairs.mp hq with ⟨h1, h2, hadjT⟩
    have hadj : (colSubsetGraph (imgCols ω)).Adj q.1.1 q.1.2 := by rw [← hT] at hadjT; exact hadjT
    rw [colSubsetGraph_adj] at hadj
    rcases hadj with ⟨_, s, hs⟩; rw [PairIdx.pair_fst_snd] at hs
    rcases Finset.mem_image.mp hs with ⟨t, _, ht⟩
    exact ⟨s, t, ht⟩
  · intro q hq s₁ s₂ t₁ t₂ ht₁ ht₂
    rcases mem_treePairs.mp hq with ⟨h1, h2, _⟩
    have hr1 : (colSubsetGraph (imgCols ω)).Reachable i q.1.1 := mem_compVerts.mp (hW.symm ▸ h1)
    have hr2 : (colSubsetGraph (imgCols ω)).Reachable i q.1.2 := mem_compVerts.mp (hW.symm ▸ h2)
    by_contra hne
    apply hnot
    rw [hasRecoveryCycle_iff]
    refine Or.inr (Or.inl ⟨q.1.1, q.1.2, hr1, hr2, (hasDoubleEdge_iff _ _ _).mpr
      ⟨q.2.ne, s₁, s₂, hne, ?_, ?_⟩⟩)
    · rw [PairIdx.pair_fst_snd, ← ht₁]; exact mem_imgCols ω t₁
    · rw [PairIdx.pair_fst_snd, ← ht₂]; exact mem_imgCols ω t₂

private noncomputable def hitCols {k : ℕ} (x y r : ℕ) (W : Finset (Fin k))
    (ω : Fin r → Fin (k * y + k.choose 2 * x)) : Finset (Fin r) := by
  classical
  exact Finset.univ.filter fun t ↦ ω t ∉ safeColsII x y W

private lemma mem_hitCols {k x y r : ℕ} {W : Finset (Fin k)}
    {ω : Fin r → Fin (k * y + k.choose 2 * x)} {t : Fin r} :
    t ∈ hitCols x y r W ω ↔ ω t ∉ safeColsII x y W := by
  classical
  simp [hitCols]

private lemma card_treePairs_le_hitCols {k x y r : ℕ} {i : Fin k} {W : Finset (Fin k)}
    {T : SimpleGraph ↥(W : Set (Fin k))}
    {ω : Fin r → Fin (k * y + k.choose 2 * x)} (hω : ω ∈ badTreeFiber x y r i W T) :
    (treePairs W T).card ≤ (hitCols x y r W ω).card := by
  classical
  have hex : ∀ q ∈ treePairs W T, ∃ t ∈ hitCols x y r W ω,
      ∃ s : Fin x, ω t = gkColEquiv k x y (Sum.inl (q, s)) := by
    intro q hq
    obtain ⟨s, t, ht⟩ := (badTreeFiber_props hω).2.1 q hq
    refine ⟨t, mem_hitCols.mpr ?_, s, ht⟩
    rw [ht, mem_safeColsII, Equiv.symm_apply_apply]; dsimp only
    exact fun hsafe ↦ hsafe.1 (mem_treePairs.mp hq).choose
  choose t_of ht_mem s_of ht_eq using hex
  have hinj : Function.Injective fun q : ↥(treePairs W T) ↦
      (⟨t_of q.1 q.2, ht_mem q.1 q.2⟩ : ↥(hitCols x y r W ω)) := by
    intro q₁ q₂ h
    have ht12 : t_of q₁.1 q₁.2 = t_of q₂.1 q₂.2 := congrArg Subtype.val h
    have heq := (ht_eq q₁.1 q₁.2).symm.trans (ht12 ▸ ht_eq q₂.1 q₂.2)
    exact Subtype.ext (Prod.mk.inj (Sum.inl.inj ((gkColEquiv k x y).injective heq))).1
  simpa using Fintype.card_le_of_injective _ hinj

private lemma badTreeFiber_fixedA_card_le_of {k x y r l : ℕ} {i : Fin k}
    {W : Finset (Fin k)} {T : SimpleGraph ↥(W : Set (Fin k))}
    (hT_card : (treePairs W T).card = l) {A : Finset (Fin r)}
    (Q : (↥A → ↥(treePairs W T)) → Prop) [DecidablePred Q]
    (hQ : ∀ (ω : Fin r → Fin (k * y + k.choose 2 * x)),
      ω ∈ badTreeFiber x y r i W T → hitCols x y r W ω = A →
      ∀ f : ↥A → ↥(treePairs W T),
      (∀ t : ↥A, ∃ s : Fin x, ω t.1 = gkColEquiv k x y (Sum.inl ((f t).1, s))) → Q f) :
    ((badTreeFiber x y r i W T).filter fun ω ↦ hitCols x y r W ω = A).card ≤
      Fintype.card {f : ↥A → ↥(treePairs W T) // Q f} * x ^ l *
        (safeColsII x y W).card ^ (r - A.card) := by
  classical
  let Dom := {ω : Fin r → Fin (k * y + k.choose 2 * x) //
    ω ∈ badTreeFiber x y r i W T ∧ hitCols x y r W ω = A}
  let Cod := {f : ↥A → ↥(treePairs W T) // Q f} × (↥(treePairs W T) → Fin x) ×
    (↥(Finset.univ \ A) → ↥(safeColsII x y W))
  have hedge_ex : ∀ (ω : Dom) (t : ↥A),
      ∃ q : ↥(treePairs W T), ∃ s : Fin x, ω.1 t.1 = gkColEquiv k x y (Sum.inl (q.1, s)) := by
    intro ω t
    have ht_not : ω.1 t.1 ∉ safeColsII x y W := by
      rw [← mem_hitCols, ω.2.2]; exact t.2
    rcases (badTreeFiber_props ω.2.1).1 t.1 with hsafe | ⟨q, hq, s, hs⟩
    · exact absurd hsafe ht_not
    · exact ⟨⟨q, hq⟩, s, hs⟩
  let edgeFn : Dom → ↥A → ↥(treePairs W T) := fun ω t ↦ Classical.choose (hedge_ex ω t)
  have hedgeFn_spec : ∀ (ω : Dom) (t : ↥A),
      ∃ s : Fin x, ω.1 t.1 = gkColEquiv k x y (Sum.inl ((edgeFn ω t).1, s)) :=
    fun ω t ↦ Classical.choose_spec (hedge_ex ω t)
  have hcopy_ex : ∀ (ω : Dom) (q : ↥(treePairs W T)),
      ∃ s : Fin x, ∃ t : Fin r, ω.1 t = gkColEquiv k x y (Sum.inl (q.1, s)) :=
    fun ω q ↦ (badTreeFiber_props ω.2.1).2.1 q.1 q.2
  let copyFn : Dom → ↥(treePairs W T) → Fin x := fun ω q ↦ Classical.choose (hcopy_ex ω q)
  have hcopyFn_eq : ∀ (ω : Dom) (t : ↥A),
      ω.1 t.1 = gkColEquiv k x y (Sum.inl ((edgeFn ω t).1, copyFn ω (edgeFn ω t))) := by
    intro ω t
    obtain ⟨s₁, hs₁⟩ := hedgeFn_spec ω t
    obtain ⟨t₂, ht₂⟩ := Classical.choose_spec (hcopy_ex ω (edgeFn ω t))
    rw [hs₁, (badTreeFiber_props ω.2.1).2.2 (edgeFn ω t).1 (edgeFn ω t).2
      s₁ (copyFn ω (edgeFn ω t)) t.1 t₂ hs₁ ht₂]
  let safeFn : Dom → ↥(Finset.univ \ A) → ↥(safeColsII x y W) := fun ω t ↦
    ⟨ω.1 t.1, by
      have ht_not : t.1 ∉ hitCols x y r W ω.1 := by
        rw [ω.2.2]; exact (Finset.mem_sdiff.mp t.2).2
      by_contra hnot; exact ht_not (mem_hitCols.mpr hnot)⟩
  let Φ : Dom → Cod := fun ω ↦
    (⟨edgeFn ω, hQ ω.1 ω.2.1 ω.2.2 (edgeFn ω) (hedgeFn_spec ω)⟩, copyFn ω, safeFn ω)
  have hinj : Function.Injective Φ := by
    intro ω₁ ω₂ heq
    have he1 : edgeFn ω₁ = edgeFn ω₂ := congrArg (fun z ↦ z.1.1) heq
    have hc : copyFn ω₁ = copyFn ω₂ := congrArg (fun z ↦ z.2.1) heq
    have hg : safeFn ω₁ = safeFn ω₂ := congrArg (fun z ↦ z.2.2) heq
    ext1; funext t
    by_cases ht : t ∈ A
    · have he_at : edgeFn ω₁ ⟨t, ht⟩ = edgeFn ω₂ ⟨t, ht⟩ := congrFun he1 ⟨t, ht⟩
      rw [hcopyFn_eq ω₁ ⟨t, ht⟩, hcopyFn_eq ω₂ ⟨t, ht⟩, he_at, hc]
    · have hs : t ∈ Finset.univ \ A := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, ht⟩
      exact congrArg Subtype.val (congrFun hg ⟨t, hs⟩)
  have hcod_card : Fintype.card Cod =
      Fintype.card {f : ↥A → ↥(treePairs W T) // Q f} * x ^ l *
        (safeColsII x y W).card ^ (r - A.card) := by
    have hcardT : Fintype.card ↥(treePairs W T) = l := (Fintype.card_coe _).trans hT_card
    have hcard_diff : Fintype.card ↥(Finset.univ \ A) = r - A.card := by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_fin]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, hcardT, Fintype.card_fin,
      Fintype.card_fun, hcard_diff, Fintype.card_coe]; ring
  have hdom_eq : Fintype.card Dom =
      ((badTreeFiber x y r i W T).filter fun ω ↦ hitCols x y r W ω = A).card := by
    rw [Fintype.card_subtype]; congr 1; ext ω; simp [Finset.mem_filter]
  rw [← hdom_eq, ← hcod_card]
  exact Fintype.card_le_of_injective Φ hinj

private lemma badTreeFiber_card_le {k x y r l : ℕ} {i : Fin k} {W : Finset (Fin k)}
    {T : SimpleGraph ↥(W : Set (Fin k))} (hT_card : (treePairs W T).card = l) :
    (badTreeFiber x y r i W T).card ≤
      r.choose l * l.factorial * x ^ l * (safeColsII x y W).card ^ (r - l) +
        ∑ M ∈ Finset.Icc (l + 1) r,
          r.choose M * l ^ M * x ^ l * (safeColsII x y W).card ^ (r - M) := by
  classical
  by_cases hlr : l ≤ r
  · have hcard_maps : ∀ ω ∈ badTreeFiber x y r i W T,
        (hitCols x y r W ω).card ∈ Finset.Icc l r := fun ω hω ↦ Finset.mem_Icc.mpr
      ⟨hT_card ▸ card_treePairs_le_hitCols hω,
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin r)⟩
    have hIcc : Finset.Icc l r = insert l (Finset.Icc (l + 1) r) := by
      ext M; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [Finset.card_eq_sum_card_fiberwise hcard_maps, hIcc, Finset.sum_insert (by simp)]
    have hpart_le : ∀ M : ℕ,
        ((badTreeFiber x y r i W T).filter fun ω ↦ (hitCols x y r W ω).card = M).card ≤
          ∑ A ∈ Finset.powersetCard M (Finset.univ : Finset (Fin r)),
            ((badTreeFiber x y r i W T).filter fun ω ↦ hitCols x y r W ω = A).card := fun M ↦ by
      have hm : ∀ ω ∈ (badTreeFiber x y r i W T).filter (fun ω ↦ (hitCols x y r W ω).card = M),
          hitCols x y r W ω ∈ Finset.powersetCard M (Finset.univ : Finset (Fin r)) := fun ω hω ↦
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hω).2⟩
      rw [Finset.card_eq_sum_card_fiberwise hm]
      refine Finset.sum_le_sum fun A _ ↦ Finset.card_le_card fun ω hω ↦ ?_
      simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1.1, hω.2⟩
    have hl_le :
        ((badTreeFiber x y r i W T).filter fun ω ↦ (hitCols x y r W ω).card = l).card ≤
          r.choose l * l.factorial * x ^ l * (safeColsII x y W).card ^ (r - l) := by
      refine (hpart_le l).trans ?_
      calc ∑ A ∈ Finset.powersetCard l (Finset.univ : Finset (Fin r)),
            ((badTreeFiber x y r i W T).filter fun ω ↦ hitCols x y r W ω = A).card
          ≤ ∑ _A ∈ Finset.powersetCard l (Finset.univ : Finset (Fin r)),
              l.factorial * x ^ l * (safeColsII x y W).card ^ (r - l) := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hAcard : A.card = l := (Finset.mem_powersetCard.mp hA).2
            have hle := badTreeFiber_fixedA_card_le_of (x := x) (y := y) (r := r) (i := i)
              hT_card (A := A) Function.Bijective fun ω hω hhit f hf ↦ by
                refine (Fintype.bijective_iff_surjective_and_card f).mpr ⟨fun q ↦ ?_, ?_⟩
                · obtain ⟨s, t, ht⟩ := (badTreeFiber_props hω).2.1 q.1 q.2
                  have htA : t ∈ A := by
                    rw [← hhit, mem_hitCols, ht, mem_safeColsII, Equiv.symm_apply_apply]
                    dsimp only; exact fun hs ↦ hs.1 (mem_treePairs.mp q.2).choose
                  obtain ⟨s', hs'⟩ := hf ⟨t, htA⟩
                  exact ⟨⟨t, htA⟩, Subtype.ext (Prod.mk.inj (Sum.inl.inj
                    ((gkColEquiv k x y).injective (ht.symm.trans hs')))).1.symm⟩
                · rw [Fintype.card_coe, Fintype.card_coe, hAcard, hT_card]
            have hbij_card :
                Fintype.card {f : ↥A → ↥(treePairs W T) // Function.Bijective f} = l.factorial := by
              let eBij : {f : ↥A → ↥(treePairs W T) // Function.Bijective f} ≃
                  (↥A ≃ ↥(treePairs W T)) :=
                { toFun := fun f ↦ Equiv.ofBijective f.1 f.2
                  invFun := fun e ↦ ⟨e, e.bijective⟩
                  left_inv := fun ⟨_, _⟩ ↦ rfl
                  right_inv := fun e ↦ Equiv.ext fun _ ↦ rfl }
              have hcardA : Fintype.card ↥A = l := (Fintype.card_coe A).trans hAcard
              have hcardT : Fintype.card ↥(treePairs W T) = l := (Fintype.card_coe _).trans hT_card
              rw [Fintype.card_congr eBij,
                Fintype.card_equiv (Fintype.equivOfCardEq (hcardA.trans hcardT.symm)), hcardA]
            rwa [hbij_card, hAcard] at hle
        _ = r.choose l * l.factorial * x ^ l * (safeColsII x y W).card ^ (r - l) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]; ring
    have hge_le :
        (∑ M ∈ Finset.Icc (l + 1) r,
          ((badTreeFiber x y r i W T).filter fun ω ↦ (hitCols x y r W ω).card = M).card) ≤
          ∑ M ∈ Finset.Icc (l + 1) r,
            r.choose M * l ^ M * x ^ l * (safeColsII x y W).card ^ (r - M) := by
      refine Finset.sum_le_sum fun M _ ↦ (hpart_le M).trans ?_
      calc ∑ A ∈ Finset.powersetCard M (Finset.univ : Finset (Fin r)),
            ((badTreeFiber x y r i W T).filter fun ω ↦ hitCols x y r W ω = A).card
          ≤ ∑ _A ∈ Finset.powersetCard M (Finset.univ : Finset (Fin r)),
              l ^ M * x ^ l * (safeColsII x y W).card ^ (r - M) := by
            refine Finset.sum_le_sum fun A hA ↦ ?_
            have hAcard : A.card = M := (Finset.mem_powersetCard.mp hA).2
            have hle := badTreeFiber_fixedA_card_le_of (x := x) (y := y) (r := r) (i := i)
              hT_card (A := A) (fun _ ↦ True) (fun _ _ _ _ _ ↦ trivial)
            have hfun_card : Fintype.card {f : ↥A → ↥(treePairs W T) // True} = l ^ M := by
              rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ trivial),
                Fintype.card_fun, Fintype.card_coe, Fintype.card_coe, hAcard, hT_card]
            rwa [hfun_card, hAcard] at hle
        _ = r.choose M * l ^ M * x ^ l * (safeColsII x y W).card ^ (r - M) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]; ring
    exact add_le_add hl_le hge_le
  · have hempty : badTreeFiber x y r i W T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro ω hω
      have h1 := hT_card ▸ card_treePairs_le_hitCols hω
      have h2 := (Finset.card_le_univ (hitCols x y r W ω)).trans_eq (Fintype.card_fin r)
      omega
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

private lemma badTuples_ge_two_card_le {k x y r : ℕ} (i : Fin k) :
    (badTuples k x y r i).card ≤
      (safeColsII x y {i}).card ^ r +
        ∑ l ∈ Finset.Ico 1 k, (k - 1).choose l * (l + 1) ^ (l - 1) *
          (r.choose l * l.factorial * x ^ l *
            ((k - l - 1).choose 2 * x + (k - l - 1) * y) ^ (r - l) +
          ∑ M ∈ Finset.Icc (l + 1) r, r.choose M * l ^ M * x ^ l *
            ((k - l - 1).choose 2 * x + (k - l - 1) * y) ^ (r - M)) := by
  classical
  let bI := (badTuples k x y r i).filter fun ω ↦ (compVerts i ω).card = 1
  let bII := (badTuples k x y r i).filter fun ω ↦ 2 ≤ (compVerts i ω).card
  have hsplit : badTuples k x y r i = bI ∪ bII := by
    ext ω; simp only [bI, bII, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hω
      have h1 : 1 ≤ (compVerts i ω).card := Finset.card_pos.mpr ⟨i, mem_compVerts_self i ω⟩
      rcases eq_or_lt_of_le h1 with hcard1 | hcard2
      · exact Or.inl ⟨hω, hcard1.symm⟩
      · exact Or.inr ⟨hω, hcard2⟩
    · rintro (⟨hω, _⟩ | ⟨hω, _⟩) <;> exact hω
  have hle_split : (badTuples k x y r i).card ≤ bI.card + bII.card := by
    rw [hsplit]; exact Finset.card_union_le _ _
  have hbII_sub : bII ⊆ (Finset.Ico 1 k).biUnion fun l ↦
      (Finset.powersetCard l (Finset.univ.erase i)).biUnion fun W' ↦
        (Finset.univ : Finset
          {T : SimpleGraph ↥((insert i W' : Finset (Fin k)) : Set (Fin k)) // T.IsTree}).biUnion
          fun T ↦ badTreeFiber x y r i (insert i W') T.1 := by
    intro ω hω
    simp only [bII, Finset.mem_filter, mem_badTuples] at hω
    rcases hω with ⟨hnot, hcard2⟩
    let W := compVerts i ω
    have hW_card2 : 2 ≤ W.card := hcard2
    have hW_le : W.card ≤ k := (Finset.card_le_univ W).trans_eq (Fintype.card_fin k)
    let l := W.card - 1
    let W' := W.erase i
    have hl1 : 1 ≤ l := by dsimp [l]; omega
    have hlk : l < k := by dsimp [l]; omega
    have hW'_mem : W' ∈ Finset.powersetCard l (Finset.univ.erase i) :=
      Finset.mem_powersetCard.mpr ⟨Finset.erase_subset_erase i (Finset.subset_univ W),
        Finset.card_erase_of_mem (mem_compVerts_self i ω)⟩
    have hW_eq : insert i W' = W := Finset.insert_erase (mem_compVerts_self i ω)
    let T0 : SimpleGraph ↥((insert i W' : Finset (Fin k)) : Set (Fin k)) :=
      (colSubsetGraph (imgCols ω)).induce ((insert i W' : Finset (Fin k)) : Set (Fin k))
    have hT0 : T0.IsTree := induce_isTree_of_not_hasRecoveryCycle i hnot hW_eq
    refine Finset.mem_biUnion.mpr ⟨l, Finset.mem_Ico.mpr ⟨hl1, hlk⟩,
      Finset.mem_biUnion.mpr ⟨W', hW'_mem,
        Finset.mem_biUnion.mpr ⟨⟨T0, hT0⟩, Finset.mem_univ _, ?_⟩⟩⟩
    exact mem_badTreeFiber.mpr ⟨hnot, hW_eq.symm, rfl⟩
  have hbII : bII.card ≤ ∑ l ∈ Finset.Ico 1 k, (k - 1).choose l * (l + 1) ^ (l - 1) *
      (r.choose l * l.factorial * x ^ l *
        ((k - l - 1).choose 2 * x + (k - l - 1) * y) ^ (r - l) +
      ∑ M ∈ Finset.Icc (l + 1) r, r.choose M * l ^ M * x ^ l *
        ((k - l - 1).choose 2 * x + (k - l - 1) * y) ^ (r - M)) := by
    refine (Finset.card_le_card hbII_sub).trans (Finset.card_biUnion_le.trans ?_)
    refine Finset.sum_le_sum fun l _ ↦ Finset.card_biUnion_le.trans ?_
    have hterm_W : ∀ W' ∈ Finset.powersetCard l (Finset.univ.erase i),
        ((Finset.univ : Finset
          {T : SimpleGraph ↥((insert i W' : Finset (Fin k)) : Set (Fin k)) // T.IsTree}).biUnion
          fun T ↦ badTreeFiber x y r i (insert i W') T.1).card ≤
        (l + 1) ^ (l - 1) * (r.choose l * l.factorial * x ^ l *
          ((k - l - 1).choose 2 * x + (k - l - 1) * y) ^ (r - l) +
        ∑ M ∈ Finset.Icc (l + 1) r, r.choose M * l ^ M * x ^ l *
          ((k - l - 1).choose 2 * x + (k - l - 1) * y) ^ (r - M)) := by
      intro W' hW'
      rw [Finset.mem_powersetCard] at hW'
      have hi_not : i ∉ W' := fun hi ↦ (Finset.mem_erase.mp (hW'.1 hi)).1 rfl
      have hW_card : (insert i W').card = l + 1 := by
        rw [Finset.card_insert_of_notMem hi_not, hW'.2]
      have hsafe_card : (safeColsII x y (insert i W')).card =
          (k - l - 1).choose 2 * x + (k - l - 1) * y := by
        rw [safeColsII_card, hW_card, ← Nat.sub_sub]
      have hcard_trees : Fintype.card
          {T : SimpleGraph ↥((insert i W' : Finset (Fin k)) : Set (Fin k)) // T.IsTree} =
          (l + 1) ^ (l - 1) := by
        have : Nonempty ↥((insert i W' : Finset (Fin k)) : Set (Fin k)) :=
          ⟨⟨i, Finset.mem_insert_self i W'⟩⟩
        have hcoe : Fintype.card ↥((insert i W' : Finset (Fin k)) : Set (Fin k)) = l + 1 := by
          simp [hW_card]
        rw [SimpleGraph.fintypeCard_isTree, hcoe, show l + 1 - 2 = l - 1 by omega]
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ T : {T : SimpleGraph ↥((insert i W' : Finset (Fin k)) : Set (Fin k)) // T.IsTree},
            (badTreeFiber x y r i (insert i W') T.1).card
          ≤ ∑ _T : {T : SimpleGraph ↥((insert i W' : Finset (Fin k)) : Set (Fin k)) // T.IsTree},
              (r.choose l * l.factorial * x ^ l *
                ((k - l - 1).choose 2 * x + (k - l - 1) * y) ^ (r - l) +
              ∑ M ∈ Finset.Icc (l + 1) r, r.choose M * l ^ M * x ^ l *
                ((k - l - 1).choose 2 * x + (k - l - 1) * y) ^ (r - M)) := by
            refine Finset.sum_le_sum fun T _ ↦ ?_
            have hTp : (treePairs (insert i W') T.1).card = l := by
              rw [treePairs_card _ T.1 T.2, hW_card, Nat.add_sub_cancel]
            have hle := badTreeFiber_card_le (x := x) (y := y) (r := r) (i := i) hTp
            rwa [hsafe_card] at hle
        _ = (l + 1) ^ (l - 1) * _ := by
            rw [Finset.sum_const, Finset.card_univ, hcard_trees, smul_eq_mul]
    calc ∑ W' ∈ Finset.powersetCard l (Finset.univ.erase i),
          ((Finset.univ : Finset
            {T : SimpleGraph ↥((insert i W' : Finset (Fin k)) : Set (Fin k)) // T.IsTree}).biUnion
            fun T ↦ badTreeFiber x y r i (insert i W') T.1).card
        ≤ ∑ _W' ∈ Finset.powersetCard l (Finset.univ.erase i),
            (l + 1) ^ (l - 1) * _ := Finset.sum_le_sum hterm_W
      _ = (k - 1).choose l * (l + 1) ^ (l - 1) * _ := by
          rw [Finset.sum_const, Finset.card_powersetCard,
            Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin, smul_eq_mul]; ring
  exact hle_split.trans (add_le_add (badCaseI_card_le i) hbII)

/-! ### Geometric excess-sum bound and finite-`(x, y)` upper bounds -/

private lemma excessTerm_hasSum_le {k l x y : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hl1 : 1 ≤ l) (hlk : l < k)
    (hnl : (2 * l : ℝ) ≤ (k * y + k.choose 2 * x : ℝ) *
      (1 - caseIIU k l ((x : ℝ) / (k * y + k.choose 2 * x))
        ((y : ℝ) / (k * y + k.choose 2 * x)))) :
    let n : ℝ := (k * y + k.choose 2 * x : ℕ)
    let p : ℝ := (x : ℝ) / n
    let P : ℝ := (y : ℝ) / n
    let u : ℝ := caseIIU k l p P
    ∃ S : ℝ, HasSum
      (fun r : ℕ ↦ ∑ M ∈ Finset.Icc (l + 1) r,
        ((r.choose M : ℝ) * (l : ℝ) ^ M * (x : ℝ) ^ l * (n * u) ^ (r - M)) / n ^ r) S ∧
      S ≤ (l : ℝ) ^ l * p ^ l / (1 - u) ^ (l + 1) * (2 * (l : ℝ) / (n * (1 - u))) := by
  intro n p P u
  have hn_pos : 0 < n := Nat.cast_pos.mpr (by nlinarith [Nat.mul_pos (by omega : 0 < k) hy])
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1 := by
    dsimp [p, P]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hn_pos.ne']
    dsimp [n]; push_cast; ring
  have hu0 : 0 ≤ u := caseIIU_nonneg hlk hp0 hP0
  have hu1 : u < 1 := caseIIU_lt_one hk hl1 hlk hp0 hP0 hsum
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu1
  have hnl' : (2 * l : ℝ) ≤ n * (1 - u) := by
    have hn_eq : (k * y + k.choose 2 * x : ℝ) = n := by dsimp [n]; push_cast; rfl
    dsimp [p, P, u]; rw [← hn_eq]; exact hnl
  let q : ℝ := (l : ℝ) / (n * (1 - u))
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq_half : q ≤ 1 / 2 := by dsimp [q]; rw [div_le_iff₀ (by positivity)]; linarith
  have hq1 : q < 1 := lt_of_le_of_lt hq_half (by norm_num)
  let g : ℕ → ℕ → ℝ := fun d r ↦
    if l + 1 + d ≤ r then
      ((r.choose (l + 1 + d) : ℝ) * (l : ℝ) ^ (l + 1 + d) * (x : ℝ) ^ l *
        (n * u) ^ (r - (l + 1 + d))) / n ^ r
    else 0
  have hg_nonneg : ∀ p : ℕ × ℕ, 0 ≤ g p.1 p.2 := fun ⟨d, r⟩ ↦ by
    dsimp [g]; split_ifs <;> positivity
  let A_l : ℝ := (l : ℝ) ^ l * p ^ l / (1 - u) ^ (l + 1)
  have hg_col : ∀ d : ℕ, HasSum (g d) (A_l * q ^ (d + 1)) := fun d ↦ by
    let M := l + 1 + d
    have hshift : HasSum (fun m : ℕ ↦ g d (m + M)) (A_l * q ^ (d + 1)) := by
      have hc : (l : ℝ) ^ M * p ^ l / n ^ (d + 1) * (1 - u)⁻¹ ^ (M + 1) =
          A_l * q ^ (d + 1) := by
        have hM1 : M = l + (d + 1) := by dsimp [M]; omega
        have hM2 : M + 1 = (l + 1) + (d + 1) := by dsimp [M]; omega
        dsimp [A_l, q]
        simp only [div_pow, mul_pow, inv_pow]
        rw [hM2, hM1, pow_add, pow_add]
        field_simp [hn_pos.ne', h1u_pos.ne']
        ring
      have hbase := (tsum_choose_add_pow hu0 hu1 M).mul_left ((l : ℝ) ^ M * p ^ l / n ^ (d + 1))
      rw [hc] at hbase
      refine hbase.congr_fun fun m ↦ ?_
      dsimp [g]
      rw [ite_eq_left_iff.mpr (fun h ↦ (h (Nat.le_add_left M m)).elim), Nat.add_sub_cancel]
      have hx_eq : (x : ℝ) = n * p := by dsimp [p]; field_simp [hn_pos.ne']
      have hpow_n : n ^ (m + M) = n ^ l * n ^ m * n ^ (d + 1) := by
        rw [show m + M = l + m + (d + 1) by omega, pow_add, pow_add]
      rw [hx_eq, mul_pow, mul_pow, hpow_n]
      field_simp [hn_pos.ne']
      dsimp [M]; ring
    have hzero : ∑ r ∈ Finset.range M, g d r = 0 := Finset.sum_eq_zero fun r hr ↦ by
      dsimp [g]; exact ite_eq_right_iff.mpr fun h ↦ ((not_le.mpr (Finset.mem_range.mp hr)) h).elim
    have hres := hshift.sum_range_add (k := M) (f := g d)
    rwa [hzero, zero_add] at hres
  have houter : HasSum (fun d : ℕ ↦ A_l * q ^ (d + 1)) (A_l * (q * (1 - q)⁻¹)) := by
    have hgeom := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (A_l * q)
    rw [mul_assoc] at hgeom
    exact hgeom.congr_fun fun d ↦ by rw [mul_assoc, ← pow_succ']
  have hprod_sum : Summable (fun p : ℕ × ℕ ↦ g p.1 p.2) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun d ↦ (hg_col d).summable, ?_⟩
    rw [show (fun d : ℕ ↦ ∑' r, g d r) = fun d : ℕ ↦ A_l * q ^ (d + 1) from
      funext fun d ↦ (hg_col d).tsum_eq]
    exact houter.summable
  have hprod_symm : Summable (fun p : ℕ × ℕ ↦ g p.2 p.1) := hprod_sum.prod_symm
  have hsymm_parts := (summable_prod_of_nonneg fun p : ℕ × ℕ ↦ hg_nonneg p.swap).mp hprod_symm
  have hcomm : ∑' r : ℕ, ∑' d : ℕ, g d r = ∑' d : ℕ, ∑' r : ℕ, g d r := by
    rw [← hprod_symm.tsum_prod' hsymm_parts.1, ← hprod_sum.tsum_prod' fun d ↦ (hg_col d).summable]
    exact (Equiv.prodComm ℕ ℕ).tsum_eq fun p : ℕ × ℕ ↦ g p.1 p.2
  have hrow_eq : ∀ r : ℕ,
      (∑' d : ℕ, g d r) = ∑ M ∈ Finset.Icc (l + 1) r,
        ((r.choose M : ℝ) * (l : ℝ) ^ M * (x : ℝ) ^ l * (n * u) ^ (r - M)) / n ^ r := fun r ↦ by
    rw [tsum_eq_sum (s := Finset.range (r + 1)) fun d hd ↦ by
      have hgt : ¬ l + 1 + d ≤ r := by rw [Finset.mem_range] at hd; omega
      dsimp [g]; exact ite_eq_right_iff.mpr fun h ↦ (hgt h).elim]
    have hfilt : ∑ d ∈ Finset.range (r + 1), g d r =
        ∑ d ∈ (Finset.range (r + 1)).filter (fun d ↦ l + 1 + d ≤ r),
          ((r.choose (l + 1 + d) : ℝ) * (l : ℝ) ^ (l + 1 + d) * (x : ℝ) ^ l *
            (n * u) ^ (r - (l + 1 + d))) / n ^ r := by rw [Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_bij (fun d _ ↦ l + 1 + d)
      (fun d hd ↦ Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_filter.mp hd).2⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun M hM ↦ ⟨M - (l + 1), Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hM; omega),
         by rw [Finset.mem_Icc] at hM; omega⟩,
        by rw [Finset.mem_Icc] at hM; omega⟩)
      (fun _ _ ↦ rfl)
  refine ⟨∑' d : ℕ, ∑' r : ℕ, g d r, ?_, ?_⟩
  · have hhs : HasSum (fun r : ℕ ↦ ∑' d : ℕ, g d r) (∑' d : ℕ, ∑' r : ℕ, g d r) := by
      rw [← hcomm]; exact hsymm_parts.2.hasSum
    exact hhs.congr_fun fun r ↦ (hrow_eq r).symm
  · have hts_eq : (∑' d : ℕ, ∑' r : ℕ, g d r) = A_l * (q * (1 - q)⁻¹) := by
      simp_rw [fun d ↦ (hg_col d).tsum_eq]; exact houter.tsum_eq
    rw [hts_eq]
    have hinv_le : (1 - q)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have hAl0 : 0 ≤ A_l := by dsimp [A_l]; positivity
    calc A_l * (q * (1 - q)⁻¹)
        ≤ A_l * (q * 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_le hq0) hAl0
      _ = (l : ℝ) ^ l * p ^ l / (1 - u) ^ (l + 1) * (2 * (l : ℝ) / (n * (1 - u))) := by
          dsimp [A_l, q]; ring

/-- Strand-level finite-`(x, y)` upper bound for `G_k(x, y)`: for any recovery-complete
`gkRepMatrix β exps y` with `2 ≤ k`, `1 ≤ x`, `1 ≤ y`, `β ≠ 0`, and
`n * (1 - caseIIU k l p P) ≥ 2 * l`, `(tauExpMatrix (gkRepMatrix β exps y) i).toReal` is bounded
by `generalStrandBound k p P` plus the explicit `O(1 / n)` tree-excess tail. -/
theorem toReal_tauExpMatrix_gkRep_le_generalStrandBound_add {F : Type*} [Field F]
    {k x y : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x) (hy : 1 ≤ y) {β : F} (hβ : β ≠ 0)
    {exps : PairIdx k × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (hn_large : ∀ l ∈ Finset.Ico 1 k,
      (2 * l : ℝ) ≤ (k * y + k.choose 2 * x : ℝ) *
        (1 - caseIIU k l ((x : ℝ) / (k * y + k.choose 2 * x))
          ((y : ℝ) / (k * y + k.choose 2 * x))))
    (i : Fin k) :
    let n : ℝ := (k * y + k.choose 2 * x : ℕ)
    let p : ℝ := (x : ℝ) / n
    let P : ℝ := (y : ℝ) / n
    (tauExpMatrix (gkRepMatrix β exps y) i).toReal ≤
      generalStrandBound k p P +
        ∑ l ∈ Finset.Ico 1 k,
          ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (l : ℝ) ^ l * p ^ l /
            (1 - caseIIU k l p P) ^ (l + 1) *
            (2 * (l : ℝ) / (n * (1 - caseIIU k l p P))) := by
  intro n p P
  let N := k * y + k.choose 2 * x
  have hNpos : 0 < N := by have := Nat.mul_pos (by omega : 0 < k) hy; omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hNpos
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hP0 : 0 ≤ P := by dsimp [P]; positivity
  have hsum : (k : ℝ) * P + (k.choose 2 : ℝ) * p = 1 := by
    dsimp [p, P]; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_one_iff_eq hn_pos.ne']
    dsimp [n]; push_cast; ring
  obtain ⟨htau_eq, htau_sum⟩ := toReal_tauExpMatrix_eq_tsum_badTuples (by omega) hy hβ hrc i
  have hex_fun : ∀ l ∈ Finset.Ico 1 k, ∃ S : ℝ, HasSum
      (fun r : ℕ ↦ ∑ M ∈ Finset.Icc (l + 1) r,
        ((r.choose M : ℝ) * (l : ℝ) ^ M * (x : ℝ) ^ l * (n * caseIIU k l p P) ^ (r - M)) /
          n ^ r) S ∧
      S ≤ (l : ℝ) ^ l * p ^ l / (1 - caseIIU k l p P) ^ (l + 1) *
        (2 * (l : ℝ) / (n * (1 - caseIIU k l p P))) := fun l hl ↦ by
    rw [Finset.mem_Ico] at hl
    exact excessTerm_hasSum_le hk hx hy hl.1 hl.2 (hn_large l (Finset.mem_Ico.mpr hl))
  let S_of : ℕ → ℝ := fun l ↦ if hl : l ∈ Finset.Ico 1 k then (hex_fun l hl).choose else 0
  have hS_hasSum : ∀ l ∈ Finset.Ico 1 k, HasSum
      (fun r : ℕ ↦ ∑ M ∈ Finset.Icc (l + 1) r,
        ((r.choose M : ℝ) * (l : ℝ) ^ M * (x : ℝ) ^ l * (n * caseIIU k l p P) ^ (r - M)) /
          n ^ r) (S_of l) := fun l hl ↦ by
    dsimp [S_of]; rw [dite_eq_left hl]; exact (hex_fun l hl).choose_spec.1
  have hS_le : ∀ l ∈ Finset.Ico 1 k, S_of l ≤
      (l : ℝ) ^ l * p ^ l / (1 - caseIIU k l p P) ^ (l + 1) *
        (2 * (l : ℝ) / (n * (1 - caseIIU k l p P))) := fun l hl ↦ by
    dsimp [S_of]; rw [dite_eq_left hl]; exact (hex_fun l hl).choose_spec.2
  let f₀ : ℕ → ℝ := fun r ↦ if r = 0 then 1 else if r = 1 then 1 - P else 0
  let f₁ : ℕ → ℝ := fun r ↦ if 2 ≤ r then (1 - (k - 1 : ℝ) * p - P) ^ r else 0
  let f₂ : ℕ → ℝ := fun r ↦ if 2 ≤ r then
    ∑ l ∈ Finset.Ico 1 k,
      ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (Nat.factorial l : ℝ) *
        (r.choose l : ℝ) * p ^ l * (caseIIU k l p P) ^ (r - l)
    else 0
  let f₃ : ℕ → ℝ := fun r ↦
    ∑ l ∈ Finset.Ico 1 k, ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) *
      ∑ M ∈ Finset.Icc (l + 1) r,
        ((r.choose M : ℝ) * (l : ℝ) ^ M * (x : ℝ) ^ l * (n * caseIIU k l p P) ^ (r - M)) /
          n ^ r
  have hf₀ : HasSum f₀ (1 + (1 - P)) := by
    have hfin : ∀ r ∉ ({0, 1} : Finset ℕ), f₀ r = 0 := fun r hr ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr; simp [f₀, hr.1, hr.2]
    simpa [f₀] using hasSum_sum_of_ne_finset_zero hfin
  have hf₃ : HasSum f₃ (∑ l ∈ Finset.Ico 1 k,
      ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * S_of l) :=
    hasSum_sum fun l hl ↦ (hS_hasSum l hl).mul_left _
  have hS_total : (∑ l ∈ Finset.Ico 1 k,
      ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * S_of l) ≤
      ∑ l ∈ Finset.Ico 1 k,
        ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (l : ℝ) ^ l * p ^ l /
          (1 - caseIIU k l p P) ^ (l + 1) *
          (2 * (l : ℝ) / (n * (1 - caseIIU k l p P))) := by
    refine Finset.sum_le_sum fun l hl ↦ ?_
    have hcoef : 0 ≤ ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) := by positivity
    exact (mul_le_mul_of_nonneg_left (hS_le l hl) hcoef).trans_eq (by ring)
  have hbound : ∀ r : ℕ,
      ((badTuples k x y r i).card : ℝ) / (N : ℝ) ^ r ≤ f₀ r + f₁ r + f₂ r + f₃ r := by
    intro r
    rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
    · obtain rfl : r = 0 := by omega
      have h3 : f₃ 0 = 0 := Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.Icc_eq_empty (by have := (Finset.mem_Ico.mp hl).1; omega)]; simp
      simp [badTuples_zero_card, f₀, f₁, f₂, h3]
    · have hy_le : y ≤ N :=
        (Nat.le_mul_of_pos_left y (by omega : 0 < k)).trans (Nat.le_add_right _ _)
      have hLHS : ((N - y : ℕ) : ℝ) / (N : ℝ) ^ 1 = 1 - P := by
        rw [pow_one, Nat.cast_sub hy_le, sub_div, div_self hn_pos.ne']
      have h3 : f₃ 1 = 0 := Finset.sum_eq_zero fun l hl ↦ by
        rw [Finset.Icc_eq_empty (by have := (Finset.mem_Ico.mp hl).1; omega)]; simp
      rw [badTuples_one_card]; change ((N - y : ℕ) : ℝ) / (N : ℝ) ^ 1 ≤ _
      rw [hLHS]; simp [f₀, f₁, f₂, h3]
    · have h0 : f₀ r = 0 := by dsimp [f₀]; simp [show r ≠ 0 by omega, show r ≠ 1 by omega]
      have hreal_le : ((badTuples k x y r i).card : ℝ) ≤ _ :=
        Nat.cast_le.mpr (badTuples_ge_two_card_le (r := r) i)
      push_cast at hreal_le
      have hdiv_le : ((badTuples k x y r i).card : ℝ) / n ^ r ≤
          ((safeColsII x y {i}).card : ℝ) ^ r / n ^ r +
            ∑ l ∈ Finset.Ico 1 k, ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) *
              ((r.choose l : ℝ) * (l.factorial : ℝ) * (x : ℝ) ^ l *
                (((k - l - 1).choose 2 : ℝ) * (x : ℝ) +
                  ((k - l - 1 : ℕ) : ℝ) * (y : ℝ)) ^ (r - l) / n ^ r +
              ∑ M ∈ Finset.Icc (l + 1) r, (r.choose M : ℝ) * (l : ℝ) ^ M * (x : ℝ) ^ l *
                (((k - l - 1).choose 2 : ℝ) * (x : ℝ) +
                  ((k - l - 1 : ℕ) : ℝ) * (y : ℝ)) ^ (r - M) / n ^ r) := by
        refine (div_le_div_of_nonneg_right hreal_le (by positivity)).trans_eq ?_
        simp only [add_div, Finset.sum_div]; congr 1
        exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_div_assoc, add_div, Finset.sum_div]
      have hsafe1 : ((safeColsII x y {i}).card : ℝ) ^ r / n ^ r = f₁ r := by
        rw [safeColsII_singleton_card (by omega)]
        have hk1 : k - 1 ≤ k.choose 2 := by
          rw [Nat.choose_two_right]; have := Nat.mul_le_mul_right (k - 1) hk; omega
        have hsub_le : (k - 1) * x + y ≤ N := by
          have := Nat.mul_le_mul_right x hk1; have := Nat.le_mul_of_pos_left y (by omega : 0 < k)
          omega
        have hval : (((N - ((k - 1) * x + y) : ℕ) : ℝ) / n) = 1 - (k - 1 : ℝ) * p - P := by
          rw [Nat.cast_sub hsub_le]; push_cast; dsimp [p, P]
          rw [← show ((k - 1 : ℕ) : ℝ) = (k - 1 : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one]]
          field_simp [hn_pos.ne']; dsimp [n, N]; push_cast; ring
        rw [← div_pow, hval]; simp [f₁, hr2]
      have hterm2 : ∀ l ∈ Finset.Ico 1 k,
          ((k - l - 1).choose 2 : ℝ) * (x : ℝ) + ((k - l - 1 : ℕ) : ℝ) * (y : ℝ) =
            n * caseIIU k l p P := fun l hl ↦ by
        rw [caseIIU_eq_natCast (Finset.mem_Ico.mp hl).2]; dsimp [p, P]; field_simp [hn_pos.ne']
      have hsum_split :
          (∑ l ∈ Finset.Ico 1 k, ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) *
            ((r.choose l : ℝ) * (l.factorial : ℝ) * (x : ℝ) ^ l *
              (((k - l - 1).choose 2 : ℝ) * (x : ℝ) +
                ((k - l - 1 : ℕ) : ℝ) * (y : ℝ)) ^ (r - l) / n ^ r +
            ∑ M ∈ Finset.Icc (l + 1) r, (r.choose M : ℝ) * (l : ℝ) ^ M * (x : ℝ) ^ l *
              (((k - l - 1).choose 2 : ℝ) * (x : ℝ) +
                ((k - l - 1 : ℕ) : ℝ) * (y : ℝ)) ^ (r - M) / n ^ r)) = f₂ r + f₃ r := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        have hr2' : 2 ≤ r := hr2
        congr 1
        · dsimp [f₂]; rw [ite_eq_left_iff.mpr (fun h ↦ (h hr2').elim)]
          refine Finset.sum_congr rfl fun l hl ↦ ?_
          rw [hterm2 l hl]
          by_cases hlr : l ≤ r
          · have hx_eq : (x : ℝ) = n * p := by dsimp [p]; field_simp [hn_pos.ne']
            have hpow_n : n ^ r = n ^ l * n ^ (r - l) := by rw [← pow_add, Nat.add_sub_of_le hlr]
            rw [hx_eq, mul_pow, mul_pow, hpow_n]; field_simp [hn_pos.ne']
          · rw [Nat.choose_eq_zero_of_lt (not_le.mp hlr)]; simp
        · exact Finset.sum_congr rfl fun l hl ↦ by rw [hterm2 l hl]
      rw [hsafe1, hsum_split] at hdiv_le
      simpa [h0, add_assoc] using hdiv_le
  have htot := ((hf₀.add (hasSum_caseIExp hk hp0 hP0 hsum)).add
    (hasSum_caseIIExp hk hp0 hP0 hsum)).add hf₃
  have hts_le : (tauExpMatrix (gkRepMatrix β exps y) i).toReal ≤
      generalStrandBound k p P +
        ∑ l ∈ Finset.Ico 1 k, ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * S_of l := by
    rw [generalStrandBound_def, htau_eq]
    exact (htau_sum.tsum_le_tsum hbound htot.summable).trans_eq htot.tsum_eq
  exact hts_le.trans (add_le_add le_rfl hS_total)

/-- Finite-`(x, y)` tree-decomposition upper bound on `(TmaxMatrix (gkRepMatrix β exps y)).toReal`:
for any recovery-complete `gkRepMatrix β exps y` with `2 ≤ k`, `1 ≤ x`, `1 ≤ y`, `β ≠ 0`, and
`n * (1 - caseIIU k l p P) ≥ 2 * l`, the worst-case expected read count is bounded by
`generalStrandBound k p P` plus the explicit `O(1 / n)` geometric excess tail. -/
theorem toReal_TmaxMatrix_gkRep_le_generalStrandBound_add {F : Type*} [Field F]
    {k x y : ℕ} (hk : 2 ≤ k) (hx : 1 ≤ x) (hy : 1 ≤ y) {β : F} (hβ : β ≠ 0)
    {exps : PairIdx k × Fin x → ℕ}
    (hrc : IsRecoveryComplete (gkRepMatrix β exps y))
    (hn_large : ∀ l ∈ Finset.Ico 1 k,
      (2 * l : ℝ) ≤ (k * y + k.choose 2 * x : ℝ) *
        (1 - caseIIU k l ((x : ℝ) / (k * y + k.choose 2 * x))
          ((y : ℝ) / (k * y + k.choose 2 * x)))) :
    let n : ℝ := (k * y + k.choose 2 * x : ℕ)
    let p : ℝ := (x : ℝ) / n
    let P : ℝ := (y : ℝ) / n
    (TmaxMatrix (gkRepMatrix β exps y)).toReal ≤
      generalStrandBound k p P +
        ∑ l ∈ Finset.Ico 1 k,
          ((k - 1).choose l : ℝ) * (l + 1 : ℝ) ^ (l - 1) * (l : ℝ) ^ l * p ^ l /
            (1 - caseIIU k l p P) ^ (l + 1) *
            (2 * (l : ℝ) / (n * (1 - caseIIU k l p P))) := by
  have : NeZero k := ⟨by omega⟩
  rw [toReal_TmaxMatrix_eq_sup (rank_gkRepMatrix_of_pos β exps hy), Finset.sup'_le_iff]
  intro i _
  exact toReal_tauExpMatrix_gkRep_le_generalStrandBound_add hk hx hy hβ hrc hn_large i

end Papers.arxiv_2501_12274
