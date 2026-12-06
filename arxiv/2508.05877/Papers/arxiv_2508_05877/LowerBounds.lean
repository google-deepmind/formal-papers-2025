module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2508_05877.Defs
public import Papers.arxiv_2508_05877.ORRecourse

import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Dynamic-Programming Lower Bounds for OR Recourse and E-Cuts

Dynamic-programming allocation lower bounds on the Optimal Restocking (OR) recourse function over
route partitions of a customer set `S` (S-cuts) and edge-restricted route partitions (E-cuts).

## Main declarations

- **DP allocation**: `Papers.arxiv_2508_05877.dpAlloc`,
  `Papers.arxiv_2508_05877.dpAlloc_one`, `Papers.arxiv_2508_05877.dpAlloc_le_sum`.
- **Tail ordering & minimum action costs**: `Papers.arxiv_2508_05877.tailSet`,
  `Papers.arxiv_2508_05877.tailEdges`, `Papers.arxiv_2508_05877.edgePreventiveCost`,
  `Papers.arxiv_2508_05877.minFailureCostFrom`,
  `Papers.arxiv_2508_05877.minPreventiveCostFromEdges`,
  `Papers.arxiv_2508_05877.minPreventiveCostFrom`,
  `Papers.arxiv_2508_05877.minRecourseActionCostFromEdges`,
  `Papers.arxiv_2508_05877.minRecourseActionCostFrom`,
  `Papers.arxiv_2508_05877.exists_reindex_isPathPartition`.
- **General lower bound ($\mathcal{L}^1_S$, $\mathcal{L}^1_{E_S}$)**:
  `Papers.arxiv_2508_05877.orOrientedRecourse_ge_actionCost_mul_prob_gt`,
  `Papers.arxiv_2508_05877.orRecourse_ge_actionCost_mul_prob_gt`,
  `Papers.arxiv_2508_05877.minRecoursePartitionEdges`,
  `Papers.arxiv_2508_05877.lb1_edgeSubset_lower_bound`,
  `Papers.arxiv_2508_05877.lb1_general_lower_bound`,
  `Papers.arxiv_2508_05877.lb1_edgeSubset_lower_bound_nat`,
  `Papers.arxiv_2508_05877.lb1_general_lower_bound_nat`.
- **Poisson subcustomer lower bound ($\mathcal{L}^2_S$, $\mathcal{L}^2_{E_S}$)**:
  `Papers.arxiv_2508_05877.subcustomerProceed`,
  `Papers.arxiv_2508_05877.subcustomerCostToGo`,
  `Papers.arxiv_2508_05877.subcustomerProceed_zero_sub_full_le`,
  `Papers.arxiv_2508_05877.subcustomerCostToGo_antitoneOn`,
  `Papers.arxiv_2508_05877.subcustomerCostToGo_le_orOrientedRecourse`,
  `Papers.arxiv_2508_05877.subcustomerCostToGo_le_orRecourse`,
  `Papers.arxiv_2508_05877.lb2_edgeSubset_lower_bound`,
  `Papers.arxiv_2508_05877.lb2_poisson_lower_bound`,
  `Papers.arxiv_2508_05877.lb2_edgeSubset_lower_bound_nat`,
  `Papers.arxiv_2508_05877.lb2_poisson_lower_bound_nat`.

## Source correspondence

- `main_v2.tex`:
  - Section 5.5: DP allocation formulation Eqs. (5.6)--(5.10), general lower bound
    (Proposition 5), and Poisson subcustomer lower bound (Proposition 6).
  - Section 5.1: edge-restricted path partitions
    $\bar{\Pi}(E_S, m)$ and bounds $\mathcal{L}^1_{E_S}$, $\mathcal{L}^2_{E_S}$ with
    $c^P_e = +\infty$ (`⊤`) off $E_S$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### 1. Dynamic-programming allocation lower bound -/

section DPAlloc

/-- Dynamic-programming allocation function $G_k(\bar{d})$ giving the minimum cost of assigning
`d` demand groups across vehicles `0, ..., k - 1`, each capped at `nBar` groups, taking `⊤` when
infeasible. -/
@[expose]
noncomputable def dpAlloc (g : ℕ → ℕ → ℝ) (nBar : ℕ) : ℕ → ℕ → WithTop ℝ
  | 0, d => if d = 0 then (0 : ℝ) else ⊤
  | k + 1, d =>
    (Finset.range (min d nBar + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
      fun y ↦ (g k y : WithTop ℝ) + dpAlloc g nBar k (d - y)

@[simp]
lemma dpAlloc_zero (g : ℕ → ℕ → ℝ) (nBar d : ℕ) :
    dpAlloc g nBar 0 d = if d = 0 then (0 : WithTop ℝ) else ⊤ :=
  rfl

lemma dpAlloc_succ (g : ℕ → ℕ → ℝ) (nBar k d : ℕ) :
    dpAlloc g nBar (k + 1) d =
      (Finset.range (min d nBar + 1)).inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
        fun y ↦ (g k y : WithTop ℝ) + dpAlloc g nBar k (d - y) :=
  rfl

lemma dpAlloc_one (g : ℕ → ℕ → ℝ) (nBar d : ℕ) :
    dpAlloc g nBar 1 d = if d ≤ nBar then (g 0 d : WithTop ℝ) else ⊤ := by
  rw [dpAlloc_succ]
  split_ifs with hd
  · rw [min_eq_left hd]
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun y hy ↦ ?_)
    · refine le_trans (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self d))) ?_
      simp
    · have hyd : y ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
      rcases eq_or_lt_of_le hyd with rfl | hlt
      · simp
      · have hne : d - y ≠ 0 := by omega
        simp [hne]
  · have hnd : nBar < d := lt_of_not_ge hd
    rw [min_eq_right hnd.le]
    refine le_antisymm le_top (Finset.le_inf' _ _ fun y hy ↦ ?_)
    have hyn : y ≤ nBar := Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)
    have hne : d - y ≠ 0 := by omega
    simp [hne]

/-- Any feasible assignment `n : Fin m → ℕ` with `n k ≤ nBar` and `∑ k, n k = Dbar` has objective
value at least `dpAlloc g nBar m Dbar`. -/
theorem dpAlloc_le_sum (g : ℕ → ℕ → ℝ) (nBar m Dbar : ℕ) (n : Fin m → ℕ)
    (hn_le : ∀ k, n k ≤ nBar) (hn_sum : ∑ k : Fin m, n k = Dbar) :
    dpAlloc g nBar m Dbar ≤ ((∑ k : Fin m, g k.1 (n k) : ℝ) : WithTop ℝ) := by
  induction m generalizing Dbar with
  | zero =>
    have hD : Dbar = 0 := by simpa using hn_sum.symm
    subst hD
    simp
  | succ m ih =>
    let y : ℕ := n (Fin.last m)
    have hsplit : (∑ k : Fin m, n k.castSucc) + y = Dbar := by
      simpa [y, Fin.sum_univ_castSucc] using hn_sum
    have hy_le_D : y ≤ Dbar := by omega
    have hy_le_nBar : y ≤ nBar := hn_le (Fin.last m)
    have hy_mem : y ∈ Finset.range (min Dbar nBar + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (le_min hy_le_D hy_le_nBar))
    have ih_m := ih (Dbar - y) (fun k ↦ n k.castSucc) (fun k ↦ hn_le k.castSucc) (by omega)
    have hle := Finset.inf'_le
      (fun z ↦ (g m z : WithTop ℝ) + dpAlloc g nBar m (Dbar - z)) hy_mem
    rw [← dpAlloc_succ] at hle
    refine le_trans hle ?_
    have hsum_cast : (∑ k : Fin (m + 1), g k.1 (n k) : ℝ) =
        (g m y) + ∑ k : Fin m, g k.1 (n k.castSucc) := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, y]
      ring
    rw [hsum_cast, WithTop.coe_add]
    exact add_le_add_right (by simpa [Fin.val_castSucc] using ih_m) _

lemma dpAlloc_mono_fn {g₁ g₂ : ℕ → ℕ → ℝ} {nBar : ℕ}
    (hg : ∀ k y, y ≤ nBar → g₁ k y ≤ g₂ k y) (m d : ℕ) :
    dpAlloc g₁ nBar m d ≤ dpAlloc g₂ nBar m d := by
  induction m generalizing d with
  | zero => exact le_rfl
  | succ m ih =>
    rw [dpAlloc_succ, dpAlloc_succ]
    refine Finset.le_inf' _ _ fun y hy ↦ ?_
    have hy_le : y ≤ nBar :=
      le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hy)) (min_le_right _ _)
    refine le_trans (Finset.inf'_le _ hy) ?_
    exact add_le_add (WithTop.coe_le_coe.mpr (hg m y hy_le)) (ih (d - y))

end DPAlloc

/-! ### 2. Vehicle ordering, accessible tail sets, and partition re-indexing -/

section TailOrdering

/-- Customers in `S` whose index under `ord : Fin S.card ≃ S` is at least `k`. -/
@[expose] noncomputable def tailSet {ι : Type*} (S : Finset ι) (ord : Fin S.card ≃ S)
    (k : ℕ) : Finset ι :=
  let _ : DecidablePred (fun i ↦ ∃ hi : i ∈ S, k ≤ (ord.symm ⟨i, hi⟩).1) := Classical.decPred _
  S.filter (fun i ↦ ∃ hi : i ∈ S, k ≤ (ord.symm ⟨i, hi⟩).1)

lemma tailSet_def {ι : Type*} (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) :
    tailSet S ord k =
      let _ : DecidablePred (fun i ↦ ∃ hi : i ∈ S, k ≤ (ord.symm ⟨i, hi⟩).1) :=
        Classical.decPred _
      S.filter (fun i ↦ ∃ hi : i ∈ S, k ≤ (ord.symm ⟨i, hi⟩).1) :=
  rfl

@[simp, grind =]
lemma mem_tailSet_iff {ι : Type*} {S : Finset ι} {ord : Fin S.card ≃ S} {k : ℕ} {i : ι} :
    i ∈ tailSet S ord k ↔ ∃ hi : i ∈ S, k ≤ (ord.symm ⟨i, hi⟩).1 := by
  classical
  simp only [tailSet_def, Finset.mem_filter]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun ⟨hi, hk⟩ ↦ ⟨hi, hi, hk⟩⟩

lemma tailSet_subset {ι : Type*} (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) :
    tailSet S ord k ⊆ S := fun _ hi ↦ (mem_tailSet_iff.mp hi).1

lemma tailSet_antitone {ι : Type*} (S : Finset ι) (ord : Fin S.card ≃ S) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : tailSet S ord k₂ ⊆ tailSet S ord k₁ := by
  intro i hi
  rcases mem_tailSet_iff.mp hi with ⟨hiS, hle⟩
  exact mem_tailSet_iff.mpr ⟨hiS, hk.trans hle⟩

lemma tailSet_nonempty {ι : Type*} {S : Finset ι} (ord : Fin S.card ≃ S) {k : ℕ}
    (hk : k < S.card) : (tailSet S ord k).Nonempty := by
  refine ⟨(ord ⟨k, hk⟩).1, mem_tailSet_iff.mpr ⟨(ord ⟨k, hk⟩).2, ?_⟩⟩
  have heq : (⟨(ord ⟨k, hk⟩).1, (ord ⟨k, hk⟩).2⟩ : S) = ord ⟨k, hk⟩ := rfl
  rw [heq, ord.symm_apply_apply]

/-- Preventive restocking cost of an undirected edge `e : Sym2 (Option ι)`. -/
@[expose] def edgePreventiveCost {ι : Type*} (c : MetricCost ι) (bP : ℝ) : Sym2 (Option ι) → ℝ :=
  Sym2.lift ⟨fun u v ↦ preventiveCost c bP u v, fun u v ↦ preventiveCost_symm c bP u v⟩

@[simp]
lemma edgePreventiveCost_mk {ι : Type*} (c : MetricCost ι) (bP : ℝ) (u v : Option ι) :
    edgePreventiveCost c bP s(u, v) = preventiveCost c bP u v :=
  rfl

lemma edgePreventiveCost_nonneg {ι : Type*} (c : MetricCost ι) {bP : ℝ} (hbP : 0 ≤ bP)
    (e : Sym2 (Option ι)) : 0 ≤ edgePreventiveCost c bP e := by
  induction e using Sym2.ind with
  | _ u v => exact preventiveCost_nonneg c hbP u v

/-- Minimum failure recourse cost $c^F_{(k)}$ among customers in `tailSet S ord k` (defaulting to
`0` when the tail set is empty). -/
@[expose] noncomputable def minFailureCostFrom {ι : Type*} (c : MetricCost ι) (bF : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) : ℝ :=
  let T := tailSet S ord k
  if h : T.Nonempty then T.inf' h (failureCost c bF) else 0

lemma minFailureCostFrom_def {ι : Type*} (c : MetricCost ι) (bF : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) :
    minFailureCostFrom c bF S ord k =
      if h : (tailSet S ord k).Nonempty then (tailSet S ord k).inf' h (failureCost c bF)
      else 0 :=
  rfl

lemma minFailureCostFrom_nonneg {ι : Type*} (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF)
    (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) :
    0 ≤ minFailureCostFrom c bF S ord k := by
  rw [minFailureCostFrom_def]
  split_ifs with h
  · exact (Finset.le_inf'_iff _ _).mpr fun i _ ↦ failureCost_nonneg c hbF i
  · exact le_rfl

lemma minFailureCostFrom_le_of_mem {ι : Type*} (c : MetricCost ι) (bF : ℝ)
    {S : Finset ι} {ord : Fin S.card ≃ S} {k : ℕ} {i : ι} (hi : i ∈ tailSet S ord k) :
    minFailureCostFrom c bF S ord k ≤ failureCost c bF i := by
  rw [minFailureCostFrom_def]
  split_ifs with h
  · exact Finset.inf'_le _ hi
  · exact absurd ⟨i, hi⟩ h

/-- Edges in `E_S` with both endpoints in `tailSet S ord k`. -/
@[expose] noncomputable def tailEdges {ι : Type*} (S : Finset ι) (ord : Fin S.card ≃ S)
    (E_S : Finset (Sym2 (Option ι))) (k : ℕ) : Finset (Sym2 (Option ι)) :=
  let _ : DecidablePred (· ∈ edgeSetOf (tailSet S ord k)) := Classical.decPred _
  E_S.filter (· ∈ edgeSetOf (tailSet S ord k))

@[simp]
lemma mem_tailEdges_iff {ι : Type*} {S : Finset ι} {ord : Fin S.card ≃ S}
    {E_S : Finset (Sym2 (Option ι))} {k : ℕ} {e : Sym2 (Option ι)} :
    e ∈ tailEdges S ord E_S k ↔ e ∈ E_S ∧ e ∈ edgeSetOf (tailSet S ord k) := by
  classical
  simp [tailEdges]

/-- Minimum preventive restocking cost among edges in `E_S` whose endpoints both lie in
`tailSet S ord k`, taking `⊤` when no such edge exists. -/
@[expose] noncomputable def minPreventiveCostFromEdges {ι : Type*} (c : MetricCost ι) (bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι)))
    (k : ℕ) : WithTop ℝ :=
  let Ek := tailEdges S ord E_S k
  if h : Ek.Nonempty then ((Ek.inf' h (edgePreventiveCost c bP) : ℝ) : WithTop ℝ) else ⊤

lemma minPreventiveCostFromEdges_def {ι : Type*} (c : MetricCost ι) (bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (k : ℕ) :
    minPreventiveCostFromEdges c bP S ord E_S k =
      if h : (tailEdges S ord E_S k).Nonempty then
        (((tailEdges S ord E_S k).inf' h (edgePreventiveCost c bP) : ℝ) : WithTop ℝ)
      else ⊤ :=
  rfl

lemma minPreventiveCostFromEdges_nonneg {ι : Type*} (c : MetricCost ι) {bP : ℝ} (hbP : 0 ≤ bP)
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (k : ℕ) :
    ∀ cp : ℝ, minPreventiveCostFromEdges c bP S ord E_S k = (cp : WithTop ℝ) → 0 ≤ cp := by
  intro cp hcp
  rw [minPreventiveCostFromEdges_def] at hcp
  split_ifs at hcp with h
  · rw [← WithTop.coe_inj.mp hcp]
    exact (Finset.le_inf'_iff _ _).mpr fun e _ ↦ edgePreventiveCost_nonneg c hbP e
  · exact absurd hcp WithTop.top_ne_coe

lemma minPreventiveCostFromEdges_le_of_mem {ι : Type*} (c : MetricCost ι) (bP : ℝ)
    {S : Finset ι} {ord : Fin S.card ≃ S} {E_S : Finset (Sym2 (Option ι))} {k : ℕ}
    {e : Sym2 (Option ι)} (heE : e ∈ E_S) (heT : e ∈ edgeSetOf (tailSet S ord k)) :
    minPreventiveCostFromEdges c bP S ord E_S k ≤ (edgePreventiveCost c bP e : WithTop ℝ) := by
  have he : e ∈ tailEdges S ord E_S k := mem_tailEdges_iff.mpr ⟨heE, heT⟩
  rw [minPreventiveCostFromEdges_def]
  split_ifs with h
  · exact WithTop.coe_le_coe.mpr (Finset.inf'_le _ he)
  · exact absurd ⟨e, he⟩ h

private lemma minPreventiveCostFromEdges_le_of_tailEdges_subset {ι : Type*} (c : MetricCost ι)
    (bP : ℝ) (S : Finset ι) (ord : Fin S.card ≃ S) {E₁ E₂ : Finset (Sym2 (Option ι))} {k : ℕ}
    (hsub : tailEdges S ord E₁ k ⊆ tailEdges S ord E₂ k) :
    minPreventiveCostFromEdges c bP S ord E₂ k ≤ minPreventiveCostFromEdges c bP S ord E₁ k := by
  rw [minPreventiveCostFromEdges_def, minPreventiveCostFromEdges_def]
  split_ifs with h₂ h₁ h₁
  · exact WithTop.coe_le_coe.mpr
      ((Finset.le_inf'_iff _ _).mpr fun e he ↦ Finset.inf'_le _ (hsub he))
  · exact le_top
  · obtain ⟨e, he⟩ := h₁
    exact absurd ⟨e, hsub he⟩ h₂
  · exact le_rfl

lemma minPreventiveCostFromEdges_anti {ι : Type*} (c : MetricCost ι) (bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) {E₁ E₂ : Finset (Sym2 (Option ι))}
    (hE : E₁ ⊆ E₂) (k : ℕ) :
    minPreventiveCostFromEdges c bP S ord E₂ k ≤ minPreventiveCostFromEdges c bP S ord E₁ k :=
  minPreventiveCostFromEdges_le_of_tailEdges_subset c bP S ord fun _ he ↦
    mem_tailEdges_iff.mpr ⟨hE (mem_tailEdges_iff.mp he).1, (mem_tailEdges_iff.mp he).2⟩

/-- Minimum preventive restocking cost $c^P_{(k)}$ over non-diagonal customer edges in `E(S)`
with both endpoints in `tailSet S ord k`, taking `⊤` when no such edge exists. -/
@[expose] noncomputable def minPreventiveCostFrom {ι : Type*} (c : MetricCost ι) (bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) : WithTop ℝ :=
  minPreventiveCostFromEdges c bP S ord (edgeSetOf S) k

lemma minPreventiveCostFrom_def {ι : Type*} (c : MetricCost ι) (bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) :
    minPreventiveCostFrom c bP S ord k =
      minPreventiveCostFromEdges c bP S ord (edgeSetOf S) k :=
  rfl

lemma minPreventiveCostFrom_nonneg {ι : Type*} (c : MetricCost ι) {bP : ℝ} (hbP : 0 ≤ bP)
    (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) :
    ∀ cp : ℝ, minPreventiveCostFrom c bP S ord k = (cp : WithTop ℝ) → 0 ≤ cp :=
  minPreventiveCostFromEdges_nonneg c hbP S ord (edgeSetOf S) k

lemma minPreventiveCostFrom_le_of_mem {ι : Type*} (c : MetricCost ι) (bP : ℝ)
    {S : Finset ι} {ord : Fin S.card ≃ S} {k : ℕ} {i j : ι}
    (hi : i ∈ tailSet S ord k) (hj : j ∈ tailSet S ord k) (hij : i ≠ j) :
    minPreventiveCostFrom c bP S ord k ≤ (preventiveCost c bP (some i) (some j) : WithTop ℝ) := by
  have heS : s(some i, some j) ∈ edgeSetOf S :=
    mem_edgeSetOf_iff.mpr ⟨i, tailSet_subset S ord k hi, j, tailSet_subset S ord k hj, hij, rfl⟩
  have heT : s(some i, some j) ∈ edgeSetOf (tailSet S ord k) :=
    mem_edgeSetOf_iff.mpr ⟨i, hi, j, hj, hij, rfl⟩
  exact minPreventiveCostFromEdges_le_of_mem c bP heS heT

lemma minPreventiveCostFrom_le_edges {ι : Type*} (c : MetricCost ι) (bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (k : ℕ) :
    minPreventiveCostFrom c bP S ord k ≤ minPreventiveCostFromEdges c bP S ord E_S k :=
  minPreventiveCostFromEdges_le_of_tailEdges_subset c bP S ord fun _ he ↦
    mem_tailEdges_iff.mpr
      ⟨edgeSetOf_mono (tailSet_subset S ord k) (mem_tailEdges_iff.mp he).2,
        (mem_tailEdges_iff.mp he).2⟩

/-- Minimum recourse action cost accessible to vehicle `k` when preventive returns are restricted
to `E_S`. -/
@[expose] noncomputable def minRecourseActionCostFromEdges {ι : Type*} (c : MetricCost ι)
    (bF bP : ℝ) (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι)))
    (k : ℕ) : ℝ :=
  match minPreventiveCostFromEdges c bP S ord E_S k with
  | ⊤ => minFailureCostFrom c bF S ord k
  | (cp : ℝ) => min (minFailureCostFrom c bF S ord k) cp

lemma minRecourseActionCostFromEdges_def {ι : Type*} (c : MetricCost ι) (bF bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (k : ℕ) :
    minRecourseActionCostFromEdges c bF bP S ord E_S k =
      match minPreventiveCostFromEdges c bP S ord E_S k with
      | ⊤ => minFailureCostFrom c bF S ord k
      | (cp : ℝ) => min (minFailureCostFrom c bF S ord k) cp :=
  rfl

lemma minRecourseActionCostFromEdges_nonneg {ι : Type*} (c : MetricCost ι) {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) (S : Finset ι) (ord : Fin S.card ≃ S)
    (E_S : Finset (Sym2 (Option ι))) (k : ℕ) :
    0 ≤ minRecourseActionCostFromEdges c bF bP S ord E_S k := by
  rw [minRecourseActionCostFromEdges_def]
  cases hcp : minPreventiveCostFromEdges c bP S ord E_S k with
  | top => exact minFailureCostFrom_nonneg c hbF S ord k
  | coe cp =>
    exact le_min (minFailureCostFrom_nonneg c hbF S ord k)
      (minPreventiveCostFromEdges_nonneg c hbP S ord E_S k cp hcp)

lemma minRecourseActionCostFromEdges_le_failure {ι : Type*} (c : MetricCost ι) (bF bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (k : ℕ) :
    minRecourseActionCostFromEdges c bF bP S ord E_S k ≤ minFailureCostFrom c bF S ord k := by
  rw [minRecourseActionCostFromEdges_def]
  cases minPreventiveCostFromEdges c bP S ord E_S k with
  | top => exact le_rfl
  | coe cp => exact min_le_left _ _

lemma minRecourseActionCostFromEdges_le_preventive {ι : Type*} (c : MetricCost ι) (bF bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (k : ℕ) :
    (minRecourseActionCostFromEdges c bF bP S ord E_S k : WithTop ℝ) ≤
      minPreventiveCostFromEdges c bP S ord E_S k := by
  rw [minRecourseActionCostFromEdges_def]
  cases minPreventiveCostFromEdges c bP S ord E_S k with
  | top => exact le_top
  | coe cp => exact WithTop.coe_le_coe.mpr (min_le_right _ _)

private lemma minRecourseActionCostFromEdges_le_of_preventive_le {ι : Type*} (c : MetricCost ι)
    (bF bP : ℝ) (S : Finset ι) (ord : Fin S.card ≃ S) {E₁ E₂ : Finset (Sym2 (Option ι))} {k : ℕ}
    (hle : minPreventiveCostFromEdges c bP S ord E₂ k ≤
      minPreventiveCostFromEdges c bP S ord E₁ k) :
    minRecourseActionCostFromEdges c bF bP S ord E₂ k ≤
      minRecourseActionCostFromEdges c bF bP S ord E₁ k := by
  rw [minRecourseActionCostFromEdges_def, minRecourseActionCostFromEdges_def]
  cases h₁ : minPreventiveCostFromEdges c bP S ord E₁ k with
  | top =>
    cases minPreventiveCostFromEdges c bP S ord E₂ k with
    | top => exact le_rfl
    | coe cp₂ => exact min_le_left _ _
  | coe cp₁ =>
    cases h₂ : minPreventiveCostFromEdges c bP S ord E₂ k with
    | top => rw [h₁, h₂] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top cp₁))
    | coe cp₂ => rw [h₁, h₂, WithTop.coe_le_coe] at hle; exact min_le_min le_rfl hle

lemma minRecourseActionCostFromEdges_anti {ι : Type*} (c : MetricCost ι) (bF bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) {E₁ E₂ : Finset (Sym2 (Option ι))}
    (hE : E₁ ⊆ E₂) (k : ℕ) :
    minRecourseActionCostFromEdges c bF bP S ord E₂ k ≤
      minRecourseActionCostFromEdges c bF bP S ord E₁ k :=
  minRecourseActionCostFromEdges_le_of_preventive_le c bF bP S ord
    (minPreventiveCostFromEdges_anti c bP S ord hE k)

/-- Minimum recourse action cost $c^R_{(k)} := \min(c^F_{(k)}, c^P_{(k)})$ accessible to vehicle
`k` over `tailSet S ord k` (with preventive edges in `E(S)`). -/
@[expose] noncomputable def minRecourseActionCostFrom {ι : Type*} (c : MetricCost ι) (bF bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) : ℝ :=
  minRecourseActionCostFromEdges c bF bP S ord (edgeSetOf S) k

lemma minRecourseActionCostFrom_def {ι : Type*} (c : MetricCost ι) (bF bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) :
    minRecourseActionCostFrom c bF bP S ord k =
      minRecourseActionCostFromEdges c bF bP S ord (edgeSetOf S) k :=
  rfl

lemma minRecourseActionCostFrom_nonneg {ι : Type*} (c : MetricCost ι) {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) :
    0 ≤ minRecourseActionCostFrom c bF bP S ord k :=
  minRecourseActionCostFromEdges_nonneg c hbF hbP S ord (edgeSetOf S) k

lemma minRecourseActionCostFrom_le_failure {ι : Type*} (c : MetricCost ι) (bF bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) :
    minRecourseActionCostFrom c bF bP S ord k ≤ minFailureCostFrom c bF S ord k :=
  minRecourseActionCostFromEdges_le_failure c bF bP S ord (edgeSetOf S) k

lemma minRecourseActionCostFrom_le_preventive {ι : Type*} (c : MetricCost ι) (bF bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (k : ℕ) :
    (minRecourseActionCostFrom c bF bP S ord k : WithTop ℝ) ≤
      minPreventiveCostFrom c bP S ord k :=
  minRecourseActionCostFromEdges_le_preventive c bF bP S ord (edgeSetOf S) k

lemma minRecourseActionCostFrom_le_edges {ι : Type*} (c : MetricCost ι) (bF bP : ℝ)
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (k : ℕ) :
    minRecourseActionCostFrom c bF bP S ord k ≤
      minRecourseActionCostFromEdges c bF bP S ord E_S k :=
  minRecourseActionCostFromEdges_le_of_preventive_le c bF bP S ord
    (minPreventiveCostFrom_le_edges c bP S ord E_S k)

private noncomputable def pathMinOrdIndex {ι : Type*} (S : Finset ι) (ord : Fin S.card ≃ S)
    (q : List ι) : ℕ :=
  let _ : DecidableEq ι := Classical.decEq ι
  let T := S ∩ pathNodes q
  if h : T.Nonempty then
    T.attach.inf' (Finset.Nonempty.attach h)
      fun x ↦ (ord.symm ⟨x.1, (Finset.mem_inter.mp x.2).1⟩).1
  else 0

private lemma exists_mem_eq_pathMinOrdIndex {ι : Type*} {S : Finset ι} (ord : Fin S.card ≃ S)
    {q : List ι} (hne : (pathNodes q).Nonempty) (hsub : pathNodes q ⊆ S) :
    ∃ i ∈ pathNodes q, ∃ hi : i ∈ S, pathMinOrdIndex S ord q = (ord.symm ⟨i, hi⟩).1 := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hTne : (S ∩ pathNodes q).Nonempty := by
    rcases hne with ⟨i, hi⟩
    exact ⟨i, Finset.mem_inter.mpr ⟨hsub hi, hi⟩⟩
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' (Finset.Nonempty.attach hTne)
    (fun x : ↥(S ∩ pathNodes q) ↦ (ord.symm ⟨x.1, (Finset.mem_inter.mp x.2).1⟩).1)
  refine ⟨x.1, (Finset.mem_inter.mp x.2).2, (Finset.mem_inter.mp x.2).1, ?_⟩
  rw [pathMinOrdIndex]
  split_ifs with h
  · exact hx
  · exact absurd hTne h

private lemma pathMinOrdIndex_le_of_mem {ι : Type*} {S : Finset ι} (ord : Fin S.card ≃ S)
    {q : List ι} {i : ι} (hi : i ∈ pathNodes q) (hiS : i ∈ S) :
    pathMinOrdIndex S ord q ≤ (ord.symm ⟨i, hiS⟩).1 := by
  let _ : DecidableEq ι := Classical.decEq ι
  have hiT : i ∈ S ∩ pathNodes q := Finset.mem_inter.mpr ⟨hiS, hi⟩
  rw [pathMinOrdIndex]
  split_ifs with h
  · exact Finset.inf'_le
      (fun x : ↥(S ∩ pathNodes q) ↦ (ord.symm ⟨x.1, (Finset.mem_inter.mp x.2).1⟩).1)
      (Finset.mem_attach (S ∩ pathNodes q) ⟨i, hiT⟩)
  · exact absurd ⟨i, hiT⟩ h

private lemma strictMono_val_le {m : ℕ} (f : Fin m → ℕ) (hf : StrictMono f) (k : Fin m) :
    k.1 ≤ f k := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk))
      (hf (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))))

/-- **Partition re-indexing lemma**: any feasible route partition `π` of `S` into `m` paths
admits a bijection `p : Fin m → List ι` onto `π` such that `pathNodes (p k) ⊆ tailSet S ord k.1`
for every `k : Fin m`. -/
theorem exists_reindex_isPathPartition {ι : Type*} {μ : ι → ℝ} {f Q : ℝ}
    {S : Finset ι} {m : ℕ} {π : Finset (List ι)}
    (hπ : IsPathPartition μ f Q S m π) (ord : Fin S.card ≃ S) :
    ∃ p : Fin m → List ι,
      Set.range p = (π : Set (List ι)) ∧ Function.Injective p ∧
        ∀ k : Fin m, pathNodes (p k) ⊆ tailSet S ord k.1 := by
  classical
  have hsub : ∀ q ∈ π, pathNodes q ⊆ S := fun q hq i hi ↦ (hπ.2.2.2 i).mpr ⟨q, hq, hi⟩
  have hne : ∀ q ∈ π, (pathNodes q).Nonempty := fun q hq ↦ by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil q (hπ.2.1 q hq).1
    exact ⟨a, mem_pathNodes_iff.mpr ha⟩
  have hinj_idx : Set.InjOn (pathMinOrdIndex S ord) (π : Set (List ι)) := by
    intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨i₁, hi₁, hi₁S, hidx₁⟩ := exists_mem_eq_pathMinOrdIndex ord (hne q₁ hq₁) (hsub q₁ hq₁)
    obtain ⟨i₂, hi₂, hi₂S, hidx₂⟩ := exists_mem_eq_pathMinOrdIndex ord (hne q₂ hq₂) (hsub q₂ hq₂)
    have hsub_eq : (⟨i₁, hi₁S⟩ : S) = ⟨i₂, hi₂S⟩ :=
      ord.symm.injective (Fin.ext (by linarith))
    by_contra hq_ne
    have hi_eq : i₁ = i₂ := congrArg Subtype.val hsub_eq
    exact Finset.disjoint_left.mp (hπ.2.2.1 hq₁ hq₂ hq_ne) hi₁ (hi_eq ▸ hi₂)
  let I : Finset ℕ := π.image (pathMinOrdIndex S ord)
  let iso : Fin m ≃o I := I.orderIsoOfFin (by rw [Finset.card_image_of_injOn hinj_idx, hπ.1])
  have hex : ∀ k : Fin m, ∃ q ∈ π, pathMinOrdIndex S ord q = (iso k).1 := fun k ↦
    Finset.mem_image.mp (iso k).2
  let p : Fin m → List ι := fun k ↦ Classical.choose (hex k)
  have hp_mem : ∀ k : Fin m, p k ∈ π := fun k ↦ (Classical.choose_spec (hex k)).1
  have hp_idx : ∀ k : Fin m, pathMinOrdIndex S ord (p k) = (iso k).1 := fun k ↦
    (Classical.choose_spec (hex k)).2
  have hp_inj : Function.Injective p := fun k₁ k₂ hpk ↦
    iso.injective (Subtype.ext (by rw [← hp_idx k₁, ← hp_idx k₂, hpk]))
  have hp_range : Set.range p = (π : Set (List ι)) := by
    ext q; refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ hp_mem k, fun hq ↦ ?_⟩
    let k : Fin m := iso.symm ⟨pathMinOrdIndex S ord q, Finset.mem_image_of_mem _ hq⟩
    exact ⟨k, hinj_idx (hp_mem k) hq (by rw [hp_idx k]; simp [k])⟩
  have hk_le := strictMono_val_le (fun k ↦ (iso k).1) fun _ _ hlt ↦ iso.strictMono hlt
  refine ⟨p, hp_range, hp_inj, fun k i hi ↦ ?_⟩
  have hiS : i ∈ S := hsub (p k) (hp_mem k) hi
  exact mem_tailSet_iff.mpr ⟨hiS,
    (hk_le k).trans ((hp_idx k).symm.le.trans (pathMinOrdIndex_le_of_mem ord hi hiS))⟩

end TailOrdering

/-! ### 3. General lower bound (`prop:LB1`) -/

section GeneralLowerBound

private lemma prob_add_gt_eq_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℕ} {νX : Measure ℕ} [IsProbabilityMeasure νX]
    (hX : HasLaw X νX P) (hY_meas : AEMeasurable Y P) (hindep : IndepFun X Y P) (q : ℕ) :
    P.real {ω | q < X ω + Y ω} = ∑' s : ℕ, P.real {ω | q < s + Y ω} * νX.real {s} := by
  let μY : Measure ℕ := P.map Y
  have hlaw_Y : HasLaw Y μY P := hasLaw_map hY_meas
  let A : Set (ℕ × ℕ) := {xy | q < xy.1 + xy.2}
  let B : ℕ → Set (ℕ × ℕ) := fun s ↦ ({s} : Set ℕ) ×ˢ {y : ℕ | q < s + y}
  have hA_eq : A = ⋃ s : ℕ, B s := by
    ext ⟨s, y⟩
    simp only [A, B, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨s, rfl, h⟩, fun ⟨_, rfl, h⟩ ↦ h⟩
  have hdisj : Pairwise (Function.onFun Disjoint B) := fun s₁ s₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨a, b⟩ ⟨ha₁, _⟩ ⟨ha₂, _⟩
    exact hne (by simp only [Set.mem_singleton_iff] at ha₁ ha₂; exact ha₁.symm.trans ha₂)
  have h_enn : (νX.prod μY) A = ∑' s : ℕ, νX {s} * μY {y : ℕ | q < s + y} := by
    rw [hA_eq, measure_iUnion hdisj fun _ ↦ .of_discrete]
    exact tsum_congr fun s ↦ by simp [B, Measure.prod_prod]
  rw [(hindep.hasLaw_prod hX hlaw_Y).measureReal_eq
    (p := fun xy : ℕ × ℕ ↦ q < xy.1 + xy.2) .of_discrete, measureReal_def, h_enn,
    ENNReal.tsum_toReal_eq fun _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  refine tsum_congr fun s ↦ ?_
  rw [ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    hlaw_Y.measureReal_eq (p := fun y : ℕ ↦ q < s + y) .of_discrete, mul_comm]

private lemma summable_prob_mul_measureReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (νX : Measure ℕ) [IsProbabilityMeasure νX] (cR : ℝ)
    (E : ℕ → Set Ω) :
    Summable fun s : ℕ ↦ (cR * P.real (E s)) * νX.real {s} := by
  have hsum_ν : Summable fun s : ℕ ↦ νX.real {s} :=
    summable_measure_toReal (μ := νX) (fun s ↦ measurableSet_singleton s)
      (fun _ _ h ↦ Set.disjoint_singleton.mpr h)
  refine Summable.of_norm_bounded (hsum_ν.mul_left |cR|) fun s ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
    abs_of_nonneg measureReal_nonneg]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg cR) measureReal_le_one)
    measureReal_nonneg

private lemma orCostToGo_ge_actionCost_mul_prob_gt {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : MetricCost ι} {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (ν i) P)
    (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P) {cR : ℝ} (hcR : 0 ≤ cR) :
    ∀ (p : List ι) (prev : Option ι) (q : ℕ),
      q ≤ Q → p.Nodup →
      (∀ i ∈ pathNodes p, cR ≤ failureCost c bF i) →
      (∀ e ∈ pathEdges p, cR ≤ edgePreventiveCost c bP e) →
      (∀ v rest, p = v :: rest →
        (prev = none ∧ q = Q) ∨ cR ≤ preventiveCost c bP prev (some v)) →
      cR * P.real {ω | q < ∑ i ∈ pathNodes p, ξ i ω} ≤ orCostToGo c bF bP Q ν prev p q := by
  classical
  intro p
  induction p with
  | nil => intro prev q _ _ _ _ _; simp
  | cons v rest ih =>
    intro prev q hq hnodup hcF hcE hprev
    have hv_not_nodes : v ∉ pathNodes rest := by
      simpa [mem_pathNodes_iff] using (List.nodup_cons.mp hnodup).1
    have hprob_ν : IsProbabilityMeasure (ν v) :=
      (hlaw v).isProbabilityMeasure_iff.mp ‹IsProbabilityMeasure P›
    have hint_ν : Integrable (fun s : ℕ ↦ (s : ℝ)) (ν v) := by
      rw [← (hlaw v).map_eq, integrable_map_measure Measurable.of_discrete.aestronglyMeasurable
        (hlaw v).aemeasurable]
      exact hInt v
    have hsum_eq : ∀ ω, ∑ i ∈ pathNodes (v :: rest), ξ i ω =
        ξ v ω + ∑ i ∈ pathNodes rest, ξ i ω := fun ω ↦ by
      rw [pathNodes_cons, Finset.sum_insert hv_not_nodes]
    let Y : Ω → ℕ := fun ω ↦ ∑ i ∈ pathNodes rest, ξ i ω
    have hY_meas : AEMeasurable Y P :=
      Finset.aemeasurable_fun_sum _ fun i _ ↦ (hlaw i).aemeasurable
    have hindep_XY : IndepFun (ξ v) Y P := by
      rw [show Y = ∑ i ∈ pathNodes rest, ξ i from funext fun ω ↦
        (Finset.sum_apply ω (pathNodes rest) ξ).symm]
      exact (hindep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hlaw i).aemeasurable)
        hv_not_nodes).symm
    have hcF_v : cR ≤ failureCost c bF v := hcF v (mem_pathNodes_iff.mpr List.mem_cons_self)
    have hproceed_le : ∀ q' ≤ Q,
        cR * P.real {ω | q' < ∑ i ∈ pathNodes (v :: rest), ξ i ω} ≤
          orProceed c bF bP Q ν v rest q' := fun q' hq' ↦ by
      rw [show P.real {ω | q' < ∑ i ∈ pathNodes (v :: rest), ξ i ω} =
          ∑' s : ℕ, P.real {ω | q' < s + Y ω} * (ν v).real {s} by
        simp_rw [hsum_eq]; exact prob_add_gt_eq_tsum (hlaw v) hY_meas hindep_XY q',
        ← tsum_mul_left, orProceed_def]
      simp_rw [← mul_assoc]
      refine (summable_prob_mul_measureReal (ν v) cR (fun s ↦ {ω | q' < s + Y ω})).tsum_le_tsum
        (fun s ↦ mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
        (summable_orProceed c hbF hbP hQ v hint_ν rest q')
      by_cases hsq : q' < s
      · have htrips : (1 : ℝ) ≤ (failureTrips Q s q' : ℝ) :=
          by exact_mod_cast failureTrips_pos_of_lt hQ hsq
        have hcR_trip : cR ≤ failureCost c bF v * (failureTrips Q s q' : ℝ) :=
          le_trans hcF_v (le_mul_of_one_le_right (failureCost_nonneg c hbF v) htrips)
        have hP1 : cR * P.real {ω | q' < s + Y ω} ≤ cR :=
          mul_le_of_le_one_right hcR measureReal_le_one
        linarith [orCostToGo_nonneg c hbF hbP Q ν (some v) rest (residualAfter Q s q')]
      · have hres_eq : residualAfter Q s q' = q' - s := by
          rw [residualAfter_def, failureTrips_eq_zero_of_le (not_lt.mp hsq), zero_mul, zero_add]
        rw [show {ω | q' < s + Y ω} = {ω | residualAfter Q s q' < Y ω} by
          ext ω; simp only [Set.mem_ofPred_eq, hres_eq]; omega]
        have hih := ih (some v) (residualAfter Q s q') (residualAfter_le hQ hq')
          (List.nodup_cons.mp hnodup).2
          (fun i hi ↦ hcF i (pathNodes_subset_of_sublist (List.sublist_cons_self v rest) hi))
          (fun e he ↦ hcE e (pathEdges_subset_of_infix ⟨[v], [], List.append_nil _⟩ he))
          (fun w ws hrest ↦ Or.inr (by
            subst hrest
            rw [← edgePreventiveCost_mk c bP]
            exact hcE _ (by rw [pathEdges_cons_cons]; exact Finset.mem_insert_self _ _)))
        linarith [mul_nonneg (failureCost_nonneg c hbF v)
          (Nat.cast_nonneg (failureTrips Q s q'))]
    rcases hprev v rest rfl with ⟨hnone, hqQ⟩ | hcP
    · rw [hnone, hqQ, orCostToGo_full c bF hbP Q ν none v rest]
      exact hproceed_le Q le_rfl
    · rw [orCostToGo_cons]
      refine le_min (hproceed_le q hq) ?_
      have hP1 : cR * P.real {ω | q < ∑ i ∈ pathNodes (v :: rest), ξ i ω} ≤ cR :=
        mul_le_of_le_one_right hcR measureReal_le_one
      linarith [orProceed_nonneg c hbF hbP Q ν v rest Q]

/-- Lower bound on `orOrientedRecourse` along a `Nodup` route `p` in terms of the minimum action
cost `cR` and the single-route capacity-exceedance probability. -/
theorem orOrientedRecourse_ge_actionCost_mul_prob_gt {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : MetricCost ι} {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (ν i) P)
    (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P) {p : List ι} (hp : p.Nodup)
    {cR : ℝ} (hcR : 0 ≤ cR) (hcF : ∀ i ∈ p, cR ≤ failureCost c bF i)
    (hcP : ∀ i j : ι, s(some i, some j) ∈ pathEdges p →
      cR ≤ preventiveCost c bP (some i) (some j)) :
    cR * P.real {ω | Q < ∑ i ∈ pathNodes p, ξ i ω} ≤ orOrientedRecourse c bF bP Q ν p := by
  rw [orOrientedRecourse_def]
  refine orCostToGo_ge_actionCost_mul_prob_gt hbF hbP hQ hindep hlaw hInt hcR p none Q le_rfl hp
    (fun i hi ↦ hcF i (mem_pathNodes_iff.mp hi)) (fun e he ↦ ?_) (fun _ _ _ ↦ Or.inl ⟨rfl, rfl⟩)
  induction e using Sym2.ind with
  | _ u v =>
    rcases mem_pathEdges_endpoints he with ⟨a, _, b, _, hab⟩
    rw [hab]
    exact hcP a b (hab ▸ he)

/-- Lower bound on unoriented `orRecourse` along a `Nodup` route `p` in terms of the minimum
action cost `cR` and the single-route capacity-exceedance probability. -/
theorem orRecourse_ge_actionCost_mul_prob_gt {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {c : MetricCost ι} {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) (ν i) P)
    (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P) {p : List ι} (hp : p.Nodup)
    {cR : ℝ} (hcR : 0 ≤ cR) (hcF : ∀ i ∈ p, cR ≤ failureCost c bF i)
    (hcP : ∀ i j : ι, s(some i, some j) ∈ pathEdges p →
      cR ≤ preventiveCost c bP (some i) (some j)) :
    cR * P.real {ω | Q < ∑ i ∈ pathNodes p, ξ i ω} ≤ orRecourse c bF bP Q ν p := by
  rw [orRecourse_def]
  refine le_min
    (orOrientedRecourse_ge_actionCost_mul_prob_gt hbF hbP hQ hindep hlaw hInt hp hcR hcF hcP) ?_
  have hrev := orOrientedRecourse_ge_actionCost_mul_prob_gt hbF hbP hQ hindep hlaw hInt
    (List.nodup_reverse.mpr hp) hcR (fun i hi ↦ hcF i (List.mem_reverse.mp hi))
    (fun i j hij ↦ hcP i j (pathEdges_reverse p ▸ hij))
  simpa [pathNodes_reverse] using hrev

/-- Minimum total recourse cost over partitions of `S` into `m` feasible paths whose edges all
lie in `E_S` ($\bar{\mathcal{L}}(E_S, m)$), taking value `⊤` when empty. -/
@[expose] noncomputable def minRecoursePartitionEdges {ι : Type*} (Qfn : List ι → ℝ)
    (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι) (E_S : Finset (Sym2 (Option ι)))
    (m : ℕ) : WithTop ℝ :=
  sInf ((fun π : Finset (List ι) ↦ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ)) ''
    {π : Finset (List ι) | IsPathPartition μ f Q S m π ∧ ∀ p ∈ π, pathEdges p ⊆ E_S})

lemma minRecoursePartitionEdges_def {ι : Type*} (Qfn : List ι → ℝ) (μ : ι → ℝ) (f Q : ℝ)
    (S : Finset ι) (E_S : Finset (Sym2 (Option ι))) (m : ℕ) :
    minRecoursePartitionEdges Qfn μ f Q S E_S m =
      sInf ((fun π : Finset (List ι) ↦ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ)) ''
        {π : Finset (List ι) | IsPathPartition μ f Q S m π ∧ ∀ p ∈ π, pathEdges p ⊆ E_S}) :=
  rfl

lemma minRecoursePartitionEdges_eq_minRecoursePartition {ι : Type*} (Qfn : List ι → ℝ)
    (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι) (m : ℕ) :
    minRecoursePartitionEdges Qfn μ f Q S (edgeSetOf S) m =
      minRecoursePartition Qfn μ f Q S m := by
  rw [minRecoursePartitionEdges_def, minRecoursePartition_def]
  congr 2
  ext π
  simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
  intro hπ p hp
  have hsub_nodes : pathNodes p ⊆ S := fun i hi ↦ (hπ.2.2.2 i).mpr ⟨p, hp, hi⟩
  exact Finset.Subset.trans (pathEdges_subset_edgeSetOf (hπ.2.1 p hp).2.1)
    (edgeSetOf_mono hsub_nodes)

private lemma dpAlloc_le_minRecoursePartitionEdges_of_path_bound {ι : Type*}
    (Qfn : List ι → ℝ) (g : ℕ → ℕ → ℝ) (S : Finset ι) (ord : Fin S.card ≃ S)
    (E_S : Finset (Sym2 (Option ι))) (mS : ℕ) (μ : ι → ℝ) (mMult : ι → ℕ) (μBar : ℝ)
    (hμBar : 0 < μBar) (hμ_eq : ∀ i ∈ S, μ i = (mMult i : ℝ) * μBar) (f : ℝ) (Q : ℕ)
    (hbound : ∀ (k : ℕ) (q : List ι), k < mS →
      IsFeasiblePath μ f (Q : ℝ) q →
      pathNodes q ⊆ tailSet S ord k → pathEdges q ⊆ E_S →
      g k (∑ i ∈ pathNodes q, mMult i) ≤ Qfn q) :
    dpAlloc g (Nat.floor (f * (Q : ℝ) / μBar)) mS (∑ i ∈ S, mMult i) ≤
      minRecoursePartitionEdges Qfn μ f (Q : ℝ) S E_S mS := by
  classical
  let nBar : ℕ := Nat.floor (f * (Q : ℝ) / μBar)
  let Dbar : ℕ := ∑ i ∈ S, mMult i
  let Pset : Set (Finset (List ι)) :=
    {π | IsPathPartition μ f (Q : ℝ) S mS π ∧ ∀ p ∈ π, pathEdges p ⊆ E_S}
  rw [minRecoursePartitionEdges_def]
  rcases Set.eq_empty_or_nonempty Pset with hempty | hne
  · change dpAlloc g nBar mS Dbar ≤ sInf ((fun π : Finset (List ι) ↦
      ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ)) '' Pset)
    rw [hempty, Set.image_empty, WithTop.sInf_empty]
    exact le_top
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨π, ⟨hπ, hE⟩, rfl⟩
    obtain ⟨p, hp_range, hp_inj, hp_tail⟩ := exists_reindex_isPathPartition hπ ord
    have hp_mem : ∀ k : Fin mS, p k ∈ π := fun k ↦
      Finset.mem_coe.mp (hp_range ▸ Set.mem_range_self k)
    let n : Fin mS → ℕ := fun k ↦ ∑ i ∈ pathNodes (p k), mMult i
    have hn_le : ∀ k : Fin mS, n k ≤ nBar := fun k ↦ by
      have hcap : ∑ i ∈ pathNodes (p k), μ i ≤ f * (Q : ℝ) := (hπ.2.1 (p k) (hp_mem k)).2.2
      have hreal : (n k : ℝ) * μBar ≤ f * (Q : ℝ) := by
        rw [show (n k : ℝ) * μBar = ∑ i ∈ pathNodes (p k), μ i by
          dsimp [n]
          rw [Nat.cast_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i hi ↦
            (hμ_eq i (tailSet_subset S ord k.1 (hp_tail k hi))).symm]
        exact hcap
      exact Nat.le_floor ((le_div_iff₀ hμBar).mpr hreal)
    have hsum_eq_pi : ∀ {α : Type} [AddCommMonoid α] (F : List ι → α),
        ∑ k : Fin mS, F (p k) = ∑ q ∈ π, F q := fun F ↦ by
      refine Finset.sum_bij (fun k _ ↦ p k) (fun k _ ↦ hp_mem k)
        (fun _ _ _ _ h ↦ hp_inj h) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
      have hq_mem : q ∈ Set.range p := hp_range ▸ Finset.mem_coe.mpr hq
      rcases hq_mem with ⟨k, rfl⟩
      exact ⟨k, Finset.mem_univ k, rfl⟩
    have hsum_n : ∑ k : Fin mS, n k = Dbar := by
      calc
        ∑ k : Fin mS, n k = ∑ q ∈ π, ∑ i ∈ pathNodes q, mMult i :=
          hsum_eq_pi (fun q ↦ ∑ i ∈ pathNodes q, mMult i)
        _ = Dbar := by
          dsimp [Dbar]
          rw [← biUnion_eq_of_isPathPartition hπ, Finset.sum_biUnion hπ.2.2.1]
    refine le_trans (dpAlloc_le_sum g nBar mS Dbar n hn_le hsum_n) (WithTop.coe_le_coe.mpr ?_)
    rw [← hsum_eq_pi Qfn]
    exact Finset.sum_le_sum fun k _ ↦
      hbound k.1 (p k) k.2 (hπ.2.1 (p k) (hp_mem k)) (hp_tail k) (hE (p k) (hp_mem k))

/-- **Edge-set general lower bound ($\mathcal{L}^1_{E_S}$)**: DP lower bound on the minimum OR
recourse over partitions of `S` into `mS` feasible paths using only edges in `E_S` for an arbitrary
real demand divisor `μBar > 0`. -/
theorem lb1_edgeSubset_lower_bound {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : MetricCost ι} {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (ν i) P) (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P)
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (mS : ℕ)
    (μ : ι → ℝ) (mMult : ι → ℕ) (μBar : ℝ) (hμBar : 0 < μBar)
    (hμ_eq : ∀ i ∈ S, μ i = (mMult i : ℝ) * μBar) (f : ℝ) (ρ : ℝ → ℝ)
    (hρ_le : ∀ S' ⊆ S, (∑ i ∈ S', μ i) ≤ f * (Q : ℝ) →
      ρ (∑ i ∈ S', μ i) ≤ P.real {ω | Q < ∑ i ∈ S', ξ i ω}) :
    dpAlloc (fun k y ↦
        ρ ((y : ℝ) * μBar) * minRecourseActionCostFromEdges c bF bP S ord E_S k)
      (Nat.floor (f * (Q : ℝ) / μBar)) mS (∑ i ∈ S, mMult i) ≤
      minRecoursePartitionEdges (orRecourse c bF bP Q ν) μ f (Q : ℝ) S E_S mS := by
  refine dpAlloc_le_minRecoursePartitionEdges_of_path_bound
    (orRecourse c bF bP Q ν) _ S ord E_S mS μ mMult μBar hμBar hμ_eq f Q
    fun k q _ hfeas htail hE ↦ ?_
  let cR : ℝ := minRecourseActionCostFromEdges c bF bP S ord E_S k
  have hcR : 0 ≤ cR := minRecourseActionCostFromEdges_nonneg c hbF hbP S ord E_S k
  have hsum_μ : ((∑ i ∈ pathNodes q, mMult i : ℕ) : ℝ) * μBar = ∑ i ∈ pathNodes q, μ i := by
    rw [Nat.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ (hμ_eq i (tailSet_subset S ord k (htail hi))).symm
  have hor := orRecourse_ge_actionCost_mul_prob_gt hbF hbP hQ hindep hlaw hInt hfeas.2.1 hcR
    (fun i hi ↦ le_trans (minRecourseActionCostFromEdges_le_failure c bF bP S ord E_S k)
      (minFailureCostFrom_le_of_mem c bF (htail (mem_pathNodes_iff.mpr hi))))
    (fun i j hij ↦ by
      have heE : s(some i, some j) ∈ E_S := hE hij
      have heT : s(some i, some j) ∈ edgeSetOf (tailSet S ord k) :=
        edgeSetOf_mono htail (pathEdges_subset_edgeSetOf hfeas.2.1 hij)
      exact WithTop.coe_le_coe.mp
        (le_trans (minRecourseActionCostFromEdges_le_preventive c bF bP S ord E_S k)
          (minPreventiveCostFromEdges_le_of_mem c bP heE heT)))
  have hprob : ρ (∑ i ∈ pathNodes q, μ i) ≤ P.real {ω | Q < ∑ i ∈ pathNodes q, ξ i ω} :=
    hρ_le (pathNodes q) (htail.trans (tailSet_subset S ord k)) hfeas.2.2
  rw [hsum_μ]
  calc
    ρ (∑ i ∈ pathNodes q, μ i) * cR = cR * ρ (∑ i ∈ pathNodes q, μ i) := mul_comm _ _
    _ ≤ cR * P.real {ω | Q < ∑ i ∈ pathNodes q, ξ i ω} := mul_le_mul_of_nonneg_left hprob hcR
    _ ≤ orRecourse c bF bP Q ν q := hor

/-- General dynamic-programming lower bound ($\mathcal{L}^1_S$) on the minimum OR recourse over
all partitions of `S` into `mS` feasible paths for an arbitrary real demand divisor `μBar > 0`. -/
theorem lb1_general_lower_bound {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : MetricCost ι} {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (ν i) P) (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P)
    (S : Finset ι) (ord : Fin S.card ≃ S) (mS : ℕ) (μ : ι → ℝ) (mMult : ι → ℕ) (μBar : ℝ)
    (hμBar : 0 < μBar) (hμ_eq : ∀ i ∈ S, μ i = (mMult i : ℝ) * μBar) (f : ℝ) (ρ : ℝ → ℝ)
    (hρ_le : ∀ S' ⊆ S, (∑ i ∈ S', μ i) ≤ f * (Q : ℝ) →
      ρ (∑ i ∈ S', μ i) ≤ P.real {ω | Q < ∑ i ∈ S', ξ i ω}) :
    dpAlloc (fun k y ↦ ρ ((y : ℝ) * μBar) * minRecourseActionCostFrom c bF bP S ord k)
      (Nat.floor (f * (Q : ℝ) / μBar)) mS (∑ i ∈ S, mMult i) ≤
      minRecoursePartition (orRecourse c bF bP Q ν) μ f (Q : ℝ) S mS := by
  rw [← minRecoursePartitionEdges_eq_minRecoursePartition]
  exact lb1_edgeSubset_lower_bound hbF hbP hQ hindep hlaw hInt S ord (edgeSetOf S) mS
    μ mMult μBar hμBar hμ_eq f ρ hρ_le

private lemma sum_div_gcd_eq {ι : Type*} (S : Finset ι) (μNat : ι → ℕ)
    (hμ_gcd : 0 < S.gcd μNat) :
    ∑ i ∈ S, μNat i / S.gcd μNat = (∑ i ∈ S, μNat i) / S.gcd μNat := by
  refine Nat.mul_right_cancel hμ_gcd ?_
  rw [Finset.sum_mul, Finset.sum_congr rfl fun i hi ↦
    Nat.div_mul_cancel (Finset.gcd_dvd hi),
    Nat.div_mul_cancel (Finset.dvd_sum fun i hi ↦ Finset.gcd_dvd hi)]

/-- Natural-demand specialization of `lb1_edgeSubset_lower_bound` using `μBar = S.gcd μNat`. -/
theorem lb1_edgeSubset_lower_bound_nat {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : MetricCost ι} {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (ν i) P) (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P)
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (mS : ℕ)
    (μNat : ι → ℕ) (hμ_gcd : 0 < S.gcd μNat) (f : ℝ) (ρ : ℕ → ℝ)
    (hρ_le : ∀ S' ⊆ S, (∑ i ∈ S', (μNat i : ℝ)) ≤ f * (Q : ℝ) →
      ρ (∑ i ∈ S', μNat i) ≤ P.real {ω | Q < ∑ i ∈ S', ξ i ω}) :
    dpAlloc (fun k y ↦
        ρ (y * S.gcd μNat) * minRecourseActionCostFromEdges c bF bP S ord E_S k)
      (Nat.floor (f * (Q : ℝ) / ((S.gcd μNat : ℕ) : ℝ))) mS ((∑ i ∈ S, μNat i) / S.gcd μNat) ≤
      minRecoursePartitionEdges (orRecourse c bF bP Q ν) (fun i ↦ (μNat i : ℝ)) f (Q : ℝ)
        S E_S mS := by
  have h := lb1_edgeSubset_lower_bound (c := c) hbF hbP hQ hindep hlaw hInt S ord E_S mS
    (fun i ↦ (μNat i : ℝ)) (fun i ↦ μNat i / S.gcd μNat) ((S.gcd μNat : ℕ) : ℝ)
    (by exact_mod_cast hμ_gcd)
    (fun i hi ↦ by exact_mod_cast (Nat.div_mul_cancel (Finset.gcd_dvd hi)).symm)
    f (fun d ↦ ρ (Nat.floor d)) fun S' hS' hsum ↦ by
      rw [show (∑ i ∈ S', (μNat i : ℝ)) = ((∑ i ∈ S', μNat i : ℕ) : ℝ) by push_cast; rfl,
        Nat.floor_natCast]
      exact hρ_le S' hS' hsum
  have hfn : (fun (k y : ℕ) ↦ ρ (Nat.floor ((y : ℝ) * ((S.gcd μNat : ℕ) : ℝ))) *
      minRecourseActionCostFromEdges c bF bP S ord E_S k) =
      fun k y ↦ ρ (y * S.gcd μNat) * minRecourseActionCostFromEdges c bF bP S ord E_S k := by
    ext k y; rw [← Nat.cast_mul, Nat.floor_natCast]
  rw [sum_div_gcd_eq S μNat hμ_gcd, hfn] at h
  exact h

/-- Natural-demand specialization of `lb1_general_lower_bound` using `μBar = S.gcd μNat`. -/
theorem lb1_general_lower_bound_nat {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {c : MetricCost ι} {bF bP : ℝ} (hbF : 0 ≤ bF) (hbP : 0 ≤ bP)
    {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ} {ξ : ι → Ω → ℕ} (hindep : iIndepFun ξ P)
    (hlaw : ∀ i, HasLaw (ξ i) (ν i) P) (hInt : ∀ i, Integrable (fun ω ↦ (ξ i ω : ℝ)) P)
    (S : Finset ι) (ord : Fin S.card ≃ S) (mS : ℕ) (μNat : ι → ℕ)
    (hμ_gcd : 0 < S.gcd μNat) (f : ℝ) (ρ : ℕ → ℝ)
    (hρ_le : ∀ S' ⊆ S, (∑ i ∈ S', (μNat i : ℝ)) ≤ f * (Q : ℝ) →
      ρ (∑ i ∈ S', μNat i) ≤ P.real {ω | Q < ∑ i ∈ S', ξ i ω}) :
    dpAlloc (fun k y ↦
        ρ (y * S.gcd μNat) * minRecourseActionCostFrom c bF bP S ord k)
      (Nat.floor (f * (Q : ℝ) / ((S.gcd μNat : ℕ) : ℝ))) mS ((∑ i ∈ S, μNat i) / S.gcd μNat) ≤
      minRecoursePartition (orRecourse c bF bP Q ν) (fun i ↦ (μNat i : ℝ)) f (Q : ℝ) S mS := by
  rw [← minRecoursePartitionEdges_eq_minRecoursePartition]
  exact lb1_edgeSubset_lower_bound_nat hbF hbP hQ hindep hlaw hInt S ord (edgeSetOf S) mS
    μNat hμ_gcd f ρ hρ_le

end GeneralLowerBound

/-! ### 4. Poisson subcustomer lower bound (`prop:LB2`) -/

section PoissonLowerBound

/-- Single-step proceed value $\widetilde{H}^k_{\bar{d}}(q)$ for a Poisson subcustomer of mean
`μBar`, failure cost `cF_k`, and continuation function `V`. -/
@[expose] noncomputable def subcustomerProceed (cF_k : ℝ) (Q : ℕ) (μBar : ℝ≥0)
    (V : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑' s : ℕ, (cF_k * (failureTrips Q s q : ℝ) + V (residualAfter Q s q)) *
    (poissonMeasure μBar).real {s}

lemma subcustomerProceed_def (cF_k : ℝ) (Q : ℕ) (μBar : ℝ≥0) (V : ℕ → ℝ) (q : ℕ) :
    subcustomerProceed cF_k Q μBar V q =
      ∑' s : ℕ, (cF_k * (failureTrips Q s q : ℝ) + V (residualAfter Q s q)) *
        (poissonMeasure μBar).real {s} :=
  rfl

/-- Subcustomer Bellman cost-to-go $\widetilde{F}^k_{\bar{d}}(q)$ for `d` identical Poisson
subcustomers of mean `μBar`, failure cost `cF_k`, and preventive cost `cP_k : WithTop ℝ`. -/
@[expose] noncomputable def subcustomerCostToGo (cF_k : ℝ) (cP_k : WithTop ℝ) (Q : ℕ)
    (μBar : ℝ≥0) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | d + 1, q =>
    let H := subcustomerProceed cF_k Q μBar (subcustomerCostToGo cF_k cP_k Q μBar d)
    match cP_k with
    | ⊤ => H q
    | (cp : ℝ) => min (H q) (cp + H Q)

@[simp]
lemma subcustomerCostToGo_zero (cF_k : ℝ) (cP_k : WithTop ℝ) (Q : ℕ) (μBar : ℝ≥0) (q : ℕ) :
    subcustomerCostToGo cF_k cP_k Q μBar 0 q = 0 :=
  rfl

lemma subcustomerCostToGo_succ_top (cF_k : ℝ) (Q : ℕ) (μBar : ℝ≥0) (d q : ℕ) :
    subcustomerCostToGo cF_k ⊤ Q μBar (d + 1) q =
      subcustomerProceed cF_k Q μBar (subcustomerCostToGo cF_k ⊤ Q μBar d) q :=
  rfl

lemma subcustomerCostToGo_succ_coe (cF_k cp : ℝ) (Q : ℕ) (μBar : ℝ≥0) (d q : ℕ) :
    subcustomerCostToGo cF_k (cp : WithTop ℝ) Q μBar (d + 1) q =
      min (subcustomerProceed cF_k Q μBar (subcustomerCostToGo cF_k (cp : WithTop ℝ) Q μBar d) q)
        (cp + subcustomerProceed cF_k Q μBar (subcustomerCostToGo cF_k (cp : WithTop ℝ) Q μBar d)
          Q) :=
  rfl

lemma subcustomerCostToGo_nonneg {cF_k : ℝ} (hcF : 0 ≤ cF_k) {cP_k : WithTop ℝ}
    (hcP : ∀ cp : ℝ, cP_k = (cp : WithTop ℝ) → 0 ≤ cp) (Q : ℕ) (μBar : ℝ≥0)
    (d q : ℕ) : 0 ≤ subcustomerCostToGo cF_k cP_k Q μBar d q := by
  induction d generalizing q with
  | zero => rw [subcustomerCostToGo_zero]
  | succ d ih =>
    have hH : ∀ q', 0 ≤ subcustomerProceed cF_k Q μBar
        (subcustomerCostToGo cF_k cP_k Q μBar d) q' := fun q' ↦ by
      rw [subcustomerProceed_def]
      exact tsum_nonneg fun s ↦ mul_nonneg
        (add_nonneg (mul_nonneg hcF (Nat.cast_nonneg _)) (ih _)) measureReal_nonneg
    cases hcp : cP_k with
    | top => rw [subcustomerCostToGo_succ_top]; exact hcp ▸ hH q
    | coe cp =>
      rw [subcustomerCostToGo_succ_coe]
      exact le_min (hcp ▸ hH q) (add_nonneg (hcP cp hcp) (hcp ▸ hH Q))

lemma subcustomerCostToGo_full (cF_k : ℝ) {cP_k : WithTop ℝ}
    (hcP : ∀ cp : ℝ, cP_k = (cp : WithTop ℝ) → 0 ≤ cp) (Q : ℕ) (μBar : ℝ≥0) (d : ℕ) :
    subcustomerCostToGo cF_k cP_k Q μBar (d + 1) Q =
      subcustomerProceed cF_k Q μBar (subcustomerCostToGo cF_k cP_k Q μBar d) Q := by
  cases hcp : cP_k with
  | top => rw [subcustomerCostToGo_succ_top]
  | coe cp =>
    rw [subcustomerCostToGo_succ_coe]
    exact min_eq_left (le_add_of_nonneg_left (hcP cp hcp))

lemma subcustomerCostToGo_le_proceed (cF_k : ℝ) (cP_k : WithTop ℝ) (Q : ℕ) (μBar : ℝ≥0)
    (d q : ℕ) :
    subcustomerCostToGo cF_k cP_k Q μBar (d + 1) q ≤
      subcustomerProceed cF_k Q μBar (subcustomerCostToGo cF_k cP_k Q μBar d) q := by
  cases cP_k with
  | top => rw [subcustomerCostToGo_succ_top]
  | coe cp => rw [subcustomerCostToGo_succ_coe]; exact min_le_left _ _

private lemma summable_measureReal_poisson (μBar : ℝ≥0) :
    Summable fun s : ℕ ↦ (poissonMeasure μBar).real {s} :=
  summable_measure_toReal (μ := poissonMeasure μBar) (fun s ↦ measurableSet_singleton s)
    (fun _ _ h ↦ Set.disjoint_singleton.mpr h)

private lemma tsum_measureReal_poisson (μBar : ℝ≥0) :
    ∑' s : ℕ, (poissonMeasure μBar).real {s} = 1 := by
  have h1 : Integrable (fun _ : ℕ ↦ (1 : ℝ)) (poissonMeasure μBar) := integrable_const (1 : ℝ)
  simpa [integral_const, probReal_univ] using (integral_countable h1).symm

private lemma summable_nat_mul_measureReal_poisson (μBar : ℝ≥0) :
    Summable fun s : ℕ ↦ (s : ℝ) * (poissonMeasure μBar).real {s} := by
  have hint : Integrable (fun s : ℕ ↦ (s : ℝ)) (poissonMeasure μBar) := by
    simpa using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure μBar (p := 1) (by norm_num)
  rw [← Measure.sum_smul_dirac (poissonMeasure μBar)] at hint
  simpa [Measure.real, mul_comm] using hint.summable_of_dirac

private lemma abs_proceed_term_le (cF : ℝ) {Q : ℕ} (hQ : 0 < Q) (V : ℕ → ℝ) {q : ℕ}
    (hq : q ≤ Q) (s : ℕ) :
    |cF * (failureTrips Q s q : ℝ) + V (residualAfter Q s q)| ≤
      |cF| * ((s : ℝ) / (Q : ℝ) + 1) + ∑ r ∈ Finset.range (Q + 1), |V r| := by
  have hres : residualAfter Q s q ≤ Q := residualAfter_le hQ hq
  have hVM : |V (residualAfter Q s q)| ≤ ∑ r ∈ Finset.range (Q + 1), |V r| :=
    Finset.single_le_sum (f := fun r ↦ |V r|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hres))
  have htrips : (failureTrips Q s q : ℝ) ≤ (s : ℝ) / (Q : ℝ) + 1 :=
    failureTrips_le_div_add_one hQ
  calc
    |cF * (failureTrips Q s q : ℝ) + V (residualAfter Q s q)|
        ≤ |cF * (failureTrips Q s q : ℝ)| + |V (residualAfter Q s q)| := abs_add_le _ _
    _ = |cF| * (failureTrips Q s q : ℝ) + |V (residualAfter Q s q)| := by
        rw [abs_mul, abs_of_nonneg (a := (failureTrips Q s q : ℝ)) (Nat.cast_nonneg _)]
    _ ≤ |cF| * ((s : ℝ) / (Q : ℝ) + 1) + ∑ r ∈ Finset.range (Q + 1), |V r| :=
        add_le_add (mul_le_mul_of_nonneg_left htrips (abs_nonneg _)) hVM

private lemma integrable_proceed_poisson (cF : ℝ) {Q : ℕ} (hQ : 0 < Q) (rate : ℝ≥0)
    (V : ℕ → ℝ) {q : ℕ} (hq : q ≤ Q) :
    Integrable (fun s : ℕ ↦ cF * (failureTrips Q s q : ℝ) + V (residualAfter Q s q))
      (poissonMeasure rate) := by
  have hint_id : Integrable (fun s : ℕ ↦ (s : ℝ)) (poissonMeasure rate) := by
    simpa using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure rate (p := 1) (by norm_num)
  let M : ℝ := ∑ r ∈ Finset.range (Q + 1), |V r|
  have hbound : Integrable (fun s : ℕ ↦ |cF| * ((s : ℝ) / (Q : ℝ) + 1) + M)
      (poissonMeasure rate) :=
    (((hint_id.div_const (Q : ℝ)).add (integrable_const 1)).const_mul |cF|).add
      (integrable_const M)
  refine hbound.mono' Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_proceed_term_le cF hQ V hq s

/-- Summability of the Poisson subcustomer Bellman expectation series for `q ≤ Q`. -/
lemma summable_subcustomerProceed (cF_k : ℝ) {Q : ℕ} (hQ : 0 < Q) (μBar : ℝ≥0)
    (V : ℕ → ℝ) {q : ℕ} (hq : q ≤ Q) :
    Summable fun s : ℕ ↦
      (cF_k * (failureTrips Q s q : ℝ) + V (residualAfter Q s q)) *
        (poissonMeasure μBar).real {s} := by
  let M : ℝ := ∑ r ∈ Finset.range (Q + 1), |V r|
  have hmaj : Summable fun s : ℕ ↦
      (|cF_k| / (Q : ℝ)) * ((s : ℝ) * (poissonMeasure μBar).real {s}) +
        (|cF_k| + M) * (poissonMeasure μBar).real {s} :=
    ((summable_nat_mul_measureReal_poisson μBar).mul_left _).add
      ((summable_measureReal_poisson μBar).mul_left _)
  refine Summable.of_norm_bounded hmaj fun s ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
  have hinner : |cF_k * (failureTrips Q s q : ℝ) + V (residualAfter Q s q)| ≤
      (|cF_k| / (Q : ℝ)) * (s : ℝ) + (|cF_k| + M) := by
    have hle := abs_proceed_term_le cF_k hQ V hq s
    have heq : |cF_k| * ((s : ℝ) / (Q : ℝ) + 1) + M =
        (|cF_k| / (Q : ℝ)) * (s : ℝ) + (|cF_k| + M) := by ring
    linarith
  calc
    |cF_k * (failureTrips Q s q : ℝ) + V (residualAfter Q s q)| * (poissonMeasure μBar).real {s}
        ≤ ((|cF_k| / (Q : ℝ)) * (s : ℝ) + (|cF_k| + M)) * (poissonMeasure μBar).real {s} :=
      mul_le_mul_of_nonneg_right hinner measureReal_nonneg
    _ = (|cF_k| / (Q : ℝ)) * ((s : ℝ) * (poissonMeasure μBar).real {s}) +
        (|cF_k| + M) * (poissonMeasure μBar).real {s} := by ring

/-- The difference `H 0 - H Q` for `subcustomerProceed` is at most `cF_k` whenever
`V 0 - V Q ≤ cF_k`, regardless of the preventive cost `cP_k : WithTop ℝ`. -/
theorem subcustomerProceed_zero_sub_full_le (cF_k : ℝ) {Q : ℕ} (hQ : 0 < Q) (μBar : ℝ≥0)
    {V : ℕ → ℝ} (hV : V 0 - V Q ≤ cF_k) :
    subcustomerProceed cF_k Q μBar V 0 - subcustomerProceed cF_k Q μBar V Q ≤ cF_k := by
  have hsum0 := summable_subcustomerProceed cF_k hQ μBar V (Nat.zero_le Q)
  have hsumQ := summable_subcustomerProceed cF_k hQ μBar V le_rfl
  rw [subcustomerProceed_def, subcustomerProceed_def, ← hsum0.tsum_sub hsumQ]
  have hmaj : Summable fun s : ℕ ↦ cF_k * (poissonMeasure μBar).real {s} :=
    (summable_measureReal_poisson μBar).mul_left cF_k
  have hle := (hsum0.sub hsumQ).tsum_le_tsum (fun s ↦ ?_) hmaj
  · refine le_trans hle ?_
    rw [tsum_mul_left, tsum_measureReal_poisson, mul_one]
  · simp only [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    cases s with
    | zero =>
      have hψ0 : failureTrips Q 0 0 = 0 := failureTrips_eq_zero_of_le le_rfl
      have hψQ : failureTrips Q 0 Q = 0 := failureTrips_eq_zero_of_le (Nat.zero_le Q)
      simp [residualAfter_def, hψ0, hψQ]; linarith
    | succ s =>
      rw [failureTrips_zero_eq_add_one hQ (Nat.succ_pos s),
        residualAfter_zero_eq_full hQ (Nat.succ_pos s), Nat.cast_add, Nat.cast_one]
      linarith

lemma subcustomerCostToGo_zero_sub_full_le {cF_k : ℝ} (hcF : 0 ≤ cF_k) {cP_k : WithTop ℝ}
    (hcP : ∀ cp : ℝ, cP_k = (cp : WithTop ℝ) → 0 ≤ cp) {Q : ℕ} (hQ : 0 < Q) (μBar : ℝ≥0)
    (d : ℕ) :
    subcustomerCostToGo cF_k cP_k Q μBar d 0 - subcustomerCostToGo cF_k cP_k Q μBar d Q ≤ cF_k := by
  induction d with
  | zero => simpa using hcF
  | succ d ih =>
    have h0 := subcustomerCostToGo_le_proceed cF_k cP_k Q μBar d 0
    have hQeq := subcustomerCostToGo_full cF_k hcP Q μBar d
    have hstep := subcustomerProceed_zero_sub_full_le cF_k hQ μBar ih
    linarith

private lemma subcustomerProceed_antitoneOn_of {cF_k : ℝ} {Q : ℕ}
    (hQ : 0 < Q) (μBar : ℝ≥0) {V : ℕ → ℝ} (hanti : AntitoneOn V (Set.Icc 0 Q))
    (hdiff : V 0 - V Q ≤ cF_k) :
    AntitoneOn (subcustomerProceed cF_k Q μBar V) (Set.Icc 0 Q) := by
  intro q₁ hq₁ q₂ hq₂ hq₁₂
  rw [subcustomerProceed_def, subcustomerProceed_def]
  refine (summable_subcustomerProceed cF_k hQ μBar V hq₂.2).tsum_le_tsum (fun s ↦ ?_)
    (summable_subcustomerProceed cF_k hQ μBar V hq₁.2)
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  have hr₁ : residualAfter Q s q₁ ≤ Q := residualAfter_le hQ hq₁.2
  have hr₂ : residualAfter Q s q₂ ≤ Q := residualAfter_le hQ hq₂.2
  rcases failureTrips_diff_le_one hQ hq₁₂ hq₂.2 with hψ | hψ
  · have hz₁ := residualAfter_eq_add_sub (Q := Q) (s := s) (q := q₁) hQ
    have hz₂ := residualAfter_eq_add_sub (Q := Q) (s := s) (q := q₂) hQ
    have hzr : (residualAfter Q s q₁ : ℤ) ≤ residualAfter Q s q₂ := by
      rw [hz₁, hz₂, hψ]; gcongr
    have hV := hanti ⟨Nat.zero_le _, hr₁⟩ ⟨Nat.zero_le _, hr₂⟩ (Int.ofNat_le.mp hzr)
    rw [hψ]
    linarith
  · have hV₂ : V (residualAfter Q s q₂) ≤ V 0 :=
      hanti ⟨Nat.zero_le _, Nat.zero_le _⟩ ⟨Nat.zero_le _, hr₂⟩ (Nat.zero_le _)
    have hV₁ : V Q ≤ V (residualAfter Q s q₁) :=
      hanti ⟨Nat.zero_le _, hr₁⟩ ⟨Nat.zero_le _, le_rfl⟩ hr₁
    rw [hψ, Nat.cast_add, Nat.cast_one]
    linarith

/-- The Poisson subcustomer Bellman cost-to-go `q ↦ subcustomerCostToGo cF_k cP_k Q μBar d q`
is non-increasing on `[0, Q]` for all `0 ≤ cF_k` and all nonnegative `cP_k : WithTop ℝ`
(including `cP_k = ⊤` and `cP_k > cF_k`). -/
theorem subcustomerCostToGo_antitoneOn {cF_k : ℝ} (hcF : 0 ≤ cF_k) {cP_k : WithTop ℝ}
    (hcP : ∀ cp : ℝ, cP_k = (cp : WithTop ℝ) → 0 ≤ cp) {Q : ℕ} (hQ : 0 < Q)
    (μBar : ℝ≥0) (d : ℕ) :
    AntitoneOn (subcustomerCostToGo cF_k cP_k Q μBar d) (Set.Icc 0 Q) := by
  induction d with
  | zero => intro q₁ _ q₂ _ _; simp
  | succ d ih =>
    have hH := subcustomerProceed_antitoneOn_of hQ μBar ih
      (subcustomerCostToGo_zero_sub_full_le hcF hcP hQ μBar d)
    intro q₁ hq₁ q₂ hq₂ hq₁₂
    cases cP_k with
    | top =>
      rw [subcustomerCostToGo_succ_top, subcustomerCostToGo_succ_top]
      exact hH hq₁ hq₂ hq₁₂
    | coe cp =>
      rw [subcustomerCostToGo_succ_coe, subcustomerCostToGo_succ_coe]
      exact min_le_min (hH hq₁ hq₂ hq₁₂) le_rfl

private lemma subcustomerProceed_eq_integral (cF : ℝ) {Q : ℕ} (hQ : 0 < Q) (rate : ℝ≥0)
    (V : ℕ → ℝ) {q : ℕ} (hq : q ≤ Q) :
    subcustomerProceed cF Q rate V q =
      ∫ s : ℕ, (cF * (failureTrips Q s q : ℝ) + V (residualAfter Q s q))
        ∂(poissonMeasure rate) := by
  have hcount := (integral_countable (integrable_proceed_poisson cF hQ rate V hq)).symm
  simp only [smul_eq_mul] at hcount
  rw [subcustomerProceed_def, ← hcount]
  exact tsum_congr fun s ↦ mul_comm _ _

private lemma subcustomerProceed_add_rate (cF : ℝ) {Q : ℕ} (hQ : 0 < Q) (r₁ r₂ : ℝ≥0)
    (V : ℕ → ℝ) {q : ℕ} (hq : q ≤ Q) :
    subcustomerProceed cF Q (r₁ + r₂) V q =
      subcustomerProceed cF Q r₁ (subcustomerProceed cF Q r₂ V) q := by
  rw [subcustomerProceed_eq_integral cF hQ (r₁ + r₂) V hq,
    ← poissonMeasure_conv_poissonMeasure r₁ r₂]
  have hint_conv : Integrable
      (fun s : ℕ ↦ cF * (failureTrips Q s q : ℝ) + V (residualAfter Q s q))
      (poissonMeasure r₁ ∗ poissonMeasure r₂) := by
    rw [poissonMeasure_conv_poissonMeasure r₁ r₂]
    exact integrable_proceed_poisson cF hQ (r₁ + r₂) V hq
  rw [integral_conv hint_conv]
  have hinner : ∀ s₁ : ℕ,
      ∫ s₂ : ℕ, (cF * (failureTrips Q (s₁ + s₂) q : ℝ) + V (residualAfter Q (s₁ + s₂) q))
        ∂(poissonMeasure r₂) =
      cF * (failureTrips Q s₁ q : ℝ) +
        subcustomerProceed cF Q r₂ V (residualAfter Q s₁ q) := fun s₁ ↦ by
    have hfun : (fun s₂ : ℕ ↦
        cF * (failureTrips Q (s₁ + s₂) q : ℝ) + V (residualAfter Q (s₁ + s₂) q)) =
        fun s₂ : ℕ ↦ cF * (failureTrips Q s₁ q : ℝ) +
          (cF * (failureTrips Q s₂ (residualAfter Q s₁ q) : ℝ) +
            V (residualAfter Q s₂ (residualAfter Q s₁ q))) := by
      ext s₂
      rw [failureTrips_add hQ hq, residualAfter_add hQ hq, Nat.cast_add]
      ring
    rw [hfun, integral_add (integrable_const _)
      (integrable_proceed_poisson cF hQ r₂ V (residualAfter_le hQ hq)),
      integral_const, probReal_univ, one_smul,
      ← subcustomerProceed_eq_integral cF hQ r₂ V (residualAfter_le hQ hq)]
  simp_rw [hinner]
  exact (subcustomerProceed_eq_integral cF hQ r₁ (subcustomerProceed cF Q r₂ V) hq).symm

private lemma subcustomerProceed_zero_rate (cF : ℝ) (Q : ℕ) (V : ℕ → ℝ) (q : ℕ) :
    subcustomerProceed cF Q 0 V q = V q := by
  rw [subcustomerProceed_def, TauCeti.Probability.poissonMeasure_zero]
  rw [tsum_eq_single 0]
  · have hψ : failureTrips Q 0 q = 0 := failureTrips_eq_zero_of_le (Nat.zero_le q)
    have hr : residualAfter Q 0 q = q := by rw [residualAfter_def, hψ]; simp
    simp [hψ, hr]
  · intro s hs
    simp [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton s), hs]

private lemma subcustomerProceed_congr_on {cF : ℝ} {Q : ℕ} (hQ : 0 < Q) (μBar : ℝ≥0)
    {V₁ V₂ : ℕ → ℝ} (hV : ∀ q' ≤ Q, V₁ q' = V₂ q') {q : ℕ} (hq : q ≤ Q) :
    subcustomerProceed cF Q μBar V₁ q = subcustomerProceed cF Q μBar V₂ q := by
  rw [subcustomerProceed_def, subcustomerProceed_def]
  exact tsum_congr fun s ↦ by rw [hV _ (residualAfter_le hQ hq)]

private lemma subcustomerProceed_mul_nat_eq_iterate (cF : ℝ) {Q : ℕ} (hQ : 0 < Q) (μBar : ℝ≥0)
    (r : ℕ) (V : ℕ → ℝ) {q : ℕ} (hq : q ≤ Q) :
    subcustomerProceed cF Q ((r : ℝ≥0) * μBar) V q =
      (subcustomerProceed cF Q μBar)^[r] V q := by
  induction r generalizing q with
  | zero =>
    simp [subcustomerProceed_zero_rate]
  | succ r ih =>
    have hrate : ((r + 1 : ℕ) : ℝ≥0) * μBar = μBar + (r : ℝ≥0) * μBar := by
      push_cast; ring
    rw [hrate, subcustomerProceed_add_rate cF hQ μBar ((r : ℝ≥0) * μBar) V hq,
      Function.iterate_succ_apply']
    exact subcustomerProceed_congr_on hQ μBar (fun _ hq' ↦ ih hq') hq

private lemma subcustomerCostToGo_add_le_iterate_proceed {cF_k cF_v : ℝ}
    (hcF_le : cF_k ≤ cF_v) (cP_k : WithTop ℝ) {Q : ℕ} (hQ : 0 < Q) (μBar : ℝ≥0)
    (d r : ℕ) {W : ℕ → ℝ} (hW : ∀ q' ≤ Q, subcustomerCostToGo cF_k cP_k Q μBar d q' ≤ W q') :
    ∀ q ≤ Q,
      subcustomerCostToGo cF_k cP_k Q μBar (d + r) q ≤
        (subcustomerProceed cF_v Q μBar)^[r] W q := by
  induction r with
  | zero =>
    intro q hq
    simpa using hW q hq
  | succ r ih =>
    intro q hq
    rw [← add_assoc, Function.iterate_succ_apply']
    refine le_trans (subcustomerCostToGo_le_proceed cF_k cP_k Q μBar (d + r) q) ?_
    rw [subcustomerProceed_def, subcustomerProceed_def]
    refine (summable_subcustomerProceed cF_k hQ μBar _ hq).tsum_le_tsum (fun s ↦ ?_)
      (summable_subcustomerProceed cF_v hQ μBar _ hq)
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    have hres : residualAfter Q s q ≤ Q := residualAfter_le hQ hq
    exact add_le_add (mul_le_mul_of_nonneg_right hcF_le (Nat.cast_nonneg _)) (ih _ hres)

private lemma orProceed_eq_subcustomerProceed_of_poisson {ι : Type*} (c : MetricCost ι)
    (bF bP : ℝ) (Q : ℕ) (ν : ι → Measure ℕ) (v : ι) (rest : List ι) (rate : ℝ≥0)
    (hν : ν v = poissonMeasure rate) (q : ℕ) :
    orProceed c bF bP Q ν v rest q =
      subcustomerProceed (failureCost c bF v) Q rate (orCostToGo c bF bP Q ν (some v) rest) q := by
  rw [orProceed_def, subcustomerProceed_def, hν]

/-- **Poisson subcustomer splitting lemma (oriented)**: if every customer `i` along a `Nodup`
path `p` has a Poisson demand law of rate `(mMult i : ℝ≥0) * μBar` and failure and edge-preventive
costs bounded below by `cF_k` and `cP_k`, then `subcustomerCostToGo` on
`∑ i ∈ pathNodes p, mMult i` subcustomers of mean `μBar` at capacity `Q` is at most
`orOrientedRecourse c bF bP Q ν p`. -/
theorem subcustomerCostToGo_le_orOrientedRecourse {ι : Type*} {c : MetricCost ι} {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    {mMult : ι → ℕ} {μBar : ℝ≥0} {cF_k : ℝ}
    {cP_k : WithTop ℝ} (hcP : ∀ cp : ℝ, cP_k = (cp : WithTop ℝ) → 0 ≤ cp) :
    ∀ (p : List ι), p.Nodup →
      (∀ i ∈ p, ν i = poissonMeasure ((mMult i : ℝ≥0) * μBar)) →
      (∀ i ∈ p, cF_k ≤ failureCost c bF i) →
      (∀ e ∈ pathEdges p, cP_k ≤ (edgePreventiveCost c bP e : WithTop ℝ)) →
      subcustomerCostToGo cF_k cP_k Q μBar (∑ i ∈ pathNodes p, mMult i) Q ≤
        orOrientedRecourse c bF bP Q ν p := by
  have hgen : ∀ (p : List ι) (prev : Option ι) (q : ℕ), q ≤ Q → p.Nodup →
      (∀ i ∈ p, ν i = poissonMeasure ((mMult i : ℝ≥0) * μBar)) →
      (∀ i ∈ p, cF_k ≤ failureCost c bF i) →
      (∀ e ∈ pathEdges p, cP_k ≤ (edgePreventiveCost c bP e : WithTop ℝ)) →
      (∀ v rest, p = v :: rest →
        (prev = none ∧ q = Q) ∨ cP_k ≤ (preventiveCost c bP prev (some v) : WithTop ℝ)) →
      subcustomerCostToGo cF_k cP_k Q μBar (∑ i ∈ pathNodes p, mMult i) q ≤
        orCostToGo c bF bP Q ν prev p q := by
    intro p
    classical
    induction p with
    | nil =>
      intro prev q _ _ _ _ _ _
      simp
    | cons v rest ih =>
      intro prev q hq hnodup hν hcF_p hcE hprev
      have hv_not_nodes : v ∉ pathNodes rest := by
        simpa [mem_pathNodes_iff] using (List.nodup_cons.mp hnodup).1
      let r : ℕ := mMult v
      let d : ℕ := ∑ i ∈ pathNodes rest, mMult i
      have hsum_split : ∑ i ∈ pathNodes (v :: rest), mMult i = d + r := by
        rw [pathNodes_cons, Finset.sum_insert hv_not_nodes, add_comm]
      have ih_rest : ∀ q' ≤ Q,
          subcustomerCostToGo cF_k cP_k Q μBar d q' ≤ orCostToGo c bF bP Q ν (some v) rest q' :=
        fun q' hq' ↦ ih (some v) q' hq' (List.nodup_cons.mp hnodup).2
          (fun i hi ↦ hν i (List.mem_cons_of_mem _ hi))
          (fun i hi ↦ hcF_p i (List.mem_cons_of_mem _ hi))
          (fun e he ↦ hcE e (pathEdges_subset_of_infix ⟨[v], [], List.append_nil _⟩ he))
          (fun w ws hrest ↦ Or.inr (by
            subst hrest
            rw [← edgePreventiveCost_mk c bP]
            exact hcE _ (by rw [pathEdges_cons_cons]; exact Finset.mem_insert_self _ _)))
      have hproceed_le : ∀ q' ≤ Q,
          subcustomerCostToGo cF_k cP_k Q μBar (d + r) q' ≤ orProceed c bF bP Q ν v rest q' :=
        fun q' hq' ↦ by
          rw [orProceed_eq_subcustomerProceed_of_poisson c bF bP Q ν v rest _
            (hν v List.mem_cons_self) q',
            subcustomerProceed_mul_nat_eq_iterate _ hQ μBar r _ hq']
          exact subcustomerCostToGo_add_le_iterate_proceed (hcF_p v List.mem_cons_self) cP_k hQ
            μBar d r ih_rest q' hq'
      rw [hsum_split]
      rcases hprev v rest rfl with ⟨hnone, hqQ⟩ | hcP_le
      · rw [hnone, hqQ, orCostToGo_full c bF hbP Q ν none v rest]
        exact hproceed_le Q le_rfl
      · rw [orCostToGo_cons]
        refine le_min (hproceed_le q hq) ?_
        cases hcp_val : cP_k with
        | top =>
          rw [hcp_val] at hcP_le
          exact absurd hcP_le (not_le_of_gt (WithTop.coe_lt_top _))
        | coe cp =>
          rw [hcp_val] at hcP_le
          have hcp_real : cp ≤ preventiveCost c bP prev (some v) := WithTop.coe_le_coe.mp hcP_le
          have hQ_sub : subcustomerCostToGo cF_k (cp : WithTop ℝ) Q μBar (d + r) Q ≤
              orProceed c bF bP Q ν v rest Q := by
            simpa [hcp_val] using hproceed_le Q le_rfl
          cases hdr : d + r with
          | zero =>
            rw [subcustomerCostToGo_zero]
            exact add_nonneg (preventiveCost_nonneg c hbP prev (some v))
              (orProceed_nonneg c hbF hbP Q ν v rest Q)
          | succ m =>
            have hle_cp : subcustomerCostToGo cF_k (cp : WithTop ℝ) Q μBar (m + 1) q ≤
                cp + subcustomerProceed cF_k Q μBar
                  (subcustomerCostToGo cF_k (cp : WithTop ℝ) Q μBar m) Q := by
              rw [subcustomerCostToGo_succ_coe]
              exact min_le_right _ _
            have hfull := subcustomerCostToGo_full cF_k
              (fun cp' h ↦ hcP cp' (hcp_val.trans h)) Q μBar m
            rw [← hdr] at hle_cp hfull ⊢
            linarith
  intro p hp hν hcF_p hcE
  rw [orOrientedRecourse_def]
  exact hgen p none Q le_rfl hp hν hcF_p hcE (fun _ _ _ ↦ Or.inl ⟨rfl, rfl⟩)

/-- **Poisson subcustomer splitting lemma (unoriented)**: lower bound on `orRecourse` by
`subcustomerCostToGo` along any `Nodup` route `p`. -/
theorem subcustomerCostToGo_le_orRecourse {ι : Type*} {c : MetricCost ι} {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    {mMult : ι → ℕ} {μBar : ℝ≥0} {cF_k : ℝ}
    {cP_k : WithTop ℝ} (hcP : ∀ cp : ℝ, cP_k = (cp : WithTop ℝ) → 0 ≤ cp)
    {p : List ι} (hp : p.Nodup)
    (hν : ∀ i ∈ p, ν i = poissonMeasure ((mMult i : ℝ≥0) * μBar))
    (hcF_p : ∀ i ∈ p, cF_k ≤ failureCost c bF i)
    (hcE : ∀ e ∈ pathEdges p, cP_k ≤ (edgePreventiveCost c bP e : WithTop ℝ)) :
    subcustomerCostToGo cF_k cP_k Q μBar (∑ i ∈ pathNodes p, mMult i) Q ≤
      orRecourse c bF bP Q ν p := by
  rw [orRecourse_def]
  refine le_min
    (subcustomerCostToGo_le_orOrientedRecourse hbF hbP hQ hcP p hp hν hcF_p hcE) ?_
  have hrev := subcustomerCostToGo_le_orOrientedRecourse hbF hbP hQ hcP p.reverse
    (List.nodup_reverse.mpr hp)
    (fun i hi ↦ hν i (List.mem_reverse.mp hi))
    (fun i hi ↦ hcF_p i (List.mem_reverse.mp hi))
    (fun e he ↦ hcE e (pathEdges_reverse p ▸ he))
  simpa [pathNodes_reverse] using hrev

/-- **Edge-set Poisson lower bound ($\mathcal{L}^2_{E_S}$)**: DP lower bound on the minimum OR
recourse over partitions of `S` into `mS` feasible paths using only edges in `E_S` under
independent Poisson demands with arbitrary real step `μBar > 0`. -/
theorem lb2_edgeSubset_lower_bound {ι : Type*} {c : MetricCost ι} {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (mS : ℕ)
    (μ : ι → ℝ) (mMult : ι → ℕ) (μBar : ℝ≥0) (hμBar : 0 < μBar)
    (hμ_eq : ∀ i ∈ S, μ i = (mMult i : ℝ) * (μBar : ℝ))
    (hν : ∀ i ∈ S, ν i = poissonMeasure ((mMult i : ℝ≥0) * μBar)) (f : ℝ) :
    dpAlloc (fun k y ↦ subcustomerCostToGo (minFailureCostFrom c bF S ord k)
        (minPreventiveCostFromEdges c bP S ord E_S k) Q μBar y Q)
      (Nat.floor (f * (Q : ℝ) / (μBar : ℝ))) mS (∑ i ∈ S, mMult i) ≤
      minRecoursePartitionEdges (orRecourse c bF bP Q ν) μ f (Q : ℝ) S E_S mS := by
  refine dpAlloc_le_minRecoursePartitionEdges_of_path_bound
    (orRecourse c bF bP Q ν) _ S ord E_S mS μ mMult (μBar : ℝ) (NNReal.coe_pos.mpr hμBar) hμ_eq
    f Q fun k q _ hfeas htail hE ↦ ?_
  refine subcustomerCostToGo_le_orRecourse hbF hbP hQ
    (minPreventiveCostFromEdges_nonneg c hbP S ord E_S k) hfeas.2.1
    (fun i hi ↦ hν i (tailSet_subset S ord k (htail (mem_pathNodes_iff.mpr hi))))
    (fun i hi ↦ minFailureCostFrom_le_of_mem c bF (htail (mem_pathNodes_iff.mpr hi)))
    (fun e he ↦ minPreventiveCostFromEdges_le_of_mem c bP (hE he)
      (edgeSetOf_mono htail (pathEdges_subset_edgeSetOf hfeas.2.1 he)))

/-- Poisson subcustomer dynamic-programming lower bound ($\mathcal{L}^2_S$) on the minimum OR
recourse over all partitions of `S` into `mS` feasible paths under independent Poisson demands
with arbitrary real step `μBar > 0`. -/
theorem lb2_poisson_lower_bound {ι : Type*} {c : MetricCost ι} {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    (S : Finset ι) (ord : Fin S.card ≃ S) (mS : ℕ)
    (μ : ι → ℝ) (mMult : ι → ℕ) (μBar : ℝ≥0) (hμBar : 0 < μBar)
    (hμ_eq : ∀ i ∈ S, μ i = (mMult i : ℝ) * (μBar : ℝ))
    (hν : ∀ i ∈ S, ν i = poissonMeasure ((mMult i : ℝ≥0) * μBar)) (f : ℝ) :
    dpAlloc (fun k y ↦ subcustomerCostToGo (minFailureCostFrom c bF S ord k)
        (minPreventiveCostFrom c bP S ord k) Q μBar y Q)
      (Nat.floor (f * (Q : ℝ) / (μBar : ℝ))) mS (∑ i ∈ S, mMult i) ≤
      minRecoursePartition (orRecourse c bF bP Q ν) μ f (Q : ℝ) S mS := by
  rw [← minRecoursePartitionEdges_eq_minRecoursePartition]
  exact lb2_edgeSubset_lower_bound hbF hbP hQ S ord (edgeSetOf S) mS
    μ mMult μBar hμBar hμ_eq hν f

/-- Natural-demand specialization of `lb2_edgeSubset_lower_bound` using `μBar = S.gcd μNat`. -/
theorem lb2_edgeSubset_lower_bound_nat {ι : Type*} {c : MetricCost ι} {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    (S : Finset ι) (ord : Fin S.card ≃ S) (E_S : Finset (Sym2 (Option ι))) (mS : ℕ)
    (μNat : ι → ℕ) (hμ_gcd : 0 < S.gcd μNat)
    (hν : ∀ i ∈ S, ν i = poissonMeasure (μNat i : ℝ≥0)) (f : ℝ) :
    dpAlloc (fun k y ↦ subcustomerCostToGo (minFailureCostFrom c bF S ord k)
        (minPreventiveCostFromEdges c bP S ord E_S k) Q ((S.gcd μNat : ℕ) : ℝ≥0) y Q)
      (Nat.floor (f * (Q : ℝ) / ((S.gcd μNat : ℕ) : ℝ))) mS ((∑ i ∈ S, μNat i) / S.gcd μNat) ≤
      minRecoursePartitionEdges (orRecourse c bF bP Q ν) (fun i ↦ (μNat i : ℝ)) f (Q : ℝ)
        S E_S mS := by
  have h := lb2_edgeSubset_lower_bound (c := c) (ν := ν) hbF hbP hQ S ord E_S mS
    (fun i ↦ (μNat i : ℝ)) (fun i ↦ μNat i / S.gcd μNat) ((S.gcd μNat : ℕ) : ℝ≥0)
    (Nat.cast_pos.mpr hμ_gcd)
    (fun i hi ↦ by
      rw [NNReal.coe_natCast, ← Nat.cast_mul, Nat.div_mul_cancel (Finset.gcd_dvd hi)])
    (fun i hi ↦ by rw [hν i hi, ← Nat.cast_mul, Nat.div_mul_cancel (Finset.gcd_dvd hi)])
    f
  simp only [NNReal.coe_natCast] at h
  rwa [sum_div_gcd_eq S μNat hμ_gcd] at h

/-- Natural-demand specialization of `lb2_poisson_lower_bound` using `μBar = S.gcd μNat`. -/
theorem lb2_poisson_lower_bound_nat {ι : Type*} {c : MetricCost ι} {bF bP : ℝ}
    (hbF : 0 ≤ bF) (hbP : 0 ≤ bP) {Q : ℕ} (hQ : 0 < Q) {ν : ι → Measure ℕ}
    (S : Finset ι) (ord : Fin S.card ≃ S) (mS : ℕ) (μNat : ι → ℕ)
    (hμ_gcd : 0 < S.gcd μNat) (hν : ∀ i ∈ S, ν i = poissonMeasure (μNat i : ℝ≥0)) (f : ℝ) :
    dpAlloc (fun k y ↦ subcustomerCostToGo (minFailureCostFrom c bF S ord k)
        (minPreventiveCostFrom c bP S ord k) Q ((S.gcd μNat : ℕ) : ℝ≥0) y Q)
      (Nat.floor (f * (Q : ℝ) / ((S.gcd μNat : ℕ) : ℝ))) mS ((∑ i ∈ S, μNat i) / S.gcd μNat) ≤
      minRecoursePartition (orRecourse c bF bP Q ν) (fun i ↦ (μNat i : ℝ)) f (Q : ℝ) S mS := by
  rw [← minRecoursePartitionEdges_eq_minRecoursePartition]
  exact lb2_edgeSubset_lower_bound_nat hbF hbP hQ S ord (edgeSetOf S) mS μNat hμ_gcd hν f

end PoissonLowerBound

attribute [nolint defsWithUnderscore] dpAlloc tailSet edgePreventiveCost minFailureCostFrom
  tailEdges minPreventiveCostFromEdges minPreventiveCostFrom minRecourseActionCostFromEdges
  minRecourseActionCostFrom minRecoursePartitionEdges subcustomerProceed subcustomerCostToGo

end Papers.arxiv_2508_05877
