module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chetkar Jha, Mingyao Li, Ian Barnett,
   "Multiple Hypothesis Testing To Estimate The Number Of Communities in Stochastic Block
   Models", arXiv:2507.15471 (v2), https://arxiv.org/abs/2507.15471. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15471.NullBlockHelpers
public import Papers.arxiv_2507_15471.ConsistencyWitness

/-!
# Common-Neighbor Community Recovery for Balanced Equi-Assortative SBMs

Genuine graph-only community membership estimator `commonNeighborEstimator` (assigning each
vertex `i` to the anchor block `k ∈ Fin K` maximizing common neighbors with vertex `⟨k, _⟩`)
and its consistency proof via disjoint-neighborhood mutual independence and Hoeffding's
inequality under standard Lean axioms.

## Main results

* `Papers.arxiv_2507_15471.iIndepFun_finset_prod_edgeIndicator`: products of edge indicators
  over pairwise-disjoint edge sets are mutually independent under
  `SimpleGraph.inhomogeneousRandomMeasure`.
* `Papers.arxiv_2507_15471.commonNeighborCount`,
  `Papers.arxiv_2507_15471.commonNeighborEstimator`: graph-only common-neighbor score and
  maximum-score block assignment.
* `Papers.arxiv_2507_15471.commonNeighborEstimator_isConsistent`: exact recovery in probability
  for balanced constant-gap assortative SBMs whenever `K^2 * log(n + 2) / (n + 1) → 0`.

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`):
  Definition `\label{cons.def}` (`main.tex:280-285`), Theorem `\label{est.TW.thm}`
  (`main.tex:348-356`), Corollary `\label{cor.est.TW}` (`main.tex:364-371`), and Corollary
  `\label{hatk}` (`main.tex:432-437`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2507_15471

/-! ### Independence Over Disjoint Edge Subsets and Common-Neighbor Estimator -/

/-- Products of edge indicators over pairwise-disjoint finite sets of non-diagonal vertex pairs are
mutually independent under `SimpleGraph.inhomogeneousRandomMeasure`. -/
theorem iIndepFun_finset_prod_edgeIndicator {V κ : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) (E : κ → Finset {e : Sym2 V // ¬ e.IsDiag})
    (hdisj : Pairwise (Function.onFun Disjoint E)) :
    iIndepFun (fun q (A : SimpleGraph V) ↦
      ∏ e ∈ E q, ({G : SimpleGraph V | e.1 ∈ G.edgeSet}).indicator (fun _ ↦ (1 : ℝ)) A)
      (SimpleGraph.inhomogeneousRandomMeasure V p) := by
  classical
  let μ := SimpleGraph.inhomogeneousRandomMeasure V p
  let edgeInd : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V → ℝ := fun e A ↦
    ({G : SimpleGraph V | e.1 ∈ G.edgeSet}).indicator (fun _ ↦ (1 : ℝ)) A
  let Y : κ → SimpleGraph V → ℝ := fun q A ↦ ∏ e ∈ E q, edgeInd e A
  have hbase := iIndepFun_edgeIndicator_inhomogeneousRandomMeasure p
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.set_biInter_insert, Finset.prod_insert ha,
      ← ih (fun q hq ↦ hsets q (Finset.mem_insert_of_mem hq))]
    let B : Finset {e : Sym2 V // ¬ e.IsDiag} := S.biUnion E
    have hdisj_aB : Disjoint (E a) B := by
      rw [Finset.disjoint_left]
      intro e hea heb
      rcases Finset.mem_biUnion.mp heb with ⟨q, hq, heq⟩
      have hne : a ≠ q := fun hqa ↦ ha (hqa ▸ hq)
      exact Finset.disjoint_left.mp (hdisj hne) hea heq
    have htuple := hbase.indepFun_finset (E a) B hdisj_aB (fun _ ↦ Measurable.of_discrete)
    let φ : (E a → ℝ) → ℝ := fun x ↦ ∏ e : E a, x e
    have hφ_meas : Measurable φ :=
      Finset.measurable_prod Finset.univ fun e _ ↦ measurable_pi_apply e
    let ψ : (B → ℝ) → (S → ℝ) := fun y q ↦
      ∏ e : E q.1, y ⟨e.1, Finset.subset_biUnion_of_mem E q.2 e.2⟩
    have hψ_meas : Measurable ψ :=
      measurable_pi_iff.mpr fun q ↦
        Finset.measurable_prod Finset.univ fun e _ ↦ measurable_pi_apply _
    have hcomp := htuple.comp hφ_meas hψ_meas
    let U : Set ℝ := sets a
    let Vset : Set (S → ℝ) := Set.univ.pi fun q : S ↦ sets q.1
    have hU : MeasurableSet U := hsets a (Finset.mem_insert_self a S)
    have hV : MeasurableSet Vset :=
      MeasurableSet.univ_pi fun q ↦ hsets q.1 (Finset.mem_insert_of_mem q.2)
    have hpre1 : (φ ∘ fun A (e : E a) ↦ edgeInd e.1 A) ⁻¹' U = Y a ⁻¹' sets a := by
      ext A
      simp only [Set.mem_preimage, Function.comp_apply, U, φ, Y]
      rw [Finset.prod_coe_sort (E a) (fun e ↦ edgeInd e A)]
    have hpre2 : (ψ ∘ fun A (e : B) ↦ edgeInd e.1 A) ⁻¹' Vset =
        ⋂ q ∈ S, Y q ⁻¹' sets q := by
      ext A
      simp only [Set.mem_preimage, Function.comp_apply, Set.mem_univ_pi, Set.mem_iInter,
        Subtype.forall, Vset, ψ, Y]
      refine ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
      · have h1 := h q hq
        rwa [Finset.prod_coe_sort (E q) (fun e ↦ edgeInd e A)] at h1
      · rw [Finset.prod_coe_sort (E q) (fun e ↦ edgeInd e A)]
        exact h q hq
    have hmul := hcomp.measure_inter_preimage_eq_mul U Vset hU hV
    rwa [hpre1, hpre2] at hmul

/-- Number of common neighbors of vertex `i` and anchor vertex `⟨k % (n + 1), _⟩` distinct from
both. -/
def commonNeighborCount {n K : ℕ}
    (A : SimpleGraph (Fin (n + 1))) [DecidableRel A.Adj]
    (i : Fin (n + 1)) (k : Fin K) : ℕ :=
  let v : Fin (n + 1) := ⟨k.1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  (Finset.univ.filter fun w : Fin (n + 1) ↦ w ≠ i ∧ w ≠ v ∧ A.Adj i w ∧ A.Adj v w).card

/-- Graph-only community estimator assigning each vertex `i` to the block `k : Fin K` maximizing
the common-neighbor count with vertex `⟨k % (n + 1), _⟩`. -/
noncomputable def commonNeighborEstimator (n K : ℕ) (hK1 : 1 ≤ K)
    (A : SimpleGraph (Fin (n + 1))) (i : Fin (n + 1)) : Fin K := by
  classical
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK1⟩, Finset.mem_univ _⟩
  exact (Finset.univ.exists_max_image (fun k : Fin K ↦ commonNeighborCount A i k) hne).choose

private lemma commonNeighborCount_congr_dec {n K : ℕ}
    (A : SimpleGraph (Fin (n + 1))) (d₁ d₂ : DecidableRel A.Adj)
    (i : Fin (n + 1)) (k : Fin K) :
    @commonNeighborCount n K A d₁ i k = @commonNeighborCount n K A d₂ i k := by
  rw [Subsingleton.elim d₁ d₂]

private lemma commonNeighborEstimator_eq_of_strict_max {n K : ℕ} (hK1 : 1 ≤ K)
    (A : SimpleGraph (Fin (n + 1))) [DecidableRel A.Adj] (i : Fin (n + 1)) (k₀ : Fin K)
    (hmax : ∀ k' : Fin K, k' ≠ k₀ →
      commonNeighborCount A i k' < commonNeighborCount A i k₀) :
    commonNeighborEstimator n K hK1 A i = k₀ := by
  classical
  unfold commonNeighborEstimator
  set hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK1⟩, Finset.mem_univ _⟩
  set kMax := (Finset.univ.exists_max_image
    (fun k : Fin K ↦ @commonNeighborCount n K A (Classical.decRel A.Adj) i k) hne).choose
  have hspec := (Finset.univ.exists_max_image
    (fun k : Fin K ↦ @commonNeighborCount n K A (Classical.decRel A.Adj) i k) hne).choose_spec
  have hge := hspec.2 k₀ (Finset.mem_univ k₀)
  by_contra hne_k
  have hlt := hmax kMax hne_k
  rw [commonNeighborCount_congr_dec A _ (Classical.decRel A.Adj) i kMax,
    commonNeighborCount_congr_dec A _ (Classical.decRel A.Adj) i k₀] at hlt
  exact hlt.not_ge hge

/-! ### Balanced Modulo Fiber Cardinalities and Expectation Separation -/

private lemma card_modBlockPartition_bounds {n K : ℕ} (hK1 : 1 ≤ K) (k : Fin K) :
    (n + 1) / K ≤
      (Finset.univ.filter fun w : Fin (n + 1) ↦ modBlockPartition n K hK1 w = k).card ∧
    (Finset.univ.filter fun w : Fin (n + 1) ↦ modBlockPartition n K hK1 w = k).card ≤
      (n + 1) / K + 1 := by
  let g := modBlockPartition n K hK1
  let q := (n + 1) / K
  refine ⟨?_, ?_⟩
  · have hcr : (n + 1) / K = (Finset.range q).card := (Finset.card_range q).symm
    rw [hcr]
    refine Finset.card_le_card_of_injOn
      (fun j : ℕ ↦ if h : j * K + k.1 < n + 1 then ⟨j * K + k.1, h⟩ else ⟨0, Nat.succ_pos n⟩)
      ?_ ?_
    · intro j hj
      have hjk : j < q := Finset.mem_range.mp hj
      have hlt : j * K + k.1 < n + 1 :=
        calc j * K + k.1 < j * K + K := Nat.add_lt_add_left k.2 _
          _ = (j + 1) * K := by ring
          _ ≤ q * K := Nat.mul_le_mul_right K hjk
          _ ≤ n + 1 := Nat.div_mul_le_self (n + 1) K
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        dite_eq_left hlt, modBlockPartition_apply, Fin.ext_iff]
      rw [mul_comm j K, Nat.mul_add_mod, Nat.mod_eq_of_lt k.2]
    · intro j₁ hj₁ j₂ hj₂ heq
      have hjk₁ : j₁ < q := Finset.mem_range.mp hj₁
      have hjk₂ : j₂ < q := Finset.mem_range.mp hj₂
      have hlt₁ : j₁ * K + k.1 < n + 1 :=
        calc j₁ * K + k.1 < j₁ * K + K := Nat.add_lt_add_left k.2 _
          _ = (j₁ + 1) * K := by ring
          _ ≤ q * K := Nat.mul_le_mul_right K hjk₁
          _ ≤ n + 1 := Nat.div_mul_le_self (n + 1) K
      have hlt₂ : j₂ * K + k.1 < n + 1 :=
        calc j₂ * K + k.1 < j₂ * K + K := Nat.add_lt_add_left k.2 _
          _ = (j₂ + 1) * K := by ring
          _ ≤ q * K := Nat.mul_le_mul_right K hjk₂
          _ ≤ n + 1 := Nat.div_mul_le_self (n + 1) K
      dsimp only at heq
      rw [dite_eq_left hlt₁, dite_eq_left hlt₂] at heq
      have hval : j₁ * K + k.1 = j₂ * K + k.1 := congrArg Fin.val heq
      exact mul_right_cancel₀ (by omega : K ≠ 0) (by omega)
  · have hcr : (n + 1) / K + 1 = (Finset.range (q + 1)).card := (Finset.card_range (q + 1)).symm
    rw [hcr]
    refine Finset.card_le_card_of_injOn (fun w : Fin (n + 1) ↦ w.1 / K) ?_ ?_
    · intro w _
      simp only [Finset.mem_coe, Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt w.2))
    · intro w₁ hw₁ w₂ hw₂ heq
      dsimp only at hw₁ hw₂ heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        modBlockPartition_apply, Fin.ext_iff] at hw₁ hw₂
      exact Fin.ext (by rw [← Nat.div_add_mod w₁.1 K, ← Nat.div_add_mod w₂.1 K, heq, hw₁, hw₂])

private lemma commonNeighbor_gap {n K : ℕ} (hK1 : 1 ≤ K) (hKn : K ≤ n + 1)
    {a b : ℝ} (hb0 : 0 ≤ b) (hba : b < a) (ha1 : a ≤ 1)
    (i : Fin (n + 1)) {k' : Fin K} (hk' : k' ≠ modBlockPartition n K hK1 i) :
    let g := modBlockPartition n K hK1
    let v₀ : Fin (n + 1) := ⟨(g i).1, Nat.lt_of_lt_of_le (g i).2 hKn⟩
    let vk' : Fin (n + 1) := ⟨k'.1, Nat.lt_of_lt_of_le k'.2 hKn⟩
    let G : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun r s ↦ if r = s then a else b
    let μ₀ : ℝ := ∑ w ∈ (Finset.univ.erase i).erase v₀,
      if i = v₀ then G (g i) (g w) else G (g i) (g w) * G (g i) (g w)
    let μ' : ℝ := ∑ w ∈ (Finset.univ.erase i).erase vk', G (g i) (g w) * G k' (g w)
    (((n + 1) / K : ℕ) : ℝ) * (a - b) ^ 2 - 2 ≤ μ₀ - μ' := by
  intro g v₀ vk' G μ₀ μ'
  let k₀ : Fin K := g i
  have hgk0 : g v₀ = k₀ :=
    Fin.ext ((congrArg Fin.val (modBlockPartition_apply n K hK1 v₀)).trans
      (Nat.mod_eq_of_lt k₀.2))
  have hgk' : g vk' = k' :=
    Fin.ext ((congrArg Fin.val (modBlockPartition_apply n K hK1 vk')).trans
      (Nat.mod_eq_of_lt k'.2))
  have hivk' : i ≠ vk' := fun h ↦ hk' (by dsimp only [g] at hgk'; rw [h, hgk'])
  let N0 : ℕ := (Finset.univ.filter fun w : Fin (n + 1) ↦ g w = k₀).card
  let N' : ℕ := (Finset.univ.filter fun w : Fin (n + 1) ↦ g w = k').card
  have hN0_bal := card_modBlockPartition_bounds (n := n) hK1 k₀
  have hN'_bal := card_modBlockPartition_bounds (n := n) hK1 k'
  have hN0_le : (N0 : ℝ) ≤ (n : ℝ) + 1 := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hdisj : Disjoint (Finset.univ.filter fun w : Fin (n + 1) ↦ g w = k₀)
      (Finset.univ.filter fun w : Fin (n + 1) ↦ g w = k') := by
    rw [Finset.disjoint_left]
    intro w hw0 hw'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw0 hw'
    exact hk' (hw'.symm.trans hw0)
  have hN_sum_le : (N0 : ℝ) + (N' : ℝ) ≤ (n : ℝ) + 1 := by
    have hc : N0 + N' ≤ n + 1 := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact (Finset.card_le_univ _).trans (by simp)
    exact_mod_cast hc
  have hμ'_eq : μ' = ((n : ℝ) + 1) * b ^ 2 + ((N0 : ℝ) + (N' : ℝ)) * b * (a - b) - 2 * a * b := by
    let f' : Fin (n + 1) → ℝ := fun w ↦ G k₀ (g w) * G k' (g w)
    have hf'_tot : ∑ w : Fin (n + 1), f' w =
        ((n : ℝ) + 1) * b ^ 2 + ((N0 : ℝ) + (N' : ℝ)) * b * (a - b) := by
      have hpt : ∀ w : Fin (n + 1), f' w =
          b ^ 2 + (if g w = k₀ then a * b - b ^ 2 else 0) +
            (if g w = k' then a * b - b ^ 2 else 0) := by
        intro w
        dsimp only [f', G, Matrix.of_apply]
        by_cases h0 : g w = k₀ <;> by_cases h1 : g w = k'
        · exfalso; exact hk' (h1.symm.trans h0)
        · rw [ite_eq_left h0.symm, ite_eq_left h0, ite_eq_right (Ne.symm h1), ite_eq_right h1]
          ring
        · rw [ite_eq_right (Ne.symm h0), ite_eq_right h0, ite_eq_left h1.symm, ite_eq_left h1]
          ring
        · rw [ite_eq_right (Ne.symm h0), ite_eq_right h0, ite_eq_right (Ne.symm h1),
            ite_eq_right h1]
          ring
      have hs0 : (∑ w : Fin (n + 1), if g w = k₀ then a * b - b ^ 2 else 0) =
          (N0 : ℝ) * (a * b - b ^ 2) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hs1 : (∑ w : Fin (n + 1), if g w = k' then a * b - b ^ 2 else 0) =
          (N' : ℝ) * (a * b - b ^ 2) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, hs0, hs1]
      push_cast
      ring
    have hf'_i : f' i = a * b := by
      dsimp only [f', G, Matrix.of_apply, k₀]
      rw [ite_eq_left rfl, ite_eq_right hk']
    have hf'_vk' : f' vk' = a * b := by
      dsimp only [f', G, Matrix.of_apply]
      rw [hgk', ite_eq_right hk'.symm, ite_eq_left rfl, mul_comm]
    have hmem_erase : vk' ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨hivk'.symm, Finset.mem_univ _⟩
    dsimp only [μ']
    change ∑ w ∈ (Finset.univ.erase i).erase vk', f' w = _
    rw [Finset.sum_erase_eq_sub hmem_erase, Finset.sum_erase_eq_sub (Finset.mem_univ i),
      hf'_tot, hf'_i, hf'_vk']
    ring
  have hb1 : b ≤ 1 := hba.le.trans ha1
  have hab_pos : 0 ≤ a - b := sub_nonneg.mpr hba.le
  have hq_N0 : (((n + 1) / K : ℕ) : ℝ) ≤ N0 := Nat.cast_le.mpr hN0_bal.1
  have hN0_q : (N0 : ℝ) ≤ (((n + 1) / K : ℕ) : ℝ) + 1 := by exact_mod_cast hN0_bal.2
  have hN'_q : (N' : ℝ) ≤ (((n + 1) / K : ℕ) : ℝ) + 1 := by exact_mod_cast hN'_bal.2
  by_cases hiv0 : i = v₀
  · have hμ0_eq : μ₀ = ((n : ℝ) + 1) * b + (N0 : ℝ) * (a - b) - a := by
      have herase : (Finset.univ.erase i).erase v₀ = Finset.univ.erase i := by
        rw [← hiv0, Finset.erase_idem]
      let f0 : Fin (n + 1) → ℝ := fun w ↦ G k₀ (g w)
      have hf0_tot : ∑ w : Fin (n + 1), f0 w = ((n : ℝ) + 1) * b + (N0 : ℝ) * (a - b) := by
        have hpt : ∀ w : Fin (n + 1), f0 w = b + (if g w = k₀ then a - b else 0) := by
          intro w
          dsimp only [f0, G, Matrix.of_apply]
          by_cases h0 : g w = k₀
          · rw [ite_eq_left h0.symm, ite_eq_left h0]; ring
          · rw [ite_eq_right (Ne.symm h0), ite_eq_right h0]; ring
        have hs0 : (∑ w : Fin (n + 1), if g w = k₀ then a - b else 0) = (N0 : ℝ) * (a - b) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hs0]
        push_cast
        rfl
      have hf0_i : f0 i = a := by simp [f0, G, k₀]
      have hsum_eq : μ₀ = ∑ w ∈ Finset.univ.erase i, f0 w := by
        dsimp only [μ₀]
        rw [herase]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [ite_eq_left hiv0]
      rw [hsum_eq, Finset.sum_erase_eq_sub (Finset.mem_univ i), hf0_tot, hf0_i]
    rw [hμ0_eq, hμ'_eq]
    have hbb2 : 0 ≤ b * (1 - b) := mul_nonneg hb0 (sub_nonneg.mpr hb1)
    have hstep1 : ((N0 : ℝ) + (N' : ℝ)) * (b * (1 - b)) ≤ ((n : ℝ) + 1) * (b * (1 - b)) :=
      mul_le_mul_of_nonneg_right hN_sum_le hbb2
    have hstep2 : 0 ≤ ((N0 : ℝ) + (N' : ℝ)) * (b * (1 - a)) :=
      mul_nonneg (add_nonneg (Nat.cast_nonneg N0) (Nat.cast_nonneg N'))
        (mul_nonneg hb0 (sub_nonneg.mpr ha1))
    have hstep3 : (((n + 1) / K : ℕ) : ℝ) * (a - b) ^ 2 ≤
        (((n + 1) / K : ℕ) : ℝ) * (a - b) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [sq]
      exact mul_le_of_le_one_right hab_pos (by linarith)
    have hstep4 : (((n + 1) / K : ℕ) : ℝ) * (a - b) ≤ (N0 : ℝ) * (a - b) :=
      mul_le_mul_of_nonneg_right hq_N0 hab_pos
    have hstep5 : 0 ≤ a * b := mul_nonneg (hb0.trans hba.le) hb0
    nlinarith
  · have hμ0_eq : μ₀ = ((n : ℝ) + 1) * b ^ 2 + (N0 : ℝ) * (a ^ 2 - b ^ 2) - 2 * a ^ 2 := by
      let f0 : Fin (n + 1) → ℝ := fun w ↦ G k₀ (g w) * G k₀ (g w)
      have hf0_tot : ∑ w : Fin (n + 1), f0 w =
          ((n : ℝ) + 1) * b ^ 2 + (N0 : ℝ) * (a ^ 2 - b ^ 2) := by
        have hpt : ∀ w : Fin (n + 1), f0 w = b ^ 2 + (if g w = k₀ then a ^ 2 - b ^ 2 else 0) := by
          intro w
          dsimp only [f0, G, Matrix.of_apply]
          by_cases h0 : g w = k₀
          · rw [ite_eq_left h0.symm, ite_eq_left h0]; ring
          · rw [ite_eq_right (Ne.symm h0), ite_eq_right h0]; ring
        have hs0 : (∑ w : Fin (n + 1), if g w = k₀ then a ^ 2 - b ^ 2 else 0) =
            (N0 : ℝ) * (a ^ 2 - b ^ 2) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        simp_rw [hpt]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, hs0]
        push_cast
        rfl
      have hf0_i : f0 i = a ^ 2 := by simp [f0, G, k₀, sq]
      have hf0_v0 : f0 v₀ = a ^ 2 := by simp [f0, G, hgk0, k₀, sq]
      have hmem_erase : v₀ ∈ Finset.univ.erase i :=
        Finset.mem_erase.mpr ⟨Ne.symm hiv0, Finset.mem_univ _⟩
      have hsum_eq : μ₀ = ∑ w ∈ (Finset.univ.erase i).erase v₀, f0 w := by
        dsimp only [μ₀]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [ite_eq_right hiv0]
      rw [hsum_eq, Finset.sum_erase_eq_sub hmem_erase, Finset.sum_erase_eq_sub (Finset.mem_univ i),
        hf0_tot, hf0_i, hf0_v0]
      ring
    rw [hμ0_eq, hμ'_eq]
    have ha2_b2 : 0 ≤ a ^ 2 - b ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hba.le)
    have hstep1 : (((n + 1) / K : ℕ) : ℝ) * (a ^ 2 - b ^ 2) ≤ (N0 : ℝ) * (a ^ 2 - b ^ 2) :=
      mul_le_mul_of_nonneg_right hq_N0 ha2_b2
    have hstep2 : ((N0 : ℝ) + (N' : ℝ)) * (b * (a - b)) ≤
        (2 * (((n + 1) / K : ℕ) : ℝ) + 2) * (b * (a - b)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hb0 hab_pos)
    have hsq_bound : -2 * a ^ 2 + 2 * b ^ 2 ≥ -2 := by nlinarith
    nlinarith

/-! ### Main Common-Neighbor Recovery Consistency Theorem -/

private lemma tendsto_inv_atTop_of_tendsto_zero_pos {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hpos : ∀ n, 0 < f n) :
    Tendsto (fun n ↦ (f n)⁻¹) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  by_cases hb : b ≤ 0
  · exact ⟨0, fun n _ ↦ hb.trans (inv_nonneg.mpr (hpos n).le)⟩
  · have hb_pos : 0 < b := lt_of_not_ge hb
    have hlt : ∀ᶠ n in atTop, f n < 1 / b :=
      (tendsto_order.mp hf).2 (1 / b) (one_div_pos.mpr hb_pos)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hlt
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [inv_eq_one_div, le_div_iff₀ (hpos n)]
    have h1 : f n * b < 1 := (lt_div_iff₀ hb_pos).mp (hN n hn)
    linarith

/-- The graph-only common-neighbor estimator consistently recovers `modBlockPartition` on balanced
constant-diagonal assortative SBMs (`G k k = a > b = G k k'`, `0 ≤ b < a ≤ 1`) whenever
`(K n)^2 * log (n + 2) / (n + 1) → 0`. -/
theorem commonNeighborEstimator_isConsistent
    (K : ℕ → ℕ) (hK1 : ∀ n, 1 ≤ K n)
    {a b : ℝ} (hb0 : 0 ≤ b) (hba : b < a) (ha1 : a ≤ 1)
    (hK_rate : Tendsto (fun n : ℕ ↦ (K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1))
      atTop (𝓝 0)) :
    let g : ∀ n, Fin (n + 1) → Fin (K n) := fun n ↦ modBlockPartition n (K n) (hK1 n)
    let G : ∀ n, Matrix (Fin (K n)) (Fin (K n)) ℝ :=
      fun n ↦ Matrix.of fun r s ↦ if r = s then a else b
    have hG : ∀ n, IsBlockProbMatrix (G n) := fun n ↦
      (isBlockProbMatrix_iff _).mpr ⟨by ext r s; simp [G, eq_comm], fun r s ↦ by
        simp only [G, Matrix.of_apply]
        split_ifs
        · exact ⟨hb0.trans hba.le, ha1⟩
        · exact ⟨hb0, hba.le.trans ha1⟩⟩
    IsConsistentCommunityEstimator (fun n ↦ sbmMeasure (g n) (G n) (hG n)) K g
      (fun n A ↦ commonNeighborEstimator n (K n) (hK1 n) A) := by
  intro g G hG
  rw [isConsistentCommunityEstimator_iff]
  let P : ∀ n, Measure (SimpleGraph (Fin (n + 1))) := fun n ↦ sbmMeasure (g n) (G n) (hG n)
  let gHat : ∀ n, SimpleGraph (Fin (n + 1)) → Fin (n + 1) → Fin (K n) :=
    fun n A ↦ commonNeighborEstimator n (K n) (hK1 n) A
  have hab_pos : 0 < a - b := sub_pos.mpr hba
  let c : ℝ := (a - b) ^ 4 / 18
  have hc_pos : 0 < c := by positivity
  have hK_ratio : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (K n : ℝ)) atTop atTop := by
    have hlow : ∀ᶠ n : ℕ in atTop,
        Real.log ((n : ℝ) + 2) / ((K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤
          ((n : ℝ) + 1) / (K n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hlog_pos : 0 < Real.log ((n : ℝ) + 2) :=
        Real.log_pos (by linarith [show (1 : ℝ) ≤ n from Nat.one_le_cast.mpr hn])
      have hK_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr (hK1 n)
      have hK_ge : (1 : ℝ) ≤ K n := Nat.one_le_cast.mpr (hK1 n)
      have hinv : Real.log ((n : ℝ) + 2) /
          ((K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1)) =
          ((n : ℝ) + 1) / (K n : ℝ) ^ 2 := by
        field_simp [hlog_pos.ne', hK_pos.ne']
      rw [hinv]
      exact div_le_div_of_nonneg_left (by positivity) hK_pos (by nlinarith)
    have hinv_atTop : Tendsto
        (fun n : ℕ ↦ ((K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1))⁻¹)
        atTop atTop :=
      tendsto_inv_atTop_of_tendsto_zero_pos hK_rate fun n ↦ by
        have hK_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr (hK1 n)
        have hlog_pos : 0 < Real.log ((n : ℝ) + 2) :=
          Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
        positivity
    have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmul_atTop : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 2) /
        ((K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1))) atTop atTop := by
      simpa only [div_eq_mul_inv] using hlog_atTop.atTop_mul_atTop₀ hinv_atTop
    exact tendsto_atTop_mono' atTop hlow hmul_atTop
  have hdiv_ge : ∀ᶠ n : ℕ in atTop, 12 / (a - b) ^ 2 + 2 ≤ ((n : ℝ) + 1) / (K n : ℝ) :=
    hK_ratio.eventually_ge_atTop _
  have hKn_ev : ∀ᶠ n : ℕ in atTop, K n ≤ n + 1 := by
    refine hdiv_ge.mono fun n hn ↦ ?_
    have h2 : (2 : ℝ) ≤ ((n : ℝ) + 1) / (K n : ℝ) := by
      have : (0 : ℝ) ≤ 12 / (a - b) ^ 2 := by positivity
      linarith
    have hK_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr (hK1 n)
    rw [le_div_iff₀ hK_pos] at h2
    have hK_le : (K n : ℝ) ≤ (n : ℝ) + 1 := by linarith
    exact_mod_cast hK_le
  have hfail_bound : ∀ᶠ n : ℕ in atTop,
      (P n).real {A | gHat n A ≠ g n} ≤
        2 * ((n : ℝ) + 1) * (K n : ℝ) * Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) := by
    filter_upwards [hdiv_ge, hKn_ev] with n hn_div hKn
    let q : ℕ := (n + 1) / K n
    have hq_lb : ((n : ℝ) + 1) / (K n : ℝ) - 1 < q := by
      have hK_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr (hK1 n)
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hK_pos]
      have hdiv := Nat.div_add_mod (n + 1) (K n)
      have hmod := Nat.mod_lt (n + 1) (hK1 n)
      have hlt : n + 1 < (q + 1) * K n := by
        dsimp only [q]
        rw [add_mul, one_mul, mul_comm _ (K n)]
        omega
      exact_mod_cast hlt
    let Δ : ℝ := (q : ℝ) * (a - b) ^ 2 - 2
    have hΔ_ge : (1 / 2 : ℝ) * (((n : ℝ) + 1) / (K n : ℝ)) * (a - b) ^ 2 ≤ Δ := by
      have hq1 : (1 / 2 : ℝ) * (((n : ℝ) + 1) / (K n : ℝ)) ≤ q - 2 / (a - b) ^ 2 := by
        have hdiv_le : 2 / (a - b) ^ 2 ≤ 6 / (a - b) ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
        have h12_eq : 12 / (a - b) ^ 2 = 2 * (6 / (a - b) ^ 2) := by ring
        have h1 : (2 / (a - b) ^ 2 : ℝ) + 1 ≤ (1 / 2 : ℝ) * (((n : ℝ) + 1) / (K n : ℝ)) := by
          linarith
        linarith
      have hmul := mul_le_mul_of_nonneg_right hq1 (sq_nonneg (a - b))
      have heq : (q - 2 / (a - b) ^ 2) * (a - b) ^ 2 = Δ := by
        dsimp only [Δ]
        field_simp [hab_pos.ne']
      linarith
    have hΔ_pos : 0 < Δ := by
      have hK_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr (hK1 n)
      have hpos1 : 0 < (1 / 2 : ℝ) * (((n : ℝ) + 1) / (K n : ℝ)) * (a - b) ^ 2 := by positivity
      linarith
    let ε : ℝ := Δ / 3
    have hε_pos : 0 < ε := by positivity
    have hexp_le : Real.exp (-2 * ε ^ 2 / ((n + 1 : ℕ) : ℝ)) ≤
        Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hε_lb : ((a - b) ^ 2 / 6) * (((n : ℝ) + 1) / (K n : ℝ)) ≤ ε := by
        dsimp only [ε]
        linarith
      have hnonneg : 0 ≤ ((a - b) ^ 2 / 6) * (((n : ℝ) + 1) / (K n : ℝ)) := by positivity
      have hsq : (((a - b) ^ 2 / 6) * (((n : ℝ) + 1) / (K n : ℝ))) ^ 2 ≤ ε ^ 2 :=
        sq_le_sq' (by linarith) hε_lb
      have hc_id : c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2 =
          2 * (((a - b) ^ 2 / 6) * (((n : ℝ) + 1) / (K n : ℝ))) ^ 2 / ((n : ℝ) + 1) := by
        dsimp only [c]
        have hn_ne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hn_ne]
        ring
      have hneg1 : -2 * ε ^ 2 / ((n + 1 : ℕ) : ℝ) = -(2 * ε ^ 2 / ((n : ℝ) + 1)) := by
        push_cast
        ring
      have hneg2 : -c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2 =
          -(c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) := by
        ring
      rw [hneg1, hneg2, neg_le_neg_iff, hc_id]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) (by positivity)
    let score_exp : Fin (n + 1) → Fin (K n) → ℝ := fun i k ↦
      let v : Fin (n + 1) := ⟨k.1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      ∑ w ∈ (Finset.univ.erase i).erase v,
        if i = v then G n (g n i) (g n w) else G n (g n i) (g n w) * G n (g n v) (g n w)
    have hpair_tail : ∀ i : Fin (n + 1), ∀ k : Fin (K n),
        (P n).real {A | let _ := Classical.decRel A.Adj
          ((commonNeighborCount A i k : ℝ) ≤ score_exp i k - ε) ∨
          (score_exp i k + ε ≤ (commonNeighborCount A i k : ℝ))} ≤
          2 * Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) := by
      intro i k
      let v : Fin (n + 1) := ⟨k.1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
      let S_w := {w : Fin (n + 1) // w ≠ i ∧ w ≠ v}
      let E : S_w → Finset {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag} := fun w ↦
        insert ⟨s(i, w.1), by simp [w.2.1.symm]⟩
          ({⟨s(v, w.1), by simp [w.2.2.symm]⟩} :
            Finset {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag})
      have hdisj_E : Pairwise (Function.onFun Disjoint E) := by
        intro w₁ w₂ hne
        have hne_val : w₁.1 ≠ w₂.1 := Subtype.coe_ne_coe.mpr hne
        rw [Function.onFun, Finset.disjoint_left]
        intro e he₁ he₂
        have hw₁_mem : w₁.1 ∈ e.1 := by
          simp only [E, Finset.mem_insert, Finset.mem_singleton] at he₁
          rcases he₁ with rfl | rfl <;> simp
        simp only [E, Finset.mem_insert, Finset.mem_singleton] at he₂
        rcases he₂ with h_eq | h_eq
        · have hm : w₁.1 ∈ s(i, w₂.1) := by simpa [congrArg Subtype.val h_eq] using hw₁_mem
          rw [Sym2.mem_iff] at hm
          rcases hm with h_mem | h_mem
          · exact w₁.2.1 h_mem
          · exact hne_val h_mem
        · have hm : w₁.1 ∈ s(v, w₂.1) := by simpa [congrArg Subtype.val h_eq] using hw₁_mem
          rw [Sym2.mem_iff] at hm
          rcases hm with h_mem | h_mem
          · exact w₁.2.2 h_mem
          · exact hne_val h_mem
      let Y : S_w → SimpleGraph (Fin (n + 1)) → ℝ := fun w A ↦
        ∏ e ∈ E w, ({G' : SimpleGraph (Fin (n + 1)) | e.1 ∈ G'.edgeSet}).indicator
          (fun _ ↦ (1 : ℝ)) A
      have hY_indep : iIndepFun Y (P n) := by
        dsimp only [P]
        rw [sbmMeasure_def]
        exact iIndepFun_finset_prod_edgeIndicator (sbmEdgeProb (g n) (G n) (hG n)) E hdisj_E
      have hY_meas : ∀ w, Measurable (Y w) := fun _ ↦ Measurable.of_discrete
      have hY_ite : ∀ w (A : SimpleGraph (Fin (n + 1))) [DecidableRel A.Adj],
          Y w A = if A.Adj i w.1 ∧ A.Adj v w.1 then 1 else 0 := fun w A _ ↦ by
        dsimp only [Y, E]
        by_cases hiv : i = v
        · have heq : insert ⟨s(i, w.1), by simp [w.2.1.symm]⟩
              ({⟨s(v, w.1), by simp [w.2.2.symm]⟩} :
                Finset {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag}) =
              {⟨s(i, w.1), by simp [w.2.1.symm]⟩} := by
            ext e
            simp [hiv]
          rw [heq, Finset.prod_singleton, Set.indicator_apply]
          simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet, ← hiv]
          by_cases hA : A.Adj i w.1
          · simp [hA]
          · simp [hA]
        · have hne_e : (⟨s(i, w.1), by simp [w.2.1.symm]⟩ :
              {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag}) ≠
              ⟨s(v, w.1), by simp [w.2.2.symm]⟩ := by
            intro h
            have hs : s(i, w.1) = s(v, w.1) := congrArg Subtype.val h
            rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hiv h1
            · exact w.2.2 h2
          rw [Finset.prod_insert (by simp [hne_e]), Finset.prod_singleton,
            Set.indicator_apply, Set.indicator_apply]
          simp only [Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
          by_cases h1 : A.Adj i w.1 <;> by_cases h2 : A.Adj v w.1 <;>
            simp [h1, h2]
      have hY_mem : ∀ w A, Y w A ∈ Set.Icc (0 : ℝ) 1 := fun w A ↦ by
        let _ := Classical.decRel A.Adj
        rw [hY_ite w A]
        split_ifs <;> norm_num
      have hY_int : ∀ w, (P n)[Y w] =
          if i = v then G n (g n i) (g n w.1)
          else G n (g n i) (g n w.1) * G n (g n v) (g n w.1) := fun w ↦ by
        have hY_ind : Y w = ({A : SimpleGraph (Fin (n + 1)) | ∀ e ∈ E w, e.1 ∈ A.edgeSet}).indicator
            (fun _ ↦ (1 : ℝ)) := by
          ext A
          dsimp only [Y]
          by_cases hall : ∀ e ∈ E w, e.1 ∈ A.edgeSet
          · rw [Set.indicator_of_mem hall]
            exact Finset.prod_eq_one fun e he ↦ by simp [hall e he]
          · rw [Set.indicator_of_notMem hall]
            push Not at hall
            rcases hall with ⟨e₀, he₀, hnot⟩
            exact Finset.prod_eq_zero he₀ (by simp [hnot])
        rw [hY_ind, integral_indicator MeasurableSet.of_discrete, setIntegral_const, smul_eq_mul,
          mul_one]
        let A_set : Finset (Sym2 (Fin (n + 1))) := (E w).map ⟨Subtype.val, Subtype.val_injective⟩
        have hA_diag : ∀ e ∈ A_set, ¬ e.IsDiag := by
          intro e he
          rcases Finset.mem_map.mp he with ⟨x, _, rfl⟩
          exact x.2
        have hcyl := SimpleGraph.inhomogeneousRandomMeasure_cylinder
          (sbmEdgeProb (g n) (G n) (hG n))
          hA_diag (fun _ h ↦ (Finset.notMem_empty _ h).elim) (Finset.disjoint_empty_right _)
        have hset_eq : {A : SimpleGraph (Fin (n + 1)) | ∀ e ∈ E w, e.1 ∈ A.edgeSet} =
            {A | (∀ e ∈ A_set, e ∈ A.edgeSet) ∧ (∀ e ∈ (∅ : Finset (Sym2 (Fin (n + 1)))),
              e ∉ A.edgeSet)} := by
          ext A
          simp [A_set]
        dsimp only [P]
        rw [sbmMeasure_def, hset_eq, measureReal_def, hcyl, Finset.prod_empty, mul_one,
          ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ (sbmEdgeProb _ _ _ _).2.1),
          Finset.prod_map]
        dsimp only [E, Function.Embedding.coeFn_mk]
        by_cases hiv : i = v
        · have heq : insert ⟨s(i, w.1), by simp [w.2.1.symm]⟩
              ({⟨s(v, w.1), by simp [w.2.2.symm]⟩} :
                Finset {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag}) =
              {⟨s(i, w.1), by simp [w.2.1.symm]⟩} := by
            ext e
            simp [hiv]
          rw [heq, Finset.prod_singleton, ite_eq_left hiv]
          exact sbmEdgeProb_mk (g n) (G n) (hG n) i w.1
        · have hne_e : (⟨s(i, w.1), by simp [w.2.1.symm]⟩ :
              {e : Sym2 (Fin (n + 1)) // ¬ e.IsDiag}) ≠
              ⟨s(v, w.1), by simp [w.2.2.symm]⟩ := by
            intro h
            have hs : s(i, w.1) = s(v, w.1) := congrArg Subtype.val h
            rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hiv h1
            · exact w.2.2 h2
          rw [Finset.prod_insert (by simp [hne_e]), Finset.prod_singleton, ite_eq_right hiv,
            sbmEdgeProb_mk, sbmEdgeProb_mk]
      have hsum_Y : ∀ (A : SimpleGraph (Fin (n + 1))) [DecidableRel A.Adj],
          ∑ w : S_w, Y w A = (commonNeighborCount A i k : ℝ) := by
        intro A _
        rw [commonNeighborCount]
        have hfilt : (Finset.univ.filter fun w : Fin (n + 1) ↦
              w ≠ i ∧ w ≠ v ∧ A.Adj i w ∧ A.Adj v w) =
            ((Finset.univ.erase i).erase v).filter fun w ↦ A.Adj i w ∧ A.Adj v w := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
          tauto
        rw [hfilt, Finset.card_filter, Nat.cast_sum]
        have heq1 : ∑ w : S_w, Y w A =
            ∑ w ∈ (Finset.univ.erase i).erase v, if A.Adj i w ∧ A.Adj v w then (1 : ℝ) else 0 := by
          trans ∑ w : {w : Fin (n + 1) // w ∈ (Finset.univ.erase i).erase v},
              if A.Adj i w.1 ∧ A.Adj v w.1 then (1 : ℝ) else 0
          · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by
                simp only [Finset.mem_erase, Finset.mem_univ, ne_eq]
                tauto)
              _ _ fun w ↦ hY_ite w A
          · rw [Finset.sum_coe_sort ((Finset.univ.erase i).erase v)
              (fun w ↦ if A.Adj i w ∧ A.Adj v w then (1 : ℝ) else 0)]
        exact heq1.trans (Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp)
      have hsum_exp : ∑ w : S_w, (P n)[Y w] = score_exp i k := by
        trans ∑ w : {w : Fin (n + 1) // w ∈ (Finset.univ.erase i).erase v},
            if i = v then G n (g n i) (g n w.1)
            else G n (g n i) (g n w.1) * G n (g n v) (g n w.1)
        · refine Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ by
              simp only [Finset.mem_erase, Finset.mem_univ, ne_eq]
              tauto)
            _ _ fun w ↦ hY_int w
        · rw [Finset.sum_coe_sort ((Finset.univ.erase i).erase v)
            (fun w ↦ if i = v then G n (g n i) (g n w)
              else G n (g n i) (g n w) * G n (g n v) (g n w))]
      have hscard : (Finset.univ : Finset S_w).card ≤ n + 1 := by
        rw [Finset.card_univ]
        exact (Fintype.card_subtype_le _).trans (by simp)
      have hlo := hoeffding_unit_sum_lower hY_indep hY_meas hY_mem Finset.univ hscard hε_pos
      have hhi := hoeffding_unit_sum_upper hY_indep hY_meas hY_mem Finset.univ hscard hε_pos
      have hlo' : (P n).real {A | let _ := Classical.decRel A.Adj
          (commonNeighborCount A i k : ℝ) ≤ score_exp i k - ε} ≤
          Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) := by
        have hset : {A : SimpleGraph (Fin (n + 1)) | let _ := Classical.decRel A.Adj
            (commonNeighborCount A i k : ℝ) ≤ score_exp i k - ε} =
            {A | ∑ w : S_w, Y w A ≤ (∑ w : S_w, (P n)[Y w]) - ε} := by
          ext A
          classical
          simp only [Set.mem_ofPred_eq, hsum_Y, hsum_exp]
        rw [hset]
        exact hlo.trans hexp_le
      have hhi' : (P n).real {A | let _ := Classical.decRel A.Adj
          score_exp i k + ε ≤ (commonNeighborCount A i k : ℝ)} ≤
          Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) := by
        have hset : {A : SimpleGraph (Fin (n + 1)) | let _ := Classical.decRel A.Adj
            score_exp i k + ε ≤ (commonNeighborCount A i k : ℝ)} =
            {A | (∑ w : S_w, (P n)[Y w]) + ε ≤ ∑ w : S_w, Y w A} := by
          ext A
          classical
          simp only [Set.mem_ofPred_eq, hsum_Y, hsum_exp]
        rw [hset]
        exact hhi.trans hexp_le
      have hunion_eq : {A : SimpleGraph (Fin (n + 1)) | let _ := Classical.decRel A.Adj
          ((commonNeighborCount A i k : ℝ) ≤ score_exp i k - ε) ∨
          (score_exp i k + ε ≤ (commonNeighborCount A i k : ℝ))} =
          {A | let _ := Classical.decRel A.Adj
            (commonNeighborCount A i k : ℝ) ≤ score_exp i k - ε} ∪
          {A | let _ := Classical.decRel A.Adj
            score_exp i k + ε ≤ (commonNeighborCount A i k : ℝ)} := by
        ext A
        simp only [Set.mem_union, Set.mem_ofPred_eq]
      rw [hunion_eq]
      exact (measureReal_union_le _ _).trans (by linarith)
    have hcover : {A : SimpleGraph (Fin (n + 1)) | gHat n A ≠ g n} ⊆
        ⋃ p : Fin (n + 1) × Fin (K n), {A | let _ := Classical.decRel A.Adj
          ((commonNeighborCount A p.1 p.2 : ℝ) ≤ score_exp p.1 p.2 - ε) ∨
          (score_exp p.1 p.2 + ε ≤ (commonNeighborCount A p.1 p.2 : ℝ))} := by
      intro A hA
      rw [Set.mem_iUnion]
      classical
      by_contra hnone
      push Not at hnone
      apply hA
      funext i
      refine commonNeighborEstimator_eq_of_strict_max (hK1 n) A i (g n i) fun k' hk' ↦ ?_
      have h0 := hnone (i, g n i)
      have h1 := hnone (i, k')
      simp only [Set.mem_ofPred_eq, not_or, not_le] at h0 h1
      have hgap := commonNeighbor_gap (hK1 n) hKn hb0 hba ha1 i hk'
      have hv_mod : ∀ k : Fin (K n),
          (⟨k.1 % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩ : Fin (n + 1)) =
            ⟨k.1, Nat.lt_of_lt_of_le k.2 hKn⟩ := fun k ↦
        Fin.ext (Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le k.2 hKn))
      have hgk' : g n ⟨k'.1, Nat.lt_of_lt_of_le k'.2 hKn⟩ = k' :=
        Fin.ext ((congrArg Fin.val (modBlockPartition_apply n (K n) (hK1 n) _)).trans
          (Nat.mod_eq_of_lt k'.2))
      have hsub0 : g n ⟨(g n i).1, Nat.lt_of_lt_of_le (g n i).2 hKn⟩ = g n i :=
        Fin.ext ((congrArg Fin.val (modBlockPartition_apply n (K n) (hK1 n) _)).trans
          (Nat.mod_eq_of_lt (g n i).2))
      have hivk' : i ≠ ⟨k'.1, Nat.lt_of_lt_of_le k'.2 hKn⟩ :=
        fun h ↦ hk' (by rw [h, hgk'])
      have hsc0 : score_exp i (g n i) =
          ∑ w ∈ (Finset.univ.erase i).erase ⟨(g n i).1, Nat.lt_of_lt_of_le (g n i).2 hKn⟩,
            if i = ⟨(g n i).1, Nat.lt_of_lt_of_le (g n i).2 hKn⟩ then G n (g n i) (g n w)
            else G n (g n i) (g n w) * G n (g n i) (g n w) := by
        dsimp only [score_exp]
        simp_rw [hv_mod (g n i), hsub0]
      have hsck' : score_exp i k' =
          ∑ w ∈ (Finset.univ.erase i).erase ⟨k'.1, Nat.lt_of_lt_of_le k'.2 hKn⟩,
            G n (g n i) (g n w) * G n k' (g n w) := by
        dsimp only [score_exp]
        simp_rw [hv_mod k', ite_eq_right hivk', hgk']
      have hgap' : Δ ≤ score_exp i (g n i) - score_exp i k' := by
        rw [hsc0, hsck']
        exact hgap
      have hlt_r : (commonNeighborCount A i k' : ℝ) <
          (commonNeighborCount A i (g n i) : ℝ) := by
        have h0' := h0.1
        have h1' := h1.2
        dsimp only [ε] at h0' h1'
        linarith
      exact_mod_cast hlt_r
    have hbi : (⋃ p : Fin (n + 1) × Fin (K n), {A |
        let _ := Classical.decRel A.Adj
        ((commonNeighborCount A p.1 p.2 : ℝ) ≤ score_exp p.1 p.2 - ε) ∨
        (score_exp p.1 p.2 + ε ≤ (commonNeighborCount A p.1 p.2 : ℝ))}) =
        ⋃ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (K n))),
          {A : SimpleGraph (Fin (n + 1)) | let _ := Classical.decRel A.Adj
            ((commonNeighborCount A p.1 p.2 : ℝ) ≤ score_exp p.1 p.2 - ε) ∨
            (score_exp p.1 p.2 + ε ≤ (commonNeighborCount A p.1 p.2 : ℝ))} := by
      simp
    have hsum_le : (P n).real {A | gHat n A ≠ g n} ≤
        ∑ p : Fin (n + 1) × Fin (K n),
          (P n).real {A | let _ := Classical.decRel A.Adj
            ((commonNeighborCount A p.1 p.2 : ℝ) ≤ score_exp p.1 p.2 - ε) ∨
            (score_exp p.1 p.2 + ε ≤ (commonNeighborCount A p.1 p.2 : ℝ))} := by
      refine (measureReal_mono (hcover.trans_eq hbi) (measure_ne_top _ _)).trans ?_
      rw [measureReal_def]
      have hm := measure_biUnion_finset_le (μ := P n)
        (Finset.univ : Finset (Fin (n + 1) × Fin (K n)))
        (fun p ↦ {A : SimpleGraph (Fin (n + 1)) | let _ := Classical.decRel A.Adj
          ((commonNeighborCount A p.1 p.2 : ℝ) ≤ score_exp p.1 p.2 - ε) ∨
          (score_exp p.1 p.2 + ε ≤ (commonNeighborCount A p.1 p.2 : ℝ))})
      refine (ENNReal.toReal_mono
        (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top _ _) hm).trans_eq ?_
      exact ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _
    refine hsum_le.trans ?_
    calc ∑ p : Fin (n + 1) × Fin (K n), _
        ≤ ∑ _ : Fin (n + 1) × Fin (K n),
            2 * Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun p _ ↦ hpair_tail p.1 p.2
      _ = 2 * ((n : ℝ) + 1) * (K n : ℝ) * Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_mul]
          push_cast
          ring
  have hbound_zero : Tendsto
      (fun n : ℕ ↦ 2 * ((n : ℝ) + 1) * (K n : ℝ) * Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2))
      atTop (𝓝 0) := by
    have hinv_ge : ∀ᶠ n : ℕ in atTop,
        (4 / c : ℝ) ≤ ((n : ℝ) + 1) / ((K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2)) := by
      have hinv_top : Tendsto
          (fun n : ℕ ↦ ((K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2) / ((n : ℝ) + 1))⁻¹)
          atTop atTop :=
        tendsto_inv_atTop_of_tendsto_zero_pos hK_rate fun n ↦ by
          have hK_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr (hK1 n)
          have hlog_pos : 0 < Real.log ((n : ℝ) + 2) :=
            Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
          positivity
      refine (hinv_top.eventually_ge_atTop (4 / c)).mono fun n hn ↦ ?_
      rwa [inv_div] at hn
    have hdom : ∀ᶠ n : ℕ in atTop,
        2 * ((n : ℝ) + 1) * (K n : ℝ) * Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) ≤
          2 / ((n : ℝ) + 2) ^ 2 := by
      filter_upwards [hinv_ge, hKn_ev] with n hinv hKn
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hlog_pos : 0 < Real.log ((n : ℝ) + 2) :=
        Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hK_pos : (0 : ℝ) < K n := Nat.cast_pos.mpr (hK1 n)
      have hKn_r : (K n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hKn
      have hprod_le : ((n : ℝ) + 1) * (K n : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
      have hlog_eq : ((n : ℝ) + 2) ^ 2 = Real.exp (2 * Real.log ((n : ℝ) + 2)) := by
        rw [show (2 : ℝ) * Real.log ((n : ℝ) + 2) = Real.log (((n : ℝ) + 2) ^ 2) by
            rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
      have hexp_arg : 2 * Real.log ((n : ℝ) + 2) - c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2 ≤
          -2 * Real.log ((n : ℝ) + 2) := by
        have hmul : 4 ≤ c * (((n : ℝ) + 1) / ((K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2))) := by
          have := mul_le_mul_of_nonneg_left hinv hc_pos.le
          rwa [mul_div_cancel₀ _ hc_pos.ne'] at this
        have hmul2 := mul_le_mul_of_nonneg_left hmul hlog_pos.le
        have heq : Real.log ((n : ℝ) + 2) *
            (c * (((n : ℝ) + 1) / ((K n : ℝ) ^ 2 * Real.log ((n : ℝ) + 2)))) =
            c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2 := by
          field_simp [hlog_pos.ne', hK_pos.ne']
        linarith
      have hinv_exp : Real.exp (-2 * Real.log ((n : ℝ) + 2)) = (((n : ℝ) + 2) ^ 2)⁻¹ := by
        rw [show -2 * Real.log ((n : ℝ) + 2) = -(2 * Real.log ((n : ℝ) + 2)) by ring,
          Real.exp_neg, hlog_eq]
      calc 2 * ((n : ℝ) + 1) * (K n : ℝ) * Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2)
          = 2 * (((n : ℝ) + 1) * (K n : ℝ)) *
              Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) := by ring
        _ ≤ 2 * ((n : ℝ) + 2) ^ 2 * Real.exp (-c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_le (by norm_num))
              (Real.exp_pos _).le
        _ = 2 * Real.exp (2 * Real.log ((n : ℝ) + 2) - c * ((n : ℝ) + 1) / (K n : ℝ) ^ 2) := by
            rw [hlog_eq, mul_assoc, ← Real.exp_add]
            congr 2
            ring
        _ ≤ 2 * Real.exp (-2 * Real.log ((n : ℝ) + 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (by norm_num)
        _ = 2 / ((n : ℝ) + 2) ^ 2 := by rw [hinv_exp, div_eq_mul_inv]
    have hzero : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by norm_num)).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ by positivity) hdom
  have hfail_zero : Tendsto (fun n ↦ (P n).real {A | gHat n A ≠ g n}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_zero
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) hfail_bound
  have hcompl : (fun n ↦ (P n).real {A | gHat n A = g n}) =
      fun n ↦ 1 - (P n).real {A | gHat n A ≠ g n} := by
    ext n
    have hc : {A : SimpleGraph (Fin (n + 1)) | gHat n A ≠ g n} =
        {A : SimpleGraph (Fin (n + 1)) | gHat n A = g n}ᶜ := rfl
    rw [hc, measureReal_compl MeasurableSet.of_discrete, probReal_univ, sub_sub_cancel]
  rw [hcompl]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hfail_zero

end Papers.arxiv_2507_15471
