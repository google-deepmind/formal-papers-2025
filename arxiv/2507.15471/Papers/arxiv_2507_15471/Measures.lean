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

public import Papers.arxiv_2507_15471.Defs
public import Mathlib.Probability.Independence.Basic

/-!
# Generative SBM Probability Measures, Independence, and Subgraph Laws

Exact distributional bridges between `sbmMeasure`, `SimpleGraph.inhomogeneousRandomMeasure`, and
`SimpleGraph.binomialRandom`, mutual independence of distinct edges, complementation symmetry, and
induced block subgraph distributions proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2507_15471.sbmMeasure_real_singleton`,
  `Papers.arxiv_2507_15471.sbmMeasure_singleBlock_eq_binomialRandom`,
  `Papers.arxiv_2507_15471.sbmMeasure_real_adj`: exact singleton masses, homogeneous
  Erdős–Rényi reduction, and edge marginals for `sbmMeasure`.
* `Papers.arxiv_2507_15471.iIndepFun_edgeIndicator_inhomogeneousRandomMeasure`,
  `Papers.arxiv_2507_15471.iIndepFun_upper_of_inhomogeneousRandomMeasure`: mutual independence
  of distinct edge indicators and upper-triangular observables under
  `SimpleGraph.inhomogeneousRandomMeasure`.
* `Papers.arxiv_2507_15471.map_compl_inhomogeneousRandomMeasure`,
  `Papers.arxiv_2507_15471.map_compl_sbmMeasure`,
  `Papers.arxiv_2507_15471.map_comap_inhomogeneousRandomMeasure`,
  `Papers.arxiv_2507_15471.map_blockSubgraph_sbmMeasure`: graph complement duality and
  induced block subgraph distributions.

## Source correspondence

* `main.tex` (`arXiv:2507.15471v2`): Section 2.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal unitInterval

namespace Papers.arxiv_2507_15471

/-! ### Measure Bridges, Independence, Complements, and Subgraphs -/

/-- Exact singleton mass of `sbmMeasure g G hG` equals `sbmPmf g G A`. -/
theorem sbmMeasure_real_singleton {n K : ℕ} (g : Fin n → Fin K) {G : Matrix (Fin K) (Fin K) ℝ}
    (hG : IsBlockProbMatrix G) (A : SimpleGraph (Fin n)) [DecidableRel A.Adj] :
    (sbmMeasure g G hG).real {A} = sbmPmf g G A := by
  classical
  rw [sbmMeasure_def, SimpleGraph.inhomogeneousRandomMeasure_real_singleton,
    SimpleGraph.inhomogeneousWeight_def, sbmPmf_def]
  refine (Finset.prod_bij (fun ij _ ↦ s(ij.1, ij.2)) ?_ ?_ ?_ ?_).symm
  · intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    exact SimpleGraph.mem_nonDiagSym2Finset_iff.mpr (by simp [hij.ne])
  · intro ij₁ hij₁ ij₂ hij₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij₁ hij₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact absurd (h1 ▸ hij₁) (not_lt.mpr (h2 ▸ hij₂.le))
  · intro e he
    rw [SimpleGraph.mem_nonDiagSym2Finset_iff] at he
    induction e using Sym2.ind with | _ u v =>
    rw [Sym2.mk_isDiag_iff] at he
    rcases lt_or_gt_of_ne he with huv | hvu
    · exact ⟨(u, v), by simp [huv], rfl⟩
    · exact ⟨(v, u), by simp [hvu], Sym2.eq_swap⟩
  · intro ij _
    simp [SimpleGraph.mem_edgeSet]

/-- For `K = 1`, `sbmMeasure` coincides with the homogeneous binomial random graph measure
`SimpleGraph.binomialRandom (Fin n) p` with `p = G 0 0`. -/
theorem sbmMeasure_singleBlock_eq_binomialRandom {n : ℕ} (G : Matrix (Fin 1) (Fin 1) ℝ)
    (hG : IsBlockProbMatrix G) :
    sbmMeasure (fun _ : Fin n ↦ (0 : Fin 1)) G hG =
      SimpleGraph.binomialRandom (Fin n)
        ⟨G 0 0, (((isBlockProbMatrix_iff G).mp hG).2 0 0).1,
          (((isBlockProbMatrix_iff G).mp hG).2 0 0).2⟩ := by
  rw [sbmMeasure_def]
  have hp : sbmEdgeProb (fun _ : Fin n ↦ (0 : Fin 1)) G hG =
      fun _ ↦ ⟨G 0 0, (((isBlockProbMatrix_iff G).mp hG).2 0 0).1,
        (((isBlockProbMatrix_iff G).mp hG).2 0 0).2⟩ := by
    ext e
    induction e using Sym2.ind with | _ i j =>
    exact sbmEdgeProb_mk _ G hG i j
  rw [hp, SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]

/-- Marginal edge probability for distinct vertices `i ≠ j` under `sbmMeasure`. -/
theorem sbmMeasure_real_adj {n K : ℕ} (g : Fin n → Fin K) {G : Matrix (Fin K) (Fin K) ℝ}
    (hG : IsBlockProbMatrix G) {i j : Fin n} (hij : i ≠ j) :
    (sbmMeasure g G hG).real {A : SimpleGraph (Fin n) | A.Adj i j} = G (g i) (g j) := by
  rw [sbmMeasure_def]
  have heq : {A : SimpleGraph (Fin n) | A.Adj i j} =
      {A : SimpleGraph (Fin n) | s(i, j) ∈ A.edgeSet} := by
    ext A; simp [SimpleGraph.mem_edgeSet]
  rw [heq, SimpleGraph.inhomogeneousRandomMeasure_real_edge_mem _ (by simp [hij]), sbmEdgeProb_mk]

/-- The indicator of edge presence over non-diagonal pairs `e : {e : Sym2 V // ¬ e.IsDiag}` is
mutually independent under `SimpleGraph.inhomogeneousRandomMeasure V p`. -/
theorem iIndepFun_edgeIndicator_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) :
    iIndepFun
      (fun (e : {e : Sym2 V // ¬ e.IsDiag}) (A : SimpleGraph V) ↦
        ({G : SimpleGraph V | e.1 ∈ G.edgeSet}).indicator (fun _ ↦ (1 : ℝ)) A)
      (SimpleGraph.inhomogeneousRandomMeasure V p) := by
  classical
  let μ := SimpleGraph.inhomogeneousRandomMeasure V p
  let f : {e : Sym2 V // ¬ e.IsDiag} → SimpleGraph V → ℝ := fun e A ↦
    ({G : SimpleGraph V | e.1 ∈ G.edgeSet}).indicator (fun _ ↦ (1 : ℝ)) A
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  by_cases hbad : ∃ e ∈ S, (1 : ℝ) ∉ sets e ∧ (0 : ℝ) ∉ sets e
  · obtain ⟨e₀, he₀, h1, h0⟩ := hbad
    have hpre : f e₀ ⁻¹' sets e₀ = ∅ := by
      ext A
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      by_cases hA : e₀.1 ∈ A.edgeSet <;> simp [f, hA, h1, h0]
    have hinter : (⋂ e ∈ S, f e ⁻¹' sets e) = ∅ :=
      Set.eq_empty_of_subset_empty fun A hA ↦ by
        have := (Set.mem_iInter₂.mp hA) e₀ he₀
        rwa [hpre] at this
    rw [hinter, measure_empty, Finset.prod_eq_zero he₀ (by rw [hpre, measure_empty])]
  · push Not at hbad
    let S₁ := S.filter (fun e ↦ (1 : ℝ) ∈ sets e ∧ (0 : ℝ) ∉ sets e)
    let S₀ := S.filter (fun e ↦ (1 : ℝ) ∉ sets e ∧ (0 : ℝ) ∈ sets e)
    let A_set := S₁.map ⟨Subtype.val, Subtype.val_injective⟩
    let B_set := S₀.map ⟨Subtype.val, Subtype.val_injective⟩
    have hA_diag : ∀ e ∈ A_set, ¬ e.IsDiag := by
      intro e he
      rcases Finset.mem_map.mp he with ⟨x, _, rfl⟩
      exact x.2
    have hB_diag : ∀ e ∈ B_set, ¬ e.IsDiag := by
      intro e he
      rcases Finset.mem_map.mp he with ⟨x, _, rfl⟩
      exact x.2
    have hdisj : Disjoint A_set B_set := by
      rw [Finset.disjoint_left]
      intro e heA heB
      rcases Finset.mem_map.mp heA with ⟨x, hx, rfl⟩
      rcases Finset.mem_map.mp heB with ⟨y, hy, heq⟩
      have hxy : x = y := Subtype.ext heq.symm
      rw [hxy] at hx
      exact ((Finset.mem_filter.mp hx).2.2) ((Finset.mem_filter.mp hy).2.2)
    have h_inter : (⋂ e ∈ S, f e ⁻¹' sets e) =
        {G : SimpleGraph V | (∀ e ∈ A_set, e ∈ G.edgeSet) ∧ (∀ e ∈ B_set, e ∉ G.edgeSet)} := by
      ext G
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · intro hG
        refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
        · rcases Finset.mem_map.mp he with ⟨x, hx, rfl⟩
          have hxS := (Finset.mem_filter.mp hx).1
          have hx0 := (Finset.mem_filter.mp hx).2.2
          by_contra hnot
          have hval := hG x hxS
          dsimp only [f] at hval
          rw [Set.indicator_of_notMem (by simpa using hnot)] at hval
          exact hx0 hval
        · rcases Finset.mem_map.mp he with ⟨x, hx, rfl⟩
          have hxS := (Finset.mem_filter.mp hx).1
          have hx1 := (Finset.mem_filter.mp hx).2.1
          intro hin
          have hval := hG x hxS
          dsimp only [f] at hval
          rw [Set.indicator_of_mem (by simpa using hin)] at hval
          exact hx1 hval
      · intro ⟨hA, hB⟩ x hxS
        by_cases h1 : (1 : ℝ) ∈ sets x <;> by_cases h0 : (0 : ℝ) ∈ sets x
        · by_cases hxG : x.1 ∈ G.edgeSet <;> simp [f, hxG, h1, h0]
        · have hxA : x.1 ∈ A_set :=
            Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, h1, h0⟩, rfl⟩
          simpa [f, hA x.1 hxA] using h1
        · have hxB : x.1 ∈ B_set :=
            Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, h1, h0⟩, rfl⟩
          simpa [f, hB x.1 hxB] using h0
        · exact absurd (hbad x hxS h1) h0
    have h_cyl := SimpleGraph.inhomogeneousRandomMeasure_cylinder p hA_diag hB_diag hdisj
    rw [h_inter, h_cyl]
    have hfactor : ∀ x ∈ S, μ (f x ⁻¹' sets x) =
        if (1 : ℝ) ∈ sets x ∧ (0 : ℝ) ∉ sets x then ENNReal.ofReal (p x.1 : ℝ)
        else if (1 : ℝ) ∉ sets x ∧ (0 : ℝ) ∈ sets x then ENNReal.ofReal (1 - (p x.1 : ℝ))
        else 1 := by
      intro x hxS
      by_cases h1 : (1 : ℝ) ∈ sets x <;> by_cases h0 : (0 : ℝ) ∈ sets x
      · have hpre : f x ⁻¹' sets x = Set.univ := by
          ext G
          by_cases hxG : x.1 ∈ G.edgeSet <;> simp [f, hxG, h1, h0]
        rw [ite_eq_right (fun h ↦ h.2 h0), ite_eq_right (fun h ↦ h.1 h1), hpre, measure_univ]
      · have hpre : f x ⁻¹' sets x = {G : SimpleGraph V | x.1 ∈ G.edgeSet} := by
          ext G
          by_cases hxG : x.1 ∈ G.edgeSet <;> simp [f, hxG, h1, h0]
        rw [ite_eq_left ⟨h1, h0⟩, hpre]
        exact SimpleGraph.inhomogeneousRandomMeasure_edge_mem p x.2
      · have hpre : f x ⁻¹' sets x = {G : SimpleGraph V | x.1 ∉ G.edgeSet} := by
          ext G
          by_cases hxG : x.1 ∈ G.edgeSet <;> simp [f, hxG, h1, h0]
        have hcyl1 := SimpleGraph.inhomogeneousRandomMeasure_cylinder p (A := ∅) (B := {x.1})
          (fun _ h ↦ (Finset.notMem_empty _ h).elim)
          (fun _ he ↦ (Finset.mem_singleton.mp he) ▸ x.2) (Finset.disjoint_empty_left _)
        simp only [Finset.prod_empty, Finset.prod_singleton, one_mul, Finset.notMem_empty,
          false_implies, implies_true, true_and, Finset.mem_singleton, forall_eq] at hcyl1
        rw [ite_eq_right (fun h ↦ h1 h.1), ite_eq_left ⟨h1, h0⟩, hpre]
        exact hcyl1
      · exact absurd (hbad x hxS h1) h0
    rw [Finset.prod_congr rfl hfactor]
    have hsplit : (∏ x ∈ S,
        if (1 : ℝ) ∈ sets x ∧ (0 : ℝ) ∉ sets x then ENNReal.ofReal (p x.1 : ℝ)
        else if (1 : ℝ) ∉ sets x ∧ (0 : ℝ) ∈ sets x then ENNReal.ofReal (1 - (p x.1 : ℝ))
        else 1) =
        (∏ x ∈ S₁, ENNReal.ofReal (p x.1 : ℝ)) *
          (∏ x ∈ S₀, ENNReal.ofReal (1 - (p x.1 : ℝ))) := by
      have hdisjS : Disjoint S₁ S₀ := by
        rw [Finset.disjoint_left]
        intro x hx1 hx0
        exact (Finset.mem_filter.mp hx1).2.2 (Finset.mem_filter.mp hx0).2.2
      let g : {e : Sym2 V // ¬ e.IsDiag} → ℝ≥0∞ := fun x ↦
        if (1 : ℝ) ∈ sets x ∧ (0 : ℝ) ∉ sets x then ENNReal.ofReal (p x.1 : ℝ)
        else if (1 : ℝ) ∉ sets x ∧ (0 : ℝ) ∈ sets x then ENNReal.ofReal (1 - (p x.1 : ℝ))
        else 1
      have hg1 : (∏ x ∈ S₁, ENNReal.ofReal (p x.1 : ℝ)) = ∏ x ∈ S₁, g x :=
        Finset.prod_congr rfl fun x hx ↦ by
          have hx' := (Finset.mem_filter.mp hx).2
          simp [g, hx'.1, hx'.2]
      have hg0 : (∏ x ∈ S₀, ENNReal.ofReal (1 - (p x.1 : ℝ))) = ∏ x ∈ S₀, g x :=
        Finset.prod_congr rfl fun x hx ↦ by
          have hx' := (Finset.mem_filter.mp hx).2
          simp [g, hx'.1, hx'.2]
      rw [hg1, hg0, ← Finset.prod_union hdisjS]
      refine (Finset.prod_subset (Finset.union_subset
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)) ?_).symm
      intro x hxS hxnot
      have hx1 : ¬ ((1 : ℝ) ∈ sets x ∧ (0 : ℝ) ∉ sets x) :=
        fun h ↦ hxnot (Finset.mem_union_left S₀ (Finset.mem_filter.mpr ⟨hxS, h⟩))
      have hx0 : ¬ ((1 : ℝ) ∉ sets x ∧ (0 : ℝ) ∈ sets x) :=
        fun h ↦ hxnot (Finset.mem_union_right S₁ (Finset.mem_filter.mpr ⟨hxS, h⟩))
      simp [hx1, hx0]
    rw [hsplit]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ (p x.1).2.1),
      ← ENNReal.ofReal_prod_of_nonneg (fun x _ ↦ sub_nonneg.mpr (p x.1).2.2),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun x _ ↦ (p x.1).2.1)]
    congr 1
    rw [Finset.prod_map, Finset.prod_map]
    rfl

/-- Upper-triangular entries `i ≤ j` defined deterministically from `A.Adj i j` for `i < j` and
constant on the diagonal `i = j` are mutually independent under `inhomogeneousRandomMeasure`. -/
theorem iIndepFun_upper_of_inhomogeneousRandomMeasure {n : ℕ} {β : Type*}
    [MeasurableSpace β] (q : Sym2 (Fin n) → unitInterval)
    (gOff : Fin n → Fin n → ℝ → β) (hgOff : ∀ i j, Measurable (gOff i j))
    (cDiag : Fin n → β) :
    iIndepFun
      (fun (ij : {ij : Fin n × Fin n // ij.1 ≤ ij.2}) (A : SimpleGraph (Fin n)) ↦
        if ij.1.1 < ij.1.2 then
          gOff ij.1.1 ij.1.2
            (({G : SimpleGraph (Fin n) | s(ij.1.1, ij.1.2) ∈ G.edgeSet}).indicator
              (fun _ ↦ (1 : ℝ)) A)
        else cDiag ij.1.1)
      (SimpleGraph.inhomogeneousRandomMeasure (Fin n) q) := by
  classical
  let μ := SimpleGraph.inhomogeneousRandomMeasure (Fin n) q
  let F : {ij : Fin n × Fin n // ij.1 ≤ ij.2} → SimpleGraph (Fin n) → β := fun ij A ↦
    if ij.1.1 < ij.1.2 then
      gOff ij.1.1 ij.1.2
        (({G : SimpleGraph (Fin n) | s(ij.1.1, ij.1.2) ∈ G.edgeSet}).indicator (fun _ ↦ (1 : ℝ)) A)
    else cDiag ij.1.1
  have hbase := iIndepFun_edgeIndicator_inhomogeneousRandomMeasure q
  let emb : {ij : Fin n × Fin n // ij.1 < ij.2} → {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
    fun ij ↦ ⟨s(ij.1.1, ij.1.2), by simp [ij.2.ne]⟩
  have hemb_inj : Function.Injective emb := by
    intro ij₁ ij₂ heq
    have hs : s(ij₁.1.1, ij₁.1.2) = s(ij₂.1.1, ij₂.1.2) := congrArg Subtype.val heq
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exact absurd (h1 ▸ ij₁.2) (not_lt.mpr (h2 ▸ ij₂.2.le))
  have hcomp := (hbase.precomp hemb_inj).comp
    (fun (ij : {ij : Fin n × Fin n // ij.1 < ij.2}) ↦ gOff ij.1.1 ij.1.2)
    (fun ij ↦ hgOff ij.1.1 ij.1.2)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  let S_off := S.filter (fun ij ↦ ij.1.1 < ij.1.2)
  let S_diag := S.filter (fun ij ↦ ¬ ij.1.1 < ij.1.2)
  by_cases hbad : ∃ ij ∈ S_diag, cDiag ij.1.1 ∉ sets ij
  · obtain ⟨ij₀, hij₀, hnotin⟩ := hbad
    have hpre : F ij₀ ⁻¹' sets ij₀ = ∅ := by
      ext A
      have hlt : ¬ ij₀.1.1 < ij₀.1.2 := (Finset.mem_filter.mp hij₀).2
      simp [F, hlt, hnotin]
    have hinter : (⋂ ij ∈ S, F ij ⁻¹' sets ij) = ∅ :=
      Set.eq_empty_of_subset_empty fun A hA ↦ by
        have := (Set.mem_iInter₂.mp hA) ij₀ (Finset.mem_filter.mp hij₀).1
        rwa [hpre] at this
    rw [hinter, measure_empty,
      Finset.prod_eq_zero (Finset.mem_filter.mp hij₀).1 (by rw [hpre, measure_empty])]
  · push Not at hbad
    have hdiag_univ : ∀ ij ∈ S_diag, F ij ⁻¹' sets ij = Set.univ := by
      intro ij hij
      ext A
      have hlt : ¬ ij.1.1 < ij.1.2 := (Finset.mem_filter.mp hij).2
      simp [F, hlt, hbad ij hij]
    have hinter_eq : (⋂ ij ∈ S, F ij ⁻¹' sets ij) = ⋂ ij ∈ S_off, F ij ⁻¹' sets ij := by
      ext A
      simp only [Set.mem_iInter, Finset.mem_filter, S_off]
      exact ⟨fun h ij hij ↦ h ij hij.1, fun h ij hij ↦ by
        by_cases hlt : ij.1.1 < ij.1.2
        · exact h ij ⟨hij, hlt⟩
        · have hin : ij ∈ S_diag := Finset.mem_filter.mpr ⟨hij, hlt⟩
          rw [hdiag_univ ij hin]
          trivial⟩
    have hprod_eq : (∏ ij ∈ S, μ (F ij ⁻¹' sets ij)) = ∏ ij ∈ S_off, μ (F ij ⁻¹' sets ij) := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun ij hij hnot ↦ ?_
      have hlt : ¬ ij.1.1 < ij.1.2 := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hij, h⟩)
      rw [hdiag_univ ij (Finset.mem_filter.mpr ⟨hij, hlt⟩), measure_univ]
    rw [hinter_eq, hprod_eq]
    let S' : Finset {ij : Fin n × Fin n // ij.1 < ij.2} :=
      Finset.univ.filter (fun ij ↦ (⟨ij.1, ij.2.le⟩ : {ij : Fin n × Fin n // ij.1 ≤ ij.2}) ∈ S_off)
    let sets' : {ij : Fin n × Fin n // ij.1 < ij.2} → Set β :=
      fun ij ↦ sets ⟨ij.1, ij.2.le⟩
    have hsets' : ∀ ij ∈ S', MeasurableSet (sets' ij) := by
      intro ij hij
      have hij' : (⟨ij.1, ij.2.le⟩ : {ij : Fin n × Fin n // ij.1 ≤ ij.2}) ∈ S_off :=
        (Finset.mem_filter.mp hij).2
      exact hsets _ (Finset.mem_filter.mp hij').1
    have hcomp' := (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hcomp) S' hsets'
    have hinter' : (⋂ ij ∈ S_off, F ij ⁻¹' sets ij) =
        ⋂ ij ∈ S', ((fun (ij : {ij : Fin n × Fin n // ij.1 < ij.2}) ↦ gOff ij.1.1 ij.1.2) ij ∘
          fun A ↦ ({G | (emb ij).1 ∈ G.edgeSet}).indicator (fun _ ↦ (1 : ℝ)) A) ⁻¹' sets' ij := by
      ext A
      simp only [Set.mem_iInter, Set.mem_preimage, Function.comp_apply, S', sets',
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h ij hij
        have hlt := ij.2
        simpa [F, hlt, emb] using h ⟨ij.1, ij.2.le⟩ hij
      · intro h ij hij
        have hlt : ij.1.1 < ij.1.2 := (Finset.mem_filter.mp hij).2
        simpa [F, hlt, emb] using h ⟨ij.1, hlt⟩ hij
    rw [hinter', hcomp']
    refine (Finset.prod_bij (fun (ij : {ij : Fin n × Fin n // ij.1 < ij.2}) _ ↦ ⟨ij.1, ij.2.le⟩)
      ?_ ?_ ?_ ?_)
    · intro ij hij
      exact (Finset.mem_filter.mp hij).2
    · intro ij₁ _ ij₂ _ heq
      exact Subtype.ext (congrArg (fun x : {ij : Fin n × Fin n // ij.1 ≤ ij.2} ↦ x.1) heq)
    · intro ij hij
      have hlt : ij.1.1 < ij.1.2 := (Finset.mem_filter.mp hij).2
      exact ⟨⟨ij.1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩
    · intro ij _
      congr 1
      ext A
      simp [F, ij.2, sets', emb]

/-- Complementation sends `SimpleGraph.inhomogeneousRandomMeasure V p` to
`SimpleGraph.inhomogeneousRandomMeasure V (fun e ↦ σ (p e))`. -/
theorem map_compl_inhomogeneousRandomMeasure {V : Type*} [Fintype V]
    (p : Sym2 V → unitInterval) :
    (SimpleGraph.inhomogeneousRandomMeasure V p).map Compl.compl =
      SimpleGraph.inhomogeneousRandomMeasure V (fun e ↦ σ (p e)) := by
  classical
  ext S _
  have hfin : S.Finite := Set.toFinite S
  rw [← Set.Finite.coe_toFinset hfin, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun G _ ↦ ?_
  rw [Measure.map_apply SimpleGraph.measurable_compl (measurableSet_singleton G)]
  have hpre : (Compl.compl : SimpleGraph V → SimpleGraph V) ⁻¹' {G} = {Gᶜ} := by
    ext H
    exact ⟨fun h ↦ by simp only [Set.mem_preimage, Set.mem_singleton_iff] at h; rw [← h]; simp,
      fun h ↦ by simp only [Set.mem_singleton_iff] at h; simp [h]⟩
  rw [hpre, SimpleGraph.inhomogeneousRandomMeasure_singleton,
    SimpleGraph.inhomogeneousRandomMeasure_singleton]
  congr 1
  rw [SimpleGraph.inhomogeneousWeight_def, SimpleGraph.inhomogeneousWeight_def]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  rw [SimpleGraph.mem_nonDiagSym2Finset_iff] at he
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.mk_isDiag_iff] at he
  simp only [SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, ne_eq, he, not_false_eq_true,
    true_and, unitInterval.coe_symm_eq]
  split_ifs <;> ring

/-- Complementation of an SBM `sbmMeasure g G hG` is the SBM `sbmMeasure g (1 - G)`. -/
theorem map_compl_sbmMeasure {n K : ℕ} (g : Fin n → Fin K) {G : Matrix (Fin K) (Fin K) ℝ}
    (hG : IsBlockProbMatrix G) :
    (sbmMeasure g G hG).map Compl.compl =
      sbmMeasure g (Matrix.of fun k k' ↦ 1 - G k k')
        ((isBlockProbMatrix_iff _).mpr
          ⟨by ext k k'; simp [((isBlockProbMatrix_iff G).mp hG).1.apply],
            fun k k' ↦ ⟨sub_nonneg.mpr (((isBlockProbMatrix_iff G).mp hG).2 k k').2,
              sub_le_self 1 (((isBlockProbMatrix_iff G).mp hG).2 k k').1⟩⟩) := by
  rw [sbmMeasure_def, sbmMeasure_def, map_compl_inhomogeneousRandomMeasure]
  congr 1
  ext e
  induction e using Sym2.ind with | _ i j =>
  simp [sbmEdgeProb_mk, unitInterval.coe_symm_eq]

/-- Injective pullback along `f : W → V` sends `SimpleGraph.inhomogeneousRandomMeasure V p` to
`SimpleGraph.inhomogeneousRandomMeasure W (p ∘ Sym2.map f)`. -/
theorem map_comap_inhomogeneousRandomMeasure {V W : Type*} [Fintype V] [Fintype W]
    (p : Sym2 V → unitInterval) {f : W → V} (hf : Function.Injective f) :
    (SimpleGraph.inhomogeneousRandomMeasure V p).map (SimpleGraph.comap f) =
      SimpleGraph.inhomogeneousRandomMeasure W (fun e ↦ p (Sym2.map f e)) := by
  classical
  ext S _
  have hfin : S.Finite := Set.toFinite S
  rw [← Set.Finite.coe_toFinset hfin, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [Measure.map_apply (SimpleGraph.measurable_comap f) (measurableSet_singleton H),
    SimpleGraph.inhomogeneousRandomMeasure_singleton]
  let A_set : Finset (Sym2 V) := H.edgeFinset.map ⟨Sym2.map f, Sym2.map.injective hf⟩
  let B_set : Finset (Sym2 V) :=
    (SimpleGraph.nonDiagSym2Finset W \ H.edgeFinset).map ⟨Sym2.map f, Sym2.map.injective hf⟩
  have hA_diag : ∀ e ∈ A_set, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he'
    simp [hf.ne he'.ne]
  have hB_diag : ∀ e ∈ B_set, ¬ e.IsDiag := by
    intro e he
    rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
    have he'_nd := SimpleGraph.mem_nonDiagSym2Finset_iff.mp (Finset.mem_sdiff.mp he').1
    induction e' using Sym2.ind with | _ u v =>
    rw [Sym2.mk_isDiag_iff] at he'_nd
    simp [hf.ne he'_nd]
  have hdisj : Disjoint A_set B_set := by
    rw [Finset.disjoint_left]
    intro e heA heB
    rcases Finset.mem_map.mp heA with ⟨e₁, he₁, rfl⟩
    rcases Finset.mem_map.mp heB with ⟨e₂, he₂, heq⟩
    have h12 : e₁ = e₂ := Sym2.map.injective hf heq.symm
    exact (Finset.mem_sdiff.mp he₂).2 (h12 ▸ he₁)
  have hpre : SimpleGraph.comap f ⁻¹' {H} =
      {G : SimpleGraph V | (∀ e ∈ A_set, e ∈ G.edgeSet) ∧ (∀ e ∈ B_set, e ∉ G.edgeSet)} := by
    ext G
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro rfl
      refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
      · rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ u v =>
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he'
      · rcases Finset.mem_map.mp he with ⟨e', he', rfl⟩
        induction e' using Sym2.ind with | _ u v =>
        simpa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using
          (Finset.mem_sdiff.mp he').2
    · intro ⟨hA, hB⟩
      ext u v
      simp only [SimpleGraph.comap_adj]
      by_cases huv : u = v
      · subst huv
        simp
      · constructor
        · intro hG
          by_contra hH
          have hBmem : s(f u, f v) ∈ B_set := Finset.mem_map.mpr
            ⟨s(u, v), Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_nonDiagSym2Finset_iff.mpr
              (by simp [huv]), by simp [SimpleGraph.mem_edgeFinset, hH]⟩, rfl⟩
          exact hB _ hBmem (by simpa [SimpleGraph.mem_edgeSet] using hG)
        · intro hH
          have hAmem : s(f u, f v) ∈ A_set := Finset.mem_map.mpr
            ⟨s(u, v), by simp [SimpleGraph.mem_edgeFinset, hH], rfl⟩
          simpa [SimpleGraph.mem_edgeSet] using hA _ hAmem
  rw [hpre, SimpleGraph.inhomogeneousRandomMeasure_cylinder p hA_diag hB_diag hdisj]
  congr 1
  rw [SimpleGraph.inhomogeneousWeight_def]
  have hprod_split :
      (∏ e ∈ SimpleGraph.nonDiagSym2Finset W,
        if e ∈ H.edgeSet then (p (Sym2.map f e) : ℝ) else 1 - (p (Sym2.map f e) : ℝ)) =
      (∏ e ∈ H.edgeFinset, (p (Sym2.map f e) : ℝ)) *
        (∏ e ∈ SimpleGraph.nonDiagSym2Finset W \ H.edgeFinset,
          (1 - (p (Sym2.map f e) : ℝ))) := by
    have hsub : H.edgeFinset ⊆ SimpleGraph.nonDiagSym2Finset W := fun e he ↦
      SimpleGraph.mem_nonDiagSym2Finset_iff.mpr (by
        rw [SimpleGraph.mem_edgeFinset] at he
        exact H.not_isDiag_of_mem_edgeSet he)
    rw [← Finset.prod_sdiff hsub, mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      simp [SimpleGraph.mem_edgeFinset.mp he]
    · refine Finset.prod_congr rfl fun e he ↦ ?_
      simp [SimpleGraph.mem_edgeFinset.not.mp (Finset.mem_sdiff.mp he).2]
  rw [hprod_split, Finset.prod_map, Finset.prod_map]
  rfl

/-- Under `sbmMeasure g G hG`, the induced subgraph `blockSubgraph A g k` on block `k` follows the
homogeneous Erdős–Rényi law `G({v : Fin n // g v = k}, G k k)`. -/
theorem map_blockSubgraph_sbmMeasure {n K : ℕ} (g : Fin n → Fin K)
    {G : Matrix (Fin K) (Fin K) ℝ} (hG : IsBlockProbMatrix G) (k : Fin K) :
    (sbmMeasure g G hG).map (fun A ↦ blockSubgraph A g k) =
      SimpleGraph.binomialRandom {v : Fin n // g v = k}
        ⟨G k k, (((isBlockProbMatrix_iff G).mp hG).2 k k).1,
          (((isBlockProbMatrix_iff G).mp hG).2 k k).2⟩ := by
  rw [sbmMeasure_def]
  have hcomap : (fun A ↦ blockSubgraph A g k) = SimpleGraph.comap (Subtype.val : _ → Fin n) :=
    funext fun A ↦ by ext u v; simp
  rw [hcomap, map_comap_inhomogeneousRandomMeasure _ Subtype.val_injective]
  have hp : (fun e : Sym2 {v : Fin n // g v = k} ↦ sbmEdgeProb g G hG (Sym2.map Subtype.val e)) =
      fun _ ↦ ⟨G k k, (((isBlockProbMatrix_iff G).mp hG).2 k k).1,
        (((isBlockProbMatrix_iff G).mp hG).2 k k).2⟩ := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    change ((sbmEdgeProb g G hG (Sym2.map Subtype.val s(u, v)) : unitInterval) : ℝ) = G k k
    have heq : Sym2.map Subtype.val s(u, v) = s(u.1, v.1) := rfl
    rw [heq, sbmEdgeProb_mk, u.2, v.2]
  rw [hp, SimpleGraph.inhomogeneousRandomMeasure_const_eq_binomialRandom]

end Papers.arxiv_2507_15471
