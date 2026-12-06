module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. K. Kazemi, S. M. Taheri, "Entropy of
   spatial network with applications to non-extensive statistical mechanics", arXiv:2502.13225
   (v1), https://arxiv.org/abs/2502.13225. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.BinaryTsallis
public import PaperLib.InformationTheory.Entropy.TsallisSubadditivity
public import PaperLib.Probability.StochasticGeometry.RandomConnectionModel

/-!
# Ensemble and Conditional Tsallis Entropies of Spatial Random Graphs

Formalization of the graph-ensemble Shannon and Tsallis entropies, Erdős–Rényi ensemble formulas,
and two-sided conditional entropy bounds from Sections 2–4 of Kazemi and Taheri,
*Entropy of spatial network with applications to non-extensive statistical mechanics*
(`arXiv:2502.13225v1`):

1. **Ensemble entropies and edge-indicator representation**:
   Combinatorial edge count `edgeCount n = n (n - 1) / 2`, graph-ensemble probability mass
   function `graphEnsemblePMF`, unconditional Shannon and Tsallis ensemble entropies
   `ensembleShannonEntropy` and `ensembleTsallisEntropy`, Shannon limit `q → 1`, and
   identification with the joint entropy over edge-openness configurations
   `ensembleTsallisEntropy_eq_edgeConfig`.
2. **Erdős–Rényi ensemble entropies**:
   Exact Shannon entropy `ensembleShannonEntropy_binomialRandom`, exact non-extensive Tsallis
   entropy `ensembleTsallisEntropy_binomialRandom`, and strict inequality
   `ensembleTsallisEntropy_binomialRandom_lt_additive` against the additive approximation
   $c_n h_q(p)$ for $q > 1$ and $n \ge 3$ (with explicit witness on `Fin 3` at $q = 2, p = 1/2$).
3. **Conditional entropies and two-sided ensemble sandwich**:
   Conditional entropies `rcmCondShannonEntropy` and `rcmCondTsallisEntropy` for the spatial
   random connection model, conditioning inequality
   `rcmCondTsallisEntropy_le_ensembleTsallisEntropy` for $q > 0$, subadditivity upper bound
   `ensembleTsallisEntropy_le_edgeCount_mul_binTsallisEntropy` for $q \ge 1$, and combined
   sandwich `rcmCondTsallisEntropy_le_and_le_edgeCount`.

## Main declarations

- `Papers.arxiv_2502_13225.edgeCount`, `Papers.arxiv_2502_13225.edgeCount_def`,
  `Papers.arxiv_2502_13225.edgeCount_eq_nat_choose`,
  `Papers.arxiv_2502_13225.edgeCount_eq_card_edgeSet`,
  `Papers.arxiv_2502_13225.edgeCount_nonneg`, `Papers.arxiv_2502_13225.edgeCount_pos`.
- `Papers.arxiv_2502_13225.graphEnsemblePMF`,
  `Papers.arxiv_2502_13225.graphEnsemblePMF_def`,
  `Papers.arxiv_2502_13225.graphEnsemblePMF_apply`,
  `Papers.arxiv_2502_13225.isProbDist_graphEnsemblePMF`.
- `Papers.arxiv_2502_13225.ensembleShannonEntropy`,
  `Papers.arxiv_2502_13225.ensembleTsallisEntropy`,
  `Papers.arxiv_2502_13225.ensembleTsallisEntropy_one`,
  `Papers.arxiv_2502_13225.ensembleTsallisEntropy_nonneg`,
  `Papers.arxiv_2502_13225.tendsto_ensembleTsallisEntropy_one`,
  `Papers.arxiv_2502_13225.ensembleTsallisEntropy_eq_edgeConfig`,
  `Papers.arxiv_2502_13225.ensembleShannonEntropy_eq_edgeConfig`.
- `Papers.arxiv_2502_13225.ensembleShannonEntropy_binomialRandom`,
  `Papers.arxiv_2502_13225.ensembleTsallisEntropy_binomialRandom`,
  `Papers.arxiv_2502_13225.ensembleTsallisEntropy_binomialRandom_lt_additive`,
  `Papers.arxiv_2502_13225.ensembleTsallisEntropy_binomialRandom_finThree_half`.
- `Papers.arxiv_2502_13225.rcmCondShannonEntropy`,
  `Papers.arxiv_2502_13225.rcmCondTsallisEntropy`,
  `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_one`,
  `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_nonneg`,
  `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_le_ensembleTsallisEntropy`,
  `Papers.arxiv_2502_13225.ensembleTsallisEntropy_le_edgeCount_mul_binTsallisEntropy`,
  `Papers.arxiv_2502_13225.rcmCondTsallisEntropy_le_and_le_edgeCount`.

## Source correspondence

In `manu.tex`:
- Section 2, Eqs. 3–4: `edgeCount`,
  `ensembleShannonEntropy_binomialRandom`, `ensembleTsallisEntropy_binomialRandom`.
- Section 4, Eqs. 5–8:
  `graphEnsemblePMF`, `ensembleTsallisEntropy`, `ensembleShannonEntropy`,
  `ensembleTsallisEntropy_eq_edgeConfig`, `rcmCondTsallisEntropy`, `rcmCondShannonEntropy`.
- Theorem 3 (`manu.tex:223-228`, Eq. (9)):
  `rcmCondTsallisEntropy_le_ensembleTsallisEntropy`,
  `ensembleTsallisEntropy_le_edgeCount_mul_binTsallisEntropy`,
  `rcmCondTsallisEntropy_le_and_le_edgeCount`.

## Formalization Notes

- In Eq. (4) (`manu.tex:187`), the source writes
  $H^T(\mathcal{G}) = \frac{c_n}{1-q}[p^q + (1-p)^q - 1] = c_n h_q(p)$ for the Erdős–Rényi ensemble
  with $c_n = n(n-1)/2$ independent edges. Because Tsallis entropy is non-extensive for $q \ne 1$,
  the exact value is $\frac{1 - (1 + (1-q) h_q(p))^{c_n}}{q - 1}$
  (`ensembleTsallisEntropy_binomialRandom`), which differs strictly from $c_n h_q(p)$ whenever
  $q \ne 1$, $n \ge 3$, and $0 < p < 1$ (`ensembleTsallisEntropy_binomialRandom_lt_additive`,
  `ensembleTsallisEntropy_binomialRandom_finThree_half`). See `README.md#formalization-notes`.
-/

public section

open scoped BigOperators ENNReal Topology unitInterval
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set SimpleGraph

namespace Papers.arxiv_2502_13225

/-! ### 1. Edge count, ensemble PMF, and joint edge-indicator representation -/

section EnsembleDefinitions

/-- Combinatorial number of unordered vertex pairs $c_n = n (n - 1) / 2$ on $n$ vertices. -/
@[expose, nolint defsWithUnderscore]
noncomputable def edgeCount (n : ℕ) : ℝ :=
  (n : ℝ) * ((n : ℝ) - 1) / 2

/-- Definitional unfolding of `edgeCount`. -/
lemma edgeCount_def (n : ℕ) : edgeCount n = (n : ℝ) * ((n : ℝ) - 1) / 2 :=
  rfl

/-- `edgeCount n` coincides with the binomial coefficient $\binom{n}{2}$. -/
theorem edgeCount_eq_nat_choose (n : ℕ) : edgeCount n = (n.choose 2 : ℝ) := by
  rw [edgeCount_def, Nat.choose_two_right]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hdvd : 2 ∣ n * (n - 1) := by
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact dvd_mul_of_dvd_left ⟨k, by ring⟩ _
      · exact dvd_mul_of_dvd_right ⟨k, by omega⟩ _
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    norm_num

/-- For a finite vertex type `V`, `edgeCount (Fintype.card V)` equals the number of edges of the
complete graph `⊤` on `V`. -/
theorem edgeCount_eq_card_edgeSet (V : Type*) [Fintype V] [DecidableEq V] :
    edgeCount (Fintype.card V) = (Fintype.card (⊤ : SimpleGraph V).edgeSet : ℝ) := by
  rw [edgeCount_eq_nat_choose, ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    SimpleGraph.edgeFinset, Set.toFinset_card]

/-- `edgeCount n` is always nonnegative. -/
theorem edgeCount_nonneg (n : ℕ) : 0 ≤ edgeCount n := by
  rw [edgeCount_eq_nat_choose]
  exact Nat.cast_nonneg _

/-- `edgeCount n` is strictly positive whenever `2 ≤ n`. -/
theorem edgeCount_pos {n : ℕ} (hn : 2 ≤ n) : 0 < edgeCount n := by
  rw [edgeCount_eq_nat_choose, Nat.cast_pos]
  exact Nat.choose_pos hn

/-- Probability mass function $G \mapsto \mu(\{G\})$ of a random graph law $\mu$ on
`SimpleGraph V`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def graphEnsemblePMF (V : Type*)
    (μ : Measure (SimpleGraph V)) : SimpleGraph V → ℝ :=
  fun G ↦ μ.real {G}

/-- Definitional unfolding of `graphEnsemblePMF`. -/
lemma graphEnsemblePMF_def (V : Type*) (μ : Measure (SimpleGraph V)) :
    graphEnsemblePMF V μ = fun G ↦ μ.real {G} :=
  rfl

/-- Pointwise evaluation of `graphEnsemblePMF`. -/
@[simp, grind =]
lemma graphEnsemblePMF_apply (V : Type*) (μ : Measure (SimpleGraph V))
    (G : SimpleGraph V) :
    graphEnsemblePMF V μ G = μ.real {G} :=
  rfl

/-- For any probability measure `μ` on `SimpleGraph V` over a finite vertex type `V`,
`graphEnsemblePMF V μ` is a probability distribution. -/
theorem isProbDist_graphEnsemblePMF (V : Type*) [Fintype V] [DecidableEq V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] :
    IsProbDist (graphEnsemblePMF V μ) := by
  rw [isProbDist_iff]
  refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
  have huniv : (Set.univ : Set (SimpleGraph V)) =
      ⋃ G ∈ (Finset.univ : Finset (SimpleGraph V)), ({G} : Set (SimpleGraph V)) := by
    ext G; simp
  have hmeas : μ.real (Set.univ : Set (SimpleGraph V)) =
      ∑ G : SimpleGraph V, μ.real {G} := by
    conv_lhs => rw [huniv]
    rw [measureReal_def,
      measure_biUnion_finset (fun G _ H _ hGH ↦ Set.disjoint_singleton.mpr hGH)
        fun G _ ↦ SimpleGraph.measurableSet_singleton G,
      ENNReal.toReal_sum fun G _ ↦ measure_ne_top μ {G}]
    rfl
  simpa [graphEnsemblePMF_apply] using hmeas.symm

/-- Ensemble Shannon entropy $H^S(\mathcal{G}) = -\sum_{G \in \mathcal{G}} P(G) \log P(G)$ of a
random graph law $\mu$ on `SimpleGraph V`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ensembleShannonEntropy (V : Type*) [Fintype V]
    (μ : Measure (SimpleGraph V)) : ℝ := by
  classical
  exact finiteShannonEntropy (graphEnsemblePMF V μ)

/-- Definitional unfolding of `ensembleShannonEntropy`. -/
lemma ensembleShannonEntropy_def (V : Type*) [Fintype V] (μ : Measure (SimpleGraph V)) :
    ensembleShannonEntropy V μ =
      by classical exact finiteShannonEntropy (graphEnsemblePMF V μ) :=
  rfl

/-- Ensemble Tsallis entropy $H^T(\mathcal{G}) = H_q(P)$ of order $q$ for a random graph law $\mu$
on `SimpleGraph V`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def ensembleTsallisEntropy (V : Type*) [Fintype V] (q : ℝ)
    (μ : Measure (SimpleGraph V)) : ℝ := by
  classical
  exact tsallisEntropy q (graphEnsemblePMF V μ)

/-- Definitional unfolding of `ensembleTsallisEntropy`. -/
lemma ensembleTsallisEntropy_def (V : Type*) [Fintype V] (q : ℝ)
    (μ : Measure (SimpleGraph V)) :
    ensembleTsallisEntropy V q μ =
      by classical exact tsallisEntropy q (graphEnsemblePMF V μ) :=
  rfl

/-- At $q = 1$, `ensembleTsallisEntropy` reduces to `ensembleShannonEntropy`. -/
@[simp, grind =]
lemma ensembleTsallisEntropy_one (V : Type*) [Fintype V] (μ : Measure (SimpleGraph V)) :
    ensembleTsallisEntropy V 1 μ = ensembleShannonEntropy V μ := by
  classical
  dsimp only [ensembleTsallisEntropy, ensembleShannonEntropy]
  rw [tsallisEntropy_one]

/-- Nonnegativity of `ensembleTsallisEntropy` for $q > 0$ and any probability measure `μ`. -/
theorem ensembleTsallisEntropy_nonneg (V : Type*) [Fintype V] {q : ℝ} (hq : 0 < q)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] :
    0 ≤ ensembleTsallisEntropy V q μ := by
  classical
  let instSG := @instFintypeSimpleGraphOfDecidableEq V _ (Classical.decEq V)
  dsimp only [ensembleTsallisEntropy]
  convert @tsallisEntropy_nonneg _ instSG q hq _
    (@isProbDist_graphEnsemblePMF V _ (Classical.decEq V) μ _)

/-- Continuity of `ensembleTsallisEntropy` at the Shannon limit $q = 1$. -/
theorem tendsto_ensembleTsallisEntropy_one (V : Type*) [Fintype V]
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] :
    Tendsto (fun q : ℝ ↦ ensembleTsallisEntropy V q μ) (𝓝 1)
      (𝓝 (ensembleShannonEntropy V μ)) := by
  classical
  let instSG := @instFintypeSimpleGraphOfDecidableEq V _ (Classical.decEq V)
  dsimp only [ensembleTsallisEntropy, ensembleShannonEntropy]
  convert @tendsto_tsallisEntropy_one _ instSG _
    (@isProbDist_graphEnsemblePMF V _ (Classical.decEq V) μ _)

/-- **Joint edge-indicator representation of ensemble Tsallis entropy**:
$H^T(\mathcal{G}) = H^T(\{Y_{i,j}\}_{i < j})$, obtained by pulling back along the canonical
bijection `SimpleGraph.topBondOpenGraphEquiv`. -/
theorem ensembleTsallisEntropy_eq_edgeConfig (V : Type*) [Fintype V] [DecidableEq V] (q : ℝ)
    (μ : Measure (SimpleGraph V)) :
    ensembleTsallisEntropy V q μ =
      tsallisEntropy q
        (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦
          μ.real {SimpleGraph.topBondOpenGraphEquiv V ω}) := by
  rw [ensembleTsallisEntropy_def]
  convert (tsallisEntropy_comp_equiv q (SimpleGraph.topBondOpenGraphEquiv V)
    (graphEnsemblePMF V μ)).symm
  rfl

/-- **Joint edge-indicator representation of ensemble Shannon entropy**:
$H^S(\mathcal{G}) = H^S(\{Y_{i,j}\}_{i < j})$. -/
theorem ensembleShannonEntropy_eq_edgeConfig (V : Type*) [Fintype V] [DecidableEq V]
    (μ : Measure (SimpleGraph V)) :
    ensembleShannonEntropy V μ =
      finiteShannonEntropy
        (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦
          μ.real {SimpleGraph.topBondOpenGraphEquiv V ω}) := by
  rw [ensembleShannonEntropy_def]
  convert (finiteShannonEntropy_comp_equiv (SimpleGraph.topBondOpenGraphEquiv V)
    (graphEnsemblePMF V μ)).symm
  rfl

end EnsembleDefinitions

/-! ### 2. Erdős–Rényi ensemble entropies and non-extensive correction -/

section ErdosRenyi

private def bernoulliBoolPMF (p : unitInterval) : Bool → ℝ :=
  fun b ↦ if b then (p : ℝ) else 1 - (p : ℝ)

private lemma isProbDist_bernoulliBoolPMF (p : unitInterval) :
    IsProbDist (bernoulliBoolPMF p) := by
  rw [isProbDist_iff]
  refine ⟨fun b ↦ ?_, by simp [bernoulliBoolPMF]⟩
  cases b <;> simp [bernoulliBoolPMF, p.2.1, sub_nonneg.mpr p.2.2]

private lemma finiteShannonEntropy_bernoulliBoolPMF (p : unitInterval) :
    finiteShannonEntropy (bernoulliBoolPMF p) = binShannonEntropy (p : ℝ) := by
  rw [finiteShannonEntropy_def, binShannonEntropy_def, Fintype.sum_bool]
  simp [bernoulliBoolPMF, add_comm]

private lemma tsallisEntropy_bernoulliBoolPMF (q : ℝ) (p : unitInterval) :
    tsallisEntropy q (bernoulliBoolPMF p) = binTsallisEntropy q (p : ℝ) := by
  by_cases hq : q = 1
  · subst hq
    simp [finiteShannonEntropy_bernoulliBoolPMF]
  · rw [tsallisEntropy_of_ne_one hq, binTsallisEntropy_of_ne_one hq, Fintype.sum_bool]
    simp only [bernoulliBoolPMF, ↓reduceIte, Bool.false_eq_true]

private lemma binomialRandom_edgeConfig_eq_prod (V : Type*) [Fintype V] [DecidableEq V]
    (p : unitInterval) :
    (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦
      (SimpleGraph.binomialRandom V p).real {SimpleGraph.topBondOpenGraphEquiv V ω}) =
      fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦
        ∏ e : (⊤ : SimpleGraph V).edgeSet, bernoulliBoolPMF p (ω e) := by
  ext ω
  rw [← SimpleGraph.inhomogRandom_const V p, SimpleGraph.inhomogRandom_real_singleton]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hmem : e.1 ∈ (SimpleGraph.topBondOpenGraphEquiv V ω).edgeSet ↔ ω e = true := by
    rw [← SimpleGraph.topBondOpenGraphEquiv_symm_apply_eq_true V,
      Equiv.symm_apply_apply]
  dsimp only [bernoulliBoolPMF]
  by_cases hω : ω e = true
  · have he : e.1 ∈ (SimpleGraph.topBondOpenGraphEquiv V ω).edgeSet := hmem.mpr hω
    rw [ite_eq_left_of_eq_true _ _ (eq_true he), ite_eq_left_of_eq_true _ _ (eq_true hω)]
  · have he : e.1 ∉ (SimpleGraph.topBondOpenGraphEquiv V ω).edgeSet :=
      fun h ↦ hω (hmem.mp h)
    rw [ite_eq_right_of_eq_false _ _ (eq_false he), ite_eq_right_of_eq_false _ _ (eq_false hω)]

/-- **Shannon entropy of the Erdős–Rényi ensemble (Eq. (3), `manu.tex:182-184`)**:
$H^S(\mathcal{G}_{n, p}) = c_n h(p)$. -/
theorem ensembleShannonEntropy_binomialRandom (V : Type*) [Fintype V] (p : unitInterval) :
    ensembleShannonEntropy V (SimpleGraph.binomialRandom V p) =
      edgeCount (Fintype.card V) * binShannonEntropy (p : ℝ) := by
  classical
  rw [ensembleShannonEntropy_eq_edgeConfig, binomialRandom_edgeConfig_eq_prod,
    finiteShannonEntropy_pi (fun _ ↦ isProbDist_bernoulliBoolPMF p)]
  simp [finiteShannonEntropy_bernoulliBoolPMF, Finset.sum_const, nsmul_eq_mul,
    edgeCount_eq_card_edgeSet]

/-- **Exact non-extensive Tsallis entropy of the Erdős–Rényi ensemble**:
for $q \ne 1$, $H^T(\mathcal{G}_{n, p}) = \bigl(1 - (1 + (1 - q) h_q(p))^{c_n}\bigr) / (q - 1)$. -/
theorem ensembleTsallisEntropy_binomialRandom (V : Type*) [Fintype V] {q : ℝ} (hq : q ≠ 1)
    (p : unitInterval) :
    ensembleTsallisEntropy V q (SimpleGraph.binomialRandom V p) =
      (1 - (1 + (1 - q) * binTsallisEntropy q (p : ℝ)) ^ (Fintype.card V).choose 2) / (q - 1) := by
  classical
  rw [ensembleTsallisEntropy_eq_edgeConfig, binomialRandom_edgeConfig_eq_prod,
    tsallisEntropy_pi_const q (isProbDist_bernoulliBoolPMF p),
    ite_eq_right_of_eq_false _ _ (eq_false hq),
    tsallisEntropy_bernoulliBoolPMF, ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two,
    SimpleGraph.edgeFinset, Set.toFinset_card]

private lemma one_sub_mul_lt_one_sub_pow {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∀ {m : ℕ}, 2 ≤ m → 1 - (m : ℝ) * a < (1 - a) ^ m
  | 0, hm => by omega
  | 1, hm => by omega
  | 2, _ => by
    have hsq : 0 < a ^ 2 := sq_pos_of_pos ha0
    push_cast
    nlinarith
  | k + 3, _ => by
    have ih := one_sub_mul_lt_one_sub_pow ha0 ha1 (m := k + 2) (by omega)
    have h1a : 0 < 1 - a := sub_pos.mpr ha1
    have hmul : (1 - ((k + 2 : ℕ) : ℝ) * a) * (1 - a) < (1 - a) ^ (k + 2) * (1 - a) :=
      mul_lt_mul_of_pos_right ih h1a
    have hquad : 0 < ((k + 2 : ℕ) : ℝ) * a ^ 2 := by positivity
    have hexp : (1 - a) ^ (k + 3) = (1 - a) ^ (k + 2) * (1 - a) := pow_succ (1 - a) (k + 2)
    rw [hexp]
    push_cast at hmul ⊢
    nlinarith

/-- **Strict sub-additivity gap for the Erdős–Rényi Tsallis entropy ($q > 1$, $n \ge 3$)**:
for $q > 1$, $|V| \ge 3$, and $0 < p < 1$, the true ensemble Tsallis entropy is strictly smaller
than the additive product $c_n h_q(p)$ written in Eq. (4). -/
theorem ensembleTsallisEntropy_binomialRandom_lt_additive (V : Type*) [Fintype V]
    (hV : 3 ≤ Fintype.card V) {q : ℝ} (hq : 1 < q) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    ensembleTsallisEntropy V q (SimpleGraph.binomialRandom V p) <
      edgeCount (Fintype.card V) * binTsallisEntropy q (p : ℝ) := by
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  rw [ensembleTsallisEntropy_binomialRandom V hq.ne' p, edgeCount_eq_nat_choose]
  set h : ℝ := binTsallisEntropy q (p : ℝ)
  set a : ℝ := (q - 1) * h
  have ha_eq : a = 1 - ((p : ℝ) ^ q + (1 - (p : ℝ)) ^ q) := by
    dsimp only [a, h]
    rw [binTsallisEntropy_of_ne_one hq.ne']
    exact mul_div_cancel₀ _ hq1.ne'
  have hpq_lt : (p : ℝ) ^ q < (p : ℝ) := Real.rpow_lt_self_of_lt_one hp0 hp1 hq
  have h1pq_lt : (1 - (p : ℝ)) ^ q < 1 - (p : ℝ) :=
    Real.rpow_lt_self_of_lt_one (sub_pos.mpr hp1) (by linarith) hq
  have hpq_pos : 0 < (p : ℝ) ^ q + (1 - (p : ℝ)) ^ q :=
    add_pos (Real.rpow_pos_of_pos hp0 q) (Real.rpow_pos_of_pos (sub_pos.mpr hp1) q)
  have ha0 : 0 < a := by linarith
  have ha1 : a < 1 := by linarith
  have h1a_eq : 1 + (1 - q) * h = 1 - a := by
    dsimp only [a]
    ring
  rw [h1a_eq]
  have hm : 2 ≤ (Fintype.card V).choose 2 := by
    have h3 : (3 : ℕ).choose 2 = 3 := by decide
    have hmon : (3 : ℕ).choose 2 ≤ (Fintype.card V).choose 2 := Nat.choose_le_choose 2 hV
    omega
  have hbern := one_sub_mul_lt_one_sub_pow ha0 ha1 hm
  rw [div_lt_iff₀ hq1]
  have hrhs : ((Fintype.card V).choose 2 : ℝ) * h * (q - 1) =
      ((Fintype.card V).choose 2 : ℝ) * a := by
    dsimp only [a]; ring
  linarith

/-- Concrete non-extensivity witness on $V = \mathrm{Fin}\,3$ ($c_3 = 3$), $q = 2$, and $p = 1/2$:
$H_2(\mathcal{G}_{3, 1/2}) = 7/8 \ne 3/2 = c_3 h_2(1/2)$. -/
theorem ensembleTsallisEntropy_binomialRandom_finThree_half :
    let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ensembleTsallisEntropy (Fin 3) 2 (SimpleGraph.binomialRandom (Fin 3) pHalf) = 7 / 8 ∧
      edgeCount (Fintype.card (Fin 3)) * binTsallisEntropy 2 (pHalf : ℝ) = 3 / 2 := by
  intro pHalf
  refine ⟨?_, ?_⟩
  · rw [ensembleTsallisEntropy_binomialRandom (Fin 3) (by norm_num) pHalf,
      binTsallisEntropy_half (by norm_num)]
    norm_num [pHalf]
  · rw [edgeCount_def, binTsallisEntropy_half (by norm_num)]
    norm_num [pHalf]

end ErdosRenyi

/-! ### 3. Conditional Tsallis entropy and two-sided ensemble sandwich -/

section ConditionalAndSandwich

/-- Conditional Tsallis entropy $H^T(\mathcal{G} \mid \mathcal{X})$ of order $q$ for the spatial
random connection model with sampling measure $\nu$ and connection function $g$
(Eq. (8), `manu.tex:217-220`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rcmCondTsallisEntropy (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (ν : Measure X) (g : ℝ → unitInterval)
    (q : ℝ) : ℝ :=
  ∫ x : V → X, ensembleTsallisEntropy V q (rcmCondLaw V g x) ∂(uniformSampleMeasure V ν)

/-- Definitional unfolding of `rcmCondTsallisEntropy`. -/
lemma rcmCondTsallisEntropy_def (V : Type*) [Fintype V] {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (ν : Measure X) (g : ℝ → unitInterval) (q : ℝ) :
    rcmCondTsallisEntropy V ν g q =
      ∫ x : V → X, ensembleTsallisEntropy V q (rcmCondLaw V g x) ∂(uniformSampleMeasure V ν) :=
  rfl

/-- Conditional Shannon entropy $H^S(\mathcal{G} \mid \mathcal{X})$ of the spatial random
connection model with sampling measure $\nu$ and connection function $g$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rcmCondShannonEntropy (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] (ν : Measure X) (g : ℝ → unitInterval) : ℝ :=
  ∫ x : V → X, ensembleShannonEntropy V (rcmCondLaw V g x) ∂(uniformSampleMeasure V ν)

/-- Definitional unfolding of `rcmCondShannonEntropy`. -/
lemma rcmCondShannonEntropy_def (V : Type*) [Fintype V] {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (ν : Measure X) (g : ℝ → unitInterval) :
    rcmCondShannonEntropy V ν g =
      ∫ x : V → X, ensembleShannonEntropy V (rcmCondLaw V g x) ∂(uniformSampleMeasure V ν) :=
  rfl

/-- At $q = 1$, `rcmCondTsallisEntropy` reduces to `rcmCondShannonEntropy`. -/
@[simp, grind =]
lemma rcmCondTsallisEntropy_one (V : Type*) [Fintype V] {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] (ν : Measure X) (g : ℝ → unitInterval) :
    rcmCondTsallisEntropy V ν g 1 = rcmCondShannonEntropy V ν g := by
  simp [rcmCondTsallisEntropy_def, rcmCondShannonEntropy_def]

private lemma measurable_rcmCondLaw_real_singleton (V : Type*) [Finite V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {g : ℝ → unitInterval} (hg : Measurable g)
    (G : SimpleGraph V) :
    Measurable (fun x : V → X ↦ (rcmCondLaw V g x).real {G}) := by
  have hcoe : (fun x : V → X ↦ (rcmCondLaw V g x).real {G}) =
      fun x : V → X ↦ (rcmCondLaw V g x {G}).toReal := rfl
  rw [hcoe]
  exact ((Measure.measurable_coe (SimpleGraph.measurableSet_singleton G)).comp
    (measurable_rcmCondLaw V hg)).ennreal_toReal

private lemma measurable_ensembleTsallisEntropy_rcmCondLaw (V : Type*) [Fintype V]
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {g : ℝ → unitInterval} (hg : Measurable g) (q : ℝ) :
    Measurable (fun x : V → X ↦ ensembleTsallisEntropy V q (rcmCondLaw V g x)) := by
  classical
  by_cases hq : q = 1
  · subst hq
    simp_rw [ensembleTsallisEntropy_one, ensembleShannonEntropy_def, finiteShannonEntropy_def]
    refine Measurable.neg (Finset.measurable_sum Finset.univ fun G _ ↦ ?_)
    have hm := measurable_rcmCondLaw_real_singleton V (X := X) hg G
    exact hm.mul (Real.measurable_log.comp hm)
  · simp_rw [ensembleTsallisEntropy_def, tsallisEntropy_of_ne_one hq]
    refine (measurable_const.sub (Finset.measurable_sum Finset.univ fun G _ ↦ ?_)).div_const _
    exact (measurable_rcmCondLaw_real_singleton V (X := X) hg G).pow_const q

/-- Nonnegativity of `rcmCondTsallisEntropy` for $q > 0$. -/
theorem rcmCondTsallisEntropy_nonneg (V : Type*) [Fintype V] {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {ν : Measure X} {g : ℝ → unitInterval} {q : ℝ} (hq : 0 < q) :
    0 ≤ rcmCondTsallisEntropy V ν g q := by
  classical
  rw [rcmCondTsallisEntropy_def]
  exact integral_nonneg fun x ↦ ensembleTsallisEntropy_nonneg V hq (rcmCondLaw V g x)

/-- **Conditioning reduces Tsallis entropy (Theorem 3, Eq. (9) left / Eq. (12))**:
for every $q > 0$, probability measure $\nu$, and measurable connection function $g$,
$H^T(\mathcal{G} \mid \mathcal{X}) \le H^T(\mathcal{G})$. -/
theorem rcmCondTsallisEntropy_le_ensembleTsallisEntropy (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g) {q : ℝ} (hq : 0 < q) :
    rcmCondTsallisEntropy V ν g q ≤ ensembleTsallisEntropy V q (rcmLaw V ν g) := by
  classical
  rw [rcmCondTsallisEntropy_def, ensembleTsallisEntropy_def]
  let κ : (V → X) → SimpleGraph V → ℝ := fun x G ↦ (rcmCondLaw V g x).real {G}
  have hmeas_κ : Measurable κ :=
    Measurable.of_eval fun G ↦ measurable_rcmCondLaw_real_singleton V hg G
  have hprob_κ : ∀ᵐ x ∂(uniformSampleMeasure V ν), IsProbDist (κ x) :=
    ae_of_all _ fun x ↦ isProbDist_graphEnsemblePMF V (rcmCondLaw V g x)
  have hj := integral_tsallisEntropy_le_tsallisEntropy_integral hq hmeas_κ hprob_κ
  have hmarg : (fun G : SimpleGraph V ↦ ∫ x : V → X, κ x G ∂(uniformSampleMeasure V ν)) =
      graphEnsemblePMF V (rcmLaw V ν g) := by
    ext G
    exact (rcmLaw_real_singleton V ν hg G).symm
  rwa [hmarg] at hj

/-- **Subadditivity upper bound on ensemble Tsallis entropy (Theorem 3, Eq. (9) right /
Eq. (10))**: for every $q \ge 1$, probability measure $\nu$, and measurable $g$,
$H^T(\mathcal{G}) \le c_n H_2^T(\bar{p}) \le c_n H_2^T(1/2)$. -/
theorem ensembleTsallisEntropy_le_edgeCount_mul_binTsallisEntropy (V : Type*) [Fintype V]
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g) {q : ℝ} (hq : 1 ≤ q) :
    ensembleTsallisEntropy V q (rcmLaw V ν g) ≤
        edgeCount (Fintype.card V) * binTsallisEntropy q (rcmAvgEdgeProb ν g : ℝ) ∧
      edgeCount (Fintype.card V) * binTsallisEntropy q (rcmAvgEdgeProb ν g : ℝ) ≤
        edgeCount (Fintype.card V) * binTsallisEntropy q (1 / 2) := by
  classical
  let instRcm : IsProbabilityMeasure (rcmLaw V ν g) := instIsProbabilityMeasureRcmLaw V ν hg
  let π : ((⊤ : SimpleGraph V).edgeSet → Bool) → ℝ :=
    fun ω ↦ (rcmLaw V ν g).real {SimpleGraph.topBondOpenGraphEquiv V ω}
  have hπ : IsProbDist π :=
    (@isProbDist_graphEnsemblePMF V _ _ (rcmLaw V ν g) instRcm).comp_equiv
      (SimpleGraph.topBondOpenGraphEquiv V)
  have hsub := tsallisEntropy_pi_marginal_le_sum hq hπ
  have hmarg : ∀ e : (⊤ : SimpleGraph V).edgeSet,
      tsallisEntropy q
        (fun b : Bool ↦
          ∑ ω ∈ Finset.univ.filter (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω e = b),
            π ω) =
        binTsallisEntropy q (rcmAvgEdgeProb ν g : ℝ) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := (⊤ : SimpleGraph V).ne_of_adj ((⊤ : SimpleGraph V).mem_edgeSet.mp he)
      let eIdx : (⊤ : SimpleGraph V).edgeSet := ⟨s(u, v), he⟩
      have htrue : (∑ ω ∈ Finset.univ.filter
          (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω eIdx = true), π ω) =
          (rcmAvgEdgeProb ν g : ℝ) := by
        let S := Finset.univ.filter (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω eIdx = true)
        have hunion : {G : SimpleGraph V | G.Adj u v} =
            ⋃ ω ∈ S, ({SimpleGraph.topBondOpenGraphEquiv V ω} : Set (SimpleGraph V)) := by
          ext G
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
            true_and, Set.mem_singleton_iff, S]
          constructor
          · intro hadj
            refine ⟨(SimpleGraph.topBondOpenGraphEquiv V).symm G, ?_,
              ((SimpleGraph.topBondOpenGraphEquiv V).apply_symm_apply G).symm⟩
            rw [SimpleGraph.topBondOpenGraphEquiv_symm_apply_eq_true]
            exact G.mem_edgeSet.mpr hadj
          · rintro ⟨ω, hω, rfl⟩
            have hmem : eIdx.1 ∈ (SimpleGraph.topBondOpenGraphEquiv V ω).edgeSet := by
              rw [← SimpleGraph.topBondOpenGraphEquiv_symm_apply_eq_true V,
                Equiv.symm_apply_apply]
              exact hω
            exact (SimpleGraph.topBondOpenGraphEquiv V ω).mem_edgeSet.mp hmem
        have hsum_meas : (rcmLaw V ν g).real {G : SimpleGraph V | G.Adj u v} = ∑ ω ∈ S, π ω := by
          conv_lhs => rw [hunion]
          rw [measureReal_def,
            measure_biUnion_finset
              (fun ω₁ _ ω₂ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦
                hne ((SimpleGraph.topBondOpenGraphEquiv V).injective h))
              fun ω _ ↦ SimpleGraph.measurableSet_singleton _,
            ENNReal.toReal_sum fun ω _ ↦ by have := instRcm; exact measure_ne_top _ _]
          rfl
        rw [← hsum_meas, rcmLaw_real_adj V hg huv]
      have hsum_bool :
          (∑ ω ∈ Finset.univ.filter
            (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω eIdx = true), π ω) +
          (∑ ω ∈ Finset.univ.filter
            (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω eIdx = false), π ω) = 1 := by
        have hpart := Finset.sum_filter_add_sum_filter_not
          (Finset.univ : Finset ((⊤ : SimpleGraph V).edgeSet → Bool))
          (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω eIdx = true) π
        have hfalse_eq :
            Finset.univ.filter (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ¬ ω eIdx = true) =
            Finset.univ.filter (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω eIdx = false) := by
          ext ω; simp
        rw [hfalse_eq, hπ.sum_eq_one] at hpart
        exact hpart
      have hfalse : (∑ ω ∈ Finset.univ.filter
          (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω eIdx = false), π ω) =
          1 - (rcmAvgEdgeProb ν g : ℝ) := by
        linarith
      have hfn : (fun b : Bool ↦
          ∑ ω ∈ Finset.univ.filter (fun ω : (⊤ : SimpleGraph V).edgeSet → Bool ↦ ω eIdx = b),
            π ω) = bernoulliBoolPMF (rcmAvgEdgeProb ν g) := by
        ext b
        cases b <;> simp [bernoulliBoolPMF, htrue, hfalse]
      rw [hfn, tsallisEntropy_bernoulliBoolPMF]
  rw [ensembleTsallisEntropy_eq_edgeConfig]
  refine ⟨?_, ?_⟩
  · calc tsallisEntropy q π
        ≤ ∑ e : (⊤ : SimpleGraph V).edgeSet, binTsallisEntropy q (rcmAvgEdgeProb ν g : ℝ) := by
          simp_rw [hmarg] at hsub
          exact hsub
      _ = edgeCount (Fintype.card V) * binTsallisEntropy q (rcmAvgEdgeProb ν g : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, edgeCount_eq_card_edgeSet]
  · refine mul_le_mul_of_nonneg_left ?_ (edgeCount_nonneg _)
    exact binTsallisEntropy_le_half (by linarith) (rcmAvgEdgeProb ν g).2.1 (rcmAvgEdgeProb ν g).2.2

/-- **Two-sided Tsallis entropy sandwich (Theorem 3, Eq. (9))**:
for every $q \ge 1$, probability measure $\nu$, and measurable connection function $g$,
$H^T(\mathcal{G} \mid \mathcal{X}) \le H^T(\mathcal{G}) \le c_n H_2^T(\bar{p})$. -/
theorem rcmCondTsallisEntropy_le_and_le_edgeCount (V : Type*) [Fintype V] {X : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [SecondCountableTopology X] {ν : Measure X} [IsProbabilityMeasure ν]
    {g : ℝ → unitInterval} (hg : Measurable g) {q : ℝ} (hq : 1 ≤ q) :
    rcmCondTsallisEntropy V ν g q ≤ ensembleTsallisEntropy V q (rcmLaw V ν g) ∧
      ensembleTsallisEntropy V q (rcmLaw V ν g) ≤
        edgeCount (Fintype.card V) * binTsallisEntropy q (rcmAvgEdgeProb ν g : ℝ) :=
  ⟨rcmCondTsallisEntropy_le_ensembleTsallisEntropy V hg (by linarith),
    (ensembleTsallisEntropy_le_edgeCount_mul_binTsallisEntropy V hg hq).1⟩

end ConditionalAndSandwich

end Papers.arxiv_2502_13225
