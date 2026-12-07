module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Avena, Federico Capannoli, Diego
   Garlaschelli, Rajat Subhra Hazra, "Voter model on heterogeneous directed networks",
   arXiv:2506.12169v3, https://arxiv.org/abs/2506.12169v3. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.MartingaleProblem
public import PaperLib.Probability.MarkovProcess.CarreDuChamp
public import Papers.arxiv_2506_12169.CoalescingDuality
public import Papers.arxiv_2506_12169.VoterModel

/-!
# Opinion-Density Martingales and Predictable Quadratic Variation

This module formalizes the empirical and $\pi$-weighted opinion-density martingales and the
exact predictable quadratic variation identities from Section V of Avena, Capannoli,
Garlaschelli, and Hazra, *Voter model on heterogeneous directed networks* (`arXiv:2506.12169v3`),
under standard Lean axioms:

1. **Empirical and $\pi$-weighted opinion densities** (`empOpinionDensity`,
   `weightedOpinionDensity`): range $[0, 1]$, spin-flip duality, single-step jump bounds, exact
   characterization of $\mathcal{L}_{\mathrm{vm}} \mathcal{O}_n = 0$ via doubly stochastic walks
   (and $d$-regularity in the connected symmetric case, with a $K_{2,3}$ witness), universal drift
   $\mathcal{L}_{\mathrm{vm}} M_n = 0$, semigroup conservation, martingale bridge, asymptotic
   fixation probabilities $\lim_{t \to \infty} P_t(\mathbf{1}_{\bar{1}})(\eta) = M_n(\eta)$, and
   $\mathrm{Bern}(u)^{\otimes V}$ moments.
2. **Predictable quadratic variation rate** (`pqvRate`, `outDiscordantEdges`,
   `normWeightedDiscordance`): exact carré du champ identity
   $2\,\Gamma_{\mathcal{L}_{\mathrm{vm}}}(M_n, M_n) = \mathrm{pqvRate}_G$, quadratic martingale
   compensator, discordant-edge decompositions, $m_\pi$-rescaled integral identity, product-measure
   parabolic expectation $2 \pi_\Delta u(1 - u)$, and complete-graph PQV rate
   $\frac{2}{n - 1} \mathcal{O}_n(1 - \mathcal{O}_n)$ (plus $n / 2$-rescaled rate
   $\frac{n}{n - 1}\mathcal{O}_n(1 - \mathcal{O}_n)$ and $K_3$ erratum witness).

## Source correspondence

* Section V (`\label{sec: MFtheory: diffusions}`, lines 1381–1488): `empOpinionDensity`,
  `weightedOpinionDensity`, `outDiscordantEdges`, `pqvRate`, `normWeightedDiscordance`,
  martingale/semigroup conservation, and complete-graph PQV rate.

## Formalization Notes

* Section V (`main.tex` line 1437): for the complete graph $K_n$ ($n \ge 2$), the unrescaled
  predictable quadratic variation rate of $\mathcal{O}_n$ is $\frac{2}{n - 1}\mathcal{O}_n(1 -
  \mathcal{O}_n)$, and speedup by $n / 2$ ($\sim m_\pi(K_n)$) gives $\frac{n}{n - 1}\mathcal{O}_n(1
  - \mathcal{O}_n)$, whereas speedup by $n$ ($\sim 2 m_\pi(K_n)$) gives $\frac{2n}{n - 1}
  \mathcal{O}_n(1 - \mathcal{O}_n) \to 2 x(1 - x)$, twice the generator of standard Wright–Fisher
  diffusion $\frac{1}{2} x(1 - x) \frac{\mathrm{d}^2}{\mathrm{d}x^2}$ (`pqvRate_complete_eq`,
  `pqvRate_rescaled_complete_eq`, and `pqvRate_complete_three_ne_printed`).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2506_12169

/-! ### Section 1: Empirical and Weighted Opinion Densities, Martingale Drift, and Fixation -/

section OpinionDensities

variable {V : Type*}

/-- Empirical fraction $\mathcal{O}_n(\eta) = \frac{1}{|V|} \sum_{x \in V} \eta(x)$ of vertices
holding opinion `true` (`0` when `V` is empty). -/
def empOpinionDensity [Fintype V] (η : V → Bool) : ℝ :=
  (∑ x : V, ProbabilityTheory.occInd (η x)) / (Fintype.card V : ℝ)

theorem empOpinionDensity_def [Fintype V] (η : V → Bool) :
    empOpinionDensity η = (∑ x : V, ProbabilityTheory.occInd (η x)) / (Fintype.card V : ℝ) := rfl

@[simp] theorem empOpinionDensity_allZero [Fintype V] :
    empOpinionDensity (allZero : V → Bool) = 0 := by simp [empOpinionDensity_def]

@[simp] theorem empOpinionDensity_allOne [Fintype V] [Nonempty V] :
    empOpinionDensity (allOne : V → Bool) = 1 := by
  simp [empOpinionDensity_def, Nat.cast_ne_zero.mpr Fintype.card_ne_zero]

theorem empOpinionDensity_flipConfig [Fintype V] [Nonempty V] (η : V → Bool) :
    empOpinionDensity (ProbabilityTheory.flipConfig η) = 1 - empOpinionDensity η := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [empOpinionDensity_def, empOpinionDensity_def]
  have hsum : ∑ x : V, ProbabilityTheory.occInd (ProbabilityTheory.flipConfig η x) =
      (Fintype.card V : ℝ) - ∑ x : V, ProbabilityTheory.occInd (η x) := by
    simp_rw [show ∀ x : V, ProbabilityTheory.occInd (ProbabilityTheory.flipConfig η x) =
        1 - ProbabilityTheory.occInd (η x) from fun x ↦ by
        rw [ProbabilityTheory.flipConfig_apply]; cases η x <;> simp,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [hsum, sub_div, div_self hcard]

theorem empOpinionDensity_mem_Icc [Fintype V] (η : V → Bool) :
    empOpinionDensity η ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hV : Nonempty V
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    refine ⟨div_nonneg (Finset.sum_nonneg fun x _ ↦ ProbabilityTheory.occInd_nonneg _) hpos.le,
      (div_le_one hpos).mpr ?_⟩
    calc ∑ x : V, ProbabilityTheory.occInd (η x)
        ≤ ∑ _x : V, (1 : ℝ) := Finset.sum_le_sum fun x _ ↦ ProbabilityTheory.occInd_le_one _
      _ = (Fintype.card V : ℝ) := by simp
  · simp [empOpinionDensity_def, Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV)]

theorem empOpinionDensity_eq_zero_iff [Fintype V] [Nonempty V] {η : V → Bool} :
    empOpinionDensity η = 0 ↔ η = allZero := by
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [empOpinionDensity_def, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ ProbabilityTheory.occInd_nonneg (η x)]
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h x _ ↦ by simp [h]⟩
  have hx := h x (Finset.mem_univ x); cases hη : η x <;> simp_all

theorem empOpinionDensity_eq_one_iff [Fintype V] [Nonempty V] {η : V → Bool} :
    empOpinionDensity η = 1 ↔ η = allOne := by
  have h : empOpinionDensity η = 1 ↔ empOpinionDensity (ProbabilityTheory.flipConfig η) = 0 := by
    rw [empOpinionDensity_flipConfig]; constructor <;> intro h' <;> linarith
  rw [h, empOpinionDensity_eq_zero_iff]
  refine ⟨fun h' ↦ funext fun x ↦ ?_, fun h' ↦ by simp [h']⟩
  have hx := congrFun h' x
  simp only [ProbabilityTheory.flipConfig_apply, allZero_apply, Bool.not_eq_false'] at hx
  exact hx

theorem empOpinionDensity_voterUpdate_sub [Fintype V] [DecidableEq V] (η : V → Bool) (x y : V) :
    empOpinionDensity (voterUpdate η x y) - empOpinionDensity η =
      (ProbabilityTheory.occInd (η y) - ProbabilityTheory.occInd (η x)) /
        (Fintype.card V : ℝ) := by
  rw [empOpinionDensity_def, empOpinionDensity_def, ← sub_div]; congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun z ↦ ProbabilityTheory.occInd (voterUpdate η x y z))
      (Finset.mem_univ x),
    ← Finset.add_sum_erase Finset.univ (fun z ↦ ProbabilityTheory.occInd (η z))
      (Finset.mem_univ x), voterUpdate_same,
    Finset.sum_congr rfl fun z hz ↦ by rw [voterUpdate_of_ne η (Finset.ne_of_mem_erase hz)]]
  ring

theorem abs_empOpinionDensity_voterUpdate_sub_le [Fintype V] [DecidableEq V]
    (η : V → Bool) (x y : V) :
    |empOpinionDensity (voterUpdate η x y) - empOpinionDensity η| ≤ 1 / (Fintype.card V : ℝ) := by
  by_cases hV : Nonempty V
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [empOpinionDensity_voterUpdate_sub, abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (by cases η x <;> cases η y <;> norm_num) hpos.le
  · simp [empOpinionDensity_def, Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hV)]

theorem abs_empOpinionDensity_voterUpdate_sub_eq [Fintype V] [DecidableEq V]
    {η : V → Bool} {x y : V} (hne : η x ≠ η y) :
    |empOpinionDensity (voterUpdate η x y) - empOpinionDensity η| = 1 / (Fintype.card V : ℝ) := by
  by_cases hV : Nonempty V
  · have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [empOpinionDensity_voterUpdate_sub, abs_div, abs_of_pos hpos]
    congr 1; cases hx : η x <;> cases hy : η y <;> simp_all
  · exact False.elim (hV ⟨x⟩)

private theorem occInd_eq_allOnesOn_singleton (x : V) (η : V → Bool) :
    ProbabilityTheory.occInd (η x) = allOnesOn ({x} : Finset V) η := by rw [allOnesOn_singleton]

theorem integral_bernoulliHomMeasure_occInd (u : unitInterval) (x : V) :
    ∫ η : V → Bool, ProbabilityTheory.occInd (η x)
      ∂(ProbabilityTheory.bernoulliHomMeasure V u) = (u : ℝ) := by
  simp_rw [occInd_eq_allOnesOn_singleton]
  simpa using integral_bernoulliHomMeasure_allOnesOn u ({x} : Finset V)

theorem integral_bernoulliHomMeasure_occInd_mul (u : unitInterval) {x y : V} (hxy : x ≠ y) :
    ∫ η : V → Bool, ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y)
      ∂(ProbabilityTheory.bernoulliHomMeasure V u) = (u : ℝ) ^ 2 := by
  classical
  have hfn : (fun η : V → Bool ↦
      ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y)) =
      allOnesOn ({x, y} : Finset V) := funext fun η ↦ by rw [allOnesOn_def, Finset.prod_pair hxy]
  rw [hfn]
  simpa [Finset.card_pair hxy] using integral_bernoulliHomMeasure_allOnesOn u ({x, y} : Finset V)

theorem integral_bernoulliHomMeasure_empOpinionDensity [Fintype V] [Nonempty V]
    (u : unitInterval) :
    ∫ η : V → Bool, empOpinionDensity η ∂(ProbabilityTheory.bernoulliHomMeasure V u) = (u : ℝ) := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [empOpinionDensity_def]
  rw [integral_div, integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_bernoulliHomMeasure_occInd]; simp [hcard]

/-- General voter generator action on $\mathcal{O}_n$ via incoming vs outgoing rate sums. -/
theorem voterGenerator_empOpinionDensity_general [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V) (η : V → Bool) :
    voterGenerator G empOpinionDensity η =
      (1 / (Fintype.card V : ℝ)) *
        ∑ y : V, ProbabilityTheory.occInd (η y) *
          ((∑ x : V, G.rwRate x y) - ∑ z : V, G.rwRate y z) := by
  by_cases hV : Nonempty V
  · rw [voterGenerator_eq_sum]
    simp_rw [empOpinionDensity_voterUpdate_sub, sub_div, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ x : V, ∑ y : V,
          G.rwRate x y * (ProbabilityTheory.occInd (η y) / (Fintype.card V : ℝ))) =
        (1 / (Fintype.card V : ℝ)) *
          ∑ y : V, ProbabilityTheory.occInd (η y) * (∑ x : V, G.rwRate x y) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul]; ring
    have h2 : (∑ x : V, ∑ y : V,
          G.rwRate x y * (ProbabilityTheory.occInd (η x) / (Fintype.card V : ℝ))) =
        (1 / (Fintype.card V : ℝ)) *
          ∑ y : V, ProbabilityTheory.occInd (η y) * (∑ z : V, G.rwRate y z) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul]; ring
    rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib]
  · rw [voterGenerator_eq_sum, Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hV)]
    simp

/-- Exact voter generator action on $\mathcal{O}_n$ when every vertex has positive out-degree. -/
theorem voterGenerator_empOpinionDensity [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg) (η : V → Bool) :
    voterGenerator G empOpinionDensity η =
      (1 / (Fintype.card V : ℝ)) *
        ∑ y : V, ProbabilityTheory.occInd (η y) * ((∑ x : V, G.rwRate x y) - 1) := by
  rw [voterGenerator_empOpinionDensity_general]
  congr 1; exact Finset.sum_congr rfl fun y _ ↦ by rw [G.sum_rwRate_eq_one hpos y]

/-- On any $d$-bi-regular network ($d > 0$), $\mathcal{L}_{\mathrm{vm}} \mathcal{O}_n = 0$. -/
theorem voterGenerator_empOpinionDensity_of_isBiRegular [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} {d : ℕ} (hd : 0 < d) (hreg : G.IsBiRegular d) :
    voterGenerator G empOpinionDensity = 0 := by
  have hpos : G.HasPosOutDeg := fun x ↦ by rw [(hreg x).1]; exact hd
  ext η; rw [Pi.zero_apply, voterGenerator_empOpinionDensity hpos η]
  have hcol : ∀ y : V, ∑ x : V, G.rwRate x y = 1 := fun y ↦ by
    simp_rw [G.rwRate_def, (hreg _).1, ← Finset.sum_div, ← Nat.cast_sum, ← G.inDeg_def,
      (hreg y).2]
    exact div_self (Nat.cast_ne_zero.mpr hd.ne')
  simp [hcol]

/-- $\mathcal{L}_{\mathrm{vm}} \mathcal{O}_n = 0$ iff `G.rwStepMatrix` is doubly stochastic. -/
theorem voterGenerator_empOpinionDensity_eq_zero_iff_sum_rwRate [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg) :
    voterGenerator G empOpinionDensity = 0 ↔ ∀ y : V, ∑ x : V, G.rwRate x y = 1 := by
  constructor
  · intro h0 y
    have hy := congrFun h0 (fun z ↦ decide (z = y))
    rw [Pi.zero_apply, voterGenerator_empOpinionDensity hpos] at hy
    have hcard : (1 / (Fintype.card V : ℝ)) ≠ 0 :=
      one_div_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨y⟩).ne')
    have hsum : ∑ z : V, ProbabilityTheory.occInd (decide (z = y)) *
        ((∑ x : V, G.rwRate x z) - 1) = (∑ x : V, G.rwRate x y) - 1 := by
      rw [Finset.sum_eq_single y]
      · simp
      · intro z _ hzy; simp [hzy]
      · intro hy_mem; exact absurd (Finset.mem_univ y) hy_mem
    rw [hsum, mul_eq_zero] at hy; linarith [hy.resolve_left hcard]
  · intro hcol; ext η; rw [Pi.zero_apply, voterGenerator_empOpinionDensity hpos]; simp [hcol]

/-- On any finite nonempty connected symmetric multigraph with positive out-degrees,
$\mathcal{L}_{\mathrm{vm}} \mathcal{O}_n = 0$ iff `G` is $d$-regular for some $d > 0$. -/
theorem voterGenerator_empOpinionDensity_eq_zero_iff_exists_isBiRegular
    [Fintype V] [DecidableEq V] [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (hsym : G.IsSymmetric) :
    voterGenerator G empOpinionDensity = 0 ↔ ∃ d : ℕ, 0 < d ∧ G.IsBiRegular d := by
  rw [voterGenerator_empOpinionDensity_eq_zero_iff_sum_rwRate hpos]
  constructor
  · intro hcol
    have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    let unif : V → ℝ := fun _ ↦ 1 / (Fintype.card V : ℝ)
    have hpi_unif := G.eq_rwStationaryDist_of_isStationaryMeasure hconn hpos (show
        ProbabilityTheory.IsStationaryMeasure G.rwStepMatrix unif from by
      ext y; simp only [Matrix.vecMul, dotProduct, DirectedMultigraph.rwStepMatrix_apply]
      dsimp only [unif]; rw [← Finset.mul_sum, hcol y, mul_one])
      ⟨fun _ ↦ by positivity, by dsimp only [unif]; simp [hn]⟩
    let m : ℝ := ∑ z : V, (G.outDeg z : ℝ)
    have hm_pos : 0 < m :=
      Finset.sum_pos (fun z _ ↦ Nat.cast_pos.mpr (hpos z)) Finset.univ_nonempty
    let degProb : V → ℝ := fun x ↦ (G.outDeg x : ℝ) / m
    have hpi_deg := G.eq_rwStationaryDist_of_isStationaryMeasure hconn hpos (show
        ProbabilityTheory.IsStationaryMeasure G.rwStepMatrix degProb from by
      ext y; simp only [Matrix.vecMul, dotProduct, DirectedMultigraph.rwStepMatrix_apply]
      have hterm : ∀ x : V, degProb x * G.rwRate x y = (G.adj y x : ℝ) / m := fun x ↦ by
        have hx0 : (G.outDeg x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos x).ne'
        dsimp only [degProb]; rw [G.rwRate_def, hsym x y]; field_simp [hx0, hm_pos.ne']
      simp_rw [hterm, ← Finset.sum_div]; dsimp only [degProb]; congr 1
      simp [G.outDeg_def])
      ⟨fun _ ↦ div_nonneg (Nat.cast_nonneg _) hm_pos.le,
        by dsimp only [degProb]; rw [← Finset.sum_div]; exact div_self hm_pos.ne'⟩
    let x₀ : V := Classical.arbitrary V
    have hdeg_eq : ∀ x : V, G.outDeg x = G.outDeg x₀ := fun x ↦ by
      have hx := congrFun (hpi_deg.trans hpi_unif.symm) x
      have hx0 := congrFun (hpi_deg.trans hpi_unif.symm) x₀
      dsimp only [degProb, unif] at hx hx0; rw [div_eq_iff hm_pos.ne'] at hx hx0
      exact Nat.cast_injective (hx.trans hx0.symm)
    exact ⟨G.outDeg x₀, hpos x₀, fun x ↦ ⟨hdeg_eq x, by rw [← hsym.isEulerian x, hdeg_eq x]⟩⟩
  · rintro ⟨d, hd, hreg⟩ y
    simp_rw [G.rwRate_def, (hreg _).1, ← Finset.sum_div, ← Nat.cast_sum, ← G.inDeg_def,
      (hreg y).2]
    exact div_self (Nat.cast_ne_zero.mpr hd.ne')

private def wfBipartiteTwoThree : DirectedMultigraph (Fin 5) where
  adj x y := if (x.val < 2 ∧ 2 ≤ y.val) ∨ (2 ≤ x.val ∧ y.val < 2) then 1 else 0

/-- Separating non-example: on $K_{2,3}$ on `Fin 5`, $\mathcal{O}_5$ is not a martingale. -/
theorem exists_not_voterGenerator_empOpinionDensity_eq_zero :
    ∃ G : DirectedMultigraph (Fin 5), G.IsLoopless ∧ G.IsSymmetric ∧
      G.IsStronglyConnected ∧ G.HasPosOutDeg ∧
      voterGenerator G empOpinionDensity ≠ 0 := by
  have hstep : ∀ a b : Fin 5, a ≠ b → wfBipartiteTwoThree.adj a b = 0 →
      (0 < wfBipartiteTwoThree.adj a 0 ∧ 0 < wfBipartiteTwoThree.adj 0 b) ∨
        (0 < wfBipartiteTwoThree.adj a 2 ∧ 0 < wfBipartiteTwoThree.adj 2 b) := by decide
  refine ⟨wfBipartiteTwoThree, fun x ↦ by fin_cases x <;> simp [wfBipartiteTwoThree],
    fun x y ↦ by fin_cases x <;> fin_cases y <;> simp [wfBipartiteTwoThree],
    fun x y ↦ ?_, fun x ↦ by fin_cases x <;> decide, fun h0 ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; exact .refl
    · by_cases hadj : 0 < wfBipartiteTwoThree.adj x y
      · exact .single hadj
      · rcases hstep x y hxy (Nat.eq_zero_of_not_pos hadj) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          exact .head h1 (.single h2)
  · have hpos : wfBipartiteTwoThree.HasPosOutDeg := fun x ↦ by fin_cases x <;> decide
    have hcol := (voterGenerator_empOpinionDensity_eq_zero_iff_sum_rwRate hpos).mp h0 0
    have hval : ∑ x : Fin 5, wfBipartiteTwoThree.rwRate x 0 = 3 / 2 := by
      simp_rw [DirectedMultigraph.rwRate_def, Fin.sum_univ_five,
        show wfBipartiteTwoThree.outDeg 0 = 3 by decide,
        show wfBipartiteTwoThree.outDeg 1 = 3 by decide,
        show wfBipartiteTwoThree.outDeg 2 = 2 by decide,
        show wfBipartiteTwoThree.outDeg 3 = 2 by decide,
        show wfBipartiteTwoThree.outDeg 4 = 2 by decide, wfBipartiteTwoThree]
      norm_num
    linarith

/-- The $\pi$-weighted opinion density $M_n(\eta) = \sum_{x \in V} \pi_G(x)\,\eta(x)$. -/
def weightedOpinionDensity [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) : ℝ :=
  ∑ x : V, G.rwStationaryDist x * ProbabilityTheory.occInd (η x)

theorem weightedOpinionDensity_def [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) :
    weightedOpinionDensity G η =
      ∑ x : V, G.rwStationaryDist x * ProbabilityTheory.occInd (η x) := rfl

@[simp] theorem weightedOpinionDensity_allZero [Fintype V] (G : DirectedMultigraph V) :
    weightedOpinionDensity G allZero = 0 := by simp [weightedOpinionDensity_def]

theorem weightedOpinionDensity_allOne [Fintype V] [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) :
    weightedOpinionDensity G allOne = 1 := by
  simp [weightedOpinionDensity_def, (G.isProbDist_rwStationaryDist hconn hpos).sum_eq_one]

theorem weightedOpinionDensity_flipConfig [Fintype V] [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (η : V → Bool) :
    weightedOpinionDensity G (ProbabilityTheory.flipConfig η) = 1 - weightedOpinionDensity G η := by
  rw [weightedOpinionDensity_def, weightedOpinionDensity_def]
  simp_rw [show ∀ x : V, G.rwStationaryDist x *
      ProbabilityTheory.occInd (ProbabilityTheory.flipConfig η x) =
      G.rwStationaryDist x - G.rwStationaryDist x * ProbabilityTheory.occInd (η x) from
      fun x ↦ by rw [ProbabilityTheory.flipConfig_apply]; cases η x <;> simp,
    Finset.sum_sub_distrib, (G.isProbDist_rwStationaryDist hconn hpos).sum_eq_one]

theorem weightedOpinionDensity_mem_Icc [Fintype V] [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (η : V → Bool) :
    weightedOpinionDensity G η ∈ Set.Icc (0 : ℝ) 1 := by
  have hprob := G.isProbDist_rwStationaryDist hconn hpos
  refine ⟨Finset.sum_nonneg fun x _ ↦
    mul_nonneg (hprob.nonneg x) (ProbabilityTheory.occInd_nonneg _), ?_⟩
  calc ∑ x : V, G.rwStationaryDist x * ProbabilityTheory.occInd (η x)
      ≤ ∑ x : V, G.rwStationaryDist x * 1 := Finset.sum_le_sum fun x _ ↦
        mul_le_mul_of_nonneg_left (ProbabilityTheory.occInd_le_one _) (hprob.nonneg x)
    _ = 1 := by simp [hprob.sum_eq_one]

theorem weightedOpinionDensity_eq_zero_iff [Fintype V] [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) {η : V → Bool} :
    weightedOpinionDensity G η = 0 ↔ η = allZero := by
  have hprob := G.isProbDist_rwStationaryDist hconn hpos
  rw [weightedOpinionDensity_def, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
      mul_nonneg (hprob.nonneg x) (ProbabilityTheory.occInd_nonneg (η x))]
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h x _ ↦ by simp [h]⟩
  rcases mul_eq_zero.mp (h x (Finset.mem_univ x)) with hpi | hocc
  · exact absurd hpi (G.rwStationaryDist_pos hconn hpos x).ne'
  · cases hη : η x
    · rfl
    · simp [hη] at hocc

theorem weightedOpinionDensity_eq_one_iff [Fintype V] [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) {η : V → Bool} :
    weightedOpinionDensity G η = 1 ↔ η = allOne := by
  have h : weightedOpinionDensity G η = 1 ↔
      weightedOpinionDensity G (ProbabilityTheory.flipConfig η) = 0 := by
    rw [weightedOpinionDensity_flipConfig hconn hpos]; constructor <;> intro h' <;> linarith
  rw [h, weightedOpinionDensity_eq_zero_iff hconn hpos]
  refine ⟨fun h' ↦ funext fun x ↦ ?_, fun h' ↦ by simp [h']⟩
  have hx := congrFun h' x
  simp only [ProbabilityTheory.flipConfig_apply, allZero_apply, Bool.not_eq_false'] at hx
  exact hx

theorem weightedOpinionDensity_eq_empOpinionDensity_of_isBiRegular [Fintype V] [Nonempty V]
    {G : DirectedMultigraph V} {d : ℕ} (hd : 0 < d) (hconn : G.IsStronglyConnected)
    (hreg : G.IsBiRegular d) :
    weightedOpinionDensity G = empOpinionDensity := by
  have hpos : G.HasPosOutDeg := fun x ↦ by rw [(hreg x).1]; exact hd
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let unif : V → ℝ := fun _ ↦ 1 / (Fintype.card V : ℝ)
  have hpi := (G.eq_rwStationaryDist_of_isStationaryMeasure hconn hpos (show
      ProbabilityTheory.IsStationaryMeasure G.rwStepMatrix unif from by
    ext y; simp only [Matrix.vecMul, dotProduct, DirectedMultigraph.rwStepMatrix_apply]
    have hcol : ∑ x : V, G.rwRate x y = 1 := by
      simp_rw [G.rwRate_def, (hreg _).1, ← Finset.sum_div, ← Nat.cast_sum, ← G.inDeg_def,
        (hreg y).2]
      exact div_self (Nat.cast_ne_zero.mpr hd.ne')
    dsimp only [unif]; rw [← Finset.mul_sum, hcol, mul_one])
    ⟨fun _ ↦ by positivity, by dsimp only [unif]; simp [hcard]⟩).symm
  ext η; rw [weightedOpinionDensity_def, empOpinionDensity_def, hpi]
  dsimp only [unif]; rw [← Finset.mul_sum]; ring

theorem weightedOpinionDensity_voterUpdate_sub [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V) (η : V → Bool) (x y : V) :
    weightedOpinionDensity G (voterUpdate η x y) - weightedOpinionDensity G η =
      G.rwStationaryDist x * (ProbabilityTheory.occInd (η y) - ProbabilityTheory.occInd (η x)) := by
  rw [weightedOpinionDensity_def, weightedOpinionDensity_def, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ x), voterUpdate_same,
    Finset.sum_eq_zero fun z hz ↦ by
      rw [voterUpdate_of_ne η (Finset.ne_of_mem_erase hz), sub_self], add_zero]
  ring

/-- Jump-size bound: single voter updates change $M_n(\eta)$ by at most $\pi_{\max}$. -/
theorem abs_weightedOpinionDensity_voterUpdate_sub_le [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    (η : V → Bool) (x y : V) :
    |weightedOpinionDensity G (voterUpdate η x y) - weightedOpinionDensity G η| ≤
      G.maxStationaryMass := by
  have : Nonempty V := ⟨x⟩
  have hpi_nn := (G.isProbDist_rwStationaryDist hconn hpos).nonneg x
  rw [weightedOpinionDensity_voterUpdate_sub, abs_mul, abs_of_nonneg hpi_nn]
  exact (mul_le_of_le_one_right hpi_nn (by cases η x <;> cases η y <;> norm_num)).trans
    (G.rwStationaryDist_le_maxStationaryMass x)

/-- Universal harmonic drift: $\mathcal{L}_{\mathrm{vm}} M_n = 0$ on every finite directed
multigraph with positive out-degrees. -/
theorem voterGenerator_weightedOpinionDensity [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg) :
    voterGenerator G (weightedOpinionDensity G) = 0 := by
  ext η; rw [Pi.zero_apply, voterGenerator_eq_sum]
  simp_rw [weightedOpinionDensity_voterUpdate_sub]
  simp_rw [show ∀ x y : V, G.rwRate x y *
      (G.rwStationaryDist x * (ProbabilityTheory.occInd (η y) - ProbabilityTheory.occInd (η x))) =
      (G.rwStationaryDist x * G.rwRate x y) * ProbabilityTheory.occInd (η y) -
        G.rwStationaryDist x * G.rwRate x y * ProbabilityTheory.occInd (η x) from fun _ _ ↦ by ring,
    Finset.sum_sub_distrib]
  have h1 : (∑ x : V, ∑ y : V,
        (G.rwStationaryDist x * G.rwRate x y) * ProbabilityTheory.occInd (η y)) =
      ∑ y : V, (∑ x : V, G.rwStationaryDist x * G.rwRate x y) * ProbabilityTheory.occInd (η y) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.sum_mul _ _ _).symm
  have h2 : (∑ x : V, ∑ y : V,
        G.rwStationaryDist x * G.rwRate x y * ProbabilityTheory.occInd (η x)) =
      ∑ x : V, G.rwStationaryDist x * (∑ y : V, G.rwRate x y) * ProbabilityTheory.occInd (η x) :=
    Finset.sum_congr rfl fun x _ ↦ by rw [Finset.mul_sum, Finset.sum_mul]
  have hstat : ∀ y : V, ∑ x : V, G.rwStationaryDist x * G.rwRate x y = G.rwStationaryDist y :=
    fun y ↦ by
      have h := congrFun (G.isStationaryMeasure_rwStationaryDist hpos) y
      simpa [Matrix.vecMul, dotProduct, DirectedMultigraph.rwStepMatrix_apply] using h
  rw [h1, h2]; simp_rw [hstat, G.sum_rwRate_eq_one hpos, mul_one]; exact sub_self _

/-- Semigroup conservation: $(P_t^{\mathrm{vm}} M_n)(\eta) = M_n(\eta)$
for every $t \in \mathbb{R}$. -/
theorem jumpSemigroup_voterRate_weightedOpinionDensity [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg) (t : ℝ) (η : V → Bool) :
    ProbabilityTheory.jumpSemigroup (voterRate G) t (weightedOpinionDensity G) η =
      weightedOpinionDensity G η := by
  have hderiv : ∀ s : ℝ, HasDerivAt
      (fun u ↦ ProbabilityTheory.jumpSemigroup (voterRate G) u (weightedOpinionDensity G) η) 0 s :=
    fun s ↦ by
      have hd := ProbabilityTheory.hasDerivAt_jumpSemigroup (voterRate G)
        (weightedOpinionDensity G) η s
      have hcomm : ProbabilityTheory.jumpGenerator (voterRate G)
          (ProbabilityTheory.jumpSemigroup (voterRate G) s (weightedOpinionDensity G)) =
          ProbabilityTheory.jumpSemigroup (voterRate G) s
            (ProbabilityTheory.jumpGenerator (voterRate G) (weightedOpinionDensity G)) :=
        ProbabilityTheory.jumpGenerator_jumpSemigroup_comm _ _ _
      rw [hcomm, show ProbabilityTheory.jumpGenerator (voterRate G) (weightedOpinionDensity G) =
          voterGenerator G (weightedOpinionDensity G) from rfl,
        voterGenerator_weightedOpinionDensity hpos, map_zero, Pi.zero_apply] at hd
      exact hd
  simpa using is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv) t 0

/-- Stroock–Varadhan martingale bridge: any adapted process solving the voter-model martingale
problem on a domain containing $M_n$ makes $t \mapsto M_n(\eta_t)$ an $\mathcal{F}$-martingale. -/
theorem martingale_weightedOpinionDensity_of_solution [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {𝒟 : Set ((V → Bool) → ℝ)} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → (V → Bool)}
    (hX : ProbabilityTheory.IsMartingaleProblemSolution (voterGenerator G) 𝒟 ℱ X P)
    (hM_mem : weightedOpinionDensity G ∈ 𝒟) (hX_adp : ∀ t : ℝ≥0, Measurable[ℱ t] (X t)) :
    Martingale (fun t ω ↦ weightedOpinionDensity G (X t ω)) ℱ P := by
  have hmeas_M : Measurable (weightedOpinionDensity G) :=
    (ProbabilityTheory.measurableSpace_pi_bool_eq_top (ι := V)).symm ▸
      measurable_of_countable (weightedOpinionDensity G)
  refine hX.martingale_comp_of_eq_zero hM_mem
    (fun t ↦ (hmeas_M.comp (hX_adp t)).stronglyMeasurable) ?_
    (voterGenerator_weightedOpinionDensity hpos)
  refine Integrable.of_bound
    ((hmeas_M.comp ((hX_adp 0).mono (ℱ.le 0) le_rfl)).aestronglyMeasurable)
    (∑ x : V, |G.rwStationaryDist x|) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, weightedOpinionDensity_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (ProbabilityTheory.occInd_nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (ProbabilityTheory.occInd_le_one _)

/-- Asymptotic all-`1` fixation probability: $\lim_{t \to \infty} \mathbf{P}_\eta(\eta_t = \bar{1})
= M_n(\eta)$ on every finite strongly connected network with positive out-degrees. -/
theorem tendsto_jumpSemigroup_voterRate_allOne_ind [Fintype V] [DecidableEq V] [Nonempty V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    (η : V → Bool) :
    Tendsto (fun t : ℝ ↦ ProbabilityTheory.jumpSemigroup (voterRate G) t
        (fun ξ ↦ if ξ = allOne then (1 : ℝ) else 0) η)
      atTop (𝓝 (weightedOpinionDensity G η)) := by
  let g : (V → Bool) → ℝ := fun ξ ↦ weightedOpinionDensity G ξ - if ξ = allOne then 1 else 0
  have hg0 : g allZero = 0 := by simp [g, allZero_ne_allOne]
  have hg1 : g allOne = 0 := by simp [g, weightedOpinionDensity_allOne hconn hpos]
  have hbound : ∀ t ≥ (0 : ℝ),
      |weightedOpinionDensity G η - ProbabilityTheory.jumpSemigroup (voterRate G) t
        (fun ξ ↦ if ξ = allOne then (1 : ℝ) else 0) η| ≤
        ‖g‖ * consensusSurvivalFrom G η t := fun t ht ↦ by
    rw [show weightedOpinionDensity G η - ProbabilityTheory.jumpSemigroup (voterRate G) t
        (fun ξ ↦ if ξ = allOne then (1 : ℝ) else 0) η =
        ProbabilityTheory.jumpSemigroup (voterRate G) t g η by
      rw [show g = weightedOpinionDensity G - fun ξ ↦ if ξ = allOne then (1 : ℝ) else 0 from rfl,
        map_sub, Pi.sub_apply, jumpSemigroup_voterRate_weightedOpinionDensity hpos t η]]
    exact abs_jumpSemigroup_voterRate_le_norm_mul_consensusSurvivalFrom G hg0 hg1 η ht
  obtain ⟨C, _, c, hc, hexp⟩ := exists_consensusSurvivalFrom_le_exp hconn hpos
  have hzero : Tendsto (fun t : ℝ ↦ ‖g‖ * (C * Real.exp (-c * t))) atTop (𝓝 0) := by
    have hce : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.atTop_mul_const hc tendsto_id))).congr fun _ ↦ by dsimp; ring_nf
    simpa [mul_zero] using (hce.const_mul C).const_mul ‖g‖
  have hdiff : Tendsto (fun t : ℝ ↦ ProbabilityTheory.jumpSemigroup (voterRate G) t
      (fun ξ ↦ if ξ = allOne then (1 : ℝ) else 0) η - weightedOpinionDensity G η)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hzero
    filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact (hbound t ht).trans (mul_le_mul_of_nonneg_left (hexp t ht η) (norm_nonneg g))
  simpa using hdiff.add_const (weightedOpinionDensity G η)

/-- Asymptotic all-`0` fixation probability: $\lim_{t \to \infty} \mathbf{P}_\eta(\eta_t = \bar{0})
= 1 - M_n(\eta)$ on every finite strongly connected network with positive out-degrees. -/
theorem tendsto_jumpSemigroup_voterRate_allZero_ind [Fintype V] [DecidableEq V] [Nonempty V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    (η : V → Bool) :
    Tendsto (fun t : ℝ ↦ ProbabilityTheory.jumpSemigroup (voterRate G) t
        (fun ξ ↦ if ξ = allZero then (1 : ℝ) else 0) η)
      atTop (𝓝 (1 - weightedOpinionDensity G η)) := by
  have hflip :=
    tendsto_jumpSemigroup_voterRate_allOne_ind hconn hpos (ProbabilityTheory.flipConfig η)
  rw [weightedOpinionDensity_flipConfig hconn hpos η] at hflip
  refine hflip.congr fun t ↦ ?_
  have hpt : (fun ξ : V → Bool ↦ if ProbabilityTheory.flipConfig ξ = allOne then (1 : ℝ) else 0) =
      fun ξ : V → Bool ↦ if ξ = allZero then (1 : ℝ) else 0 := funext fun ξ ↦ by simp
  rw [← jumpSemigroup_voterRate_comp_flipConfig G t _ η]
  exact congrArg (fun f ↦ ProbabilityTheory.jumpSemigroup (voterRate G) t f η) hpt

theorem integral_bernoulliHomMeasure_weightedOpinionDensity [Fintype V] [Nonempty V]
    {G : DirectedMultigraph V} (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    (u : unitInterval) :
    ∫ η : V → Bool, weightedOpinionDensity G η ∂(ProbabilityTheory.bernoulliHomMeasure V u) =
      (u : ℝ) := by
  simp_rw [weightedOpinionDensity_def]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_const_mul, integral_bernoulliHomMeasure_occInd, ← Finset.sum_mul,
    (G.isProbDist_rwStationaryDist hconn hpos).sum_eq_one, one_mul]

theorem integral_bernoulliHomMeasure_weightedOpinionDensity_mul_one_sub
    [Fintype V] [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (u : unitInterval) :
    ∫ η : V → Bool, weightedOpinionDensity G η * (1 - weightedOpinionDensity G η)
      ∂(ProbabilityTheory.bernoulliHomMeasure V u) =
      (1 - G.diagStationaryMass) * (u : ℝ) * (1 - (u : ℝ)) := by
  classical
  have hprob := G.isProbDist_rwStationaryDist hconn hpos
  have hsq_eq : ∀ η : V → Bool, weightedOpinionDensity G η ^ 2 =
      ∑ x : V, ∑ y : V, G.rwStationaryDist x * G.rwStationaryDist y *
        (ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y)) := fun η ↦ by
    rw [weightedOpinionDensity_def, sq, Fintype.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hsq_int : ∫ η : V → Bool, weightedOpinionDensity G η ^ 2
      ∂(ProbabilityTheory.bernoulliHomMeasure V u) =
      G.diagStationaryMass * (u : ℝ) + (1 - G.diagStationaryMass) * (u : ℝ) ^ 2 := by
    simp_rw [hsq_eq]; rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
    have hrow : ∀ x : V, (∫ η : V → Bool, ∑ y : V, G.rwStationaryDist x * G.rwStationaryDist y *
          (ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y))
          ∂(ProbabilityTheory.bernoulliHomMeasure V u)) = G.rwStationaryDist x ^ 2 * (u : ℝ) +
          G.rwStationaryDist x * (1 - G.rwStationaryDist x) * (u : ℝ) ^ 2 := fun x ↦ by
      rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
      have hterm : ∀ y : V, (∫ η : V → Bool, G.rwStationaryDist x * G.rwStationaryDist y *
            (ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y))
            ∂(ProbabilityTheory.bernoulliHomMeasure V u)) = if y = x then
            G.rwStationaryDist x ^ 2 * (u : ℝ) else
            G.rwStationaryDist x * G.rwStationaryDist y * (u : ℝ) ^ 2 := fun y ↦ by
        rw [integral_const_mul]
        by_cases hyx : y = x
        · subst hyx
          simp_rw [show ∀ η : V → Bool, ProbabilityTheory.occInd (η y) *
              ProbabilityTheory.occInd (η y) = ProbabilityTheory.occInd (η y) from
              fun η ↦ by cases η y <;> simp, integral_bernoulliHomMeasure_occInd]
          simp [sq]
        · rw [integral_bernoulliHomMeasure_occInd_mul u (Ne.symm hyx),
            ite_eq_right_iff.mpr fun h ↦ absurd h hyx]
      have hterm' : ∀ y : V, (∫ η : V → Bool, G.rwStationaryDist x * G.rwStationaryDist y *
            (ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y))
            ∂(ProbabilityTheory.bernoulliHomMeasure V u)) =
          G.rwStationaryDist x * G.rwStationaryDist y * (u : ℝ) ^ 2 +
            if y = x then G.rwStationaryDist x ^ 2 * ((u : ℝ) - (u : ℝ) ^ 2) else 0 := fun y ↦ by
        rw [hterm y]; split_ifs with h
        · subst h; ring
        · ring
      simp_rw [hterm', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]
      rw [ite_true, show ∑ y : V, G.rwStationaryDist x * G.rwStationaryDist y * (u : ℝ) ^ 2 =
        G.rwStationaryDist x * (∑ y : V, G.rwStationaryDist y) * (u : ℝ) ^ 2 by
        rw [Finset.mul_sum, Finset.sum_mul],
        hprob.sum_eq_one]
      ring
    simp_rw [hrow, Finset.sum_add_distrib, ← Finset.sum_mul, G.diagStationaryMass_def,
      show ∀ x : V, G.rwStationaryDist x * (1 - G.rwStationaryDist x) =
        G.rwStationaryDist x - G.rwStationaryDist x ^ 2 from fun _ ↦ by ring,
      Finset.sum_sub_distrib, hprob.sum_eq_one]
  have hprod : (fun η : V → Bool ↦ weightedOpinionDensity G η * (1 - weightedOpinionDensity G η)) =
      fun η : V → Bool ↦ weightedOpinionDensity G η - weightedOpinionDensity G η ^ 2 :=
    funext fun η ↦ by ring
  rw [hprod, integral_sub (f := weightedOpinionDensity G)
      (g := fun η ↦ weightedOpinionDensity G η ^ 2) Integrable.of_finite Integrable.of_finite,
    integral_bernoulliHomMeasure_weightedOpinionDensity hconn hpos u, hsq_int]; ring

end OpinionDensities

/-! ### Section 2: Predictable Quadratic Variation Rate, Discordant Edges, and Complete Graphs -/

section PredictableQuadraticVariation

variable {V : Type*}

/-- Number of outgoing discordant edges $\vec{D}_x(\eta)$ from vertex $x$. -/
def outDiscordantEdges [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) (x : V) : ℕ :=
  ∑ y : V, if η x ≠ η y then G.adj x y else 0

theorem outDiscordantEdges_def [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) (x : V) :
    outDiscordantEdges G η x = ∑ y : V, if η x ≠ η y then G.adj x y else 0 := rfl

@[simp] theorem outDiscordantEdges_allZero [Fintype V] (G : DirectedMultigraph V) (x : V) :
    outDiscordantEdges G allZero x = 0 := by simp [outDiscordantEdges_def]

@[simp] theorem outDiscordantEdges_allOne [Fintype V] (G : DirectedMultigraph V) (x : V) :
    outDiscordantEdges G allOne x = 0 := by simp [outDiscordantEdges_def]

@[simp] theorem outDiscordantEdges_flipConfig [Fintype V] (G : DirectedMultigraph V)
    (η : V → Bool) (x : V) :
    outDiscordantEdges G (ProbabilityTheory.flipConfig η) x = outDiscordantEdges G η x := by
  simp [outDiscordantEdges_def, ProbabilityTheory.flipConfig_apply]

theorem outDiscordantEdges_le_outDeg [Fintype V] (G : DirectedMultigraph V) (η : V → Bool)
    (x : V) : outDiscordantEdges G η x ≤ G.outDeg x := by
  rw [outDiscordantEdges_def, G.outDeg_def]
  exact Finset.sum_le_sum fun y _ ↦ by split_ifs <;> omega

theorem outDiscordantEdges_div_outDeg_mem_Icc [Fintype V] (G : DirectedMultigraph V)
    (η : V → Bool) (x : V) :
    (outDiscordantEdges G η x : ℝ) / (G.outDeg x : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hx : 0 < G.outDeg x
  · have hpos : (0 : ℝ) < (G.outDeg x : ℝ) := Nat.cast_pos.mpr hx
    exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le,
      (div_le_one hpos).mpr (Nat.cast_le.mpr (outDiscordantEdges_le_outDeg G η x))⟩
  · simp [Nat.eq_zero_of_not_pos hx]

private theorem occInd_add_sub_two_mul (a b : Bool) :
    ProbabilityTheory.occInd a + ProbabilityTheory.occInd b -
        2 * ProbabilityTheory.occInd a * ProbabilityTheory.occInd b =
      (ProbabilityTheory.occInd b - ProbabilityTheory.occInd a) ^ 2 := by
  cases a <;> cases b <;> norm_num

private theorem occInd_sq_diff_eq_ite (a b : Bool) :
    (ProbabilityTheory.occInd b - ProbabilityTheory.occInd a) ^ 2 =
      if a ≠ b then (1 : ℝ) else 0 := by cases a <;> cases b <;> simp

/-- Exact diagonal carré du champ formula for any finite-state continuous-time jump generator:
$2\,\Gamma_{L_q}(f, f)(s) = \sum_{s' \in S} q(s, s')\,(f(s') - f(s))^2$. -/
theorem bilinearCarreDuChamp_jumpGenerator {S : Type*} [Fintype S] (q : S → S → ℝ)
    (f : S → ℝ) (s : S) :
    2 * ProbabilityTheory.bilinearCarreDuChamp (ProbabilityTheory.jumpGenerator q) f f s =
      ∑ s' : S, q s s' * (f s' - f s) ^ 2 := by
  rw [ProbabilityTheory.bilinearCarreDuChamp_self_eq,
    ProbabilityTheory.jumpGenerator_apply, ProbabilityTheory.jumpGenerator_apply]
  simp only [Pi.pow_apply]
  have h2 : 2 * ((1 / 2 : ℝ) * (∑ s' : S, q s s' * (f s' ^ 2 - f s ^ 2) -
      2 * f s * ∑ s' : S, q s s' * (f s' - f s))) =
      (∑ s' : S, q s s' * (f s' ^ 2 - f s ^ 2)) -
        2 * f s * ∑ s' : S, q s s' * (f s' - f s) := by ring
  rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Predictable quadratic variation rate $\frac{\mathrm{d}}{\mathrm{d}t}\langle M_n \rangle_t$ at
configuration $\eta$:
$\sum_{x, y \in V} \pi_G(x)^2 q(x, y)(\eta(x) + \eta(y) - 2\eta(x)\eta(y))$. -/
def pqvRate [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) : ℝ :=
  ∑ x : V, ∑ y : V, G.rwStationaryDist x ^ 2 * G.rwRate x y *
    (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y) -
      2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y))

theorem pqvRate_def [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) :
    pqvRate G η = ∑ x : V, ∑ y : V, G.rwStationaryDist x ^ 2 * G.rwRate x y *
      (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y) -
        2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y)) := rfl

theorem pqvRate_nonneg [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) : 0 ≤ pqvRate G η := by
  rw [pqvRate_def]; refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
  rw [occInd_add_sub_two_mul]
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (G.rwRate_nonneg x y)) (sq_nonneg _)

@[simp] theorem pqvRate_allZero [Fintype V] (G : DirectedMultigraph V) :
    pqvRate G allZero = 0 := by simp [pqvRate_def]

@[simp] theorem pqvRate_allOne [Fintype V] (G : DirectedMultigraph V) :
    pqvRate G allOne = 0 := by simp [pqvRate_def]; norm_num

@[simp] theorem pqvRate_flipConfig [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) :
    pqvRate G (ProbabilityTheory.flipConfig η) = pqvRate G η := by
  simp_rw [pqvRate_def, occInd_add_sub_two_mul, occInd_sq_diff_eq_ite,
    ProbabilityTheory.flipConfig_apply, ne_eq, Bool.not_inj_iff]

/-- Exact carré du champ identification:
$2\,\Gamma_{\mathcal{L}_{\mathrm{vm}}}(M_n, M_n)(\eta) = \mathrm{pqvRate}_G(\eta)$. -/
theorem pqvRate_eq_two_mul_bilinearCarreDuChamp [Fintype V] [DecidableEq V]
    (G : DirectedMultigraph V) (η : V → Bool) :
    2 * ProbabilityTheory.bilinearCarreDuChamp (voterGenerator G)
        (weightedOpinionDensity G) (weightedOpinionDensity G) η = pqvRate G η := by
  rw [show voterGenerator G = ProbabilityTheory.jumpGenerator (voterRate G) from rfl,
    bilinearCarreDuChamp_jumpGenerator, pqvRate_def]
  have hsum : ∀ f : (V → Bool) → ℝ,
      (∑ ξ : V → Bool, voterRate G η ξ * (f ξ - f η) ^ 2) =
        ∑ x : V, ∑ y : V, G.rwRate x y * (f (voterUpdate η x y) - f η) ^ 2 := fun f ↦ by
    simp_rw [voterRate_def]
    have hpt : ∀ ξ : V → Bool,
        (∑ x : V, ∑ y : V, if voterUpdate η x y = ξ then G.rwRate x y else 0) * (f ξ - f η) ^ 2 =
          ∑ x : V, ∑ y : V, if voterUpdate η x y = ξ then
            G.rwRate x y * (f (voterUpdate η x y) - f η) ^ 2 else 0 := fun ξ ↦ by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs with h
      · rw [h]
      · simp
    simp_rw [hpt]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ by simp
  rw [hsum (weightedOpinionDensity G)]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [weightedOpinionDensity_voterUpdate_sub, mul_pow, ← occInd_add_sub_two_mul (η x) (η y)]; ring

theorem dynkinProcess_weightedOpinionDensity_sq [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg)
    {Ω : Type*} (X : ℝ≥0 → Ω → (V → Bool)) (t : ℝ≥0) (ω : Ω) :
    ProbabilityTheory.dynkinProcess (voterGenerator G) X (weightedOpinionDensity G ^ 2) t ω =
      weightedOpinionDensity G (X t ω) ^ 2 - weightedOpinionDensity G (X 0 ω) ^ 2 -
        ∫ s in (0 : ℝ)..(t : ℝ), pqvRate G (X s.toNNReal ω) := by
  rw [ProbabilityTheory.dynkinProcess_sq_eq_of_eq_zero X
    (voterGenerator_weightedOpinionDensity hpos), ← intervalIntegral.integral_const_mul]
  exact congrArg _ (intervalIntegral.integral_congr fun s _ ↦
    pqvRate_eq_two_mul_bilinearCarreDuChamp G (X s.toNNReal ω))

/-- Quadratic compensator martingale: $M_n(X_t)^2 - M_n(X_0)^2 - \int_0^t \mathrm{pqvRate}_G(X_s)
\,\mathrm{d}s$ is a martingale for any solution `X` of the voter-model martingale problem. -/
theorem martingale_weightedOpinionDensity_sq_sub_pqvRate_of_solution [Fintype V] [DecidableEq V]
    {G : DirectedMultigraph V} (hpos : G.HasPosOutDeg)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {𝒟 : Set ((V → Bool) → ℝ)} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → (V → Bool)}
    (hX : ProbabilityTheory.IsMartingaleProblemSolution (voterGenerator G) 𝒟 ℱ X P)
    (hM2_mem : weightedOpinionDensity G ^ 2 ∈ 𝒟) :
    Martingale (fun t ω ↦ weightedOpinionDensity G (X t ω) ^ 2 -
      weightedOpinionDensity G (X 0 ω) ^ 2 -
      ∫ s in (0 : ℝ)..(t : ℝ), pqvRate G (X s.toNNReal ω)) ℱ P := by
  rw [show (fun t ω ↦ weightedOpinionDensity G (X t ω) ^ 2 -
      weightedOpinionDensity G (X 0 ω) ^ 2 -
      ∫ s in (0 : ℝ)..(t : ℝ), pqvRate G (X s.toNNReal ω)) =
    ProbabilityTheory.dynkinProcess (voterGenerator G) X (weightedOpinionDensity G ^ 2) from
    funext₂ fun t ω ↦ (dynkinProcess_weightedOpinionDensity_sq hpos X t ω).symm]
  exact hX.martingale_dynkinProcess_sq hM2_mem

/-- First line of Equation (5.4): off-diagonal sum representation of `pqvRate`. -/
theorem pqvRate_eq_sum_erase [Fintype V] [DecidableEq V] (G : DirectedMultigraph V)
    (η : V → Bool) :
    pqvRate G η = ∑ x : V, ∑ y ∈ Finset.univ.erase x,
      G.rwStationaryDist x ^ 2 * G.rwRate x y *
        (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y) -
          2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y)) := by
  rw [pqvRate_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hdiag : G.rwStationaryDist x ^ 2 * G.rwRate x x *
      (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η x) -
        2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η x)) = 0 := by
    rw [occInd_add_sub_two_mul, sub_self]; simp
  rw [hdiag, zero_add]

/-- Second line of Equation (5.4): discordant-edge representation
$\mathrm{pqvRate}_G(\eta) = \sum_{x \in V} \pi_G(x)^2 \frac{\vec{D}_x(\eta)}{d_x^+}$. -/
theorem pqvRate_eq_sum_discordant [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) :
    pqvRate G η = ∑ x : V, G.rwStationaryDist x ^ 2 *
      ((outDiscordantEdges G η x : ℝ) / (G.outDeg x : ℝ)) := by
  classical
  rw [pqvRate_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [outDiscordantEdges_def, Nat.cast_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [occInd_add_sub_two_mul, occInd_sq_diff_eq_ite, G.rwRate_def]
  by_cases hne : η x ≠ η y <;> simp [hne]

/-- Normalized weighted discordances $\sum_{x \in V} \frac{\pi_G(x)^2}{\pi_\Delta}
\frac{\vec{D}_x(\eta)}{d_x^+}$. -/
def normWeightedDiscordance [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) : ℝ :=
  ∑ x : V, (G.rwStationaryDist x ^ 2 / G.diagStationaryMass) *
    ((outDiscordantEdges G η x : ℝ) / (G.outDeg x : ℝ))

theorem normWeightedDiscordance_def [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) :
    normWeightedDiscordance G η = ∑ x : V, (G.rwStationaryDist x ^ 2 / G.diagStationaryMass) *
      ((outDiscordantEdges G η x : ℝ) / (G.outDeg x : ℝ)) := rfl

theorem normWeightedDiscordance_nonneg [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) :
    0 ≤ normWeightedDiscordance G η :=
  Finset.sum_nonneg fun x _ ↦ mul_nonneg (div_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (outDiscordantEdges_div_outDeg_mem_Icc G η x).1

theorem normWeightedDiscordance_le_one [Fintype V] (G : DirectedMultigraph V) (η : V → Bool) :
    normWeightedDiscordance G η ≤ 1 := by
  by_cases hdiag : G.diagStationaryMass = 0
  · simp [normWeightedDiscordance_def, hdiag]
  · have hdiag_pos : 0 < G.diagStationaryMass :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Ne.symm hdiag)
    calc normWeightedDiscordance G η
        ≤ ∑ x : V, (G.rwStationaryDist x ^ 2 / G.diagStationaryMass) * 1 :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (outDiscordantEdges_div_outDeg_mem_Icc G η x).2
            (div_nonneg (sq_nonneg _) hdiag_pos.le)
      _ = 1 := by
          simp_rw [mul_one, ← Finset.sum_div, ← G.diagStationaryMass_def]
          exact div_self hdiag_pos.ne'

theorem pqvRate_eq_diagStationaryMass_mul [Fintype V] [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg) (η : V → Bool) :
    pqvRate G η = G.diagStationaryMass * normWeightedDiscordance G η := by
  have hdiag_ne := (G.diagStationaryMass_pos (G.isProbDist_rwStationaryDist hconn hpos)).ne'
  rw [pqvRate_eq_sum_discordant, normWeightedDiscordance_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ by field_simp [hdiag_ne]

/-- Exact time-change integral identity (first line of Equation (5.6)):
$m_\pi \pi_\Delta \int_0^t \mathrm{normWeightedDiscordance}(\eta_{s m_\pi})\,\mathrm{d}s =
\int_0^{t m_\pi} \mathrm{pqvRate}_G(\eta_r)\,\mathrm{d}r$. -/
theorem integral_pqvRate_timeRescale [Fintype V] [Nonempty V] {G : DirectedMultigraph V}
    (hconn : G.IsStronglyConnected) (hpos : G.HasPosOutDeg)
    {mPi : ℝ} (hmPi : 0 < mPi) (η : ℝ → V → Bool) (t : ℝ) :
    mPi * G.diagStationaryMass *
        ∫ s in (0 : ℝ)..t, normWeightedDiscordance G (η (s * mPi)) =
      ∫ r in (0 : ℝ)..(t * mPi), pqvRate G (η r) := by
  have hsub := intervalIntegral.integral_comp_mul_right
    (fun r ↦ normWeightedDiscordance G (η r)) hmPi.ne' (a := (0 : ℝ)) (b := t)
  simp only [zero_mul, smul_eq_mul] at hsub
  have heq : mPi * G.diagStationaryMass *
        ∫ s in (0 : ℝ)..t, normWeightedDiscordance G (η (s * mPi)) =
      G.diagStationaryMass * ∫ r in (0 : ℝ)..(t * mPi), normWeightedDiscordance G (η r) := by
    rw [hsub]; field_simp [hmPi.ne']
  rw [heq, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ ↦
    (pqvRate_eq_diagStationaryMass_mul hconn hpos (η r)).symm

/-- Exact Bernoulli product-measure expectation of `pqvRate`:
$\mathbf{E}_{\mathrm{Bern}(u)^{\otimes V}}[\mathrm{pqvRate}_G] = 2\,\pi_\Delta\,u\,(1 - u)$ for
every loopless finite network with positive out-degrees. -/
theorem integral_bernoulliHomMeasure_pqvRate [Fintype V] {G : DirectedMultigraph V}
    (hloop : G.IsLoopless) (hpos : G.HasPosOutDeg) (u : unitInterval) :
    ∫ η : V → Bool, pqvRate G η ∂(ProbabilityTheory.bernoulliHomMeasure V u) =
      2 * G.diagStationaryMass * (u : ℝ) * (1 - (u : ℝ)) := by
  classical
  simp_rw [pqvRate_eq_sum_erase]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite]
  have hrow : ∀ x : V,
      (∫ η : V → Bool, ∑ y ∈ Finset.univ.erase x, G.rwStationaryDist x ^ 2 * G.rwRate x y *
          (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y) -
            2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y))
          ∂(ProbabilityTheory.bernoulliHomMeasure V u)) =
        2 * G.rwStationaryDist x ^ 2 * (u : ℝ) * (1 - (u : ℝ)) := fun x ↦ by
    rw [integral_finsetSum (Finset.univ.erase x) fun _ _ ↦ Integrable.of_finite]
    have hterm : ∀ y ∈ Finset.univ.erase x,
        (∫ η : V → Bool, G.rwStationaryDist x ^ 2 * G.rwRate x y *
            (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y) -
              2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y))
            ∂(ProbabilityTheory.bernoulliHomMeasure V u)) =
          G.rwStationaryDist x ^ 2 * G.rwRate x y * (2 * (u : ℝ) * (1 - (u : ℝ))) := fun y hy ↦ by
      have hyx : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      rw [integral_const_mul]; congr 1
      have hsub :
          ∫ η : V → Bool,
            ((ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y)) -
              2 * (ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y)))
            ∂(ProbabilityTheory.bernoulliHomMeasure V u) = 2 * (u : ℝ) * (1 - (u : ℝ)) := by
        rw [integral_sub
            (f := fun η : V → Bool ↦
              ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y))
            (g := fun η : V → Bool ↦
              2 * (ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y)))
            (Integrable.of_finite.add Integrable.of_finite) (Integrable.of_finite.const_mul _),
          integral_add (f := fun η : V → Bool ↦ ProbabilityTheory.occInd (η x))
            (g := fun η : V → Bool ↦ ProbabilityTheory.occInd (η y))
            Integrable.of_finite Integrable.of_finite, integral_const_mul,
          integral_bernoulliHomMeasure_occInd u x, integral_bernoulliHomMeasure_occInd u y,
          integral_bernoulliHomMeasure_occInd_mul u hyx]
        ring
      simpa only [mul_assoc] using hsub
    rw [Finset.sum_congr rfl hterm]
    have hsum1 : ∑ y ∈ Finset.univ.erase x, G.rwRate x y = 1 := by
      have h := G.sum_rwRate_eq_one hpos x
      have hxx : G.rwRate x x = 0 := by rw [G.rwRate_def, hloop x]; simp
      rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hxx, zero_add] at h
    rw [show ∑ y ∈ Finset.univ.erase x,
          G.rwStationaryDist x ^ 2 * G.rwRate x y * (2 * (u : ℝ) * (1 - (u : ℝ))) =
        G.rwStationaryDist x ^ 2 * (∑ y ∈ Finset.univ.erase x, G.rwRate x y) *
          (2 * (u : ℝ) * (1 - (u : ℝ))) by rw [Finset.mul_sum, Finset.sum_mul],
      hsum1]
    ring
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x]
  rw [show ∑ x : V, 2 * G.rwStationaryDist x ^ 2 * (u : ℝ) * (1 - (u : ℝ)) =
      2 * (∑ x : V, G.rwStationaryDist x ^ 2) * (u : ℝ) * (1 - (u : ℝ)) by
    rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul], ← G.diagStationaryMass_def]

/-- Exact complete-graph PQV rate on any loopless complete digraph with $n = |V| \ge 2$:
$\mathrm{pqvRate}_G(\eta) = \frac{2}{n - 1}\,\mathcal{O}_n(\eta)\,(1 - \mathcal{O}_n(\eta))$. -/
theorem pqvRate_complete_eq [Fintype V] [DecidableEq V] {G : DirectedMultigraph V}
    (hadj : ∀ x y : V, G.adj x y = if x ≠ y then 1 else 0) (hn : 2 ≤ Fintype.card V)
    (η : V → Bool) :
    pqvRate G η =
      (2 / ((Fintype.card V : ℝ) - 1)) * empOpinionDensity η * (1 - empOpinionDensity η) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have hreg : G.IsBiRegular (Fintype.card V - 1) := fun x ↦ by
    constructor
    · rw [G.outDeg_def]; simp_rw [hadj, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      have hc : ∀ y ∈ Finset.univ.erase x, (if x ≠ y then 1 else 0) = 1 := fun y hy ↦ by
        simp [(Finset.ne_of_mem_erase hy).symm]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), zero_add, Finset.sum_congr rfl hc,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        smul_eq_mul, mul_one]
    · rw [G.inDeg_def]; simp_rw [hadj, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      have hc : ∀ y ∈ Finset.univ.erase x, (if y ≠ x then 1 else 0) = 1 := fun y hy ↦ by
        simp [Finset.ne_of_mem_erase hy]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), zero_add, Finset.sum_congr rfl hc,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        smul_eq_mul, mul_one]
  have hd_pos : 0 < Fintype.card V - 1 := by omega
  have hpos : G.HasPosOutDeg := fun x ↦ by rw [(hreg x).1]; exact hd_pos
  have hconn : G.IsStronglyConnected := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy; exact .refl
    · exact .single (by simp [hadj x y, hxy])
  have hpi : ∀ x : V, G.rwStationaryDist x = 1 / (Fintype.card V : ℝ) := fun x ↦ by
    have hprob : ProbabilityTheory.IsProbDist (fun _ : V ↦ 1 / (Fintype.card V : ℝ)) :=
      ⟨fun _ ↦ by positivity, by simp [hcard_pos.ne']⟩
    have hstat : ProbabilityTheory.IsStationaryMeasure G.rwStepMatrix
        (fun _ : V ↦ 1 / (Fintype.card V : ℝ)) := by
      ext y; simp only [Matrix.vecMul, dotProduct, DirectedMultigraph.rwStepMatrix_apply]
      have hcol : ∑ i : V, G.rwRate i y = 1 := by
        simp_rw [G.rwRate_def, (hreg _).1, ← Finset.sum_div, ← Nat.cast_sum, ← G.inDeg_def,
          (hreg y).2]
        exact div_self (Nat.cast_ne_zero.mpr hd_pos.ne')
      rw [← Finset.mul_sum, hcol, mul_one]
    exact congrFun (G.eq_rwStationaryDist_of_isStationaryMeasure hconn hpos hstat hprob).symm x
  have hrate : ∀ x y : V, x ≠ y → G.rwRate x y = 1 / ((Fintype.card V : ℝ) - 1) := fun x y hxy ↦ by
    rw [G.rwRate_def, hadj x y, (hreg x).1, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
      Nat.cast_one]; simp [hxy]
  rw [pqvRate_eq_sum_erase]
  have hinner : ∀ x : V,
      (∑ y ∈ Finset.univ.erase x, G.rwStationaryDist x ^ 2 * G.rwRate x y *
          (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y) -
            2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y))) =
        ∑ y : V, (1 / ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1))) *
          (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y) -
            2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y)) := fun x ↦ by
    have hdiag : (1 / ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1))) *
        (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η x) -
          2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η x)) = 0 := by
      rw [occInd_add_sub_two_mul, sub_self]; simp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), hdiag, zero_add]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [hpi x, hrate x y (Finset.ne_of_mem_erase hy).symm]
    field_simp [hcard_pos.ne', hn1]
  simp_rw [hinner]
  let S : ℝ := ∑ x : V, ProbabilityTheory.occInd (η x)
  have hsum : (∑ x : V, ∑ y : V, (1 / ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1))) *
      (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y) -
        2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y))) =
      (1 / ((Fintype.card V : ℝ) ^ 2 * ((Fintype.card V : ℝ) - 1))) *
        (2 * (Fintype.card V : ℝ) * S - 2 * S ^ 2) := by
    simp_rw [← Finset.mul_sum]; congr 1
    have h1 : ∑ x : V, ∑ y : V, (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y)) =
        2 * (Fintype.card V : ℝ) * S := by
      have ha : ∀ x : V,
          ∑ y : V, (ProbabilityTheory.occInd (η x) + ProbabilityTheory.occInd (η y)) =
            (Fintype.card V : ℝ) * ProbabilityTheory.occInd (η x) + S := fun x ↦ by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp_rw [ha]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      change (Fintype.card V : ℝ) * S + (Fintype.card V : ℝ) * S = _; ring
    have h2 : ∑ x : V, ∑ y : V,
        (2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y)) = 2 * S ^ 2 := by
      rw [show (∑ x : V, ∑ y : V,
          (2 * ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y))) =
          2 * ∑ x : V, ∑ y : V, ProbabilityTheory.occInd (η x) * ProbabilityTheory.occInd (η y) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring]
      rw [← Fintype.sum_mul_sum, ← sq]
    simp_rw [Finset.sum_sub_distrib]; rw [h1, h2]
  rw [hsum, empOpinionDensity_def]
  change _ = (2 / ((Fintype.card V : ℝ) - 1)) * (S / (Fintype.card V : ℝ)) *
    (1 - S / (Fintype.card V : ℝ))
  field_simp [hcard_pos.ne', hn1]

/-- Time-rescaled complete-graph PQV rate under the $m_\pi(K_n) \sim n / 2$ time speedup:
$\frac{|V|}{2}\,\mathrm{pqvRate}_G(\eta) = \frac{|V|}{|V| - 1}\,\mathcal{O}_n(\eta)
(1 - \mathcal{O}_n(\eta))$ (whereas speeding up by $|V| \sim 2 m_\pi$ yields twice this rate). -/
theorem pqvRate_rescaled_complete_eq [Fintype V] [DecidableEq V] {G : DirectedMultigraph V}
    (hadj : ∀ x y : V, G.adj x y = if x ≠ y then 1 else 0) (hn : 2 ≤ Fintype.card V)
    (η : V → Bool) :
    ((Fintype.card V : ℝ) / 2) * pqvRate G η =
      ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) *
        empOpinionDensity η * (1 - empOpinionDensity η) := by
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn
  have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  rw [pqvRate_complete_eq hadj hn η]; field_simp [hn1]

/-- Erratum witness on $K_3$: for any complete loopless graph on `Fin 3` and $\eta = (1, 0, 0)$
($\mathcal{O}_3 = 1/3$), the unrescaled PQV rate is $2/9$, the $3/2$-rescaled rate is
$\frac{3}{3 - 1}\mathcal{O}_3(1 - \mathcal{O}_3) = 1/3$, and the $3$-rescaled rate is
$2/3 \ne 1/3$. -/
theorem pqvRate_complete_three_ne_printed {G : DirectedMultigraph (Fin 3)}
    (hadj : ∀ x y : Fin 3, G.adj x y = if x ≠ y then 1 else 0) :
    let η : Fin 3 → Bool := ![true, false, false]
    pqvRate G η = 2 / 9 ∧
      ((3 : ℝ) / 2) * pqvRate G η =
        ((3 : ℝ) / (3 - 1)) * empOpinionDensity η * (1 - empOpinionDensity η) ∧
      ((3 : ℝ) / (3 - 1)) * empOpinionDensity η * (1 - empOpinionDensity η) = 1 / 3 ∧
      (3 : ℝ) * pqvRate G η = 2 / 3 ∧
      pqvRate G η ≠ ((3 : ℝ) / (3 - 1)) * empOpinionDensity η * (1 - empOpinionDensity η) := by
  intro η
  have hemp : empOpinionDensity η = 1 / 3 := by
    rw [empOpinionDensity_def, Fintype.card_fin, Fin.sum_univ_three]; norm_num [η]
  have hpqv := pqvRate_complete_eq hadj (by simp) η
  rw [Fintype.card_fin, hemp] at hpqv
  norm_num [hpqv, hemp]

end PredictableQuadraticVariation

end Papers.arxiv_2506_12169

end
