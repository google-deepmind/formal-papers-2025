module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Saha, Dhruv Vansraj Rathore,
   Utpal Garain, "Cyclic Counterfactuals under Shift-Scale Interventions", arXiv:2510.25005
   (v2), https://arxiv.org/abs/2510.25005v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25005.ShiftScale
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Contraction Theorems for Cyclic SCMs and Shift-Scale Interventions

This module formalizes the contraction theory of Saha, Rathore, and Garain, "Cyclic
Counterfactuals under Shift-Scale Interventions" (`neurips_2025.tex`, lines 462-827). All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_25005.contractionSolutionMap_closed`,
  `Papers.arxiv_2510_25005.exists_unique_solutionMap_of_contraction_closed`,
  `Papers.arxiv_2510_25005.contractionSolutionMap`: `exMeasure`-agnostic global measurable
  solution maps constructed via `ContractingWith.fixedPoint` and Picard iteration measurability.
- `Papers.arxiv_2510_25005.contraction_isUniquelySolvable_of_closed`,
  `Papers.arxiv_2510_25005.contraction_isSimple_of_closed`,
  `Papers.arxiv_2510_25005.contraction_isSimple`: Theorem 1 (`thm:contraction_simple`), proving
  that a global $\ell^p$-contraction ($\kappa < 1$) on nonempty closed coordinate domains implies
  unique solvability for every subset and hence simplicity.
- `Papers.arxiv_2510_25005.twin_shiftScale_isSimple`,
  `Papers.arxiv_2510_25005.twin_shiftScale_isSimple_of_iSup_le_one`,
  `Papers.arxiv_2510_25005.twinFirst_shiftScale_isSimple`,
  `Papers.arxiv_2510_25005.twinSecond_shiftScale_isSimple`,
  `Papers.arxiv_2510_25005.exists_shiftScaleTwin_solutionMap_and_law`: Theorem 2
  (`thm:shift-scale-contraction`), establishing simplicity, unique global solution map, and
  well-defined counterfactual law for twin SCMs under bounded (`|a j| ≤ 1`) shift-scale
  interventions.
- `Papers.arxiv_2510_25005.compShiftScale_contractive_and_isSimple`,
  `Papers.arxiv_2510_25005.compShiftScaleFin_contractive_and_isSimple`: Proposition 1
  (`prop:closure_shift_scale`), closure of $\kappa$-contractive simple SCMs under finite
  compositions of bounded shift-scale interventions.
- `Papers.arxiv_2510_25005.shiftScale_isSimple_of_bound`,
  `Papers.arxiv_2510_25005.shiftScale_isSimple_of_exists_one_le`: Remark 1
  (`rem:a_greater_1`), simplicity criteria when some scale factors satisfy `|a i| ≥ 1` and
  `κ_max < 1`.
-/

public section

namespace Papers.arxiv_2510_25005

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

/-! ### 1. Private `PiLp` Fixed-Point and Splice Machinery -/

section InternalHelpers

private lemma piLp_lipschitzWith_of_nndist {α : Type*} [Fintype α] {β : α → Type*}
    [∀ i, MetricSpace (β i)] {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0}
    {f : PiLp p β → PiLp p β} (hf : ∀ u v, nndist (f u) (f v) ≤ κ * nndist u v) :
    LipschitzWith κ f := fun u v ↦ by
  simpa only [edist_nndist, ← ENNReal.coe_mul] using ENNReal.coe_le_coe.mpr (hf u v)

private noncomputable def piLpFixedPoint
    {α : Type*} [Fintype α] {β : α → Type*}
    [∀ i, MetricSpace (β i)] [∀ i, CompleteSpace (β i)] [∀ i, Nonempty (β i)]
    {γ : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (F : (∀ i, β i) → γ → (∀ i, β i))
    (hF_contr : ∀ c (u v : PiLp p β),
      nndist (WithLp.toLp p (F u.ofLp c)) (WithLp.toLp p (F v.ofLp c)) ≤ κ * nndist u v)
    (c : γ) : ∀ i, β i :=
  let : Nonempty (PiLp p β) := ⟨WithLp.toLp p fun i ↦ Classical.arbitrary (β i)⟩
  (ContractingWith.fixedPoint (fun u : PiLp p β ↦ WithLp.toLp p (F u.ofLp c))
    ⟨hκ, piLp_lipschitzWith_of_nndist (hF_contr c)⟩).ofLp

private theorem piLpFixedPoint_iff
    {α : Type*} [Fintype α] {β : α → Type*}
    [∀ i, MetricSpace (β i)] [∀ i, CompleteSpace (β i)] [∀ i, Nonempty (β i)]
    {γ : Type*} {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (F : (∀ i, β i) → γ → (∀ i, β i))
    (hF_contr : ∀ c (u v : PiLp p β),
      nndist (WithLp.toLp p (F u.ofLp c)) (WithLp.toLp p (F v.ofLp c)) ≤ κ * nndist u v)
    (c : γ) (u : ∀ i, β i) :
    u = piLpFixedPoint hκ F hF_contr c ↔ u = F u c := by
  let : Nonempty (PiLp p β) := ⟨WithLp.toLp p fun i ↦ Classical.arbitrary (β i)⟩
  let step : PiLp p β → PiLp p β := fun w ↦ WithLp.toLp p (F w.ofLp c)
  let hc : ContractingWith κ step := ⟨hκ, piLp_lipschitzWith_of_nndist (hF_contr c)⟩
  constructor
  · intro hu
    have hfp : step (hc.fixedPoint step) = hc.fixedPoint step := hc.fixedPoint_isFixedPt
    dsimp only [piLpFixedPoint] at hu
    have hu' : WithLp.toLp p u = hc.fixedPoint step := by rw [hu]
    rw [← hu'] at hfp
    exact (WithLp.toLp_injective p hfp).symm
  · intro hu
    have hfp : Function.IsFixedPt step (WithLp.toLp p u) :=
      congrArg (WithLp.toLp p) hu.symm
    exact congrArg WithLp.ofLp (hc.fixedPoint_unique hfp)

private theorem measurable_piLpFixedPoint
    {α : Type*} [Fintype α] {β : α → Type*}
    [∀ i, MetricSpace (β i)] [∀ i, CompleteSpace (β i)] [∀ i, Nonempty (β i)]
    [∀ i, SecondCountableTopology (β i)]
    [∀ i, MeasurableSpace (β i)] [∀ i, BorelSpace (β i)]
    {γ : Type*} [MeasurableSpace γ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (F : (∀ i, β i) → γ → (∀ i, β i))
    (hF_meas : Measurable (Function.uncurry F))
    (hF_contr : ∀ c (u v : PiLp p β),
      nndist (WithLp.toLp p (F u.ofLp c)) (WithLp.toLp p (F v.ofLp c)) ≤ κ * nndist u v) :
    Measurable (piLpFixedPoint hκ F hF_contr) := by
  let : Nonempty (PiLp p β) := ⟨WithLp.toLp p fun i ↦ Classical.arbitrary (β i)⟩
  have : TopologicalSpace.PseudoMetrizableSpace (∀ i, β i) :=
    (PiLp.homeomorph p β).symm.isInducing.pseudoMetrizableSpace
  let u₀ : ∀ i, β i := fun i ↦ Classical.arbitrary (β i)
  let iter : ℕ → γ → ∀ i, β i := Nat.rec (fun _ ↦ u₀) (fun _ prev c ↦ F (prev c) c)
  have hiter_meas : ∀ n, Measurable (iter n) := fun n ↦ by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact hF_meas.comp (ih.prodMk measurable_id)
  have hlim : Filter.Tendsto iter Filter.atTop (𝓝 (piLpFixedPoint hκ F hF_contr)) := by
    rw [tendsto_pi_nhds]
    intro c
    let step : PiLp p β → PiLp p β := fun w ↦ WithLp.toLp p (F w.ofLp c)
    let hc : ContractingWith κ step := ⟨hκ, piLp_lipschitzWith_of_nndist (hF_contr c)⟩
    have hiter_eq : ∀ n, iter n c = (step^[n] (WithLp.toLp p u₀)).ofLp := fun n ↦ by
      induction n with
      | zero => rfl
      | succ n ih =>
        change F (iter n c) c = (step^[n + 1] (WithLp.toLp p u₀)).ofLp
        rw [Function.iterate_succ_apply', ih]
    simp_rw [hiter_eq]
    exact (PiLp.continuous_ofLp p β).continuousAt.tendsto.comp
      (hc.tendsto_iterate_fixedPoint (WithLp.toLp p u₀))
  exact measurable_of_tendsto_metrizable hiter_meas hlim

private def spliceEndo {ι : Type*} {Val : ι → Type*} (O : Set ι) [DecidablePred (· ∈ O)]
    (Q : Set ι) [DecidablePred (· ∈ Q)] (x₀ : ∀ i, Val i)
    (u : ∀ i : O, Val i.1) (x_Q : ∀ i : Q, Val i.1) : ∀ i, Val i :=
  fun i ↦
    if hiO : i ∈ O then u ⟨i, hiO⟩
    else if hiQ : i ∈ Q then x_Q ⟨i, hiQ⟩
    else x₀ i

private def spliceExo {J : Type*} {Ex : J → Type*} (S : Set J) [DecidablePred (· ∈ S)]
    (e₀ : ∀ j, Ex j) (e_S : ∀ j : S, Ex j.1) : ∀ j, Ex j :=
  fun j ↦ if hj : j ∈ S then e_S ⟨j, hj⟩ else e₀ j

private theorem measurable_spliceEndo {ι : Type*} {Val : ι → Type*} [∀ i, MeasurableSpace (Val i)]
    (O Q : Set ι) [DecidablePred (· ∈ O)] [DecidablePred (· ∈ Q)] (x₀ : ∀ i, Val i) :
    Measurable (fun p : (∀ i : O, Val i.1) × (∀ i : Q, Val i.1) ↦
      spliceEndo O Q x₀ p.1 p.2) := by
  rw [measurable_pi_iff]
  intro i
  dsimp only [spliceEndo]
  by_cases hiO : i ∈ O
  · simp only [hiO, ↓reduceDIte]
    exact (measurable_pi_apply (⟨i, hiO⟩ : O)).comp measurable_fst
  · by_cases hiQ : i ∈ Q
    · simp only [hiO, ↓reduceDIte, hiQ]
      exact (measurable_pi_apply (⟨i, hiQ⟩ : Q)).comp measurable_snd
    · simp only [hiO, ↓reduceDIte, hiQ]
      exact measurable_const

private theorem measurable_spliceExo {J : Type*} {Ex : J → Type*} [∀ j, MeasurableSpace (Ex j)]
    (S : Set J) [DecidablePred (· ∈ S)] (e₀ : ∀ j, Ex j) :
    Measurable (fun e_S : ∀ j : S, Ex j.1 ↦ spliceExo S e₀ e_S) := by
  rw [measurable_pi_iff]
  intro j
  dsimp only [spliceExo]
  by_cases hj : j ∈ S
  · simp only [hj, ↓reduceDIte]; exact measurable_pi_apply (⟨j, hj⟩ : S)
  · simp only [hj, ↓reduceDIte]; exact measurable_const

private theorem nndist_restrictEndo_le {ι : Type*} [Fintype ι] {Val : ι → Type*}
    [∀ i, MetricSpace (Val i)] (O : Set ι) [Fintype O] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (y₁ y₂ : ∀ i, Val i) :
    nndist (WithLp.toLp p (CyclicSCM.restrictEndo Val O y₁))
        (WithLp.toLp p (CyclicSCM.restrictEndo Val O y₂)) ≤
      nndist (WithLp.toLp p y₁) (WithLp.toLp p y₂) := by
  rcases p.dichotomy with rfl | hp
  · rcases isEmpty_or_nonempty O with hO | hO
    · simp only [Subsingleton.elim (WithLp.toLp ∞ (CyclicSCM.restrictEndo Val O y₁))
        (WithLp.toLp ∞ (CyclicSCM.restrictEndo Val O y₂)), nndist_self, zero_le]
    · rw [PiLp.nndist_eq_iSup, PiLp.nndist_eq_iSup]
      refine ciSup_le fun i ↦ ?_
      simp only [CyclicSCM.restrictEndo_apply]
      exact le_ciSup (Finite.bddAbove_range fun k : ι ↦ nndist (y₁ k) (y₂ k)) i.1
  · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp
    have hp_top : p ≠ ∞ := p.toReal_pos_iff_ne_top.mp hp_pos
    rw [PiLp.nndist_eq_sum hp_top, PiLp.nndist_eq_sum hp_top]
    refine NNReal.rpow_le_rpow ?_ (one_div_nonneg.mpr hp_pos.le)
    simp only [CyclicSCM.restrictEndo_apply]
    calc ∑ i : O, nndist (y₁ i.1) (y₂ i.1) ^ p.toReal
        = ∑ i ∈ Finset.univ.map (Function.Embedding.subtype (· ∈ O)),
            nndist (y₁ i) (y₂ i) ^ p.toReal := by rw [Finset.sum_map]; rfl
      _ ≤ ∑ i : ι, nndist (y₁ i) (y₂ i) ^ p.toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ bot_le

private theorem nndist_spliceEndo_eq {ι : Type*} [Fintype ι] {Val : ι → Type*}
    [∀ i, MetricSpace (Val i)] (O Q : Set ι) [Fintype O]
    [DecidablePred (· ∈ O)] [DecidablePred (· ∈ Q)] (x₀ : ∀ i, Val i)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (u v : PiLp p (fun i : O ↦ Val i.1)) (x_Q : ∀ i : Q, Val i.1) :
    nndist (WithLp.toLp p (spliceEndo O Q x₀ u.ofLp x_Q))
        (WithLp.toLp p (spliceEndo O Q x₀ v.ofLp x_Q)) =
      nndist u v := by
  rcases isEmpty_or_nonempty O with hO | hO
  · have hu : u = v := Subsingleton.elim u v
    subst hu
    simp
  · have : Nonempty ι := ⟨hO.some.1⟩
    rcases p.dichotomy with rfl | hp
    · rw [PiLp.nndist_eq_iSup, PiLp.nndist_eq_iSup]
      refine le_antisymm (ciSup_le fun i ↦ ?_) (ciSup_le fun i ↦ ?_)
      · by_cases hi : i ∈ O
        · simp only [spliceEndo, hi, ↓reduceDIte]
          exact le_ciSup (Finite.bddAbove_range fun j : O ↦ nndist (u j) (v j)) (⟨i, hi⟩ : O)
        · simp [spliceEndo, hi]
      · have hle := le_ciSup (Finite.bddAbove_range fun k : ι ↦
            nndist (WithLp.toLp ∞ (spliceEndo O Q x₀ u.ofLp x_Q) k)
              (WithLp.toLp ∞ (spliceEndo O Q x₀ v.ofLp x_Q) k)) i.1
        simpa [PiLp.toLp_apply, spliceEndo, i.2] using hle
    · have hp_pos : 0 < p.toReal := zero_lt_one.trans_le hp
      have hp_top : p ≠ ∞ := p.toReal_pos_iff_ne_top.mp hp_pos
      rw [PiLp.nndist_eq_sum hp_top, PiLp.nndist_eq_sum hp_top]
      congr 1
      let s : Finset ι := Finset.univ.map (Function.Embedding.subtype (· ∈ O))
      have hs : ∑ i ∈ s,
          nndist (WithLp.toLp p (spliceEndo O Q x₀ u.ofLp x_Q) i)
            (WithLp.toLp p (spliceEndo O Q x₀ v.ofLp x_Q) i) ^ p.toReal =
          ∑ i : ι,
            nndist (WithLp.toLp p (spliceEndo O Q x₀ u.ofLp x_Q) i)
              (WithLp.toLp p (spliceEndo O Q x₀ v.ofLp x_Q) i) ^ p.toReal := by
        refine Finset.sum_subset (Finset.subset_univ s) fun i _ hi ↦ ?_
        have hiO : i ∉ O := fun h ↦ hi (Finset.mem_map.mpr ⟨⟨i, h⟩, Finset.mem_univ _, rfl⟩)
        simp [spliceEndo, hiO, NNReal.zero_rpow hp_pos.ne']
      rw [← hs, Finset.sum_map]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rcases i with ⟨i, hi⟩
      simp [spliceEndo, hi]
      rfl

end InternalHelpers

/-! ### 2. `exMeasure`-Agnostic Contraction Global Solution Map -/

section GlobalSolutionMap

variable {ι J : Type*} [Fintype ι] [Fintype J] {Ex : J → Type*} [∀ j, MeasurableSpace (Ex j)]

/-- Global measurable solution map $\Phi : \mathcal{E} \to \mathcal{X}$ of a globally
$\ell^p$-contractive SCM on nonempty closed coordinate domains `X : ι → Set ℝ`. This definition
is `exMeasure`-agnostic and applies even when `M.exMeasure` is non-product noise. -/
noncomputable def contractionSolutionMap_closed
    {X : ι → Set ℝ} (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    (M : CyclicSCM ι J (fun i ↦ {r : ℝ // r ∈ X i}) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun i ↦ {r : ℝ // r ∈ X i})),
      nndist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) ≤
        κ * nndist x y) :
    (∀ j, Ex j) → (∀ i, {r : ℝ // r ∈ X i}) :=
  let : ∀ i, CompleteSpace {r : ℝ // r ∈ X i} := fun i ↦ (hX_cl i).isComplete.completeSpace_coe
  let : ∀ i, Nonempty {r : ℝ // r ∈ X i} := fun i ↦ (hX_ne i).to_subtype
  piLpFixedPoint hκ M.mech hcontr

/-- Measurability of `contractionSolutionMap_closed`, proved via Picard iteration and
`measurable_of_tendsto_metrizable`. -/
@[fun_prop]
theorem measurable_contractionSolutionMap_closed
    {X : ι → Set ℝ} (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    (M : CyclicSCM ι J (fun i ↦ {r : ℝ // r ∈ X i}) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun i ↦ {r : ℝ // r ∈ X i})),
      nndist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) ≤
        κ * nndist x y) :
    Measurable (contractionSolutionMap_closed hX_ne hX_cl M hκ hcontr) := by
  let : ∀ i, CompleteSpace {r : ℝ // r ∈ X i} := fun i ↦ (hX_cl i).isComplete.completeSpace_coe
  let : ∀ i, Nonempty {r : ℝ // r ∈ X i} := fun i ↦ (hX_ne i).to_subtype
  exact measurable_piLpFixedPoint hκ M.mech M.measurable_mech hcontr

/-- Pointwise fixed-point characterization of `contractionSolutionMap_closed` for every `e`. -/
theorem contractionSolutionMap_closed_iff
    {X : ι → Set ℝ} (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    (M : CyclicSCM ι J (fun i ↦ {r : ℝ // r ∈ X i}) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun i ↦ {r : ℝ // r ∈ X i})),
      nndist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) ≤
        κ * nndist x y)
    (e : ∀ j, Ex j) (x : ∀ i, {r : ℝ // r ∈ X i}) :
    x = contractionSolutionMap_closed hX_ne hX_cl M hκ hcontr e ↔ x = M.mech x e := by
  let : ∀ i, CompleteSpace {r : ℝ // r ∈ X i} := fun i ↦ (hX_cl i).isComplete.completeSpace_coe
  let : ∀ i, Nonempty {r : ℝ // r ∈ X i} := fun i ↦ (hX_ne i).to_subtype
  exact piLpFixedPoint_iff hκ M.mech hcontr e x

/-- Fixed-point equation `Φ e = M.mech (Φ e) e` for `contractionSolutionMap_closed`. -/
theorem contractionSolutionMap_closed_eq_mech
    {X : ι → Set ℝ} (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    (M : CyclicSCM ι J (fun i ↦ {r : ℝ // r ∈ X i}) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun i ↦ {r : ℝ // r ∈ X i})),
      nndist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) ≤
        κ * nndist x y)
    (e : ∀ j, Ex j) :
    contractionSolutionMap_closed hX_ne hX_cl M hκ hcontr e =
      M.mech (contractionSolutionMap_closed hX_ne hX_cl M hκ hcontr e) e :=
  (contractionSolutionMap_closed_iff hX_ne hX_cl M hκ hcontr e _).mp rfl

/-- Existence and uniqueness of a global measurable solution map for any globally $\ell^p$-
contractive SCM on nonempty closed coordinate domains `X : ι → Set ℝ` (`exMeasure`-agnostic). -/
theorem exists_unique_solutionMap_of_contraction_closed
    {X : ι → Set ℝ} (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    (M : CyclicSCM ι J (fun i ↦ {r : ℝ // r ∈ X i}) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun i ↦ {r : ℝ // r ∈ X i})),
      nndist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) ≤
        κ * nndist x y) :
    ∃ Φ : (∀ j, Ex j) → (∀ i, {r : ℝ // r ∈ X i}),
      Measurable Φ ∧ ∀ e x, x = Φ e ↔ x = M.mech x e :=
  ⟨contractionSolutionMap_closed hX_ne hX_cl M hκ hcontr,
    measurable_contractionSolutionMap_closed hX_ne hX_cl M hκ hcontr,
    contractionSolutionMap_closed_iff hX_ne hX_cl M hκ hcontr⟩

/-- Every solution `(X_rv, E)` of a globally contractive SCM satisfies
`X_rv =ᵐ[P] contractionSolutionMap_closed ... ∘ E`. -/
theorem solution_ae_eq_contractionSolutionMap_closed
    {X : ι → Set ℝ} (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    {M : CyclicSCM ι J (fun i ↦ {r : ℝ // r ∈ X i}) Ex}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun i ↦ {r : ℝ // r ∈ X i})),
      nndist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) ≤
        κ * nndist x y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_rv : Ω → ∀ i, {r : ℝ // r ∈ X i}} {E : Ω → ∀ j, Ex j}
    (hsol : M.IsSolution P X_rv E) :
    X_rv =ᵐ[P] contractionSolutionMap_closed hX_ne hX_cl M hκ hcontr ∘ E :=
  CyclicSCM.solution_ae_eq_solutionMap
    (Filter.Eventually.of_forall (contractionSolutionMap_closed_iff hX_ne hX_cl M hκ hcontr)) hsol

/-- `(contractionSolutionMap_closed ... ∘ E, E)` is a solution of `M` for any measurable `E`
with law `M.exMeasure`. -/
theorem isSolution_contractionSolutionMap_closed
    {X : ι → Set ℝ} (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    {M : CyclicSCM ι J (fun i ↦ {r : ℝ // r ∈ X i}) Ex}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun i ↦ {r : ℝ // r ∈ X i})),
      nndist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) ≤
        κ * nndist x y)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → ∀ j, Ex j} (hE_meas : Measurable E) (hE : HasLaw E M.exMeasure P) :
    M.IsSolution P (contractionSolutionMap_closed hX_ne hX_cl M hκ hcontr ∘ E) E :=
  CyclicSCM.isSolution_solutionMap
    (measurable_contractionSolutionMap_closed hX_ne hX_cl M hκ hcontr)
    (Filter.Eventually.of_forall (contractionSolutionMap_closed_iff hX_ne hX_cl M hκ hcontr))
    hE_meas hE

/-- Bridge from `LipschitzWith κ` on `PiLp p` to the norm contraction inequality. -/
theorem piLp_contraction_of_lipschitzWith
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0}
    (hL : ∀ e, LipschitzWith κ
      (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ WithLp.toLp p (M.mech x.ofLp e))) :
    ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖ := fun e x y ↦ by
  simpa only [dist_eq_norm] using (hL e).dist_le_mul x y

/-- Bridge from the norm contraction inequality on `PiLp p` to `LipschitzWith κ`. -/
theorem lipschitzWith_of_piLp_contraction
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0}
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖) :
    ∀ e, LipschitzWith κ
      (fun x : PiLp p (fun _ : ι ↦ ℝ) ↦ WithLp.toLp p (M.mech x.ofLp e)) := fun e ↦
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [dist_eq_norm] using hcontr e x y

private lemma nndist_contraction_of_norm {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0}
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖) :
    ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      nndist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) ≤
        κ * nndist x y := fun e x y ↦ by
  rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nndist, coe_nndist, dist_eq_norm, dist_eq_norm]
  exact hcontr e x y

/-- Global measurable solution map $\Phi : \mathcal{E} \to \mathbb{R}^{\mathcal{I}}$ of a
globally $\ell^p$-contractive real-valued SCM (`exMeasure`-agnostic). -/
noncomputable def contractionSolutionMap
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖) :
    (∀ j, Ex j) → (ι → ℝ) :=
  piLpFixedPoint hκ M.mech (nndist_contraction_of_norm hcontr)

/-- Measurability of `contractionSolutionMap`. -/
@[fun_prop]
theorem measurable_contractionSolutionMap
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖) :
    Measurable (contractionSolutionMap M hκ hcontr) :=
  measurable_piLpFixedPoint hκ M.mech M.measurable_mech (nndist_contraction_of_norm hcontr)

/-- Pointwise fixed-point characterization of `contractionSolutionMap` for every `e`. -/
theorem contractionSolutionMap_iff
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (e : ∀ j, Ex j) (x : ι → ℝ) :
    x = contractionSolutionMap M hκ hcontr e ↔ x = M.mech x e :=
  piLpFixedPoint_iff hκ M.mech (nndist_contraction_of_norm hcontr) e x

/-- Fixed-point equation `Φ e = M.mech (Φ e) e` for `contractionSolutionMap`. -/
theorem contractionSolutionMap_eq_mech
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (e : ∀ j, Ex j) :
    contractionSolutionMap M hκ hcontr e =
      M.mech (contractionSolutionMap M hκ hcontr e) e :=
  (contractionSolutionMap_iff M hκ hcontr e _).mp rfl

/-- Any solution `(X_rv, E)` of `M` satisfies `X_rv =ᵐ[P] contractionSolutionMap M hκ hcontr ∘ E`.
-/
theorem solution_ae_eq_contractionSolutionMap
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_rv : Ω → ι → ℝ} {E : Ω → ∀ j, Ex j}
    (hsol : M.IsSolution P X_rv E) :
    X_rv =ᵐ[P] contractionSolutionMap M hκ hcontr ∘ E :=
  CyclicSCM.solution_ae_eq_solutionMap
    (Filter.Eventually.of_forall (contractionSolutionMap_iff M hκ hcontr)) hsol

/-- `(contractionSolutionMap M hκ hcontr ∘ E, E)` is a solution of `M` for any measurable `E`
with law `M.exMeasure`. -/
theorem isSolution_contractionSolutionMap
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : Ω → ∀ j, Ex j} (hE_meas : Measurable E) (hE : HasLaw E M.exMeasure P) :
    M.IsSolution P (contractionSolutionMap M hκ hcontr ∘ E) E :=
  CyclicSCM.isSolution_solutionMap
    (measurable_contractionSolutionMap M hκ hcontr)
    (Filter.Eventually.of_forall (contractionSolutionMap_iff M hκ hcontr))
    hE_meas hE

end GlobalSolutionMap

/-! ### 3. Theorem 1: Global $\ell^p$-Contraction Implies Simple SCM -/

section Theorem1

variable {ι J : Type*} [Fintype ι] [Fintype J] {Ex : J → Type*} [∀ j, MeasurableSpace (Ex j)]

/-- **Theorem 1 (`thm:contraction_simple`, subset solvability)**: if every coordinate domain
`X i ⊆ ℝ` is nonempty and closed, `M` has product exogenous noise, and `M.mech · e` is a global
$\kappa$-contraction in `PiLp p` for some `κ < 1`, then `M` is uniquely solvable with respect to
every subset `O : Set ι`. -/
theorem contraction_isUniquelySolvable_of_closed
    {X : ι → Set ℝ} (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    {M : CyclicSCM ι J (fun i ↦ {r : ℝ // r ∈ X i}) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun i ↦ {r : ℝ // r ∈ X i})),
      nndist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) ≤
        κ * nndist x y)
    (O : Set ι) :
    M.IsUniquelySolvable O := by
  classical
  have : ∀ i, CompleteSpace {r : ℝ // r ∈ X i} := fun i ↦ (hX_cl i).isComplete.completeSpace_coe
  have : ∀ i, Nonempty {r : ℝ // r ∈ X i} := fun i ↦ (hX_ne i).to_subtype
  have hval : Nonempty (∀ i, {r : ℝ // r ∈ X i}) := inferInstance
  obtain ⟨x₀, e₀, h_dummy⟩ := CyclicSCM.exists_dummy_endo_exo_of_not_isParent hprod hval O
  let Q : Set ι := M.endoParents O \ O
  let S : Set J := M.exoParents O
  let F : (∀ i : O, {r : ℝ // r ∈ X i.1}) →
      ((∀ i : Q, {r : ℝ // r ∈ X i.1}) × (∀ j : S, Ex j.1)) →
      ∀ i : O, {r : ℝ // r ∈ X i.1} :=
    fun u q ↦ CyclicSCM.restrictEndo _ O (M.mech (spliceEndo O Q x₀ u q.1) (spliceExo S e₀ q.2))
  have hF_meas : Measurable (Function.uncurry F) := by
    have hcomp : Measurable (fun p : (∀ i : O, {r : ℝ // r ∈ X i.1}) ×
        ((∀ i : Q, {r : ℝ // r ∈ X i.1}) × (∀ j : S, Ex j.1)) ↦
        (spliceEndo O Q x₀ p.1 p.2.1, spliceExo S e₀ p.2.2)) :=
      ((measurable_spliceEndo O Q x₀).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
        ((measurable_spliceExo S e₀).comp (measurable_snd.comp measurable_snd))
    exact (CyclicSCM.measurable_restrictEndo O).comp (M.measurable_mech.comp hcomp)
  have hF_contr : ∀ (q : (∀ i : Q, {r : ℝ // r ∈ X i.1}) × (∀ j : S, Ex j.1))
      (u v : PiLp p (fun i : O ↦ {r : ℝ // r ∈ X i.1})),
      nndist (WithLp.toLp p (F u.ofLp q)) (WithLp.toLp p (F v.ofLp q)) ≤ κ * nndist u v := by
    intro q u v
    calc nndist (WithLp.toLp p (F u.ofLp q)) (WithLp.toLp p (F v.ofLp q))
        ≤ nndist (WithLp.toLp p (M.mech (spliceEndo O Q x₀ u.ofLp q.1) (spliceExo S e₀ q.2)))
            (WithLp.toLp p (M.mech (spliceEndo O Q x₀ v.ofLp q.1) (spliceExo S e₀ q.2))) :=
          nndist_restrictEndo_le O _ _
      _ ≤ κ * nndist (WithLp.toLp p (spliceEndo O Q x₀ u.ofLp q.1))
            (WithLp.toLp p (spliceEndo O Q x₀ v.ofLp q.1)) :=
          hcontr (spliceExo S e₀ q.2)
            (WithLp.toLp p (spliceEndo O Q x₀ u.ofLp q.1))
            (WithLp.toLp p (spliceEndo O Q x₀ v.ofLp q.1))
      _ = κ * nndist u v := by rw [nndist_spliceEndo_eq]
  let Φ := piLpFixedPoint (α := O) (β := fun i : O ↦ {r : ℝ // r ∈ X i.1})
    (γ := (∀ i : Q, {r : ℝ // r ∈ X i.1}) × (∀ j : S, Ex j.1)) hκ F hF_contr
  have hΦ_meas : Measurable Φ :=
    measurable_piLpFixedPoint (α := O) (β := fun i : O ↦ {r : ℝ // r ∈ X i.1})
      (γ := (∀ i : Q, {r : ℝ // r ∈ X i.1}) × (∀ j : S, Ex j.1)) hκ F hF_meas hF_contr
  let g_O : (∀ i : Q, {r : ℝ // r ∈ X i.1}) → (∀ j : S, Ex j.1) →
      (∀ i : O, {r : ℝ // r ∈ X i.1}) := fun x_Q e_pa ↦ Φ (x_Q, e_pa)
  rw [CyclicSCM.isUniquelySolvable_def]
  refine ⟨g_O, hΦ_meas, ?_⟩
  filter_upwards [h_dummy] with e he x
  have he_x := he x
  have h_splice_endo :
      spliceEndo O Q x₀ (CyclicSCM.restrictEndo _ O x) (CyclicSCM.restrictEndo _ Q x) =
        fun i' ↦ if i' ∈ O ∨ i' ∈ M.endoParents O then x i' else x₀ i' := by
    ext i'
    dsimp only [spliceEndo, Q]
    by_cases hiO : i' ∈ O
    · simp [hiO, CyclicSCM.restrictEndo_apply]
    · by_cases hiP : i' ∈ M.endoParents O
      · simp [hiO, hiP, CyclicSCM.restrictEndo_apply]
      · simp [hiO, hiP]
  have h_splice_exo :
      spliceExo S e₀ (CyclicSCM.restrictExo Ex S e) =
        fun j ↦ if j ∈ M.exoParents O then e j else e₀ j := by
    ext j; dsimp only [spliceExo, S]; by_cases hj : j ∈ M.exoParents O
    · simp [hj, CyclicSCM.restrictExo_apply]
    · simp [hj]
  have h_lhs :
      (CyclicSCM.restrictEndo _ O x =
        g_O (CyclicSCM.restrictEndo _ Q x) (CyclicSCM.restrictExo Ex S e)) ↔
      (∀ i ∈ O,
        (if i ∈ O ∨ i ∈ M.endoParents O then x i else x₀ i) =
          M.mech (fun i' ↦ if i' ∈ O ∨ i' ∈ M.endoParents O then x i' else x₀ i')
            (fun j ↦ if j ∈ M.exoParents O then e j else e₀ j) i) := by
    change CyclicSCM.restrictEndo _ O x = Φ (CyclicSCM.restrictEndo _ Q x,
        CyclicSCM.restrictExo Ex S e) ↔ _
    rw [piLpFixedPoint_iff (α := O) (β := fun i : O ↦ {r : ℝ // r ∈ X i.1})
      (γ := (∀ i : Q, {r : ℝ // r ∈ X i.1}) × (∀ j : S, Ex j.1)) hκ F hF_contr]
    dsimp only [F]
    rw [h_splice_endo, h_splice_exo, funext_iff]
    refine ⟨fun h i hi ↦ ?_, fun h i ↦ ?_⟩
    · have hi' := h ⟨i, hi⟩
      rw [CyclicSCM.restrictEndo_apply, CyclicSCM.restrictEndo_apply] at hi'
      simpa [hi] using hi'
    · rw [CyclicSCM.restrictEndo_apply, CyclicSCM.restrictEndo_apply]
      simpa [i.2] using h i.1 i.2
  have h_rhs :
      (CyclicSCM.restrictEndo _ O x = CyclicSCM.restrictEndo _ O (M.mech x e)) ↔
        ∀ i ∈ O, x i = M.mech x e i := by
    rw [funext_iff]
    exact ⟨fun h i hi ↦ by simpa [CyclicSCM.restrictEndo_apply] using h ⟨i, hi⟩,
      fun h i ↦ by simpa [CyclicSCM.restrictEndo_apply] using h i.1 i.2⟩
  rw [h_lhs, h_rhs]
  convert he_x.symm

/-- **Theorem 1 (`thm:contraction_simple`, closed-subset version)**: if every coordinate domain
`X i ⊆ ℝ` is nonempty and closed, `M` has product exogenous noise, and `M.mech · e` is a global
$\kappa$-contraction in `PiLp p` for some `κ < 1`, then `M` is simple. -/
theorem contraction_isSimple_of_closed
    {X : ι → Set ℝ} (hX_ne : ∀ i, (X i).Nonempty) (hX_cl : ∀ i, IsClosed (X i))
    {M : CyclicSCM ι J (fun i ↦ {r : ℝ // r ∈ X i}) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun i ↦ {r : ℝ // r ∈ X i})),
      nndist (WithLp.toLp p (M.mech x.ofLp e)) (WithLp.toLp p (M.mech y.ofLp e)) ≤
        κ * nndist x y) :
    M.IsSimple :=
  (CyclicSCM.isSimple_iff M).mpr fun O ↦
    contraction_isUniquelySolvable_of_closed hX_ne hX_cl hprod hκ hcontr O

/-- **Theorem 1 (`thm:contraction_simple`, `ℝ`-valued specialization)**: if `M` has product
exogenous noise and `M.mech · e` is a global $\kappa$-contraction in `PiLp p` (`κ < 1`), then
`M` is simple. -/
theorem contraction_isSimple
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖) :
    M.IsSimple := by
  let X : ι → Set ℝ := fun _ ↦ Set.univ
  let M_univ : CyclicSCM ι J (fun i ↦ {r : ℝ // r ∈ X i}) Ex :=
    { mech := fun x e i ↦ ⟨M.mech (fun i' ↦ (x i').1) e i, Set.mem_univ _⟩
      measurable_mech := by
        rw [measurable_pi_iff]
        intro i
        dsimp only [Function.uncurry]
        have hlift : Measurable (fun q : (∀ i', {r : ℝ // r ∈ X i'}) × (∀ j, Ex j) ↦
            ((fun i' ↦ (q.1 i').1), q.2)) :=
          (measurable_pi_iff.mpr fun i' ↦
            measurable_subtype_coe.comp ((measurable_pi_apply i').comp measurable_fst)).prodMk
            measurable_snd
        exact ((measurable_pi_apply i).comp (M.measurable_mech.comp hlift)).subtype_mk
      exMeasure := M.exMeasure }
  have hcontr_univ : ∀ e (x y : PiLp p (fun i ↦ {r : ℝ // r ∈ X i})),
      nndist (WithLp.toLp p (M_univ.mech x.ofLp e)) (WithLp.toLp p (M_univ.mech y.ofLp e)) ≤
        κ * nndist x y := by
    intro e x y
    let x' : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p fun i ↦ (x i).1
    let y' : PiLp p (fun _ : ι ↦ ℝ) := WithLp.toLp p fun i ↦ (y i).1
    have hLHS : nndist (WithLp.toLp p (M_univ.mech x.ofLp e))
          (WithLp.toLp p (M_univ.mech y.ofLp e)) =
        nndist (WithLp.toLp p (M.mech x'.ofLp e)) (WithLp.toLp p (M.mech y'.ofLp e)) := by
      rcases p.dichotomy with rfl | hp
      · simp [PiLp.nndist_eq_iSup, M_univ, x', y', Subtype.nndist_eq]
      · have hp_top : p ≠ ∞ := p.toReal_pos_iff_ne_top.mp (zero_lt_one.trans_le hp)
        simp [PiLp.nndist_eq_sum hp_top, M_univ, x', y', Subtype.nndist_eq]
    have hRHS : nndist x y = nndist x' y' := by
      rcases p.dichotomy with rfl | hp
      · simp [PiLp.nndist_eq_iSup, x', y', Subtype.nndist_eq]
      · have hp_top : p ≠ ∞ := p.toReal_pos_iff_ne_top.mp (zero_lt_one.trans_le hp)
        simp [PiLp.nndist_eq_sum hp_top, x', y', Subtype.nndist_eq]
    rw [hLHS, hRHS]
    exact nndist_contraction_of_norm hcontr e x' y'
  have hprod_univ : M_univ.IsProductExogenous :=
    (CyclicSCM.isProductExogenous_iff M_univ).mpr ((CyclicSCM.isProductExogenous_iff M).mp hprod)
  have hsimple_univ := contraction_isSimple_of_closed (fun _ ↦ Set.univ_nonempty)
    (fun _ ↦ isClosed_univ) hprod_univ hκ hcontr_univ
  exact CyclicSCM.IsSimple.of_measurableEquiv hsimple_univ
    (fun _ ↦ MeasurableEquiv.Set.univ ℝ) rfl fun _ _ _ ↦ rfl

end Theorem1

/-! ### 4. Theorem 2: Twin SCM Simplicity under Shift-Scale Interventions -/

section Theorem2

variable {ι J : Type*} [Fintype ι] [Fintype J] {Ex : J → Type*} [∀ j, MeasurableSpace (Ex j)]

/-- Under `|a j| ≤ 1` on `A_tilde`, `(shiftScaleTwin M A_tilde a b).mech · e` inherits the global
$\kappa$-contraction constant of `M.mech · e` in `PiLp p`. -/
theorem shiftScaleTwin_contractive
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0}
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A_tilde : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A_tilde, |a j| ≤ 1) :
    ∀ e (u v : PiLp p (fun _ : ι ⊕ ι ↦ ℝ)),
      ‖WithLp.toLp p ((shiftScaleTwin M A_tilde a b).mech u.ofLp e) -
          WithLp.toLp p ((shiftScaleTwin M A_tilde a b).mech v.ofLp e)‖ ≤
        (κ : ℝ) * ‖u - v‖ := by
  have htwin : ∀ e, LipschitzWith κ
      (fun u : PiLp p (fun _ : ι ⊕ ι ↦ ℝ) ↦ WithLp.toLp p (M.twinConst.mech u.ofLp e)) :=
    lipschitzWith_twinConst_mech M (lipschitzWith_of_piLp_contraction hcontr)
  exact piLp_contraction_of_lipschitzWith fun e ↦ by
    rw [shiftScaleTwin_def]
    exact lipschitzWith_shiftScaleIntervene_mech_of_abs_le_one M.twinConst A_tilde a b htwin ha e

/-- **Theorem 2 (`thm:shift-scale-contraction`)**: if `M` has product exogenous noise and is a
global $\ell^p$-contraction ($\kappa < 1$), then for any `A_tilde : Set (ι ⊕ ι)` and `a, b` with
`∀ j ∈ A_tilde, |a j| ≤ 1`, the shift-scale intervened twin SCM `shiftScaleTwin M A_tilde a b` is
simple. -/
theorem twin_shiftScale_isSimple
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A_tilde : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A_tilde, |a j| ≤ 1) :
    (shiftScaleTwin M A_tilde a b).IsSimple :=
  contraction_isSimple (by simpa [CyclicSCM.isProductExogenous_iff] using hprod) hκ
    (shiftScaleTwin_contractive M hcontr A_tilde a b ha)

/-- Supremum-phrased variant of Theorem 2 matching $a_{\max} := \sup_{j \in \tilde{\mathcal{I}}}
|a_j| \le 1$. -/
theorem twin_shiftScale_isSimple_of_iSup_le_one
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A_tilde : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (hsup : (⨆ j : A_tilde, |a j.1|) ≤ 1) :
    (shiftScaleTwin M A_tilde a b).IsSimple :=
  twin_shiftScale_isSimple hprod hκ hcontr A_tilde a b fun j hj ↦
    (le_ciSup (Finite.bddAbove_range _) (⟨j, hj⟩ : A_tilde)).trans hsup

/-- Theorem 2 specialized to a shift-scale intervention on the first (unprimed) twin copy
`shiftScaleTwinFirst M A a b` (Definition 9). -/
theorem twinFirst_shiftScale_isSimple
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set ι) (a b : ι → ℝ) (ha : ∀ i ∈ A, |a i| ≤ 1) :
    (shiftScaleTwinFirst M A a b).IsSimple := by
  rw [shiftScaleTwinFirst_def]
  refine twin_shiftScale_isSimple hprod hκ hcontr _ _ _ ?_
  rintro j ⟨i, hi, rfl⟩
  exact ha i hi

/-- Theorem 2 specialized to a shift-scale intervention on the second (primed) twin copy
`shiftScaleTwinSecond M A a b`. -/
theorem twinSecond_shiftScale_isSimple
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set ι) (a b : ι → ℝ) (ha : ∀ i ∈ A, |a i| ≤ 1) :
    (shiftScaleTwinSecond M A a b).IsSimple := by
  rw [shiftScaleTwinSecond_def]
  refine twin_shiftScale_isSimple hprod hκ hcontr _ _ _ ?_
  rintro j ⟨i, hi, rfl⟩
  exact ha i hi

/-- Existence of the unique global measurable solution map $\Phi_{\mathrm{twin}}$ and well-defined
counterfactual probability distribution $\mathbb{P}_{(X, X')}$ (`shiftScaleCounterfactualLaw`)
for `shiftScaleTwin M A_tilde a b` (`exMeasure`-agnostic). -/
theorem exists_shiftScaleTwin_solutionMap_and_law
    (M : CyclicSCM ι J (fun _ ↦ ℝ) Ex)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A_tilde : Set (ι ⊕ ι)) (a b : ι ⊕ ι → ℝ) (ha : ∀ j ∈ A_tilde, |a j| ≤ 1) :
    ∃ Φ : (∀ j, Ex j) → (ι ⊕ ι → ℝ),
      Measurable Φ ∧
      (∀ e u, u = Φ e ↔ u = (shiftScaleTwin M A_tilde a b).mech u e) ∧
      (shiftScaleTwin M A_tilde a b).IsSolution M.exMeasure Φ id ∧
      IsProbabilityMeasure (shiftScaleCounterfactualLaw M.exMeasure Φ) := by
  let htwin_contr := shiftScaleTwin_contractive M hcontr A_tilde a b ha
  let Φ := contractionSolutionMap (shiftScaleTwin M A_tilde a b) hκ htwin_contr
  have hΦ_meas : Measurable Φ :=
    measurable_contractionSolutionMap (shiftScaleTwin M A_tilde a b) hκ htwin_contr
  have hΦ_iff : ∀ e u, u = Φ e ↔ u = (shiftScaleTwin M A_tilde a b).mech u e :=
    contractionSolutionMap_iff (shiftScaleTwin M A_tilde a b) hκ htwin_contr
  have hΦ_sol : (shiftScaleTwin M A_tilde a b).IsSolution M.exMeasure Φ id := by
    refine isSolution_contractionSolutionMap hκ htwin_contr measurable_id ?_
    exact ⟨aemeasurable_id, by simp⟩
  have hpair_meas : Measurable (fun e : ∀ j, Ex j ↦
      (fun i ↦ Φ e (.inl i), fun i ↦ Φ e (.inr i))) :=
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (.inl i)).comp hΦ_meas).prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (.inr i)).comp hΦ_meas)
  have hprob : IsProbabilityMeasure (shiftScaleCounterfactualLaw M.exMeasure Φ) := by
    rw [shiftScaleCounterfactualLaw_apply]
    exact ⟨by rw [Measure.map_apply hpair_meas MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  exact ⟨Φ, hΦ_meas, hΦ_iff, hΦ_sol, hprob⟩

/-- Any solution `(X_twin, E)` of `shiftScaleTwin M A_tilde a b` on any probability space `(Ω, P)`
is `P`-a.e. equal to `Φ ∘ E` and induces the same counterfactual distribution
`shiftScaleCounterfactualLaw M.exMeasure Φ`. -/
theorem shiftScaleTwin_counterfactualLaw_eq
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex}
    {A_tilde : Set (ι ⊕ ι)} {a b : ι ⊕ ι → ℝ}
    {Φ : (∀ j, Ex j) → (ι ⊕ ι → ℝ)} (hΦ_meas : Measurable Φ)
    (hΦ_iff : ∀ e u, u = Φ e ↔ u = (shiftScaleTwin M A_tilde a b).mech u e)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X_twin : Ω → ι ⊕ ι → ℝ} {E : Ω → ∀ j, Ex j}
    (hsol : (shiftScaleTwin M A_tilde a b).IsSolution P X_twin E) :
    X_twin =ᵐ[P] Φ ∘ E ∧
      shiftScaleCounterfactualLaw P X_twin = shiftScaleCounterfactualLaw M.exMeasure Φ := by
  have h_ae : X_twin =ᵐ[P] Φ ∘ E :=
    CyclicSCM.solution_ae_eq_solutionMap (Filter.Eventually.of_forall hΦ_iff) hsol
  refine ⟨h_ae, ?_⟩
  have hE : HasLaw E (shiftScaleTwin M A_tilde a b).exMeasure P :=
    ((CyclicSCM.isSolution_iff _ P X_twin E).mp hsol).2.1
  have hpair_meas : Measurable (fun e : ∀ j, Ex j ↦
      (fun i ↦ Φ e (.inl i), fun i ↦ Φ e (.inr i))) :=
    (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (.inl i)).comp hΦ_meas).prodMk
      (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply (.inr i)).comp hΦ_meas)
  have h_pair_ae : (fun ω ↦ (fun i ↦ X_twin ω (.inl i), fun i ↦ X_twin ω (.inr i))) =ᵐ[P]
      (fun e ↦ (fun i ↦ Φ e (.inl i), fun i ↦ Φ e (.inr i))) ∘ E := by
    filter_upwards [h_ae] with ω hω
    ext i <;> simp [hω]
  rw [shiftScaleCounterfactualLaw_apply, shiftScaleCounterfactualLaw_apply,
    Measure.map_congr h_pair_ae,
    ← AEMeasurable.map_map_of_aemeasurable hpair_meas.aemeasurable hE.aemeasurable,
    hE.map_eq, shiftScaleTwin_exMeasure]

end Theorem2

/-! ### 5. Proposition 1: Closure under Composed Shift-Scale Interventions -/

section Proposition1

variable {ι J : Type*} [Fintype ι] [Fintype J] {Ex : J → Type*} [∀ j, MeasurableSpace (Ex j)]

/-- **Proposition 1 (`prop:closure_shift_scale`)**: any finite composition of shift-scale
interventions `steps` with `|s.2.1 i| ≤ 1` on intervened coordinates reduces to a single
shift-scale intervention with `|compScale steps i| ≤ 1`, preserves the global $\ell^p$-contraction
constant $\kappa$, and yields a simple SCM. -/
theorem compShiftScale_contractive_and_isSimple
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (steps : List (Set ι × (ι → ℝ) × (ι → ℝ)))
    (hsteps : ∀ s ∈ steps, ∀ i ∈ s.1, |s.2.1 i| ≤ 1) :
    compShiftScale steps M =
        shiftScaleIntervene M (compTarget steps) (compScale steps) (compShift steps) ∧
      (∀ i, |compScale steps i| ≤ 1) ∧
      (∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
        ‖WithLp.toLp p ((compShiftScale steps M).mech x.ofLp e) -
            WithLp.toLp p ((compShiftScale steps M).mech y.ofLp e)‖ ≤
          (κ : ℝ) * ‖x - y‖) ∧
      (compShiftScale steps M).IsSimple := by
  have heq := compShiftScale_eq_shiftScaleIntervene steps M
  have hscale : ∀ i, |compScale steps i| ≤ 1 := abs_compScale_le_one steps hsteps
  have hcontr' : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p ((compShiftScale steps M).mech x.ofLp e) -
          WithLp.toLp p ((compShiftScale steps M).mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖ := by
    rw [heq]
    exact piLp_contraction_of_lipschitzWith
      (lipschitzWith_shiftScaleIntervene_mech_of_abs_le_one M (compTarget steps)
        (compScale steps) (compShift steps) (lipschitzWith_of_piLp_contraction hcontr)
        fun i _ ↦ hscale i)
  have hsimple : (compShiftScale steps M).IsSimple :=
    contraction_isSimple (by simpa [CyclicSCM.isProductExogenous_iff] using hprod) hκ hcontr'
  exact ⟨heq, hscale, hcontr', hsimple⟩

/-- `Fin m`-indexed version of Proposition 1 (`prop:closure_shift_scale`) for a sequence of `m`
shift-scale interventions (covering every `m : ℕ`, in particular `1 ≤ m`). -/
theorem compShiftScaleFin_contractive_and_isSimple
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ : ℝ≥0} (hκ : κ < 1)
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    {m : ℕ} (A : Fin m → Set ι) (a b : Fin m → ι → ℝ)
    (ha : ∀ r i, i ∈ A r → |a r i| ≤ 1)
    [∀ i r, Decidable (i ∈ A r)] :
    compShiftScaleFin A a b M =
        shiftScaleIntervene M (⋃ r, A r)
          (fun i ↦ ∏ r : Fin m, if i ∈ A r then a r i else 1)
          (compShift (List.ofFn fun r ↦ (A r, a r, b r))) ∧
      (∀ i, |∏ r : Fin m, if i ∈ A r then a r i else 1| ≤ 1) ∧
      (∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
        ‖WithLp.toLp p ((compShiftScaleFin A a b M).mech x.ofLp e) -
            WithLp.toLp p ((compShiftScaleFin A a b M).mech y.ofLp e)‖ ≤
          (κ : ℝ) * ‖x - y‖) ∧
      (compShiftScaleFin A a b M).IsSimple := by
  let steps := List.ofFn fun r ↦ (A r, a r, b r)
  have hsteps : ∀ s ∈ steps, ∀ i ∈ s.1, |s.2.1 i| ≤ 1 := by
    rintro s hs i hi
    rw [List.mem_ofFn] at hs
    rcases hs with ⟨r, rfl⟩
    exact ha r i hi
  obtain ⟨_, hscale, hcontr', hsimple⟩ :=
    compShiftScale_contractive_and_isSimple hprod hκ hcontr steps hsteps
  have heq := compShiftScaleFin_eq_shiftScaleIntervene A a b M
  have hscale' : ∀ i, |∏ r : Fin m, if i ∈ A r then a r i else 1| ≤ 1 := fun i ↦ by
    simpa [steps, compScale_ofFn A a b i] using hscale i
  rw [compShiftScaleFin_def]
  exact ⟨by simpa [compShiftScaleFin_def] using heq, hscale', hcontr', hsimple⟩

end Proposition1

/-! ### 6. Remark 1: Scale Factors Exceeding One -/

section Remark1

variable {ι J : Type*} [Fintype ι] [Fintype J] {Ex : J → Type*} [∀ j, MeasurableSpace (Ex j)]

/-- **Remark 1 (`rem:a_greater_1`, general bound)**: if `∀ i ∈ A, ‖a i‖₊ ≤ M_a` and
`max 1 M_a * κ < 1`, then `shiftScaleIntervene M A a b` is globally `(max 1 M_a * κ)`-contractive
in `PiLp p` and hence simple. -/
theorem shiftScale_isSimple_of_bound
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ M_a : ℝ≥0}
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set ι) (a b : ι → ℝ) (ha : ∀ i ∈ A, ‖a i‖₊ ≤ M_a)
    (hκ_max : max 1 M_a * κ < 1) :
    (∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p ((shiftScaleIntervene M A a b).mech x.ofLp e) -
          WithLp.toLp p ((shiftScaleIntervene M A a b).mech y.ofLp e)‖ ≤
        ((max 1 M_a * κ : ℝ≥0) : ℝ) * ‖x - y‖) ∧
      (shiftScaleIntervene M A a b).IsSimple := by
  have hcontr' : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p ((shiftScaleIntervene M A a b).mech x.ofLp e) -
          WithLp.toLp p ((shiftScaleIntervene M A a b).mech y.ofLp e)‖ ≤
        ((max 1 M_a * κ : ℝ≥0) : ℝ) * ‖x - y‖ :=
    piLp_contraction_of_lipschitzWith
      (lipschitzWith_shiftScaleIntervene_mech M A a b
        (lipschitzWith_of_piLp_contraction hcontr) ha)
  exact ⟨hcontr', contraction_isSimple
    (by simpa [CyclicSCM.isProductExogenous_iff] using hprod) hκ_max hcontr'⟩

/-- **Remark 1 (`rem:a_greater_1`, `∃ i ∈ A, 1 ≤ |a i|`)**: when at least one intervened scale
factor satisfies `1 ≤ |a i|`, `∀ i ∈ A, ‖a i‖₊ ≤ M_a`, and `κ_max := M_a * κ < 1`,
`shiftScaleIntervene M A a b` is globally `(M_a * κ)`-contractive and simple. -/
theorem shiftScale_isSimple_of_exists_one_le
    {M : CyclicSCM ι J (fun _ ↦ ℝ) Ex} (hprod : M.IsProductExogenous)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {κ M_a : ℝ≥0}
    (hcontr : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p (M.mech x.ofLp e) - WithLp.toLp p (M.mech y.ofLp e)‖ ≤
        (κ : ℝ) * ‖x - y‖)
    (A : Set ι) (a b : ι → ℝ) (ha : ∀ i ∈ A, ‖a i‖₊ ≤ M_a)
    (hge : ∃ i ∈ A, 1 ≤ |a i|) (hκ_max : M_a * κ < 1) :
    (∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p ((shiftScaleIntervene M A a b).mech x.ofLp e) -
          WithLp.toLp p ((shiftScaleIntervene M A a b).mech y.ofLp e)‖ ≤
        ((M_a * κ : ℝ≥0) : ℝ) * ‖x - y‖) ∧
      (shiftScaleIntervene M A a b).IsSimple := by
  have hcontr' : ∀ e (x y : PiLp p (fun _ : ι ↦ ℝ)),
      ‖WithLp.toLp p ((shiftScaleIntervene M A a b).mech x.ofLp e) -
          WithLp.toLp p ((shiftScaleIntervene M A a b).mech y.ofLp e)‖ ≤
        ((M_a * κ : ℝ≥0) : ℝ) * ‖x - y‖ :=
    piLp_contraction_of_lipschitzWith
      (lipschitzWith_shiftScaleIntervene_mech_of_exists_one_le M A a b
        (lipschitzWith_of_piLp_contraction hcontr) ha hge)
  exact ⟨hcontr', contraction_isSimple
    (by simpa [CyclicSCM.isProductExogenous_iff] using hprod) hκ_max hcontr'⟩

end Remark1

end Papers.arxiv_2510_25005
