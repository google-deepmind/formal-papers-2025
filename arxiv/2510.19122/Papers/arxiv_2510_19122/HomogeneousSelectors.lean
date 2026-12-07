module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.ExponentialConeApprox
public import Papers.arxiv_2510_19122.DeterministicApprox
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Tactic.Ring

/-!
# Measurable Optimal Selectors and Uniform Distribution Helpers

Measurability, integrability, and canonical lexicographic `AEMeasurable` optimal-solution
selectors for `[SP]`, `[ECA-SP]`, and reduced `[DIMP-LP]` over uniform utility spaces, supporting
Theorem 1, Corollary 3, and Proposition 5 of Liu, Liu, and Qi (`arXiv:2510.19122v3`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `lt_of_hasLaw_uniformMeasure`, `ae_mem_Ioc_of_hasLaw_uniformMeasure`: support and non-degeneracy
  properties of random utilities with `TauCeti.Probability.uniformMeasure` laws.
- `aemeasurable_subsetValE`, `aemeasurable_objE_const`, `aemeasurable_objE_selector`,
  `aemeasurable_objE_isOptimalSP`, `integrable_objE_of_bdd`: `AEMeasurable` and `Integrable`
  lemmas for `objE` under measurable utility realizations and finite-policy selectors.
- `exists_aemeasurable_isOptimalSP`, `exists_aemeasurable_isOptimalECASP`,
  `exists_aemeasurable_isOptimalDIMPReduced`: canonical `AEMeasurable` optimal selectors via
  deterministic tie-breaking over binary feasible matrices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ProbabilityTheory unitInterval Topology

namespace Papers.arxiv_2510_19122

section MeasurableSelectors

variable {D S Ωu Ωξ : Type*}

/-- Any probability law equal to `uniformMeasure a b` forces `a < b`. -/
lemma lt_of_hasLaw_uniformMeasure [MeasurableSpace Ωu] {μu : Measure Ωu}
    [IsProbabilityMeasure μu] {X : Ωu → ℝ} {a b : ℝ}
    (hX : HasLaw X (TauCeti.Probability.uniformMeasure a b) μu) : a < b := by
  by_contra hba
  have hle : b ≤ a := le_of_not_gt hba
  have hzero : TauCeti.Probability.uniformMeasure a b = 0 :=
    TauCeti.Probability.uniformMeasure_eq_zero_of_le hle
  have huniv : (μu.map X) Set.univ = 1 := by
    rw [Measure.map_apply_of_aemeasurable hX.aemeasurable MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
  rw [hX.map_eq, hzero] at huniv
  norm_num at huniv

/-- A random variable distributed as `uniformMeasure a b` takes values in `(a, b]` a.e. -/
lemma ae_mem_Ioc_of_hasLaw_uniformMeasure [MeasurableSpace Ωu] {μu : Measure Ωu}
    {X : Ωu → ℝ} {a b : ℝ} (hX : HasLaw X (TauCeti.Probability.uniformMeasure a b) μu) :
    ∀ᵐ ω ∂μu, X ω ∈ Set.Ioc a b := by
  have h1 : ∀ᵐ y ∂(TauCeti.Probability.uniformMeasure a b), y ∈ Set.Ioc a b :=
    TauCeti.Probability.ae_mem_Ioc_uniformMeasure
  rw [← hX.map_eq] at h1
  exact (ae_map_iff hX.aemeasurable measurableSet_Ioc).mp h1

/-- Pointwise `Finset.sup'` over a finite nonempty index set preserves `AEMeasurable`. -/
lemma aemeasurable_finset_sup' {α Ωu : Type*} [MeasurableSpace Ωu] {μu : Measure Ωu}
    {s : Finset α} (hs : s.Nonempty) (f : α → Ωu → ℝ) (hf : ∀ a ∈ s, AEMeasurable (f a) μu) :
    AEMeasurable (fun ωu ↦ s.sup' hs (fun a ↦ f a ωu)) μu := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have heq : (fun ωu ↦ (Finset.cons a t ha).sup' ⟨a, Finset.mem_cons_self _ _⟩
        (fun x ↦ f x ωu)) = fun ωu ↦ max (f a ωu) (t.sup' ht (fun x ↦ f x ωu)) :=
      funext fun ωu ↦ by rw [Finset.sup'_cons]
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))

/-- `AEMeasurable` of `subsetValE (u ω) ξ μξ T i` in the random utility parameter `ω`. -/
lemma aemeasurable_subsetValE [MeasurableSpace Ωu] [MeasurableSpace Ωξ]
    {μu : Measure Ωu} {μξ : Measure Ωξ} [IsProbabilityMeasure μξ]
    {u : Ωu → D → S → ℝ} {p : D → S → unitInterval} {ξ : D → S → Ωξ → ℝ}
    (hu_meas : ∀ i j, AEMeasurable (fun ω ↦ u ω i j) μu)
    (hu_nn : ∀ i j, ∀ᵐ ω ∂μu, 0 ≤ u ω i j)
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μξ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μξ) (T : Finset S) (i : D) :
    AEMeasurable (fun ω ↦ subsetValE (u ω) ξ μξ T i) μu := by
  classical
  let F : Ωu → ℝ := fun ω ↦ ∑ A ∈ T.powerset,
    ((∏ j ∈ A, (p i j : ℝ)) * (∏ j ∈ T \ A, (1 - (p i j : ℝ)))) *
      (if hA : A.Nonempty then A.sup' hA (fun j ↦ u ω i j) else 0)
  have hF_meas : AEMeasurable F μu := by
    refine Finset.aemeasurable_fun_sum T.powerset fun A _ ↦ ?_
    refine AEMeasurable.const_mul ?_ _
    by_cases hA : A.Nonempty
    · simp only [hA, ↓reduceDIte]
      exact aemeasurable_finset_sup' hA (fun j ω ↦ u ω i j) fun j _ ↦ hu_meas i j
    · simp [hA]
  have hall_nn : ∀ᵐ ω ∂μu, ∀ j ∈ T, 0 ≤ u ω i j :=
    (ae_ball_iff T.countable_toSet).mpr fun j _ ↦ hu_nn i j
  have hae_eq : (fun ω ↦ subsetValE (u ω) ξ μξ T i) =ᵐ[μu] F := by
    filter_upwards [hall_nn] with ω hω
    have hpow' : subsetValE (u ω) ξ μξ T i =
        ∑ A ∈ T.powerset,
          ((∏ j ∈ A, (p i j : ℝ)) * (∏ j ∈ T \ A, (1 - (p i j : ℝ)))) *
            (if hA : A.Nonempty then A.sup' hA (fun j ↦ u ω i j) else 0) := by
      have hae_u : (fun ωξ ↦ subsetMaxUtil (u ω) ξ T i ωξ) =
          (fun ωξ ↦ subsetMaxUtil (fun i' j' ↦ if j' ∈ T then u ω i' j' else 0) ξ T i ωξ) := by
        ext ωξ
        simp only [subsetMaxUtil_def]
        refine Finset.fold_congr fun j hj ↦ ?_
        simp [hj]
      rw [subsetValE_def, hae_u, ← subsetValE_def]
      rw [subsetValE_eq_sum_powerset (fun j ↦ by by_cases hj : j ∈ T <;> simp [hj, hω])
        (hLaw i) (hIndep i) T]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      congr 1
      by_cases hne : A.Nonempty
      · simp only [hne, ↓reduceDIte]
        refine le_antisymm ?_ ?_
        · refine Finset.sup'_le hne _ fun j hj ↦ ?_
          simp only [Finset.mem_powerset.mp hA hj, ↓reduceIte]
          exact Finset.le_sup' (fun j ↦ u ω i j) hj
        · refine Finset.sup'_le hne _ fun j hj ↦ ?_
          exact le_of_eq_of_le (by simp [Finset.mem_powerset.mp hA hj])
            (Finset.le_sup' (fun j ↦ if j ∈ T then u ω i j else 0) hj)
      · simp [hne]
    exact hpow'
  exact hF_meas.congr hae_eq.symm

/-- `AEMeasurable` of `objE (u ω) ξ μξ x` for a fixed matrix `x`. -/
lemma aemeasurable_objE_const [Fintype D] [Fintype S] [MeasurableSpace Ωu]
    [MeasurableSpace Ωξ] {μu : Measure Ωu} {μξ : Measure Ωξ} [IsProbabilityMeasure μξ]
    {u : Ωu → D → S → ℝ} {p : D → S → unitInterval} {ξ : D → S → Ωξ → ℝ}
    (hu_meas : ∀ i j, AEMeasurable (fun ω ↦ u ω i j) μu)
    (hu_nn : ∀ i j, ∀ᵐ ω ∂μu, 0 ≤ u ω i j)
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μξ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μξ) (x : D → S → ℝ) :
    AEMeasurable (fun ω ↦ objE (u ω) ξ μξ x) μu :=
  Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    aemeasurable_subsetValE hu_meas hu_nn hLaw hIndep (activeSupSet x i) i

/-- `AEMeasurable` of `objE (u ω) ξ μξ (x ω)` for any measurable binary feasible selector `x`. -/
lemma aemeasurable_objE_selector [Fintype D] [Fintype S] [MeasurableSpace Ωu]
    [MeasurableSpace Ωξ] {μu : Measure Ωu} {μξ : Measure Ωξ} [IsProbabilityMeasure μξ]
    {θ : ℕ} {u : Ωu → D → S → ℝ} {p : D → S → unitInterval} {ξ : D → S → Ωξ → ℝ}
    (hu_meas : ∀ i j, AEMeasurable (fun ω ↦ u ω i j) μu)
    (hu_nn : ∀ i j, ∀ᵐ ω ∂μu, 0 ≤ u ω i j)
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μξ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μξ)
    {x : Ωu → D → S → ℝ} (hx_feas : ∀ ω, IsFeasibleRec θ (x ω))
    (hx_meas : ∀ i j, AEMeasurable (fun ω ↦ x ω i j) μu) :
    AEMeasurable (fun ω ↦ objE (u ω) ξ μξ (x ω)) μu := by
  classical
  let univP := (Finset.univ : Finset S).powerset
  have heq : ∀ ω : Ωu, objE (u ω) ξ μξ (x ω) =
      ∑ i : D, ∑ T ∈ univP,
        ((∏ j ∈ T, x ω i j) * (∏ j ∈ Finset.univ \ T, (1 - x ω i j))) *
          subsetValE (u ω) ξ μξ T i := by
    intro ω
    rw [objE_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [valE_eq_subsetValE]
    have hT_mem : activeSupSet (x ω) i ∈ univP := Finset.mem_powerset.mpr (Finset.subset_univ _)
    symm
    rw [Finset.sum_eq_single (activeSupSet (x ω) i)]
    · have hprod1 : ∏ j ∈ activeSupSet (x ω) i, x ω i j = 1 :=
        Finset.prod_eq_one fun j hj ↦ mem_activeSupSet_iff.mp hj
      have hprod2 : ∏ j ∈ Finset.univ \ activeSupSet (x ω) i, (1 - x ω i j) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hj_not : j ∉ activeSupSet (x ω) i := (Finset.mem_sdiff.mp hj).2
          have hxj : x ω i j = 0 := ((hx_feas ω).1 i j).resolve_right fun h1 ↦
            hj_not (mem_activeSupSet_iff.mpr h1)
          simp [hxj]
      simp [hprod1, hprod2]
    · intro T _ hne
      have h0 : (∏ j ∈ T, x ω i j) * (∏ j ∈ Finset.univ \ T, (1 - x ω i j)) = 0 := by
        by_cases hsub : T ⊆ activeSupSet (x ω) i
        · have hssub : T ⊂ activeSupSet (x ω) i := ssubset_of_subset_of_ne hsub hne
          obtain ⟨j, hjA, hjT⟩ := Finset.exists_of_ssubset hssub
          have hxj : x ω i j = 1 := mem_activeSupSet_iff.mp hjA
          have hj_diff : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hjT⟩
          have hprod0 : ∏ k ∈ Finset.univ \ T, (1 - x ω i k) = 0 :=
            Finset.prod_eq_zero hj_diff (by simp [hxj])
          simp [hprod0]
        · obtain ⟨j, hjT, hjA⟩ := Finset.not_subset.mp hsub
          have hxj : x ω i j = 0 := ((hx_feas ω).1 i j).resolve_right fun h1 ↦
            hjA (mem_activeSupSet_iff.mpr h1)
          have hprod0 : ∏ k ∈ T, x ω i k = 0 := Finset.prod_eq_zero hjT hxj
          simp [hprod0]
      simp [h0]
    · exact fun h ↦ False.elim (h hT_mem)
  simp_rw [heq]
  refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
  refine Finset.aemeasurable_fun_sum univP fun T _ ↦ ?_
  refine AEMeasurable.mul ?_ (aemeasurable_subsetValE hu_meas hu_nn hLaw hIndep T i)
  refine AEMeasurable.mul ?_ ?_
  · exact Finset.aemeasurable_fun_prod T fun j _ ↦ hx_meas i j
  · exact Finset.aemeasurable_fun_prod (Finset.univ \ T) fun j _ ↦
      aemeasurable_const.sub (hx_meas i j)

/-- For any pointwise `[SP]`-optimal choice `x_star`, `ωu ↦ objE (u ωu) ξ μξ (x_star ωu)` is
automatically `AEMeasurable` as the finite supremum over feasible binary matrices. -/
lemma aemeasurable_objE_isOptimalSP [Fintype D] [Fintype S] [MeasurableSpace Ωu]
    [MeasurableSpace Ωξ] {μu : Measure Ωu} {μξ : Measure Ωξ} [IsProbabilityMeasure μξ]
    (θ : ℕ) {u : Ωu → D → S → ℝ} {p : D → S → unitInterval} {ξ : D → S → Ωξ → ℝ}
    (hu_meas : ∀ i j, AEMeasurable (fun ω ↦ u ω i j) μu)
    (hu_nn : ∀ i j, ∀ᵐ ω ∂μu, 0 ≤ u ω i j)
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μξ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μξ)
    {x_star : Ωu → D → S → ℝ} (hx_star : ∀ ωu, IsOptimalSP θ (u ωu) ξ μξ (x_star ωu)) :
    AEMeasurable (fun ωu ↦ objE (u ωu) ξ μξ (x_star ωu)) μu := by
  classical
  let F : Finset (D → S → Bool) := Finset.univ.filter (fun b ↦ IsFeasibleRec θ (boolToRealMat b))
  have hFne : F.Nonempty := ⟨fun _ _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simp [boolToRealMat_apply]⟩⟩
  have hsup_eq : ∀ ωu : Ωu, objE (u ωu) ξ μξ (x_star ωu) =
      F.sup' hFne (fun b ↦ objE (u ωu) ξ μξ (boolToRealMat b)) := fun ωu ↦ by
    refine le_antisymm ?_ ?_
    · let b' := realToBoolMat (x_star ωu)
      have hb'_eq : boolToRealMat b' = x_star ωu := boolToRealMat_realToBoolMat (hx_star ωu).1.1
      have hb'_mem : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rw [hb'_eq]; exact (hx_star ωu).1⟩
      exact le_of_eq_of_le (by rw [hb'_eq])
        (Finset.le_sup' (fun b ↦ objE (u ωu) ξ μξ (boolToRealMat b)) hb'_mem)
    · refine Finset.sup'_le hFne _ fun b hb ↦ ?_
      exact (hx_star ωu).2 (boolToRealMat b) (Finset.mem_filter.mp hb).2
  simp_rw [hsup_eq]
  exact aemeasurable_finset_sup' hFne (fun b ωu ↦ objE (u ωu) ξ μξ (boolToRealMat b))
    fun b _ ↦ aemeasurable_objE_const hu_meas hu_nn hLaw hIndep (boolToRealMat b)

/-- Integrability of `ω ↦ objE (u ω) ξ μξ (x ω)` when utilities are bounded a.e. by `b i`. -/
lemma integrable_objE_of_bdd [Fintype D] [Fintype S] [MeasurableSpace Ωu]
    [MeasurableSpace Ωξ] {μu : Measure Ωu} [IsFiniteMeasure μu] {μξ : Measure Ωξ}
    [IsProbabilityMeasure μξ] {u : Ωu → D → S → ℝ} {p : D → S → unitInterval}
    {ξ : D → S → Ωξ → ℝ} {b : D → ℝ}
    (hu_bnd : ∀ i j, ∀ᵐ ω ∂μu, 0 ≤ u ω i j ∧ u ω i j ≤ b i)
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μξ)
    {x : Ωu → D → S → ℝ} (hx_meas : AEMeasurable (fun ω ↦ objE (u ω) ξ μξ (x ω)) μu) :
    Integrable (fun ω ↦ objE (u ω) ξ μξ (x ω)) μu := by
  have hall : ∀ᵐ ω ∂μu, ∀ i : D, ∀ j : S, 0 ≤ u ω i j ∧ u ω i j ≤ b i := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact hu_bnd i j
  let B : ℝ := ∑ i : D, max (b i) 0
  refine Integrable.of_bound hx_meas.aestronglyMeasurable B ?_
  filter_upwards [hall] with ω hω
  have hobj_nn : 0 ≤ objE (u ω) ξ μξ (x ω) := by
    rw [objE_def]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    rw [valE_def]
    exact integral_nonneg fun ωξ ↦ by
      rw [demandMaxUtil_def]
      exact subsetMaxUtil_nonneg _ _ _ _ _
  have hobj_le : objE (u ω) ξ μξ (x ω) ≤ B := by
    rw [objE_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [valE_def]
    have hae_ξ : ∀ᵐ ωξ ∂μξ, demandMaxUtil (u ω) ξ (x ω) i ωξ ≤ max (b i) 0 := by
      have hξ := (ae_ball_iff (activeSupSet (x ω) i).countable_toSet).mpr
        fun j _ ↦ ae_zero_or_one_of_hasLaw_bernoulli (hLaw i j)
      filter_upwards [hξ] with ωξ hωξ
      rw [demandMaxUtil_def, subsetMaxUtil_le_iff]
      refine ⟨le_max_right _ _, fun j hj ↦ ?_⟩
      rcases hωξ j hj with h0 | h1
      · simp [h0]
      · simp only [h1, mul_one]
        exact (hω i j).2.trans (le_max_left _ _)
    have hint := integral_mono_ae (integrable_subsetMaxUtil (hLaw i) (activeSupSet (x ω) i))
      (integrable_const (max (b i) 0)) hae_ξ
    simpa [valE_def, demandMaxUtil_def] using hint
  rw [Real.norm_of_nonneg hobj_nn]
  exact hobj_le

private lemma exists_aemeasurable_argmax [MeasurableSpace Ωu] {μu : Measure Ωu} {n : ℕ}
    (hn : 0 < n) (f : Fin n → Ωu → ℝ) (hf : ∀ k, AEMeasurable (f k) μu) :
    ∃ idx : Ωu → Fin n,
      (∀ k : Fin n, NullMeasurableSet {ω | idx ω = k} μu) ∧
      (∀ ω : Ωu, ∀ k : Fin n, f k ω ≤ f (idx ω) ω) := by
  classical
  have hS_ne : ∀ ω : Ωu,
      (Finset.univ.filter fun k : Fin n ↦ ∀ k' : Fin n, f k' ω ≤ f k ω).Nonempty := by
    intro ω
    obtain ⟨kstar, _, hkmax⟩ :=
      Finset.exists_max_image (Finset.univ : Finset (Fin n)) (fun k ↦ f k ω)
        (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
    exact ⟨kstar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k' ↦ hkmax k' (Finset.mem_univ _)⟩⟩
  let idx : Ωu → Fin n := fun ω ↦
    (Finset.univ.filter fun k : Fin n ↦ ∀ k' : Fin n, f k' ω ≤ f k ω).min' (hS_ne ω)
  have hmax_set : ∀ k : Fin n,
      NullMeasurableSet {ω | ∀ k' : Fin n, f k' ω ≤ f k ω} μu := by
    intro k
    have heq : {ω | ∀ k' : Fin n, f k' ω ≤ f k ω} = ⋂ k' : Fin n, {ω | f k' ω ≤ f k ω} := by
      ext ω; simp
    rw [heq]
    refine NullMeasurableSet.iInter fun k' ↦ ?_
    exact nullMeasurableSet_le (hf k') (hf k)
  refine ⟨idx, fun k ↦ ?_, fun ω k' ↦ ?_⟩
  · have heq : {ω | idx ω = k} =
        {ω | ∀ j : Fin n, f j ω ≤ f k ω} ∩
          ⋂ r ∈ Finset.Iio k, {ω | ∀ j : Fin n, f j ω ≤ f r ω}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Iio,
        Set.mem_compl_iff]
      constructor
      · intro hidx
        have hmem : k ∈ Finset.univ.filter fun m : Fin n ↦ ∀ j : Fin n, f j ω ≤ f m ω := by
          rw [← hidx]
          exact Finset.min'_mem _ (hS_ne ω)
        refine ⟨(Finset.mem_filter.mp hmem).2, fun r hr hrmax ↦ ?_⟩
        have hrmem : r ∈ Finset.univ.filter fun m : Fin n ↦ ∀ j : Fin n, f j ω ≤ f m ω :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrmax⟩
        have hle : idx ω ≤ r := Finset.min'_le _ r hrmem
        rw [hidx] at hle
        exact not_le_of_gt hr hle
      · rintro ⟨hkmax, hnot_lt⟩
        have hkmem : k ∈ Finset.univ.filter fun m : Fin n ↦ ∀ j : Fin n, f j ω ≤ f m ω :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkmax⟩
        refine le_antisymm (Finset.min'_le _ k hkmem) ?_
        by_contra hlt
        push Not at hlt
        have hmin_mem := Finset.min'_mem _ (hS_ne ω)
        exact hnot_lt (idx ω) hlt (Finset.mem_filter.mp hmin_mem).2
    rw [heq]
    refine (hmax_set k).inter (NullMeasurableSet.iInter fun r ↦ NullMeasurableSet.iInter fun _ ↦
      (hmax_set r).compl)
  · have hmem := Finset.min'_mem _ (hS_ne ω)
    exact (Finset.mem_filter.mp hmem).2 k'

/-- Existence of an `AEMeasurable` optimal `[SP]` selector `x_star : Ωu → D → S → ℝ`. -/
theorem exists_aemeasurable_isOptimalSP [Fintype D] [Fintype S] [MeasurableSpace Ωu]
    [MeasurableSpace Ωξ] {μu : Measure Ωu} {μξ : Measure Ωξ} [IsProbabilityMeasure μξ]
    (θ : ℕ) {u : Ωu → D → S → ℝ} {p : D → S → unitInterval} {ξ : D → S → Ωξ → ℝ}
    (hu_meas : ∀ i j, AEMeasurable (fun ω ↦ u ω i j) μu)
    (hu_nn : ∀ i j, ∀ᵐ ω ∂μu, 0 ≤ u ω i j)
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μξ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μξ) :
    ∃ x_star : Ωu → D → S → ℝ,
      (∀ ω, IsOptimalSP θ (u ω) ξ μξ (x_star ω)) ∧
      (∀ i j, AEMeasurable (fun ω ↦ x_star ω i j) μu) := by
  classical
  let F : Finset (D → S → Bool) := Finset.univ.filter (fun b ↦ IsFeasibleRec θ (boolToRealMat b))
  have hFne : F.Nonempty := ⟨fun _ _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simp [boolToRealMat_apply]⟩⟩
  have hFpos : 0 < F.card := Finset.card_pos.mpr hFne
  let eF : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let objF : Fin F.card → Ωu → ℝ := fun k ω ↦ objE (u ω) ξ μξ (boolToRealMat (eF k).1)
  have hobj_meas : ∀ k, AEMeasurable (objF k) μu := fun k ↦
    aemeasurable_objE_const hu_meas hu_nn hLaw hIndep (boolToRealMat (eF k).1)
  obtain ⟨idx, hidx_meas, hidx_max⟩ := exists_aemeasurable_argmax hFpos objF hobj_meas
  let x_star : Ωu → D → S → ℝ := fun ω ↦ boolToRealMat (eF (idx ω)).1
  refine ⟨x_star, fun ω ↦ ⟨(Finset.mem_filter.mp (eF (idx ω)).2).2, fun x' hx' ↦ ?_⟩,
    fun i j ↦ ?_⟩
  · let b' := realToBoolMat x'
    have hb'_eq : boolToRealMat b' = x' := boolToRealMat_realToBoolMat hx'.1
    have hb'_mem : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hb'_eq]⟩
    simpa [x_star, objF, hb'_eq] using hidx_max ω (eF.symm ⟨b', hb'_mem⟩)
  · have heq : (fun ω ↦ x_star ω i j) = fun ω ↦
        ∑ k : Fin F.card, {ω' | idx ω' = k}.indicator (fun _ ↦ boolToRealMat (eF k).1 i j) ω := by
      ext ω
      rw [Finset.sum_eq_single (idx ω)]
      · simp [x_star]
      · intro k _ hne; simp [Set.indicator, hne.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [heq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      aemeasurable_const.indicator₀ (hidx_meas k)

/-- Existence of an `AEMeasurable` optimal `[ECA-SP]` selector `(xA, Y, Z)` when `|D| ≤ |S|`. -/
theorem exists_aemeasurable_isOptimalECASP [Fintype D] [Fintype S] [MeasurableSpace Ωu]
    {μu : Measure Ωu} (hcard : Fintype.card D ≤ Fintype.card S) {θ : ℕ} (hθ : 1 ≤ θ)
    {τ : ℝ} (hτ : 0 < τ) {u : Ωu → D → S → ℝ} {p : D → S → unitInterval}
    (hp : ∀ i j, 0 < (p i j : ℝ)) (hu_meas : ∀ i j, AEMeasurable (fun ω ↦ u ω i j) μu) :
    ∃ (xA : Ωu → D → S → ℝ) (Y Z : Ωu → D → ℝ),
      (∀ ω, IsOptimalECASP τ θ (u ω) (fun i j ↦ (p i j : ℝ)) (xA ω) (Y ω) (Z ω)) ∧
      (∀ i j, AEMeasurable (fun ω ↦ xA ω i j) μu) := by
  classical
  let F : Finset (D → S → Bool) := Finset.univ.filter (fun b ↦
    IsFeasibleRec θ (boolToRealMat b) ∧ ∀ i : D, (activeSupSet (boolToRealMat b) i).Nonempty)
  have hFne : F.Nonempty := by
    let eD := Fintype.equivFin D
    let eS := Fintype.equivFin S
    let f : D → S := fun i ↦ eS.symm (Fin.castLE hcard (eD i))
    have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
      eD.injective (Fin.castLE_injective hcard (eS.symm.injective h))
    let b₀ : D → S → Bool := fun i j ↦ decide (j = f i)
    refine ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩,
      fun i ↦ ⟨f i, mem_activeSupSet_iff.mpr (by simp [boolToRealMat_apply, b₀])⟩⟩⟩
    · rw [boolToRealMat_apply]; dsimp [b₀]; split_ifs <;> simp
    · simp only [boolToRealMat_apply, b₀, decide_eq_true_eq]
      rw [Finset.sum_ite_eq']
      simpa [Finset.mem_univ] using (by exact_mod_cast hθ : (1 : ℝ) ≤ (θ : ℝ))
    · have hle : ∑ i : D, boolToRealMat b₀ i j ≤ ∑ i : D, (if f i = j then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [boolToRealMat_apply]; dsimp [b₀]
          by_cases h : j = f i <;> simp [h, eq_comm]
      have hcard1 : (Finset.univ.filter fun i : D ↦ f i = j).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro i₁ hi₁ i₂ hi₂
        exact hf_inj ((Finset.mem_filter.mp hi₁).2.trans (Finset.mem_filter.mp hi₂).2.symm)
      calc
        ∑ i : D, boolToRealMat b₀ i j ≤ ∑ i : D, (if f i = j then (1 : ℝ) else 0) := hle
        _ = ((Finset.univ.filter fun i : D ↦ f i = j).card : ℝ) := by rw [Finset.sum_boole]
        _ ≤ 1 := by exact_mod_cast hcard1
  have hFpos : 0 < F.card := Finset.card_pos.mpr hFne
  let eF : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let objF : Fin F.card → Ωu → ℝ := fun k ω ↦
    objA τ (u ω) (fun i j ↦ (p i j : ℝ)) (boolToRealMat (eF k).1)
  have hobj_meas : ∀ k, AEMeasurable (objF k) μu := fun k ↦ by
    refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    refine AEMeasurable.const_mul ?_ τ
    refine Real.measurable_log.comp_aemeasurable ?_
    exact Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
      ((Real.measurable_exp.comp_aemeasurable ((hu_meas i j).div_const τ)).const_mul
        (p i j : ℝ)).mul_const (boolToRealMat (eF k).1 i j)
        |>.congr (Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_def]; simp only [div_eq_mul_inv]; ring)
  obtain ⟨idx, hidx_meas, hidx_max⟩ := exists_aemeasurable_argmax hFpos objF hobj_meas
  let xA : Ωu → D → S → ℝ := fun ω ↦ boolToRealMat (eF (idx ω)).1
  let Y : Ωu → D → ℝ := fun ω i ↦ ∑ j : S, Real.exp (u ω i j / τ) * (p i j : ℝ) * xA ω i j
  let Z : Ωu → D → ℝ := fun ω i ↦ Real.log (Y ω i)
  have hfeas_asp : ∀ (ω : Ωu) (b : D → S → Bool), b ∈ F →
      IsFeasibleASPEps 0 θ (u ω) (fun i j ↦ (p i j : ℝ)) (boolToRealMat b) τ := by
    intro ω b hb
    have hmem := (Finset.mem_filter.mp hb).2
    refine ⟨hmem.1, fun i ↦ ?_⟩
    obtain ⟨j₀, hj₀⟩ := hmem.2 i
    have hxj0 : boolToRealMat b i j₀ = 1 := mem_activeSupSet_iff.mp hj₀
    have hterm_pos : 0 < Real.exp (u ω i j₀ / τ) * (p i j₀ : ℝ) * boolToRealMat b i j₀ := by
      rw [hxj0, mul_one]; exact mul_pos (Real.exp_pos _) (hp i j₀)
    have hsum_pos : 0 < ∑ j : S, Real.exp (u ω i j / τ) * (p i j : ℝ) * boolToRealMat b i j :=
      hterm_pos.trans_le (Finset.single_le_sum
        (f := fun j ↦ Real.exp (u ω i j / τ) * (p i j : ℝ) * boolToRealMat b i j)
        (fun j _ ↦ mul_nonneg (mul_nonneg (Real.exp_nonneg _)
          (p i j).2.1) (hmem.1.nonneg i j)) (Finset.mem_univ j₀))
    simpa [add_zero] using hsum_pos
  refine ⟨xA, Y, Z, fun ω ↦ ?_, fun i j ↦ ?_⟩
  · have hopt_asp : IsOptimalASP τ θ (u ω) (fun i j ↦ (p i j : ℝ)) (xA ω) := by
      refine ⟨hfeas_asp ω _ (eF (idx ω)).2, fun x' hx' ↦ ?_⟩
      let b' := realToBoolMat x'
      have hb'_eq : boolToRealMat b' = x' := boolToRealMat_realToBoolMat hx'.1.1
      have hact' : ∀ i : D, (activeSupSet (boolToRealMat b') i).Nonempty := fun i ↦ by
        by_contra hemp
        have hemp' : activeSupSet x' i = ∅ := by
          rw [← hb'_eq]; exact Finset.not_nonempty_iff_eq_empty.mp hemp
        have hx0 : ∀ j : S, x' i j = 0 := fun j ↦ (hx'.1.1 i j).resolve_right fun h1 ↦ by
          have hm := mem_activeSupSet_iff.mpr h1
          rw [hemp'] at hm
          exact Finset.notMem_empty j hm
        have hpos := hx'.2 i
        simp [hx0] at hpos
      have hb'_mem : b' ∈ F :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb'_eq]; exact hx'.1, hact'⟩
      simpa [xA, objF, hb'_eq] using hidx_max ω (eF.symm ⟨b', hb'_mem⟩)
    exact (isOptimalECASP_iff_isOptimalASP hτ).mpr ⟨hopt_asp, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · have heq : (fun ω ↦ xA ω i j) = fun ω ↦
        ∑ k : Fin F.card, {ω' | idx ω' = k}.indicator (fun _ ↦ boolToRealMat (eF k).1 i j) ω := by
      ext ω
      rw [Finset.sum_eq_single (idx ω)]
      · simp [xA]
      · intro k _ hne; simp [Set.indicator, hne.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [heq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      aemeasurable_const.indicator₀ (hidx_meas k)

/-- Existence of an `AEMeasurable` reduced `[DIMP-LP]` selector `xM : Ωu → D → S → ℝ`. -/
theorem exists_aemeasurable_isOptimalDIMPReduced [Fintype D] [Fintype S] [MeasurableSpace Ωu]
    {μu : Measure Ωu} {θ : ℕ} (hθ : 1 ≤ θ) {u : Ωu → D → S → ℝ} {p : D → S → unitInterval}
    (hu_meas : ∀ i j, AEMeasurable (fun ω ↦ u ω i j) μu)
    (hu_nn : ∀ i j, ∀ ω, 0 ≤ u ω i j) :
    ∃ xM : Ωu → D → S → ℝ,
      (∀ ω, IsOptimalDIMPReduced θ (u ω) (fun i j ↦ (p i j : ℝ)) (xM ω)) ∧
      (∀ i j, AEMeasurable (fun ω ↦ xM ω i j) μu) := by
  classical
  let F : Finset (D → S → Bool) := Finset.univ.filter (fun b ↦ IsFeasibleRec 1 (boolToRealMat b))
  have hFne : F.Nonempty := ⟨fun _ _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simp [boolToRealMat_apply]⟩⟩
  have hFpos : 0 < F.card := Finset.card_pos.mpr hFne
  let eF : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let objF : Fin F.card → Ωu → ℝ := fun k ω ↦
    objDAP (u ω) (fun i j ↦ (p i j : ℝ)) (boolToRealMat (eF k).1)
  have hobj_meas : ∀ k, AEMeasurable (objF k) μu := fun k ↦
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦
        ((hu_meas i j).const_mul (p i j : ℝ)).mul_const (boolToRealMat (eF k).1 i j) |>.congr
          (Eventually.of_forall fun ω ↦ by ring)
  obtain ⟨idx, hidx_meas, hidx_max⟩ := exists_aemeasurable_argmax hFpos objF hobj_meas
  let xM : Ωu → D → S → ℝ := fun ω ↦ boolToRealMat (eF (idx ω)).1
  refine ⟨xM, fun ω ↦ ?_, fun i j ↦ ?_⟩
  · have hdap : IsOptimalDAP 1 (u ω) (fun i j ↦ (p i j : ℝ)) (xM ω) := by
      refine ⟨(Finset.mem_filter.mp (eF (idx ω)).2).2, fun x' hx' ↦ ?_⟩
      let b' := realToBoolMat x'
      have hb'_eq : boolToRealMat b' = x' := boolToRealMat_realToBoolMat hx'.1
      have hb'_mem : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hb'_eq]⟩
      simpa [xM, objF, hb'_eq] using hidx_max ω (eF.symm ⟨b', hb'_mem⟩)
    exact (isOptimalDIMPReduced_iff_isOptimalDAP_one hθ
      (fun i j ↦ mul_nonneg (p i j).2.1 (hu_nn i j ω))).mpr hdap
  · have heq : (fun ω ↦ xM ω i j) = fun ω ↦
        ∑ k : Fin F.card, {ω' | idx ω' = k}.indicator (fun _ ↦ boolToRealMat (eF k).1 i j) ω := by
      ext ω
      rw [Finset.sum_eq_single (idx ω)]
      · simp [xM]
      · intro k _ hne; simp [Set.indicator, hne.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [heq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      aemeasurable_const.indicator₀ (hidx_meas k)

end MeasurableSelectors

end Papers.arxiv_2510_19122
