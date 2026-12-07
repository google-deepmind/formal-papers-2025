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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2510_19122.DeterministicApprox
public import Papers.arxiv_2510_19122.ExponentialConeApprox
public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.HomogeneousSelectors
public import Papers.arxiv_2510_19122.PerformanceBounds
public import Papers.arxiv_2510_19122.SupplyScarceStructure
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Unreduced `[DIMP]` (Proposition 2) and Supply-Scarce `[ECA-SP]_ε`

Compiling counterexamples on canonical carriers satisfying every standing assumption of Liu, Liu,
and Qi (`arXiv:2510.19122v3`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **`[DIMP]` vs `[DIMP-LP]` optimal solution sets (`Proposition 2`, Section 3.2.2)**:
   - `dimp_objE_and_prop2_counterexample`: exhibits a genuine `1 × 4` instance (`θ = 4`,
     `p₀ = 1/2`, `u ≡ 1 ∈ [1, 6/5]`) where `xFull ≡ 1` is simultaneously optimal for `[DIMP]` and
     `[SP]` yet violates `IsFeasibleRec 1`, attains `objE > |D| * p₀ * b`, and has
     `approxGap = 0`, refuting the unreduced `[DIMP]` form of Proposition 2 (`prop_dapnew` without
     `IsFeasibleRec 1`). (The `[DIMP]` Proposition 5 counterexample `dimp_prop5_counterexample` is
     proved in `ErrataDominance.lean`.)
2. **Supply-scarce `|S| < |D|` (`⌊γ⌋ = 0`) `[ECA-SP]` and `[ECA-SP]_ε` (`Remark 2`, Section 3.3)**:
   - `unshifted_ecasp_infeasible_of_card_lt`: links `not_exists_isFeasibleECASP_of_card_lt`, showing
     unshifted `[ECA-SP]` has empty feasible set whenever `|S| < |D|`.
   - `supply_scarce_theta_one_shift_counterexample`: exhibits a `3 × 2` instance (`θ = 1`,
     `p₀ = ε = 99/100`, `τ = 1`) where the Remark 2 shifted optimum `xA` satisfies
     `objE xA < objE x_star` and `1 - p₀ < approxGap`, refuting literal exactness / paper gap
     bounds at `θ = 1`, `|S| < |D|`, `ε = p₀` in `Corollary 3`, `Theorem 2`, and `Corollary 4`.
3. **Shared measure and selector lemmas (`piBer_hasLaw`, `measure_pi_uniform_slice_le`,
   `valE_pair_eq`, `dimp_best_selector_exists`)**: helper lemmas supporting `ErrataDominance.lean`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ProbabilityTheory unitInterval Topology

namespace Papers.arxiv_2510_19122

section SelectorSupport

private lemma fold_max_nonneg_ea {α : Type*} (T : Finset α) (f : α → ℝ) :
    0 ≤ T.fold max 0 f := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

private lemma le_fold_max_of_mem_ea {α : Type*} (T : Finset α) (f : α → ℝ) {a : α}
    (ha : a ∈ T) : f a ≤ T.fold max 0 f := by
  classical
  induction T using Finset.induction with
  | empty => cases ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih has)

private lemma fold_max_eq_max_insert_ea {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℝ)
    (a : α) : (insert a T).fold max 0 f = max (f a) (T.fold max 0 f) := by
  by_cases ha : a ∈ T
  · rw [Finset.insert_eq_of_mem ha]
    exact (max_eq_right (le_fold_max_of_mem_ea T f ha)).symm
  · exact Finset.fold_insert ha

private lemma measurable_fold_max_ea {α Ω : Type*} [MeasurableSpace Ω] (T : Finset α)
    (f : α → Ω → ℝ) (hf : ∀ a ∈ T, Measurable (f a)) :
    Measurable (fun ω ↦ T.fold max 0 (fun a ↦ f a ω)) := by
  classical
  induction T using Finset.induction with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [fold_max_eq_max_insert_ea]
    exact (hf a (Finset.mem_insert_self a s)).max
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma instProb_uniform_ea {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure a b) :=
  ⟨by
    rw [TauCeti.Probability.uniformMeasure_apply, Set.univ_inter, Real.volume_Ioc,
      ENNReal.inv_mul_cancel (by simp [hab]) ENNReal.ofReal_ne_top]⟩

/-- Coordinate projection law on a product Bernoulli(`p₀`) space `D × S → ℝ`. -/
lemma piBer_hasLaw {D S : Type*} [Fintype D] [Fintype S] (p₀ : unitInterval) (i : D) (j : S) :
    HasLaw (fun ω : D × S → ℝ ↦ ω (i, j)) Ber((1 : ℝ), 0, p₀)
      (Measure.pi (fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀))) :=
  ⟨(measurable_pi_apply (i, j)).aemeasurable,
    (measurePreserving_eval (fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀)) (i, j)).map_eq⟩

/-- Row-wise mutual independence of coordinates on a product Bernoulli(`p₀`) space. -/
lemma piBer_iIndepRow {D S : Type*} [Fintype D] [Fintype S] (p₀ : unitInterval) (i : D) :
    iIndepFun (fun (j : S) (ω : D × S → ℝ) ↦ ω (i, j))
      (Measure.pi (fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀))) := by
  have hinj : Function.Injective (fun j : S ↦ (i, j)) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).2
  exact (iIndepFun_pi (fun _ : D × S ↦ aemeasurable_id)).precomp hinj

/-- Coordinate projection law on a product uniform measure space `D × S → ℝ`. -/
lemma piUniform_hasLaw {D S : Type*} [Fintype D] [Fintype S] {a b : D → ℝ}
    (hab : ∀ i, a i < b i) (i : D) (j : S) :
    HasLaw (fun ω : D × S → ℝ ↦ ω (i, j)) (TauCeti.Probability.uniformMeasure (a i) (b i))
      (Measure.pi (fun e : D × S ↦ TauCeti.Probability.uniformMeasure (a e.1) (b e.1))) := by
  have : ∀ e : D × S, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a e.1) (b e.1)) :=
    fun e ↦ instProb_uniform_ea (hab e.1)
  exact ⟨(measurable_pi_apply (i, j)).aemeasurable,
    (measurePreserving_eval
      (fun e : D × S ↦ TauCeti.Probability.uniformMeasure (a e.1) (b e.1)) (i, j)).map_eq⟩

/-- Row-wise mutual independence of coordinates on a product uniform measure space. -/
lemma piUniform_iIndepRow {D S : Type*} [Fintype D] [Fintype S] {a b : D → ℝ}
    (hab : ∀ i, a i < b i) (i : D) :
    iIndepFun (fun (j : S) (ω : D × S → ℝ) ↦ ω (i, j))
      (Measure.pi (fun e : D × S ↦ TauCeti.Probability.uniformMeasure (a e.1) (b e.1))) := by
  have : ∀ e : D × S, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a e.1) (b e.1)) :=
    fun e ↦ instProb_uniform_ea (hab e.1)
  have hinj : Function.Injective (fun j : S ↦ (i, j)) :=
    fun _ _ h ↦ (Prod.ext_iff.mp h).2
  exact (iIndepFun_pi (fun _ : D × S ↦ aemeasurable_id)).precomp hinj

/-- Slab probability bound under a product of uniform distributions: the probability that a linear
combination `ω e + ∑ i ≠ e, sgn i * ω i` lies in `[-δ, δ]` is at most `2 * δ / (b e - a e)`. -/
lemma measure_pi_uniform_slice_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b : ι → ℝ} (hab : ∀ i, a i < b i) (e : ι) (sgn : ι → ℝ) {δ : ℝ} (_hδ : 0 ≤ δ) :
    let μ : Measure (ι → ℝ) := Measure.pi (fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i))
    μ {ω : ι → ℝ | |ω e + ∑ i ∈ Finset.univ.erase e, sgn i * ω i| ≤ δ} ≤
      ENNReal.ofReal (2 * δ / (b e - a e)) := by
  intro μ
  have : ∀ i, IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (a i) (b i)) :=
    fun i ↦ instProb_uniform_ea (hab i)
  have hIndepAll : iIndepFun (fun i (ω : ι → ℝ) ↦ ω i) μ :=
    iIndepFun_pi (fun _ ↦ aemeasurable_id)
  let S : Finset ι := {e}
  let T : Finset ι := Finset.univ.erase e
  have hdisj : Disjoint S T := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase e _)
  have hST : (fun ω : ι → ℝ ↦ fun (i : S) ↦ ω i.1) ⟂ᵢ[μ]
      (fun ω : ι → ℝ ↦ fun (i : T) ↦ ω i.1) :=
    hIndepAll.indepFun_finset S T hdisj (fun i ↦ measurable_pi_apply i)
  let X : (ι → ℝ) → ℝ := fun ω ↦ ω e
  let Y : (ι → ℝ) → ℝ := fun ω ↦ - (∑ i ∈ Finset.univ.erase e, sgn i * ω i)
  let fX : (S → ℝ) → ℝ := fun v ↦ v ⟨e, Finset.mem_singleton_self e⟩
  let fY : (T → ℝ) → ℝ := fun v ↦ - (∑ i : T, sgn i.1 * v i)
  have hfX : Measurable fX := measurable_pi_apply _
  have hfY : Measurable fY :=
    (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul (measurable_pi_apply i)).neg
  have hXeq : X = fX ∘ (fun ω i ↦ ω i.1) := rfl
  have hYeq : Y = fY ∘ (fun ω i ↦ ω i.1) := by
    ext ω; simp only [Function.comp_apply, Y, fY, T]; congr 1
    rw [← Finset.sum_coe_sort (Finset.univ.erase e)]
  have hXY : X ⟂ᵢ[μ] Y := by rw [hXeq, hYeq]; exact hST.comp hfX hfY
  have hmX : Measurable X := measurable_pi_apply e
  have hmY : Measurable Y :=
    (Finset.measurable_sum T fun i _ ↦ measurable_const.mul (measurable_pi_apply i)).neg
  have hmapXY := (indepFun_iff_map_prod_eq_prod_map_map hmX.aemeasurable hmY.aemeasurable).mp hXY
  have hLawX : μ.map X = TauCeti.Probability.uniformMeasure (a e) (b e) :=
    (measurePreserving_eval (fun i ↦ TauCeti.Probability.uniformMeasure (a i) (b i)) e).map_eq
  let A : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - p.2| ≤ δ}
  have hA : MeasurableSet A :=
    measurableSet_le (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
      measurable_const
  have hpre : {ω : ι → ℝ | |ω e + ∑ i ∈ Finset.univ.erase e, sgn i * ω i| ≤ δ} =
      (fun ω ↦ (X ω, Y ω)) ⁻¹' A := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage, A, X, Y, sub_neg_eq_add]
  have hmXY : Measurable (fun ω ↦ (X ω, Y ω)) := hmX.prodMk hmY
  rw [hpre, ← Measure.map_apply hmXY hA, hmapXY, Measure.prod_apply_symm hA, hLawX]
  have hslice : ∀ y : ℝ,
      TauCeti.Probability.uniformMeasure (a e) (b e) ((fun x ↦ (x, y)) ⁻¹' A) ≤
        ENNReal.ofReal (2 * δ / (b e - a e)) := fun y ↦ by
    have hset : (fun x : ℝ ↦ (x, y)) ⁻¹' A = Set.Icc (y - δ) (y + δ) := by
      ext x; simp only [Set.mem_preimage, A, Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      constructor <;> intro h <;> constructor <;> linarith
    rw [hset, TauCeti.Probability.uniformMeasure_apply]
    have hvol : MeasureTheory.volume (Set.Icc (y - δ) (y + δ) ∩ Set.Ioc (a e) (b e)) ≤
        ENNReal.ofReal (2 * δ) :=
      (measure_mono Set.inter_subset_left).trans_eq (by rw [Real.volume_Icc]; ring_nf)
    calc (ENNReal.ofReal (b e - a e))⁻¹ *
          MeasureTheory.volume (Set.Icc (y - δ) (y + δ) ∩ Set.Ioc (a e) (b e))
        ≤ (ENNReal.ofReal (b e - a e))⁻¹ * ENNReal.ofReal (2 * δ) :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = ENNReal.ofReal (2 * δ / (b e - a e)) := by
          rw [← ENNReal.ofReal_inv_of_pos (sub_pos.mpr (hab e)),
            ← ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr (hab e)).le),
            mul_comm, ← div_eq_mul_inv]
  calc ∫⁻ y, TauCeti.Probability.uniformMeasure (a e) (b e) ((fun x ↦ (x, y)) ⁻¹' A) ∂(μ.map Y)
      ≤ ∫⁻ _, ENNReal.ofReal (2 * δ / (b e - a e)) ∂(μ.map Y) := lintegral_mono hslice
    _ = ENNReal.ofReal (2 * δ / (b e - a e)) := by
        rw [lintegral_const, Measure.map_apply hmY MeasurableSet.univ, Set.preimage_univ,
          measure_univ, mul_one]

/-- Exact expected recourse utility of a two-supplier active set `{j₁, j₂}` with `u i j₂ ≤ u i j₁`
under independent homogeneous Bernoulli(`p₀`) acceptances. -/
lemma valE_pair_eq {D S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Ω]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {i : D} {j₁ j₂ : S} (hne : j₁ ≠ j₂) (h0 : 0 ≤ u i j₂) (hle : u i j₂ ≤ u i j₁)
    {p₀ : unitInterval} (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x : D → S → ℝ} (hact : activeSupSet x i = {j₁, j₂}) :
    valE u ξ μ x i = (p₀ : ℝ) * u i j₁ + (1 - (p₀ : ℝ)) * (p₀ : ℝ) * u i j₂ := by
  let T : Finset S := {j₁, j₂}
  have hj1 : j₁ ∈ T := Finset.mem_insert_self j₁ {j₂}
  have hT_er : T.erase j₁ = {j₂} := by
    ext k; simp only [T, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hk1, h⟩ ↦ h.resolve_left hk1, fun h ↦ by subst h; exact ⟨hne.symm, Or.inr rfl⟩⟩
  let u' : D → S → ℝ := fun i' k ↦ if k ∈ T then u i' k else 0
  have hu' : ∀ j, 0 ≤ u' i j := fun j ↦ by
    by_cases hj : j ∈ T
    · simp only [u', hj, ↓reduceIte]
      rcases Finset.mem_insert.mp hj with rfl | h2
      · exact h0.trans hle
      · rw [Finset.mem_singleton.mp h2]; exact h0
    · simp [u', hj]
  have hae : subsetValE u ξ μ T i = subsetValE u' ξ μ T i := by
    simp only [subsetValE_def]
    congr 1; ext ω; simp only [subsetMaxUtil_def]
    exact Finset.fold_congr fun j hj ↦ by simp [u', hj]
  have hpeel1 := subsetValE_eq_peel (u := u') (p := fun _ _ ↦ p₀) hu' hLaw hIndep hj1 fun j hj ↦ by
    simp only [u', hj, ↓reduceIte, hj1]
    rcases Finset.mem_insert.mp hj with rfl | h2
    · exact le_rfl
    · rw [Finset.mem_singleton.mp h2]; exact hle
  have hempty : subsetValE u' ξ μ ∅ i = 0 := by
    simp [subsetValE_def, subsetMaxUtil_def]
  have hpeel2 : subsetValE u' ξ μ (T.erase j₁) i = (p₀ : ℝ) * u i j₂ := by
    have hj2T : j₂ ∈ T := by simp [T]
    rw [hT_er]
    have hp2 := subsetValE_eq_peel (u := u') (p := fun _ _ ↦ p₀) hu' hLaw hIndep
      (Finset.mem_singleton_self j₂) fun j hj ↦ by rw [Finset.mem_singleton.mp hj]
    rw [Finset.erase_singleton, hempty, mul_zero, add_zero] at hp2
    simpa [u', hj2T] using hp2
  rw [valE_eq_subsetValE, hact]
  change subsetValE u ξ μ T i = _
  rw [hae, hpeel1, hpeel2]
  simp only [u', hj1, ↓reduceIte]
  ring

private lemma valE_singleton_eq {D S Ω : Type*} [Fintype S] [MeasurableSpace Ω]
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {i : D} {j₀ : S} (h0 : 0 ≤ u i j₀) {p₀ : unitInterval}
    (hLaw : ∀ j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ)
    (hIndep : iIndepFun (fun j ω ↦ ξ i j ω) μ)
    {x : D → S → ℝ} (hact : activeSupSet x i = {j₀}) :
    valE u ξ μ x i = (p₀ : ℝ) * u i j₀ := by
  classical
  let u' : D → S → ℝ := fun i' k ↦ if k = j₀ then u i' k else 0
  have hu' : ∀ j, 0 ≤ u' i j := fun j ↦ by
    by_cases hj : j = j₀
    · simpa [u', hj] using h0
    · simp [u', hj]
  have hae : subsetValE u ξ μ {j₀} i = subsetValE u' ξ μ {j₀} i := by
    simp only [subsetValE_def]
    congr 1; ext ω; simp only [subsetMaxUtil_def]
    exact Finset.fold_congr fun j hj ↦ by simp [u', Finset.mem_singleton.mp hj]
  have hempty : subsetValE u' ξ μ ∅ i = 0 := by
    simp [subsetValE_def, subsetMaxUtil_def]
  have hp := subsetValE_eq_peel (u := u') (p := fun _ _ ↦ p₀) hu' hLaw hIndep
    (Finset.mem_singleton_self j₀) fun j hj ↦ by rw [Finset.mem_singleton.mp hj]
  rw [Finset.erase_singleton, hempty, mul_zero, add_zero] at hp
  rw [valE_eq_subsetValE, hact, hae]
  simpa [u'] using hp

/-- Existence of an `AEMeasurable` `[DIMP]`-optimal selector `xM` that maximizes `objE` among all
`[DIMP]`-optimal binary matrices on every utility realization. -/
lemma dimp_best_selector_exists {D S Ωu Ωξ : Type*} [Fintype D] [Fintype S]
    [MeasurableSpace Ωu] [MeasurableSpace Ωξ] {μu : Measure Ωu} {μξ : Measure Ωξ}
    [IsProbabilityMeasure μξ] (θ : ℕ) {p₀ : unitInterval} {u : Ωu → D → S → ℝ}
    {ξ : D → S → Ωξ → ℝ} (hu_meas : ∀ i j, AEMeasurable (fun ω ↦ u ω i j) μu)
    (hu_nn : ∀ i j, ∀ᵐ ω ∂μu, 0 ≤ u ω i j)
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ)
    (hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μξ) :
    ∃ xM : Ωu → D → S → ℝ,
      (∀ ωu, IsOptimalDIMP θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) (xM ωu)) ∧
      (∀ ωu x', IsOptimalDIMP θ (u ωu) (fun _ _ ↦ (p₀ : ℝ)) x' →
        objE (u ωu) ξ μξ x' ≤ objE (u ωu) ξ μξ (xM ωu)) ∧
      (∀ i j, AEMeasurable (fun ωu ↦ xM ωu i j) μu) := by
  classical
  let F : Finset (D → S → Bool) :=
    Finset.univ.filter (fun mat ↦ IsFeasibleRec θ (boolToRealMat mat))
  have hFne : F.Nonempty := ⟨fun _ _ ↦ false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simp [boolToRealMat_apply]⟩⟩
  have hFpos : 0 < F.card := Finset.card_pos.mpr hFne
  let eF : Fin F.card ≃ F := (Fintype.equivFinOfCardEq (Fintype.card_coe F)).symm
  let pMat : D → S → ℝ := fun _ _ ↦ (p₀ : ℝ)
  let objD : Fin F.card → Ωu → ℝ := fun k ω ↦ objDIMP (u ω) pMat (boolToRealMat (eF k).1)
  let objE_k : Fin F.card → Ωu → ℝ := fun k ω ↦ objE (u ω) ξ μξ (boolToRealMat (eF k).1)
  let isDIMPMax : Fin F.card → Ωu → Prop := fun k ω ↦ ∀ k' : Fin F.card, objD k' ω ≤ objD k ω
  let isBest : Fin F.card → Ωu → Prop := fun k ω ↦
    isDIMPMax k ω ∧ ∀ k' : Fin F.card, isDIMPMax k' ω → objE_k k' ω ≤ objE_k k ω
  have hS_ne : ∀ ω : Ωu, (Finset.univ.filter (fun k : Fin F.card ↦ isBest k ω)).Nonempty := by
    intro ω
    have hD_ne : (Finset.univ.filter (fun k : Fin F.card ↦ isDIMPMax k ω)).Nonempty := by
      obtain ⟨k1, _, hk1⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin F.card))
        (fun k ↦ objD k ω) (Finset.univ_nonempty_iff.mpr ⟨⟨0, hFpos⟩⟩)
      exact ⟨k1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun k' ↦ hk1 k' (Finset.mem_univ _)⟩⟩
    obtain ⟨k2, hk2_mem, hk2_max⟩ :=
      Finset.exists_max_image _ (fun k ↦ objE_k k ω) hD_ne
    refine ⟨k2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hk2_mem).2, fun k' hk' ↦ ?_⟩⟩
    exact hk2_max k' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)
  let idx : Ωu → Fin F.card := fun ω ↦
    (Finset.univ.filter (fun k : Fin F.card ↦ isBest k ω)).min' (hS_ne ω)
  let xM : Ωu → D → S → ℝ := fun ω ↦ boolToRealMat (eF (idx ω)).1
  have hidx_best : ∀ ω, isBest (idx ω) ω := fun ω ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ (hS_ne ω))).2
  have hobjD_meas : ∀ k, AEMeasurable (objD k) μu := fun k ↦ by
    refine Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ ?_
    have hm : Measurable (fun ω ↦ Finset.univ.fold max 0
        (fun j ↦ pMat i j * ((hu_meas i j).mk _ ω) * boolToRealMat (eF k).1 i j)) :=
      measurable_fold_max_ea Finset.univ _ fun j _ ↦
        ((measurable_const.mul (hu_meas i j).measurable_mk).mul measurable_const)
    have hae : (fun ω ↦ Finset.univ.fold max 0
          (fun j ↦ pMat i j * ((hu_meas i j).mk _ ω) * boolToRealMat (eF k).1 i j)) =ᵐ[μu]
        (fun ω ↦ demandDIMPVal (u ω) pMat (boolToRealMat (eF k).1) i) := by
      have hall : ∀ᵐ ω ∂μu, ∀ j : S, u ω i j = (hu_meas i j).mk _ ω :=
        ae_all_iff.mpr fun j ↦ (hu_meas i j).ae_eq_mk
      filter_upwards [hall] with ω hω
      rw [demandDIMPVal_def]
      exact Finset.fold_congr fun j _ ↦ by rw [hω j]
    exact hm.aemeasurable.congr hae
  have hobjE_meas : ∀ k, AEMeasurable (objE_k k) μu := fun k ↦
    aemeasurable_objE_const hu_meas hu_nn hLaw hIndep (boolToRealMat (eF k).1)
  have hDMax_meas : ∀ k, NullMeasurableSet {ω | isDIMPMax k ω} μu := fun k ↦ by
    have heq : {ω | isDIMPMax k ω} = ⋂ k' : Fin F.card, {ω | objD k' ω ≤ objD k ω} := by
      ext ω; simp [isDIMPMax]
    rw [heq]
    exact NullMeasurableSet.iInter fun k' ↦ nullMeasurableSet_le (hobjD_meas k') (hobjD_meas k)
  have hBest_meas : ∀ k, NullMeasurableSet {ω | isBest k ω} μu := fun k ↦ by
    have heq : {ω | isBest k ω} = {ω | isDIMPMax k ω} ∩
        ⋂ k' : Fin F.card, ({ω | isDIMPMax k' ω}ᶜ ∪ {ω | objE_k k' ω ≤ objE_k k ω}) := by
      ext ω
      simp only [isBest, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_union, Set.mem_compl_iff, imp_iff_not_or]
    rw [heq]
    exact (hDMax_meas k).inter (NullMeasurableSet.iInter fun k' ↦
      (hDMax_meas k').compl.union (nullMeasurableSet_le (hobjE_meas k') (hobjE_meas k)))
  have hIdx_meas : ∀ k : Fin F.card, NullMeasurableSet {ω | idx ω = k} μu := fun k ↦ by
    have heq : {ω | idx ω = k} = {ω | isBest k ω} ∩
        ⋂ r ∈ Finset.Iio k, {ω | isBest r ω}ᶜ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_Iio,
        Set.mem_compl_iff]
      constructor
      · intro hidx
        have hk_mem : k ∈ Finset.univ.filter (fun m : Fin F.card ↦ isBest m ω) := by
          rw [← hidx]; exact Finset.min'_mem _ (hS_ne ω)
        refine ⟨(Finset.mem_filter.mp hk_mem).2, fun r hr hrb ↦ ?_⟩
        have hrmem : r ∈ Finset.univ.filter (fun m : Fin F.card ↦ isBest m ω) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb⟩
        have hle := Finset.min'_le _ r hrmem
        change idx ω ≤ r at hle
        rw [hidx] at hle
        exact not_le_of_gt hr hle
      · rintro ⟨hk, hnot⟩
        have hkmem : k ∈ Finset.univ.filter (fun m : Fin F.card ↦ isBest m ω) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
        refine le_antisymm (Finset.min'_le _ k hkmem) ?_
        by_contra hlt
        push Not at hlt
        exact hnot (idx ω) hlt (hidx_best ω)
    rw [heq]
    exact (hBest_meas k).inter (NullMeasurableSet.iInter fun r ↦
      NullMeasurableSet.iInter fun _ ↦ (hBest_meas r).compl)
  refine ⟨xM, fun ωu ↦ ⟨(Finset.mem_filter.mp (eF (idx ωu)).2).2, fun x' hx' ↦ ?_⟩,
    fun ωu x' hx' ↦ ?_, fun i j ↦ ?_⟩
  · let b' := realToBoolMat x'
    have hb'_eq : boolToRealMat b' = x' := boolToRealMat_realToBoolMat hx'.1
    have hb'_mem : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hb'_eq]⟩
    simpa [xM, objD, hb'_eq] using (hidx_best ωu).1 (eF.symm ⟨b', hb'_mem⟩)
  · let b' := realToBoolMat x'
    have hb'_eq : boolToRealMat b' = x' := boolToRealMat_realToBoolMat hx'.1.1
    have hb'_mem : b' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb'_eq]; exact hx'.1⟩
    have hD_max : isDIMPMax (eF.symm ⟨b', hb'_mem⟩) ωu := fun k' ↦ by
      have hk'_feas : IsFeasibleRec θ (boolToRealMat (eF k').1) :=
        (Finset.mem_filter.mp (eF k').2).2
      simpa [objD, hb'_eq] using hx'.2 _ hk'_feas
    simpa [xM, objE_k, hb'_eq] using (hidx_best ωu).2 (eF.symm ⟨b', hb'_mem⟩) hD_max
  · have heq : (fun ω ↦ xM ω i j) = fun ω ↦
        ∑ k : Fin F.card, {ω' | idx ω' = k}.indicator (fun _ ↦ boolToRealMat (eF k).1 i j) ω := by
      ext ω
      rw [Finset.sum_eq_single (idx ω)]
      · simp [xM]
      · intro k _ hne; simp [Set.indicator, hne.symm]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [heq]
    exact Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦
      aemeasurable_const.indicator₀ (hIdx_meas k)

end SelectorSupport

/-! ### `[DIMP]` vs `[DIMP-LP]` Optimal Solution Sets (Proposition 2) -/

section DIMPCounterexample

/-- Counterexample refuting the unreduced `[DIMP]` versions of `Obj^E(x^M) ≤ |A^D| p₀ b` and
Proposition 2 (`prop_dapnew` without `IsFeasibleRec 1`): on `|D| = 1`, `|S| = 4`, `θ = 4`,
`p₀ = 1/2`, and `u ≡ 1 ∈ [1, 6/5]`, the multi-edge matrix `xFull ≡ 1` is optimal for `[DIMP]`
and `[SP]`, violates `IsFeasibleRec 1`, attains `objE = 15/16 > 3/5 = |D| * p₀ * b`, and has
`approxGap = 0 < 9/25 = 1 - (p₀ * b) / ((1 - (1 - p₀)^θ) * a)`. -/
theorem dimp_objE_and_prop2_counterexample :
    let D := Fin 1
    let S := Fin 4
    let θ := 4
    let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let a : ℝ := 1
    let b : ℝ := 6 / 5
    let u : D → S → ℝ := fun _ _ ↦ 1
    let Ω := (D × S → ℝ)
    let μ : Measure Ω := Measure.pi (fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀))
    let ξ : D → S → Ω → ℝ := fun i j ω ↦ ω (i, j)
    let xFull : D → S → ℝ := fun _ _ ↦ 1
    (∀ i j, a ≤ u i j ∧ u i j ≤ b) ∧
      IsFeasibleRec θ xFull ∧
      ¬ IsFeasibleRec 1 xFull ∧
      IsOptimalDIMP θ u (fun _ _ ↦ (p₀ : ℝ)) xFull ∧
      IsOptimalSP θ u ξ μ xFull ∧
      (Fintype.card D : ℝ) * (p₀ : ℝ) * b < objE u ξ μ xFull ∧
      0 < objE u ξ μ xFull ∧
      approxGap u ξ μ xFull xFull < 1 - ((p₀ : ℝ) * b) / ((1 - (1 - (p₀ : ℝ)) ^ θ) * a) := by
  intro D S θ p₀ a b u Ω μ ξ xFull
  have hxFull_feas : IsFeasibleRec θ xFull := by
    refine ⟨fun _ _ ↦ Or.inr rfl, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [xFull, θ, S, D]
  have hnot_one : ¬ IsFeasibleRec 1 xFull := fun h ↦ by
    have h0 := h.2.1 0
    norm_num [xFull] at h0
  have hdimp_opt : IsOptimalDIMP θ u (fun _ _ ↦ (p₀ : ℝ)) xFull := by
    refine ⟨hxFull_feas, fun x' hx' ↦ ?_⟩
    rw [objDIMP_def, objDIMP_def, Fin.sum_univ_one, Fin.sum_univ_one]
    have hle_p0 : demandDIMPVal u (fun _ _ ↦ (p₀ : ℝ)) x' 0 ≤ (p₀ : ℝ) := by
      rw [demandDIMPVal_le_iff]
      refine ⟨p₀.2.1, fun j ↦ ?_⟩
      simp only [u, mul_one]
      exact mul_le_of_le_one_right p₀.2.1 (hx'.le_one 0 j)
    have hge_p0 : (p₀ : ℝ) ≤ demandDIMPVal u (fun _ _ ↦ (p₀ : ℝ)) xFull 0 := by
      simpa [u, xFull] using le_demandDIMPVal u (fun _ _ ↦ (p₀ : ℝ)) xFull 0 0
    exact hle_p0.trans hge_p0
  have hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ := piBer_hasLaw p₀
  have hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ := piBer_iIndepRow p₀
  have hobj_full : objE u ξ μ xFull = 15 / 16 := by
    rw [objE_def, Fin.sum_univ_one, valE_eq_subsetValE]
    have hact : activeSupSet xFull 0 = Finset.univ := by ext j; simp [mem_activeSupSet_iff, xFull]
    rw [hact, subsetValE_const_eq (p := fun _ _ ↦ p₀) zero_le_one (hLaw 0) (hIndep 0) Finset.univ]
    norm_num [p₀, S]
  have hsp_opt : IsOptimalSP θ u ξ μ xFull := by
    refine ⟨hxFull_feas, fun x' hx' ↦ ?_⟩
    rw [objE_def, Fin.sum_univ_one, hobj_full]
    have hle := valE_le_one_sub_pow_mul_demandMaxRec (u := u) (p := fun _ _ ↦ p₀) (hx'.1 0)
      (card_activeSupSet_le hx' 0) (fun _ _ ↦ le_rfl) p₀.2.2 (hLaw 0) (hIndep 0)
    have hU : demandMaxRec u x' 0 ≤ 1 :=
      (demandMaxRec_le_iff _ _ _ _).mpr ⟨zero_le_one, fun j ↦ by simpa [u] using hx'.le_one 0 j⟩
    have hq_eq : 1 - (1 - (p₀ : ℝ)) ^ θ = 15 / 16 := by norm_num [p₀, θ]
    rw [hq_eq] at hle
    exact hle.trans (mul_le_of_le_one_right (by norm_num) hU)
  have hgap0 : approxGap u ξ μ xFull xFull = 0 := by rw [approxGap_def]; simp
  refine ⟨fun _ _ ↦ ⟨by norm_num [u, a], by norm_num [u, b]⟩, hxFull_feas, hnot_one, hdimp_opt,
    hsp_opt, ?_, ?_, ?_⟩
  · rw [hobj_full]; norm_num [p₀, b, D]
  · rw [hobj_full]; norm_num
  · rw [hgap0]; norm_num [p₀, a, b, θ]

end DIMPCounterexample

/-! ### Supply-Scarce (`|S| < |D|`, `θ = 1`) Unshifted Infeasibility and `[ECA-SP]_ε` Bounds -/

section SupplyScarceCounterexamples

/-- Unshifted `[ECA-SP]` has empty feasible set whenever `|S| < |D|` (linking
`not_exists_isFeasibleECASP_of_card_lt` to document why `theorem_heter` and `corollary_general`
require `|D| ≤ |S|` unshifted while `SupplyScarceGuarantees` uses Remark 2's `[ECA-SP]_ε`). -/
theorem unshifted_ecasp_infeasible_of_card_lt {D S : Type*} [Fintype D] [Fintype S] {θ : ℕ}
    (hcard : Fintype.card S < Fintype.card D) (u p : D → S → ℝ) (τ : ℝ) :
    ¬ ∃ x : D → S → ℝ, ∃ Y Z : D → ℝ, IsFeasibleECASP τ θ u p x Y Z :=
  not_exists_isFeasibleECASP_of_card_lt hcard u p τ

/-- Counterexample refuting the literal `Theorem 2`, `Corollary 3` (at fixed `ε = p₀`), and
`Corollary 4` gap bounds in the supply-scarce regime `|S| < |D|` at `θ = 1` under Remark 2's
shifted formulation `[ECA-SP]_ε`: on `|D| = 3`, `|S| = 2`, `θ = 1`, `p₀ = ε = 99/100`, `τ = 1`,
and `u_{ij} = log E_{ij}` (`E = ![![10, 80], ![1001/1000, 10], ![101/100, 1001/1000]]`), the
unique shifted optimum `xA` satisfies `objE xA < objE x_star` (refuting Corollary 3 exactness at
`ε = p₀` and Theorem 2's RHS `0`) and `1 - p₀ < approxGap u ξ μ x_star xA` (refuting Corollary 4's
RHS `1 - p₀`). -/
theorem supply_scarce_theta_one_shift_counterexample :
    let D := Fin 3
    let S := Fin 2
    let θ := 1
    let p₀ : unitInterval := ⟨99 / 100, by norm_num, by norm_num⟩
    let ε : ℝ := 99 / 100
    let τ : ℝ := 1
    let E : D → S → ℝ := ![![10, 80], ![1001 / 1000, 10], ![101 / 100, 1001 / 1000]]
    let u : D → S → ℝ := fun i j ↦ Real.log (E i j)
    let p : D → S → unitInterval := fun _ _ ↦ p₀
    let a : D → ℝ := fun i ↦ Real.log (if i.1 = 0 then 10 else 1001 / 1000)
    let Ω := (D × S → ℝ)
    let μ : Measure Ω := Measure.pi (fun _ : D × S ↦ Ber((1 : ℝ), 0, p₀))
    let ξ : D → S → Ω → ℝ := fun i j ω ↦ ω (i, j)
    let x_star : D → S → ℝ := fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 1 ∧ j.1 = 1) then 1 else 0
    let xA : D → S → ℝ := fun i j ↦ if (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 2 ∧ j.1 = 0) then 1 else 0
    let Y : D → ℝ := fun i ↦ ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * xA i j + ε
    let Z : D → ℝ := fun i ↦ Real.log (Y i)
    Fintype.card S < Fintype.card D ∧
      (∀ i, 0 < a i) ∧ (∀ i j, a i ≤ u i j) ∧
      (∀ i j, 0 < (p i j : ℝ) ∧ (p i j : ℝ) ≤ (p₀ : ℝ)) ∧
      ε = (p₀ : ℝ) ∧ 0 < τ ∧
      IsOptimalSP θ u ξ μ x_star ∧
      IsOptimalECASPShift ε τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z ∧
      0 < objE u ξ μ x_star ∧
      objE u ξ μ xA < objE u ξ μ x_star ∧
      1 - (p₀ : ℝ) < approxGap u ξ μ x_star xA := by
  intro D S θ p₀ ε τ E u p a Ω μ ξ x_star xA Y Z
  have hE_gt1 : ∀ i j, 1 < E i j := by
    intro i j; fin_cases i <;> fin_cases j <;> dsimp [E] <;> norm_num
  have hE_pos : ∀ i j, 0 < E i j := fun i j ↦ zero_lt_one.trans (hE_gt1 i j)
  have hu_pos : ∀ i j, 0 < u i j := fun i j ↦ Real.log_pos (hE_gt1 i j)
  have ha_pos : ∀ i, 0 < a i := fun i ↦ by
    dsimp [a]; fin_cases i <;> exact Real.log_pos (by norm_num)
  have ha_le : ∀ i j, a i ≤ u i j := fun i j ↦ by
    dsimp [a, u, E]; fin_cases i <;> fin_cases j <;>
      exact Real.log_le_log (by norm_num) (by norm_num)
  have hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μ := piBer_hasLaw p₀
  have hIndep : ∀ i, iIndepFun (fun j ω ↦ ξ i j ω) μ := piBer_iIndepRow p₀
  have hobjE_formula : ∀ x' : D → S → ℝ, IsFeasibleRec 1 x' →
      objE u ξ μ x' = (p₀ : ℝ) * ∑ i : D, ∑ j : S, u i j * x' i j := fun x' hx' ↦ by
    rw [objE_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (card_activeSupSet_le hx' i) with h0 | h1
    · have hemp : activeSupSet x' i = ∅ := Finset.card_eq_zero.mp h0
      have hx0 : ∀ j : S, x' i j = 0 := fun j ↦ (hx'.1 i j).resolve_right fun h1' ↦ by
        have hm := mem_activeSupSet_iff.mpr h1'; rw [hemp] at hm; exact Finset.notMem_empty j hm
      rw [valE_eq_subsetValE, hemp, subsetValE_def]
      simp [hx0]
    · obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp h1
      rw [valE_singleton_eq (hu_pos i j₀).le (hLaw i) (hIndep i) hj₀]
      have hxj0 : x' i j₀ = 1 :=
        mem_activeSupSet_iff.mp (by rw [hj₀]; exact Finset.mem_singleton_self j₀)
      have hx_other : ∀ j ≠ j₀, x' i j = 0 := fun j hne ↦
        (hx'.1 i j).resolve_right fun h1' ↦ hne (by
          have hm := mem_activeSupSet_iff.mpr h1'; rw [hj₀, Finset.mem_singleton] at hm; exact hm)
      rw [Finset.sum_eq_single j₀ (fun j _ hne ↦ by simp [hx_other j hne])
        (fun hm ↦ False.elim (hm (Finset.mem_univ j₀))), hxj0, mul_one]
  have hx_star_feas : IsFeasibleRec 1 x_star := by
    refine ⟨fun i j ↦ by dsimp [x_star]; split_ifs <;> simp,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Fin.sum_univ_two (f := fun j : Fin 2 ↦ x_star i j)]
      fin_cases i <;> norm_num [x_star]
    · rw [Fin.sum_univ_three (f := fun i : Fin 3 ↦ x_star i j)]
      fin_cases j <;> norm_num [x_star]
  have hxA_feas : IsFeasibleRec 1 xA := by
    refine ⟨fun i j ↦ by dsimp [xA]; split_ifs <;> simp,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [Fin.sum_univ_two (f := fun j : Fin 2 ↦ xA i j)]
      fin_cases i <;> norm_num [xA]
    · rw [Fin.sum_univ_three (f := fun i : Fin 3 ↦ xA i j)]
      fin_cases j <;> norm_num [xA]
  have hobj_star : objE u ξ μ x_star = (p₀ : ℝ) * Real.log 100 := by
    rw [hobjE_formula x_star hx_star_feas]
    congr 1
    rw [Fin.sum_univ_three (f := fun i : D ↦ ∑ j : S, u i j * x_star i j),
      Fin.sum_univ_two (f := fun j : S ↦ u 0 j * x_star 0 j),
      Fin.sum_univ_two (f := fun j : S ↦ u 1 j * x_star 1 j),
      Fin.sum_univ_two (f := fun j : S ↦ u 2 j * x_star 2 j)]
    dsimp [x_star, u, E]
    norm_num
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hobj_xA : objE u ξ μ xA = (p₀ : ℝ) * Real.log (808 / 10) := by
    rw [hobjE_formula xA hxA_feas]
    congr 1
    rw [Fin.sum_univ_three (f := fun i : D ↦ ∑ j : S, u i j * xA i j),
      Fin.sum_univ_two (f := fun j : S ↦ u 0 j * xA 0 j),
      Fin.sum_univ_two (f := fun j : S ↦ u 1 j * xA 1 j),
      Fin.sum_univ_two (f := fun j : S ↦ u 2 j * xA 2 j)]
    dsimp [xA, u, E]
    norm_num
    rw [add_comm, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have hprod_le_100 : ∀ x' : D → S → ℝ, IsFeasibleRec 1 x' →
      ∑ i : D, ∑ j : S, u i j * x' i j ≤ Real.log 100 := by
    intro x' hx'
    have h0 := hx'.1 0 0; have h1 := hx'.1 1 0; have h2 := hx'.1 2 0
    have h3 := hx'.1 0 1; have h4 := hx'.1 1 1; have h5 := hx'.1 2 1
    have hr0 := hx'.2.1 0; rw [Fin.sum_univ_two (f := fun j : S ↦ x' 0 j)] at hr0
    have hr1 := hx'.2.1 1; rw [Fin.sum_univ_two (f := fun j : S ↦ x' 1 j)] at hr1
    have hr2 := hx'.2.1 2; rw [Fin.sum_univ_two (f := fun j : S ↦ x' 2 j)] at hr2
    have hc0 := hx'.2.2 0; rw [Fin.sum_univ_three (f := fun i : D ↦ x' i 0)] at hc0
    have hc1 := hx'.2.2 1; rw [Fin.sum_univ_three (f := fun i : D ↦ x' i 1)] at hc1
    norm_num at hr0 hr1 hr2 hc0 hc1
    rw [Fin.sum_univ_three (f := fun i : D ↦ ∑ j : S, u i j * x' i j),
      Fin.sum_univ_two (f := fun j : S ↦ u 0 j * x' 0 j),
      Fin.sum_univ_two (f := fun j : S ↦ u 1 j * x' 1 j),
      Fin.sum_univ_two (f := fun j : S ↦ u 2 j * x' 2 j)]
    dsimp only [u, E]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
    all_goals try (exfalso; linarith)
    all_goals
      simp only [h0, h1, h2, h3, h4, h5, mul_zero, mul_one, zero_add, add_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    all_goals try exact Real.log_nonneg (by norm_num)
    all_goals try exact Real.log_le_log (by norm_num) (by norm_num)
    all_goals
      rw [← Real.log_mul (by norm_num) (by norm_num)]
      exact Real.log_le_log (by norm_num) (by norm_num)
  have hx_star_opt : IsOptimalSP θ u ξ μ x_star := by
    refine ⟨hx_star_feas, fun x' hx' ↦ ?_⟩
    rw [hobjE_formula x' hx', hobj_star]
    exact mul_le_mul_of_nonneg_left (hprod_le_100 x' hx') p₀.2.1
  have hobjA_form : ∀ x' : D → S → ℝ, IsFeasibleRec 1 x' →
      objAShift ε τ u (fun i j ↦ (p i j : ℝ)) x' =
        3 * Real.log (p₀ : ℝ) +
          Real.log (∏ i : D, (∑ j : S, E i j * x' i j + 1)) := by
    intro x' hx'
    have hfactor : ∀ i : D, ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x' i j + ε =
        (p₀ : ℝ) * (∑ j : S, E i j * x' i j + 1) := fun i ↦ by
      have hp0_eq : ε = (p₀ : ℝ) := rfl
      have hterm : ∀ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x' i j =
          (p₀ : ℝ) * (E i j * x' i j) := fun j ↦ by
        simp [τ, u, p, Real.exp_log (hE_pos i j)]; ring
      calc ∑ j : S, Real.exp (u i j / τ) * (p i j : ℝ) * x' i j + ε
          = ∑ j : S, (p₀ : ℝ) * (E i j * x' i j) + (p₀ : ℝ) := by simp_rw [hterm, hp0_eq]
        _ = (p₀ : ℝ) * ∑ j : S, E i j * x' i j + (p₀ : ℝ) * 1 := by
          rw [← Finset.mul_sum, mul_one]
        _ = (p₀ : ℝ) * (∑ j : S, E i j * x' i j + 1) := (mul_add _ _ _).symm
    have hpos_i : ∀ i : D, 0 < ∑ j : S, E i j * x' i j + 1 := fun i ↦
      add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hE_pos i j).le (hx'.nonneg i j)) zero_lt_one
    rw [objAShift_def]
    simp_rw [valAShift_def]
    have hdiv : ∀ i j, u i j / τ = u i j := fun i j ↦ by simp [τ]
    simp_rw [hdiv, show ∀ i, ∑ j : S, Real.exp (u i j) * (p i j : ℝ) * x' i j + ε =
        (p₀ : ℝ) * (∑ j : S, E i j * x' i j + 1) from fun i ↦ by simpa [τ] using hfactor i]
    have hp0_pos : (0 : ℝ) < (p₀ : ℝ) := by norm_num [p₀]
    simp_rw [Real.log_mul hp0_pos.ne' (hpos_i _).ne']
    dsimp only [τ]
    simp only [one_mul]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.log_prod (fun i _ ↦ (hpos_i i).ne')]
    norm_num
  have hxA_asp : IsOptimalASPShift ε τ θ u (fun i j ↦ (p i j : ℝ)) xA := by
    refine ⟨hxA_feas, fun x' hx' ↦ ?_⟩
    rw [hobjA_form x' hx', hobjA_form xA hxA_feas]
    refine add_le_add le_rfl (Real.log_le_log (Finset.prod_pos fun i _ ↦ ?_) ?_)
    · exact add_pos_of_nonneg_of_pos
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hE_pos i j).le (hx'.nonneg i j)) zero_lt_one
    have h0 := hx'.1 0 0; have h1 := hx'.1 1 0; have h2 := hx'.1 2 0
    have h3 := hx'.1 0 1; have h4 := hx'.1 1 1; have h5 := hx'.1 2 1
    have hr0 := hx'.2.1 0; rw [Fin.sum_univ_two (f := fun j : S ↦ x' 0 j)] at hr0
    have hr1 := hx'.2.1 1; rw [Fin.sum_univ_two (f := fun j : S ↦ x' 1 j)] at hr1
    have hr2 := hx'.2.1 2; rw [Fin.sum_univ_two (f := fun j : S ↦ x' 2 j)] at hr2
    have hc0 := hx'.2.2 0; rw [Fin.sum_univ_three (f := fun i : D ↦ x' i 0)] at hc0
    have hc1 := hx'.2.2 1; rw [Fin.sum_univ_three (f := fun i : D ↦ x' i 1)] at hc1
    norm_num [θ] at hr0 hr1 hr2 hc0 hc1
    rw [Fin.prod_univ_three (f := fun i : D ↦ ∑ j : S, E i j * x' i j + 1),
      Fin.prod_univ_three (f := fun i : D ↦ ∑ j : S, E i j * xA i j + 1)]
    rw [Fin.sum_univ_two (f := fun j : S ↦ E 0 j * x' 0 j),
      Fin.sum_univ_two (f := fun j : S ↦ E 1 j * x' 1 j),
      Fin.sum_univ_two (f := fun j : S ↦ E 2 j * x' 2 j),
      Fin.sum_univ_two (f := fun j : S ↦ E 0 j * xA 0 j),
      Fin.sum_univ_two (f := fun j : S ↦ E 1 j * xA 1 j),
      Fin.sum_univ_two (f := fun j : S ↦ E 2 j * xA 2 j)]
    dsimp only [xA, E]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
    all_goals try (exfalso; linarith)
    all_goals
      simp only [h0, h1, h2, h3, h4, h5]
      norm_num
  have hxA_eca : IsOptimalECASPShift ε τ θ u (fun i j ↦ (p i j : ℝ)) xA Y Z :=
    (isOptimalECASPShift_iff_isOptimalASPShift (by norm_num [ε]) (by norm_num [τ])
      (fun i j ↦ (p i j).2.1)).mpr ⟨hxA_asp, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hlog100_pos : 0 < Real.log 100 := Real.log_pos (by norm_num)
  have hlog100_le : Real.log 100 ≤ 7 := by
    have h100 : Real.log 100 ≤ Real.log ((2 : ℝ) ^ 7) := Real.log_le_log (by norm_num) (by norm_num)
    have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.log_pow] at h100
    norm_num at h100
    linarith
  have hlog_ratio : 24 / 125 ≤ Real.log 100 - Real.log (808 / 10) := by
    have hdiff : Real.log 100 - Real.log (808 / 10) = -Real.log (101 / 125) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      have hdiv : (100 : ℝ) / (808 / 10) = (101 / 125 : ℝ)⁻¹ := by norm_num
      rw [hdiv, Real.log_inv]
    rw [hdiff]
    have hle := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 125)
    linarith
  have hstar_pos : 0 < objE u ξ μ x_star := by
    rw [hobj_star]; exact mul_pos (by norm_num [p₀]) hlog100_pos
  have hlt_obj : objE u ξ μ xA < objE u ξ μ x_star := by
    rw [hobj_xA, hobj_star]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num) (by norm_num)) (by norm_num [p₀])
  have hgap_gt : 1 - (p₀ : ℝ) < approxGap u ξ μ x_star xA := by
    rw [approxGap_def, hobj_star, hobj_xA]
    have hcancel : ((p₀ : ℝ) * Real.log 100 - (p₀ : ℝ) * Real.log (808 / 10)) /
        ((p₀ : ℝ) * Real.log 100) =
        (Real.log 100 - Real.log (808 / 10)) / Real.log 100 := by
      have hp0_ne : (p₀ : ℝ) ≠ 0 := by norm_num [p₀]
      rw [← mul_sub, mul_div_mul_left _ _ hp0_ne]
    rw [hcancel]
    have hdiv_ge : (24 / 125 : ℝ) / 7 ≤ (Real.log 100 - Real.log (808 / 10)) / Real.log 100 :=
      div_le_div₀ (by linarith) hlog_ratio hlog100_pos hlog100_le
    norm_num [p₀] at hdiv_ge ⊢
    linarith
  exact ⟨by decide, ha_pos, ha_le, fun _ _ ↦ ⟨by norm_num [p₀], le_rfl⟩, rfl, zero_lt_one,
    hx_star_opt, hxA_eca, hstar_pos, hlt_obj, hgap_gt⟩

end SupplyScarceCounterexamples

end Papers.arxiv_2510_19122
