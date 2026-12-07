module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Mirhosseini, Jie Luo, "Unified
   Error Analysis for Synchronous and Asynchronous Two-User Random Access", arXiv:2511.17718
   (v2), https://arxiv.org/abs/2511.17718. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Finite Product-Ensemble, Random-Coding Union, and Threshold Change-of-Measure Toolkit

Reusable finite-alphabet probability tools supporting the random-coding union (RCU),
change-of-measure, optimal-threshold, Markov-inequality, and probabilistic-method steps in the
synchronous and asynchronous generalized error performance (GEP) bounds of Mirhosseini and Luo
(`arXiv:2511.17718v2`).

## Main declarations

- `Papers.arxiv_2511_17718.pmfExpect`,
  `Papers.arxiv_2511_17718.pmfExpect_eq_sum`,
  `Papers.arxiv_2511_17718.toReal_pi_apply`,
  `Papers.arxiv_2511_17718.sum_pi_toReal_restrict`,
  `Papers.arxiv_2511_17718.sum_pi_toReal_single`,
  `Papers.arxiv_2511_17718.sum_pi_toReal_pair_ne`,
  `Papers.arxiv_2511_17718.sum_pi_toReal_disjoint_sets`: finite expectation and coordinate /
  disjoint-subset marginalization for independent finite product laws `PMF.pi`.
- `Papers.arxiv_2511_17718.finsetArgmax`,
  `Papers.arxiv_2511_17718.finsetArgmax_mem`,
  `Papers.arxiv_2511_17718.le_score_finsetArgmax`: deterministic maximum-likelihood selection on
  a nonempty finite candidate set.
- `Papers.arxiv_2511_17718.pmf_prob_le_one`,
  `Papers.arxiv_2511_17718.pmf_prob_exists_mem_le_sum`,
  `Papers.arxiv_2511_17718.pmf_prob_exists_mem_le_min_one_sum`,
  `Papers.arxiv_2511_17718.min_one_sum_le_sum_min_one`,
  `Papers.arxiv_2511_17718.sum_min_inv_card_le_min_one_sum`: finite union bounds, capped RCU
  inequalities, and comparison between grouped and pairwise `min` expressions.
- `Papers.arxiv_2511_17718.neyman_pearson_indicator_eq_min`,
  `Papers.arxiv_2511_17718.neyman_pearson_indicator_le`,
  `Papers.arxiv_2511_17718.threshold_collision_le_min`,
  `Papers.arxiv_2511_17718.threshold_miss_le_min`,
  `Papers.arxiv_2511_17718.threshold_collision_add_miss_le`: change-of-measure, optimal
  threshold minimization, and Markov-plus-indicator upper bounds for combined collision and
  miss-detection probabilities.
- `Papers.arxiv_2511_17718.exists_le_of_pmf_expect_le`,
  `Papers.arxiv_2511_17718.exists_le_of_pmfExpect_le`: probabilistic-method existence of a
  deterministic realization achieving an ensemble expectation bound.

## Source correspondence

In `ISIT2026_Arxiv_Version.tex` (`arXiv:2511.17718v2`):
- Appendix A (`\label{AppGEP12}`, lines 350–480): argmax decoding, RCU union bound,
  index-swapped change of measure, optimal threshold minimization, and Markov-inequality step.
- Appendix B (`\label{AppGEP1}`, lines 552–645) and Appendix C (`\label{AppGEPD}`,
  lines 670–809): analogous single-user and asynchronous subset specializations.

## Formalization Notes

See `README.md#formalization-notes` for the comparison direction in
`sum_min_inv_card_le_min_one_sum` versus `min_one_sum_le_sum_min_one`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2511_17718

/-! ### Real-valued expectation under `PMF` and marginalization for `PMF.pi` -/

section ProductMarginals

/-- Real-valued expectation `E_{a ~ μ}[f a] = ∑' a, (μ a).toReal * f a` under `μ : PMF α`. Using
`tsum` avoids requiring `[DecidableEq]` or explicit `[Fintype α]` on Pi/codebook spaces in public
signatures while reducing to a finite sum via `pmfExpect_eq_sum` whenever `[Fintype α]`. -/
def pmfExpect {α : Type*} (μ : PMF α) (f : α → ℝ) : ℝ :=
  ∑' a : α, (μ a).toReal * f a

/-- Definitional unfolding of `pmfExpect`. -/
lemma pmfExpect_def {α : Type*} (μ : PMF α) (f : α → ℝ) :
    pmfExpect μ f = ∑' a : α, (μ a).toReal * f a := by
  rw [pmfExpect]

/-- On any `[Fintype α]`, `pmfExpect μ f` equals the finite sum `∑ a : α, (μ a).toReal * f a`. -/
@[simp] theorem pmfExpect_eq_sum {α : Type*} [Fintype α] (μ : PMF α) (f : α → ℝ) :
    pmfExpect μ f = ∑ a : α, (μ a).toReal * f a := by
  rw [pmfExpect_def, tsum_fintype]

/-- Monotonicity of `pmfExpect` on finite types. -/
theorem pmfExpect_mono {α : Type*} [Finite α] (μ : PMF α) {f g : α → ℝ} (hfg : ∀ a, f a ≤ g a) :
    pmfExpect μ f ≤ pmfExpect μ g := by
  cases nonempty_fintype α
  simp only [pmfExpect_eq_sum]
  exact Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hfg a) ENNReal.toReal_nonneg

/-- Additivity of `pmfExpect` on finite types. -/
theorem pmfExpect_add {α : Type*} [Finite α] (μ : PMF α) (f g : α → ℝ) :
    pmfExpect μ (fun a ↦ f a + g a) = pmfExpect μ f + pmfExpect μ g := by
  cases nonempty_fintype α
  simp only [pmfExpect_eq_sum, mul_add, Finset.sum_add_distrib]

/-- Finite-sum linearity of `pmfExpect` on finite types. -/
theorem pmfExpect_finset_sum {α β : Type*} [Finite α] (μ : PMF α) (s : Finset β)
    (f : β → α → ℝ) :
    pmfExpect μ (fun a ↦ ∑ b ∈ s, f b a) = ∑ b ∈ s, pmfExpect μ (f b) := by
  cases nonempty_fintype α
  simp only [pmfExpect_eq_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- Scalar linearity of `pmfExpect` on finite types. -/
theorem pmfExpect_const_mul {α : Type*} [Finite α] (μ : PMF α) (c : ℝ) (f : α → ℝ) :
    pmfExpect μ (fun a ↦ c * f a) = c * pmfExpect μ f := by
  cases nonempty_fintype α
  simp only [pmfExpect_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- Constant expectation `E[c] = c` on finite types. -/
@[simp] theorem pmfExpect_const {α : Type*} [Finite α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  cases nonempty_fintype α
  simp [pmfExpect_eq_sum, ← Finset.sum_mul, PMF.sum_toReal_eq_one]

/-- Real-valued pointwise evaluation of `PMF.pi p` as a finite product of `.toReal` masses. -/
theorem toReal_pi_apply {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    (p : ∀ i, PMF (Ω i)) (ω : ∀ i, Ω i) :
    (PMF.pi p ω).toReal = ∏ i, (p i (ω i)).toReal := by
  rw [PMF.pi_apply]
  exact ENNReal.toReal_prod Finset.univ fun i ↦ p i (ω i)

/-- Marginalizing `PMF.pi p` over coordinates outside `S : Finset ι` leaves the product law
`PMF.pi (fun i : S ↦ p i.1)` on the restricted tuple `fun i : S ↦ ω i.1`. -/
theorem sum_pi_toReal_restrict {ι : Type*} [DecidableEq ι] [Fintype ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (p : ∀ i, PMF (Ω i)) (S : Finset ι) (φ : (∀ i : S, Ω i.1) → ℝ) :
    (∑ ω : ∀ i, Ω i, (PMF.pi p ω).toReal * φ (fun i : S ↦ ω i.1)) =
      ∑ ωS : ∀ i : S, Ω i.1, (PMF.pi (fun i : S ↦ p i.1) ωS).toReal * φ ωS := by
  let e : (∀ i : ι, Ω i) ≃ (∀ i : {i // i ∈ S}, Ω i.1) × (∀ i : {i // i ∉ S}, Ω i.1) :=
    { toFun := fun ω ↦ (fun i ↦ ω i.1, fun i ↦ ω i.1)
      invFun := fun pair i ↦ if hi : i ∈ S then pair.1 ⟨i, hi⟩ else pair.2 ⟨i, hi⟩
      left_inv := fun ω ↦ by funext i; by_cases hi : i ∈ S <;> simp [hi]
      right_inv := fun ⟨ωS, ωSc⟩ ↦ by
        ext ⟨i, hi⟩
        · simp [hi]
        · simp [hi] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ωS _ ↦ ?_
  have hfactor : ∀ ωSc : ∀ i : {i // i ∉ S}, Ω i.1,
      (PMF.pi p (e.symm (ωS, ωSc))).toReal * φ (fun i : S ↦ e.symm (ωS, ωSc) i.1) =
        ((PMF.pi (fun i : S ↦ p i.1) ωS).toReal * φ ωS) *
          (PMF.pi (fun i : {i // i ∉ S} ↦ p i.1) ωSc).toReal := by
    intro ωSc
    have hres : (fun i : S ↦ e.symm (ωS, ωSc) i.1) = ωS := by
      funext i
      simp [e, i.2]
    rw [hres, toReal_pi_apply, toReal_pi_apply, toReal_pi_apply]
    have hsplit : (∏ i : ι, (p i (e.symm (ωS, ωSc) i)).toReal) =
        (∏ i : {i // i ∈ S}, (p i.1 (ωS i)).toReal) *
          (∏ i : {i // i ∉ S}, (p i.1 (ωSc i)).toReal) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
      congr 1
      · rw [Finset.prod_subtype (p := (· ∈ S)) (Finset.univ.filter (· ∈ S)) (fun _ ↦ by simp)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [e, i.2]
      · rw [Finset.prod_subtype (p := (· ∉ S)) (Finset.univ.filter (· ∉ S)) (fun _ ↦ by simp)]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp [e, i.2]
    rw [hsplit]
    ring
  simp_rw [hfactor, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Single-coordinate marginal of `PMF.pi p`. -/
theorem sum_pi_toReal_single {ι : Type*} [DecidableEq ι] [Fintype ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (p : ∀ i, PMF (Ω i)) (i₀ : ι) (φ : Ω i₀ → ℝ) :
    (∑ ω : ∀ i, Ω i, (PMF.pi p ω).toReal * φ (ω i₀)) =
      ∑ x : Ω i₀, (p i₀ x).toReal * φ x := by
  have h := sum_pi_toReal_restrict p ({i₀} : Finset ι)
    (fun ωS ↦ φ (ωS ⟨i₀, Finset.mem_singleton_self i₀⟩))
  rw [h]
  let e : Ω i₀ ≃ ∀ i : ({i₀} : Finset ι), Ω i.1 :=
    { toFun := fun x i ↦ Eq.recOn (motive := fun j _ ↦ Ω j)
        (Finset.mem_singleton.mp i.2).symm x
      invFun := fun ωS ↦ ωS ⟨i₀, Finset.mem_singleton_self i₀⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ωS ↦ by
        funext ⟨i, hi⟩
        cases Finset.mem_singleton.mp hi
        rfl }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [toReal_pi_apply]
  have hprod : (∏ i : ({i₀} : Finset ι), (p i.1 (e x i)).toReal) = (p i₀ x).toReal := by
    rw [Finset.prod_eq_single ⟨i₀, Finset.mem_singleton_self i₀⟩]
    · rfl
    · intro ⟨j, hj⟩ _ hne
      exact False.elim (hne (Subtype.ext (Finset.mem_singleton.mp hj)))
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hprod]
  rfl

/-- Joint marginal of `PMF.pi p` on two disjoint coordinate subsets `S` and `T` factors into the
product of the two subset laws. -/
theorem sum_pi_toReal_disjoint_sets {ι : Type*} [DecidableEq ι] [Fintype ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (p : ∀ i, PMF (Ω i)) {S T : Finset ι} (hDisj : Disjoint S T)
    (φ : (∀ i : S, Ω i.1) → (∀ j : T, Ω j.1) → ℝ) :
    (∑ ω : ∀ i, Ω i, (PMF.pi p ω).toReal * φ (fun i : S ↦ ω i.1) (fun j : T ↦ ω j.1)) =
      ∑ ωS : ∀ i : S, Ω i.1, ∑ ωT : ∀ j : T, Ω j.1,
        (PMF.pi (fun i : S ↦ p i.1) ωS).toReal *
          (PMF.pi (fun j : T ↦ p j.1) ωT).toReal * φ ωS ωT := by
  let U : Finset ι := S ∪ T
  let projS : (∀ u : U, Ω u.1) → (∀ i : S, Ω i.1) :=
    fun ωU i ↦ ωU ⟨i.1, Finset.mem_union_left T i.2⟩
  let projT : (∀ u : U, Ω u.1) → (∀ j : T, Ω j.1) :=
    fun ωU j ↦ ωU ⟨j.1, Finset.mem_union_right S j.2⟩
  have h1 := sum_pi_toReal_restrict p U (fun ωU ↦ φ (projS ωU) (projT ωU))
  rw [h1]
  let e : (∀ u : U, Ω u.1) ≃ (∀ i : S, Ω i.1) × (∀ j : T, Ω j.1) :=
    { toFun := fun ωU ↦ (projS ωU, projT ωU)
      invFun := fun pair u ↦
        if hu : u.1 ∈ S then pair.1 ⟨u.1, hu⟩
        else pair.2 ⟨u.1, (Finset.mem_union.mp u.2).resolve_left hu⟩
      left_inv := fun ωU ↦ by
        funext ⟨u, hu⟩
        by_cases huS : u ∈ S <;> simp [projS, projT, huS]
      right_inv := fun ⟨ωS, ωT⟩ ↦ by
        ext ⟨i, hi⟩
        · simp [projS, hi]
        · have hinotS : i ∉ S := Finset.disjoint_right.mp hDisj hi
          simp [projT, hinotS] }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ωS _ ↦ Finset.sum_congr rfl fun ωT _ ↦ ?_
  have heS : projS (e.symm (ωS, ωT)) = ωS := (Prod.mk.inj (e.apply_symm_apply (ωS, ωT))).1
  have heT : projT (e.symm (ωS, ωT)) = ωT := (Prod.mk.inj (e.apply_symm_apply (ωS, ωT))).2
  rw [heS, heT, toReal_pi_apply, toReal_pi_apply, toReal_pi_apply]
  have hsplit : (∏ u : U, (p u.1 (e.symm (ωS, ωT) u)).toReal) =
      (∏ i : S, (p i.1 (ωS i)).toReal) * (∏ j : T, (p j.1 (ωT j)).toReal) := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun u : U ↦ u.1 ∈ S)]
    congr 1
    · let eS : S ≃ {u : U // u ∈ Finset.univ.filter (fun u : U ↦ u.1 ∈ S)} :=
        { toFun := fun i ↦ ⟨⟨i.1, Finset.mem_union_left T i.2⟩, by simp [i.2]⟩
          invFun := fun u ↦ ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Finset.prod_coe_sort, ← Equiv.prod_comp eS]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change (p i.1 (projS (e.symm (ωS, ωT)) i)).toReal = _
      rw [heS]
    · let eT : T ≃ {u : U // u ∈ Finset.univ.filter (fun u : U ↦ ¬ u.1 ∈ S)} :=
        { toFun := fun j ↦ ⟨⟨j.1, Finset.mem_union_right S j.2⟩,
            by simp [Finset.disjoint_right.mp hDisj j.2]⟩
          invFun := fun u ↦ ⟨u.1.1,
            (Finset.mem_union.mp u.1.2).resolve_left (Finset.mem_filter.mp u.2).2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← Finset.prod_coe_sort, ← Equiv.prod_comp eT]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      change (p j.1 (projT (e.symm (ωS, ωT)) j)).toReal = _
      rw [heT]
  rw [hsplit]

/-- Joint marginal of `PMF.pi p` on two distinct coordinates `i₀ ≠ i₁` factors as the product of
their individual marginals. -/
theorem sum_pi_toReal_pair_ne {ι : Type*} [DecidableEq ι] [Fintype ι] {Ω : ι → Type*}
    [∀ i, Fintype (Ω i)] (p : ∀ i, PMF (Ω i)) {i₀ i₁ : ι} (hne : i₀ ≠ i₁)
    (φ : Ω i₀ → Ω i₁ → ℝ) :
    (∑ ω : ∀ i, Ω i, (PMF.pi p ω).toReal * φ (ω i₀) (ω i₁)) =
      ∑ x₀ : Ω i₀, ∑ x₁ : Ω i₁, (p i₀ x₀).toReal * (p i₁ x₁).toReal * φ x₀ x₁ := by
  have hDisj : Disjoint ({i₀} : Finset ι) ({i₁} : Finset ι) :=
    Finset.disjoint_singleton.mpr hne
  have h := sum_pi_toReal_disjoint_sets p hDisj
    (fun ω0 ω1 ↦ φ (ω0 ⟨i₀, Finset.mem_singleton_self i₀⟩)
      (ω1 ⟨i₁, Finset.mem_singleton_self i₁⟩))
  rw [h]
  let e0 : Ω i₀ ≃ ∀ i : ({i₀} : Finset ι), Ω i.1 :=
    { toFun := fun x i ↦ Eq.recOn (motive := fun j _ ↦ Ω j)
        (Finset.mem_singleton.mp i.2).symm x
      invFun := fun ω0 ↦ ω0 ⟨i₀, Finset.mem_singleton_self i₀⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ω0 ↦ by funext ⟨i, hi⟩; cases Finset.mem_singleton.mp hi; rfl }
  let e1 : Ω i₁ ≃ ∀ j : ({i₁} : Finset ι), Ω j.1 :=
    { toFun := fun x j ↦ Eq.recOn (motive := fun k _ ↦ Ω k)
        (Finset.mem_singleton.mp j.2).symm x
      invFun := fun ω1 ↦ ω1 ⟨i₁, Finset.mem_singleton_self i₁⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ω1 ↦ by funext ⟨j, hj⟩; cases Finset.mem_singleton.mp hj; rfl }
  rw [← Equiv.sum_comp e0]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [← Equiv.sum_comp e1]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [toReal_pi_apply, toReal_pi_apply]
  have hp0 : (∏ i : ({i₀} : Finset ι), (p i.1 (e0 x₀ i)).toReal) = (p i₀ x₀).toReal := by
    rw [Finset.prod_eq_single ⟨i₀, Finset.mem_singleton_self i₀⟩]
    · rfl
    · intro ⟨j, hj⟩ _ h; exact False.elim (h (Subtype.ext (Finset.mem_singleton.mp hj)))
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  have hp1 : (∏ j : ({i₁} : Finset ι), (p j.1 (e1 x₁ j)).toReal) = (p i₁ x₁).toReal := by
    rw [Finset.prod_eq_single ⟨i₁, Finset.mem_singleton_self i₁⟩]
    · rfl
    · intro ⟨j, hj⟩ _ h; exact False.elim (h (Subtype.ext (Finset.mem_singleton.mp hj)))
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  rw [hp0, hp1]
  rfl

end ProductMarginals

/-! ### Deterministic argmax over nonempty finite candidate sets -/

section Argmax

/-- Deterministic choice of an element of a nonempty `S : Finset α` maximizing `score : α → ℝ`. -/
def finsetArgmax {α : Type*} (S : Finset α) (hS : S.Nonempty) (score : α → ℝ) : α :=
  (Finset.exists_max_image S score hS).choose

/-- `finsetArgmax S hS score` lies in `S`. -/
theorem finsetArgmax_mem {α : Type*} (S : Finset α) (hS : S.Nonempty) (score : α → ℝ) :
    finsetArgmax S hS score ∈ S :=
  (Finset.exists_max_image S score hS).choose_spec.1

/-- `finsetArgmax S hS score` attains at least the `score` of every candidate in `S`. -/
theorem le_score_finsetArgmax {α : Type*} (S : Finset α) (hS : S.Nonempty) (score : α → ℝ)
    {a : α} (ha : a ∈ S) :
    score a ≤ score (finsetArgmax S hS score) :=
  (Finset.exists_max_image S score hS).choose_spec.2 a ha

end Argmax

/-! ### Finite union bounds, RCU inequalities, and `min` comparisons -/

section UnionAndMinBounds

/-- Any event probability under `μ : PMF α` on a finite type `α` is at most `1`. -/
theorem pmf_prob_le_one {α : Type*} [Fintype α] (μ : PMF α) (P : α → Prop) [DecidablePred P] :
    (∑ a : α, if P a then (μ a).toReal else 0) ≤ 1 := by
  calc
    (∑ a : α, if P a then (μ a).toReal else 0)
      ≤ ∑ a : α, (μ a).toReal :=
        Finset.sum_le_sum fun a _ ↦ by split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
    _ = 1 := PMF.sum_toReal_eq_one μ

/-- Finite union bound for an existential event `∃ b ∈ s, Q b a` under `μ : PMF α`. -/
theorem pmf_prob_exists_mem_le_sum {α β : Type*} [Fintype α] (μ : PMF α) (s : Finset β)
    (Q : β → α → Prop) [DecidablePred fun a ↦ ∃ b ∈ s, Q b a] [∀ b, DecidablePred (Q b)] :
    (∑ a : α, if ∃ b ∈ s, Q b a then (μ a).toReal else 0) ≤
      ∑ b ∈ s, ∑ a : α, if Q b a then (μ a).toReal else 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  split_ifs with h
  · obtain ⟨b₀, hb₀s, hQb₀⟩ := h
    calc
      (μ a).toReal = if Q b₀ a then (μ a).toReal else 0 := by simp [hQb₀]
      _ ≤ ∑ b ∈ s, if Q b a then (μ a).toReal else 0 :=
          Finset.single_le_sum (f := fun b ↦ if Q b a then (μ a).toReal else 0)
            (fun b _ ↦ by split_ifs <;> positivity) hb₀s
  · exact Finset.sum_nonneg fun b _ ↦ by split_ifs <;> positivity

/-- Random-coding union (RCU) capped bound `P[∃ b ∈ s, Q b] ≤ min 1 (∑ b ∈ s, P[Q b])`. -/
theorem pmf_prob_exists_mem_le_min_one_sum {α β : Type*} [Fintype α] (μ : PMF α) (s : Finset β)
    (Q : β → α → Prop) [DecidablePred fun a ↦ ∃ b ∈ s, Q b a] [∀ b, DecidablePred (Q b)] :
    (∑ a : α, if ∃ b ∈ s, Q b a then (μ a).toReal else 0) ≤
      min 1 (∑ b ∈ s, ∑ a : α, if Q b a then (μ a).toReal else 0) :=
  le_min (pmf_prob_le_one μ _) (pmf_prob_exists_mem_le_sum μ s Q)

/-- Subadditivity of `min 1 ·` over nonnegative summands:
`min 1 (∑ b ∈ s, f b) ≤ ∑ b ∈ s, min 1 (f b)`. -/
theorem min_one_sum_le_sum_min_one {β : Type*} (s : Finset β) {f : β → ℝ}
    (hf : ∀ b ∈ s, 0 ≤ f b) :
    min 1 (∑ b ∈ s, f b) ≤ ∑ b ∈ s, min 1 (f b) := by
  by_cases h1 : ∃ b ∈ s, 1 ≤ f b
  · obtain ⟨b₀, hb₀, hfb₀⟩ := h1
    calc
      min 1 (∑ b ∈ s, f b) ≤ 1 := min_le_left _ _
      _ = min 1 (f b₀) := (min_eq_left hfb₀).symm
      _ ≤ ∑ b ∈ s, min 1 (f b) :=
          Finset.single_le_sum (fun b hbs ↦ le_min zero_le_one (hf b hbs)) hb₀
  · push Not at h1
    calc
      min 1 (∑ b ∈ s, f b) ≤ ∑ b ∈ s, f b := min_le_right _ _
      _ = ∑ b ∈ s, min 1 (f b) :=
          Finset.sum_congr rfl fun b hbs ↦ (min_eq_right (le_of_lt (h1 b hbs))).symm

/-- Reverse-direction algebraic comparison:
`∑ b ∈ s, min (1 / s.card) (f b) ≤ min 1 (∑ b ∈ s, f b)` whenever `s` is nonempty. -/
theorem sum_min_inv_card_le_min_one_sum {β : Type*} {s : Finset β} (hs : s.Nonempty)
    (f : β → ℝ) :
    (∑ b ∈ s, min (1 / (s.card : ℝ)) (f b)) ≤ min 1 (∑ b ∈ s, f b) := by
  refine le_min ?_ (Finset.sum_le_sum fun b _ ↦ min_le_right _ _)
  have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  calc
    (∑ b ∈ s, min (1 / (s.card : ℝ)) (f b))
      ≤ ∑ _b ∈ s, (1 / (s.card : ℝ)) := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
    _ = (s.card : ℝ) * (1 / (s.card : ℝ)) := by simp
    _ = 1 := mul_one_div_cancel (ne_of_gt hcard_pos)

end UnionAndMinBounds

/-! ### Neyman–Pearson optimal threshold and combined collision / miss-detection bounds -/

section ThresholdBounds

/-- Pointwise Neyman–Pearson optimality (`[IT2025, Theorem 18.6]`): when the two branch weights
are `s * ℓ` and `s * γStar` with `0 ≤ s`, choosing `γ = γStar` achieves the pointwise minimum
`s * min ℓ γStar` over every real threshold `γ`. -/
theorem neyman_pearson_indicator_eq_min {s ℓ γStar : ℝ} :
    (if ℓ ≤ γStar then s * ℓ else 0) + (if γStar < ℓ then s * γStar else 0) =
      s * min ℓ γStar := by
  by_cases h : ℓ ≤ γStar
  · simp [h, not_lt.mpr h]
  · have hlt : γStar < ℓ := lt_of_not_ge h
    simp [h, hlt, min_eq_right (le_of_lt hlt)]

/-- Pointwise optimality of `γStar` over an arbitrary threshold `γ : ℝ`. -/
theorem neyman_pearson_indicator_le {s ℓ γ γStar : ℝ} (hs : 0 ≤ s) :
    (if ℓ ≤ γStar then s * ℓ else 0) + (if γStar < ℓ then s * γStar else 0) ≤
      (if ℓ ≤ γ then s * ℓ else 0) + (if γ < ℓ then s * γStar else 0) := by
  rw [neyman_pearson_indicator_eq_min]
  by_cases h : ℓ ≤ γ
  · simp only [h, ↓reduceIte, not_lt.mpr h, add_zero]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) hs
  · have hlt : γ < ℓ := lt_of_not_ge h
    simp only [h, ↓reduceIte, hlt, zero_add]
    exact mul_le_mul_of_nonneg_left (min_le_right _ _) hs

/-- Collision-branch upper bound via probability `≤ 1` and Markov's inequality at optimal
threshold `γStar ω y = wTilde * q ω y / baseScale`, where
`ℓ ω y = p ω y * w / (baseScale * rateScale)`. -/
theorem threshold_collision_le_min {Ω Y : Type*} [Fintype Ω] [Fintype Y]
    (μ : PMF Ω) {p q : Ω → Y → ℝ}
    (hp_nonneg : ∀ ω y, 0 ≤ p ω y) (hp_sum : ∀ ω, ∑ y : Y, p ω y = 1)
    (hq_nonneg : ∀ ω y, 0 ≤ q ω y)
    {w wTilde baseScale rateScale : ℝ}
    (hw : 0 ≤ w) (hwTilde : 0 ≤ wTilde)
    (hBase : 0 < baseScale) (hRate : 0 < rateScale) :
    w * (∑ ω : Ω, ∑ y : Y, (μ ω).toReal * p ω y *
      (if p ω y * w / (baseScale * rateScale) ≤ wTilde * q ω y / baseScale then 1 else 0)) ≤
      min w (wTilde * rateScale *
        ∑ ω : Ω, ∑ y : Y, (μ ω).toReal * p ω y * (q ω y / p ω y)) := by
  refine le_min ?_ ?_
  · have hprob : (∑ ω : Ω, ∑ y : Y, (μ ω).toReal * p ω y *
        (if p ω y * w / (baseScale * rateScale) ≤ wTilde * q ω y / baseScale then 1 else 0)) ≤
          1 := by
      calc
        _ ≤ ∑ ω : Ω, ∑ y : Y, (μ ω).toReal * p ω y := by
            refine Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
            have hnonneg : 0 ≤ (μ ω).toReal * p ω y :=
              mul_nonneg ENNReal.toReal_nonneg (hp_nonneg ω y)
            split_ifs <;> linarith
        _ = ∑ ω : Ω, (μ ω).toReal * (∑ y : Y, p ω y) := by
            refine Finset.sum_congr rfl fun ω _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ ω : Ω, (μ ω).toReal := by simp [hp_sum]
        _ = 1 := PMF.sum_toReal_eq_one μ
    nlinarith
  · rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hp0 : p ω y = 0
    · rw [hp0]
      simp only [zero_mul, mul_zero, le_refl]
    · have hp_pos : 0 < p ω y := lt_of_le_of_ne (hp_nonneg ω y) (Ne.symm hp0)
      split_ifs with hle
      · have hmul : p ω y * w ≤ wTilde * rateScale * q ω y := by
          have h1 : p ω y * w / (baseScale * rateScale) * (baseScale * rateScale) ≤
              (wTilde * q ω y / baseScale) * (baseScale * rateScale) :=
            mul_le_mul_of_nonneg_right hle (le_of_lt (mul_pos hBase hRate))
          have hBne : baseScale ≠ 0 := ne_of_gt hBase
          have hBRne : baseScale * rateScale ≠ 0 := ne_of_gt (mul_pos hBase hRate)
          have hL : p ω y * w / (baseScale * rateScale) * (baseScale * rateScale) = p ω y * w :=
            div_mul_cancel₀ _ hBRne
          have hR : wTilde * q ω y / baseScale * (baseScale * rateScale) =
              wTilde * rateScale * q ω y := by
            calc
              wTilde * q ω y / baseScale * (baseScale * rateScale)
                = (wTilde * q ω y / baseScale * baseScale) * rateScale := by ring
              _ = wTilde * q ω y * rateScale := by rw [div_mul_cancel₀ _ hBne]
              _ = wTilde * rateScale * q ω y := by ring
          linarith
        have hcancel : p ω y * (q ω y / p ω y) = q ω y := mul_div_cancel₀ _ hp0
        have hμ : 0 ≤ (μ ω).toReal := ENNReal.toReal_nonneg
        calc
          w * ((μ ω).toReal * p ω y * 1)
            = (μ ω).toReal * (p ω y * w) := by ring
          _ ≤ (μ ω).toReal * (wTilde * rateScale * q ω y) :=
              mul_le_mul_of_nonneg_left hmul hμ
          _ = wTilde * rateScale * ((μ ω).toReal * (p ω y * (q ω y / p ω y))) := by
              rw [hcancel]; ring
          _ = wTilde * rateScale * ((μ ω).toReal * p ω y * (q ω y / p ω y)) := by ring
      · simp only [mul_zero]
        exact mul_nonneg (mul_nonneg hwTilde (le_of_lt hRate))
          (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (le_of_lt hp_pos))
            (div_nonneg (hq_nonneg ω y) (le_of_lt hp_pos)))

/-- Change-of-measure identity and dual upper bound for the miss-detection branch at optimal
threshold `γStar ω y = wTilde * q ω y / baseScale`. No positivity assumption on `p ω y` is needed
because `γStar ω y < ℓ ω y` with `0 ≤ γStar ω y` forces `0 < p ω y`. -/
theorem threshold_miss_le_min {Ω Y : Type*} [Fintype Ω] [Fintype Y]
    (μ : PMF Ω) {p q : Ω → Y → ℝ}
    (hp_nonneg : ∀ ω y, 0 ≤ p ω y) (hp_sum : ∀ ω, ∑ y : Y, p ω y = 1)
    (hq_nonneg : ∀ ω y, 0 ≤ q ω y)
    {w wTilde baseScale rateScale : ℝ}
    (hw : 0 ≤ w) (hwTilde : 0 ≤ wTilde)
    (hBase : 0 < baseScale) (hRate : 0 < rateScale) :
    wTilde * rateScale * (∑ ω : Ω, ∑ y : Y, (μ ω).toReal * q ω y *
      (if wTilde * q ω y / baseScale < p ω y * w / (baseScale * rateScale) then 1 else 0)) ≤
      min w (wTilde * rateScale *
        ∑ ω : Ω, ∑ y : Y, (μ ω).toReal * p ω y * (q ω y / p ω y)) := by
  have hγ_nonneg : ∀ ω y, 0 ≤ wTilde * q ω y / baseScale := fun ω y ↦
    div_nonneg (mul_nonneg hwTilde (hq_nonneg ω y)) (le_of_lt hBase)
  refine le_min ?_ ?_
  · have hterm : ∀ ω y,
        wTilde * rateScale * ((μ ω).toReal * q ω y *
          (if wTilde * q ω y / baseScale < p ω y * w / (baseScale * rateScale) then 1 else 0)) ≤
          w * ((μ ω).toReal * p ω y) := by
      intro ω y
      split_ifs with hlt
      · have hmul : wTilde * rateScale * q ω y ≤ p ω y * w := by
          have h1 : (wTilde * q ω y / baseScale) * (baseScale * rateScale) <
              (p ω y * w / (baseScale * rateScale)) * (baseScale * rateScale) :=
            mul_lt_mul_of_pos_right hlt (mul_pos hBase hRate)
          have hBne : baseScale ≠ 0 := ne_of_gt hBase
          have hBRne : baseScale * rateScale ≠ 0 := ne_of_gt (mul_pos hBase hRate)
          have hR : p ω y * w / (baseScale * rateScale) * (baseScale * rateScale) = p ω y * w :=
            div_mul_cancel₀ _ hBRne
          have hL : wTilde * q ω y / baseScale * (baseScale * rateScale) =
              wTilde * rateScale * q ω y := by
            calc
              wTilde * q ω y / baseScale * (baseScale * rateScale)
                = (wTilde * q ω y / baseScale * baseScale) * rateScale := by ring
              _ = wTilde * q ω y * rateScale := by rw [div_mul_cancel₀ _ hBne]
              _ = wTilde * rateScale * q ω y := by ring
          linarith
        calc
          wTilde * rateScale * ((μ ω).toReal * q ω y * 1)
            = (μ ω).toReal * (wTilde * rateScale * q ω y) := by ring
          _ ≤ (μ ω).toReal * (p ω y * w) :=
              mul_le_mul_of_nonneg_left hmul ENNReal.toReal_nonneg
          _ = w * ((μ ω).toReal * p ω y) := by ring
      · simp only [mul_zero]
        exact mul_nonneg hw (mul_nonneg ENNReal.toReal_nonneg (hp_nonneg ω y))
    calc
      wTilde * rateScale * (∑ ω : Ω, ∑ y : Y, (μ ω).toReal * q ω y *
          (if wTilde * q ω y / baseScale < p ω y * w / (baseScale * rateScale) then 1 else 0))
        = ∑ ω : Ω, ∑ y : Y, wTilde * rateScale * ((μ ω).toReal * q ω y *
            (if wTilde * q ω y / baseScale < p ω y * w / (baseScale * rateScale)
              then 1 else 0)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun ω _ ↦ Finset.mul_sum _ _ _
      _ ≤ ∑ ω : Ω, ∑ y : Y, w * ((μ ω).toReal * p ω y) :=
          Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun y _ ↦ hterm ω y
      _ = w * ∑ ω : Ω, (μ ω).toReal * (∑ y : Y, p ω y) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = w * ∑ ω : Ω, (μ ω).toReal := by simp [hp_sum]
      _ = w := by rw [PMF.sum_toReal_eq_one μ, mul_one]
  · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hwTilde (le_of_lt hRate))
    refine Finset.sum_le_sum fun ω _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
    split_ifs with hlt
    · have hℓ_pos : 0 < p ω y * w / (baseScale * rateScale) :=
        lt_of_le_of_lt (hγ_nonneg ω y) hlt
      have hpw_pos : 0 < p ω y * w :=
        (div_pos_iff_of_pos_right (mul_pos hBase hRate)).mp hℓ_pos
      have hp0 : p ω y ≠ 0 := fun h ↦ by simp [h] at hpw_pos
      have hcancel : p ω y * (q ω y / p ω y) = q ω y := mul_div_cancel₀ _ hp0
      calc
        (μ ω).toReal * q ω y * 1 = (μ ω).toReal * (p ω y * (q ω y / p ω y)) := by
          rw [mul_one, hcancel]
        _ = (μ ω).toReal * p ω y * (q ω y / p ω y) := by ring
        _ ≤ (μ ω).toReal * p ω y * (q ω y / p ω y) := le_rfl
    · simp only [mul_zero]
      exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hp_nonneg ω y))
        (div_nonneg (hq_nonneg ω y) (hp_nonneg ω y))

/-- Combined collision-plus-miss-detection upper bound at the optimal threshold `γStar`, yielding
`2 * min w (wTilde * rateScale * E[q / p])`. -/
theorem threshold_collision_add_miss_le {Ω Y : Type*} [Fintype Ω] [Fintype Y]
    (μ : PMF Ω) {p q : Ω → Y → ℝ}
    (hp_nonneg : ∀ ω y, 0 ≤ p ω y) (hp_sum : ∀ ω, ∑ y : Y, p ω y = 1)
    (hq_nonneg : ∀ ω y, 0 ≤ q ω y)
    {w wTilde baseScale rateScale : ℝ}
    (hw : 0 ≤ w) (hwTilde : 0 ≤ wTilde)
    (hBase : 0 < baseScale) (hRate : 0 < rateScale) :
    w * (∑ ω : Ω, ∑ y : Y, (μ ω).toReal * p ω y *
        (if p ω y * w / (baseScale * rateScale) ≤ wTilde * q ω y / baseScale then 1 else 0)) +
      wTilde * rateScale * (∑ ω : Ω, ∑ y : Y, (μ ω).toReal * q ω y *
        (if wTilde * q ω y / baseScale < p ω y * w / (baseScale * rateScale) then 1 else 0)) ≤
      2 * min w (wTilde * rateScale *
        ∑ ω : Ω, ∑ y : Y, (μ ω).toReal * p ω y * (q ω y / p ω y)) := by
  have h1 := threshold_collision_le_min μ hp_nonneg hp_sum hq_nonneg hw hwTilde hBase hRate
  have h2 := threshold_miss_le_min μ hp_nonneg hp_sum hq_nonneg hw hwTilde hBase hRate
  linarith

end ThresholdBounds

/-! ### Probabilistic-method existence from ensemble expectation -/

section ProbabilisticMethod

/-- Probabilistic method on a finite probability mass function: if the expectation of `cost` under
`μ : PMF α` is at most `B`, then some element `a : α` satisfies `cost a ≤ B`. -/
theorem exists_le_of_pmf_expect_le {α : Type*} [Fintype α]
    (μ : PMF α) (cost : α → ℝ) {B : ℝ}
    (hExp : ∑ a : α, (μ a).toReal * cost a ≤ B) :
    ∃ a : α, cost a ≤ B := by
  by_contra! hgt
  have hstrict : B < ∑ a : α, (μ a).toReal * cost a := by
    have hsum1 : ∑ a : α, (μ a).toReal = 1 := PMF.sum_toReal_eq_one μ
    obtain ⟨a₀, ha₀⟩ : ∃ a : α, 0 < (μ a).toReal := by
      by_contra! hall
      have hzero : ∀ a : α, (μ a).toReal = 0 := fun a ↦
        le_antisymm (hall a) ENNReal.toReal_nonneg
      simp [hzero] at hsum1
    calc
      B = (∑ a : α, (μ a).toReal) * B := by rw [hsum1, one_mul]
      _ = ∑ a : α, (μ a).toReal * B := Finset.sum_mul _ _ _
      _ < ∑ a : α, (μ a).toReal * cost a := by
          refine Finset.sum_lt_sum (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, ?_⟩
          · exact mul_le_mul_of_nonneg_left (le_of_lt (hgt a)) ENNReal.toReal_nonneg
          · exact mul_lt_mul_of_pos_left (hgt a₀) ha₀
  linarith

/-- `pmfExpect` form of the probabilistic method on any `[Finite α]`. -/
theorem exists_le_of_pmfExpect_le {α : Type*} [Finite α]
    (μ : PMF α) (cost : α → ℝ) {B : ℝ}
    (hExp : pmfExpect μ cost ≤ B) :
    ∃ a : α, cost a ≤ B := by
  cases nonempty_fintype α
  rw [pmfExpect_eq_sum] at hExp
  exact exists_le_of_pmf_expect_le μ cost hExp

end ProbabilisticMethod

end Papers.arxiv_2511_17718
