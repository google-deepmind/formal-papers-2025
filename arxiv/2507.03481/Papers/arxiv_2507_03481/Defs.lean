module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: AmirPouya Moeini, Albert Guillén i
   Fàbregas, "Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent",
   arXiv:2507.03481 (v1), https://arxiv.org/abs/2507.03481. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import PaperLib.Optimization.Minimax.SionMinimax
public import PaperLib.Probability.LargeDeviations.Sanov
public import PaperLib.Probability.ProbabilityMassFunction.Subdistribution
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.EReal.Operations
public import TauCeti.Probability.ProbabilityMassFunction.Finite
public import TauCeti.Probability.Process.EmpiricalMeasure

import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Method of Types, KL Divergence, and Source Reliability Duality (`arXiv:2507.03481v3`)

Foundational source-side definitions and lemmas for Moeini and Guillén i Fàbregas,
*Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent*
(`arXiv:2507.03481v3`, Sections I–II):

* Memoryless extensions (`PMF.iidPMF`), empirical distributions (`empType`), $k$-type sets
  (`empTypes`), and type classes (`typeClassFin`), together with bridges to
  `TauCeti.Probability` / `PaperLib.Probability.LargeDeviations.Sanov` bounds.
* Discrete Kullback–Leibler divergence on `PMF`s (`klDivPMF`), Gallager's source exponent
  `sourceExpGallager` ($E_s(\rho, P_V)$), and Csiszár's source reliability function
  `sourceExponent` ($e(R, P_V)$), including strong primal–dual equality via Sion's minimax theorem,
  convexity, finiteness characterization, and asymptotic limit as $\rho \to \infty$.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Memoryless Extensions, Empirical Types, and Method of Types -/

section MethodOfTypes

variable {α : Type*}

/-- Real-valued pointwise evaluation of `PMF.iidPMF k P` at `v : Fin k → α`. -/
theorem toReal_iidPMF_apply (P : PMF α) (k : ℕ) (v : Fin k → α) :
    (PMF.iidPMF k P v).toReal = ∏ i : Fin k, (P (v i)).toReal := by
  rw [PMF.iidPMF_apply, ENNReal.toReal_prod]

variable [Fintype α]

/-- Factoring `PMF.iidPMF k P v` by letter multiplicities `|{i | v i = a}|`. -/
theorem iidPMF_eq_prod_pow_count (P : PMF α) (k : ℕ) (v : Fin k → α) [DecidableEq α] :
    PMF.iidPMF k P v = ∏ a : α, P a ^ (Finset.univ.filter fun i : Fin k ↦ v i = a).card := by
  have hfib : (∏ i : Fin k, P (v i)) =
      ∏ a : α, ∏ _i ∈ Finset.univ.filter (fun i : Fin k ↦ v i = a), P a := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := v) (fun i _ ↦ Finset.mem_univ (v i))]
    refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_congr rfl fun i hi ↦ ?_
    rw [(Finset.mem_filter.mp hi).2]
  rw [PMF.iidPMF_apply, hfib]
  refine Finset.prod_congr rfl fun a _ ↦ Finset.prod_const _

/-- Real-valued multiplicity factorization of `PMF.iidPMF k P v`. -/
theorem toReal_iidPMF_eq_prod_pow_count (P : PMF α) (k : ℕ) (v : Fin k → α) [DecidableEq α] :
    (PMF.iidPMF k P v).toReal =
      ∏ a : α, (P a).toReal ^ (Finset.univ.filter fun i : Fin k ↦ v i = a).card := by
  rw [iidPMF_eq_prod_pow_count, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun a _ ↦ ENNReal.toReal_pow _ _

lemma sum_filter_eq_card {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    [DecidableEq α] :
    (∑ a : α, ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ≥0∞) / (n : ℝ≥0∞)) = 1 := by
  have hdisj : ((Finset.univ : Finset α) : Set α).PairwiseDisjoint
      (fun a ↦ Finset.univ.filter fun i : Fin n ↦ x i = a) :=
    fun a _ b _ hab ↦ Finset.disjoint_left.mpr fun i hia hib ↦
      hab ((Finset.mem_filter.mp hia).2.symm.trans (Finset.mem_filter.mp hib).2)
  have huniv : (Finset.univ.biUnion fun a : α ↦
      Finset.univ.filter fun i : Fin n ↦ x i = a) = Finset.univ := by ext i; simp
  have hsum_nat : (∑ a : α, (Finset.univ.filter fun i : Fin n ↦ x i = a).card) = n := by
    simpa [huniv] using (Finset.card_biUnion hdisj).symm
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hsum_nat,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n)]

/-- Empirical distribution (type)
$\hat{P}_{\mathbf{x}}(a) = \frac{1}{n} \sum_{i=1}^n \mathbf{1}\{x_i = a\}$
of a length-$n$ sequence `x : Fin n → α` for `0 < n`. -/
def empType {n : ℕ} (hn : 0 < n) (x : Fin n → α) : PMF α :=
  PMF.ofFintype (fun a ↦
    ((@Finset.filter (Fin n) (fun i ↦ x i = a) (Classical.decPred _) Finset.univ).card : ℝ≥0∞) /
      (n : ℝ≥0∞))
    (by classical exact sum_filter_eq_card hn x)

/-- Pointwise `ENNReal` mass of `empType hn x` at `a : α`. -/
@[simp, grind =]
theorem empType_apply {n : ℕ} (hn : 0 < n) (x : Fin n → α) (a : α) :
    empType hn x a =
      ((@Finset.filter (Fin n) (fun i ↦ x i = a) (Classical.decPred _) Finset.univ).card :
        ℝ≥0∞) / (n : ℝ≥0∞) := rfl

/-- Pointwise real mass of `empType hn x` at `a : α`. -/
theorem toReal_empType_apply {n : ℕ} (hn : 0 < n) (x : Fin n → α) (a : α) [DecidableEq α] :
    (empType hn x a).toReal =
      ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) / (n : ℝ) := by
  classical
  rw [empType_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  congr 1
  rw [Finset.filter_congr_decidable]

/-- Count of symbol `a` in `x` expressed via `empType`. -/
theorem count_eq_mul_empType {n : ℕ} (hn : 0 < n) (x : Fin n → α) (a : α) [DecidableEq α] :
    ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) =
      (n : ℝ) * (empType hn x a).toReal := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [toReal_empType_apply]; field_simp

/-- Two sequences with the same empirical distribution have identical counts of every letter. -/
theorem count_eq_of_empType_eq {n : ℕ} (hn : 0 < n) {x y : Fin n → α} [DecidableEq α]
    (hxy : empType hn x = empType hn y) (a : α) :
    (Finset.univ.filter fun i : Fin n ↦ x i = a).card =
      (Finset.univ.filter fun i : Fin n ↦ y i = a).card := by
  have hreal : ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) =
      ((Finset.univ.filter fun i : Fin n ↦ y i = a).card : ℝ) := by
    rw [count_eq_mul_empType hn x a, count_eq_mul_empType hn y a, hxy]
  exact Nat.cast_injective hreal

/-- Sequences with the same empirical distribution have identical `PMF.iidPMF` probability. -/
theorem iidPMF_eq_of_empType_eq (P : PMF α) {k : ℕ} (hk : 0 < k) {v₁ v₂ : Fin k → α}
    (hv : empType hk v₁ = empType hk v₂) :
    PMF.iidPMF k P v₁ = PMF.iidPMF k P v₂ := by
  classical
  rw [iidPMF_eq_prod_pow_count, iidPMF_eq_prod_pow_count]
  refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [count_eq_of_empType_eq hk hv a]

end MethodOfTypes

/-- The finite set $\mathcal{P}_n(\alpha)$ of all $n$-types on `α`. -/
def empTypes (α : Type*) [Fintype α] (n : ℕ) : Finset (PMF α) :=
  match n with
  | 0 => ∅
  | m + 1 => @Finset.image (Fin (m + 1) → α) (PMF α) (Classical.decEq _)
      (fun x : Fin (m + 1) → α ↦ empType (Nat.succ_pos m) x) Finset.univ

section MethodOfTypesTail

variable {α : Type*} [Fintype α]

/-- Membership in `empTypes α n` for positive blocklength `0 < n`. -/
@[simp, grind =]
theorem mem_empTypes_iff {n : ℕ} (hn : 0 < n) (Q : PMF α) :
    Q ∈ empTypes α n ↔ ∃ x : Fin n → α, empType hn x = Q := by
  classical
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m =>
    simp only [empTypes, Finset.mem_image, Finset.mem_univ, true_and]

/-- `empType hn x` belongs to `empTypes α n`. -/
theorem empType_mem_empTypes {n : ℕ} (hn : 0 < n) (x : Fin n → α) :
    empType hn x ∈ empTypes α n :=
  (mem_empTypes_iff hn _).2 ⟨x, rfl⟩

/-- When `α` is nonempty and `0 < n`, `empTypes α n` is nonempty. -/
theorem empTypes_nonempty [Nonempty α] {n : ℕ} (hn : 0 < n) :
    (empTypes α n).Nonempty := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  exact ⟨empType hn (fun _ ↦ a₀), empType_mem_empTypes hn _⟩

/-- The type class $\mathcal{T}^n(Q) = \{\mathbf{x} \in \alpha^n \mid \hat{P}_{\mathbf{x}} = Q\}$
as a `Finset`. -/
def typeClassFin {n : ℕ} (hn : 0 < n) (Q : PMF α) : Finset (Fin n → α) :=
  @Finset.filter (Fin n → α) (fun x : Fin n → α ↦ empType hn x = Q)
    (Classical.decPred _) Finset.univ

/-- Membership in `typeClassFin hn Q`. -/
@[simp, grind =]
theorem mem_typeClassFin_iff {n : ℕ} (hn : 0 < n) (Q : PMF α) (x : Fin n → α) :
    x ∈ typeClassFin hn Q ↔ empType hn x = Q := by
  classical
  simp [typeClassFin]

/-- `typeClassFin hn Q` is nonempty if and only if `Q ∈ empTypes α n`. -/
theorem typeClassFin_nonempty_iff {n : ℕ} (hn : 0 < n) (Q : PMF α) :
    (typeClassFin hn Q).Nonempty ↔ Q ∈ empTypes α n := by
  rw [mem_empTypes_iff hn Q, Finset.Nonempty]
  simp_rw [mem_typeClassFin_iff]

/-- Distinct types have disjoint type classes. -/
theorem disjoint_typeClassFin {n : ℕ} (hn : 0 < n) {Q₁ Q₂ : PMF α} (h : Q₁ ≠ Q₂) :
    Disjoint (typeClassFin hn Q₁) (typeClassFin hn Q₂) :=
  Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
    h (((mem_typeClassFin_iff hn Q₁ _).1 hx₁).symm.trans ((mem_typeClassFin_iff hn Q₂ _).1 hx₂))

/-- Partitioning `Fin n → α` by `empTypes α n` via `typeClassFin`. -/
theorem sum_fiberwise_empTypes {β : Type*} [AddCommMonoid β] {n : ℕ} (hn : 0 < n)
    (f : (Fin n → α) → β) :
    (∑ x : Fin n → α, f x) =
      ∑ Q ∈ empTypes α n, ∑ x ∈ typeClassFin hn Q, f x := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := empType hn)
    (fun x _ ↦ empType_mem_empTypes hn x)]
  rfl

/-- Bridge from `empType (Nat.succ_pos m) x` to `TauCeti.Probability.empiricalMeasureOfFintype`. -/
theorem empType_toMeasure_eq_empiricalMeasure [MeasurableSpace α] [MeasurableSingletonClass α]
    (m : ℕ) (x : Fin (m + 1) → α) :
    (empType (Nat.succ_pos m) x).toMeasure =
      (TauCeti.Probability.empiricalMeasureOfFintype x : Measure α) := by
  classical
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), empType_apply]
  rw [TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton a)]
  simp only [Fintype.card_fin, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply,
    div_eq_mul_inv, mul_comm]
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Polynomial upper bound on the number of $n$-types: `|(empTypes α n)| ≤ (n + 1) ^ |α|`. -/
theorem card_empTypes_le [Nonempty α] (n : ℕ) :
    (empTypes α n).card ≤ (n + 1) ^ Fintype.card α := by
  classical
  cases n with
  | zero => simp [empTypes]
  | succ m =>
    let _ : MeasurableSpace α := ⊤
    have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
    let S := (TauCeti.Probability.finite_empiricalTypes (α := α) m).toFinset
    let toPM : PMF α → ProbabilityMeasure α := fun Q ↦ Q.toMeasure.toProbabilityMeasure
    have hcard_eq : (empTypes α (m + 1)).card ≤ S.card := by
      refine Finset.card_le_card_of_injOn toPM (fun Q hQ ↦ ?_) (fun Q₁ _ Q₂ _ h ↦ ?_)
      · obtain ⟨x, rfl⟩ := (mem_empTypes_iff (Nat.succ_pos m) Q).1 hQ
        rw [Finset.mem_coe,
          (TauCeti.Probability.finite_empiricalTypes (α := α) m).mem_toFinset,
          TauCeti.Probability.mem_empiricalTypes_iff]
        exact ⟨x, ProbabilityMeasure.toMeasure_injective
          (empType_toMeasure_eq_empiricalMeasure m x).symm⟩
      · exact PMF.toMeasure_injective (congrArg ProbabilityMeasure.toMeasure h)
    have hsanov := (TauCeti.Probability.ncard_empiricalTypes_bounds (α := α) m).2
    rw [Set.ncard_eq_toFinset_card _
      (TauCeti.Probability.finite_empiricalTypes (α := α) m)] at hsanov
    exact hcard_eq.trans (by simpa [Nat.add_assoc] using hsanov)

/-- Exact mass of a type class $\mathcal{T}^n(Q)$ under $P^n$ for $Q \in \mathcal{P}_n(\alpha)$
with $Q.\mathrm{support} \subseteq P.\mathrm{support}$:
$P^n(\mathcal{T}^n(Q)) = |\mathcal{T}^n(Q)| \cdot \exp(-n(H(Q) + D(Q \Vert P)))$. -/
theorem sum_iidPMF_typeClassFin_eq_card_mul_exp (P : PMF α) {n : ℕ} (hn : 0 < n)
    {Q : PMF α} (hsub : Q.support ⊆ P.support) :
    (∑ x ∈ typeClassFin hn Q, (PMF.iidPMF n P x).toReal) =
      ((typeClassFin hn Q).card : ℝ) *
        Real.exp (-(n : ℝ) * (pmfShannonEntropyReal Q +
          discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal))) := by
  classical
  have hterm : ∀ x ∈ typeClassFin hn Q, (PMF.iidPMF n P x).toReal =
      Real.exp (-(n : ℝ) * (pmfShannonEntropyReal Q +
        discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal))) := by
    intro x hx
    rw [mem_typeClassFin_iff] at hx
    rw [toReal_iidPMF_eq_prod_pow_count]
    have hprod_pos : ∀ a : α, 0 < (P a).toReal ^
        (Finset.univ.filter fun i : Fin n ↦ x i = a).card := by
      intro a
      by_cases hca : (Finset.univ.filter fun i : Fin n ↦ x i = a).card = 0
      · simp [hca]
      · have hqa : Q a ≠ 0 := by
          intro h0
          have hr : (Finset.univ.filter fun i : Fin n ↦ x i = a).card = 0 := by
            have := congrArg (fun r : PMF α ↦ (r a).toReal) hx
            rw [toReal_empType_apply, h0, ENNReal.toReal_zero,
              div_eq_zero_iff] at this
            rcases this with h1 | h2
            · exact Nat.cast_eq_zero.1 h1
            · exact False.elim (hn.ne' (Nat.cast_eq_zero.1 h2))
          exact hca hr
        have hpa : P a ≠ 0 := hsub ((Q.mem_support_iff a).2 hqa)
        exact pow_pos (ENNReal.toReal_pos hpa (P.apply_ne_top a)) _
    rw [← Real.exp_log (Finset.prod_pos fun a _ ↦ hprod_pos a),
      Real.log_prod (fun a _ ↦ (hprod_pos a).ne')]
    congr 1
    simp_rw [Real.log_pow]
    have hcount_eq : ∀ a : α, ((Finset.univ.filter fun i : Fin n ↦ x i = a).card : ℝ) =
        (n : ℝ) * (Q a).toReal := fun a ↦ by
      have hc := count_eq_mul_empType hn x a
      rw [hx] at hc
      exact hc
    simp_rw [hcount_eq, mul_assoc, ← Finset.mul_sum]
    rw [pmfShannonEntropyReal_def, discreteKLDiv_eq_sum]
    have hsum_neg : (∑ a : α, (Q a).toReal * Real.log (P a).toReal) =
        -(∑ a : α, (Real.negMulLog (Q a).toReal +
          (Q a).toReal * Real.log ((Q a).toReal / (P a).toReal))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hqa : Q a = 0
      · simp [hqa]
      · have hpa : P a ≠ 0 := hsub ((Q.mem_support_iff a).2 hqa)
        have hqa_pos : 0 < (Q a).toReal := ENNReal.toReal_pos hqa (Q.apply_ne_top a)
        have hpa_pos : 0 < (P a).toReal := ENNReal.toReal_pos hpa (P.apply_ne_top a)
        rw [Real.negMulLog, Real.log_div hqa_pos.ne' hpa_pos.ne']
        ring
    rw [hsum_neg, Finset.sum_add_distrib]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- When `¬ (Q.support ⊆ P.support)`, every word in `typeClassFin hn Q` has
`PMF.iidPMF n P x = 0`. -/
theorem sum_iidPMF_typeClassFin_eq_zero_of_not_support_subset (P : PMF α) {n : ℕ} (hn : 0 < n)
    {Q : PMF α} (hnsub : ¬ Q.support ⊆ P.support) :
    (∑ x ∈ typeClassFin hn Q, (PMF.iidPMF n P x).toReal) = 0 := by
  classical
  obtain ⟨a₀, ha₀Q, ha₀P⟩ := Set.not_subset.1 hnsub
  rw [PMF.mem_support_iff] at ha₀Q ha₀P
  rw [not_not] at ha₀P
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [mem_typeClassFin_iff] at hx
  have hcnt_pos : 0 < (Finset.univ.filter fun i : Fin n ↦ x i = a₀).card := by
    by_contra h0
    rw [not_lt, Nat.le_zero] at h0
    have := congrArg (fun r : PMF α ↦ r a₀) hx
    rw [empType_apply, h0, Nat.cast_zero, ENNReal.zero_div] at this
    exact ha₀Q this.symm
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hcnt_pos
  have hxi : x i₀ = a₀ := (Finset.mem_filter.mp hi₀).2
  rw [toReal_iidPMF_apply]
  have hzero : (P (x i₀)).toReal = 0 := by rw [hxi, ha₀P, ENNReal.toReal_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) hzero

/-- Upper bound on type-class probability under $P^n$:
`∑ x ∈ typeClassFin hn Q, (PMF.iidPMF n P x).toReal ≤ Real.exp (-n * D(Q ‖ P))`
when `Q.support ⊆ P.support`. -/
theorem sum_iidPMF_typeClassFin_le (P : PMF α) {n : ℕ} (hn : 0 < n)
    {Q : PMF α} (hsub : Q.support ⊆ P.support) :
    (∑ x ∈ typeClassFin hn Q, (PMF.iidPMF n P x).toReal) ≤
      Real.exp (-(n : ℝ) * discreteKLDiv (fun a ↦ (Q a).toReal) (fun a ↦ (P a).toReal)) := by
  have hself : ((typeClassFin hn Q).card : ℝ) *
      Real.exp (-(n : ℝ) * pmfShannonEntropyReal Q) ≤ 1 := by
    have hle1 : (∑ x ∈ typeClassFin hn Q, (PMF.iidPMF n Q x).toReal) ≤ 1 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq (PMF.iidPMF n Q).sum_toReal_eq_one
    rw [sum_iidPMF_typeClassFin_eq_card_mul_exp Q hn Subset.rfl,
      discreteKLDiv_self, add_zero] at hle1
    exact hle1
  rw [sum_iidPMF_typeClassFin_eq_card_mul_exp P hn hsub, mul_add, Real.exp_add, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hself (Real.exp_pos _).le).trans_eq (one_mul _)

/-- Type-class cardinality upper bound:
`|(typeClassFin hn Q)| ≤ Real.exp (n * pmfShannonEntropyReal Q)`. -/
theorem card_typeClassFin_le_exp {n : ℕ} (hn : 0 < n) (Q : PMF α) :
    ((typeClassFin hn Q).card : ℝ) ≤ Real.exp (n * pmfShannonEntropyReal Q) := by
  have hle1 : (∑ x ∈ typeClassFin hn Q, (PMF.iidPMF n Q x).toReal) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun _ _ _ ↦ ENNReal.toReal_nonneg).trans_eq (PMF.iidPMF n Q).sum_toReal_eq_one
  rw [sum_iidPMF_typeClassFin_eq_card_mul_exp Q hn Subset.rfl,
    discreteKLDiv_self, add_zero] at hle1
  calc ((typeClassFin hn Q).card : ℝ)
      = ((typeClassFin hn Q).card : ℝ) * Real.exp (-(n : ℝ) * pmfShannonEntropyReal Q) *
          Real.exp ((n : ℝ) * pmfShannonEntropyReal Q) := by
        rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ 1 * Real.exp ((n : ℝ) * pmfShannonEntropyReal Q) :=
        mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    _ = Real.exp ((n : ℝ) * pmfShannonEntropyReal Q) := one_mul _

/-- Lower bound on type-class probability under $Q^n$ for $Q \in \mathcal{P}_n(\alpha)$:
`((n + 1) ^ |α|)⁻¹ ≤ ∑ x ∈ typeClassFin hn Q, (PMF.iidPMF n Q x).toReal`. -/
theorem inv_pow_le_sum_iidPMF_self [Nonempty α] {n : ℕ} (hn : 0 < n)
    {Q : PMF α} (hQ : Q ∈ empTypes α n) :
    (((n + 1 : ℝ) ^ Fintype.card α)⁻¹) ≤ ∑ x ∈ typeClassFin hn Q, (PMF.iidPMF n Q x).toReal := by
  classical
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m =>
    let _ : MeasurableSpace α := ⊤
    have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
    let Qpm : ProbabilityMeasure α := Q.toMeasure.toProbabilityMeasure
    obtain ⟨x₀, hx₀⟩ := (mem_empTypes_iff (Nat.succ_pos m) Q).1 hQ
    have hQm : Qpm ∈ TauCeti.Probability.empiricalTypes α m := by
      rw [TauCeti.Probability.mem_empiricalTypes_iff]
      exact ⟨x₀, ProbabilityMeasure.toMeasure_injective
        ((empType_toMeasure_eq_empiricalMeasure m x₀).symm.trans (by rw [hx₀]; rfl))⟩
    have hsanov :=
      TauCeti.Probability.inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass Qpm hQm
    rw [TauCeti.Probability.sanovRate_self, EReal.coe_ennreal_zero, mul_zero,
      EReal.exp_zero, mul_one] at hsanov
    have hmeas_eq : Measure.pi (fun _ : Fin (m + 1) ↦ (Qpm : Measure α))
        (TauCeti.Probability.typeClass m Qpm) =
        ENNReal.ofReal
          (∑ x ∈ typeClassFin (Nat.succ_pos m) Q, (PMF.iidPMF (m + 1) Q x).toReal) := by
      have hsub_eq : (TauCeti.Probability.typeClass m Qpm : Set (Fin (m + 1) → α)) =
          (typeClassFin (Nat.succ_pos m) Q : Set (Fin (m + 1) → α)) := by
        ext x
        rw [TauCeti.Probability.mem_typeClass_iff, Finset.mem_coe, mem_typeClassFin_iff]
        refine ⟨fun h ↦ PMF.toMeasure_injective ?_,
          fun h ↦ ProbabilityMeasure.toMeasure_injective ?_⟩
        · rw [empType_toMeasure_eq_empiricalMeasure]; exact congrArg ProbabilityMeasure.toMeasure h
        · exact (empType_toMeasure_eq_empiricalMeasure m x).symm.trans (by rw [h]; rfl)
      rw [hsub_eq, ← sum_measure_singleton]
      have hsing : ∀ x : Fin (m + 1) → α,
          Measure.pi (fun _ : Fin (m + 1) ↦ (Qpm : Measure α)) {x} = PMF.iidPMF (m + 1) Q x :=
        fun x ↦ by
          rw [← Set.univ_pi_singleton, Measure.pi_pi, PMF.iidPMF_apply]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          exact Q.toMeasure_apply_singleton (x i) (measurableSet_singleton (x i))
      simp_rw [hsing, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
      refine Finset.sum_congr rfl fun x _ ↦
        (ENNReal.ofReal_toReal ((PMF.iidPMF (m + 1) Q).apply_ne_top x)).symm
    rw [hmeas_eq] at hsanov
    have hbase : (((m : ℝ≥0∞) + 2) ^ Fintype.card α)⁻¹ =
        ENNReal.ofReal ((((m : ℝ) + 2) ^ Fintype.card α)⁻¹) := by
      have hpos : (0 : ℝ) < ((m : ℝ) + 2) ^ Fintype.card α := by positivity
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_two, ENNReal.ofReal_natCast,
        ENNReal.ofReal_ofNat]
    rw [hbase, ENNReal.ofReal_le_ofReal_iff
      (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)] at hsanov
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hsanov

/-- Type-class cardinality lower bound for $Q \in \mathcal{P}_n(\alpha)$:
`((n + 1) ^ |α|)⁻¹ * Real.exp (n * H(Q)) ≤ |(typeClassFin hn Q)|`. -/
theorem inv_pow_mul_exp_le_card_typeClassFin [Nonempty α] {n : ℕ} (hn : 0 < n)
    {Q : PMF α} (hQ : Q ∈ empTypes α n) :
    (((n + 1 : ℝ) ^ Fintype.card α)⁻¹) * Real.exp ((n : ℝ) * pmfShannonEntropyReal Q) ≤
      ((typeClassFin hn Q).card : ℝ) := by
  have h1 := inv_pow_le_sum_iidPMF_self hn hQ
  rw [sum_iidPMF_typeClassFin_eq_card_mul_exp Q hn Subset.rfl, discreteKLDiv_self, add_zero] at h1
  calc (((n + 1 : ℝ) ^ Fintype.card α)⁻¹) * Real.exp ((n : ℝ) * pmfShannonEntropyReal Q)
      ≤ (((typeClassFin hn Q).card : ℝ) * Real.exp (-(n : ℝ) * pmfShannonEntropyReal Q)) *
          Real.exp ((n : ℝ) * pmfShannonEntropyReal Q) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = ((typeClassFin hn Q).card : ℝ) := by
        rw [mul_assoc, ← Real.exp_add]; simp

/-- $\ell^1$ quantization density of $n$-types: for any $Q : \mathrm{PMF}\,\alpha$ and `0 < n`,
there is `Qn ∈ empTypes α n` with `Qn.support ⊆ Q.support` and
`∑ a, |(Qn a).toReal - (Q a).toReal| ≤ |α| / n`. -/
theorem exists_empTypes_support_subset_l1_le {n : ℕ} (hn : 0 < n) (Q : PMF α) :
    ∃ Qn ∈ empTypes α n, Qn.support ⊆ Q.support ∧
      ∑ a : α, |(Qn a).toReal - (Q a).toReal| ≤ (Fintype.card α : ℝ) / (n : ℝ) := by
  classical
  obtain ⟨a₀, _⟩ := Q.support_nonempty
  have _ : Nonempty α := ⟨a₀⟩
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ m =>
    let _ : MeasurableSpace α := ⊤
    have _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
    let Qpm : ProbabilityMeasure α := Q.toMeasure.toProbabilityMeasure
    obtain ⟨ν, hν_mem, hν_ac, hν_l1⟩ :=
      TauCeti.Probability.exists_empiricalTypes_absolutelyContinuous_l1_le Qpm m
    obtain ⟨x, hx⟩ := (TauCeti.Probability.mem_empiricalTypes_iff).1 hν_mem
    refine ⟨empType (Nat.succ_pos m) x, empType_mem_empTypes (Nat.succ_pos m) x, ?_, ?_⟩
    · intro a ha
      rw [PMF.mem_support_iff] at ha ⊢
      intro hqa
      apply ha
      have hmeas_eq : (empType (Nat.succ_pos m) x).toMeasure = (ν : Measure α) := by
        rw [empType_toMeasure_eq_empiricalMeasure, hx]
      have hqa0 : (Qpm : Measure α) {a} = 0 := by
        change Q.toMeasure {a} = 0
        rw [Q.toMeasure_apply_singleton a (measurableSet_singleton a), hqa]
      have hν0 : (ν : Measure α) {a} = 0 := hν_ac hqa0
      rw [← hmeas_eq, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)] at hν0
      exact hν0
    · have hmeas_eq : (empType (Nat.succ_pos m) x).toMeasure = (ν : Measure α) := by
        rw [empType_toMeasure_eq_empiricalMeasure, hx]
      have hterm : ∀ a : α, |(empType (Nat.succ_pos m) x a).toReal - (Q a).toReal| =
          |(ν : Measure α).real {a} - (Qpm : Measure α).real {a}| := fun a ↦ by
        rw [← hmeas_eq, measureReal_def, measureReal_def,
          PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
        change |(empType (Nat.succ_pos m) x a).toReal - (Q a).toReal| =
          |(empType (Nat.succ_pos m) x a).toReal - (Q.toMeasure {a}).toReal|
        rw [Q.toMeasure_apply_singleton a (measurableSet_singleton a)]
      simp_rw [hterm]
      simpa [Nat.add_assoc] using hν_l1

end MethodOfTypesTail

/-! ### Discrete Kullback–Leibler Divergence and Source Reliability Duality -/

section SourceExponent

variable {V : Type*} [Fintype V]

/-- Discrete Kullback–Leibler divergence `klDivPMF P Q` in `EReal`: finite `discreteKLDiv`
when `P.support ⊆ Q.support`, and `⊤` otherwise. -/
def klDivPMF {β : Type*} [Fintype β] (P Q : PMF β) : EReal :=
  @ite EReal (P.support ⊆ Q.support) (Classical.propDecidable _)
    (discreteKLDiv (fun b ↦ (P b).toReal) (fun b ↦ (Q b).toReal) : EReal)
    ⊤

/-- Definitional unfolding of `klDivPMF`. -/
lemma klDivPMF_def {β : Type*} [Fintype β] (P Q : PMF β) :
    klDivPMF P Q =
      @ite EReal (P.support ⊆ Q.support) (Classical.propDecidable _)
        (discreteKLDiv (fun b ↦ (P b).toReal) (fun b ↦ (Q b).toReal) : EReal)
        ⊤ := rfl

/-- `klDivPMF P Q` when `P.support ⊆ Q.support`. -/
theorem klDivPMF_of_support_subset {β : Type*} [Fintype β] {P Q : PMF β}
    (hsub : P.support ⊆ Q.support) :
    klDivPMF P Q = (discreteKLDiv (fun b ↦ (P b).toReal) (fun b ↦ (Q b).toReal) : EReal) := by
  classical simp [klDivPMF_def, hsub]

/-- `klDivPMF P Q = ⊤` when `¬ (P.support ⊆ Q.support)`. -/
theorem klDivPMF_of_not_support_subset {β : Type*} [Fintype β] {P Q : PMF β}
    (hnsub : ¬ P.support ⊆ Q.support) :
    klDivPMF P Q = ⊤ := by
  classical simp [klDivPMF_def, hnsub]

/-- `klDivPMF P Q` is never `⊥`. -/
theorem klDivPMF_ne_bot {β : Type*} [Fintype β] (P Q : PMF β) : klDivPMF P Q ≠ ⊥ := by
  classical
  rw [klDivPMF_def]
  split_ifs
  · exact EReal.coe_ne_bot _
  · simp

/-- `klDivPMF P Q` is always nonnegative. -/
theorem klDivPMF_nonneg {β : Type*} [Fintype β] (P Q : PMF β) : 0 ≤ klDivPMF P Q := by
  classical
  rw [klDivPMF_def]
  split_ifs with hsub
  · rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg) P.sum_toReal_eq_one Q.sum_toReal_eq_one fun b hb ↦ ?_
    by_contra hpb
    have hpb0 : P b ≠ 0 := fun h ↦ hpb (by simp [h])
    have hqb0 : Q b ≠ 0 := hsub ((P.mem_support_iff b).2 hpb0)
    have hpos : 0 < (Q b).toReal := ENNReal.toReal_pos hqb0 (Q.apply_ne_top b)
    exact hpos.ne' hb
  · exact le_top

/-- `klDivPMF P P = 0`. -/
@[simp]
theorem klDivPMF_self {β : Type*} [Fintype β] (P : PMF β) : klDivPMF P P = 0 := by
  rw [klDivPMF_of_support_subset Subset.rfl, discreteKLDiv_self, EReal.coe_zero]

/-- Bridge between `klDivPMF P Q` and `TauCeti.Probability.sanovRate`. -/
theorem klDivPMF_eq_sanovRate [MeasurableSpace V] [MeasurableSingletonClass V]
    (P Q : PMF V) :
    klDivPMF P Q =
      ((TauCeti.Probability.sanovRate
        Q.toMeasure.toProbabilityMeasure P.toMeasure.toProbabilityMeasure : ℝ≥0∞) : EReal) := by
  rw [TauCeti.Probability.sanovRate_def]
  by_cases hsub : P.support ⊆ Q.support
  · rw [klDivPMF_of_support_subset hsub]
    have hac : P.toMeasure ≪ Q.toMeasure := by
      refine Measure.AbsolutelyContinuous.mk fun s hs hqs ↦ ?_
      rw [Q.toMeasure_apply hs, tsum_eq_zero_iff] at hqs
      rw [P.toMeasure_apply hs]
      refine tsum_eq_zero_iff.mpr fun x ↦ ?_
      by_cases hxs : x ∈ s
      · have hqx : Q x = 0 := by simpa [hxs] using hqs x
        have hpx : P x = 0 := by by_contra hne; exact hsub ((P.mem_support_iff x).2 hne) hqx
        simp [hxs, hpx]
      · simp [hxs]
    have hne_top : klDiv P.toMeasure Q.toMeasure ≠ ⊤ :=
      klDiv_ne_top hac Integrable.of_finite
    have htr : (klDiv P.toMeasure Q.toMeasure).toReal =
        discreteKLDiv (fun b ↦ (P b).toReal) (fun b ↦ (Q b).toReal) := by
      rw [toReal_klDiv_of_measure_eq hac (by simp),
        integral_fintype (f := llr P.toMeasure Q.toMeasure) (μ := P.toMeasure) Integrable.of_finite,
        discreteKLDiv_eq_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [smul_eq_mul]
      by_cases hpb : P b = 0
      · simp [measureReal_def, P.toMeasure_apply_singleton b (measurableSet_singleton b), hpb]
      · have hqb : Q b ≠ 0 := hsub ((P.mem_support_iff b).2 hpb)
        have hq_meas : Q.toMeasure {b} ≠ 0 := by
          rwa [Q.toMeasure_apply_singleton b (measurableSet_singleton b)]
        simp only [llr, measureReal_def]
        rw [Measure.rnDeriv_eq_measure_singleton_div hq_meas (measure_ne_top _ _),
          ENNReal.toReal_div,
          PMF.toMeasure_apply_singleton P b (measurableSet_singleton b),
          PMF.toMeasure_apply_singleton Q b (measurableSet_singleton b)]
    change _ = ((klDiv P.toMeasure Q.toMeasure : ℝ≥0∞) : EReal)
    rw [← ENNReal.ofReal_toReal hne_top, htr]
    have hnn : 0 ≤ discreteKLDiv (fun b ↦ (P b).toReal) (fun b ↦ (Q b).toReal) :=
      htr ▸ ENNReal.toReal_nonneg
    rw [EReal.coe_ennreal_ofReal, max_eq_left hnn]
  · rw [klDivPMF_of_not_support_subset hsub]
    have hnac : ¬ P.toMeasure ≪ Q.toMeasure := by
      intro hac
      apply hsub
      intro x hx
      rw [PMF.mem_support_iff] at hx ⊢
      intro hqx
      have hq0 : Q.toMeasure {x} = 0 := by
        rw [Q.toMeasure_apply_singleton x (measurableSet_singleton x), hqx]
      have hp0 := hac hq0
      rw [P.toMeasure_apply_singleton x (measurableSet_singleton x)] at hp0
      exact hx hp0
    change ⊤ = ((klDiv P.toMeasure Q.toMeasure : ℝ≥0∞) : EReal)
    rw [klDiv_of_not_ac hnac, EReal.coe_ennreal_top]

/-- Gallager's source exponent function
$E_s(\rho, P_V) = (1 + \rho) \log \sum_{v \in \mathcal{V}} P_V(v)^{\frac{1}{1+\rho}}$ for
$\rho \ge 0$ (extended to $\mathbb{R}$). -/
def sourceExpGallager (ρ : ℝ) (P_V : PMF V) : ℝ :=
  (1 + ρ) * Real.log (∑ v : V, (P_V v).toReal ^ (1 / (1 + ρ)))

/-- Definitional unfolding of `sourceExpGallager`. -/
lemma sourceExpGallager_def (ρ : ℝ) (P_V : PMF V) :
    sourceExpGallager ρ P_V =
      (1 + ρ) * Real.log (∑ v : V, (P_V v).toReal ^ (1 / (1 + ρ))) := rfl

/-- At `ρ = 0`, `sourceExpGallager 0 P_V = 0`. -/
@[simp]
theorem sourceExpGallager_zero (P_V : PMF V) : sourceExpGallager 0 P_V = 0 := by
  simp [sourceExpGallager_def, PMF.sum_toReal_eq_one]

/-- For `ρ ≥ 0`, the power sum `∑ v, (P_V v).toReal ^ (1 / (1 + ρ))` is at least `1`. -/
theorem one_le_sum_rpow_sourceExpGallager {ρ : ℝ} (hρ : 0 ≤ ρ) (P_V : PMF V) :
    1 ≤ ∑ v : V, (P_V v).toReal ^ (1 / (1 + ρ)) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  calc (1 : ℝ) = ∑ v : V, (P_V v).toReal := P_V.sum_toReal_eq_one.symm
    _ ≤ ∑ v : V, (P_V v).toReal ^ (1 / (1 + ρ)) := by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hp_nn : 0 ≤ (P_V v).toReal := ENNReal.toReal_nonneg
      have hp_le1 : (P_V v).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (P_V.coe_le_one v)
      rcases hp_nn.eq_or_lt with hp0 | hp_pos
      · rw [← hp0, Real.zero_rpow (one_div_ne_zero h1ρ.ne')]
      · rw [one_div]
        have hle := Real.rpow_le_rpow_of_exponent_ge hp_pos hp_le1
          (inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ 1 + ρ by linarith))
        simpa using hle

/-- For `ρ ≥ 0`, `0 ≤ sourceExpGallager ρ P_V`. -/
theorem sourceExpGallager_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (P_V : PMF V) :
    0 ≤ sourceExpGallager ρ P_V := by
  rw [sourceExpGallager_def]
  exact mul_nonneg (by linarith) (Real.log_nonneg (one_le_sum_rpow_sourceExpGallager hρ P_V))

/-- Upper bound `sourceExpGallager ρ P_V ≤ (1 + ρ) * Real.log P_V.support.ncard`
for `ρ ≥ 0`. -/
theorem sourceExpGallager_le_mul_log_card_support {ρ : ℝ} (hρ : 0 ≤ ρ) (P_V : PMF V) :
    sourceExpGallager ρ P_V ≤ (1 + ρ) * Real.log (P_V.support.ncard : ℝ) := by
  classical
  rw [sourceExpGallager_def]
  have h1ρ : 0 < 1 + ρ := by linarith
  refine mul_le_mul_of_nonneg_left
    (Real.log_le_log (by linarith [one_le_sum_rpow_sourceExpGallager hρ P_V]) ?_) h1ρ.le
  have hsum_eq : (∑ v : V, (P_V v).toReal ^ (1 / (1 + ρ))) =
      ∑ v ∈ P_V.support.toFinset, (P_V v).toReal ^ (1 / (1 + ρ)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).symm
    have hp0 : P_V v = 0 := by simpa using hv
    rw [hp0, ENNReal.toReal_zero, Real.zero_rpow (one_div_ne_zero h1ρ.ne')]
  rw [hsum_eq]
  refine (Finset.sum_le_sum fun v _ ↦ Real.rpow_le_one ENNReal.toReal_nonneg
    (ENNReal.toReal_mono ENNReal.one_ne_top (P_V.coe_le_one v)) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Set.ncard_eq_toFinset_card' P_V.support]

/-- Normalization partition function `∑ v, P_V(v) ^ (1 / (1 + ρ))` for Gallager's tilted source
distribution. -/
def tiltedSourceZ (ρ : ℝ) (P_V : PMF V) : ℝ :=
  ∑ v : V, (P_V v).toReal ^ (1 / (1 + ρ))

lemma sum_tiltedSource_eq_one {ρ : ℝ} {P_V : PMF V} (hZ : 0 < tiltedSourceZ ρ P_V) :
    (∑ v : V, ENNReal.ofReal ((P_V v).toReal ^ (1 / (1 + ρ)) / tiltedSourceZ ρ P_V)) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity), ← Finset.sum_div]
  change ENNReal.ofReal (tiltedSourceZ ρ P_V / tiltedSourceZ ρ P_V) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- Tilted source distribution proportional to `P_V(v) ^ (1 / (1 + ρ))` attaining equality in the
Gallager source reliability variational bound. -/
def tiltedSourcePMF (ρ : ℝ) (P_V : PMF V) : PMF V :=
  if hZ : 0 < tiltedSourceZ ρ P_V then
    PMF.ofFintype (fun v ↦ ENNReal.ofReal ((P_V v).toReal ^ (1 / (1 + ρ)) / tiltedSourceZ ρ P_V))
      (sum_tiltedSource_eq_one hZ)
  else P_V

/-- Exact tilted-distribution identity for Gallager's source exponent:
for `ρ ≥ 0` and any `Q : PMF V` with `Q.support ⊆ P_V.support`,
`(1 + ρ) * D(Q ‖ tiltedSourcePMF ρ P_V) = D(Q ‖ P_V) - ρ * H(Q) + E_s(ρ, P_V)`. -/
theorem tilted_source_klDiv_identity {ρ : ℝ} (hρ : 0 ≤ ρ) (P_V Q : PMF V)
    (hsub : Q.support ⊆ P_V.support) :
    (tiltedSourcePMF ρ P_V).support = P_V.support ∧
      (1 + ρ) * discreteKLDiv (fun v ↦ (Q v).toReal)
          (fun v ↦ (tiltedSourcePMF ρ P_V v).toReal) =
        discreteKLDiv (fun v ↦ (Q v).toReal) (fun v ↦ (P_V v).toReal) -
          ρ * pmfShannonEntropyReal Q + sourceExpGallager ρ P_V := by
  have hZ_pos : 0 < tiltedSourceZ ρ P_V := by
    dsimp [tiltedSourceZ]
    linarith [one_le_sum_rpow_sourceExpGallager hρ P_V]
  have hdef_eq : tiltedSourcePMF ρ P_V =
      PMF.ofFintype (fun v ↦ ENNReal.ofReal ((P_V v).toReal ^ (1 / (1 + ρ)) / tiltedSourceZ ρ P_V))
        (sum_tiltedSource_eq_one hZ_pos) := dite_eq_left hZ_pos
  have hQρ_supp : (tiltedSourcePMF ρ P_V).support = P_V.support := by
    rw [hdef_eq]
    ext v
    simp only [PMF.mem_support_iff, PMF.ofFintype_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · intro hp0
      rw [hp0, ENNReal.toReal_zero, Real.zero_rpow (one_div_ne_zero (by linarith)), zero_div] at h
      exact lt_irrefl 0 h
    · exact div_pos (Real.rpow_pos_of_pos (ENNReal.toReal_pos h (P_V.apply_ne_top v)) _) hZ_pos
  refine ⟨hQρ_supp, ?_⟩
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, pmfShannonEntropyReal_def, sourceExpGallager_def,
    Finset.mul_sum]
  change _ = _ - _ + (1 + ρ) * Real.log (tiltedSourceZ ρ P_V)
  rw [show (1 + ρ) * Real.log (tiltedSourceZ ρ P_V) =
      ∑ v : V, (Q v).toReal * ((1 + ρ) * Real.log (tiltedSourceZ ρ P_V)) by
    rw [← Finset.sum_mul, Q.sum_toReal_eq_one, one_mul]]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hqv : Q v = 0
  · simp [hqv]
  · have hpv : P_V v ≠ 0 := hsub ((Q.mem_support_iff v).2 hqv)
    have hq_pos : 0 < (Q v).toReal := ENNReal.toReal_pos hqv (Q.apply_ne_top v)
    have hp_pos : 0 < (P_V v).toReal := ENNReal.toReal_pos hpv (P_V.apply_ne_top v)
    have hqρ_real : (tiltedSourcePMF ρ P_V v).toReal =
        (P_V v).toReal ^ (1 / (1 + ρ)) / tiltedSourceZ ρ P_V := by
      rw [hdef_eq, PMF.ofFintype_apply]
      exact ENNReal.toReal_ofReal (by positivity)
    have h1ρ : 1 + ρ ≠ 0 := by linarith
    rw [hqρ_real, Real.log_div hq_pos.ne' (by positivity),
      Real.log_div (Real.rpow_pos_of_pos hp_pos _).ne' hZ_pos.ne',
      Real.log_rpow hp_pos, Real.log_div hq_pos.ne' hp_pos.ne', Real.negMulLog]
    field_simp
    ring

/-- Variational upper bound: for `ρ ≥ 0` and any `Q : PMF V` with `Q.support ⊆ P_V.support`,
`ρ * H(Q) - D(Q ‖ P_V) ≤ E_s(ρ, P_V)`, with equality when `Q = tiltedSourcePMF ρ P_V`. -/
theorem mul_entropy_sub_klDiv_le_sourceExpGallager {ρ : ℝ} (hρ : 0 ≤ ρ) (P_V Q : PMF V)
    (hsub : Q.support ⊆ P_V.support) :
    ρ * pmfShannonEntropyReal Q -
        discreteKLDiv (fun v ↦ (Q v).toReal) (fun v ↦ (P_V v).toReal) ≤
      sourceExpGallager ρ P_V := by
  obtain ⟨hsupp, hid⟩ := tilted_source_klDiv_identity hρ P_V Q hsub
  have hkl_nn : 0 ≤ discreteKLDiv (fun v ↦ (Q v).toReal)
      (fun v ↦ (tiltedSourcePMF ρ P_V v).toReal) := by
    refine discreteKLDiv_nonneg (fun _ ↦ ENNReal.toReal_nonneg)
      (fun _ ↦ ENNReal.toReal_nonneg) Q.sum_toReal_eq_one
      (tiltedSourcePMF ρ P_V).sum_toReal_eq_one fun v hv ↦ ?_
    by_contra hqv
    have hqv0 : Q v ≠ 0 := fun h ↦ hqv (by simp [h])
    have hv_supp : v ∈ (tiltedSourcePMF ρ P_V).support :=
      hsupp ▸ hsub ((Q.mem_support_iff v).2 hqv0)
    have hqρ0 : tiltedSourcePMF ρ P_V v ≠ 0 := ((tiltedSourcePMF ρ P_V).mem_support_iff v).1 hv_supp
    exact (ENNReal.toReal_pos hqρ0 ((tiltedSourcePMF ρ P_V).apply_ne_top v)).ne' hv
  have hmul_nn : 0 ≤ (1 + ρ) * discreteKLDiv (fun v ↦ (Q v).toReal)
      (fun v ↦ (tiltedSourcePMF ρ P_V v).toReal) := mul_nonneg (by linarith) hkl_nn
  linarith

/-- Convexity of `ρ ↦ sourceExpGallager ρ P_V` on `[0, ∞)`. -/
theorem convexOn_sourceExpGallager (P_V : PMF V) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun ρ ↦ sourceExpGallager ρ P_V) := by
  refine ⟨convex_Ici 0, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab ↦ ?_⟩
  set ρ : ℝ := a * ρ₁ + b * ρ₂
  have hρ : 0 ≤ ρ := add_nonneg (mul_nonneg ha hρ₁) (mul_nonneg hb hρ₂)
  set Qρ := tiltedSourcePMF ρ P_V
  obtain ⟨hsupp, hid'⟩ := tilted_source_klDiv_identity hρ P_V Qρ
    (tilted_source_klDiv_identity hρ P_V P_V Subset.rfl).1.subset
  rw [discreteKLDiv_self, mul_zero] at hid'
  have h1 := mul_entropy_sub_klDiv_le_sourceExpGallager hρ₁ P_V Qρ hsupp.subset
  have h2 := mul_entropy_sub_klDiv_le_sourceExpGallager hρ₂ P_V Qρ hsupp.subset
  set H := pmfShannonEntropyReal Qρ
  set D := discreteKLDiv (fun v ↦ (Qρ v).toReal) (fun v ↦ (P_V v).toReal)
  calc sourceExpGallager ρ P_V
      = ρ * H - 1 * D := by linarith
    _ = (a * ρ₁ + b * ρ₂) * H - (a + b) * D := by rw [hab]
    _ = a * (ρ₁ * H - D) + b * (ρ₂ * H - D) := by ring
    _ ≤ a * sourceExpGallager ρ₁ P_V + b * sourceExpGallager ρ₂ P_V := by gcongr

/-- Continuity of `ρ ↦ sourceExpGallager ρ P_V` on `[0, ∞)`. -/
theorem continuousOn_sourceExpGallager (P_V : PMF V) :
    ContinuousOn (fun ρ ↦ sourceExpGallager ρ P_V) (Set.Ici (0 : ℝ)) := by
  classical
  intro ρ hρ
  have h1ρ : (0 : ℝ) < 1 + ρ := by linarith [Set.mem_Ici.1 hρ]
  have hZ : (0 : ℝ) < ∑ v : V, (P_V v).toReal ^ (1 / (1 + ρ)) := by
    linarith [one_le_sum_rpow_sourceExpGallager (Set.mem_Ici.1 hρ) P_V]
  refine ContinuousAt.continuousWithinAt ?_
  unfold sourceExpGallager
  refine ContinuousAt.mul (by fun_prop) (ContinuousAt.log ?_ hZ.ne')
  have hterm : ∀ v : V, ContinuousAt (fun x : ℝ ↦ (P_V v).toReal ^ (1 / (1 + x))) ρ := by
    intro v
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := P_V v)) with hp0 | hp_pos
    · simp only [← hp0]
      have hz0 : (0 : ℝ) ^ (1 / (1 + ρ)) = 0 := Real.zero_rpow (one_div_ne_zero h1ρ.ne')
      have hev : ∀ᶠ x in 𝓝 ρ, (1 : ℝ) / (1 + x) ≠ 0 := by
        filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually
          (lt_mem_nhds h1ρ)] with x hx
        exact div_ne_zero one_ne_zero hx.ne'
      change Filter.Tendsto (fun x : ℝ ↦ (0 : ℝ) ^ (1 / (1 + x))) (𝓝 ρ)
        (𝓝 ((0 : ℝ) ^ (1 / (1 + ρ))))
      rw [hz0]
      exact (tendsto_const_nhds (x := (0 : ℝ))).congr'
        (hev.mono fun x hx ↦ (Real.zero_rpow hx).symm)
    · exact ContinuousAt.rpow continuousAt_const
        (continuousAt_const.div (continuousAt_const.add continuousAt_id) h1ρ.ne')
        (Or.inl hp_pos.ne')
  induction (Finset.univ : Finset V) using Finset.induction_on with
  | empty => exact continuousAt_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hterm a).add ih

/-- Csiszár's source reliability function
$e(R, P_V) = \inf_{Q \in \mathcal{P}(\mathcal{V}) : H(Q) \ge R} D(Q \Vert P_V)$ in `EReal`. -/
def sourceExponent (R : ℝ) (P_V : PMF V) : EReal :=
  ⨅ Q : {Q : PMF V // R ≤ pmfShannonEntropyReal Q}, klDivPMF Q.1 P_V

/-- Definitional unfolding of `sourceExponent`. -/
lemma sourceExponent_def (R : ℝ) (P_V : PMF V) :
    sourceExponent R P_V =
      ⨅ Q : {Q : PMF V // R ≤ pmfShannonEntropyReal Q}, klDivPMF Q.1 P_V := rfl

/-- `sourceExponent R P_V` is nonnegative. -/
theorem sourceExponent_nonneg (R : ℝ) (P_V : PMF V) : 0 ≤ sourceExponent R P_V :=
  le_iInf fun Q ↦ klDivPMF_nonneg Q.1 P_V

/-- `sourceExponent R P_V` is monotone nondecreasing in `R`. -/
theorem sourceExponent_monotone (P_V : PMF V) :
    Monotone (fun R : ℝ ↦ sourceExponent R P_V) := by
  intro R₁ R₂ hR
  refine le_iInf fun Q ↦ iInf_le (fun Q₀ : {Q₀ : PMF V // R₁ ≤ pmfShannonEntropyReal Q₀} ↦
    klDivPMF Q₀.1 P_V) ⟨Q.1, hR.trans Q.2⟩

/-- `sourceExponent R P_V = ⊤` whenever `R > Real.log P_V.support.ncard`. -/
theorem sourceExponent_eq_top_of_gt {R : ℝ} (P_V : PMF V)
    (hR : Real.log (P_V.support.ncard : ℝ) < R) :
    sourceExponent R P_V = ⊤ := by
  classical
  rw [sourceExponent_def, iInf_eq_top]
  rintro ⟨Q, hQR⟩
  refine klDivPMF_of_not_support_subset fun hsub ↦ ?_
  let S := P_V.support.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := P_V.support_nonempty
    exact ⟨v₀, (Set.mem_toFinset).2 hv₀⟩
  let _ : Fintype S := Finset.fintypeCoeSort S
  have _ : Nonempty S := Finset.Nonempty.coe_sort hS_ne
  let Q_S : PMF S := PMF.ofFintype (fun v : S ↦ Q v.1) (by
    change ∑ v ∈ S.attach, Q v.1 = 1
    rw [Finset.sum_attach S (fun v ↦ Q v)]
    refine (Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ ?_).trans
      ((tsum_fintype (Q : V → ℝ≥0∞)).symm.trans Q.tsum_coe)
    by_contra hv0
    exact hv ((Set.mem_toFinset).2 (hsub ((Q.mem_support_iff v).2 hv0))))
  have hH_eq : pmfShannonEntropyReal Q = pmfShannonEntropyReal Q_S := by
    rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def]
    change ∑ v : V, Real.negMulLog (Q v).toReal = ∑ v ∈ S.attach, Real.negMulLog (Q v.1).toReal
    rw [Finset.sum_attach S (fun v ↦ Real.negMulLog (Q v).toReal)]
    refine (Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ ?_).symm
    have hqv : Q v = 0 := by
      by_contra hv0
      exact hv ((Set.mem_toFinset).2 (hsub ((Q.mem_support_iff v).2 hv0)))
    simp [hqv]
  have hle : pmfShannonEntropyReal Q ≤ Real.log (S.card : ℝ) := by
    rw [hH_eq]
    simpa [Fintype.card_coe] using pmfShannonEntropyReal_le_log_card Q_S
  have hS_card : S.card = P_V.support.ncard := (Set.ncard_eq_toFinset_card' P_V.support).symm
  rw [← hS_card] at hR
  linarith

/-- Strong primal–dual equality for Csiszár's source reliability function (Eq. (4) of the paper):
$e(R, P_V) = \sup_{\rho \ge 0} \{\rho R - E_s(\rho, P_V)\}$ in `EReal`, unconditionally for all
`R : ℝ` and `P_V : PMF V`. -/
theorem sourceExponent_eq_dual (R : ℝ) (P_V : PMF V) :
    sourceExponent R P_V =
      ⨆ ρ : {ρ : ℝ // 0 ≤ ρ},
        ((ρ.1 * R - sourceExpGallager ρ.1 P_V : ℝ) : EReal) := by
  classical
  let Y : Set (V → ℝ) :=
    {q | (∀ v, 0 ≤ q v) ∧ (∑ v, q v = 1) ∧ (∀ v, P_V v = 0 → q v = 0)}
  have hY_ne : Y.Nonempty := by
    refine ⟨fun v ↦ (P_V v).toReal, fun _ ↦ ENNReal.toReal_nonneg, P_V.sum_toReal_eq_one,
      fun v hv ↦ by simp [hv]⟩
  have hY_conv : Convex ℝ Y := by
    rintro q₁ ⟨h1a, h1b, h1c⟩ q₂ ⟨h2a, h2b, h2c⟩ a b ha hb hab
    refine ⟨fun v ↦ add_nonneg (mul_nonneg ha (h1a v)) (mul_nonneg hb (h2a v)), ?_,
      fun v hv ↦ by simp [h1c v hv, h2c v hv]⟩
    simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      h1b, h2b, mul_one, hab]
  have hY_comp : IsCompact Y := by
    have hsub : Y ⊆ Set.pi Set.univ (fun _ : V ↦ Set.Icc (0 : ℝ) 1) := by
      rintro q ⟨ha, hb, _⟩ v _
      exact ⟨ha v, (Finset.single_le_sum (fun u _ ↦ ha u) (Finset.mem_univ v)).trans_eq hb⟩
    refine (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset ?_ hsub
    have h1 : IsClosed {q : V → ℝ | ∀ v, 0 ≤ q v} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun v ↦ isClosed_le continuous_const (continuous_apply v)
    have h2 : IsClosed {q : V → ℝ | ∑ v, q v = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    have h3 : IsClosed {q : V → ℝ | ∀ v, P_V v = 0 → q v = 0} := by
      simp_rw [Set.ofPred_forall]
      exact isClosed_iInter fun v ↦ by
        by_cases hv : P_V v = 0
        · simpa [hv] using isClosed_eq (continuous_apply v) continuous_const
        · simp [hv]
    have heq : Y = ({q : V → ℝ | ∀ v, 0 ≤ q v} ∩ {q : V → ℝ | ∑ v, q v = 1}) ∩
        {q : V → ℝ | ∀ v, P_V v = 0 → q v = 0} := by
      ext q; simp [Y, and_assoc]
    rw [heq]
    exact (h1.inter h2).inter h3
  let qToPMF : ∀ q ∈ Y, PMF V := fun q hq ↦
    PMF.ofFintype (fun v ↦ ENNReal.ofReal (q v)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ ↦ hq.1 v), hq.2.1, ENNReal.ofReal_one])
  have hqToPMF_real : ∀ q (hq : q ∈ Y) v, (qToPMF q hq v).toReal = q v := fun q hq v ↦ by
    simp only [qToPMF, PMF.ofFintype_apply]
    exact ENNReal.toReal_ofReal (hq.1 v)
  have hqToPMF_supp : ∀ q (hq : q ∈ Y), (qToPMF q hq).support ⊆ P_V.support := by
    intro q hq v hv
    rw [PMF.mem_support_iff] at hv ⊢
    intro hp0
    apply hv
    simp [qToPMF, hq.2.2 v hp0]
  let M : ℝ → (V → ℝ) → ℝ := fun ρ q ↦
    -discreteKLDiv q (fun v ↦ (P_V v).toReal) + ρ * (∑ v : V, Real.negMulLog (q v) - R)
  have hcont_x : ∀ q ∈ Y, ContinuousOn (fun ρ ↦ M ρ q) (Set.Ici 0) := fun q _ ↦ by
    dsimp [M]; fun_prop
  have hconv_x : ∀ q ∈ Y, ConvexOn ℝ (Set.Ici 0) (fun ρ ↦ M ρ q) := fun q _ ↦ by
    refine ⟨convex_Ici 0, fun ρ₁ _ ρ₂ _ a b _ _ hab ↦ ?_⟩
    dsimp [M]
    refine le_of_eq ?_
    calc (-discreteKLDiv q fun v ↦ (P_V v).toReal) +
            (a * ρ₁ + b * ρ₂) * (∑ v, Real.negMulLog (q v) - R)
        = (a + b) * (-discreteKLDiv q fun v ↦ (P_V v).toReal) +
            (a * ρ₁ + b * ρ₂) * (∑ v, Real.negMulLog (q v) - R) := by rw [hab, one_mul]
      _ = a * ((-discreteKLDiv q fun v ↦ (P_V v).toReal) +
              ρ₁ * (∑ v, Real.negMulLog (q v) - R)) +
            b * ((-discreteKLDiv q fun v ↦ (P_V v).toReal) +
              ρ₂ * (∑ v, Real.negMulLog (q v) - R)) := by ring
  have hcont_y : ∀ ρ ∈ Set.Ici (0 : ℝ), ContinuousOn (fun q ↦ M ρ q) Y := fun ρ _ ↦ by
    dsimp [M]
    simp_rw [discreteKLDiv_eq_sum]
    have hkl_cont : ContinuousOn (fun q : V → ℝ ↦
        ∑ v : V, q v * Real.log (q v / (P_V v).toReal)) Y := by
      have hterm : ∀ v : V, ContinuousOn
          (fun q : V → ℝ ↦ q v * Real.log (q v / (P_V v).toReal)) Y := by
        intro v
        by_cases hp0 : (P_V v).toReal = 0
        · intro q hq
          have heq : EqOn (fun q' : V → ℝ ↦ q' v * Real.log (q' v / (P_V v).toReal)) 0 Y := by
            intro q' hq'
            have hpv0 : P_V v = 0 :=
              ((ENNReal.toReal_eq_zero_iff _).1 hp0).resolve_right (P_V.apply_ne_top v)
            simp [hq'.2.2 v hpv0]
          exact (continuousOn_const (c := (0 : ℝ))).congr heq q hq
        · have hp_pos : 0 < (P_V v).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
          intro q _
          have hdiv : Continuous (fun q' : V → ℝ ↦ q' v * Real.log (q' v / (P_V v).toReal)) := by
            have hid : (fun q' : V → ℝ ↦ q' v * Real.log (q' v / (P_V v).toReal)) =
                fun q' ↦ -Real.negMulLog (q' v) - q' v * Real.log (P_V v).toReal := by
              ext q'
              by_cases hqv : q' v = 0
              · simp [hqv]
              · rw [Real.negMulLog, Real.log_div hqv hp_pos.ne']; ring
            rw [hid]
            exact (Real.continuous_negMulLog.comp (continuous_apply v)).neg.sub
              ((continuous_apply v).mul continuous_const)
          exact hdiv.continuousAt.continuousWithinAt
      induction (Finset.univ : Finset V) using Finset.induction_on with
      | empty => exact continuousOn_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact (hterm a).add ih
    have hH_cont : ContinuousOn (fun q : V → ℝ ↦ ∑ v : V, Real.negMulLog (q v)) Y :=
      Continuous.continuousOn (by fun_prop)
    exact hkl_cont.neg.add (continuousOn_const.mul (hH_cont.sub continuousOn_const))
  have hconc_y : ∀ ρ ∈ Set.Ici (0 : ℝ), ConcaveOn ℝ Y (fun q ↦ M ρ q) := by
    intro ρ hρ
    refine ⟨hY_conv, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := Subtype.ext hab
    let Q₁ := qToPMF q₁ hq₁
    let Q₂ := qToPMF q₂ hq₂
    have hmix_eq : qToPMF (a • q₁ + b • q₂) (hY_conv hq₁ hq₂ ha hb hab) = Q₁.mix hab' Q₂ := by
      ext v
      have hmix_v : (Q₁.mix hab' Q₂) v = (a' : ℝ≥0∞) * Q₁ v + (b' : ℝ≥0∞) * Q₂ v :=
        PMF.mix_apply hab' Q₁ Q₂ v
      rw [hmix_v]
      simp only [qToPMF, Q₁, Q₂, PMF.ofFintype_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have ha_coe : ENNReal.ofReal a = (a' : ℝ≥0∞) := by
        rw [ENNReal.ofReal, Real.toNNReal_of_nonneg ha]; rfl
      have hb_coe : ENNReal.ofReal b = (b' : ℝ≥0∞) := by
        rw [ENNReal.ofReal, Real.toNNReal_of_nonneg hb]; rfl
      rw [ENNReal.ofReal_add (mul_nonneg ha (hq₁.1 v)) (mul_nonneg hb (hq₂.1 v)),
        ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb, ha_coe, hb_coe]
    have hH_conc := add_mul_pmfShannonEntropyReal_le_mix hab' Q₁ Q₂
    rw [← hmix_eq] at hH_conc
    have hH_rew : ∀ q (hq : q ∈ Y), pmfShannonEntropyReal (qToPMF q hq) =
        ∑ v : V, Real.negMulLog (q v) := fun q hq ↦ by
      rw [pmfShannonEntropyReal_def]
      exact Finset.sum_congr rfl fun v _ ↦ by rw [hqToPMF_real q hq v]
    rw [hH_rew _ (hY_conv hq₁ hq₂ ha hb hab), hH_rew q₁ hq₁, hH_rew q₂ hq₂] at hH_conc
    have ha' : (a' : ℝ) = a := rfl
    have hb' : (b' : ℝ) = b := rfl
    rw [ha', hb'] at hH_conc
    have hKL_conv : discreteKLDiv (a • q₁ + b • q₂) (fun v ↦ (P_V v).toReal) ≤
        a * discreteKLDiv q₁ (fun v ↦ (P_V v).toReal) +
        b * discreteKLDiv q₂ (fun v ↦ (P_V v).toReal) := by
      rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, discreteKLDiv_eq_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hpv : (P_V v).toReal = 0
      · have hpv0 : P_V v = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).1 hpv).resolve_right (P_V.apply_ne_top v)
        simp [hq₁.2.2 v hpv0, hq₂.2.2 v hpv0]
      · have hp_pos : 0 < (P_V v).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hpv)
        have hid_log : ∀ u ≥ 0, u * Real.log (u / (P_V v).toReal) =
            -Real.negMulLog u - u * Real.log (P_V v).toReal := fun u hu ↦ by
          rcases hu.eq_or_lt with rfl | hu_pos
          · simp
          · rw [Real.negMulLog, Real.log_div hu_pos.ne' hp_pos.ne']; ring
        have h1_nn : 0 ≤ q₁ v := hq₁.1 v
        have h2_nn : 0 ≤ q₂ v := hq₂.1 v
        have h12_nn : 0 ≤ a * q₁ v + b * q₂ v :=
          add_nonneg (mul_nonneg ha h1_nn) (mul_nonneg hb h2_nn)
        rw [hid_log _ h12_nn, hid_log _ h1_nn, hid_log _ h2_nn]
        have hconc_negMulLog : a * Real.negMulLog (q₁ v) + b * Real.negMulLog (q₂ v) ≤
            Real.negMulLog (a * q₁ v + b * q₂ v) :=
          Real.strictConcaveOn_negMulLog.concaveOn.2 (Set.mem_Ici.2 h1_nn)
            (Set.mem_Ici.2 h2_nn) ha hb hab
        linarith
    have hH_sub : a * (∑ v, Real.negMulLog (q₁ v) - R) +
        b * (∑ v, Real.negMulLog (q₂ v) - R) ≤
        ∑ v, Real.negMulLog ((a • q₁ + b • q₂) v) - R := by
      calc a * (∑ v, Real.negMulLog (q₁ v) - R) + b * (∑ v, Real.negMulLog (q₂ v) - R)
          = (a * ∑ v, Real.negMulLog (q₁ v) + b * ∑ v, Real.negMulLog (q₂ v)) - (a + b) * R := by
              ring
        _ ≤ ∑ v, Real.negMulLog ((a • q₁ + b • q₂) v) - 1 * R := by rw [hab]; linarith
        _ = ∑ v, Real.negMulLog ((a • q₁ + b • q₂) v) - R := by rw [one_mul]
    dsimp [M]
    calc a * (-discreteKLDiv q₁ (fun v ↦ (P_V v).toReal) +
            ρ * (∑ v, Real.negMulLog (q₁ v) - R)) +
          b * (-discreteKLDiv q₂ (fun v ↦ (P_V v).toReal) +
            ρ * (∑ v, Real.negMulLog (q₂ v) - R))
        = -(a * discreteKLDiv q₁ (fun v ↦ (P_V v).toReal) +
            b * discreteKLDiv q₂ (fun v ↦ (P_V v).toReal)) +
            ρ * (a * (∑ v, Real.negMulLog (q₁ v) - R) +
              b * (∑ v, Real.negMulLog (q₂ v) - R)) := by ring
      _ ≤ -discreteKLDiv (a • q₁ + b • q₂) (fun v ↦ (P_V v).toReal) +
            ρ * (∑ v, Real.negMulLog ((a • q₁ + b • q₂) v) - R) := by
          gcongr
  have hminimax := Optimization.iSup_iInf_eq_iInf_iSup_of_convexOn_concaveOn
    hY_ne hY_conv hY_comp hcont_x hconv_x hcont_y hconc_y
  have hlhs : (⨆ q ∈ Y, ⨅ ρ ∈ Set.Ici (0 : ℝ), (M ρ q : EReal)) = -sourceExponent R P_V := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun q hq ↦ ?_
      let Q' := qToPMF q hq
      have hH_eq : pmfShannonEntropyReal Q' = ∑ v : V, Real.negMulLog (q v) := by
        rw [pmfShannonEntropyReal_def]
        exact Finset.sum_congr rfl fun v _ ↦ by rw [hqToPMF_real q hq v]
      by_cases hR_le : R ≤ pmfShannonEntropyReal Q'
      · have hle : (⨅ ρ ∈ Set.Ici (0 : ℝ), (M ρ q : EReal)) ≤ (M 0 q : EReal) :=
          iInf₂_le (0 : ℝ) (Set.mem_Ici.2 le_rfl)
        have hM0 : M 0 q = -discreteKLDiv (fun v ↦ (Q' v).toReal) (fun v ↦ (P_V v).toReal) := by
          simp only [M, zero_mul, add_zero]
          congr 2
          ext v
          exact (hqToPMF_real q hq v).symm
        have hsrc_le : sourceExponent R P_V ≤
            (discreteKLDiv (fun v ↦ (Q' v).toReal) (fun v ↦ (P_V v).toReal) : EReal) := by
          rw [← klDivPMF_of_support_subset (hqToPMF_supp q hq)]
          exact iInf_le (fun Q₀ : {Q₀ : PMF V // R ≤ pmfShannonEntropyReal Q₀} ↦
            klDivPMF Q₀.1 P_V) ⟨Q', hR_le⟩
        have hneg_le : -(discreteKLDiv (fun v ↦ (Q' v).toReal) (fun v ↦ (P_V v).toReal) : EReal) ≤
            -sourceExponent R P_V := EReal.neg_le_neg_iff.2 hsrc_le
        rw [← EReal.coe_neg, ← hM0] at hneg_le
        exact hle.trans hneg_le
      · push Not at hR_le
        have hgap : 0 < R - ∑ v : V, Real.negMulLog (q v) := by linarith
        have hbot : (⨅ ρ ∈ Set.Ici (0 : ℝ), (M ρ q : EReal)) = ⊥ := by
          rw [eq_bot_iff, le_bot_iff]
          by_contra hne
          have htop : (⨅ ρ ∈ Set.Ici (0 : ℝ), (M ρ q : EReal)) ≠ ⊤ :=
            (lt_of_le_of_lt (iInf₂_le (0 : ℝ) (Set.mem_Ici.2 le_rfl))
              (EReal.coe_lt_top _)).ne
          set m0 := (⨅ ρ ∈ Set.Ici (0 : ℝ), (M ρ q : EReal)).toReal
          have hm0_coe : (m0 : EReal) = ⨅ ρ ∈ Set.Ici (0 : ℝ), (M ρ q : EReal) :=
            EReal.coe_toReal htop hne
          obtain ⟨N, hN⟩ := exists_nat_gt
            ((-discreteKLDiv q (fun v ↦ (P_V v).toReal) - m0) /
              (R - ∑ v, Real.negMulLog (q v)))
          have hρN : (N : ℝ) ∈ Set.Ici (0 : ℝ) := Nat.cast_nonneg N
          have hle_m0 : (m0 : EReal) ≤ (M (N : ℝ) q : EReal) := by
            rw [hm0_coe]; exact iInf₂_le (N : ℝ) hρN
          have hle_real : m0 ≤ M (N : ℝ) q := EReal.coe_le_coe_iff.1 hle_m0
          have hdiv := (div_lt_iff₀ hgap).1 hN
          dsimp [M] at hle_real
          nlinarith
        rw [hbot]
        exact bot_le
    · rw [← EReal.neg_le_neg_iff, neg_neg]
      refine le_iInf fun ⟨Q, hQR⟩ ↦ ?_
      by_cases hsub : Q.support ⊆ P_V.support
      · rw [klDivPMF_of_support_subset hsub]
        have hQ_Y : (fun v ↦ (Q v).toReal) ∈ Y :=
          ⟨fun _ ↦ ENNReal.toReal_nonneg, Q.sum_toReal_eq_one, fun v hv ↦ by
            have hqv : Q v = 0 := by
              by_contra hne
              exact (P_V.mem_support_iff v).1 (hsub ((Q.mem_support_iff v).2 hne)) hv
            simp [hqv]⟩
        have hH_Q : pmfShannonEntropyReal Q = ∑ v : V, Real.negMulLog (Q v).toReal :=
          pmfShannonEntropyReal_def Q
        have hle_sup : (⨅ ρ ∈ Set.Ici (0 : ℝ), (M ρ (fun v ↦ (Q v).toReal) : EReal)) ≤
            ⨆ q ∈ Y, ⨅ ρ ∈ Set.Ici (0 : ℝ), (M ρ q : EReal) :=
          le_iSup₂_of_le (fun v ↦ (Q v).toReal) hQ_Y le_rfl
        have hge_M0 : (-discreteKLDiv (fun v ↦ (Q v).toReal) (fun v ↦ (P_V v).toReal) : EReal) ≤
            ⨅ ρ ∈ Set.Ici (0 : ℝ), (M ρ (fun v ↦ (Q v).toReal) : EReal) := by
          refine le_iInf₂ fun ρ hρ ↦ EReal.coe_le_coe_iff.2 ?_
          dsimp [M]
          have hsub_nn : 0 ≤ ∑ v : V, Real.negMulLog (Q v).toReal - R := by
            rw [← hH_Q]; exact sub_nonneg.2 hQR
          nlinarith [Set.mem_Ici.1 hρ]
        rw [← EReal.coe_neg] at hge_M0
        have hcomb := hge_M0.trans hle_sup
        rw [EReal.coe_neg, ← EReal.neg_le_neg_iff, neg_neg] at hcomb
        exact hcomb
      · rw [klDivPMF_of_not_support_subset hsub]
        exact le_top
  have hrhs : (⨅ ρ ∈ Set.Ici (0 : ℝ), ⨆ q ∈ Y, (M ρ q : EReal)) =
      -(⨆ ρ : {ρ : ℝ // 0 ≤ ρ}, ((ρ.1 * R - sourceExpGallager ρ.1 P_V : ℝ) : EReal)) := by
    have hslice : ∀ ρ ∈ Set.Ici (0 : ℝ), (⨆ q ∈ Y, (M ρ q : EReal)) =
        ((sourceExpGallager ρ P_V - ρ * R : ℝ) : EReal) := by
      intro ρ hρ
      have hρ0 : 0 ≤ ρ := Set.mem_Ici.1 hρ
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun q hq ↦ EReal.coe_le_coe_iff.2 ?_
        let Q' := qToPMF q hq
        have hbound := mul_entropy_sub_klDiv_le_sourceExpGallager hρ0 P_V Q' (hqToPMF_supp q hq)
        have hH_eq : pmfShannonEntropyReal Q' = ∑ v : V, Real.negMulLog (q v) := by
          rw [pmfShannonEntropyReal_def]
          exact Finset.sum_congr rfl fun v _ ↦ by rw [hqToPMF_real q hq v]
        have hKL_eq : discreteKLDiv (fun v ↦ (Q' v).toReal) (fun v ↦ (P_V v).toReal) =
            discreteKLDiv q (fun v ↦ (P_V v).toReal) := by
          congr 1
          ext v
          exact hqToPMF_real q hq v
        rw [hH_eq, hKL_eq] at hbound
        dsimp [M]
        linarith
      · set Qρ := tiltedSourcePMF ρ P_V
        have hQρ_supp : Qρ.support = P_V.support :=
          (tilted_source_klDiv_identity hρ0 P_V P_V Subset.rfl).1
        obtain ⟨_, hid⟩ := tilted_source_klDiv_identity hρ0 P_V Qρ hQρ_supp.subset
        rw [discreteKLDiv_self, mul_zero] at hid
        have hQρ_Y : (fun v ↦ (Qρ v).toReal) ∈ Y :=
          ⟨fun _ ↦ ENNReal.toReal_nonneg, Qρ.sum_toReal_eq_one, fun v hv ↦ by
            have hnv : Qρ v = 0 := by
              by_contra hne
              have hv_supp : v ∈ P_V.support := hQρ_supp ▸ (Qρ.mem_support_iff v).2 hne
              exact (P_V.mem_support_iff v).1 hv_supp hv
            simp [hnv]⟩
        refine le_iSup₂_of_le (fun v ↦ (Qρ v).toReal) hQρ_Y (EReal.coe_le_coe_iff.2 ?_)
        dsimp [M]
        rw [← pmfShannonEntropyReal_def]
        linarith
    have hinf_eq : (⨅ ρ ∈ Set.Ici (0 : ℝ), ⨆ q ∈ Y, (M ρ q : EReal)) =
        ⨅ ρ : {ρ : ℝ // 0 ≤ ρ}, ((sourceExpGallager ρ.1 P_V - ρ.1 * R : ℝ) : EReal) := by
      refine le_antisymm ?_ ?_
      · refine le_iInf fun ⟨ρ, hρ⟩ ↦ ?_
        exact (iInf₂_le ρ (Set.mem_Ici.2 hρ)).trans_eq (hslice ρ (Set.mem_Ici.2 hρ))
      · refine le_iInf₂ fun ρ hρ ↦ ?_
        rw [hslice ρ hρ]
        exact iInf_le (fun ρ' : {ρ' : ℝ // 0 ≤ ρ'} ↦
          ((sourceExpGallager ρ'.1 P_V - ρ'.1 * R : ℝ) : EReal)) ⟨ρ, Set.mem_Ici.1 hρ⟩
    rw [hinf_eq]
    refine le_antisymm ?_ ?_
    · rw [← EReal.neg_le_neg_iff, neg_neg]
      refine iSup_le fun ⟨ρ, hρ⟩ ↦ ?_
      have hle := iInf_le (fun ρ' : {ρ' : ℝ // 0 ≤ ρ'} ↦
        ((sourceExpGallager ρ'.1 P_V - ρ'.1 * R : ℝ) : EReal)) ⟨ρ, hρ⟩
      rw [← EReal.neg_le_neg_iff, ← EReal.coe_neg] at hle
      simpa [neg_sub] using hle
    · refine le_iInf fun ⟨ρ, hρ⟩ ↦ ?_
      have hle := le_iSup (fun ρ' : {ρ' : ℝ // 0 ≤ ρ'} ↦
        ((ρ'.1 * R - sourceExpGallager ρ'.1 P_V : ℝ) : EReal)) ⟨ρ, hρ⟩
      rw [← EReal.neg_le_neg_iff, ← EReal.coe_neg] at hle
      simpa [neg_sub] using hle
  have hneg_eq : -sourceExponent R P_V =
      -(⨆ ρ : {ρ : ℝ // 0 ≤ ρ}, ((ρ.1 * R - sourceExpGallager ρ.1 P_V : ℝ) : EReal)) := by
    rw [← hlhs, hminimax, hrhs]
  simpa using congrArg Neg.neg hneg_eq

/-- `sourceExponent R P_V < ⊤` whenever `R ≤ Real.log P_V.support.ncard`. -/
theorem sourceExponent_lt_top_of_le {R : ℝ} (P_V : PMF V)
    (hR : R ≤ Real.log (P_V.support.ncard : ℝ)) :
    sourceExponent R P_V < ⊤ := by
  classical
  let S := P_V.support.toFinset
  have hS_ne : S.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := P_V.support_nonempty
    exact ⟨v₀, (Set.mem_toFinset).2 hv₀⟩
  let _ : Fintype S := Finset.fintypeCoeSort S
  have _ : Nonempty S := Finset.Nonempty.coe_sort hS_ne
  let Q : PMF V := PMF.ofFintype (fun v ↦ if v ∈ S then ((S.card : ℝ≥0∞))⁻¹ else 0) (by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun v : V ↦ v ∈ S) = S := by ext v; simp
    rw [hfilt, Finset.sum_const, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS_ne.card_pos.ne') (ENNReal.natCast_ne_top _)])
  have hQ_supp : Q.support ⊆ P_V.support := by
    intro v hv
    rw [PMF.mem_support_iff] at hv ⊢
    intro hp0
    apply hv
    have hvS : v ∉ S := by simpa [S] using hp0
    simp [Q, hvS]
  have hH_Q : pmfShannonEntropyReal Q = Real.log (S.card : ℝ) := by
    rw [pmfShannonEntropyReal_def]
    have hsub : (∑ v : V, Real.negMulLog (Q v).toReal) =
        ∑ v ∈ S, Real.negMulLog (Q v).toReal := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ ?_).symm
      simp [Q, hv]
    rw [hsub]
    have hterm : ∀ v ∈ S, Real.negMulLog (Q v).toReal = Real.log (S.card : ℝ) / (S.card : ℝ) := by
      intro v hv
      have hqv : (Q v).toReal = (S.card : ℝ)⁻¹ := by
        simp [Q, hv, ENNReal.toReal_inv]
      rw [hqv, Real.negMulLog, Real.log_inv]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_ne : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS_ne.card_pos.ne'
    field_simp
  have hS_card : S.card = P_V.support.ncard := (Set.ncard_eq_toFinset_card' P_V.support).symm
  rw [← hS_card] at hR
  have hle : sourceExponent R P_V ≤ klDivPMF Q P_V :=
    iInf_le (fun Q₀ : {Q₀ : PMF V // R ≤ pmfShannonEntropyReal Q₀} ↦ klDivPMF Q₀.1 P_V)
      ⟨Q, hR.trans_eq hH_Q.symm⟩
  rw [klDivPMF_of_support_subset hQ_supp] at hle
  exact hle.trans_lt (EReal.coe_lt_top _)

/-- Characterization of when `sourceExponent R P_V = ⊤`:
`sourceExponent R P_V = ⊤ ↔ Real.log P_V.support.ncard < R`. -/
theorem sourceExponent_eq_top_iff (R : ℝ) (P_V : PMF V) :
    sourceExponent R P_V = ⊤ ↔ Real.log (P_V.support.ncard : ℝ) < R := by
  refine ⟨fun htop ↦ ?_, sourceExponent_eq_top_of_gt P_V⟩
  by_contra hle
  push Not at hle
  have hlt := sourceExponent_lt_top_of_le P_V hle
  rw [htop] at hlt
  exact lt_irrefl ⊤ hlt

/-- Asymptotic limit of Gallager's source exponent:
as `ρ → ∞`, `sourceExpGallager ρ P_V - (1 + ρ) * Real.log P_V.support.ncard` converges to
`(P_V.support.ncard : ℝ)⁻¹ * ∑ v : V, P_V.support.indicator (fun v ↦ Real.log (P_V v).toReal) v`. -/
theorem tendsto_sourceExpGallager_sub_mul_log_card_support (P_V : PMF V) :
    Filter.Tendsto
      (fun ρ : ℝ ↦ sourceExpGallager ρ P_V - (1 + ρ) * Real.log (P_V.support.ncard : ℝ))
      Filter.atTop
      (nhds ((P_V.support.ncard : ℝ)⁻¹ *
        ∑ v : V, P_V.support.indicator (fun v ↦ Real.log (P_V v).toReal) v)) := by
  classical
  let S := P_V.support.toFinset
  have hS_card : (S.card : ℝ) = (P_V.support.ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card' P_V.support]
  have hsum_supp : (∑ v ∈ S, Real.log (P_V v).toReal) =
      ∑ v : V, P_V.support.indicator (fun v ↦ Real.log (P_V v).toReal) v := by
    rw [← Finset.sum_indicator_subset (f := fun v ↦ Real.log (P_V v).toReal)
      (Finset.subset_univ S)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [S, Set.indicator_apply]
  rw [← hS_card, ← hsum_supp]
  have hS_ne : S.Nonempty := by
    obtain ⟨v₀, hv₀⟩ := P_V.support_nonempty
    exact ⟨v₀, (Set.mem_toFinset).2 hv₀⟩
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 hS_ne.card_pos
  let f : ℝ → ℝ := fun u ↦ Real.log (∑ v ∈ S, Real.exp (u * Real.log (P_V v).toReal))
  have hf_sum_pos : ∀ u : ℝ, 0 < ∑ v ∈ S, Real.exp (u * Real.log (P_V v).toReal) := fun u ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS_ne
  have hf_deriv : HasDerivAt f
      ((S.card : ℝ)⁻¹ * ∑ v ∈ S, Real.log (P_V v).toReal) 0 := by
    have hsum_deriv : HasDerivAt (fun u : ℝ ↦ ∑ v ∈ S, Real.exp (u * Real.log (P_V v).toReal))
        (∑ v ∈ S, Real.log (P_V v).toReal) 0 := by
      have hterm : ∀ v ∈ S, HasDerivAt (fun u : ℝ ↦ Real.exp (u * Real.log (P_V v).toReal))
          (Real.log (P_V v).toReal) 0 := fun v _ ↦ by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (Real.log (P_V v).toReal)).exp
      simpa using (HasDerivAt.sum hterm).congr_of_eventuallyEq
        (Eventually.of_forall fun u ↦
          (Finset.sum_apply u S (fun v u ↦ Real.exp (u * Real.log (P_V v).toReal))).symm)
    have hlog := hsum_deriv.log (hf_sum_pos 0).ne'
    simpa [div_eq_inv_mul, mul_comm] using hlog
  have hslope := hf_deriv.tendsto_slope
  have hu_tend : Filter.Tendsto (fun ρ : ℝ ↦ (1 + ρ)⁻¹) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · rw [Metric.tendsto_atTop]
      intro ε hε
      refine ⟨ε⁻¹, fun ρ hρ ↦ ?_⟩
      have h1ρ : 0 < 1 + ρ := by
        have hε_pos : (0 : ℝ) < ε⁻¹ := inv_pos.2 hε
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.2 h1ρ), inv_lt_comm₀ h1ρ hε]
      linarith
    · filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]
      linarith
  have hcomp := hslope.comp hu_tend
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with ρ hρ
  have h1ρ : (0 : ℝ) < 1 + ρ := by linarith
  have hsum_eq : (∑ v : V, (P_V v).toReal ^ (1 / (1 + ρ))) =
      ∑ v ∈ S, Real.exp ((1 + ρ)⁻¹ * Real.log (P_V v).toReal) := by
    have hsub : (∑ v : V, (P_V v).toReal ^ (1 / (1 + ρ))) =
        ∑ v ∈ S, (P_V v).toReal ^ (1 / (1 + ρ)) := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ ?_).symm
      have hp0 : P_V v = 0 := by simpa [S] using hv
      rw [hp0, ENNReal.toReal_zero, Real.zero_rpow (one_div_ne_zero h1ρ.ne')]
    rw [hsub]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hpv0 : P_V v ≠ 0 := by simpa [S] using hv
    have hp_pos : 0 < (P_V v).toReal := ENNReal.toReal_pos hpv0 (P_V.apply_ne_top v)
    rw [Real.rpow_def_of_pos hp_pos, one_div, mul_comm]
  simp only [Function.comp_apply, slope, sub_zero, vsub_eq_sub, smul_eq_mul, inv_inv, f,
    zero_mul, Real.exp_zero, Finset.sum_const, nsmul_eq_mul, mul_one, sourceExpGallager_def,
    hsum_eq]
  ring

end SourceExponent

end Papers.arxiv_2507_03481

end
