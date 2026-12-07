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

public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.Coding.SeparableCode.EntropyBound
public import Papers.arxiv_2507_03481.ChannelDefs

import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Poltyrev Type-Class Bound and Type-by-Type JSCC Expurgation (`arXiv:2507.03481v3`)

Finite-blocklength and asymptotic type-by-type expurgation bounds for joint source-channel coding
(JSCC), metric decoding error decomposition, and Poltyrev's uniform type-class expectation bounds
for Moeini and Guillén i Fàbregas (`arXiv:2507.03481v3`, Sections II–V):

- `bhattacharyyaCoeff_dmcExtend`, `bhattacharyyaCoeff_dmcExtend_rpow`: product factorization of
  the Bhattacharyya coefficient on a discrete memoryless channel extension.
- `uniformTypeClassPMF`, `toReal_uniformTypeClassPMF_le_iidPMF`,
  `sum_uniformTypeClassPMF_mul_le_iid`: Poltyrev's polynomial bound comparing $\mathcal{T}^n(Q)$
  against $Q^n$.
- `sum_uniformTypeClass_bhattacharyya_rpow_le`,
  `coe_sum_uniformTypeClass_bhattacharyya_rpow_le_exp`,
  `coe_sum_uniformTypeClass_bhattacharyya_rpow_le_exp_swap`,
  `sum_uniformTypeClass_same_bhattacharyya_rpow_le_exObj`: pairwise Bhattacharyya moment bounds on
  uniform type-class ensembles for `exPrimeAux` and `exObj`.
- `typewiseMetricErrProb`, `metricDecoder`, `jsccCodewordErrProb_metricDecoder_le_sum_typewise`,
  `codebookEnsemble`, `expectedTypewiseErrProbRpow`,
  `typewiseMetricErrProb_rpow_le_bhattacharyya`, `expectedTypewiseErrProbRpow_le_bhattacharyya`:
  metric-decoder typewise error probabilities and Bhattacharyya union bounds.
- `lem_expurgation_jscc_nonasymp`, `lem_expurgation_jscc_asymp`: finite-blocklength and asymptotic
  JSCC simultaneous type-by-type expurgation (`lem-expurgation-jscc`, `eq-lem-exp`).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Memoryless Bhattacharyya Factorization -/

section BhattacharyyaProduct

variable {X Y : Type*} [Fintype Y]

/-- On `dmcExtend n W`, the Bhattacharyya coefficient factors across coordinates. -/
theorem bhattacharyyaCoeff_dmcExtend (n : ℕ) (W : DiscreteChannel X Y) (x x' : Fin n → X) :
    InformationTheory.bhattacharyyaCoeff (InformationTheory.dmcExtend n W) x x' =
      ∏ l : Fin n, InformationTheory.bhattacharyyaCoeff W (x l) (x' l) := by
  simp_rw [InformationTheory.bhattacharyyaCoeff_def, InformationTheory.dmcExtend_apply,
    PMF.pi_apply, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
  have hsqrt : ∀ y : Fin n → Y,
      Real.sqrt (∏ l : Fin n, (W (x l) (y l)).toReal * (W (x' l) (y l)).toReal) =
        ∏ l : Fin n, Real.sqrt ((W (x l) (y l)).toReal * (W (x' l) (y l)).toReal) := fun y ↦ by
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp
    | insert l s hl ih =>
      rw [Finset.prod_insert hl, Finset.prod_insert hl,
        Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg), ih]
  simp_rw [hsqrt]
  exact (Fintype.prod_sum fun (l : Fin n) (y : Y) ↦
    Real.sqrt ((W (x l) y).toReal * (W (x' l) y).toReal)).symm

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i)
    (z : ℝ) : (∏ i ∈ s, f i) ^ z = ∏ i ∈ s, f i ^ z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      Real.mul_rpow (hf i (Finset.mem_insert_self i t))
        (Finset.prod_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]

/-- Real power of the $n$-fold memoryless Bhattacharyya coefficient. -/
theorem bhattacharyyaCoeff_dmcExtend_rpow (n : ℕ) (W : DiscreteChannel X Y)
    (x x' : Fin n → X) (s : ℝ) :
    (InformationTheory.bhattacharyyaCoeff (InformationTheory.dmcExtend n W) x x') ^ s =
      ∏ l : Fin n, (InformationTheory.bhattacharyyaCoeff W (x l) (x' l)) ^ s := by
  rw [bhattacharyyaCoeff_dmcExtend]
  exact finset_prod_rpow Finset.univ _
    (fun l _ ↦ InformationTheory.bhattacharyyaCoeff_nonneg W (x l) (x' l)) s

end BhattacharyyaProduct

/-! ### Uniform Type-Class Distribution and Poltyrev's Bound -/

section Poltyrev

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- Uniform distribution over the $n$-type class $\mathcal{T}^n(Q)$. -/
def uniformTypeClassPMF {n : ℕ} (hn : 0 < n) {Q : PMF X} (hQ : Q ∈ empTypes X n) :
    PMF (Fin n → X) :=
  PaperLib.PMF.uniformOfFinset (typeClassFin hn Q) ((typeClassFin_nonempty_iff hn Q).2 hQ)

/-- Definitional unfolding of `uniformTypeClassPMF`. -/
theorem uniformTypeClassPMF_def {n : ℕ} (hn : 0 < n) {Q : PMF X} (hQ : Q ∈ empTypes X n) :
    uniformTypeClassPMF hn hQ =
      PaperLib.PMF.uniformOfFinset (typeClassFin hn Q)
        ((typeClassFin_nonempty_iff hn Q).2 hQ) := by rfl

/-- Pointwise evaluation of `uniformTypeClassPMF hn hQ`. -/
@[simp, grind =]
theorem uniformTypeClassPMF_apply {n : ℕ} (hn : 0 < n) {Q : PMF X} (hQ : Q ∈ empTypes X n)
    (x : Fin n → X) :
    uniformTypeClassPMF hn hQ x = (typeClassFin hn Q : Set (Fin n → X)).indicator
      (fun _ ↦ ((typeClassFin hn Q).card : ℝ≥0∞)⁻¹) x := by
  rw [uniformTypeClassPMF_def, PaperLib.PMF.uniformOfFinset_def]
  simp

/-- Support of `uniformTypeClassPMF hn hQ`. -/
@[simp]
theorem uniformTypeClassPMF_support {n : ℕ} (hn : 0 < n) {Q : PMF X} (hQ : Q ∈ empTypes X n) :
    (uniformTypeClassPMF hn hQ).support = (typeClassFin hn Q : Set (Fin n → X)) := by
  ext x
  rw [PMF.mem_support_iff, uniformTypeClassPMF_apply]
  by_cases hx : x ∈ typeClassFin hn Q <;> simp [hx]

/-- Real mass of `uniformTypeClassPMF hn hQ` on `typeClassFin hn Q`. -/
theorem toReal_uniformTypeClassPMF_of_mem {n : ℕ} (hn : 0 < n) {Q : PMF X}
    (hQ : Q ∈ empTypes X n) {x : Fin n → X} (hx : x ∈ typeClassFin hn Q) :
    (uniformTypeClassPMF hn hQ x).toReal = ((typeClassFin hn Q).card : ℝ)⁻¹ := by
  rw [uniformTypeClassPMF_apply, indicator_of_mem (mem_coe.2 hx),
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Real mass of `uniformTypeClassPMF hn hQ` outside `typeClassFin hn Q`. -/
theorem toReal_uniformTypeClassPMF_of_notMem {n : ℕ} (hn : 0 < n) {Q : PMF X}
    (hQ : Q ∈ empTypes X n) {x : Fin n → X} (hx : x ∉ typeClassFin hn Q) :
    (uniformTypeClassPMF hn hQ x).toReal = 0 := by
  rw [uniformTypeClassPMF_apply, indicator_of_notMem (mem_coe.not.2 hx), ENNReal.toReal_zero]

/-- Poltyrev's pointwise bound comparing uniform distribution on $\mathcal{T}^n(Q)$ against $Q^n$:
$P_{\mathbf{X}}(\mathbf{x}) \le (n + 1)^{|X|} Q^n(\mathbf{x})$. -/
theorem toReal_uniformTypeClassPMF_le_iidPMF [Nonempty X] {n : ℕ} (hn : 0 < n) {Q : PMF X}
    (hQ : Q ∈ empTypes X n) (x : Fin n → X) :
    (uniformTypeClassPMF hn hQ x).toReal ≤
      ((n + 1 : ℝ) ^ Fintype.card X) * (PMF.iidPMF n Q x).toReal := by
  by_cases hx : x ∈ typeClassFin hn Q
  · rw [toReal_uniformTypeClassPMF_of_mem hn hQ hx]
    have hcard_pos : 0 < ((typeClassFin hn Q).card : ℝ) :=
      Nat.cast_pos.2 (((typeClassFin_nonempty_iff hn Q).2 hQ).card_pos)
    have hconst : ∀ x' ∈ typeClassFin hn Q,
        (PMF.iidPMF n Q x').toReal = (PMF.iidPMF n Q x).toReal :=
      fun x' hx' ↦ by rw [iidPMF_eq_of_empType_eq Q hn
        (((mem_typeClassFin_iff hn Q x').1 hx').trans ((mem_typeClassFin_iff hn Q x).1 hx).symm)]
    have hlow := inv_pow_le_sum_iidPMF_self hn hQ
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul] at hlow
    have hpow_pos : (0 : ℝ) < (n + 1 : ℝ) ^ Fintype.card X := by positivity
    rw [inv_le_iff_one_le_mul₀' hcard_pos]
    have hmul := mul_le_mul_of_nonneg_left hlow hpow_pos.le
    rw [mul_inv_cancel₀ hpow_pos.ne'] at hmul; linarith
  · rw [toReal_uniformTypeClassPMF_of_notMem hn hQ hx]; positivity

/-- Poltyrev's expectation bound: $\mathbb{E}_{\mathcal{T}^n(Q)}[f] \le (n + 1)^{|X|} Q^n[f]$. -/
theorem sum_uniformTypeClassPMF_mul_le_iid [Nonempty X] {n : ℕ} (hn : 0 < n) {Q : PMF X}
    (hQ : Q ∈ empTypes X n) {f : (Fin n → X) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    (∑ x : Fin n → X, (uniformTypeClassPMF hn hQ x).toReal * f x) ≤
      ((n + 1 : ℝ) ^ Fintype.card X) * ∑ x : Fin n → X, (PMF.iidPMF n Q x).toReal * f x := by
  rw [mul_sum]; refine sum_le_sum fun x _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (toReal_uniformTypeClassPMF_le_iidPMF hn hQ x) (hf x)

private lemma prod_eq_prod_rpow_empType {n : ℕ} (hn : 0 < n) {Q : PMF X}
    {x : Fin n → X} (hx : x ∈ typeClassFin hn Q) (g : X → ℝ) :
    (∏ l : Fin n, g (x l)) = ∏ a : X, (g a) ^ ((n : ℝ) * (Q a).toReal) := by
  classical
  rw [← prod_fiberwise_of_maps_to (g := x) (fun l _ ↦ mem_univ (x l))]
  refine prod_congr rfl fun a _ ↦ ?_
  have hc : (∏ l ∈ univ.filter (fun l : Fin n ↦ x l = a), g (x l)) =
      ∏ _l ∈ univ.filter (fun l : Fin n ↦ x l = a), g a :=
    prod_congr rfl fun l hl ↦ by rw [(mem_filter.mp hl).2]
  rw [hc, prod_const, ← Real.rpow_natCast, count_eq_mul_empType hn x a,
    (mem_typeClassFin_iff hn Q x).1 hx]

private lemma sum_uniformTypeClass_prod_le [Nonempty X] {n : ℕ} (hn : 0 < n)
    {Q₁ Q₂ : PMF X} (hQ₁ : Q₁ ∈ empTypes X n) (hQ₂ : Q₂ ∈ empTypes X n)
    (K : X → X → ℝ) (hK : ∀ a b, 0 ≤ K a b) :
    (∑ x : Fin n → X, ∑ x' : Fin n → X,
        (uniformTypeClassPMF hn hQ₁ x).toReal * (uniformTypeClassPMF hn hQ₂ x').toReal *
          ∏ l : Fin n, K (x l) (x' l)) ≤
      ((n + 1 : ℝ) ^ Fintype.card X) *
        ∏ a : X, (∑ b : X, (Q₂ b).toReal * K a b) ^ ((n : ℝ) * (Q₁ a).toReal) := by
  let g : X → ℝ := fun a ↦ ∑ b : X, (Q₂ b).toReal * K a b
  have hiid : ∀ x : Fin n → X,
      (∑ x' : Fin n → X, (PMF.iidPMF n Q₂ x').toReal * ∏ l : Fin n, K (x l) (x' l)) =
        ∏ l : Fin n, g (x l) := fun x ↦ by
    simp_rw [toReal_iidPMF_apply, ← prod_mul_distrib]
    exact (Fintype.prod_sum fun (l : Fin n) (b : X) ↦ (Q₂ b).toReal * K (x l) b).symm
  have hstep : ∀ x : Fin n → X,
      (∑ x' : Fin n → X, (uniformTypeClassPMF hn hQ₁ x).toReal *
          (uniformTypeClassPMF hn hQ₂ x').toReal * ∏ l : Fin n, K (x l) (x' l)) ≤
        (uniformTypeClassPMF hn hQ₁ x).toReal *
          (((n + 1 : ℝ) ^ Fintype.card X) * ∏ a : X, (g a) ^ ((n : ℝ) * (Q₁ a).toReal)) := by
    intro x; by_cases hx : x ∈ typeClassFin hn Q₁
    · simp_rw [mul_assoc]; rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hpol := sum_uniformTypeClassPMF_mul_le_iid hn hQ₂
        (f := fun x' ↦ ∏ l : Fin n, K (x l) (x' l))
        (fun x' ↦ prod_nonneg fun l _ ↦ hK (x l) (x' l))
      rwa [hiid x, prod_eq_prod_rpow_empType hn hx g] at hpol
    · rw [toReal_uniformTypeClassPMF_of_notMem hn hQ₁ hx]; simp
  refine (sum_le_sum fun x _ ↦ hstep x).trans_eq ?_
  rw [← sum_mul, (uniformTypeClassPMF hn hQ₁).sum_toReal_eq_one, one_mul]

/-- Pairwise fractional Bhattacharyya moment bound over
$\mathcal{T}^n(Q_1) \times \mathcal{T}^n(Q_2)$. -/
theorem sum_uniformTypeClass_bhattacharyya_rpow_le [Nonempty X] {n : ℕ} (hn : 0 < n)
    (W : DiscreteChannel X Y) {Q₁ Q₂ : PMF X} (hQ₁ : Q₁ ∈ empTypes X n)
    (hQ₂ : Q₂ ∈ empTypes X n) (ρ : ℝ) :
    (∑ x : Fin n → X, ∑ x' : Fin n → X,
        (uniformTypeClassPMF hn hQ₁ x).toReal * (uniformTypeClassPMF hn hQ₂ x').toReal *
          (InformationTheory.bhattacharyyaCoeff (InformationTheory.dmcExtend n W) x x') ^
            (1 / ρ)) ≤
      ((n + 1 : ℝ) ^ Fintype.card X) * ∏ a : X, (∑ x' : X, (Q₂ x').toReal *
        (InformationTheory.bhattacharyyaCoeff W a x') ^ (1 / ρ)) ^ ((n : ℝ) * (Q₁ a).toReal) := by
  simp_rw [bhattacharyyaCoeff_dmcExtend_rpow]
  exact sum_uniformTypeClass_prod_le hn hQ₁ hQ₂ (fun a b ↦ (bhattacharyyaCoeff W a b) ^ (1 / ρ))
    (fun a b ↦ Real.rpow_nonneg (bhattacharyyaCoeff_nonneg W a b) _)

/-- `EReal` exponential bound on the $\rho$-th power of the pairwise fractional Bhattacharyya
moment over $\mathcal{T}^n(Q_1) \times \mathcal{T}^n(Q_2)$ in terms of `exPrimeAux W Q₁ Q₂ ρ`. -/
theorem coe_sum_uniformTypeClass_bhattacharyya_rpow_le_exp [Nonempty X] {n : ℕ} (hn : 0 < n)
    (W : DiscreteChannel X Y) {Q₁ Q₂ : PMF X} (hQ₁ : Q₁ ∈ empTypes X n)
    (hQ₂ : Q₂ ∈ empTypes X n) {ρ : ℝ} (hρ : 0 < ρ) :
    (((∑ x : Fin n → X, ∑ x' : Fin n → X,
        (uniformTypeClassPMF hn hQ₁ x).toReal * (uniformTypeClassPMF hn hQ₂ x').toReal *
          (InformationTheory.bhattacharyyaCoeff (InformationTheory.dmcExtend n W) x x') ^
            (1 / ρ)) ^ ρ : ℝ) : EReal) ≤
      (((n + 1 : ℝ) ^ (ρ * Fintype.card X) : ℝ) : EReal) *
        EReal.exp (-(n : EReal) * exPrimeAux W Q₁ Q₂ ρ) := by
  let g : X → ℝ := fun a ↦ ∑ x' : X, (Q₂ x').toReal * (bhattacharyyaCoeff W a x') ^ (1 / ρ)
  have hg_nn : ∀ a : X, 0 ≤ g a := fun a ↦ sum_nonneg fun x' _ ↦
    mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (bhattacharyyaCoeff_nonneg W a x') _)
  have hsum_nn : 0 ≤ ∑ x : Fin n → X, ∑ x' : Fin n → X,
      (uniformTypeClassPMF hn hQ₁ x).toReal * (uniformTypeClassPMF hn hQ₂ x').toReal *
        (bhattacharyyaCoeff (dmcExtend n W) x x') ^ (1 / ρ) :=
    sum_nonneg fun x _ ↦ sum_nonneg fun x' _ ↦ mul_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (Real.rpow_nonneg (bhattacharyyaCoeff_nonneg (dmcExtend n W) x x') _)
  have hbase := sum_uniformTypeClass_bhattacharyya_rpow_le hn W hQ₁ hQ₂ ρ
  by_cases hpos : ∀ a ∈ Q₁.support, 0 < g a
  · rw [exPrimeAux_of_pos W Q₁ Q₂ ρ hpos]
    have hmul_eq : -(n : EReal) * ((-ρ * ∑ a : X, (Q₁ a).toReal * Real.log (g a) : ℝ) : EReal) =
        (((n : ℝ) * ρ * ∑ a : X, (Q₁ a).toReal * Real.log (g a) : ℝ) : EReal) := by
      rw [← EReal.coe_natCast, ← EReal.coe_neg, ← EReal.coe_mul]; congr 1; ring
    rw [hmul_eq, EReal.exp_coe, EReal.coe_ennreal_ofReal, max_eq_left (Real.exp_nonneg _),
      ← EReal.coe_mul, EReal.coe_le_coe_iff]
    refine (Real.rpow_le_rpow hsum_nn hbase hρ.le).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (prod_nonneg fun a _ ↦ Real.rpow_nonneg (hg_nn a) _),
      ← Real.rpow_natCast (n + 1 : ℝ), ← Real.rpow_mul (by positivity),
      mul_comm (Fintype.card X : ℝ)]
    congr 1
    rw [finset_prod_rpow univ _ (fun a _ ↦ Real.rpow_nonneg (hg_nn a) _) ρ, mul_sum, Real.exp_sum]
    refine prod_congr rfl fun a _ ↦ ?_
    by_cases hqa : Q₁ a = 0
    · simp [hqa]
    · have hga_pos : 0 < g a := hpos a ((Q₁.mem_support_iff a).2 hqa)
      rw [← Real.rpow_mul hga_pos.le, Real.rpow_def_of_pos hga_pos]; congr 1; ring
  · push Not at hpos; obtain ⟨a₀, ha₀_supp, ha₀_le⟩ := hpos
    have hexp_pos : 0 < (n : ℝ) * (Q₁ a₀).toReal := mul_pos (Nat.cast_pos.2 hn)
      (ENNReal.toReal_pos ((Q₁.mem_support_iff a₀).1 ha₀_supp) (Q₁.apply_ne_top a₀))
    have hprod_zero : (∏ a : X, (g a) ^ ((n : ℝ) * (Q₁ a).toReal)) = 0 := prod_eq_zero
      (mem_univ a₀) (by rw [le_antisymm ha₀_le (hg_nn a₀), Real.zero_rpow hexp_pos.ne'])
    have hsum_zero : (∑ x : Fin n → X, ∑ x' : Fin n → X,
        (uniformTypeClassPMF hn hQ₁ x).toReal * (uniformTypeClassPMF hn hQ₂ x').toReal *
          (bhattacharyyaCoeff (dmcExtend n W) x x') ^ (1 / ρ)) = 0 := le_antisymm
      (hbase.trans_eq
        (by change _ * (∏ a : X, (g a) ^ _) = 0; rw [hprod_zero, mul_zero])) hsum_nn
    rw [hsum_zero, Real.zero_rpow hρ.ne', EReal.coe_zero]
    exact mul_nonneg (EReal.coe_nonneg.2 (by positivity)) (EReal.coe_ennreal_nonneg _)

/-- Swapped `EReal` exponential bound over $\mathcal{T}^n(Q_1) \times \mathcal{T}^n(Q_2)$ in terms
of `exPrimeAux W Q₂ Q₁ ρ`, obtained by symmetry of `bhattacharyyaCoeff`. -/
theorem coe_sum_uniformTypeClass_bhattacharyya_rpow_le_exp_swap [Nonempty X] {n : ℕ} (hn : 0 < n)
    (W : DiscreteChannel X Y) {Q₁ Q₂ : PMF X} (hQ₁ : Q₁ ∈ empTypes X n)
    (hQ₂ : Q₂ ∈ empTypes X n) {ρ : ℝ} (hρ : 0 < ρ) :
    (((∑ x : Fin n → X, ∑ x' : Fin n → X,
        (uniformTypeClassPMF hn hQ₁ x).toReal * (uniformTypeClassPMF hn hQ₂ x').toReal *
          (InformationTheory.bhattacharyyaCoeff (InformationTheory.dmcExtend n W) x x') ^
            (1 / ρ)) ^ ρ : ℝ) : EReal) ≤
      (((n + 1 : ℝ) ^ (ρ * Fintype.card X) : ℝ) : EReal) *
        EReal.exp (-(n : EReal) * exPrimeAux W Q₂ Q₁ ρ) := by
  have hswap : (∑ x : Fin n → X, ∑ x' : Fin n → X,
        (uniformTypeClassPMF hn hQ₁ x).toReal * (uniformTypeClassPMF hn hQ₂ x').toReal *
          (bhattacharyyaCoeff (dmcExtend n W) x x') ^ (1 / ρ)) =
      ∑ x' : Fin n → X, ∑ x : Fin n → X,
        (uniformTypeClassPMF hn hQ₂ x').toReal * (uniformTypeClassPMF hn hQ₁ x).toReal *
          (bhattacharyyaCoeff (dmcExtend n W) x' x) ^ (1 / ρ) := by
    rw [sum_comm]; refine sum_congr rfl fun x' _ ↦ sum_congr rfl fun x _ ↦ ?_
    rw [bhattacharyyaCoeff_comm (dmcExtend n W) x x',
      mul_comm ((uniformTypeClassPMF hn hQ₁ x).toReal)]
  rw [hswap]; exact coe_sum_uniformTypeClass_bhattacharyya_rpow_le_exp hn W hQ₂ hQ₁ hρ

/-- Single-composition CKM tilting bound over $\mathcal{T}^n(Q) \times \mathcal{T}^n(Q)$ in terms
of `exObj W Q a ρ`. -/
theorem sum_uniformTypeClass_same_bhattacharyya_rpow_le_exObj [Nonempty X] {n : ℕ} (hn : 0 < n)
    (W : DiscreteChannel X Y) {Q : PMF X} (hQ : Q ∈ empTypes X n) (a : X → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (∑ x : Fin n → X, ∑ x' : Fin n → X,
        (uniformTypeClassPMF hn hQ x).toReal * (uniformTypeClassPMF hn hQ x').toReal *
          (InformationTheory.bhattacharyyaCoeff (InformationTheory.dmcExtend n W) x x') ^
            (1 / ρ)) ^ ρ ≤
      ((n + 1 : ℝ) ^ (ρ * Fintype.card X)) * Real.exp (-(n : ℝ) * exObj W Q a ρ) := by
  let K : X → X → ℝ := fun u u' ↦
    (bhattacharyyaCoeff W u u') ^ (1 / ρ) * Real.exp ((a u' - a u) / ρ)
  let h : X → ℝ := fun u ↦ ∑ u' : X, (Q u').toReal * K u u'
  have hh_nn : ∀ u : X, 0 ≤ h u := fun u ↦ sum_nonneg fun u' _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (Real.rpow_nonneg (bhattacharyyaCoeff_nonneg W u u') _) (Real.exp_pos _).le)
  have hh_pos : ∀ u : X, Q u ≠ 0 → 0 < h u := fun u hqu ↦ by
    have hterm := single_le_sum (f := fun u' : X ↦ (Q u').toReal * K u u')
      (fun u' _ ↦ mul_nonneg ENNReal.toReal_nonneg (mul_nonneg
        (Real.rpow_nonneg (bhattacharyyaCoeff_nonneg W u u') _) (Real.exp_pos _).le)) (mem_univ u)
    simp only [K, bhattacharyyaCoeff_self, Real.one_rpow, sub_self, zero_div, Real.exp_zero,
      mul_one] at hterm
    exact (ENNReal.toReal_pos hqu (Q.apply_ne_top u)).trans_le hterm
  have hsum_a_eq : ∀ {x : Fin n → X}, x ∈ typeClassFin hn Q →
      (∑ l : Fin n, a (x l)) = (n : ℝ) * ∑ u : X, (Q u).toReal * a u := by
    classical
    intro x hx; rw [← sum_fiberwise_of_maps_to (g := x) (fun l _ ↦ mem_univ (x l)), mul_sum]
    refine sum_congr rfl fun u _ ↦ ?_
    have hcongr : (∑ l ∈ univ.filter (fun l : Fin n ↦ x l = u), a (x l)) =
        ∑ _l ∈ univ.filter (fun l : Fin n ↦ x l = u), a u :=
      sum_congr rfl fun l hl ↦ by rw [(mem_filter.mp hl).2]
    rw [hcongr, sum_const, nsmul_eq_mul, count_eq_mul_empType hn x u,
      (mem_typeClassFin_iff hn Q x).1 hx, mul_assoc]
  have heq_tilt : (∑ x : Fin n → X, ∑ x' : Fin n → X,
        (uniformTypeClassPMF hn hQ x).toReal * (uniformTypeClassPMF hn hQ x').toReal *
          (bhattacharyyaCoeff (dmcExtend n W) x x') ^ (1 / ρ)) =
      ∑ x : Fin n → X, ∑ x' : Fin n → X,
        (uniformTypeClassPMF hn hQ x).toReal * (uniformTypeClassPMF hn hQ x').toReal *
          ∏ l : Fin n, K (x l) (x' l) := by
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ ?_
    by_cases hx : x ∈ typeClassFin hn Q
    · by_cases hx' : x' ∈ typeClassFin hn Q
      · dsimp only [K]; rw [bhattacharyyaCoeff_dmcExtend_rpow, prod_mul_distrib, ← Real.exp_sum,
          ← sum_div, sum_sub_distrib, hsum_a_eq hx', hsum_a_eq hx, sub_self, zero_div,
          Real.exp_zero, mul_one]
      · rw [toReal_uniformTypeClassPMF_of_notMem hn hQ hx']; simp
    · rw [toReal_uniformTypeClassPMF_of_notMem hn hQ hx]; simp
  have hsum_nn : 0 ≤ ∑ x : Fin n → X, ∑ x' : Fin n → X,
      (uniformTypeClassPMF hn hQ x).toReal * (uniformTypeClassPMF hn hQ x').toReal *
        ∏ l : Fin n, K (x l) (x' l) :=
    sum_nonneg fun x _ ↦ sum_nonneg fun x' _ ↦ mul_nonneg
      (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      (prod_nonneg fun l _ ↦ mul_nonneg
        (Real.rpow_nonneg (bhattacharyyaCoeff_nonneg W (x l) (x' l)) _) (Real.exp_pos _).le)
  have hsum_le := sum_uniformTypeClass_prod_le hn hQ hQ K (fun u u' ↦ mul_nonneg
    (Real.rpow_nonneg (bhattacharyyaCoeff_nonneg W u u') _) (Real.exp_pos _).le)
  rw [heq_tilt]; refine (Real.rpow_le_rpow hsum_nn hsum_le hρ.le).trans_eq ?_
  have hh_eq : ∀ u : X, h u = ∑ u' : X, (Q u').toReal *
      (bhattacharyyaCoeff W u u') ^ (1 / ρ) * Real.exp ((a u' - a u) / ρ) :=
    fun u ↦ sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [Real.mul_rpow (by positivity) (prod_nonneg fun u _ ↦ Real.rpow_nonneg (hh_nn u) _),
    ← Real.rpow_natCast (n + 1 : ℝ), ← Real.rpow_mul (by positivity),
    mul_comm (Fintype.card X : ℝ)]
  congr 1; rw [finset_prod_rpow univ _ (fun u _ ↦ Real.rpow_nonneg (hh_nn u) _) ρ, exObj_def]
  simp_rw [← hh_eq]
  rw [show -(n : ℝ) * (-ρ * ∑ u : X, (Q u).toReal * Real.log (h u)) =
      ∑ u : X, (n : ℝ) * ρ * (Q u).toReal * Real.log (h u) by
        rw [show -(n : ℝ) * (-ρ * ∑ u : X, (Q u).toReal * Real.log (h u)) =
            ((n : ℝ) * ρ) * ∑ u : X, (Q u).toReal * Real.log (h u) by ring, mul_sum]
        exact sum_congr rfl fun u _ ↦ by ring, Real.exp_sum]
  refine prod_congr rfl fun u _ ↦ ?_
  by_cases hqu : Q u = 0
  · simp [hqu]
  · have hhu : 0 < h u := hh_pos u hqu
    rw [← Real.rpow_mul hhu.le, Real.rpow_def_of_pos hhu]; congr 1; ring

end Poltyrev

/-! ### Metric Decoder, Typewise Error Probabilities, and Bhattacharyya Union Bound -/

private lemma sum_pmf_pi_restrict {ι : Type*} [DecidableEq ι] [Fintype ι] {β : ι → Type*}
    [∀ i, Fintype (β i)] (p : ∀ i, PMF (β i)) (S : Finset ι) (F : (∀ i : ↥S, β i.1) → ℝ) :
    (∑ c : ∀ i, β i, (PMF.pi p c).toReal * F (fun i : ↥S ↦ c i.1)) =
      ∑ g : ∀ i : ↥S, β i.1, (∏ i : ↥S, (p i.1 (g i)).toReal) * F g := by
  let eqv := (Equiv.piEquivPiSubtypeProd (fun i : ι ↦ i ∈ S) β).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun g₁ _ ↦ ?_
  have hsplit : ∀ g₂ : ∀ i : {i // i ∉ S}, β i.1,
      (PMF.pi p (eqv (g₁, g₂))).toReal * F (fun i : ↥S ↦ eqv (g₁, g₂) i.1) =
        ((∏ i : ↥S, (p i.1 (g₁ i)).toReal) * F g₁) *
          ∏ i : {i // i ∉ S}, (p i.1 (g₂ i)).toReal := by
    intro g₂
    have hg₁_eq : (fun i : ↥S ↦ eqv (g₁, g₂) i.1) = g₁ := by ext i; simp [eqv, i.2]
    rw [hg₁_eq, PMF.pi_apply, ENNReal.toReal_prod,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : ι ↦ i ∈ S)]
    have hf₁ : Finset.univ.filter (fun i : ι ↦ i ∈ S) = S := by ext i; simp
    have hf₂ : Finset.univ.filter (fun i : ι ↦ i ∉ S) = Sᶜ := by ext i; simp
    rw [hf₁, hf₂, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort Sᶜ]
    have hp₁ : (∏ i : ↥S, (p i.1 (eqv (g₁, g₂) i.1)).toReal) = ∏ i : ↥S, (p i.1 (g₁ i)).toReal :=
      Finset.prod_congr rfl fun i _ ↦ by simp [eqv, i.2]
    let ec : ↥(Sᶜ) ≃ {i : ι // i ∉ S} :=
      ⟨fun i ↦ ⟨i.1, Finset.mem_compl.1 i.2⟩, fun i ↦ ⟨i.1, Finset.mem_compl.2 i.2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hp₂ : (∏ i : ↥(Sᶜ), (p i.1 (eqv (g₁, g₂) i.1)).toReal) =
        ∏ i : {i // i ∉ S}, (p i.1 (g₂ i)).toReal := by
      rw [← ec.symm.prod_comp]; exact Finset.prod_congr rfl fun i _ ↦ by simp [ec, eqv, i.2]
    rw [hp₁, hp₂]; ring
  simp_rw [hsplit, ← Finset.mul_sum]
  have hrest : (∑ g₂ : ∀ i : {i // i ∉ S}, β i.1,
      ∏ i : {i // i ∉ S}, (p i.1 (g₂ i)).toReal) = 1 := by
    have hpi : ∀ g₂ : ∀ i : {i // i ∉ S}, β i.1, (∏ i : {i // i ∉ S}, (p i.1 (g₂ i)).toReal) =
        (PMF.pi (fun i : {i // i ∉ S} ↦ p i.1) g₂).toReal := fun g₂ ↦ by
      rw [PMF.pi_apply, ENNReal.toReal_prod]
    simp_rw [hpi]; exact (PMF.pi fun i : {i // i ∉ S} ↦ p i.1).sum_toReal_eq_one
  rw [hrest, mul_one]

/-- Probability under $W^n(\cdot \mid \mathrm{enc}(\mathbf{v}))$ that some distinct sequence
$\mathbf{v}' \in \mathcal{T}^k(P_j)$ achieves metric at least as high as $\mathbf{v}$. -/
def typewiseMetricErrProb {V X Y : Type*} [Fintype V] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k) (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ)
    (enc : (Fin k → V) → (Fin n → X)) (v : Fin k → V) (P_j : PMF V) : ℝ :=
  ∑ y : Fin n → Y,
    @ite ℝ (∃ v' ∈ typeClassFin hk P_j, v' ≠ v ∧ q (empType hk v) (enc v) y ≤ q P_j (enc v') y)
      (Classical.propDecidable _) (InformationTheory.dmcExtend n W (enc v) y).toReal 0

/-- Definitional unfolding of `typewiseMetricErrProb`. -/
theorem typewiseMetricErrProb_def {V X Y : Type*} [Fintype V] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k) (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ)
    (enc : (Fin k → V) → (Fin n → X)) (v : Fin k → V) (P_j : PMF V) :
    typewiseMetricErrProb W hk q enc v P_j = ∑ y : Fin n → Y,
      @ite ℝ (∃ v' ∈ typeClassFin hk P_j, v' ≠ v ∧ q (empType hk v) (enc v) y ≤ q P_j (enc v') y)
        (Classical.propDecidable _) (InformationTheory.dmcExtend n W (enc v) y).toReal 0 := by rfl

/-- `typewiseMetricErrProb` is nonnegative. -/
theorem typewiseMetricErrProb_nonneg {V X Y : Type*} [Fintype V] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k) (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ)
    (enc : (Fin k → V) → (Fin n → X)) (v : Fin k → V) (P_j : PMF V) :
    0 ≤ typewiseMetricErrProb W hk q enc v P_j := by
  rw [typewiseMetricErrProb_def]; exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- `typewiseMetricErrProb` is at most `1`. -/
theorem typewiseMetricErrProb_le_one {V X Y : Type*} [Fintype V] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k) (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ)
    (enc : (Fin k → V) → (Fin n → X)) (v : Fin k → V) (P_j : PMF V) :
    typewiseMetricErrProb W hk q enc v P_j ≤ 1 := by
  rw [typewiseMetricErrProb_def]
  refine (Finset.sum_le_sum fun y _ ↦ ?_).trans_eq
    (InformationTheory.dmcExtend n W (enc v)).sum_toReal_eq_one
  split_ifs; exacts [le_rfl, ENNReal.toReal_nonneg]

/-- Maximum-metric JSCC decoder choosing $\hat{\mathbf{v}} \in V^k$ maximizing
$q(\hat{P}_{\hat{\mathbf{v}}}, \mathrm{enc}(\hat{\mathbf{v}}), \mathbf{y})$. -/
def metricDecoder {V X Y : Type*} [Fintype V] [Nonempty V] {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ)
    (enc : (Fin k → V) → (Fin n → X)) (y : Fin n → Y) : Fin k → V :=
  (Finset.exists_max_image Finset.univ
    (fun v : Fin k → V ↦ q (empType hk v) (enc v) y) Finset.univ_nonempty).choose

/-- Definitional unfolding of `metricDecoder`. -/
theorem metricDecoder_def {V X Y : Type*} [Fintype V] [Nonempty V] {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ)
    (enc : (Fin k → V) → (Fin n → X)) (y : Fin n → Y) :
    metricDecoder hk q enc y = (Finset.exists_max_image Finset.univ
      (fun v : Fin k → V ↦ q (empType hk v) (enc v) y) Finset.univ_nonempty).choose := by rfl

/-- `metricDecoder hk q enc y` maximizes `v ↦ q (empType hk v) (enc v) y` over `Fin k → V`. -/
theorem le_metricDecoder {V X Y : Type*} [Fintype V] [Nonempty V] {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ)
    (enc : (Fin k → V) → (Fin n → X)) (v : Fin k → V) (y : Fin n → Y) :
    q (empType hk v) (enc v) y ≤
      q (empType hk (metricDecoder hk q enc y)) (enc (metricDecoder hk q enc y)) y := by
  rw [metricDecoder_def]
  exact (Finset.exists_max_image Finset.univ (fun v' : Fin k → V ↦ q (empType hk v') (enc v') y)
    Finset.univ_nonempty).choose_spec.2 v (Finset.mem_univ v)

/-- Union bound decomposing per-message error probability under `metricDecoder` over competing
$k$-types $P_j \in \mathcal{P}_k(V)$. -/
theorem jsccCodewordErrProb_metricDecoder_le_sum_typewise
    {V X Y : Type*} [Fintype V] [Nonempty V] [Fintype Y] (W : DiscreteChannel X Y) {k n : ℕ}
    (hk : 0 < k) (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ)
    (enc : (Fin k → V) → (Fin n → X)) (v : Fin k → V) :
    jsccCodewordErrProb W ⟨enc, metricDecoder hk q enc⟩ v ≤
      ∑ P_j ∈ empTypes V k, typewiseMetricErrProb W hk q enc v P_j := by
  classical
  rw [jsccCodewordErrProb_def]; simp_rw [typewiseMetricErrProb_def]; rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with hdec
  · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  · let v' := metricDecoder hk q enc y
    have hex : ∃ w ∈ typeClassFin hk (empType hk v'), w ≠ v ∧
        q (empType hk v) (enc v) y ≤ q (empType hk v') (enc w) y :=
      ⟨v', (mem_typeClassFin_iff hk _ v').2 rfl, hdec, le_metricDecoder hk q enc v y⟩
    have hle := Finset.single_le_sum
      (f := fun P_j ↦ @ite ℝ (∃ w ∈ typeClassFin hk P_j, w ≠ v ∧
          q (empType hk v) (enc v) y ≤ q P_j (enc w) y) (Classical.propDecidable _)
        (InformationTheory.dmcExtend n W (enc v) y).toReal 0)
      (fun _ _ ↦ by split_ifs <;> positivity) (empType_mem_empTypes hk v')
    rwa [ite_eq_left hex] at hle

/-- Independent random JSCC codebook ensemble drawing `c v` from `P_X (empType hk v)`. -/
def codebookEnsemble {V X : Type*} [Fintype V] {k n : ℕ} (hk : 0 < k)
    (P_X : PMF V → PMF (Fin n → X)) : PMF ((Fin k → V) → (Fin n → X)) :=
  PMF.pi (fun v : Fin k → V ↦ P_X (empType hk v))

/-- Definitional unfolding of `codebookEnsemble`. -/
theorem codebookEnsemble_def {V X : Type*} [Fintype V] {k n : ℕ} (hk : 0 < k)
    (P_X : PMF V → PMF (Fin n → X)) :
    codebookEnsemble hk P_X = PMF.pi (fun v : Fin k → V ↦ P_X (empType hk v)) := by rfl

/-- Pointwise evaluation of `codebookEnsemble hk P_X`. -/
@[simp, grind =]
theorem codebookEnsemble_apply {V X : Type*} [Fintype V] {k n : ℕ} (hk : 0 < k)
    (P_X : PMF V → PMF (Fin n → X)) (c : (Fin k → V) → (Fin n → X)) :
    codebookEnsemble hk P_X c = ∏ v : Fin k → V, P_X (empType hk v) (c v) := by
  rw [codebookEnsemble_def, PMF.pi_apply]

/-- Expected $(1/\rho)$-th moment of `typewiseMetricErrProb` under `codebookEnsemble hk P_X`. -/
def expectedTypewiseErrProbRpow {V X Y : Type*} [Fintype V] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X))
    (v : Fin k → V) (P_j : PMF V) (ρ : ℝ) : ℝ :=
  ∑' c : (Fin k → V) → (Fin n → X),
    (codebookEnsemble hk P_X c).toReal * (typewiseMetricErrProb W hk q c v P_j) ^ (1 / ρ)

/-- Definitional unfolding of `expectedTypewiseErrProbRpow`. -/
theorem expectedTypewiseErrProbRpow_def {V X Y : Type*} [Fintype V] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X))
    (v : Fin k → V) (P_j : PMF V) (ρ : ℝ) :
    expectedTypewiseErrProbRpow W hk q P_X v P_j ρ = ∑' c : (Fin k → V) → (Fin n → X),
      (codebookEnsemble hk P_X c).toReal * (typewiseMetricErrProb W hk q c v P_j) ^ (1 / ρ) := by
  rfl

/-- Finite-sum representation of `expectedTypewiseErrProbRpow` given `[DecidableEq V]`. -/
theorem expectedTypewiseErrProbRpow_eq_sum {V X Y : Type*} [Fintype V] [DecidableEq V]
    [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X))
    (v : Fin k → V) (P_j : PMF V) (ρ : ℝ) :
    expectedTypewiseErrProbRpow W hk q P_X v P_j ρ = ∑ c : (Fin k → V) → (Fin n → X),
      (codebookEnsemble hk P_X c).toReal * (typewiseMetricErrProb W hk q c v P_j) ^ (1 / ρ) := by
  rw [expectedTypewiseErrProbRpow_def, tsum_fintype]

/-- `expectedTypewiseErrProbRpow` is nonnegative. -/
theorem expectedTypewiseErrProbRpow_nonneg {V X Y : Type*} [Fintype V] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X))
    (v : Fin k → V) (P_j : PMF V) (ρ : ℝ) :
    0 ≤ expectedTypewiseErrProbRpow W hk q P_X v P_j ρ := by
  rw [expectedTypewiseErrProbRpow_def]
  exact tsum_nonneg fun c ↦ mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (typewiseMetricErrProb_nonneg W hk q c v P_j) _)

/-- Deterministic metric-ratio Bhattacharyya union bound for
$q(P, \mathbf{x}, \mathbf{y}) = W^n(\mathbf{y} \mid \mathbf{x}) w(P)$ and `1 ≤ ρ`. -/
theorem typewiseMetricErrProb_rpow_le_bhattacharyya
    {V X Y : Type*} [Fintype V] [Fintype Y] (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    {w : PMF V → ℝ} (hw : ∀ P, 0 < w P) (enc : (Fin k → V) → (Fin n → X))
    {P_i : PMF V} {v : Fin k → V} (hv : v ∈ typeClassFin hk P_i)
    (P_j : PMF V) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    (typewiseMetricErrProb W hk
        (fun P x y ↦ (InformationTheory.dmcExtend n W x y).toReal * w P) enc v P_j) ^ (1 / ρ) ≤
      (Real.sqrt (w P_j / w P_i)) ^ (1 / ρ) *
        ∑ v' ∈ (@Finset.erase (Fin k → V) (Classical.decEq _) (typeClassFin hk P_j) v),
          (InformationTheory.bhattacharyyaCoeff
            (InformationTheory.dmcExtend n W) (enc v) (enc v')) ^ (1 / ρ) := by
  classical
  have herase : (@Finset.erase (Fin k → V) (Classical.decEq _) (typeClassFin hk P_j) v) =
      (typeClassFin hk P_j).erase v := by ext w'; simp [@Finset.mem_erase _ (Classical.decEq _)]
  rw [herase]
  let q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ := fun P x y ↦ (dmcExtend n W x y).toReal * w P
  let T' : Finset (Fin k → V) := (typeClassFin hk P_j).erase v
  have hv_type : empType hk v = P_i := (mem_typeClassFin_iff hk P_i v).1 hv
  have hr_nn : 0 ≤ Real.sqrt (w P_j / w P_i) := Real.sqrt_nonneg _
  have h1 : typewiseMetricErrProb W hk q enc v P_j ≤ Real.sqrt (w P_j / w P_i) *
      ∑ v' ∈ T', bhattacharyyaCoeff (dmcExtend n W) (enc v) (enc v') := by
    rw [typewiseMetricErrProb_def]; simp_rw [bhattacharyyaCoeff_def]
    rw [sum_comm, mul_sum]; refine sum_le_sum fun y _ ↦ ?_
    rw [mul_sum]; split_ifs with hex
    · obtain ⟨v', hv'_mem, hv'_ne, hq_le⟩ := hex
      have hv'_T : v' ∈ T' := mem_erase.2 ⟨hv'_ne, hv'_mem⟩
      dsimp only [q] at hq_le; rw [hv_type] at hq_le
      set a := (dmcExtend n W (enc v) y).toReal; set b := (dmcExtend n W (enc v') y).toReal
      have ha_nn : 0 ≤ a := ENNReal.toReal_nonneg
      have ha_le : a ≤ b * (w P_j / w P_i) := by
        rw [← mul_div_assoc, le_div_iff₀ (hw P_i)]; exact hq_le
      have hsq : a ^ 2 ≤ (a * b) * (w P_j / w P_i) := by
        linarith [mul_le_mul_of_nonneg_left ha_le ha_nn]
      have hsqrt_le : a ≤ Real.sqrt (w P_j / w P_i) * Real.sqrt (a * b) := by
        calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha_nn).symm
          _ ≤ Real.sqrt ((a * b) * (w P_j / w P_i)) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt (w P_j / w P_i) * Real.sqrt (a * b) := by
              rw [Real.sqrt_mul (mul_nonneg ha_nn ENNReal.toReal_nonneg), mul_comm]
      exact hsqrt_le.trans (single_le_sum (f := fun w' ↦ Real.sqrt (w P_j / w P_i) *
          Real.sqrt (a * (dmcExtend n W (enc w') y).toReal))
        (fun _ _ ↦ mul_nonneg hr_nn (Real.sqrt_nonneg _)) hv'_T)
    · exact sum_nonneg fun _ _ ↦ mul_nonneg hr_nn (Real.sqrt_nonneg _)
  have hs_pos : 0 < 1 / ρ := by positivity
  have hs_le1 : 1 / ρ ≤ 1 := div_le_one_of_le₀ hρ (by positivity)
  have hsumZ_nn : 0 ≤ ∑ v' ∈ T', bhattacharyyaCoeff (dmcExtend n W) (enc v) (enc v') :=
    sum_nonneg fun v' _ ↦ bhattacharyyaCoeff_nonneg (dmcExtend n W) (enc v) (enc v')
  refine (Real.rpow_le_rpow (typewiseMetricErrProb_nonneg W hk q enc v P_j) h1 hs_pos.le).trans ?_
  rw [Real.mul_rpow hr_nn hsumZ_nn]
  exact mul_le_mul_of_nonneg_left
    (rpow_sum_le_sum_rpow T'
      (fun v' _ ↦ bhattacharyyaCoeff_nonneg (dmcExtend n W) (enc v) (enc v')) hs_pos hs_le1)
    (Real.rpow_nonneg hr_nn _)

/-- Ensemble expectation bound for `expectedTypewiseErrProbRpow` under metric
$q(P, \mathbf{x}, \mathbf{y}) = W^n(\mathbf{y} \mid \mathbf{x}) w(P)$ and `1 ≤ ρ`. -/
theorem expectedTypewiseErrProbRpow_le_bhattacharyya
    {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k) {w : PMF V → ℝ} (hw : ∀ P, 0 < w P)
    (P_X : PMF V → PMF (Fin n → X)) {P_i : PMF V} {v : Fin k → V} (hv : v ∈ typeClassFin hk P_i)
    (P_j : PMF V) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    expectedTypewiseErrProbRpow W hk
        (fun P x y ↦ (InformationTheory.dmcExtend n W x y).toReal * w P) P_X v P_j ρ ≤
      (Real.sqrt (w P_j / w P_i)) ^ (1 / ρ) * ((typeClassFin hk P_j).card : ℝ) *
        ∑ x : Fin n → X, ∑ x' : Fin n → X, (P_X P_i x).toReal * (P_X P_j x').toReal *
          (InformationTheory.bhattacharyyaCoeff (InformationTheory.dmcExtend n W) x x') ^
            (1 / ρ) := by
  classical
  let q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ := fun P x y ↦ (dmcExtend n W x y).toReal * w P
  let T' : Finset (Fin k → V) := (typeClassFin hk P_j).erase v
  have herase : (@Finset.erase (Fin k → V) (Classical.decEq _) (typeClassFin hk P_j) v) = T' := by
    ext w'; simp [T', @Finset.mem_erase _ (Classical.decEq _)]
  have hv_type : empType hk v = P_i := (mem_typeClassFin_iff hk P_i v).1 hv
  let pairZ : ℝ := ∑ x : Fin n → X, ∑ x' : Fin n → X, (P_X P_i x).toReal * (P_X P_j x').toReal *
    (bhattacharyyaCoeff (dmcExtend n W) x x') ^ (1 / ρ)
  have hpairZ_nn : 0 ≤ pairZ := sum_nonneg fun x _ ↦ sum_nonneg fun x' _ ↦ mul_nonneg
    (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Real.rpow_nonneg (bhattacharyyaCoeff_nonneg (dmcExtend n W) x x') _)
  have hpair_eval : ∀ v' ∈ T', (∑ c : (Fin k → V) → (Fin n → X),
      (codebookEnsemble hk P_X c).toReal *
        (bhattacharyyaCoeff (dmcExtend n W) (c v) (c v')) ^ (1 / ρ)) = pairZ := by
    intro v' hv'
    have hne : v' ≠ v := (mem_erase.1 hv').1
    have hv'_type : empType hk v' = P_j := (mem_typeClassFin_iff hk P_j v').1 (mem_erase.1 hv').2
    let S : Finset (Fin k → V) := {v, v'}
    have hvS : v ∈ S := mem_insert_self v {v'}
    have hv'S : v' ∈ S := mem_insert_of_mem (mem_singleton_self v')
    rw [codebookEnsemble_def]
    have hres := sum_pmf_pi_restrict (fun u : Fin k → V ↦ P_X (empType hk u)) S
      (fun g : ↥S → (Fin n → X) ↦
        (bhattacharyyaCoeff (dmcExtend n W) (g ⟨v, hvS⟩) (g ⟨v', hv'S⟩)) ^ (1 / ρ))
    dsimp only at hres; rw [hres]
    let eBool : Bool ≃ ↥S :=
      ⟨fun b ↦ if b then ⟨v', hv'S⟩ else ⟨v, hvS⟩, fun u ↦ decide (u.1 = v'),
        fun b ↦ by cases b <;> simp [hne.symm], fun ⟨u, hu⟩ ↦ by
          rcases mem_insert.1 hu with rfl | hu'
          · simp [hne.symm]
          · obtain rfl := mem_singleton.1 hu'; simp⟩
    let eqPair : (↥S → (Fin n → X)) ≃ (Fin n → X) × (Fin n → X) :=
      ⟨fun g ↦ (g ⟨v, hvS⟩, g ⟨v', hv'S⟩), fun p u ↦ if u.1 = v then p.1 else p.2,
        fun g ↦ by
          ext ⟨u, hu⟩; rcases mem_insert.1 hu with rfl | hu'
          · simp
          · obtain rfl := mem_singleton.1 hu'; simp [hne],
        fun ⟨x, x'⟩ ↦ by simp [hne]⟩
    rw [← eqPair.symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun x' _ ↦ ?_
    have hprod_S : (∏ u : ↥S, (P_X (empType hk u.1) (eqPair.symm (x, x') u)).toReal) =
        (P_X P_i x).toReal * (P_X P_j x').toReal := by
      rw [← eBool.prod_comp, Fintype.prod_bool]
      simp [eBool, eqPair, hne, hv_type, hv'_type, mul_comm]
    have hg1 : eqPair.symm (x, x') ⟨v, hvS⟩ = x := by simp [eqPair]
    have hg2 : eqPair.symm (x, x') ⟨v', hv'S⟩ = x' := by simp [eqPair, hne]
    rw [hprod_S, hg1, hg2]
  rw [expectedTypewiseErrProbRpow_eq_sum]
  calc (∑ c : (Fin k → V) → (Fin n → X),
          (codebookEnsemble hk P_X c).toReal * (typewiseMetricErrProb W hk q c v P_j) ^ (1 / ρ))
      ≤ ∑ c : (Fin k → V) → (Fin n → X), (codebookEnsemble hk P_X c).toReal *
          ((Real.sqrt (w P_j / w P_i)) ^ (1 / ρ) *
            ∑ v' ∈ T', (bhattacharyyaCoeff (dmcExtend n W) (c v) (c v')) ^ (1 / ρ)) := by
        refine sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hb := typewiseMetricErrProb_rpow_le_bhattacharyya W hk hw c hv P_j hρ
        rwa [herase] at hb
    _ = (Real.sqrt (w P_j / w P_i)) ^ (1 / ρ) * ∑ v' ∈ T', ∑ c : (Fin k → V) → (Fin n → X),
          (codebookEnsemble hk P_X c).toReal *
            (bhattacharyyaCoeff (dmcExtend n W) (c v) (c v')) ^ (1 / ρ) := by
        rw [mul_sum]; simp_rw [← mul_assoc, mul_comm _ ((Real.sqrt (w P_j / w P_i)) ^ (1 / ρ)),
          mul_assoc, mul_sum]; exact sum_comm
    _ = (Real.sqrt (w P_j / w P_i)) ^ (1 / ρ) * ((T'.card : ℝ) * pairZ) := by
        rw [sum_congr rfl hpair_eval, sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt (w P_j / w P_i)) ^ (1 / ρ) * ((typeClassFin hk P_j).card : ℝ) * pairZ := by
        rw [mul_assoc]
        have hcard_le : (T'.card : ℝ) ≤ ((typeClassFin hk P_j).card : ℝ) := by
          exact_mod_cast card_erase_le
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hpairZ_nn)
          (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

/-! ### Simultaneous Type-by-Type JSCC Expurgation -/

private lemma ite_congr_iff {P Q : Prop} {_ : Decidable P} {_ : Decidable Q} {a b : ℝ}
    (h : P ↔ Q) : (if P then a else b) = if Q then a else b := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (h.1 hP)]
  · rw [ite_eq_right hP, ite_eq_right (mt h.2 hP)]

private lemma sum_ite_gt_le_div {Ω : Type*} [Fintype Ω] (w f : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hf : ∀ ω, 0 ≤ f ω) (t : ℝ) (ht : 0 < t)
    [DecidablePred fun ω ↦ t < f ω] :
    (∑ ω : Ω, if t < f ω then w ω else 0) ≤ (∑ ω : Ω, w ω * f ω) / t := by
  rw [le_div_iff₀ ht, Finset.sum_mul]; refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h.le (hw ω)
  · rw [zero_mul]; exact mul_nonneg (hw ω) (hf ω)

private lemma rpow_three_add_le {x₁ x₂ x₃ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃)
    {s : ℝ} (hs : 0 < s) :
    (x₁ + x₂ + x₃) ^ s ≤ (if s ≤ 1 then 1 else (3 : ℝ) ^ s / 3) * (x₁ ^ s + x₂ ^ s + x₃ ^ s) := by
  let p : Fin 3 → ℝ := fun i ↦ if i = 0 then x₁ else if i = 1 then x₂ else x₃
  have hp_nn : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ p i := fun i _ ↦ by
    fin_cases i <;> simp [p, hx₁, hx₂, hx₃]
  split_ifs with hs1
  · rw [one_mul]
    simpa [Fin.sum_univ_three, p] using InformationTheory.rpow_sum_le_sum_rpow
      (Finset.univ : Finset (Fin 3)) hp_nn hs hs1
  · push Not at hs1
    have hconv := (convexOn_rpow hs1.le).map_sum_le
      (t := (Finset.univ : Finset (Fin 3))) (w := fun _ ↦ (1 / 3 : ℝ)) (p := p)
      (fun _ _ ↦ by norm_num) (by simp) (fun i hi ↦ Set.mem_Ici.2 (hp_nn i hi))
    simp only [Fin.sum_univ_three, p, smul_eq_mul] at hconv; norm_num at hconv
    rw [show (1 / 3 : ℝ) * x₁ + (1 / 3 : ℝ) * x₂ + (1 / 3 : ℝ) * x₃ = (x₁ + x₂ + x₃) / 3 by ring,
      Real.div_rpow (by linarith) (by norm_num)] at hconv
    have h3s : (0 : ℝ) < (3 : ℝ) ^ s := by positivity
    rw [div_le_iff₀ h3s] at hconv; linarith

private lemma rpow_three_moment_le {Ω : Type*} [Fintype Ω] (w f g₁ g₂ g₃ : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) (hf : ∀ ω, 0 ≤ f ω)
    (hg₁ : ∀ ω, 0 ≤ g₁ ω) (hg₂ : ∀ ω, 0 ≤ g₂ ω) (hg₃ : ∀ ω, 0 ≤ g₃ ω)
    (hfg : ∀ ω, f ω ≤ g₁ ω + g₂ ω + g₃ ω)
    {E ρ ρ₀ : ℝ} (hE : 0 ≤ E) (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ ρ₀) (hρ₀ : 1 ≤ ρ₀)
    (hb₁ : (∑ ω : Ω, w ω * (g₁ ω) ^ (1 / ρ)) ≤ E)
    (hb₂ : (∑ ω : Ω, w ω * (g₂ ω) ^ (1 / ρ)) ≤ E)
    (hb₃ : (∑ ω : Ω, w ω * (g₃ ω) ^ (1 / ρ)) ≤ E) :
    (∑ ω : Ω, w ω * (f ω) ^ (1 / ρ)) ^ ρ ≤ (3 : ℝ) ^ ρ₀ * E ^ ρ := by
  let s : ℝ := 1 / ρ
  have hs_pos : 0 < s := by positivity
  let c_s : ℝ := if s ≤ 1 then 1 else (3 : ℝ) ^ s / 3
  have hc_nn : 0 ≤ c_s := by dsimp [c_s]; split_ifs <;> positivity
  have hsum_nn : 0 ≤ ∑ ω : Ω, w ω * (f ω) ^ s :=
    Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hw ω) (Real.rpow_nonneg (hf ω) _)
  have hsum_le : (∑ ω : Ω, w ω * (f ω) ^ s) ≤ c_s * (3 * E) := by
    calc (∑ ω : Ω, w ω * (f ω) ^ s)
        ≤ ∑ ω : Ω, w ω * (c_s * ((g₁ ω) ^ s + (g₂ ω) ^ s + (g₃ ω) ^ s)) :=
          Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left
            ((Real.rpow_le_rpow (hf ω) (hfg ω) hs_pos.le).trans
              (rpow_three_add_le (hg₁ ω) (hg₂ ω) (hg₃ ω) hs_pos)) (hw ω)
      _ = c_s * ((∑ ω : Ω, w ω * (g₁ ω) ^ s) + (∑ ω : Ω, w ω * (g₂ ω) ^ s) +
            (∑ ω : Ω, w ω * (g₃ ω) ^ s)) := by
          simp_rw [← mul_assoc, mul_comm _ c_s, mul_assoc, mul_add, Finset.sum_add_distrib,
            ← Finset.mul_sum]
      _ ≤ c_s * (3 * E) := mul_le_mul_of_nonneg_left (by linarith) hc_nn
  refine (Real.rpow_le_rpow hsum_nn hsum_le hρ_pos.le).trans ?_
  dsimp only [c_s]; split_ifs with hs1
  · rw [one_mul, Real.mul_rpow (by norm_num) hE]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hρ_le) (Real.rpow_nonneg hE _)
  · rw [show ((3 : ℝ) ^ s / 3) * (3 * E) = (3 : ℝ) ^ s * E by ring,
      Real.mul_rpow (by positivity) hE, ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel hρ_pos.ne', Real.rpow_one]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le (x := (3 : ℝ)) (by norm_num) hρ₀)
      (Real.rpow_nonneg hE _)

private def dupEnsemble {V X : Type*} [Fintype V] {k n : ℕ} (hk : 0 < k)
    (P_X : PMF V → PMF (Fin n → X)) : PMF (((Fin k → V) × Bool) → (Fin n → X)) :=
  PMF.pi (fun u : (Fin k → V) × Bool ↦ P_X (empType hk u.1))

private def dupSubErr {V X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) {k n : ℕ}
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_i P_j : PMF V)
    (A : Finset ((Fin k → V) × Bool)) (u₀ : (Fin k → V) × Bool)
    (c : ((Fin k → V) × Bool) → (Fin n → X)) : ℝ :=
  ∑ y : Fin n → Y, @ite ℝ (∃ u' ∈ A, q P_i (c u₀) y ≤ q P_j (c u') y)
    (Classical.propDecidable _) (InformationTheory.dmcExtend n W (c u₀) y).toReal 0

private lemma dupSubErr_nonneg {V X Y : Type*} [Fintype Y] (W : DiscreteChannel X Y) {k n : ℕ}
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_i P_j : PMF V)
    (A : Finset ((Fin k → V) × Bool)) (u₀ : (Fin k → V) × Bool)
    (c : ((Fin k → V) × Bool) → (Fin n → X)) : 0 ≤ dupSubErr W q P_i P_j A u₀ c :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private lemma dupSubErr_expectation_le {V X Y : Type*} [Fintype V] [DecidableEq V] [Fintype X]
    [Fintype Y] (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X))
    {P_i P_j : PMF V} {v : Fin k → V} (hv : v ∈ typeClassFin hk P_i)
    {u₀ : (Fin k → V) × Bool} (hu₀_type : empType hk u₀.1 = P_i)
    {A : Finset ((Fin k → V) × Bool)} (hu₀A : u₀ ∉ A)
    (hA_type : ∀ u' ∈ A, u'.1 ∈ typeClassFin hk P_j)
    (hA_card : A.card ≤ ((typeClassFin hk P_j).erase v).card) {ρ : ℝ} (hρ : 0 < ρ) :
    (∑ c' : ((Fin k → V) × Bool) → (Fin n → X),
        (dupEnsemble hk P_X c').toReal * (dupSubErr W q P_i P_j A u₀ c') ^ (1 / ρ)) ≤
      expectedTypewiseErrProbRpow W hk q P_X v P_j ρ := by
  classical
  have hv_type : empType hk v = P_i := (mem_typeClassFin_iff hk P_i v).1 hv
  obtain ⟨B, hB_sub, hB_card⟩ := Finset.exists_subset_card_eq hA_card
  have hvB : v ∉ B := fun hv_in ↦ (Finset.mem_erase.1 (hB_sub hv_in)).1 rfl
  have hB_type : ∀ w ∈ B, empType hk w = P_j := fun w hw ↦
    (mem_typeClassFin_iff hk P_j w).1 (Finset.mem_erase.1 (hB_sub hw)).2
  let eAB : ↥A ≃ ↥B := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hB_card])
  let S_dom : Finset ((Fin k → V) × Bool) := insert u₀ A
  let S_cod : Finset (Fin k → V) := insert v B
  have hu₀_dom : u₀ ∈ S_dom := Finset.mem_insert_self u₀ A
  have hv_cod : v ∈ S_cod := Finset.mem_insert_self v B
  let α_bij : ↥S_dom ≃ ↥S_cod :=
    { toFun := fun u ↦ if h : u.1 = u₀ then ⟨v, hv_cod⟩
        else ⟨(eAB ⟨u.1, (Finset.mem_insert.1 u.2).resolve_left h⟩).1,
          Finset.mem_insert_of_mem (eAB ⟨u.1, (Finset.mem_insert.1 u.2).resolve_left h⟩).2⟩
      invFun := fun w ↦ if h : w.1 = v then ⟨u₀, hu₀_dom⟩
        else ⟨(eAB.symm ⟨w.1, (Finset.mem_insert.1 w.2).resolve_left h⟩).1,
          Finset.mem_insert_of_mem (eAB.symm ⟨w.1, (Finset.mem_insert.1 w.2).resolve_left h⟩).2⟩
      left_inv := fun ⟨u, hu⟩ ↦ by
        rcases Finset.mem_insert.1 hu with rfl | huA
        · simp
        · simp [show u ≠ u₀ from fun h ↦ hu₀A (h ▸ huA),
            show (eAB ⟨u, huA⟩).1 ≠ v from fun h ↦ hvB (h ▸ (eAB ⟨u, huA⟩).2)]
      right_inv := fun ⟨w, hw⟩ ↦ by
        rcases Finset.mem_insert.1 hw with rfl | hwB
        · simp
        · simp [show w ≠ v from fun h ↦ hvB (h ▸ hwB),
            show (eAB.symm ⟨w, hwB⟩).1 ≠ u₀ from fun h ↦ hu₀A (h ▸ (eAB.symm ⟨w, hwB⟩).2)] }
  have hα_type : ∀ u : ↥S_dom, empType hk u.1.1 = empType hk (α_bij u).1 := by
    rintro ⟨u, hu⟩; rcases Finset.mem_insert.1 hu with rfl | huA
    · simp [α_bij, hu₀_type, hv_type]
    · have hne : u ≠ u₀ := fun h ↦ hu₀A (h ▸ huA)
      have hval : (α_bij ⟨u, hu⟩).1 = (eAB ⟨u, huA⟩).1 := by simp [α_bij, hne]
      rw [hval, (mem_typeClassFin_iff hk P_j u.1).1 (hA_type u huA), hB_type _ (eAB ⟨u, huA⟩).2]
  let F_dom : (↥S_dom → (Fin n → X)) → ℝ := fun g ↦
    (∑ y : Fin n → Y, @ite ℝ (∃ u' : ↥A, q P_i (g ⟨u₀, hu₀_dom⟩) y ≤
        q P_j (g ⟨u'.1, Finset.mem_insert_of_mem u'.2⟩) y) (Classical.propDecidable _)
      (InformationTheory.dmcExtend n W (g ⟨u₀, hu₀_dom⟩) y).toReal 0) ^ (1 / ρ)
  let F_cod : (↥S_cod → (Fin n → X)) → ℝ := fun h ↦
    (∑ y : Fin n → Y, @ite ℝ (∃ w' : ↥B, q P_i (h ⟨v, hv_cod⟩) y ≤
        q P_j (h ⟨w'.1, Finset.mem_insert_of_mem w'.2⟩) y) (Classical.propDecidable _)
      (InformationTheory.dmcExtend n W (h ⟨v, hv_cod⟩) y).toReal 0) ^ (1 / ρ)
  have hlhs_eq : (∑ c' : ((Fin k → V) × Bool) → (Fin n → X),
        (dupEnsemble hk P_X c').toReal * (dupSubErr W q P_i P_j A u₀ c') ^ (1 / ρ)) =
      ∑ g : ↥S_dom → (Fin n → X),
        (∏ u : ↥S_dom, (P_X (empType hk u.1.1) (g u)).toReal) * F_dom g := by
    have hcongr : ∀ c' : ((Fin k → V) × Bool) → (Fin n → X),
        (dupSubErr W q P_i P_j A u₀ c') ^ (1 / ρ) = F_dom (fun u : ↥S_dom ↦ c' u.1) := fun c' ↦ by
      dsimp only [dupSubErr, F_dom]; congr 2; ext y
      exact ite_congr_iff ⟨fun ⟨u', hu', hq⟩ ↦ ⟨⟨u', hu'⟩, hq⟩, fun ⟨u', hq⟩ ↦ ⟨u'.1, u'.2, hq⟩⟩
    simp_rw [hcongr]
    exact sum_pmf_pi_restrict (fun u : (Fin k → V) × Bool ↦ P_X (empType hk u.1)) S_dom F_dom
  let eFun : (↥S_cod → (Fin n → X)) ≃ (↥S_dom → (Fin n → X)) :=
    Equiv.arrowCongr α_bij.symm (Equiv.refl (Fin n → X))
  have hbij_eq : (∑ g : ↥S_dom → (Fin n → X),
        (∏ u : ↥S_dom, (P_X (empType hk u.1.1) (g u)).toReal) * F_dom g) =
      ∑ h : ↥S_cod → (Fin n → X),
        (∏ w : ↥S_cod, (P_X (empType hk w.1) (h w)).toReal) * F_cod h := by
    rw [← eFun.sum_comp]; refine Finset.sum_congr rfl fun h _ ↦ ?_
    have hprod_eq : (∏ u : ↥S_dom, (P_X (empType hk u.1.1) (eFun h u)).toReal) =
        ∏ w : ↥S_cod, (P_X (empType hk w.1) (h w)).toReal := by
      simp_rw [hα_type]
      rw [← α_bij.prod_comp (fun w : ↥S_cod ↦ (P_X (empType hk w.1) (h w)).toReal)]
      exact Finset.prod_congr rfl fun u _ ↦ by simp [eFun]
    have hF_eq : F_dom (eFun h) = F_cod h := by
      dsimp only [F_dom, F_cod]
      have hu₀_val : eFun h ⟨u₀, hu₀_dom⟩ = h ⟨v, hv_cod⟩ := by simp [eFun, α_bij]
      rw [hu₀_val]; congr 2; ext y
      refine ite_congr_iff ⟨fun ⟨u', hq⟩ ↦ ⟨eAB u', ?_⟩, fun ⟨w', hq⟩ ↦ ⟨eAB.symm w', ?_⟩⟩
      · have hne : u'.1 ≠ u₀ := fun hh ↦ hu₀A (hh ▸ u'.2)
        have hev : eFun h ⟨u'.1, Finset.mem_insert_of_mem u'.2⟩ =
            h ⟨(eAB u').1, Finset.mem_insert_of_mem (eAB u').2⟩ := by simp [eFun, α_bij, hne]
        rwa [hev] at hq
      · have hne : (eAB.symm w').1 ≠ u₀ := fun hh ↦ hu₀A (hh ▸ (eAB.symm w').2)
        have hev : eFun h ⟨(eAB.symm w').1, Finset.mem_insert_of_mem (eAB.symm w').2⟩ =
            h ⟨w'.1, Finset.mem_insert_of_mem w'.2⟩ := by simp [eFun, α_bij, hne]
        rwa [hev]
    rw [hprod_eq, hF_eq]
  have hrhs_eq : (∑ h : ↥S_cod → (Fin n → X),
        (∏ w : ↥S_cod, (P_X (empType hk w.1) (h w)).toReal) * F_cod h) =
      ∑ c : (Fin k → V) → (Fin n → X),
        (codebookEnsemble hk P_X c).toReal * F_cod (fun w : ↥S_cod ↦ c w.1) := by
    rw [codebookEnsemble_def]
    exact (sum_pmf_pi_restrict (fun w : Fin k → V ↦ P_X (empType hk w)) S_cod F_cod).symm
  rw [hlhs_eq, hbij_eq, hrhs_eq, expectedTypewiseErrProbRpow_eq_sum]
  refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity) ?_
    (by positivity)
  rw [typewiseMetricErrProb_def]; refine Finset.sum_le_sum fun y _ ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨w', hq⟩ := h1; have hw'_er := Finset.mem_erase.1 (hB_sub w'.2)
    exact False.elim (h2 ⟨w'.1, hw'_er.2, hw'_er.1, by rwa [hv_type]⟩)
  · exact ENNReal.toReal_nonneg
  · exact le_rfl

private def dupErr {V X Y : Type*} [Fintype V] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k) (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ)
    (c : ((Fin k → V) × Bool) → (Fin n → X)) (u : (Fin k → V) × Bool) (P_j : PMF V) : ℝ :=
  ∑ y : Fin n → Y,
    @ite ℝ (∃ u' : (Fin k → V) × Bool, u'.1 ∈ typeClassFin hk P_j ∧ u' ≠ u ∧
        q (empType hk u.1) (c u) y ≤ q P_j (c u') y)
      (Classical.propDecidable _) (InformationTheory.dmcExtend n W (c u) y).toReal 0

private lemma dupErr_nonneg {V X Y : Type*} [Fintype V] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k) (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ)
    (c : ((Fin k → V) × Bool) → (Fin n → X)) (u : (Fin k → V) × Bool) (P_j : PMF V) :
    0 ≤ dupErr W hk q c u P_j := Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

private def dupMoment {V X Y : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X))
    (u : (Fin k → V) × Bool) (P_j : PMF V) (ρ : ℝ) : ℝ :=
  ∑ c' : ((Fin k → V) × Bool) → (Fin n → X),
    (dupEnsemble hk P_X c').toReal * (dupErr W hk q c' u P_j) ^ (1 / ρ)

private lemma dupMoment_nonneg {V X Y : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X))
    (u : (Fin k → V) × Bool) (P_j : PMF V) (ρ : ℝ) : 0 ≤ dupMoment W hk q P_X u P_j ρ :=
  Finset.sum_nonneg fun c' _ ↦ mul_nonneg ENNReal.toReal_nonneg
    (Real.rpow_nonneg (dupErr_nonneg W hk q c' u P_j) _)

private def dupGood {V X Y : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X)) (ρ₀ : ℝ)
    (c : ((Fin k → V) × Bool) → (Fin n → X)) (u : (Fin k → V) × Bool) : Prop :=
  ∀ P_j ∈ empTypes V k, (dupErr W hk q c u P_j) ^ (1 / ρ₀) ≤
    4 * ((empTypes V k).card : ℝ) ^ 2 * dupMoment W hk q P_X u P_j ρ₀

private lemma dupGood_iff {V X Y : Type*} [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X)) (ρ₀ : ℝ)
    (c : ((Fin k → V) × Bool) → (Fin n → X)) (u : (Fin k → V) × Bool) :
    dupGood W hk q P_X ρ₀ c u ↔ ∀ P_j ∈ empTypes V k,
      (dupErr W hk q c u P_j) ^ (1 / ρ₀) ≤
        4 * ((empTypes V k).card : ℝ) ^ 2 * dupMoment W hk q P_X u P_j ρ₀ := Iff.rfl

private lemma exists_good_dup_codebook {V X Y : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    [Fintype X] [Fintype Y] (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X)) (ρ₀ : ℝ) :
    ∃ (c₀ : ((Fin k → V) × Bool) → (Fin n → X)) (σ : (Fin k → V) → (Fin k → V) × Bool),
      c₀ ∈ (dupEnsemble hk P_X).support ∧ Function.Injective σ ∧
      (∀ v, empType hk (σ v).1 = empType hk v) ∧ (∀ v, dupGood W hk q P_X ρ₀ c₀ (σ v)) := by
  classical
  let ι := (Fin k → V) × Bool
  let Ω := ι → (Fin n → X)
  let μ : PMF Ω := dupEnsemble hk P_X
  let N : ℕ := (empTypes V k).card
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (empTypes_nonempty hk).card_pos
  have hprob_pair : ∀ (u : ι) (P_j : PMF V),
      (∑ c : Ω, if 4 * (N : ℝ) ^ 2 * dupMoment W hk q P_X u P_j ρ₀ <
          (dupErr W hk q c u P_j) ^ (1 / ρ₀) then (μ c).toReal else 0) ≤
        1 / (4 * (N : ℝ) ^ 2) := by
    intro u P_j; rcases (dupMoment_nonneg W hk q P_X u P_j ρ₀).eq_or_lt with hE0 | hE_pos
    · have hzero : (∑ c : Ω, if 4 * (N : ℝ) ^ 2 * dupMoment W hk q P_X u P_j ρ₀ <
          (dupErr W hk q c u P_j) ^ (1 / ρ₀) then (μ c).toReal else 0) = 0 := by
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        split_ifs with hlt
        · by_contra hμ0
          have hμ_pos : 0 < (μ c).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hμ0)
          have hle_sum : (μ c).toReal * (dupErr W hk q c u P_j) ^ (1 / ρ₀) ≤
              dupMoment W hk q P_X u P_j ρ₀ := Finset.single_le_sum
            (f := fun c' : Ω ↦ (μ c').toReal * (dupErr W hk q c' u P_j) ^ (1 / ρ₀))
            (fun c' _ ↦ mul_nonneg ENNReal.toReal_nonneg
              (Real.rpow_nonneg (dupErr_nonneg W hk q c' u P_j) _)) (Finset.mem_univ c)
          rw [← hE0] at hle_sum hlt; linarith [nonpos_of_mul_nonpos_right hle_sum hμ_pos]
        · rfl
      rw [hzero]; positivity
    · refine (sum_ite_gt_le_div (fun c : Ω ↦ (μ c).toReal)
        (fun c : Ω ↦ (dupErr W hk q c u P_j) ^ (1 / ρ₀)) (fun _ ↦ ENNReal.toReal_nonneg)
        (fun c ↦ Real.rpow_nonneg (dupErr_nonneg W hk q c u P_j) _)
        (4 * (N : ℝ) ^ 2 * dupMoment W hk q P_X u P_j ρ₀) (by positivity)).trans_eq ?_
      change dupMoment W hk q P_X u P_j ρ₀ /
        (4 * (N : ℝ) ^ 2 * dupMoment W hk q P_X u P_j ρ₀) = 1 / (4 * (N : ℝ) ^ 2); field_simp
  have hprob_not_good : ∀ u : ι,
      (∑ c : Ω, if dupGood W hk q P_X ρ₀ c u then 0 else (μ c).toReal) ≤ 1 / (4 * (N : ℝ)) := by
    intro u
    calc (∑ c : Ω, if dupGood W hk q P_X ρ₀ c u then 0 else (μ c).toReal)
        ≤ ∑ c : Ω, ∑ P_j ∈ empTypes V k, if 4 * (N : ℝ) ^ 2 * dupMoment W hk q P_X u P_j ρ₀ <
            (dupErr W hk q c u P_j) ^ (1 / ρ₀) then (μ c).toReal else 0 := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          split_ifs with hg
          · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
          · rw [dupGood_iff] at hg; push Not at hg; obtain ⟨P_j, hPj, hlt⟩ := hg
            have hle := Finset.single_le_sum
              (f := fun P ↦ if 4 * (N : ℝ) ^ 2 * dupMoment W hk q P_X u P ρ₀ <
                (dupErr W hk q c u P) ^ (1 / ρ₀) then (μ c).toReal else 0)
              (fun _ _ ↦ by split_ifs <;> positivity) hPj
            rwa [ite_eq_left hlt] at hle
      _ = ∑ P_j ∈ empTypes V k, ∑ c : Ω, if 4 * (N : ℝ) ^ 2 * dupMoment W hk q P_X u P_j ρ₀ <
            (dupErr W hk q c u P_j) ^ (1 / ρ₀) then (μ c).toReal else 0 := Finset.sum_comm
      _ ≤ ∑ _P_j ∈ empTypes V k, (1 / (4 * (N : ℝ) ^ 2)) :=
          Finset.sum_le_sum fun P_j _ ↦ hprob_pair u P_j
      _ = 1 / (4 * (N : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          change (N : ℝ) * (1 / (4 * (N : ℝ) ^ 2)) = 1 / (4 * (N : ℝ)); field_simp
  let S_dup : PMF V → Finset ι := fun P_i ↦ typeClassFin hk P_i ×ˢ Finset.univ
  let badCount : Ω → PMF V → ℝ := fun c P_i ↦
    ∑ u ∈ S_dup P_i, if dupGood W hk q P_X ρ₀ c u then (0 : ℝ) else 1
  have hbadCount_nn : ∀ c P_i, 0 ≤ badCount c P_i := fun c P_i ↦
    Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hprob_bad_type : ∀ P_i ∈ empTypes V k,
      (∑ c : Ω, if ((typeClassFin hk P_i).card : ℝ) < badCount c P_i then (μ c).toReal else 0) ≤
        1 / (2 * (N : ℝ)) := by
    intro P_i hPi; let M_i : ℕ := (typeClassFin hk P_i).card
    have hM_pos : (0 : ℝ) < (M_i : ℝ) :=
      Nat.cast_pos.2 (((typeClassFin_nonempty_iff hk P_i).2 hPi).card_pos)
    have hcard_S : ((S_dup P_i).card : ℝ) = 2 * (M_i : ℝ) := by
      have hc : (S_dup P_i).card = M_i * 2 := by
        dsimp only [S_dup, M_i]; rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
      rw [hc, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    have hexp_bad : (∑ c : Ω, (μ c).toReal * badCount c P_i) ≤ (M_i : ℝ) / (2 * (N : ℝ)) := by
      dsimp only [badCount]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      calc (∑ u ∈ S_dup P_i, ∑ c : Ω,
              (μ c).toReal * if dupGood W hk q P_X ρ₀ c u then (0 : ℝ) else 1)
          = ∑ u ∈ S_dup P_i, ∑ c : Ω, if dupGood W hk q P_X ρ₀ c u then 0 else (μ c).toReal :=
            Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> ring
        _ ≤ ∑ _u ∈ S_dup P_i, (1 / (4 * (N : ℝ))) := Finset.sum_le_sum fun u _ ↦ hprob_not_good u
        _ = (M_i : ℝ) / (2 * (N : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_S]; field_simp; ring
    refine ((sum_ite_gt_le_div (fun c : Ω ↦ (μ c).toReal) (fun c ↦ badCount c P_i)
      (fun _ ↦ ENNReal.toReal_nonneg) (fun c ↦ hbadCount_nn c P_i) (M_i : ℝ) hM_pos).trans
      (div_le_div_of_nonneg_right hexp_bad hM_pos.le)).trans_eq ?_
    field_simp
  have hprob_any_bad : (∑ c : Ω,
      if (∃ P_i ∈ empTypes V k, ((typeClassFin hk P_i).card : ℝ) < badCount c P_i)
        then (μ c).toReal else 0) ≤ 1 / 2 := by
    calc _ ≤ ∑ c : Ω, ∑ P_i ∈ empTypes V k,
            if ((typeClassFin hk P_i).card : ℝ) < badCount c P_i then (μ c).toReal else 0 := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          split_ifs with hex
          · obtain ⟨P_i, hPi, hbad⟩ := hex
            have hle := Finset.single_le_sum
              (f := fun P ↦ if ((typeClassFin hk P).card : ℝ) < badCount c P
                then (μ c).toReal else 0) (fun _ _ ↦ by split_ifs <;> positivity) hPi
            rwa [ite_eq_left hbad] at hle
          · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
      _ = ∑ P_i ∈ empTypes V k, ∑ c : Ω,
            if ((typeClassFin hk P_i).card : ℝ) < badCount c P_i then (μ c).toReal else 0 :=
          sum_comm
      _ ≤ ∑ _P_i ∈ empTypes V k, (1 / (2 * (N : ℝ))) := sum_le_sum fun P_i hPi ↦
          hprob_bad_type P_i hPi
      _ = 1 / 2 := by
          rw [sum_const, nsmul_eq_mul]; change (N : ℝ) * (1 / (2 * (N : ℝ))) = 1 / 2; field_simp
  have hexists_c₀ : ∃ c₀ : Ω, c₀ ∈ μ.support ∧
      ∀ P_i ∈ empTypes V k, badCount c₀ P_i ≤ ((typeClassFin hk P_i).card : ℝ) := by
    by_contra hnone; push Not at hnone
    have hall_bad : (∑ c : Ω, (μ c).toReal) ≤
        ∑ c : Ω, if (∃ P_i ∈ empTypes V k, ((typeClassFin hk P_i).card : ℝ) < badCount c P_i)
          then (μ c).toReal else 0 := by
      refine sum_le_sum fun c _ ↦ ?_; by_cases hsupp : c ∈ μ.support
      · obtain ⟨P_i, hPi, hlt⟩ := hnone c hsupp; rw [ite_eq_left ⟨P_i, hPi, hlt⟩]
      · simp [not_not.1 ((μ.mem_support_iff c).not.1 hsupp)]
    have h1 := μ.sum_toReal_eq_one ▸ hall_bad.trans hprob_any_bad; norm_num at h1
  obtain ⟨c₀, hc₀_supp, hc₀_good⟩ := hexists_c₀
  let S_good : PMF V → Finset ι :=
    fun P_i ↦ (S_dup P_i).filter (fun u ↦ dupGood W hk q P_X ρ₀ c₀ u)
  have hcard_good : ∀ P_i ∈ empTypes V k, (typeClassFin hk P_i).card ≤ (S_good P_i).card := by
    intro P_i hPi
    have hsum_split : ((S_good P_i).card : ℝ) + badCount c₀ P_i = ((S_dup P_i).card : ℝ) := by
      dsimp only [S_good, badCount]
      rw [card_filter, Nat.cast_sum, ← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum]
      exact sum_congr rfl fun u _ ↦ by split_ifs <;> norm_num
    have hScard : ((S_dup P_i).card : ℝ) = 2 * ((typeClassFin hk P_i).card : ℝ) := by
      have hc : (S_dup P_i).card = (typeClassFin hk P_i).card * 2 := by
        dsimp only [S_dup]; rw [card_product, card_univ, Fintype.card_bool]
      rw [hc, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    have hreal : ((typeClassFin hk P_i).card : ℝ) ≤ ((S_good P_i).card : ℝ) := by
      linarith [hc₀_good P_i hPi]
    exact_mod_cast hreal
  let H_sub : ∀ P_i ∈ empTypes V k, Finset ι :=
    fun P_i hPi ↦ (exists_subset_card_eq (hcard_good P_i hPi)).choose
  have hH_spec : ∀ (P_i : PMF V) (hPi : P_i ∈ empTypes V k),
      H_sub P_i hPi ⊆ S_good P_i ∧ (H_sub P_i hPi).card = (typeClassFin hk P_i).card :=
    fun P_i hPi ↦ (exists_subset_card_eq (hcard_good P_i hPi)).choose_spec
  let eType : ∀ (P_i : PMF V) (hPi : P_i ∈ empTypes V k),
      ↥(typeClassFin hk P_i) ≃ ↥(H_sub P_i hPi) := fun P_i hPi ↦
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, (hH_spec P_i hPi).2])
  let σAux : ∀ (P : PMF V) (_ : P ∈ empTypes V k) (v : Fin k → V), empType hk v = P → ι :=
    fun P hP v hv ↦ (eType P hP ⟨v, (mem_typeClassFin_iff hk P v).2 hv⟩).1
  let σ : (Fin k → V) → ι := fun v ↦ σAux (empType hk v) (empType_mem_empTypes hk v) v rfl
  have hσ_mem : ∀ v : Fin k → V, σ v ∈ S_good (empType hk v) := fun v ↦
    (hH_spec (empType hk v) (empType_mem_empTypes hk v)).1
      (eType (empType hk v) (empType_mem_empTypes hk v)
        ⟨v, (mem_typeClassFin_iff hk (empType hk v) v).2 rfl⟩).2
  have hσ_type : ∀ v : Fin k → V, empType hk (σ v).1 = empType hk v := fun v ↦
    (mem_typeClassFin_iff hk (empType hk v) (σ v).1).1
      (mem_product.1 (mem_filter.1 (hσ_mem v)).1).1
  have hσAux_inj : ∀ {v₁ v₂ : Fin k → V} (P₁ P₂ : PMF V) (h1 : P₁ ∈ empTypes V k)
      (h2 : P₂ ∈ empTypes V k) (hv₁ : empType hk v₁ = P₁) (hv₂ : empType hk v₂ = P₂),
      P₁ = P₂ → σAux P₁ h1 v₁ hv₁ = σAux P₂ h2 v₂ hv₂ → v₁ = v₂ := by
    rintro v₁ v₂ P _ h1 h2 hv₁ hv₂ rfl heq; cases Subsingleton.elim h1 h2
    exact congrArg Subtype.val ((eType P h1).injective (Subtype.ext heq))
  refine ⟨c₀, σ, hc₀_supp, fun v₁ v₂ h12 ↦
    hσAux_inj _ _ (empType_mem_empTypes hk v₁) (empType_mem_empTypes hk v₂) rfl rfl ?_ h12,
    hσ_type, fun v ↦ (mem_filter.1 (hσ_mem v)).2⟩
  rw [← hσ_type v₁, h12, hσ_type v₂]

private lemma dupErr_split_sets {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (hk : 0 < k)
    {P_i P_j : PMF V} {v : Fin k → V} (hv : v ∈ typeClassFin hk P_i)
    {u₀ : (Fin k → V) × Bool} (hu₀_type : empType hk u₀.1 = P_i)
    (hsing : ¬ (P_j = P_i ∧ (typeClassFin hk P_i).card ≤ 1)) :
    ∃ A₁ A₂ A₃ : Finset ((Fin k → V) × Bool),
      (∀ u' : (Fin k → V) × Bool, u'.1 ∈ typeClassFin hk P_j ∧ u' ≠ u₀ →
        u' ∈ A₁ ∨ u' ∈ A₂ ∨ u' ∈ A₃) ∧
      (u₀ ∉ A₁ ∧ (∀ u' ∈ A₁, u'.1 ∈ typeClassFin hk P_j) ∧
        A₁.card ≤ ((typeClassFin hk P_j).erase v).card) ∧
      (u₀ ∉ A₂ ∧ (∀ u' ∈ A₂, u'.1 ∈ typeClassFin hk P_j) ∧
        A₂.card ≤ ((typeClassFin hk P_j).erase v).card) ∧
      (u₀ ∉ A₃ ∧ (∀ u' ∈ A₃, u'.1 ∈ typeClassFin hk P_j) ∧
        A₃.card ≤ ((typeClassFin hk P_j).erase v).card) := by
  rcases u₀ with ⟨v₀, b₀⟩; dsimp only at hu₀_type
  have hv_type : empType hk v = P_i := (mem_typeClassFin_iff hk P_i v).1 hv
  by_cases hji : P_j = P_i
  · subst hji
    have hcard2 : 2 ≤ (typeClassFin hk P_j).card := by by_contra hlt; exact hsing ⟨rfl, by omega⟩
    have hv₀_mem : v₀ ∈ typeClassFin hk P_j := (mem_typeClassFin_iff hk P_j v₀).2 hu₀_type
    have herase_eq : ((typeClassFin hk P_j).erase v₀).card =
        ((typeClassFin hk P_j).erase v).card := by
      rw [card_erase_of_mem hv₀_mem, card_erase_of_mem hv]
    have h1_le : 1 ≤ ((typeClassFin hk P_j).erase v).card := by rw [card_erase_of_mem hv]; omega
    refine ⟨((typeClassFin hk P_j).erase v₀) ×ˢ {b₀},
      ((typeClassFin hk P_j).erase v₀) ×ˢ {!b₀}, {(v₀, !b₀)}, ?_, ?_, ?_, ?_⟩
    · rintro ⟨w, b⟩ ⟨hw_mem, hne_u₀⟩; by_cases hw_eq : w = v₀
      · subst hw_eq; have hb_eq : b = !b₀ := by cases b <;> cases b₀ <;> simp at hne_u₀ ⊢
        right; right; exact mem_singleton.2 (Prod.ext rfl hb_eq)
      · by_cases hb_eq : b = b₀
        · left; exact mem_product.2 ⟨mem_erase.2 ⟨hw_eq, hw_mem⟩, mem_singleton.2 hb_eq⟩
        · have hb_not : b = !b₀ := by cases b <;> cases b₀ <;> simp at hb_eq ⊢
          right; left; exact mem_product.2 ⟨mem_erase.2 ⟨hw_eq, hw_mem⟩, mem_singleton.2 hb_not⟩
    · refine ⟨fun h ↦ (mem_erase.1 (mem_product.1 h).1).1 rfl,
        fun u' hu' ↦ (mem_erase.1 (mem_product.1 hu').1).2, ?_⟩
      rw [card_product, Finset.card_singleton, mul_one, herase_eq]
    · refine ⟨fun h ↦ (mem_erase.1 (mem_product.1 h).1).1 rfl,
        fun u' hu' ↦ (mem_erase.1 (mem_product.1 hu').1).2, ?_⟩
      rw [card_product, Finset.card_singleton, mul_one, herase_eq]
    · refine ⟨fun h ↦ by have he := Prod.mk.inj (mem_singleton.1 h); cases b₀ <;> simp at he,
        fun u' hu' ↦ by obtain rfl := mem_singleton.1 hu'; exact hv₀_mem,
        by rw [Finset.card_singleton]; exact h1_le⟩
  · have hv_not_j : v ∉ typeClassFin hk P_j := fun h ↦
      hji (((mem_typeClassFin_iff hk P_j v).1 h).symm.trans hv_type)
    have hv₀_not_j : v₀ ∉ typeClassFin hk P_j := fun h ↦
      hji (((mem_typeClassFin_iff hk P_j v₀).1 h).symm.trans hu₀_type)
    have herase_j : ((typeClassFin hk P_j).erase v).card = (typeClassFin hk P_j).card := by
      rw [erase_eq_of_notMem hv_not_j]
    refine ⟨typeClassFin hk P_j ×ˢ {false}, typeClassFin hk P_j ×ˢ {true}, ∅, ?_, ?_, ?_, ?_⟩
    · rintro ⟨w, b⟩ ⟨hw_mem, _⟩; cases b
      · left; exact mem_product.2 ⟨hw_mem, mem_singleton_self _⟩
      · right; left; exact mem_product.2 ⟨hw_mem, mem_singleton_self _⟩
    · refine ⟨fun h ↦ hv₀_not_j (mem_product.1 h).1, fun u' hu' ↦ (mem_product.1 hu').1, ?_⟩
      rw [card_product, Finset.card_singleton, mul_one, herase_j]
    · refine ⟨fun h ↦ hv₀_not_j (mem_product.1 h).1, fun u' hu' ↦ (mem_product.1 hu').1, ?_⟩
      rw [card_product, Finset.card_singleton, mul_one, herase_j]
    · exact ⟨notMem_empty _, fun _ h ↦ False.elim (notMem_empty _ h), by simp⟩

/-- Finite-blocklength JSCC simultaneous type-by-type expurgation lemma
(Lemma `lem-expurgation-jscc`, Eq. `eq-lem-exp`). -/
theorem lem_expurgation_jscc_nonasymp
    {V X Y : Type*} [Fintype V] [Nonempty V] [Finite X] [Fintype Y]
    (W : DiscreteChannel X Y) {k n : ℕ} (hk : 0 < k)
    (q : PMF V → (Fin n → X) → (Fin n → Y) → ℝ) (P_X : PMF V → PMF (Fin n → X))
    {ρ₀ : ℝ} (hρ₀ : 1 ≤ ρ₀) :
    ∃ C : JSCCCode V X Y k n,
      (∀ v : Fin k → V, C.encoder v ∈ (P_X (empType hk v)).support) ∧
      ∀ P_i ∈ empTypes V k, ∀ v ∈ typeClassFin hk P_i, ∀ ρ : PMF V → PMF V → ℝ,
        (∀ P_j ∈ empTypes V k, 0 < ρ P_i P_j ∧ ρ P_i P_j ≤ ρ₀) →
        jsccCodewordErrProb W C v ≤ (12 * ((empTypes V k).card : ℝ) ^ 2) ^ ρ₀ *
          ∑ P_j ∈ empTypes V k,
            (expectedTypewiseErrProbRpow W hk q P_X v P_j (ρ P_i P_j)) ^ (ρ P_i P_j) := by
  classical
  cases nonempty_fintype X
  have hρ₀_pos : 0 < ρ₀ := by linarith
  let ι := (Fin k → V) × Bool; let Ω := ι → (Fin n → X); let N : ℕ := (empTypes V k).card
  obtain ⟨c₀, σ, hc₀_supp, hσ_inj, hσ_type, hσ_good⟩ := exists_good_dup_codebook W hk q P_X ρ₀
  let enc : (Fin k → V) → (Fin n → X) := fun v ↦ c₀ (σ v)
  refine ⟨⟨enc, metricDecoder hk q enc⟩, ?_, ?_⟩
  · intro v
    have hpi_supp : c₀ ∈ Set.pi Set.univ (fun u : ι ↦ (P_X (empType hk u.1)).support) := by
      rwa [dupEnsemble, PMF.support_pi] at hc₀_supp
    have hu_supp := hpi_supp (σ v) (Set.mem_univ _)
    dsimp only at hu_supp ⊢; rwa [hσ_type v] at hu_supp
  · intro P_i hPi v hv ρ hρ_bounds
    have hv_type : empType hk v = P_i := (mem_typeClassFin_iff hk P_i v).1 hv
    refine (jsccCodewordErrProb_metricDecoder_le_sum_typewise W hk q enc v).trans ?_
    rw [mul_sum]; refine sum_le_sum fun P_j hPj ↦ ?_
    obtain ⟨hρ_pos, hρ_le⟩ := hρ_bounds P_j hPj; set ρ_ij := ρ P_i P_j
    by_cases hsing : P_j = P_i ∧ (typeClassFin hk P_i).card ≤ 1
    · obtain ⟨rfl, hcard1⟩ := hsing
      have hzero : typewiseMetricErrProb W hk q enc v P_j = 0 := by
        rw [typewiseMetricErrProb_def]; refine sum_eq_zero fun y _ ↦ ?_
        split_ifs with hex
        · obtain ⟨v', hv'_mem, hv'_ne, _⟩ := hex
          exact False.elim (hv'_ne (card_le_one.1 hcard1 v' hv'_mem v hv))
        · rfl
      rw [hzero]; exact mul_nonneg (by positivity)
        (Real.rpow_nonneg (expectedTypewiseErrProbRpow_nonneg W hk q P_X v P_j ρ_ij) _)
    · have hu₀_type : empType hk (σ v).1 = P_i := (hσ_type v).trans hv_type
      have hle_dup : typewiseMetricErrProb W hk q enc v P_j ≤ dupErr W hk q c₀ (σ v) P_j := by
        rw [typewiseMetricErrProb_def]; dsimp only [dupErr]; refine sum_le_sum fun y _ ↦ ?_
        split_ifs with h1 h2
        · exact le_rfl
        · obtain ⟨v', hv'_mem, hv'_ne, hq_le⟩ := h1
          have hu'_type : (σ v').1 ∈ typeClassFin hk P_j := by
            rw [mem_typeClassFin_iff, hσ_type v']
            exact (mem_typeClassFin_iff hk P_j v').1 hv'_mem
          exact False.elim (h2 ⟨σ v', hu'_type, fun h ↦ hv'_ne (hσ_inj h), by rwa [hσ_type v]⟩)
        · exact ENNReal.toReal_nonneg
        · exact le_rfl
      have hgood_bound : dupErr W hk q c₀ (σ v) P_j ≤
          (4 * (N : ℝ) ^ 2) ^ ρ₀ * (dupMoment W hk q P_X (σ v) P_j ρ₀) ^ ρ₀ := by
        have hr := Real.rpow_le_rpow (Real.rpow_nonneg (dupErr_nonneg W hk q c₀ (σ v) P_j) _)
          (hσ_good v P_j hPj) hρ₀_pos.le
        rwa [← Real.rpow_mul (dupErr_nonneg W hk q c₀ (σ v) P_j), one_div_mul_cancel hρ₀_pos.ne',
          Real.rpow_one, Real.mul_rpow (by positivity)
            (dupMoment_nonneg W hk q P_X (σ v) P_j ρ₀)] at hr
      have hjensen : (dupMoment W hk q P_X (σ v) P_j ρ₀) ^ ρ₀ ≤
          (dupMoment W hk q P_X (σ v) P_j ρ_ij) ^ ρ_ij := by
        have hconv := (convexOn_rpow ((one_le_div hρ_pos).2 hρ_le)).map_sum_le
          (t := (univ : Finset Ω)) (w := fun c' ↦ (dupEnsemble hk P_X c').toReal)
          (p := fun c' ↦ (dupErr W hk q c' (σ v) P_j) ^ (1 / ρ₀))
          (fun _ _ ↦ ENNReal.toReal_nonneg) (dupEnsemble hk P_X).sum_toReal_eq_one
          (fun c' _ ↦ mem_Ici.2 (Real.rpow_nonneg (dupErr_nonneg W hk q c' (σ v) P_j) _))
        simp only [smul_eq_mul] at hconv
        have hexp_simp : ∀ c' : Ω, ((dupErr W hk q c' (σ v) P_j) ^ (1 / ρ₀)) ^ (ρ₀ / ρ_ij) =
            (dupErr W hk q c' (σ v) P_j) ^ (1 / ρ_ij) := fun c' ↦ by
          rw [← Real.rpow_mul (dupErr_nonneg W hk q c' (σ v) P_j)]; congr 1; field_simp
        simp_rw [hexp_simp] at hconv
        have hr := Real.rpow_le_rpow
          (Real.rpow_nonneg (dupMoment_nonneg W hk q P_X (σ v) P_j ρ₀) _) hconv hρ_pos.le
        rwa [← Real.rpow_mul (dupMoment_nonneg W hk q P_X (σ v) P_j ρ₀),
          div_mul_cancel₀ ρ₀ hρ_pos.ne'] at hr
      obtain ⟨A₁, A₂, A₃, hcov, hA₁, hA₂, hA₃⟩ := dupErr_split_sets hk hv hu₀_type hsing
      let subTerm : Finset ι → Ω → (Fin n → Y) → ℝ := fun A c' y ↦
        @ite ℝ (∃ u' ∈ A, q P_i (c' (σ v)) y ≤ q P_j (c' u') y)
          (Classical.propDecidable _) (dmcExtend n W (c' (σ v)) y).toReal 0
      have hterm_nn : ∀ A c' y, 0 ≤ subTerm A c' y := fun A c' y ↦ by
        dsimp only [subTerm]; split_ifs <;> positivity
      have hterm_mem : ∀ {A c' y u'}, u' ∈ A → q P_i (c' (σ v)) y ≤ q P_j (c' u') y →
          subTerm A c' y = (dmcExtend n W (c' (σ v)) y).toReal :=
        fun hu' hq ↦ by dsimp only [subTerm]; exact ite_eq_left ⟨_, hu', hq⟩
      have hdup_le_three : ∀ c' : Ω, dupErr W hk q c' (σ v) P_j ≤
          dupSubErr W q P_i P_j A₁ (σ v) c' + dupSubErr W q P_i P_j A₂ (σ v) c' +
            dupSubErr W q P_i P_j A₃ (σ v) c' := by
        intro c'
        change dupErr W hk q c' (σ v) P_j ≤
          (∑ y, subTerm A₁ c' y) + (∑ y, subTerm A₂ c' y) + (∑ y, subTerm A₃ c' y)
        dsimp only [dupErr]; rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_le_sum fun y _ ↦ ?_
        split_ifs with h0
        · obtain ⟨u', hu'_mem, hu'_ne, hq_le⟩ := h0; rw [hu₀_type] at hq_le
          rcases hcov u' ⟨hu'_mem, hu'_ne⟩ with hm1 | hm2 | hm3
          · linarith [hterm_mem hm1 hq_le, hterm_nn A₂ c' y, hterm_nn A₃ c' y]
          · linarith [hterm_nn A₁ c' y, hterm_mem hm2 hq_le, hterm_nn A₃ c' y]
          · linarith [hterm_nn A₁ c' y, hterm_nn A₂ c' y, hterm_mem hm3 hq_le]
        · linarith [hterm_nn A₁ c' y, hterm_nn A₂ c' y, hterm_nn A₃ c' y]
      have h3mom := rpow_three_moment_le
        (fun c' : Ω ↦ (dupEnsemble hk P_X c').toReal) (fun c' ↦ dupErr W hk q c' (σ v) P_j)
        (dupSubErr W q P_i P_j A₁ (σ v)) (dupSubErr W q P_i P_j A₂ (σ v))
        (dupSubErr W q P_i P_j A₃ (σ v))
        (fun _ ↦ ENNReal.toReal_nonneg) (fun c' ↦ dupErr_nonneg W hk q c' (σ v) P_j)
        (dupSubErr_nonneg W q P_i P_j A₁ (σ v)) (dupSubErr_nonneg W q P_i P_j A₂ (σ v))
        (dupSubErr_nonneg W q P_i P_j A₃ (σ v)) hdup_le_three
        (expectedTypewiseErrProbRpow_nonneg W hk q P_X v P_j ρ_ij) hρ_pos hρ_le hρ₀
        (dupSubErr_expectation_le W hk q P_X hv hu₀_type hA₁.1 hA₁.2.1 hA₁.2.2 hρ_pos)
        (dupSubErr_expectation_le W hk q P_X hv hu₀_type hA₂.1 hA₂.2.1 hA₂.2.2 hρ_pos)
        (dupSubErr_expectation_le W hk q P_X hv hu₀_type hA₃.1 hA₃.2.1 hA₃.2.2 hρ_pos)
      calc typewiseMetricErrProb W hk q enc v P_j
          ≤ (4 * (N : ℝ) ^ 2) ^ ρ₀ * (dupMoment W hk q P_X (σ v) P_j ρ₀) ^ ρ₀ :=
            hle_dup.trans hgood_bound
        _ ≤ (4 * (N : ℝ) ^ 2) ^ ρ₀ *
              ((3 : ℝ) ^ ρ₀ * (expectedTypewiseErrProbRpow W hk q P_X v P_j ρ_ij) ^ ρ_ij) :=
            mul_le_mul_of_nonneg_left (hjensen.trans h3mom) (by positivity)
        _ = (12 * (N : ℝ) ^ 2) ^ ρ₀ *
              (expectedTypewiseErrProbRpow W hk q P_X v P_j ρ_ij) ^ ρ_ij := by
            rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by norm_num)]; congr 2; ring

/-- Asymptotic JSCC simultaneous type-by-type expurgation lemma matching Eq. `eq-lem-exp` of
Lemma `lem-expurgation-jscc` with subexponential prefactor `Real.log (A r) / n r → 0`. -/
theorem lem_expurgation_jscc_asymp
    {V X Y : Type*} [Fintype V] [Nonempty V] [Finite X] [Fintype Y]
    (W : DiscreteChannel X Y) {t : ℝ} {k n : ℕ → ℕ} (hk : ∀ r, 0 < k r) (hn : ∀ r, 0 < n r)
    (hn_top : Filter.Tendsto n Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t))
    (q : ∀ r, PMF V → (Fin (n r) → X) → (Fin (n r) → Y) → ℝ)
    (P_X : ∀ r, PMF V → PMF (Fin (n r) → X)) :
    ∃ (C : ∀ r, JSCCCode V X Y (k r) (n r)) (A : ℕ → ℝ),
      (∀ r v, (C r).encoder v ∈ (P_X r (empType (hk r) v)).support) ∧ (∀ r, 1 ≤ A r) ∧
      Filter.Tendsto (fun r ↦ Real.log (A r) / (n r : ℝ)) Filter.atTop (nhds 0) ∧
      ∀ (ρ : ℕ → PMF V → PMF V → ℝ) (ρ_max : ℝ),
        (∀ᶠ r in Filter.atTop, ∀ P_i ∈ empTypes V (k r), ∀ P_j ∈ empTypes V (k r),
          0 < ρ r P_i P_j ∧ ρ r P_i P_j ≤ ρ_max) →
        ∀ᶠ r in Filter.atTop, ∀ P_i ∈ empTypes V (k r), ∀ v ∈ typeClassFin (hk r) P_i,
          jsccCodewordErrProb W (C r) v ≤ A r * ∑ P_j ∈ empTypes V (k r),
            (expectedTypewiseErrProbRpow W (hk r) (q r) (P_X r) v P_j (ρ r P_i P_j)) ^
              (ρ r P_i P_j) := by
  have h12_ge1 : ∀ r, (1 : ℝ) ≤ 12 * ((empTypes V (k r)).card : ℝ) ^ 2 := fun r ↦ by
    have h1 : (1 : ℝ) ≤ ((empTypes V (k r)).card : ℝ) :=
      Nat.one_le_cast.2 (empTypes_nonempty (hk r)).card_pos
    nlinarith
  let L : ℕ → ℝ := fun r ↦ Real.log (12 * ((empTypes V (k r)).card : ℝ) ^ 2) + 1
  have hL_ge_one : ∀ r, 1 ≤ L r := fun r ↦ by linarith [Real.log_nonneg (h12_ge1 r)]
  let ρ₀ : ℕ → ℝ := fun r ↦ max 1 (Real.sqrt ((n r : ℝ) / L r))
  have hρ₀_ge : ∀ r, 1 ≤ ρ₀ r := fun r ↦ le_max_left _ _
  choose C hC_supp hC_bound using fun r ↦
    lem_expurgation_jscc_nonasymp W (hk r) (q r) (P_X r) (hρ₀_ge r)
  let A : ℕ → ℝ := fun r ↦ (12 * ((empTypes V (k r)).card : ℝ) ^ 2) ^ (ρ₀ r)
  have hA_ge_one : ∀ r, 1 ≤ A r := fun r ↦ Real.one_le_rpow (h12_ge1 r) (by linarith [hρ₀_ge r])
  have hlog_le_sqrt : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := fun x hx ↦ by
    have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx.le]; ring
    linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)]
  have hn_real_top : Tendsto (fun r ↦ (n r : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn_top
  have hsqrt_top : Tendsto (fun r ↦ Real.sqrt (n r : ℝ)) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.1 hn_real_top (max 0 b ^ 2)
    exact ⟨N₀, fun r hr ↦ (le_max_right 0 b).trans
      ((Real.sqrt_sq (le_max_left 0 b)).symm.trans_le (Real.sqrt_le_sqrt (hN₀ r hr)))⟩
  have hLn_zero : Tendsto (fun r ↦ L r / (n r : ℝ)) atTop (nhds 0) := by
    let d : ℕ := Fintype.card V; let C₁ : ℝ := Real.log 12 + 1
    let C₂ : ℝ := (2 * d : ℕ) * (2 * Real.sqrt (|t| + 2))
    have hup0 : Tendsto (fun r ↦ C₁ * ((n r : ℝ))⁻¹ + C₂ * (Real.sqrt (n r : ℝ))⁻¹)
        atTop (nhds 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp hn_real_top).const_mul C₁).add
        ((tendsto_inv_atTop_zero.comp hsqrt_top).const_mul C₂)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup0
      (Eventually.of_forall fun r ↦ div_nonneg (by linarith [hL_ge_one r]) (Nat.cast_nonneg _)) ?_
    filter_upwards [hrate.eventually (gt_mem_nhds (show t < |t| + 1 by linarith [le_abs_self t])),
      hn_top.eventually (eventually_ge_atTop 1)] with r hr_lt hn1
    have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
    have hn_ge1 : (1 : ℝ) ≤ (n r : ℝ) := Nat.one_le_cast.2 hn1
    have hk_le : (k r : ℝ) + 1 ≤ (|t| + 2) * (n r : ℝ) := by
      linarith [(div_lt_iff₀ hn_pos).1 hr_lt]
    have hcard_le : ((empTypes V (k r)).card : ℝ) ≤ ((|t| + 2) * (n r : ℝ)) ^ d := by
      have hc : ((empTypes V (k r)).card : ℝ) ≤ ((k r : ℝ) + 1) ^ d := by
        exact_mod_cast card_empTypes_le (k r)
      exact hc.trans (pow_le_pow_left₀ (by positivity) hk_le d)
    have h12_le : 12 * ((empTypes V (k r)).card : ℝ) ^ 2 ≤
        12 * ((|t| + 2) * (n r : ℝ)) ^ (2 * d) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2
      rw [← pow_mul, mul_comm d 2] at hsq; linarith
    have h12_pos : (0 : ℝ) < 12 * ((empTypes V (k r)).card : ℝ) ^ 2 := by linarith [h12_ge1 r]
    have hbase_pos : (0 : ℝ) < (|t| + 2) * (n r : ℝ) := mul_pos (by positivity) hn_pos
    have hL_le : L r ≤ C₁ + C₂ * Real.sqrt (n r : ℝ) := by
      have hlog1 := Real.log_le_log h12_pos h12_le
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hbase_pos.ne'), Real.log_pow] at hlog1
      have hlog2 := hlog_le_sqrt _ hbase_pos; rw [Real.sqrt_mul (by positivity)] at hlog2
      have hmul2 := mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg (2 * d))
      dsimp only [L, C₁, C₂]; linarith
    calc L r / (n r : ℝ) ≤ (C₁ + C₂ * Real.sqrt (n r : ℝ)) / (n r : ℝ) :=
          div_le_div_of_nonneg_right hL_le hn_pos.le
      _ = C₁ * ((n r : ℝ))⁻¹ + C₂ * (Real.sqrt (n r : ℝ) / (n r : ℝ)) := by ring
      _ = C₁ * ((n r : ℝ))⁻¹ + C₂ * (Real.sqrt (n r : ℝ))⁻¹ := by
          congr 2; have hsq_ne : Real.sqrt (n r : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn_pos).ne'
          rw [div_eq_iff hn_pos.ne']; symm
          rw [inv_mul_eq_iff_eq_mul₀ hsq_ne, Real.mul_self_sqrt hn_pos.le]
  refine ⟨C, A, hC_supp, hA_ge_one, ?_, ?_⟩
  · have hup : Tendsto (fun r ↦ L r / (n r : ℝ) + Real.sqrt (L r / (n r : ℝ)))
        atTop (nhds 0) := by
      have hsq0 : Tendsto (fun r ↦ Real.sqrt (L r / (n r : ℝ))) atTop (nhds 0) := by
        have hc := (Real.continuous_sqrt.tendsto 0).comp hLn_zero; rwa [Real.sqrt_zero] at hc
      simpa using hLn_zero.add hsq0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (Eventually.of_forall fun r ↦
        div_nonneg (Real.log_nonneg (hA_ge_one r)) (Nat.cast_nonneg _))
      (Eventually.of_forall fun r ↦ ?_)
    have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
    have hL_pos : 0 < L r := by linarith [hL_ge_one r]
    have hlogA_le : Real.log (A r) ≤ (1 + Real.sqrt ((n r : ℝ) / L r)) * L r := by
      dsimp only [A]; rw [Real.log_rpow (by linarith [h12_ge1 r])]
      have hρ_le : ρ₀ r ≤ 1 + Real.sqrt ((n r : ℝ) / L r) :=
        max_le (by linarith [Real.sqrt_nonneg ((n r : ℝ) / L r)])
          (by linarith [Real.sqrt_nonneg ((n r : ℝ) / L r)])
      exact mul_le_mul hρ_le (by dsimp only [L]; linarith)
        (Real.log_nonneg (h12_ge1 r)) (by positivity)
    calc Real.log (A r) / (n r : ℝ)
        ≤ ((1 + Real.sqrt ((n r : ℝ) / L r)) * L r) / (n r : ℝ) :=
          div_le_div_of_nonneg_right hlogA_le hn_pos.le
      _ = L r / (n r : ℝ) + Real.sqrt ((n r : ℝ) / L r) * (L r / (n r : ℝ)) := by ring
      _ = L r / (n r : ℝ) + Real.sqrt (L r / (n r : ℝ)) := by
          congr 1
          have hlhs_nn : 0 ≤ Real.sqrt ((n r : ℝ) / L r) * (L r / (n r : ℝ)) := by positivity
          rw [← Real.sqrt_sq hlhs_nn, mul_pow, Real.sq_sqrt (by positivity)]; congr 1; field_simp
  · intro ρ ρ_max hρ_ev; let M : ℝ := max 1 ρ_max
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left 1 ρ_max)
    have hev_M : ∀ᶠ r in atTop, ρ_max ≤ ρ₀ r := by
      filter_upwards [hLn_zero.eventually (gt_mem_nhds (inv_pos.2 (pow_pos hM_pos 2)))] with r hr
      have hn_pos : (0 : ℝ) < (n r : ℝ) := Nat.cast_pos.2 (hn r)
      have hL_pos : 0 < L r := by linarith [hL_ge_one r]
      have hsq_le : M ^ 2 ≤ (n r : ℝ) / L r := by
        have h1 := (lt_inv_comm₀ (div_pos hL_pos hn_pos) (pow_pos hM_pos 2)).1 hr
        rw [inv_div] at h1; exact h1.le
      calc ρ_max ≤ M := le_max_right 1 ρ_max
        _ = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM_pos.le).symm
        _ ≤ Real.sqrt ((n r : ℝ) / L r) := Real.sqrt_le_sqrt hsq_le
        _ ≤ ρ₀ r := le_max_right 1 _
    filter_upwards [hρ_ev, hev_M] with r hρ_r hM_r P_i hPi v hv
    exact hC_bound r P_i hPi v hv (ρ r) fun P_j hPj ↦
      ⟨(hρ_r P_i hPi P_j hPj).1, (hρ_r P_i hPi P_j hPj).2.trans hM_r⟩

end Papers.arxiv_2507_03481

end
