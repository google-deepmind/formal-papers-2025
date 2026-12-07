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

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import Papers.arxiv_2507_03481.Defs

/-!
# Channel Expurgated Exponents, Source-Type Partitions, and JSCC Objectives (`arXiv:2507.03481v3`)

Channel expurgated exponent definitions and joint source-channel coding (JSCC) partition
objectives for Moeini and Guillén i Fàbregas,
*Class-Based Expurgation Attains Csiszár's Expurgated Source-Channel Exponent*
(`arXiv:2507.03481v3`, Sections I–IV):

* Bhattacharyya distance `bhattacharyyaDist`, weak channel expurgated exponent `exPrime`
  ($E_{\mathrm{x}}'(Q, \rho)$) and `exExPrime` ($E_{\mathrm{ex}}'(Q, R)$), and Csiszár–Körner–Marton
  (CKM) channel expurgated exponent `ex` ($E_{\mathrm{x}}(Q, \rho)$) and `exEx`
  ($E_{\mathrm{ex}}(Q, R)$).
* Source-type partitions `ClassPartition`, primal and dual class-based exponents
  `primalPartitionExp` and `dualPartitionExp`, concave hull `concaveHullIciOne`, Csiszár's first and
  second JSCC expurgated exponents `csiszarFirstExp` and `csiszarSecondExp`, Gallager's single-class
  dual exponent `gallagerNoPartDualExp`, and operational JSCC codes `JSCCCode` and
  `IsAchievableJSCCExponent`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

/-! ### Bhattacharyya Distance and Channel Expurgated Exponents -/

section ChannelExponents

variable {X Y : Type*} [Fintype Y]

/-- Bhattacharyya distance $d_B(x, \bar{x}) = -\log Z(x, \bar{x})$ for `W : DiscreteChannel X Y`
(returning `0` when $Z(x, \bar{x}) = 0$). -/
def bhattacharyyaDist (W : DiscreteChannel X Y) (x x' : X) : ℝ :=
  -Real.log (InformationTheory.bhattacharyyaCoeff W x x')

/-- Definitional unfolding of `bhattacharyyaDist`. -/
lemma bhattacharyyaDist_def (W : DiscreteChannel X Y) (x x' : X) :
    bhattacharyyaDist W x x' = -Real.log (InformationTheory.bhattacharyyaCoeff W x x') := rfl

/-- `0 ≤ bhattacharyyaDist W x x'`. -/
theorem bhattacharyyaDist_nonneg (W : DiscreteChannel X Y) (x x' : X) :
    0 ≤ bhattacharyyaDist W x x' := by
  rw [bhattacharyyaDist_def, neg_nonneg]
  exact Real.log_nonpos (InformationTheory.bhattacharyyaCoeff_nonneg W x x')
    (InformationTheory.bhattacharyyaCoeff_le_one W x x')

/-- `bhattacharyyaDist W x x = 0`. -/
@[simp]
theorem bhattacharyyaDist_self (W : DiscreteChannel X Y) (x : X) :
    bhattacharyyaDist W x x = 0 := by
  simp [bhattacharyyaDist_def]

/-- `Real.exp (-bhattacharyyaDist W x x') = InformationTheory.bhattacharyyaCoeff W x x'`
whenever `InformationTheory.bhattacharyyaCoeff W x x' ≠ 0`. -/
theorem exp_neg_bhattacharyyaDist {W : DiscreteChannel X Y} {x x' : X}
    (hz : InformationTheory.bhattacharyyaCoeff W x x' ≠ 0) :
    Real.exp (-bhattacharyyaDist W x x') = InformationTheory.bhattacharyyaCoeff W x x' := by
  have hpos : 0 < InformationTheory.bhattacharyyaCoeff W x x' :=
    lt_of_le_of_ne (InformationTheory.bhattacharyyaCoeff_nonneg W x x') (Ne.symm hz)
  rw [bhattacharyyaDist_def, neg_neg, Real.exp_log hpos]

end ChannelExponents

section FiniteInputChannelExponents

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `EReal`-valued auxiliary objective inside Gallager's weak channel expurgated exponent
$F(Q, Q', \rho) = -\rho \sum_x Q(x) \log \sum_{\bar{x}} Q'(\bar{x}) Z(x, \bar{x})^{1/\rho}$
for `ρ > 0` (`⊤` if some `x ∈ Q.support` has `∑ x', Q' x' * Z x x' ^ (1 / ρ) = 0`). -/
def exPrimeAux (W : DiscreteChannel X Y) (Q Q' : PMF X) (ρ : ℝ) : EReal :=
  @ite EReal
    (∀ x ∈ Q.support, 0 < ∑ x' : X, (Q' x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))
    (Classical.propDecidable _)
    ((-ρ * ∑ x : X, (Q x).toReal *
      Real.log (∑ x' : X, (Q' x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) : ℝ) : EReal)
    ⊤

/-- Definitional unfolding of `exPrimeAux`. -/
lemma exPrimeAux_def (W : DiscreteChannel X Y) (Q Q' : PMF X) (ρ : ℝ) :
    exPrimeAux W Q Q' ρ =
      @ite EReal
        (∀ x ∈ Q.support, 0 < ∑ x' : X, (Q' x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))
        (Classical.propDecidable _)
        ((-ρ * ∑ x : X, (Q x).toReal *
          Real.log (∑ x' : X, (Q' x').toReal *
            (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) : ℝ) : EReal)
        ⊤ := rfl

/-- When `∀ x ∈ Q.support, 0 < ∑ x', (Q' x').toReal * Z x x' ^ (1 / ρ)`, `exPrimeAux` is finite. -/
theorem exPrimeAux_of_pos (W : DiscreteChannel X Y) (Q Q' : PMF X) (ρ : ℝ)
    (hpos : ∀ x ∈ Q.support, 0 < ∑ x' : X, (Q' x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) :
    exPrimeAux W Q Q' ρ =
      ((-ρ * ∑ x : X, (Q x).toReal *
        Real.log (∑ x' : X, (Q' x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) : ℝ) : EReal) := by
  rw [exPrimeAux_def, ite_eq_left]
  exact hpos

/-- On the diagonal `Q' = Q`, for `ρ > 0`, `exPrimeAux W Q Q ρ` is finite and at most
`ρ * pmfShannonEntropyReal Q`. -/
theorem exPrimeAux_self_le (W : DiscreteChannel X Y) (Q : PMF X) {ρ : ℝ} (hρ : 0 < ρ) :
    exPrimeAux W Q Q ρ ≤ ((ρ * pmfShannonEntropyReal Q : ℝ) : EReal) := by
  have hpos : ∀ x ∈ Q.support, 0 < ∑ x' : X, (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) := by
    intro x hx
    have hqx : 0 < (Q x).toReal :=
      ENNReal.toReal_pos ((Q.mem_support_iff x).1 hx) (Q.apply_ne_top x)
    have hle : (Q x).toReal ≤ ∑ x' : X, (Q x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) := by
      have hterm := Finset.single_le_sum (f := fun x' : X ↦ (Q x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))
        (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (InformationTheory.bhattacharyyaCoeff_nonneg W x x') _))
        (Finset.mem_univ x)
      simpa using hterm
    linarith
  rw [exPrimeAux_of_pos W Q Q ρ hpos, EReal.coe_le_coe_iff, pmfShannonEntropyReal_def,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hqx0 : Q x = 0
  · rw [hqx0]
    simp
  · have hqx_pos : 0 < (Q x).toReal := ENNReal.toReal_pos hqx0 (Q.apply_ne_top x)
    have hlog_le : Real.log (Q x).toReal ≤ Real.log (∑ x' : X, (Q x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) := by
      refine Real.log_le_log hqx_pos ?_
      have hterm := Finset.single_le_sum (f := fun x' : X ↦ (Q x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))
        (fun x' _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (InformationTheory.bhattacharyyaCoeff_nonneg W x x') _))
        (Finset.mem_univ x)
      simpa using hterm
    have hneg_le : -(Q x).toReal * Real.log (∑ x' : X, (Q x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) ≤
        Real.negMulLog (Q x).toReal := by
      rw [Real.negMulLog]
      nlinarith
    calc -ρ * ((Q x).toReal * Real.log (∑ x' : X, (Q x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)))
        = ρ * (-(Q x).toReal * Real.log (∑ x' : X, (Q x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))) := by ring
      _ ≤ ρ * Real.negMulLog (Q x).toReal := mul_le_mul_of_nonneg_left hneg_le hρ.le

/-- For `ρ > 0`, `0 ≤ exPrimeAux W Q Q' ρ`. -/
theorem exPrimeAux_nonneg (W : DiscreteChannel X Y) (Q Q' : PMF X) {ρ : ℝ} (hρ : 0 < ρ) :
    0 ≤ exPrimeAux W Q Q' ρ := by
  rw [exPrimeAux_def]
  split_ifs with hpos
  · rw [← EReal.coe_zero, EReal.coe_le_coe_iff, neg_mul, neg_nonneg]
    refine mul_nonpos_of_nonneg_of_nonpos hρ.le ?_
    change ∑ x : X, (Q x).toReal * Real.log (∑ x' : X, (Q' x').toReal *
        (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) ≤ 0
    refine Finset.sum_nonpos fun x _ ↦ ?_
    by_cases hqx0 : Q x = 0
    · simp [hqx0]
    · have hx' : x ∈ Q.support := (Q.mem_support_iff x).2 hqx0
      have hsum_pos := hpos x hx'
      have hsum_le1 : (∑ x' : X, (Q' x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ)) ≤ 1 := by
        calc (∑ x' : X, (Q' x').toReal *
              (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ))
            ≤ ∑ x' : X, (Q' x').toReal * 1 := by
              refine Finset.sum_le_sum fun x' _ ↦ mul_le_mul_of_nonneg_left
                (Real.rpow_le_one (InformationTheory.bhattacharyyaCoeff_nonneg W x x')
                  (InformationTheory.bhattacharyyaCoeff_le_one W x x') (by positivity))
                ENNReal.toReal_nonneg
          _ = 1 := by simp [Q'.sum_toReal_eq_one]
      exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
        (Real.log_nonpos hsum_pos.le hsum_le1)
  · exact le_top

/-- Gallager's weak channel expurgated function
$E_{\mathrm{x}}'(Q, \rho) = \min_{Q' \in \mathcal{P}(\mathcal{X})} F(Q, Q', \rho)$ for $\rho > 0$
(and `0` at `ρ = 0`). -/
def exPrime (W : DiscreteChannel X Y) (Q : PMF X) (ρ : ℝ) : ℝ :=
  if ρ ≤ 0 then 0 else (⨅ Q' : PMF X, exPrimeAux W Q Q' ρ).toReal

/-- Definitional unfolding of `exPrime`. -/
lemma exPrime_def (W : DiscreteChannel X Y) (Q : PMF X) (ρ : ℝ) :
    exPrime W Q ρ = if ρ ≤ 0 then 0 else (⨅ Q' : PMF X, exPrimeAux W Q Q' ρ).toReal := rfl

/-- For `ρ > 0`, `((exPrime W Q ρ : ℝ) : EReal) = ⨅ Q' : PMF X, exPrimeAux W Q Q' ρ`. -/
theorem coe_exPrime_eq_iInf (W : DiscreteChannel X Y) (Q : PMF X) {ρ : ℝ} (hρ : 0 < ρ) :
    ((exPrime W Q ρ : ℝ) : EReal) = ⨅ Q' : PMF X, exPrimeAux W Q Q' ρ := by
  rw [exPrime_def, ite_eq_right (not_le.2 hρ)]
  refine EReal.coe_toReal ?_ ?_
  · exact ((iInf_le _ Q).trans (exPrimeAux_self_le W Q hρ)).trans_lt (EReal.coe_lt_top _) |>.ne
  · exact (lt_of_lt_of_le (EReal.bot_lt_coe 0)
      (le_iInf fun Q' ↦ exPrimeAux_nonneg W Q Q' hρ)).ne'

/-- `0 ≤ exPrime W Q ρ` for all `ρ : ℝ`. -/
theorem exPrime_nonneg (W : DiscreteChannel X Y) (Q : PMF X) (ρ : ℝ) : 0 ≤ exPrime W Q ρ := by
  by_cases hρ : ρ ≤ 0
  · simp [exPrime_def, hρ]
  · push Not at hρ
    rw [← EReal.coe_le_coe_iff, coe_exPrime_eq_iInf W Q hρ, EReal.coe_zero]
    exact le_iInf fun Q' ↦ exPrimeAux_nonneg W Q Q' hρ

/-- `exPrime W Q ρ ≤ ρ * pmfShannonEntropyReal Q` for all `0 ≤ ρ`. -/
theorem exPrime_le_mul_entropy (W : DiscreteChannel X Y) (Q : PMF X) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    exPrime W Q ρ ≤ ρ * pmfShannonEntropyReal Q := by
  rcases hρ.eq_or_lt with rfl | hρ_pos
  · simp [exPrime_def]
  · rw [← EReal.coe_le_coe_iff, coe_exPrime_eq_iInf W Q hρ_pos]
    exact (iInf_le _ Q).trans (exPrimeAux_self_le W Q hρ_pos)

/-- For any `Q, Q' : PMF X` and `ρ > 0`, `(exPrime W Q ρ : EReal) ≤ exPrimeAux W Q Q' ρ`. -/
theorem coe_exPrime_le_exPrimeAux (W : DiscreteChannel X Y) (Q Q' : PMF X) {ρ : ℝ} (hρ : 0 < ρ) :
    ((exPrime W Q ρ : ℝ) : EReal) ≤ exPrimeAux W Q Q' ρ := by
  rw [coe_exPrime_eq_iInf W Q hρ]
  exact iInf_le _ Q'

/-- Admissible joint distributions
$K_W(Q) = \{P \in \mathcal{P}(\mathcal{X} \times \mathcal{X}) \mid
P_X = Q \wedge \forall x\,\bar{x},\, P(x, \bar{x}) \ne 0 \to Z(x, \bar{x}) \ne 0\}$. -/
def admissibleJointSet (W : DiscreteChannel X Y) (Q : PMF X) : Set (PMF (X × X)) :=
  {P : PMF (X × X) | P.map Prod.fst = Q ∧
    ∀ x x' : X, P (x, x') ≠ 0 → InformationTheory.bhattacharyyaCoeff W x x' ≠ 0}

/-- Discrete mutual information $I_P(X; \bar{X}) = D(P \Vert P_X \otimes P_{\bar{X}})$ of a joint
distribution `P : PMF (α × β)`. -/
def pmfMutualInfo {α β : Type*} [Fintype α] [Fintype β] (P : PMF (α × β)) : ℝ :=
  discreteKLDiv (fun z : α × β ↦ (P z).toReal)
    (fun z : α × β ↦ ((P.map Prod.fst z.1).toReal * (P.map Prod.snd z.2).toReal))

/-- Definitional unfolding of `pmfMutualInfo`. -/
lemma pmfMutualInfo_def {α β : Type*} [Fintype α] [Fintype β] (P : PMF (α × β)) :
    pmfMutualInfo P = discreteKLDiv (fun z : α × β ↦ (P z).toReal)
      (fun z : α × β ↦ ((P.map Prod.fst z.1).toReal * (P.map Prod.snd z.2).toReal)) := rfl

/-- Primal weak channel expurgated exponent $E_{\mathrm{ex}}'(Q, R)$ (Eq. (7) of the paper). -/
def exExPrime (W : DiscreteChannel X Y) (Q : PMF X) (R : ℝ) : EReal :=
  ⨅ P : {P : PMF (X × X) // P ∈ admissibleJointSet W Q ∧ pmfMutualInfo P ≤ R},
    (((∑ x : X, ∑ x' : X, (P.1 (x, x')).toReal * bhattacharyyaDist W x x') +
      pmfMutualInfo P.1 - R : ℝ) : EReal)

/-- Definitional unfolding of `exExPrime`. -/
lemma exExPrime_def (W : DiscreteChannel X Y) (Q : PMF X) (R : ℝ) :
    exExPrime W Q R =
      ⨅ P : {P : PMF (X × X) // P ∈ admissibleJointSet W Q ∧ pmfMutualInfo P ≤ R},
        (((∑ x : X, ∑ x' : X, (P.1 (x, x')).toReal * bhattacharyyaDist W x x') +
          pmfMutualInfo P.1 - R : ℝ) : EReal) := rfl

/-- Objective inside CKM's channel expurgated exponent $E_{\mathrm{x}}(Q, \rho)$ for `a : X → ℝ`. -/
def exObj (W : DiscreteChannel X Y) (Q : PMF X) (a : X → ℝ) (ρ : ℝ) : ℝ :=
  -ρ * ∑ x : X, (Q x).toReal *
    Real.log (∑ x' : X, (Q x').toReal *
      (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) * Real.exp ((a x' - a x) / ρ))

/-- Definitional unfolding of `exObj`. -/
lemma exObj_def (W : DiscreteChannel X Y) (Q : PMF X) (a : X → ℝ) (ρ : ℝ) :
    exObj W Q a ρ =
      -ρ * ∑ x : X, (Q x).toReal *
        Real.log (∑ x' : X, (Q x').toReal *
          (InformationTheory.bhattacharyyaCoeff W x x') ^ (1 / ρ) *
            Real.exp ((a x' - a x) / ρ)) := rfl

/-- Csiszár–Körner–Marton (CKM) channel expurgated exponent $E_{\mathrm{x}}(Q, \rho)$
(Eq. (34) of the paper). -/
def ex (W : DiscreteChannel X Y) (Q : PMF X) (ρ : ℝ) : ℝ :=
  if ρ ≤ 0 then 0 else sSup (Set.range fun a : X → ℝ ↦ exObj W Q a ρ)

/-- Definitional unfolding of `ex`. -/
lemma ex_def (W : DiscreteChannel X Y) (Q : PMF X) (ρ : ℝ) :
    ex W Q ρ = if ρ ≤ 0 then 0 else sSup (Set.range fun a : X → ℝ ↦ exObj W Q a ρ) := rfl

/-- Primal CKM channel expurgated exponent $E_{\mathrm{ex}}(Q, R)$ (Eq. (8) of the paper). -/
def exEx (W : DiscreteChannel X Y) (Q : PMF X) (R : ℝ) : EReal :=
  ⨅ P : {P : PMF (X × X) // P ∈ admissibleJointSet W Q ∧
      P.map Prod.snd = Q ∧ pmfMutualInfo P ≤ R},
    (((∑ x : X, ∑ x' : X, (P.1 (x, x')).toReal * bhattacharyyaDist W x x') +
      pmfMutualInfo P.1 - R : ℝ) : EReal)

/-- Definitional unfolding of `exEx`. -/
lemma exEx_def (W : DiscreteChannel X Y) (Q : PMF X) (R : ℝ) :
    exEx W Q R =
      ⨅ P : {P : PMF (X × X) // P ∈ admissibleJointSet W Q ∧
          P.map Prod.snd = Q ∧ pmfMutualInfo P ≤ R},
        (((∑ x : X, ∑ x' : X, (P.1 (x, x')).toReal * bhattacharyyaDist W x x') +
          pmfMutualInfo P.1 - R : ℝ) : EReal) := rfl

end FiniteInputChannelExponents

/-! ### Source-Type Partitions, Class-Based JSCC Exponents, and Operational Codes -/

section PartitionsAndJSCC

variable {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y]

/-- Csiszár's first JSCC expurgated exponent (single-composition coding, Eq. (11)):
$E_{J,1}^{\mathrm{ex}}(t, P_V) = \sup_{Q} \inf_{R} [t e(R/t, P_V) + E_{\mathrm{ex}}(Q, R)]$. -/
def csiszarFirstExp (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) : EReal :=
  ⨆ Q : PMF X, ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + exEx W Q R)

/-- Definitional unfolding of `csiszarFirstExp`. -/
lemma csiszarFirstExp_def (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) :
    csiszarFirstExp P_V W t =
      ⨆ Q : PMF X, ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + exEx W Q R) := rfl

/-- Csiszár's second JSCC expurgated exponent (type-partitioned coding, Eq. (12)):
$E_{J,2}^{\mathrm{ex}}(t, P_V) = \inf_{R} [t e(R/t, P_V) + \sup_{Q} E_{\mathrm{ex}}'(Q, R)]$. -/
def csiszarSecondExp (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) : EReal :=
  ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + ⨆ Q : PMF X, exExPrime W Q R)

/-- Definitional unfolding of `csiszarSecondExp`. -/
lemma csiszarSecondExp_def (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) :
    csiszarSecondExp P_V W t =
      ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + ⨆ Q : PMF X, exExPrime W Q R) := rfl

/-- Class-based primal JSCC expurgated exponent for a tuple of codeword distributions
$\mathcal{Q}_m = (Q_1, \dots, Q_m)$ (Eq. (14)):
$E_{J,\mathrm{ex}}^{\mathrm{primal}}(t, \mathcal{Q}_m) =
\inf_R [t e(R/t, P_V) + \sup_{c} E_{\mathrm{ex}}'(Q_c, R)]$. -/
def primalPartitionExp (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ)
    {m : ℕ} (Q : Fin m → PMF X) : EReal :=
  ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V + ⨆ c : Fin m, exExPrime W (Q c) R)

/-- Definitional unfolding of `primalPartitionExp`. -/
lemma primalPartitionExp_def (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ)
    {m : ℕ} (Q : Fin m → PMF X) :
    primalPartitionExp P_V W t Q =
      ⨅ R : ℝ, ((t : EReal) * sourceExponent (R / t) P_V +
        ⨆ c : Fin m, exExPrime W (Q c) R) := rfl

/-- Pointwise maximum of `exPrime W (Q c) ρ` across a family `Q : Fin m → PMF X`
(`0` if `m = 0`). -/
def exPrimeFamily (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X) (ρ : ℝ) : ℝ :=
  if hm : 0 < m then
    @Finset.max' ℝ _
      ((@Finset.image (Fin m) ℝ (Classical.decEq _)
        (fun c : Fin m ↦ exPrime W (Q c) ρ) Finset.univ))
      ((Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)).image _)
  else 0

/-- Definitional unfolding of `exPrimeFamily`. -/
lemma exPrimeFamily_def (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X) (ρ : ℝ) :
    exPrimeFamily W Q ρ =
      (if hm : 0 < m then
        @Finset.max' ℝ _
          ((@Finset.image (Fin m) ℝ (Classical.decEq _)
            (fun c : Fin m ↦ exPrime W (Q c) ρ) Finset.univ))
          ((Finset.univ_nonempty_iff.2 (Fin.pos_iff_nonempty.1 hm)).image _)
      else 0) := rfl

/-- For `0 < m`, `exPrime W (Q c) ρ ≤ exPrimeFamily W Q ρ`. -/
theorem exPrime_le_exPrimeFamily (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X)
    (ρ : ℝ) (c : Fin m) : exPrime W (Q c) ρ ≤ exPrimeFamily W Q ρ := by
  have hm : 0 < m := c.pos
  rw [exPrimeFamily_def, dite_eq_left hm]
  classical
  refine Finset.le_max' _ _ ?_
  exact Finset.mem_image_of_mem _ (Finset.mem_univ c)

/-- Dual envelope $\overline{E}_{\mathrm{x}}'(\mathcal{Q}_m, \lambda) =
\inf_R \sup_{\rho \ge 1} (E_{\mathrm{x}}'(\mathcal{Q}_m, \rho) + (\lambda - \rho) R)$
(Eq. (17)). -/
def exPrimeOverline (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X) (lambda_ : ℝ) :
    EReal :=
  ⨅ R : ℝ, ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
    ((exPrimeFamily W Q ρ.1 + (lambda_ - ρ.1) * R : ℝ) : EReal)

/-- Definitional unfolding of `exPrimeOverline`. -/
lemma exPrimeOverline_def (W : DiscreteChannel X Y) {m : ℕ} (Q : Fin m → PMF X) (lambda_ : ℝ) :
    exPrimeOverline W Q lambda_ =
      ⨅ R : ℝ, ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
        ((exPrimeFamily W Q ρ.1 + (lambda_ - ρ.1) * R : ℝ) : EReal) := rfl

/-- Class-based dual JSCC expurgated exponent (Eq. (16)):
$E_{J,\mathrm{ex}}^{\mathrm{dual}}(t, \mathcal{Q}_m) =
\sup_{\lambda \ge 1} \{\overline{E}_{\mathrm{x}}'(\mathcal{Q}_m, \lambda) -
t E_s(\lambda, P_V)\}$. -/
def dualPartitionExp (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ)
    {m : ℕ} (Q : Fin m → PMF X) : EReal :=
  ⨆ lambda_ : {lambda_ : ℝ // 1 ≤ lambda_},
    (exPrimeOverline W Q lambda_.1 - ((t * sourceExpGallager lambda_.1 P_V : ℝ) : EReal))

/-- Definitional unfolding of `dualPartitionExp`. -/
lemma dualPartitionExp_def (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ)
    {m : ℕ} (Q : Fin m → PMF X) :
    dualPartitionExp P_V W t Q =
      ⨆ lambda_ : {lambda_ : ℝ // 1 ≤ lambda_},
        (exPrimeOverline W Q lambda_.1 -
          ((t * sourceExpGallager lambda_.1 P_V : ℝ) : EReal)) := rfl

/-- Global maximum over `Q : PMF X` of `exPrime W Q ρ`. -/
def exPrimeGlobal (W : DiscreteChannel X Y) (ρ : ℝ) : ℝ :=
  sSup (Set.range fun Q : PMF X ↦ exPrime W Q ρ)

/-- Definitional unfolding of `exPrimeGlobal`. -/
lemma exPrimeGlobal_def (W : DiscreteChannel X Y) (ρ : ℝ) :
    exPrimeGlobal W ρ = sSup (Set.range fun Q : PMF X ↦ exPrime W Q ρ) := rfl

/-- Concave hull on `Set.Ici (1 : ℝ)` of a function `g : ℝ → ℝ`:
$\mathrm{concHull}_{[1,\infty)}(g)(\lambda) =
\sup \{ \sum_{k=1}^r w_k g(\rho_k) \mid w_k \ge 0, \sum w_k = 1, \rho_k \ge 1,
\sum w_k \rho_k = \lambda \}$. -/
def concaveHullIciOne (g : ℝ → ℝ) (lambda_ : ℝ) : EReal :=
  ⨆ c : {c : Σ r : ℕ, (Fin r → ℝ) × (Fin r → ℝ) //
      (∀ k, 0 ≤ c.2.1 k) ∧ (∑ k, c.2.1 k = 1) ∧
      (∀ k, 1 ≤ c.2.2 k) ∧ (∑ k, c.2.1 k * c.2.2 k = lambda_)},
    ((∑ k, c.1.2.1 k * g (c.1.2.2 k) : ℝ) : EReal)

/-- Definitional unfolding of `concaveHullIciOne`. -/
lemma concaveHullIciOne_def (g : ℝ → ℝ) (lambda_ : ℝ) :
    concaveHullIciOne g lambda_ =
      ⨆ c : {c : Σ r : ℕ, (Fin r → ℝ) × (Fin r → ℝ) //
          (∀ k, 0 ≤ c.2.1 k) ∧ (∑ k, c.2.1 k = 1) ∧
          (∀ k, 1 ≤ c.2.2 k) ∧ (∑ k, c.2.1 k * c.2.2 k = lambda_)},
        ((∑ k, c.1.2.1 k * g (c.1.2.2 k) : ℝ) : EReal) := rfl

/-- Global maximum over `Q : PMF X` of CKM's `ex W Q ρ`. -/
def exGlobal (W : DiscreteChannel X Y) (ρ : ℝ) : ℝ :=
  sSup (Set.range fun Q : PMF X ↦ ex W Q ρ)

/-- Definitional unfolding of `exGlobal`. -/
lemma exGlobal_def (W : DiscreteChannel X Y) (ρ : ℝ) :
    exGlobal W ρ = sSup (Set.range fun Q : PMF X ↦ ex W Q ρ) := rfl

/-- Gallager-style single-class dual JSCC exponent $E_{G,\mathrm{ex}}^{\mathrm{dual}}(t)$
(Eq. (36)): $\sup_{\rho \ge 1} \{ E_{\mathrm{x}}(\rho) - t E_s(\rho, P_V) \}$. -/
def gallagerNoPartDualExp (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) : EReal :=
  ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
    ((exGlobal W ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal)

/-- Definitional unfolding of `gallagerNoPartDualExp`. -/
lemma gallagerNoPartDualExp_def (P_V : PMF V) (W : DiscreteChannel X Y) (t : ℝ) :
    gallagerNoPartDualExp P_V W t =
      ⨆ ρ : {ρ : ℝ // 1 ≤ ρ},
        ((exGlobal W ρ.1 - t * sourceExpGallager ρ.1 P_V : ℝ) : EReal) := rfl

end PartitionsAndJSCC

section ClassPartitions

/-- Source-type partitioning of $k$-types into $m$ classes: each source type
$P \in \mathcal{P}_k(\mathcal{V})$ is assigned to a class `assign P : Fin m`. -/
structure ClassPartition (V : Type*) [Fintype V] (k m : ℕ) where
  /-- Assignment of each empirical distribution on `V` to a class index in `Fin m`. -/
  assign : PMF V → Fin m

/-- The finite set of $k$-types belonging to class `c : Fin m` under partition `part`. -/
def ClassPartition.types {V : Type*} [Fintype V] {k m : ℕ}
    (part : ClassPartition V k m) (c : Fin m) : Finset (PMF V) :=
  @Finset.filter (PMF V) (fun P ↦ part.assign P = c) (Classical.decPred _) (empTypes V k)

/-- The finite set of length-$k$ source sequences belonging to class `c : Fin m` under `part`. -/
def ClassPartition.seqs {V : Type*} [Fintype V] {k m : ℕ}
    (part : ClassPartition V k m) (hk : 0 < k) (c : Fin m) : Finset (Fin k → V) :=
  @Finset.filter (Fin k → V) (fun v ↦ part.assign (empType hk v) = c)
    (Classical.decPred _) Finset.univ

end ClassPartitions

section JSCCOperational

variable {V X Y : Type*}

/-- A joint source-channel block code `(encoder, decoder)` mapping length-$k$ source words in `V`
to length-$n$ channel inputs in `X` and length-$n$ channel outputs in `Y` back to `Fin k → V`. -/
structure JSCCCode (V X Y : Type*) (k n : ℕ) where
  /-- Encoder mapping length-`k` source sequences to length-`n` channel codewords. -/
  encoder : (Fin k → V) → (Fin n → X)
  /-- Decoder mapping length-`n` channel outputs to estimated length-`k` source sequences. -/
  decoder : (Fin n → Y) → (Fin k → V)

/-- Per-message error probability $p_e(\mathbf{v}, \mathcal{C})$ of a JSCC code `C` over channel
`W` at source sequence `v : Fin k → V`. -/
def jsccCodewordErrProb [Fintype Y] (W : DiscreteChannel X Y) {k n : ℕ}
    (C : JSCCCode V X Y k n) (v : Fin k → V) : ℝ :=
  ∑ y : Fin n → Y,
    @ite ℝ (C.decoder y = v) (Classical.propDecidable _) 0
      (InformationTheory.dmcExtend n W (C.encoder v) y).toReal

/-- Definitional unfolding of `jsccCodewordErrProb`. -/
lemma jsccCodewordErrProb_def [Fintype Y] (W : DiscreteChannel X Y) {k n : ℕ}
    (C : JSCCCode V X Y k n) (v : Fin k → V) :
    jsccCodewordErrProb W C v =
      ∑ y : Fin n → Y,
        @ite ℝ (C.decoder y = v) (Classical.propDecidable _) 0
          (InformationTheory.dmcExtend n W (C.encoder v) y).toReal := rfl

/-- Bridge expressing `jsccCodewordErrProb W C v` via `InformationTheory.decoderErrProb` along any
enumeration `e : (Fin k → V) ≃ Fin M`. -/
theorem jsccCodewordErrProb_eq_decoderErrProb [Fintype Y] (W : DiscreteChannel X Y) {k n M : ℕ}
    (C : JSCCCode V X Y k n) (e : (Fin k → V) ≃ Fin M) (v : Fin k → V) :
    jsccCodewordErrProb W C v =
      InformationTheory.decoderErrProb (InformationTheory.dmcExtend n W)
        (C.encoder ∘ e.symm) (e ∘ C.decoder) (e v) := by
  classical
  rw [jsccCodewordErrProb_def, InformationTheory.decoderErrProb_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Function.comp_apply, e.apply_eq_iff_eq, e.symm_apply_apply]
  split_ifs <;> rfl

/-- Average error probability
$p_e(\mathcal{C}) = \sum_{\mathbf{v}} P_V^k(\mathbf{v})\, p_e(\mathbf{v}, \mathcal{C})$
of a JSCC code `C` for memoryless source `P_V` and channel `W`. -/
def jsccAvgErrProb [Fintype V] [Fintype Y] (P_V : PMF V) (W : DiscreteChannel X Y) {k n : ℕ}
    (C : JSCCCode V X Y k n) : ℝ :=
  ∑ v : Fin k → V, (PMF.iidPMF k P_V v).toReal * jsccCodewordErrProb W C v

/-- Definitional unfolding of `jsccAvgErrProb`. -/
lemma jsccAvgErrProb_def [Fintype V] [Fintype Y] (P_V : PMF V) (W : DiscreteChannel X Y)
    {k n : ℕ} (C : JSCCCode V X Y k n) :
    jsccAvgErrProb P_V W C =
      ∑ v : Fin k → V, (PMF.iidPMF k P_V v).toReal * jsccCodewordErrProb W C v := rfl

/-- Operational achievability of an error exponent `E : EReal` at transmission rate `t > 0` for
source `P_V` and channel `W`: for every sequence of blocklengths `(k_r, n_r)` with `n_r → ∞`
and `k_r / n_r → t`, there exist codes `C_r` of blocklengths `(k_r, n_r)` whose error probability
satisfies `p_e(C_r) ≤ exp(-n_r * E' )` eventually for every real `E' < E` (equivalently
`p_e(C_r) ≤ exp(-n_r * E + o(n_r))` for finite `E`, and `-log p_e(C_r) / n_r → ∞` for `E = ⊤`). -/
def IsAchievableJSCCExponent [Fintype V] [Fintype Y] (P_V : PMF V) (W : DiscreteChannel X Y)
    (t : ℝ) (E : EReal) : Prop :=
  ∀ (k n : ℕ → ℕ),
    (∀ r, 0 < k r) → (∀ r, 0 < n r) →
    Filter.Tendsto n Filter.atTop Filter.atTop →
    Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
    ∃ C : ∀ r, JSCCCode V X Y (k r) (n r),
      ∀ E' : ℝ, (E' : EReal) < E → ∀ᶠ r in Filter.atTop,
        jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E')

/-- Definitional unfolding of `IsAchievableJSCCExponent`. -/
lemma isAchievableJSCCExponent_def [Fintype V] [Fintype Y] (P_V : PMF V) (W : DiscreteChannel X Y)
    (t : ℝ) (E : EReal) :
    IsAchievableJSCCExponent P_V W t E =
      (∀ (k n : ℕ → ℕ),
        (∀ r, 0 < k r) → (∀ r, 0 < n r) →
        Filter.Tendsto n Filter.atTop Filter.atTop →
        Filter.Tendsto (fun r ↦ (k r : ℝ) / (n r : ℝ)) Filter.atTop (nhds t) →
        ∃ C : ∀ r, JSCCCode V X Y (k r) (n r),
          ∀ E' : ℝ, (E' : EReal) < E → ∀ᶠ r in Filter.atTop,
            jsccAvgErrProb P_V W (C r) ≤ Real.exp (-(n r : ℝ) * E')) := rfl

end JSCCOperational

end Papers.arxiv_2507_03481

end
