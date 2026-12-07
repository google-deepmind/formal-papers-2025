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

public import Papers.arxiv_2507_03481.TwoClassPartition

import Mathlib.Data.Nat.Choose.Central

/-!
# Counterexample Model for Fixed-Threshold `lem-partition` (`arXiv:2507.03481v3`)

Defines the finite-alphabet DMS `pcPV`, DMC `pcW`, and channel input pair `pcQ` used in
`PartitionCounterexample`, proves `0 < dualPartitionExp pcPV pcW 1 pcQ < ⊤` with explicit
lower bound `pcDUnif + Real.log (32 / 27) ≤ dualPartitionExp pcPV pcW 1 pcQ`, and establishes
combinatorial binomial and type-class bounds needed to refute the `hZ`-free fixed-threshold
statement of `lem-partition`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Finset InformationTheory MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2507_03481

section CounterexampleModel

/-- Biased binary memoryless source `(999/1000, 1/1000)` on `Bool`. -/
def pcPV : PMF Bool :=
  PMF.ofFintype
    (fun b ↦ if b then ((1 / 1000 : ℝ≥0) : ℝ≥0∞) else ((999 / 1000 : ℝ≥0) : ℝ≥0∞))
    (by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right Bool.false_ne_true, ← ENNReal.coe_add]
      norm_cast; norm_num)

/-- Pointwise evaluation of `pcPV` at `true`. -/
lemma pcPV_true : (pcPV true).toReal = 1 / 1000 := by
  simp [pcPV, PMF.ofFintype_apply]

/-- Pointwise evaluation of `pcPV` at `false`. -/
lemma pcPV_false : (pcPV false).toReal = 999 / 1000 := by
  simp [pcPV, PMF.ofFintype_apply]

private lemma pcPV_support : pcPV.support = Set.univ :=
  Set.eq_univ_of_forall fun b ↦ by
    rw [PMF.mem_support_iff]; cases b <;> simp [pcPV, PMF.ofFintype_apply]

private def eraseMap (u m : Fin 3 → Bool) : Fin 3 → Option Bool :=
  fun i ↦ if m i then none else some (u i)

private lemma eraseMap_inj (u : Fin 3 → Bool) : Function.Injective (eraseMap u) := by
  intro m₁ m₂ h; ext i
  have hi := congrFun h i
  cases h1 : m₁ i <;> cases h2 : m₂ i <;> simp_all [eraseMap]

/-- Disjoint-sum channel combining a noiseless binary link on `Sum.inl` and a 3-bit random-mask
binary erasure link on `Sum.inr`. -/
def pcW : DiscreteChannel (Bool ⊕ (Fin 3 → Bool)) (Bool ⊕ (Fin 3 → Option Bool))
  | Sum.inl b => PMF.pure (Sum.inl b)
  | Sum.inr u => (PMF.uniformFintype (Fin 3 → Bool)).map
      (fun m ↦ Sum.inr (fun i ↦ if m i then none else some (u i)))

/-- Target input pair: uniform on the 3-bit erasure block (`0`) and uniform on the noiseless
binary link (`1`). -/
def pcQ : Fin 2 → PMF (Bool ⊕ (Fin 3 → Bool))
  | 0 => (PMF.uniformFintype (Fin 3 → Bool)).map Sum.inr
  | 1 => (PMF.uniformFintype Bool).map Sum.inl

/-- KL divergence `D(Unif Bool ‖ pcPV)`. -/
def pcDUnif : ℝ :=
  (1 / 2 : ℝ) * Real.log 500 + (1 / 2 : ℝ) * Real.log (500 / 999)

/-- Unfolding lemma for `pcDUnif`. -/
lemma pcDUnif_def :
    pcDUnif = (1 / 2 : ℝ) * Real.log 500 + (1 / 2 : ℝ) * Real.log (500 / 999) := rfl

/-- Exact asymptotic lower bound `pcDUnif + log (32 / 27)` on `dualPartitionExp pcPV pcW 1 pcQ`. -/
def pcETrue : ℝ := pcDUnif + Real.log (32 / 27)

/-- Unfolding lemma for `pcETrue`. -/
lemma pcETrue_def : pcETrue = pcDUnif + Real.log (32 / 27) := rfl

/-- Transition probability of `pcW` on `(Sum.inl b, Sum.inl b')`. -/
lemma pcW_inl_inl (b b' : Bool) :
    pcW (Sum.inl b) (Sum.inl b') = if b' = b then 1 else 0 := by
  simp [pcW, PMF.pure_apply]

/-- Transition probability of `pcW` on `(Sum.inl b, Sum.inr f)`. -/
lemma pcW_inl_inr (b : Bool) (f : Fin 3 → Option Bool) :
    pcW (Sum.inl b) (Sum.inr f) = 0 := by
  simp [pcW, PMF.pure_apply]

/-- Transition probability of `pcW` on `(Sum.inr u, Sum.inl b)`. -/
lemma pcW_inr_inl (u : Fin 3 → Bool) (b : Bool) :
    pcW (Sum.inr u) (Sum.inl b) = 0 := by
  rw [pcW, PMF.map_apply, tsum_fintype]; simp

/-- Transition probability of `pcW` on `(Sum.inr u, Sum.inr f)`. -/
lemma pcW_inr_inr (u : Fin 3 → Bool) (f : Fin 3 → Option Bool) :
    pcW (Sum.inr u) (Sum.inr f) =
      if ∀ i : Fin 3, f i = none ∨ f i = some (u i) then (8 : ℝ≥0∞)⁻¹ else 0 := by
  rw [pcW, PMF.map_apply, tsum_fintype]
  have hcard : Fintype.card (Fin 3 → Bool) = 8 := by simp
  have hunif : ∀ m : Fin 3 → Bool, PMF.uniformFintype (Fin 3 → Bool) m = (8 : ℝ≥0∞)⁻¹ :=
    fun m ↦ by rw [PMF.uniformFintype_apply, hcard]; rfl
  simp_rw [Sum.inr.injEq]
  by_cases hf : ∀ i : Fin 3, f i = none ∨ f i = some (u i)
  · rw [ite_eq_left hf]
    let m₀ : Fin 3 → Bool := fun i ↦ (f i).isNone
    have hm₀ : f = eraseMap u m₀ := by
      ext i; dsimp only [eraseMap, m₀]
      rcases hf i with hi | hi <;> simp [hi]
    rw [Finset.sum_eq_single m₀]
    · have heq : f = fun i ↦ if m₀ i then none else some (u i) := hm₀
      rw [ite_eq_left heq, hunif]
    · intro m _ hm
      have hne : f ≠ fun i ↦ if m i then none else some (u i) := fun heq ↦
        hm (eraseMap_inj u (heq.symm.trans hm₀ : eraseMap u m = eraseMap u m₀))
      rw [ite_eq_right hne]
    · intro hm; exfalso; exact hm (Finset.mem_univ _)
  · rw [ite_eq_right hf]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hne : f ≠ fun i ↦ if m i then none else some (u i) := fun heq ↦ hf fun i ↦ by
      have hi := congrFun heq i
      cases hm : m i <;> simp [hm] at hi <;> simp [hi]
    rw [ite_eq_right hne]

/-- Evaluation of `pcQ 0` on `Sum.inr u`. -/
lemma pcQ_zero_inr (u : Fin 3 → Bool) : (pcQ 0 (Sum.inr u)).toReal = 1 / 8 := by
  change (((PMF.uniformFintype (Fin 3 → Bool)).map Sum.inr) (Sum.inr u)).toReal = 1 / 8
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single u]
  · have hcard : Fintype.card (Fin 3 → Bool) = 8 := by simp
    simp [PMF.uniformFintype_apply, hcard]
  · intro u' _ hu'; simp [hu'.symm]
  · intro hu; exact False.elim (hu (Finset.mem_univ _))

/-- Evaluation of `pcQ 0` on `Sum.inl b`. -/
lemma pcQ_zero_inl (b : Bool) : pcQ 0 (Sum.inl b) = 0 := by
  change ((PMF.uniformFintype (Fin 3 → Bool)).map Sum.inr) (Sum.inl b) = 0
  rw [PMF.map_apply, tsum_fintype]; simp

/-- Evaluation of `pcQ 1` on `Sum.inl b`. -/
lemma pcQ_one_inl (b : Bool) : (pcQ 1 (Sum.inl b)).toReal = 1 / 2 := by
  change (((PMF.uniformFintype Bool).map Sum.inl) (Sum.inl b)).toReal = 1 / 2
  rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single b]
  · simp [PMF.uniformFintype_apply]
  · intro b' _ hb'; simp [hb'.symm]
  · intro hb; exact False.elim (hb (Finset.mem_univ _))

/-- Evaluation of `pcQ 1` on `Sum.inr u`. -/
lemma pcQ_one_inr (u : Fin 3 → Bool) : pcQ 1 (Sum.inr u) = 0 := by
  change ((PMF.uniformFintype Bool).map Sum.inl) (Sum.inr u) = 0
  rw [PMF.map_apply, tsum_fintype]; simp

private lemma bhatt_inl_inl (b b' : Bool) :
    bhattacharyyaCoeff pcW (Sum.inl b) (Sum.inl b') = if b = b' then 1 else 0 := by
  rw [bhattacharyyaCoeff_def, Fintype.sum_sum_type]
  have h2 : ∑ f : Fin 3 → Option Bool, Real.sqrt
      ((pcW (Sum.inl b) (Sum.inr f)).toReal *
        (pcW (Sum.inl b') (Sum.inr f)).toReal) = 0 :=
    Finset.sum_eq_zero fun f _ ↦ by simp [pcW_inl_inr]
  rw [h2, add_zero, Fintype.sum_bool]
  cases b <;> cases b' <;> simp [pcW_inl_inl]

private lemma bhatt_inl_inr (b : Bool) (u : Fin 3 → Bool) :
    bhattacharyyaCoeff pcW (Sum.inl b) (Sum.inr u) = 0 := by
  rw [bhattacharyyaCoeff_def, Fintype.sum_sum_type]
  have h1 : ∑ b' : Bool, Real.sqrt
      ((pcW (Sum.inl b) (Sum.inl b')).toReal * (pcW (Sum.inr u) (Sum.inl b')).toReal) = 0 :=
    Finset.sum_eq_zero fun b' _ ↦ by simp [pcW_inr_inl]
  have h2 : ∑ f : Fin 3 → Option Bool, Real.sqrt
      ((pcW (Sum.inl b) (Sum.inr f)).toReal * (pcW (Sum.inr u) (Sum.inr f)).toReal) = 0 :=
    Finset.sum_eq_zero fun f _ ↦ by simp [pcW_inl_inr]
  rw [h1, h2, add_zero]

private lemma bhatt_inr_inl (u : Fin 3 → Bool) (b : Bool) :
    bhattacharyyaCoeff pcW (Sum.inr u) (Sum.inl b) = 0 := by
  rw [bhattacharyyaCoeff_comm]; exact bhatt_inl_inr b u

private lemma bhatt_inr_inr (u u' : Fin 3 → Bool) :
    bhattacharyyaCoeff pcW (Sum.inr u) (Sum.inr u') =
      ∏ i : Fin 3, (if u i = u' i then (1 : ℝ) else 1 / 2) := by
  rw [bhattacharyyaCoeff_def, Fintype.sum_sum_type]
  have h1 : ∑ b : Bool, Real.sqrt
      ((pcW (Sum.inr u) (Sum.inl b)).toReal *
        (pcW (Sum.inr u') (Sum.inl b)).toReal) = 0 :=
    Finset.sum_eq_zero fun b _ ↦ by simp [pcW_inr_inl]
  rw [h1, zero_add]
  have hterm : ∀ f : Fin 3 → Option Bool, Real.sqrt
      ((pcW (Sum.inr u) (Sum.inr f)).toReal * (pcW (Sum.inr u') (Sum.inr f)).toReal) =
      ∏ i : Fin 3,
        (if f i = none ∨ (f i = some (u i) ∧ u i = u' i) then (2 : ℝ)⁻¹ else 0) :=
    fun f ↦ by
      rw [pcW_inr_inr, pcW_inr_inr]
      have hiff : (∀ i : Fin 3, (f i = none ∨ f i = some (u i)) ∧
          (f i = none ∨ f i = some (u' i))) ↔
          ∀ i : Fin 3, f i = none ∨ (f i = some (u i) ∧ u i = u' i) := by
        refine forall_congr' fun i ↦ ?_
        cases f i with
        | none => simp
        | some b =>
            simp only [reduceCtorEq, false_or, Option.some.injEq]
            constructor <;> intro h <;> cases h <;> simp_all
      by_cases hf : ∀ i : Fin 3, f i = none ∨ (f i = some (u i) ∧ u i = u' i)
      · have h1u : ∀ i : Fin 3, f i = none ∨ f i = some (u i) := fun i ↦ (hiff.2 hf i).1
        have h2u : ∀ i : Fin 3, f i = none ∨ f i = some (u' i) := fun i ↦ (hiff.2 hf i).2
        rw [ite_eq_left h1u, ite_eq_left h2u, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
          Real.sqrt_mul_self (by norm_num)]
        symm
        calc ∏ i : Fin 3,
              (if f i = none ∨ (f i = some (u i) ∧ u i = u' i) then (2 : ℝ)⁻¹ else 0)
            = ∏ _i : Fin 3, (2 : ℝ)⁻¹ :=
              Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hf i)
          _ = 8⁻¹ := by norm_num
      · obtain ⟨i₀, hi₀⟩ := not_forall.1 hf
        have hnot : ¬ ((∀ i, f i = none ∨ f i = some (u i)) ∧
            (∀ i, f i = none ∨ f i = some (u' i))) := by
          intro h; apply hf; exact hiff.1 fun i ↦ ⟨h.1 i, h.2 i⟩
        have h0lhs : Real.sqrt
            (((if ∀ i, f i = none ∨ f i = some (u i) then (8 : ℝ≥0∞)⁻¹ else 0).toReal) *
              ((if ∀ i, f i = none ∨ f i = some (u' i) then (8 : ℝ≥0∞)⁻¹ else 0).toReal)) =
            0 := by
          rcases not_and_or.1 hnot with h | h
          · rw [ite_eq_right h, ENNReal.toReal_zero, zero_mul, Real.sqrt_zero]
          · rw [ite_eq_right h, ENNReal.toReal_zero, mul_zero, Real.sqrt_zero]
        rw [h0lhs]
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)).symm
  simp_rw [hterm]
  rw [← Fintype.prod_sum
    (fun (i : Fin 3) (b : Option Bool) ↦
      if b = none ∨ (b = some (u i) ∧ u i = u' i) then (2 : ℝ)⁻¹ else 0)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_option, Fintype.sum_bool]
  cases h1 : u i <;> cases h2 : u' i <;> norm_num

private lemma bhatt_inr_ge_eighth (u u' : Fin 3 → Bool) :
    (1 / 8 : ℝ) ≤ bhattacharyyaCoeff pcW (Sum.inr u) (Sum.inr u') := by
  rw [bhatt_inr_inr, Fin.prod_univ_three]
  have h : ∀ i : Fin 3, (1 / 2 : ℝ) ≤ if u i = u' i then (1 : ℝ) else 1 / 2 := fun i ↦ by
    split_ifs <;> norm_num
  have h01 : (1 / 4 : ℝ) ≤ (if u 0 = u' 0 then (1 : ℝ) else 1 / 2) *
      (if u 1 = u' 1 then (1 : ℝ) else 1 / 2) :=
    calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul (h 0) (h 1) (by norm_num) (by linarith [h 0])
  calc (1 / 8 : ℝ) = (1 / 4) * (1 / 2) := by norm_num
    _ ≤ _ := mul_le_mul h01 (h 2) (by norm_num) (by linarith [h01])

private lemma exPrime_Q0_one_ge : Real.log (64 / 27) ≤ exPrime pcW (pcQ 0) 1 := by
  rw [← EReal.coe_le_coe_iff, coe_exPrime_eq_iInf pcW (pcQ 0) one_pos]
  refine le_iInf fun Q' ↦ ?_
  let s : ℝ := ∑ u' : Fin 3 → Bool, (Q' (Sum.inr u')).toReal
  have hs_le : s ≤ 1 := by
    calc s ≤ ∑ x : Bool ⊕ (Fin 3 → Bool), (Q' x).toReal :=
          (Finset.sum_le_sum (fun u' _ ↦ le_rfl)).trans (by
            rw [Fintype.sum_sum_type]; exact le_add_of_nonneg_left
              (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg))
      _ = 1 := Q'.sum_toReal_eq_one
  by_cases hs0 : s = 0
  · have hq0 : ∀ u' : Fin 3 → Bool, (Q' (Sum.inr u')).toReal = 0 := fun u' ↦
      le_antisymm ((Finset.single_le_sum (f := fun u'' : Fin 3 → Bool ↦ (Q' (Sum.inr u'')).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ u')).trans hs0.le)
        ENNReal.toReal_nonneg
    have hfail : ¬ ∀ x ∈ (pcQ 0).support, 0 < ∑ x' : Bool ⊕ (Fin 3 → Bool), (Q' x').toReal *
        (bhattacharyyaCoeff pcW x x') ^ (1 / (1 : ℝ)) := fun h ↦ by
      have hmem : Sum.inr (fun _ : Fin 3 ↦ false) ∈ (pcQ 0).support := by
        rw [PMF.mem_support_iff]; intro h0
        have h1 := pcQ_zero_inr (fun _ : Fin 3 ↦ false)
        rw [h0, ENNReal.toReal_zero] at h1; norm_num at h1
      have hpos := h _ hmem
      rw [Fintype.sum_sum_type] at hpos
      have hzero1 : ∑ b : Bool, (Q' (Sum.inl b)).toReal *
          (bhattacharyyaCoeff pcW (Sum.inr fun _ ↦ false) (Sum.inl b)) ^ (1 / (1 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [bhatt_inr_inl]
      have hzero2 : ∑ u' : Fin 3 → Bool, (Q' (Sum.inr u')).toReal *
          (bhattacharyyaCoeff pcW (Sum.inr fun _ ↦ false) (Sum.inr u')) ^ (1 / (1 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun u' _ ↦ by simp [hq0 u']
      linarith
    rw [exPrimeAux_def, ite_eq_right hfail]; exact le_top
  · have hs_pos : 0 < s := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
      (Ne.symm hs0)
    let a : (Fin 3 → Bool) → ℝ := fun u ↦
      ∑ u' : Fin 3 → Bool,
        (Q' (Sum.inr u')).toReal * bhattacharyyaCoeff pcW (Sum.inr u) (Sum.inr u')
    have ha_pos : ∀ u : Fin 3 → Bool, 0 < a u := fun u ↦ by
      have h1 : (1 / 8 : ℝ) * s ≤ a u := by
        dsimp only [a, s]; rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun u' _ ↦ ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (bhatt_inr_ge_eighth u u') ENNReal.toReal_nonneg
      linarith
    have hsum_inr : ∀ u : Fin 3 → Bool, ∑ x' : Bool ⊕ (Fin 3 → Bool), (Q' x').toReal *
        (bhattacharyyaCoeff pcW (Sum.inr u) x') ^ (1 / (1 : ℝ)) = a u := fun u ↦ by
      rw [Fintype.sum_sum_type]
      have h0 : ∑ b : Bool, (Q' (Sum.inl b)).toReal *
          (bhattacharyyaCoeff pcW (Sum.inr u) (Sum.inl b)) ^ (1 / (1 : ℝ)) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [bhatt_inr_inl]
      rw [h0, zero_add]; refine Finset.sum_congr rfl fun u' _ ↦ by simp
    have hpos_all : ∀ x ∈ (pcQ 0).support, 0 < ∑ x' : Bool ⊕ (Fin 3 → Bool), (Q' x').toReal *
        (bhattacharyyaCoeff pcW x x') ^ (1 / (1 : ℝ)) := by
      rintro (b | u) hx
      · exfalso; exact hx (pcQ_zero_inl b)
      · rw [hsum_inr u]; exact ha_pos u
    rw [exPrimeAux_of_pos pcW (pcQ 0) Q' 1 hpos_all, EReal.coe_le_coe_iff]
    have hcol : ∀ u' : Fin 3 → Bool,
        (1 / 8 : ℝ) * ∑ u : Fin 3 → Bool, bhattacharyyaCoeff pcW (Sum.inr u) (Sum.inr u') =
          27 / 64 := fun u' ↦ by
      simp_rw [bhatt_inr_inr]
      rw [← Fintype.prod_sum (fun (i : Fin 3) (b : Bool) ↦ if b = u' i then (1 : ℝ) else 1 / 2)]
      have hprod : (∏ i : Fin 3, ∑ b : Bool, (if b = u' i then (1 : ℝ) else 1 / 2)) =
          27 / 8 := by
        have hfac : ∀ i : Fin 3, (∑ b : Bool, (if b = u' i then (1 : ℝ) else 1 / 2)) = 3 / 2 :=
          fun i ↦ by rw [Fintype.sum_bool]; cases u' i <;> norm_num
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; norm_num
      rw [hprod]; norm_num
    have havg : (1 / 8 : ℝ) * ∑ u : Fin 3 → Bool, a u ≤ 27 / 64 := by
      calc (1 / 8 : ℝ) * ∑ u : Fin 3 → Bool, a u
          = ∑ u' : Fin 3 → Bool, (Q' (Sum.inr u')).toReal *
              ((1 / 8 : ℝ) * ∑ u : Fin 3 → Bool,
                bhattacharyyaCoeff pcW (Sum.inr u) (Sum.inr u')) := by
              dsimp only [a]; rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u' _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun u _ ↦ by ring
        _ = (27 / 64 : ℝ) * s := by
            simp_rw [hcol, ← Finset.sum_mul]; dsimp only [s]; ring
        _ ≤ 27 / 64 := by nlinarith
    have hlog : (1 / 8 : ℝ) * ∑ u : Fin 3 → Bool, Real.log (a u) ≤ Real.log (27 / 64) := by
      have hpt : ∀ u : Fin 3 → Bool,
          Real.log (a u) ≤ Real.log (27 / 64) + a u / (27 / 64) - 1 := fun u ↦ by
        have h := Real.log_le_sub_one_of_pos (div_pos (ha_pos u) (by norm_num : (0 : ℝ) < 27 / 64))
        rw [Real.log_div (ha_pos u).ne' (by norm_num)] at h; linarith
      calc (1 / 8 : ℝ) * ∑ u : Fin 3 → Bool, Real.log (a u)
          ≤ (1 / 8 : ℝ) * ∑ u : Fin 3 → Bool, (Real.log (27 / 64) + a u / (27 / 64) - 1) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hpt u) (by norm_num)
        _ = Real.log (27 / 64) + ((1 / 8 : ℝ) * ∑ u : Fin 3 → Bool, a u) / (27 / 64) - 1 := by
            have hcard : (Finset.univ : Finset (Fin 3 → Bool)).card = 8 := by simp
            simp_rw [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
              ← Finset.sum_div]; ring
        _ ≤ Real.log (27 / 64) := by linarith
    have hsum_eq : -1 * ∑ x : Bool ⊕ (Fin 3 → Bool), (pcQ 0 x).toReal *
          Real.log (∑ x' : Bool ⊕ (Fin 3 → Bool), (Q' x').toReal *
            (bhattacharyyaCoeff pcW x x') ^ (1 / (1 : ℝ))) =
        -((1 / 8 : ℝ) * ∑ u : Fin 3 → Bool, Real.log (a u)) := by
      rw [Fintype.sum_sum_type]
      have h0 : ∑ b : Bool, (pcQ 0 (Sum.inl b)).toReal *
          Real.log (∑ x' : Bool ⊕ (Fin 3 → Bool), (Q' x').toReal *
            (bhattacharyyaCoeff pcW (Sum.inl b) x') ^ (1 / (1 : ℝ))) = 0 :=
        Finset.sum_eq_zero fun b _ ↦ by simp [pcQ_zero_inl b]
      rw [h0, zero_add]
      simp_rw [pcQ_zero_inr, hsum_inr, ← Finset.mul_sum]; ring
    rw [hsum_eq, show Real.log (64 / 27) = -Real.log (27 / 64) by rw [← Real.log_inv]; norm_num]
    linarith

private lemma exPrime_Q1_ge (ρ : ℝ) (hρ : 0 < ρ) : ρ * Real.log 2 ≤ exPrime pcW (pcQ 1) ρ := by
  rw [← EReal.coe_le_coe_iff, coe_exPrime_eq_iInf pcW (pcQ 1) hρ]
  refine le_iInf fun Q' ↦ ?_
  have hsum_inl : ∀ b : Bool, ∑ x' : Bool ⊕ (Fin 3 → Bool), (Q' x').toReal *
      (bhattacharyyaCoeff pcW (Sum.inl b) x') ^ (1 / ρ) = (Q' (Sum.inl b)).toReal := fun b ↦ by
    rw [Fintype.sum_sum_type]
    have hne : ρ⁻¹ ≠ 0 := inv_ne_zero hρ.ne'
    have h0 : ∑ u : Fin 3 → Bool, (Q' (Sum.inr u)).toReal *
        (bhattacharyyaCoeff pcW (Sum.inl b) (Sum.inr u)) ^ (1 / ρ) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by rw [bhatt_inl_inr, one_div, Real.zero_rpow hne, mul_zero]
    rw [h0, add_zero, Fintype.sum_bool]
    cases b <;> simp [bhatt_inl_inl, hne]
  by_cases hpos : (0 < (Q' (Sum.inl false)).toReal) ∧ (0 < (Q' (Sum.inl true)).toReal)
  · have hpos_all : ∀ x ∈ (pcQ 1).support, 0 < ∑ x' : Bool ⊕ (Fin 3 → Bool), (Q' x').toReal *
        (bhattacharyyaCoeff pcW x x') ^ (1 / ρ) := by
      rintro (b | u) hx
      · rw [hsum_inl b]; cases b <;> [exact hpos.1; exact hpos.2]
      · exfalso; exact hx (pcQ_one_inr u)
    rw [exPrimeAux_of_pos pcW (pcQ 1) Q' ρ hpos_all, EReal.coe_le_coe_iff, Fintype.sum_sum_type]
    have h0 : ∑ u : Fin 3 → Bool, (pcQ 1 (Sum.inr u)).toReal *
        Real.log (∑ x' : Bool ⊕ (Fin 3 → Bool), (Q' x').toReal *
          (bhattacharyyaCoeff pcW (Sum.inr u) x') ^ (1 / ρ)) = 0 :=
      Finset.sum_eq_zero fun u _ ↦ by simp [pcQ_one_inr u]
    rw [h0, add_zero, Fintype.sum_bool, hsum_inl false, hsum_inl true,
      pcQ_one_inl false, pcQ_one_inl true]
    have hsum_q : (Q' (Sum.inl false)).toReal + (Q' (Sum.inl true)).toReal ≤ 1 := by
      have htot := Q'.sum_toReal_eq_one
      rw [Fintype.sum_sum_type, Fintype.sum_bool] at htot
      linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin 3 → Bool)))
        (f := fun u ↦ (Q' (Sum.inr u)).toReal) fun _ _ ↦ ENNReal.toReal_nonneg]
    have hprod_le : (Q' (Sum.inl false)).toReal * (Q' (Sum.inl true)).toReal ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((Q' (Sum.inl false)).toReal - (Q' (Sum.inl true)).toReal)]
    have hlog_le : Real.log ((Q' (Sum.inl false)).toReal * (Q' (Sum.inl true)).toReal) ≤
        -2 * Real.log 2 := by
      calc Real.log ((Q' (Sum.inl false)).toReal * (Q' (Sum.inl true)).toReal)
          ≤ Real.log (1 / 4) := Real.log_le_log (mul_pos hpos.1 hpos.2) hprod_le
        _ = -2 * Real.log 2 := by
            rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    rw [Real.log_mul hpos.1.ne' hpos.2.ne'] at hlog_le
    nlinarith
  · have hfail : ¬ ∀ x ∈ (pcQ 1).support, 0 < ∑ x' : Bool ⊕ (Fin 3 → Bool), (Q' x').toReal *
        (bhattacharyyaCoeff pcW x x') ^ (1 / ρ) := fun h ↦ by
      have hmem : ∀ b : Bool, Sum.inl b ∈ (pcQ 1).support := fun b ↦ by
        rw [PMF.mem_support_iff]; intro h0
        have h1 := pcQ_one_inl b; rw [h0, ENNReal.toReal_zero] at h1; norm_num at h1
      exact hpos ⟨hsum_inl false ▸ h _ (hmem false), hsum_inl true ▸ h _ (hmem true)⟩
    rw [exPrimeAux_def, ite_eq_right hfail]; exact le_top

/-- Exact asymptotic lower bound `pcETrue ≤ dualPartitionExp pcPV pcW 1 pcQ`. -/
lemma dualPartitionExp_pc_ge : ((pcETrue : ℝ) : EReal) ≤ dualPartitionExp pcPV pcW 1 pcQ := by
  let f : ℝ → ℝ := fun M ↦
    (M / (M + 1)) * Real.log (64 / 27) + (M ^ 2 / (M + 1)) * Real.log 2 -
      sourceExpGallager M pcPV
  have hf_le : ∀ M : ℝ, 2 ≤ M → (f M : EReal) ≤ dualPartitionExp pcPV pcW 1 pcQ := fun M hM ↦ by
    let θ : ℝ := 1 / (M + 1)
    have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by linarith)).2 (by linarith)⟩
    have hcomb : (1 - θ) * 1 + θ * M ^ 2 = M := by
      dsimp only [θ]; field_simp [show M + 1 ≠ 0 by linarith]; ring
    have hch :
        ((M / (M + 1) * Real.log (64 / 27) + M ^ 2 / (M + 1) * Real.log 2 : ℝ) : EReal) ≤
          exPrimeOverline pcW pcQ M := by
      rw [exPrimeOverline_eq_concaveHullIciOne pcW pcQ (by linarith)]
      have hpt : (1 - θ) * exPrime pcW (pcQ 0) 1 + θ * exPrime pcW (pcQ 1) (M ^ 2) ≤
          (1 - θ) * exPrimeFamily pcW pcQ 1 + θ * exPrimeFamily pcW pcQ (M ^ 2) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (exPrime_le_exPrimeFamily pcW pcQ 1 0) (sub_nonneg.2 hθ.2))
          (mul_le_mul_of_nonneg_left (exPrime_le_exPrimeFamily pcW pcQ (M ^ 2) 1) hθ.1)
      have h1 : M / (M + 1) * Real.log (64 / 27) + M ^ 2 / (M + 1) * Real.log 2 ≤
          (1 - θ) * exPrime pcW (pcQ 0) 1 + θ * exPrime pcW (pcQ 1) (M ^ 2) := by
        have h0 := exPrime_Q0_one_ge
        have h1' := exPrime_Q1_ge (M ^ 2) (by positivity)
        have h1mt : 1 - θ = M / (M + 1) := by
          dsimp only [θ]; field_simp [show M + 1 ≠ 0 by linarith]; ring
        have hθ_eq : θ * M ^ 2 = M ^ 2 / (M + 1) := by dsimp only [θ]; ring
        have hm0 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ M / (M + 1) by positivity)
        have hm1 := mul_le_mul_of_nonneg_left h1' hθ.1
        rw [h1mt]
        linarith [show θ * (M ^ 2 * Real.log 2) = (M ^ 2 / (M + 1)) * Real.log 2 by
          rw [← mul_assoc, hθ_eq]]
      have hsup := le_iSup (fun p : {p : (ℝ × ℝ) × ℝ // 1 ≤ p.1.1 ∧ p.1.1 ≤ M ∧ M ≤ p.1.2 ∧
          p.2 ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - p.2) * p.1.1 + p.2 * p.1.2 = M} ↦
        (((1 - p.1.2) * exPrimeFamily pcW pcQ p.1.1.1 +
          p.1.2 * exPrimeFamily pcW pcQ p.1.1.2 : ℝ) : EReal))
        ⟨((1, M ^ 2), θ), le_rfl, by linarith, by nlinarith, hθ, hcomb⟩
      rw [concaveHullIciOne_eq_iSup_two_point (exPrimeFamily pcW pcQ) (by linarith)]
      exact (EReal.coe_le_coe_iff.2 (h1.trans hpt)).trans hsup
    have hf_eq : f M = M / (M + 1) * Real.log (64 / 27) + M ^ 2 / (M + 1) * Real.log 2 -
        1 * sourceExpGallager M pcPV := by dsimp only [f]; ring
    rw [hf_eq, EReal.coe_sub]
    refine (EReal.sub_le_sub hch le_rfl).trans ?_
    exact (dualPartitionExp_def pcPV pcW 1 pcQ).symm ▸ le_iSup (fun l : {l : ℝ // 1 ≤ l} ↦
      exPrimeOverline pcW pcQ l.1 - ((1 * sourceExpGallager l.1 pcPV : ℝ) : EReal)) ⟨M, by linarith⟩
  have hlim_src := tendsto_sourceExpGallager_sub_mul_log_card_support pcPV
  have hncard : pcPV.support.ncard = 2 := by
    rw [pcPV_support, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hind : ((2 : ℕ) : ℝ)⁻¹ *
      ∑ v : Bool, pcPV.support.indicator (fun v ↦ Real.log (pcPV v).toReal) v =
      -(pcDUnif + Real.log 2) := by
    rw [pcPV_support, Fintype.sum_bool]
    simp only [Set.indicator_univ, pcPV_true, pcPV_false]
    dsimp only [pcDUnif]
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one,
      show (1000 : ℝ) = 2 * 500 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [hncard, hind] at hlim_src
  have hf_tend : Filter.Tendsto f Filter.atTop (nhds pcETrue) := by
    have hM1 : Filter.Tendsto (fun M : ℝ ↦ M / (M + 1)) Filter.atTop (nhds 1) := by
      have h0 : Filter.Tendsto (fun M : ℝ ↦ 1 / (M + 1)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
      refine (by simpa using tendsto_const_nhds.sub h0 :
        Filter.Tendsto (fun M : ℝ ↦ 1 - 1 / (M + 1)) Filter.atTop (nhds 1)).congr' ?_
      filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
      field_simp [show M + 1 ≠ 0 by linarith]; ring
    have hterm1 := hM1.mul_const (Real.log (32 / 27))
    have hterm2 := hlim_src.neg.sub_const (Real.log 2)
    have hsum := hterm1.add hterm2
    have heq_lim : 1 * Real.log (32 / 27) + (-(-(pcDUnif + Real.log 2)) - Real.log 2) =
        pcETrue := by dsimp only [pcETrue]; ring
    rw [heq_lim] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with M hM
    have hlog_eq : Real.log (64 / 27) - Real.log 2 = Real.log (32 / 27) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    dsimp only [f]; rw [← hlog_eq]; field_simp [show M + 1 ≠ 0 by linarith]; ring
  by_cases htop : dualPartitionExp pcPV pcW 1 pcQ = ⊤
  · rw [htop]; exact le_top
  · have hbot : dualPartitionExp pcPV pcW 1 pcQ ≠ ⊥ :=
      (lt_of_lt_of_le (EReal.bot_lt_coe (f 2)) (hf_le 2 le_rfl)).ne'
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt_ev : ∀ᶠ M in Filter.atTop, pcETrue - ε < f M :=
      hf_tend.eventually (lt_mem_nhds (by linarith))
    obtain ⟨M, hMf, hM2⟩ := (hlt_ev.and (Filter.eventually_ge_atTop (2 : ℝ))).exists
    have hle := hf_le M hM2
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hle
    linarith

/-- Non-degeneracy and finiteness: `0 < dualPartitionExp pcPV pcW 1 pcQ < ⊤`. -/
lemma dualPartitionExp_pc_pos_and_lt_top :
    (0 : EReal) < dualPartitionExp pcPV pcW 1 pcQ ∧
      dualPartitionExp pcPV pcW 1 pcQ < ⊤ := by
  classical
  have hD_pos : 0 < pcDUnif := by
    dsimp only [pcDUnif]
    have h1 : (500 : ℝ) * (500 / 999) > 1 := by norm_num
    have hlog := Real.log_pos h1
    rw [Real.log_mul (by norm_num) (by norm_num)] at hlog; linarith
  have h32 : 0 < Real.log (32 / 27) := Real.log_pos (by norm_num)
  have hE_pos : 0 < pcETrue := by dsimp only [pcETrue]; linarith
  have hpos : (0 : EReal) < dualPartitionExp pcPV pcW 1 pcQ :=
    (EReal.coe_lt_coe_iff.2 hE_pos).trans_le dualPartitionExp_pc_ge
  have hlt_top : dualPartitionExp pcPV pcW 1 pcQ < ⊤ := by
    rw [← primalPartitionExp_eq_dualPartitionExp pcPV pcW one_pos (by decide : 0 < 2) pcQ,
      primalPartitionExp_def]
    refine (iInf_le _ (Real.log 2)).trans_lt ?_
    have hsrc_lt : sourceExponent (Real.log 2 / 1) pcPV < ⊤ := by
      refine sourceExponent_lt_top_of_le pcPV ?_
      rw [div_one, pcPV_support, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
      exact le_rfl
    let P_prod0 : PMF ((Bool ⊕ (Fin 3 → Bool)) × (Bool ⊕ (Fin 3 → Bool))) :=
      PMF.ofFintype (fun z ↦ pcQ 0 z.1 * pcQ 0 z.2) (by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum, (tsum_fintype _).symm.trans (pcQ 0).tsum_coe, mul_one]
        exact (tsum_fintype _).symm.trans (pcQ 0).tsum_coe)
    have hfst0 : P_prod0.map Prod.fst = pcQ 0 := PMF.ext fun x ↦ by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, P_prod0, PMF.ofFintype_apply, ← Finset.mul_sum,
          (tsum_fintype _).symm.trans (pcQ 0).tsum_coe, mul_one]
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (Ne.symm ha)
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    have hsnd0 : P_prod0.map Prod.snd = pcQ 0 := PMF.ext fun x' ↦ by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      dsimp only
      refine (Finset.sum_congr rfl (g := fun a ↦ P_prod0 (a, x')) fun a _ ↦ ?_).trans ?_
      · exact (Finset.sum_eq_single x' (fun b _ hb ↦ ite_eq_right (Ne.symm hb))
          (fun hx ↦ False.elim (hx (Finset.mem_univ _)))).trans (ite_eq_left rfl)
      · simp only [P_prod0, PMF.ofFintype_apply, ← Finset.sum_mul,
          (tsum_fintype _).symm.trans (pcQ 0).tsum_coe, one_mul]
    have hadm0 : P_prod0 ∈ admissibleJointSet pcW (pcQ 0) := ⟨hfst0, fun x x' hne ↦ by
      rcases x with b | u <;> rcases x' with b' | u'
      · exfalso; apply hne; simp [P_prod0, PMF.ofFintype_apply, pcQ_zero_inl b]
      · exfalso; apply hne; simp [P_prod0, PMF.ofFintype_apply, pcQ_zero_inl b]
      · exfalso; apply hne; simp [P_prod0, PMF.ofFintype_apply, pcQ_zero_inl b']
      · exact ne_of_gt (lt_of_lt_of_le (by norm_num) (bhatt_inr_ge_eighth u u'))⟩
    have hmi0 : pmfMutualInfo P_prod0 = 0 := by
      rw [pmfMutualInfo_def, hfst0, hsnd0, show (fun z ↦ (P_prod0 z).toReal) =
          fun z ↦ (pcQ 0 z.1).toReal * (pcQ 0 z.2).toReal from funext fun z ↦ by
        change (pcQ 0 z.1 * pcQ 0 z.2).toReal = _; rw [ENNReal.toReal_mul], discreteKLDiv_self]
    have hEx0_lt : exExPrime pcW (pcQ 0) (Real.log 2) < ⊤ := by
      rw [exExPrime_def]
      exact (iInf_le (fun P : {P : PMF ((Bool ⊕ (Fin 3 → Bool)) × (Bool ⊕ (Fin 3 → Bool))) //
          P ∈ admissibleJointSet pcW (pcQ 0) ∧ pmfMutualInfo P ≤ Real.log 2} ↦
        (((∑ x, ∑ x', (P.1 (x, x')).toReal * bhattacharyyaDist pcW x x') +
          pmfMutualInfo P.1 - Real.log 2 : ℝ) : EReal))
        ⟨P_prod0, hadm0, hmi0 ▸ (Real.log_pos (by norm_num)).le⟩).trans_lt (EReal.coe_lt_top _)
    let P_diag1 : PMF ((Bool ⊕ (Fin 3 → Bool)) × (Bool ⊕ (Fin 3 → Bool))) :=
      PMF.ofFintype (fun z ↦ if z.1 = z.2 then pcQ 1 z.1 else 0) (by
        rw [Fintype.sum_prod_type]
        have heq : ∑ x, ∑ x', (if (x, x').1 = (x, x').2 then pcQ 1 (x, x').1 else 0) =
            ∑ x, pcQ 1 x :=
          Finset.sum_congr rfl fun x _ ↦ (Finset.sum_eq_single x (fun b _ hb ↦ by simp [hb.symm])
            (fun hx ↦ False.elim (hx (Finset.mem_univ _)))).trans (by simp)
        rw [heq]; exact (tsum_fintype _).symm.trans (pcQ 1).tsum_coe)
    have hfst1 : P_diag1.map Prod.fst = pcQ 1 := PMF.ext fun x ↦ by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        exact (Finset.sum_eq_single x (fun b _ hb ↦ by
            simp [P_diag1, PMF.ofFintype_apply, hb.symm])
          (fun hx ↦ False.elim (hx (Finset.mem_univ _)))).trans (by
            simp [P_diag1, PMF.ofFintype_apply])
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right (Ne.symm ha)
      · intro hx; exact False.elim (hx (Finset.mem_univ _))
    have hadm1 : P_diag1 ∈ admissibleJointSet pcW (pcQ 1) := ⟨hfst1, fun x x' hne ↦ by
      by_cases hxx : x = x'
      · subst hxx; rw [InformationTheory.bhattacharyyaCoeff_self]; exact one_ne_zero
      · exact False.elim (hne (by simp [P_diag1, hxx]))⟩
    have hmi1 : pmfMutualInfo P_diag1 ≤ Real.log 2 := by
      have hs1 := pmfMutualInfo_le_entropy_left P_diag1
      have hH1 : pmfShannonEntropyReal (pcQ 1) = Real.log 2 := by
        rw [pmfShannonEntropyReal_def, Fintype.sum_sum_type]
        have h0 : ∑ u : Fin 3 → Bool, Real.negMulLog (pcQ 1 (Sum.inr u)).toReal = 0 :=
          Finset.sum_eq_zero fun u _ ↦ by simp [pcQ_one_inr u]
        rw [h0, add_zero, Fintype.sum_bool, pcQ_one_inl, pcQ_one_inl]
        simp [Real.negMulLog, Real.log_inv]; ring
      linarith [hfst1 ▸ hs1]
    have hEx1_lt : exExPrime pcW (pcQ 1) (Real.log 2) < ⊤ := by
      rw [exExPrime_def]
      exact (iInf_le (fun P : {P : PMF ((Bool ⊕ (Fin 3 → Bool)) × (Bool ⊕ (Fin 3 → Bool))) //
          P ∈ admissibleJointSet pcW (pcQ 1) ∧ pmfMutualInfo P ≤ Real.log 2} ↦
        (((∑ x, ∑ x', (P.1 (x, x')).toReal * bhattacharyyaDist pcW x x') +
          pmfMutualInfo P.1 - Real.log 2 : ℝ) : EReal))
        ⟨P_diag1, hadm1, hmi1⟩).trans_lt (EReal.coe_lt_top _)
    have hmax : (⨆ c : Fin 2, exExPrime pcW (pcQ c) (Real.log 2)) =
        max (exExPrime pcW (pcQ 0) (Real.log 2)) (exExPrime pcW (pcQ 1) (Real.log 2)) :=
      le_antisymm
        (iSup_le fun c ↦ by fin_cases c <;> [exact le_max_left _ _; exact le_max_right _ _])
        (max_le (le_iSup (fun c : Fin 2 ↦ exExPrime pcW (pcQ c) (Real.log 2)) 0)
          (le_iSup (fun c : Fin 2 ↦ exExPrime pcW (pcQ c) (Real.log 2)) 1))
    have hsup_lt : (⨆ c : Fin 2, exExPrime pcW (pcQ c) (Real.log 2)) < ⊤ :=
      hmax ▸ max_lt hEx0_lt hEx1_lt
    rw [EReal.coe_one, one_mul]
    exact EReal.add_lt_top hsrc_lt.ne hsup_lt.ne
  exact ⟨hpos, hlt_top⟩

end CounterexampleModel

section BinomialAndTypeBounds

/-- Exact cardinality of the binary type class of weight `c ≤ k`. -/
lemma card_typeClassFin_bool_empType {k c : ℕ} (hk : 0 < k) (hc : c ≤ k) :
    (typeClassFin hk (empType hk (fun j : Fin k ↦ decide (j.1 < c)))).card = Nat.choose k c := by
  let P := empType hk (fun j : Fin k ↦ decide (j.1 < c))
  have hc_base : (Finset.univ.filter fun j : Fin k ↦ decide (j.1 < c) = true).card = c := by
    refine (Finset.card_bij (fun (t : Fin c) _ ↦ (⟨t.1, lt_of_lt_of_le t.2 hc⟩ : Fin k))
      (fun t _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [t.2]⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)) fun j hj ↦ ?_).symm.trans
      (Finset.card_fin c)
    have hjc : j.1 < c := by simpa using (Finset.mem_filter.1 hj).2
    exact ⟨⟨j.1, hjc⟩, Finset.mem_univ _, Fin.ext rfl⟩
  conv_rhs =>
    rw [← Fintype.card_fin k, ← Finset.card_univ,
      ← Finset.card_powersetCard c (Finset.univ : Finset (Fin k))]
  refine Finset.card_bij (fun v _ ↦ Finset.univ.filter fun j : Fin k ↦ v j = true)
    (fun v hv ↦ ?_) (fun v₁ _ v₂ _ heq ↦ ?_) (fun A hA ↦ ?_)
  · rw [mem_typeClassFin_iff] at hv
    refine Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, ?_⟩
    rw [count_eq_of_empType_eq hk hv true, hc_base]
  · ext j
    have hmem := congrArg (j ∈ ·) heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    cases hv1 : v₁ j <;> cases hv2 : v₂ j <;> simp_all
  · obtain ⟨_, hAc⟩ := Finset.mem_powersetCard.1 hA
    let v : Fin k → Bool := fun j ↦ decide (j ∈ A)
    have hcnt : (Finset.univ.filter fun j : Fin k ↦ v j = true).card = c := by
      have hset : (Finset.univ.filter fun j : Fin k ↦ v j = true) = A := by
        ext j; simp [v]
      rw [hset, hAc]
    refine ⟨v, (mem_typeClassFin_iff hk P v).2 (PMF.ext fun b ↦ ?_), by ext j; simp [v]⟩
    refine (ENNReal.toReal_eq_toReal_iff' ((empType hk v).apply_ne_top b) (P.apply_ne_top b)).1 ?_
    have htrue : (empType hk v true).toReal = (P true).toReal := by
      rw [toReal_empType_apply, toReal_empType_apply, hcnt, hc_base]
    cases b
    · have hs1 := (empType hk v).sum_toReal_eq_one
      have hs2 := P.sum_toReal_eq_one
      rw [Fintype.sum_bool] at hs1 hs2; linarith
    · exact htrue

/-- Exact probability of a length-`k` word of weight `c ≤ k` under `PMF.iidPMF k pcPV`. -/
lemma toReal_iidPMF_pcPV {k c : ℕ} (hk : 0 < k) (hc : c ≤ k) {v : Fin k → Bool}
    (hv : v ∈ typeClassFin hk (empType hk (fun j : Fin k ↦ decide (j.1 < c)))) :
    (PMF.iidPMF k pcPV v).toReal =
      (1 / 1000 : ℝ) ^ c * (999 / 1000 : ℝ) ^ (k - c) := by
  have hbase : (Finset.univ.filter fun j : Fin k ↦ decide (j.1 < c) = true).card = c := by
    refine (Finset.card_bij (fun (t : Fin c) _ ↦ (⟨t.1, lt_of_lt_of_le t.2 hc⟩ : Fin k))
      (fun t _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [t.2]⟩)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)) fun j hj ↦ ?_).symm.trans
      (Finset.card_fin c)
    have hjc : j.1 < c := by simpa using (Finset.mem_filter.1 hj).2
    exact ⟨⟨j.1, hjc⟩, Finset.mem_univ _, Fin.ext rfl⟩
  rw [mem_typeClassFin_iff] at hv
  have ht : (Finset.univ.filter fun j : Fin k ↦ v j = true).card = c :=
    (count_eq_of_empType_eq hk hv true).trans hbase
  have hf : (Finset.univ.filter fun j : Fin k ↦ v j = false).card = k - c := by
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin k ↦ v j = true)
        (Finset.univ.filter fun j : Fin k ↦ v j = false) :=
      Finset.disjoint_left.2 fun _ h1 h2 ↦ by
        have := ((Finset.mem_filter.1 h1).2).symm.trans (Finset.mem_filter.1 h2).2
        simp at this
    have hunion : (Finset.univ.filter fun j : Fin k ↦ v j = true) ∪
        (Finset.univ.filter fun j : Fin k ↦ v j = false) = Finset.univ := by
      ext j; simp
    have hsum := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, ht] at hsum; omega
  rw [toReal_iidPMF_eq_prod_pow_count, Fintype.prod_bool, ht, hf, pcPV_true, pcPV_false]

/-- Central binomial lower bound `2^(2m) ≤ (2m + 1) * Nat.centralBinom m`. -/
lemma two_pow_le_mul_centralBinom (m : ℕ) :
    2 ^ (2 * m) ≤ (2 * m + 1) * Nat.centralBinom m := by
  have h1 := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
  rwa [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul] at h1

/-- Wallis-type upper bound `(Nat.centralBinom m)^2 * (2m + 1) ≤ 16^m`. -/
lemma sq_centralBinom_mul_le_pow (m : ℕ) :
    (Nat.centralBinom m) ^ 2 * (2 * m + 1) ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrec := Nat.succ_mul_centralBinom_succ m
    have hmul : (m + 1) ^ 2 * (Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1) =
        4 * (2 * m + 1) * (2 * m + 3) * ((Nat.centralBinom m) ^ 2 * (2 * m + 1)) := by
      calc (m + 1) ^ 2 * (Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1)
          = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (2 * m + 3) := by ring
        _ = (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (2 * m + 3) := by rw [hrec]
        _ = 4 * (2 * m + 1) * (2 * m + 3) * ((Nat.centralBinom m) ^ 2 * (2 * m + 1)) := by ring
    have h4 : 4 * (2 * m + 1) * (2 * m + 3) ≤ 16 * (m + 1) ^ 2 := by nlinarith
    have hle : (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1)) ≤
        (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1))
          = (m + 1) ^ 2 * (Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1) := by ring
        _ = 4 * (2 * m + 1) * (2 * m + 3) * ((Nat.centralBinom m) ^ 2 * (2 * m + 1)) := hmul
        _ ≤ (16 * (m + 1) ^ 2) * (16 ^ m) := Nat.mul_le_mul h4 ih
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by rw [pow_succ']; ring
    exact Nat.le_of_mul_le_mul_left hle (pow_pos (Nat.succ_pos m) 2)

/-- Small-weight binomial bound `(Nat.choose N m)^5 < 2^(4N)` when `5 * m ≤ N` and `0 < N`. -/
lemma choose_five_mul_lt {N m : ℕ} (hN : 0 < N) (hm : 5 * m ≤ N) :
    (Nat.choose N m) ^ 5 < 2 ^ (4 * N) := by
  have hbinom : Nat.choose N m * 4 ^ (N - m) ≤ 5 ^ N := by
    have hpow := (add_pow 1 4 N).symm
    have hmem : m ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
    have hle := Finset.single_le_sum (f := fun i ↦ 1 ^ i * 4 ^ (N - i) * Nat.choose N i)
      (fun _ _ ↦ Nat.zero_le _) hmem
    simpa [Nat.mul_comm, one_pow] using hle.trans_eq hpow
  have h5 : (Nat.choose N m) ^ 5 * 4 ^ (5 * (N - m)) ≤ 3125 ^ N := by
    calc (Nat.choose N m) ^ 5 * 4 ^ (5 * (N - m))
        = (Nat.choose N m * 4 ^ (N - m)) ^ 5 := by rw [mul_pow, ← pow_mul, mul_comm (N - m) 5]
      _ ≤ (5 ^ N) ^ 5 := Nat.pow_le_pow_left hbinom 5
      _ = 3125 ^ N := by rw [← pow_mul, mul_comm N 5, pow_mul]; norm_num
  have h4le : 256 ^ N ≤ 4 ^ (5 * (N - m)) := by
    calc 256 ^ N = (4 ^ 4) ^ N := by norm_num
      _ = 4 ^ (4 * N) := by rw [← pow_mul]
      _ ≤ 4 ^ (5 * (N - m)) := Nat.pow_le_pow_right (by decide) (by omega)
  have hlt : (Nat.choose N m) ^ 5 * 256 ^ N < 2 ^ (4 * N) * 256 ^ N := by
    calc (Nat.choose N m) ^ 5 * 256 ^ N
        ≤ (Nat.choose N m) ^ 5 * 4 ^ (5 * (N - m)) := Nat.mul_le_mul_left _ h4le
      _ ≤ 3125 ^ N := h5
      _ < 4096 ^ N := Nat.pow_lt_pow_left (by decide) hN.ne'
      _ = (2 ^ 4 * 256) ^ N := by norm_num
      _ = 2 ^ (4 * N) * 256 ^ N := by rw [mul_pow, ← pow_mul]
  exact Nat.lt_of_mul_lt_mul_right hlt

/-- For even `n > 0` and any `Q ∈ empTypes _ n` supported in `(pcQ 1).support`,
`(typeClassFin hn Q).card` is bounded by `Nat.centralBinom (n / 2)` and `2 ^ n`. -/
lemma card_typeClassFin_le_of_support_inl {n : ℕ} (hn : 0 < n) (heven : n % 2 = 0)
    {Q : PMF (Bool ⊕ (Fin 3 → Bool))} (hQ : Q ∈ empTypes _ n)
    (hsupp : Q.support ⊆ (pcQ 1).support) :
    (typeClassFin hn Q).card ≤ Nat.centralBinom (n / 2) ∧ (typeClassFin hn Q).card ≤ 2 ^ n := by
  obtain ⟨x₀, hx₀⟩ := (mem_empTypes_iff hn Q).1 hQ
  let c : ℕ := (Finset.univ.filter fun l : Fin n ↦ x₀ l = Sum.inl true).card
  have hinj : (typeClassFin hn Q).card ≤ Nat.choose n c := by
    conv_rhs =>
      rw [← Fintype.card_fin n, ← Finset.card_univ,
        ← Finset.card_powersetCard c (Finset.univ : Finset (Fin n))]
    refine Finset.card_le_card_of_injOn
      (fun x ↦ Finset.univ.filter fun l : Fin n ↦ x l = Sum.inl true)
      (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ heq ↦ ?_)
    · rw [Finset.mem_coe, mem_typeClassFin_iff] at hx
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      exact count_eq_of_empType_eq hn (hx.trans hx₀.symm) (Sum.inl true)
    · have hsupp_x : ∀ x ∈ typeClassFin hn Q, ∀ l : Fin n,
          x l = Sum.inl true ∨ x l = Sum.inl false := fun x hx l ↦ by
        rw [mem_typeClassFin_iff] at hx
        have hmem : x l ∈ Q.support := by
          rw [PMF.mem_support_iff, ← hx, empType_apply]
          simp only [ne_eq, ENNReal.div_eq_zero_iff, Nat.cast_eq_zero, Finset.card_eq_zero,
            ENNReal.natCast_ne_top, or_false]
          intro h0
          have hmem' := Finset.eq_empty_iff_forall_notMem.1 h0 l
          simp at hmem'
        have h1 := hsupp hmem
        rcases hx_eq : x l with b | u
        · cases b <;> simp
        · exfalso; rw [hx_eq] at h1; exact h1 (pcQ_one_inr u)
      ext l
      have hmem := congrArg (l ∈ ·) heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      rcases hsupp_x x₁ hx₁ l with h1 | h1 <;> rcases hsupp_x x₂ hx₂ l with h2 | h2
      · rw [h1, h2]
      · exfalso; have := (iff_of_eq hmem).1 h1; rw [this] at h2; cases h2
      · exfalso; have := (iff_of_eq hmem).2 h2; rw [this] at h1; cases h1
      · rw [h1, h2]
  have hmid : (typeClassFin hn Q).card ≤ Nat.choose (2 * (n / 2)) (n / 2) := by
    have h1 := hinj.trans (Nat.choose_le_middle c n)
    have h2 : n = 2 * (n / 2) := by omega
    have h3 : Nat.choose n (n / 2) = Nat.choose (2 * (n / 2)) (n / 2) := by
      congr 1
    exact h1.trans_eq h3
  refine ⟨hmid, hmid.trans ((Nat.centralBinom_le_four_pow _).trans_eq ?_)⟩
  rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul, show 2 * (n / 2) = n by omega]

end BinomialAndTypeBounds

end Papers.arxiv_2507_03481

end
