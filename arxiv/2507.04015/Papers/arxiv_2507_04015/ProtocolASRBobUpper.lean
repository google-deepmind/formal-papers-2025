module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.ProtocolASRBobDuals

/-!
# Diagonal-Dominance Upper Bound for Cheating Bob in Protocol 4

Proves the quantitative finite-`N` upper bound `protocolASR_bobCheatingProb_le_diag` against
arbitrary entangled, adaptive cheating Bob strategies in Protocol 4 (`main.tex:818-829`).

## Main results

* `protocolASR_bobCheatingProb_le_diag`: finite-`N` upper bound approaching `3/4` as `N → ∞`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum Filter Topology
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Diagonal-dominance operators and helpers for cheating Bob in Protocol 4 -/

private noncomputable def asrRset {N : ℕ} (sr : TestSubset N × UntestedIdx N) : Finset (Fin N) :=
  sr.1.1ᶜ.erase (untestedIndex sr.1 sr.2)

private noncomputable def asrQ3R {N : ℕ}
    (sr : TestSubset N × UntestedIdx N) (α : Fin N → Fin 4) : ℝ :=
  (((asrRset sr).filter (fun i => α i = 3)).card : ℝ) / ((asrRset sr).card : ℝ)

private noncomputable def asrQ12R {N : ℕ}
    (sr : TestSubset N × UntestedIdx N) (α : Fin N → Fin 4) : ℝ :=
  (((asrRset sr).filter (fun i => α i = 1 ∨ α i = 2)).card : ℝ) / ((asrRset sr).card : ℝ)

private noncomputable def asrYVal (t : ℝ) (c : Fin 4) : ℝ :=
  match c with
  | 0 => (1 + t) / 2
  | 1 => (1 + t⁻¹) / 2
  | 2 => (1 + t⁻¹) / 2
  | 3 => 0

private noncomputable def asrWVal (η : ℝ) (c : Fin 4) : ℝ :=
  match c with
  | 0 => η
  | 1 => 1
  | 2 => 1
  | 3 => η⁻¹

private theorem asrYVal_nonneg {t : ℝ} (ht : 0 < t) (c : Fin 4) : 0 ≤ asrYVal t c := by
  fin_cases c <;> dsimp only [asrYVal] <;> positivity

private theorem asrWVal_nonneg {η : ℝ} (hη : 0 < η) (c : Fin 4) : 0 ≤ asrWVal η c := by
  fin_cases c <;> dsimp only [asrWVal] <;> positivity

private theorem star_mulVec_dotProduct_mulVec_bob {ι κ : Type*} [Fintype ι] [Fintype κ]
    (V : Matrix ι κ ℂ) (E : Matrix ι ι ℂ) (v w : κ → ℂ) :
    star (V *ᵥ v) ⬝ᵥ (E *ᵥ (V *ᵥ w)) = star v ⬝ᵥ ((Vᴴ * E * V) *ᵥ w) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec]

private noncomputable def asrDiagVal (ε : ℝ) {N : ℕ}
    (sr : TestSubset N × UntestedIdx N) (α : Fin N → Fin 4) : ℝ :=
  if ε < asrQ3R sr α then
    ∏ i ∈ sr.1.1, asrYVal 1 (α i)
  else if 1 / 2 + 2 * ε < asrQ12R sr α then
    ∏ i ∈ sr.1.1, asrYVal (1 + 2 * ε) (α i)
  else
    asrWVal (Real.sqrt ε) (α (untestedIndex sr.1 sr.2))

/-- Bell-diagonal dual certificate matrix on `QReg N` dominating Bob's signed cheating operator
at tested subset `sr.1` and untested instance `sr.2`. -/
noncomputable def asrDiagMat (ε : ℝ) (N : ℕ)
    (sr : TestSubset N × UntestedIdx N) : Matrix (QReg N) (QReg N) ℂ :=
  ∑ α : Fin N → Fin 4, ((asrDiagVal ε sr α : ℝ) : ℂ) • pureState (prodBasisKet α)

/-- Quantitative finite-`N` upper bound on the cheating-Bob dual objective at error `ε`. -/
noncomputable def asrDiagBound (ε : ℝ) (N : ℕ) : ℝ :=
  1 / 2 + 3 * Real.sqrt ε + 3 * ε +
    4 * (1 - ε / 2) ^ (Nat.sqrt N) + 4 * (1 - ε ^ 2) ^ (Nat.sqrt N)

theorem asrDiagBound_eq (ε : ℝ) (N : ℕ) :
    asrDiagBound ε N =
      1 / 2 + 3 * Real.sqrt ε + 3 * ε +
        4 * (1 - ε / 2) ^ (Nat.sqrt N) + 4 * (1 - ε ^ 2) ^ (Nat.sqrt N) := by
  rfl

theorem asrDiagMat_dom (ε : ℝ) (hε0 : 0 < ε) (N : ℕ)
    (sr : TestSubset N × UntestedIdx N) (xS : TestAnn N) (sgn : Bool) :
    (asrDiagMat ε N sr -
      (if sgn then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xS asrZXOp).PosSemidef := by
  classical
  let Rset := @asrRset N
  let q3R := @asrQ3R N
  let q12R := @asrQ12R N
  let yVal := asrYVal
  let wVal := asrWVal
  let diagVal := @asrDiagVal ε N
  let D := asrDiagMat ε N
  let j := untestedIndex sr.1 sr.2
  -- Decompose `D sr` and `asrPassAndSite` across `β : { i : Fin N // i ∈ Rset sr } → Fin 4`!
  -- Notice `q3R sr α` and `q12R sr α` depend ONLY on `α|_{Rset sr}`!
  let extβ (β : { i : Fin N // i ∈ Rset sr } → Fin 4) : Fin N → Fin 4 :=
    fun i => if h : i ∈ Rset sr then β ⟨i, h⟩ else 0
  let Mβ (β : { i : Fin N // i ∈ Rset sr } → Fin 4) (i : Fin N) :
      Matrix QubitPair QubitPair ℂ :=
    if hR : i ∈ Rset sr then pureState (asrBasis (β ⟨i, hR⟩))
    else if ε < q3R sr (extβ β) then
      if i ∈ sr.1.1 then asrTestDual 1 else 1
    else if 1 / 2 + 2 * ε < q12R sr (extβ β) then
      if i ∈ sr.1.1 then asrTestDual (1 + 2 * ε) else 1
    else
      if i = j then asrGuessDual (Real.sqrt ε) else 1
  let Pβ (β : { i : Fin N // i ∈ Rset sr } → Fin 4) (i : Fin N) :
      Matrix QubitPair QubitPair ℂ :=
    if hR : i ∈ Rset sr then pureState (asrBasis (β ⟨i, hR⟩))
    else if hS : i ∈ sr.1.1 then
      pureState (asrPsi (xS ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, hS⟩)))
    else (if sgn then (-1 : ℂ) else 1) • asrZXOp
  have hD_eq : D sr = ∑ β : { i : Fin N // i ∈ Rset sr } → Fin 4, tensorMat (Mβ β) := by
    have hM_diag : ∀ β : { i : Fin N // i ∈ Rset sr } → Fin 4,
        tensorMat (Mβ β) =
          ∑ α : Fin N → Fin 4,
            (if ∀ i : { i : Fin N // i ∈ Rset sr }, α i.1 = β i then
              ((diagVal sr α : ℝ) : ℂ) else 0) • pureState (prodBasisKet α) := by
      intro β
      let coeff (i : Fin N) (c : Fin 4) : ℝ :=
        if hR : i ∈ Rset sr then (if c = β ⟨i, hR⟩ then 1 else 0)
        else if ε < q3R sr (extβ β) then
          if i ∈ sr.1.1 then yVal 1 c else 1
        else if 1 / 2 + 2 * ε < q12R sr (extβ β) then
          if i ∈ sr.1.1 then yVal (1 + 2 * ε) c else 1
        else
          if i = j then wVal (Real.sqrt ε) c else 1
      have hM_sym : ∀ i : Fin N, Mβ β i = asrSymDiag (coeff i) := by
        intro i
        dsimp only [Mβ, coeff]
        by_cases hR : i ∈ Rset sr
        · simp only [hR, ↓reduceDIte, asrSymDiag_eq]
          rw [Finset.sum_eq_single (β ⟨i, hR⟩)]
          · simp
          · intro c _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · simp only [hR, ↓reduceDIte]
          split_ifs
          · rfl
          · rw [← asrBasis_complete]; simp [asrSymDiag_eq]
          · rfl
          · rw [← asrBasis_complete]; simp [asrSymDiag_eq]
          · rfl
          · rw [← asrBasis_complete]; simp [asrSymDiag_eq]
      have htm : tensorMat (Mβ β) = tensorMat (fun i => asrSymDiag (coeff i)) := by
        congr 1; funext i; exact hM_sym i
      rw [htm, tensorMat_asrSymDiag]
      refine Finset.sum_congr rfl fun α _ => ?_
      congr 1
      by_cases hall : ∀ i : { i : Fin N // i ∈ Rset sr }, α i.1 = β i
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
        congr 1
        have hq3_eq : q3R sr α = q3R sr (extβ β) := by
          dsimp only [q3R, asrQ3R, extβ, Rset]; congr 3; ext i
          simp only [Finset.mem_filter]; constructor
          · rintro ⟨hi, h3⟩; exact ⟨hi, by simp [hi, ← hall ⟨i, hi⟩, h3]⟩
          · rintro ⟨hi, h3⟩; simp only [hi, ↓reduceDIte] at h3
            exact ⟨hi, by rw [hall ⟨i, hi⟩]; exact h3⟩
        have hq12_eq : q12R sr α = q12R sr (extβ β) := by
          dsimp only [q12R, asrQ12R, extβ, Rset]; congr 3; ext i
          simp only [Finset.mem_filter]; constructor
          · rintro ⟨hi, h3⟩; exact ⟨hi, by simp [hi, ← hall ⟨i, hi⟩, h3]⟩
          · rintro ⟨hi, h3⟩; simp only [hi, ↓reduceDIte] at h3
            exact ⟨hi, by rw [hall ⟨i, hi⟩]; exact h3⟩
        dsimp only [diagVal, asrDiagVal]
        change ∏ i, coeff i (α i) =
          if ε < q3R sr α then ∏ i ∈ sr.1.1, yVal 1 (α i)
          else if 1 / 2 + 2 * ε < q12R sr α then ∏ i ∈ sr.1.1, yVal (1 + 2 * ε) (α i)
          else wVal (Real.sqrt ε) (α j)
        rw [hq3_eq, hq12_eq]
        by_cases hc1 : ε < q3R sr (extβ β)
        · simp only [hc1, ↓reduceIte]
          rw [← Finset.prod_mul_prod_compl sr.1.1]
          have hS1 : ∏ i ∈ sr.1.1, coeff i (α i) = ∏ i ∈ sr.1.1, yVal 1 (α i) := by
            refine Finset.prod_congr rfl fun i hi => ?_
            have hnR : i ∉ Rset sr := fun hR =>
              (Finset.mem_compl.mp (Finset.mem_of_mem_erase hR)) hi
            simp only [coeff, hnR, hc1, hi, ↓reduceDIte, ↓reduceIte]
          have hSc : ∏ i ∈ sr.1.1ᶜ, coeff i (α i) = 1 := by
            refine Finset.prod_eq_one fun i hi => ?_
            have hnS : i ∉ sr.1.1 := Finset.mem_compl.mp hi
            by_cases hR : i ∈ Rset sr
            · simp only [coeff, hR, hall ⟨i, hR⟩, ↓reduceDIte, ↓reduceIte]
            · simp only [coeff, hR, hc1, hnS, ↓reduceDIte, ↓reduceIte]
          rw [hS1, hSc, mul_one]
        · by_cases hc2 : 1 / 2 + 2 * ε < q12R sr (extβ β)
          · simp only [hc1, hc2, ↓reduceIte]
            rw [← Finset.prod_mul_prod_compl sr.1.1]
            have hS1 :
                ∏ i ∈ sr.1.1, coeff i (α i) = ∏ i ∈ sr.1.1, yVal (1 + 2 * ε) (α i) := by
              refine Finset.prod_congr rfl fun i hi => ?_
              have hnR : i ∉ Rset sr := fun hR =>
                (Finset.mem_compl.mp (Finset.mem_of_mem_erase hR)) hi
              simp only [coeff, hnR, hc1, hc2, hi, ↓reduceDIte, ↓reduceIte]
            have hSc : ∏ i ∈ sr.1.1ᶜ, coeff i (α i) = 1 := by
              refine Finset.prod_eq_one fun i hi => ?_
              have hnS : i ∉ sr.1.1 := Finset.mem_compl.mp hi
              by_cases hR : i ∈ Rset sr
              · simp only [coeff, hR, hall ⟨i, hR⟩, ↓reduceDIte, ↓reduceIte]
              · simp only [coeff, hR, hc1, hc2, hnS, ↓reduceDIte, ↓reduceIte]
            rw [hS1, hSc, mul_one]
          · simp only [hc1, hc2, ↓reduceIte]
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            have hj1 : coeff j (α j) = wVal (Real.sqrt ε) (α j) := by
              have hnR : j ∉ Rset sr := Finset.notMem_erase j sr.1.1ᶜ
              simp only [coeff, hnR, hc1, hc2, ↓reduceDIte, ↓reduceIte]
            have hrest : ∏ i ∈ Finset.univ.erase j, coeff i (α i) = 1 := by
              refine Finset.prod_eq_one fun i hi => ?_
              have hne : i ≠ j := Finset.ne_of_mem_erase hi
              by_cases hR : i ∈ Rset sr
              · simp only [coeff, hR, hall ⟨i, hR⟩, ↓reduceDIte, ↓reduceIte]
              · simp only [coeff, hR, hc1, hc2, hne, ↓reduceDIte, ↓reduceIte]
            rw [hj1, hrest, mul_one]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
        push Not at hall
        rcases hall with ⟨⟨i, hR⟩, hne⟩
        have h0 : ∏ r : Fin N, coeff r (α r) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [coeff, hR, hne])
        rw [h0, Complex.ofReal_zero]
    simp_rw [hM_diag]
    rw [Finset.sum_comm]
    dsimp only [D, asrDiagMat]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_eq_single (fun i : { i : Fin N // i ∈ Rset sr } => α i.1)]
    · simp [diagVal]
    · intro β _ hne
      have hnot : ¬ ∀ i : { i : Fin N // i ∈ Rset sr }, α i.1 = β i := fun h =>
        hne (funext fun i => (h i).symm)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), zero_smul]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hP_eq : (if sgn then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xS asrZXOp =
      ∑ β : { i : Fin N // i ∈ Rset sr } → Fin 4, tensorMat (Pβ β) := by
    ext q₁ q₂
    simp only [Matrix.smul_apply, Matrix.sum_apply, asrPassAndSite_eq, tensorMat_apply, smul_eq_mul]
    let nonR : ℂ := ∏ i ∈ (Rset sr)ᶜ,
      (if hS : i ∈ sr.1.1 then
          pureState (asrPsi (xS ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, hS⟩)))
        else (if sgn then (-1 : ℂ) else 1) • asrZXOp) (q₁ i) (q₂ i)
    have hnonR_eq : ∀ β : { i : Fin N // i ∈ Rset sr } → Fin 4,
        (∏ i : Fin N, Pβ β i (q₁ i) (q₂ i)) =
          (∏ i : { i : Fin N // i ∈ Rset sr },
            pureState (asrBasis (β i)) (q₁ i.1) (q₂ i.1)) * nonR := by
      intro β
      rw [← Finset.prod_mul_prod_compl (Rset sr)]
      congr 1
      · rw [← Finset.prod_attach (Rset sr)]
        refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => by simp [Pβ, hi]
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hnR : i ∉ Rset sr := Finset.mem_compl.mp hi
        simp [Pβ, hnR]
    simp_rw [hnonR_eq, ← Finset.sum_mul]
    have hsumR : ∑ β : { i : Fin N // i ∈ Rset sr } → Fin 4,
          ∏ i : { i : Fin N // i ∈ Rset sr }, pureState (asrBasis (β i)) (q₁ i.1) (q₂ i.1) =
        ∏ i ∈ Rset sr, (1 : Matrix QubitPair QubitPair ℂ) (q₁ i) (q₂ i) := by
      rw [← Fintype.prod_sum (fun (i : { i : Fin N // i ∈ Rset sr }) (k : Fin 4) =>
        pureState (asrBasis k) (q₁ i.1) (q₂ i.1)), ← Finset.prod_attach (Rset sr)]
      refine Finset.prod_congr rfl fun ⟨i, hi⟩ _ => ?_
      have hc := congrFun (congrFun asrBasis_complete (q₁ i)) (q₂ i)
      simpa [Matrix.sum_apply] using hc
    rw [hsumR]
    rw [← Finset.prod_mul_prod_compl (Rset sr)]
    have hlhsR : ∏ i ∈ Rset sr,
          (if h : i ∈ sr.1.1 then
            pureState (asrPsi (xS ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
          else if i = j then asrZXOp else 1) (q₁ i) (q₂ i) =
        ∏ i ∈ Rset sr, (1 : Matrix QubitPair QubitPair ℂ) (q₁ i) (q₂ i) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      have hnS : i ∉ sr.1.1 := Finset.mem_compl.mp (Finset.mem_of_mem_erase hi)
      simp [hnS, hne]
    have hlhsC : (if sgn then (-1 : ℂ) else 1) *
          ∏ i ∈ (Rset sr)ᶜ,
            (if h : i ∈ sr.1.1 then
              pureState (asrPsi (xS ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, h⟩)))
            else if i = j then asrZXOp else 1) (q₁ i) (q₂ i) = nonR := by
      have hjC : j ∈ (Rset sr)ᶜ := Finset.mem_compl.mpr (Finset.notMem_erase j sr.1.1ᶜ)
      dsimp only [nonR]
      rw [← Finset.mul_prod_erase _ _ hjC, ← Finset.mul_prod_erase _ _ hjC]
      simp only [untestedIndex_notMem sr.1 sr.2, ↓reduceDIte, ite_true, j, Matrix.smul_apply,
        smul_eq_mul, ← mul_assoc]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ j := Finset.ne_of_mem_erase hi
      have hmemS : i ∈ sr.1.1 := by
        have h1 := Finset.mem_compl.mp (Finset.mem_of_mem_erase hi)
        by_contra hnS
        exact h1 (Finset.mem_erase.mpr ⟨hne, Finset.mem_compl.mpr hnS⟩)
      simp [hmemS]
    rw [hlhsR, ← mul_assoc, mul_comm (if sgn then (-1 : ℂ) else 1), mul_assoc, hlhsC]
  change (D sr - (if sgn then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xS asrZXOp).PosSemidef
  rw [hD_eq, hP_eq, ← Finset.sum_sub_distrib]
  refine Matrix.posSemidef_sum Finset.univ fun β _ => ?_
  let Apos : Matrix QubitPair QubitPair ℂ := (2⁻¹ : ℂ) • (Mβ β j + Pβ β j)
  let Aneg : Matrix QubitPair QubitPair ℂ := (2⁻¹ : ℂ) • (Mβ β j - Pβ β j)
  have hMj_le : ∀ b : Bool, (Mβ β j - (if b then (-1 : ℂ) else 1) • asrZXOp).PosSemidef := by
    intro b
    have hnR : j ∉ Rset sr := Finset.notMem_erase j sr.1.1ᶜ
    have hnS : j ∉ sr.1.1 := untestedIndex_notMem sr.1 sr.2
    dsimp only [Mβ]
    simp only [hnR, hnS, ↓reduceDIte, ite_false, ite_true]
    by_cases h1 : ε < q3R sr (extβ β)
    · simp only [h1, ↓reduceIte]; exact asrZX_le_one b
    · by_cases h2 : 1 / 2 + 2 * ε < q12R sr (extβ β)
      · simp only [h1, h2, ↓reduceIte]; exact asrZX_le_one b
      · simp only [h1, h2, ↓reduceIte]; exact asrZX_le_guessDual (Real.sqrt_pos.mpr hε0) b
  have hPj : Pβ β j = (if sgn then (-1 : ℂ) else 1) • asrZXOp := by
    have hnR : j ∉ Rset sr := Finset.notMem_erase j sr.1.1ᶜ
    have hnS : j ∉ sr.1.1 := untestedIndex_notMem sr.1 sr.2
    simp [Pβ, hnR, hnS]
  have hApos_psd : Apos.PosSemidef := by
    have h1 : Mβ β j + Pβ β j = Mβ β j - (if !sgn then (-1 : ℂ) else 1) • asrZXOp := by
      rw [hPj]; cases sgn <;> simp [sub_eq_add_neg]
    have hsm : Apos = (2⁻¹ : ℝ) • (Mβ β j - (if !sgn then (-1 : ℂ) else 1) • asrZXOp) := by
      dsimp only [Apos]; rw [h1]; ext r c; simp [Complex.real_smul]
    rw [hsm]; exact (hMj_le (!sgn)).smul (by norm_num)
  have hAneg_psd : Aneg.PosSemidef := by
    have hsm : Aneg = (2⁻¹ : ℝ) • (Mβ β j - (if sgn then (-1 : ℂ) else 1) • asrZXOp) := by
      dsimp only [Aneg]; rw [hPj]; ext r c; simp [Complex.real_smul]
    rw [hsm]; exact (hMj_le sgn).smul (by norm_num)
  have hM_split : Mβ β j = Apos + Aneg := by
    ext r c; simp only [Apos, Aneg, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hP_split : Pβ β j = Apos - Aneg := by
    ext r c; simp only [Apos, Aneg, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hdecomp : tensorMat (Mβ β) - tensorMat (Pβ β) =
      (tensorMat (Function.update (Mβ β) j Apos) - tensorMat (Function.update (Pβ β) j Apos)) +
      (tensorMat (Function.update (Mβ β) j Aneg) + tensorMat (Function.update (Pβ β) j Aneg)) := by
    have hM1 : tensorMat (Mβ β) =
        tensorMat (Function.update (Mβ β) j Apos) +
          tensorMat (Function.update (Mβ β) j Aneg) := by
      rw [← tensorMat_update_add, ← hM_split, Function.update_eq_self]
    have hP1 : tensorMat (Pβ β) =
        tensorMat (Function.update (Pβ β) j Apos) -
          tensorMat (Function.update (Pβ β) j Aneg) := by
      have hP2 : tensorMat (Function.update (Pβ β) j Apos) =
          tensorMat (Pβ β) + tensorMat (Function.update (Pβ β) j Aneg) := by
        calc tensorMat (Function.update (Pβ β) j Apos)
            = tensorMat (Function.update (Pβ β) j (Pβ β j + Aneg)) := by
              congr 1; funext i; by_cases hi : i = j
              · subst hi; simp [hP_split]
              · simp [hi]
          _ = tensorMat (Function.update (Pβ β) j (Pβ β j)) +
                tensorMat (Function.update (Pβ β) j Aneg) := tensorMat_update_add _ _ _ _
          _ = tensorMat (Pβ β) + tensorMat (Function.update (Pβ β) j Aneg) := by
              rw [Function.update_eq_self]
      rw [hP2]; abel
    rw [hM1, hP1]; abel
  rw [hdecomp]
  have hne_psd : ∀ i ≠ j, (Pβ β i).PosSemidef ∧ (Mβ β i - Pβ β i).PosSemidef := by
    intro i hi
    by_cases hR : i ∈ Rset sr
    · simp only [Pβ, Mβ, hR, ↓reduceDIte, sub_self]
      exact ⟨posSemidef_pureState _, PosSemidef.zero⟩
    · have hS : i ∈ sr.1.1 := by
        by_contra hnS
        exact hR (Finset.mem_erase.mpr ⟨hi, Finset.mem_compl.mpr hnS⟩)
      simp only [Pβ, Mβ, hR, hS, hi, ↓reduceDIte, ite_true, ite_false]
      refine ⟨posSemidef_pureState _, ?_⟩
      split_ifs
      · exact asrPsi_le_testDual one_pos _
      · exact asrPsi_le_testDual (by linarith) _
      · let ψ := asrPsi (xS ((sr.1.1.orderIsoOfFin sr.1.2).symm ⟨i, hS⟩))
        have h1 : (1 : Matrix QubitPair QubitPair ℂ) - pureState ψ =
            (asrTestDual 1 - pureState ψ) + pureState (asrBasis 3) := by
          have hT : asrTestDual 1 + pureState (asrBasis 3) = 1 := by
            rw [← asrBasis_complete]
            simp only [asrTestDual_eq, asrSymDiag_eq, Fin.sum_univ_four, inv_one,
              Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat,
              Complex.ofReal_zero, zero_smul, add_zero]
            have h2 : ((1 : ℂ) + 1) / 2 = 1 := by norm_num
            simp [h2]
          rw [← hT]; abel
        rw [h1]
        exact (asrPsi_le_testDual one_pos _).add (posSemidef_pureState _)
  have hterm1 : (tensorMat (Function.update (Mβ β) j Apos) -
      tensorMat (Function.update (Pβ β) j Apos)).PosSemidef := by
    refine tensorMat_sub_posSemidef (fun i => ?_) (fun i => ?_)
    · by_cases hi : i = j
      · subst hi; simp [hApos_psd]
      · rw [Function.update_of_ne hi]; exact (hne_psd i hi).1
    · by_cases hi : i = j
      · subst hi; simp [PosSemidef.zero]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact (hne_psd i hi).2
  have hterm2 : (tensorMat (Function.update (Mβ β) j Aneg)).PosSemidef := by
    refine tensorMat_posSemidef fun i => ?_
    by_cases hi : i = j
    · subst hi; simp [hAneg_psd]
    · rw [Function.update_of_ne hi]
      have ⟨hp, hd⟩ := hne_psd i hi
      have : Mβ β i = Pβ β i + (Mβ β i - Pβ β i) := by abel
      rw [this]; exact hp.add hd
  have hterm3 : (tensorMat (Function.update (Pβ β) j Aneg)).PosSemidef := by
    refine tensorMat_posSemidef fun i => ?_
    by_cases hi : i = j
    · subst hi; simp [hAneg_psd]
    · rw [Function.update_of_ne hi]; exact (hne_psd i hi).1
  exact hterm1.add (hterm2.add hterm3)

private theorem asrDiagVal_term3_le (ε : ℝ) (hε0 : 0 < ε) (N : ℕ) (hN : 2 ≤ N)
    (α : Fin N → Fin 4) :
    let q0 : ℝ := ((Finset.univ.filter (fun i : Fin N => α i = 0)).card : ℝ) / (N : ℝ)
    let q3 : ℝ := ((Finset.univ.filter (fun i : Fin N => α i = 3)).card : ℝ) / (N : ℝ)
    let q12 : ℝ := ((Finset.univ.filter (fun i : Fin N => α i = 1 ∨ α i = 2)).card : ℝ) / (N : ℝ)
    q0 + q12 + q3 = 1 →
    (∑ sr : TestSubset N × UntestedIdx N,
      if q3 ≤ 3 * ε / 2 ∧ q12 ≤ 1 / 2 + 5 * ε / 2 then
        asrWVal (Real.sqrt ε) (α (untestedIndex sr.1 sr.2)) else 0) /
      (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) ≤
    1 / 2 + 3 * Real.sqrt ε + 3 * ε := by
  classical
  intro q0 q3 q12 hq_sum
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hq_nn : 0 ≤ q0 ∧ 0 ≤ q12 ∧ 0 ≤ q3 := ⟨by positivity, by positivity, by positivity⟩
  by_cases hcond : q3 ≤ 3 * ε / 2 ∧ q12 ≤ 1 / 2 + 5 * ε / 2
  · simp only [hcond, and_self, ite_true]
    rw [avg_untestedIndex hN (fun i => asrWVal (Real.sqrt ε) (α i))]
    have hmean : (∑ i : Fin N, asrWVal (Real.sqrt ε) (α i)) / (N : ℝ) =
        Real.sqrt ε * q0 + q12 + (Real.sqrt ε)⁻¹ * q3 := by
      have hsum_w : ∑ i : Fin N, asrWVal (Real.sqrt ε) (α i) =
          Real.sqrt ε * ((Finset.univ.filter (fun i : Fin N => α i = 0)).card : ℝ) +
          ((Finset.univ.filter (fun i : Fin N => α i = 1 ∨ α i = 2)).card : ℝ) +
          (Real.sqrt ε)⁻¹ * ((Finset.univ.filter (fun i : Fin N => α i = 3)).card : ℝ) := by
        have h1 : ∀ i : Fin N, asrWVal (Real.sqrt ε) (α i) =
            (if α i = 0 then Real.sqrt ε else 0) +
            (if α i = 1 ∨ α i = 2 then 1 else 0) +
            (if α i = 3 then (Real.sqrt ε)⁻¹ else 0) := fun i => by
          generalize α i = x; fin_cases x <;> simp [asrWVal]
        simp_rw [h1]
        simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
          nsmul_eq_mul, mul_zero, add_zero, mul_one]
        ring
      rw [hsum_w, add_div, add_div, mul_div_assoc, mul_div_assoc]
    rw [hmean]
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε0
    have hq0_le1 : q0 ≤ 1 := by linarith
    have hterm0 : Real.sqrt ε * q0 ≤ Real.sqrt ε := by nlinarith
    have hterm3 : (Real.sqrt ε)⁻¹ * q3 ≤ (3 / 2) * Real.sqrt ε := by
      have h1 : (Real.sqrt ε)⁻¹ * q3 ≤ (Real.sqrt ε)⁻¹ * (3 * ε / 2) :=
        mul_le_mul_of_nonneg_left hcond.1 (by positivity)
      have h2 : (Real.sqrt ε)⁻¹ * (3 * ε / 2) = (3 / 2) * Real.sqrt ε := by
        have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt (le_of_lt hε0)
        have hne : Real.sqrt ε ≠ 0 := ne_of_gt hsq_pos
        field_simp; linarith
      linarith
    linarith [hcond.2]
  · simp only [hcond, ite_false, Finset.sum_const_zero, zero_div]
    positivity

theorem asrDiagMat_avg_le
    (ε : ℝ) (hε0 : 0 < ε) (hε8 : ε < 1 / 8) (N : ℕ) (hN4 : 4 ≤ N)
    (hdelta : ((Nat.sqrt N : ℝ) + 1) / ((N : ℝ) - (Nat.sqrt N : ℝ) - 1) ≤ ε / 2) :
    (((asrDiagBound ε N : ℝ) : ℂ) • (1 : Matrix (QReg N) (QReg N) ℂ) -
      (((Fintype.card (TestSubset N × UntestedIdx N) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ sr : TestSubset N × UntestedIdx N, asrDiagMat ε N sr).PosSemidef := by
  classical
  have hN : 2 ≤ N := by omega
  let k := Nat.sqrt N
  have hk_lt : k < N := sqrt_lt_of_two_le hN
  have hk1_lt : k + 1 < N := by
    have hk_sq : k * k ≤ N := Nat.sqrt_le N
    have : 2 ≤ k := Nat.le_sqrt.mpr (by omega)
    nlinarith
  let Rset := @asrRset N
  let q3R := @asrQ3R N
  let q12R := @asrQ12R N
  let yVal := asrYVal
  let wVal := asrWVal
  let diagVal := @asrDiagVal ε N
  let D := asrDiagMat ε N
  let B := asrDiagBound ε N
  have hRcard : ∀ sr : TestSubset N × UntestedIdx N, (Rset sr).card = N - k - 1 := by
    intro sr
    dsimp only [Rset, asrRset]
    rw [Finset.card_erase_of_mem (Finset.mem_compl.mpr (untestedIndex_notMem sr.1 sr.2)),
      card_compl_testSubset sr.1]
  have hRcard_pos : (0 : ℝ) < (N : ℝ) - (k : ℝ) - 1 := by
    have : (k : ℝ) + 1 < (N : ℝ) := by exact_mod_cast hk1_lt
    linarith
  have hRcard_cast : ∀ sr : TestSubset N × UntestedIdx N,
      ((Rset sr).card : ℝ) = (N : ℝ) - (k : ℝ) - 1 := by
    intro sr; rw [hRcard sr]
    have h1 : k ≤ N := le_of_lt hk_lt
    have h2 : 1 ≤ N - k := by omega
    rw [Nat.cast_sub h2, Nat.cast_sub h1, Nat.cast_one]
  have havg_le : ∀ α : Fin N → Fin 4,
      (∑ sr : TestSubset N × UntestedIdx N, diagVal sr α) /
        (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) ≤ B := by
    intro α
    let q0 : ℝ := ((Finset.univ.filter (fun i : Fin N => α i = 0)).card : ℝ) / (N : ℝ)
    let q3 : ℝ := ((Finset.univ.filter (fun i : Fin N => α i = 3)).card : ℝ) / (N : ℝ)
    let q12 : ℝ := ((Finset.univ.filter (fun i : Fin N => α i = 1 ∨ α i = 2)).card : ℝ) / (N : ℝ)
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hq_sum : q0 + q12 + q3 = 1 := by
      dsimp only [q0, q12, q3]
      rw [← add_div, ← add_div, div_eq_one_iff_eq (ne_of_gt hNpos)]
      have hdisj1 : Disjoint (Finset.univ.filter (fun i : Fin N => α i = 0))
          (Finset.univ.filter (fun i : Fin N => α i = 1 ∨ α i = 2)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h2 with h2 | h2 <;> simp [h1] at h2
      have hdisj2 : Disjoint (Finset.univ.filter (fun i : Fin N => α i = 0) ∪
            Finset.univ.filter (fun i : Fin N => α i = 1 ∨ α i = 2))
          (Finset.univ.filter (fun i : Fin N => α i = 3)) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases h1 with h1 | h1 | h1 <;> simp [h2] at h1
      have hunion : (Finset.univ.filter (fun i : Fin N => α i = 0) ∪
            Finset.univ.filter (fun i : Fin N => α i = 1 ∨ α i = 2)) ∪
            Finset.univ.filter (fun i : Fin N => α i = 3) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        generalize α i = x; fin_cases x <;> simp
      have hcard_tot : (Finset.univ.filter (fun i : Fin N => α i = 0)).card +
          (Finset.univ.filter (fun i : Fin N => α i = 1 ∨ α i = 2)).card +
          (Finset.univ.filter (fun i : Fin N => α i = 3)).card = N := by
        rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2,
          hunion, Finset.card_fin]
      exact_mod_cast hcard_tot
    have hq_nn : 0 ≤ q0 ∧ 0 ≤ q12 ∧ 0 ≤ q3 := ⟨by positivity, by positivity, by positivity⟩
    -- Deterministic perturbation bound: `|q_c(R) - q_c| ≤ (k + 1) / (N - k - 1) ≤ ε / 2`!
    have hpert : ∀ (sr : TestSubset N × UntestedIdx N) (P : Fin 4 → Prop) [DecidablePred P],
        let qR := (((Rset sr).filter (fun i => P (α i))).card : ℝ) / ((Rset sr).card : ℝ)
        let qAll := ((Finset.univ.filter (fun i : Fin N => P (α i))).card : ℝ) / (N : ℝ)
        qAll - ε / 2 ≤ qR ∧ qR ≤ qAll + ε / 2 := by
      intro sr P _
      dsimp only
      set cR : ℝ := (((Rset sr).filter (fun i => P (α i))).card : ℝ)
      set cAll : ℝ := ((Finset.univ.filter (fun i : Fin N => P (α i))).card : ℝ)
      set m : ℝ := ((Rset sr).card : ℝ)
      have hm_eq : m = (N : ℝ) - (k : ℝ) - 1 := hRcard_cast sr
      have hm_pos : 0 < m := hm_eq ▸ hRcard_pos
      have hcR_le : cR ≤ cAll := by
        dsimp only [cR, cAll]
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
      have hcR_le_m : cR ≤ m := by
        dsimp only [cR, m]; exact_mod_cast Finset.card_filter_le _ _
      have hcAll_le : cAll ≤ cR + ((k : ℝ) + 1) := by
        have hsub : Finset.univ.filter (fun i : Fin N => P (α i)) ⊆
            (Rset sr).filter (fun i => P (α i)) ∪ (Rset sr)ᶜ := by
          intro i hi; by_cases hR : i ∈ Rset sr
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hR, (Finset.mem_filter.mp hi).2⟩)
          · exact Finset.mem_union_right _ (Finset.mem_compl.mpr hR)
        have hcard1 := Finset.card_le_card hsub
        have hcard2 := Finset.card_union_le ((Rset sr).filter (fun i => P (α i))) (Rset sr)ᶜ
        have hc_compl : (Rset sr)ᶜ.card = k + 1 := by
          rw [Finset.card_compl, Fintype.card_fin, hRcard sr]; omega
        have hnat : (Finset.univ.filter (fun i : Fin N => P (α i))).card ≤
            ((Rset sr).filter (fun i => P (α i))).card + (k + 1) := by omega
        dsimp only [cAll, cR]
        exact_mod_cast hnat
      have hcR_nn : 0 ≤ cR := by positivity
      have h1 : cR / m - cAll / (N : ℝ) ≤ ((k : ℝ) + 1) / m := by
        have hdiff : cR / m - cAll / (N : ℝ) = (cR * (N : ℝ) - cAll * m) / (m * (N : ℝ)) := by
          field_simp
        rw [hdiff, div_le_div_iff₀ (mul_pos hm_pos hNpos) hm_pos]
        have hNm : (N : ℝ) - m = (k : ℝ) + 1 := by linarith
        have hnum : cR * (N : ℝ) - cAll * m ≤ ((k : ℝ) + 1) * (N : ℝ) := by nlinarith
        nlinarith
      have h2 : cAll / (N : ℝ) - cR / m ≤ ((k : ℝ) + 1) / m := by
        have hdiff : cAll / (N : ℝ) - cR / m = (cAll * m - cR * (N : ℝ)) / (m * (N : ℝ)) := by
          field_simp
        rw [hdiff, div_le_div_iff₀ (mul_pos hm_pos hNpos) hm_pos]
        have hNm : (N : ℝ) - m = (k : ℝ) + 1 := by linarith
        have hnum : cAll * m - cR * (N : ℝ) ≤ ((k : ℝ) + 1) * (N : ℝ) := by nlinarith
        nlinarith
      have hdm : ((k : ℝ) + 1) / m ≤ ε / 2 := hm_eq ▸ hdelta
      exact ⟨by linarith, by linarith⟩
    -- Pointwise upper bound on `diagVal sr α` by a sum of 3 clean terms:
    have hdiag_le : ∀ sr : TestSubset N × UntestedIdx N,
        diagVal sr α ≤
          (if ε / 2 < q3 then ∏ i ∈ sr.1.1, yVal 1 (α i) else 0) +
          (if 1 / 2 + 3 * ε / 2 < q12 then ∏ i ∈ sr.1.1, yVal (1 + 2 * ε) (α i) else 0) +
          (if q3 ≤ 3 * ε / 2 ∧ q12 ≤ 1 / 2 + 5 * ε / 2 then
            wVal (Real.sqrt ε) (α (untestedIndex sr.1 sr.2)) else 0) := by
      intro sr
      have hp3 := hpert sr (fun c => c = 3)
      have hp12 := hpert sr (fun c => c = 1 ∨ c = 2)
      have hy1_nn : 0 ≤ ∏ i ∈ sr.1.1, yVal 1 (α i) :=
        Finset.prod_nonneg fun i _ => asrYVal_nonneg one_pos (α i)
      have hy2_nn : 0 ≤ ∏ i ∈ sr.1.1, yVal (1 + 2 * ε) (α i) :=
        Finset.prod_nonneg fun i _ => asrYVal_nonneg (by linarith) (α i)
      have hw_nn : 0 ≤ wVal (Real.sqrt ε) (α (untestedIndex sr.1 sr.2)) :=
        asrWVal_nonneg (Real.sqrt_pos.mpr hε0) _
      dsimp only [diagVal, asrDiagVal]
      change (if ε < q3R sr α then ∏ i ∈ sr.1.1, yVal 1 (α i)
        else if 1 / 2 + 2 * ε < q12R sr α then ∏ i ∈ sr.1.1, yVal (1 + 2 * ε) (α i)
        else wVal (Real.sqrt ε) (α (untestedIndex sr.1 sr.2))) ≤ _
      by_cases h1 : ε < q3R sr α
      · have hq3 : ε / 2 < q3 := by
          dsimp only [q3R, asrQ3R, Rset] at h1 hp3; dsimp only [q3]
          linarith [hp3.2]
        simp only [h1, hq3, ite_true]
        split_ifs <;> linarith
      · by_cases h2 : 1 / 2 + 2 * ε < q12R sr α
        · have hq12 : 1 / 2 + 3 * ε / 2 < q12 := by
            dsimp only [q12R, asrQ12R, Rset] at h2 hp12; dsimp only [q12]
            linarith [hp12.2]
          simp only [h1, h2, hq12, ite_false, ite_true]
          split_ifs <;> linarith
        · have hq3 : q3 ≤ 3 * ε / 2 := by
            dsimp only [q3R, asrQ3R, Rset] at h1 hp3; dsimp only [q3]
            linarith [hp3.1]
          have hq12 : q12 ≤ 1 / 2 + 5 * ε / 2 := by
            dsimp only [q12R, asrQ12R, Rset] at h2 hp12; dsimp only [q12]
            linarith [hp12.1]
          simp only [h1, h2, hq3, hq12, and_self, ite_false, ite_true]
          split_ifs <;> linarith
    -- Average the 3 terms separately!
    have hcard_pos : (0 : ℝ) < (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
      exact_mod_cast card_testSubset_prod_pos N hN
    -- Term 1 bound (`≤ 4 * (1 - ε/2)^k`):
    have hT1 : (∑ sr : TestSubset N × UntestedIdx N,
          if ε / 2 < q3 then ∏ i ∈ sr.1.1, yVal 1 (α i) else 0) /
          (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) ≤ 4 * (1 - ε / 2) ^ k := by
      by_cases hq3 : ε / 2 < q3
      · simp only [hq3, ite_true]
        -- Average over `(S, r)` equals average over `S` (since `∏_{i ∈ S}` is independent of `r`).
        have hind : (∑ sr : TestSubset N × UntestedIdx N, ∏ i ∈ sr.1.1, yVal 1 (α i)) /
              (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) =
            (∑ S : TestSubset N, ∏ i ∈ S.1, yVal 1 (α i)) / (Fintype.card (TestSubset N) : ℝ) := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
            ← Finset.mul_sum]
          have hr_ne : (Fintype.card (UntestedIdx N) : ℝ) ≠ 0 := by
            rw [Fintype.card_fin]; exact_mod_cast ne_of_gt (Nat.sub_pos_of_lt hk_lt)
          push_cast; field_simp
        rw [hind]
        have havg := avg_subset_prod_le (le_of_lt hk_lt) (by omega) (fun i => yVal 1 (α i))
          (fun i => asrYVal_nonneg one_pos (α i))
        have hmean : (∑ i : Fin N, yVal 1 (α i)) / (N : ℝ) = 1 - q3 := by
          have hsum_y : ∑ i : Fin N, yVal 1 (α i) =
              ((Finset.univ.filter (fun i : Fin N => α i ≠ 3)).card : ℝ) := by
            have h1 : ∀ i : Fin N, yVal 1 (α i) = if α i ≠ 3 then 1 else 0 := fun i => by
              generalize α i = x; fin_cases x <;> simp [yVal, asrYVal]
            simp_rw [h1]; simp only [Finset.sum_boole]
          rw [hsum_y]
          have hc : (Finset.univ.filter (fun i : Fin N => α i ≠ 3)).card +
              (Finset.univ.filter (fun i : Fin N => α i = 3)).card = N := by
            rw [← Finset.card_union_of_disjoint]
            · convert Finset.card_fin N; ext i
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
              exact (em (α i = 3)).symm
            · rw [Finset.disjoint_left]; intro i h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact h1 h2
          have hcr : ((Finset.univ.filter (fun i : Fin N => α i ≠ 3)).card : ℝ) =
              (N : ℝ) - ((Finset.univ.filter (fun i : Fin N => α i = 3)).card : ℝ) := by
            have : ((Finset.univ.filter (fun i : Fin N => α i ≠ 3)).card : ℝ) +
                ((Finset.univ.filter (fun i : Fin N => α i = 3)).card : ℝ) = (N : ℝ) := by
              exact_mod_cast hc
            linarith
          rw [hcr, sub_div, div_self (ne_of_gt hNpos)]
        rw [hmean] at havg
        have hpow_le : (1 - q3) ^ k ≤ (1 - ε / 2) ^ k :=
          pow_le_pow_left₀ (by linarith) (by linarith) k
        have hfac4 := pow_div_descFactorial_sqrt_le N hN4
        have h01 : 0 ≤ (1 - q3) ^ k := pow_nonneg (by linarith) k
        have h02 : 0 ≤ (1 - ε / 2) ^ k := pow_nonneg (by linarith) k
        calc _ ≤ ((N : ℝ) ^ k / (Nat.descFactorial N k : ℝ)) * (1 - q3) ^ k := havg
          _ ≤ 4 * (1 - ε / 2) ^ k := mul_le_mul hfac4 hpow_le h01 (by norm_num)
      · simp only [hq3, ite_false, Finset.sum_const_zero, zero_div]
        exact mul_nonneg (by norm_num) (pow_nonneg (by linarith) k)
    -- Term 2 bound (`≤ 4 * (1 - ε^2)^k`):
    have hT2 : (∑ sr : TestSubset N × UntestedIdx N,
          if 1 / 2 + 3 * ε / 2 < q12 then ∏ i ∈ sr.1.1, yVal (1 + 2 * ε) (α i) else 0) /
          (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) ≤ 4 * (1 - ε ^ 2) ^ k := by
      by_cases hq12 : 1 / 2 + 3 * ε / 2 < q12
      · simp only [hq12, ite_true]
        have hind : (∑ sr : TestSubset N × UntestedIdx N, ∏ i ∈ sr.1.1, yVal (1 + 2 * ε) (α i)) /
              (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) =
            (∑ S : TestSubset N, ∏ i ∈ S.1, yVal (1 + 2 * ε) (α i)) /
              (Fintype.card (TestSubset N) : ℝ) := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul,
            ← Finset.mul_sum]
          have hr_ne : (Fintype.card (UntestedIdx N) : ℝ) ≠ 0 := by
            rw [Fintype.card_fin]; exact_mod_cast ne_of_gt (Nat.sub_pos_of_lt hk_lt)
          push_cast; field_simp
        rw [hind]
        have havg := avg_subset_prod_le (le_of_lt hk_lt) (by omega)
          (fun i => yVal (1 + 2 * ε) (α i))
          (fun i => asrYVal_nonneg (by linarith) (α i))
        have hmean : (∑ i : Fin N, yVal (1 + 2 * ε) (α i)) / (N : ℝ) =
            ((1 + (1 + 2 * ε)) / 2) * q0 + ((1 + (1 + 2 * ε)⁻¹) / 2) * q12 := by
          have hsum_y : ∑ i : Fin N, yVal (1 + 2 * ε) (α i) =
              ((1 + (1 + 2 * ε)) / 2) *
                ((Finset.univ.filter (fun i : Fin N => α i = 0)).card : ℝ) +
              ((1 + (1 + 2 * ε)⁻¹) / 2) *
                ((Finset.univ.filter (fun i : Fin N => α i = 1 ∨ α i = 2)).card : ℝ) := by
            have h1 : ∀ i : Fin N, yVal (1 + 2 * ε) (α i) =
                (if α i = 0 then (1 + (1 + 2 * ε)) / 2 else 0) +
                (if α i = 1 ∨ α i = 2 then (1 + (1 + 2 * ε)⁻¹) / 2 else 0) := fun i => by
              generalize α i = x; fin_cases x <;> simp [yVal, asrYVal]
            simp_rw [h1]
            simp only [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const,
              nsmul_eq_mul, mul_zero, add_zero]
            ring
          rw [hsum_y, add_div, mul_div_assoc, mul_div_assoc]
        have hq0_le : q0 ≤ 1 / 2 - 3 * ε / 2 := by linarith
        have hmean_le : (∑ i : Fin N, yVal (1 + 2 * ε) (α i)) / (N : ℝ) ≤ 1 - ε ^ 2 := by
          rw [hmean]
          have h12e_pos : 0 < 1 + 2 * ε := by linarith
          have hq12_le : q12 ≤ 1 - q0 := by linarith
          have hc12_nn : 0 ≤ (1 + (1 + 2 * ε)⁻¹) / 2 := by positivity
          have hstep1 : ((1 + (1 + 2 * ε)) / 2) * q0 + ((1 + (1 + 2 * ε)⁻¹) / 2) * q12 ≤
              ((1 + (1 + 2 * ε)) / 2) * q0 + ((1 + (1 + 2 * ε)⁻¹) / 2) * (1 - q0) := by
            nlinarith
          have hstep2 : ((1 + (1 + 2 * ε)) / 2) * q0 + ((1 + (1 + 2 * ε)⁻¹) / 2) * (1 - q0) ≤
              1 - ε ^ 2 := by
            rw [← sub_nonneg]
            have halg : (1 - ε ^ 2) -
                (((1 + (1 + 2 * ε)) / 2) * q0 + ((1 + (1 + 2 * ε)⁻¹) / 2) * (1 - q0)) =
                ((1 + 2 * ε) * (1 - ε ^ 2) - (1 + ε) * (1 + 2 * ε * q0)) / (1 + 2 * ε) := by
              field_simp; ring
            rw [halg]
            refine div_nonneg ?_ (le_of_lt h12e_pos)
            nlinarith
          linarith
        have hmean_nn : 0 ≤ (∑ i : Fin N, yVal (1 + 2 * ε) (α i)) / (N : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun i _ => asrYVal_nonneg (by linarith) (α i))
            (le_of_lt hNpos)
        have hpow_le : ((∑ i : Fin N, yVal (1 + 2 * ε) (α i)) / (N : ℝ)) ^ k ≤ (1 - ε ^ 2) ^ k :=
          pow_le_pow_left₀ hmean_nn hmean_le k
        have hfac4 := pow_div_descFactorial_sqrt_le N hN4
        calc _ ≤ ((N : ℝ) ^ k / (Nat.descFactorial N k : ℝ)) *
                ((∑ i : Fin N, yVal (1 + 2 * ε) (α i)) / (N : ℝ)) ^ k := havg
          _ ≤ 4 * (1 - ε ^ 2) ^ k := mul_le_mul hfac4 hpow_le (pow_nonneg hmean_nn k) (by norm_num)
      · simp only [hq12, ite_false, Finset.sum_const_zero, zero_div]
        exact mul_nonneg (by norm_num) (pow_nonneg (by nlinarith) k)
    -- Term 3 bound (`≤ 1/2 + 3√ε + 3ε`):
    have hT3 : (∑ sr : TestSubset N × UntestedIdx N,
          if q3 ≤ 3 * ε / 2 ∧ q12 ≤ 1 / 2 + 5 * ε / 2 then
            wVal (Real.sqrt ε) (α (untestedIndex sr.1 sr.2)) else 0) /
          (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) ≤
        1 / 2 + 3 * Real.sqrt ε + 3 * ε :=
      asrDiagVal_term3_le ε hε0 N hN α hq_sum
    calc (∑ sr : TestSubset N × UntestedIdx N, diagVal sr α) /
          (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)
        ≤ (∑ sr : TestSubset N × UntestedIdx N,
            ((if ε / 2 < q3 then ∏ i ∈ sr.1.1, yVal 1 (α i) else 0) +
             (if 1 / 2 + 3 * ε / 2 < q12 then ∏ i ∈ sr.1.1, yVal (1 + 2 * ε) (α i) else 0) +
             (if q3 ≤ 3 * ε / 2 ∧ q12 ≤ 1 / 2 + 5 * ε / 2 then
               wVal (Real.sqrt ε) (α (untestedIndex sr.1 sr.2)) else 0))) /
            (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun sr _ => hdiag_le sr)
            (le_of_lt hcard_pos)
      _ = (∑ sr : TestSubset N × UntestedIdx N,
            if ε / 2 < q3 then ∏ i ∈ sr.1.1, yVal 1 (α i) else 0) /
            (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) +
          (∑ sr : TestSubset N × UntestedIdx N,
            if 1 / 2 + 3 * ε / 2 < q12 then ∏ i ∈ sr.1.1, yVal (1 + 2 * ε) (α i) else 0) /
            (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) +
          (∑ sr : TestSubset N × UntestedIdx N,
            if q3 ≤ 3 * ε / 2 ∧ q12 ≤ 1 / 2 + 5 * ε / 2 then
              wVal (Real.sqrt ε) (α (untestedIndex sr.1 sr.2)) else 0) /
            (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
          simp only [Finset.sum_add_distrib, add_div]
      _ ≤ 4 * (1 - ε / 2) ^ k + 4 * (1 - ε ^ 2) ^ k + (1 / 2 + 3 * Real.sqrt ε + 3 * ε) := by
          linarith
      _ = B := by dsimp only [B, asrDiagBound, k]; ring
  have heq : ((B : ℝ) : ℂ) • (1 : Matrix (QReg N) (QReg N) ℂ) -
      (((Fintype.card (TestSubset N × UntestedIdx N) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ sr : TestSubset N × UntestedIdx N, D sr =
      ∑ α : Fin N → Fin 4,
        (B - (∑ sr : TestSubset N × UntestedIdx N, diagVal sr α) /
          (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) • pureState (prodBasisKet α) := by
    rw [← prodBasisKet_complete N, Finset.smul_sum]
    dsimp only [D, asrDiagMat]
    rw [Finset.sum_comm, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← Finset.sum_smul, smul_smul, ← sub_smul]
    ext r c
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_sub,
      div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum, diagVal]
  change (((B : ℝ) : ℂ) • (1 : Matrix (QReg N) (QReg N) ℂ) -
    (((Fintype.card (TestSubset N × UntestedIdx N) : ℝ)⁻¹ : ℝ) : ℂ) •
      ∑ sr : TestSubset N × UntestedIdx N, D sr).PosSemidef
  rw [heq]
  refine Matrix.posSemidef_sum Finset.univ fun α _ =>
    (posSemidef_pureState (prodBasisKet α)).smul (by linarith [havg_le α])

/-- Helper isolating the block-diagonal trace contraction in Protocol 4 for cheating Bob. -/
private theorem asrBob_pair_trace {N : ℕ} {B' MB2 : Type}
    [DecidableEq (ASRA N)] [DecidableEq (ASRMsg N)]
    [Fintype B'] [DecidableEq B'] [Fintype MB2]
    (hN : 2 ≤ N)
    (U2 : Matrix (ASRMsg N × B') (ASRMsg N × B') ℂ)
    (E2 : Bool → Matrix (ASRMsg N × B') (ASRMsg N × B') ℂ)
    (measB : POVM Bool B')
    (hE2 : ∀ g, E2 g = U2ᴴ * ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB.effect g) * U2)
    (V : (TestSubset N × UntestedIdx N) → (TestAnn N × Bool) → Matrix (ASRMsg N × B') MB2 ℂ)
    (F : (TestSubset N × UntestedIdx N) → (TestAnn N × Bool) → Bool → Matrix MB2 MB2 ℂ)
    (hF : ∀ sr xp g, F sr xp g = (V sr xp)ᴴ * E2 g * V sr xp)
    (ψ0Split : EuclideanSpace ℂ (QReg N × MB2))
    (ψBefore2 : EuclideanSpace ℂ (ASRA N × (ASRMsg N × B')))
    (hψBefore2 : ∀ (qA : QReg N) (sr : TestSubset N × UntestedIdx N)
      (xp : TestAnn N × Bool) (cA : Bool) (mb : ASRMsg N × B'),
      ψBefore2.ofLp ((qA, sr, xp, cA), mb) =
        ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
          (V sr xp *ᵥ (fun z => ψ0Split.ofLp (qA, z))) mb)
    (eff : (TestSubset N × UntestedIdx N) → (TestAnn N × Bool) → Bool →
      Matrix (QReg N) (QReg N) ℂ)
    (P_A : Matrix (ASRA N) (ASRA N) ℂ)
    (hPA : ∀ a₁ a₂ : ASRA N,
      P_A a₁ a₂ = if a₁.2 = a₂.2 then eff a₁.2.1 a₁.2.2.1 a₁.2.2.2 a₁.1 a₂.1 else 0)
    (g : Bool) :
    ((P_A ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB.effect g)) *
      pureState (applyMat (liftB U2) ψBefore2)).trace =
    ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ *
      ∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ cA : Bool,
        ((eff sr xp cA ⊗ₖ F sr xp g) * pureState ψ0Split).trace := by
  classical
  have hcard_pos : (0 : ℝ) < 2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
    have := card_testSubset_prod_pos N hN; positivity
  have hcA : ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
      star (((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹) =
      ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (le_of_lt hcard_pos)]
  have hconj : ((P_A ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB.effect g)) *
      pureState (applyMat (liftB U2) ψBefore2)).trace =
      ((P_A ⊗ₖ E2 g) * pureState ψBefore2).trace := by
    rw [pureState_applyMat, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    have hlift : (liftB (A := ASRA N) U2)ᴴ *
        (P_A ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ measB.effect g)) * liftB U2 =
        P_A ⊗ₖ E2 g := by
      have hlb : ∀ V : Matrix (ASRMsg N × B') (ASRMsg N × B') ℂ,
          liftB (A := ASRA N) V = 1 ⊗ₖ V := fun V => by
        ext ⟨a₁, mb₁⟩ ⟨a₂, mb₂⟩
        simp [liftB_apply, kroneckerMap_apply, Matrix.one_apply]
      rw [liftB_conjTranspose, hE2 g, hlb, hlb]
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    rw [hlift]
  rw [hconj]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply]
  rw [Fintype.sum_prod_type]
  have hcol : ∀ a₁ : ASRA N,
      (∑ mb₁ : ASRMsg N × B', ∑ x : ASRA N × (ASRMsg N × B'),
        (P_A ⊗ₖ E2 g) (a₁, mb₁) x * (ψBefore2.ofLp x * star (ψBefore2.ofLp (a₁, mb₁)))) =
      ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ *
        ∑ q₂ : QReg N, ∑ z₁ : MB2, ∑ z₂ : MB2,
          (eff a₁.2.1 a₁.2.2.1 a₁.2.2.2 a₁.1 q₂ * F a₁.2.1 a₁.2.2.1 g z₁ z₂) *
            (ψ0Split.ofLp (q₂, z₂) * star (ψ0Split.ofLp (a₁.1, z₁))) := by
    rintro ⟨q₁, sr, xp, cA⟩
    have hinner : ∀ mb₁ : ASRMsg N × B',
        (∑ x : ASRA N × (ASRMsg N × B'),
          (P_A ⊗ₖ E2 g) ((q₁, sr, xp, cA), mb₁) x *
            (ψBefore2.ofLp x * star (ψBefore2.ofLp ((q₁, sr, xp, cA), mb₁)))) =
        ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ *
          ∑ q₂ : QReg N, ∑ mb₂ : ASRMsg N × B',
            (eff sr xp cA q₁ q₂ * E2 g mb₁ mb₂) *
              ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂ *
                star ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁)) := by
      intro mb₁
      rw [Fintype.sum_prod_type]
      have h1 : ∀ a₂ : ASRA N,
          (∑ mb₂ : ASRMsg N × B',
            (P_A ⊗ₖ E2 g) ((q₁, sr, xp, cA), mb₁) (a₂, mb₂) *
              (ψBefore2.ofLp (a₂, mb₂) * star (ψBefore2.ofLp ((q₁, sr, xp, cA), mb₁)))) =
          if a₂.2 = (sr, xp, cA) then
            ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ *
              ∑ mb₂ : ASRMsg N × B',
                (eff sr xp cA q₁ a₂.1 * E2 g mb₁ mb₂) *
                  ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (a₂.1, z))) mb₂ *
                    star ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁))
          else 0 := by
        intro ⟨q₂, c₂⟩
        by_cases hc : c₂ = (sr, xp, cA)
        · subst hc
          simp only [ite_true, kroneckerMap_apply, hPA, Finset.mul_sum]
          refine Finset.sum_congr rfl fun mb₂ _ => ?_
          rw [hψBefore2 q₂ sr xp cA mb₂, hψBefore2 q₁ sr xp cA mb₁, star_mul]
          calc (eff sr xp cA q₁ q₂ * E2 g mb₁ mb₂) *
                ((((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
                    (V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂) *
                  (star ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁) *
                    star (((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) :
                      ℝ) : ℂ)⁻¹)))
              = ((((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹) *
                  star (((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) :
                    ℝ) : ℂ)⁻¹)) *
                ((eff sr xp cA q₁ q₂ * E2 g mb₁ mb₂) *
                  ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂ *
                    star ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁))) := by ring
            _ = _ := by rw [hcA]
        · simp only [hc, ite_false]
          refine Finset.sum_eq_zero fun mb₂ _ => ?_
          simp [kroneckerMap_apply, hPA, Ne.symm hc]
      trans (∑ a₂ : ASRA N,
          if a₂.2 = (sr, xp, cA) then
            ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ *
              ∑ mb₂ : ASRMsg N × B',
                (eff sr xp cA q₁ a₂.1 * E2 g mb₁ mb₂) *
                  ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (a₂.1, z))) mb₂ *
                    star ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁))
          else 0)
      · exact Finset.sum_congr rfl fun a₂ _ => h1 a₂
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₂ _ => ?_
      rw [Finset.sum_eq_single (sr, xp, cA)]
      · simp
      · intro c₂ _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    trans (∑ mb₁ : ASRMsg N × B',
        ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ *
          ∑ q₂ : QReg N, ∑ mb₂ : ASRMsg N × B',
            (eff sr xp cA q₁ q₂ * E2 g mb₁ mb₂) *
              ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂ *
                star ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁)))
    · exact Finset.sum_congr rfl fun mb₁ _ => hinner mb₁
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    have hF_quad :
        (∑ mb₁ : ASRMsg N × B', ∑ mb₂ : ASRMsg N × B',
          (eff sr xp cA q₁ q₂ * E2 g mb₁ mb₂) *
            ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂ *
              star ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁))) =
        eff sr xp cA q₁ q₂ *
          (star (fun z => ψ0Split.ofLp (q₁, z)) ⬝ᵥ
            (F sr xp g *ᵥ (fun z => ψ0Split.ofLp (q₂, z)))) := by
      have h1 : (∑ mb₁ : ASRMsg N × B', ∑ mb₂ : ASRMsg N × B',
            (eff sr xp cA q₁ q₂ * E2 g mb₁ mb₂) *
              ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))) mb₂ *
                star ((V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) mb₁))) =
          eff sr xp cA q₁ q₂ *
            (star (V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))) ⬝ᵥ
              (E2 g *ᵥ (V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))))) := by
        let v₁ := V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₁, z))
        let v₂ := V sr xp *ᵥ (fun z => ψ0Split.ofLp (q₂, z))
        change (∑ mb₁, ∑ mb₂, (eff sr xp cA q₁ q₂ * E2 g mb₁ mb₂) * (v₂ mb₂ * star (v₁ mb₁))) =
          eff sr xp cA q₁ q₂ * (star v₁ ⬝ᵥ (E2 g *ᵥ v₂))
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun mb₁ _ => Finset.sum_congr rfl fun mb₂ _ => by ring
      rw [h1, hF sr xp g, star_mulVec_dotProduct_mulVec_bob]
    rw [hF_quad]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => by ring
  trans (∑ a₁ : ASRA N,
      ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ *
        ∑ q₂ : QReg N, ∑ z₁ : MB2, ∑ z₂ : MB2,
          (eff a₁.2.1 a₁.2.2.1 a₁.2.2.2 a₁.1 q₂ * F a₁.2.1 a₁.2.2.1 g z₁ z₂) *
            (ψ0Split.ofLp (q₂, z₂) * star (ψ0Split.ofLp (a₁.1, z₁))))
  · exact Finset.sum_congr rfl fun a₁ _ => hcol a₁
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  congr 1
  simp_rw [Fintype.sum_prod_type (α₁ := TestSubset N × UntestedIdx N),
    Fintype.sum_prod_type (α₁ := TestAnn N × Bool)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sr _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun xp _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun cA _ => ?_
  simp only [kroneckerMap_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.sum_comm]

/-- For any `ε ∈ (0, 1/8)` and `N` large enough, `rotBobCheatingProb (protocolASR N hN)` is
bounded by `3/4 + (3/2) * (√ε + ε) + 2 * (1 - ε / 2) ^ √N + 2 * (1 - ε ^ 2) ^ √N`. -/
theorem protocolASR_bobCheatingProb_le_diag
    (ε : ℝ) (hε0 : 0 < ε) (hε8 : ε < 1 / 8)
    (N : ℕ) (hN4 : 4 ≤ N)
    (hdelta : ((Nat.sqrt N : ℝ) + 1) / ((N : ℝ) - (Nat.sqrt N : ℝ) - 1) ≤ ε / 2) :
    rotBobCheatingProb (protocolASR N (by omega)) ≤
      3 / 4 + (3 / 2) * (Real.sqrt ε + ε) +
        2 * (1 - ε / 2) ^ (Nat.sqrt N) + 2 * (1 - ε ^ 2) ^ (Nat.sqrt N) := by
  let _ : DecidableEq (ASRA N) := Classical.decEq _
  let _ : DecidableEq (ASRMsg N) := Classical.decEq _
  have hN : 2 ≤ N := by omega
  let k := Nat.sqrt N
  let D := asrDiagMat ε N
  let B := asrDiagBound ε N
  have hD_dom : ∀ (sr : TestSubset N × UntestedIdx N) (xS : TestAnn N) (sgn : Bool),
      (D sr - (if sgn then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xS asrZXOp).PosSemidef :=
    fun sr xS sgn => asrDiagMat_dom ε hε0 N sr xS sgn
  have hD_avg_le : (((B : ℝ) : ℂ) • (1 : Matrix (QReg N) (QReg N) ℂ) -
      (((Fintype.card (TestSubset N × UntestedIdx N) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ sr : TestSubset N × UntestedIdx N, D sr).PosSemidef :=
    asrDiagMat_avg_le ε hε0 hε8 N hN4 hdelta
  -- STEP 3: Now bound `rotBobSuccessProb (protocolASR N hN) S` for arbitrary `S`!
  refine rotBobCheatingProb_le fun S => ?_
  let B' := Fin (S.ancDim + 1)
  let uA : Fin 3 → Matrix (ASRA N × ASRMsg N) (ASRA N × ASRMsg N) ℂ :=
    (protocolASR N hN).unitaryA
  let uB : Fin 3 → Matrix (ASRMsg N × B') (ASRMsg N × B') ℂ := S.unitaryB
  have huB : ∀ r : Fin 3, uB r ∈ unitaryGroup (ASRMsg N × B') ℂ := S.unitaryB_mem
  let ψ0 : EuclideanSpace ℂ (ASRMsg N × B') :=
    applyMat (uB 0) (prodState (basisKet (defaultASRMsg N hN)) S.initB)
  have hnormψ0 : ‖ψ0‖ = 1 := by
    rw [norm_applyMat (huB 0), norm_prodState, norm_basisKet, S.initB_norm, one_mul]
  -- Rolled-back Round-2 POVM `E2 g` on `ASRMsg N × B'`.
  let U2 : Matrix (ASRMsg N × B') (ASRMsg N × B') ℂ := uB 2
  let E2 : Bool → Matrix (ASRMsg N × B') (ASRMsg N × B') ℂ := fun g =>
    U2ᴴ * ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ S.measB.effect g) * U2
  have hE2_psd : ∀ g, (E2 g).PosSemidef := fun g =>
    (PosSemidef.one.kronecker (S.measB.posSemidef g)).conjTranspose_mul_mul_same U2
  have hE2_sum : E2 false + E2 true = 1 := by
    dsimp only [E2]
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← Matrix.kronecker_add]
    have hs := S.measB.sum_effect
    rw [Fintype.sum_bool, add_comm (S.measB.effect true)] at hs
    rw [hs, one_kronecker_one, Matrix.mul_one]
    exact mem_unitaryGroup_iff'.mp (huB 2)
  -- For fixed `(sr, xp, g)`, build Bob's effective POVM `F sr xp g` on `(M.2 × B')`!
  let MB2 := ((TestSubset N × UntestedIdx N) × (TestAnn N × Bool)) × B'
  let _ : DecidableEq MB2 := Classical.decEq _
  let ψ0Split : EuclideanSpace ℂ (QReg N × MB2) :=
    WithLp.toLp 2 fun qb => ψ0.ofLp ((qb.1, qb.2.1), qb.2.2)
  have hnormψ0Split : ‖ψ0Split‖ = 1 := by
    let e0 : (QReg N × MB2) ≃ (ASRMsg N × B') :=
      { toFun := fun ⟨q, m2, b'⟩ => ((q, m2), b')
        invFun := fun ⟨⟨q, m2⟩, b'⟩ => (q, (m2, b'))
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    have hsq : ‖ψ0Split‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp e0.symm]
      simpa only [← EuclideanSpace.norm_sq_eq, hnormψ0, one_pow] using
        (show ∑ x : ASRMsg N × B', ‖ψ0Split.ofLp (e0.symm x)‖ ^ 2 = ∑ x, ‖ψ0.ofLp x‖ ^ 2 from rfl)
    nlinarith [norm_nonneg ψ0Split]
  let insSR (sr : TestSubset N × UntestedIdx N) : MB2 → ASRMsg N × B' :=
    fun ⟨⟨sr0', xp0'⟩, b'⟩ =>
      ((fun _ => (false, false), Equiv.swap (defaultSR N hN) sr sr0', xp0'), b')
  have hinsSR_inj : ∀ sr, Function.Injective (insSR sr) := by
    intro sr ⟨⟨s1, x1⟩, b1⟩ ⟨⟨s2, x2⟩, b2⟩ h
    simp only [insSR, Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext ((Equiv.swap (defaultSR N hN) sr).injective h.1.2.1) h.1.2.2) h.2
  let V (sr : TestSubset N × UntestedIdx N) (xp : TestAnn N × Bool) :
      Matrix (ASRMsg N × B') MB2 ℂ :=
    Matrix.of fun x z =>
      if x.1.2.2 = (fun _ => (false, false), false) then
        uB 1 ((x.1.1, x.1.2.1, xp), x.2) (insSR sr z)
      else 0
  let F (sr : TestSubset N × UntestedIdx N) (xp : TestAnn N × Bool) (g : Bool) :
      Matrix MB2 MB2 ℂ :=
    (V sr xp)ᴴ * E2 g * V sr xp
  have hF_psd : ∀ sr xp g, (F sr xp g).PosSemidef := fun sr xp g =>
    (hE2_psd g).conjTranspose_mul_mul_same (V sr xp)
  have hF_sum : ∀ sr : TestSubset N × UntestedIdx N,
      ∑ xp : TestAnn N × Bool, (F sr xp false + F sr xp true) = 1 := by
    intro sr
    have hsum_g : ∀ xp : TestAnn N × Bool, F sr xp false + F sr xp true = (V sr xp)ᴴ * V sr xp := by
      intro xp; dsimp only [F]
      rw [← Matrix.add_mul, ← Matrix.mul_add, hE2_sum, Matrix.mul_one]
    simp_rw [hsum_g]
    ext z₁ z₂
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, V, Matrix.of_apply,
      Matrix.one_apply]
    let eY : (ASRMsg N × B') ≃
        ((TestAnn N × Bool) × ((QReg N × (TestSubset N × UntestedIdx N)) × B')) :=
      { toFun := fun ⟨⟨q, sr', xp⟩, b'⟩ => (xp, ((q, sr'), b'))
        invFun := fun ⟨xp, ⟨q, sr'⟩, b'⟩ => ((q, sr', xp), b')
        left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl }
    have hcol : ∀ xp : TestAnn N × Bool,
        (∑ x : ASRMsg N × B',
          star (if x.1.2.2 = (fun _ => (false, false), false) then
              uB 1 ((x.1.1, x.1.2.1, xp), x.2) (insSR sr z₁) else 0) *
            (if x.1.2.2 = (fun _ => (false, false), false) then
              uB 1 ((x.1.1, x.1.2.1, xp), x.2) (insSR sr z₂) else 0)) =
        ∑ w : (QReg N × (TestSubset N × UntestedIdx N)) × B',
          star (uB 1 (eY.symm (xp, w)) (insSR sr z₁)) *
            uB 1 (eY.symm (xp, w)) (insSR sr z₂) := by
      intro xp
      let eX : (ASRMsg N × B') ≃
          ((TestAnn N × Bool) × ((QReg N × (TestSubset N × UntestedIdx N)) × B')) := eY
      rw [← Equiv.sum_comp eX.symm, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single (fun _ => (false, false), false)]
      · refine Finset.sum_congr rfl fun ⟨⟨q, sr'⟩, b'⟩ _ => by simp [eX, eY]
      · intro xp0 _ hne
        refine Finset.sum_eq_zero fun ⟨⟨q, sr'⟩, b'⟩ _ => by simp [eX, eY, hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcol]
    have hprod_sum :
        (∑ xp : TestAnn N × Bool,
          ∑ w : (QReg N × (TestSubset N × UntestedIdx N)) × B',
            star (uB 1 (eY.symm (xp, w)) (insSR sr z₁)) *
              uB 1 (eY.symm (xp, w)) (insSR sr z₂)) =
        ∑ p : (TestAnn N × Bool) × ((QReg N × (TestSubset N × UntestedIdx N)) × B'),
          star (uB 1 (eY.symm p) (insSR sr z₁)) *
            uB 1 (eY.symm p) (insSR sr z₂) :=
      (Fintype.sum_prod_type (fun p : (TestAnn N × Bool) ×
          ((QReg N × (TestSubset N × UntestedIdx N)) × B') =>
        star (uB 1 (eY.symm p) (insSR sr z₁)) * uB 1 (eY.symm p) (insSR sr z₂))).symm
    rw [hprod_sum]
    rw [Equiv.sum_comp eY.symm (fun x : ASRMsg N × B' =>
      star (uB 1 x (insSR sr z₁)) * uB 1 x (insSR sr z₂))]
    have hu1 : (uB 1)ᴴ * uB 1 = 1 := mem_unitaryGroup_iff'.mp (huB 1)
    have hentry := congrFun (congrFun hu1 (insSR sr z₁)) (insSR sr z₂)
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hentry
    rw [hentry]
    by_cases hz : z₁ = z₂
    · subst hz; simp
    · have hne : insSR sr z₁ ≠ insSR sr z₂ := fun h => hz (hinsSR_inj sr h)
      simp [hz, hne]
  -- Compute the state right before `uB 2`!
  let initM0 : EuclideanSpace ℂ (ASRMsg N) := basisKet (defaultASRMsg N hN)
  let initState : EuclideanSpace ℂ (ASRA N × (ASRMsg N × B')) :=
    prodState (asrInitA N hN) (prodState initM0 S.initB)
  let ψBefore2 : EuclideanSpace ℂ (ASRA N × (ASRMsg N × B')) :=
    applyMat (liftA (uA 2))
      (applyMat (liftB (uB 1))
        (applyMat (liftA (uA 1))
          (applyMat (liftB (uB 0)) initState)))
  have hψBefore2 : ∀ (qA : QReg N) (sr : TestSubset N × UntestedIdx N)
      (xp : TestAnn N × Bool) (cA : Bool) (mb : ASRMsg N × B'),
      ψBefore2.ofLp ((qA, sr, xp, cA), mb) =
        ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
          (V sr xp *ᵥ (fun z => ψ0Split.ofLp (qA, z))) mb := by
    intro qA sr xp cA ⟨m, b'⟩
    have hR0 : ∀ (a₁ : ASRA N) (mb₁ : ASRMsg N × B'),
        (applyMat (liftB (uB 0)) initState).ofLp (a₁, mb₁) =
        (asrInitA N hN).ofLp a₁ * ψ0.ofLp mb₁ := by
      intro a₁ mb₁
      simp only [applyMat_apply, mulVec, dotProduct, liftB_apply, ψ0, initState, initM0]
      rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single a₁]
      · simp only [ite_true, prodState_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun mb' _ => by ring
      · intro a' _ hne
        refine Finset.sum_eq_zero fun mb' _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    have huA1 : uA 1 = permUnitary (asrAliceEquiv1 N hN) := by
      ext x y
      simp [uA,
        protocolASR_unitaryA,
          permUnitary_apply, show (1 : Fin 3) ≠ 0 by decide]
    have huA2 : uA 2 = permUnitary (asrAliceEquiv2 N) := by
      ext x y
      simp [uA,
        protocolASR_unitaryA,
          permUnitary_apply, show (2 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 1 by decide]
    dsimp only [ψBefore2]
    rw [huA2, applyMat_liftA_permUnitary_apply]
    simp only [asrAliceEquiv2_symm_apply]
    let ψ1 : EuclideanSpace ℂ (ASRA N × (ASRMsg N × B')) :=
      applyMat (liftA (uA 1)) (applyMat (liftB (uB 0)) initState)
    change (applyMat (liftB (uB 1)) ψ1).ofLp ((qA, sr, m.2.2, cA), (m.1, m.2.1, xp), b') = _
    simp only [applyMat_apply, mulVec, dotProduct, liftB_apply]
    rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single (qA, sr, m.2.2, cA)]
    · simp only [ite_true]
      have hA1 : ∀ mb' : ASRMsg N × B',
          ψ1.ofLp ((qA, sr, m.2.2, cA), mb') =
          if m.2.2 = (fun _ => (false, false), false) ∧ mb'.1.1 = (fun _ => (false, false)) then
            ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
              ψ0Split.ofLp (qA, ((Equiv.swap (defaultSR N hN) sr mb'.1.2.1, mb'.1.2.2), mb'.2))
          else 0 := by
        intro ⟨⟨q', sr', xp'⟩, b₂'⟩
        dsimp only [ψ1]
        rw [huA1, applyMat_liftA_permUnitary_apply, hR0]
        simp only [asrAliceEquiv1_symm_apply,
          asrInitA_apply, ψ0Split]
        by_cases h1 : m.2.2 = (fun _ => (false, false), false) ∧ q' = (fun _ => (false, false))
        · simp only [h1.1, h1.2, and_self, ite_true]
        · have h1' :
              ¬ (q' = (fun _ => (false, false)) ∧ m.2.2 = (fun _ => (false, false), false)) :=
            fun ⟨a, b⟩ => h1 ⟨b, a⟩
          simp only [h1, h1', ite_false, zero_mul]
      trans (∑ mb' : ASRMsg N × B',
          uB 1 ((m.1, m.2.1, xp), b') mb' *
            (if m.2.2 = (fun _ => (false, false), false) ∧ mb'.1.1 = (fun _ => (false, false)) then
              ((Real.sqrt (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)) : ℝ) : ℂ)⁻¹ *
                ψ0Split.ofLp (qA, ((Equiv.swap (defaultSR N hN) sr mb'.1.2.1, mb'.1.2.2), mb'.2))
            else 0))
      · refine Finset.sum_congr rfl fun mb' _ => congrArg _ (hA1 mb')
      by_cases hm2 : m.2.2 = (fun _ => (false, false), false)
      · simp only [hm2, true_and, V, Matrix.of_apply, ite_true, Finset.mul_sum]
        let eM : (ASRMsg N × B') ≃ (QReg N × MB2) :=
          { toFun := fun p => (p.1.1, ((p.1.2.1, p.1.2.2), p.2))
            invFun := fun p => ((p.1, p.2.1.1, p.2.1.2), p.2.2)
            left_inv := fun ⟨⟨_, _, _⟩, _⟩ => rfl
            right_inv := fun ⟨_, ⟨_, _⟩, _⟩ => rfl }
        rw [← Equiv.sum_comp eM.symm, Fintype.sum_prod_type]
        rw [Finset.sum_eq_single (fun _ => (false, false))]
        · let swMB2 : MB2 ≃ MB2 :=
            { toFun := fun z => ((Equiv.swap (defaultSR N hN) sr z.1.1, z.1.2), z.2)
              invFun := fun z => ((Equiv.swap (defaultSR N hN) sr z.1.1, z.1.2), z.2)
              left_inv := fun ⟨⟨_, _⟩, _⟩ => by simp
              right_inv := fun ⟨⟨_, _⟩, _⟩ => by simp }
          rw [← Equiv.sum_comp swMB2]
          refine Finset.sum_congr rfl fun ⟨⟨sr0', xp0'⟩, b₂'⟩ _ => ?_
          simp only [eM, swMB2, insSR, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
            Equiv.swap_apply_self, ite_true]
          ring
        · intro q' _ hne
          refine Finset.sum_eq_zero fun z _ => by
            simp only [eM, Equiv.coe_fn_symm_mk, hne, ite_false, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp only [hm2, false_and, ite_false, mul_zero, Finset.sum_const_zero, V, Matrix.of_apply,
          zero_mul]
    · intro a' _ hne
      refine Finset.sum_eq_zero fun mb' _ => by simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  -- Express `rotBobSuccessProb (protocolASR N hN) S` using `asrBranchEffect_abort_avg` and `F`!
  let ψf : EuclideanSpace ℂ (ASRA N × (ASRMsg N × B')) := (protocolASR N hN).bobCheatState S
  have hstate_eq : ψf = applyMat (liftB U2) ψBefore2 := by
    dsimp only [ψf]
    rw [TwoPartyProtocol.bobCheatState_eq]
    have hinit : (protocolASR N hN).initM = initM0 := by
      ext m; simp [protocolASR_initM,
        initM0]
    change runRounds 3 uA uB
        (prodState (asrInitA N hN) (prodState (protocolASR N hN).initM S.initB)) = _
    rw [hinit]
    rw [runRounds_succ, runRounds_succ, runRounds_succ, runRounds_zero]
    have h11 : ((Fin.last 1 : Fin 2).castSucc : Fin 3) = 1 := by decide
    have h00 : (((Fin.last 0 : Fin 1).castSucc : Fin 2).castSucc : Fin 3) = 0 := by decide
    have huA0 : uA 0 = 1 := by
      ext x y; simp [uA,
        protocolASR_unitaryA]
    have h2eq : (Fin.last 2 : Fin 3) = 2 := rfl
    rw [h11, h00, huA0, liftA_one, applyMat_one, h2eq]
  have hpair : ∀ (eff : (TestSubset N × UntestedIdx N) → (TestAnn N × Bool) → Bool →
        Matrix (QReg N) (QReg N) ℂ) (P_A : Matrix (ASRA N) (ASRA N) ℂ)
      (_ : ∀ a₁ a₂ : ASRA N,
        P_A a₁ a₂ = if a₁.2 = a₂.2 then eff a₁.2.1 a₁.2.2.1 a₁.2.2.2 a₁.1 a₂.1 else 0)
      (g : Bool),
      ((P_A ⊗ₖ ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ S.measB.effect g)) *
        pureState ψf).trace =
      ((2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) : ℝ) : ℂ)⁻¹ *
        ∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ cA : Bool,
          ((eff sr xp cA ⊗ₖ F sr xp g) * pureState ψ0Split).trace := by
    intro eff P_A hPA g
    rw [hstate_eq]
    exact asrBob_pair_trace hN U2 E2 S.measB (fun _ => rfl) V F (fun _ _ _ => rfl)
      ψ0Split ψBefore2 hψBefore2 eff P_A hPA g
  -- Evaluate `rotBobSuccessProb (protocolASR N hN) S`:
  rw [rotBobSuccessProb_eq, Fintype.sum_option, Fintype.sum_bool]
  simp only [assertBit_some, assertBit_none]
  have hnone_eq : (protocolASR N hN).bobCheatProb S none true =
      (((asrMeasA N).effect none ⊗ₖ
        ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ S.measB.effect true)) *
        pureState ψf).trace.re := by
    rw [TwoPartyProtocol.bobCheatProb_eq]
    change jointProb (asrMeasA N) S.measB ψf none true = _
    simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
  have hsome_eq : (protocolASR N hN).bobCheatProb S (some true) false +
      (protocolASR N hN).bobCheatProb S (some false) false =
      ((((asrMeasA N).effect (some false) + (asrMeasA N).effect (some true)) ⊗ₖ
        ((1 : Matrix (ASRMsg N) (ASRMsg N) ℂ) ⊗ₖ S.measB.effect false)) *
        pureState ψf).trace.re := by
    rw [TwoPartyProtocol.bobCheatProb_eq, TwoPartyProtocol.bobCheatProb_eq]
    change jointProb (asrMeasA N) S.measB ψf (some true) false +
      jointProb (asrMeasA N) S.measB ψf (some false) false = _
    simp only [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
    rw [add_comm, ← Complex.add_re, ← trace_add, ← Matrix.add_mul, ← Matrix.add_kronecker]
  rw [hnone_eq, hsome_eq]
  have htr_none := hpair (fun sr xp cA => asrBranchEffect sr xp cA none)
    ((asrMeasA N).effect none) (fun a₁ a₂ => by simp [asrMeasA_effect_apply]) true
  have htr_some := hpair
    (fun sr xp cA => asrBranchEffect sr xp cA (some false) + asrBranchEffect sr xp cA (some true))
    ((asrMeasA N).effect (some false) + (asrMeasA N).effect (some true))
    (fun a₁ a₂ => by simp only [asrMeasA_effect_apply, Matrix.add_apply]; split_ifs <;> simp)
    false
  rw [htr_none, htr_some, ← Complex.add_re, ← mul_add]
  have hcombine :
      (∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ cA : Bool,
          ((asrBranchEffect sr xp cA none ⊗ₖ F sr xp true) * pureState ψ0Split).trace) +
      (∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ cA : Bool,
          (((asrBranchEffect sr xp cA (some false) + asrBranchEffect sr xp cA (some true)) ⊗ₖ
            F sr xp false) * pureState ψ0Split).trace) =
      ∑ sr : TestSubset N × UntestedIdx N,
        ((1 : Matrix (QReg N × MB2) (QReg N × MB2) ℂ) * pureState ψ0Split).trace +
      ∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ g : Bool,
        ((((if xor g xp.2 then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xp.1 asrZXOp) ⊗ₖ
          F sr xp g) * pureState ψ0Split).trace := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun sr _ => ?_
    rw [← Finset.sum_add_distrib]
    have hstep : ∀ xp : TestAnn N × Bool,
        (∑ cA : Bool, ((asrBranchEffect sr xp cA none ⊗ₖ F sr xp true) * pureState ψ0Split).trace) +
        (∑ cA : Bool, (((asrBranchEffect sr xp cA (some false) +
            asrBranchEffect sr xp cA (some true)) ⊗ₖ F sr xp false) * pureState ψ0Split).trace) =
        (((1 : Matrix (QReg N) (QReg N) ℂ) ⊗ₖ (F sr xp false + F sr xp true)) *
          pureState ψ0Split).trace +
        ∑ g : Bool,
          ((((if xor g xp.2 then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xp.1 asrZXOp) ⊗ₖ
            F sr xp g) * pureState ψ0Split).trace := by
      intro xp
      have hg : ∀ g : Bool,
          (∑ cA : Bool,
            (((if g then asrBranchEffect sr xp cA none
              else asrBranchEffect sr xp cA (some false) + asrBranchEffect sr xp cA (some true)) ⊗ₖ
                F sr xp g) * pureState ψ0Split).trace) =
          (((1 : Matrix (QReg N) (QReg N) ℂ) ⊗ₖ F sr xp g) * pureState ψ0Split).trace +
          ((((if xor g xp.2 then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xp.1 asrZXOp) ⊗ₖ
            F sr xp g) * pureState ψ0Split).trace := by
        intro g
        rw [← trace_sum, ← Finset.sum_mul]
        have hk : ∑ cA : Bool,
              ((if g then asrBranchEffect sr xp cA none
                else asrBranchEffect sr xp cA (some false) +
                  asrBranchEffect sr xp cA (some true)) ⊗ₖ
                  F sr xp g) =
            (∑ cA : Bool,
              if g then asrBranchEffect sr xp cA none
              else asrBranchEffect sr xp cA (some false) + asrBranchEffect sr xp cA (some true)) ⊗ₖ
                F sr xp g := by
          ext ⟨q₁, z₁⟩ ⟨q₂, z₂⟩
          cases g <;> simp [Matrix.sum_apply, kroneckerMap_apply, add_mul]
        rw [hk, asrBranchEffect_abort_avg sr xp g, Matrix.add_kronecker, Matrix.add_mul, trace_add]
      have hgt := hg true
      have hgf := hg false
      simp only [Bool.false_eq_true, ↓reduceIte] at hgt hgf
      rw [hgt, hgf, Fintype.sum_bool, Matrix.kronecker_add, Matrix.add_mul, trace_add]
      ring
    simp_rw [hstep, Finset.sum_add_distrib]
    congr 1
    rw [← trace_sum, ← Finset.sum_mul]
    have hsumF : ∑ xp : TestAnn N × Bool,
          ((1 : Matrix (QReg N) (QReg N) ℂ) ⊗ₖ (F sr xp false + F sr xp true)) = 1 := by
      rw [← one_kronecker_one, ← hF_sum sr]
      ext ⟨q₁, z₁⟩ ⟨q₂, z₂⟩; simp [Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]
    rw [hsumF]
  rw [hcombine]
  have htr1 : ((1 : Matrix (QReg N × MB2) (QReg N × MB2) ℂ) * pureState ψ0Split).trace = 1 := by
    rw [Matrix.one_mul, trace_pureState]
    have hsq : ‖ψ0Split‖ ^ 2 = 1 := by rw [hnormψ0Split, one_pow]
    exact_mod_cast hsq
  have hsub_kron : ∀ {α β : Type} (X Y : Matrix α α ℂ) (Z : Matrix β β ℂ),
      (X - Y) ⊗ₖ Z = X ⊗ₖ Z - Y ⊗ₖ Z := fun X Y Z => by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [kroneckerMap_apply, sub_mul]
  -- Apply `hD_dom` and `hD_avg_le`!
  have hdom_re :
      (∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ g : Bool,
        ((((if xor g xp.2 then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xp.1 asrZXOp) ⊗ₖ
          F sr xp g) * pureState ψ0Split).trace).re ≤
      (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) * B := by
    have hle1 : (∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ g : Bool,
          ((((if xor g xp.2 then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xp.1 asrZXOp) ⊗ₖ
            F sr xp g) * pureState ψ0Split).trace).re ≤
        (∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ g : Bool,
          ((D sr ⊗ₖ F sr xp g) * pureState ψ0Split).trace).re := by
      rw [Complex.re_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun sr _ => ?_
      rw [Complex.re_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun xp _ => ?_
      rw [Complex.re_sum, Complex.re_sum]
      refine Finset.sum_le_sum fun g _ => ?_
      have hpsd : ((D sr - (if xor g xp.2 then (-1 : ℂ) else 1) •
            asrPassAndSite sr.1 sr.2 xp.1 asrZXOp) ⊗ₖ F sr xp g).PosSemidef :=
        (hD_dom sr xp.1 (xor g xp.2)).kronecker (hF_psd sr xp g)
      have hnn := trace_mul_posSemidef_re_nonneg hpsd (posSemidef_pureState ψ0Split)
      rw [hsub_kron, Matrix.sub_mul, trace_sub, Complex.sub_re] at hnn
      linarith
    have hsumD : ∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ g : Bool,
          ((D sr ⊗ₖ F sr xp g) * pureState ψ0Split).trace =
        (((∑ sr : TestSubset N × UntestedIdx N, D sr) ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) *
          pureState ψ0Split).trace := by
      have hinner : ∀ sr : TestSubset N × UntestedIdx N,
          ∑ xp : TestAnn N × Bool, ∑ g : Bool, ((D sr ⊗ₖ F sr xp g) * pureState ψ0Split).trace =
          ((D sr ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) * pureState ψ0Split).trace := by
        intro sr
        simp_rw [Fintype.sum_bool, ← trace_add, ← Matrix.add_mul, ← Matrix.kronecker_add]
        rw [← trace_sum, ← Finset.sum_mul, ← hF_sum sr]
        congr 2
        ext ⟨q₁, z₁⟩ ⟨q₂, z₂⟩
        simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.add_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun xp _ => by ring
      simp_rw [hinner]
      rw [← trace_sum, ← Finset.sum_mul]
      congr 2
      ext ⟨q₁, z₁⟩ ⟨q₂, z₂⟩
      simp [Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]
    rw [hsumD] at hle1
    have hnn2 := trace_mul_posSemidef_re_nonneg
      (hD_avg_le.kronecker (PosSemidef.one (n := MB2))) (posSemidef_pureState ψ0Split)
    rw [hsub_kron, Matrix.smul_kronecker, Matrix.smul_kronecker, one_kronecker_one,
      Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, trace_sub, trace_smul, trace_smul,
      htr1, smul_eq_mul, smul_eq_mul, mul_one, Complex.sub_re, Complex.ofReal_re,
      Complex.re_ofReal_mul] at hnn2
    have hc_pos : (0 : ℝ) < (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
      exact_mod_cast card_testSubset_prod_pos N hN
    have hle2 : (((∑ sr : TestSubset N × UntestedIdx N, D sr) ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) *
          pureState ψ0Split).trace.re ≤ (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) * B := by
      have hleB : (Fintype.card (TestSubset N × UntestedIdx N) : ℝ)⁻¹ *
          (((∑ sr : TestSubset N × UntestedIdx N, D sr) ⊗ₖ (1 : Matrix MB2 MB2 ℂ)) *
            pureState ψ0Split).trace.re ≤ B := by linarith
      have hmul := mul_le_mul_of_nonneg_left hleB (le_of_lt hc_pos)
      rwa [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul] at hmul
    linarith
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.add_re]
  simp only [htr1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Complex.natCast_re]
  have hc_pos : (0 : ℝ) < (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) := by
    exact_mod_cast card_testSubset_prod_pos N hN
  calc (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ))⁻¹ *
        ((Fintype.card (TestSubset N × UntestedIdx N) : ℝ) +
          (∑ sr : TestSubset N × UntestedIdx N, ∑ xp : TestAnn N × Bool, ∑ g : Bool,
            ((((if xor g xp.2 then (-1 : ℂ) else 1) • asrPassAndSite sr.1 sr.2 xp.1 asrZXOp) ⊗ₖ
              F sr xp g) * pureState ψ0Split).trace).re)
      ≤ (2 * (Fintype.card (TestSubset N × UntestedIdx N) : ℝ))⁻¹ *
        ((Fintype.card (TestSubset N × UntestedIdx N) : ℝ) +
          (Fintype.card (TestSubset N × UntestedIdx N) : ℝ) * B) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 1 / 2 + B / 2 := by field_simp
    _ = 3 / 4 + (3 / 2) * (Real.sqrt ε + ε) +
        2 * (1 - ε / 2) ^ k + 2 * (1 - ε ^ 2) ^ k := by dsimp only [B, asrDiagBound, k]; ring


end Papers.arxiv_2507_04015
