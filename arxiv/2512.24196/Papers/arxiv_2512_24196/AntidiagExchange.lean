module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24196.StaircaseTransfer
public import Papers.arxiv_2512_24196.VertexOperators
public import Papers.arxiv_2512_24196.MacMahonRatios
public import Papers.arxiv_2512_24196.AntidiagInfiniteOps

/-!
# Checkerboard $E_\pm$-Exchange Laws and Antidiagonal $E_+$-Moves

Formalization of the first half of Section 4.2 (lines 2302–2369) of Yijie Lin, *"On the 1-leg
Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under
standard Lean axioms:

1. **Single-step checkerboard $E_\pm$ exchange laws & middle-block operators**: `midStep2`,
   `midBlock4`, `midChain`, weight-grading, scalar-linearity, degreewise agreement, and infinite
   tail pulling lemmas.
2. **Antidiagonal $E_+$-move lemmas**: Lemmas 4.17, 4.18 (parts 1–2), and 4.19
   (`\label{antidiag-E-move-1}` through `\label{antidiag-E-move-3}`, lines 2304–2369).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Single-step checkerboard `E_±` exchange laws and middle-block operators -/

section CheckerExchange

private lemma z2z2CheckerWeight_eq {σ : Type*} (q : Z2Z2 → MvPowerSeries σ ℚ) (g h : Z2Z2) :
    z2z2CheckerWeight q g h = compCheckerWeightOp (q g) (q h) := rfl

private lemma evalLoweringFn_opEPlus_compCheckerWeightOp (x : PSHalf) (g h : Z2Z2)
    (Ψ : CompPartFock PSHalf) :
    evalLoweringFn (opEPlus x) (compCheckerWeightOp (qHalf g) (qHalf h) Ψ) =
      compCheckerWeightOp (qHalf g) (qHalf h)
        (evalLoweringFn (opEPlus (x * (sHalf g * sHalf h))) Ψ) := by
  classical
  have hfl : IsFormalLowering (opEPlus (x * (sHalf g * sHalf h))) :=
    isFormalLowering_opEPlus (by simp)
  have hmat (lam μ : YoungDiagram) :
      opEPlus x (partKet PSHalf lam) μ *
          (qHalf g ^ evenParityCount lam * qHalf h ^ oddParityCount lam) =
        (qHalf g ^ evenParityCount μ * qHalf h ^ oddParityCount μ) *
          opEPlus (x * (sHalf g * sHalf h)) (partKet PSHalf lam) μ := by
    have hmul := congrArg (fun T : PartEnd PSHalf ↦ T (partKet PSHalf lam) μ)
      (checkerWeightOp_mul_opEPlus x (sHalf g) (sHalf h))
    simp only [mul_apply_eq_comp, checkerWeightOp_partKet, map_smul, Finsupp.smul_apply,
      smul_eq_mul, checkerWeightOp_apply, ← qHalf_eq_sHalf_sq] at hmul
    rw [mul_comm (opEPlus x _ _)]
    exact hmul.symm
  funext μ; ext d
  rw [compCheckerWeightOp_apply]
  change (∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
      coeff d (opEPlus x (partKet PSHalf lam) μ *
        compCheckerWeightOp (qHalf g) (qHalf h) Ψ lam)) =
    coeff d ((qHalf g ^ evenParityCount μ * qHalf h ^ oddParityCount μ) *
      evalLoweringFn (opEPlus (x * (sHalf g * sHalf h))) Ψ μ)
  have hlhs : (∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
      coeff d (opEPlus x (partKet PSHalf lam) μ *
        compCheckerWeightOp (qHalf g) (qHalf h) Ψ lam)) =
      ∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
        coeff d ((qHalf g ^ evenParityCount μ * qHalf h ^ oddParityCount μ) *
          (opEPlus (x * (sHalf g * sHalf h)) (partKet PSHalf lam) μ * Ψ lam)) :=
    Finset.sum_congr rfl fun lam _ ↦ by
      rw [compCheckerWeightOp_apply, ← mul_assoc, hmat, mul_assoc]
  rw [hlhs, Finset.sum_congr rfl fun _ _ ↦ MvPowerSeries.coeff_mul _ _ _, Finset.sum_comm,
    MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hdeg := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at hdeg
  rw [← Finset.mul_sum]
  congr 1
  change _ = ∑ lam ∈ youngDiagramsLeCard (μ.card + p.2.degree),
    coeff p.2 (opEPlus (x * (sHalf g * sHalf h)) (partKet PSHalf lam) μ * Ψ lam)
  symm
  refine Finset.sum_subset (fun _ h ↦ mem_youngDiagramsLeCard.mpr
      ((mem_youngDiagramsLeCard.mp h).trans (by omega))) fun lam _ hn ↦ ?_
  have hlt := not_le.mp (mt mem_youngDiagramsLeCard.mpr hn)
  exact coeff_mul_eq_zero_of_lt' (a := lam.card - μ.card) (b := 0) (by omega)
    (hfl lam μ).2 (fun _ h ↦ by omega)

theorem checkerStep_pos_false_eq_true_opEPlus (g h : Z2Z2)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    checkerStep qHalf g h false 1 Ψ =
      checkerStep qHalf g h true 1 (evalLoweringFn (opEPlus 1) Ψ) := by
  simp only [checkerStep_def, transferStep_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 1),
    Bool.false_eq_true, ↓reduceIte]
  rw [gammaPlus_eq_gammaPrimePlus_mul_opEPlus 1,
    evalLoweringFn_mul (gammaPrimePlus_le' 1) (opEPlus_le 1) (Or.inr hΨ)]

theorem evalLoweringFn_opEPlus_checkerStep_pos (x : PSHalf) (g h : Z2Z2) (isPrime : Bool)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    evalLoweringFn (opEPlus x) (checkerStep qHalf g h isPrime 1 Ψ) =
      checkerStep qHalf g h isPrime 1
        (evalLoweringFn (opEPlus (x * (sHalf g * sHalf h))) Ψ) := by
  simp only [checkerStep_def, z2z2CheckerWeight_eq,
    transferStep_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 1)]
  rw [evalLoweringFn_opEPlus_compCheckerWeightOp]
  congr 1
  cases isPrime
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← evalLoweringFn_mul (opEPlus_le _) (gammaPlus_le' 1) (Or.inr hΨ),
      (lemma2_6_same_sign_commute (x * (sHalf g * sHalf h)) 1).1.eq,
      evalLoweringFn_mul (gammaPlus_le' 1) (opEPlus_le _) (Or.inr hΨ)]
  · simp only [↓reduceIte]
    rw [← evalLoweringFn_mul (opEPlus_le _) (gammaPrimePlus_le' 1) (Or.inr hΨ),
      (lemma2_6_same_sign_commute (x * (sHalf g * sHalf h)) 1).2.2.1.eq,
      evalLoweringFn_mul (gammaPrimePlus_le' 1) (opEPlus_le _) (Or.inr hΨ)]

theorem evalLoweringFn_opEPlus_checkerStep_neg_false (x : PSHalf) (g h : Z2Z2)
    (Ψ : CompPartFock PSHalf) :
    evalLoweringFn (opEPlus x) (checkerStep qHalf g h false (-1) Ψ) =
      (1 - x ^ 2 * (qHalf g * qHalf h))⁻¹ •
        checkerStep qHalf g h false (-1)
          (evalLoweringFn (opEPlus (x * (sHalf g * sHalf h))) Ψ) := by
  simp only [checkerStep_def, z2z2CheckerWeight_eq,
    transferStep_of_neg _ _ (by omega : (-1 : ℤ) < 0), Bool.false_eq_true, ↓reduceIte]
  rw [evalLoweringFn_opEPlus_compCheckerWeightOp,
    evalLoweringFn_opEPlus_gammaMinus _ 1 Ψ (Or.inl (by simp)), map_smul]
  congr 2; simp only [mul_one, qHalf_eq_sHalf_sq]; ring

theorem checkerStep_neg_false_eq_opEMinus_true (g h : Z2Z2) (Ψ : CompPartFock PSHalf) :
    checkerStep qHalf g h false (-1) Ψ =
      opEMinus (sHalf g * sHalf h) (checkerStep qHalf g h true (-1) Ψ) := by
  simp only [checkerStep_def, z2z2CheckerWeight_eq,
    transferStep_of_neg _ _ (by omega : (-1 : ℤ) < 0), Bool.false_eq_true, ↓reduceIte]
  rw [gammaMinus_eq_gammaPrimeMinus_mul_opEMinus 1,
    (lemma2_6_same_sign_commute 1 1).2.2.2.1.symm.eq, mul_apply_eq_comp, ← mul_apply_eq_comp]
  have h := opEMinus_mul_compCheckerWeightOp (1 : PSHalf) (sHalf g) (sHalf h)
  simp only [one_mul, ← qHalf_eq_sHalf_sq] at h
  rw [← h, mul_apply_eq_comp]

theorem checkerStep_neg_opEMinus (x : PSHalf) (g h : Z2Z2) (isPrime : Bool)
    (Ψ : CompPartFock PSHalf) :
    checkerStep qHalf g h isPrime (-1) (opEMinus x Ψ) =
      opEMinus (x * (sHalf g * sHalf h)) (checkerStep qHalf g h isPrime (-1) Ψ) := by
  simp only [checkerStep_def, z2z2CheckerWeight_eq,
    transferStep_of_neg _ _ (by omega : (-1 : ℤ) < 0)]
  have hw := opEMinus_mul_compCheckerWeightOp x (sHalf g) (sHalf h)
  simp only [← qHalf_eq_sHalf_sq] at hw
  cases isPrime
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [← mul_apply_eq_comp (gammaMinus 1), (lemma2_6_same_sign_commute x 1).2.1.symm.eq,
      mul_apply_eq_comp, ← mul_apply_eq_comp, ← hw, mul_apply_eq_comp]
  · simp only [↓reduceIte]
    rw [← mul_apply_eq_comp (gammaPrimeMinus 1),
      (lemma2_6_same_sign_commute x 1).2.2.2.1.symm.eq,
      mul_apply_eq_comp, ← mul_apply_eq_comp, ← hw, mul_apply_eq_comp]

theorem checkerStep_pos_false_opEMinus {x : PSHalf} (hx : constantCoeff x = 0)
    (g h : Z2Z2) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    checkerStep qHalf g h false 1 (opEMinus x Ψ) =
      (1 - x ^ 2)⁻¹ • opEMinus (x * (sHalf g * sHalf h)) (checkerStep qHalf g h false 1 Ψ) := by
  simp only [checkerStep_def, z2z2CheckerWeight_eq,
    transferStep_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 1), Bool.false_eq_true, ↓reduceIte]
  rw [evalLoweringFn_gammaPlus_opEMinus 1 x Ψ (Or.inr ⟨hΨ, hx⟩), one_mul, map_smul,
    ← mul_apply_eq_comp]
  have hw := opEMinus_mul_compCheckerWeightOp x (sHalf g) (sHalf h)
  simp only [← qHalf_eq_sHalf_sq] at hw
  rw [← hw, mul_apply_eq_comp]

theorem checkerStep_pos_true_opEMinus {x : PSHalf} (hx : constantCoeff x = 0)
    (g h : Z2Z2) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    checkerStep qHalf g h true 1 (opEMinus x Ψ) =
      (1 - x ^ 2) • opEMinus (x * (sHalf g * sHalf h)) (checkerStep qHalf g h true 1 Ψ) := by
  simp only [checkerStep_def, z2z2CheckerWeight_eq,
    transferStep_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 1), ↓reduceIte]
  rw [evalLoweringFn_gammaPrimePlus_opEMinus 1 x Ψ (Or.inr ⟨hΨ, hx⟩), one_mul, map_smul,
    ← mul_apply_eq_comp]
  have hw := opEMinus_mul_compCheckerWeightOp x (sHalf g) (sHalf h)
  simp only [← qHalf_eq_sHalf_sq] at hw
  rw [← hw, mul_apply_eq_comp]

/-- Two-step antidiagonal middle block $Q_{z_1 z_2} \Gamma^{\sharp}_-(1) Q_{z_3 z_4}
\Gamma^{\sharp}_+(1)$. -/
@[expose] noncomputable def midStep2 {σ : Type*} (q : Z2Z2 → MvPowerSeries σ ℚ)
    (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) :
    CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ) :=
  checkerStep q z₁ z₂ p₁ (-1) ∘ checkerStep q z₃ z₄ p₂ 1

theorem midStep2_def {σ : Type*} (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ z₃ z₄ : Z2Z2)
    (p₁ p₂ : Bool) :
    midStep2 q z₁ z₂ z₃ z₄ p₁ p₂ =
      checkerStep q z₁ z₂ p₁ (-1) ∘ checkerStep q z₃ z₄ p₂ 1 := by rfl

/-- Four-step antidiagonal middle block
$Q_{z_1 z_2}\Gamma^{\sharp}_-(1) Q_{z_3 z_4}\Gamma^{\sharp}_+(1) Q_{z_2 z_1}\Gamma^{\sharp}_-(1)
Q_{z_4 z_3}\Gamma^{\sharp}_+(1)$. -/
@[expose] noncomputable def midBlock4 {σ : Type*} (q : Z2Z2 → MvPowerSeries σ ℚ)
    (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) :
    CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ) :=
  midStep2 q z₁ z₂ z₃ z₄ p₁ p₂ ∘ midStep2 q z₂ z₁ z₄ z₃ p₁ p₂

theorem midBlock4_def {σ : Type*} (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ z₃ z₄ : Z2Z2)
    (p₁ p₂ : Bool) :
    midBlock4 q z₁ z₂ z₃ z₄ p₁ p₂ =
      midStep2 q z₁ z₂ z₃ z₄ p₁ p₂ ∘ midStep2 q z₂ z₁ z₄ z₃ p₁ p₂ := by rfl

/-- Middle staircase transfer chain of $l$ four-step blocks followed by $k \in \{0, 1\}$ two-step
block. -/
@[expose] noncomputable def midChain {σ : Type*} (q : Z2Z2 → MvPowerSeries σ ℚ)
    (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (l k : ℕ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    CompPartFock (MvPowerSeries σ ℚ) :=
  (midBlock4 q z₁ z₂ z₃ z₄ p₁ p₂)^[l]
    (if k = 0 then Ψ else midStep2 q z₁ z₂ z₃ z₄ p₁ p₂ Ψ)

theorem midChain_def {σ : Type*} (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ z₃ z₄ : Z2Z2)
    (p₁ p₂ : Bool) (l k : ℕ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    midChain q z₁ z₂ z₃ z₄ p₁ p₂ l k Ψ =
      (midBlock4 q z₁ z₂ z₃ z₄ p₁ p₂)^[l]
        (if k = 0 then Ψ else midStep2 q z₁ z₂ z₃ z₄ p₁ p₂ Ψ) := by rfl

theorem midChain_succ {σ : Type*} (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ z₃ z₄ : Z2Z2)
    (p₁ p₂ : Bool) (l k : ℕ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    midChain q z₁ z₂ z₃ z₄ p₁ p₂ (l + 1) k Ψ =
      midBlock4 q z₁ z₂ z₃ z₄ p₁ p₂ (midChain q z₁ z₂ z₃ z₄ p₁ p₂ l k Ψ) :=
  Function.iterate_succ_apply' _ l _

end CheckerExchange

/-! ### 2. Antidiagonal $E_+$-move laws (Lemmas 4.17–4.19) -/

section AntidiagEMoves

theorem isLoweringBlock_checker2 (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) :
    IsLoweringBlock (checkerStep qHalf z₁ z₂ p₁ 1 ∘ checkerStep qHalf z₃ z₄ p₂ 1) :=
  (isLoweringBlock_transferStep_checker (constantCoeff_qHalf z₁) (constantCoeff_qHalf z₂) p₁
    (by omega)).comp (isLoweringBlock_transferStep_checker (constantCoeff_qHalf z₃)
      (constantCoeff_qHalf z₄) p₂ (by omega))

theorem isRaisingBlock_checker2 (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) :
    IsRaisingBlock (checkerStep qHalf z₁ z₂ p₁ (-1) ∘ checkerStep qHalf z₃ z₄ p₂ (-1)) :=
  (isRaisingBlock_transferStep_checker (constantCoeff_qHalf z₁) (constantCoeff_qHalf z₂) p₁
    (by omega)).comp (isRaisingBlock_transferStep_checker (constantCoeff_qHalf z₃)
      (constantCoeff_qHalf z₄) p₂ (by omega))

theorem isWeightGradedKet_checkerStep_qHalf (g h : Z2Z2) (p : Bool) (s : ℤ)
    (Ψ : CompPartFock PSHalf) : IsWeightGradedKet (checkerStep qHalf g h p s Ψ) := by
  by_cases hs : 0 ≤ s
  · rw [checkerStep_def, z2z2CheckerWeight_eq, transferStep_of_nonneg _ _ hs]
    exact isWeightGradedKet_compCheckerWeightOp_of_zero (constantCoeff_qHalf g)
      (constantCoeff_qHalf h) _
  · rw [checkerStep_def, z2z2CheckerWeight_eq, transferStep_of_neg _ _ (not_le.mp hs)]
    exact isWeightGradedKet_compCheckerWeightOp_of_zero (constantCoeff_qHalf g)
      (constantCoeff_qHalf h) _

theorem isWeightGradedKet_midStep2 (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (Ψ) :
    IsWeightGradedKet (midStep2 qHalf z₁ z₂ z₃ z₄ p₁ p₂ Ψ) := by
  rw [midStep2_def]
  exact isWeightGradedKet_checkerStep_qHalf z₁ z₂ p₁ (-1) _

theorem isWeightGradedKet_midBlock4 (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (Ψ) :
    IsWeightGradedKet (midBlock4 qHalf z₁ z₂ z₃ z₄ p₁ p₂ Ψ) := by
  rw [midBlock4_def]
  exact isWeightGradedKet_midStep2 z₁ z₂ z₃ z₄ p₁ p₂ _

theorem isWeightGradedKet_midChain (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (l k : ℕ)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (midChain qHalf z₁ z₂ z₃ z₄ p₁ p₂ l k Ψ) := by
  have hiter : ∀ n Φ, IsWeightGradedKet Φ →
      IsWeightGradedKet ((midBlock4 qHalf z₁ z₂ z₃ z₄ p₁ p₂)^[n] Φ) := fun n ↦ by
    induction n with
    | zero => intro _ h; exact h
    | succ n ih =>
      intro Φ hΦ; rw [Function.iterate_succ_apply']
      exact isWeightGradedKet_midBlock4 _ _ _ _ _ _ _
  rw [midChain_def]
  refine hiter l _ ?_; split_ifs
  exacts [hΨ, isWeightGradedKet_midStep2 _ _ _ _ _ _ _]

theorem checkerStep_qHalf_smul (g h : Z2Z2) (p : Bool) (s : ℤ) (c : PSHalf)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    checkerStep qHalf g h p s (c • Ψ) = c • checkerStep qHalf g h p s Ψ := by
  by_cases hs : 0 ≤ s
  · simp only [checkerStep_def, z2z2CheckerWeight_eq, transferStep_of_nonneg _ _ hs]
    rw [evalLoweringFn_smul (Or.inr hΨ), map_smul]
  · simp only [checkerStep_def, z2z2CheckerWeight_eq, transferStep_of_neg _ _ (not_le.mp hs)]
    cases p <;> simp [map_smul]

theorem midStep2_smul (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (c : PSHalf)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    midStep2 qHalf z₁ z₂ z₃ z₄ p₁ p₂ (c • Ψ) = c • midStep2 qHalf z₁ z₂ z₃ z₄ p₁ p₂ Ψ := by
  simp only [midStep2_def, Function.comp_apply, checkerStep_qHalf_smul z₃ z₄ p₂ 1 c hΨ,
    checkerStep_qHalf_smul z₁ z₂ p₁ (-1) c (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)]

theorem midBlock4_smul (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (c : PSHalf)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    midBlock4 qHalf z₁ z₂ z₃ z₄ p₁ p₂ (c • Ψ) = c • midBlock4 qHalf z₁ z₂ z₃ z₄ p₁ p₂ Ψ := by
  simp only [midBlock4_def, Function.comp_apply, midStep2_smul z₂ z₁ z₄ z₃ p₁ p₂ c hΨ,
    midStep2_smul z₁ z₂ z₃ z₄ p₁ p₂ c (isWeightGradedKet_midStep2 _ _ _ _ _ _ _)]

theorem midChain_smul (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (l k : ℕ) (c : PSHalf)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    midChain qHalf z₁ z₂ z₃ z₄ p₁ p₂ l k (c • Ψ) =
      c • midChain qHalf z₁ z₂ z₃ z₄ p₁ p₂ l k Ψ := by
  have hiter : ∀ n Φ, IsWeightGradedKet Φ →
      (midBlock4 qHalf z₁ z₂ z₃ z₄ p₁ p₂)^[n] (c • Φ) =
        c • (midBlock4 qHalf z₁ z₂ z₃ z₄ p₁ p₂)^[n] Φ := fun n ↦ by
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro Φ hΦ
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        midBlock4_smul _ _ _ _ _ _ c hΦ, ih _ (isWeightGradedKet_midBlock4 _ _ _ _ _ _ _)]
  rw [midChain_def, midChain_def]
  split_ifs
  · exact hiter l Ψ hΨ
  · rw [midStep2_smul _ _ _ _ _ _ c hΨ, hiter l _ (isWeightGradedKet_midStep2 _ _ _ _ _ _ _)]

theorem ketEqBelow_checkerStep_qHalf (g h : Z2Z2) (p : Bool) (s : ℤ) {N : ℕ}
    {Ψ Φ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) (hΦ : IsWeightGradedKet Φ)
    (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (checkerStep qHalf g h p s Ψ) (checkerStep qHalf g h p s Φ) := by
  rw [checkerStep_def, z2z2CheckerWeight_eq]
  exact transferStep_checker_preserves_eq_below (constantCoeff_qHalf g) (constantCoeff_qHalf h)
    p s hΨ hΦ hEq

theorem ketEqBelow_midStep2 (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) {N : ℕ}
    {Ψ Φ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) (hΦ : IsWeightGradedKet Φ)
    (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (midStep2 qHalf z₁ z₂ z₃ z₄ p₁ p₂ Ψ) (midStep2 qHalf z₁ z₂ z₃ z₄ p₁ p₂ Φ) := by
  rw [midStep2_def]
  exact ketEqBelow_checkerStep_qHalf z₁ z₂ p₁ (-1) (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)
    (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)
    (ketEqBelow_checkerStep_qHalf z₃ z₄ p₂ 1 hΨ hΦ hEq)

theorem infLeftTailBra_pull_infOpEPlus
    {L₁ L₂ : CompPartFock PSHalf → CompPartFock PSHalf} (y : PSHalf)
    (hL₁ : IsLoweringBlock L₁) (hL₂ : IsLoweringBlock L₂)
    (hstep : ∀ Φ, IsWeightGradedKet Φ → L₁ Φ = L₂ (evalLoweringFn (opEPlus y) Φ))
    (hcomm : ∀ x Φ, IsWeightGradedKet Φ →
      evalLoweringFn (opEPlus x) (L₂ Φ) = L₂ (evalLoweringFn (opEPlus (x * sqrtQProd)) Φ))
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    infLeftTailBra (fun _ ↦ L₁) Ψ = infLeftTailBra (fun _ ↦ L₂) (infOpEPlus y sqrtQProd Ψ) := by
  have hwgL₂ : ∀ N Φ, IsWeightGradedKet Φ →
      IsWeightGradedKet (leftTailPartialKet (fun _ ↦ L₂) Φ N) := fun N ↦ by
    induction N with
    | zero => intro _ h; rw [leftTailPartialKet_zero]; exact h
    | succ N ih =>
      intro Φ hΦ; rw [leftTailPartialKet_succ]; exact hL₂.preserves_weightGraded (ih Φ hΦ)
  have hpush : ∀ N x Φ, IsWeightGradedKet Φ →
      evalLoweringFn (opEPlus x) (leftTailPartialKet (fun _ ↦ L₂) Φ N) =
        leftTailPartialKet (fun _ ↦ L₂) (evalLoweringFn (opEPlus (x * sqrtQProd ^ N)) Φ) N :=
    fun N ↦ by
      induction N with
      | zero => intro x Φ _; simp [leftTailPartialKet_zero]
      | succ N ih =>
        intro x Φ hΦ
        rw [leftTailPartialKet_succ, hcomm x _ (hwgL₂ N Φ hΦ), ih (x * sqrtQProd) Φ hΦ,
          mul_assoc, ← pow_succ', leftTailPartialKet_succ]
  have hpart : ∀ N, leftTailPartialKet (fun _ ↦ L₁) Ψ N =
      leftTailPartialKet (fun _ ↦ L₂) (opEPlusTailPartial y sqrtQProd N Ψ) N := fun N ↦ by
    induction N with
    | zero => simp [leftTailPartialKet_zero, opEPlusTailPartial_zero]
    | succ N ih =>
      have hwgP := isWeightGradedKet_opEPlusTailPartial y sqrtQProd N hΨ
      rw [leftTailPartialKet_succ, ih, hstep _ (hwgL₂ N _ hwgP), hpush N y _ hwgP,
        ← opEPlusTailPartial_comm_opEPlus y sqrtQProd _ N hΨ, ← opEPlusTailPartial_succ_right,
        leftTailPartialKet_succ]
  ext d; set N := d.degree + 1
  have hwgI := isWeightGradedKet_infOpEPlus (x := y) constantCoeff_sqrtQProd hΨ
  have hwgP := isWeightGradedKet_opEPlusTailPartial y sqrtQProd N hΨ
  rw [coeff_infLeftTailBra_eq_of_le (fun _ ↦ hL₁) hΨ d (N := N) (by omega), hpart N,
    coeff_infLeftTailBra_eq_of_le (fun _ ↦ hL₂) hwgI d (N := N) (by omega)]
  have heqL₂ : ∀ n {Φ₁ Φ₂}, IsWeightGradedKet Φ₁ → IsWeightGradedKet Φ₂ →
      KetEqBelow N Φ₁ Φ₂ →
      KetEqBelow N (leftTailPartialKet (fun _ ↦ L₂) Φ₁ n)
        (leftTailPartialKet (fun _ ↦ L₂) Φ₂ n) := fun n ↦ by
    induction n with
    | zero => intro _ _ _ _ h; simp only [leftTailPartialKet_zero]; exact h
    | succ n ih =>
      intro Φ₁ Φ₂ h₁ h₂ h
      simp only [leftTailPartialKet_succ]
      exact hL₂.preserves_eq_below (hwgL₂ n Φ₁ h₁) (hwgL₂ n Φ₂ h₂) (ih h₁ h₂ h)
  exact heqL₂ N hwgP hwgI
    (fun ξ s hs ↦ (coeff_infOpEPlus_eq_of_lt constantCoeff_sqrtQProd hΨ ξ s hs).symm)
    ⊥ d (Nat.lt_succ_self d.degree)

theorem infRightTailKet_pull_infOpEMinus
    {R₁ R₂ : CompPartFock PSHalf → CompPartFock PSHalf} (y : PSHalf)
    (hR₁ : IsRaisingBlock R₁) (hR₂ : IsRaisingBlock R₂)
    (hstep : ∀ Φ, R₁ Φ = opEMinus y (R₂ Φ))
    (hcomm : ∀ x Φ, R₂ (opEMinus x Φ) = opEMinus (x * sqrtQProd) (R₂ Φ)) :
    infRightTailKet (fun _ ↦ R₁) = infOpEMinus y sqrtQProd (infRightTailKet (fun _ ↦ R₂)) := by
  have hpush : ∀ N x Φ, R₂ (opEMinusTailPartial x sqrtQProd N Φ) =
      opEMinusTailPartial (x * sqrtQProd) sqrtQProd N (R₂ Φ) := fun N ↦ by
    induction N with
    | zero => intro _ _; simp [opEMinusTailPartial_zero]
    | succ N ih =>
      intro x Φ
      rw [opEMinusTailPartial_succ, hcomm, ih (x * sqrtQProd), opEMinusTailPartial_succ]
  have hpart : ∀ N, rightTailPartial (fun _ ↦ R₁) N =
      opEMinusTailPartial y sqrtQProd N (rightTailPartial (fun _ ↦ R₂) N) := fun N ↦ by
    induction N with
    | zero => simp [rightTailPartial_zero, opEMinusTailPartial_zero]
    | succ N ih =>
      rw [rightTailPartial_succ, ih, hstep, hpush N y, ← opEMinusTailPartial_succ,
        rightTailPartial_succ]
  funext μ; ext d; set N := d.degree + 1
  rw [coeff_infRightTailKet_eq_of_lt (fun _ ↦ hR₁) μ d (N := N) (by omega), hpart N,
    coeff_infOpEMinus_eq_of_lt constantCoeff_sqrtQProd _ μ d (N := N) (by omega)]
  exact ketEqBelow_opEMinusTailPartial y sqrtQProd N N
    (fun ξ s hs ↦ (coeff_infRightTailKet_eq_of_lt (fun _ ↦ hR₂) ξ s hs).symm)
    μ d (Nat.lt_succ_self d.degree)

/-- **Lemma 4.17 (`\label{antidiag-E-move-1}`, lines 2304–2316)**: all four infinite-tail
$E_\pm$-extraction identities for any permutation $\{z_1, z_2, z_3, z_4\} = \mathbb{Z}_2^2$. -/
theorem lemma4_17_antidiag_E_move_1 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    (∀ Ψ : CompPartFock PSHalf, IsWeightGradedKet Ψ →
      infLeftTailBra (fun _ ↦
          checkerStep qHalf z₁ z₂ false 1 ∘ checkerStep qHalf z₃ z₄ false 1) Ψ =
        infLeftTailBra (fun _ ↦
            checkerStep qHalf z₁ z₂ true 1 ∘ checkerStep qHalf z₃ z₄ false 1)
          (infOpEPlus (sHalf z₃ * sHalf z₄) sqrtQProd Ψ)) ∧
    (∀ Ψ : CompPartFock PSHalf, IsWeightGradedKet Ψ →
      infLeftTailBra (fun _ ↦
          checkerStep qHalf z₁ z₂ false 1 ∘ checkerStep qHalf z₃ z₄ false 1) Ψ =
        infLeftTailBra (fun _ ↦
            checkerStep qHalf z₁ z₂ false 1 ∘ checkerStep qHalf z₃ z₄ true 1)
          (infOpEPlus 1 sqrtQProd Ψ)) ∧
    (infRightTailKet (fun _ ↦
        checkerStep qHalf z₁ z₂ false (-1) ∘ checkerStep qHalf z₃ z₄ false (-1)) =
      infOpEMinus (sHalf z₁ * sHalf z₂) sqrtQProd (infRightTailKet (fun _ ↦
        checkerStep qHalf z₁ z₂ true (-1) ∘ checkerStep qHalf z₃ z₄ false (-1)))) ∧
    (infRightTailKet (fun _ ↦
        checkerStep qHalf z₁ z₂ false (-1) ∘ checkerStep qHalf z₃ z₄ false (-1)) =
      infOpEMinus sqrtQProd sqrtQProd (infRightTailKet (fun _ ↦
        checkerStep qHalf z₁ z₂ false (-1) ∘ checkerStep qHalf z₃ z₄ true (-1)))) := by
  have hs := sHalf_perm_prod hperm
  have hcommL (p₁ p₂ : Bool) (x : PSHalf) (Φ) (hΦ : IsWeightGradedKet Φ) :
      evalLoweringFn (opEPlus x)
          ((checkerStep qHalf z₁ z₂ p₁ 1 ∘ checkerStep qHalf z₃ z₄ p₂ 1) Φ) =
        (checkerStep qHalf z₁ z₂ p₁ 1 ∘ checkerStep qHalf z₃ z₄ p₂ 1)
          (evalLoweringFn (opEPlus (x * sqrtQProd)) Φ) := by
    simp only [Function.comp_apply,
      evalLoweringFn_opEPlus_checkerStep_pos x z₁ z₂ p₁
        (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _),
      evalLoweringFn_opEPlus_checkerStep_pos _ z₃ z₄ p₂ hΦ, ← hs]; congr 4; ring
  have hcommR (p₁ p₂ : Bool) (x : PSHalf) (Φ) :
      (checkerStep qHalf z₁ z₂ p₁ (-1) ∘ checkerStep qHalf z₃ z₄ p₂ (-1)) (opEMinus x Φ) =
        opEMinus (x * sqrtQProd)
          ((checkerStep qHalf z₁ z₂ p₁ (-1) ∘ checkerStep qHalf z₃ z₄ p₂ (-1)) Φ) := by
    simp only [Function.comp_apply, checkerStep_neg_opEMinus, ← hs]; congr 2; ring
  refine ⟨fun Ψ hΨ ↦ ?_, fun Ψ hΨ ↦ ?_, ?_, ?_⟩
  · exact infLeftTailBra_pull_infOpEPlus (sHalf z₃ * sHalf z₄) (isLoweringBlock_checker2 ..)
      (isLoweringBlock_checker2 ..) (fun Φ hΦ ↦ by
        simp only [Function.comp_apply]
        rw [checkerStep_pos_false_eq_true_opEPlus z₁ z₂
              (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _),
          evalLoweringFn_opEPlus_checkerStep_pos 1 z₃ z₄ false hΦ, one_mul])
      (hcommL true false) hΨ
  · exact infLeftTailBra_pull_infOpEPlus 1 (isLoweringBlock_checker2 ..)
      (isLoweringBlock_checker2 ..) (fun Φ hΦ ↦ by
        simp only [Function.comp_apply, checkerStep_pos_false_eq_true_opEPlus z₃ z₄ hΦ])
      (hcommL false true) hΨ
  · exact infRightTailKet_pull_infOpEMinus (sHalf z₁ * sHalf z₂) (isRaisingBlock_checker2 ..)
      (isRaisingBlock_checker2 ..) (fun Φ ↦ by
        simp only [Function.comp_apply, checkerStep_neg_false_eq_opEMinus_true z₁ z₂])
      (hcommR true false)
  · exact infRightTailKet_pull_infOpEMinus sqrtQProd (isRaisingBlock_checker2 ..)
      (isRaisingBlock_checker2 ..) (fun Φ ↦ by
        simp only [Function.comp_apply, checkerStep_neg_false_eq_opEMinus_true z₃ z₄,
          checkerStep_neg_opEMinus, ← hs]; congr 2; ring)
      (hcommR false true)

theorem evalLoweringFn_opEPlus_midStep2 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (p₂ : Bool) (x : PSHalf)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    evalLoweringFn (opEPlus x) (midStep2 qHalf z₁ z₂ z₃ z₄ false p₂ Ψ) =
      (1 - x ^ 2 * (qHalf z₁ * qHalf z₂))⁻¹ •
        midStep2 qHalf z₁ z₂ z₃ z₄ false p₂ (evalLoweringFn (opEPlus (x * sqrtQProd)) Ψ) := by
  simp only [midStep2_def, Function.comp_apply, evalLoweringFn_opEPlus_checkerStep_neg_false,
    evalLoweringFn_opEPlus_checkerStep_pos _ z₃ z₄ p₂ hΨ, ← sHalf_perm_prod hperm]
  congr 4; ring

theorem infOpEPlus_midStep2 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (p₂ : Bool) (x : PSHalf)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    infOpEPlus x sqrtQProd (midStep2 qHalf z₁ z₂ z₃ z₄ false p₂ Ψ) =
      (qPoch0 (x ^ 2 * (qHalf z₁ * qHalf z₂)) qProdHalf)⁻¹ •
        midStep2 qHalf z₁ z₂ z₃ z₄ false p₂ (infOpEPlus (x * sqrtQProd) sqrtQProd Ψ) := by
  have hpart : ∀ N y, opEPlusTailPartial y sqrtQProd N (midStep2 qHalf z₁ z₂ z₃ z₄ false p₂ Ψ) =
      (∏ m ∈ Finset.range N, (1 - y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ m)⁻¹) •
        midStep2 qHalf z₁ z₂ z₃ z₄ false p₂
          (opEPlusTailPartial (y * sqrtQProd) sqrtQProd N Ψ) := fun N ↦ by
    induction N with
    | zero => intro y; simp [opEPlusTailPartial_zero]
    | succ N ih =>
      intro y
      rw [opEPlusTailPartial_succ, ih (y * sqrtQProd),
        evalLoweringFn_smul (Or.inr (isWeightGradedKet_midStep2 _ _ _ _ _ _ _)),
        evalLoweringFn_opEPlus_midStep2 hperm p₂ y (isWeightGradedKet_opEPlusTailPartial _ _ _ hΨ),
        smul_smul, Finset.prod_range_succ', pow_zero, mul_one]
      have hprod : (∏ m ∈ Finset.range N,
          (1 - (y * sqrtQProd) ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ m)⁻¹) =
          ∏ m ∈ Finset.range N, (1 - y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ (m + 1))⁻¹ := by
        refine Finset.prod_congr rfl fun m _ ↦ ?_
        have harg : (y * sqrtQProd) ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ m =
            y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ (m + 1) := by
          rw [mul_pow, sqrtQProd_sq, pow_succ']; ring
        rw [harg]
      rw [hprod, opEPlusTailPartial_succ]
  funext μ; ext d; set N := d.degree + 2
  have hw0 : constantCoeff (x ^ 2 * (qHalf z₁ * qHalf z₂)) = 0 := by simp
  rw [coeff_infOpEPlus_eq_of_lt constantCoeff_sqrtQProd
      (isWeightGradedKet_midStep2 _ _ _ _ _ _ _) μ d (N := N) (by omega), hpart N x]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [coeff_mul_eq_of_eq_below' (N := d.degree + 1) (a := 0) (fun _ h ↦ by omega)
      (fun s hs ↦ ketEqBelow_midStep2 z₁ z₂ z₃ z₄ false p₂
        (isWeightGradedKet_opEPlusTailPartial _ _ _ hΨ)
        (isWeightGradedKet_infOpEPlus constantCoeff_sqrtQProd hΨ)
        (fun ξ r hr ↦ (coeff_infOpEPlus_eq_of_lt constantCoeff_sqrtQProd hΨ ξ r (by omega)).symm)
        μ s hs) (by omega : d.degree < d.degree + 1 + 0),
    mul_comm, mul_comm (qPoch0 _ qProdHalf)⁻¹]
  exact coeff_mul_eq_of_eq_below' (N := d.degree + 1) (a := 0) (fun _ h ↦ by omega)
    (fun s hs ↦ (coeff_qPoch0_inv_eq_prod hw0 constantCoeff_qProdHalf (M := N) (by omega)).symm)
    (by omega)

/-- **Lemma 4.18, Part 1 (`\label{antidiag-E-move-2}`, lines 2321–2327)**: commuting an infinite
$E_+$ product across $l$ four-step and $k \in \{0, 1\}$ two-step middle blocks, together with the
exact `FSHalf` identification of the scalar factor with $\mathbf{M}_1$. -/
theorem lemma4_18_antidiag_E_move_2_part1 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (l k : ℕ) (hk : k = 0 ∨ k = 1)
    (x : PSHalf) {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    let c : PSHalf := ∏ j ∈ Finset.range (2 * l + k),
      (qPoch0 (x ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ j) qProdHalf)⁻¹
    let xF : FSHalf := algebraMap PSHalf FSHalf x
    infOpEPlus x sqrtQProd (midChain qHalf z₁ z₂ z₃ z₄ false false l k Ψ) =
        c • midChain qHalf z₁ z₂ z₃ z₄ false false l k
          (infOpEPlus (x * sqrtQProd ^ (2 * l + k)) sqrtQProd Ψ) ∧
      algebraMap PSHalf FSHalf c =
        macMahonAux1 (xF ^ 2 * (qF z₃ * qF z₄)⁻¹) (qProdF ^ (2 * l + k)) qProdF := by
  intro c xF
  have hperm' : ({z₂, z₁, z₄, z₃} : Finset Z2Z2) = Finset.univ := by
    rw [← hperm]; ext g; simp [or_comm, or_left_comm]
  have hblk (y : PSHalf) (Φ) (hΦ : IsWeightGradedKet Φ) :
      infOpEPlus y sqrtQProd (midBlock4 qHalf z₁ z₂ z₃ z₄ false false Φ) =
        ((qPoch0 (y ^ 2 * (qHalf z₁ * qHalf z₂)) qProdHalf)⁻¹ *
          (qPoch0 (y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf) qProdHalf)⁻¹) •
        midBlock4 qHalf z₁ z₂ z₃ z₄ false false
          (infOpEPlus (y * sqrtQProd ^ 2) sqrtQProd Φ) := by
    simp only [midBlock4_def, Function.comp_apply]
    rw [infOpEPlus_midStep2 hperm false y (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
      infOpEPlus_midStep2 hperm' false (y * sqrtQProd) hΦ,
      midStep2_smul z₁ z₂ z₃ z₄ false false _ (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
      smul_smul]
    have harg : (y * sqrtQProd) ^ 2 * (qHalf z₂ * qHalf z₁) =
        y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf := by
      rw [mul_pow, sqrtQProd_sq]; ring
    have harg2 : y * sqrtQProd * sqrtQProd = y * sqrtQProd ^ 2 := by rw [mul_assoc, sq]
    rw [harg, harg2]
  have hiter : ∀ n y Φ, IsWeightGradedKet Φ →
      infOpEPlus y sqrtQProd ((midBlock4 qHalf z₁ z₂ z₃ z₄ false false)^[n] Φ) =
        (∏ j ∈ Finset.range (2 * n),
          (qPoch0 (y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ j) qProdHalf)⁻¹) •
        (midBlock4 qHalf z₁ z₂ z₃ z₄ false false)^[n]
          (infOpEPlus (y * sqrtQProd ^ (2 * n)) sqrtQProd Φ) := fun n ↦ by
    induction n with
    | zero => intro y Φ _; simp
    | succ n ih =>
      intro y Φ hΦ
      have hwg_it : IsWeightGradedKet ((midBlock4 qHalf z₁ z₂ z₃ z₄ false false)^[n] Φ) :=
        by simpa [midChain] using isWeightGradedKet_midChain z₁ z₂ z₃ z₄ false false n 0 hΦ
      rw [Function.iterate_succ_apply', hblk y _ hwg_it, ih (y * sqrtQProd ^ 2) Φ hΦ,
        midBlock4_smul z₁ z₂ z₃ z₄ false false _ (by
          simpa [midChain] using isWeightGradedKet_midChain z₁ z₂ z₃ z₄ false false n 0
            (isWeightGradedKet_infOpEPlus constantCoeff_sqrtQProd hΦ)),
        smul_smul, show 2 * (n + 1) = 2 * n + 2 by omega, Finset.prod_range_succ',
        Finset.prod_range_succ', pow_zero, mul_one, pow_one]
      congr 1
      · have hprod : (∏ j ∈ Finset.range (2 * n),
            (qPoch0 ((y * sqrtQProd ^ 2) ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ j)
              qProdHalf)⁻¹) =
            ∏ j ∈ Finset.range (2 * n),
              (qPoch0 (y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ (j + 1 + 1)) qProdHalf)⁻¹ := by
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          have harg : (y * sqrtQProd ^ 2) ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ j =
              y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ (j + 1 + 1) := by
            rw [mul_pow, pow_right_comm, sqrtQProd_sq, show j + 1 + 1 = j + 2 by omega, pow_add]
            ring
          rw [harg]
        rw [hprod]; ring
      · rw [Function.iterate_succ_apply', mul_assoc, ← pow_add,
          show 2 + 2 * n = 2 * n + 2 by omega]
  refine ⟨?_, ?_⟩
  · dsimp only [c, midChain]
    rcases hk with rfl | rfl
    · simp only [↓reduceIte, Nat.add_zero]; exact hiter l x Ψ hΨ
    · simp only [one_ne_zero, ↓reduceIte]
      rw [hiter l x _ (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
        infOpEPlus_midStep2 hperm false (x * sqrtQProd ^ (2 * l)) hΨ,
        show (midBlock4 qHalf z₁ z₂ z₃ z₄ false false)^[l] (_ • _) = _ • _ from by
          simpa [midChain] using midChain_smul z₁ z₂ z₃ z₄ false false l 0
            (qPoch0 ((x * sqrtQProd ^ (2 * l)) ^ 2 * (qHalf z₁ * qHalf z₂)) qProdHalf)⁻¹
            (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
        smul_smul, Finset.prod_range_succ]
      congr 1
      · congr 3; rw [mul_pow, pow_right_comm, sqrtQProd_sq]; ring
      · rw [mul_assoc, ← pow_succ]
  · have hw : algebraMap PSHalf FSHalf (x ^ 2 * (qHalf z₁ * qHalf z₂)) =
        (xF ^ 2 * (qF z₃ * qF z₄)⁻¹) * algebraMap PSHalf FSHalf qProdHalf := by
      simp only [map_mul, map_pow, ← qF_def, ← qProdF_def, xF,
        qF_pair_eq_qProdF_mul_inv hperm]; ring
    have hqne : algebraMap PSHalf FSHalf qProdHalf ≠ 0 := by rw [← qProdF_def]; exact qProdF_ne_zero
    simpa only [← qProdF_def] using
      algebraMap_prod_qPoch0_inv_eq_macMahonAux1 (by simp) constantCoeff_qProdHalf
        hqne hw (2 * l + k)

/-- **Lemma 4.18, Part 2 (`\label{antidiag-E-move-2}`, lines 2329–2333)**: converting all
$\Gamma_+(1)$ blocks in an odd-length middle chain to $\Gamma'_+(1)$ blocks, producing
$\mathbf{M}_2(q_{z_1} q_{z_2}, q; 2l)$ and $\prod_{i=0}^{2l} E_+(\sqrt{q^i})$. -/
theorem lemma4_18_antidiag_E_move_2_part2 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (l : ℕ)
    {Ψ : CompPartFock PSHalf} (hΨ : IsWeightGradedKet Ψ) :
    midChain qHalf z₁ z₂ z₃ z₄ false false l 1 Ψ =
        aux2FinProd (qHalf z₁ * qHalf z₂) qProdHalf (2 * l) •
          midChain qHalf z₁ z₂ z₃ z₄ false true l 1
            (opEPlusTailPartial 1 sqrtQProd (2 * l + 1) Ψ) ∧
      algebraMap PSHalf FSHalf (aux2FinProd (qHalf z₁ * qHalf z₂) qProdHalf (2 * l)) =
        macMahonAux2 (qF z₁ * qF z₂) qProdF (2 * l) := by
  have hperm' : ({z₂, z₁, z₄, z₃} : Finset Z2Z2) = Finset.univ := by
    rw [← hperm]; ext g; simp [or_comm, or_left_comm]
  have hpush_chain : ∀ n x Φ, IsWeightGradedKet Φ →
      evalLoweringFn (opEPlus x) (midChain qHalf z₁ z₂ z₃ z₄ false true n 1 Φ) =
        (∏ i ∈ Finset.range (2 * n + 1),
          (1 - x ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ i)⁻¹) •
        midChain qHalf z₁ z₂ z₃ z₄ false true n 1
          (evalLoweringFn (opEPlus (x * sqrtQProd ^ (2 * n + 1))) Φ) := fun n ↦ by
    induction n with
    | zero =>
      intro x Φ hΦ
      simpa [midChain] using evalLoweringFn_opEPlus_midStep2 hperm true x hΦ
    | succ n ih =>
      intro x Φ hΦ
      have hwg_n := isWeightGradedKet_midChain z₁ z₂ z₃ z₄ false true n 1 hΦ
      rw [midChain_succ, midBlock4_def, Function.comp_apply,
        evalLoweringFn_opEPlus_midStep2 hperm true x (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
        evalLoweringFn_opEPlus_midStep2 hperm' true (x * sqrtQProd) hwg_n,
        ih (x * sqrtQProd * sqrtQProd) Φ hΦ,
        midStep2_smul z₂ z₁ z₄ z₃ false true _ (isWeightGradedKet_midChain _ _ _ _ _ _ _ _
          (isWeightGradedKet_evalLoweringFn_opEPlus _ hΦ)),
        smul_smul,
        midStep2_smul z₁ z₂ z₃ z₄ false true _ (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
        smul_smul, show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by omega,
        Finset.prod_range_succ' _ (2 * n + 1 + 1), Finset.prod_range_succ' _ (2 * n + 1),
        pow_zero, mul_one, pow_one]
      refine congrArg₂ HSMul.hSMul ?_ ?_
      · have hprod : (∏ i ∈ Finset.range (2 * n + 1),
            (1 - (x * sqrtQProd * sqrtQProd) ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ i)⁻¹) =
            ∏ i ∈ Finset.range (2 * n + 1),
              (1 - x ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ (i + 1 + 1))⁻¹ := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have harg : (x * sqrtQProd * sqrtQProd) ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ i =
              x ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ (i + 1 + 1) := by
            rw [mul_pow, mul_pow, sqrtQProd_sq, show i + 1 + 1 = i + 2 by omega, pow_add]; ring
          rw [harg]
        have hmid : (x * sqrtQProd) ^ 2 * (qHalf z₂ * qHalf z₁) =
            x ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf := by
          rw [mul_pow, sqrtQProd_sq]; ring
        rw [hprod, hmid]; ring
      · rw [midChain_succ, midBlock4_def, Function.comp_apply]
        have harg : x * sqrtQProd * sqrtQProd * sqrtQProd ^ (2 * n + 1) =
            x * sqrtQProd ^ (2 * n + 1 + 1 + 1) := by
          rw [mul_assoc, mul_assoc, ← pow_succ', ← pow_succ']
        rw [harg]
  have hconv (a b c d : Z2Z2) (Φ) (hΦ : IsWeightGradedKet Φ) :
      midStep2 qHalf a b c d false false Φ =
        midStep2 qHalf a b c d false true (evalLoweringFn (opEPlus 1) Φ) := by
    simp only [midStep2_def, Function.comp_apply, checkerStep_pos_false_eq_true_opEPlus c d hΦ]
  refine ⟨?_, ?_⟩
  · induction l with
    | zero =>
      simp only [midChain, Function.iterate_zero_apply, one_ne_zero, ↓reduceIte, Nat.mul_zero,
        aux2FinProd_zero, one_smul, zero_add, opEPlusTailPartial_succ, opEPlusTailPartial_zero]
      exact hconv z₁ z₂ z₃ z₄ Ψ hΨ
    | succ l ih =>
      have hwgP := isWeightGradedKet_opEPlusTailPartial 1 sqrtQProd (2 * l + 1) hΨ
      have hwgC := isWeightGradedKet_midChain z₁ z₂ z₃ z₄ false true l 1 hwgP
      rw [midChain_succ, ih, midBlock4_smul z₁ z₂ z₃ z₄ false false _ hwgC]
      simp only [midBlock4_def, Function.comp_apply]
      rw [hconv z₂ z₁ z₄ z₃ _ hwgC, hpush_chain l 1 _ hwgP,
        midStep2_smul z₂ z₁ z₄ z₃ false true _ (isWeightGradedKet_midChain _ _ _ _ _ _ _ _
          (isWeightGradedKet_evalLoweringFn_opEPlus _ hwgP)),
        midStep2_smul z₁ z₂ z₃ z₄ false false _ (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
        hconv z₁ z₂ z₃ z₄ _ (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
        evalLoweringFn_opEPlus_midStep2 hperm' true 1 (isWeightGradedKet_midChain _ _ _ _ _ _ _ _
          (isWeightGradedKet_evalLoweringFn_opEPlus _ hwgP)),
        hpush_chain l (1 * sqrtQProd) _ (isWeightGradedKet_evalLoweringFn_opEPlus _ hwgP),
        midStep2_smul z₂ z₁ z₄ z₃ false true _ (isWeightGradedKet_midChain _ _ _ _ _ _ _ _
          (isWeightGradedKet_evalLoweringFn_opEPlus _
            (isWeightGradedKet_evalLoweringFn_opEPlus _ hwgP)))]
      simp only [smul_smul]
      rw [midStep2_smul z₁ z₂ z₃ z₄ false true _ (isWeightGradedKet_midStep2 _ _ _ _ _ _ _),
        smul_smul, show 2 * (l + 1) = (2 * l + 1) + 1 by omega,
        aux2FinProd_succ, aux2FinProd_succ]
      refine congrArg₂ HSMul.hSMul ?_ ?_
      · simp only [one_pow, one_mul, sqrtQProd_sq]
        have hprod : (∏ i ∈ Finset.range (2 * l + 1),
            (1 - qProdHalf * (qHalf z₁ * qHalf z₂) * qProdHalf ^ i)⁻¹) =
            ∏ i ∈ Finset.range (2 * l + 1),
              (1 - qHalf z₁ * qHalf z₂ * qProdHalf ^ (i + 1))⁻¹ := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have harg : qProdHalf * (qHalf z₁ * qHalf z₂) * qProdHalf ^ i =
              qHalf z₁ * qHalf z₂ * qProdHalf ^ (i + 1) := by rw [pow_succ']; ring
          rw [harg]
        rw [hprod,
          Finset.prod_range_succ' (fun i ↦ (1 - qHalf z₁ * qHalf z₂ * qProdHalf ^ i)⁻¹) (2 * l + 1),
          pow_zero, mul_one, mul_comm (qHalf z₂)]
        ring
      · rw [midChain_succ, midBlock4_def, Function.comp_apply]
        have htail : evalLoweringFn (opEPlus (1 * sqrtQProd * sqrtQProd ^ (2 * l + 1)))
            (evalLoweringFn (opEPlus (1 * sqrtQProd ^ (2 * l + 1)))
              (opEPlusTailPartial 1 sqrtQProd (2 * l + 1) Ψ)) =
            opEPlusTailPartial 1 sqrtQProd (2 * l + 1 + 1 + 1) Ψ := by
          symm
          rw [opEPlusTailPartial_succ_right, opEPlusTailPartial_succ_right,
            opEPlusTailPartial_comm_opEPlus 1 sqrtQProd _ (2 * l + 1)
              (isWeightGradedKet_evalLoweringFn_opEPlus _ hΨ),
            opEPlusTailPartial_comm_opEPlus 1 sqrtQProd _ (2 * l + 1) hΨ,
            ← evalLoweringFn_mul (opEPlus_le _) (opEPlus_le _) (Or.inr hwgP),
            (lemma2_6_same_sign_commute _ _).2.2.2.2.1.eq,
            evalLoweringFn_mul (opEPlus_le _) (opEPlus_le _) (Or.inr hwgP),
            mul_assoc (1 : PSHalf), ← pow_succ']
        rw [htail]
  · have hqne : algebraMap PSHalf FSHalf qProdHalf ≠ 0 := by rw [← qProdF_def]; exact qProdF_ne_zero
    simpa only [map_mul, ← qF_def, ← qProdF_def, Nat.cast_mul, Nat.cast_ofNat] using
      algebraMap_aux2FinProd (w := qHalf z₁ * qHalf z₂) (q₀ := qProdHalf)
        (by simp) constantCoeff_qProdHalf hqne (2 * l)

/-- **Lemma 4.19 (`\label{antidiag-E-move-3}`, lines 2355–2369)**: eigenvalue action of
$\prod_{i=0}^\infty E_+(x\sqrt{q^i})$ on the infinite right tail, with exact `FSHalf` eigenvalue
$\mathbf{M}(x^2 (q_{z_3} q_{z_4})^{-1}, q) \cdot \mathbf{M}(x^2, q)$. -/
theorem lemma4_19_antidiag_E_move_3 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (x : PSHalf) :
    let R₀ := checkerStep qHalf z₁ z₂ false (-1) ∘ checkerStep qHalf z₃ z₄ false (-1)
    let c : PSHalf := (macMahonDenom0 (x ^ 2 * (qHalf z₁ * qHalf z₂)) qProdHalf)⁻¹ *
      (macMahonDenom0 (x ^ 2 * qProdHalf) qProdHalf)⁻¹
    let xF : FSHalf := algebraMap PSHalf FSHalf x
    infOpEPlus x sqrtQProd (infRightTailKet (fun _ ↦ R₀)) =
        c • infRightTailKet (fun _ ↦ R₀) ∧
      algebraMap PSHalf FSHalf c =
        macMahon (xF ^ 2 * (qF z₃ * qF z₄)⁻¹) qProdF * macMahon (xF ^ 2) qProdF := by
  intro R₀ c xF
  have hR₀ : IsRaisingBlock R₀ := isRaisingBlock_checker2 ..
  have hwgR : IsWeightGradedKet (infRightTailKet (fun _ ↦ R₀)) :=
    isWeightGradedKet_infRightTailKet (fun _ ↦ hR₀)
  have hstep1 (y : PSHalf) (Φ : CompPartFock PSHalf) :
      evalLoweringFn (opEPlus y) (R₀ Φ) =
        ((1 - y ^ 2 * (qHalf z₁ * qHalf z₂))⁻¹ * (1 - y ^ 2 * qProdHalf)⁻¹) •
          R₀ (evalLoweringFn (opEPlus (y * sqrtQProd)) Φ) := by
    have hq : (y * (sHalf z₁ * sHalf z₂)) ^ 2 * (qHalf z₃ * qHalf z₄) = y ^ 2 * qProdHalf := by
      simp only [mul_pow, ← qHalf_perm_prod hperm, qHalf_eq_sHalf_sq]; ring
    have hs : y * (sHalf z₁ * sHalf z₂) * (sHalf z₃ * sHalf z₄) = y * sqrtQProd := by
      rw [← sHalf_perm_prod hperm]; ring
    simp only [R₀, Function.comp_apply, evalLoweringFn_opEPlus_checkerStep_neg_false,
      checkerStep_qHalf_smul z₁ z₂ false (-1) _ (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _),
      smul_smul, hq, hs]
  have hR₀_smul (a : PSHalf) (Φ : CompPartFock PSHalf) (hΦ : IsWeightGradedKet Φ) :
      R₀ (a • Φ) = a • R₀ Φ := by
    simp only [R₀, Function.comp_apply, checkerStep_qHalf_smul z₃ z₄ false (-1) a hΦ,
      checkerStep_qHalf_smul z₁ z₂ false (-1) a (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)]
  have hpartR : ∀ M y, evalLoweringFn (opEPlus y) (rightTailPartial (fun _ ↦ R₀) M) =
      ((∏ j ∈ Finset.range M, (1 - y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ j)⁻¹) *
        (∏ j ∈ Finset.range M, (1 - y ^ 2 * qProdHalf * qProdHalf ^ j)⁻¹)) •
        rightTailPartial (fun _ ↦ R₀) M := fun M ↦ by
    induction M with
    | zero =>
      intro y
      simp only [rightTailPartial_zero, Finset.range_zero, Finset.prod_empty, mul_one, one_smul]
      simpa [opEPlusTailPartial_succ, opEPlusTailPartial_zero] using
        opEPlusTailPartial_compVacuum (σ := HalfIdx) y sqrtQProd 1
    | succ M ih =>
      intro y
      have hwgP : IsWeightGradedKet (rightTailPartial (fun _ ↦ R₀) M) := by
        cases M with
        | zero => rw [rightTailPartial_zero]; exact isWeightGradedKet_compVacuum
        | succ m => rw [rightTailPartial_succ]; exact hR₀.weightGraded _
      rw [rightTailPartial_succ, hstep1 y, ih (y * sqrtQProd), hR₀_smul _ _ hwgP,
        smul_smul, Finset.prod_range_succ', Finset.prod_range_succ', pow_zero, mul_one]
      refine congrArg (· • _) ?_
      simp only [mul_pow, sqrtQProd_sq]
      have hc1 : ∀ j, (1 - y ^ 2 * qProdHalf * (qHalf z₁ * qHalf z₂) * qProdHalf ^ j)⁻¹ =
          (1 - y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ (j + 1))⁻¹ := fun j ↦ by
        rw [pow_succ']; congr 2; ring
      have hc2 : ∀ j, (1 - y ^ 2 * qProdHalf * qProdHalf * qProdHalf ^ j)⁻¹ =
          (1 - y ^ 2 * qProdHalf * qProdHalf ^ (j + 1))⁻¹ := fun j ↦ by
        rw [pow_succ']; congr 2; ring
      simp_rw [hc1, hc2]; ring
  have hmul_below {a₁ a₂ b₁ b₂ : PSHalf} {N : ℕ} {d : HalfIdx →₀ ℕ}
      (ha : ∀ r : HalfIdx →₀ ℕ, r.degree < N → coeff r a₁ = coeff r a₂)
      (hb : ∀ r : HalfIdx →₀ ℕ, r.degree < N → coeff r b₁ = coeff r b₂) (hd : d.degree < N) :
      coeff d (a₁ * b₁) = coeff d (a₂ * b₂) :=
    (coeff_mul_eq_of_eq_below' (a := 0) (fun _ h ↦ by omega) hb (by omega)).trans <| by
      rw [mul_comm a₁, mul_comm a₂]
      exact coeff_mul_eq_of_eq_below' (a := 0) (fun _ h ↦ by omega) ha (by omega)
  have heig1 (y : PSHalf) : evalLoweringFn (opEPlus y) (infRightTailKet (fun _ ↦ R₀)) =
      ((qPoch0 (y ^ 2 * (qHalf z₁ * qHalf z₂)) qProdHalf)⁻¹ *
        (qPoch0 (y ^ 2 * qProdHalf) qProdHalf)⁻¹) • infRightTailKet (fun _ ↦ R₀) := by
    funext μ; ext d; set M := d.degree + 2
    have h1 := ketEqBelow_evalLoweringFn (opEPlus y) (N := d.degree + 1)
      (fun ξ s hs ↦ coeff_infRightTailKet_eq_of_lt (fun _ ↦ hR₀) ξ s (N := M) (by omega))
      μ d (Nat.lt_succ_self d.degree)
    rw [h1, hpartR M y]
    simp only [Pi.smul_apply, smul_eq_mul]
    refine hmul_below (N := d.degree + 1) (fun s hs ↦ ?_)
      (fun s hs ↦ (coeff_infRightTailKet_eq_of_lt (fun _ ↦ hR₀) μ s (N := M) (by omega)).symm)
      (Nat.lt_succ_self d.degree)
    exact hmul_below (N := d.degree + 1)
      (fun r hr ↦ (coeff_qPoch0_inv_eq_prod (w := y ^ 2 * (qHalf z₁ * qHalf z₂)) (by simp)
        constantCoeff_qProdHalf (M := M) (by omega)).symm)
      (fun r hr ↦ (coeff_qPoch0_inv_eq_prod (w := y ^ 2 * qProdHalf) (by simp)
        constantCoeff_qProdHalf (M := M) (by omega)).symm) hs
  have hpartN : ∀ N y, opEPlusTailPartial y sqrtQProd N (infRightTailKet (fun _ ↦ R₀)) =
      ((∏ i ∈ Finset.range N,
          (qPoch0 (y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ i) qProdHalf)⁻¹) *
        (∏ i ∈ Finset.range N, (qPoch0 (y ^ 2 * qProdHalf * qProdHalf ^ i) qProdHalf)⁻¹)) •
        infRightTailKet (fun _ ↦ R₀) := fun N ↦ by
    induction N with
    | zero => intro y; simp [opEPlusTailPartial_zero]
    | succ N ih =>
      intro y
      rw [opEPlusTailPartial_succ, ih (y * sqrtQProd), evalLoweringFn_smul (Or.inr hwgR), heig1 y,
        smul_smul, Finset.prod_range_succ', Finset.prod_range_succ', pow_zero, mul_one]
      refine congrArg (· • _) ?_
      simp only [mul_pow, sqrtQProd_sq]
      have h1 : ∀ i,
          (qPoch0 (y ^ 2 * qProdHalf * (qHalf z₁ * qHalf z₂) * qProdHalf ^ i) qProdHalf)⁻¹ =
          (qPoch0 (y ^ 2 * (qHalf z₁ * qHalf z₂) * qProdHalf ^ (i + 1)) qProdHalf)⁻¹ := fun i ↦ by
        rw [pow_succ']; congr 2; ring
      have h2 : ∀ i,
          (qPoch0 (y ^ 2 * qProdHalf * qProdHalf * qProdHalf ^ i) qProdHalf)⁻¹ =
          (qPoch0 (y ^ 2 * qProdHalf * qProdHalf ^ (i + 1)) qProdHalf)⁻¹ := fun i ↦ by
        rw [pow_succ']; congr 2; ring
      simp_rw [h1, h2]; ring
  refine ⟨?_, ?_⟩
  · funext μ; ext d; set N := d.degree + 1
    rw [coeff_infOpEPlus_eq_of_lt constantCoeff_sqrtQProd hwgR μ d (N := N) (by omega), hpartN N x]
    simp only [Pi.smul_apply, smul_eq_mul]
    refine hmul_below (N := N) (fun s hs ↦ ?_) (fun _ _ ↦ rfl) (Nat.lt_succ_self d.degree)
    dsimp only [c]
    exact hmul_below (N := N)
      (fun r hr ↦ (coeff_macMahonDenom0_inv_eq_prod (w := x ^ 2 * (qHalf z₁ * qHalf z₂)) (by simp)
        constantCoeff_qProdHalf (M := N) hr).symm)
      (fun r hr ↦ (coeff_macMahonDenom0_inv_eq_prod (w := x ^ 2 * qProdHalf) (by simp)
        constantCoeff_qProdHalf (M := N) hr).symm) hs
  · dsimp only [c]; rw [map_mul]
    rw [algebraMap_macMahonDenom0_inv (a := xF ^ 2 * (qF z₃ * qF z₄)⁻¹) (by simp)
        constantCoeff_qProdHalf (by simp only [map_mul, map_pow, ← qF_def, ← qProdF_def, xF,
          qF_pair_eq_qProdF_mul_inv hperm]; ring),
      algebraMap_macMahonDenom0_inv (a := xF ^ 2) (by simp) constantCoeff_qProdHalf
        (by simp [xF])]
    simp only [← qProdF_def]

end AntidiagEMoves

end Papers.arxiv_2512_24196
