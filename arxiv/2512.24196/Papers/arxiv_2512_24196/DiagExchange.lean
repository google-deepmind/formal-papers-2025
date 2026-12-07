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
public import Papers.arxiv_2512_24196.DiagEvenProducts
public import Papers.arxiv_2512_24196.DiagInfiniteOps

/-!
# Diagonal $E_\pm$-Operator Exchange Laws (`arXiv:2512.24196v2`, Section 4.3, Lemmas 4.24–4.29)

Formalization of the six diagonal $E_\pm$-exchange lemmas of Section 4.3 (lines 2503–2660) of
Yijie Lin, *"On the 1-leg Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"*
(`arXiv:2512.24196v2`), proved under standard Lean axioms:

1. **Single-step diagonal exchange laws and middle-block operators**: `singleStep_*`,
   `diagMidStep2`, `diagMidBlock4`, and `diagMidChain`.
2. **Lemma 4.24**: infinite left- and right-tail $E_\pm$-extractions
   (`lemma4_24_diag_E_move_1`).
3. **Lemma 4.25**: commuting $\prod_{i=0}^\infty E_+(x q^i)$ across
   middle chains (`lemma4_25_diag_E_move_2_part1`) and converting $\Gamma_+(1)$ to $\Gamma'_+(1)$
   in odd-length middle chains (`lemma4_25_diag_E_move_2_part2`).
4. **Lemma 4.26**: eigenvalue action of $\prod_{i=0}^\infty E_+(x q^i)$
   on the infinite right tail (`lemma4_26_diag_E_move_3`).
5. **Lemma 4.27**: converting $\Gamma_-(1)$ to $\Gamma'_-(1)$ in
   even-length middle chains (`lemma4_27_diag_E_move_4`).
6. **Lemma 4.28**: commuting $\prod_{i=0}^\infty E_-(x q^i)$ leftward
   across even- and odd-length middle chains (`lemma4_28_diag_E_move_5_part1`,
   `lemma4_28_diag_E_move_5_part2`).
7. **Lemma 4.29**: eigenvalue action of $\prod_{i=0}^\infty E_-(x q^i)$
   on both alternating infinite left tails (`lemma4_29_diag_E_move_6`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Single-step exchange laws and diagonal middle-block operators -/

section DiagSingleStep

variable {σ : Type*}

private lemma z2z2CheckerWeight_eq (q : Z2Z2 → MvPowerSeries σ ℚ) (g h : Z2Z2) :
    z2z2CheckerWeight q g h = compCheckerWeightOp (q g) (q h) := rfl
private lemma z2z2SingleWeight_eq (q : Z2Z2 → MvPowerSeries σ ℚ) (g : Z2Z2) :
    z2z2SingleWeight q g = compWeightOp (q g) := rfl
/-- `singleStep` produces a weight-graded ket whenever all color weights have constant term `0`. -/
theorem singleStep_isWeightGradedKet {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (z : Z2Z2) (p : Bool) (s : ℤ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : IsWeightGradedKet (singleStep q z p s Ψ) := by
  rw [singleStep_def, z2z2SingleWeight_eq_checker]
  rcases le_or_gt 0 s with hs | hs
  · rw [transferStep_of_nonneg _ _ hs]
    exact isWeightGradedKet_compCheckerWeightOp_of_zero (hq z) (hq z) _
  · rw [transferStep_of_neg _ _ hs]
    exact isWeightGradedKet_compCheckerWeightOp_of_zero (hq z) (hq z) _
/-- `singleStep` preserves degree-`< N` ket agreement. -/
theorem singleStep_preserves_eq_below {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (z : Z2Z2) (p : Bool) (s : ℤ) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ)
    (hΦ : IsWeightGradedKet Φ) (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (singleStep q z p s Ψ) (singleStep q z p s Φ) := by
  rw [singleStep_def, z2z2SingleWeight_eq_checker]
  exact transferStep_checker_preserves_eq_below (hq z) (hq z) p s hΨ hΦ hEq
/-- Scalar linearity of `singleStep` on weight-graded kets. -/
theorem singleStep_smul (q : Z2Z2 → MvPowerSeries σ ℚ) (z : Z2Z2) (p : Bool) (s : ℤ)
    (c : MvPowerSeries σ ℚ) {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    singleStep q z p s (c • Ψ) = c • singleStep q z p s Ψ := transferStep_smul _ p s c hΨ
/-- Four-step lowering block from `singleStep` satisfies `IsLoweringBlock`. -/
theorem isLoweringBlock_singleStep4 {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ p₃ p₄ : Bool) :
    IsLoweringBlock (singleStep q z₁ p₁ 1 ∘ singleStep q z₂ p₂ 1 ∘
      singleStep q z₃ p₃ 1 ∘ singleStep q z₄ p₄ 1) :=
  (isLoweringBlock_transferStep_weight (hq z₁) p₁ (by omega)).comp
    ((isLoweringBlock_transferStep_weight (hq z₂) p₂ (by omega)).comp
      ((isLoweringBlock_transferStep_weight (hq z₃) p₃ (by omega)).comp
        (isLoweringBlock_transferStep_weight (hq z₄) p₄ (by omega))))
/-- Four-step raising block from `singleStep` satisfies `IsRaisingBlock`. -/
theorem isRaisingBlock_singleStep4 {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ p₃ p₄ : Bool) :
    IsRaisingBlock (singleStep q z₁ p₁ (-1) ∘ singleStep q z₂ p₂ (-1) ∘
      singleStep q z₃ p₃ (-1) ∘ singleStep q z₄ p₄ (-1)) :=
  (isRaisingBlock_transferStep_weight (hq z₁) p₁ (by omega)).comp
    ((isRaisingBlock_transferStep_weight (hq z₂) p₂ (by omega)).comp
      ((isRaisingBlock_transferStep_weight (hq z₃) p₃ (by omega)).comp
        (isRaisingBlock_transferStep_weight (hq z₄) p₄ (by omega))))
/-- Scalar linearity of a four-step `singleStep` lowering block on weight-graded kets. -/
theorem singleStep4_pos_smul {q : Z2Z2 → MvPowerSeries σ ℚ} (hq : ∀ g, constantCoeff (q g) = 0)
    (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ p₃ p₄ : Bool) (c : MvPowerSeries σ ℚ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    (singleStep q z₁ p₁ 1 ∘ singleStep q z₂ p₂ 1 ∘ singleStep q z₃ p₃ 1 ∘ singleStep q z₄ p₄ 1)
      (c • Ψ) = c • (singleStep q z₁ p₁ 1 ∘ singleStep q z₂ p₂ 1 ∘
        singleStep q z₃ p₃ 1 ∘ singleStep q z₄ p₄ 1) Ψ := by
  simp only [Function.comp_apply, singleStep_smul q z₄ p₄ 1 c hΨ,
    singleStep_smul q z₃ p₃ 1 c (singleStep_isWeightGradedKet hq _ _ _ _),
    singleStep_smul q z₂ p₂ 1 c (singleStep_isWeightGradedKet hq _ _ _ _),
    singleStep_smul q z₁ p₁ 1 c (singleStep_isWeightGradedKet hq _ _ _ _)]
/-- Scalar linearity of a four-step `singleStep` raising block on weight-graded kets. -/
theorem singleStep4_neg_smul {q : Z2Z2 → MvPowerSeries σ ℚ} (hq : ∀ g, constantCoeff (q g) = 0)
    (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ p₃ p₄ : Bool) (c : MvPowerSeries σ ℚ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    (singleStep q z₁ p₁ (-1) ∘ singleStep q z₂ p₂ (-1) ∘
        singleStep q z₃ p₃ (-1) ∘ singleStep q z₄ p₄ (-1)) (c • Ψ) =
      c • (singleStep q z₁ p₁ (-1) ∘ singleStep q z₂ p₂ (-1) ∘
        singleStep q z₃ p₃ (-1) ∘ singleStep q z₄ p₄ (-1)) Ψ := by
  simp only [Function.comp_apply, singleStep_smul q z₄ p₄ (-1) c hΨ,
    singleStep_smul q z₃ p₃ (-1) c (singleStep_isWeightGradedKet hq _ _ _ _),
    singleStep_smul q z₂ p₂ (-1) c (singleStep_isWeightGradedKet hq _ _ _ _),
    singleStep_smul q z₁ p₁ (-1) c (singleStep_isWeightGradedKet hq _ _ _ _)]
private lemma opEPlus_compWeightOp_of_zero (y a : MvPowerSeries σ ℚ) (ha : constantCoeff a = 0)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    evalLoweringFn (opEPlus y) (compWeightOp a Ψ) =
      compWeightOp a (evalLoweringFn (opEPlus (y * a)) Ψ) := by
  classical
  have hmat (lam μ : YoungDiagram) :
      opEPlus y (partKet (MvPowerSeries σ ℚ) lam) μ * a ^ lam.card =
        a ^ μ.card * opEPlus (y * a) (partKet (MvPowerSeries σ ℚ) lam) μ := by
    have h := congrArg (fun T ↦ T (partKet (MvPowerSeries σ ℚ) lam) μ) (weightOp_mul_opEPlus y a)
    simp only [mul_apply_eq_comp, weightOp_partKet, map_smul, Finsupp.smul_apply, smul_eq_mul,
      weightOp_apply] at h; simpa [mul_comm] using h.symm
  have hfl : IsFormalLowering (opEPlus (y * a)) := isFormalLowering_opEPlus (by simp [ha])
  funext μ; ext d; rw [compWeightOp_apply]
  change ∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
      coeff d (opEPlus y (partKet _ lam) μ * compWeightOp a Ψ lam) =
    coeff d (a ^ μ.card * evalLoweringFn (opEPlus (y * a)) Ψ μ)
  have hrhs : coeff d (a ^ μ.card * evalLoweringFn (opEPlus (y * a)) Ψ μ) =
      coeff d (a ^ μ.card * ∑ lam ∈ youngDiagramsLeCard (μ.card + d.degree),
        opEPlus (y * a) (partKet (MvPowerSeries σ ℚ) lam) μ * Ψ lam) := by
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ congrArg _ ?_
    have hdeg : p.2.degree ≤ d.degree := by
      have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hp); rw [map_add] at this; omega
    rw [map_sum]
    exact Finset.sum_subset (fun _ h ↦ mem_youngDiagramsLeCard.mpr
      ((mem_youngDiagramsLeCard.mp h).trans (by omega))) fun lam _ hn ↦ by
      have hgt : μ.card + p.2.degree < lam.card := not_le.mp (mt mem_youngDiagramsLeCard.mpr hn)
      rw [MvPowerSeries.coeff_mul]
      exact Finset.sum_eq_zero fun r hr ↦ by
        have hrd : r.1.degree ≤ p.2.degree := by
          have := congrArg Finsupp.degree (Finset.mem_antidiagonal.mp hr)
          rw [map_add] at this; omega
        rw [(hfl lam μ).2 r.1 (by omega), zero_mul]
  rw [hrhs, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun lam _ ↦ by rw [compWeightOp_apply, ← mul_assoc, hmat, mul_assoc]
/-- Commuting `opEPlus y` rightward past a lowering `singleStep q z p 1`. -/
theorem singleStep_opEPlus_pos {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (z : Z2Z2) (p : Bool)
    (y : MvPowerSeries σ ℚ) {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    evalLoweringFn (opEPlus y) (singleStep q z p 1 Ψ) =
      singleStep q z p 1 (evalLoweringFn (opEPlus (y * q z)) Ψ) := by
  have hG_le : ∀ lam μ, (if p then gammaPrimePlus 1 else gammaPlus 1)
      (partKet (MvPowerSeries σ ℚ) lam) μ ≠ 0 → μ ≤ lam := by
    cases p <;> intro lam μ h
    · simp only [Bool.false_eq_true, ↓reduceIte, gammaPlus_partKet_apply] at h
      split_ifs at h with hi; exacts [hi.le, absurd rfl h]
    · simp only [↓reduceIte, gammaPrimePlus_partKet_apply] at h
      split_ifs at h with hv; exacts [hv.le, absurd rfl h]
  simp only [singleStep_def, transferStep_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 1),
    z2z2SingleWeight_eq]
  rw [opEPlus_compWeightOp_of_zero y (q z) (hq z)]
  congr 1; rw [← evalLoweringFn_mul (opEPlus_le_mv (y * q z)) hG_le (Or.inr hΨ),
    ← evalLoweringFn_mul hG_le (opEPlus_le_mv (y * q z)) (Or.inr hΨ)]
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte, ((lemma2_6_same_sign_commute (y * q z) 1).1).eq]
  · simp only [↓reduceIte, ((lemma2_6_same_sign_commute (y * q z) 1).2.2.1).eq]
/-- Commuting `opEPlus y` rightward past a raising `singleStep q z false (-1)`. -/
theorem singleStep_opEPlus_neg {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (z : Z2Z2) (y : MvPowerSeries σ ℚ)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    evalLoweringFn (opEPlus y) (singleStep q z false (-1) Ψ) =
      (1 - (y * q z) ^ 2)⁻¹ • singleStep q z false (-1) (evalLoweringFn (opEPlus (y * q z)) Ψ) := by
  simp only [singleStep_def, transferStep_of_neg _ _ (by omega : (-1 : ℤ) < 0), z2z2SingleWeight_eq,
    Bool.false_eq_true, ↓reduceIte]
  rw [opEPlus_compWeightOp_of_zero y (q z) (hq z),
    evalLoweringFn_opEPlus_gammaMinus (y * q z) 1 Ψ (Or.inl (by simp [hq z])), mul_one, map_smul]
/-- Factoring `singleStep q z false 1` into `singleStep q z true 1` and `opEPlus 1`. -/
theorem singleStep_false_pos_factor (q : Z2Z2 → MvPowerSeries σ ℚ) (z : Z2Z2)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    singleStep q z false 1 Ψ = singleStep q z true 1 (evalLoweringFn (opEPlus 1) Ψ) := by
  have hgp_le : ∀ lam μ, gammaPrimePlus 1 (partKet (MvPowerSeries σ ℚ) lam) μ ≠ 0 → μ ≤ lam := by
    intro lam μ h; rw [gammaPrimePlus_partKet_apply] at h
    split_ifs at h with hv; exacts [hv.le, absurd rfl h]
  simp only [singleStep_def, transferStep_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 1),
    Bool.false_eq_true, ↓reduceIte]
  rw [gammaPlus_eq_gammaPrimePlus_mul_opEPlus 1,
    evalLoweringFn_mul hgp_le (opEPlus_le_mv 1) (Or.inr hΨ)]
/-- Commuting `opEMinus y` leftward past a raising `singleStep q z p (-1)`. -/
theorem singleStep_neg_opEMinus (q : Z2Z2 → MvPowerSeries σ ℚ) (z : Z2Z2) (p : Bool)
    (y : MvPowerSeries σ ℚ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    singleStep q z p (-1) (opEMinus y Ψ) = opEMinus (y * q z) (singleStep q z p (-1) Ψ) := by
  simp only [singleStep_def, transferStep_of_neg _ _ (by omega : (-1 : ℤ) < 0), z2z2SingleWeight_eq]
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [← mul_apply_eq_comp (gammaMinus 1), ((lemma2_6_same_sign_commute y 1).2.1).symm.eq,
      mul_apply_eq_comp, ← mul_apply_eq_comp (compWeightOp (q z)),
      ← opEMinus_mul_compWeightOp y (q z), mul_apply_eq_comp]
  · rw [← mul_apply_eq_comp (gammaPrimeMinus 1), ((lemma2_6_same_sign_commute y 1).2.2.2.1).symm.eq,
      mul_apply_eq_comp, ← mul_apply_eq_comp (compWeightOp (q z)),
      ← opEMinus_mul_compWeightOp y (q z), mul_apply_eq_comp]
/-- Factoring `singleStep q z false (-1)` into `opEMinus (q z)` and `singleStep q z true (-1)`. -/
theorem singleStep_false_neg_factor (q : Z2Z2 → MvPowerSeries σ ℚ) (z : Z2Z2)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    singleStep q z false (-1) Ψ = opEMinus (q z) (singleStep q z true (-1) Ψ) := by
  have h := singleStep_neg_opEMinus q z true 1 Ψ
  simp only [singleStep_def, transferStep_of_neg _ _ (by omega : (-1 : ℤ) < 0), z2z2SingleWeight_eq,
    Bool.false_eq_true, ↓reduceIte, one_mul] at h ⊢
  rw [gammaMinus_eq_gammaPrimeMinus_mul_opEMinus 1, mul_apply_eq_comp]; exact h
/-- Commuting `opEMinus y` leftward past `singleStep q z false 1`. -/
theorem singleStep_pos_false_opEMinus (q : Z2Z2 → MvPowerSeries σ ℚ) (z : Z2Z2)
    {y : MvPowerSeries σ ℚ} (hy : constantCoeff y = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    singleStep q z false 1 (opEMinus y Ψ) =
      (1 - y ^ 2)⁻¹ • opEMinus (y * q z) (singleStep q z false 1 Ψ) := by
  simp only [singleStep_def, transferStep_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 1),
    z2z2SingleWeight_eq, Bool.false_eq_true, ↓reduceIte]
  rw [evalLoweringFn_gammaPlus_opEMinus 1 y Ψ (Or.inr ⟨hΨ, hy⟩), one_mul, map_smul,
    ← mul_apply_eq_comp (compWeightOp (q z)), ← opEMinus_mul_compWeightOp y (q z),
    mul_apply_eq_comp]
/-- Commuting `opEMinus y` leftward past `singleStep q z true 1`. -/
theorem singleStep_pos_true_opEMinus (q : Z2Z2 → MvPowerSeries σ ℚ) (z : Z2Z2)
    {y : MvPowerSeries σ ℚ} (hy : constantCoeff y = 0)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    singleStep q z true 1 (opEMinus y Ψ) =
      (1 - y ^ 2) • opEMinus (y * q z) (singleStep q z true 1 Ψ) := by
  simp only [singleStep_def, transferStep_of_nonneg _ _ (by omega : (0 : ℤ) ≤ 1),
    z2z2SingleWeight_eq, ↓reduceIte]
  rw [evalLoweringFn_gammaPrimePlus_opEMinus 1 y Ψ (Or.inr ⟨hΨ, hy⟩), one_mul, map_smul,
    ← mul_apply_eq_comp (compWeightOp (q z)), ← opEMinus_mul_compWeightOp y (q z),
    mul_apply_eq_comp]
/-- Two-step diagonal middle block $Q_{z_1} \Gamma^{\sharp}_-(1) Q_{z_2} \Gamma^{\sharp}_+(1)$. -/
@[expose] noncomputable def diagMidStep2 (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ : Z2Z2)
    (p₁ p₂ : Bool) : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ) :=
  singleStep q z₁ p₁ (-1) ∘ singleStep q z₂ p₂ 1
theorem diagMidStep2_def (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ : Z2Z2) (p₁ p₂ : Bool) :
    diagMidStep2 q z₁ z₂ p₁ p₂ = singleStep q z₁ p₁ (-1) ∘ singleStep q z₂ p₂ 1 := rfl
/-- Four-step diagonal middle block. -/
@[expose] noncomputable def diagMidBlock4 (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ z₃ z₄ : Z2Z2)
    (p₁ p₂ : Bool) : CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ) :=
  diagMidStep2 q z₁ z₂ p₁ p₂ ∘ diagMidStep2 q z₃ z₄ p₁ p₂
theorem diagMidBlock4_def (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) :
    diagMidBlock4 q z₁ z₂ z₃ z₄ p₁ p₂ =
      diagMidStep2 q z₁ z₂ p₁ p₂ ∘ diagMidStep2 q z₃ z₄ p₁ p₂ := rfl
/-- Diagonal staircase middle chain of $l$ four-step blocks and $k \in \{0, 1\}$ two-step block. -/
@[expose] noncomputable def diagMidChain (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ z₃ z₄ : Z2Z2)
    (p₁ p₂ : Bool) (l k : ℕ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    CompPartFock (MvPowerSeries σ ℚ) :=
  (diagMidBlock4 q z₁ z₂ z₃ z₄ p₁ p₂)^[l] (if k = 0 then Ψ else diagMidStep2 q z₁ z₂ p₁ p₂ Ψ)
theorem diagMidChain_def (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool)
    (l k : ℕ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    diagMidChain q z₁ z₂ z₃ z₄ p₁ p₂ l k Ψ =
      (diagMidBlock4 q z₁ z₂ z₃ z₄ p₁ p₂)^[l]
        (if k = 0 then Ψ else diagMidStep2 q z₁ z₂ p₁ p₂ Ψ) := rfl
theorem diagMidChain_succ (q : Z2Z2 → MvPowerSeries σ ℚ) (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool)
    (l k : ℕ) (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    diagMidChain q z₁ z₂ z₃ z₄ p₁ p₂ (l + 1) k Ψ =
      diagMidBlock4 q z₁ z₂ z₃ z₄ p₁ p₂ (diagMidChain q z₁ z₂ z₃ z₄ p₁ p₂ l k Ψ) :=
  Function.iterate_succ_apply' _ l _
/-- `diagMidStep2` produces a weight-graded ket. -/
theorem diagMidStep2_isWeightGradedKet {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (z₁ z₂ : Z2Z2) (p₁ p₂ : Bool)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) : IsWeightGradedKet (diagMidStep2 q z₁ z₂ p₁ p₂ Ψ) := by
  rw [diagMidStep2_def, Function.comp_apply]; exact singleStep_isWeightGradedKet hq z₁ p₁ (-1) _
/-- `diagMidBlock4` produces a weight-graded ket. -/
theorem diagMidBlock4_isWeightGradedKet {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool)
    (Ψ : CompPartFock (MvPowerSeries σ ℚ)) :
    IsWeightGradedKet (diagMidBlock4 q z₁ z₂ z₃ z₄ p₁ p₂ Ψ) := by
  rw [diagMidBlock4_def, Function.comp_apply]; exact diagMidStep2_isWeightGradedKet hq z₁ z₂ p₁ p₂ _
/-- `diagMidChain` preserves `IsWeightGradedKet`. -/
theorem diagMidChain_isWeightGradedKet {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (l k : ℕ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    IsWeightGradedKet (diagMidChain q z₁ z₂ z₃ z₄ p₁ p₂ l k Ψ) := by
  cases l with
  | zero =>
    rw [diagMidChain_def, Function.iterate_zero_apply]; split_ifs
    exacts [hΨ, diagMidStep2_isWeightGradedKet hq _ _ _ _ _]
  | succ l =>
    rw [diagMidChain_succ]; exact diagMidBlock4_isWeightGradedKet hq z₁ z₂ z₃ z₄ p₁ p₂ _
/-- Scalar linearity of `diagMidStep2`. -/
theorem diagMidStep2_smul {q : Z2Z2 → MvPowerSeries σ ℚ} (hq : ∀ g, constantCoeff (q g) = 0)
    (z₁ z₂ : Z2Z2) (p₁ p₂ : Bool) (c : MvPowerSeries σ ℚ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    diagMidStep2 q z₁ z₂ p₁ p₂ (c • Ψ) = c • diagMidStep2 q z₁ z₂ p₁ p₂ Ψ := by
  simp only [diagMidStep2_def, Function.comp_apply, singleStep_smul q z₂ p₂ 1 c hΨ,
    singleStep_smul q z₁ p₁ (-1) c (singleStep_isWeightGradedKet hq _ _ _ _)]
/-- Scalar linearity of `diagMidBlock4`. -/
theorem diagMidBlock4_smul {q : Z2Z2 → MvPowerSeries σ ℚ} (hq : ∀ g, constantCoeff (q g) = 0)
    (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (c : MvPowerSeries σ ℚ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    diagMidBlock4 q z₁ z₂ z₃ z₄ p₁ p₂ (c • Ψ) = c • diagMidBlock4 q z₁ z₂ z₃ z₄ p₁ p₂ Ψ := by
  simp only [diagMidBlock4_def, Function.comp_apply, diagMidStep2_smul hq z₃ z₄ p₁ p₂ c hΨ,
    diagMidStep2_smul hq z₁ z₂ p₁ p₂ c (diagMidStep2_isWeightGradedKet hq _ _ _ _ _)]
/-- Scalar linearity of `diagMidChain`. -/
theorem diagMidChain_smul {q : Z2Z2 → MvPowerSeries σ ℚ} (hq : ∀ g, constantCoeff (q g) = 0)
    (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (l k : ℕ) (c : MvPowerSeries σ ℚ)
    {Ψ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    diagMidChain q z₁ z₂ z₃ z₄ p₁ p₂ l k (c • Ψ) = c • diagMidChain q z₁ z₂ z₃ z₄ p₁ p₂ l k Ψ := by
  induction l with
  | zero =>
    simp only [diagMidChain_def, Function.iterate_zero_apply]
    split_ifs; exacts [rfl, diagMidStep2_smul hq _ _ _ _ c hΨ]
  | succ l ih =>
    rw [diagMidChain_succ, diagMidChain_succ, ih,
      diagMidBlock4_smul hq _ _ _ _ _ _ c (diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _ hΨ)]
/-- `diagMidStep2` preserves degree-`< N` ket agreement. -/
theorem diagMidStep2_preserves_eq_below {q : Z2Z2 → MvPowerSeries σ ℚ}
    (hq : ∀ g, constantCoeff (q g) = 0) (z₁ z₂ : Z2Z2) (p₁ p₂ : Bool) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ)
    (hΦ : IsWeightGradedKet Φ) (hEq : KetEqBelow N Ψ Φ) :
    KetEqBelow N (diagMidStep2 q z₁ z₂ p₁ p₂ Ψ) (diagMidStep2 q z₁ z₂ p₁ p₂ Φ) := by
  rw [diagMidStep2_def, Function.comp_apply, Function.comp_apply]
  exact singleStep_preserves_eq_below hq z₁ p₁ (-1)
    (singleStep_isWeightGradedKet hq _ _ _ _) (singleStep_isWeightGradedKet hq _ _ _ _)
    (singleStep_preserves_eq_below hq z₂ p₂ 1 hΨ hΦ hEq)

end DiagSingleStep

/-! ### 2. Diagonal $E_\pm$-exchange laws (Lemmas 4.24–4.29) -/

section DiagEMoves

private lemma diag_algebraMap_X (g : Z2Z2) :
    algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (MvPowerSeries.X g) = qVar g := rfl
private lemma diag_qProd_shift_pow (y w : MvPowerSeries Z2Z2 ℚ) (i : ℕ) :
    y * qProdPS * w * qProdPS ^ i = y * w * qProdPS ^ (i + 1) := by rw [pow_succ']; ring
private lemma diag_qProd_shift_pow1 (y : MvPowerSeries Z2Z2 ℚ) (i : ℕ) :
    y * qProdPS * qProdPS ^ i = y * qProdPS ^ (i + 1) := by rw [pow_succ']; ring

private lemma diag_coeff_mul4_eq_of_eq_below {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : MvPowerSeries Z2Z2 ℚ}
    {N : ℕ} (h1 : ∀ r, r.degree < N → coeff r a₁ = coeff r b₁)
    (h2 : ∀ r, r.degree < N → coeff r a₂ = coeff r b₂)
    (h3 : ∀ r, r.degree < N → coeff r a₃ = coeff r b₃)
    (h4 : ∀ r, r.degree < N → coeff r a₄ = coeff r b₄) :
    ∀ r, r.degree < N → coeff r (a₁ * a₂ * a₃ * a₄) = coeff r (b₁ * b₂ * b₃ * b₄) := by
  have hmul2 : ∀ {u₁ u₂ v₁ v₂ : MvPowerSeries Z2Z2 ℚ},
      (∀ r, r.degree < N → coeff r u₁ = coeff r v₁) →
      (∀ r, r.degree < N → coeff r u₂ = coeff r v₂) →
      ∀ r, r.degree < N → coeff r (u₁ * u₂) = coeff r (v₁ * v₂) := fun {u₁ _ _ v₂} hu hv r hr ↦ by
    rw [coeff_mul_eq_of_eq_below hv hr, mul_comm u₁ v₂, coeff_mul_eq_of_eq_below hu hr, mul_comm]
  exact hmul2 (hmul2 (hmul2 h1 h2) h3) h4

private lemma diag_lowering_mul_le {A B : Module.End (MvPowerSeries Z2Z2 ℚ)
    (PartFock (MvPowerSeries Z2Z2 ℚ))}
    (hA : ∀ lam μ, A (partKet (MvPowerSeries Z2Z2 ℚ) lam) μ ≠ 0 → μ ≤ lam)
    (hB : ∀ lam μ, B (partKet (MvPowerSeries Z2Z2 ℚ) lam) μ ≠ 0 → μ ≤ lam) :
    ∀ lam μ, (A * B) (partKet (MvPowerSeries Z2Z2 ℚ) lam) μ ≠ 0 → μ ≤ lam := by
  intro lam μ h; rw [mul_apply_eq_comp] at h
  have hs : B (partKet _ lam) =
      ∑ η ∈ (B (partKet _ lam)).support, (B (partKet _ lam) η) • partKet _ η := by
    classical
    have hpk (η : YoungDiagram) : partKet (MvPowerSeries Z2Z2 ℚ) η = Finsupp.single η 1 := rfl
    refine Finsupp.ext fun ξ ↦ ?_
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, hpk,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finsupp.mem_support_iff]
    by_cases hv : B (partKet _ lam) ξ = 0 <;> simp
  rw [hs, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨η, hη, hηne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul] at hηne
  exact (hA _ _ (right_ne_zero_of_mul hηne)).trans (hB _ _ (Finsupp.mem_support_iff.mp hη))

private lemma diag_qVar_inv_triple {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    qVar z₁ * qVar z₂ * qVar z₃ * qProd⁻¹ = (qVar z₄)⁻¹ ∧
      qVar z₁ * qVar z₂ * qProd⁻¹ = (qVar z₃ * qVar z₄)⁻¹ ∧
      qVar z₃ * qVar z₄ * qProd⁻¹ = (qVar z₁ * qVar z₂)⁻¹ ∧
      qVar z₁ * qVar z₃ * qVar z₄ = qProd * (qVar z₂)⁻¹ ∧
      qVar z₁ * qVar z₂ * qVar z₃ = qProd * (qVar z₄)⁻¹ ∧
      qVar z₂ * qVar z₃ * qVar z₄ = qProd * (qVar z₁)⁻¹ := by
  have hp := qVar_perm_mul_eq_qProd hperm
  have hne : ∀ g : Z2Z2, qVar g ≠ 0 := fun g ↦ by
    rcases z2z2_cases g with rfl | rfl | rfl | rfl
    exacts [q0_ne_zero, qa_ne_zero, qb_ne_zero, qc_ne_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [← hp]; field_simp [hne z₁, hne z₂, hne z₃, hne z₄])

private lemma diag_ketEqBelow_leftTailPartialKet {σ : Type*}
    {L : ℕ → CompPartFock (MvPowerSeries σ ℚ) → CompPartFock (MvPowerSeries σ ℚ)}
    (hL : ∀ i, IsLoweringBlock (L i)) {N : ℕ}
    {Ψ Φ : CompPartFock (MvPowerSeries σ ℚ)} (hΨ : IsWeightGradedKet Ψ)
    (hΦ : IsWeightGradedKet Φ) (hEq : KetEqBelow N Ψ Φ) :
    ∀ M : ℕ, KetEqBelow N (leftTailPartialKet L Ψ M) (leftTailPartialKet L Φ M)
  | 0 => by simpa [leftTailPartialKet_zero] using hEq
  | M + 1 => by
    have hwg : ∀ k Θ, IsWeightGradedKet Θ →
        IsWeightGradedKet (leftTailPartialKet L Θ k) := fun k ↦ by
      induction k with
      | zero => intro _ h; simpa [leftTailPartialKet_zero] using h
      | succ k ih =>
        intro Θ hΘ; rw [leftTailPartialKet_succ]; exact (hL k).preserves_weightGraded (ih Θ hΘ)
    rw [leftTailPartialKet_succ, leftTailPartialKet_succ]
    exact (hL M).preserves_eq_below (hwg M Ψ hΨ) (hwg M Φ hΦ)
      (diag_ketEqBelow_leftTailPartialKet hL hΨ hΦ hEq M)

private lemma diag_infLeftTailBra_pull_pair
    {L₁ L₂ : CompPartFock (MvPowerSeries Z2Z2 ℚ) → CompPartFock (MvPowerSeries Z2Z2 ℚ)}
    (y₁ y₂ : MvPowerSeries Z2Z2 ℚ) (hL₁ : IsLoweringBlock L₁) (hL₂ : IsLoweringBlock L₂)
    (hstep : ∀ Φ, IsWeightGradedKet Φ →
      L₁ Φ = L₂ (evalLoweringFn (opEPlus y₁) (evalLoweringFn (opEPlus y₂) Φ)))
    (hcomm : ∀ x Φ, IsWeightGradedKet Φ →
      evalLoweringFn (opEPlus x) (L₂ Φ) = L₂ (evalLoweringFn (opEPlus (x * qProdPS)) Φ))
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    infLeftTailBra (fun _ ↦ L₁) Ψ =
      infLeftTailBra (fun _ ↦ L₂)
        (diagInfOpEPlus y₁ qProdPS (diagInfOpEPlus y₂ qProdPS Ψ)) := by
  have hwgL₂ : ∀ N Φ, IsWeightGradedKet Φ →
      IsWeightGradedKet (leftTailPartialKet (fun _ ↦ L₂) Φ N) := fun N ↦ by
    induction N with
    | zero => intro _ h; simpa [leftTailPartialKet_zero] using h
    | succ N ih =>
      intro Φ hΦ; rw [leftTailPartialKet_succ]; exact hL₂.preserves_weightGraded (ih Φ hΦ)
  have hpush : ∀ N x Φ, IsWeightGradedKet Φ →
      evalLoweringFn (opEPlus x) (leftTailPartialKet (fun _ ↦ L₂) Φ N) =
        leftTailPartialKet (fun _ ↦ L₂) (evalLoweringFn (opEPlus (x * qProdPS ^ N)) Φ) N :=
    fun N ↦ by
      induction N with
      | zero => intro x Φ _; simp [leftTailPartialKet_zero]
      | succ N ih =>
        intro x Φ hΦ
        rw [leftTailPartialKet_succ, hcomm x _ (hwgL₂ N Φ hΦ), ih (x * qProdPS) Φ hΦ,
          mul_assoc, ← pow_succ', leftTailPartialKet_succ]
  have hpart : ∀ N, leftTailPartialKet (fun _ ↦ L₁) Ψ N =
      leftTailPartialKet (fun _ ↦ L₂)
        (evalLoweringFn (diagEPlusProd y₁ qProdPS N)
          (evalLoweringFn (diagEPlusProd y₂ qProdPS N) Ψ)) N := fun N ↦ by
    induction N with
    | zero => simp [leftTailPartialKet_zero, diagEPlusProd_zero]
    | succ N ih =>
      have hwg2 := isWeightGradedKet_evalLoweringFn_diagEPlusProd y₂ qProdPS N hΨ
      have hwg12 := isWeightGradedKet_evalLoweringFn_diagEPlusProd y₁ qProdPS N hwg2
      rw [leftTailPartialKet_succ, ih, hstep _ (hwgL₂ N _ hwg12),
        hpush N y₂ _ hwg12, hpush N y₁ _ (isWeightGradedKet_evalLoweringFn_opEPlus_mv _ hwg12),
        leftTailPartialKet_succ]
      congr 1
      rw [← evalLoweringFn_mul (opEPlus_le_mv _) (opEPlus_le_mv _) (Or.inr hwg12),
        ← evalLoweringFn_mul (diagEPlusProd_le y₁ qProdPS N) (diagEPlusProd_le y₂ qProdPS N)
          (Or.inr hΨ),
        ← evalLoweringFn_mul (diag_lowering_mul_le (opEPlus_le_mv _) (opEPlus_le_mv _))
          (diag_lowering_mul_le (diagEPlusProd_le y₁ qProdPS N) (diagEPlusProd_le y₂ qProdPS N))
          (Or.inr hΨ),
        ← evalLoweringFn_mul (diagEPlusProd_le y₁ qProdPS (N + 1))
          (diagEPlusProd_le y₂ qProdPS (N + 1)) (Or.inr hΨ)]
      congr 1
      rw [diagEPlusProd_succ, diagEPlusProd_succ, mul_assoc (opEPlus (y₁ * qProdPS ^ N)),
        ← mul_assoc (opEPlus (y₂ * qProdPS ^ N)),
        (commute_opEPlus_diagEPlusProd (y₂ * qProdPS ^ N) y₁ qProdPS N).eq, mul_assoc, mul_assoc]
  ext d; set N := d.degree + 1
  have hwgI2 := isWeightGradedKet_diagInfOpEPlus (x := y₂) (q₀ := qProdPS) hΨ
  have hwgI12 := isWeightGradedKet_diagInfOpEPlus (x := y₁) (q₀ := qProdPS) hwgI2
  have hwgP2 := isWeightGradedKet_evalLoweringFn_diagEPlusProd y₂ qProdPS N hΨ
  have hwgP12 := isWeightGradedKet_evalLoweringFn_diagEPlusProd y₁ qProdPS N hwgP2
  rw [coeff_infLeftTailBra_eq_of_le (fun _ ↦ hL₁) hΨ d (N := N) (by omega), hpart N,
    coeff_infLeftTailBra_eq_of_le (fun _ ↦ hL₂) hwgI12 d (N := N) (by omega)]
  refine diag_ketEqBelow_leftTailPartialKet (fun _ ↦ hL₂) hwgP12 hwgI12 ?_ N ⊥ d
    (Nat.lt_succ_self d.degree)
  intro ξ s hs
  rw [coeff_diagInfOpEPlus_eq_of_lt constantCoeff_qProdPS hwgI2 ξ s hs]
  exact evalLoweringFn_preserves_eq_below _ (N := N)
    (fun η r hr ↦ (coeff_diagInfOpEPlus_eq_of_lt constantCoeff_qProdPS hΨ η r hr).symm) ξ s hs

private lemma diag_infRightTailKet_pull_pair
    {R₁ R₂ : CompPartFock (MvPowerSeries Z2Z2 ℚ) → CompPartFock (MvPowerSeries Z2Z2 ℚ)}
    (y₁ y₂ : MvPowerSeries Z2Z2 ℚ) (hR₁ : IsRaisingBlock R₁) (hR₂ : IsRaisingBlock R₂)
    (hstep : ∀ Φ, R₁ Φ = opEMinus y₁ (opEMinus y₂ (R₂ Φ)))
    (hcomm : ∀ x Φ, R₂ (opEMinus x Φ) = opEMinus (x * qProdPS) (R₂ Φ)) :
    infRightTailKet (fun _ ↦ R₁) =
      diagInfOpEMinus y₁ qProdPS
        (diagInfOpEMinus y₂ qProdPS (infRightTailKet (fun _ ↦ R₂))) := by
  have hpush : ∀ N x Φ, R₂ (diagEMinusProd x qProdPS N Φ) =
      diagEMinusProd (x * qProdPS) qProdPS N (R₂ Φ) := fun N ↦ by
    induction N with
    | zero => intro _ _; simp [diagEMinusProd_zero]
    | succ N ih =>
      intro x Φ
      rw [diagEMinusProd_succ_shift, mul_apply_eq_comp, hcomm, ih (x * qProdPS),
        diagEMinusProd_succ_shift, mul_apply_eq_comp]
  have hpart : ∀ N, rightTailPartial (fun _ ↦ R₁) N =
      diagEMinusProd y₁ qProdPS N
        (diagEMinusProd y₂ qProdPS N (rightTailPartial (fun _ ↦ R₂) N)) := fun N ↦ by
    induction N with
    | zero => simp [rightTailPartial_zero, diagEMinusProd_zero]
    | succ N ih =>
      rw [rightTailPartial_succ, ih, hstep, hpush N y₁, hpush N y₂, rightTailPartial_succ,
        ← mul_apply_eq_comp (diagEMinusProd (y₁ * qProdPS) qProdPS N),
        ← mul_apply_eq_comp (opEMinus y₂), ← mul_apply_eq_comp (opEMinus y₁),
        ← mul_apply_eq_comp (diagEMinusProd y₁ qProdPS (N + 1))]
      congr 1
      rw [diagEMinusProd_succ_shift y₁, diagEMinusProd_succ_shift y₂, mul_assoc (opEMinus y₁),
        ← mul_assoc (opEMinus y₂),
        show opEMinus y₂ * diagEMinusProd (y₁ * qProdPS) qProdPS N =
          diagEMinusProd (y₁ * qProdPS) qProdPS N * opEMinus y₂ from by
            simpa [diagEMinusProd_succ, diagEMinusProd_zero] using
              (diagEMinusProd_comm y₂ (y₁ * qProdPS) qProdPS 1 N).eq,
        mul_assoc, ← mul_assoc (opEMinus y₁)]
  funext μ; ext d; set N := d.degree + 1
  rw [coeff_infRightTailKet_eq_of_lt (fun _ ↦ hR₁) μ d (N := N) (by omega), hpart N,
    coeff_diagInfOpEMinus_eq_of_lt constantCoeff_qProdPS _ μ d (N := N) (by omega),
    diagEMinusProd_eq_dualEnd]
  refine dualEnd_preserves_eq_below _ (N := N) (fun ξ s hs ↦ ?_) μ d (Nat.lt_succ_self d.degree)
  rw [coeff_diagInfOpEMinus_eq_of_lt constantCoeff_qProdPS _ ξ s hs, diagEMinusProd_eq_dualEnd]
  exact dualEnd_preserves_eq_below _ (N := N)
    (fun η r hr ↦ (coeff_infRightTailKet_eq_of_lt (fun _ ↦ hR₂) η r hr).symm) ξ s hs

/-- **Lemma 4.24 (`\label{diag-E-move-1}`, lines 2508–2524)**: all four infinite-tail
$E_\pm$-extraction identities for any permutation $\{z_1, z_2, z_3, z_4\} = \mathbb{Z}_2^2$. -/
theorem lemma4_24_diag_E_move_1 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    (∀ Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ), IsWeightGradedKet Ψ →
      infLeftTailBra (fun _ ↦ singleStep q z₁ false 1 ∘ singleStep q z₂ false 1 ∘
          singleStep q z₃ false 1 ∘ singleStep q z₄ false 1) Ψ =
        infLeftTailBra (fun _ ↦ singleStep q z₁ true 1 ∘ singleStep q z₂ false 1 ∘
            singleStep q z₃ true 1 ∘ singleStep q z₄ false 1)
          (diagInfOpEPlus (q z₄) qProdPS (diagInfOpEPlus (q z₂ * q z₃ * q z₄) qProdPS Ψ))) ∧
    (∀ Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ), IsWeightGradedKet Ψ →
      infLeftTailBra (fun _ ↦ singleStep q z₁ false 1 ∘ singleStep q z₂ false 1 ∘
          singleStep q z₃ false 1 ∘ singleStep q z₄ false 1) Ψ =
        infLeftTailBra (fun _ ↦ singleStep q z₁ false 1 ∘ singleStep q z₂ true 1 ∘
            singleStep q z₃ false 1 ∘ singleStep q z₄ true 1)
          (diagInfOpEPlus 1 qProdPS (diagInfOpEPlus (q z₃ * q z₄) qProdPS Ψ))) ∧
    (infRightTailKet (fun _ ↦ singleStep q z₁ false (-1) ∘ singleStep q z₂ false (-1) ∘
          singleStep q z₃ false (-1) ∘ singleStep q z₄ false (-1)) =
        diagInfOpEMinus (q z₁) qProdPS (diagInfOpEMinus (q z₁ * q z₂ * q z₃) qProdPS
            (infRightTailKet (fun _ ↦ singleStep q z₁ true (-1) ∘ singleStep q z₂ false (-1) ∘
              singleStep q z₃ true (-1) ∘ singleStep q z₄ false (-1))))) ∧
    (infRightTailKet (fun _ ↦ singleStep q z₁ false (-1) ∘ singleStep q z₂ false (-1) ∘
          singleStep q z₃ false (-1) ∘ singleStep q z₄ false (-1)) =
        diagInfOpEMinus (q z₁ * q z₂) qProdPS (diagInfOpEMinus qProdPS qProdPS
            (infRightTailKet (fun _ ↦ singleStep q z₁ false (-1) ∘ singleStep q z₂ true (-1) ∘
              singleStep q z₃ false (-1) ∘ singleStep q z₄ true (-1))))) := by
  intro q; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hqp : q z₁ * q z₂ * q z₃ * q z₄ = qProdPS := X_perm_mul_eq_qProdPS hperm
  have hcommL (p₁ p₂ p₃ p₄ : Bool) (x : MvPowerSeries Z2Z2 ℚ) (Φ) (hΦ : IsWeightGradedKet Φ) :
      evalLoweringFn (opEPlus x) ((singleStep q z₁ p₁ 1 ∘ singleStep q z₂ p₂ 1 ∘
            singleStep q z₃ p₃ 1 ∘ singleStep q z₄ p₄ 1) Φ) =
        (singleStep q z₁ p₁ 1 ∘ singleStep q z₂ p₂ 1 ∘ singleStep q z₃ p₃ 1 ∘
          singleStep q z₄ p₄ 1) (evalLoweringFn (opEPlus (x * qProdPS)) Φ) := by
    simp only [Function.comp_apply,
      singleStep_opEPlus_pos hq z₁ p₁ x (singleStep_isWeightGradedKet hq _ _ _ _),
      singleStep_opEPlus_pos hq z₂ p₂ _ (singleStep_isWeightGradedKet hq _ _ _ _),
      singleStep_opEPlus_pos hq z₃ p₃ _ (singleStep_isWeightGradedKet hq _ _ _ _),
      singleStep_opEPlus_pos hq z₄ p₄ _ hΦ]
    rw [show x * q z₁ * q z₂ * q z₃ * q z₄ = x * qProdPS by rw [← hqp]; ring]
  have hcommR (p₁ p₂ p₃ p₄ : Bool) (x : MvPowerSeries Z2Z2 ℚ) (Φ) :
      (singleStep q z₁ p₁ (-1) ∘ singleStep q z₂ p₂ (-1) ∘
          singleStep q z₃ p₃ (-1) ∘ singleStep q z₄ p₄ (-1)) (opEMinus x Φ) =
        opEMinus (x * qProdPS) ((singleStep q z₁ p₁ (-1) ∘ singleStep q z₂ p₂ (-1) ∘
            singleStep q z₃ p₃ (-1) ∘ singleStep q z₄ p₄ (-1)) Φ) := by
    simp only [Function.comp_apply, singleStep_neg_opEMinus]
    rw [show x * q z₄ * q z₃ * q z₂ * q z₁ = x * qProdPS by rw [← hqp]; ring]
  refine ⟨fun Ψ hΨ ↦ ?_, fun Ψ hΨ ↦ ?_, ?_, ?_⟩
  · exact diag_infLeftTailBra_pull_pair (q z₄) (q z₂ * q z₃ * q z₄)
      (isLoweringBlock_singleStep4 hq ..) (isLoweringBlock_singleStep4 hq ..) (fun Φ hΦ ↦ by
        simp only [Function.comp_apply]
        rw [singleStep_false_pos_factor q z₁ (singleStep_isWeightGradedKet hq _ _ _ _),
          singleStep_opEPlus_pos hq z₂ false 1 (singleStep_isWeightGradedKet hq _ _ _ _),
          singleStep_opEPlus_pos hq z₃ false _ (singleStep_isWeightGradedKet hq _ _ _ _),
          singleStep_opEPlus_pos hq z₄ false _ hΦ,
          singleStep_false_pos_factor q z₃ (singleStep_isWeightGradedKet hq _ _ _ _),
          singleStep_opEPlus_pos hq z₄ false 1 (isWeightGradedKet_evalLoweringFn_opEPlus_mv _ hΦ)]
        simp only [one_mul]) (hcommL true false true false) hΨ
  · exact diag_infLeftTailBra_pull_pair 1 (q z₃ * q z₄)
      (isLoweringBlock_singleStep4 hq ..) (isLoweringBlock_singleStep4 hq ..) (fun Φ hΦ ↦ by
        simp only [Function.comp_apply]
        rw [singleStep_false_pos_factor q z₂ (singleStep_isWeightGradedKet hq _ _ _ _),
          singleStep_opEPlus_pos hq z₃ false 1 (singleStep_isWeightGradedKet hq _ _ _ _),
          singleStep_opEPlus_pos hq z₄ false _ hΦ,
          singleStep_false_pos_factor q z₄ (isWeightGradedKet_evalLoweringFn_opEPlus_mv _ hΦ)]
        simp only [one_mul]) (hcommL false true false true) hΨ
  · exact diag_infRightTailKet_pull_pair (q z₁) (q z₁ * q z₂ * q z₃)
      (isRaisingBlock_singleStep4 hq ..) (isRaisingBlock_singleStep4 hq ..) (fun Φ ↦ by
        simp only [Function.comp_apply]
        rw [singleStep_false_neg_factor q z₁, singleStep_false_neg_factor q z₃,
          singleStep_neg_opEMinus q z₂ false, singleStep_neg_opEMinus q z₁ true,
          show q z₃ * q z₂ * q z₁ = q z₁ * q z₂ * q z₃ by ring]) (hcommR true false true false)
  · exact diag_infRightTailKet_pull_pair (q z₁ * q z₂) qProdPS
      (isRaisingBlock_singleStep4 hq ..) (isRaisingBlock_singleStep4 hq ..) (fun Φ ↦ by
        simp only [Function.comp_apply]
        rw [singleStep_false_neg_factor q z₂, singleStep_neg_opEMinus q z₁ false,
          singleStep_false_neg_factor q z₄, singleStep_neg_opEMinus q z₃ false,
          singleStep_neg_opEMinus q z₂ true, singleStep_neg_opEMinus q z₁ false,
          show q z₂ * q z₁ = q z₁ * q z₂ by ring,
          show q z₄ * q z₃ * q z₂ * q z₁ = qProdPS by rw [← hqp]; ring])
      (hcommR false true false true)

private lemma opEPlus_diagMidStep2 {z₁ z₂ : Z2Z2} (p₂ : Bool) (y : MvPowerSeries Z2Z2 ℚ)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    evalLoweringFn (opEPlus y) (diagMidStep2 q z₁ z₂ false p₂ Ψ) =
      (1 - (y * q z₁) ^ 2)⁻¹ •
        diagMidStep2 q z₁ z₂ false p₂ (evalLoweringFn (opEPlus (y * q z₁ * q z₂)) Ψ) := by
  intro q; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  rw [diagMidStep2_def, Function.comp_apply, Function.comp_apply,
    singleStep_opEPlus_neg hq z₁ y _, singleStep_opEPlus_pos hq z₂ p₂ _ hΨ]

private lemma diagInfOpEPlus_diagMidStep2 {z₁ z₂ : Z2Z2} (p₂ : Bool) (x : MvPowerSeries Z2Z2 ℚ)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    diagInfOpEPlus x qProdPS (diagMidStep2 q z₁ z₂ false p₂ Ψ) =
      (evenQPochPS (x * q z₁) qProdPS)⁻¹ •
        diagMidStep2 q z₁ z₂ false p₂ (diagInfOpEPlus (x * q z₁ * q z₂) qProdPS Ψ) := by
  intro q; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hpart : ∀ N y, evalLoweringFn (diagEPlusProd y qProdPS N)
      (diagMidStep2 q z₁ z₂ false p₂ Ψ) =
      (∏ i ∈ Finset.range N, (1 - (y * q z₁ * qProdPS ^ i) ^ 2)⁻¹) •
        diagMidStep2 q z₁ z₂ false p₂
          (evalLoweringFn (diagEPlusProd (y * q z₁ * q z₂) qProdPS N) Ψ) := fun N ↦ by
    induction N with
    | zero => intro y; simp [diagEPlusProd_zero]
    | succ N ih =>
      intro y
      rw [diagEPlusProd_succ_shift,
        evalLoweringFn_mul (opEPlus_le_mv y) (diagEPlusProd_le (y * qProdPS) qProdPS N)
          (Or.inr (diagMidStep2_isWeightGradedKet hq _ _ _ _ _)), ih (y * qProdPS),
        evalLoweringFn_smul (Or.inr (diagMidStep2_isWeightGradedKet hq _ _ _ _ _)),
        opEPlus_diagMidStep2 p₂ y (isWeightGradedKet_evalLoweringFn_diagEPlusProd _ _ _ hΨ),
        smul_smul, Finset.prod_range_succ', pow_zero, mul_one, mul_comm _ (1 - _)⁻¹]
      refine congrArg₂ (· • ·) (by simp_rw [diag_qProd_shift_pow y (q z₁)]; dsimp only [q]; ring) ?_
      rw [diagEPlusProd_succ_shift,
        evalLoweringFn_mul (opEPlus_le_mv _) (diagEPlusProd_le _ qProdPS N) (Or.inr hΨ),
        show y * qProdPS * q z₁ * q z₂ = y * q z₁ * q z₂ * qProdPS by ring]
  funext μ; ext d; set N := d.degree + 1; have hN : d.degree < N := Nat.lt_succ_self d.degree
  rw [coeff_diagInfOpEPlus_eq_of_lt constantCoeff_qProdPS
      (diagMidStep2_isWeightGradedKet hq _ _ _ _ _) μ d hN, hpart N x]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [coeff_mul_eq_of_eq_below (fun s hs ↦ diagMidStep2_preserves_eq_below hq z₁ z₂ false p₂
      (isWeightGradedKet_evalLoweringFn_diagEPlusProd _ _ _ hΨ)
      (isWeightGradedKet_diagInfOpEPlus hΨ)
      (fun ξ r hr ↦ (coeff_diagInfOpEPlus_eq_of_lt constantCoeff_qProdPS hΨ ξ r hr).symm)
      μ s hs) hN, mul_comm, mul_comm (evenQPochPS _ _)⁻¹]
  exact coeff_mul_eq_of_eq_below
    (fun s hs ↦ (coeff_evenQPochPS_inv_eq_prod (by simp [hq z₁]) constantCoeff_qProdPS hs).symm) hN

/-- **Lemma 4.25, Part 1 (`\label{diag-E-move-2}`, lines 2534–2537)**: commuting
$\prod_{i=0}^\infty E_+(x q^i)$ rightward across $l$ four-step and $k \in \{0, 1\}$ two-step
diagonal middle blocks, with exact `FormalSeriesField` identification of the scalar factor. -/
theorem lemma4_25_diag_E_move_2_part1 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (l k : ℕ) (hk : k = 0 ∨ k = 1)
    (x : MvPowerSeries Z2Z2 ℚ) {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)}
    (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let c : MvPowerSeries Z2Z2 ℚ :=
      (∏ j ∈ Finset.range (l + k), (evenQPochPS (x * q z₁ * qProdPS ^ j) qProdPS)⁻¹) *
        ∏ j ∈ Finset.range l, (evenQPochPS (x * (q z₁ * q z₂ * q z₃) * qProdPS ^ j) qProdPS)⁻¹
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    diagInfOpEPlus x qProdPS (diagMidChain q z₁ z₂ z₃ z₄ false false l k Ψ) =
        c • diagMidChain q z₁ z₂ z₃ z₄ false false l k
          (diagInfOpEPlus (x * qProdPS ^ l * q z₁ ^ k * q z₂ ^ k) qProdPS Ψ) ∧
      ι c = macMahonHatAux1 (ι x * qProd⁻¹ * qVar z₁) (qProd ^ (l + k)) qProd *
        macMahonHatAux1 (ι x * (qVar z₄)⁻¹) (qProd ^ l) qProd := by
  intro q c ι; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hqp : q z₁ * q z₂ * q z₃ * q z₄ = qProdPS := X_perm_mul_eq_qProdPS hperm
  have hblk (y : MvPowerSeries Z2Z2 ℚ) (Φ) (hΦ : IsWeightGradedKet Φ) :
      diagInfOpEPlus y qProdPS (diagMidBlock4 q z₁ z₂ z₃ z₄ false false Φ) =
        ((evenQPochPS (y * q z₁) qProdPS)⁻¹ *
          (evenQPochPS (y * (q z₁ * q z₂ * q z₃)) qProdPS)⁻¹) •
        diagMidBlock4 q z₁ z₂ z₃ z₄ false false (diagInfOpEPlus (y * qProdPS) qProdPS Φ) := by
    simp only [diagMidBlock4_def, Function.comp_apply]
    rw [diagInfOpEPlus_diagMidStep2 false y (diagMidStep2_isWeightGradedKet hq _ _ _ _ _),
      diagInfOpEPlus_diagMidStep2 false (y * q z₁ * q z₂) hΦ,
      diagMidStep2_smul hq z₁ z₂ false false _ (diagMidStep2_isWeightGradedKet hq _ _ _ _ _),
      smul_smul, show y * q z₁ * q z₂ * q z₃ = y * (q z₁ * q z₂ * q z₃) by ring,
      show y * (q z₁ * q z₂ * q z₃) * q z₄ = y * qProdPS by rw [← hqp]; ring]
  have hiter : ∀ n y Φ, IsWeightGradedKet Φ →
      diagInfOpEPlus y qProdPS ((diagMidBlock4 q z₁ z₂ z₃ z₄ false false)^[n] Φ) =
        ((∏ j ∈ Finset.range n, (evenQPochPS (y * q z₁ * qProdPS ^ j) qProdPS)⁻¹) *
          ∏ j ∈ Finset.range n, (evenQPochPS (y * (q z₁ * q z₂ * q z₃) * qProdPS ^ j) qProdPS)⁻¹) •
        (diagMidBlock4 q z₁ z₂ z₃ z₄ false false)^[n]
          (diagInfOpEPlus (y * qProdPS ^ n) qProdPS Φ) := fun n ↦ by
    induction n with
    | zero => intro y Φ _; simp
    | succ n ih =>
      intro y Φ hΦ
      have hwg_it : IsWeightGradedKet ((diagMidBlock4 q z₁ z₂ z₃ z₄ false false)^[n] Φ) := by
        simpa [diagMidChain] using diagMidChain_isWeightGradedKet hq z₁ z₂ z₃ z₄ false false n 0 hΦ
      rw [Function.iterate_succ_apply', hblk y _ hwg_it, ih (y * qProdPS) Φ hΦ,
        diagMidBlock4_smul hq z₁ z₂ z₃ z₄ false false _ (by
          simpa [diagMidChain] using diagMidChain_isWeightGradedKet hq z₁ z₂ z₃ z₄ false false n 0
            (isWeightGradedKet_diagInfOpEPlus hΦ)),
        smul_smul, Finset.prod_range_succ', Finset.prod_range_succ']
      refine congrArg₂ (· • ·) ?_ (by rw [Function.iterate_succ_apply', mul_assoc, ← pow_succ'])
      simp only [pow_zero, mul_one]
      simp_rw [diag_qProd_shift_pow y (q z₁), diag_qProd_shift_pow y (q z₁ * q z₂ * q z₃)]
      dsimp only [q]; ring
  refine ⟨?_, ?_⟩
  · dsimp only [c, diagMidChain]
    rcases hk with rfl | rfl
    · simp only [↓reduceIte, Nat.add_zero, pow_zero, mul_one]; exact hiter l x Ψ hΨ
    · simp only [one_ne_zero, ↓reduceIte, pow_one]
      rw [hiter l x _ (diagMidStep2_isWeightGradedKet hq _ _ _ _ _),
        diagInfOpEPlus_diagMidStep2 false (x * qProdPS ^ l) hΨ,
        show (diagMidBlock4 q z₁ z₂ z₃ z₄ false false)^[l] (_ • _) = _ • _ from by
          simpa [diagMidChain] using diagMidChain_smul hq z₁ z₂ z₃ z₄ false false l 0
            (evenQPochPS (x * qProdPS ^ l * q z₁) qProdPS)⁻¹
            (diagMidStep2_isWeightGradedKet hq _ _ _ _ _),
        smul_smul, Finset.prod_range_succ]
      refine congrArg₂ (· • ·) ?_ rfl
      rw [show x * qProdPS ^ l * q z₁ = x * q z₁ * qProdPS ^ l by ring]; ring
  · dsimp only [c]
    rw [map_mul, algebraMap_evenQPochPS_inv_prod (by simp [hq z₁]) constantCoeff_qProdPS
        qProdPS_ne_zero,
      algebraMap_evenQPochPS_inv_prod (by simp [hq z₁]) constantCoeff_qProdPS qProdPS_ne_zero]
    simp only [q, map_mul, diag_algebraMap_X, algebraMap_qProdPS]
    rw [show ι x * qVar z₁ * qProd⁻¹ = ι x * qProd⁻¹ * qVar z₁ by ring,
      show ι x * (qVar z₁ * qVar z₂ * qVar z₃) * qProd⁻¹ =
        ι x * (qVar z₁ * qVar z₂ * qVar z₃ * qProd⁻¹) by ring, (diag_qVar_inv_triple hperm).1]

/-- **Lemma 4.25, Part 2 (`\label{diag-E-move-2}`, lines 2540–2544)**: converting all
$\Gamma_+(1)$ steps in an odd-length diagonal middle chain to $\Gamma'_+(1)$, producing the
four $\widehat{\mathbf{M}}_2$ factors (with $l - 1$ on $q q_{z_4}^{-1}$) and
$\prod_{i=0}^{l-1} E_+(q^i q_{z_1} q_{z_2}) \cdot \prod_{i=0}^{l} E_+(q^i)$. -/
theorem lemma4_25_diag_E_move_2_part2 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (l : ℕ)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let c : MvPowerSeries Z2Z2 ℚ :=
      evenMacMahonAux2PS (q z₁) qProdPS l * evenMacMahonAux2PS (q z₁ * q z₃ * q z₄) qProdPS l *
        evenMacMahonAux2PS (q z₁ * q z₂ * q z₃) qProdPS (l - 1) *
        evenMacMahonAux2PS (q z₃) qProdPS l
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    diagMidChain q z₁ z₂ z₃ z₄ false false l 1 Ψ =
        c • diagMidChain q z₁ z₂ z₃ z₄ false true l 1
          (evalLoweringFn (diagEPlusProd (q z₁ * q z₂) qProdPS l)
            (evalLoweringFn (diagEPlusProd 1 qProdPS (l + 1)) Ψ)) ∧
      ι c = macMahonHatAux2 (qVar z₁) qProd l * macMahonHatAux2 (qProd * (qVar z₂)⁻¹) qProd l *
        macMahonHatAux2 (qProd * (qVar z₄)⁻¹) qProd ((l : ℤ) - 1) *
        macMahonHatAux2 (qVar z₃) qProd l := by
  intro q c ι; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hqp : q z₁ * q z₂ * q z₃ * q z₄ = qProdPS := X_perm_mul_eq_qProdPS hperm
  have hpush_chain : ∀ n y Φ, IsWeightGradedKet Φ →
      evalLoweringFn (opEPlus y) (diagMidChain q z₁ z₂ z₃ z₄ false true n 1 Φ) =
        ((∏ j ∈ Finset.range (n + 1), (1 - (y * q z₁ * qProdPS ^ j) ^ 2)⁻¹) *
          ∏ j ∈ Finset.range n, (1 - (y * (q z₁ * q z₂ * q z₃) * qProdPS ^ j) ^ 2)⁻¹) •
        diagMidChain q z₁ z₂ z₃ z₄ false true n 1
          (evalLoweringFn (opEPlus (y * qProdPS ^ n * (q z₁ * q z₂))) Φ) := fun n ↦ by
    induction n with
    | zero =>
      intro y Φ hΦ
      simpa [diagMidChain, mul_assoc] using opEPlus_diagMidStep2 (z₁ := z₁) (z₂ := z₂) true y hΦ
    | succ n ih =>
      intro y Φ hΦ
      have hwg_n := diagMidChain_isWeightGradedKet hq z₁ z₂ z₃ z₄ false true n 1 hΦ
      rw [diagMidChain_succ, diagMidBlock4_def, Function.comp_apply,
        opEPlus_diagMidStep2 true y (diagMidStep2_isWeightGradedKet hq _ _ _ _ _),
        opEPlus_diagMidStep2 true (y * q z₁ * q z₂) hwg_n,
        show y * q z₁ * q z₂ * q z₃ * q z₄ = y * qProdPS by rw [← hqp]; ring,
        ih (y * qProdPS) Φ hΦ,
        diagMidStep2_smul hq z₃ z₄ false true _ (diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _
          (isWeightGradedKet_evalLoweringFn_opEPlus_mv _ hΦ)),
        diagMidStep2_smul hq z₁ z₂ false true _
          (isWeightGradedKet_smul _ (diagMidStep2_isWeightGradedKet hq _ _ _ _ _)),
        diagMidStep2_smul hq z₁ z₂ false true _ (diagMidStep2_isWeightGradedKet hq _ _ _ _ _),
        smul_smul, smul_smul]
      refine congrArg₂ (· • ·) ?_ (by
        rw [diagMidChain_succ, diagMidBlock4_def, Function.comp_apply,
          show y * qProdPS * qProdPS ^ n = y * qProdPS ^ (n + 1) by rw [pow_succ']; ring])
      rw [Finset.prod_range_succ' (fun j ↦ (1 - (y * q z₁ * qProdPS ^ j) ^ 2)⁻¹) (n + 1),
        Finset.prod_range_succ' (fun j ↦ (1 - (y * (q z₁ * q z₂ * q z₃) * qProdPS ^ j) ^ 2)⁻¹) n]
      simp only [pow_zero, mul_one]
      simp_rw [diag_qProd_shift_pow y (q z₁), diag_qProd_shift_pow y (q z₁ * q z₂ * q z₃)]
      rw [show y * q z₁ * q z₂ * q z₃ = y * (q z₁ * q z₂ * q z₃) by ring]; dsimp only [q]; ring
  have hconv (a b : Z2Z2) (Φ) (hΦ : IsWeightGradedKet Φ) :
      diagMidStep2 q a b false false Φ =
        diagMidStep2 q a b false true (evalLoweringFn (opEPlus 1) Φ) := by
    simp only [diagMidStep2_def, Function.comp_apply, singleStep_false_pos_factor q b hΦ]
  refine ⟨?_, ?_⟩
  · induction l with
    | zero =>
      simp only [c, diagMidChain, Function.iterate_zero_apply, one_ne_zero, ↓reduceIte,
        Nat.zero_sub, evenMacMahonAux2PS_zero, mul_one, one_smul, diagEPlusProd_zero,
        zero_add, diagEPlusProd_succ, pow_zero, evalLoweringFn_one]
      exact hconv z₁ z₂ Ψ hΨ
    | succ l ih =>
      have hwgP1 := isWeightGradedKet_evalLoweringFn_diagEPlusProd 1 qProdPS (l + 1) hΨ
      have hwgP := isWeightGradedKet_evalLoweringFn_diagEPlusProd (q z₁ * q z₂) qProdPS l hwgP1
      have hwgC := diagMidChain_isWeightGradedKet hq z₁ z₂ z₃ z₄ false true l 1 hwgP
      rw [diagMidChain_succ, ih, diagMidBlock4_smul hq z₁ z₂ z₃ z₄ false false _ hwgC]
      simp only [diagMidBlock4_def, Function.comp_apply]
      rw [hconv z₃ z₄ _ hwgC, hpush_chain l 1 _ hwgP,
        diagMidStep2_smul hq z₃ z₄ false true _ (diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _
          (isWeightGradedKet_evalLoweringFn_opEPlus_mv _ hwgP)),
        diagMidStep2_smul hq z₁ z₂ false false _ (diagMidStep2_isWeightGradedKet hq _ _ _ _ _),
        hconv z₁ z₂ _ (diagMidStep2_isWeightGradedKet hq _ _ _ _ _),
        opEPlus_diagMidStep2 true 1 (diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _
          (isWeightGradedKet_evalLoweringFn_opEPlus_mv _ hwgP)),
        hpush_chain l (1 * q z₃ * q z₄) _ (isWeightGradedKet_evalLoweringFn_opEPlus_mv _ hwgP),
        diagMidStep2_smul hq z₃ z₄ false true _ (diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _
          (isWeightGradedKet_evalLoweringFn_opEPlus_mv _
            (isWeightGradedKet_evalLoweringFn_opEPlus_mv _ hwgP))),
        diagMidStep2_smul hq z₁ z₂ false true _
          (isWeightGradedKet_smul _ (diagMidStep2_isWeightGradedKet hq _ _ _ _ _)),
        diagMidStep2_smul hq z₁ z₂ false true _ (diagMidStep2_isWeightGradedKet hq _ _ _ _ _),
        smul_smul, smul_smul, smul_smul]
      refine congrArg₂ (· • ·) ?_ ?_
      · dsimp only [c]
        rw [Nat.add_sub_cancel, evenMacMahonAux2PS_succ (q z₁),
          evenMacMahonAux2PS_succ (q z₁ * q z₃ * q z₄),
          ← evenMacMahonAux2PS_sub_one_mul_prod (q z₁ * q z₂ * q z₃) qProdPS l,
          evenMacMahonAux2PS_succ (q z₃)]
        simp_rw [show ∀ j, 1 * q z₁ * qProdPS ^ j = q z₁ * qProdPS ^ j from fun _ ↦ by ring,
          show ∀ j, 1 * (q z₁ * q z₂ * q z₃) * qProdPS ^ j =
            q z₁ * q z₂ * q z₃ * qProdPS ^ j from fun _ ↦ by ring,
          show ∀ j, 1 * q z₃ * q z₄ * q z₁ * qProdPS ^ j =
            q z₁ * q z₃ * q z₄ * qProdPS ^ j from fun _ ↦ by ring,
          show ∀ j, 1 * q z₃ * q z₄ * (q z₁ * q z₂ * q z₃) * qProdPS ^ j =
            q z₃ * qProdPS ^ (j + 1) from fun j ↦ by rw [pow_succ', ← hqp]; ring]
        rw [show (1 - (1 * q z₃) ^ 2)⁻¹ = (1 - (q z₃ * qProdPS ^ 0) ^ 2)⁻¹ by simp,
          Finset.prod_range_succ' (fun j ↦ (1 - (q z₃ * qProdPS ^ j) ^ 2)⁻¹) l]; ring
      · rw [diagMidChain_succ, diagMidBlock4_def, Function.comp_apply]; congr 3
        rw [show 1 * q z₃ * q z₄ * qProdPS ^ l * (q z₁ * q z₂) = 1 * qProdPS ^ (l + 1) by
            rw [pow_succ', ← hqp]; ring,
          show 1 * qProdPS ^ l * (q z₁ * q z₂) = (q z₁ * q z₂) * qProdPS ^ l by ring,
          ← evalLoweringFn_mul (opEPlus_le_mv _) (opEPlus_le_mv _) (Or.inr hwgP),
          (lemma2_6_same_sign_commute _ _).2.2.2.2.1.eq,
          evalLoweringFn_mul (opEPlus_le_mv _) (opEPlus_le_mv _) (Or.inr hwgP),
          ← evalLoweringFn_mul (opEPlus_le_mv _) (diagEPlusProd_le _ qProdPS l) (Or.inr hwgP1),
          (commute_opEPlus_diagEPlusProd _ (q z₁ * q z₂) qProdPS l).eq,
          evalLoweringFn_mul (diagEPlusProd_le _ qProdPS l) (opEPlus_le_mv _) (Or.inr hwgP1),
          ← evalLoweringFn_mul (opEPlus_le_mv _) (diagEPlusProd_le 1 qProdPS (l + 1)) (Or.inr hΨ),
          ← diagEPlusProd_succ,
          ← evalLoweringFn_mul (opEPlus_le_mv _) (diagEPlusProd_le _ qProdPS l)
            (Or.inr (isWeightGradedKet_evalLoweringFn_diagEPlusProd _ _ _ hΨ)),
          ← diagEPlusProd_succ]
  · dsimp only [c]
    rw [map_mul, map_mul, map_mul,
      algebraMap_evenMacMahonAux2PS (hq z₁) constantCoeff_qProdPS qProdPS_ne_zero l,
      algebraMap_evenMacMahonAux2PS (by simp [hq z₁]) constantCoeff_qProdPS qProdPS_ne_zero l,
      algebraMap_evenMacMahonAux2PS_sub_one (by simp [hq z₁]) constantCoeff_qProdPS
        qProdPS_ne_zero l,
      algebraMap_evenMacMahonAux2PS (hq z₃) constantCoeff_qProdPS qProdPS_ne_zero l]
    simp only [q, map_mul, diag_algebraMap_X, algebraMap_qProdPS]
    rw [(diag_qVar_inv_triple hperm).2.2.2.1, (diag_qVar_inv_triple hperm).2.2.2.2.1]

/-- **Lemma 4.26 (`\label{diag-E-move-3}`, lines 2567–2582)**: eigenvalue action of
$\prod_{i=0}^\infty E_+(x q^i)$ on the infinite diagonal right tail, with exact
`FormalSeriesField` eigenvalue
$\mathbf{M}_0(x, q) \mathbf{M}_0(x q_{z_4}^{-1}, q) \mathbf{M}_0(x (q_{z_3} q_{z_4})^{-1}, q)
\mathbf{M}_0(x q^{-1} q_{z_1}, q)$. -/
theorem lemma4_26_diag_E_move_3 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (x : MvPowerSeries Z2Z2 ℚ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let R₀ := singleStep q z₁ false (-1) ∘ singleStep q z₂ false (-1) ∘
      singleStep q z₃ false (-1) ∘ singleStep q z₄ false (-1)
    let c : MvPowerSeries Z2Z2 ℚ :=
      (doubleEvenQPochPS (x * qProdPS) qProdPS)⁻¹ *
        (doubleEvenQPochPS (x * (q z₁ * q z₂ * q z₃)) qProdPS)⁻¹ *
        (doubleEvenQPochPS (x * (q z₁ * q z₂)) qProdPS)⁻¹ *
        (doubleEvenQPochPS (x * q z₁) qProdPS)⁻¹
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    diagInfOpEPlus x qProdPS (infRightTailKet (fun _ ↦ R₀)) =
        c • infRightTailKet (fun _ ↦ R₀) ∧
      ι c = macMahonAux0 (ι x) qProd * macMahonAux0 (ι x * (qVar z₄)⁻¹) qProd *
        macMahonAux0 (ι x * (qVar z₃ * qVar z₄)⁻¹) qProd *
        macMahonAux0 (ι x * qProd⁻¹ * qVar z₁) qProd := by
  intro q R₀ c ι
  have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hqp : q z₁ * q z₂ * q z₃ * q z₄ = qProdPS := X_perm_mul_eq_qProdPS hperm
  have hR₀ : IsRaisingBlock R₀ := isRaisingBlock_singleStep4 hq ..
  have hwgR := isWeightGradedKet_infRightTailKet (fun _ ↦ hR₀)
  have hstep1 (y : MvPowerSeries Z2Z2 ℚ) (Φ) :
      evalLoweringFn (opEPlus y) (R₀ Φ) =
        ((1 - (y * qProdPS) ^ 2)⁻¹ * (1 - (y * (q z₁ * q z₂ * q z₃)) ^ 2)⁻¹ *
          (1 - (y * (q z₁ * q z₂)) ^ 2)⁻¹ * (1 - (y * q z₁) ^ 2)⁻¹) •
        R₀ (evalLoweringFn (opEPlus (y * qProdPS)) Φ) := by
    have hs := singleStep_isWeightGradedKet hq
    dsimp only [R₀, Function.comp_apply]
    rw [singleStep_opEPlus_neg hq z₁ y _, singleStep_opEPlus_neg hq z₂ _ _,
      singleStep_opEPlus_neg hq z₃ _ _, singleStep_opEPlus_neg hq z₄ _ _,
      singleStep_smul q z₃ false (-1) _ (hs _ _ _ _),
      singleStep_smul q z₂ false (-1) _ (isWeightGradedKet_smul _ (hs _ _ _ _)),
      singleStep_smul q z₂ false (-1) _ (hs _ _ _ _),
      singleStep_smul q z₁ false (-1) _
        (isWeightGradedKet_smul _ (isWeightGradedKet_smul _ (hs _ _ _ _))),
      singleStep_smul q z₁ false (-1) _ (isWeightGradedKet_smul _ (hs _ _ _ _)),
      singleStep_smul q z₁ false (-1) _ (hs _ _ _ _), smul_smul, smul_smul, smul_smul]
    refine congrArg₂ (· • ·) ?_ (by rw [show y * q z₁ * q z₂ * q z₃ * q z₄ = y * qProdPS by
      rw [← hqp]; ring])
    rw [show y * q z₁ * q z₂ = y * (q z₁ * q z₂) by ring,
      show y * (q z₁ * q z₂) * q z₃ = y * (q z₁ * q z₂ * q z₃) by ring,
      show y * (q z₁ * q z₂ * q z₃) * q z₄ = y * qProdPS by rw [← hqp]; ring]; ring
  have hpartR : ∀ M y, evalLoweringFn (opEPlus y) (rightTailPartial (fun _ ↦ R₀) M) =
      ((∏ j ∈ Finset.range M, (1 - (y * qProdPS * qProdPS ^ j) ^ 2)⁻¹) *
        (∏ j ∈ Finset.range M, (1 - (y * (q z₁ * q z₂ * q z₃) * qProdPS ^ j) ^ 2)⁻¹) *
        (∏ j ∈ Finset.range M, (1 - (y * (q z₁ * q z₂) * qProdPS ^ j) ^ 2)⁻¹) *
        (∏ j ∈ Finset.range M, (1 - (y * q z₁ * qProdPS ^ j) ^ 2)⁻¹)) •
        rightTailPartial (fun _ ↦ R₀) M := fun M ↦ by
    induction M with
    | zero =>
      intro y; simp only [rightTailPartial_zero, Finset.range_zero, Finset.prod_empty,
        mul_one, one_smul]; exact evalLoweringFn_opEPlus_compVacuum y
    | succ M ih =>
      intro y
      have hwgP : IsWeightGradedKet (rightTailPartial (fun _ ↦ R₀) M) := by
        cases M with
        | zero => rw [rightTailPartial_zero]; exact isWeightGradedKet_compVacuum
        | succ m => rw [rightTailPartial_succ]; exact hR₀.weightGraded _
      rw [rightTailPartial_succ, hstep1 y _, ih (y * qProdPS),
        show R₀ (_ • _) = _ • R₀ _ from
          singleStep4_neg_smul hq z₁ z₂ z₃ z₄ false false false false _ hwgP,
        smul_smul, Finset.prod_range_succ', Finset.prod_range_succ',
        Finset.prod_range_succ', Finset.prod_range_succ']
      refine congrArg₂ (· • ·) ?_ rfl; simp only [pow_zero, mul_one]
      simp_rw [diag_qProd_shift_pow y qProdPS, diag_qProd_shift_pow y (q z₁ * q z₂ * q z₃),
        diag_qProd_shift_pow y (q z₁ * q z₂), diag_qProd_shift_pow y (q z₁)]; dsimp only [q]; ring
  have heig1 (y : MvPowerSeries Z2Z2 ℚ) :
      evalLoweringFn (opEPlus y) (infRightTailKet (fun _ ↦ R₀)) =
        ((evenQPochPS (y * qProdPS) qProdPS)⁻¹ *
          (evenQPochPS (y * (q z₁ * q z₂ * q z₃)) qProdPS)⁻¹ *
          (evenQPochPS (y * (q z₁ * q z₂)) qProdPS)⁻¹ *
          (evenQPochPS (y * q z₁) qProdPS)⁻¹) • infRightTailKet (fun _ ↦ R₀) := by
    funext μ; ext d; set M := d.degree + 1; have hM : d.degree < M := Nat.lt_succ_self d.degree
    rw [evalLoweringFn_preserves_eq_below (opEPlus y) (N := M)
        (fun ξ s hs ↦ coeff_infRightTailKet_eq_of_lt (fun _ ↦ hR₀) ξ s hs) μ d hM, hpartR M y]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [coeff_mul_eq_of_eq_below
        (fun s hs ↦ (coeff_infRightTailKet_eq_of_lt (fun _ ↦ hR₀) μ s hs).symm) hM,
      mul_comm, mul_comm (_ * _ * _ * _)]
    have he (a : MvPowerSeries Z2Z2 ℚ) (ha : constantCoeff a = 0) :
        ∀ r, r.degree < M → coeff r (∏ j ∈ Finset.range M, (1 - (a * qProdPS ^ j) ^ 2)⁻¹) =
          coeff r (evenQPochPS a qProdPS)⁻¹ :=
      fun _ hr ↦ (coeff_evenQPochPS_inv_eq_prod ha constantCoeff_qProdPS hr).symm
    exact coeff_mul_eq_of_eq_below (fun s hs ↦ diag_coeff_mul4_eq_of_eq_below
      (he _ (by simp [constantCoeff_qProdPS])) (he _ (by simp [hq z₁]))
      (he _ (by simp [hq z₁])) (he _ (by simp [hq z₁])) s hs) hM
  have hpartN : ∀ N y, evalLoweringFn (diagEPlusProd y qProdPS N) (infRightTailKet (fun _ ↦ R₀)) =
      ((∏ i ∈ Finset.range N, (evenQPochPS (y * qProdPS * qProdPS ^ i) qProdPS)⁻¹) *
        (∏ i ∈ Finset.range N, (evenQPochPS (y * (q z₁ * q z₂ * q z₃) * qProdPS ^ i) qProdPS)⁻¹) *
        (∏ i ∈ Finset.range N, (evenQPochPS (y * (q z₁ * q z₂) * qProdPS ^ i) qProdPS)⁻¹) *
        (∏ i ∈ Finset.range N, (evenQPochPS (y * q z₁ * qProdPS ^ i) qProdPS)⁻¹)) •
        infRightTailKet (fun _ ↦ R₀) := fun N ↦ by
    induction N with
    | zero => intro y; simp [diagEPlusProd_zero]
    | succ N ih =>
      intro y
      rw [diagEPlusProd_succ_shift,
        evalLoweringFn_mul (opEPlus_le_mv y) (diagEPlusProd_le (y * qProdPS) qProdPS N)
          (Or.inr hwgR), ih (y * qProdPS), evalLoweringFn_smul (Or.inr hwgR), heig1 y, smul_smul,
        Finset.prod_range_succ', Finset.prod_range_succ',
        Finset.prod_range_succ', Finset.prod_range_succ']
      refine congrArg₂ (· • ·) ?_ rfl; simp only [pow_zero, mul_one]
      simp_rw [diag_qProd_shift_pow y qProdPS, diag_qProd_shift_pow y (q z₁ * q z₂ * q z₃),
        diag_qProd_shift_pow y (q z₁ * q z₂), diag_qProd_shift_pow y (q z₁)]; dsimp only [q]; ring
  refine ⟨?_, ?_⟩
  · funext μ; ext d; set N := d.degree + 1; have hN : d.degree < N := Nat.lt_succ_self d.degree
    rw [coeff_diagInfOpEPlus_eq_of_lt constantCoeff_qProdPS hwgR μ d hN, hpartN N x]
    simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_comm, mul_comm c]
    have hd (a : MvPowerSeries Z2Z2 ℚ) (ha : constantCoeff a = 0) :
        ∀ r, r.degree < N → coeff r (∏ i ∈ Finset.range N, (evenQPochPS (a * qProdPS ^ i)
            qProdPS)⁻¹) = coeff r (doubleEvenQPochPS a qProdPS)⁻¹ :=
      fun _ hr ↦ (coeff_doubleEvenQPochPS_inv_eq_prod ha constantCoeff_qProdPS hr).symm
    exact coeff_mul_eq_of_eq_below (fun s hs ↦ diag_coeff_mul4_eq_of_eq_below
      (hd _ (by simp [constantCoeff_qProdPS])) (hd _ (by simp [hq z₁]))
      (hd _ (by simp [hq z₁])) (hd _ (by simp [hq z₁])) s hs) hN
  · dsimp only [c]
    rw [map_mul, map_mul, map_mul,
      algebraMap_doubleEvenQPochPS_inv (by simp [constantCoeff_qProdPS])
        constantCoeff_qProdPS qProdPS_ne_zero,
      algebraMap_doubleEvenQPochPS_inv (by simp [hq z₁]) constantCoeff_qProdPS qProdPS_ne_zero,
      algebraMap_doubleEvenQPochPS_inv (by simp [hq z₁]) constantCoeff_qProdPS qProdPS_ne_zero,
      algebraMap_doubleEvenQPochPS_inv (by simp [hq z₁]) constantCoeff_qProdPS qProdPS_ne_zero]
    simp only [q, map_mul, diag_algebraMap_X, algebraMap_qProdPS]
    have htr := diag_qVar_inv_triple hperm
    rw [mul_assoc (ι x) qProd qProd⁻¹, mul_inv_cancel₀ qProd_ne_zero, mul_one,
      show ι x * (qVar z₁ * qVar z₂ * qVar z₃) * qProd⁻¹ =
        ι x * (qVar z₁ * qVar z₂ * qVar z₃ * qProd⁻¹) by ring, htr.1,
      show ι x * (qVar z₁ * qVar z₂) * qProd⁻¹ =
        ι x * (qVar z₁ * qVar z₂ * qProd⁻¹) by ring, htr.2.1,
      show ι x * qVar z₁ * qProd⁻¹ = ι x * qProd⁻¹ * qVar z₁ by ring]

private lemma diagMidStep2_opEMinus (z₁ z₂ : Z2Z2) (p₁ p₂ : Bool)
    {y : MvPowerSeries Z2Z2 ℚ} (hy : constantCoeff y = 0)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    diagMidStep2 q z₁ z₂ p₁ p₂ (opEMinus y Ψ) =
      (if p₂ then 1 - y ^ 2 else (1 - y ^ 2)⁻¹) •
        opEMinus (y * q z₁ * q z₂) (diagMidStep2 q z₁ z₂ p₁ p₂ Ψ) := by
  intro q; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hwg := (isWeightGradedKet_raising_ops (y := y * q z₂) (by simp [hy])
    (singleStep_isWeightGradedKet hq z₂ p₂ 1 Ψ)).2.2
  rw [diagMidStep2_def, Function.comp_apply, Function.comp_apply]
  cases p₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [singleStep_pos_false_opEMinus q z₂ hy hΨ, singleStep_smul q z₁ p₁ (-1) _ hwg,
      singleStep_neg_opEMinus q z₁ p₁, show y * q z₂ * q z₁ = y * q z₁ * q z₂ by ring]
  · rw [singleStep_pos_true_opEMinus q z₂ hy hΨ, singleStep_smul q z₁ p₁ (-1) _ hwg,
      singleStep_neg_opEMinus q z₁ p₁, show y * q z₂ * q z₁ = y * q z₁ * q z₂ by ring]

private lemma diagMidStep2_diagEMinusProd (z₁ z₂ : Z2Z2) (p₁ p₂ : Bool) (M : ℕ)
    {y : MvPowerSeries Z2Z2 ℚ} (hy : constantCoeff y = 0)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    diagMidStep2 q z₁ z₂ p₁ p₂ (diagEMinusProd y qProdPS M Ψ) =
      (∏ j ∈ Finset.range M,
          if p₂ then 1 - (y * qProdPS ^ j) ^ 2 else (1 - (y * qProdPS ^ j) ^ 2)⁻¹) •
        diagEMinusProd (y * q z₁ * q z₂) qProdPS M (diagMidStep2 q z₁ z₂ p₁ p₂ Ψ) := by
  intro q
  induction M generalizing y with
  | zero => simp [diagEMinusProd_zero]
  | succ M ih =>
    rw [diagEMinusProd_succ_shift, mul_apply_eq_comp,
      diagMidStep2_opEMinus z₁ z₂ p₁ p₂ hy
        (isWeightGradedKet_diagEMinusProd (x := y * qProdPS) (by simp [hy]) M hΨ),
      ih (by simp [hy]), map_smul, smul_smul, diagEMinusProd_succ_shift, mul_apply_eq_comp,
      Finset.prod_range_succ', pow_zero, mul_one, mul_comm _ (if p₂ then _ else _)]
    refine congrArg₂ (· • ·) (by simp_rw [diag_qProd_shift_pow1 y]) ?_
    rw [show y * qProdPS * q z₁ * q z₂ = y * q z₁ * q z₂ * qProdPS by ring]

private lemma diagMidStep2_diagInfOpEMinus (z₁ z₂ : Z2Z2) (p₁ p₂ : Bool)
    {x : MvPowerSeries Z2Z2 ℚ} (hx : constantCoeff x = 0)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    diagMidStep2 q z₁ z₂ p₁ p₂ (diagInfOpEMinus x qProdPS Ψ) =
      (if p₂ then evenQPochPS x qProdPS else (evenQPochPS x qProdPS)⁻¹) •
        diagInfOpEMinus (x * q z₁ * q z₂) qProdPS (diagMidStep2 q z₁ z₂ p₁ p₂ Ψ) := by
  intro q; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  funext μ; ext d; set N := d.degree + 1; have hN : d.degree < N := Nat.lt_succ_self d.degree
  rw [diagMidStep2_preserves_eq_below hq z₁ z₂ p₁ p₂
      (isWeightGradedKet_diagInfOpEMinus hx hΨ) (isWeightGradedKet_diagEMinusProd hx N hΨ)
      (fun ξ s hs ↦ coeff_diagInfOpEMinus_eq_of_lt constantCoeff_qProdPS Ψ ξ s hs) μ d hN,
    diagMidStep2_diagEMinusProd z₁ z₂ p₁ p₂ N hx hΨ]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [coeff_mul_eq_of_eq_below
      (fun s hs ↦ (coeff_diagInfOpEMinus_eq_of_lt constantCoeff_qProdPS _ μ s hs).symm) hN,
    mul_comm, mul_comm (if p₂ then _ else _)]
  refine coeff_mul_eq_of_eq_below (fun s hs ↦ ?_) hN
  cases p₂ <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (coeff_evenQPochPS_inv_eq_prod hx constantCoeff_qProdPS hs).symm
  · exact (coeff_evenQPochPS_eq_prod constantCoeff_qProdPS hs).symm

/-- **Lemma 4.27 (`\label{diag-E-move-4}`, lines 2589–2604)**: converting all $\Gamma_-(1)$ steps
in an even-length diagonal middle chain to $\Gamma'_-(1)$ (valid for all $l \in \mathbb{N}$,
including $l = 0$ and $l \ge 1$), producing the four $\widehat{\mathbf{M}}_2$ factors and
$\prod_{i=0}^{l-1} E_-(q^i q_{z_1}) E_-(q^i q_{z_1} q_{z_2} q_{z_3})$. -/
theorem lemma4_27_diag_E_move_4 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (l : ℕ)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let c : MvPowerSeries Z2Z2 ℚ :=
      evenMacMahonAux2PS (q z₁) qProdPS (l - 1) *
        evenMacMahonAux2PS (q z₁ * q z₃ * q z₄) qProdPS (l - 1) *
        evenMacMahonAux2PS (q z₁ * q z₂ * q z₃) qProdPS (l - 1) *
        evenMacMahonAux2PS (q z₃) qProdPS l
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    diagMidChain q z₁ z₂ z₃ z₄ false false l 0 Ψ =
        c • diagEMinusProd (q z₁) qProdPS l
          (diagEMinusProd (q z₁ * q z₂ * q z₃) qProdPS l
            (diagMidChain q z₁ z₂ z₃ z₄ true false l 0 Ψ)) ∧
      ι c = macMahonHatAux2 (qVar z₁) qProd ((l : ℤ) - 1) *
        macMahonHatAux2 (qProd * (qVar z₂)⁻¹) qProd ((l : ℤ) - 1) *
        macMahonHatAux2 (qProd * (qVar z₄)⁻¹) qProd ((l : ℤ) - 1) *
        macMahonHatAux2 (qVar z₃) qProd l := by
  intro q c ι; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hqp : q z₁ * q z₂ * q z₃ * q z₄ = qProdPS := X_perm_mul_eq_qProdPS hperm
  have hconv (a b : Z2Z2) (Φ) :
      diagMidStep2 q a b false false Φ = opEMinus (q a) (diagMidStep2 q a b true false Φ) := by
    simp only [diagMidStep2_def, Function.comp_apply, singleStep_false_neg_factor q a]
  have hpushF (a b : Z2Z2) (M : ℕ) {y : MvPowerSeries Z2Z2 ℚ} (hy : constantCoeff y = 0)
      {Φ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΦ : IsWeightGradedKet Φ) :
      diagMidStep2 q a b false false (diagEMinusProd y qProdPS M Φ) =
        (∏ j ∈ Finset.range M, (1 - (y * qProdPS ^ j) ^ 2)⁻¹) •
          diagEMinusProd (y * q a * q b) qProdPS M (diagMidStep2 q a b false false Φ) := by
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      diagMidStep2_diagEMinusProd a b false false M hy hΦ
  refine ⟨?_, ?_⟩
  · induction l with
    | zero => simp [c, diagMidChain, diagEMinusProd_zero]
    | succ l ih =>
      have hwgC := diagMidChain_isWeightGradedKet hq z₁ z₂ z₃ z₄ true false l 0 hΨ
      have hwgP2 := isWeightGradedKet_diagEMinusProd (x := q z₁ * q z₂ * q z₃) (q₀ := qProdPS)
        (by simp [hq z₁]) l hwgC
      have hwgP12 := isWeightGradedKet_diagEMinusProd (q₀ := qProdPS) (hq z₁) l hwgP2
      have hcomm1 (a b : MvPowerSeries Z2Z2 ℚ) (M : ℕ) :
          diagEMinusProd a qProdPS M * opEMinus b = opEMinus b * diagEMinusProd a qProdPS M := by
        simpa [diagEMinusProd_succ, diagEMinusProd_zero] using
          (diagEMinusProd_comm a b qProdPS M 1).eq
      have hmerge (a : MvPowerSeries Z2Z2 ℚ) (M : ℕ) :
          diagEMinusProd (a * qProdPS) qProdPS M * opEMinus a =
            diagEMinusProd a qProdPS (M + 1) := by
        rw [diagEMinusProd_succ_shift]; exact hcomm1 _ _ _
      rw [diagMidChain_succ, ih, diagMidBlock4_smul hq z₁ z₂ z₃ z₄ false false _ hwgP12]
      simp only [diagMidBlock4_def, Function.comp_apply]
      rw [hpushF z₃ z₄ l (hq z₁) hwgP2, hpushF z₃ z₄ l (by simp [hq z₁]) hwgC, map_smul, smul_smul,
        hconv z₃ z₄, ← mul_apply_eq_comp (diagEMinusProd _ qProdPS l) (opEMinus (q z₃)),
        show q z₁ * q z₂ * q z₃ * q z₃ * q z₄ = q z₃ * qProdPS by rw [← hqp]; ring,
        hmerge (q z₃) l, diagMidStep2_smul hq z₁ z₂ false false _ (isWeightGradedKet_diagEMinusProd
          (q₀ := qProdPS) (by simp [hq z₁]) l (isWeightGradedKet_diagEMinusProd (q₀ := qProdPS)
            (hq z₃) (l + 1) (diagMidStep2_isWeightGradedKet hq _ _ _ _ _))), smul_smul,
        hpushF z₁ z₂ l (by simp [hq z₁]) (isWeightGradedKet_diagEMinusProd (q₀ := qProdPS) (hq z₃)
          (l + 1) (diagMidStep2_isWeightGradedKet hq _ _ _ _ _)),
        hpushF z₁ z₂ (l + 1) (hq z₃) (diagMidStep2_isWeightGradedKet hq _ _ _ _ _),
        map_smul, smul_smul, smul_smul, hconv z₁ z₂]
      refine congrArg₂ (· • ·) ?_ ?_
      · dsimp only [c]
        rw [Nat.add_sub_cancel, ← evenMacMahonAux2PS_sub_one_mul_prod (q z₁) qProdPS l,
          ← evenMacMahonAux2PS_sub_one_mul_prod (q z₁ * q z₃ * q z₄) qProdPS l,
          ← evenMacMahonAux2PS_sub_one_mul_prod (q z₁ * q z₂ * q z₃) qProdPS l,
          evenMacMahonAux2PS_succ (q z₃)]; ring
      · rw [diagMidChain_succ, diagMidBlock4_def, Function.comp_apply,
          ← mul_apply_eq_comp (diagEMinusProd (q z₃ * q z₁ * q z₂) qProdPS (l + 1)),
          ← mul_apply_eq_comp (diagEMinusProd _ qProdPS l),
          ← mul_apply_eq_comp (diagEMinusProd (q z₁) qProdPS (l + 1))]
        congr 1
        rw [show q z₁ * q z₃ * q z₄ * q z₁ * q z₂ = q z₁ * qProdPS by rw [← hqp]; ring,
          show q z₃ * q z₁ * q z₂ = q z₁ * q z₂ * q z₃ by ring, ← mul_assoc,
          mul_assoc (diagEMinusProd (q z₁ * qProdPS) qProdPS l),
          hcomm1 (q z₁ * q z₂ * q z₃) (q z₁) (l + 1), ← mul_assoc, hmerge (q z₁) l]
  · dsimp only [c]
    rw [map_mul, map_mul, map_mul,
      algebraMap_evenMacMahonAux2PS_sub_one (hq z₁) constantCoeff_qProdPS qProdPS_ne_zero l,
      algebraMap_evenMacMahonAux2PS_sub_one (by simp [hq z₁]) constantCoeff_qProdPS
        qProdPS_ne_zero l,
      algebraMap_evenMacMahonAux2PS_sub_one (by simp [hq z₁]) constantCoeff_qProdPS
        qProdPS_ne_zero l,
      algebraMap_evenMacMahonAux2PS (hq z₃) constantCoeff_qProdPS qProdPS_ne_zero l]
    simp only [q, map_mul, diag_algebraMap_X, algebraMap_qProdPS]
    rw [(diag_qVar_inv_triple hperm).2.2.2.1, (diag_qVar_inv_triple hperm).2.2.2.2.1]

/-- **Lemma 4.28, Part 1 (`\label{diag-E-move-5}`, lines 2611–2613)**: commuting
$\prod_{i=0}^\infty E_-(x q^i)$ leftward past $l$ four-step $\Gamma'_-(1)/\Gamma_+(1)$ diagonal
blocks, producing $\widehat{\mathbf{M}}_1(x q^{-1}, q^l, q) \cdot
\widehat{\mathbf{M}}_1(x (q_{z_1} q_{z_2})^{-1}, q^l, q)$. -/
theorem lemma4_28_diag_E_move_5_part1 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (l : ℕ)
    {x : MvPowerSeries Z2Z2 ℚ} (hx : constantCoeff x = 0)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let c : MvPowerSeries Z2Z2 ℚ :=
      (∏ j ∈ Finset.range l, (evenQPochPS (x * qProdPS ^ j) qProdPS)⁻¹) *
        ∏ j ∈ Finset.range l, (evenQPochPS (x * (q z₃ * q z₄) * qProdPS ^ j) qProdPS)⁻¹
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    diagMidChain q z₁ z₂ z₃ z₄ true false l 0 (diagInfOpEMinus x qProdPS Ψ) =
        c • diagInfOpEMinus (x * qProdPS ^ l) qProdPS
          (diagMidChain q z₁ z₂ z₃ z₄ true false l 0 Ψ) ∧
      ι c = macMahonHatAux1 (ι x * qProd⁻¹) (qProd ^ l) qProd *
        macMahonHatAux1 (ι x * (qVar z₁ * qVar z₂)⁻¹) (qProd ^ l) qProd := by
  intro q c ι; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hqp : q z₁ * q z₂ * q z₃ * q z₄ = qProdPS := X_perm_mul_eq_qProdPS hperm
  have hblk (y : MvPowerSeries Z2Z2 ℚ) (hy : constantCoeff y = 0) (Φ) (hΦ : IsWeightGradedKet Φ) :
      diagMidBlock4 q z₁ z₂ z₃ z₄ true false (diagInfOpEMinus y qProdPS Φ) =
        ((evenQPochPS y qProdPS)⁻¹ * (evenQPochPS (y * (q z₃ * q z₄)) qProdPS)⁻¹) •
        diagInfOpEMinus (y * qProdPS) qProdPS (diagMidBlock4 q z₁ z₂ z₃ z₄ true false Φ) := by
    simp only [diagMidBlock4_def, Function.comp_apply]
    have h1 := diagMidStep2_diagInfOpEMinus z₃ z₄ true false hy hΦ
    have h2 := diagMidStep2_diagInfOpEMinus z₁ z₂ true false (x := y * q z₃ * q z₄) (by simp [hy])
      (diagMidStep2_isWeightGradedKet hq z₃ z₄ true false Φ)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    rw [h1, diagMidStep2_smul hq z₁ z₂ true false _ (isWeightGradedKet_diagInfOpEMinus
        (by simp [hy]) (diagMidStep2_isWeightGradedKet hq _ _ _ _ _)), h2, smul_smul,
      show y * q z₃ * q z₄ = y * (q z₃ * q z₄) by ring,
      show y * (q z₃ * q z₄) * q z₁ * q z₂ = y * qProdPS by rw [← hqp]; ring]
  refine ⟨?_, ?_⟩
  · induction l generalizing x with
    | zero => simp [c, diagMidChain_def]
    | succ l ih =>
      have hwgC := diagMidChain_isWeightGradedKet hq z₁ z₂ z₃ z₄ true false l 0 hΨ
      dsimp only [c]
      rw [diagMidChain_succ, ih hx, diagMidBlock4_smul hq z₁ z₂ z₃ z₄ true false _
          (isWeightGradedKet_diagInfOpEMinus (by simp [hx]) hwgC),
        hblk _ (by simp [hx]) _ hwgC, smul_smul, Finset.prod_range_succ, Finset.prod_range_succ]
      refine congrArg₂ (· • ·) ?_ (by rw [mul_assoc, ← pow_succ, diagMidChain_succ])
      rw [show x * qProdPS ^ l * (q z₃ * q z₄) = x * (q z₃ * q z₄) * qProdPS ^ l by ring]; ring
  · dsimp only [c]
    rw [map_mul, algebraMap_evenQPochPS_inv_prod hx constantCoeff_qProdPS qProdPS_ne_zero l,
      algebraMap_evenQPochPS_inv_prod (by simp [hx]) constantCoeff_qProdPS qProdPS_ne_zero l]
    simp only [q, map_mul, diag_algebraMap_X, algebraMap_qProdPS]
    rw [show ι x * (qVar z₃ * qVar z₄) * qProd⁻¹ =
        ι x * (qVar z₃ * qVar z₄ * qProd⁻¹) by ring, (diag_qVar_inv_triple hperm).2.2.1]

/-- **Lemma 4.28, Part 2 (`\label{diag-E-move-5}`, lines 2616–2619)**: commuting
$\prod_{i=0}^\infty E_-(x q^i)$ leftward past an odd-length $\Gamma_-(1)/\Gamma'_+(1)$ diagonal
middle chain, producing
$(\widehat{\mathbf{M}}_1(x q^{-1}, q^{l+1}, q) \cdot
\widehat{\mathbf{M}}_1(x (q_{z_3} q_{z_4})^{-1}, q^l, q))^{-1}$. -/
theorem lemma4_28_diag_E_move_5_part2 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (l : ℕ)
    {x : MvPowerSeries Z2Z2 ℚ} (hx : constantCoeff x = 0)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let c : MvPowerSeries Z2Z2 ℚ :=
      (∏ j ∈ Finset.range (l + 1), evenQPochPS (x * qProdPS ^ j) qProdPS) *
        ∏ j ∈ Finset.range l, evenQPochPS (x * (q z₁ * q z₂) * qProdPS ^ j) qProdPS
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    diagMidChain q z₁ z₂ z₃ z₄ false true l 1 (diagInfOpEMinus x qProdPS Ψ) =
        c • diagInfOpEMinus (x * qProdPS ^ l * (q z₁ * q z₂)) qProdPS
          (diagMidChain q z₁ z₂ z₃ z₄ false true l 1 Ψ) ∧
      ι c = (macMahonHatAux1 (ι x * qProd⁻¹) (qProd ^ (l + 1)) qProd *
        macMahonHatAux1 (ι x * (qVar z₃ * qVar z₄)⁻¹) (qProd ^ l) qProd)⁻¹ := by
  intro q c ι; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hqp : q z₁ * q z₂ * q z₃ * q z₄ = qProdPS := X_perm_mul_eq_qProdPS hperm
  have hblk (y : MvPowerSeries Z2Z2 ℚ) (hy : constantCoeff y = 0) (Φ) (hΦ : IsWeightGradedKet Φ) :
      diagMidBlock4 q z₁ z₂ z₃ z₄ false true (diagInfOpEMinus y qProdPS Φ) =
        (evenQPochPS y qProdPS * evenQPochPS (y * (q z₃ * q z₄)) qProdPS) •
        diagInfOpEMinus (y * qProdPS) qProdPS (diagMidBlock4 q z₁ z₂ z₃ z₄ false true Φ) := by
    simp only [diagMidBlock4_def, Function.comp_apply]
    have h1 := diagMidStep2_diagInfOpEMinus z₃ z₄ false true hy hΦ
    have h2 := diagMidStep2_diagInfOpEMinus z₁ z₂ false true (x := y * q z₃ * q z₄) (by simp [hy])
      (diagMidStep2_isWeightGradedKet hq z₃ z₄ false true Φ)
    simp only [↓reduceIte] at h1 h2
    rw [h1, diagMidStep2_smul hq z₁ z₂ false true _ (isWeightGradedKet_diagInfOpEMinus
        (by simp [hy]) (diagMidStep2_isWeightGradedKet hq _ _ _ _ _)), h2, smul_smul,
      show y * q z₃ * q z₄ = y * (q z₃ * q z₄) by ring,
      show y * (q z₃ * q z₄) * q z₁ * q z₂ = y * qProdPS by rw [← hqp]; ring]
  refine ⟨?_, ?_⟩
  · induction l generalizing x with
    | zero =>
      simpa [c, diagMidChain_def, mul_assoc] using
        diagMidStep2_diagInfOpEMinus z₁ z₂ false true hx hΨ
    | succ l ih =>
      have hwgC := diagMidChain_isWeightGradedKet hq z₁ z₂ z₃ z₄ false true l 1 hΨ
      dsimp only [c]
      rw [diagMidChain_succ, ih hx, diagMidBlock4_smul hq z₁ z₂ z₃ z₄ false true _
          (isWeightGradedKet_diagInfOpEMinus (by simp [hx]) hwgC),
        hblk _ (by simp [hx]) _ hwgC, smul_smul,
        Finset.prod_range_succ (fun j ↦ evenQPochPS (x * qProdPS ^ j) qProdPS) (l + 1),
        Finset.prod_range_succ (fun j ↦ evenQPochPS (x * (q z₁ * q z₂) * qProdPS ^ j) qProdPS) l]
      refine congrArg₂ (· • ·) ?_ ?_
      · rw [show x * qProdPS ^ l * (q z₁ * q z₂) * (q z₃ * q z₄) = x * qProdPS ^ (l + 1) by
            rw [pow_succ, ← hqp]; ring,
          show x * qProdPS ^ l * (q z₁ * q z₂) = x * (q z₁ * q z₂) * qProdPS ^ l by ring]; ring
      · rw [diagMidChain_succ, show x * qProdPS ^ l * (q z₁ * q z₂) * qProdPS =
          x * qProdPS ^ (l + 1) * (q z₁ * q z₂) by rw [pow_succ]; ring]
  · dsimp only [c]
    rw [map_mul, mul_inv,
      algebraMap_evenQPochPS_prod hx constantCoeff_qProdPS qProdPS_ne_zero (l + 1),
      algebraMap_evenQPochPS_prod (by simp [hx]) constantCoeff_qProdPS qProdPS_ne_zero l]
    simp only [q, map_mul, diag_algebraMap_X, algebraMap_qProdPS]
    rw [show ι x * (qVar z₁ * qVar z₂) * qProd⁻¹ =
        ι x * (qVar z₁ * qVar z₂ * qProd⁻¹) by ring, (diag_qVar_inv_triple hperm).2.1]

private lemma diag_leftBlock4_opEMinus {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (p : Bool)
    {y : MvPowerSeries Z2Z2 ℚ} (hy : constantCoeff y = 0)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let L := singleStep q z₁ p 1 ∘ singleStep q z₂ (!p) 1 ∘
      singleStep q z₃ p 1 ∘ singleStep q z₄ (!p) 1
    L (opEMinus y Ψ) =
      (if p then
          (1 - y ^ 2)⁻¹ * (1 - (y * q z₄) ^ 2) *
            (1 - (y * (q z₃ * q z₄)) ^ 2)⁻¹ * (1 - (y * (q z₂ * q z₃ * q z₄)) ^ 2)
        else
          (1 - y ^ 2) * (1 - (y * q z₄) ^ 2)⁻¹ *
            (1 - (y * (q z₃ * q z₄)) ^ 2) * (1 - (y * (q z₂ * q z₃ * q z₄)) ^ 2)⁻¹) •
      opEMinus (y * qProdPS) (L Ψ) := by
  intro q L; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hqp : q z₁ * q z₂ * q z₃ * q z₄ = qProdPS := X_perm_mul_eq_qProdPS hperm
  have hstep : ∀ (a : Z2Z2) (b : Bool) {w : MvPowerSeries Z2Z2 ℚ} (hw : constantCoeff w = 0)
      {Φ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΦ : IsWeightGradedKet Φ),
      singleStep q a b 1 (opEMinus w Φ) =
        (if b then 1 - w ^ 2 else (1 - w ^ 2)⁻¹) • opEMinus (w * q a) (singleStep q a b 1 Φ) := by
    intro a b w hw Φ hΦ; cases b
    · simpa using singleStep_pos_false_opEMinus q a hw hΦ
    · simpa using singleStep_pos_true_opEMinus q a hw hΦ
  dsimp only [L, Function.comp_apply]
  have hwg1 := (isWeightGradedKet_raising_ops (y := y * q z₄) (by simp [hy])
    (singleStep_isWeightGradedKet hq z₄ (!p) 1 Ψ)).2.2
  have hwg2 := (isWeightGradedKet_raising_ops (y := y * q z₄ * q z₃) (by simp [hy])
    (singleStep_isWeightGradedKet hq z₃ p 1 (singleStep q z₄ (!p) 1 Ψ))).2.2
  have hwg3 := (isWeightGradedKet_raising_ops (y := y * q z₄ * q z₃ * q z₂) (by simp [hy])
    (singleStep_isWeightGradedKet hq z₂ (!p) 1
      (singleStep q z₃ p 1 (singleStep q z₄ (!p) 1 Ψ)))).2.2
  rw [hstep z₄ (!p) hy hΨ, singleStep_smul q z₃ p 1 _ hwg1,
    hstep z₃ p (by simp [hy]) (singleStep_isWeightGradedKet hq _ _ _ _),
    singleStep_smul q z₂ (!p) 1 _ (isWeightGradedKet_smul _ hwg2),
    singleStep_smul q z₂ (!p) 1 _ hwg2,
    hstep z₂ (!p) (by simp [hy]) (singleStep_isWeightGradedKet hq _ _ _ _),
    singleStep_smul q z₁ p 1 _ (isWeightGradedKet_smul _ (isWeightGradedKet_smul _ hwg3)),
    singleStep_smul q z₁ p 1 _ (isWeightGradedKet_smul _ hwg3),
    singleStep_smul q z₁ p 1 _ hwg3,
    hstep z₁ p (by simp [hy]) (singleStep_isWeightGradedKet hq _ _ _ _),
    smul_smul, smul_smul, smul_smul]
  refine congrArg₂ (· • ·) ?_ (by rw [show y * q z₄ * q z₃ * q z₂ * q z₁ = y * qProdPS by
    rw [← hqp]; ring])
  rw [show y * q z₄ * q z₃ = y * (q z₃ * q z₄) by ring,
    show y * (q z₃ * q z₄) * q z₂ = y * (q z₂ * q z₃ * q z₄) by ring]
  cases p <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
private lemma diag_leftBlock4_diagInfOpEMinus {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ) (p : Bool)
    {x : MvPowerSeries Z2Z2 ℚ} (hx : constantCoeff x = 0)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let L := singleStep q z₁ p 1 ∘ singleStep q z₂ (!p) 1 ∘
      singleStep q z₃ p 1 ∘ singleStep q z₄ (!p) 1
    L (diagInfOpEMinus x qProdPS Ψ) =
      (if p then
          (evenQPochPS x qProdPS)⁻¹ * evenQPochPS (x * q z₄) qProdPS *
            (evenQPochPS (x * (q z₃ * q z₄)) qProdPS)⁻¹ *
            evenQPochPS (x * (q z₂ * q z₃ * q z₄)) qProdPS
        else
          evenQPochPS x qProdPS * (evenQPochPS (x * q z₄) qProdPS)⁻¹ *
            evenQPochPS (x * (q z₃ * q z₄)) qProdPS *
            (evenQPochPS (x * (q z₂ * q z₃ * q z₄)) qProdPS)⁻¹) •
      diagInfOpEMinus (x * qProdPS) qProdPS (L Ψ) := by
  intro q L; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hL : IsLoweringBlock L := isLoweringBlock_singleStep4 hq ..
  have hpart : ∀ N y, constantCoeff y = 0 → L (diagEMinusProd y qProdPS N Ψ) =
      ((∏ m ∈ Finset.range N, if p then (1 - (y * qProdPS ^ m) ^ 2)⁻¹
          else 1 - (y * qProdPS ^ m) ^ 2) *
        (∏ m ∈ Finset.range N, if p then 1 - (y * q z₄ * qProdPS ^ m) ^ 2
          else (1 - (y * q z₄ * qProdPS ^ m) ^ 2)⁻¹) *
        (∏ m ∈ Finset.range N, if p then (1 - (y * (q z₃ * q z₄) * qProdPS ^ m) ^ 2)⁻¹
          else 1 - (y * (q z₃ * q z₄) * qProdPS ^ m) ^ 2) *
        (∏ m ∈ Finset.range N, if p then 1 - (y * (q z₂ * q z₃ * q z₄) * qProdPS ^ m) ^ 2
          else (1 - (y * (q z₂ * q z₃ * q z₄) * qProdPS ^ m) ^ 2)⁻¹)) •
        diagEMinusProd (y * qProdPS) qProdPS N (L Ψ) := fun N ↦ by
    induction N with
    | zero => intro y _; simp [diagEMinusProd_zero]
    | succ N ih =>
      intro y hy; dsimp only [L] at ih ⊢
      rw [diagEMinusProd_succ_shift, mul_apply_eq_comp,
        diag_leftBlock4_opEMinus hperm p hy
          (isWeightGradedKet_diagEMinusProd (x := y * qProdPS) (by simp [hy]) N hΨ),
        ih (y * qProdPS) (by simp [hy]), map_smul, smul_smul, diagEMinusProd_succ_shift,
        mul_apply_eq_comp, Finset.prod_range_succ', Finset.prod_range_succ',
        Finset.prod_range_succ', Finset.prod_range_succ']
      refine congrArg₂ (· • ·) ?_ rfl; simp only [pow_zero, mul_one]
      simp_rw [diag_qProd_shift_pow1 y, diag_qProd_shift_pow y (q z₄),
        diag_qProd_shift_pow y (q z₃ * q z₄), diag_qProd_shift_pow y (q z₂ * q z₃ * q z₄)]
      dsimp only [q]; cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
  funext μ; ext d; set N := d.degree + 1; have hN : d.degree < N := Nat.lt_succ_self d.degree
  have hEq := hL.preserves_eq_below (isWeightGradedKet_diagInfOpEMinus hx hΨ)
    (isWeightGradedKet_diagEMinusProd hx N hΨ)
    (fun ξ s hs ↦ coeff_diagInfOpEMinus_eq_of_lt constantCoeff_qProdPS Ψ ξ s hs) μ d hN
  change coeff d (L (diagInfOpEMinus x qProdPS Ψ) μ) = _
  rw [hEq, hpart N x hx]; simp only [Pi.smul_apply, smul_eq_mul]
  rw [coeff_mul_eq_of_eq_below
      (fun s hs ↦ (coeff_diagInfOpEMinus_eq_of_lt constantCoeff_qProdPS _ μ s hs).symm) hN,
    mul_comm, mul_comm (if p then _ else _)]
  refine coeff_mul_eq_of_eq_below (fun s hs ↦ ?_) hN
  cases p <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact diag_coeff_mul4_eq_of_eq_below
      (fun _ hr ↦ (coeff_evenQPochPS_eq_prod constantCoeff_qProdPS hr).symm)
      (fun _ hr ↦ (coeff_evenQPochPS_inv_eq_prod (by simp [hx]) constantCoeff_qProdPS hr).symm)
      (fun _ hr ↦ (coeff_evenQPochPS_eq_prod constantCoeff_qProdPS hr).symm)
      (fun _ hr ↦ (coeff_evenQPochPS_inv_eq_prod (by simp [hx]) constantCoeff_qProdPS hr).symm) s hs
  · exact diag_coeff_mul4_eq_of_eq_below
      (fun _ hr ↦ (coeff_evenQPochPS_inv_eq_prod hx constantCoeff_qProdPS hr).symm)
      (fun _ hr ↦ (coeff_evenQPochPS_eq_prod constantCoeff_qProdPS hr).symm)
      (fun _ hr ↦ (coeff_evenQPochPS_inv_eq_prod (by simp [hx]) constantCoeff_qProdPS hr).symm)
      (fun _ hr ↦ (coeff_evenQPochPS_eq_prod constantCoeff_qProdPS hr).symm) s hs
/-- **Lemma 4.29 (`\label{diag-E-move-6}`, lines 2637–2656)**: eigenvalue action of
$\prod_{i=0}^\infty E_-(x q^i)$ on both alternating infinite diagonal left tails, with exact
`FormalSeriesField` eigenvalues
$\widehat{\mathbf{M}}_1(x q^{-1}, q q_{z_1}^{-1}, q) \cdot
\widehat{\mathbf{M}}_1(x (q_{z_1} q_{z_2})^{-1}, q_{z_3}^{-1}, q)$ and its reciprocal. -/
theorem lemma4_29_diag_E_move_6 {z₁ z₂ z₃ z₄ : Z2Z2}
    (hperm : ({z₁, z₂, z₃, z₄} : Finset Z2Z2) = Finset.univ)
    {x : MvPowerSeries Z2Z2 ℚ} (hx : constantCoeff x = 0)
    {Ψ : CompPartFock (MvPowerSeries Z2Z2 ℚ)} (hΨ : IsWeightGradedKet Ψ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let L₁ := singleStep q z₁ true 1 ∘ singleStep q z₂ false 1 ∘
      singleStep q z₃ true 1 ∘ singleStep q z₄ false 1
    let L₂ := singleStep q z₁ false 1 ∘ singleStep q z₂ true 1 ∘
      singleStep q z₃ false 1 ∘ singleStep q z₄ true 1
    let c₁ : MvPowerSeries Z2Z2 ℚ :=
      (doubleEvenQPochPS x qProdPS)⁻¹ * doubleEvenQPochPS (x * q z₄) qProdPS *
        (doubleEvenQPochPS (x * (q z₃ * q z₄)) qProdPS)⁻¹ *
        doubleEvenQPochPS (x * (q z₂ * q z₃ * q z₄)) qProdPS
    let c₂ : MvPowerSeries Z2Z2 ℚ :=
      doubleEvenQPochPS x qProdPS * (doubleEvenQPochPS (x * q z₄) qProdPS)⁻¹ *
        doubleEvenQPochPS (x * (q z₃ * q z₄)) qProdPS *
        (doubleEvenQPochPS (x * (q z₂ * q z₃ * q z₄)) qProdPS)⁻¹
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    (infLeftTailBra (fun _ ↦ L₁) (diagInfOpEMinus x qProdPS Ψ) =
        c₁ * infLeftTailBra (fun _ ↦ L₁) Ψ ∧
      ι c₁ = macMahonHatAux1 (ι x * qProd⁻¹) (qProd * (qVar z₁)⁻¹) qProd *
        macMahonHatAux1 (ι x * (qVar z₁ * qVar z₂)⁻¹) (qVar z₃)⁻¹ qProd) ∧
    (infLeftTailBra (fun _ ↦ L₂) (diagInfOpEMinus x qProdPS Ψ) =
        c₂ * infLeftTailBra (fun _ ↦ L₂) Ψ ∧
      ι c₂ = (macMahonHatAux1 (ι x * qProd⁻¹) (qProd * (qVar z₁)⁻¹) qProd *
        macMahonHatAux1 (ι x * (qVar z₁ * qVar z₂)⁻¹) (qVar z₃)⁻¹ qProd)⁻¹) := by
  intro q L₁ L₂ c₁ c₂ ι; have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have htr := diag_qVar_inv_triple hperm
  have hne3 : qVar z₃ ≠ 0 := by
    rcases z2z2_cases z₃ with rfl | rfl | rfl | rfl
    exacts [q0_ne_zero, qa_ne_zero, qb_ne_zero, qc_ne_zero]
  have hmap_c1 : ι c₁ = macMahonHatAux1 (ι x * qProd⁻¹) (qProd * (qVar z₁)⁻¹) qProd *
      macMahonHatAux1 (ι x * (qVar z₁ * qVar z₂)⁻¹) (qVar z₃)⁻¹ qProd := by
    have hrearr : c₁ = ((doubleEvenQPochPS x qProdPS)⁻¹ *
          doubleEvenQPochPS (x * (q z₂ * q z₃ * q z₄)) qProdPS) *
        ((doubleEvenQPochPS (x * (q z₃ * q z₄)) qProdPS)⁻¹ *
          doubleEvenQPochPS (x * q z₄) qProdPS) := by dsimp only [c₁]; ring
    rw [hrearr, map_mul,
      algebraMap_doubleEvenQPochPS_ratio hx (by simp [hx]) constantCoeff_qProdPS
        qProdPS_ne_zero (qProd * (qVar z₁)⁻¹) (by
          simp only [q, map_mul, diag_algebraMap_X]; rw [htr.2.2.2.2.2]),
      algebraMap_doubleEvenQPochPS_ratio (by simp [hx]) (by simp [hx]) constantCoeff_qProdPS
        qProdPS_ne_zero (qVar z₃)⁻¹ (by
          simp only [q, map_mul, diag_algebraMap_X]; field_simp [hne3])]
    simp only [q, map_mul, diag_algebraMap_X, algebraMap_qProdPS]
    rw [show ι x * (qVar z₃ * qVar z₄) * qProd⁻¹ =
        ι x * (qVar z₃ * qVar z₄ * qProd⁻¹) by ring, htr.2.2.1]
  have hpull (p : Bool) :
      let L := singleStep q z₁ p 1 ∘ singleStep q z₂ (!p) 1 ∘
        singleStep q z₃ p 1 ∘ singleStep q z₄ (!p) 1
      infLeftTailBra (fun _ ↦ L) (diagInfOpEMinus x qProdPS Ψ) =
        (if p then c₁ else c₂) * infLeftTailBra (fun _ ↦ L) Ψ := by
    intro L; have hL : IsLoweringBlock L := isLoweringBlock_singleStep4 hq ..
    have hwgL : ∀ N, IsWeightGradedKet (leftTailPartialKet (fun _ ↦ L) Ψ N) := fun N ↦ by
      induction N with
      | zero => simpa [leftTailPartialKet_zero] using hΨ
      | succ N ih => rw [leftTailPartialKet_succ]; exact hL.preserves_weightGraded ih
    have hpart : ∀ N, leftTailPartialKet (fun _ ↦ L) (diagInfOpEMinus x qProdPS Ψ) N =
        ((∏ j ∈ Finset.range N, if p then (evenQPochPS (x * qProdPS ^ j) qProdPS)⁻¹
            else evenQPochPS (x * qProdPS ^ j) qProdPS) *
          (∏ j ∈ Finset.range N, if p then evenQPochPS (x * q z₄ * qProdPS ^ j) qProdPS
            else (evenQPochPS (x * q z₄ * qProdPS ^ j) qProdPS)⁻¹) *
          (∏ j ∈ Finset.range N, if p then (evenQPochPS (x * (q z₃ * q z₄) * qProdPS ^ j)
              qProdPS)⁻¹ else evenQPochPS (x * (q z₃ * q z₄) * qProdPS ^ j) qProdPS) *
          (∏ j ∈ Finset.range N, if p then evenQPochPS (x * (q z₂ * q z₃ * q z₄) * qProdPS ^ j)
              qProdPS else (evenQPochPS (x * (q z₂ * q z₃ * q z₄) * qProdPS ^ j) qProdPS)⁻¹)) •
          diagInfOpEMinus (x * qProdPS ^ N) qProdPS (leftTailPartialKet (fun _ ↦ L) Ψ N) :=
      fun N ↦ by
        induction N with
        | zero => simp [leftTailPartialKet_zero]
        | succ N ih =>
          have hxN : constantCoeff (x * qProdPS ^ N) = 0 := by simp [hx]
          rw [leftTailPartialKet_succ, ih,
            show L (_ • _) = _ • L _ from
              singleStep4_pos_smul hq z₁ z₂ z₃ z₄ p (!p) p (!p) _
                (isWeightGradedKet_diagInfOpEMinus hxN (hwgL N)),
            show L (diagInfOpEMinus (x * qProdPS ^ N) qProdPS _) = _ from
              diag_leftBlock4_diagInfOpEMinus hperm p hxN (hwgL N),
            smul_smul, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ,
            Finset.prod_range_succ, leftTailPartialKet_succ,
            show x * qProdPS ^ N * qProdPS = x * qProdPS ^ (N + 1) by rw [pow_succ]; ring]
          refine congrArg₂ (· • ·) ?_ rfl
          rw [show x * qProdPS ^ N * q z₄ = x * q z₄ * qProdPS ^ N by ring,
            show x * qProdPS ^ N * (q z₃ * q z₄) = x * (q z₃ * q z₄) * qProdPS ^ N by ring,
            show x * qProdPS ^ N * (q z₂ * q z₃ * q z₄) =
              x * (q z₂ * q z₃ * q z₄) * qProdPS ^ N by ring]
          dsimp only [q]; cases p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> ring
    ext d; set N := d.degree + 1; have hN : d.degree < N := Nat.lt_succ_self d.degree
    rw [coeff_infLeftTailBra_eq_of_le (fun _ ↦ hL) (isWeightGradedKet_diagInfOpEMinus hx hΨ) d
        (N := N) (by omega), hpart N]
    simp only [Pi.smul_apply, smul_eq_mul, diagInfOpEMinus_bot]
    rw [coeff_mul_eq_of_eq_below (fun s hs ↦
        (coeff_infLeftTailBra_eq_of_le (fun _ ↦ hL) hΨ s (N := N) (by omega)).symm) hN,
      mul_comm, mul_comm (if p then c₁ else c₂)]
    refine coeff_mul_eq_of_eq_below (fun s hs ↦ ?_) hN
    cases p <;> simp only [Bool.false_eq_true, ↓reduceIte, c₁, c₂]
    · exact diag_coeff_mul4_eq_of_eq_below
        (fun _ hr ↦ (coeff_doubleEvenQPochPS_eq_prod constantCoeff_qProdPS hr).symm)
        (fun _ hr ↦ (coeff_doubleEvenQPochPS_inv_eq_prod (by simp [hx]) constantCoeff_qProdPS
          hr).symm)
        (fun _ hr ↦ (coeff_doubleEvenQPochPS_eq_prod constantCoeff_qProdPS hr).symm)
        (fun _ hr ↦ (coeff_doubleEvenQPochPS_inv_eq_prod (by simp [hx]) constantCoeff_qProdPS
          hr).symm) s hs
    · exact diag_coeff_mul4_eq_of_eq_below
        (fun _ hr ↦ (coeff_doubleEvenQPochPS_inv_eq_prod hx constantCoeff_qProdPS hr).symm)
        (fun _ hr ↦ (coeff_doubleEvenQPochPS_eq_prod constantCoeff_qProdPS hr).symm)
        (fun _ hr ↦ (coeff_doubleEvenQPochPS_inv_eq_prod (by simp [hx]) constantCoeff_qProdPS
          hr).symm)
        (fun _ hr ↦ (coeff_doubleEvenQPochPS_eq_prod constantCoeff_qProdPS hr).symm) s hs
  refine ⟨⟨by simpa [L₁] using hpull true, hmap_c1⟩, ⟨by simpa [L₂] using hpull false, ?_⟩⟩
  rw [← hmap_c1]; apply eq_inv_of_mul_eq_one_left
  have hc (a : MvPowerSeries Z2Z2 ℚ) (ha : constantCoeff a = 0) :
      (doubleEvenQPochPS a qProdPS)⁻¹ * doubleEvenQPochPS a qProdPS = 1 :=
    MvPowerSeries.inv_mul_cancel _
      (by rw [constantCoeff_doubleEvenQPochPS ha constantCoeff_qProdPS]; exact one_ne_zero)
  rw [← map_mul, show c₂ * c₁ =
      ((doubleEvenQPochPS x qProdPS)⁻¹ * doubleEvenQPochPS x qProdPS) *
      ((doubleEvenQPochPS (x * q z₄) qProdPS)⁻¹ * doubleEvenQPochPS (x * q z₄) qProdPS) *
      ((doubleEvenQPochPS (x * (q z₃ * q z₄)) qProdPS)⁻¹ *
        doubleEvenQPochPS (x * (q z₃ * q z₄)) qProdPS) *
      ((doubleEvenQPochPS (x * (q z₂ * q z₃ * q z₄)) qProdPS)⁻¹ *
        doubleEvenQPochPS (x * (q z₂ * q z₃ * q z₄)) qProdPS) by dsimp only [c₁, c₂]; ring,
    hc x hx, hc _ (by simp [hx]), hc _ (by simp [hx]), hc _ (by simp [hx])]
  simp
end DiagEMoves
end Papers.arxiv_2512_24196
