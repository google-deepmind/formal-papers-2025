module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.HilbertWassersteinLift
public import Papers.arxiv_2511_21466.OptimalTransportCBO

/-!
# Empirical Wasserstein Barycenter Counterexample (Proposition 2)

This module formalizes an explicit $N = 3, M = 3, d = 3$ counterexample in
$\mathcal{P}_2(\mathbb{R}^3)$ to the unrestricted empirical barycenter claim in Section 5.1,
Proposition 2 of De Deyn, Herty, and Samaey (`arXiv:2511.21466v3`), proved under standard Lean
axioms.

## Mathematical summary and source erratum

In Section 5.1, Proposition 2 (`arXiv:2511.21466v3`), the paper states that for $N$ uniform
$M$-atom empirical measures $\hat{\mu}_n = \frac{1}{M}\sum_{i=1}^M \delta_{\bm{x}_{n,i}} \in
\mathcal{P}_2(\mathbb{R}^d)$, the Wasserstein barycenter $\bar{\mu}$ in `\eqref{eq:barycenter}`
is itself a uniform $M$-atom empirical measure $\frac{1}{M}\sum_{j=1}^M \delta_{\bm{y}_j}$ with
$\bm{y}_j = \sum_{n=1}^N \beta(\hat{\mu}_n) \sum_{i=1}^M (\pi_n^*)_{j,i} \bm{x}_{n,i}$ for
permutation matrices $\pi_n^*$. The argument restricts minimization to uniform $M$-atom empirical
measures. Over unrestricted $\mathcal{P}_2(\mathbb{R}^d)$, this fails for $N \ge 3$ and $d \ge 2$:
for the explicit three-measure configuration `counterexampleMeasures` ($N = 3, M = 3, d = 3$) with
equal weights $1/3$, every uniform $3$-atom empirical measure has weighted quadratic Wasserstein
energy at least $22/9$, whereas the explicit $7$-atom probability measure
`counterexampleSevenMeasure` attains energy at most $7/3 = 21/9 < 22/9$.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2511.21466»`:

- `counterexampleConfigA`, `counterexampleConfigB`, `counterexampleConfigC`,
  `counterexamplePoints`, `counterexampleMeasures`,
- `counterexampleSevenTriples`, `counterexampleSevenAtoms`, `counterexampleSevenWeights`,
  `isWeightVec_counterexampleSevenWeights`, `counterexampleSevenMeasure`,
  `counterexampleSevenMeasure_toMeasure`,
- `weightedQuadraticFrechetEnergy_counterexampleSevenMeasure_le`,
- `le_weightedQuadraticFrechetEnergy_counterexample_empirical`,
- `not_isMinOn_weightedQuadraticFrechetEnergy_counterexample_empirical`,
- `not_isFrechetBarycenter_counterexample_empirical`,
- `not_isMinOn_gibbs_counterexample_perm_formula`.

## Source correspondence

- `main.tex` (Section 5.1, Proposition 2): refutation over
  unrestricted $\mathcal{P}_2(\mathbb{R}^d)$. Sharp repaired theorems for restricted $M$-atom
  minimization, $N = 2$, and $d = 1$ live in
  `Papers.«arxiv-2511.21466».EmpiricalBarycenterRepairs`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_21466

/-! ### Counterexample to Proposition 2 over unrestricted $\mathcal{P}_2(\mathbb{R}^3)$ -/

section PropositionTwoCounterexample

/-- First 3-atom configuration $A = ((-1,-3,-1), (-3,1,-1), (3,1,1))$ in $\mathbb{R}^3$. -/
def counterexampleConfigA : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[-1, -3, -1], !₂[-3, 1, -1], !₂[3, 1, 1]]

/-- Second 3-atom configuration $B = ((1,-2,2), (-1,0,-3), (-1,2,2))$ in $\mathbb{R}^3$. -/
def counterexampleConfigB : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[1, -2, 2], !₂[-1, 0, -3], !₂[-1, 2, 2]]

/-- Third 3-atom configuration $C = ((-2,-1,2), (2,-1,-1), (1,3,-1))$ in $\mathbb{R}^3$. -/
def counterexampleConfigC : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[-2, -1, 2], !₂[2, -1, -1], !₂[1, 3, -1]]

/-- The three 3-atom point configurations in `EuclideanSpace ℝ (Fin 3)` refuting Proposition 2. -/
def counterexamplePoints : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![counterexampleConfigA, counterexampleConfigB, counterexampleConfigC]

/-- The three uniform 3-atom empirical measures in
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3))` refuting Proposition 2. -/
abbrev counterexampleMeasures : Fin 3 → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3)) :=
  fun n ↦ MeasureTheory.empiricalMeasureP2 (by decide : 0 < 3) (counterexamplePoints n)

/-- The 7 index triples in `Fin 3 × Fin 3 × Fin 3` supporting the 7-atom barycenter witness. -/
def counterexampleSevenTriples : Fin 7 → Fin 3 × Fin 3 × Fin 3 :=
  ![(0, 0, 0), (0, 1, 1), (1, 1, 2), (1, 2, 0), (2, 0, 1), (2, 2, 1), (2, 2, 2)]

/-- Support points of the 7-atom witness in `EuclideanSpace ℝ (Fin 3)`. -/
abbrev counterexampleSevenAtoms (t : Fin 7) : EuclideanSpace ℝ (Fin 3) :=
  (1 / 3 : ℝ) • (counterexampleConfigA (counterexampleSevenTriples t).1 +
    counterexampleConfigB (counterexampleSevenTriples t).2.1 +
    counterexampleConfigC (counterexampleSevenTriples t).2.2)

/-- Weights $(2/9, 1/9, 2/9, 1/9, 1/9, 1/9, 1/9)$ of the 7-atom witness. -/
def counterexampleSevenWeights : Fin 7 → ℝ :=
  ![2 / 9, 1 / 9, 2 / 9, 1 / 9, 1 / 9, 1 / 9, 1 / 9]

/-- `counterexampleSevenWeights` is a normalized nonnegative weight vector. -/
theorem isWeightVec_counterexampleSevenWeights :
    MeasureTheory.IsWeightVec counterexampleSevenWeights := by
  refine ⟨fun t ↦ by fin_cases t <;> norm_num [counterexampleSevenWeights], ?_⟩
  simp only [Fin.sum_univ_seven, counterexampleSevenWeights]
  norm_num

/-- The 7-atom probability measure in `TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3))`
achieving objective value at most `7 / 3 < 22 / 9`. -/
def counterexampleSevenMeasure : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.WassersteinSpace.mk
    ⟨MeasureTheory.finiteProbMeasure counterexampleSevenAtoms counterexampleSevenWeights,
      MeasureTheory.isProbabilityMeasure_finiteProbMeasure
        counterexampleSevenAtoms isWeightVec_counterexampleSevenWeights⟩
    (isWeightVec_counterexampleSevenWeights.hasFiniteMoment_finiteProbMeasure
      counterexampleSevenAtoms 2)

/-- The underlying `Measure` of `counterexampleSevenMeasure` is `finiteProbMeasure`. -/
@[simp]
theorem counterexampleSevenMeasure_toMeasure :
    ((counterexampleSevenMeasure : ProbabilityMeasure (EuclideanSpace ℝ (Fin 3))) :
      Measure (EuclideanSpace ℝ (Fin 3))) =
      MeasureTheory.finiteProbMeasure counterexampleSevenAtoms counterexampleSevenWeights :=
  congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)

private def cxAInt : Fin 3 → Fin 3 → ℤ := ![![-1, -3, -1], ![-3, 1, -1], ![3, 1, 1]]
private def cxBInt : Fin 3 → Fin 3 → ℤ := ![![1, -2, 2], ![-1, 0, -3], ![-1, 2, 2]]
private def cxCInt : Fin 3 → Fin 3 → ℤ := ![![-2, -1, 2], ![2, -1, -1], ![1, 3, -1]]

private def cxTriInt (i j k : Fin 3) : ℤ :=
  (∑ c : Fin 3, (cxAInt i c - cxBInt j c) ^ 2) +
  (∑ c : Fin 3, (cxBInt j c - cxCInt k c) ^ 2) +
  (∑ c : Fin 3, (cxCInt k c - cxAInt i c) ^ 2)

private def cxPerm3 : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

private lemma cxAInt_cast (i c : Fin 3) : (cxAInt i c : ℝ) = counterexampleConfigA i c := by
  fin_cases i <;> fin_cases c <;> simp [cxAInt, counterexampleConfigA]

private lemma cxBInt_cast (j c : Fin 3) : (cxBInt j c : ℝ) = counterexampleConfigB j c := by
  fin_cases j <;> fin_cases c <;> simp [cxBInt, counterexampleConfigB]

private lemma cxCInt_cast (k c : Fin 3) : (cxCInt k c : ℝ) = counterexampleConfigC k c := by
  fin_cases k <;> fin_cases c <;> simp [cxCInt, counterexampleConfigC]

private lemma norm_sq_vec3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖u - v‖ ^ 2 = ∑ c : Fin 3, (u c - v c) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl

private lemma cxTriInt_cast (i j k : Fin 3) :
    (cxTriInt i j k : ℝ) =
      ‖counterexampleConfigA i - counterexampleConfigB j‖ ^ 2 +
      ‖counterexampleConfigB j - counterexampleConfigC k‖ ^ 2 +
      ‖counterexampleConfigC k - counterexampleConfigA i‖ ^ 2 := by
  simp only [cxTriInt, norm_sq_vec3, Int.cast_add, Int.cast_sum, Int.cast_pow, Int.cast_sub,
    cxAInt_cast, cxBInt_cast, cxCInt_cast]

private lemma perm_fin3_eq_cxPerm3 (τ : Equiv.Perm (Fin 3)) :
    ∃ m : Fin 6, ∀ i : Fin 3, τ i = cxPerm3 m i := by
  have h01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have h02 : τ 0 ≠ τ 2 := τ.injective.ne (by decide)
  have h12 : τ 1 ≠ τ 2 := τ.injective.ne (by decide)
  refine (fun a b c (ha : τ 0 = a) (hb : τ 1 = b) (hc : τ 2 = c) ↦ ?_)
    (τ 0) (τ 1) (τ 2) rfl rfl rfl
  fin_cases a <;> fin_cases b <;> fin_cases c
  all_goals try (exfalso; simp_all; done)
  · exact ⟨0, fun i ↦ by fin_cases i <;> simp [cxPerm3, ha, hb, hc]⟩
  · exact ⟨1, fun i ↦ by fin_cases i <;> simp [cxPerm3, ha, hb, hc]⟩
  · exact ⟨2, fun i ↦ by fin_cases i <;> simp [cxPerm3, ha, hb, hc]⟩
  · exact ⟨3, fun i ↦ by fin_cases i <;> simp [cxPerm3, ha, hb, hc]⟩
  · exact ⟨4, fun i ↦ by fin_cases i <;> simp [cxPerm3, ha, hb, hc]⟩
  · exact ⟨5, fun i ↦ by fin_cases i <;> simp [cxPerm3, ha, hb, hc]⟩

private lemma cxTriInt_perm_ge_132 :
    ∀ m₁ m₂ : Fin 6,
      132 ≤ ∑ i : Fin 3, cxTriInt i (cxPerm3 m₁ i) (cxPerm3 m₂ i) := by decide

private lemma cxTriInt_seven_sum_le :
    (∑ t : Fin 7, counterexampleSevenWeights t *
      (cxTriInt (counterexampleSevenTriples t).1 (counterexampleSevenTriples t).2.1
        (counterexampleSevenTriples t).2.2 : ℝ)) ≤ 42 := by
  have hint : (∑ t : Fin 7, (if t = 0 ∨ t = 2 then (2 : ℤ) else 1) *
      cxTriInt (counterexampleSevenTriples t).1 (counterexampleSevenTriples t).2.1
        (counterexampleSevenTriples t).2.2) = 378 := by decide
  have hcast : (∑ t : Fin 7, counterexampleSevenWeights t *
      (cxTriInt (counterexampleSevenTriples t).1 (counterexampleSevenTriples t).2.1
        (counterexampleSevenTriples t).2.2 : ℝ)) =
      ((∑ t : Fin 7, (if t = 0 ∨ t = 2 then (2 : ℤ) else 1) *
        cxTriInt (counterexampleSevenTriples t).1 (counterexampleSevenTriples t).2.1
          (counterexampleSevenTriples t).2.2 : ℤ) : ℝ) / 9 := by
    rw [Int.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun t _ ↦ by
      fin_cases t <;> simp [counterexampleSevenWeights] <;> ring
  rw [hcast, hint]; norm_num

private lemma three_point_quadratic_identity (z a b c : EuclideanSpace ℝ (Fin 3)) :
    ‖z - a‖ ^ 2 + ‖z - b‖ ^ 2 + ‖z - c‖ ^ 2 =
      3 * ‖z - (1 / 3 : ℝ) • (a + b + c)‖ ^ 2 +
        (1 / 3 : ℝ) * (‖a - b‖ ^ 2 + ‖b - c‖ ^ 2 + ‖c - a‖ ^ 2) := by
  let w : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  let x : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ match i with | 0 => a | 1 => b | 2 => c
  have hw : ∑ i : Fin 3, w i = 1 := by simp [w]
  have hm : ∑ i : Fin 3, w i • x i = (1 / 3 : ℝ) • (a + b + c) := by
    simp only [Fin.sum_univ_three, w, x]; module
  have h1 := Finset.univ.sum_mul_norm_sub_sq_eq hw z x
  have h2 := MeasureTheory.sum_mul_norm_sub_sq_eq_half_sum_mul_mul_norm_sub_sq hw x
  rw [hm] at h1 h2; rw [h2] at h1
  simp only [Fin.sum_univ_three, w, x, sub_self, norm_zero] at h1
  have hba : ‖b - a‖ ^ 2 = ‖a - b‖ ^ 2 := norm_sub_rev b a ▸ rfl
  have hcb : ‖c - b‖ ^ 2 = ‖b - c‖ ^ 2 := norm_sub_rev c b ▸ rfl
  have hac : ‖a - c‖ ^ 2 = ‖c - a‖ ^ 2 := norm_sub_rev a c ▸ rfl
  linarith [h1, hba, hcb, hac]

private lemma dist_sq_counterexampleSevenMeasure_le (n : Fin 3)
    (proj : Fin 3 × Fin 3 × Fin 3 → Fin 3)
    (target : Fin 7 → EuclideanSpace ℝ (Fin 3))
    (hproj : ∀ i : Fin 3, ∑ t : Fin 7,
      (if i = proj (counterexampleSevenTriples t) then counterexampleSevenWeights t else 0) =
        (3 : ℝ)⁻¹)
    (hpt : ∀ t : Fin 7, counterexamplePoints n (proj (counterexampleSevenTriples t)) = target t) :
    dist counterexampleSevenMeasure (counterexampleMeasures n) ^ 2 ≤
      ∑ t : Fin 7,
        counterexampleSevenWeights t * ‖counterexampleSevenAtoms t - target t‖ ^ 2 := by
  let W : Fin 7 → Fin 3 → ℝ :=
    fun t i ↦ if i = proj (counterexampleSevenTriples t) then counterexampleSevenWeights t else 0
  have hW : MeasureTheory.IsDiscreteCoupling counterexampleSevenWeights
      (fun _ : Fin 3 ↦ (Fintype.card (Fin 3) : ℝ)⁻¹) W := by
    refine ⟨fun t i ↦ ?_, fun t ↦ ?_, fun i ↦ ?_⟩
    · dsimp only [W]; split_ifs
      · exact isWeightVec_counterexampleSevenWeights.nonneg t
      · exact le_rfl
    · simp [W]
    · simpa [W] using hproj i
  rw [TauCeti.WassersteinSpace.dist_def, counterexampleSevenMeasure_toMeasure,
    MeasureTheory.empiricalMeasureP2_toMeasure, MeasureTheory.uniformProbMeasure_def]
  refine (MeasureTheory.wassersteinEDist_two_finiteProbMeasure_toReal_sq_le_of_isDiscreteCoupling
    counterexampleSevenAtoms (counterexamplePoints n) hW).trans_eq ?_
  exact Finset.sum_congr rfl fun t _ ↦ by
    simp only [W, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      dist_eq_norm, hpt t]

/-- **Upper bound for the 7-atom witness**: on the $N = 3, M = 3, d = 3$ counterexample with
equal weights $1/3$, `counterexampleSevenMeasure` achieves energy at most `7 / 3`. -/
theorem weightedQuadraticFrechetEnergy_counterexampleSevenMeasure_le :
    weightedQuadraticFrechetEnergy (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
      counterexampleMeasures counterexampleSevenMeasure ≤ 7 / 3 := by
  have hb0 := dist_sq_counterexampleSevenMeasure_le 0 Prod.fst
    (fun t ↦ counterexampleConfigA (counterexampleSevenTriples t).1)
    (fun i ↦ by
      fin_cases i <;>
        simp [Fin.sum_univ_seven, counterexampleSevenTriples, counterexampleSevenWeights] <;>
        norm_num)
    (fun _ ↦ rfl)
  have hb1 := dist_sq_counterexampleSevenMeasure_le 1 (fun p ↦ p.2.1)
    (fun t ↦ counterexampleConfigB (counterexampleSevenTriples t).2.1)
    (fun i ↦ by
      fin_cases i <;>
        simp [Fin.sum_univ_seven, counterexampleSevenTriples, counterexampleSevenWeights] <;>
        norm_num)
    (fun _ ↦ rfl)
  have hb2 := dist_sq_counterexampleSevenMeasure_le 2 (fun p ↦ p.2.2)
    (fun t ↦ counterexampleConfigC (counterexampleSevenTriples t).2.2)
    (fun i ↦ by
      fin_cases i <;>
        simp [Fin.sum_univ_seven, counterexampleSevenTriples, counterexampleSevenWeights] <;>
        norm_num)
    (fun _ ↦ rfl)
  have htriple (t : Fin 7) :
      ‖counterexampleSevenAtoms t - counterexampleConfigA (counterexampleSevenTriples t).1‖ ^ 2 +
        ‖counterexampleSevenAtoms t -
          counterexampleConfigB (counterexampleSevenTriples t).2.1‖ ^ 2 +
        ‖counterexampleSevenAtoms t -
          counterexampleConfigC (counterexampleSevenTriples t).2.2‖ ^ 2 =
      (1 / 3 : ℝ) * (cxTriInt (counterexampleSevenTriples t).1
        (counterexampleSevenTriples t).2.1 (counterexampleSevenTriples t).2.2 : ℝ) := by
    rw [three_point_quadratic_identity, sub_self, norm_zero,
      zero_pow two_ne_zero, mul_zero, zero_add, cxTriInt_cast]
  rw [weightedQuadraticFrechetEnergy_def, Fin.sum_univ_three]
  have hsum :
      (∑ t : Fin 7, counterexampleSevenWeights t *
        ‖counterexampleSevenAtoms t -
          counterexampleConfigA (counterexampleSevenTriples t).1‖ ^ 2) +
      (∑ t : Fin 7, counterexampleSevenWeights t *
        ‖counterexampleSevenAtoms t -
          counterexampleConfigB (counterexampleSevenTriples t).2.1‖ ^ 2) +
      (∑ t : Fin 7, counterexampleSevenWeights t *
        ‖counterexampleSevenAtoms t -
          counterexampleConfigC (counterexampleSevenTriples t).2.2‖ ^ 2) =
      (1 / 3 : ℝ) * ∑ t : Fin 7, counterexampleSevenWeights t *
        (cxTriInt (counterexampleSevenTriples t).1
          (counterexampleSevenTriples t).2.1 (counterexampleSevenTriples t).2.2 : ℝ) := by
    simp_rw [← Finset.sum_add_distrib, Finset.mul_sum, ← mul_add, htriple]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  linarith [hb0, hb1, hb2, hsum, cxTriInt_seven_sum_le]

/-- **Lower bound for every uniform 3-atom empirical measure**: on the $N = 3, M = 3, d = 3$
counterexample with equal weights $1/3$, every uniform $3$-atom empirical measure has energy at
least `22 / 9`. -/
theorem le_weightedQuadraticFrechetEnergy_counterexample_empirical
    (y : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    22 / 9 ≤ weightedQuadraticFrechetEnergy (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
      counterexampleMeasures (MeasureTheory.empiricalMeasureP2 (by decide : 0 < 3) y) := by
  set ν := MeasureTheory.empiricalMeasureP2 (by decide : 0 < 3) y
  obtain ⟨σ₀, hσ₀⟩ := MeasureTheory.exists_perm_wassersteinDist_sq_empiricalMeasureP2_eq
    (by decide : 0 < 3) y (counterexamplePoints 0)
  obtain ⟨σ₁, hσ₁⟩ := MeasureTheory.exists_perm_wassersteinDist_sq_empiricalMeasureP2_eq
    (by decide : 0 < 3) y (counterexamplePoints 1)
  obtain ⟨σ₂, hσ₂⟩ := MeasureTheory.exists_perm_wassersteinDist_sq_empiricalMeasureP2_eq
    (by decide : 0 < 3) y (counterexamplePoints 2)
  let y' : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ y (σ₀.symm i)
  let τ₁ : Equiv.Perm (Fin 3) := σ₀.symm.trans σ₁
  let τ₂ : Equiv.Perm (Fin 3) := σ₀.symm.trans σ₂
  have hre (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (σ : Equiv.Perm (Fin 3)) :
      ∑ j : Fin 3, dist (y j) (x (σ j)) ^ 2 =
        ∑ i : Fin 3, ‖y' i - x ((σ₀.symm.trans σ) i)‖ ^ 2 := by
    rw [← Equiv.sum_comp σ₀.symm (fun j ↦ dist (y j) (x (σ j)) ^ 2)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [y', dist_eq_norm]
  obtain ⟨m₁, hm₁⟩ := perm_fin3_eq_cxPerm3 τ₁
  obtain ⟨m₂, hm₂⟩ := perm_fin3_eq_cxPerm3 τ₂
  have hperm_ge : (132 : ℝ) ≤ ∑ i : Fin 3,
      (‖counterexampleConfigA i - counterexampleConfigB (τ₁ i)‖ ^ 2 +
       ‖counterexampleConfigB (τ₁ i) - counterexampleConfigC (τ₂ i)‖ ^ 2 +
       ‖counterexampleConfigC (τ₂ i) - counterexampleConfigA i‖ ^ 2) := by
    have hcast : ((∑ i : Fin 3, cxTriInt i (cxPerm3 m₁ i) (cxPerm3 m₂ i) : ℤ) : ℝ) =
        ∑ i : Fin 3, (‖counterexampleConfigA i - counterexampleConfigB (τ₁ i)‖ ^ 2 +
          ‖counterexampleConfigB (τ₁ i) - counterexampleConfigC (τ₂ i)‖ ^ 2 +
          ‖counterexampleConfigC (τ₂ i) - counterexampleConfigA i‖ ^ 2) := by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [← hm₁ i, ← hm₂ i, cxTriInt_cast]
    rw [← hcast]; exact_mod_cast cxTriInt_perm_ge_132 m₁ m₂
  have hpt_ge (i : Fin 3) :
      (1 / 3 : ℝ) * (‖counterexampleConfigA i - counterexampleConfigB (τ₁ i)‖ ^ 2 +
        ‖counterexampleConfigB (τ₁ i) - counterexampleConfigC (τ₂ i)‖ ^ 2 +
        ‖counterexampleConfigC (τ₂ i) - counterexampleConfigA i‖ ^ 2) ≤
      ‖y' i - counterexampleConfigA i‖ ^ 2 + ‖y' i - counterexampleConfigB (τ₁ i)‖ ^ 2 +
        ‖y' i - counterexampleConfigC (τ₂ i)‖ ^ 2 := by
    rw [three_point_quadratic_identity]
    linarith [sq_nonneg ‖y' i - (1 / 3 : ℝ) •
      (counterexampleConfigA i + counterexampleConfigB (τ₁ i) + counterexampleConfigC (τ₂ i))‖]
  have hsum_ge : (44 : ℝ) ≤ (∑ i : Fin 3, ‖y' i - counterexampleConfigA i‖ ^ 2) +
      (∑ i : Fin 3, ‖y' i - counterexampleConfigB (τ₁ i)‖ ^ 2) +
      (∑ i : Fin 3, ‖y' i - counterexampleConfigC (τ₂ i)‖ ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hle := Finset.univ.sum_le_sum (fun i _ ↦ hpt_ge i)
    rw [← Finset.mul_sum] at hle; linarith
  have hd0 : dist ν (counterexampleMeasures 0) ^ 2 =
      (3 : ℝ)⁻¹ * ∑ i : Fin 3, ‖y' i - counterexampleConfigA i‖ ^ 2 := by
    simpa [ν, counterexamplePoints, hre] using hσ₀
  have hd1 : dist ν (counterexampleMeasures 1) ^ 2 =
      (3 : ℝ)⁻¹ * ∑ i : Fin 3, ‖y' i - counterexampleConfigB (τ₁ i)‖ ^ 2 := by
    simpa [ν, counterexamplePoints, τ₁, hre] using hσ₁
  have hd2 : dist ν (counterexampleMeasures 2) ^ 2 =
      (3 : ℝ)⁻¹ * ∑ i : Fin 3, ‖y' i - counterexampleConfigC (τ₂ i)‖ ^ 2 := by
    simpa [ν, counterexamplePoints, τ₂, hre] using hσ₂
  rw [weightedQuadraticFrechetEnergy_def, Fin.sum_univ_three]
  change (22 / 9 : ℝ) ≤ (1 / 2 : ℝ) *
    ((1 / 3 : ℝ) * dist ν (counterexampleMeasures 0) ^ 2 +
     (1 / 3 : ℝ) * dist ν (counterexampleMeasures 1) ^ 2 +
     (1 / 3 : ℝ) * dist ν (counterexampleMeasures 2) ^ 2)
  rw [hd0, hd1, hd2]; linarith

/-- **Refutation of Proposition 2**: no uniform 3-atom empirical measure minimizes the weighted
quadratic Wasserstein energy of `counterexampleMeasures` over
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3))`. -/
theorem not_isMinOn_weightedQuadraticFrechetEnergy_counterexample_empirical
    (y : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ¬ IsMinOn (weightedQuadraticFrechetEnergy (fun _ : Fin 3 ↦ (1 / 3 : ℝ))
      counterexampleMeasures) Set.univ
      (MeasureTheory.empiricalMeasureP2 (by decide : 0 < 3) y) := by
  intro hmin
  have hle := isMinOn_iff.1 hmin counterexampleSevenMeasure (Set.mem_univ _)
  have h7 := weightedQuadraticFrechetEnergy_counterexampleSevenMeasure_le
  have h3 := le_weightedQuadraticFrechetEnergy_counterexample_empirical y
  linarith

/-- **Refutation of Proposition 2 (Fréchet barycenter form)**: no uniform 3-atom empirical
measure is a $2$-Fréchet barycenter of the equal-weight ensemble `counterexampleMeasures` in
`TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 3))`. -/
theorem not_isFrechetBarycenter_counterexample_empirical
    (y : Fin 3 → EuclideanSpace ℝ (Fin 3)) :
    ¬ TauCeti.IsFrechetBarycenter 2
      (∑ n : Fin 3, ((1 / 3 : ℝ≥0) • Measure.dirac (counterexampleMeasures n)))
      (MeasureTheory.empiricalMeasureP2 (by decide : 0 < 3) y) := by
  intro hbar
  have hmin := (isMinOn_weightedQuadraticFrechetEnergy_wasserstein_iff_isFrechetBarycenter
    (fun _ : Fin 3 ↦ (1 / 3 : ℝ≥0)) counterexampleMeasures
    (MeasureTheory.empiricalMeasureP2 (by decide : 0 < 3) y)).2 hbar
  exact not_isMinOn_weightedQuadraticFrechetEnergy_counterexample_empirical y hmin

/-- **Refutation of Proposition 2 (Gibbs-weight permutation formula)**: even with positive
inverse temperature (`α = 1 > 0`) and equal empirical risk (`R = 0`), for every choice of
permutations $\sigma_1, \sigma_2, \sigma_3 \in S_3$, the permutation-averaged candidate
$\frac{1}{3}\sum_{j=1}^3 \delta_{\sum_{n=1}^3 \beta(\hat{\mu}_n) \bm{x}_{n, \sigma_n(j)}}$
fails to minimize the Gibbs-weighted Wasserstein barycenter energy `\eqref{eq:barycenter}`. -/
theorem not_isMinOn_gibbs_counterexample_perm_formula
    (σ : Fin 3 → Equiv.Perm (Fin 3)) :
    ¬ IsMinOn (weightedQuadraticFrechetEnergy
      (Finset.univ.softmax fun _ : Fin 3 ↦ -(1 : ℝ) * (0 : ℝ)) counterexampleMeasures)
      Set.univ
      (MeasureTheory.empiricalMeasureP2 (by decide : 0 < 3)
        (fun j : Fin 3 ↦ ∑ n : Fin 3,
          Finset.univ.softmax (fun _ : Fin 3 ↦ -(1 : ℝ) * (0 : ℝ)) n •
            counterexamplePoints n (σ n j))) := by
  have hw_eq : Finset.univ.softmax (fun _ : Fin 3 ↦ -(1 : ℝ) * (0 : ℝ)) =
      fun _ : Fin 3 ↦ (1 / 3 : ℝ) := by
    funext n
    simpa [one_div] using Finset.softmax_const (Finset.univ_nonempty (α := Fin 3))
      (-(1 : ℝ) * (0 : ℝ)) n
  rw [hw_eq]
  exact not_isMinOn_weightedQuadraticFrechetEnergy_counterexample_empirical _

end PropositionTwoCounterexample

end Papers.arxiv_2511_21466
