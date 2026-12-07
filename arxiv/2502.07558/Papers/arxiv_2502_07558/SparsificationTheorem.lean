module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Savostianov, Michael T. Schaub,
   Nicola Guglielmi, Francesco Tudisco, "Efficient Sparsification of Simplicial Complexes via
   Local Densities of States", arXiv:2502.07558 (v2), https://arxiv.org/abs/2502.07558. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07558.Sparsification
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic

import PaperLib.Probability.Concentration.MatrixChernoff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Simplicial Spectral Sparsification Theorem (Section 3, Theorem 3.1)

Formalization of the canonical GER sampling probability space and Theorem 3.1
(`\label{thm:sparsify}`) from Section 3 (`\label{sec:sparse}`) of `arXiv:2502.07558v2`
(Savostianov, Schaub, Guglielmi, Tudisco, *Efficient Sparsification of Simplicial Complexes via
Local Densities of States*) under standard Lean axioms:

1. **Canonical GER marginal and product sampling space**: `gerSamplingProb_nonneg`,
   `gerMarginalMeasure`, `isProbabilityMeasure_gerMarginalMeasure`,
   `gerMarginalMeasure_real_singleton`, `measurePi_coord_real`, and `exists_iid_ger_sample`.
2. **Theorem 3.1 (`\label{thm:sparsify}`, Simplicial Sparsification)**: unconditional proof via
   Matrix Chernoff concentration (`PaperLib.Probability.Concentration.MatrixChernoff`) with
   explicit constant `C = 2` (`simplicial_sparsification`,
   `exists_const_simplicial_sparsification`) for `1 / √m_k < ε ≤ 1` and
   `q ≥ 9 C² (m_k / ε²) log m_k`, together with the intrinsic subcomplex formulation
   `simplicial_sparsification_intrinsic` (Problem 3.1 + lower-order Hodge Laplacian preservation).

## Main declarations

- `Papers.«arxiv-2502.07558».gerMarginalMeasure`,
  `Papers.«arxiv-2502.07558».isProbabilityMeasure_gerMarginalMeasure`,
  `Papers.«arxiv-2502.07558».exists_iid_ger_sample`
- `Papers.«arxiv-2502.07558».simplicial_sparsification`,
  `Papers.«arxiv-2502.07558».exists_const_simplicial_sparsification`,
  `Papers.«arxiv-2502.07558».simplicial_sparsification_intrinsic`

## Source correspondence

- `ex_article.tex`: Section 3 (`\label{sec:sparse}`), Problem 3.1
  (`\label{prob:1}`), Algorithm 1 (`\label{alg:sparse}`), and Theorem 3.1
  (`\label{thm:sparsify}`).

## Formalization notes

- In Theorem 3.1 (`ex_article.tex`, line 267), `ε ≤ 1` is omitted and the sample size is written
  `q ≥ 9 C² m_k log(m_k / ε²)` instead of `q ≥ 9 C² (m_k / ε²) log m_k`; see `README.md`
  (`## Formalization Notes`) and `SparsificationWitnesses.lean`.
-/

public section

noncomputable section

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal MatrixOrder Matrix.Norms.L2Operator

universe u v

namespace Papers.arxiv_2502_07558

attribute [local instance] instFintypeRealizationCell instFiniteFaceSparsifiedComplex

/-! ### 1. Canonical GER Marginal and Product Sampling Space -/

section SamplingSpace

/-- Nonnegativity of `gerSamplingProb K w k σ` for every `(k + 1)`-simplex `σ`. -/
theorem gerSamplingProb_nonneg {ι : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : SimplexWeight K) (k : ℕ) (σ : K.RealizationCell (k + 1)) :
    0 ≤ gerSamplingProb K w k σ := by
  rw [gerSamplingProb_def]
  exact div_nonneg (weightedGER_nonneg K w k σ)
    (Finset.sum_nonneg fun τ _ ↦ weightedGER_nonneg K w k τ)

/-- Canonical probability measure on `K.RealizationCell (k + 1)` with weights
`gerSamplingProb K w k` whenever `weightedUpLaplacian K w k ≠ 0`. -/
def gerMarginalMeasure {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
    [Finite (TauCeti.SetLike.Face K)] (w : SimplexWeight K) (k : ℕ)
    [MeasurableSpace (K.RealizationCell (k + 1))]
    (hne : weightedUpLaplacian K w k ≠ 0) : Measure (K.RealizationCell (k + 1)) :=
  (PMF.ofFintype (fun σ ↦ ENNReal.ofReal (gerSamplingProb K w k σ)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun σ _ ↦ gerSamplingProb_nonneg K w k σ),
      sum_gerSamplingProb_eq_one K k hne, ENNReal.ofReal_one])).toMeasure

/-- `gerMarginalMeasure K w k hne` is a probability measure. -/
theorem isProbabilityMeasure_gerMarginalMeasure {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : SimplexWeight K) (k : ℕ) [MeasurableSpace (K.RealizationCell (k + 1))]
    (hne : weightedUpLaplacian K w k ≠ 0) :
    IsProbabilityMeasure (gerMarginalMeasure K w k hne) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Real probability mass assigned to a singleton `{σ}` by `gerMarginalMeasure`. -/
theorem gerMarginalMeasure_real_singleton {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : SimplexWeight K) (k : ℕ) [MeasurableSpace (K.RealizationCell (k + 1))]
    [MeasurableSingletonClass (K.RealizationCell (k + 1))]
    (hne : weightedUpLaplacian K w k ≠ 0) (σ : K.RealizationCell (k + 1)) :
    (gerMarginalMeasure K w k hne).real {σ} = gerSamplingProb K w k σ := by
  rw [Measure.real, gerMarginalMeasure,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ)]
  exact ENNReal.toReal_ofReal (gerSamplingProb_nonneg K w k σ)

/-- Coordinate marginal probability of a product probability measure `Measure.pi`. -/
theorem measurePi_coord_real {α : Type*} [MeasurableSpace α]
    {μ0 : Measure α} [IsProbabilityMeasure μ0] (q : ℕ) (j : Fin q) (a : α) :
    (Measure.pi fun _ : Fin q ↦ μ0).real {ω : Fin q → α | ω j = a} = μ0.real {a} := by
  have hset : {ω : Fin q → α | ω j = a} =
      Set.univ.pi fun i : Fin q ↦ if i = j then ({a} : Set α) else Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    exact ⟨fun h i ↦ by
        by_cases hi : i = j
        · simp [hi, h]
        · simp [hi],
      fun h ↦ by simpa using h j⟩
  rw [Measure.real, hset, Measure.pi_pi, Finset.prod_eq_single j]
  · simp [Measure.real]
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Canonical finite product probability space realizing `q` i.i.d. draws from
`gerSamplingProb K w k` whenever `weightedUpLaplacian K w k ≠ 0`. -/
theorem exists_iid_ger_sample {ι : Type u} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    (w : SimplexWeight K) (k : ℕ)
    [MeasurableSpace (K.RealizationCell (k + 1))]
    [MeasurableSingletonClass (K.RealizationCell (k + 1))]
    (hne : weightedUpLaplacian K w k ≠ 0) (q : ℕ) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (S : Fin q → Ω → K.RealizationCell (k + 1)),
      IsProbabilityMeasure P ∧ iIndepFun S P ∧ (∀ j, Measurable (S j)) ∧
        ∀ j σ, P.real {ω | S j ω = σ} = gerSamplingProb K w k σ := by
  have : IsProbabilityMeasure (gerMarginalMeasure K w k hne) :=
    isProbabilityMeasure_gerMarginalMeasure K w k hne
  refine ⟨Fin q → K.RealizationCell (k + 1), inferInstance,
    Measure.pi fun _ : Fin q ↦ gerMarginalMeasure K w k hne, fun j ω ↦ ω j,
    Measure.pi.instIsProbabilityMeasure _,
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable,
    fun j ↦ measurable_pi_apply j, fun j σ ↦ ?_⟩
  rw [measurePi_coord_real, gerMarginalMeasure_real_singleton]

end SamplingSpace

/-! ### 2. Theorem 3.1 (Simplicial Sparsification) and Intrinsic Formulation -/

section SimplicialSparsification

private lemma measurable_of_finite_singleton {α β : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] (f : α → β) : Measurable f :=
  fun s _ ↦ (Set.toFinite (f ⁻¹' s)).measurableSet

private lemma integral_comp_finite {α Ω E : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {Y : Ω → α}
    (hY : Measurable Y) (f : α → E) :
    ∫ ω, f (Y ω) ∂P = ∑ a : α, P.real {ω | Y ω = a} • f a := by
  classical
  have hmeas : ∀ a : α, MeasurableSet {ω | Y ω = a} := fun a ↦ hY (measurableSet_singleton a)
  have hrew : (fun ω ↦ f (Y ω)) =
      fun ω ↦ ∑ a : α, Set.indicator {ω | Y ω = a} (fun _ ↦ f a) ω := by
    funext ω
    simp only [Set.indicator, Set.mem_ofPred_eq, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hrew, MeasureTheory.integral_finsetSum Finset.univ
    fun a _ ↦ (integrable_const (f a)).indicator (hmeas a)]
  exact Finset.sum_congr rfl fun a _ ↦ MeasureTheory.integral_indicator_const _ (hmeas a)

private lemma sq_div_four_le_chernoffUpperRate {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t ^ 2 / 4 ≤ Matrix.chernoffUpperRate t := by
  have hadd : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := fun x ↦ by
    simpa using (hasDerivAt_id x).const_add 1
  let g1 : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x / 2
  have hg1_d : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt g1 (1 / (1 + x) - 1 / 2) x :=
    fun x hx ↦ ((hadd x).log (by rw [interior_Icc] at hx; linarith [hx.1])).sub
      ((hasDerivAt_id x).div_const 2)
  have hg1_mono : MonotoneOn g1 (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      ((Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
        fun x hx ↦ ne_of_gt (show (0 : ℝ) < 1 + x by linarith [hx.1])).sub
        (continuousOn_id.div_const 2))
      (fun x hx ↦ (hg1_d x hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hg1_d x hx).deriv, sub_nonneg, one_div, one_div]; rw [interior_Icc] at hx
        exact inv_anti₀ (by linarith [hx.1]) (by linarith [hx.2])
  let g2 : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x - x ^ 2 / 4
  have hg2_d : ∀ x ∈ interior (Set.Icc (0 : ℝ) 1), HasDerivAt g2 (g1 x) x := fun x hx ↦ by
    rw [interior_Icc] at hx; have h1 : 0 < 1 + x := by linarith [hx.1]
    have hraw := (((hadd x).mul ((hadd x).log h1.ne')).sub (hasDerivAt_id x)).sub
      ((hasDerivAt_pow 2 x).div_const 4)
    have hval : 1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x)) - 1 - 2 * x ^ (2 - 1) / 4 =
        g1 x := by simp only [g1]; field_simp [h1.ne']; ring
    exact hval ▸ hraw
  have hg2_mono : MonotoneOn g2 (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      ((((continuousOn_const.add continuousOn_id).mul
        (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
          fun x hx ↦ ne_of_gt (show (0 : ℝ) < 1 + x by linarith [hx.1]))).sub
        continuousOn_id).sub ((continuousOn_id.pow 2).div_const 4))
      (fun x hx ↦ (hg2_d x hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [(hg2_d x hx).deriv]; rw [interior_Icc] at hx
        have hge := hg1_mono (by simp : (0 : ℝ) ∈ Set.Icc 0 1) ⟨hx.1.le, hx.2.le⟩ hx.1.le
        simpa [g1] using hge
  have hge := hg2_mono (by simp : (0 : ℝ) ∈ Set.Icc 0 1) ⟨ht0, ht1⟩ ht0
  simp only [g2, add_zero, Real.log_one, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hge
  rw [Matrix.chernoffUpperRate_def]; linarith

private lemma rank_pos_of_ne_zero {n : Type*} [Fintype n] {L : Matrix n n ℝ}
    (hL : L ≠ 0) : 0 < L.rank := by
  classical
  rw [Nat.pos_iff_ne_zero]; intro hr0; apply hL; apply Matrix.toEuclideanLin.injective
  rw [map_zero, ← LinearMap.range_eq_bot, ← Submodule.finrank_eq_zero,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin]; exact hr0

private lemma rank_diagonal_eq_card_ne_zero {n : Type*} [Fintype n] [DecidableEq n]
    (lam : n → ℝ) :
    (Matrix.diagonal lam).rank = (Finset.univ.filter fun i : n ↦ lam i ≠ 0).card := by
  let e : ({i : n // lam i ≠ 0} → ℝ) ≃ₗ[ℝ] LinearMap.range (Matrix.diagonal lam).toLin' :=
    { toFun := fun v ↦
        ⟨fun i ↦ if h : lam i ≠ 0 then v ⟨i, h⟩ else 0,
         ⟨fun i ↦ if h : lam i ≠ 0 then (lam i)⁻¹ * v ⟨i, h⟩ else 0, by
            ext i; simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
            by_cases h : lam i = 0 <;> simp [h]⟩⟩
      invFun := fun y i ↦ y.1 i.1
      left_inv := fun v ↦ by funext ⟨i, hi⟩; simp [hi]
      right_inv := fun ⟨y, x, hx⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : lam i = 0
        · simp [hi, ← hx, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
        · simp [hi]
      map_add' := fun u v ↦ Subtype.ext <| funext fun i ↦ by by_cases h : lam i = 0 <;> simp [h]
      map_smul' := fun c u ↦ Subtype.ext <| funext fun i ↦ by
        by_cases h : lam i = 0 <;> simp [h] }
  change Module.finrank ℝ (LinearMap.range (Matrix.diagonal lam).toLin') = _
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_subtype]

private lemma eq_zero_of_mul_transpose_eq_zero {m n : Type*} [Fintype n]
    {D : Matrix m n ℝ} (h : D * Dᵀ = 0) : D = 0 := by
  ext i j
  have hdiag : (D * Dᵀ) i i = 0 := by rw [h]; rfl
  rw [Matrix.mul_apply] at hdiag; simp only [Matrix.transpose_apply] at hdiag
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ mul_self_nonneg (D i k))).mp hdiag j (Finset.mem_univ j))

private lemma dotProduct_vecMulVec_mulVec {n : Type*} [Fintype n] (u x : n → ℝ) :
    x ⬝ᵥ Matrix.vecMulVec u u *ᵥ x = (x ⬝ᵥ u) * (x ⬝ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma posSemidef_vecMulVec_self {n : Type*} [Finite n] (u : n → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  have := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
  · rw [star_trivial, dotProduct_vecMulVec_mulVec]; exact mul_self_nonneg _

private lemma l2_opNorm_le_trace_of_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℝ} (hA : A.PosSemidef) : ‖A‖ ≤ A.trace := by
  by_cases hd : Nonempty d
  · rw [← hA.lambdaMax_eq_norm]
    obtain ⟨i₀, hi₀⟩ := hA.isHermitian.exists_eigenvalues_eq_lambdaMax
    rw [← hi₀, hA.isHermitian.trace_eq_sum_eigenvalues]
    exact Finset.single_le_sum (fun i _ ↦ hA.eigenvalues_nonneg i) (Finset.mem_univ i₀)
  · have : IsEmpty d := not_nonempty_iff.mp hd; simp [Subsingleton.elim A 0]

private lemma exists_psd_whitening {n : Type*} [Fintype n]
    {L : Matrix n n ℝ} (hL_psd : L.PosSemidef) :
    ∃ (r : ℕ) (Ψ : Matrix (Fin r) n ℝ) (Φ : Matrix n (Fin r) ℝ),
      r = L.rank ∧ Ψ * Φ = 1 ∧ Φ * Φᵀ = L ∧ Ψ * L * Ψᵀ = 1 ∧
        (Φ * Ψ)ᵀ = Φ * Ψ ∧ Ψᵀ * Ψ = L.pinv := by
  classical
  have hH := hL_psd.isHermitian
  let U : Matrix n n ℝ := ↑hH.eigenvectorUnitary
  let lam : n → ℝ := hH.eigenvalues
  have hUTU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hspec : L = U * Matrix.diagonal lam * Uᵀ := by
    simpa only [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp]
      using hH.spectral_theorem
  have hcard_pos : (Finset.univ.filter fun i : n ↦ 0 < lam i).card = L.rank := by
    have hback : Matrix.diagonal lam = Uᵀ * L * U := by
      rw [hspec]
      calc Matrix.diagonal lam
          = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by
            rw [hUTU, Matrix.one_mul, Matrix.mul_one]
        _ = Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U := by simp only [Matrix.mul_assoc]
    have hrank_eq : L.rank = (Matrix.diagonal lam).rank := le_antisymm
      (hspec ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
      (hback ▸ (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    rw [hrank_eq, rank_diagonal_eq_card_ne_zero lam]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (hL_psd.eigenvalues_nonneg i) (Ne.symm hne)⟩
  set r := L.rank
  have hr : r = L.rank := rfl
  let ePos : Fin r ≃ {i : n // 0 < lam i} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype, hcard_pos])).symm
  let emb : Fin r → n := fun a ↦ (ePos a).1
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ ePos.injective (Subtype.ext h)
  have hemb_pos : ∀ a : Fin r, 0 < lam (emb a) := fun a ↦ (ePos a).2
  let Ψ : Matrix (Fin r) n ℝ := Matrix.of fun a τ ↦ (Real.sqrt (lam (emb a)))⁻¹ * U τ (emb a)
  let Φ : Matrix n (Fin r) ℝ := Matrix.of fun τ a ↦ Real.sqrt (lam (emb a)) * U τ (emb a)
  have hΨΦ : Ψ * Φ = 1 := by
    ext a b; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ τ : n, Ψ a τ * Φ τ b =
        (Real.sqrt (lam (emb a)))⁻¹ * Real.sqrt (lam (emb b)) * (Uᵀ * U) (emb a) (emb b) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ _ ↦ by
        simp only [Ψ, Φ, Matrix.of_apply, Matrix.transpose_apply]; ring
    rw [hsum, hUTU, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hemb_pos a)).ne']
    · have hne : emb a ≠ emb b := fun h ↦ hab (hemb_inj h)
      simp [hab, hne]
  have hΦΦT : Φ * Φᵀ = L := by
    ext τ₁ τ₂; rw [hspec, Matrix.mul_apply]
    simp only [Φ, Matrix.of_apply, Matrix.transpose_apply, Matrix.mul_apply,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsq : ∀ a : Fin r,
        Real.sqrt (lam (emb a)) * U τ₁ (emb a) * (Real.sqrt (lam (emb a)) * U τ₂ (emb a)) =
        U τ₁ (emb a) * lam (emb a) * U τ₂ (emb a) := fun a ↦ by
      calc _ = (Real.sqrt (lam (emb a)) * Real.sqrt (lam (emb a))) *
              (U τ₁ (emb a) * U τ₂ (emb a)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt (hemb_pos a).le]; ring
    simp_rw [hsq]
    rw [← Finset.sum_image (f := fun i ↦ U τ₁ i * lam i * U τ₂ i) (fun _ _ _ _ h ↦ hemb_inj h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hnot ↦ ?_
    have h0 : lam i = 0 := by
      by_contra hne
      have hpos := lt_of_le_of_ne (hL_psd.eigenvalues_nonneg i) (Ne.symm hne)
      exact hnot (Finset.mem_image.mpr ⟨ePos.symm ⟨i, hpos⟩, Finset.mem_univ _, by simp [emb]⟩)
    simp [h0]
  have hΨLΨT : Ψ * L * Ψᵀ = 1 := by
    rw [← hΦΦT, show Ψ * (Φ * Φᵀ) * Ψᵀ = (Ψ * Φ) * (Ψ * Φ)ᵀ by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc],
      hΨΦ, Matrix.transpose_one, Matrix.mul_one]
  have hΦΨ_symm : (Φ * Ψ)ᵀ = Φ * Ψ := by
    ext τ₁ τ₂; rw [Matrix.transpose_apply, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Φ, Ψ, Matrix.of_apply]
    field_simp [(Real.sqrt_pos.mpr (hemb_pos a)).ne']
  have hΨTΨ : Ψᵀ * Ψ = L.pinv := by
    have hΦTΨT : Φᵀ * Ψᵀ = 1 := by rw [← Matrix.transpose_mul, hΨΦ, Matrix.transpose_one]
    have hL_mp : L * (Ψᵀ * Ψ) = Φ * Ψ := by
      rw [← hΦΦT, show Φ * Φᵀ * (Ψᵀ * Ψ) = Φ * (Φᵀ * Ψᵀ) * Ψ by simp only [Matrix.mul_assoc],
        hΦTΨT, Matrix.mul_one]
    have hmp_L : (Ψᵀ * Ψ) * L = Φ * Ψ := by
      rw [← hΦΦT, Matrix.mul_assoc Ψᵀ Ψ (Φ * Φᵀ), ← Matrix.mul_assoc Ψ Φ Φᵀ,
        hΨΦ, Matrix.one_mul, ← Matrix.transpose_mul, hΦΨ_symm]
    refine Matrix.eq_pinv_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [hL_mp, ← hΦΦT, Matrix.mul_assoc, ← Matrix.mul_assoc Ψ, hΨΦ, Matrix.one_mul]
    · rw [hmp_L, ← hΦΨ_symm, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Φᵀ,
        hΦTΨT, Matrix.one_mul]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hL_mp, hΦΨ_symm]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hmp_L, hΦΨ_symm]
  exact ⟨r, Ψ, Φ, hr, hΨΦ, hΦΦT, hΨLΨT, hΦΨ_symm, hΨTΨ⟩

/-- **Theorem 3.1 (`\label{thm:sparsify}`, Simplicial Sparsification, `C = 2`)**:
for any finite weighted simplicial complex `K` with positive weights `w`, degree `k`, accuracy
`1 / √m_k < ε ≤ 1`, and `q ≥ 9 * 2² * (m_k / ε²) * log m_k` i.i.d. draws from `gerSamplingProb`,
the sampled up-Laplacian is spectrally `ε`-close to `weightedUpLaplacian K w k` with probability
at least `1 / 2`. -/
theorem simplicial_sparsification {ι Ω : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [MeasurableSpace (K.RealizationCell (k + 1))]
    [MeasurableSingletonClass (K.RealizationCell (k + 1))]
    {ε : ℝ} (hε_lo : 1 / Real.sqrt (K.faceCount k : ℝ) < ε) (hε_hi : ε ≤ 1)
    {q : ℕ}
    (hq : 9 * (2 : ℝ) ^ 2 * ((K.faceCount k : ℝ) / ε ^ 2) *
      Real.log (K.faceCount k : ℝ) ≤ (q : ℝ))
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin q → Ω → K.RealizationCell (k + 1)}
    (hS_ind : iIndepFun S P) (hS_meas : ∀ j, Measurable (S j))
    (hS_dist : weightedUpLaplacian K w k ≠ 0 →
      ∀ j σ, P.real {ω | S j ω = σ} = gerSamplingProb K w k σ) :
    (1 / 2 : ℝ) ≤
      P.real {ω | IsSpectrallyClose ε
        (sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω))
        (weightedUpLaplacian K w k)} := by
  by_cases hL0 : weightedUpLaplacian K w k = 0
  · have hB0 : weightedBoundaryMatrix K w k = 0 :=
      eq_zero_of_mul_transpose_eq_zero (by rwa [← weightedUpLaplacian_def])
    have hv0 : ((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k) = 0 := by
      have hinv : weightDiagMatrix K w (k + 1) * (weightDiagMatrix K w (k + 1))⁻¹ = 1 := by
        rw [weightDiagMatrix_inv K hw (k + 1), weightDiagMatrix_def, Matrix.diagonal_mul_diagonal]
        convert Matrix.diagonal_one with σ
        exact mul_inv_cancel₀
          (Real.sqrt_pos.mpr (K.isPositiveSimplicialWeight_iff.mp hw _ σ)).ne'
      rw [← Matrix.mul_one ((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k), ← hinv,
        ← Matrix.mul_assoc, ← weightedBoundaryMatrix_def, hB0, Matrix.zero_mul]
    have hset : {ω : Ω | IsSpectrallyClose ε
        (sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω))
        (weightedUpLaplacian K w k)} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hL0]
      have hs0 : sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω) = 0 := by
        ext τ₁ τ₂
        simp [sampledUpLaplacian_def, hv0, Matrix.sum_apply, Matrix.smul_apply,
          Matrix.vecMulVec_apply]
      rw [hs0, isSpectrallyClose_iff, Matrix.le_iff, Matrix.le_iff]; simp [PosSemidef.zero]
    rw [hset, probReal_univ]; norm_num
  · have hdist := hS_dist hL0
    set L := weightedUpLaplacian K w k
    set B := weightedBoundaryMatrix K w k
    set m : ℕ := K.faceCount k
    obtain ⟨r, Ψ, Φ, hr_eq, hΨΦ, hΦΦT, hΨLΨT, _, hΨTΨ⟩ :=
      exists_psd_whitening (posSemidef_weightedUpLaplacian K w k)
    have hr_pos : 0 < r := hr_eq ▸ rank_pos_of_ne_zero hL0
    have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
    have hr_le_m : r ≤ m := by
      dsimp only [m]
      rw [hr_eq, ← card_realizationCell_eq_faceCount K k]
      exact (Submodule.finrank_le _).trans (Module.finrank_pi ℝ).le
    have hm_ge_two : 2 ≤ m := by
      by_contra hlt; push Not at hlt; have hm1 : m = 1 := by omega
      have hε1 : 1 / Real.sqrt (1 : ℝ) < ε := by simpa only [hm1, Nat.cast_one] using hε_lo
      simp only [Real.sqrt_one, div_one] at hε1; linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hε_pos : 0 < ε := lt_of_le_of_lt (by positivity) hε_lo
    have hlog_pos : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
    have hq_pos : 0 < q := by
      have : (0 : ℝ) < (q : ℝ) := lt_of_lt_of_le (by positivity) hq
      exact_mod_cast this
    have hrR_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
    have hPB : (Φ * Ψ) * B = B := by
      have h1 : (1 - Φ * Ψ) * L = 0 := by
        dsimp only [L]
        rw [Matrix.sub_mul, Matrix.one_mul, ← hΦΦT, Matrix.mul_assoc Φ Ψ (Φ * Φᵀ),
          ← Matrix.mul_assoc Ψ Φ Φᵀ, hΨΦ, Matrix.one_mul, sub_self]
      have hD0 : ((1 - Φ * Ψ) * B) * ((1 - Φ * Ψ) * B)ᵀ = 0 := by
        calc ((1 - Φ * Ψ) * B) * ((1 - Φ * Ψ) * B)ᵀ
            = (1 - Φ * Ψ) * (B * Bᵀ) * (1 - Φ * Ψ)ᵀ := by
              simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = ((1 - Φ * Ψ) * L) * (1 - Φ * Ψ)ᵀ := by
              rw [show B * Bᵀ = L from (weightedUpLaplacian_def K w k).symm]
          _ = 0 := by rw [h1, Matrix.zero_mul]
      have h0 := eq_zero_of_mul_transpose_eq_zero hD0
      rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero] at h0; exact h0.symm
    let z : K.RealizationCell (k + 1) → Fin r → ℝ := fun σ ↦ Ψ *ᵥ (Bᵀ σ)
    have hz_dot : ∀ σ, z σ ⬝ᵥ z σ = weightedGER K w k σ := fun σ ↦ by
      rw [weightedGER_def, ← hΨTΨ]
      calc (Ψ *ᵥ (Bᵀ σ)) ⬝ᵥ (Ψ *ᵥ (Bᵀ σ))
          = (Bᵀ σ) ⬝ᵥ ((Ψᵀ * Ψ) *ᵥ (Bᵀ σ)) := by
            rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
              dotProduct_comm, Matrix.mulVec_mulVec]
        _ = (Bᵀ * (Ψᵀ * Ψ) * B) σ σ := by
            simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
              Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by ring
    let Mdraw : K.RealizationCell (k + 1) → Matrix (Fin r) (Fin r) ℝ :=
      fun σ ↦ (gerSamplingProb K w k σ)⁻¹ • Matrix.vecMulVec (z σ) (z σ)
    have hMdraw_psd : ∀ σ, (Mdraw σ).PosSemidef := fun σ ↦
      (posSemidef_vecMulVec_self (z σ)).smul (inv_nonneg.mpr (gerSamplingProb_nonneg K w k σ))
    have hMdraw_norm : ∀ σ, ‖Mdraw σ‖ ≤ (r : ℝ) := fun σ ↦ by
      refine (l2_opNorm_le_trace_of_posSemidef (hMdraw_psd σ)).trans ?_
      have htr : (Mdraw σ).trace = (gerSamplingProb K w k σ)⁻¹ * weightedGER K w k σ := by
        rw [show (Mdraw σ).trace = (gerSamplingProb K w k σ)⁻¹ *
          (Matrix.vecMulVec (z σ) (z σ)).trace from Matrix.trace_smul _ _, ← hz_dot σ]; rfl
      rw [htr, gerSamplingProb_def, sum_weightedGER_eq_rank, ← hr_eq]
      by_cases hger : weightedGER K w k σ = 0
      · simp [hger, hrR_pos.le]
      · rw [inv_div, div_mul_cancel₀ _ hger]
    let X : Fin q → Ω → Matrix (Fin r) (Fin r) ℝ := fun j ω ↦ Mdraw (S j ω)
    have hMdraw_meas : Measurable Mdraw := measurable_of_finite_singleton Mdraw
    have hX_ind : iIndepFun X P := hS_ind.comp (fun _ ↦ Mdraw) (fun _ ↦ hMdraw_meas)
    have hX_meas : ∀ j, AEMeasurable (X j) P :=
      fun j ↦ (hMdraw_meas.comp (hS_meas j)).aemeasurable
    have hX_psd : ∀ j, ∀ᵐ ω ∂P, (X j ω).PosSemidef :=
      fun j ↦ Filter.Eventually.of_forall fun ω ↦ hMdraw_psd (S j ω)
    have hX_bdd : ∀ j, ∀ᵐ ω ∂P, ‖X j ω‖ ≤ (r : ℝ) :=
      fun j ↦ Filter.Eventually.of_forall fun ω ↦ hMdraw_norm (S j ω)
    have hX_mean : ∀ j, ∫ ω, X j ω ∂P = 1 := fun j ↦ by
      rw [integral_comp_finite (hS_meas j) Mdraw]; simp_rw [hdist j]
      have hterm : ∀ σ,
          gerSamplingProb K w k σ • Mdraw σ = Matrix.vecMulVec (z σ) (z σ) := fun σ ↦ by
        simp only [Mdraw, smul_smul]
        by_cases hp0 : gerSamplingProb K w k σ = 0
        · have hger0 : weightedGER K w k σ = 0 := by
            rw [gerSamplingProb_def, sum_weightedGER_eq_rank, ← hr_eq, div_eq_zero_iff] at hp0
            exact hp0.resolve_right hrR_pos.ne'
          have hz0 : z σ = 0 := funext fun a ↦ mul_self_eq_zero.mp <|
            (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ mul_self_nonneg (z σ b)).mp
              (show z σ ⬝ᵥ z σ = 0 from (hz_dot σ).trans hger0) a (Finset.mem_univ a)
          simp [hp0, hz0]
        · rw [mul_inv_cancel₀ hp0, one_smul]
      simp_rw [hterm]; rw [← hΨLΨT]; ext a b
      simp only [weightedUpLaplacian_def, Matrix.sum_apply, Matrix.vecMulVec_apply, z,
        Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have havg_eq : ∀ ω : Ω,
        Φ * ((q : ℝ)⁻¹ • ∑ j : Fin q, X j ω) * Φᵀ =
          sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω) := fun ω ↦ by
      rw [sampledUpLaplacian_eq_sum_draws, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
        Matrix.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [X, Mdraw]; set σ := S j ω
      have hΦz : Φ *ᵥ (z σ) = Bᵀ σ := funext fun τ ↦ by
        change (Φ *ᵥ (Ψ *ᵥ (Bᵀ σ))) τ = B τ σ; rw [Matrix.mulVec_mulVec]
        simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          using congrFun (congrFun hPB τ) σ
      have hvec : Φ * Matrix.vecMulVec (z σ) (z σ) * Φᵀ = Matrix.vecMulVec (Bᵀ σ) (Bᵀ σ) := by
        ext τ₁ τ₂; rw [← hΦz]
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply,
          Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      have hBv : Matrix.vecMulVec (Bᵀ σ) (Bᵀ σ) =
          w (k + 1) σ • Matrix.vecMulVec
            (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ)
            (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k)ᵀ σ) := by
        ext τ₁ τ₂
        have hcol : ∀ τ, B τ σ = ((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k) τ σ *
            Real.sqrt (w (k + 1) σ) := fun τ ↦ by
          simp only [show B = weightedBoundaryMatrix K w k from rfl, weightedBoundaryMatrix_def,
            weightDiagMatrix_def, Matrix.mul_diagonal]
        simp only [Matrix.vecMulVec_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
          hcol]
        calc _ = (Real.sqrt (w (k + 1) σ) * Real.sqrt (w (k + 1) σ)) *
                (((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k) τ₁ σ *
                  ((weightDiagMatrix K w k)⁻¹ * boundaryMatrix K k) τ₂ σ) := by ring
          _ = _ := by
              rw [Real.mul_self_sqrt (K.isPositiveSimplicialWeight_iff.mp hw (k + 1) σ).le]
      rw [Matrix.mul_smul, Matrix.smul_mul, hvec, hBv, smul_smul, smul_smul]
      congr 1; rw [div_eq_mul_inv, mul_inv]; ring
    have hlift : ∀ ω : Ω,
        ((1 - ε) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ (q : ℝ)⁻¹ • ∑ j : Fin q, X j ω ∧
          (q : ℝ)⁻¹ • ∑ j : Fin q, X j ω ≤ (1 + ε) • (1 : Matrix (Fin r) (Fin r) ℝ)) →
        IsSpectrallyClose ε
          (sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω)) L :=
      fun ω ⟨h1, h2⟩ ↦ by
        have hclose : IsSpectrallyClose ε ((q : ℝ)⁻¹ • ∑ j : Fin q, X j ω) 1 :=
          (isSpectrallyClose_iff _ _ _).mpr ⟨h1, h2⟩
        have hconj := isSpectrallyClose_conj hclose Φ
        rwa [havg_eq ω, Matrix.mul_one, hΦΦT] at hconj
    have hexp_bound :
        2 * (r : ℝ) * Real.exp (-(q : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ)) ≤ 1 / 2 := by
      have hrm : (r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hr_le_m
      have hq_rate : 9 * (m : ℝ) * Real.log (m : ℝ) ≤ (q : ℝ) * Matrix.chernoffUpperRate ε := by
        have hq_mul : 9 * (m : ℝ) * Real.log (m : ℝ) ≤ (q : ℝ) * (ε ^ 2 / 4) := by
          rw [show 9 * (m : ℝ) * Real.log (m : ℝ) =
              (9 * (2 : ℝ) ^ 2 * ((m : ℝ) / ε ^ 2) * Real.log (m : ℝ)) * (ε ^ 2 / 4) by
            field_simp [hε_pos.ne']; ring]
          exact mul_le_mul_of_nonneg_right hq (by positivity)
        exact hq_mul.trans (mul_le_mul_of_nonneg_left
          (sq_div_four_le_chernoffUpperRate hε_pos.le hε_hi) (Nat.cast_nonneg q))
      have hnum : 9 * Real.log (m : ℝ) ≤ (q : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ) := by
        rw [le_div_iff₀ hrR_pos]
        calc 9 * Real.log (m : ℝ) * (r : ℝ) ≤ 9 * Real.log (m : ℝ) * (m : ℝ) := by gcongr
          _ = 9 * (m : ℝ) * Real.log (m : ℝ) := by ring
          _ ≤ (q : ℝ) * Matrix.chernoffUpperRate ε := hq_rate
      have hexp_le : Real.exp (-(q : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ)) ≤
          ((m : ℝ) ^ (9 : ℕ))⁻¹ := by
        calc Real.exp (-(q : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ))
            ≤ Real.exp (-((9 : ℕ) * Real.log (m : ℝ))) :=
              Real.exp_le_exp.mpr (by rw [neg_mul, neg_div]; norm_num; linarith)
          _ = ((m : ℝ) ^ (9 : ℕ))⁻¹ := by
              rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hm_pos]
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge_two
      have hm8 : (256 : ℝ) ≤ (m : ℝ) ^ (8 : ℕ) :=
        (by norm_num : (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ)).trans_le
          (pow_le_pow_left₀ (by norm_num) hm2 8)
      calc 2 * (r : ℝ) * Real.exp (-(q : ℝ) * Matrix.chernoffUpperRate ε / (r : ℝ))
          ≤ 2 * (m : ℝ) * ((m : ℝ) ^ (9 : ℕ))⁻¹ := by gcongr
        _ = 2 / (m : ℝ) ^ (8 : ℕ) := by field_simp [hm_pos.ne']
        _ ≤ 2 / 256 := by gcongr
        _ ≤ 1 / 2 := by norm_num
    rcases lt_or_eq_of_le hε_hi with hε_lt | rfl
    · have hch := Matrix.matrix_chernoff_loewner_avg hq_pos hX_ind hX_meas hX_psd hrR_pos hX_bdd
        hX_mean hε_pos hε_lt
      simp only [Fintype.card_fin] at hch
      have hsub : {ω | (1 - ε) • (1 : Matrix (Fin r) (Fin r) ℝ) ≤ (q : ℝ)⁻¹ • ∑ i, X i ω ∧
          (q : ℝ)⁻¹ • ∑ i, X i ω ≤ (1 + ε) • (1 : Matrix (Fin r) (Fin r) ℝ)} ⊆
          {ω | IsSpectrallyClose ε
            (sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω)) L} :=
        fun ω hω ↦ hlift ω hω
      have hmono := measureReal_mono (μ := P) hsub (measure_ne_top P _)
      linarith
    · have hlam_max :
          (∑ j ∈ (Finset.univ : Finset (Fin q)), ∫ ω, X j ω ∂P).lambdaMax ≤ (q : ℝ) := by
        rw [show ∑ j ∈ (Finset.univ : Finset (Fin q)), ∫ ω, X j ω ∂P =
            (q : ℝ) • (1 : Matrix (Fin r) (Fin r) ℝ) by simp [hX_mean, Nat.cast_smul_eq_nsmul],
          Matrix.isSymm_one.lambdaMax_smul (Nat.cast_nonneg q), Matrix.lambdaMax_one, mul_one]
      have hup := Matrix.matrix_chernoff_lambdaMax_ge hX_ind hX_meas (s := Finset.univ)
        (fun j _ ↦ hX_psd j) hrR_pos (fun j _ ↦ hX_bdd j) hlam_max (by norm_num : (0 : ℝ) ≤ 1)
      simp only [Fintype.card_fin] at hup
      let G : Set Ω := {ω | IsSpectrallyClose 1
        (sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω)) L}
      let B_up : Set Ω := {ω | (1 + (1 : ℝ)) * (q : ℝ) ≤ (∑ j : Fin q, X j ω).lambdaMax}
      have hup_le : P.real B_up ≤ 1 / 2 := by
        rw [show -((q : ℝ) / (r : ℝ)) * Matrix.chernoffUpperRate 1 =
            -(q : ℝ) * Matrix.chernoffUpperRate 1 / (r : ℝ) by ring] at hup
        have hnn : 0 ≤ (r : ℝ) * Real.exp (-(q : ℝ) * Matrix.chernoffUpperRate 1 / (r : ℝ)) := by
          positivity
        change P.real {ω | (1 + (1 : ℝ)) * (q : ℝ) ≤ (∑ j : Fin q, X j ω).lambdaMax} ≤ 1 / 2
        linarith
      have huniv : (Set.univ : Set Ω) ⊆ G ∪ B_up := fun ω _ ↦ by
        have hSpsd : (∑ j : Fin q, X j ω).PosSemidef := by
          have haux : ∀ s : Finset (Fin q), (∑ j ∈ s, X j ω).PosSemidef := fun s ↦ by
            induction s using Finset.induction with
            | empty => simpa using Matrix.PosSemidef.zero
            | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hMdraw_psd (S a ω)).add ih
          exact haux Finset.univ
        have hqinv : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg q)
        have hApsd := hSpsd.smul hqinv
        by_cases hle : ((q : ℝ)⁻¹ • ∑ j : Fin q, X j ω) ≤
            (1 + (1 : ℝ)) • (1 : Matrix (Fin r) (Fin r) ℝ)
        · exact Or.inl (hlift ω
            ⟨by rw [sub_self, zero_smul, Matrix.le_iff, sub_zero]; exact hApsd, hle⟩)
        · right
          rw [← (Matrix.isHermitian_iff_isSymm.mp hApsd.isHermitian).lambdaMax_le_iff_le_smul_one,
            (Matrix.isHermitian_iff_isSymm.mp hSpsd.isHermitian).lambdaMax_smul hqinv,
            not_le] at hle
          have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
          have hmul := (mul_lt_mul_of_pos_left hle hqR).le
          rwa [← mul_assoc, mul_inv_cancel₀ hqR.ne', one_mul, mul_comm] at hmul
      have h1 : (1 : ℝ) ≤ P.real G + P.real B_up :=
        (probReal_univ (μ := P)).symm.trans_le
          ((measureReal_mono huniv).trans (measureReal_union_le G B_up))
      change (1 / 2 : ℝ) ≤ P.real G; linarith

/-- Existential-constant form of **Theorem 3.1 (`\label{thm:sparsify}`)**: there exists an
absolute constant `C > 0` (`C = 2`) such that `q ≥ 9 C² (m_k / ε²) log m_k` i.i.d. GER draws
yield an `ε`-spectral sparsifier with probability at least `1 / 2` for all `1 / √m_k < ε ≤ 1`. -/
theorem exists_const_simplicial_sparsification :
    ∃ C : ℝ, 0 < C ∧
      ∀ {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)
        [Finite (TauCeti.SetLike.Face K)] {w : SimplexWeight K}
        (_hw : K.IsPositiveSimplicialWeight w)
        (k : ℕ) [MeasurableSpace (K.RealizationCell (k + 1))]
        [MeasurableSingletonClass (K.RealizationCell (k + 1))]
        {ε : ℝ} (_hε_lo : 1 / Real.sqrt (K.faceCount k : ℝ) < ε) (_hε_hi : ε ≤ 1)
        {q : ℕ}
        (_hq : 9 * C ^ 2 * ((K.faceCount k : ℝ) / ε ^ 2) *
          Real.log (K.faceCount k : ℝ) ≤ (q : ℝ))
        {Ω : Type v} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {S : Fin q → Ω → K.RealizationCell (k + 1)}
        (_hS_ind : iIndepFun S P) (_hS_meas : ∀ j, Measurable (S j))
        (_hS_dist : weightedUpLaplacian K w k ≠ 0 →
          ∀ j σ, P.real {ω | S j ω = σ} = gerSamplingProb K w k σ),
        (1 / 2 : ℝ) ≤
          P.real {ω | IsSpectrallyClose ε
            (sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω))
            (weightedUpLaplacian K w k)} := by
  refine ⟨2, by norm_num, ?_⟩
  intro ι _ K _ w hw k _ _ ε hε_lo hε_hi q hq Ω _ P _ S hS_ind hS_meas hS_dist
  exact simplicial_sparsification K hw k hε_lo hε_hi hq hS_ind hS_meas hS_dist

/-- Intrinsic subcomplex version of **Theorem 3.1 (`\label{thm:sparsify}`, Problem 3.1 +
lower-order Hodge Laplacian preservation)**: with probability at least `1 / 2`, the sampled
subcomplex `L := sparsifiedComplex K k (fun j ↦ S j ω)` with `sparsifiedSimplexWeight` has
strictly positive weights, preserves all simplex counts up to degree `k`, has at most
`min q (K.faceCount (k + 1))` `(k + 1)`-simplices, has `k`-up-Laplacian (reindexed onto
`K.RealizationCell k` via `sparsifiedCellEquiv`) spectrally `ε`-close to
`weightedUpLaplacian K w k`, and preserves `weightedHodgeLaplacian` at every lower degree
`i < k`. -/
theorem simplicial_sparsification_intrinsic {ι Ω : Type*} [LinearOrder ι]
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    {w : SimplexWeight K} (hw : K.IsPositiveSimplicialWeight w) (k : ℕ)
    [MeasurableSpace (K.RealizationCell (k + 1))]
    [MeasurableSingletonClass (K.RealizationCell (k + 1))]
    {ε : ℝ} (hε_lo : 1 / Real.sqrt (K.faceCount k : ℝ) < ε) (hε_hi : ε ≤ 1)
    {q : ℕ}
    (hq : 9 * (2 : ℝ) ^ 2 * ((K.faceCount k : ℝ) / ε ^ 2) *
      Real.log (K.faceCount k : ℝ) ≤ (q : ℝ))
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin q → Ω → K.RealizationCell (k + 1)}
    (hS_ind : iIndepFun S P) (hS_meas : ∀ j, Measurable (S j))
    (hS_dist : weightedUpLaplacian K w k ≠ 0 →
      ∀ j σ, P.real {ω | S j ω = σ} = gerSamplingProb K w k σ) :
    (1 / 2 : ℝ) ≤
      P.real {ω |
        let T := fun j ↦ S j ω
        let L := sparsifiedComplex K k T
        let wL := sparsifiedSimplexWeight K w k (gerSamplingProb K w k) q T
        L.IsPositiveSimplicialWeight wL ∧
          (∀ i ≤ k, L.faceCount i = K.faceCount i) ∧
          L.faceCount (k + 1) ≤ min q (K.faceCount (k + 1)) ∧
          IsSpectrallyClose ε
            (Matrix.reindex (sparsifiedCellEquiv K k T le_rfl)
              (sparsifiedCellEquiv K k T le_rfl) (weightedUpLaplacian L wL k))
            (weightedUpLaplacian K w k) ∧
          (∀ (i : ℕ) (hi : i < k) (τ₁ τ₂ : L.RealizationCell i),
            weightedHodgeLaplacian L wL i τ₁ τ₂ =
              weightedHodgeLaplacian K w i
                (sparsifiedCellEquiv K k T hi.le τ₁)
                (sparsifiedCellEquiv K k T hi.le τ₂))} := by
  let G_intr : Set Ω := {ω |
    let T := fun j ↦ S j ω
    let L := sparsifiedComplex K k T
    let wL := sparsifiedSimplexWeight K w k (gerSamplingProb K w k) q T
    L.IsPositiveSimplicialWeight wL ∧
      (∀ i ≤ k, L.faceCount i = K.faceCount i) ∧
      L.faceCount (k + 1) ≤ min q (K.faceCount (k + 1)) ∧
      IsSpectrallyClose ε
        (Matrix.reindex (sparsifiedCellEquiv K k T le_rfl)
          (sparsifiedCellEquiv K k T le_rfl) (weightedUpLaplacian L wL k))
        (weightedUpLaplacian K w k) ∧
      (∀ (i : ℕ) (hi : i < k) (τ₁ τ₂ : L.RealizationCell i),
        weightedHodgeLaplacian L wL i τ₁ τ₂ =
          weightedHodgeLaplacian K w i
            (sparsifiedCellEquiv K k T hi.le τ₁)
            (sparsifiedCellEquiv K k T hi.le τ₂))}
  change (1 / 2 : ℝ) ≤ P.real G_intr
  have h_of_pos : ∀ ω : Ω, (∀ j : Fin q, 0 < gerSamplingProb K w k (S j ω)) →
      IsSpectrallyClose ε
        (sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω))
        (weightedUpLaplacian K w k) →
      ω ∈ G_intr := by
    intro ω hp hspec
    refine ⟨isPositiveSimplicialWeight_sparsifiedSimplexWeight K k _ q _ hw hp,
      fun _ hi ↦ faceCount_sparsifiedComplex_of_le K k _ hi,
      faceCount_sparsifiedComplex_succ_le K k _, ?_,
      fun _ hi τ₁ τ₂ ↦ weightedHodgeLaplacian_sparsifiedComplex_of_lt K k _ q _ hw hi τ₁ τ₂⟩
    have hre :
        Matrix.reindex (sparsifiedCellEquiv K k (fun j ↦ S j ω) le_rfl)
            (sparsifiedCellEquiv K k (fun j ↦ S j ω) le_rfl)
            (weightedUpLaplacian (sparsifiedComplex K k (fun j ↦ S j ω))
              (sparsifiedSimplexWeight K w k (gerSamplingProb K w k) q (fun j ↦ S j ω)) k) =
          sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω) := by
      ext τ₁ τ₂
      rw [Matrix.reindex_apply, Matrix.submatrix_apply,
        weightedUpLaplacian_sparsifiedComplex K k _ q _ hw hp,
        Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rwa [hre]
  by_cases hL0 : weightedUpLaplacian K w k = 0
  · have hB0 : weightedBoundaryMatrix K w k = 0 :=
      eq_zero_of_mul_transpose_eq_zero (by rwa [← weightedUpLaplacian_def])
    have hEmpty : IsEmpty (K.RealizationCell (k + 1)) := ⟨fun σ ↦ by
      have h0 : weightedBoundaryMatrix K w k (σ.face 0) σ = 0 := by rw [hB0]; rfl
      have hb1 : boundaryMatrix K k (σ.face 0) σ = 1 := by
        rw [boundaryMatrix_apply, TauCeti.OrderedSimplicialChain.boundary_single_one,
          TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, Fin.val_zero, pow_zero]
      rw [weightedBoundaryMatrix_def, weightDiagMatrix_inv K hw k, weightDiagMatrix_def,
        Matrix.mul_diagonal, Matrix.diagonal_mul, hb1, mul_one] at h0
      have hpos1 : 0 < Real.sqrt (w k (σ.face 0)) :=
        Real.sqrt_pos.mpr (K.isPositiveSimplicialWeight_iff.mp hw k _)
      have hpos2 : 0 < Real.sqrt (w (k + 1) σ) :=
        Real.sqrt_pos.mpr (K.isPositiveSimplicialWeight_iff.mp hw (k + 1) σ)
      exact absurd h0 (by positivity)⟩
    have hε_pos : 0 < ε := lt_of_le_of_lt (by positivity) hε_lo
    have hG_univ : G_intr = Set.univ := by
      ext ω; simp only [Set.mem_univ, iff_true]
      have hp : ∀ j : Fin q, 0 < gerSamplingProb K w k (S j ω) :=
        fun j ↦ (hEmpty.false (S j ω)).elim
      have hs0 : sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω) = 0 := by
        ext τ₁ τ₂
        simp only [sampledUpLaplacian_def, Matrix.sum_apply, Matrix.zero_apply]
        exact Finset.sum_eq_zero fun σ _ ↦ (hEmpty.false σ).elim
      exact h_of_pos ω hp
        (by rw [hs0, hL0]; exact isSpectrallyClose_self PosSemidef.zero hε_pos.le)
    rw [hG_univ, probReal_univ]; norm_num
  · have hdist := hS_dist hL0
    let G : Set Ω := {ω | IsSpectrallyClose ε
      (sampledUpLaplacian K w k (gerSamplingProb K w k) q (fun j ↦ S j ω))
      (weightedUpLaplacian K w k)}
    have hsp : (1 / 2 : ℝ) ≤ P.real G :=
      simplicial_sparsification K hw k hε_lo hε_hi hq hS_ind hS_meas hS_dist
    let E_bad : Set Ω := {ω | ∃ j : Fin q, gerSamplingProb K w k (S j ω) = 0}
    have hE_bad_sub :
        E_bad ⊆ ⋃ (j : Fin q)
          (σ : {σ : K.RealizationCell (k + 1) // gerSamplingProb K w k σ = 0}),
            {ω | S j ω = σ.1} := by
      rintro ω ⟨j, hj⟩
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨⟨S j ω, hj⟩, rfl⟩⟩
    have hNull : P E_bad = 0 := by
      refine measure_mono_null hE_bad_sub
        (measure_iUnion_null fun j ↦ measure_iUnion_null fun σ ↦ ?_)
      have hr0 : P.real {ω | S j ω = σ.1} = 0 := (hdist j σ.1).trans σ.2
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr0
      exact hr0.resolve_right (measure_ne_top P _)
    have hE_bad_real : P.real E_bad = 0 := by simp [Measure.real, hNull]
    have hG_sub : G ⊆ G_intr ∪ E_bad := fun ω hω ↦ by
      by_cases hp : ∀ j : Fin q, 0 < gerSamplingProb K w k (S j ω)
      · exact Or.inl (h_of_pos ω hp hω)
      · right
        push Not at hp
        rcases hp with ⟨j, hj⟩
        exact ⟨j, le_antisymm hj (gerSamplingProb_nonneg K w k _)⟩
    have hmono : P.real G ≤ P.real G_intr + P.real E_bad :=
      (measureReal_mono (μ := P) hG_sub (measure_ne_top P _)).trans
        (measureReal_union_le G_intr E_bad)
    linarith

end SimplicialSparsification

end Papers.arxiv_2502_07558
