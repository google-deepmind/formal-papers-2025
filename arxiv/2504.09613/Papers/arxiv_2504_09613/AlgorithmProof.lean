module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.TropicalMeasure

import TauCeti.LinearAlgebra.Matrix.Cholesky.Topology
import Mathlib.Topology.Instances.Matrix
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Fintype.Sort

/-!
# Weighted Feynman Measure, Hepp Convergence, and Integral Bridge

Formalizes the main weighted-Feynman-measure theorems of Sections 2.1, 2.3, and 2.6 of
`feynsamp.tex` (`arXiv:2504.09613v2`) under standard Lean axioms:

## Main declarations

- `Papers.«arxiv-2504.09613».measurable_choleskyOrOne_simplexParam`
- `Papers.«arxiv-2504.09613».samplerProposalMeasure`,
  `Papers.«arxiv-2504.09613».isProbabilityMeasure_samplerProposalMeasure`,
  `Papers.«arxiv-2504.09613».weightedFeynmanSampleMap`,
  `Papers.«arxiv-2504.09613».measurable_weightedFeynmanSampleMap`,
  `Papers.«arxiv-2504.09613».weightedFeynmanMeasure`,
  `Papers.«arxiv-2504.09613».isProbabilityMeasure_weightedFeynmanMeasure`,
  `Papers.«arxiv-2504.09613».weightedFeynmanMeasure_eq_step1Sampler`
- `Papers.«arxiv-2504.09613».ae_pos_and_le_weightBound_weightedFeynmanMeasure`,
  `Papers.«arxiv-2504.09613».ae_mem_Icc_weightBound_weightedFeynmanMeasure`
- `Papers.«arxiv-2504.09613».feynmanIntegralENNReal_eq_weightedFeynmanMeasure`,
  `Papers.«arxiv-2504.09613».integrable_feynmanIntegrand_of_genDeg_pos`,
  `Papers.«arxiv-2504.09613».integrable_mul_weightedFeynmanMeasure_of_integrable`,
  `Papers.«arxiv-2504.09613».feynmanIntegral_eq_weightedFeynmanMeasure`,
  `Papers.«arxiv-2504.09613».feynmanNormConst_eq_prefactor_mul_integral_weight`,
  `Papers.«arxiv-2504.09613».feynmanNormConst_pos_of_genDeg_pos`,
  `Papers.«arxiv-2504.09613».isProbabilityMeasure_feynmanMeasure_of_genDeg_pos`.

## Source correspondence

- Eq. (6) (`\label{eq:int2}`, `feynsamp.tex:113`): weighted Feynman integral identity.
- Section 2.1 (`feynsamp.tex:108, 115, 230`): Hepp convergence from `ω₀ > 0` and `ω(γ) > 0`.
- Section 2.3 (`feynsamp.tex:149-199`): proposal measure, Cholesky measurability, and sampler
  pushforward `weightedFeynmanMeasure`.
-/

public section

namespace Papers.arxiv_2504_09613

open Set MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped Graph ENNReal Topology Matrix

/-! ### 1. Measurability of Cholesky Selection on Simplex Parameters -/

section CholeskyMeasurability

private lemma continuous_simplexParam {E : Type*} [Fintype E] (hE : 1 ≤ Fintype.card E) :
    Continuous (simplexParam hE) := by
  rw [show simplexParam hE = fun y e ↦
      simplexLift y (Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos hE).symm e) from
    funext fun y ↦ simplexParam_def hE y]
  exact continuous_pi fun e ↦ (continuous_apply _).comp (continuous_simplexLift _)

/-- Measurability of `y ↦ choleskyOrOne (schwingerLaplacian M (simplexParam hE y))`, proved by
identifying `choleskyFactor` on the open positive-definite locus with `TauCeti.cholesky` via
`Matrix.PosSemidef.minimalCholesky`. -/
theorem measurable_choleskyOrOne_simplexParam {ι E : Type*} [Fintype ι] [Fintype E]
    [DecidableEq ι] [LinearOrder ι] (hE : 1 ≤ Fintype.card E) (M : Matrix E ι ℝ) :
    Measurable fun y : Fin (Fintype.card E - 1) → ℝ ↦
      choleskyOrOne (schwingerLaplacian M (simplexParam hE y)) := by
  classical
  let n := Fintype.card E - 1
  let p := Fintype.card ι
  let e₀ : Fin p ≃o ι := monoEquivOfFin ι rfl
  let A_mat : (Fin n → ℝ) → Matrix (Fin p) (Fin p) ℝ := fun y ↦
    (schwingerLaplacian M (simplexParam hE y)).submatrix e₀ e₀
  have hcont_L : Continuous fun y : Fin n → ℝ ↦ schwingerLaplacian M (simplexParam hE y) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ by
      simp_rw [schwingerLaplacian_apply]
      exact continuous_finsetSum _ fun e _ ↦
        (continuous_const.mul ((continuous_apply e).comp (continuous_simplexParam hE))).mul
          continuous_const
  have hcont_A : Continuous A_mat :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e₀ j)).comp ((continuous_apply (e₀ i)).comp hcont_L)
  have hsym_A (y : Fin n → ℝ) : IsSelfAdjoint (A_mat y) := by
    change (A_mat y)ᴴ = A_mat y
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    ext i j
    exact (schwingerLaplacian_isSymm M (simplexParam hE y)).apply (e₀ i) (e₀ j)
  let A_sym : (Fin n → ℝ) → selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) :=
    fun y ↦ ⟨A_mat y, hsym_A y⟩
  have hcont_Asym : Continuous A_sym := hcont_A.subtype_mk hsym_A
  let s : Set (Fin n → ℝ) := {y | (schwingerLaplacian M (simplexParam hE y)).PosDef}
  have hs_eq : s = A_sym ⁻¹' {A : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) |
      (A : Matrix (Fin p) (Fin p) ℝ).PosDef} := by
    ext y; simp only [s, Set.mem_ofPred_eq, Set.mem_preimage]
    refine ⟨fun h ↦ h.submatrix e₀.injective, fun h ↦ ?_⟩
    have hback := h.submatrix e₀.symm.injective
    rwa [show ((A_sym y : Matrix (Fin p) (Fin p) ℝ).submatrix e₀.symm e₀.symm) =
        schwingerLaplacian M (simplexParam hE y) from by
      ext i j; simp [A_sym, A_mat]] at hback
  have hs_mem (y : Fin n → ℝ) (hy : y ∈ s) :
      (A_sym y : Matrix (Fin p) (Fin p) ℝ).PosDef := by
    simpa only [hs_eq, Set.mem_preimage, Set.mem_ofPred_eq] using hy
  have hs_meas : MeasurableSet s :=
    (hs_eq ▸ (TauCeti.isOpen_posDefMatrix p).preimage hcont_Asym).measurableSet
  let A_pd : s → TauCeti.PosDefMatrix p := fun y ↦ ⟨A_sym y.1, hs_mem y.1 y.2⟩
  have hcont_Apd : Continuous A_pd :=
    (hcont_Asym.comp continuous_subtype_val).subtype_mk fun y ↦ hs_mem y.1 y.2
  let cholMap : s → Matrix ι ι ℝ := fun y ↦
    ((TauCeti.cholesky (A_pd y)).1).submatrix e₀.symm e₀.symm
  have hchol_val : Continuous fun L : TauCeti.PosDiagLowerTriangular p ↦ L.1 :=
    continuous_subtype_val
  have hcont_chol : Continuous cholMap :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (e₀.symm j)).comp ((continuous_apply (e₀.symm i)).comp
        (hchol_val.comp (TauCeti.continuous_cholesky.comp hcont_Apd)))
  have hagree (y : s) : choleskyFactor y.2 = cholMap y := by
    let Q := (choleskyFactor y.2).submatrix e₀ e₀
    have hQ_pos : Q.IsLowerTriangular ∧ ∀ i, 0 < Q i i :=
      ⟨fun i j hij ↦ choleskyFactor_isLowerTriangular y.2 (e₀.strictMono hij),
        fun i ↦ choleskyFactor_diag_pos y.2 (e₀ i)⟩
    have hQ_gram : Q * Qᵀ = (A_pd y).1 := by
      dsimp only [Q, A_pd, A_sym, A_mat]
      rw [Matrix.transpose_submatrix]
      refine (Matrix.submatrix_mul_equiv (choleskyFactor y.2) (choleskyFactor y.2)ᵀ e₀
        e₀.toEquiv e₀).trans ?_
      rw [choleskyFactor_mul_transpose y.2]
    have hQ_min : Q = (TauCeti.cholesky (A_pd y)).1 :=
      congrArg Subtype.val
        (TauCeti.eq_cholesky_of_mul_transpose_self_eq (A_pd y) ⟨Q, hQ_pos⟩ hQ_gram)
    ext i j
    have hij := congr_fun (congr_fun hQ_min (e₀.symm i)) (e₀.symm j)
    simpa [Q, cholMap] using hij
  rw [show (fun y ↦ choleskyOrOne (schwingerLaplacian M (simplexParam hE y))) =
      fun y ↦ if hy : y ∈ s then cholMap ⟨y, hy⟩ else (1 : Matrix ι ι ℝ) from funext fun y ↦ by
    rw [choleskyOrOne_def]; by_cases hy : y ∈ s
    · have hy' : (schwingerLaplacian M (simplexParam hE y)).PosDef := hy
      rw [dite_eq_left hy', dite_eq_left hy, hagree ⟨y, hy⟩]
    · have hy' : ¬ (schwingerLaplacian M (simplexParam hE y)).PosDef := hy
      rw [dite_eq_right hy', dite_eq_right hy]]
  exact Measurable.dite hcont_chol.measurable measurable_const hs_meas

end CholeskyMeasurability

/-! ### 2. Weighted Feynman Measure, Hepp Convergence, and Integral Bridge -/

section WeightedFeynmanMeasure

variable {α β : Type*}

/-- Proposal product measure `gammaMeasure ω₀ 1 × tropMeasure G × ∏ stdGaussian` on
`(λ, y, q)` (`feynsamp.tex:149-178, 357-382`). -/
noncomputable def samplerProposalMeasure (G : Graph α β) [Fintype E(G)] (hE : 1 ≤ Fintype.card E(G))
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (ι : Type*) [Fintype ι] :
    Measure (ℝ × (Fin (Fintype.card E(G) - 1) → ℝ) × (ι → EuclideanSpace ℝ (Fin D))) :=
  (gammaMeasure (superficialDeg G D ν) 1).prod
    ((tropMeasure G hE D ν P m).prod
      (Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))))

/-- Unfolding characterization of `samplerProposalMeasure`. -/
theorem samplerProposalMeasure_def (G : Graph α β) [Fintype E(G)] (hE : 1 ≤ Fintype.card E(G))
    (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) (ι : Type*) [Fintype ι] :
    samplerProposalMeasure G hE D ν P m ι = (gammaMeasure (superficialDeg G D ν) 1).prod
      ((tropMeasure G hE D ν P m).prod
        (Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D)))) := by
  rw [samplerProposalMeasure]

/-- Under `ω₀ > 0` and positive proper subgraph degrees, `samplerProposalMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_samplerProposalMeasure {G : Graph α β} [Finite V(G)] [Fintype E(G)]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ)
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hω₀ : 0 < superficialDeg G D ν) (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (samplerProposalMeasure G hE D ν P m ι) := by
  have _ := isProbabilityMeasure_gammaMeasure hω₀ one_pos
  have _ := isProbabilityMeasure_tropMeasure hG hE D ν hP hne hω
  rw [samplerProposalMeasure_def]; infer_instance

/-- Deterministic transformation `(λ, y, q) ↦ (k(λ, y, q), W(y))` of Section 2.3 Steps 4–9
(`feynsamp.tex:180-195`). -/
noncomputable def weightedFeynmanSampleMap {G : Graph α β} [Fintype E(G)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hE : 1 ≤ Fintype.card E(G)) (M : Matrix E(G) ι ℝ)
    (p : E(G) → EuclideanSpace ℝ (Fin D)) (mE : E(G) → ℝ) (P : α → EuclideanSpace ℝ (Fin D))
    (m ν : β → ℝ)
    (r : ℝ × (Fin (Fintype.card E(G) - 1) → ℝ) × (ι → EuclideanSpace ℝ (Fin D))) :
    (ι → EuclideanSpace ℝ (Fin D)) × ℝ :=
  (simplexLoopMom hE M p mE r.2.1 r.1 r.2.2,
    symanzikWeight G D P m ν (edgeExtend G (simplexParam hE r.2.1)))

/-- Unfolding characterization of `weightedFeynmanSampleMap`. -/
theorem weightedFeynmanSampleMap_def {G : Graph α β} [Fintype E(G)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hE : 1 ≤ Fintype.card E(G)) (M : Matrix E(G) ι ℝ)
    (p : E(G) → EuclideanSpace ℝ (Fin D)) (mE : E(G) → ℝ) (P : α → EuclideanSpace ℝ (Fin D))
    (m ν : β → ℝ)
    (r : ℝ × (Fin (Fintype.card E(G) - 1) → ℝ) × (ι → EuclideanSpace ℝ (Fin D))) :
    weightedFeynmanSampleMap hE M p mE P m ν r =
      (simplexLoopMom hE M p mE r.2.1 r.1 r.2.2,
        symanzikWeight G D P m ν (edgeExtend G (simplexParam hE r.2.1))) := by
  rw [weightedFeynmanSampleMap]

private lemma measurable_edgeExtend_eval {G : Graph α β} [Finite E(G)] (p0 : MvPolynomial β ℝ) :
    Measurable fun x : E(G) → ℝ ↦ MvPolynomial.eval (edgeExtend G x) p0 := by
  have heq : (fun x : E(G) → ℝ ↦ MvPolynomial.eval (edgeExtend G x) p0) =
      fun x ↦ ∑ q ∈ p0.support, p0.coeff q * q.prod fun b k ↦ (edgeExtend G x b) ^ k :=
    funext fun x ↦ by
      conv_lhs => rw [MvPolynomial.as_sum p0]
      simp only [map_sum, MvPolynomial.eval_monomial]
  have hcont_e (b : β) : Continuous fun x : E(G) → ℝ ↦ edgeExtend G x b := by
    by_cases hb : b ∈ E(G)
    · exact (continuous_apply ⟨b, hb⟩).congr fun x ↦ (edgeExtend_coe G x ⟨b, hb⟩).symm
    · exact continuous_const.congr fun x ↦ (edgeExtend_of_notMem G x hb).symm
  rw [heq]
  exact (continuous_finsetSum _ fun q _ ↦
    continuous_const.mul (continuous_finsetProd _ fun b _ ↦ (hcont_e b).pow _)).measurable

private lemma measurable_edgeExtend_tropicalApprox {G : Graph α β} [Finite E(G)]
    (p0 : MvPolynomial β ℝ) :
    Measurable fun x : E(G) → ℝ ↦ tropicalApprox p0 (edgeExtend G x) := by
  have hcont_e (b : β) : Continuous fun x : E(G) → ℝ ↦ edgeExtend G x b := by
    by_cases hb : b ∈ E(G)
    · exact (continuous_apply ⟨b, hb⟩).congr fun x ↦ (edgeExtend_coe G x ⟨b, hb⟩).symm
    · exact continuous_const.congr fun x ↦ (edgeExtend_of_notMem G x hb).symm
  have hsup (s : Finset (β →₀ ℕ)) (hs : s.Nonempty) :
      Continuous fun x : E(G) → ℝ ↦ s.sup' hs fun q ↦ monomialEval (edgeExtend G x) q := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton q =>
      simp only [Finset.sup'_singleton, monomialEval_def, Finsupp.prod]
      exact continuous_finsetProd _ fun b _ ↦ (hcont_e b).pow _
    | cons q s hnq hs' ih =>
      simp_rw [Finset.sup'_cons hs']
      have hq : Continuous fun x : E(G) → ℝ ↦ monomialEval (edgeExtend G x) q := by
        simp only [monomialEval_def, Finsupp.prod]
        exact continuous_finsetProd _ fun b _ ↦ (hcont_e b).pow _
      exact hq.sup ih
  rw [show (fun x : E(G) → ℝ ↦ tropicalApprox p0 (edgeExtend G x)) = fun x ↦
      if h : p0.support.Nonempty then p0.support.sup' h (fun q ↦ monomialEval (edgeExtend G x) q)
      else 0 from funext fun x ↦ tropicalApprox_def p0 _]
  split_ifs with hp0
  · exact (hsup p0.support hp0).measurable
  · exact measurable_const

private lemma measurable_symanzikWeight_simplexParam {G : Graph α β} [Fintype E(G)] {D : ℕ}
    (hE : 1 ≤ Fintype.card E(G)) (P : α → EuclideanSpace ℝ (Fin D)) (m ν : β → ℝ) :
    Measurable fun y : Fin (Fintype.card E(G) - 1) → ℝ ↦
      symanzikWeight G D P m ν (edgeExtend G (simplexParam hE y)) := by
  have hsp : Measurable (simplexParam hE) := measurable_simplexParam hE
  have hmU : Measurable fun y ↦ G.firstSymanzikPoly (edgeExtend G (simplexParam hE y)) := by
    simp_rw [← Graph.eval_firstSymanzikMvPoly (R := ℝ) G]
    exact (measurable_edgeExtend_eval G.firstSymanzikMvPoly).comp hsp
  have hmF : Measurable fun y ↦
      G.secondSymanzikPoly D P (fun e ↦ m e ^ 2) (edgeExtend G (simplexParam hE y)) := by
    simp_rw [← Graph.eval_secondSymanzikMvPoly G D P (fun e ↦ m e ^ 2)]
    exact (measurable_edgeExtend_eval (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2))).comp hsp
  have hmUtr : Measurable fun y ↦ firstSymanzikTrop G (edgeExtend G (simplexParam hE y)) := by
    simp_rw [firstSymanzikTrop_def]
    exact (measurable_edgeExtend_tropicalApprox G.firstSymanzikMvPoly).comp hsp
  have hmFtr : Measurable fun y ↦
      secondSymanzikTrop G D P m (edgeExtend G (simplexParam hE y)) := by
    simp_rw [secondSymanzikTrop_def]
    exact (measurable_edgeExtend_tropicalApprox
      (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2))).comp hsp
  simp_rw [symanzikWeight_def, tropWeight_def, symanzikQuot_def, symanzikTropQuot_def]
  exact ((hmUtr.div hmU).pow_const _).mul (((hmFtr.div hmUtr).div (hmF.div hmU)).pow_const _)

/-- Joint measurability of `weightedFeynmanSampleMap`. -/
theorem measurable_weightedFeynmanSampleMap {G : Graph α β} [Fintype E(G)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hE : 1 ≤ Fintype.card E(G)) (M : Matrix E(G) ι ℝ)
    (p : E(G) → EuclideanSpace ℝ (Fin D)) (mE : E(G) → ℝ) (P : α → EuclideanSpace ℝ (Fin D))
    (m ν : β → ℝ) : Measurable (weightedFeynmanSampleMap hE M p mE P m ν) := by
  have hy : Measurable fun r :
      ℝ × (Fin (Fintype.card E(G) - 1) → ℝ) × (ι → EuclideanSpace ℝ (Fin D)) ↦ r.2.1 :=
    measurable_fst.comp measurable_snd
  have hx : Measurable fun r :
      ℝ × (Fin (Fintype.card E(G) - 1) → ℝ) × (ι → EuclideanSpace ℝ (Fin D)) ↦
      simplexParam hE r.2.1 := (measurable_simplexParam hE).comp hy
  have hQ := (measurable_choleskyOrOne_simplexParam hE M).comp hy
  have hL : Continuous (schwingerLaplacian M) :=
    continuous_pi fun _ ↦ continuous_pi fun _ ↦ by simp_rw [schwingerLaplacian_apply]; fun_prop
  have hu (ℓ : ι) : Continuous fun x : E(G) → ℝ ↦ loopShiftVec M p x ℓ := by
    simp_rw [loopShiftVec_apply]; fun_prop
  have hLinv (ℓ ℓ' : ι) : Measurable fun x : E(G) → ℝ ↦ (schwingerLaplacian M x)⁻¹ ℓ ℓ' := by
    rw [show (fun x : E(G) → ℝ ↦ (schwingerLaplacian M x)⁻¹ ℓ ℓ') =
        fun x ↦ (schwingerLaplacian M x).det⁻¹ * (schwingerLaplacian M x).adjugate ℓ ℓ' from
      funext fun x ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
    exact hL.matrix_det.measurable.inv.mul
      ((continuous_apply ℓ').comp ((continuous_apply ℓ).comp hL.matrix_adjugate)).measurable
  have hQinv (ℓ ℓ' : ι) : Measurable fun Q : Matrix ι ι ℝ ↦ (Qᵀ)⁻¹ ℓ ℓ' := by
    rw [show (fun Q : Matrix ι ι ℝ ↦ (Qᵀ)⁻¹ ℓ ℓ') =
        fun Q ↦ (Qᵀ).det⁻¹ * (Qᵀ).adjugate ℓ ℓ' from
      funext fun Q ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]]
    have hQt : Continuous fun Q : Matrix ι ι ℝ ↦ Qᵀ :=
      continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
    exact hQt.matrix_det.measurable.inv.mul
      ((continuous_apply ℓ').comp ((continuous_apply ℓ).comp hQt.matrix_adjugate)).measurable
  have hV : Measurable fun x : E(G) → ℝ ↦ schurPolyV M p mE x := by
    simp_rw [schurPolyV_def]
    exact (Finset.measurable_sum _ fun e _ ↦ (measurable_pi_apply e).mul measurable_const).sub
      (Finset.measurable_sum _ fun ℓ _ ↦ Finset.measurable_sum _ fun ℓ' _ ↦
        ((hu ℓ).inner (hu ℓ')).measurable.mul (hLinv ℓ ℓ'))
  refine Measurable.prodMk (measurable_pi_iff.mpr fun ℓ ↦ ?_)
    ((measurable_symanzikWeight_simplexParam hE P m ν).comp hy)
  simp_rw [simplexLoopMom_def, loopMomentumFromGaussian_def]
  have hscale : Measurable fun r :
      ℝ × (Fin (Fintype.card E(G) - 1) → ℝ) × (ι → EuclideanSpace ℝ (Fin D)) ↦
      Real.sqrt (schurPolyV M p mE (simplexParam hE r.2.1) / (2 * r.1)) :=
    ((hV.comp hx).div (measurable_const.mul measurable_fst)).sqrt
  have hqsum : Measurable fun r :
      ℝ × (Fin (Fintype.card E(G) - 1) → ℝ) × (ι → EuclideanSpace ℝ (Fin D)) ↦
      ∑ ℓ' : ι, (choleskyOrOne (schwingerLaplacian M (simplexParam hE r.2.1)))ᵀ⁻¹ ℓ ℓ' •
        r.2.2 ℓ' :=
    Finset.measurable_sum _ fun ℓ' _ ↦
      ((hQinv ℓ ℓ').comp hQ).smul
        ((measurable_pi_apply ℓ').comp (measurable_snd.comp measurable_snd))
  have hshift : Measurable fun r :
      ℝ × (Fin (Fintype.card E(G) - 1) → ℝ) × (ι → EuclideanSpace ℝ (Fin D)) ↦
      ∑ ℓ' : ι, (schwingerLaplacian M (simplexParam hE r.2.1))⁻¹ ℓ ℓ' •
        loopShiftVec M p (simplexParam hE r.2.1) ℓ' :=
    Finset.measurable_sum _ fun ℓ' _ ↦
      ((hLinv ℓ ℓ').comp hx).smul ((hu ℓ').measurable.comp hx)
  exact (hscale.smul hqsum).sub hshift

/-- The weighted Feynman probability measure `muW` (`\widetilde μ_G`) on
`(ι → EuclideanSpace ℝ (Fin D)) × ℝ` (`feynsamp.tex:110-115, 199`). -/
noncomputable def weightedFeynmanMeasure (G : Graph α β) [Fintype E(G)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hE : 1 ≤ Fintype.card E(G)) (M : Matrix E(G) ι ℝ)
    (p : E(G) → EuclideanSpace ℝ (Fin D)) (mE : E(G) → ℝ) (P : α → EuclideanSpace ℝ (Fin D))
    (m ν : β → ℝ) : Measure ((ι → EuclideanSpace ℝ (Fin D)) × ℝ) :=
  (samplerProposalMeasure G hE D ν P m ι).map (weightedFeynmanSampleMap hE M p mE P m ν)

/-- Unfolding characterization of `weightedFeynmanMeasure`. -/
theorem weightedFeynmanMeasure_def (G : Graph α β) [Fintype E(G)] {ι : Type*} [Fintype ι]
    [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hE : 1 ≤ Fintype.card E(G)) (M : Matrix E(G) ι ℝ)
    (p : E(G) → EuclideanSpace ℝ (Fin D)) (mE : E(G) → ℝ) (P : α → EuclideanSpace ℝ (Fin D))
    (m ν : β → ℝ) :
    weightedFeynmanMeasure G hE M p mE P m ν =
      (samplerProposalMeasure G hE D ν P m ι).map (weightedFeynmanSampleMap hE M p mE P m ν) := by
  rw [weightedFeynmanMeasure]

/-- Under `ω₀ > 0` and positive proper subgraph degrees, `weightedFeynmanMeasure` is a probability
measure. -/
theorem isProbabilityMeasure_weightedFeynmanMeasure {G : Graph α β} [Finite V(G)] [Fintype E(G)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hG : G.Connected)
    (hE : 1 ≤ Fintype.card E(G)) (M : Matrix E(G) ι ℝ) (p : E(G) → EuclideanSpace ℝ (Fin D))
    (mE : E(G) → ℝ) {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m ν : β → ℝ}
    (hω₀ : 0 < superficialDeg G D ν) (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    IsProbabilityMeasure (weightedFeynmanMeasure G hE M p mE P m ν) := by
  have _ := isProbabilityMeasure_samplerProposalMeasure hG hE D ν hP hω₀ hne hω ι
  rw [weightedFeynmanMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_weightedFeynmanSampleMap hE M p mE P m ν).aemeasurable).mpr ‹_›

/-- Equivalence with the Section 2.3 Step 1–3 sampler (`step1SamplerMeasure` replacing
`tropMeasure` in `samplerProposalMeasure`, `feynsamp.tex:149-199`). -/
theorem weightedFeynmanMeasure_eq_step1Sampler {G : Graph α β} [Finite V(G)] [Fintype E(G)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hG : G.Connected)
    (hE : 1 ≤ Fintype.card E(G)) (M : Matrix E(G) ι ℝ) (p : E(G) → EuclideanSpace ℝ (Fin D))
    (mE : E(G) → ℝ) {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m ν : β → ℝ}
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    ((gammaMeasure (superficialDeg G D ν) 1).prod
        ((step1SamplerMeasure G hE D ν P m).prod
          (Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))))).map
        (weightedFeynmanSampleMap hE M p mE P m ν) =
      weightedFeynmanMeasure G hE M p mE P m ν := by
  rw [step1SamplerMeasure_eq_tropMeasure hG hE D ν hP hne hω,
    ← samplerProposalMeasure_def, ← weightedFeynmanMeasure_def]

private lemma secondSymanzikMvPoly_support_nonempty_of_not_mms {G : Graph α β} [Finite V(G)]
    [Finite E(G)] (hG : G.Connected) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ} (hne : ¬ IsMassMomentumSpanning G P m ∅) :
    (G.secondSymanzikMvPoly D P (fun e ↦ m e ^ 2)).support.Nonempty := by
  have _ : Fintype E(G) := Fintype.ofFinite E(G)
  let π : Fin (Fintype.card E(G)) ≃ E(G) := (Fintype.equivFin E(G)).symm
  obtain ⟨r, hr, _⟩ := exists_twoForest_or_massive_eq_tropAlgU_mul_tropAlgV hG hP hne π (fun _ ↦ 1)
  rcases hr with ⟨F, ⟨hF, hfl⟩, _⟩ | ⟨T, hT, e, he, hm, _⟩
  · exact ⟨_, (support_secondSymanzikMvPoly G D P m).mpr (Or.inl ⟨F, hF, hfl, rfl⟩)⟩
  · exact ⟨_, (support_secondSymanzikMvPoly G D P m).mpr (Or.inr ⟨T, hT, e, he, hm, rfl⟩)⟩

private lemma ae_mem_openSimplex_tropMeasure {G : Graph α β} [Fintype E(G)]
    (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ) (P : α → EuclideanSpace ℝ (Fin D))
    (m : β → ℝ) :
    ∀ᵐ y ∂(tropMeasure G hE D ν P m), y ∈ openSimplex (Fintype.card E(G) - 1) := by
  rw [ae_iff, show {a | a ∉ openSimplex (Fintype.card E(G) - 1)} =
      (openSimplex (Fintype.card E(G) - 1))ᶜ from rfl,
    tropMeasure_def, smul_apply, smul_eq_mul,
    withDensity_apply _ (measurableSet_openSimplex _).compl, Measure.restrict_restrict
      (measurableSet_openSimplex _).compl, Set.compl_inter_self, Measure.restrict_empty,
    lintegral_zero_measure, mul_zero]

private lemma ae_mem_openSimplex_samplerProposalMeasure {G : Graph α β} [Finite V(G)]
    [Fintype E(G)] (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) (D : ℕ) (ν : β → ℝ)
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m : β → ℝ}
    (hω₀ : 0 < superficialDeg G D ν) (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) (ι : Type*) [Fintype ι] :
    ∀ᵐ r ∂(samplerProposalMeasure G hE D ν P m ι),
      r.2.1 ∈ openSimplex (Fintype.card E(G) - 1) := by
  have _ := isProbabilityMeasure_gammaMeasure hω₀ one_pos
  have _ := isProbabilityMeasure_tropMeasure hG hE D ν hP hne hω
  rw [samplerProposalMeasure_def, Measure.ae_prod_iff_ae_ae
    (p := fun r : ℝ × (Fin (Fintype.card E(G) - 1) → ℝ) × (ι → EuclideanSpace ℝ (Fin D)) ↦
      r.2.1 ∈ openSimplex (Fintype.card E(G) - 1))
    ((measurableSet_openSimplex _).preimage (measurable_fst.comp measurable_snd))]
  refine Filter.Eventually.of_forall fun _ ↦ ?_
  rw [Measure.ae_prod_iff_ae_ae
    (p := fun r : (Fin (Fintype.card E(G) - 1) → ℝ) × (ι → EuclideanSpace ℝ (Fin D)) ↦
      r.1 ∈ openSimplex (Fintype.card E(G) - 1))
    ((measurableSet_openSimplex _).preimage measurable_fst)]
  filter_upwards [ae_mem_openSimplex_tropMeasure hE D ν P m] with _ hy
  exact Filter.Eventually.of_forall fun _ ↦ hy

/-- Almost surely under `weightedFeynmanMeasure`, weights satisfy `0 < W ≤ W_max`. -/
theorem ae_pos_and_le_weightBound_weightedFeynmanMeasure {G : Graph α β} [Finite V(G)]
    [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {D : ℕ}
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) (M : Matrix E(G) ι ℝ)
    (p : E(G) → EuclideanSpace ℝ (Fin D)) (mE : E(G) → ℝ) {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {m ν : β → ℝ} (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    ∀ᵐ z ∂(weightedFeynmanMeasure G hE M p mE P m ν),
      0 < z.2 ∧ z.2 ≤ weightBound G.spanningTreeCount (secondSymanzikMinScale G D P m) D
        (superficialDeg G D ν) := by
  let _ := Classical.decEq β
  have hsupp := secondSymanzikMvPoly_support_nonempty_of_not_mms hG hP hne
  have hm := measurable_weightedFeynmanSampleMap hE M p mE P m ν
  have hset : MeasurableSet {z : (ι → EuclideanSpace ℝ (Fin D)) × ℝ |
      0 < z.2 ∧ z.2 ≤ weightBound G.spanningTreeCount (secondSymanzikMinScale G D P m) D
        (superficialDeg G D ν)} :=
    (measurableSet_Ioi.preimage measurable_snd).inter (measurableSet_Iic.preimage measurable_snd)
  rw [weightedFeynmanMeasure_def, ae_map_iff hm.aemeasurable hset]
  filter_upwards [ae_mem_openSimplex_samplerProposalMeasure hG hE D ν hP hω₀ hne hω ι] with r hy
  let x := edgeExtend G (simplexParam hE r.2.1)
  have hx : ∀ b ∈ E(G), 0 < x b := fun b hb ↦ by
    dsimp only [x]; rw [edgeExtend_coe G (simplexParam hE r.2.1) ⟨b, hb⟩]
    exact simplexParam_pos_of_mem hE hy ⟨b, hb⟩
  have hU := G.firstSymanzikPoly_pos hG hx
  have hUtr := firstSymanzikTrop_pos hG hx
  have hFtr := secondSymanzikTrop_pos hsupp hx
  have hF := lt_of_lt_of_le (mul_pos (secondSymanzikMinScale_pos hsupp) hFtr)
    (secondSymanzikMinScale_mul_trop_le hsupp fun b hb ↦ (hx b hb).le)
  refine ⟨?_, symanzikWeight_le_weightBound hG hω₀ hsupp hx⟩
  rw [weightedFeynmanSampleMap_def, symanzikWeight_def, tropWeight_def, symanzikQuot_def,
    symanzikTropQuot_def]
  exact mul_pos (Real.rpow_pos_of_pos (div_pos hUtr hU) _)
    (Real.rpow_pos_of_pos (div_pos (div_pos hFtr hUtr) (div_pos hF hU)) _)

/-- Almost surely under `weightedFeynmanMeasure`, weights lie in `[0, W_max]` (`feynsamp.tex:110`).
-/
theorem ae_mem_Icc_weightBound_weightedFeynmanMeasure {G : Graph α β} [Finite V(G)] [Fintype E(G)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {D : ℕ} (hG : G.Connected)
    (hE : 1 ≤ Fintype.card E(G)) (M : Matrix E(G) ι ℝ) (p : E(G) → EuclideanSpace ℝ (Fin D))
    (mE : E(G) → ℝ) {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0) {m ν : β → ℝ}
    (hω₀ : 0 < superficialDeg G D ν) (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    ∀ᵐ z ∂(weightedFeynmanMeasure G hE M p mE P m ν),
      z.2 ∈ Set.Icc 0 (weightBound G.spanningTreeCount (secondSymanzikMinScale G D P m) D
        (superficialDeg G D ν)) :=
  (ae_pos_and_le_weightBound_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω).mono
    fun _ h ↦ ⟨h.1.le, h.2⟩

/-- **Eq. (6) (`\label{eq:int2}`, `feynsamp.tex:113`) in `ℝ≥0∞`**:
`I_{G,f} = Z_G ∫ f(k) W d\widetilde μ_G`. -/
theorem feynmanIntegralENNReal_eq_weightedFeynmanMeasure {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)}
    {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ≥0∞} (hf : Measurable f) :
    feynmanIntegralENNReal D M p mE νE f =
      ENNReal.ofReal (feynmanPrefactor G D ν P m) *
        ∫⁻ z, f z.1 * ENNReal.ofReal z.2 ∂(weightedFeynmanMeasure G hE M p mE P m ν) := by
  have _ := isProbabilityMeasure_gammaMeasure hω₀ one_pos
  have _ := isProbabilityMeasure_tropMeasure hG hE D ν hP hne hω
  have hmap := measurable_weightedFeynmanSampleMap hE M p mE P m ν
  have hg : Measurable fun z : (ι → EuclideanSpace ℝ (Fin D)) × ℝ ↦
      f z.1 * ENNReal.ofReal z.2 := (hf.comp measurable_fst).mul measurable_snd.ennreal_ofReal
  rw [feynmanIntegralENNReal_eq_tropMeasure_integral hG hE hM hP hp hmE hνE hν hω₀ hne hω hf,
    weightedFeynmanMeasure_def, lintegral_map hg hmap, samplerProposalMeasure_def]
  congr 1
  have hprod1 :
      (∫⁻ r, f (weightedFeynmanSampleMap hE M p mE P m ν r).1 *
          ENNReal.ofReal (weightedFeynmanSampleMap hE M p mE P m ν r).2
        ∂((gammaMeasure (superficialDeg G D ν) 1).prod
          ((tropMeasure G hE D ν P m).prod
            (Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D)))))) =
      ∫⁻ lam, ∫⁻ yq, f (weightedFeynmanSampleMap hE M p mE P m ν (lam, yq)).1 *
          ENNReal.ofReal (weightedFeynmanSampleMap hE M p mE P m ν (lam, yq)).2
        ∂((tropMeasure G hE D ν P m).prod
          (Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))))
        ∂(gammaMeasure (superficialDeg G D ν) 1) :=
    lintegral_prod _ (hg.comp hmap).aemeasurable
  rw [hprod1]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun lam ↦ ?_)
  dsimp only
  have hprod2 :
      (∫⁻ yq, f (weightedFeynmanSampleMap hE M p mE P m ν (lam, yq)).1 *
          ENNReal.ofReal (weightedFeynmanSampleMap hE M p mE P m ν (lam, yq)).2
        ∂((tropMeasure G hE D ν P m).prod
          (Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D))))) =
      ∫⁻ y, ∫⁻ q, f (weightedFeynmanSampleMap hE M p mE P m ν (lam, y, q)).1 *
          ENNReal.ofReal (weightedFeynmanSampleMap hE M p mE P m ν (lam, y, q)).2
        ∂(Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin D)))
        ∂(tropMeasure G hE D ν P m) :=
    lintegral_prod _ ((hg.comp hmap).comp measurable_prodMk_left).aemeasurable
  rw [hprod2]
  refine lintegral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only
  simp_rw [weightedFeynmanSampleMap_def, mul_comm _ (ENNReal.ofReal (symanzikWeight ..))]
  have hfq : Measurable fun q : ι → EuclideanSpace ℝ (Fin D) ↦
      f (simplexLoopMom hE M p mE y lam q) :=
    hf.comp ((hmap.comp measurable_prodMk_left).comp measurable_prodMk_left).fst
  exact (lintegral_const_mul _ hfq).symm

/-- **Hepp Convergence Theorem (`feynsamp.tex:108, 115, 230`)**: positive `ω₀` and proper subgraph
degrees `ω(γ) > 0` imply integrability of `∏ D_e^{-ν_e}` over `(ℝ^D)^L`. -/
theorem integrable_feynmanIntegrand_of_genDeg_pos {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι] (hG : G.Connected)
    (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    Integrable (feynmanIntegrand M p mE νE) (Measure.pi fun _ ↦ volume) := by
  have _ := isProbabilityMeasure_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω
  let Wmax := weightBound G.spanningTreeCount (secondSymanzikMinScale G D P m) D
    (superficialDeg G D ν)
  have hle : ∫⁻ z, (1 : ℝ≥0∞) * ENNReal.ofReal z.2 ∂(weightedFeynmanMeasure G hE M p mE P m ν) ≤
      ENNReal.ofReal Wmax := by
    calc ∫⁻ z, (1 : ℝ≥0∞) * ENNReal.ofReal z.2 ∂(weightedFeynmanMeasure G hE M p mE P m ν)
        ≤ ∫⁻ _, ENNReal.ofReal Wmax ∂(weightedFeynmanMeasure G hE M p mE P m ν) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_mem_Icc_weightBound_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω]
            with z hz
          rw [one_mul]; exact ENNReal.ofReal_le_ofReal hz.2
      _ = ENNReal.ofReal Wmax := by rw [lintegral_const, measure_univ, mul_one]
  have hfin : feynmanIntegralENNReal D M p mE νE (fun _ ↦ 1) < ⊤ := by
    rw [feynmanIntegralENNReal_eq_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀ hne hω
      measurable_const]
    exact lt_of_le_of_lt (by gcongr)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  rw [feynmanIntegralENNReal_def] at hfin
  have hpi_pos : ENNReal.ofReal (Real.pi ^ (-((D * Fintype.card ι : ℝ) / 2))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos Real.pi_pos _)).ne'
  have hint_lt : ∫⁻ k : ι → EuclideanSpace ℝ (Fin D),
      ENNReal.ofReal (feynmanIntegrand M p mE νE k) ∂(Measure.pi fun _ ↦ volume) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    simp only [one_mul, htop, ENNReal.mul_top hpi_pos, lt_self_iff_false] at hfin
  exact (lintegral_ofReal_ne_top_iff_integrable
    (measurable_feynmanIntegrand M p mE νE).stronglyMeasurable.aestronglyMeasurable
    (Filter.Eventually.of_forall (feynmanIntegrand_nonneg M p mE νE))).mp hint_lt.ne

/-- Exact Bochner integrability equivalence on `weightedFeynmanMeasure` and **Eq. (6)**
(`feynsamp.tex:113`). -/
theorem integrable_mul_weightedFeynmanMeasure_of_integrable {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)}
    {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun k ↦ f k * feynmanIntegrand M p mE νE k)
      (Measure.pi fun _ ↦ volume)) :
    Integrable (fun z : (ι → EuclideanSpace ℝ (Fin D)) × ℝ ↦ z.2 * f z.1)
      (weightedFeynmanMeasure G hE M p mE P m ν) := by
  let muW := weightedFeynmanMeasure G hE M p mE P m ν
  have hZ := feynmanPrefactor_pos G D ν P m hω₀
    (fun b hb ↦ by simpa only [hνE] using hν ⟨b, hb⟩) hω
  have hnorm_eq := feynmanIntegralENNReal_eq_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν hω₀
    hne hω hf.norm.ennreal_ofReal
  have h_fin : feynmanIntegralENNReal D M p mE νE (fun k ↦ ENNReal.ofReal ‖f k‖) < ⊤ := by
    rw [feynmanIntegralENNReal_def]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    have hnorm_int : ∫⁻ k, ENNReal.ofReal ‖f k * feynmanIntegrand M p mE νE k‖
        ∂(Measure.pi fun _ ↦ volume) < ⊤ :=
      (MeasureTheory.hasFiniteIntegral_iff_norm _).mp hf_int.hasFiniteIntegral
    refine lt_of_le_of_lt (lintegral_mono fun k ↦ ?_) hnorm_int
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (feynmanIntegrand_nonneg M p mE νE k), ENNReal.ofReal_mul (abs_nonneg _)]
  rw [hnorm_eq] at h_fin
  have hlt : ∫⁻ z, ENNReal.ofReal ‖z.2 * f z.1‖ ∂muW < ⊤ := by
    have heq : ∫⁻ z, ENNReal.ofReal ‖z.2 * f z.1‖ ∂muW =
        ∫⁻ z, ENNReal.ofReal ‖f z.1‖ * ENNReal.ofReal z.2 ∂muW := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_pos_and_le_weightBound_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω]
        with z hz
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hz.1.le, mul_comm,
        ENNReal.ofReal_mul (abs_nonneg _)]
    rw [heq]; by_contra htop
    rw [not_lt, top_le_iff] at htop
    change ENNReal.ofReal (feynmanPrefactor G D ν P m) *
        ∫⁻ z, ENNReal.ofReal ‖f z.1‖ * ENNReal.ofReal z.2 ∂muW < ⊤ at h_fin
    simp only [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hZ).ne', lt_self_iff_false] at h_fin
  refine ⟨(measurable_snd.mul (hf.comp measurable_fst)).stronglyMeasurable.aestronglyMeasurable,
    ?_⟩
  rw [MeasureTheory.hasFiniteIntegral_iff_norm]
  exact hlt

/-- **Eq. (6) (`\label{eq:int2}`, `feynsamp.tex:113`) in Bochner `ℝ` form**:
`I_{G,f} = Z_G ∫ W f(k) d\widetilde μ_G`. -/
theorem feynmanIntegral_eq_weightedFeynmanMeasure {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι] (hG : G.Connected)
    (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G))))
    {f : (ι → EuclideanSpace ℝ (Fin D)) → ℝ} (hf : Measurable f)
    (hf_int : Integrable (fun k ↦ f k * feynmanIntegrand M p mE νE k)
      (Measure.pi fun _ ↦ volume)) :
    feynmanIntegral D M p mE νE f = feynmanPrefactor G D ν P m *
      ∫ z, z.2 * f z.1 ∂(weightedFeynmanMeasure G hE M p mE P m ν) := by
  let muW := weightedFeynmanMeasure G hE M p mE P m ν
  have hZ := feynmanPrefactor_pos G D ν P m hω₀
    (fun b hb ↦ by simpa only [hνE] using hν ⟨b, hb⟩) hω
  have hnn_case (g : (ι → EuclideanSpace ℝ (Fin D)) → ℝ) (hg_meas : Measurable g)
      (hg_nn : ∀ k, 0 ≤ g k)
      (hg_int : Integrable (fun k ↦ g k * feynmanIntegrand M p mE νE k)
        (Measure.pi fun _ ↦ volume)) :
      feynmanIntegral D M p mE νE g = feynmanPrefactor G D ν P m * ∫ z, z.2 * g z.1 ∂muW := by
    have hmuW_int :=
      integrable_mul_weightedFeynmanMeasure_of_integrable hG hE hM hP hp hmE hνE hν hω₀ hne hω
        hg_meas hg_int
    have hae_nn : 0 ≤ᵐ[muW] fun z ↦ z.2 * g z.1 := by
      filter_upwards [ae_pos_and_le_weightBound_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω]
        with z hz
      exact mul_nonneg hz.1.le (hg_nn z.1)
    have hL : ENNReal.ofReal (feynmanIntegral D M p mE νE g) =
        feynmanIntegralENNReal D M p mE νE (fun k ↦ ENNReal.ofReal (g k)) := by
      rw [feynmanIntegral_def, feynmanIntegralENNReal_def,
        ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _),
        ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall fun k ↦
          mul_nonneg (hg_nn k) (feynmanIntegrand_nonneg M p mE νE k))]
      congr 1
      exact lintegral_congr_ae (Filter.Eventually.of_forall fun k ↦ ENNReal.ofReal_mul (hg_nn k))
    have hR : ENNReal.ofReal (feynmanPrefactor G D ν P m * ∫ z, z.2 * g z.1 ∂muW) =
        ENNReal.ofReal (feynmanPrefactor G D ν P m) *
          ∫⁻ z, ENNReal.ofReal (g z.1) * ENNReal.ofReal z.2 ∂muW := by
      rw [ENNReal.ofReal_mul hZ.le, ofReal_integral_eq_lintegral_ofReal hmuW_int hae_nn]
      congr 1; refine lintegral_congr_ae ?_
      filter_upwards [ae_pos_and_le_weightBound_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω]
        with z hz
      rw [mul_comm (ENNReal.ofReal (g z.1)), ENNReal.ofReal_mul hz.1.le]
    have hEq := feynmanIntegralENNReal_eq_weightedFeynmanMeasure hG hE hM hP hp hmE hνE hν
      hω₀ hne hω hg_meas.ennreal_ofReal
    have heq_ofReal : ENNReal.ofReal (feynmanIntegral D M p mE νE g) =
        ENNReal.ofReal (feynmanPrefactor G D ν P m * ∫ z, z.2 * g z.1 ∂muW) := by
      rw [hL, hEq, hR]
    exact (ENNReal.ofReal_eq_ofReal_iff (feynmanIntegral_nonneg D M p mE νE hg_nn)
      (mul_nonneg hZ.le (integral_nonneg_of_ae hae_nn))).mp heq_ofReal
  let fPos : (ι → EuclideanSpace ℝ (Fin D)) → ℝ := fun k ↦ max (f k) 0
  let fNeg : (ι → EuclideanSpace ℝ (Fin D)) → ℝ := fun k ↦ max (-f k) 0
  have hf_decomp : ∀ k, fPos k - fNeg k = f k := fun k ↦ by
    rcases le_total (f k) 0 with hk | hk
    · rw [show fPos k = 0 from max_eq_right hk,
        show fNeg k = -f k from max_eq_left (neg_nonneg.mpr hk), zero_sub, neg_neg]
    · rw [show fPos k = f k from max_eq_left hk,
        show fNeg k = 0 from max_eq_right (neg_nonpos.mpr hk), sub_zero]
  have hfPos_int : Integrable (fun k ↦ fPos k * feynmanIntegrand M p mE νE k)
      (Measure.pi fun _ ↦ volume) := hf_int.pos_part.congr (Filter.Eventually.of_forall fun k ↦ by
    dsimp only [fPos]
    rw [max_mul_of_nonneg (f k) 0 (feynmanIntegrand_nonneg M p mE νE k), zero_mul])
  have hfNeg_int : Integrable (fun k ↦ fNeg k * feynmanIntegrand M p mE νE k)
      (Measure.pi fun _ ↦ volume) := hf_int.neg_part.congr (Filter.Eventually.of_forall fun k ↦ by
    dsimp only [fNeg]
    rw [max_mul_of_nonneg (-f k) 0 (feynmanIntegrand_nonneg M p mE νE k), zero_mul, neg_mul])
  have hP_int : Integrable (fun z ↦ z.2 * fPos z.1) muW :=
    integrable_mul_weightedFeynmanMeasure_of_integrable hG hE hM hP hp hmE hνE hν hω₀ hne hω
      (hf.max measurable_const) hfPos_int
  have hN_int : Integrable (fun z ↦ z.2 * fNeg z.1) muW :=
    integrable_mul_weightedFeynmanMeasure_of_integrable hG hE hM hP hp hmE hνE hν hω₀ hne hω
      (hf.neg.max measurable_const) hfNeg_int
  rw [show feynmanIntegral D M p mE νE f =
      feynmanIntegral D M p mE νE fPos - feynmanIntegral D M p mE νE fNeg by
    rw [feynmanIntegral_def, feynmanIntegral_def, feynmanIntegral_def, ← mul_sub,
      ← integral_sub hfPos_int hfNeg_int]; congr 2; ext k; rw [← sub_mul, hf_decomp k],
    hnn_case fPos (hf.max measurable_const) (fun _ ↦ le_max_right _ _) hfPos_int,
    hnn_case fNeg (hf.neg.max measurable_const) (fun _ ↦ le_max_right _ _) hfNeg_int,
    ← mul_sub, ← integral_sub hP_int hN_int]
  congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only; rw [← mul_sub, hf_decomp]

/-- `feynmanNormConst` equals `Z_G ∫ W d\widetilde μ_G`. -/
theorem feynmanNormConst_eq_prefactor_mul_integral_weight {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)}
    {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    feynmanNormConst D M p mE νE = feynmanPrefactor G D ν P m *
      ∫ z, z.2 ∂(weightedFeynmanMeasure G hE M p mE P m ν) := by
  rw [feynmanNormConst_def]
  have hint := integrable_feynmanIntegrand_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω
  simpa only [one_mul, mul_one] using feynmanIntegral_eq_weightedFeynmanMeasure hG hE hM hP hp hmE
    hνE hν hω₀ hne hω (f := fun _ ↦ (1 : ℝ)) measurable_const
    (by simpa only [one_mul] using hint)

/-- Under the Hepp condition, `feynmanNormConst > 0`. -/
theorem feynmanNormConst_pos_of_genDeg_pos {G : Graph α β} [Fintype V(G)] [Fintype E(G)]
    {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι] (hG : G.Connected)
    (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)} {M : Matrix E(G) ι ℝ}
    (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    (hP : ∑ᶠ v ∈ V(G), P v = 0) {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    0 < feynmanNormConst D M p mE νE := by
  let muW := weightedFeynmanMeasure G hE M p mE P m ν
  have _ := isProbabilityMeasure_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω
  have hZ := feynmanPrefactor_pos G D ν P m hω₀
    (fun b hb ↦ by simpa only [hνE] using hν ⟨b, hb⟩) hω
  have hint1 : Integrable (fun z : (ι → EuclideanSpace ℝ (Fin D)) × ℝ ↦ z.2) muW := by
    have h1 := integrable_feynmanIntegrand_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω
    simpa only [mul_one] using integrable_mul_weightedFeynmanMeasure_of_integrable hG hE hM hP hp
      hmE hνE hν hω₀ hne hω (f := fun _ ↦ (1 : ℝ)) measurable_const
      (by simpa only [one_mul] using h1)
  have hpos_ae := (ae_pos_and_le_weightBound_weightedFeynmanMeasure hG hE M p mE hP hω₀ hne hω).mono
    fun _ h ↦ h.1
  have hnn_ae : 0 ≤ᵐ[muW] fun z : (ι → EuclideanSpace ℝ (Fin D)) × ℝ ↦ z.2 :=
    hpos_ae.mono fun _ h ↦ h.le
  have hint_pos : 0 < ∫ z, z.2 ∂muW := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn_ae) (Ne.symm fun h0 ↦ ?_)
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn_ae hint1).mp h0
    have hbot : ∀ᵐ _ ∂muW, False := by
      filter_upwards [hpos_ae, hz] with z hzpos hzz
      exact hzpos.ne' hzz
    have huniv : muW Set.univ = 0 := by simpa using ae_iff.mp hbot
    rw [measure_univ] at huniv; exact one_ne_zero huniv
  rw [feynmanNormConst_eq_prefactor_mul_integral_weight hG hE hM hP hp hmE hνE hν hω₀ hne hω]
  exact mul_pos hZ hint_pos

/-- Under the Hepp condition, the Feynman measure `μ_G` (`eq:mu`, `feynsamp.tex:72`) is a
probability measure. -/
theorem isProbabilityMeasure_feynmanMeasure_of_genDeg_pos {G : Graph α β} [Fintype V(G)]
    [Fintype E(G)] {ι : Type*} [Fintype ι] [DecidableEq α] [DecidableEq ι] [LinearOrder ι]
    (hG : G.Connected) (hE : 1 ≤ Fintype.card E(G)) {o : G.Orientation} {v₀ : V(G)}
    {M : Matrix E(G) ι ℝ} (hM : o.IsUnimodularCycleBasis v₀ M) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} (hP : ∑ᶠ v ∈ V(G), P v = 0)
    {p : E(G) → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ v : V(G), ∑ e : E(G), (o.incidenceMatrix ℝ v e : ℝ) • p e = P v.1) {m : β → ℝ}
    {mE : E(G) → ℝ} (hmE : ∀ e : E(G), mE e = m e.1) {ν : β → ℝ} {νE : E(G) → ℝ}
    (hνE : ∀ e : E(G), νE e = ν e.1) (hν : ∀ e, 0 < νE e) (hω₀ : 0 < superficialDeg G D ν)
    (hne : ¬ IsMassMomentumSpanning G P m ∅)
    (hω : ∀ γ : Finset E(G), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg G D ν P m (Subtype.val '' (γ : Set E(G)))) :
    IsProbabilityMeasure (feynmanMeasure D M p mE νE) := by
  have hint := integrable_feynmanIntegrand_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω
  have hnorm := feynmanNormConst_pos_of_genDeg_pos hG hE hM hP hp hmE hνE hν hω₀ hne hω
  have hI_pos : 0 < ∫ k : ι → EuclideanSpace ℝ (Fin D),
      feynmanIntegrand M p mE νE k ∂(Measure.pi fun _ ↦ volume) := by
    rw [feynmanNormConst_def, feynmanIntegral_def] at hnorm
    have hI := pos_of_mul_pos_right hnorm (Real.rpow_pos_of_pos Real.pi_pos _).le
    simpa only [one_mul] using hI
  exact isProbabilityMeasure_feynmanMeasure D M p mE νE hint hI_pos

end WeightedFeynmanMeasure

end Papers.arxiv_2504_09613
