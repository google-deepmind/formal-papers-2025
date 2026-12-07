module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Lazar, "A lattice point counting
   approach for the study of the number of self-avoiding walks on $\mathbb{Z}^{d}$",
   arXiv:2504.13093v2, https://arxiv.org/abs/2504.13093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BallFourier
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2504_13093.BumpMollifier
public import Papers.arxiv_2504_13093.PsiFourier
public import Papers.arxiv_2504_13093.UnimodularTransform

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Source Discrepancies in `arXiv:2504.13093v2`

Compiling Lean 4 counterexamples on canonical carriers for six discrepancies in
`arXiv:2504.13093v2` (Youssef Lazar, *"A lattice point counting approach for the study of the
number of self-avoiding walks on $\mathbb{Z}^{d}$"*):

1. **Section 3.1 (Lemma `\ref{cnsigma}`, full lower-triangular `2n × 2n` matrix)**:
   `fullLowerTriSum` maps the valid 2-step east walk `twoEastWalk` (`x = ![1, 1, 0, 0]`) to
   `|σ_3| = 2 > 1`, violating `(σ_1, σ_3) ∈ [-1, 1]^2` (`fullLowerTriSum_violates_box`), whereas
   the block-diagonal `partialSumFun` satisfies `sigmaBoxPred 2 2` (`partialSumFun_twoEast_box`).
2. **Section 3.1 (Eq. (`\ref{psi}`), omitting `l = j` from the box product)**:
   At `d = 2, n = 2, (j, k) = (1, 2)`, omitting both `l = 1` and `l = 2` leaves `literalPsi12`
   unconstrained in `σ_1 ∈ ℝ²` and hence non-integrable (`not_integrable_literalPsi12`).
3. **Section 3.2 (Eq. (`\ref{cncovol}`), un-dilated `δ = 0` boundary mollifier loss)**:
   At `d = 2, n = 1, δ = 0`, for every `0 < ε < 1 / 3`, radial mollification vanishes on all
   non-unit lattice points (`mollifyComplex_psiProd_two_one_zero_of_sq_ne_one`) and has real part
   at most `1 / 2` on each of the four unit lattice points
   (`mollifyComplex_psiProd_two_one_zero_re_le_half`), so the mollified Poisson sum has real part
   at most `2 < 4 = c_2(1)` (`undilated_mollified_poisson_sum_le_two`,
   `undilated_mollified_poisson_sum_lt_sawCount`).
4. **Section 3.3 (Lemma `\ref{fourier}` & Proposition `\ref{fourierprop}`, missing `4 = 2^2`
   factor and `j = 0` vanishing)**:
   `𝓕 (psiFactor 2 2 0 1 2) 0 = 3π ≠ 3π/4` and `𝓕 (psiFactor 2 2 0 0 1) 0 = 12π ≠ 0`.
5. **Section 1.3 (Theorem `\ref{maind}`, `d = 3` missing `R^(d/2)` radius exponent)**:
   At `d = 3, R = 2` and `ξ = (1/8, 0, 0)`, `ballIndicatorFourier 3 2 ξ = 256 / π²`, whereas the
   linear-radius formula gives `256 / (√2 · π²) ≠ 256 / π²`.
6. **Section 1.3 (Theorem `\ref{main}`, omitting `j = 0` pairs)**:
   At `d = 2, n = 2`, the non-self-avoiding configuration `degenerateSigma` (`σ_1 = σ_0 = (0, 0)`,
   `σ_2 = (1, 0)`) satisfies `psiFactor 2 2 0 1 2 = 1` while `psiFactor 2 2 0 0 1 = 0` and
   `psiProd 2 2 0 = 0`.

## Main declarations

- `fullLowerTriSum`, `twoEastWalk`, `twoEastWalk_step_properties`,
  `fullLowerTriSum_twoEast_apply`, `fullLowerTriSum_violates_box`, `partialSumFun_twoEast_box`.
- `literalPsi12`, `not_integrable_literalPsi12`.
- `psiProd_two_one_zero_eq`, `mollifyComplex_psiProd_two_one_zero_of_sq_ne_one`,
  `mollifyComplex_psiProd_two_one_zero_re_le_half`, `undilated_mollified_poisson_sum_le_two`,
  `undilated_mollified_poisson_sum_lt_sawCount`.
- `fourierIntegral_psiFactor_two_two_one_two_zero`,
  `fourierIntegral_psiFactor_two_two_one_two_zero_ne_paper`,
  `fourierIntegral_psiFactor_two_two_zero_one_zero`,
  `fourierIntegral_psiFactor_two_two_zero_one_zero_ne_zero`.
- `witnessFreqThree`, `norm_witnessFreqThree`, `witnessFreqThree_ne_zero`,
  `ballIndicatorFourier_three_two_eval`, `fourierIntegral_ball_three_two_eval`,
  `linearRadiusFormula_three_two_eval`, `linearRadiusFormula_three_two_ne_exact`.
- `degenerateSigma`, `degenerateSigma_not_injective`, `psiFactor_one_two_degenerateSigma`,
  `prod_pos_left_psiFactor_degenerateSigma`, `psiFactor_zero_one_degenerateSigma`,
  `psiProd_degenerateSigma`.

## Source correspondence

- `main.tex` (`arXiv:2504.13093v2`): lines 204–236
  (Theorems `\ref{main}`, `\ref{maind}`), lines 316–361 (Lemma `\ref{cnsigma}`), lines 398–406
  (Eq. (`\ref{psi}`)), lines 407–430 (Eq. (`\ref{cncovol}`)), and lines 432–458 (Proposition
  `\ref{fourierprop}`, Lemma `\ref{fourier}`).

## Formalization Notes

All six items correspond to the entries in `README.md#formalization-notes` for
`arXiv:2504.13093v2`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13093

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal FourierTransform Real RealInnerProductSpace SchwartzMap

/-! ### Part 1: Section 3.1 Lemma `\ref{cnsigma}` Full Lower-Triangular Matrix -/

/-- Literal full lower-triangular `2n × 2n` partial-sum map `σ_i = ∑_{j ≤ i} x_j` as displayed in
Section 3.1 (Lemma `\ref{cnsigma}`) of `arXiv:2504.13093v2`. -/
def fullLowerTriSum (n : ℕ) (x : Fin (2 * n) → ℤ) (i : Fin (2 * n)) : ℤ :=
  ∑ j : Fin (2 * n), if j.val ≤ i.val then x j else 0

/-- Definitional unfolding of `fullLowerTriSum`. -/
@[simp]
theorem fullLowerTriSum_apply (n : ℕ) (x : Fin (2 * n) → ℤ) (i : Fin (2 * n)) :
    fullLowerTriSum n x i = ∑ j : Fin (2 * n), if j.val ≤ i.val then x j else 0 :=
  rfl

/-- Genuine 2-step self-avoiding walk on $\mathbb{Z}^2$ taking two consecutive east steps:
`(0, 0) → (1, 0) → (2, 0)`. -/
def twoEastWalk : Combinatorics.SelfAvoidingWalk 2 2 where
  toFun k a := if a = 0 then (k : ℤ) else 0
  start_eq := by funext a; split_ifs <;> simp
  step_unit i := by simp [Fin.sum_univ_two]
  injective j k h := by
    have h0 := congrFun h 0
    simp only [reduceIte] at h0
    exact Fin.ext (by omega)

/-- The step vector `![1, 1, 0, 0]` encodes the step displacements of `twoEastWalk`, satisfies
`x_i * x_{i+2} = 0` for `i : Fin 2`, and satisfies `‖x‖_∞ ≤ 1`. -/
theorem twoEastWalk_step_properties :
    (∀ (a i : Fin 2),
      (![1, 1, 0, 0] : Fin 4 → ℤ) ⟨2 * a.val + i.val, by omega⟩ = twoEastWalk.stepVector i a) ∧
    (∀ i : Fin 2,
      (![1, 1, 0, 0] : Fin 4 → ℤ) ⟨i.val, by omega⟩ *
        (![1, 1, 0, 0] : Fin 4 → ℤ) ⟨i.val + 2, by omega⟩ = 0) ∧
    (∀ j : Fin 4, |((![1, 1, 0, 0] : Fin 4 → ℤ) j)| ≤ 1) := by
  refine ⟨fun a i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · fin_cases a <;> fin_cases i <;> decide
  · fin_cases i <;> decide
  · fin_cases j <;> decide

/-- Under the literal full lower-triangular partial-sum map, `![1, 1, 0, 0]` maps coordinate `2`
(1-indexed `σ_{1+n} = σ_3`) to `2`. -/
theorem fullLowerTriSum_twoEast_apply :
    fullLowerTriSum 2 ![1, 1, 0, 0] ⟨2, by decide⟩ = 2 := by
  decide

/-- Counterexample to the literal full lower-triangular matrix in Lemma `\ref{cnsigma}`: for the
valid 2-step east walk `x = ![1, 1, 0, 0]`, `|fullLowerTriSum 2 x 2| = 2 > 1`, violating the
claimed bound `(σ_1, σ_3) ∈ [-1, 1]^2`. -/
theorem fullLowerTriSum_violates_box :
    |fullLowerTriSum 2 ![1, 1, 0, 0] ⟨2, by decide⟩| = 2 ∧
      (1 : ℤ) < |fullLowerTriSum 2 ![1, 1, 0, 0] ⟨2, by decide⟩| := by
  rw [fullLowerTriSum_twoEast_apply]; norm_num

/-- The repaired block-diagonal transform `partialSumFun` applied to `twoEastWalk` satisfies
`sigmaBoxPred 2 2`. -/
theorem partialSumFun_twoEast_box :
    sigmaBoxPred 2 2 (partialSumFun fun p : Fin 2 × Fin 2 ↦ twoEastWalk.stepVector p.2 p.1) := by
  intro a l; fin_cases a <;> fin_cases l <;> decide

/-! ### Part 2: Section 3.1 Eq. (`\ref{psi}`) Omitting `l = j` from the Box Product -/

/-- Literal factor $\psi_{1,2}$ at `d = 2, n = 2` when both `l = 1` and `l = 2` are omitted from
the box product in Eq. (`\ref{psi}`) of `arXiv:2504.13093v2`, leaving an empty box product. -/
noncomputable def literalPsi12 (σ : EuclideanLatticeConfig 2 2) : ℂ :=
  (annulusSet 2 (1 / 2) 1).indicator (fun _ ↦ (1 : ℂ)) (sigmaVec σ 2 - sigmaVec σ 1)

/-- Definitional unfolding of `literalPsi12`. -/
theorem literalPsi12_def (σ : EuclideanLatticeConfig 2 2) :
    literalPsi12 σ =
      (annulusSet 2 (1 / 2) 1).indicator (fun _ ↦ (1 : ℂ)) (sigmaVec σ 2 - sigmaVec σ 1) :=
  rfl

private def sumFinTwoEquivProd : Fin 2 ⊕ Fin 2 ≃ Fin 2 × Fin 2 where
  toFun
    | Sum.inl a => (a, 0)
    | Sum.inr a => (a, 1)
  invFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  left_inv x := by cases x <;> simp
  right_inv p := by rcases p with ⟨a, l⟩; fin_cases l <;> rfl

private def pairConfigEquiv :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanLatticeConfig 2 2 where
  toFun p := (WithLp.equiv 2 (Fin 2 × Fin 2 → ℝ)).symm fun q ↦ if q.2 = 0 then p.1 q.1 else p.2 q.1
  invFun x := (sigmaSlice x 0, sigmaSlice x 1)
  left_inv p := by ext a <;> rfl
  right_inv x := by ext ⟨a, l⟩; fin_cases l <;> rfl
  measurable_toFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 × Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun ⟨a, l⟩ ↦ by
        fin_cases l
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) a).measurable.comp measurable_fst
        · exact (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) a).measurable.comp measurable_snd)
  measurable_invFun :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
      (measurable_pi_iff.mpr fun a ↦
        (PiLp.continuous_apply 2 (fun _ : Fin 2 × Fin 2 ↦ ℝ) (a, 0)).measurable)).prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun a ↦
          (PiLp.continuous_apply 2 (fun _ : Fin 2 × Fin 2 ↦ ℝ) (a, 1)).measurable))

private lemma volume_preserving_pairConfigEquiv :
    MeasurePreserving pairConfigEquiv volume volume := by
  let e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanLatticeConfig 2 2 :=
    (MeasurableEquiv.prodCongr
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm).trans
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm.trans
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin 2 × Fin 2 ↦ ℝ) sumFinTwoEquivProd).trans
          (MeasurableEquiv.toLp 2 (Fin 2 × Fin 2 → ℝ))))
  have heq : e = pairConfigEquiv := by
    ext ⟨u, v⟩ ⟨a, l⟩
    fin_cases l
    · change (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm
        (u.ofLp, v.ofLp) (sumFinTwoEquivProd.symm (a, 0)) = u.ofLp a
      rfl
    · change (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm
        (u.ofLp, v.ofLp) (sumFinTwoEquivProd.symm (a, 1)) = v.ofLp a
      rfl
  rw [← heq]
  have h1 : MeasurePreserving
      (MeasurableEquiv.prodCongr
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm) volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).prod
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2 × Fin 2)).symm.comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin 2 × Fin 2 ↦ ℝ) sumFinTwoEquivProd).comp
      ((volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ)).symm.comp h1))

private lemma volume_annulus_two_half_one_pos :
    0 < (volume : Measure (EuclideanSpace ℝ (Fin 2))) (annulusSet 2 (1 / 2) 1) := by
  let c : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3 / 4, 0]
  have hc_norm : ‖c‖ = 3 / 4 := by
    have hsq : ‖c‖ ^ 2 = (3 / 4 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [c]
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg c), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)] at h
  have hsub : Metric.ball c (1 / 8) ⊆ annulusSet 2 (1 / 2) 1 := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    rw [mem_annulusSet_iff]
    have h1 : ‖w‖ ≤ ‖c‖ + ‖w - c‖ := by simpa using norm_add_le c (w - c)
    have h2 : ‖c‖ ≤ ‖w‖ + ‖w - c‖ := by
      have h := norm_add_le w (c - w); rwa [add_sub_cancel, norm_sub_rev] at h
    constructor <;> linarith
  exact (Metric.measure_ball_pos volume c (by norm_num)).trans_le (measure_mono hsub)

/-- Counterexample to Eq. (`\ref{psi}`) of `arXiv:2504.13093v2`: omitting the `l = j` box factor
leaves `literalPsi12` invariant in `σ_1 ∈ ℝ²`, so it is not Lebesgue integrable on `ℝ⁴`. -/
theorem not_integrable_literalPsi12 :
    ¬ Integrable literalPsi12 volume := by
  intro hint
  let Ψ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ≃ᵐ EuclideanLatticeConfig 2 2 :=
    pairConfigEquiv.trans (partialSumEuclideanEquiv 2 2).toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving Ψ volume volume :=
    (volume_preserving_partialSum 2 2).comp volume_preserving_pairConfigEquiv
  have hcomp : Integrable (literalPsi12 ∘ Ψ) volume :=
    (hmp.integrable_comp_emb Ψ.measurableEmbedding).mpr hint
  have hfun : literalPsi12 ∘ Ψ =
      (Set.univ ×ˢ annulusSet 2 (1 / 2) 1).indicator (fun _ ↦ (1 : ℂ)) := by
    ext ⟨u, v⟩
    change literalPsi12 (partialSumEuclideanEquiv 2 2 (pairConfigEquiv (u, v))) = _
    have hslice : sigmaSlice (pairConfigEquiv (u, v)) 1 = v := rfl
    have hsub : sigmaVec (partialSumEuclideanEquiv 2 2 (pairConfigEquiv (u, v))) 2 -
        sigmaVec (partialSumEuclideanEquiv 2 2 (pairConfigEquiv (u, v))) 1 = v := by
      simpa [hslice] using sigmaVec_partialSumEuclideanEquiv_sub 2 2 (pairConfigEquiv (u, v)) 1
    rw [literalPsi12_def, hsub]
    by_cases hv : v ∈ annulusSet 2 (1 / 2) 1
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ u) hv)]
    · rw [Set.indicator_of_notMem hv,
        Set.indicator_of_notMem (fun h ↦ hv (Set.mem_prod.mp h).2)]
  rw [hfun] at hcomp
  have hfin : (volume : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
      (Set.univ ×ˢ annulusSet 2 (1 / 2) 1) < ⊤ := by
    have hlint := hcomp.hasFiniteIntegral
    have hnorm : ∀ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ‖(Set.univ ×ˢ annulusSet 2 (1 / 2) 1).indicator (fun _ ↦ (1 : ℂ)) p‖ₑ =
          (Set.univ ×ˢ annulusSet 2 (1 / 2) 1).indicator (fun _ ↦ (1 : ℝ≥0∞)) p := fun p ↦ by
      by_cases hp : p ∈ Set.univ ×ˢ annulusSet 2 (1 / 2) 1
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp]; simp
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp]; simp
    simp_rw [HasFiniteIntegral, hnorm] at hlint
    rwa [lintegral_indicator (MeasurableSet.univ.prod (measurableSet_annulusSet 2 _ _)),
      setLIntegral_const, one_mul] at hlint
  have hvol_univ : (volume : Measure (EuclideanSpace ℝ (Fin 2))) Set.univ = ⊤ := by
    have h := (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
      (s := (Set.univ : Set (Fin 2 → ℝ))) MeasurableSet.univ.nullMeasurableSet
    rw [Set.preimage_univ] at h
    rw [h]
    change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) Set.univ = ⊤
    rw [Measure.pi_univ, Fin.prod_univ_two, Real.volume_univ, ENNReal.top_mul_top]
  rw [Measure.volume_eq_prod, Measure.prod_prod, hvol_univ,
    ENNReal.top_mul volume_annulus_two_half_one_pos.ne'] at hfin
  exact lt_irrefl ⊤ hfin

/-! ### Part 3: Section 3.2 Eq. (`\ref{cncovol}`) Un-dilated `δ = 0` Boundary Mollifier Loss -/

private lemma norm_sigmaSlice_zero_eq (σ : EuclideanLatticeConfig 2 1) :
    ‖sigmaSlice σ 0‖ = ‖σ‖ := by
  have hsq : ‖sigmaSlice σ 0‖ ^ 2 = ‖σ‖ ^ 2 := by
    rw [norm_sq_sigmaSlice, EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]; simp
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h

/-- At `d = 2, n = 1, δ = 0`, `psiProd 2 1 0` reduces to the radial annulus indicator on
`sigmaSlice σ 0`. -/
theorem psiProd_two_one_zero_eq (σ : EuclideanLatticeConfig 2 1) :
    psiProd 2 1 0 σ =
      (annulusSet 2 (1 / 2) 1).indicator (fun _ ↦ (1 : ℂ)) (sigmaSlice σ 0) := by
  rw [psiProd_def]
  let p₀ : OrderedPair 1 := ⟨(0, 1), by decide⟩
  have huniv : (Finset.univ : Finset (OrderedPair 1)) = {p₀} := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    rcases p with ⟨⟨j, k⟩, hjk⟩
    fin_cases j <;> fin_cases k <;> first | rfl | exact absurd hjk (by decide)
  rw [huniv, Finset.prod_singleton, psiFactor_def]
  have h01 : (0 : Fin 2) < 1 := by decide
  simp only [p₀, h01, reduceIte, sub_zero, add_zero, sigmaVec_zero, Fin.prod_univ_one]
  have h1 : sigmaVec σ 1 = sigmaSlice σ 0 := sigmaVec_succ σ 0
  rw [h1, show ((1 : Fin 2) : ℝ) - ((0 : Fin 2) : ℝ) = 1 by norm_num,
    show (0 : Fin 1).succ = (1 : Fin 2) from rfl]
  simp

private lemma norm_sq_latticePt_two_one (z : IntegerLatticeConfig 2 1) :
    ‖latticePt z‖ ^ 2 = ((z (0, 0) ^ 2 + z (1, 0) ^ 2 : ℤ) : ℝ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]; simp

/-- For every `0 < ε < 1 / 3` and every non-unit integer lattice point `z` in `ℤ²`, the radial
mollification of `psiProd 2 1 0` vanishes identically at `latticePt z`. -/
theorem mollifyComplex_psiProd_two_one_zero_of_sq_ne_one (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 3)
    (z : IntegerLatticeConfig 2 1) (hz : z (0, 0) ^ 2 + z (1, 0) ^ 2 ≠ 1) :
    mollifyComplex (EuclideanLatticeConfig 2 1) ε hε0 (psiProd 2 1 0) (latticePt z) = 0 := by
  let S : ℤ := z (0, 0) ^ 2 + z (1, 0) ^ 2
  have hS_nonneg : 0 ≤ S := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hnorm_sq : ‖latticePt z‖ ^ 2 = (S : ℝ) := norm_sq_latticePt_two_one z
  have hvanish : ∀ y ∈ Metric.ball (latticePt z) ε, psiProd 2 1 0 y = 0 := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    rw [psiProd_two_one_zero_eq]
    refine Set.indicator_of_notMem (fun hmem ↦ ?_) _
    rw [mem_annulusSet_iff, norm_sigmaSlice_zero_eq] at hmem
    rcases (by omega : S = 0 ∨ 2 ≤ S) with hS0 | hS2
    · have hz0 : latticePt z = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by simp [hnorm_sq, hS0]))
      rw [hz0, sub_zero] at hy; linarith [hmem.1]
    · have hge2 : (2 : ℝ) ≤ ‖latticePt z‖ ^ 2 := by rw [hnorm_sq]; exact_mod_cast hS2
      have htri : ‖latticePt z‖ ≤ ‖y‖ + ‖y - latticePt z‖ := by
        have h := norm_add_le y (latticePt z - y); rwa [add_sub_cancel, norm_sub_rev] at h
      have hlt : ‖latticePt z‖ < 4 / 3 := by linarith [hmem.2]
      nlinarith [norm_nonneg (latticePt z)]
  have hz_zero : psiProd 2 1 0 (latticePt z) = 0 := hvanish (latticePt z) (Metric.mem_ball_self hε0)
  rw [mollifyComplex_eq_of_eq_on_ball (EuclideanLatticeConfig 2 1) ε hε0
    (fun y hy ↦ (hvanish y hy).trans hz_zero.symm), hz_zero]

/-- At each unit lattice point `z` with `z (0, 0)^2 + z (1, 0)^2 = 1`, the radial mollification of
the un-dilated annulus indicator `psiProd 2 1 0` has real part at most `1 / 2` for every `ε > 0`.
-/
theorem mollifyComplex_psiProd_two_one_zero_re_le_half (ε : ℝ) (hε0 : 0 < ε)
    (z : IntegerLatticeConfig 2 1) (hz : z (0, 0) ^ 2 + z (1, 0) ^ 2 = 1) :
    (mollifyComplex (EuclideanLatticeConfig 2 1) ε hε0 (psiProd 2 1 0) (latticePt z)).re ≤
      1 / 2 := by
  let E := EuclideanLatticeConfig 2 1
  let x₀ : E := latticePt z
  let η : E → ℝ := (radialBump E ε hε0).normed volume
  have hx₀_norm : ‖x₀‖ = 1 := by
    have hsq : ‖x₀‖ ^ 2 = 1 := by rw [norm_sq_latticePt_two_one z, hz]; norm_num
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg x₀), Real.sqrt_one] at h
  have hη_int : Integrable η volume := (radialBump E ε hε0).integrable_normed
  have hη_nonneg : ∀ u : E, 0 ≤ η u := fun u ↦ (radialBump E ε hε0).nonneg_normed u
  have hη_neg : ∀ u : E, η (-u) = η u := fun u ↦ (radialBump E ε hε0).normed_neg u
  let H : Set E := {u : E | (0 : ℝ) < ⟪u, x₀⟫}
  let Hneg : Set E := {u : E | ⟪u, x₀⟫ < (0 : ℝ)}
  have hH_int : Integrable (H.indicator η) volume :=
    hη_int.indicator
      (isOpen_lt continuous_const (continuous_id.inner continuous_const)).measurableSet
  have hHneg_int : Integrable (Hneg.indicator η) volume :=
    hη_int.indicator
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const).measurableSet
  have hH_symm : ∫ u : E, Hneg.indicator η u = ∫ u : E, H.indicator η u := by
    rw [← MeasureTheory.integral_neg_eq_self (H.indicator η) volume]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    have hmem : -u ∈ H ↔ u ∈ Hneg := by simp [H, Hneg, inner_neg_left]
    by_cases hu : u ∈ Hneg
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu), hη_neg]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]
  have hH_half : ∫ u : E, H.indicator η u ≤ 1 / 2 := by
    have hsum_le : ∀ u : E, H.indicator η u + Hneg.indicator η u ≤ η u := fun u ↦ by
      by_cases h1 : u ∈ H
      · have h2 : u ∉ Hneg := fun h2 ↦ by
          change 0 < ⟪u, x₀⟫ at h1; change ⟪u, x₀⟫ < 0 at h2; linarith
        simp [h1, h2]
      · by_cases h2 : u ∈ Hneg <;> simp [h1, h2, hη_nonneg u]
    have hint_le : ∫ u : E, (H.indicator η u + Hneg.indicator η u) ≤ ∫ u : E, η u :=
      integral_mono (hH_int.add hHneg_int) hη_int hsum_le
    rw [integral_add hH_int hHneg_int, hH_symm, (radialBump E ε hε0).integral_normed] at hint_le
    linarith
  have hconv_shift : mollifyComplex E ε hε0 (psiProd 2 1 0) x₀ =
      ∫ u : E, complexMollifier E ε hε0 u * psiProd 2 1 0 (x₀ - u) := by
    rw [mollifyComplex_def]
    have h := MeasureTheory.integral_sub_left_eq_self
      (fun u : E ↦ complexMollifier E ε hε0 u * psiProd 2 1 0 (x₀ - u)) volume x₀
    simpa [sub_sub_cancel] using h
  have hprod_int : Integrable
      (fun u : E ↦ complexMollifier E ε hε0 u * psiProd 2 1 0 (x₀ - u)) volume := by
    have hmeas_c : AEStronglyMeasurable
        (fun u : E ↦ complexMollifier E ε hε0 u * psiProd 2 1 0 (x₀ - u)) volume :=
      (contDiff_complexMollifier E ε hε0).continuous.aestronglyMeasurable.mul
        ((measurable_psiProd 2 1 0).comp
          (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
    refine hη_int.mono' hmeas_c (.of_forall fun u ↦ ?_)
    rw [norm_mul, complexMollifier_def, Complex.norm_real, Real.norm_of_nonneg (hη_nonneg u)]
    exact mul_le_of_le_one_right (hη_nonneg u) (norm_psiProd_le_one 2 1 0 (x₀ - u))
  have hre_eq : (mollifyComplex E ε hε0 (psiProd 2 1 0) x₀).re =
      ∫ u : E, η u * (psiProd 2 1 0 (x₀ - u)).re := by
    rw [hconv_shift]
    change Complex.reCLM (∫ u : E, complexMollifier E ε hε0 u * psiProd 2 1 0 (x₀ - u)) = _
    rw [← Complex.reCLM.integral_comp_comm hprod_int]
    exact integral_congr_ae
      (.of_forall fun u ↦ by simp [Complex.reCLM_apply, complexMollifier_def, η])
  have hre_int : Integrable (fun u : E ↦ η u * (psiProd 2 1 0 (x₀ - u)).re) volume :=
    (Complex.reCLM.integrable_comp hprod_int).congr
      (.of_forall fun u ↦ by simp [Complex.reCLM_apply, complexMollifier_def, η])
  have hae_ne : ∀ᵐ u : E ∂volume, u ≠ 0 := by
    have : Nontrivial E := ⟨⟨x₀, 0, by rw [← norm_ne_zero_iff, hx₀_norm]; norm_num⟩⟩
    rw [ae_iff]; simp
  have hae_le : ∀ᵐ u : E ∂volume, η u * (psiProd 2 1 0 (x₀ - u)).re ≤ H.indicator η u := by
    filter_upwards [hae_ne] with u hu
    by_cases hmem : u ∈ H
    · rw [Set.indicator_of_mem hmem]
      have hle1 : (psiProd 2 1 0 (x₀ - u)).re ≤ 1 := by
        rcases psiProd_eq_zero_or_one 2 1 0 (x₀ - u) with h | h <;> simp [h]
      exact mul_le_of_le_one_right (hη_nonneg u) hle1
    · rw [Set.indicator_of_notMem hmem]
      have hin : ⟪u, x₀⟫ ≤ 0 := not_lt.mp hmem
      have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
      have hsq_gt : 1 < ‖x₀ - u‖ ^ 2 := by
        rw [norm_sub_sq_real, hx₀_norm, one_pow, real_inner_comm]; linarith
      have hnorm_gt : 1 < ‖x₀ - u‖ := by nlinarith [norm_nonneg (x₀ - u)]
      have hzero : psiProd 2 1 0 (x₀ - u) = 0 := by
        rw [psiProd_two_one_zero_eq]
        refine Set.indicator_of_notMem (fun h ↦ ?_) _
        rw [mem_annulusSet_iff, norm_sigmaSlice_zero_eq] at h; linarith [h.2]
      simp [hzero]
  rw [hre_eq]
  exact (integral_mono_ae hre_int hH_int hae_le).trans hH_half

private noncomputable def latticeEquiv21 :
    IntegerLatticeConfig 2 1 ≃
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2 × Fin 1) ℝ).toBasis) :=
  ((EuclideanSpace.basisFun (Fin 2 × Fin 1) ℝ).toBasis.restrictScalars ℤ).equivFun.symm.toEquiv

private lemma coe_latticeEquiv21 (z : IntegerLatticeConfig 2 1) :
    ((latticeEquiv21 z :
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin 2 × Fin 1) ℝ).toBasis)) :
      EuclideanLatticeConfig 2 1) = latticePt z := by
  let o := EuclideanSpace.basisFun (Fin 2 × Fin 1) ℝ
  apply o.repr.injective
  refine PiLp.ext fun i ↦ ?_
  rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ,
    ← Module.Basis.equivFun_apply]
  change (((o.toBasis.restrictScalars ℤ).equivFun
    ((o.toBasis.restrictScalars ℤ).equivFun.symm z) i : ℤ) : ℝ) = latticePt z i
  rw [LinearEquiv.apply_symm_apply, latticePt_apply]

private lemma tsum_mollifyComplex_eq_tsum_fourier_two_one (ε : ℝ) (hε0 : 0 < ε) :
    (∑' z : IntegerLatticeConfig 2 1,
      mollifyComplex (EuclideanLatticeConfig 2 1) ε hε0 (psiProd 2 1 0) (latticePt z)) =
      ∑' v : IntegerLatticeConfig 2 1,
        𝓕 (complexMollifier (EuclideanLatticeConfig 2 1) ε hε0) (latticePt v) *
          𝓕 (psiProd 2 1 0) (latticePt v) := by
  let E := EuclideanLatticeConfig 2 1
  let o := EuclideanSpace.basisFun (Fin 2 × Fin 1) ℝ
  have hcf := hasCompactSupport_psiProd 2 1 0 le_rfl
  have hf := integrable_psiProd 2 1 0 le_rfl
  let g := mollifySchwartz E ε hε0 hcf hf
  have hpoisson := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis g o 0
  rw [← o.coe_toBasis, ← latticeEquiv21.tsum_eq] at hpoisson
  rw [(latticeEquiv21.tsum_eq fun m : Submodule.span ℤ (Set.range o.toBasis) ↦
    𝓕 (g : E → ℂ) m * Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : E), (m : E)⟫)).symm]
    at hpoisson
  have hlhs : (∑' z : IntegerLatticeConfig 2 1, g (0 + (latticeEquiv21 z : E))) =
      ∑' z : IntegerLatticeConfig 2 1, mollifyComplex E ε hε0 (psiProd 2 1 0) (latticePt z) :=
    tsum_congr fun z ↦ by rw [zero_add, coe_latticeEquiv21, mollifySchwartz_apply]
  have hrhs : (∑' v : IntegerLatticeConfig 2 1, 𝓕 (g : E → ℂ) (latticeEquiv21 v) *
      Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : E), (latticeEquiv21 v : E)⟫)) =
      ∑' v : IntegerLatticeConfig 2 1,
        𝓕 (complexMollifier E ε hε0) (latticePt v) * 𝓕 (psiProd 2 1 0) (latticePt v) :=
    tsum_congr fun v ↦ by
      rw [coe_latticeEquiv21, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
        mul_one]
      exact fourierIntegral_mollifyComplex E ε hε0 hf (latticePt v)
  exact hlhs.symm.trans (hpoisson.trans hrhs)

private def unitLattice21 : Finset (IntegerLatticeConfig 2 1) :=
  (Fintype.piFinset (fun _ : Fin 2 × Fin 1 ↦ Finset.Icc (-1 : ℤ) 1)).filter
    (fun z ↦ z (0, 0) ^ 2 + z (1, 0) ^ 2 = 1)

private lemma mem_unitLattice21_iff (z : IntegerLatticeConfig 2 1) :
    z ∈ unitLattice21 ↔ z (0, 0) ^ 2 + z (1, 0) ^ 2 = 1 := by
  simp only [unitLattice21, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun hz ↦ ⟨fun ⟨a, l⟩ ↦ ?_, hz⟩⟩
  fin_cases a <;> fin_cases l
  · change -1 ≤ z (0, 0) ∧ z (0, 0) ≤ 1; constructor <;> nlinarith [sq_nonneg (z (1, 0))]
  · change -1 ≤ z (1, 0) ∧ z (1, 0) ≤ 1; constructor <;> nlinarith [sq_nonneg (z (0, 0))]

/-- Counterexample to Eq. (`\ref{cncovol}`) of `arXiv:2504.13093v2` at `δ = 0`: for every
`0 < ε < 1 / 3`, the real part of the mollified Poisson sum for `psiProd 2 1 0` is at most `2`. -/
theorem undilated_mollified_poisson_sum_le_two (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    (∑' v : IntegerLatticeConfig 2 1,
      𝓕 (complexMollifier (EuclideanLatticeConfig 2 1) ε hε0) (latticePt v) *
        𝓕 (psiProd 2 1 0) (latticePt v)).re ≤ 2 := by
  rw [← tsum_mollifyComplex_eq_tsum_fourier_two_one ε hε0]
  have htsum : (∑' z : IntegerLatticeConfig 2 1,
      mollifyComplex (EuclideanLatticeConfig 2 1) ε hε0 (psiProd 2 1 0) (latticePt z)) =
      ∑ z ∈ unitLattice21,
        mollifyComplex (EuclideanLatticeConfig 2 1) ε hε0 (psiProd 2 1 0) (latticePt z) :=
    tsum_eq_sum fun z hz ↦
      mollifyComplex_psiProd_two_one_zero_of_sq_ne_one ε hε0 hε1 z
        ((mem_unitLattice21_iff z).not.mp hz)
  have hcard : unitLattice21.card = 4 := by decide
  rw [htsum, Complex.re_sum]
  calc ∑ z ∈ unitLattice21,
        (mollifyComplex (EuclideanLatticeConfig 2 1) ε hε0 (psiProd 2 1 0) (latticePt z)).re
      ≤ ∑ _ ∈ unitLattice21, (1 / 2 : ℝ) :=
        Finset.sum_le_sum fun z hz ↦
          mollifyComplex_psiProd_two_one_zero_re_le_half ε hε0 z ((mem_unitLattice21_iff z).mp hz)
    _ = 2 := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; norm_num

/-- Strict loss in Eq. (`\ref{cncovol}`) at `d = 2, n = 1, δ = 0`: for every `0 < ε < 1 / 3`,
the real part of the mollified Poisson sum is strictly less than `4 = Combinatorics.sawCount 2 1`.
-/
theorem undilated_mollified_poisson_sum_lt_sawCount (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    (∑' v : IntegerLatticeConfig 2 1,
      𝓕 (complexMollifier (EuclideanLatticeConfig 2 1) ε hε0) (latticePt v) *
        𝓕 (psiProd 2 1 0) (latticePt v)).re < (Combinatorics.sawCount 2 1 : ℝ) := by
  have hle := undilated_mollified_poisson_sum_le_two ε hε0 hε1
  rw [Combinatorics.sawCount_one 2]; norm_num at hle ⊢; linarith

/-! ### Part 4: Section 3.3 Missing `2^d` Box Factor and `j = 0` Vanishing -/

/-- Exact origin Fourier evaluation of `psiFactor 2 2 0 1 2`: `𝓕 (psiFactor 2 2 0 1 2) 0 = 3π`,
carrying the box width factor `(2 · 1)^2 = 4`. -/
theorem fourierIntegral_psiFactor_two_two_one_two_zero :
    𝓕 (psiFactor 2 2 0 1 2) 0 = ((3 * Real.pi : ℝ) : ℂ) := by
  have h12 : (1 : Fin 3) < 2 := by decide
  rw [fourierIntegral_psiFactor_two_zero 2 h12 0,
    ite_eq_left (by ext a; rfl : sigmaSlice (0 : EuclideanLatticeConfig 2 2) (upperIndex h12) = 0),
    Fin.prod_univ_two]
  have h0ne : (0 : Fin 2).succ ≠ (2 : Fin 3) := by decide
  have h1eq : (1 : Fin 2).succ = (2 : Fin 3) := by decide
  simp only [h0ne, h1eq, reduceIte, shiftedFreq_apply_zero, mul_zero, Real.sinc_zero, mul_one,
    Fin.val_zero, Nat.cast_zero, Fin.val_two, Fin.val_one, Nat.cast_ofNat, Nat.cast_one]
  rw [← Complex.ofReal_mul]; congr 1; ring

/-- Counterexample to the missing `4 = 2^2` factor in Lemma `\ref{fourier}` and Proposition
`\ref{fourierprop}` of `arXiv:2504.13093v2`: using `j^2 = 1` instead of `(2 j)^2 = 4` evaluates
to `3π / 4 ≠ 3π = 𝓕 (psiFactor 2 2 0 1 2) 0`. -/
theorem fourierIntegral_psiFactor_two_two_one_two_zero_ne_paper :
    𝓕 (psiFactor 2 2 0 1 2) 0 ≠ ((3 * Real.pi / 4 : ℝ) : ℂ) := by
  rw [fourierIntegral_psiFactor_two_two_one_two_zero]
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.ofReal_re] at hre
  linarith [Real.pi_pos]

/-- Exact origin Fourier evaluation of `psiFactor 2 2 0 0 1`: `𝓕 (psiFactor 2 2 0 0 1) 0 = 12π`. -/
theorem fourierIntegral_psiFactor_two_two_zero_one_zero :
    𝓕 (psiFactor 2 2 0 0 1) 0 = ((12 * Real.pi : ℝ) : ℂ) := by
  have h01 : (0 : Fin 3) < 1 := by decide
  rw [fourierIntegral_psiFactor_two_zero 2 h01 0,
    ite_eq_left (by ext a; rfl : sigmaSlice (0 : EuclideanLatticeConfig 2 2) (upperIndex h01) = 0),
    Fin.prod_univ_two]
  have h0eq : (0 : Fin 2).succ = (1 : Fin 3) := by decide
  have h1ne : (1 : Fin 2).succ ≠ (1 : Fin 3) := by decide
  simp only [h0eq, h1ne, reduceIte, shiftedFreq_apply_zero, mul_zero, Real.sinc_zero, mul_one,
    Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, one_mul]
  rw [← Complex.ofReal_mul]; congr 1; ring

/-- Counterexample to substituting `j = 0` into the `j^2 * sinc(...)` formula of Proposition
`\ref{fourierprop}` of `arXiv:2504.13093v2`: `𝓕 (psiFactor 2 2 0 0 1) 0 = 12π ≠ 0`. -/
theorem fourierIntegral_psiFactor_two_two_zero_one_zero_ne_zero :
    𝓕 (psiFactor 2 2 0 0 1) 0 ≠ 0 := by
  rw [fourierIntegral_psiFactor_two_two_zero_one_zero]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

/-! ### Part 5: Theorem `\ref{maind}` (`d = 3`) Missing `R^(d/2)` Radius Exponent -/

/-- Witness frequency `ξ = (1/8, 0, 0) ∈ EuclideanSpace ℝ (Fin 3)` for the `d = 3, R = 2`
radius-exponent counterexample, satisfying `‖ξ‖ = 1 / 8` and `2π · 2 · ‖ξ‖ = π / 2`. -/
noncomputable def witnessFreqThree : EuclideanSpace ℝ (Fin 3) :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 / 8, 0, 0]

/-- Euclidean norm of `witnessFreqThree`: `‖witnessFreqThree‖ = 1 / 8`. -/
theorem norm_witnessFreqThree : ‖witnessFreqThree‖ = 1 / 8 := by
  have hsq : ‖witnessFreqThree‖ ^ 2 = (1 / 8 : ℝ) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp [witnessFreqThree]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 8)] at h

/-- `witnessFreqThree` is nonzero. -/
theorem witnessFreqThree_ne_zero : witnessFreqThree ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_witnessFreqThree]; norm_num

/-- Exact evaluation of `MeasureTheory.ballIndicatorFourier 3 2` at `witnessFreqThree`:
`256 / π²`. -/
theorem ballIndicatorFourier_three_two_eval :
    MeasureTheory.ballIndicatorFourier 3 2 witnessFreqThree = ((256 / Real.pi ^ 2 : ℝ) : ℂ) := by
  rw [MeasureTheory.ballIndicatorFourier_three (by norm_num : (0 : ℝ) ≤ 2) witnessFreqThree,
    ite_eq_right witnessFreqThree_ne_zero, norm_witnessFreqThree,
    show 2 * Real.pi * 2 * (1 / 8 : ℝ) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, Real.cos_pi_div_two]
  congr 1; field_simp [Real.pi_ne_zero]; ring

/-- Exact Fourier transform of the radius-`2` open Euclidean ball indicator in `ℝ³` at
`witnessFreqThree`: `256 / π²`. -/
theorem fourierIntegral_ball_three_two_eval :
    𝓕 (Set.indicator (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 2) (fun _ ↦ (1 : ℂ)))
      witnessFreqThree = ((256 / Real.pi ^ 2 : ℝ) : ℂ) := by
  rw [MeasureTheory.fourierIntegral_indicator_ball_eq_besselJ (by decide) (by norm_num),
    ballIndicatorFourier_three_two_eval]

/-- Evaluation of the linear-in-`R` formula of Theorem `\ref{maind}` of `arXiv:2504.13093v2`
(omitting the `d / 2 = 3 / 2` exponent on `R = 2`) at `witnessFreqThree`: `256 / (√2 · π²)`. -/
theorem linearRadiusFormula_three_two_eval :
    (2 : ℝ) * Real.besselJ (3 / 2) (2 * Real.pi * 2 * ‖witnessFreqThree‖) /
        ‖witnessFreqThree‖ ^ ((3 : ℝ) / 2) =
      256 / (√2 * Real.pi ^ 2) := by
  have hdef := congrArg Complex.re
    (MeasureTheory.ballIndicatorFourier_of_ne_zero (d := 3) (2 : ℝ) witnessFreqThree_ne_zero)
  rw [ballIndicatorFourier_three_two_eval] at hdef
  simp only [Complex.ofReal_re, Nat.cast_ofNat] at hdef
  rw [show (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * √2 by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by ring, Real.rpow_add two_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]] at hdef
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hmul : √2 * ((2 : ℝ) * Real.besselJ (3 / 2) (2 * Real.pi * 2 * ‖witnessFreqThree‖) /
      ‖witnessFreqThree‖ ^ ((3 : ℝ) / 2)) = 256 / Real.pi ^ 2 := by
    calc √2 * ((2 : ℝ) * Real.besselJ (3 / 2) (2 * Real.pi * 2 * ‖witnessFreqThree‖) /
            ‖witnessFreqThree‖ ^ ((3 : ℝ) / 2))
        = (2 * √2) * Real.besselJ (3 / 2) (2 * Real.pi * 2 * ‖witnessFreqThree‖) /
            ‖witnessFreqThree‖ ^ ((3 : ℝ) / 2) := by ring
      _ = 256 / Real.pi ^ 2 := hdef.symm
  calc (2 : ℝ) * Real.besselJ (3 / 2) (2 * Real.pi * 2 * ‖witnessFreqThree‖) /
          ‖witnessFreqThree‖ ^ ((3 : ℝ) / 2)
      = (256 / Real.pi ^ 2) / √2 := (eq_div_iff hs2).mpr (by rw [mul_comm]; exact hmul)
    _ = 256 / (√2 * Real.pi ^ 2) := by field_simp [hs2, Real.pi_ne_zero]

/-- Counterexample to the missing `R^(d/2)` exponent in Theorem `\ref{maind}` of
`arXiv:2504.13093v2` at `d = 3, R = 2`: the linear-radius expression disagrees with the exact
value `(MeasureTheory.ballIndicatorFourier 3 2 witnessFreqThree).re`. -/
theorem linearRadiusFormula_three_two_ne_exact :
    (2 : ℝ) * Real.besselJ (3 / 2) (2 * Real.pi * 2 * ‖witnessFreqThree‖) /
        ‖witnessFreqThree‖ ^ ((3 : ℝ) / 2) ≠
      (MeasureTheory.ballIndicatorFourier 3 2 witnessFreqThree).re := by
  rw [linearRadiusFormula_three_two_eval, ballIndicatorFourier_three_two_eval, Complex.ofReal_re]
  intro h
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hcross := (div_eq_div_iff (mul_ne_zero hs2 hpi2) hpi2).mp h
  have hfac : (256 * Real.pi ^ 2) * (√2 - 1) = 0 := by linarith
  have hs2_one : √2 = 1 := by
    have hsub := (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero (by norm_num) hpi2)
    linarith
  have hsq : (√2) ^ 2 = (1 : ℝ) ^ 2 := congrArg (· ^ 2) hs2_one
  rw [Real.sq_sqrt two_pos.le, one_pow] at hsq
  norm_num at hsq

/-! ### Part 6: Theorem `\ref{main}` Omitting `j = 0` Pairs (`1 ≤ j < k ≤ n`) -/

/-- Degenerate integer configuration at `d = 2, n = 2` with `σ_1 = (0, 0)` and `σ_2 = (1, 0)`,
revisiting the origin `σ_0 = (0, 0)` at step `1`. -/
def degenerateSigma : IntegerLatticeConfig 2 2
  | (0, 0) => 0
  | (1, 0) => 0
  | (0, 1) => 1
  | (1, 1) => 0

/-- `degenerateSigma` is not self-avoiding: its first vertex equals the origin `σ_0 = (0, 0)`. -/
theorem degenerateSigma_not_injective :
    coordVertexAt (R := ℤ) degenerateSigma 1 = coordVertexAt (R := ℤ) degenerateSigma 0 := by
  funext a; fin_cases a <;> rfl

/-- At `degenerateSigma`, the unique pair `(1, 2)` with `1 ≤ j < k ≤ 2` evaluates to `1`. -/
theorem psiFactor_one_two_degenerateSigma :
    psiFactor 2 2 0 1 2 (latticeEmbed 2 2 degenerateSigma) = 1 := by
  rw [psiFactor_def, ite_eq_left (by decide : (1 : Fin 3) < 2)]
  have hdiff_norm :
      ‖sigmaVec (latticeEmbed 2 2 degenerateSigma) 2 -
        sigmaVec (latticeEmbed 2 2 degenerateSigma) 1‖ = 1 := by
    have hsq : ‖sigmaVec (latticeEmbed 2 2 degenerateSigma) 2 -
        sigmaVec (latticeEmbed 2 2 degenerateSigma) 1‖ ^ 2 = 1 := by
      rw [norm_sq_sigmaVec_sub, Fin.sum_univ_two]
      change (coordVertexAt (WithLp.ofLp (latticeEmbed 2 2 degenerateSigma)) (1 : Fin 2).succ 0 -
          coordVertexAt (WithLp.ofLp (latticeEmbed 2 2 degenerateSigma)) (0 : Fin 2).succ 0) ^ 2 +
        (coordVertexAt (WithLp.ofLp (latticeEmbed 2 2 degenerateSigma)) (1 : Fin 2).succ 1 -
          coordVertexAt (WithLp.ofLp (latticeEmbed 2 2 degenerateSigma)) (0 : Fin 2).succ 1) ^ 2 =
        1
      simp only [coordVertexAt_succ]
      change (((degenerateSigma (0, 1) : ℤ) : ℝ) - ((degenerateSigma (0, 0) : ℤ) : ℝ)) ^ 2 +
        (((degenerateSigma (1, 1) : ℤ) : ℝ) - ((degenerateSigma (1, 0) : ℤ) : ℝ)) ^ 2 = 1
      simp [degenerateSigma]
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h
  have hann : sigmaVec (latticeEmbed 2 2 degenerateSigma) 2 -
      sigmaVec (latticeEmbed 2 2 degenerateSigma) 1 ∈
      annulusSet 2 (1 / 2 - 0) (((2 : Fin 3) : ℝ) - ((1 : Fin 3) : ℝ) + 0) := by
    rw [mem_annulusSet_iff, hdiff_norm]; norm_num
  rw [Set.indicator_of_mem hann, one_mul, Fin.prod_univ_two]
  have h0ne : (0 : Fin 2).succ ≠ (2 : Fin 3) := by decide
  have h1eq : (1 : Fin 2).succ = (2 : Fin 3) := by decide
  simp only [h0ne, h1eq, reduceIte, mul_one, Fin.prod_univ_two]
  have h00 : latticeEmbed 2 2 degenerateSigma (0, 0) ∈
      Set.Icc (-(((0 : Fin 2) : ℝ) + 1 + 0)) (((0 : Fin 2) : ℝ) + 1 + 0) := by
    simp [degenerateSigma]
  have h10 : latticeEmbed 2 2 degenerateSigma (1, 0) ∈
      Set.Icc (-(((0 : Fin 2) : ℝ) + 1 + 0)) (((0 : Fin 2) : ℝ) + 1 + 0) := by
    simp [degenerateSigma]
  rw [Set.indicator_of_mem h00, Set.indicator_of_mem h10, mul_one]

/-- Restricting the product in Theorem `\ref{main}` of `arXiv:2504.13093v2` to pairs with
`1 ≤ j < k ≤ 2` assigns value `1` to the non-self-avoiding configuration `degenerateSigma`. -/
theorem prod_pos_left_psiFactor_degenerateSigma :
    (∏ p : {p : OrderedPair 2 // (0 : Fin 3) < p.1.1},
      psiFactor 2 2 0 p.1.1.1 p.1.1.2 (latticeEmbed 2 2 degenerateSigma)) = 1 := by
  let q₀ : {p : OrderedPair 2 // (0 : Fin 3) < p.1.1} := ⟨⟨(1, 2), by decide⟩, by decide⟩
  have huniv : (Finset.univ : Finset {p : OrderedPair 2 // (0 : Fin 3) < p.1.1}) = {q₀} := by
    ext q
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    rcases q with ⟨⟨⟨j, k⟩, hjk⟩, hj0⟩
    have hj : j = 1 := Fin.ext (by
      change j.val = 1
      have h1 : (0 : ℕ) < j.val := hj0
      have h2 : j.val < k.val := hjk
      have h3 : k.val < 3 := k.isLt
      omega)
    have hk : k = 2 := Fin.ext (by
      change k.val = 2
      have h1 : (0 : ℕ) < j.val := hj0
      have h2 : j.val < k.val := hjk
      have h3 : k.val < 3 := k.isLt
      omega)
    subst hj; subst hk; rfl
  rw [huniv, Finset.prod_singleton]
  exact psiFactor_one_two_degenerateSigma

/-- The `j = 0` pair `(0, 1)` detects the origin revisit in `degenerateSigma`:
`psiFactor 2 2 0 0 1 (latticeEmbed 2 2 degenerateSigma) = 0`. -/
theorem psiFactor_zero_one_degenerateSigma :
    psiFactor 2 2 0 0 1 (latticeEmbed 2 2 degenerateSigma) = 0 := by
  rw [psiFactor_def, ite_eq_left (by decide : (0 : Fin 3) < 1)]
  have hdiff0 : sigmaVec (latticeEmbed 2 2 degenerateSigma) 1 -
      sigmaVec (latticeEmbed 2 2 degenerateSigma) 0 = 0 := by
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, sigmaVec_succ, sigmaVec_zero, sub_zero]
    ext a; fin_cases a <;> simp [degenerateSigma]
  have hnot : sigmaVec (latticeEmbed 2 2 degenerateSigma) 1 -
      sigmaVec (latticeEmbed 2 2 degenerateSigma) 0 ∉
      annulusSet 2 (1 / 2 - 0) (((1 : Fin 3) : ℝ) - ((0 : Fin 3) : ℝ) + 0) := by
    rw [mem_annulusSet_iff, hdiff0, norm_zero]; norm_num
  rw [Set.indicator_of_notMem hnot, zero_mul]

/-- Consequently, the full product `psiProd 2 2 0` over all `0 ≤ j < k ≤ 2` correctly vanishes on
`degenerateSigma`. -/
theorem psiProd_degenerateSigma :
    psiProd 2 2 0 (latticeEmbed 2 2 degenerateSigma) = 0 := by
  rw [psiProd_def]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨(0, 1), by decide⟩ : OrderedPair 2))
    psiFactor_zero_one_degenerateSigma

end Papers.arxiv_2504_13093
