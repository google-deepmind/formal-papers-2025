module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v4), https://arxiv.org/abs/2501.19261v4, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19261.BipartiteExampleAndDuality
public import Papers.arxiv_2501_19261.SphereConcentration

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Geometry.Sphere.LinearIsometry
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Dirichlet
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Exact $2 \times d_B$ Haar Pushforward Law for Linear Entanglement Entropy

This module formalizes the exact pushforward distribution of the bipartite linear entanglement
entropy $E_{\mathrm{lin}}(U \rho U^\dagger)$ under the normalized Haar measure on
$\mathrm{U}(2^{1 + n_B})$ for $1 + n_B$ qubits (Section 5, Eq. 40 of
Iannotti–Esposito–Campos Venuti–Hamma, `arXiv:2501.19261v4`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declaration

- `Papers.arxiv_2501_19261.map_haarProb_linearEntanglementEntropy_two`: pushing forward
  `TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (1 + nB)) ℂ)` along
  $U \mapsto E_{\mathrm{lin}}(U \rho U^\dagger)$ across the $1 + n_B$ qubit split yields
  `ProbabilityTheory.fourParamBetaMeasure ((2 : ℝ) ^ nB - 1) (3 / 2) 0 (1 / 2)` (with density
  `marginalELinPDFTwo` from `BipartiteExampleAndDuality`).

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`):
  - Section 5, Eq. (40) (line 688).

## Formalization Notes

None (the misprinted prefactor in Eq. 40 is tracked in `BipartiteExampleAndDuality` and
`ErrataCounterexamples`).
-/

public section

open MeasureTheory ProbabilityTheory Metric Set
open scoped Matrix Kronecker InnerProductSpace NNReal ENNReal

namespace Papers.arxiv_2501_19261

private lemma mem_qubitOne_cases (i : QubitIdx 1) :
    i = (fun _ ↦ 0) ∨ i = (fun _ ↦ 1) := by
  have hi : (i 0).1 < 2 := (i 0).isLt
  interval_cases h0 : (i 0).1
  · left; funext k; fin_cases k; exact Fin.ext h0
  · right; funext k; fin_cases k; exact Fin.ext h0

private def qubitOneSplitEquiv (nB : ℕ) :
    QubitIdx (1 + nB) ≃ QubitIdx nB ⊕ QubitIdx nB where
  toFun x := if (qubitSplitEquiv 1 nB x).1 0 = 0 then
    .inl (qubitSplitEquiv 1 nB x).2 else .inr (qubitSplitEquiv 1 nB x).2
  invFun := Sum.elim (fun b ↦ (qubitSplitEquiv 1 nB).symm (fun _ ↦ 0, b))
    (fun b ↦ (qubitSplitEquiv 1 nB).symm (fun _ ↦ 1, b))
  left_inv x := by
    dsimp only
    split_ifs with h
    · rw [Sum.elim_inl]
      rcases mem_qubitOne_cases (qubitSplitEquiv 1 nB x).1 with h0 | h1
      · rw [← h0, Prod.mk.eta, (qubitSplitEquiv 1 nB).symm_apply_apply]
      · exfalso; rw [h1] at h; revert h; decide
    · rw [Sum.elim_inr]
      rcases mem_qubitOne_cases (qubitSplitEquiv 1 nB x).1 with h0 | h1
      · exfalso; apply h; rw [h0]
      · rw [← h1, Prod.mk.eta, (qubitSplitEquiv 1 nB).symm_apply_apply]
  right_inv s := by
    dsimp only
    cases s with
    | inl b => simp
    | inr b => simp

private noncomputable def splitOneToRealSumEquiv (nB : ℕ) :
    EuclideanSpace ℂ (QubitIdx (1 + nB)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ ((QubitIdx nB ⊕ QubitIdx nB) ⊕ (QubitIdx nB ⊕ QubitIdx nB)) :=
  let e := qubitOneSplitEquiv nB
  { toFun := fun ψ ↦ WithLp.toLp 2 <| Sum.elim
      (Sum.elim (fun b ↦ (ψ.ofLp (e.symm (.inl b))).re)
        (fun b ↦ (ψ.ofLp (e.symm (.inl b))).im))
      (Sum.elim (fun b ↦ (ψ.ofLp (e.symm (.inr b))).re)
        (fun b ↦ (ψ.ofLp (e.symm (.inr b))).im))
    invFun := fun y ↦ WithLp.toLp 2 fun x ↦ match e x with
      | .inl b => ⟨y.ofLp (.inl (.inl b)), y.ofLp (.inl (.inr b))⟩
      | .inr b => ⟨y.ofLp (.inr (.inl b)), y.ofLp (.inr (.inr b))⟩
    left_inv := fun ψ ↦ by
      ext x
      change (match e x with
        | .inl b => ⟨(ψ.ofLp (e.symm (.inl b))).re, (ψ.ofLp (e.symm (.inl b))).im⟩
        | .inr b => ⟨(ψ.ofLp (e.symm (.inr b))).re, (ψ.ofLp (e.symm (.inr b))).im⟩) =
        ψ.ofLp x
      rcases hx : e x with b | b
      · have hxb : e.symm (.inl b) = x := by rw [← hx, e.symm_apply_apply]
        dsimp only; rw [hxb]
      · have hxb : e.symm (.inr b) = x := by rw [← hx, e.symm_apply_apply]
        dsimp only; rw [hxb]
    right_inv := fun y ↦ by
      ext s
      rcases s with (b | b) | (b | b) <;> simp [e.apply_symm_apply]
    map_add' := fun ψ₁ ψ₂ ↦ by
      ext s
      rcases s with (b | b) | (b | b) <;> simp
    map_smul' := fun r ψ ↦ by
      ext s
      rcases s with (b | b) | (b | b) <;> simp
    norm_map' := fun ψ ↦ by
      have hre_im (z : ℂ) : ‖z.re‖ ^ 2 + ‖z.im‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [Real.norm_eq_abs, sq_abs, Real.norm_eq_abs, sq_abs, sq, sq,
          ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fintype.sum_sum_type,
        Fintype.sum_sum_type, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have h1 : (∑ b : QubitIdx nB,
          (‖(ψ.ofLp (e.symm (.inl b))).re‖ ^ 2 +
            ‖(ψ.ofLp (e.symm (.inl b))).im‖ ^ 2)) =
          ∑ b : QubitIdx nB, ‖ψ.ofLp (e.symm (.inl b))‖ ^ 2 :=
        Finset.sum_congr rfl fun b _ ↦ hre_im _
      have h2 : (∑ b : QubitIdx nB,
          (‖(ψ.ofLp (e.symm (.inr b))).re‖ ^ 2 +
            ‖(ψ.ofLp (e.symm (.inr b))).im‖ ^ 2)) =
          ∑ b : QubitIdx nB, ‖ψ.ofLp (e.symm (.inr b))‖ ^ 2 :=
        Finset.sum_congr rfl fun b _ ↦ hre_im _
      change (∑ b : QubitIdx nB,
          (‖(ψ.ofLp (e.symm (.inl b))).re‖ ^ 2 +
            ‖(ψ.ofLp (e.symm (.inl b))).im‖ ^ 2)) +
          (∑ b : QubitIdx nB,
            (‖(ψ.ofLp (e.symm (.inr b))).re‖ ^ 2 +
              ‖(ψ.ofLp (e.symm (.inr b))).im‖ ^ 2)) = _
      rw [h1, h2, ← Fintype.sum_sum_type (fun s ↦ ‖ψ.ofLp (e.symm s)‖ ^ 2)]
      exact Equiv.sum_comp e.symm fun x ↦ ‖ψ.ofLp x‖ ^ 2 }

private lemma norm_sq_sumEquivProd_symm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (p : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) :
    ‖EuclideanSpace.sumEquivProd.symm p‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
  have h1 : (∑ i : ι₁, ‖(EuclideanSpace.sumEquivProd.symm p).ofLp (.inl i)‖ ^ 2) =
      ‖p.1‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  have h2 : (∑ j : ι₂, ‖(EuclideanSpace.sumEquivProd.symm p).ofLp (.inr j)‖ ^ 2) =
      ‖p.2‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  rw [h1, h2]

private lemma norm_sq_sumEquivProd {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (z : EuclideanSpace ℝ (ι₁ ⊕ ι₂)) :
    ‖(EuclideanSpace.sumEquivProd z).1‖ ^ 2 + ‖(EuclideanSpace.sumEquivProd z).2‖ ^ 2 =
      ‖z‖ ^ 2 := by
  have h := norm_sq_sumEquivProd_symm (EuclideanSpace.sumEquivProd z)
  rw [EuclideanSpace.sumEquivProd.symm_apply_apply] at h
  exact h.symm

private lemma linearEntanglementEntropy_splitBipartite_pureStateDensity {nB : ℕ}
    {ψ : EuclideanSpace ℂ (QubitIdx (1 + nB))} (hψ : ‖ψ‖ = 1) :
    let p := EuclideanSpace.sumEquivProd (splitOneToRealSumEquiv nB ψ)
    let ψ₀ := (complexToRealSumEquiv (QubitIdx nB)).symm p.1
    let ψ₁ := (complexToRealSumEquiv (QubitIdx nB)).symm p.2
    linearEntanglementEntropy (splitBipartite (Matrix.pureStateDensity ψ)) =
      2 * ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - 2 * ‖⟪ψ₁, ψ₀⟫_ℂ‖ ^ 2 := by
  intro p ψ₀ ψ₁
  have hψ₀_eq (b : QubitIdx nB) :
      ψ₀.ofLp b = ψ.ofLp ((qubitSplitEquiv 1 nB).symm (fun _ ↦ 0, b)) := rfl
  have hψ₁_eq (b : QubitIdx nB) :
      ψ₁.ofLp b = ψ.ofLp ((qubitSplitEquiv 1 nB).symm (fun _ ↦ 1, b)) := rfl
  have hp_sum : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1 := by
    rw [norm_sq_sumEquivProd, (splitOneToRealSumEquiv nB).norm_map, hψ, one_pow]
  let A := (splitBipartite (Matrix.pureStateDensity ψ)).partialTraceRight
  let f0 : QubitIdx 1 := fun _ ↦ 0
  let f1 : QubitIdx 1 := fun _ ↦ 1
  have h01 : f0 ≠ f1 := fun h ↦ by
    have := congrFun h 0
    simp [f0, f1] at this
  have huniv : (Finset.univ : Finset (QubitIdx 1)) = {f0, f1} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact mem_qubitOne_cases i
  have hA00 : A f0 f0 = ((‖p.1‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ‖ψ₀‖ = ‖p.1‖ := (complexToRealSumEquiv (QubitIdx nB)).symm.norm_map p.1
    rw [← hnorm, PiLp.norm_sq_eq_of_L2]
    simp only [A, Matrix.partialTraceRight_apply, splitBipartite_apply,
      Matrix.pureStateDensity_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hψ₀_eq b, Complex.star_def, Complex.mul_conj']
    norm_cast
  have hA11 : A f1 f1 = ((‖p.2‖ ^ 2 : ℝ) : ℂ) := by
    have hnorm : ‖ψ₁‖ = ‖p.2‖ := (complexToRealSumEquiv (QubitIdx nB)).symm.norm_map p.2
    rw [← hnorm, PiLp.norm_sq_eq_of_L2]
    simp only [A, Matrix.partialTraceRight_apply, splitBipartite_apply,
      Matrix.pureStateDensity_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hψ₁_eq b, Complex.star_def, Complex.mul_conj']
    norm_cast
  have hA01 : A f0 f1 = ⟪ψ₁, ψ₀⟫_ℂ := by
    simp only [A, Matrix.partialTraceRight_apply, splitBipartite_apply,
      Matrix.pureStateDensity_apply, PiLp.inner_apply, RCLike.inner_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hψ₀_eq b, ← hψ₁_eq b, Complex.star_def, mul_comm]
  have hA10 : A f1 f0 = star ⟪ψ₁, ψ₀⟫_ℂ := by
    simp only [A, Matrix.partialTraceRight_apply, splitBipartite_apply,
      Matrix.pureStateDensity_apply, PiLp.inner_apply, RCLike.inner_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hψ₀_eq b, ← hψ₁_eq b, Complex.star_def, ← Complex.star_def, star_star, mul_comm]
  have hpur : A.purity = ‖p.1‖ ^ 4 + 2 * ‖⟪ψ₁, ψ₀⟫_ℂ‖ ^ 2 + ‖p.2‖ ^ 4 := by
    change ((A * A).trace).re = _
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, huniv,
      Finset.sum_pair h01, hA00, hA11, hA01, hA10]
    have hmul : ⟪ψ₁, ψ₀⟫_ℂ * star ⟪ψ₁, ψ₀⟫_ℂ = ((‖⟪ψ₁, ψ₀⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj']
      norm_cast
    rw [mul_comm (star ⟪ψ₁, ψ₀⟫_ℂ), hmul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    ring
  rw [linearEntanglementEntropy_def]
  change 1 - A.purity = _
  rw [hpur]
  calc 1 - (‖p.1‖ ^ 4 + 2 * ‖⟪ψ₁, ψ₀⟫_ℂ‖ ^ 2 + ‖p.2‖ ^ 4)
      = (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ 2 -
          (‖p.1‖ ^ 4 + 2 * ‖⟪ψ₁, ψ₀⟫_ℂ‖ ^ 2 + ‖p.2‖ ^ 4) := by
        rw [hp_sum, one_pow]
    _ = 2 * ‖p.1‖ ^ 2 * ‖p.2‖ ^ 2 - 2 * ‖⟪ψ₁, ψ₀⟫_ℂ‖ ^ 2 := by ring

private lemma stdGaussian_map_sumEquivProd {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] :
    (stdGaussian (EuclideanSpace ℝ (ι₁ ⊕ ι₂))).map
        (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)) =
      (stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂)) := by
  let f := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := ι₁) (κ := ι₂)
  let μ := (stdGaussian (EuclideanSpace ℝ ι₁)).prod (stdGaussian (EuclideanSpace ℝ ι₂))
  have hsymm : μ.map f.symm = stdGaussian (EuclideanSpace ℝ (ι₁ ⊕ ι₂)) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_apply, integral_map f.symm.continuous.aemeasurable (by fun_prop),
      charFun_stdGaussian]
    have hinner (x : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) :
        ⟪f.symm x, t⟫_ℝ = ⟪x.1, (f t).1⟫_ℝ + ⟪x.2, (f t).2⟫_ℝ := by
      rw [PiLp.inner_apply (f.symm x) t, Fintype.sum_sum_type,
        PiLp.inner_apply, PiLp.inner_apply]
      rfl
    have hnorm : ‖t‖ ^ 2 = ‖(f t).1‖ ^ 2 + ‖(f t).2‖ ^ 2 :=
      (norm_sq_sumEquivProd t).symm
    have hexp (x : EuclideanSpace ℝ ι₁ × EuclideanSpace ℝ ι₂) :
        Complex.exp ((⟪f.symm x, t⟫_ℝ : ℂ) * Complex.I) =
          Complex.exp ((⟪x.1, (f t).1⟫_ℝ : ℂ) * Complex.I) *
            Complex.exp ((⟪x.2, (f t).2⟫_ℝ : ℂ) * Complex.I) := by
      rw [hinner x, Complex.ofReal_add, add_mul, Complex.exp_add]
    simp_rw [hexp]
    rw [integral_prod_mul
        (fun x₁ : EuclideanSpace ℝ ι₁ ↦ Complex.exp ((⟪x₁, (f t).1⟫_ℝ : ℂ) * Complex.I))
        (fun x₂ : EuclideanSpace ℝ ι₂ ↦ Complex.exp ((⟪x₂, (f t).2⟫_ℝ : ℂ) * Complex.I))]
    change charFun (stdGaussian (EuclideanSpace ℝ ι₁)) (f t).1 *
        charFun (stdGaussian (EuclideanSpace ℝ ι₂)) (f t).2 = _
    rw [charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
    congr 1
    have hnormC : (‖t‖ : ℂ) ^ 2 = (‖(f t).1‖ : ℂ) ^ 2 + (‖(f t).2‖ : ℂ) ^ 2 := by
      exact_mod_cast hnorm
    rw [hnormC]
    ring
  rw [← hsymm, Measure.map_map f.continuous.measurable f.symm.continuous.measurable]
  change μ.map (fun x ↦ f (f.symm x)) = μ
  simp only [f.apply_symm_apply]
  exact Measure.map_id

private lemma ae_ne_zero_stdGaussian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E] :
    ∀ᵐ x : E ∂stdGaussian E, x ≠ 0 := by
  rw [ae_iff]
  simp only [not_not, Set.ofPred_eq_eq_singleton]
  have hdens : stdGaussian E ≪ (volume : Measure E) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity_norm E]
    exact withDensity_absolutelyContinuous _ _
  exact hdens (measure_singleton (0 : E))

private noncomputable def linearIsometryEquivRestrictRealTwo {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (f : E ≃ₗᵢ[ℂ] E) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := f.toLinearEquiv.restrictScalars ℝ
  norm_map' := f.norm_map

private lemma uniformSphereMeasure_one_sub_norm_inner_sq {m : Type*} [Fintype m]
    (hm : 2 ≤ Fintype.card m) (u₀ : Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1) :
    (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (m ⊕ m))).map
        (fun u₁ : Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1 ↦
          1 - ‖⟪(complexToRealSumEquiv m).symm (u₁ : EuclideanSpace ℝ (m ⊕ m)),
            (complexToRealSumEquiv m).symm (u₀ : EuclideanSpace ℝ (m ⊕ m))⟫_ℂ‖ ^ 2) =
      betaMeasure ((Fintype.card m : ℝ) - 1) 1 := by
  classical
  have : Nonempty m := Fintype.card_pos_iff.mp (by omega)
  let i₀ : m := Classical.arbitrary m
  let e₀ℂ : Metric.sphere (0 : EuclideanSpace ℂ m) 1 :=
    ⟨EuclideanSpace.single i₀ 1, by simp⟩
  let u₀ℂ : Metric.sphere (0 : EuclideanSpace ℂ m) 1 :=
    (complexToRealSumEquiv m).unitSphereIsometryEquiv.symm u₀
  obtain ⟨U, hU⟩ := MulAction.exists_smul_eq (EuclideanSpace ℂ m ≃ₗᵢ[ℂ] EuclideanSpace ℂ m)
    u₀ℂ e₀ℂ
  let e := complexToRealSumEquiv m
  let R : EuclideanSpace ℝ (m ⊕ m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (m ⊕ m) :=
    e.symm.trans ((linearIsometryEquivRestrictRealTwo U).trans e)
  let rot : Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1 →
      Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1 :=
    Subtype.map R fun x hx ↦ by simpa using hx
  have hrot_meas : Measurable rot := R.continuous.measurable.subtype_map _
  have hinner_eq (u₁ : Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1) :
      1 - ‖⟪e.symm (u₁ : EuclideanSpace ℝ (m ⊕ m)),
        e.symm (u₀ : EuclideanSpace ℝ (m ⊕ m))⟫_ℂ‖ ^ 2 =
        1 - ((rot u₁).val (.inl i₀) ^ 2 + (rot u₁).val (.inr i₀) ^ 2) := by
    have hU0 : U (e.symm (u₀ : EuclideanSpace ℝ (m ⊕ m))) = EuclideanSpace.single i₀ 1 := by
      have hc := congrArg (Subtype.val : Metric.sphere (0 : EuclideanSpace ℂ m) 1 → _) hU
      simpa [LinearIsometryEquiv.coe_smul_unitSphere, u₀ℂ, e₀ℂ,
        LinearIsometryEquiv.unitSphereIsometryEquiv_symm,
        LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply, e] using hc
    have hU1 : U (e.symm (u₁ : EuclideanSpace ℝ (m ⊕ m))) =
        e.symm ((rot u₁ : Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1) :
          EuclideanSpace ℝ (m ⊕ m)) := by
      change U (e.symm (u₁ : EuclideanSpace ℝ (m ⊕ m))) =
        e.symm (R (u₁ : EuclideanSpace ℝ (m ⊕ m)))
      dsimp only [R, LinearIsometryEquiv.trans_apply, linearIsometryEquivRestrictRealTwo]
      rw [e.symm_apply_apply]
      rfl
    have hinn : ⟪e.symm (u₁ : EuclideanSpace ℝ (m ⊕ m)),
        e.symm (u₀ : EuclideanSpace ℝ (m ⊕ m))⟫_ℂ =
        star ((e.symm ((rot u₁ : Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1) :
          EuclideanSpace ℝ (m ⊕ m))).ofLp i₀) := by
      rw [← U.inner_map_map, hU0, hU1, EuclideanSpace.inner_single_right]
      simp
    rw [hinn, norm_star]
    have hnorm_sq :
        ‖(e.symm ((rot u₁ : Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1) :
          EuclideanSpace ℝ (m ⊕ m))).ofLp i₀‖ ^ 2 =
          (rot u₁).val (.inl i₀) ^ 2 + (rot u₁).val (.inr i₀) ^ 2 := by
      change ‖(⟨(rot u₁).val (.inl i₀), (rot u₁).val (.inr i₀)⟩ : ℂ)‖ ^ 2 = _
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [hnorm_sq]
  let s : Finset (m ⊕ m) := {.inl i₀, .inr i₀}
  have hs_ne : s.Nonempty := ⟨.inl i₀, by simp [s]⟩
  have hsc_card : sᶜ.card = 2 * Fintype.card m - 2 := by
    have hs_card : s.card = 2 := Finset.card_pair (by simp)
    have htot : Fintype.card (m ⊕ m) = 2 * Fintype.card m := by
      rw [Fintype.card_sum, two_mul]
    have hcompl := Finset.card_compl s
    omega
  have hsc_ne : sᶜ.Nonempty := Finset.card_pos.mp (by omega)
  have hsum_s (y : Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1) :
      (∑ i ∈ s, (y.val i) ^ 2) = y.val (.inl i₀) ^ 2 + y.val (.inr i₀) ^ 2 := by
    simp [s, Finset.sum_pair (by simp : (Sum.inl i₀ : m ⊕ m) ≠ Sum.inr i₀)]
  have hcomp :
      (fun u₁ : Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1 ↦
        1 - ‖⟪e.symm (u₁ : EuclideanSpace ℝ (m ⊕ m)),
          e.symm (u₀ : EuclideanSpace ℝ (m ⊕ m))⟫_ℂ‖ ^ 2) =
        (fun w ↦ 1 - w) ∘ (fun y : Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1 ↦
          ∑ i ∈ s, (y.val i) ^ 2) ∘ rot := by
    funext u₁
    dsimp only [Function.comp_apply]
    rw [hinner_eq u₁, hsum_s]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) hrot_meas, R.map_uniformSphereMeasure,
    TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs_ne hsc_ne, hsc_card]
  have hs_real : (s.card : ℝ) / 2 = 1 := by
    rw [show s.card = 2 from Finset.card_pair (by simp)]
    norm_num
  have hsc_real : ((2 * Fintype.card m - 2 : ℕ) : ℝ) / 2 = (Fintype.card m : ℝ) - 1 := by
    have hle : 2 ≤ 2 * Fintype.card m := by omega
    rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [hs_real, hsc_real, TauCeti.Probability.betaMeasure_map_one_sub]

private lemma map_swap_prod_four {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D] (μA : Measure A) (μB : Measure B)
    (μC : Measure C) (μD : Measure D) [IsProbabilityMeasure μA] [IsProbabilityMeasure μB]
    [IsProbabilityMeasure μC] [IsProbabilityMeasure μD] :
    ((μA.prod μB).prod (μC.prod μD)).map
        (fun p : (A × B) × (C × D) ↦ ((p.1.2, p.2.2), (p.1.1, p.2.1))) =
      (μB.prod μD).prod (μA.prod μC) := by
  let sw : (A × B) × (C × D) → (B × D) × (A × C) :=
    fun p ↦ ((p.1.2, p.2.2), (p.1.1, p.2.1))
  have hsw_meas : Measurable sw := by fun_prop
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hsw_meas (hs.prod ht)]
  have hsw_apply (x : A × B) (y : C × D) :
      (sw ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, y) =
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2, y.2) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, y.1) := by
    by_cases hs' : (x.2, y.2) ∈ s <;> by_cases ht' : (x.1, y.1) ∈ t <;>
      simp [sw, hs', ht']
  have h1 :
      ((μA.prod μB).prod (μC.prod μD)) (sw ⁻¹' (s ×ˢ t)) =
        ∫⁻ x : A × B, ∫⁻ y : C × D,
          s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2, y.2) *
            t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, y.1) ∂(μC.prod μD) ∂(μA.prod μB) := by
    rw [← lintegral_indicator_one (hsw_meas (hs.prod ht))]
    change ∫⁻ z : (A × B) × (C × D),
        (sw ⁻¹' (s ×ˢ t)).indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂((μA.prod μB).prod (μC.prod μD)) = _
    rw [MeasureTheory.lintegral_prod _ (Measurable.indicator measurable_const
        (hsw_meas (hs.prod ht))).aemeasurable]
    refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
    exact hsw_apply x y
  have hinner1 (x : A × B) :
      (∫⁻ y : C × D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2, y.2) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, y.1) ∂(μC.prod μD)) =
        (∫⁻ d : D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2, d) ∂μD) *
          (∫⁻ c : C, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, c) ∂μC) := by
    have hm_s1 : Measurable (fun d : D ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2, d)) :=
      Measurable.indicator measurable_const
        (hs.preimage (measurable_const.prodMk measurable_id))
    have hm_t1 : Measurable (fun c : C ↦ t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, c)) :=
      Measurable.indicator measurable_const
        (ht.preimage (measurable_const.prodMk measurable_id))
    have hm_ind : Measurable (fun y : C × D ↦
        s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2, y.2) *
          t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, y.1)) :=
      (hm_s1.comp measurable_snd).mul (hm_t1.comp measurable_fst)
    rw [MeasureTheory.lintegral_prod _ hm_ind.aemeasurable]
    have h_inner_c (c : C) :
        (∫⁻ d : D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2, d) *
            t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, c) ∂μD) =
          (∫⁻ d : D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2, d) ∂μD) *
            t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, c) :=
      lintegral_mul_const _ hm_s1
    simp_rw [h_inner_c]
    exact lintegral_const_mul _ hm_t1
  have houter :
      (∫⁻ x : A × B,
          (∫⁻ d : D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2, d) ∂μD) *
            (∫⁻ c : C, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, c) ∂μC) ∂(μA.prod μB)) =
        (∫⁻ b : B, ∫⁻ d : D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, d) ∂μD ∂μB) *
          (∫⁻ a : A, ∫⁻ c : C, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, c) ∂μC ∂μA) := by
    have hm_s : Measurable (fun b : B ↦
        ∫⁻ d : D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, d) ∂μD) :=
      Measurable.lintegral_prod_right' (measurable_const.indicator hs)
    have hm_t : Measurable (fun a : A ↦
        ∫⁻ c : C, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, c) ∂μC) :=
      Measurable.lintegral_prod_right' (measurable_const.indicator ht)
    have hm_out : AEMeasurable (fun x : A × B ↦
        (∫⁻ d : D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.2, d) ∂μD) *
          (∫⁻ c : C, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x.1, c) ∂μC)) (μA.prod μB) :=
      ((hm_s.comp measurable_snd).mul (hm_t.comp measurable_fst)).aemeasurable
    rw [MeasureTheory.lintegral_prod _ hm_out]
    have h_inner_a (a : A) :
        (∫⁻ b : B, (∫⁻ d : D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, d) ∂μD) *
            (∫⁻ c : C, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, c) ∂μC) ∂μB) =
          (∫⁻ b : B, ∫⁻ d : D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, d) ∂μD ∂μB) *
            (∫⁻ c : C, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, c) ∂μC) :=
      lintegral_mul_const _ hm_s
    simp_rw [h_inner_a]
    exact lintegral_const_mul _ hm_t
  rw [h1]
  simp_rw [hinner1]
  rw [houter]
  have hs_eq : (μB.prod μD) s =
      ∫⁻ b : B, ∫⁻ d : D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (b, d) ∂μD ∂μB := by
    rw [← lintegral_indicator_one hs]
    change ∫⁻ z : B × D, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂(μB.prod μD) = _
    rw [MeasureTheory.lintegral_prod _ (measurable_const.indicator hs).aemeasurable]
  have ht_eq : (μA.prod μC) t =
      ∫⁻ a : A, ∫⁻ c : C, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) (a, c) ∂μC ∂μA := by
    rw [← lintegral_indicator_one ht]
    change ∫⁻ z : A × C, t.indicator (fun _ ↦ (1 : ℝ≥0∞)) z ∂(μA.prod μC) = _
    rw [MeasureTheory.lintegral_prod _ (measurable_const.indicator ht).aemeasurable]
  rw [← hs_eq, ← ht_eq]

/-- **Exact $2 \times d_B$ Haar entanglement law** (Section 5, Eq. 40):
pushing forward normalized Haar measure on $\mathrm{U}(2^{1 + n_B})$ along
$U \mapsto E_{\mathrm{lin}}(U \rho U^\dagger)$ (across the $1 + n_B$ qubit split) yields the
four-parameter Beta distribution $\mathrm{FourParamBeta}(d_B - 1, \frac{3}{2}, 0, \frac{1}{2})$
with density `marginalELinPDFTwo`. -/
theorem map_haarProb_linearEntanglementEntropy_two {nB : ℕ} (hnB : 1 ≤ nB)
    {ρ : Matrix (QubitIdx (1 + nB)) (QubitIdx (1 + nB)) ℂ} (hρ : IsPureStateMatrix ρ) :
    (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx (1 + nB)) ℂ)).map
        (fun U ↦ linearEntanglementEntropy (splitBipartite (unitaryConj U ρ))) =
      ProbabilityTheory.fourParamBetaMeasure ((2 : ℝ) ^ nB - 1) (3 / 2) 0 (1 / 2) := by
  let m := QubitIdx (1 + nB)
  let mB := QubitIdx nB
  let dB : ℝ := (2 : ℝ) ^ nB
  have hmB : 2 ≤ Fintype.card mB := by
    rw [card_qubitIdx]
    calc (2 : ℕ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ nB := Nat.pow_le_pow_right (by norm_num) hnB
  have hdB1 : 1 < dB := by
    calc (1 : ℝ) < 2 := by norm_num
      _ = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ nB := pow_le_pow_right₀ (by norm_num) hnB
  have : Nonempty m := ⟨0⟩
  have : Nonempty mB := ⟨0⟩
  let E₀ := EuclideanSpace ℝ (mB ⊕ mB)
  let E₁ := EuclideanSpace ℝ ((mB ⊕ mB) ⊕ (mB ⊕ mB))
  have : Nontrivial E₀ := by
    refine ⟨⟨EuclideanSpace.single (.inl 0) 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : E₀ ↦ v.ofLp (.inl 0)) h
    simp at h0
  have : Nontrivial E₁ := by
    refine ⟨⟨EuclideanSpace.single (.inl (.inl 0)) 1, 0, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun v : E₁ ↦ v.ofLp (.inl (.inl 0))) h
    simp at h0
  let G := Matrix.unitaryGroup m ℂ
  let μU := TauCeti.haarProb G
  let u₀_vec : EuclideanSpace ℂ m := EuclideanSpace.single 0 1
  have hu₀ : ‖u₀_vec‖ = 1 := by simp [u₀_vec]
  let u₀ : Metric.sphere (0 : EuclideanSpace ℂ m) 1 :=
    ⟨u₀_vec, mem_sphere_zero_iff_norm.mpr hu₀⟩
  let ρ₀ := Matrix.pureStateDensity u₀_vec
  have hρ₀ : IsPureStateMatrix ρ₀ := isPureStateMatrix_pureStateDensity hu₀
  obtain ⟨V, hV⟩ := exists_unitary_unitaryConj_eq hρ₀ hρ
  have hmeas_F0 : Measurable (fun U : G ↦
      linearEntanglementEntropy (splitBipartite (unitaryConj U ρ₀))) := by
    refine continuous_linearEntanglementEntropy.measurable.comp ?_
    have hc : Continuous (fun U : G ↦ splitBipartite (unitaryConj U ρ₀)) := by
      have hU := Matrix.continuous_unitaryGroup_conj ρ₀
      exact continuous_matrix fun p q ↦ by
        simp only [splitBipartite_apply]
        exact hU.matrix_elem _ _
    exact hc.measurable
  have hred_ρ :
      μU.map (fun U : G ↦ linearEntanglementEntropy (splitBipartite (unitaryConj U ρ))) =
        μU.map (fun U : G ↦ linearEntanglementEntropy (splitBipartite (unitaryConj U ρ₀))) := by
    have hfn : (fun U : G ↦ linearEntanglementEntropy (splitBipartite (unitaryConj U ρ))) =
        (fun U : G ↦ linearEntanglementEntropy (splitBipartite (unitaryConj U ρ₀))) ∘
          (· * V) := by
      funext U
      dsimp only [Function.comp_apply]
      rw [← hV, ← unitaryConj_mul]
    rw [hfn, ← Measure.map_map hmeas_F0 (measurable_mul_const V),
      MeasureTheory.map_mul_right_eq_self μU V]
  rw [hred_ρ]
  let Φ₁ : Metric.sphere (0 : EuclideanSpace ℂ m) 1 ≃ᵢ Metric.sphere (0 : E₁) 1 :=
    (splitOneToRealSumEquiv nB).unitSphereIsometryEquiv
  let gU : G → Metric.sphere (0 : E₁) 1 :=
    fun U ↦ Φ₁ (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀)
  have hgU_meas : Measurable gU :=
    (Φ₁.continuous.comp
      (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
        (continuous_id.prodMk continuous_const))).measurable
  have hmap_gU : μU.map gU = TauCeti.Probability.uniformSphereMeasure E₁ := by
    let R₁ : EuclideanSpace ℝ (m ⊕ m) ≃ₗᵢ[ℝ] E₁ :=
      (complexToRealSumEquiv m).symm.trans (splitOneToRealSumEquiv nB)
    have hcomp : gU = (Subtype.map R₁ (fun x hx ↦ by simpa using hx)) ∘
        (fun U : G ↦ (complexToRealSumEquiv m).unitSphereIsometryEquiv
          (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀)) := by
      funext U
      apply Subtype.ext
      change (Φ₁ (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀) : E₁) =
        R₁ (((complexToRealSumEquiv m).unitSphereIsometryEquiv
          (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀) :
          Metric.sphere (0 : EuclideanSpace ℝ (m ⊕ m)) 1) : EuclideanSpace ℝ (m ⊕ m))
      dsimp only [Φ₁, R₁]
      rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
    have hact_meas : Measurable (fun U : G ↦
        (complexToRealSumEquiv m).unitSphereIsometryEquiv
          (Matrix.UnitaryGroup.toLinearIsometryEquiv U • u₀)) :=
      ((complexToRealSumEquiv m).unitSphereIsometryEquiv.continuous.comp
        (Matrix.UnitaryGroup.continuous_toLinearIsometryEquiv_smul_unitSphere.comp
          (continuous_id.prodMk continuous_const))).measurable
    rw [hcomp, ← Measure.map_map (R₁.continuous.measurable.subtype_map _) hact_meas,
      map_haarProb_unitaryGroup_eq_uniformSphereMeasure u₀, R₁.map_uniformSphereMeasure]
  let fS : Metric.sphere (0 : E₁) 1 → ℝ := fun v ↦
    linearEntanglementEntropy (splitBipartite
      (Matrix.pureStateDensity ((splitOneToRealSumEquiv nB).symm (v : E₁))))
  have hfS_cont : Continuous fS := by
    refine continuous_linearEntanglementEntropy.comp ?_
    have hvec : Continuous (fun v : Metric.sphere (0 : E₁) 1 ↦
        (splitOneToRealSumEquiv nB).symm (v : E₁)) :=
      (splitOneToRealSumEquiv nB).symm.continuous.comp continuous_subtype_val
    refine continuous_matrix fun p q ↦ ?_
    simp only [splitBipartite_apply, Matrix.pureStateDensity_apply]
    exact ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) _).comp hvec).mul
      ((PiLp.continuous_apply 2 (fun _ ↦ ℂ) _).comp hvec).star
  have hfS_eq (U : G) :
      fS (gU U) = linearEntanglementEntropy (splitBipartite (unitaryConj U ρ₀)) := by
    have hv : (splitOneToRealSumEquiv nB).symm (gU U : E₁) =
        Matrix.UnitaryGroup.toLinearIsometryEquiv U u₀_vec := by
      dsimp only [gU, Φ₁]
      rw [LinearIsometryEquiv.coe_unitSphereIsometryEquiv_apply,
        LinearIsometryEquiv.coe_smul_unitSphere,
        LinearIsometryEquiv.symm_apply_apply]
    dsimp only [fS]
    rw [hv, ← unitaryConj_pureStateDensity]
  have h_to_sphere :
      μU.map (fun U : G ↦ linearEntanglementEntropy (splitBipartite (unitaryConj U ρ₀))) =
        (TauCeti.Probability.uniformSphereMeasure E₁).map fS := by
    have heq : (fun U : G ↦ linearEntanglementEntropy (splitBipartite (unitaryConj U ρ₀))) =
        fS ∘ gU := funext fun U ↦ (hfS_eq U).symm
    rw [heq, ← Measure.map_map hfS_cont.measurable hgU_meas, hmap_gU]
  obtain ⟨e₀_raw, he₀_raw⟩ := (NormedSpace.sphere_nonempty (E := E₀) (x := 0) (r := 1)).mpr
    (by norm_num)
  obtain ⟨e₁_raw, he₁_raw⟩ := (NormedSpace.sphere_nonempty (E := E₁) (x := 0) (r := 1)).mpr
    (by norm_num)
  let e₀ : Metric.sphere (0 : E₀) 1 := ⟨e₀_raw, he₀_raw⟩
  let e₁ : Metric.sphere (0 : E₁) 1 := ⟨e₁_raw, he₁_raw⟩
  let P : Measure (E₀ × E₀) := (stdGaussian E₀).prod (stdGaussian E₀)
  let σ₀ := TauCeti.Probability.uniformSphereMeasure E₀
  let χ₀ := TauCeti.Probability.chiMeasure (Module.finrank ℝ E₀) 1
  have : IsProbabilityMeasure χ₀ :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (Nat.cast_nonneg _) one_pos
  have hP_sum : P.map EuclideanSpace.sumEquivProd.symm = stdGaussian E₁ := by
    change ((stdGaussian (EuclideanSpace ℝ (mB ⊕ mB))).prod
        (stdGaussian (EuclideanSpace ℝ (mB ⊕ mB)))).map
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := mB ⊕ mB) (κ := mB ⊕ mB)).symm = _
    rw [← stdGaussian_map_sumEquivProd,
      Measure.map_map EuclideanSpace.sumEquivProd.symm.continuous.measurable
        EuclideanSpace.sumEquivProd.continuous.measurable]
    change (stdGaussian E₁).map (fun x ↦ EuclideanSpace.sumEquivProd.symm
      (EuclideanSpace.sumEquivProd x)) = stdGaussian E₁
    simp only [EuclideanSpace.sumEquivProd.symm_apply_apply]
    exact Measure.map_id
  have h_to_P :
      (TauCeti.Probability.uniformSphereMeasure E₁).map fS =
        P.map (fun p : E₀ × E₀ ↦
          fS (TauCeti.sphereDirection e₁ (EuclideanSpace.sumEquivProd.symm p))) := by
    rw [← TauCeti.Probability.stdGaussian_map_sphereDirection (E := E₁) e₁,
      Measure.map_map hfS_cont.measurable (TauCeti.measurable_sphereDirection e₁),
      ← hP_sum, Measure.map_map (hfS_cont.measurable.comp (TauCeti.measurable_sphereDirection e₁))
        EuclideanSpace.sumEquivProd.symm.continuous.measurable]
    rfl
  let fT : ℝ × ℝ → ℝ := fun r ↦ r.1 ^ 2 / (r.1 ^ 2 + r.2 ^ 2)
  let fS' : Metric.sphere (0 : E₀) 1 × Metric.sphere (0 : E₀) 1 → ℝ := fun u ↦
    1 - ‖⟪(complexToRealSumEquiv mB).symm (u.2 : E₀),
      (complexToRealSumEquiv mB).symm (u.1 : E₀)⟫_ℂ‖ ^ 2
  let F : E₀ × E₀ → ℝ := fun p ↦
    (1 / 2 : ℝ) * (4 * fT (‖p.1‖, ‖p.2‖) * (1 - fT (‖p.1‖, ‖p.2‖))) *
      fS' (TauCeti.sphereDirection e₀ p.1, TauCeti.sphereDirection e₀ p.2)
  have hP_ae_ne : ∀ᵐ p : E₀ × E₀ ∂P, p.1 ≠ 0 ∧ p.2 ≠ 0 := by
    have h1 : P {p : E₀ × E₀ | p.1 = 0} = 0 := by
      have hset : {p : E₀ × E₀ | p.1 = 0} = ({0} : Set E₀) ×ˢ Set.univ := by ext p; simp
      rw [hset, Measure.prod_prod]
      have h0 : (stdGaussian E₀) {0} = 0 := by
        simpa [ae_iff, not_not, Set.ofPred_eq_eq_singleton] using ae_ne_zero_stdGaussian (E := E₀)
      rw [h0, zero_mul]
    have h2 : P {p : E₀ × E₀ | p.2 = 0} = 0 := by
      have hset : {p : E₀ × E₀ | p.2 = 0} = Set.univ ×ˢ ({0} : Set E₀) := by ext p; simp
      rw [hset, Measure.prod_prod]
      have h0 : (stdGaussian E₀) {0} = 0 := by
        simpa [ae_iff, not_not, Set.ofPred_eq_eq_singleton] using ae_ne_zero_stdGaussian (E := E₀)
      rw [h0, mul_zero]
    rw [ae_iff]
    have hsub : {p : E₀ × E₀ | ¬(p.1 ≠ 0 ∧ p.2 ≠ 0)} =
        {p : E₀ × E₀ | p.1 = 0} ∪ {p : E₀ × E₀ | p.2 = 0} := by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_union]; tauto
    rw [hsub]
    exact measure_union_null h1 h2
  have h_ae_eq :
      (fun p : E₀ × E₀ ↦ fS (TauCeti.sphereDirection e₁ (EuclideanSpace.sumEquivProd.symm p)))
        =ᵐ[P] F := by
    filter_upwards [hP_ae_ne] with p ⟨hp1, hp2⟩
    let z : E₁ := EuclideanSpace.sumEquivProd.symm p
    have hz_norm_sq : ‖z‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := norm_sq_sumEquivProd_symm p
    have hzn_pos : 0 < ‖z‖ := by
      have h1 : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1
      nlinarith [norm_nonneg z, norm_nonneg p.2]
    have hz_ne : z ≠ 0 := norm_pos_iff.mp hzn_pos
    have hp1_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1
    have hp2_pos : 0 < ‖p.2‖ := norm_pos_iff.mpr hp2
    let u := TauCeti.sphereDirection e₁ z
    let ψ := (splitOneToRealSumEquiv nB).symm (u : E₁)
    have hψ_norm : ‖ψ‖ = 1 := by
      rw [(splitOneToRealSumEquiv nB).symm.norm_map, mem_sphere_zero_iff_norm.mp u.2]
    have hlin := linearEntanglementEntropy_splitBipartite_pureStateDensity hψ_norm
    have hpair : EuclideanSpace.sumEquivProd (splitOneToRealSumEquiv nB ψ) =
        (‖z‖⁻¹ • p.1, ‖z‖⁻¹ • p.2) := by
      have hu_coe : (u : E₁) = ‖z‖⁻¹ • z := by
        simp [u, TauCeti.coe_sphereDirection_of_ne_zero e₁ hz_ne, NormedSpace.normalize]
      rw [show splitOneToRealSumEquiv nB ψ = (u : E₁) from
          (splitOneToRealSumEquiv nB).apply_symm_apply _,
        hu_coe, map_smul, EuclideanSpace.sumEquivProd.apply_symm_apply]
      rfl
    change fS u = F p
    dsimp only [fS]
    change linearEntanglementEntropy (splitBipartite (Matrix.pureStateDensity ψ)) = F p
    rw [hlin, hpair]
    dsimp only
    have hn1 : ‖‖z‖⁻¹ • p.1‖ ^ 2 = ‖p.1‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn_pos), mul_pow, inv_pow,
        hz_norm_sq, div_eq_inv_mul]
    have hn2 : ‖‖z‖⁻¹ • p.2‖ ^ 2 = ‖p.2‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hzn_pos), mul_pow, inv_pow,
        hz_norm_sq, div_eq_inv_mul]
    have hu₀ : (TauCeti.sphereDirection e₀ p.1 : E₀) = ‖p.1‖⁻¹ • p.1 := by
      simp [TauCeti.coe_sphereDirection_of_ne_zero e₀ hp1, NormedSpace.normalize]
    have hu₁ : (TauCeti.sphereDirection e₀ p.2 : E₀) = ‖p.2‖⁻¹ • p.2 := by
      simp [TauCeti.coe_sphereDirection_of_ne_zero e₀ hp2, NormedSpace.normalize]
    have hinn_norm :
        ‖⟪(complexToRealSumEquiv mB).symm (‖z‖⁻¹ • p.2),
            (complexToRealSumEquiv mB).symm (‖z‖⁻¹ • p.1)⟫_ℂ‖ ^ 2 =
          (‖p.1‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) * (‖p.2‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) *
            ‖⟪(complexToRealSumEquiv mB).symm (TauCeti.sphereDirection e₀ p.2 : E₀),
              (complexToRealSumEquiv mB).symm (TauCeti.sphereDirection e₀ p.1 : E₀)⟫_ℂ‖ ^ 2 := by
      rw [hu₀, hu₁]
      let x₀ℂ := (complexToRealSumEquiv mB).symm p.1
      let x₁ℂ := (complexToRealSumEquiv mB).symm p.2
      have hs1 : (complexToRealSumEquiv mB).symm (‖z‖⁻¹ • p.1) = (‖z‖⁻¹ : ℝ) • x₀ℂ :=
        (complexToRealSumEquiv mB).symm.map_smul _ _
      have hs2 : (complexToRealSumEquiv mB).symm (‖z‖⁻¹ • p.2) = (‖z‖⁻¹ : ℝ) • x₁ℂ :=
        (complexToRealSumEquiv mB).symm.map_smul _ _
      have ht1 : (complexToRealSumEquiv mB).symm (‖p.1‖⁻¹ • p.1) = (‖p.1‖⁻¹ : ℝ) • x₀ℂ :=
        (complexToRealSumEquiv mB).symm.map_smul _ _
      have ht2 : (complexToRealSumEquiv mB).symm (‖p.2‖⁻¹ • p.2) = (‖p.2‖⁻¹ : ℝ) • x₁ℂ :=
        (complexToRealSumEquiv mB).symm.map_smul _ _
      rw [hs1, hs2, ht1, ht2, ← Complex.coe_smul, ← Complex.coe_smul,
        ← Complex.coe_smul, ← Complex.coe_smul,
        inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.conj_ofReal,
        norm_mul, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hzn_pos.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hp1_pos.le),
        Real.norm_of_nonneg (inv_nonneg.mpr hp2_pos.le)]
      have hden_eq : ‖z‖ ^ 4 = (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ^ 2 := by
        rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 by ring, hz_norm_sq]
      field_simp [hzn_pos.ne', hp1_pos.ne', hp2_pos.ne']
      rw [hden_eq]
      ring
    rw [hn1, hn2, hinn_norm]
    dsimp only [F, fT, fS']
    have hsum_pos : ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≠ 0 := by nlinarith
    have h1sub : 1 - ‖p.1‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) =
        ‖p.2‖ ^ 2 / (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      field_simp [hsum_pos]
      ring
    rw [h1sub]
    ring
  let Φ : E₀ × E₀ → (ℝ × ℝ) × (Metric.sphere (0 : E₀) 1 × Metric.sphere (0 : E₀) 1) :=
    fun p ↦ ((‖p.1‖, ‖p.2‖), (TauCeti.sphereDirection e₀ p.1, TauCeti.sphereDirection e₀ p.2))
  have hΦ_meas : Measurable Φ :=
    ((continuous_norm.comp continuous_fst).prodMk
      (continuous_norm.comp continuous_snd)).measurable.prodMk
      (((TauCeti.measurable_sphereDirection e₀).comp measurable_fst).prodMk
        ((TauCeti.measurable_sphereDirection e₀).comp measurable_snd))
  have hΦ_map : P.map Φ = (χ₀.prod χ₀).prod (σ₀.prod σ₀) := by
    let φ : E₀ → Metric.sphere (0 : E₀) 1 × ℝ := fun x ↦ (TauCeti.sphereDirection e₀ x, ‖x‖)
    have hφ_meas : Measurable φ := (TauCeti.measurable_sphereDirection e₀).prodMk measurable_norm
    have hPφ : P.map (Prod.map φ φ) = (σ₀.prod χ₀).prod (σ₀.prod χ₀) := by
      rw [← Measure.map_prod_map (stdGaussian E₀) (stdGaussian E₀) hφ_meas hφ_meas,
        TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e₀]
    have hcomp : Φ = (fun q : (Metric.sphere (0 : E₀) 1 × ℝ) × (Metric.sphere (0 : E₀) 1 × ℝ) ↦
        ((q.1.2, q.2.2), (q.1.1, q.2.1))) ∘ Prod.map φ φ := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (hφ_meas.prodMap hφ_meas), hPφ,
      map_swap_prod_four σ₀ χ₀ σ₀ χ₀]
  have hfT_meas : Measurable fT := by fun_prop
  have hfS'_cont : Continuous fS' := by
    refine continuous_const.sub ((Continuous.norm ?_).pow 2)
    exact Continuous.inner
      ((complexToRealSumEquiv mB).symm.continuous.comp (continuous_subtype_val.comp continuous_snd))
      ((complexToRealSumEquiv mB).symm.continuous.comp (continuous_subtype_val.comp continuous_fst))
  have h_chi_law : (χ₀.prod χ₀).map fT = betaMeasure dB dB := by
    have h1 : (χ₀.prod χ₀).map fT = P.map (fun p : E₀ × E₀ ↦ fT (‖p.1‖, ‖p.2‖)) := by
      have heq : (fun p : E₀ × E₀ ↦ fT (‖p.1‖, ‖p.2‖)) = fT ∘ (Prod.fst ∘ Φ) := rfl
      rw [heq, ← Measure.map_map hfT_meas (measurable_fst.comp hΦ_meas),
        ← Measure.map_map measurable_fst hΦ_meas, hΦ_map, Measure.map_fst_prod, measure_univ,
        one_smul]
    let s₁ : Finset ((mB ⊕ mB) ⊕ (mB ⊕ mB)) :=
      Finset.univ.image (Sum.inl : mB ⊕ mB → (mB ⊕ mB) ⊕ (mB ⊕ mB))
    have hs₁_ne : s₁.Nonempty := ⟨.inl (.inl 0), Finset.mem_image.mpr
      ⟨.inl 0, Finset.mem_univ _, rfl⟩⟩
    have hs₁_card : s₁.card = 2 * Fintype.card mB := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
        Fintype.card_sum, two_mul]
    have hs₁c_card : s₁ᶜ.card = 2 * Fintype.card mB := by
      have htot : Fintype.card ((mB ⊕ mB) ⊕ (mB ⊕ mB)) = 4 * Fintype.card mB := by
        rw [Fintype.card_sum, Fintype.card_sum]; ring
      have hcompl := Finset.card_compl s₁
      omega
    have hs₁c_ne : s₁ᶜ.Nonempty := Finset.card_pos.mp (by omega)
    have hP_ae_eq :
        (fun p : E₀ × E₀ ↦ fT (‖p.1‖, ‖p.2‖)) =ᵐ[P]
          (fun p : E₀ × E₀ ↦ ∑ i ∈ s₁,
            ((TauCeti.sphereDirection e₁ (EuclideanSpace.sumEquivProd.symm p)).val i) ^ 2) := by
      filter_upwards [hP_ae_ne] with p ⟨hp1, _⟩
      let z : E₁ := EuclideanSpace.sumEquivProd.symm p
      have hz_norm_sq : ‖z‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := norm_sq_sumEquivProd_symm p
      have hzn_pos : 0 < ‖z‖ := by
        have h1 : 0 < ‖p.1‖ := norm_pos_iff.mpr hp1
        nlinarith [norm_nonneg z, norm_nonneg p.2]
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hzn_pos
      have hu : (TauCeti.sphereDirection e₁ z).val = ‖z‖⁻¹ • z := by
        simp [TauCeti.coe_sphereDirection_of_ne_zero e₁ hz_ne, NormedSpace.normalize]
      have hterm (j : mB ⊕ mB) :
          ((TauCeti.sphereDirection e₁ z).val (.inl j)) ^ 2 =
            (‖z‖⁻¹) ^ 2 * (z.ofLp (.inl j)) ^ 2 := by
        rw [hu]
        change (‖z‖⁻¹ * z.ofLp (.inl j)) ^ 2 = _
        ring
      rw [Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h)]
      have hsum_j :
          (∑ j : mB ⊕ mB, ((TauCeti.sphereDirection e₁ z).val (.inl j)) ^ 2) =
            ∑ j : mB ⊕ mB, (‖z‖⁻¹) ^ 2 * (z.ofLp (.inl j)) ^ 2 :=
        Finset.sum_congr rfl fun j _ ↦ hterm j
      change fT (‖p.1‖, ‖p.2‖) =
        ∑ j : mB ⊕ mB, ((TauCeti.sphereDirection e₁ z).val (.inl j)) ^ 2
      rw [hsum_j, ← Finset.mul_sum]
      have hp1_sq : (∑ j : mB ⊕ mB, (z.ofLp (.inl j)) ^ 2) = ‖p.1‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        rfl
      rw [hp1_sq, inv_pow, hz_norm_sq]
      dsimp only [fT]
      rw [div_eq_inv_mul]
    rw [h1, Measure.map_congr hP_ae_eq]
    have hcomp :
        (fun p : E₀ × E₀ ↦ ∑ i ∈ s₁,
          ((TauCeti.sphereDirection e₁ (EuclideanSpace.sumEquivProd.symm p)).val i) ^ 2) =
          (fun u : Metric.sphere (0 : E₁) 1 ↦ ∑ i ∈ s₁, (u.val i) ^ 2) ∘
            (TauCeti.sphereDirection e₁ ∘ EuclideanSpace.sumEquivProd.symm) := rfl
    have hs1_meas : Measurable (fun u : Metric.sphere (0 : E₁) 1 ↦ ∑ i ∈ s₁, (u.val i) ^ 2) := by
      refine Continuous.measurable ?_
      generalize s₁ = S
      induction S using Finset.cons_induction with
      | empty => exact continuous_const
      | cons a s ha ih =>
        simp_rw [Finset.sum_cons]
        exact (((PiLp.continuous_apply 2 (fun _ ↦ ℝ) a).comp
          continuous_subtype_val).pow 2).add ih
    rw [hcomp, ← Measure.map_map hs1_meas
        ((TauCeti.measurable_sphereDirection e₁).comp
          EuclideanSpace.sumEquivProd.symm.continuous.measurable),
      ← Measure.map_map (TauCeti.measurable_sphereDirection e₁)
        EuclideanSpace.sumEquivProd.symm.continuous.measurable,
      hP_sum, TauCeti.Probability.stdGaussian_map_sphereDirection e₁,
      TauCeti.Probability.map_sum_sq_uniformSphereMeasure hs₁_ne hs₁c_ne, hs₁_card, hs₁c_card]
    have hcard_eq : ((2 * Fintype.card mB : ℕ) : ℝ) / 2 = dB := by
      rw [Nat.cast_mul, Nat.cast_ofNat, card_qubitIdx]
      push_cast [dB]
      ring
    rw [hcard_eq]
  have h_sph_law : (σ₀.prod σ₀).map fS' = betaMeasure (dB - 1) 1 := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply hfS'_cont.measurable hB,
      Measure.prod_apply (hfS'_cont.measurable hB)]
    have hrow (u₀' : Metric.sphere (0 : E₀) 1) :
        σ₀ (Prod.mk u₀' ⁻¹' (fS' ⁻¹' B)) = betaMeasure (dB - 1) 1 B := by
      have hpre : Prod.mk u₀' ⁻¹' (fS' ⁻¹' B) = (fun u₁ ↦ fS' (u₀', u₁)) ⁻¹' B := rfl
      have hmap_eq : σ₀ ((fun u₁ ↦ fS' (u₀', u₁)) ⁻¹' B) =
          (σ₀.map (fun u₁ ↦ fS' (u₀', u₁))) B :=
        (Measure.map_apply
          (hfS'_cont.comp (continuous_const.prodMk continuous_id)).measurable hB).symm
      rw [hpre, hmap_eq, uniformSphereMeasure_one_sub_norm_inner_sq hmB u₀', card_qubitIdx]
      push_cast [dB]
      rfl
    simp_rw [hrow, lintegral_const, measure_univ, mul_one]
  rw [h_to_sphere, h_to_P, Measure.map_congr h_ae_eq]
  have hF_comp :
      F = (fun z : ℝ × ℝ ↦ (1 / 2 : ℝ) * (4 * z.1 * (1 - z.1)) * z.2) ∘
        (Prod.map fT fS' ∘ Φ) := rfl
  rw [hF_comp, ← Measure.map_map (by fun_prop) ((hfT_meas.prodMap hfS'_cont.measurable).comp
      hΦ_meas),
    ← Measure.map_map (hfT_meas.prodMap hfS'_cont.measurable) hΦ_meas, hΦ_map,
    ← Measure.map_prod_map (χ₀.prod χ₀) (σ₀.prod σ₀) hfT_meas hfS'_cont.measurable,
    h_chi_law, h_sph_law, hasLaw_linearEntanglementEntropy_two_mul hdB1]

end Papers.arxiv_2501_19261
