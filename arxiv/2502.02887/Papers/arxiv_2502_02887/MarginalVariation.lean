module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samir M. Perlaza, Gaetan Bisson,
   "Variations on the Expectation due to Changes in the Probability Measure", arXiv:2502.02887
   (v2), https://arxiv.org/abs/2502.02887v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.LautumInformation
public import Papers.arxiv_2502_02887.ExpectedVariation

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference

/-!
# Marginal-Versus-Conditional Variations, Mutual Information, and Lautum Information

This module formalizes Section 5 of Samir M. Perlaza and Gaetan Bisson,
*"Variations on the Expectation due to Changes in the Probability Measure"* (`arXiv:2502.02887v2`),
introducing mutual information $I(P_{Y|X}; P_X)$ and lautum information $L(P_{Y|X}; P_X)$ on
Euclidean Borel conditional probability measures bridged to canonical
`InformationTheory.channelMutualInfo` and `InformationTheory.channelLautumInfo`, proving the two
intermediate divergence identities and Theorem 8 characterizing
$\bar{\mathsf{G}}_h(P_Y, P_{Y|X}, P_X)$, proving Corollary 9 for Gibbs conditional probability
measures where $\bar{\mathsf{G}}_h(P_Y^{(h,Q,\lambda)}, P_{Y|X}^{(h,Q,\lambda)}, P_X) =
\frac{1}{\lambda}(I + L)$, and exhibiting a concrete non-degenerate intended-domain witness on
$\mathbb{R}^1$ with strictly positive variation, mutual information, and lautum information.

## Main declarations

* `Papers.arxiv_2502_02887.mutualInfo`, `Papers.arxiv_2502_02887.mutualInfo_def`,
  `Papers.arxiv_2502_02887.lautumInfo`, `Papers.arxiv_2502_02887.lautumInfo_def`,
  `Papers.arxiv_2502_02887.mutualInfo_eq_toReal_channelMutualInfo`,
  `Papers.arxiv_2502_02887.lautumInfo_eq_toReal_channelLautumInfo`,
  `Papers.arxiv_2502_02887.mutualInfo_nonneg`, `Papers.arxiv_2502_02887.lautumInfo_nonneg`:
  mutual and lautum information for conditional probability measures and their bridges to canonical
  `InformationTheory.channelMutualInfo` and `InformationTheory.channelLautumInfo`.
* `Papers.arxiv_2502_02887.integral_relEntropy_eq_mutualInfo_add`,
  `Papers.arxiv_2502_02887.integral_relEntropy_marginal_gibbs_eq`: the two intermediate
  decomposition identities in the proof of Theorem 8.
* `Papers.arxiv_2502_02887.theorem8_marginal_variation`,
  `Papers.arxiv_2502_02887.theorem8_marginal_variation_channelInfo`: Theorem 8 expressing
  $\bar{\mathsf{G}}_h(P_Y, P_{Y|X}, P_X)$ via mutual information, lautum information, and Gibbs
  log-likelihood-ratio expectations.
* `Papers.arxiv_2502_02887.corollary9_gibbs_marginal_variation`,
  `Papers.arxiv_2502_02887.corollary9_gibbs_marginal_variation_channelInfo`: Corollary 9 showing
  that for an $(h, Q, \lambda)$-Gibbs conditional probability measure ($\lambda \neq 0$),
  $\bar{\mathsf{G}}_h(P_Y^{(h,Q,\lambda)}, P_{Y|X}^{(h,Q,\lambda)}, P_X) =
  \frac{1}{\lambda}\bigl(I(P_{Y|X}^{(h,Q,\lambda)}; P_X) +
  L(P_{Y|X}^{(h,Q,\lambda)}; P_X)\bigr)$.
* `Papers.arxiv_2502_02887.exists_nondegenerate_gibbs_marginal_variation_witness`: concrete
  non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 1)` with quadratic interaction
  $h(x, y) = \|x - y\|^2$, $\lambda = 1$, and symmetric two-point reference and input distributions,
  satisfying all hypotheses of Theorem 8 and Corollary 9 with $0 < I$, $0 < L$, and
  $\bar{\mathsf{G}}_h = I + L = \frac{e - 1}{2(e + 1)} > 0$.

## Source correspondence

* `V2-PerlazaBisson-Arxiv.tex` (`arXiv:2502.02887v2`), Section 5:
  definitions of $I(P_{Y|X}; P_X)$ and $L(P_{Y|X}; P_X)$ (Eqs. (32)–(33), lines 580–581),
  Theorem 8 (`\label{TheoremDecember25at20h12in2024Nice}`,
  Eq. (34) `\label{EqDecember24at17h55Nice}`), intermediate proof identities (Eqs. (35)–(37):
  `\label{EqDecember24at13h57in2024Nice}`, and
  `\label{EqDecember24at17h46in2024Nice}`), and Corollary 9 (Eqs. (38)–(39), lines 697–708).

## Formalization Notes

None in Section 5.
-/

@[expose] public section

namespace Papers.arxiv_2502_02887

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section MutualAndLautumInfo

variable {n m : ℕ}

/-- Mutual information $I(P_{Y|X}; P_X) = \int D(P_{Y|X=x} \Vert P_Y)\,\mathrm{d}P_X(x)$ for a
conditional probability measure $P_{Y|X}$ and input measure $P_X$, where $P_Y = P_{Y|X} \circ_m
P_X$. -/
noncomputable def mutualInfo (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x, relEntropy (PYX x) (marginalMeasure PYX PX) ∂PX

/-- Definitional unfolding of `mutualInfo`. -/
theorem mutualInfo_def (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) :
    mutualInfo PYX PX = ∫ x, relEntropy (PYX x) (marginalMeasure PYX PX) ∂PX :=
  rfl

/-- Lautum information $L(P_{Y|X}; P_X) = \int D(P_Y \Vert P_{Y|X=x})\,\mathrm{d}P_X(x)$ for a
conditional probability measure $P_{Y|X}$ and input measure $P_X$, where $P_Y = P_{Y|X} \circ_m
P_X$. -/
noncomputable def lautumInfo (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x, relEntropy (marginalMeasure PYX PX) (PYX x) ∂PX

/-- Definitional unfolding of `lautumInfo`. -/
theorem lautumInfo_def (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) :
    lautumInfo PYX PX = ∫ x, relEntropy (marginalMeasure PYX PX) (PYX x) ∂PX :=
  rfl

/-- Bridge identifying `mutualInfo PYX PX` with
`(InformationTheory.channelMutualInfo PX PYX).toReal` whenever the canonical channel mutual
information is finite. -/
theorem mutualInfo_eq_toReal_channelMutualInfo (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure PX] [IsMarkovKernel PYX]
    (hfin : InformationTheory.channelMutualInfo PX PYX ≠ ∞) :
    mutualInfo PYX PX = (InformationTheory.channelMutualInfo PX PYX).toReal :=
  (InformationTheory.toReal_channelMutualInfo_eq_integral_llr PX PYX hfin).2.symm

/-- Bridge identifying `lautumInfo PYX PX` with
`(InformationTheory.channelLautumInfo PX PYX).toReal` whenever the canonical channel lautum
information is finite. -/
theorem lautumInfo_eq_toReal_channelLautumInfo (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure PX] [IsMarkovKernel PYX]
    (hfin : InformationTheory.channelLautumInfo PX PYX ≠ ∞) :
    lautumInfo PYX PX = (InformationTheory.channelLautumInfo PX PYX).toReal :=
  (InformationTheory.toReal_channelLautumInfo_eq_integral_llr PX PYX hfin).2.symm

/-- Nonnegativity of finite mutual information. -/
theorem mutualInfo_nonneg (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure PX] [IsMarkovKernel PYX]
    (hfin : InformationTheory.channelMutualInfo PX PYX ≠ ∞) :
    0 ≤ mutualInfo PYX PX := by
  rw [mutualInfo_eq_toReal_channelMutualInfo PYX PX hfin]
  exact ENNReal.toReal_nonneg

/-- Nonnegativity of finite lautum information. -/
theorem lautumInfo_nonneg (PYX : CondProbMeasure n m)
    (PX : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure PX] [IsMarkovKernel PYX]
    (hfin : InformationTheory.channelLautumInfo PX PYX ≠ ∞) :
    0 ≤ lautumInfo PYX PX := by
  rw [lautumInfo_eq_toReal_channelLautumInfo PYX PX hfin]
  exact ENNReal.toReal_nonneg

end MutualAndLautumInfo

section MarginalVariationTheorems

variable {n m : ℕ}

private lemma integral_marginalMeasure_eq_integral_kernel
    {PYX : CondProbMeasure n m} {PX : Measure (EuclideanSpace ℝ (Fin n))}
    [IsProbabilityMeasure PX] [IsMarkovKernel PYX]
    {f : EuclideanSpace ℝ (Fin m) → ℝ}
    (hf : Integrable f (marginalMeasure PYX PX)) :
    (∀ᵐ x ∂PX, Integrable f (PYX x)) ∧
      Integrable (fun x ↦ ∫ y, f y ∂(PYX x)) PX ∧
      ∫ x, ∫ y, f y ∂(PYX x) ∂PX = ∫ y, f y ∂(marginalMeasure PYX PX) := by
  have hcp : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦ f p.2)
      (PX ⊗ₘ PYX) :=
    (Measure.integrable_compProd_snd_iff hf.1).mpr hf
  refine ⟨Measure.ae_integrable_of_integrable_comp hf, ?_, ?_⟩
  · simpa [Measure.compProd, Kernel.prodMkLeft_apply, Kernel.const_apply] using
      hcp.integral_compProd
  · have hmap_eq : Measure.map Prod.snd (PX ⊗ₘ PYX) = marginalMeasure PYX PX := by
      rw [← Measure.snd, Measure.snd_compProd, marginalMeasure_def]
    rw [← Measure.integral_compProd hcp, marginalMeasure_def, ← Measure.snd_compProd,
      Measure.snd, integral_map measurable_snd.aemeasurable (hmap_eq ▸ hf.1)]

private lemma integrable_llr_gibbs_of_ac
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {P₀ P : Measure (EuclideanSpace ℝ (Fin m))}
    [IsProbabilityMeasure P] (hP₀ : IsGibbsProbMeasure h Q lam x P₀)
    (hPQ : P ≪ Q) (hiP : Integrable (fun y ↦ h x y) P)
    (hllrPQ : Integrable (MeasureTheory.llr P Q) P) :
    Integrable (MeasureTheory.llr P P₀) P := by
  have : IsProbabilityMeasure P₀ := hP₀.isProbabilityMeasure
  have hQP₀ : Q ≪ P₀ := hP₀.ref_absolutelyContinuous
  have hP_P₀ : P ≪ P₀ := hPQ.trans hQP₀
  have hllr_add := TauCeti.llr_add_llr hPQ hP_P₀
  have hllr_gibbs : MeasureTheory.llr P₀ Q =ᵐ[P] fun y ↦ -lam * h x y - K h Q x (-lam) := by
    filter_upwards [hPQ hP₀.ae_rnDeriv] with y hy
    change (P₀.rnDeriv Q y).toReal = Real.exp (-lam * h x y - K h Q x (-lam)) at hy
    rw [MeasureTheory.llr_def]
    dsimp only
    rw [hy, Real.log_exp]
  have hllr_QP₀ : MeasureTheory.llr Q P₀ =ᵐ[P] fun y ↦ lam * h x y + K h Q x (-lam) := by
    filter_upwards [hPQ (neg_llr hQP₀), hllr_gibbs] with y hneg hgibbs
    have hneg' : -MeasureTheory.llr Q P₀ y = MeasureTheory.llr P₀ Q y := hneg
    linarith
  have hae : MeasureTheory.llr P P₀ =ᵐ[P]
      fun y ↦ MeasureTheory.llr P Q y + (lam * h x y + K h Q x (-lam)) := by
    filter_upwards [hllr_add, hllr_QP₀] with y hadd hqp
    have hadd' : MeasureTheory.llr P Q y + MeasureTheory.llr Q P₀ y =
        MeasureTheory.llr P P₀ y := hadd
    rw [← hadd', hqp]
  exact (hllrPQ.add ((hiP.const_mul lam).add (integrable_const _))).congr hae.symm

/-- Decomposition of averaged conditional relative entropy against a $\sigma$-finite reference
measure $Q$ into mutual information and marginal divergence:
$\int D(P_{Y|X=x} \Vert Q)\,\mathrm{d}P_X(x) = I(P_{Y|X}; P_X) + D(P_Y \Vert Q)$, together with
$P_X$-integrability of $x \mapsto D(P_{Y|X=x} \Vert Q)$. -/
theorem integral_relEntropy_eq_mutualInfo_add
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q]
    {PYX : CondProbMeasure n m} (PX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure PX] [IsMarkovKernel PYX]
    (hPYX_Q : ∀ x, PYX x ≪ Q)
    (hPYX_PY : ∀ x, PYX x ≪ marginalMeasure PYX PX)
    (hllrY : Integrable (MeasureTheory.llr (marginalMeasure PYX PX) Q) (marginalMeasure PYX PX))
    (hllrPYX : ∀ x, Integrable (MeasureTheory.llr (PYX x) Q) (PYX x))
    (hI : Integrable (fun x ↦ relEntropy (PYX x) (marginalMeasure PYX PX)) PX) :
    Integrable (fun x ↦ relEntropy (PYX x) Q) PX ∧
      ∫ x, relEntropy (PYX x) Q ∂PX =
        mutualInfo PYX PX + relEntropy (marginalMeasure PYX PX) Q := by
  let PY := marginalMeasure PYX PX
  have : IsProbabilityMeasure PY := isProbabilityMeasure_marginalMeasure PYX PX
  obtain ⟨hae_int, hint_outer, hcomp_eq⟩ := integral_marginalMeasure_eq_integral_kernel hllrY
  have hae_rel : (fun x ↦ relEntropy (PYX x) Q) =ᵐ[PX]
      fun x ↦ relEntropy (PYX x) PY + ∫ y, MeasureTheory.llr PY Q y ∂(PYX x) := by
    filter_upwards [hae_int] with x hx
    have hadd := TauCeti.llr_add_llr (hPYX_PY x) (hPYX_Q x)
    have hsub : MeasureTheory.llr (PYX x) PY =ᵐ[PYX x]
        fun y ↦ MeasureTheory.llr (PYX x) Q y - MeasureTheory.llr PY Q y := by
      filter_upwards [hadd] with y hy
      have hy' : MeasureTheory.llr (PYX x) PY y + MeasureTheory.llr PY Q y =
          MeasureTheory.llr (PYX x) Q y := hy
      linarith
    have hint_py : Integrable (MeasureTheory.llr (PYX x) PY) (PYX x) :=
      ((hllrPYX x).sub hx).congr hsub.symm
    rw [relEntropy_def, ← integral_congr_ae hadd]
    exact integral_add hint_py hx
  refine ⟨(hI.add hint_outer).congr hae_rel.symm, ?_⟩
  rw [integral_congr_ae hae_rel, integral_add hI hint_outer, mutualInfo_def, hcomp_eq,
    relEntropy_def]

/-- Decomposition of averaged marginal-to-Gibbs relative entropy into lautum information and an
averaged log-likelihood-ratio integral:
$\int D(P_Y \Vert P^{(h,Q,\lambda)}_{Y|X=x})\,\mathrm{d}P_X(x) = L(P_{Y|X}; P_X) +
\int \int \log\bigl(\frac{\mathrm{d}P_{Y|X=x}}{\mathrm{d}P^{(h,Q,\lambda)}_{Y|X=x}}(y)\bigr)
\,\mathrm{d}P_Y(y)\,\mathrm{d}P_X(x)$, together with $P_X$-integrability of
$x \mapsto D(P_Y \Vert P^{(h,Q,\lambda)}_{Y|X=x})$. -/
theorem integral_relEntropy_marginal_gibbs_eq
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ}
    {P₀ PYX : CondProbMeasure n m} (PX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure PX] [IsMarkovKernel PYX]
    (hP₀ : IsGibbsCondProbMeasure h Q lam P₀)
    (hPY_Q : marginalMeasure PYX PX ≪ Q)
    (hPY_PYX : ∀ x, marginalMeasure PYX PX ≪ PYX x)
    (hiY : ∀ x, Integrable (fun y ↦ h x y) (marginalMeasure PYX PX))
    (hllrY : Integrable (MeasureTheory.llr (marginalMeasure PYX PX) Q) (marginalMeasure PYX PX))
    (hllr_PY_PYX : ∀ᵐ x ∂PX,
      Integrable (MeasureTheory.llr (marginalMeasure PYX PX) (PYX x)) (marginalMeasure PYX PX))
    (hL : Integrable (fun x ↦ relEntropy (marginalMeasure PYX PX) (PYX x)) PX)
    (hcross : Integrable
      (fun x ↦ ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(marginalMeasure PYX PX)) PX) :
    Integrable (fun x ↦ relEntropy (marginalMeasure PYX PX) (P₀ x)) PX ∧
      ∫ x, relEntropy (marginalMeasure PYX PX) (P₀ x) ∂PX =
        lautumInfo PYX PX +
          ∫ x, ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(marginalMeasure PYX PX) ∂PX := by
  let PY := marginalMeasure PYX PX
  have : IsProbabilityMeasure PY := isProbabilityMeasure_marginalMeasure PYX PX
  have : IsMarkovKernel P₀ := hP₀.1
  have hae_rel : (fun x ↦ relEntropy PY (P₀ x)) =ᵐ[PX]
      fun x ↦ relEntropy PY (PYX x) + ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂PY := by
    filter_upwards [hllr_PY_PYX] with x hx
    have hPY_P₀ : PY ≪ P₀ x := hPY_Q.trans (hP₀.2 x).ref_absolutelyContinuous
    have hadd := TauCeti.llr_add_llr (hPY_PYX x) hPY_P₀
    have hint_P₀ : Integrable (MeasureTheory.llr PY (P₀ x)) PY :=
      integrable_llr_gibbs_of_ac (hP₀.2 x) hPY_Q (hiY x) hllrY
    have hsub : MeasureTheory.llr (PYX x) (P₀ x) =ᵐ[PY]
        fun y ↦ MeasureTheory.llr PY (P₀ x) y - MeasureTheory.llr PY (PYX x) y := by
      filter_upwards [hadd] with y hy
      have hy' : MeasureTheory.llr PY (PYX x) y + MeasureTheory.llr (PYX x) (P₀ x) y =
          MeasureTheory.llr PY (P₀ x) y := hy
      linarith
    have hint_cross : Integrable (MeasureTheory.llr (PYX x) (P₀ x)) PY :=
      (hint_P₀.sub hx).congr hsub.symm
    rw [relEntropy_def, ← integral_congr_ae hadd]
    exact integral_add hx hint_cross
  refine ⟨(hL.add hcross).congr hae_rel.symm, ?_⟩
  rw [integral_congr_ae hae_rel, integral_add hL hcross, lautumInfo_def]

/-- Closed-form characterization of the marginal-versus-conditional expected variation
$\bar{\mathsf{G}}_h(P_Y, P_{Y|X}, P_X)$ in terms of mutual information $I(P_{Y|X}; P_X)$,
lautum information $L(P_{Y|X}; P_X)$, and expectations of the log-likelihood ratio between
$P_{Y|X=x}$ and an $(h, Q, \lambda)$-Gibbs conditional probability measure $P_0(x)$
($\lambda \neq 0$). -/
theorem theorem8_marginal_variation
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam ≠ 0)
    {P₀ PYX : CondProbMeasure n m} (PX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure PX] [IsMarkovKernel PYX]
    (hP₀ : IsGibbsCondProbMeasure h Q lam P₀)
    (hPY_Q : marginalMeasure PYX PX ≪ Q)
    (hPYX_Q : ∀ x, PYX x ≪ Q)
    (hPY_PYX : ∀ x, marginalMeasure PYX PX ≪ PYX x)
    (hPYX_PY : ∀ x, PYX x ≪ marginalMeasure PYX PX)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hiY : ∀ x, Integrable (fun y ↦ h x y) (marginalMeasure PYX PX))
    (hiPYX : ∀ x, Integrable (fun y ↦ h x y) (PYX x))
    (hllrY : Integrable (MeasureTheory.llr (marginalMeasure PYX PX) Q) (marginalMeasure PYX PX))
    (hllrPYX : ∀ x, Integrable (MeasureTheory.llr (PYX x) Q) (PYX x))
    (hllr_PY_PYX : ∀ᵐ x ∂PX,
      Integrable (MeasureTheory.llr (marginalMeasure PYX PX) (PYX x)) (marginalMeasure PYX PX))
    (hI : Integrable (fun x ↦ relEntropy (PYX x) (marginalMeasure PYX PX)) PX)
    (hL : Integrable (fun x ↦ relEntropy (marginalMeasure PYX PX) (PYX x)) PX)
    (hcross : Integrable
      (fun x ↦ ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(marginalMeasure PYX PX)) PX)
    (hself : Integrable (fun x ↦ ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(PYX x)) PX) :
    GBar h (ProbabilityTheory.Kernel.const _ (marginalMeasure PYX PX)) PYX PX =
      (1 / lam) * (mutualInfo PYX PX + lautumInfo PYX PX +
        (∫ x, ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(marginalMeasure PYX PX) ∂PX) -
        ∫ x, ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(PYX x) ∂PX) := by
  let PY := marginalMeasure PYX PX
  have : IsProbabilityMeasure PY := isProbabilityMeasure_marginalMeasure PYX PX
  have hth6 := theorem6_expected_variation hlam PX hP₀
    (P₁ := ProbabilityTheory.Kernel.const _ PY) (P₂ := PYX)
    (fun _ ↦ hPY_Q) hPYX_Q hi₀ hiY hiPYX (fun _ ↦ hllrY) hllrPYX
  obtain ⟨hint_PYX_Q, heq_I⟩ :=
    integral_relEntropy_eq_mutualInfo_add PX hPYX_Q hPYX_PY hllrY hllrPYX hI
  obtain ⟨hint_PY_P₀, heq_L⟩ :=
    integral_relEntropy_marginal_gibbs_eq PX hP₀ hPY_Q hPY_PYX hiY hllrY hllr_PY_PYX hL hcross
  have hint_self : Integrable (fun x ↦ relEntropy (PYX x) (P₀ x)) PX := hself
  have hint_const : Integrable (fun _ : EuclideanSpace ℝ (Fin n) ↦ relEntropy PY Q) PX :=
    integrable_const _
  have hsub1 := integral_sub hint_PY_P₀ hint_self
  have hadd2 := integral_add (hint_PY_P₀.sub hint_self) hint_PYX_Q
  have hsub3 := integral_sub ((hint_PY_P₀.sub hint_self).add hint_PYX_Q) hint_const
  dsimp only [Pi.sub_apply, Pi.add_apply] at hsub1 hadd2 hsub3
  have hconst_int : ∫ _ : EuclideanSpace ℝ (Fin n), relEntropy PY Q ∂PX = relEntropy PY Q := by
    simp [integral_const]
  rw [hth6]
  simp only [Kernel.const_apply]
  rw [hsub3, hadd2, hsub1, heq_I, heq_L, hconst_int]
  have hself_eq : ∫ x, relEntropy (PYX x) (P₀ x) ∂PX =
      ∫ x, ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(PYX x) ∂PX := rfl
  rw [hself_eq]
  ring

/-- Version of `theorem8_marginal_variation` stated directly in terms of the canonical
`InformationTheory.channelMutualInfo` and `InformationTheory.channelLautumInfo`. -/
theorem theorem8_marginal_variation_channelInfo
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam ≠ 0)
    {P₀ PYX : CondProbMeasure n m} (PX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure PX] [IsMarkovKernel PYX]
    (hP₀ : IsGibbsCondProbMeasure h Q lam P₀)
    (hPY_Q : marginalMeasure PYX PX ≪ Q)
    (hPYX_Q : ∀ x, PYX x ≪ Q)
    (hPY_PYX : ∀ x, marginalMeasure PYX PX ≪ PYX x)
    (hPYX_PY : ∀ x, PYX x ≪ marginalMeasure PYX PX)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hiY : ∀ x, Integrable (fun y ↦ h x y) (marginalMeasure PYX PX))
    (hiPYX : ∀ x, Integrable (fun y ↦ h x y) (PYX x))
    (hllrY : Integrable (MeasureTheory.llr (marginalMeasure PYX PX) Q) (marginalMeasure PYX PX))
    (hllrPYX : ∀ x, Integrable (MeasureTheory.llr (PYX x) Q) (PYX x))
    (hI : InformationTheory.channelMutualInfo PX PYX ≠ ∞)
    (hL : InformationTheory.channelLautumInfo PX PYX ≠ ∞)
    (hcross : Integrable
      (fun x ↦ ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(marginalMeasure PYX PX)) PX)
    (hself : Integrable (fun x ↦ ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(PYX x)) PX) :
    GBar h (ProbabilityTheory.Kernel.const _ (marginalMeasure PYX PX)) PYX PX =
      (1 / lam) * ((InformationTheory.channelMutualInfo PX PYX).toReal +
        (InformationTheory.channelLautumInfo PX PYX).toReal +
        (∫ x, ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(marginalMeasure PYX PX) ∂PX) -
        ∫ x, ∫ y, MeasureTheory.llr (PYX x) (P₀ x) y ∂(PYX x) ∂PX) := by
  have hI_int : Integrable (fun x ↦ relEntropy (PYX x) (marginalMeasure PYX PX)) PX :=
    (InformationTheory.toReal_channelMutualInfo_eq_integral_llr PX PYX hI).1
  have hL_int : Integrable (fun x ↦ relEntropy (marginalMeasure PYX PX) (PYX x)) PX :=
    (InformationTheory.toReal_channelLautumInfo_eq_integral_llr PX PYX hL).1
  have hllr_PY_PYX : ∀ᵐ x ∂PX,
      Integrable (MeasureTheory.llr (marginalMeasure PYX PX) (PYX x)) (marginalMeasure PYX PX) := by
    have hmeas : Measurable fun x ↦ InformationTheory.klDiv (PYX ∘ₘ PX) (PYX x) := by
      simpa only [Kernel.const_apply] using
        Kernel.measurable_klDiv (Kernel.const _ (PYX ∘ₘ PX)) PYX
    have hlt : ∫⁻ x, InformationTheory.klDiv (PYX ∘ₘ PX) (PYX x) ∂PX ≠ ∞ := by
      rwa [← InformationTheory.channelLautumInfo_eq_lintegral_klDiv]
    filter_upwards [ae_lt_top hmeas hlt] with x hx
    exact (InformationTheory.klDiv_ne_top_iff.mp hx.ne).2
  rw [← mutualInfo_eq_toReal_channelMutualInfo PYX PX hI,
    ← lautumInfo_eq_toReal_channelLautumInfo PYX PX hL]
  exact theorem8_marginal_variation hlam PX hP₀ hPY_Q hPYX_Q hPY_PYX hPYX_PY hi₀ hiY hiPYX
    hllrY hllrPYX hllr_PY_PYX hI_int hL_int hcross hself

/-- When $P_{Y|X} = P_0$ is an $(h, Q, \lambda)$-Gibbs conditional probability measure
($\lambda \neq 0$) and $P_Y = P_0 \circ_m P_X$ is its output marginal, mutual absolute continuity
with $Q$ and $P_0(x)$ holds automatically and the two residual log-likelihood-ratio terms vanish,
yielding $\bar{\mathsf{G}}_h(P_Y, P_0, P_X) = \frac{1}{\lambda}\bigl(I(P_0; P_X) +
L(P_0; P_X)\bigr)$. -/
theorem corollary9_gibbs_marginal_variation
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam ≠ 0)
    {P₀ : CondProbMeasure n m} (PX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure PX] (hP₀ : IsGibbsCondProbMeasure h Q lam P₀)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hiY : ∀ x, Integrable (fun y ↦ h x y) (marginalMeasure P₀ PX))
    (hI : InformationTheory.channelMutualInfo PX P₀ ≠ ∞)
    (hL : InformationTheory.channelLautumInfo PX P₀ ≠ ∞) :
    GBar h (ProbabilityTheory.Kernel.const _ (marginalMeasure P₀ PX)) P₀ PX =
      (1 / lam) * (mutualInfo P₀ PX + lautumInfo P₀ PX) := by
  let PY := marginalMeasure P₀ PX
  have : IsMarkovKernel P₀ := hP₀.1
  have : IsProbabilityMeasure PY := isProbabilityMeasure_marginalMeasure P₀ PX
  have hPY_Q : PY ≪ Q := Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ by
    rw [marginalMeasure_apply P₀ PX hs]
    exact (lintegral_eq_zero_iff (P₀.measurable_coe hs)).mpr
      (ae_of_all _ fun x ↦ (hP₀.2 x).absolutelyContinuous hQs)
  have hQ_PY : Q ≪ PY := Measure.AbsolutelyContinuous.mk fun s hs hPYs ↦ by
    rw [marginalMeasure_apply P₀ PX hs, lintegral_eq_zero_iff (P₀.measurable_coe hs)] at hPYs
    have : (ae PX).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero PX)
    obtain ⟨x, hx⟩ := hPYs.exists
    exact (hP₀.2 x).ref_absolutelyContinuous hx
  have hP₀_Q : ∀ x, P₀ x ≪ Q := fun x ↦ (hP₀.2 x).absolutelyContinuous
  have hPY_P₀ : ∀ x, PY ≪ P₀ x := fun x ↦ hPY_Q.trans (hP₀.2 x).ref_absolutelyContinuous
  have hP₀_PY : ∀ x, P₀ x ≪ PY := fun x ↦ (hP₀_Q x).trans hQ_PY
  have hllrP₀ : ∀ x, Integrable (MeasureTheory.llr (P₀ x) Q) (P₀ x) := fun x ↦ by
    have hae : MeasureTheory.llr (P₀ x) Q =ᵐ[P₀ x] fun y ↦ -lam * h x y - K h Q x (-lam) := by
      filter_upwards [(hP₀_Q x) (hP₀.2 x).ae_rnDeriv] with y hy
      change ((P₀ x).rnDeriv Q y).toReal = Real.exp (-lam * h x y - K h Q x (-lam)) at hy
      rw [MeasureTheory.llr_def]
      dsimp only
      rw [hy, Real.log_exp]
    exact (((hi₀ x).const_mul (-lam)).sub (integrable_const _)).congr hae.symm
  have hllrY : Integrable (MeasureTheory.llr PY Q) PY := by
    have hmeas : Measurable fun x ↦ InformationTheory.klDiv (P₀ ∘ₘ PX) (P₀ x) := by
      simpa only [Kernel.const_apply] using
        Kernel.measurable_klDiv (Kernel.const _ (P₀ ∘ₘ PX)) P₀
    have hlt : ∫⁻ x, InformationTheory.klDiv (P₀ ∘ₘ PX) (P₀ x) ∂PX ≠ ∞ := by
      rwa [← InformationTheory.channelLautumInfo_eq_lintegral_klDiv]
    have hae_lt := ae_lt_top hmeas hlt
    have : (ae PX).NeBot := ae_neBot.mpr (IsProbabilityMeasure.ne_zero PX)
    obtain ⟨x₀, hx₀⟩ := hae_lt.exists
    have hint_x₀ : Integrable (MeasureTheory.llr PY (P₀ x₀)) PY :=
      (InformationTheory.klDiv_ne_top_iff.mp hx₀.ne).2
    have hadd := TauCeti.llr_add_llr (hPY_P₀ x₀) hPY_Q
    have hgibbs_PY : MeasureTheory.llr (P₀ x₀) Q =ᵐ[PY]
        fun y ↦ -lam * h x₀ y - K h Q x₀ (-lam) := by
      filter_upwards [hPY_Q (hP₀.2 x₀).ae_rnDeriv] with y hy
      change ((P₀ x₀).rnDeriv Q y).toReal = Real.exp (-lam * h x₀ y - K h Q x₀ (-lam)) at hy
      rw [MeasureTheory.llr_def]
      dsimp only
      rw [hy, Real.log_exp]
    have hint_gibbs : Integrable (MeasureTheory.llr (P₀ x₀) Q) PY :=
      (((hiY x₀).const_mul (-lam)).sub (integrable_const _)).congr hgibbs_PY.symm
    exact (hint_x₀.add hint_gibbs).congr hadd
  have hcross_zero : (fun x ↦ ∫ y, MeasureTheory.llr (P₀ x) (P₀ x) y ∂PY) = 0 := by
    ext x
    rw [integral_congr_ae ((hPY_P₀ x) (llr_self (P₀ x)))]
    simp
  have hself_zero : (fun x ↦ ∫ y, MeasureTheory.llr (P₀ x) (P₀ x) y ∂(P₀ x)) = 0 := by
    ext x
    exact relEntropy_self (P₀ x)
  have hcross_int : Integrable (fun x ↦ ∫ y, MeasureTheory.llr (P₀ x) (P₀ x) y ∂PY) PX := by
    rw [hcross_zero]
    exact integrable_zero _ _ _
  have hself_int : Integrable (fun x ↦ ∫ y, MeasureTheory.llr (P₀ x) (P₀ x) y ∂(P₀ x)) PX := by
    rw [hself_zero]
    exact integrable_zero _ _ _
  have hth8 := theorem8_marginal_variation_channelInfo hlam PX hP₀ hPY_Q hP₀_Q hPY_P₀ hP₀_PY
    hi₀ hiY hi₀ hllrY hllrP₀ hI hL hcross_int hself_int
  rw [mutualInfo_eq_toReal_channelMutualInfo P₀ PX hI,
    lautumInfo_eq_toReal_channelLautumInfo P₀ PX hL, hth8]
  have hc0 : ∫ x, ∫ y, MeasureTheory.llr (P₀ x) (P₀ x) y ∂PY ∂PX = 0 := by
    change ∫ x, (fun x ↦ ∫ y, MeasureTheory.llr (P₀ x) (P₀ x) y ∂PY) x ∂PX = 0
    rw [hcross_zero]
    simp
  have hs0 : ∫ x, ∫ y, MeasureTheory.llr (P₀ x) (P₀ x) y ∂(P₀ x) ∂PX = 0 := by
    change ∫ x, (fun x ↦ ∫ y, MeasureTheory.llr (P₀ x) (P₀ x) y ∂(P₀ x)) x ∂PX = 0
    rw [hself_zero]
    simp
  rw [hc0, hs0]
  ring

/-- Version of `corollary9_gibbs_marginal_variation` stated directly in terms of
`InformationTheory.channelMutualInfo` and `InformationTheory.channelLautumInfo`. -/
theorem corollary9_gibbs_marginal_variation_channelInfo
    {h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin m))} [SigmaFinite Q] {lam : ℝ} (hlam : lam ≠ 0)
    {P₀ : CondProbMeasure n m} (PX : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure PX] (hP₀ : IsGibbsCondProbMeasure h Q lam P₀)
    (hi₀ : ∀ x, Integrable (fun y ↦ h x y) (P₀ x))
    (hiY : ∀ x, Integrable (fun y ↦ h x y) (marginalMeasure P₀ PX))
    (hI : InformationTheory.channelMutualInfo PX P₀ ≠ ∞)
    (hL : InformationTheory.channelLautumInfo PX P₀ ≠ ∞) :
    GBar h (ProbabilityTheory.Kernel.const _ (marginalMeasure P₀ PX)) P₀ PX =
      (1 / lam) * ((InformationTheory.channelMutualInfo PX P₀).toReal +
        (InformationTheory.channelLautumInfo PX P₀).toReal) := by
  have : IsMarkovKernel P₀ := hP₀.1
  rw [← mutualInfo_eq_toReal_channelMutualInfo P₀ PX hI,
    ← lautumInfo_eq_toReal_channelLautumInfo P₀ PX hL]
  exact corollary9_gibbs_marginal_variation hlam PX hP₀ hi₀ hiY hI hL

end MarginalVariationTheorems

section IntendedDomainWitness

private noncomputable def pt0 : EuclideanSpace ℝ (Fin 1) := 0

private noncomputable def pt1 : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ 1)

private lemma pt0_ne_pt1 : pt0 ≠ pt1 := by
  intro hEq
  have h0 : pt0 0 = pt1 0 := congrFun (congrArg (⇑(EuclideanSpace.equiv (Fin 1) ℝ)) hEq) 0
  simp [pt0, pt1] at h0

private lemma norm_sq_pt1_sub_pt0 : ‖pt1 - pt0‖ ^ 2 = 1 := by
  rw [pt0, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
  simp [pt1]

private lemma norm_sq_pt0_sub_pt1 : ‖pt0 - pt1‖ ^ 2 = 1 := by
  rw [norm_sub_rev, norm_sq_pt1_sub_pt0]

private noncomputable def twoPointUniform : Measure (EuclideanSpace ℝ (Fin 1)) :=
  ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac pt0 + ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac pt1

private lemma isProbabilityMeasure_twoPointUniform : IsProbabilityMeasure twoPointUniform := by
  refine ⟨?_⟩
  rw [twoPointUniform, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, mul_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma integral_twoPointUniform (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    ∫ y, f y ∂twoPointUniform = (1 / 2 : ℝ) * f pt0 + (1 / 2 : ℝ) * f pt1 := by
  have hf0 : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac pt0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hf1 : Integrable f (ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac pt1) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [twoPointUniform, integral_add_measure hf0 hf1, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, smul_eq_mul]

private lemma lintegral_twoPointUniform {f : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y, f y ∂twoPointUniform =
      ENNReal.ofReal (1 / 2 : ℝ) * f pt0 + ENNReal.ofReal (1 / 2 : ℝ) * f pt1 := by
  rw [twoPointUniform, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac' _ hf, lintegral_dirac' _ hf, smul_eq_mul, smul_eq_mul]

private lemma integrable_twoPointUniform (f : EuclideanSpace ℝ (Fin 1) → ℝ) :
    Integrable f twoPointUniform :=
  ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private noncomputable def witnessH (x y : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  ‖x - y‖ ^ 2

private lemma measurable_witnessH : Measurable (Function.uncurry witnessH) :=
  ((continuous_norm.comp (continuous_fst.sub continuous_snd)).pow 2).measurable

private lemma integrable_exp_witnessH (x : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun y ↦ Real.exp (-(1 : ℝ) * witnessH x y)) twoPointUniform := by
  have : IsProbabilityMeasure twoPointUniform := isProbabilityMeasure_twoPointUniform
  exact sufficient_condition_eq8_nonneg_lambda
    ((continuous_norm.comp (continuous_const.sub continuous_id)).pow 2).measurable
    (fun _ ↦ sq_nonneg _) zero_le_one

private noncomputable def witnessZ : ℝ :=
  (1 + Real.exp (-1)) / 2

private lemma witnessZ_pos : 0 < witnessZ := by
  dsimp only [witnessZ]
  positivity

private noncomputable def witnessP : ℝ :=
  (1 / 2 : ℝ) / witnessZ

private noncomputable def witnessQ : ℝ :=
  ((1 / 2 : ℝ) * Real.exp (-1)) / witnessZ

private lemma witnessP_pos : 0 < witnessP := div_pos (by norm_num) witnessZ_pos

private lemma witnessQ_pos : 0 < witnessQ := div_pos (by positivity) witnessZ_pos

private lemma witnessP_add_witnessQ : witnessP + witnessQ = 1 := by
  dsimp only [witnessP, witnessQ, witnessZ]
  have hZ : (1 + Real.exp (-1)) / 2 ≠ 0 := witnessZ_pos.ne'
  field_simp [hZ]

private lemma witnessP_ne_half : witnessP ≠ 1 / 2 := by
  intro hEq
  have hZ_eq : witnessZ = 1 := by
    dsimp only [witnessP] at hEq
    have hmul : (1 / 2 : ℝ) = (1 / 2 : ℝ) * witnessZ := by
      calc
        (1 / 2 : ℝ) = ((1 / 2 : ℝ) / witnessZ) * witnessZ :=
          (div_mul_cancel₀ _ witnessZ_pos.ne').symm
        _ = (1 / 2 : ℝ) * witnessZ := by rw [hEq]
    linarith
  have hlt : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  dsimp only [witnessZ] at hZ_eq
  linarith

private lemma integral_exp_witnessH_pt0 :
    ∫ y, Real.exp (-(1 : ℝ) * witnessH pt0 y) ∂twoPointUniform = witnessZ := by
  rw [integral_twoPointUniform]
  simp only [witnessH, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero,
    norm_sq_pt0_sub_pt1, mul_one, witnessZ]
  ring

private lemma integral_exp_witnessH_pt1 :
    ∫ y, Real.exp (-(1 : ℝ) * witnessH pt1 y) ∂twoPointUniform = witnessZ := by
  rw [integral_twoPointUniform]
  simp only [witnessH, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero,
    norm_sq_pt1_sub_pt0, mul_one, witnessZ]
  ring

private noncomputable def witnessGibbs : CondProbMeasure 1 1 :=
  have : IsProbabilityMeasure twoPointUniform := isProbabilityMeasure_twoPointUniform
  gibbsCondProbMeasure witnessH twoPointUniform 1

private lemma isGibbsCondProbMeasure_witnessGibbs :
    IsGibbsCondProbMeasure witnessH twoPointUniform 1 witnessGibbs := by
  have : IsProbabilityMeasure twoPointUniform := isProbabilityMeasure_twoPointUniform
  exact isGibbsCondProbMeasure_gibbsCondProbMeasure measurable_witnessH integrable_exp_witnessH

private lemma witnessGibbs_eq_smul_dirac (x : EuclideanSpace ℝ (Fin 1)) :
    witnessGibbs x =
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.exp (-(1 : ℝ) * witnessH x pt0) /
        ∫ z, Real.exp (-(1 : ℝ) * witnessH x z) ∂twoPointUniform)) • Measure.dirac pt0 +
      ENNReal.ofReal ((1 / 2 : ℝ) * (Real.exp (-(1 : ℝ) * witnessH x pt1) /
        ∫ z, Real.exp (-(1 : ℝ) * witnessH x z) ∂twoPointUniform)) • Measure.dirac pt1 := by
  have : IsProbabilityMeasure twoPointUniform := isProbabilityMeasure_twoPointUniform
  have hmf : Measurable fun y ↦ ENNReal.ofReal (Real.exp (-(1 : ℝ) * witnessH x y) /
      ∫ z, Real.exp (-(1 : ℝ) * witnessH x z) ∂twoPointUniform) :=
    ((((continuous_norm.comp (continuous_const.sub continuous_id)).pow 2).measurable.const_mul
      (-1 : ℝ)).exp.div_const _).ennreal_ofReal
  refine Measure.ext fun s hs ↦ ?_
  rw [witnessGibbs, gibbsCondProbMeasure_apply witnessH twoPointUniform 1 measurable_witnessH x,
    gibbsProbMeasure_eq_tilted, Measure.tilted, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_twoPointUniform (hmf.indicator hs), add_apply, smul_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_mul (by norm_num)]
  by_cases h0s : pt0 ∈ s <;> by_cases h1s : pt1 ∈ s <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem, h0s, h1s]

private lemma witnessGibbs_pt0 :
    witnessGibbs pt0 =
      ENNReal.ofReal witnessP • Measure.dirac pt0 +
      ENNReal.ofReal witnessQ • Measure.dirac pt1 := by
  rw [witnessGibbs_eq_smul_dirac pt0, integral_exp_witnessH_pt0]
  congr 2
  · congr 1
    simp only [witnessH, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero,
      witnessP]
    ring
  · congr 1
    simp only [witnessH, norm_sq_pt0_sub_pt1, mul_one, witnessQ]
    ring

private lemma witnessGibbs_pt1 :
    witnessGibbs pt1 =
      ENNReal.ofReal witnessQ • Measure.dirac pt0 +
      ENNReal.ofReal witnessP • Measure.dirac pt1 := by
  rw [witnessGibbs_eq_smul_dirac pt1, integral_exp_witnessH_pt1]
  congr 2
  · congr 1
    simp only [witnessH, norm_sq_pt1_sub_pt0, mul_one, witnessQ]
    ring
  · congr 1
    simp only [witnessH, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero,
      witnessP]
    ring

private lemma marginalMeasure_witnessGibbs :
    marginalMeasure witnessGibbs twoPointUniform = twoPointUniform := by
  refine Measure.ext fun s hs ↦ ?_
  rw [marginalMeasure_apply witnessGibbs twoPointUniform hs,
    lintegral_twoPointUniform (witnessGibbs.measurable_coe hs), witnessGibbs_pt0, witnessGibbs_pt1,
    twoPointUniform]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
  have hhalf_pq : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal witnessP +
      ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal witnessQ = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [← mul_add, ← ENNReal.ofReal_add witnessP_pos.le witnessQ_pos.le, witnessP_add_witnessQ,
      ENNReal.ofReal_one, mul_one]
  have hhalf_qp : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal witnessQ +
      ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal witnessP = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [add_comm]
    exact hhalf_pq
  by_cases h0s : pt0 ∈ s <;> by_cases h1s : pt1 ∈ s
  · simp only [Set.indicator_of_mem h0s, Set.indicator_of_mem h1s, Pi.one_apply, mul_one, mul_add]
    rw [add_add_add_comm, hhalf_pq, hhalf_qp]
  · simp only [Set.indicator_of_mem h0s, Set.indicator_of_notMem h1s, Pi.one_apply, mul_one,
      mul_zero, add_zero]
    exact hhalf_pq
  · simp only [Set.indicator_of_notMem h0s, Set.indicator_of_mem h1s, Pi.one_apply, mul_one,
      mul_zero, zero_add]
    exact hhalf_qp
  · simp only [Set.indicator_of_notMem h0s, Set.indicator_of_notMem h1s, mul_zero, add_zero]

private lemma integrable_witnessH_gibbs (x : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun y ↦ witnessH x y) (witnessGibbs x) := by
  rw [witnessGibbs_eq_smul_dirac x]
  exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure
    ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

private lemma witnessGibbs_channelInfo_ne_top :
    InformationTheory.channelMutualInfo twoPointUniform witnessGibbs ≠ ∞ ∧
      InformationTheory.channelLautumInfo twoPointUniform witnessGibbs ≠ ∞ := by
  have : IsProbabilityMeasure twoPointUniform := isProbabilityMeasure_twoPointUniform
  have hP₀ := isGibbsCondProbMeasure_witnessGibbs
  have : IsMarkovKernel witnessGibbs := hP₀.1
  have hkl_I : ∀ x, InformationTheory.klDiv (witnessGibbs x) twoPointUniform ≠ ∞ := fun x ↦ by
    rw [InformationTheory.klDiv_ne_top_iff]
    refine ⟨(hP₀.2 x).absolutelyContinuous, ?_⟩
    have hae : MeasureTheory.llr (witnessGibbs x) twoPointUniform =ᵐ[witnessGibbs x]
        fun y ↦ -(1 : ℝ) * witnessH x y - K witnessH twoPointUniform x (-(1 : ℝ)) := by
      filter_upwards [(hP₀.2 x).absolutelyContinuous (hP₀.2 x).ae_rnDeriv] with y hy
      change ((witnessGibbs x).rnDeriv twoPointUniform y).toReal =
        Real.exp (-(1 : ℝ) * witnessH x y - K witnessH twoPointUniform x (-(1 : ℝ))) at hy
      rw [MeasureTheory.llr_def]
      dsimp only
      rw [hy, Real.log_exp]
    exact (((integrable_witnessH_gibbs x).const_mul (-(1 : ℝ))).sub (integrable_const _)).congr
      hae.symm
  have hkl_L : ∀ x, InformationTheory.klDiv twoPointUniform (witnessGibbs x) ≠ ∞ := fun x ↦ by
    rw [InformationTheory.klDiv_ne_top_iff]
    exact ⟨(hP₀.2 x).ref_absolutelyContinuous, integrable_twoPointUniform _⟩
  have hmarg : witnessGibbs ∘ₘ twoPointUniform = twoPointUniform := marginalMeasure_witnessGibbs
  refine ⟨?_, ?_⟩
  · rw [InformationTheory.channelMutualInfo_eq_lintegral_klDiv, hmarg]
    have hmeas : Measurable fun x ↦ InformationTheory.klDiv (witnessGibbs x) twoPointUniform := by
      simpa only [Kernel.const_apply] using
        Kernel.measurable_klDiv witnessGibbs (Kernel.const _ twoPointUniform)
    rw [lintegral_twoPointUniform hmeas]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkl_I pt0),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkl_I pt1)⟩
  · rw [InformationTheory.channelLautumInfo_eq_lintegral_klDiv, hmarg]
    have hmeas : Measurable fun x ↦ InformationTheory.klDiv twoPointUniform (witnessGibbs x) := by
      simpa only [Kernel.const_apply] using
        Kernel.measurable_klDiv (Kernel.const _ twoPointUniform) witnessGibbs
    rw [lintegral_twoPointUniform hmeas]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkl_L pt0),
       ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hkl_L pt1)⟩

private lemma witnessGibbs_not_ae_eq_marginal :
    ¬ (∀ᵐ x ∂twoPointUniform, witnessGibbs x = marginalMeasure witnessGibbs twoPointUniform) := by
  have hne : witnessGibbs pt0 ≠ marginalMeasure witnessGibbs twoPointUniform := by
    intro hEq
    have hsing : (witnessGibbs pt0) {pt0} =
        (marginalMeasure witnessGibbs twoPointUniform) {pt0} :=
      congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦ μ {pt0}) hEq
    rw [witnessGibbs_pt0, marginalMeasure_witnessGibbs, twoPointUniform] at hsing
    simp only [add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton pt0), Set.indicator_of_mem,
      Set.mem_singleton_iff, Set.indicator_of_notMem, pt0_ne_pt1.symm, not_false_eq_true,
      Pi.one_apply, mul_one, mul_zero, add_zero] at hsing
    have hto := congrArg ENNReal.toReal hsing
    rw [ENNReal.toReal_ofReal witnessP_pos.le, ENNReal.toReal_ofReal (by norm_num)] at hto
    exact witnessP_ne_half hto
  intro hae
  have h0 : twoPointUniform {pt0} = 0 := by
    have hsub : ({pt0} : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        {x | witnessGibbs x ≠ marginalMeasure witnessGibbs twoPointUniform} := fun x hx ↦ by
      rw [Set.mem_singleton_iff.mp hx]
      exact hne
    exact measure_mono_null hsub hae
  have hpos : twoPointUniform {pt0} = ENNReal.ofReal (1 / 2 : ℝ) := by
    simp [twoPointUniform, pt0_ne_pt1.symm]
  rw [hpos] at h0
  have hto := congrArg ENNReal.toReal h0
  rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_zero] at hto
  norm_num at hto

private lemma witnessGibbs_GBar_eq :
    GBar witnessH
        (ProbabilityTheory.Kernel.const _ (marginalMeasure witnessGibbs twoPointUniform))
        witnessGibbs twoPointUniform =
      (Real.exp 1 - 1) / (2 * (Real.exp 1 + 1)) := by
  have hG_pt0 : G witnessH pt0 (marginalMeasure witnessGibbs twoPointUniform)
      (witnessGibbs pt0) = 1 / 2 - witnessQ := by
    rw [G_def, marginalMeasure_witnessGibbs, witnessGibbs_pt0, integral_twoPointUniform]
    have h0 : Integrable (fun y ↦ witnessH pt0 y) (ENNReal.ofReal witnessP • Measure.dirac pt0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h1 : Integrable (fun y ↦ witnessH pt0 y) (ENNReal.ofReal witnessQ • Measure.dirac pt1) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal witnessP_pos.le,
      ENNReal.toReal_ofReal witnessQ_pos.le, smul_eq_mul, smul_eq_mul]
    simp only [witnessH, sub_self, norm_zero, zero_pow two_ne_zero, norm_sq_pt0_sub_pt1]
    ring
  have hG_pt1 : G witnessH pt1 (marginalMeasure witnessGibbs twoPointUniform)
      (witnessGibbs pt1) = 1 / 2 - witnessQ := by
    rw [G_def, marginalMeasure_witnessGibbs, witnessGibbs_pt1, integral_twoPointUniform]
    have h0 : Integrable (fun y ↦ witnessH pt1 y) (ENNReal.ofReal witnessQ • Measure.dirac pt0) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    have h1 : Integrable (fun y ↦ witnessH pt1 y) (ENNReal.ofReal witnessP • Measure.dirac pt1) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_ofReal witnessQ_pos.le,
      ENNReal.toReal_ofReal witnessP_pos.le, smul_eq_mul, smul_eq_mul]
    simp only [witnessH, sub_self, norm_zero, zero_pow two_ne_zero, norm_sq_pt1_sub_pt0]
    ring
  rw [GBar_def]
  simp only [Kernel.const_apply]
  rw [integral_twoPointUniform, hG_pt0, hG_pt1]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hq_exp : witnessQ = 1 / (Real.exp 1 + 1) := by
    dsimp only [witnessQ, witnessZ]
    rw [Real.exp_neg]
    field_simp [hexp_pos.ne']
  rw [hq_exp]
  field_simp
  ring

/-- Non-degenerate intended-domain joint witness on `EuclideanSpace ℝ (Fin 1)`: taking quadratic
interaction $h(x, y) = \|x - y\|^2$, $\lambda = 1$, symmetric two-point reference and input
measures $Q = P_X = \frac{1}{2}(\delta_0 + \delta_{e_0})$, and the canonical Gibbs conditional
probability measure $P_0 = \mathrm{gibbsCondProbMeasure}\ h\ Q\ 1$, all hypotheses of the
marginal-variation and Gibbs-channel theorems hold jointly with strictly positive mutual
information, strictly positive lautum information, and
$\bar{\mathsf{G}}_h(P_Y, P_0, P_X) = I(P_0; P_X) + L(P_0; P_X) = \frac{e - 1}{2(e + 1)} > 0$. -/
theorem exists_nondegenerate_gibbs_marginal_variation_witness :
    ∃ (h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (Q PX : Measure (EuclideanSpace ℝ (Fin 1))) (lam : ℝ) (P₀ : CondProbMeasure 1 1),
      lam ≠ 0 ∧ IsProbabilityMeasure Q ∧ IsProbabilityMeasure PX ∧
      IsGibbsCondProbMeasure h Q lam P₀ ∧
      (∀ x, Integrable (fun y ↦ h x y) (P₀ x)) ∧
      (∀ x, Integrable (fun y ↦ h x y) (marginalMeasure P₀ PX)) ∧
      InformationTheory.channelMutualInfo PX P₀ ≠ ∞ ∧
      InformationTheory.channelLautumInfo PX P₀ ≠ ∞ ∧
      0 < mutualInfo P₀ PX ∧ 0 < lautumInfo P₀ PX ∧
      GBar h (ProbabilityTheory.Kernel.const _ (marginalMeasure P₀ PX)) P₀ PX =
        (1 / lam) * (mutualInfo P₀ PX + lautumInfo P₀ PX) ∧
      GBar h (ProbabilityTheory.Kernel.const _ (marginalMeasure P₀ PX)) P₀ PX =
        (Real.exp 1 - 1) / (2 * (Real.exp 1 + 1)) ∧
      0 < GBar h (ProbabilityTheory.Kernel.const _ (marginalMeasure P₀ PX)) P₀ PX := by
  have : IsProbabilityMeasure twoPointUniform := isProbabilityMeasure_twoPointUniform
  have hP₀ := isGibbsCondProbMeasure_witnessGibbs
  have : IsMarkovKernel witnessGibbs := hP₀.1
  obtain ⟨hI_fin, hL_fin⟩ := witnessGibbs_channelInfo_ne_top
  have hiY : ∀ x, Integrable (fun y ↦ witnessH x y)
      (marginalMeasure witnessGibbs twoPointUniform) := fun x ↦ by
    rw [marginalMeasure_witnessGibbs]
    exact integrable_twoPointUniform _
  have hI_pos : 0 < mutualInfo witnessGibbs twoPointUniform := by
    rw [mutualInfo_eq_toReal_channelMutualInfo witnessGibbs twoPointUniform hI_fin]
    refine ENNReal.toReal_pos ?_ hI_fin
    intro hzero
    exact witnessGibbs_not_ae_eq_marginal
      (InformationTheory.channelMutualInfo_eq_zero_iff_ae_eq.mp hzero)
  have hL_pos : 0 < lautumInfo witnessGibbs twoPointUniform := by
    rw [lautumInfo_eq_toReal_channelLautumInfo witnessGibbs twoPointUniform hL_fin]
    refine ENNReal.toReal_pos ?_ hL_fin
    intro hzero
    exact witnessGibbs_not_ae_eq_marginal
      (InformationTheory.channelLautumInfo_eq_zero_iff_ae_eq.mp hzero)
  have hcor9 := corollary9_gibbs_marginal_variation one_ne_zero twoPointUniform hP₀
    integrable_witnessH_gibbs hiY hI_fin hL_fin
  have hGBar_pos : 0 < GBar witnessH
      (ProbabilityTheory.Kernel.const _ (marginalMeasure witnessGibbs twoPointUniform))
      witnessGibbs twoPointUniform := by
    rw [witnessGibbs_GBar_eq]
    have h1_lt : (1 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    exact div_pos (by linarith) (by linarith)
  exact ⟨witnessH, twoPointUniform, twoPointUniform, 1, witnessGibbs, one_ne_zero, inferInstance,
    inferInstance, hP₀, integrable_witnessH_gibbs, hiY, hI_fin, hL_fin, hI_pos, hL_pos, hcor9,
    witnessGibbs_GBar_eq, hGBar_pos⟩

end IntendedDomainWitness

end Papers.arxiv_2502_02887
