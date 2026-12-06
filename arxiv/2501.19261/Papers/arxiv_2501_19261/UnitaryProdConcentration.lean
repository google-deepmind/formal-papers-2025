module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Iannotti, Gianluca Esposito,
   Lorenzo Campos Venuti, Alioscia Hamma, "Entanglement and Stabilizer entropies of random
   bipartite pure quantum states", arXiv:2501.19261 (v1), https://arxiv.org/abs/2501.19261v1, DOI:
   https://doi.org/10.22331/q-2025-07-21-1797. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import PaperLib.Probability.Concentration.UnitaryHaarConcentration
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.UnitaryGroup
public import TauCeti.Topology.Instances.Matrix

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Product Unitary Haar Concentration and Bipartite Kronecker Frobenius Bounds

This module derives sub-Gaussian MGF and two-sided tail concentration bounds on product unitary
groups $\mathrm{U}(\alpha) \times \mathrm{U}(\beta)$ for separately Frobenius-Lipschitz
functions from `PaperLib.Probability.unitaryHaar_mgf_le`, together with Cauchy–Schwarz
Frobenius bounds for $(A \otimes I)$ and $(I \otimes B)$ acting on bipartite state vectors.

## Main results

- `Papers.arxiv_2501_19261.norm_toLp_kronecker_one_mulVec_le`,
  `Papers.arxiv_2501_19261.norm_toLp_one_kronecker_mulVec_le`,
  `Papers.arxiv_2501_19261.norm_toLp_kronecker_unitary_mulVec`,
  `Papers.arxiv_2501_19261.norm_toLp_kronecker_unitary_mulVec_sub_left`,
  `Papers.arxiv_2501_19261.norm_toLp_kronecker_unitary_mulVec_sub_right`:
  bipartite Kronecker action norm bounds in terms of `PaperLib.Probability.frobeniusNorm`.
- `Papers.arxiv_2501_19261.unitaryHaar_prod_mgf_le`,
  `Papers.arxiv_2501_19261.unitaryHaar_prod_concentration`:
  tensorized sub-Gaussian MGF and exponential concentration on $\mathrm{U}(\alpha) \times
  \mathrm{U}(\beta)$.
-/

public section

open MeasureTheory
open scoped Matrix Kronecker BigOperators

namespace Papers.arxiv_2501_19261

private lemma re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma frobeniusNorm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    PaperLib.Probability.frobeniusNorm A ^ 2 = ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  rw [PaperLib.Probability.frobeniusNorm_eq_sqrt_trace_conjTranspose_mul,
    Real.sq_sqrt (by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      exact Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦ by
        rw [re_star_mul_self]; exact sq_nonneg _)]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ re_star_mul_self _

/-- Kronecker left action bound:
$\|(A \otimes I_\beta) w\|_2 \le \|A\|_{\mathrm{F}} \|w\|_2$. -/
theorem norm_toLp_kronecker_one_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (w : EuclideanSpace ℂ (α × β)) :
    ‖WithLp.toLp 2 ((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w.ofLp)‖ ≤
      PaperLib.Probability.frobeniusNorm A * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (PaperLib.Probability.frobeniusNorm_nonneg A)
    (norm_nonneg w))]
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, frobeniusNorm_sq_eq_sum]
  simp only [Fintype.sum_prod_type]
  have hrow (i : α) (j : β) :
      ‖((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w.ofLp) (i, j)‖ ^ 2 ≤
        (∑ k : α, ‖A i k‖ ^ 2) * (∑ k : α, ‖w.ofLp (k, j)‖ ^ 2) := by
    have hmul : ((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w.ofLp) (i, j) =
        ∑ k : α, A i k * w.ofLp (k, j) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
    rw [hmul]
    have hle : ‖∑ k : α, A i k * w.ofLp (k, j)‖ ≤ ∑ k : α, ‖A i k‖ * ‖w.ofLp (k, j)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ ‖A i k‖) (fun k ↦ ‖w.ofLp (k, j)‖))
  calc ∑ i : α, ∑ j : β, ‖((A ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ w.ofLp) (i, j)‖ ^ 2
      ≤ ∑ i : α, ∑ j : β, (∑ k : α, ‖A i k‖ ^ 2) * (∑ k : α, ‖w.ofLp (k, j)‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrow i j
    _ = (∑ i : α, ∑ k : α, ‖A i k‖ ^ 2) * (∑ j : β, ∑ k : α, ‖w.ofLp (k, j)‖ ^ 2) := by
        rw [Finset.sum_mul_sum]
    _ = (∑ i : α, ∑ k : α, ‖A i k‖ ^ 2) * (∑ k : α, ∑ j : β, ‖w.ofLp (k, j)‖ ^ 2) := by
        congr 1; rw [Finset.sum_comm]

/-- Kronecker right action bound:
$\|(I_\alpha \otimes B) w\|_2 \le \|B\|_{\mathrm{F}} \|w\|_2$. -/
theorem norm_toLp_one_kronecker_mulVec_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (B : Matrix β β ℂ) (w : EuclideanSpace ℂ (α × β)) :
    ‖WithLp.toLp 2 (((1 : Matrix α α ℂ) ⊗ₖ B) *ᵥ w.ofLp)‖ ≤
      PaperLib.Probability.frobeniusNorm B * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (PaperLib.Probability.frobeniusNorm_nonneg B)
    (norm_nonneg w))]
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, frobeniusNorm_sq_eq_sum]
  simp only [Fintype.sum_prod_type]
  have hrow (i : α) (j : β) :
      ‖(((1 : Matrix α α ℂ) ⊗ₖ B) *ᵥ w.ofLp) (i, j)‖ ^ 2 ≤
        (∑ l : β, ‖B j l‖ ^ 2) * (∑ l : β, ‖w.ofLp (i, l)‖ ^ 2) := by
    have hmul : (((1 : Matrix α α ℂ) ⊗ₖ B) *ᵥ w.ofLp) (i, j) =
        ∑ l : β, B j l * w.ofLp (i, l) := by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply, mul_comm]
    rw [hmul]
    have hle : ‖∑ l : β, B j l * w.ofLp (i, l)‖ ≤ ∑ l : β, ‖B j l‖ * ‖w.ofLp (i, l)‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_mul])
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l ↦ ‖B j l‖) (fun l ↦ ‖w.ofLp (i, l)‖))
  calc ∑ i : α, ∑ j : β, ‖(((1 : Matrix α α ℂ) ⊗ₖ B) *ᵥ w.ofLp) (i, j)‖ ^ 2
      ≤ ∑ i : α, ∑ j : β, (∑ l : β, ‖B j l‖ ^ 2) * (∑ l : β, ‖w.ofLp (i, l)‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hrow i j
    _ = (∑ j : β, ∑ l : β, ‖B j l‖ ^ 2) * (∑ i : α, ∑ l : β, ‖w.ofLp (i, l)‖ ^ 2) := by
        rw [Finset.sum_comm, Finset.sum_mul_sum]

/-- Local unitary Kronecker action preserves vector norm:
$\|(U_A \otimes U_B) v\|_2 = \|v\|_2$. -/
theorem norm_toLp_kronecker_unitary_mulVec {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (UA : Matrix.unitaryGroup α ℂ) (UB : Matrix.unitaryGroup β ℂ)
    (v : EuclideanSpace ℂ (α × β)) :
    ‖WithLp.toLp 2 (((UA : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ)) *ᵥ v.ofLp)‖ = ‖v‖ := by
  have hmem : ((UA : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ)) ∈ Matrix.unitaryGroup (α × β) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      show (UA : Matrix α α ℂ)ᴴ * (UA : Matrix α α ℂ) = 1 from
        Matrix.mem_unitaryGroup_iff'.mp UA.2,
      show (UB : Matrix β β ℂ)ᴴ * (UB : Matrix β β ℂ) = 1 from
        Matrix.mem_unitaryGroup_iff'.mp UB.2]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hj : j₁ = j₂ <;>
      simp [Matrix.kroneckerMap_apply, Matrix.one_apply, hi, hj]
  let U : Matrix.unitaryGroup (α × β) ℂ := ⟨_, hmem⟩
  have heq : WithLp.toLp 2 (((UA : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ)) *ᵥ v.ofLp) =
      Matrix.UnitaryGroup.toLinearIsometryEquiv U v := by
    ext p
    simp [U, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  rw [heq]
  exact (Matrix.UnitaryGroup.toLinearIsometryEquiv U).norm_map v

/-- Lipschitz bound in the left unitary factor for $(U_A \otimes U_B) v$. -/
theorem norm_toLp_kronecker_unitary_mulVec_sub_left {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (UA₁ UA₂ : Matrix.unitaryGroup α ℂ) (UB : Matrix.unitaryGroup β ℂ)
    (v : EuclideanSpace ℂ (α × β)) :
    ‖WithLp.toLp 2 (((UA₁ : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ)) *ᵥ v.ofLp) -
        WithLp.toLp 2 (((UA₂ : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ)) *ᵥ v.ofLp)‖ ≤
      PaperLib.Probability.frobeniusNorm ((UA₁ : Matrix α α ℂ) - (UA₂ : Matrix α α ℂ)) * ‖v‖ := by
  let w : EuclideanSpace ℂ (α × β) :=
    WithLp.toLp 2 (((1 : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ)) *ᵥ v.ofLp)
  have hw : ‖w‖ = ‖v‖ := norm_toLp_kronecker_unitary_mulVec (1 : Matrix.unitaryGroup α ℂ) UB v
  have hsub_kron : (((UA₁ : Matrix α α ℂ) - (UA₂ : Matrix α α ℂ)) ⊗ₖ (1 : Matrix β β ℂ)) *
      ((1 : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ)) =
      (UA₁ : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ) -
        (UA₂ : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.kroneckerMap_apply, sub_mul]
  have hdiff : WithLp.toLp 2 (((UA₁ : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ)) *ᵥ v.ofLp) -
      WithLp.toLp 2 (((UA₂ : Matrix α α ℂ) ⊗ₖ (UB : Matrix β β ℂ)) *ᵥ v.ofLp) =
      WithLp.toLp 2 ((((UA₁ : Matrix α α ℂ) - (UA₂ : Matrix α α ℂ)) ⊗ₖ
        (1 : Matrix β β ℂ)) *ᵥ w.ofLp) := by
    ext p
    simp only [w, PiLp.sub_apply, Matrix.mulVec_mulVec, hsub_kron, Matrix.sub_mulVec, Pi.sub_apply]
  rw [hdiff, ← hw]
  exact norm_toLp_kronecker_one_mulVec_le ((UA₁ : Matrix α α ℂ) - (UA₂ : Matrix α α ℂ)) w

/-- Lipschitz bound in the right unitary factor for $(U_A \otimes U_B) v$. -/
theorem norm_toLp_kronecker_unitary_mulVec_sub_right {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (UA : Matrix.unitaryGroup α ℂ) (UB₁ UB₂ : Matrix.unitaryGroup β ℂ)
    (v : EuclideanSpace ℂ (α × β)) :
    ‖WithLp.toLp 2 (((UA : Matrix α α ℂ) ⊗ₖ (UB₁ : Matrix β β ℂ)) *ᵥ v.ofLp) -
        WithLp.toLp 2 (((UA : Matrix α α ℂ) ⊗ₖ (UB₂ : Matrix β β ℂ)) *ᵥ v.ofLp)‖ ≤
      PaperLib.Probability.frobeniusNorm ((UB₁ : Matrix β β ℂ) - (UB₂ : Matrix β β ℂ)) * ‖v‖ := by
  let w : EuclideanSpace ℂ (α × β) :=
    WithLp.toLp 2 (((UA : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ)) *ᵥ v.ofLp)
  have hw : ‖w‖ = ‖v‖ := norm_toLp_kronecker_unitary_mulVec UA (1 : Matrix.unitaryGroup β ℂ) v
  have hsub_kron : ((1 : Matrix α α ℂ) ⊗ₖ ((UB₁ : Matrix β β ℂ) - (UB₂ : Matrix β β ℂ))) *
      ((UA : Matrix α α ℂ) ⊗ₖ (1 : Matrix β β ℂ)) =
      (UA : Matrix α α ℂ) ⊗ₖ (UB₁ : Matrix β β ℂ) -
        (UA : Matrix α α ℂ) ⊗ₖ (UB₂ : Matrix β β ℂ) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Matrix.kroneckerMap_apply, mul_sub]
  have hdiff : WithLp.toLp 2 (((UA : Matrix α α ℂ) ⊗ₖ (UB₁ : Matrix β β ℂ)) *ᵥ v.ofLp) -
      WithLp.toLp 2 (((UA : Matrix α α ℂ) ⊗ₖ (UB₂ : Matrix β β ℂ)) *ᵥ v.ofLp) =
      WithLp.toLp 2 (((1 : Matrix α α ℂ) ⊗ₖ
        ((UB₁ : Matrix β β ℂ) - (UB₂ : Matrix β β ℂ))) *ᵥ w.ofLp) := by
    ext p
    simp only [w, PiLp.sub_apply, Matrix.mulVec_mulVec, hsub_kron, Matrix.sub_mulVec, Pi.sub_apply]
  rw [hdiff, ← hw]
  exact norm_toLp_one_kronecker_mulVec_le ((UB₁ : Matrix β β ℂ) - (UB₂ : Matrix β β ℂ)) w

private lemma scUnitary_local (m : Type*) [Fintype m] [DecidableEq m] :
    SecondCountableTopology (Matrix.unitaryGroup m ℂ) :=
  (⟨rfl⟩ : Topology.IsInducing (Subtype.val : _ → Matrix m m ℂ)).secondCountableTopology

/-- **Tensorized sub-Gaussian MGF bound on $\mathrm{U}(\alpha) \times \mathrm{U}(\beta)$**:
for any continuous function $F : \mathrm{U}(\alpha) \times \mathrm{U}(\beta) \to \mathbb{R}$ that
is separately Frobenius-$\kappa$-Lipschitz in each factor,
$$\mathbb{E}\!\left[e^{t (F - \mathbb{E}[F])}\right] \le
\exp\!\left((1 + \pi^2 / 8)\, t^2 \kappa^2 \left(\frac{1}{|\alpha|} +
\frac{1}{|\beta|}\right)\right).$$ -/
theorem unitaryHaar_prod_mgf_le {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (F : Matrix.unitaryGroup α ℂ × Matrix.unitaryGroup β ℂ → ℝ)
    (hF : Continuous F) {κ : ℝ} (hκ : 0 ≤ κ)
    (hlipA : ∀ UA₁ UA₂ : Matrix.unitaryGroup α ℂ, ∀ UB : Matrix.unitaryGroup β ℂ,
      |F (UA₁, UB) - F (UA₂, UB)| ≤
        κ * PaperLib.Probability.frobeniusNorm ((UA₁ : Matrix α α ℂ) - (UA₂ : Matrix α α ℂ)))
    (hlipB : ∀ UA : Matrix.unitaryGroup α ℂ, ∀ UB₁ UB₂ : Matrix.unitaryGroup β ℂ,
      |F (UA, UB₁) - F (UA, UB₂)| ≤
        κ * PaperLib.Probability.frobeniusNorm ((UB₁ : Matrix β β ℂ) - (UB₂ : Matrix β β ℂ)))
    (t : ℝ) :
    let μA := TauCeti.haarProb (Matrix.unitaryGroup α ℂ)
    let μB := TauCeti.haarProb (Matrix.unitaryGroup β ℂ)
    ∫ p, Real.exp (t * (F p - ∫ q, F q ∂(μA.prod μB))) ∂(μA.prod μB) ≤
      Real.exp ((1 + Real.pi ^ 2 / 8) * t ^ 2 * κ ^ 2 *
        (1 / (Fintype.card α : ℝ) + 1 / (Fintype.card β : ℝ))) := by
  intro μA μB
  let _ := scUnitary_local α
  let _ := scUnitary_local β
  let m : ℝ := ∫ q, F q ∂(μA.prod μB)
  let g : Matrix.unitaryGroup β ℂ → ℝ := fun UB ↦ ∫ UA, F (UA, UB) ∂μA
  have hF_int : Integrable F (μA.prod μB) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm_eq : ∫ UB, g UB ∂μB = m := (integral_prod_symm F hF_int).symm
  have hg_lip : ∀ UB₁ UB₂ : Matrix.unitaryGroup β ℂ,
      |g UB₁ - g UB₂| ≤
        κ * PaperLib.Probability.frobeniusNorm ((UB₁ : Matrix β β ℂ) - (UB₂ : Matrix β β ℂ)) := by
    intro UB₁ UB₂
    have h1 : Integrable (fun UA ↦ F (UA, UB₁)) μA :=
      (hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h2 : Integrable (fun UA ↦ F (UA, UB₂)) μA :=
      (hF.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    dsimp only [g]
    rw [← integral_sub h1 h2]
    refine abs_integral_le_integral_abs.trans ?_
    have hmono := integral_mono (h1.sub h2).abs (integrable_const
      (κ * PaperLib.Probability.frobeniusNorm ((UB₁ : Matrix β β ℂ) - (UB₂ : Matrix β β ℂ))))
      fun UA ↦ hlipB UA UB₁ UB₂
    simpa [integral_const, probReal_univ] using hmono
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro UB₀
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Filter.Tendsto (fun UB : Matrix.unitaryGroup β ℂ ↦
        κ * PaperLib.Probability.frobeniusNorm ((UB : Matrix β β ℂ) - (UB₀ : Matrix β β ℂ)))
        (nhds UB₀) (nhds 0) := by
      have hc : Continuous (fun UB : Matrix.unitaryGroup β ℂ ↦
          κ * PaperLib.Probability.frobeniusNorm ((UB : Matrix β β ℂ) - (UB₀ : Matrix β β ℂ))) :=
        continuous_const.mul (PaperLib.Probability.continuous_frobeniusNorm_sub.comp
          (continuous_subtype_val.prodMk continuous_const))
      have hval : κ * PaperLib.Probability.frobeniusNorm
          ((UB₀ : Matrix β β ℂ) - (UB₀ : Matrix β β ℂ)) = 0 := by
        rw [sub_self, PaperLib.Probability.frobeniusNorm_zero, mul_zero]
      exact hval ▸ hc.continuousAt.tendsto
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun UB ↦ by simpa [Real.norm_eq_abs] using hg_lip UB UB₀) h0
  have hE_int : Integrable (fun p : Matrix.unitaryGroup α ℂ × Matrix.unitaryGroup β ℂ ↦
      Real.exp (t * (F p - m))) (μA.prod μB) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (hF.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hgE_int : Integrable (fun UB : Matrix.unitaryGroup β ℂ ↦
      Real.exp (t * (g UB - m))) μB :=
    (Real.continuous_exp.comp
      (continuous_const.mul (hg_cont.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hinner (UB : Matrix.unitaryGroup β ℂ) :
      ∫ UA, Real.exp (t * (F (UA, UB) - m)) ∂μA ≤
        Real.exp ((1 + Real.pi ^ 2 / 8) * t ^ 2 * κ ^ 2 / (Fintype.card α : ℝ)) *
          Real.exp (t * (g UB - m)) := by
    have hfac : (fun UA : Matrix.unitaryGroup α ℂ ↦ Real.exp (t * (F (UA, UB) - m))) =
        fun UA ↦ Real.exp (t * (F (UA, UB) - g UB)) * Real.exp (t * (g UB - m)) := by
      ext UA; rw [← Real.exp_add]; congr 1; ring
    rw [hfac, integral_mul_const]
    exact mul_le_mul_of_nonneg_right
      (PaperLib.Probability.unitaryHaar_mgf_le (fun UA ↦ F (UA, UB)) hκ μA
        (fun UA₁ UA₂ ↦ hlipA UA₁ UA₂ UB) t) (Real.exp_pos _).le
  have houter : ∫ UB, (∫ UA, Real.exp (t * (F (UA, UB) - m)) ∂μA) ∂μB ≤
      Real.exp ((1 + Real.pi ^ 2 / 8) * t ^ 2 * κ ^ 2 / (Fintype.card α : ℝ)) *
        ∫ UB, Real.exp (t * (g UB - m)) ∂μB := by
    rw [← integral_const_mul]
    exact integral_mono hE_int.integral_prod_right (hgE_int.const_mul _) hinner
  have hB : ∫ UB, Real.exp (t * (g UB - m)) ∂μB ≤
      Real.exp ((1 + Real.pi ^ 2 / 8) * t ^ 2 * κ ^ 2 / (Fintype.card β : ℝ)) := by
    simpa only [hm_eq] using PaperLib.Probability.unitaryHaar_mgf_le g hκ μB hg_lip t
  rw [integral_prod_symm _ hE_int]
  refine houter.trans ((mul_le_mul_of_nonneg_left hB (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

private lemma unitaryHaar_prod_upper_tail {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (F : Matrix.unitaryGroup α ℂ × Matrix.unitaryGroup β ℂ → ℝ)
    (hF : Continuous F) {κ : ℝ} (hκ : 0 < κ)
    (hlipA : ∀ UA₁ UA₂ : Matrix.unitaryGroup α ℂ, ∀ UB : Matrix.unitaryGroup β ℂ,
      |F (UA₁, UB) - F (UA₂, UB)| ≤
        κ * PaperLib.Probability.frobeniusNorm ((UA₁ : Matrix α α ℂ) - (UA₂ : Matrix α α ℂ)))
    (hlipB : ∀ UA : Matrix.unitaryGroup α ℂ, ∀ UB₁ UB₂ : Matrix.unitaryGroup β ℂ,
      |F (UA, UB₁) - F (UA, UB₂)| ≤
        κ * PaperLib.Probability.frobeniusNorm ((UB₁ : Matrix β β ℂ) - (UB₂ : Matrix β β ℂ)))
    {ε : ℝ} (hε : 0 < ε) :
    let μA := TauCeti.haarProb (Matrix.unitaryGroup α ℂ)
    let μB := TauCeti.haarProb (Matrix.unitaryGroup β ℂ)
    (μA.prod μB).real {p | ε ≤ F p - ∫ q, F q ∂(μA.prod μB)} ≤
      Real.exp (-(min (Fintype.card α : ℝ) (Fintype.card β : ℝ) * ε ^ 2) /
        (8 * (1 + Real.pi ^ 2 / 8) * κ ^ 2)) := by
  intro μA μB
  let _ := scUnitary_local α
  let _ := scUnitary_local β
  let μ := μA.prod μB
  let m : ℝ := ∫ q, F q ∂μ
  let dA : ℝ := Fintype.card α
  let dB : ℝ := Fintype.card β
  have hdA : 0 < dA := Nat.cast_pos.mpr Fintype.card_pos
  have hdB : 0 < dB := Nat.cast_pos.mpr Fintype.card_pos
  let C₀ : ℝ := 2 * (1 + Real.pi ^ 2 / 8) * κ ^ 2 / min dA dB
  have hC₀ : 0 < C₀ := by positivity
  let s : ℝ := ε / (2 * C₀)
  have hs : 0 < s := by positivity
  have hE_int : Integrable (fun p : Matrix.unitaryGroup α ℂ × Matrix.unitaryGroup β ℂ ↦
      Real.exp (s * (F p - m))) μ :=
    (Real.continuous_exp.comp
      (continuous_const.mul (hF.sub continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun p ↦ (Real.exp_pos (s * (F p - m))).le)
    hE_int (Real.exp (s * ε))
  have hsub : {p | ε ≤ F p - m} ⊆ {p | Real.exp (s * ε) ≤ Real.exp (s * (F p - m))} :=
    fun _ hp ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hs.le)
  have hinv_le : 1 / dA + 1 / dB ≤ 2 / min dA dB := by
    have h1 : 1 / dA ≤ 1 / min dA dB := one_div_le_one_div_of_le (lt_min hdA hdB) (min_le_left _ _)
    have h2 : 1 / dB ≤ 1 / min dA dB := one_div_le_one_div_of_le (lt_min hdA hdB) (min_le_right _ _)
    rw [show (2 : ℝ) / min dA dB = 1 / min dA dB + 1 / min dA dB by ring]
    exact add_le_add h1 h2
  have hmgf : ∫ p, Real.exp (s * (F p - m)) ∂μ ≤ Real.exp (C₀ * s ^ 2) := by
    refine (unitaryHaar_prod_mgf_le F hF hκ.le hlipA hlipB s).trans (Real.exp_le_exp.mpr ?_)
    have hnn : 0 ≤ (1 + Real.pi ^ 2 / 8) * s ^ 2 * κ ^ 2 := by positivity
    calc (1 + Real.pi ^ 2 / 8) * s ^ 2 * κ ^ 2 * (1 / dA + 1 / dB)
        ≤ (1 + Real.pi ^ 2 / 8) * s ^ 2 * κ ^ 2 * (2 / min dA dB) :=
          mul_le_mul_of_nonneg_left hinv_le hnn
      _ = C₀ * s ^ 2 := by dsimp only [C₀]; ring
  have hmul : Real.exp (s * ε) * μ.real {p | ε ≤ F p - m} ≤ Real.exp (C₀ * s ^ 2) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans
      (hmarkov.trans hmgf)
  refine ((le_div_iff₀' (Real.exp_pos (s * ε))).mpr hmul).trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  dsimp only [s, C₀]
  have hmin_ne : min dA dB ≠ 0 := (lt_min hdA hdB).ne'
  have hpi_ne : 1 + Real.pi ^ 2 / 8 ≠ 0 := by positivity
  field_simp [hmin_ne, hpi_ne, hκ.ne']
  ring

/-- **Two-sided exponential concentration on $\mathrm{U}(\alpha) \times \mathrm{U}(\beta)$**:
for any continuous function $F : \mathrm{U}(\alpha) \times \mathrm{U}(\beta) \to \mathbb{R}$ that
is separately Frobenius-$\kappa$-Lipschitz ($\kappa > 0$) and any $\varepsilon \ge 0$,
$$\mathbb{P}\!\left(|F - \mathbb{E}[F]| \ge \varepsilon\right) \le
2 \exp\!\left(-\frac{\min(|\alpha|, |\beta|)\,\varepsilon^2}{8(1 + \pi^2 / 8)\kappa^2}\right).$$ -/
theorem unitaryHaar_prod_concentration {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (F : Matrix.unitaryGroup α ℂ × Matrix.unitaryGroup β ℂ → ℝ)
    (hF : Continuous F) {κ : ℝ} (hκ : 0 < κ)
    (hlipA : ∀ UA₁ UA₂ : Matrix.unitaryGroup α ℂ, ∀ UB : Matrix.unitaryGroup β ℂ,
      |F (UA₁, UB) - F (UA₂, UB)| ≤
        κ * PaperLib.Probability.frobeniusNorm ((UA₁ : Matrix α α ℂ) - (UA₂ : Matrix α α ℂ)))
    (hlipB : ∀ UA : Matrix.unitaryGroup α ℂ, ∀ UB₁ UB₂ : Matrix.unitaryGroup β ℂ,
      |F (UA, UB₁) - F (UA, UB₂)| ≤
        κ * PaperLib.Probability.frobeniusNorm ((UB₁ : Matrix β β ℂ) - (UB₂ : Matrix β β ℂ)))
    {ε : ℝ} (hε : 0 ≤ ε) :
    let μA := TauCeti.haarProb (Matrix.unitaryGroup α ℂ)
    let μB := TauCeti.haarProb (Matrix.unitaryGroup β ℂ)
    (μA.prod μB).real {p | ε ≤ |F p - ∫ q, F q ∂(μA.prod μB)|} ≤
      2 * Real.exp (-(min (Fintype.card α : ℝ) (Fintype.card β : ℝ) * ε ^ 2) /
        (8 * (1 + Real.pi ^ 2 / 8) * κ ^ 2)) := by
  intro μA μB
  by_cases hε0 : ε = 0
  · subst hε0
    simp
  have hε_pos : 0 < ε := lt_of_le_of_ne hε (Ne.symm hε0)
  let μ := μA.prod μB
  let m : ℝ := ∫ q, F q ∂μ
  have hup := unitaryHaar_prod_upper_tail F hF hκ hlipA hlipB hε_pos
  have hnegF_mean : ∫ q, (-F) q ∂μ = -m := integral_neg F
  have hneg_lipA : ∀ UA₁ UA₂ UB, |(-F) (UA₁, UB) - (-F) (UA₂, UB)| ≤
      κ * PaperLib.Probability.frobeniusNorm ((UA₁ : Matrix α α ℂ) - (UA₂ : Matrix α α ℂ)) := by
    intro UA₁ UA₂ UB
    change |-F (UA₁, UB) - -F (UA₂, UB)| ≤ _
    rw [show -F (UA₁, UB) - -F (UA₂, UB) = -(F (UA₁, UB) - F (UA₂, UB)) by ring, abs_neg]
    exact hlipA UA₁ UA₂ UB
  have hneg_lipB : ∀ UA UB₁ UB₂, |(-F) (UA, UB₁) - (-F) (UA, UB₂)| ≤
      κ * PaperLib.Probability.frobeniusNorm ((UB₁ : Matrix β β ℂ) - (UB₂ : Matrix β β ℂ)) := by
    intro UA UB₁ UB₂
    change |-F (UA, UB₁) - -F (UA, UB₂)| ≤ _
    rw [show -F (UA, UB₁) - -F (UA, UB₂) = -(F (UA, UB₁) - F (UA, UB₂)) by ring, abs_neg]
    exact hlipB UA UB₁ UB₂
  have hdn := unitaryHaar_prod_upper_tail (-F) hF.neg hκ hneg_lipA hneg_lipB hε_pos
  have hset_eq : {p | ε ≤ (-F) p - ∫ q, (-F) q ∂μ} = {p | ε ≤ -(F p - m)} := by
    ext p
    change (ε ≤ -F p - ∫ q, -F q ∂μ) ↔ (ε ≤ -(F p - m))
    rw [show ∫ q, -F q ∂μ = -m from hnegF_mean]
    constructor <;> intro h <;> linarith
  have hdn' : μ.real {p | ε ≤ -(F p - m)} ≤
      Real.exp (-(min (Fintype.card α : ℝ) (Fintype.card β : ℝ) * ε ^ 2) /
        (8 * (1 + Real.pi ^ 2 / 8) * κ ^ 2)) := hset_eq ▸ hdn
  have hsub : {p | ε ≤ |F p - m|} ⊆ {p | ε ≤ F p - m} ∪ {p | ε ≤ -(F p - m)} := fun p hp ↦
    (le_abs.mp (Set.mem_ofPred_eq.mp hp)).imp id id
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

end Papers.arxiv_2501_19261
