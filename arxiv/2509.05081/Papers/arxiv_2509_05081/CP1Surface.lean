module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Ferko, Michele Galli, Zejun
   Huang, Gabriele Tartaglino-Mazzucchelli, "Soliton Surfaces and the Geometry of Integrable
   Deformations of the $\mathbb{CP}^{N-1}$ Model", arXiv:2509.05081 (v1),
   https://arxiv.org/abs/2509.05081. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05081.SolitonSurface
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.RepresentationTheory.SU2.Basic

/-!
# $\mathbb{CP}^{1}$ Soliton Surfaces, Curvatures, and `ParametricSurface` Bridge

This module formalizes the $\mathbb{CP}^{1}$ ($N = 2$) specialization of Section 2.3 of Ferko,
Galli, Huang, and Tartaglino-Mazzucchelli (`arXiv:2509.05081v1`):

1. Isometric Lie-algebra isomorphism $\mathfrak{su}(2) \simeq \mathbb{R}^3$ (`su2Basis`,
   `vecToSu2`, `su2ToVec`) matching $-\mathrm{tr}(X Y)$ to the Euclidean inner product and
   Lie brackets $[X, Y]$ to $\sqrt{2}\,(u \times v)$, together with the adjoint $SO(3)$
   action `su2AdIso (U : TauCeti.SU2)`.
2. Exact $N = 2$ off-shell algebraic identities for $[K_+, K_-]$, vanishing trace relations
   $\mathrm{tr}([K_+, K_-]\partial_\pm K_\pm) = 0$, the complexified Gaussian curvature
   $K = -\frac{(1 - z^2)^2}{2}$ (Eq. (2.83)), and the constant instanton mean curvature
   $H = \pm\frac{i(z^2 - 1)}{\sqrt{2}}$ (Eq. (2.84)).
3. Helper commutator identities $\mathrm{tr}([K_0, K_1]\partial_\mu K_\nu)$ used in `CP1Parametric`
   to compute the `ParametricSurface` curvatures of real `SU(2)`-valued Sym-Tafel immersions
   at $z = i\lambda$ ($\lambda \in \mathbb{R}$).

## Source correspondence

Corresponds to Section 2.3 (lines 1212–1261) of
`current_draft.tex`.
-/

public section

open Matrix Set Complex WithLp
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2509_05081

noncomputable section

/-! ### 1. Isometric Lie-algebra isomorphism $\mathfrak{su}(2) \simeq \mathbb{R}^3$ -/

section SU2Iso

/-- Orthonormal basis of $\mathfrak{su}(2)$ with respect to the pairing $-\mathrm{tr}(XY)$,
normalized so $\comm{e_0}{e_1} = \sqrt{2}\, e_2$. -/
def su2Basis (a : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  let c : ℂ := -(Complex.I / (Real.sqrt 2 : ℂ))
  match a with
  | 0 => c • !![0, 1; 1, 0]
  | 1 => c • !![0, -Complex.I; Complex.I, 0]
  | 2 => c • !![1, 0; 0, -1]

theorem su2Basis_def (a : Fin 3) :
    su2Basis a =
      let c : ℂ := -(Complex.I / (Real.sqrt 2 : ℂ))
      match a with
      | 0 => c • !![0, 1; 1, 0]
      | 1 => c • !![0, -Complex.I; Complex.I, 0]
      | 2 => c • !![1, 0; 0, -1] := by rfl

/-- Linear isomorphism $\mathbb{R}^3 \to \mathfrak{su}(2)$. -/
def vecToSu2 (v : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a : Fin 3, (v a : ℂ) • su2Basis a

/-- Linear inverse $\mathfrak{su}(2) \to \mathbb{R}^3$ via $-\mathrm{tr}(X e_a)$. -/
def su2ToVec (X : Matrix (Fin 2) (Fin 2) ℂ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun a ↦ -(X * su2Basis a).trace.re

theorem vecToSu2_def (v : EuclideanSpace ℝ (Fin 3)) :
    vecToSu2 v = ∑ a : Fin 3, (v a : ℂ) • su2Basis a := by rfl

theorem su2ToVec_def (X : Matrix (Fin 2) (Fin 2) ℂ) :
    su2ToVec X = WithLp.toLp 2 fun a ↦ -(X * su2Basis a).trace.re := by rfl

private lemma su2Basis_conjTranspose (a : Fin 3) : (su2Basis a)ᴴ = -su2Basis a := by
  fin_cases a <;>
    · ext i j
      fin_cases i <;> fin_cases j <;>
        · dsimp [su2Basis]
          simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
          apply Complex.ext <;> simp

@[simp]
private lemma trace_su2Basis (a : Fin 3) : (su2Basis a).trace = 0 := by
  fin_cases a <;> simp [su2Basis_def, Matrix.trace_fin_two]

private lemma neg_trace_su2Basis_mul (a b : Fin 3) :
    -(su2Basis a * su2Basis b).trace = if a = b then 1 else 0 := by
  have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]
    norm_num
  fin_cases a <;> fin_cases b <;>
    · simp only [su2Basis_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
        Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, Fin.isValue]
      field_simp [hsq]
      ring_nf
      simp only [hI4, Complex.I_sq, h2]
      norm_num

private lemma su2Basis_bracket_cycle (a b c : Fin 3)
    (h : (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1)) :
    ⁅su2Basis a, su2Basis b⁆ = (Real.sqrt 2 : ℂ) • su2Basis c := by
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h2c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    · ext i j
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        · simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
            su2Basis_def, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, smul_eq_mul, Fin.isValue]
          field_simp [hsq]
          ring_nf
          first | done | (simp only [Complex.I_sq, h2c]; first | done | ring)

private lemma su2Basis_bracket (a b : Fin 3) :
    ⁅su2Basis a, su2Basis b⁆ =
      (Real.sqrt 2 : ℂ) • vecToSu2 (WithLp.toLp 2 (ofLp (EuclideanSpace.single a (1 : ℝ)) ⨯₃
        ofLp (EuclideanSpace.single b (1 : ℝ)))) := by
  have hvec_basis : ∀ c : Fin 3, vecToSu2 (EuclideanSpace.single c (1 : ℝ)) = su2Basis c := by
    intro c
    rw [vecToSu2_def, Fin.sum_univ_three]
    fin_cases c <;> simp
  have hvec_neg : ∀ w : EuclideanSpace ℝ (Fin 3), vecToSu2 (-w) = -vecToSu2 w := fun w ↦ by
    ext i j; simp [vecToSu2_def, Matrix.sum_apply, Finset.sum_neg_distrib]
  have hvec_zero : vecToSu2 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext i j; simp [vecToSu2_def]
  have hcross_self : ∀ x : Fin 3, WithLp.toLp 2 (ofLp (EuclideanSpace.single x (1 : ℝ)) ⨯₃
      ofLp (EuclideanSpace.single x (1 : ℝ))) = 0 := fun x ↦ by
    ext k; fin_cases x <;> fin_cases k <;> simp
  have hcross_01 : WithLp.toLp 2 (ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ⨯₃
      ofLp (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = EuclideanSpace.single (2 : Fin 3) 1 := by
    ext k; fin_cases k <;> simp [cross_apply]
  have hcross_12 : WithLp.toLp 2 (ofLp (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ⨯₃
      ofLp (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = EuclideanSpace.single (0 : Fin 3) 1 := by
    ext k; fin_cases k <;> simp [cross_apply]
  have hcross_20 : WithLp.toLp 2 (ofLp (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ⨯₃
      ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) = EuclideanSpace.single (1 : Fin 3) 1 := by
    ext k; fin_cases k <;> simp [cross_apply]
  have hcross_10 : WithLp.toLp 2 (ofLp (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) ⨯₃
      ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) = -EuclideanSpace.single (2 : Fin 3) 1 := by
    ext k; fin_cases k <;> simp [cross_apply]
  have hcross_21 : WithLp.toLp 2 (ofLp (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ⨯₃
      ofLp (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) = -EuclideanSpace.single (0 : Fin 3) 1 := by
    ext k; fin_cases k <;> simp [cross_apply]
  have hcross_02 : WithLp.toLp 2 (ofLp (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ⨯₃
      ofLp (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = -EuclideanSpace.single (1 : Fin 3) 1 := by
    ext k; fin_cases k <;> simp [cross_apply]
  have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
  have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · rw [hcross_self, hvec_zero, smul_zero, Ring.lie_def, sub_self]
  · rw [hcross_01, hvec_basis, su2Basis_bracket_cycle 0 1 2 (by decide)]
  · rw [hcross_02, show ⁅su2Basis 0, su2Basis 2⁆ = -⁅su2Basis 2, su2Basis 0⁆ by
        rw [Ring.lie_def, Ring.lie_def]; abel,
      su2Basis_bracket_cycle 2 0 1 (by decide), hvec_neg, hvec_basis, smul_neg]
  · rw [hcross_10, show ⁅su2Basis 1, su2Basis 0⁆ = -⁅su2Basis 0, su2Basis 1⁆ by
        rw [Ring.lie_def, Ring.lie_def]; abel,
      su2Basis_bracket_cycle 0 1 2 (by decide), hvec_neg, hvec_basis, smul_neg]
  · rw [hcross_self, hvec_zero, smul_zero, Ring.lie_def, sub_self]
  · rw [hcross_12, hvec_basis, su2Basis_bracket_cycle 1 2 0 (by decide)]
  · rw [hcross_20, hvec_basis, su2Basis_bracket_cycle 2 0 1 (by decide)]
  · rw [hcross_21, show ⁅su2Basis 2, su2Basis 1⁆ = -⁅su2Basis 1, su2Basis 2⁆ by
        rw [Ring.lie_def, Ring.lie_def]; abel,
      su2Basis_bracket_cycle 1 2 0 (by decide), hvec_neg, hvec_basis, smul_neg]
  · rw [hcross_self, hvec_zero, smul_zero, Ring.lie_def, sub_self]

theorem vecToSu2_conjTranspose (v : EuclideanSpace ℝ (Fin 3)) :
    (vecToSu2 v)ᴴ = -vecToSu2 v := by
  rw [vecToSu2_def, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    su2Basis_conjTranspose, smul_neg, Finset.sum_neg_distrib]

@[simp]
theorem trace_vecToSu2 (v : EuclideanSpace ℝ (Fin 3)) : (vecToSu2 v).trace = 0 := by
  rw [vecToSu2_def, Matrix.trace_sum]
  simp

theorem su2ToVec_vecToSu2 (v : EuclideanSpace ℝ (Fin 3)) : su2ToVec (vecToSu2 v) = v := by
  ext a
  change -(vecToSu2 v * su2Basis a).trace.re = v a
  rw [vecToSu2_def, Finset.sum_mul, Matrix.trace_sum]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have htr : ∀ b : Fin 3, -((v b : ℂ) * (su2Basis b * su2Basis a).trace).re =
      if b = a then v b else 0 := by
    intro b
    have hn := neg_trace_su2Basis_mul b a
    have heq : (v b : ℂ) * -(su2Basis b * su2Basis a).trace =
        -((v b : ℂ) * (su2Basis b * su2Basis a).trace) := by ring
    rw [hn] at heq
    rw [← Complex.neg_re, ← heq]
    split_ifs <;> simp
  rw [Complex.re_sum, ← Finset.sum_neg_distrib]
  simp_rw [htr, Finset.sum_ite_eq' Finset.univ a]
  simp

theorem vecToSu2_su2ToVec {X : Matrix (Fin 2) (Fin 2) ℂ} (hconj : Xᴴ = -X) (htr : X.trace = 0) :
    vecToSu2 (su2ToVec X) = X := by
  have h00_re : (X 0 0).re = 0 := by
    have h0 := congrFun (congrFun hconj 0) 0
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.conj_re, Complex.neg_re] at hre
    linarith
  have h11 : X 1 1 = -X 0 0 := by
    rw [Matrix.trace_fin_two] at htr
    exact eq_neg_of_add_eq_zero_right htr
  have h10 : X 1 0 = -starRingEnd ℂ (X 0 1) := by
    have h0 := congrFun (congrFun hconj 1) 0
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def] at h0
    simpa using (congrArg Neg.neg h0).symm
  have h2c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  set a0 : ℝ := (X 0 0).im
  set r01 : ℝ := (X 0 1).re
  set i01 : ℝ := (X 0 1).im
  have hx00 : X 0 0 = (a0 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [h00_re, a0]
  have hx01 : X 0 1 = (r01 : ℂ) + (i01 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [r01, i01]
  have hconj01 : starRingEnd ℂ ((r01 : ℂ) + (i01 : ℂ) * Complex.I) =
      (r01 : ℂ) - (i01 : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  have htr0 : -(X * su2Basis 0).trace = -((Real.sqrt 2 : ℂ) * (i01 : ℂ)) := by
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Basis_def, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    rw [h10, hx01, hconj01]
    field_simp [hrt2_ne]
    ring_nf
    rw [Complex.I_sq, h2c]
    ring
  have htr1 : -(X * su2Basis 1).trace = -((Real.sqrt 2 : ℂ) * (r01 : ℂ)) := by
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Basis_def, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    rw [h10, hx01, hconj01]
    field_simp [hrt2_ne]
    ring_nf
    rw [Complex.I_sq, h2c]
    ring
  have htr2 : -(X * su2Basis 2).trace = -((Real.sqrt 2 : ℂ) * (a0 : ℂ)) := by
    rw [Matrix.trace_fin_two]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, su2Basis_def, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    rw [h11, hx00]
    field_simp [hrt2_ne]
    ring_nf
    rw [Complex.I_sq, h2c]
    ring
  have hre01 : ∀ a : Fin 3,
      (-(X * su2Basis a).trace.re : ℂ) = -(X * su2Basis a).trace := by
    intro a
    have htr_real : ((X * su2Basis a).trace).im = 0 := by
      have hconj_tr : starRingEnd ℂ (X * su2Basis a).trace = (X * su2Basis a).trace := by
        rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hconj,
          su2Basis_conjTranspose a, neg_mul_neg, Matrix.trace_mul_comm]
      exact Complex.conj_eq_iff_im.mp hconj_tr
    apply Complex.ext <;> simp [htr_real]
  rw [vecToSu2_def, su2ToVec_def]
  simp only [Complex.ofReal_neg, hre01, Fin.sum_univ_three, htr0, htr1, htr2]
  ext i j
  fin_cases i <;> fin_cases j
  · change (-((Real.sqrt 2 : ℂ) * (i01 : ℂ)) • su2Basis 0 +
        -((Real.sqrt 2 : ℂ) * (r01 : ℂ)) • su2Basis 1 +
        -((Real.sqrt 2 : ℂ) * (a0 : ℂ)) • su2Basis 2) 0 0 = X 0 0
    rw [hx00]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, su2Basis_def,
      Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue]
    field_simp [hrt2_ne]; ring
  · change (-((Real.sqrt 2 : ℂ) * (i01 : ℂ)) • su2Basis 0 +
        -((Real.sqrt 2 : ℂ) * (r01 : ℂ)) • su2Basis 1 +
        -((Real.sqrt 2 : ℂ) * (a0 : ℂ)) • su2Basis 2) 0 1 = X 0 1
    rw [hx01]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, su2Basis_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    field_simp [hrt2_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  · change (-((Real.sqrt 2 : ℂ) * (i01 : ℂ)) • su2Basis 0 +
        -((Real.sqrt 2 : ℂ) * (r01 : ℂ)) • su2Basis 1 +
        -((Real.sqrt 2 : ℂ) * (a0 : ℂ)) • su2Basis 2) 1 0 = X 1 0
    rw [h10, hx01, hconj01]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, su2Basis_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    field_simp [hrt2_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  · change (-((Real.sqrt 2 : ℂ) * (i01 : ℂ)) • su2Basis 0 +
        -((Real.sqrt 2 : ℂ) * (r01 : ℂ)) • su2Basis 1 +
        -((Real.sqrt 2 : ℂ) * (a0 : ℂ)) • su2Basis 2) 1 1 = X 1 1
    rw [h11, hx00]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, su2Basis_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    field_simp [hrt2_ne]; ring

theorem su2_inner_vecToSu2 (u v : EuclideanSpace ℝ (Fin 3)) :
    -(vecToSu2 u * vecToSu2 v).trace = (inner ℝ u v : ℂ) := by
  rw [vecToSu2_def, vecToSu2_def, Finset.sum_mul, Matrix.trace_sum]
  simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  rw [← Finset.sum_neg_distrib]
  have hterm : ∑ x : Fin 3, -(∑ x_1 : Fin 3, (u x : ℂ) * ((v x_1 : ℂ) *
      (su2Basis x * su2Basis x_1).trace)) = ∑ x : Fin 3, ((u x * v x : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    have hinner : ∀ b : Fin 3, -((u a : ℂ) * ((v b : ℂ) * (su2Basis a * su2Basis b).trace)) =
        if a = b then ((u a * v a : ℝ) : ℂ) else 0 := by
      intro b
      rw [show -((u a : ℂ) * ((v b : ℂ) * (su2Basis a * su2Basis b).trace)) =
        (u a : ℂ) * (v b : ℂ) * -(su2Basis a * su2Basis b).trace by ring,
        neg_trace_su2Basis_mul a b]
      split_ifs with h
      · subst h; push_cast; simp
      · simp
    simp_rw [hinner, Finset.sum_ite_eq Finset.univ a]
    simp
  have hmul_sw : ∑ x : Fin 3, -(∑ x_1 : Fin 3, (v x_1 : ℂ) * ((u x : ℂ) *
      (su2Basis x * su2Basis x_1).trace)) = ∑ x : Fin 3, ((u x * v x : ℝ) : ℂ) := by
    rw [← hterm]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg Neg.neg (Finset.sum_congr rfl fun b _ ↦ by ring)
  rw [hmul_sw, ← Complex.ofReal_sum]
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp [mul_comm]

theorem su2_inner_eq {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX1 : Xᴴ = -X) (hX2 : X.trace = 0) (hY1 : Yᴴ = -Y) (hY2 : Y.trace = 0) :
    -(X * Y).trace = (inner ℝ (su2ToVec X) (su2ToVec Y) : ℂ) := by
  nth_rw 1 [← vecToSu2_su2ToVec hX1 hX2, ← vecToSu2_su2ToVec hY1 hY2]
  exact su2_inner_vecToSu2 _ _

theorem su2_bracket_eq_cross (u v : EuclideanSpace ℝ (Fin 3)) :
    ⁅vecToSu2 u, vecToSu2 v⁆ =
      (Real.sqrt 2 : ℂ) • vecToSu2 (WithLp.toLp 2 (ofLp u ⨯₃ ofLp v)) := by
  have hu : ∑ a : Fin 3, u a • EuclideanSpace.single a (1 : ℝ) = u := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr u
  have hv : ∑ b : Fin 3, v b • EuclideanSpace.single b (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  have hvec : ∀ w : EuclideanSpace ℝ (Fin 3),
      vecToSu2 w = ∑ a : Fin 3, (w a : ℂ) • su2Basis a := fun _ ↦ rfl
  have hmul_ab : ∀ u' v' : EuclideanSpace ℝ (Fin 3),
      (∑ a : Fin 3, (u' a : ℂ) • su2Basis a) * (∑ b : Fin 3, (v' b : ℂ) • su2Basis b) =
        ∑ a : Fin 3, ∑ b : Fin 3, ((u' a * v' b : ℝ) : ℂ) • (su2Basis a * su2Basis b) := by
    intro u' v'
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  rw [hvec u, hvec v, Ring.lie_def, hmul_ab u v, hmul_ab v u]
  have hsub :
      (∑ a : Fin 3, ∑ b : Fin 3, ((u a * v b : ℝ) : ℂ) • (su2Basis a * su2Basis b)) -
      (∑ a : Fin 3, ∑ b : Fin 3, ((v a * u b : ℝ) : ℂ) • (su2Basis a * su2Basis b)) =
      ∑ a : Fin 3, ∑ b : Fin 3, ((u a * v b : ℝ) : ℂ) • ⁅su2Basis a, su2Basis b⁆ := by
    conv_lhs =>
      arg 2
      rw [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Ring.lie_def, mul_comm (v b) (u a), ← smul_sub]
  rw [hsub]
  simp_rw [su2Basis_bracket]
  have hcross : WithLp.toLp 2 (ofLp u ⨯₃ ofLp v) =
      ∑ a : Fin 3, ∑ b : Fin 3, (u a * v b) • WithLp.toLp 2
        (ofLp (EuclideanSpace.single a (1 : ℝ)) ⨯₃ ofLp (EuclideanSpace.single b (1 : ℝ))) := by
    ext k
    fin_cases k <;>
      · simp only [cross_apply, Fin.sum_univ_three, Fin.isValue]
        simp
        ring
  have hlin : ∀ (c : ℝ) (w : EuclideanSpace ℝ (Fin 3)),
      vecToSu2 (c • w) = (c : ℂ) • vecToSu2 w := fun c w ↦ by
    ext i j; simp [vecToSu2_def, Matrix.sum_apply, Finset.mul_sum]; ring
  have hadd : ∀ (w₁ w₂ : EuclideanSpace ℝ (Fin 3)),
      vecToSu2 (w₁ + w₂) = vecToSu2 w₁ + vecToSu2 w₂ := fun w₁ w₂ ↦ by
    ext i j; simp [vecToSu2_def, Matrix.sum_apply, add_mul, Finset.sum_add_distrib]
  have hsum3 : ∀ f : Fin 3 → EuclideanSpace ℝ (Fin 3),
      vecToSu2 (∑ k : Fin 3, f k) = ∑ k : Fin 3, vecToSu2 (f k) := fun f ↦ by
    simp only [Fin.sum_univ_three, hadd]
  rw [hcross]
  simp_rw [hsum3, hlin, Finset.smul_sum, smul_smul, mul_comm (Real.sqrt 2 : ℂ)]

/-- Adjoint `TauCeti.SU2` action as a linear isometry equivalence on $\mathbb{R}^3$. -/
def su2AdIso (U : TauCeti.SU2) : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  { toFun := fun v ↦ su2ToVec (M⁻¹ * vecToSu2 v * M)
    invFun := fun v ↦ su2ToVec (M * vecToSu2 v * M⁻¹)
    map_add' := fun u v ↦ by
      have hadd : vecToSu2 (u + v) = vecToSu2 u + vecToSu2 v := by
        ext i j; simp [vecToSu2_def, Matrix.sum_apply, add_mul, Finset.sum_add_distrib]
      rw [hadd, Matrix.mul_add, Matrix.add_mul]
      ext a
      simp [su2ToVec_def, Matrix.add_mul, Matrix.trace_add]
      ring
    map_smul' := fun c v ↦ by
      have hsm : vecToSu2 (c • v) = (c : ℂ) • vecToSu2 v := by
        ext i j; simp [vecToSu2_def, Matrix.sum_apply, Finset.mul_sum]; ring
      rw [hsm, Matrix.mul_smul, Matrix.smul_mul]
      ext a
      simp [su2ToVec_def, Matrix.trace_smul]
    left_inv := fun v ↦ by
      have hMem := Matrix.mem_specialUnitaryGroup_iff.mp U.2
      have hU : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := hMem.1
      have hdet : IsUnit M.det := hMem.2 ▸ isUnit_one
      have hMinv : M⁻¹ = Mᴴ := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hU)
      have hconj : (M⁻¹ * vecToSu2 v * M)ᴴ = -(M⁻¹ * vecToSu2 v * M) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hMinv,
          Matrix.conjTranspose_conjTranspose, vecToSu2_conjTranspose]
        simp [Matrix.mul_assoc]
      have htr : (M⁻¹ * vecToSu2 v * M).trace = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, trace_vecToSu2]
      dsimp only
      rw [vecToSu2_su2ToVec hconj htr]
      simp only [Matrix.mul_assoc]
      rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, su2ToVec_vecToSu2]
    right_inv := fun v ↦ by
      have hMem := Matrix.mem_specialUnitaryGroup_iff.mp U.2
      have hU : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := hMem.1
      have hdet : IsUnit M.det := hMem.2 ▸ isUnit_one
      have hMinv : M⁻¹ = Mᴴ := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hU)
      have hconj : (M * vecToSu2 v * M⁻¹)ᴴ = -(M * vecToSu2 v * M⁻¹) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hMinv,
          Matrix.conjTranspose_conjTranspose, vecToSu2_conjTranspose]
        simp [Matrix.mul_assoc]
      have htr : (M * vecToSu2 v * M⁻¹).trace = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, trace_vecToSu2]
      dsimp only
      rw [vecToSu2_su2ToVec hconj htr]
      simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, su2ToVec_vecToSu2]
    norm_map' := fun v ↦ by
      have hMem := Matrix.mem_specialUnitaryGroup_iff.mp U.2
      have hU : M ∈ Matrix.unitaryGroup (Fin 2) ℂ := hMem.1
      have hdet : IsUnit M.det := hMem.2 ▸ isUnit_one
      have hMinv : M⁻¹ = Mᴴ := Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hU)
      have hconj : (M⁻¹ * vecToSu2 v * M)ᴴ = -(M⁻¹ * vecToSu2 v * M) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hMinv,
          Matrix.conjTranspose_conjTranspose, vecToSu2_conjTranspose]
        simp [Matrix.mul_assoc]
      have htr : (M⁻¹ * vecToSu2 v * M).trace = 0 := by
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, trace_vecToSu2]
      have hin : ((‖su2ToVec (M⁻¹ * vecToSu2 v * M)‖ ^ 2 : ℝ) : ℂ) =
          ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [← real_inner_self_eq_norm_sq, ← su2_inner_eq hconj htr hconj htr,
          ← real_inner_self_eq_norm_sq, ← su2_inner_vecToSu2 v v]
        have hmul : (M⁻¹ * vecToSu2 v * M) * (M⁻¹ * vecToSu2 v * M) =
            M⁻¹ * (vecToSu2 v * vecToSu2 v) * M := by
          calc (M⁻¹ * vecToSu2 v * M) * (M⁻¹ * vecToSu2 v * M)
              = M⁻¹ * (vecToSu2 v * (M * M⁻¹) * vecToSu2 v) * M := by simp only [Matrix.mul_assoc]
            _ = M⁻¹ * (vecToSu2 v * vecToSu2 v) * M := by
                  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
      have hin_re : ‖su2ToVec (M⁻¹ * vecToSu2 v * M)‖ ^ 2 = ‖v‖ ^ 2 := by
        exact_mod_cast hin
      change ‖su2ToVec (M⁻¹ * vecToSu2 v * M)‖ = ‖v‖
      nlinarith [norm_nonneg (su2ToVec (M⁻¹ * vecToSu2 v * M)), norm_nonneg v] }

theorem su2AdIso_apply (U : TauCeti.SU2) (v : EuclideanSpace ℝ (Fin 3)) :
    su2AdIso U v =
      su2ToVec ((U : Matrix (Fin 2) (Fin 2) ℂ)⁻¹ * vecToSu2 v * (U : Matrix (Fin 2) (Fin 2) ℂ)) :=
  by rfl

theorem su2AdIso_preserves_cross (U : TauCeti.SU2) (u v : EuclideanSpace ℝ (Fin 3)) :
    toLp 2 (ofLp (su2AdIso U u) ⨯₃ ofLp (su2AdIso U v)) =
      su2AdIso U (toLp 2 (ofLp u ⨯₃ ofLp v)) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := U
  have hMem := Matrix.mem_specialUnitaryGroup_iff.mp U.2
  have hdet : IsUnit M.det := hMem.2 ▸ isUnit_one
  have hMinv : M⁻¹ = Mᴴ :=
    Matrix.inv_eq_left_inv (Matrix.mem_unitaryGroup_iff'.mp hMem.1)
  have had_su2 : ∀ w : EuclideanSpace ℝ (Fin 3),
      vecToSu2 (su2AdIso U w) = M⁻¹ * vecToSu2 w * M := by
    intro w
    have hconj : (M⁻¹ * vecToSu2 w * M)ᴴ = -(M⁻¹ * vecToSu2 w * M) := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hMinv,
        Matrix.conjTranspose_conjTranspose, vecToSu2_conjTranspose]
      simp [Matrix.mul_assoc]
    have htr : (M⁻¹ * vecToSu2 w * M).trace = 0 := by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, trace_vecToSu2]
    exact vecToSu2_su2ToVec hconj htr
  have hbr : (Real.sqrt 2 : ℂ) • vecToSu2 (toLp 2 (ofLp (su2AdIso U u) ⨯₃ ofLp (su2AdIso U v))) =
      (Real.sqrt 2 : ℂ) • vecToSu2 (su2AdIso U (toLp 2 (ofLp u ⨯₃ ofLp v))) := by
    rw [← su2_bracket_eq_cross, had_su2 u, had_su2 v, had_su2]
    have hconj_br : ⁅M⁻¹ * vecToSu2 u * M, M⁻¹ * vecToSu2 v * M⁆ =
        M⁻¹ * ⁅vecToSu2 u, vecToSu2 v⁆ * M := by
      rw [Ring.lie_def, Ring.lie_def]
      calc (M⁻¹ * vecToSu2 u * M) * (M⁻¹ * vecToSu2 v * M) -
            (M⁻¹ * vecToSu2 v * M) * (M⁻¹ * vecToSu2 u * M)
          = M⁻¹ * (vecToSu2 u * (M * M⁻¹) * vecToSu2 v) * M -
              M⁻¹ * (vecToSu2 v * (M * M⁻¹) * vecToSu2 u) * M := by
                simp only [Matrix.mul_assoc]
        _ = M⁻¹ * (vecToSu2 u * vecToSu2 v) * M - M⁻¹ * (vecToSu2 v * vecToSu2 u) * M := by
              rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.mul_one]
        _ = M⁻¹ * (vecToSu2 u * vecToSu2 v - vecToSu2 v * vecToSu2 u) * M := by
              rw [Matrix.mul_sub, Matrix.sub_mul]
    rw [hconj_br, su2_bracket_eq_cross, Matrix.mul_smul, Matrix.smul_mul]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hvec_eq := smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) hsq hbr
  have := congrArg su2ToVec hvec_eq
  simpa [su2ToVec_vecToSu2] using this

end SU2Iso

/-! ### 2. Exact $\mathbb{CP}^1$ ($N = 2$) algebraic and curvature identities -/

section CP1AlgebraicCurvature

private lemma rankOneMat_perp_fin2 {φ w : Multiplet 2} (hx : ‖φ‖ ^ 2 = 1)
    (hw : inner ℂ φ w = 0) :
    rankOneMat w w = ((‖w‖ ^ 2 : ℝ) : ℂ) • (1 - rankOneMat φ φ) := by
  let e : Multiplet 2 := WithLp.toLp 2 ![-starRingEnd ℂ (φ 1), starRingEnd ℂ (φ 0)]
  have hns : Complex.normSq (φ 0) + Complex.normSq (φ 1) = 1 := by
    have h := hx
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Complex.sq_norm, Complex.sq_norm] at h
    exact h
  have hx' : φ 0 * starRingEnd ℂ (φ 0) + φ 1 * starRingEnd ℂ (φ 1) = 1 := by
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, hns, Complex.ofReal_one]
  have he_norm : ‖e‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Fin.sum_univ_two, Complex.sq_norm, e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.normSq_neg, Complex.normSq_conj]
    linarith [hns]
  have hpe : inner ℂ φ e = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [e, RCLike.inner_apply]
    ring
  have h_sum_proj : rankOneMat φ φ + rankOneMat e e = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [rankOneMat_apply, e]; linear_combination hx'
    · simp [rankOneMat_apply, e]; ring
    · simp [rankOneMat_apply, e]; ring
    · simp [rankOneMat_apply, e]; linear_combination hx'
  have hw_span : w = inner ℂ e w • e := by
    have hcoeff : ∀ k : Fin 2, w k = (inner ℂ e w) * e k := by
      have h1 := hw
      rw [PiLp.inner_apply, Fin.sum_univ_two] at h1
      simp only [RCLike.inner_apply, mul_comm (w _)] at h1
      have hin_e : inner ℂ e w = -φ 1 * w 0 + φ 0 * w 1 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [e, RCLike.inner_apply]
        ring
      intro k
      fin_cases k
      · calc w 0 = (φ 0 * starRingEnd ℂ (φ 0) + φ 1 * starRingEnd ℂ (φ 1)) * w 0 := by
              rw [hx', one_mul]
          _ = φ 0 * (starRingEnd ℂ (φ 0) * w 0) + φ 1 * starRingEnd ℂ (φ 1) * w 0 := by ring
          _ = φ 0 * (-starRingEnd ℂ (φ 1) * w 1) + φ 1 * starRingEnd ℂ (φ 1) * w 0 := by
                have h1' : starRingEnd ℂ (φ 0) * w 0 = -(starRingEnd ℂ (φ 1) * w 1) :=
                  eq_neg_of_add_eq_zero_left h1
                rw [h1']; ring
          _ = (-φ 1 * w 0 + φ 0 * w 1) * -starRingEnd ℂ (φ 1) := by ring
          _ = inner ℂ e w * e 0 := by rw [hin_e]; rfl
      · calc w 1 = (φ 0 * starRingEnd ℂ (φ 0) + φ 1 * starRingEnd ℂ (φ 1)) * w 1 := by
              rw [hx', one_mul]
          _ = φ 1 * (starRingEnd ℂ (φ 1) * w 1) + φ 0 * starRingEnd ℂ (φ 0) * w 1 := by ring
          _ = φ 1 * (-starRingEnd ℂ (φ 0) * w 0) + φ 0 * starRingEnd ℂ (φ 0) * w 1 := by
                have h1' : starRingEnd ℂ (φ 1) * w 1 = -(starRingEnd ℂ (φ 0) * w 0) :=
                  eq_neg_of_add_eq_zero_right h1
                rw [h1']; ring
          _ = (-φ 1 * w 0 + φ 0 * w 1) * starRingEnd ℂ (φ 0) := by ring
          _ = inner ℂ e w * e 1 := by rw [hin_e]; rfl
    ext k; exact hcoeff k
  have hnorm_w : ((‖w‖ ^ 2 : ℝ) : ℂ) = inner ℂ e w * starRingEnd ℂ (inner ℂ e w) := by
    rw [← inner_multiplet_self w]
    conv_lhs => rw [hw_span]
    rw [inner_smul_left, inner_smul_right, inner_multiplet_self, he_norm, Complex.ofReal_one,
      mul_one, mul_comm]
  nth_rw 1 [hw_span]
  nth_rw 2 [hw_span]
  rw [rankOneMat_smul_left, rankOneMat_smul_right, smul_smul, ← hnorm_w,
    show rankOneMat e e = 1 - rankOneMat φ φ from eq_sub_of_add_eq' h_sum_proj]

/-- Exact $\mathbb{CP}^1$ ($N = 2$) commutator formula:
$\comm{K_+}{K_-} = (|D_- \phi|^2 - |D_+ \phi|^2)(I - 2P)$. -/
theorem cp1_commutator_projCurrentPM {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    ⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ =
      (((‖covDerivMinus φ x‖ ^ 2 - ‖covDerivPlus φ x‖ ^ 2 : ℝ) : ℂ)) •
        (1 - (2 : ℂ) • projMatrix φ x) := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hp_orth : inner ℂ (φ x) (covDerivPlus φ x) = 0 := by
    rw [covDerivPlus_def, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_multiplet_covDeriv hx 0, inner_multiplet_covDeriv hx 1]
    simp
  have hm_orth : inner ℂ (φ x) (covDerivMinus φ x) = 0 := by
    rw [covDerivMinus_def, inner_smul_right, inner_add_right, inner_smul_right,
      inner_multiplet_covDeriv hx 0, inner_multiplet_covDeriv hx 1]
    simp
  have hp_orth' : inner ℂ (covDerivPlus φ x) (φ x) = 0 := by
    rw [← inner_conj_symm, hp_orth, map_zero]
  have hm_orth' : inner ℂ (covDerivMinus φ x) (φ x) = 0 := by
    rw [← inner_conj_symm, hm_orth, map_zero]
  have hKpm : projCurrentPlus φ x * projCurrentMinus φ x =
      -rankOneMat (covDerivPlus φ x) (covDerivPlus φ x) -
        inner ℂ (covDerivMinus φ x) (covDerivMinus φ x) • projMatrix φ x := by
    rw [projCurrentPlus_eq_rankOneMat hφ hunit, projCurrentMinus_eq_rankOneMat hφ hunit,
      sub_mul, mul_sub, mul_sub, rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
      rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, hm_orth, hm_orth',
      inner_multiplet_self, hx, Complex.ofReal_one, projMatrix_def]
    simp only [zero_smul, one_smul, sub_zero, zero_sub]
  have hKmp : projCurrentMinus φ x * projCurrentPlus φ x =
      -rankOneMat (covDerivMinus φ x) (covDerivMinus φ x) -
        inner ℂ (covDerivPlus φ x) (covDerivPlus φ x) • projMatrix φ x := by
    rw [projCurrentMinus_eq_rankOneMat hφ hunit, projCurrentPlus_eq_rankOneMat hφ hunit,
      sub_mul, mul_sub, mul_sub, rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
      rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, hp_orth, hp_orth',
      inner_multiplet_self, hx, Complex.ofReal_one, projMatrix_def]
    simp only [zero_smul, one_smul, sub_zero, zero_sub]
  rw [Ring.lie_def, hKpm, hKmp, projMatrix_def, rankOneMat_perp_fin2 hx hp_orth,
    rankOneMat_perp_fin2 hx hm_orth, inner_multiplet_self, inner_multiplet_self]
  ext i j
  simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Complex.ofReal_sub]
  ring

private lemma cp1_trace_proj_matCoordDerivPM_zero {φ : Spacetime2D → Multiplet 2}
    {x : Spacetime2D} (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    (projMatrix φ x * matCoordDerivPlus (projCurrentPlus φ) x).trace = 0 ∧
      (projMatrix φ x * matCoordDerivMinus (projCurrentMinus φ) x).trace = 0 := by
  have hφ_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
    (hφ.eventually (by decide)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hunit_ev : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, ‖φ z‖ ^ 2 = 1 :=
    eventually_nhds_iff.mpr (by
      obtain ⟨s, hs_sub, hs_open, hx_s⟩ := eventually_nhds_iff.mp hunit
      exact ⟨s, fun y hy ↦ eventually_nhds_iff.mpr ⟨s, hs_sub, hs_open, hy⟩, hs_open, hx_s⟩)
  have hP_cd : MatContDiffAt (projMatrix φ) x := matContDiffAt_projMatrix hφ
  have hP_diff : MatDifferentiableAt (projMatrix φ) x := matDifferentiableAt_of_matContDiffAt hP_cd
  have hK_diff : ∀ μ : Fin 2, MatDifferentiableAt (projCurrent μ φ) x := fun μ ↦ by
    have hfn : projCurrent μ φ = fun y ↦ ⁅matCoordDeriv μ (projMatrix φ) y, projMatrix φ y⁆ :=
      funext fun y ↦ projCurrent_def μ φ y
    rw [hfn]
    exact matDifferentiableAt_commutator (matDifferentiableAt_matCoordDeriv hP_cd μ) hP_diff
  have hkp_diff : MatDifferentiableAt (projCurrentPlus φ) x := by
    have hfn : projCurrentPlus φ =
        fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y - Complex.I • projCurrent 1 φ y) :=
      funext fun y ↦ projCurrentPlus_def φ y
    rw [hfn]
    exact matDifferentiableAt_const_smul (1 / 2 : ℂ)
      (matDifferentiableAt_sub (hK_diff 0) (matDifferentiableAt_const_smul Complex.I (hK_diff 1)))
  have hkm_diff : MatDifferentiableAt (projCurrentMinus φ) x := by
    have hfn : projCurrentMinus φ =
        fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y + Complex.I • projCurrent 1 φ y) :=
      funext fun y ↦ projCurrentMinus_def φ y
    rw [hfn]
    exact matDifferentiableAt_const_smul (1 / 2 : ℂ)
      (matDifferentiableAt_add (hK_diff 0) (matDifferentiableAt_const_smul Complex.I (hK_diff 1)))
  have hPK_zero : ∀ y ∈ {y | DifferentiableAt ℝ φ y ∧ ∀ᶠ z in 𝓝 y, ‖φ z‖ ^ 2 = 1},
      (projMatrix φ y * projCurrentPlus φ y).trace = 0 ∧
      (projMatrix φ y * projCurrentMinus φ y).trace = 0 := by
    intro y ⟨hφy, huy⟩
    have hy : ‖φ y‖ ^ 2 = 1 := huy.self_of_nhds
    have hp_orth : inner ℂ (φ y) (covDerivPlus φ y) = 0 := by
      rw [covDerivPlus_def, inner_smul_right, inner_sub_right, inner_smul_right,
        inner_multiplet_covDeriv hy 0, inner_multiplet_covDeriv hy 1]
      simp
    have hm_orth : inner ℂ (φ y) (covDerivMinus φ y) = 0 := by
      rw [covDerivMinus_def, inner_smul_right, inner_add_right, inner_smul_right,
        inner_multiplet_covDeriv hy 0, inner_multiplet_covDeriv hy 1]
      simp
    have hp_orth' : inner ℂ (covDerivPlus φ y) (φ y) = 0 := by
      rw [← inner_conj_symm, hp_orth, map_zero]
    have hm_orth' : inner ℂ (covDerivMinus φ y) (φ y) = 0 := by
      rw [← inner_conj_symm, hm_orth, map_zero]
    constructor
    · rw [projCurrentPlus_eq_rankOneMat hφy huy, projMatrix_def, mul_sub, Matrix.trace_sub,
        rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, hp_orth, inner_multiplet_self, hy,
        Complex.ofReal_one, zero_smul, one_smul, Matrix.trace_zero, trace_rankOneMat, hm_orth',
        sub_zero]
    · rw [projCurrentMinus_eq_rankOneMat hφy huy, projMatrix_def, mul_sub, Matrix.trace_sub,
        rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, hm_orth, inner_multiplet_self, hy,
        Complex.ofReal_one, zero_smul, one_smul, Matrix.trace_zero, trace_rankOneMat, hp_orth',
        sub_zero]
  have hdPK_zero : ∀ y ∈ {y | DifferentiableAt ℝ φ y ∧ ∀ᶠ z in 𝓝 y, ‖φ z‖ ^ 2 = 1},
      (matCoordDerivPlus (projMatrix φ) y * projCurrentPlus φ y).trace = 0 ∧
      (matCoordDerivMinus (projMatrix φ) y * projCurrentMinus φ y).trace = 0 := by
    intro y ⟨hφy, huy⟩
    have hy : ‖φ y‖ ^ 2 = 1 := huy.self_of_nhds
    have hp_orth : inner ℂ (φ y) (covDerivPlus φ y) = 0 := by
      rw [covDerivPlus_def, inner_smul_right, inner_sub_right, inner_smul_right,
        inner_multiplet_covDeriv hy 0, inner_multiplet_covDeriv hy 1]
      simp
    have hm_orth : inner ℂ (φ y) (covDerivMinus φ y) = 0 := by
      rw [covDerivMinus_def, inner_smul_right, inner_add_right, inner_smul_right,
        inner_multiplet_covDeriv hy 0, inner_multiplet_covDeriv hy 1]
      simp
    have hp_orth' : inner ℂ (covDerivPlus φ y) (φ y) = 0 := by
      rw [← inner_conj_symm, hp_orth, map_zero]
    have hm_orth' : inner ℂ (covDerivMinus φ y) (φ y) = 0 := by
      rw [← inner_conj_symm, hm_orth, map_zero]
    constructor
    · rw [matCoordDerivPlus_projMatrix_eq hφy huy, projCurrentPlus_eq_rankOneMat hφy huy,
        add_mul, mul_sub, mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
        rankOneMat_mul_rankOneMat]
      simp [hp_orth, hm_orth', trace_rankOneMat]
      ring
    · rw [matCoordDerivMinus_projMatrix_eq hφy huy, projCurrentMinus_eq_rankOneMat hφy huy,
        add_mul, mul_sub, mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub,
        rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat, rankOneMat_mul_rankOneMat,
        rankOneMat_mul_rankOneMat]
      simp [hm_orth, hp_orth', trace_rankOneMat]
      ring
  have hd_prod : ∀ (A B : Spacetime2D → Matrix (Fin 2) (Fin 2) ℂ),
      MatDifferentiableAt A x → MatDifferentiableAt B x →
      (∀ᶠ y in 𝓝 x, (A y * B y).trace = 0) →
      (matCoordDerivPlus A x * B x + A x * matCoordDerivPlus B x).trace = 0 ∧
      (matCoordDerivMinus A x * B x + A x * matCoordDerivMinus B x).trace = 0 := by
    intro A B hA hB hev
    have h0 : ∀ μ : Fin 2, coordDeriv μ (fun y ↦ (A y * B y).trace) x = 0 := by
      intro μ
      rw [coordDeriv_def, Filter.EventuallyEq.fderiv_eq hev]
      simp [(hasFDerivAt_const (0 : ℂ) x).fderiv]
    have hμ : ∀ μ : Fin 2,
        (matCoordDeriv μ A x * B x + A x * matCoordDeriv μ B x).trace = 0 := by
      intro μ
      rw [← matCoordDeriv_mul hA hB μ]
      have htr_eq : coordDeriv μ (fun y ↦ (A y * B y).trace) x =
          (matCoordDeriv μ (fun y ↦ A y * B y) x).trace := by
        have hd_mul : ∀ i j : Fin 2, DifferentiableAt ℝ (fun y ↦ (A y * B y) i j) x := by
          intro i j
          have hfn : (fun y ↦ (A y * B y) i j) = fun y ↦ ∑ k : Fin 2, A y i k * B y k j :=
            funext fun y ↦ by simp [Matrix.mul_apply]
          rw [hfn]
          exact DifferentiableAt.fun_sum fun k _ ↦
            ((matDifferentiableAt_iff _ _).mp hA i k).mul ((matDifferentiableAt_iff _ _).mp hB k j)
        simp only [Matrix.trace, Matrix.diag_apply, coordDeriv_def,
          fderiv_fun_sum fun i _ ↦ hd_mul i i, sum_apply, matCoordDeriv_apply]
      rw [← htr_eq, h0 μ]
    have hadd_p : matCoordDerivPlus A x * B x + A x * matCoordDerivPlus B x =
        (1 / 2 : ℂ) • ((matCoordDeriv 0 A x * B x + A x * matCoordDeriv 0 B x) -
          Complex.I • (matCoordDeriv 1 A x * B x + A x * matCoordDeriv 1 B x)) := by
      rw [matCoordDerivPlus_def, matCoordDerivPlus_def]
      ext i j
      simp [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply]
      ring
    have hadd_m : matCoordDerivMinus A x * B x + A x * matCoordDerivMinus B x =
        (1 / 2 : ℂ) • ((matCoordDeriv 0 A x * B x + A x * matCoordDeriv 0 B x) +
          Complex.I • (matCoordDeriv 1 A x * B x + A x * matCoordDeriv 1 B x)) := by
      rw [matCoordDerivMinus_def, matCoordDerivMinus_def]
      ext i j
      simp [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply]
      ring
    rw [hadd_p, hadd_m, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, hμ 0, hμ 1,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul, hμ 0, hμ 1]
    simp
  have hev_p := (hφ_ev.and hunit_ev).mono fun y hy ↦ (hPK_zero y hy).1
  have hev_m := (hφ_ev.and hunit_ev).mono fun y hy ↦ (hPK_zero y hy).2
  have hp_tr := (hd_prod (projMatrix φ) (projCurrentPlus φ) hP_diff hkp_diff hev_p).1
  have hm_tr := (hd_prod (projMatrix φ) (projCurrentMinus φ) hP_diff hkm_diff hev_m).2
  have hdx := hdPK_zero x ⟨hφ_ev.self_of_nhds, hunit_ev.self_of_nhds⟩
  rw [Matrix.trace_add, hdx.1, zero_add] at hp_tr
  rw [Matrix.trace_add, hdx.2, zero_add] at hm_tr
  exact ⟨hp_tr, hm_tr⟩

/-- Entrywise differentiability of the projector current `projCurrent μ φ` at a $C^2$ point. -/
theorem matDifferentiableAt_projCurrent {N : ℕ} {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : ContDiffAt ℝ 2 φ x) (μ : Fin 2) :
    MatDifferentiableAt (projCurrent μ φ) x := by
  have hP_cd : MatContDiffAt (projMatrix φ) x := matContDiffAt_projMatrix hφ
  have hfn : projCurrent μ φ = fun y ↦ ⁅matCoordDeriv μ (projMatrix φ) y, projMatrix φ y⁆ :=
    funext fun y ↦ projCurrent_def μ φ y
  rw [hfn]
  exact matDifferentiableAt_commutator (matDifferentiableAt_matCoordDeriv hP_cd μ)
    (matDifferentiableAt_of_matContDiffAt hP_cd)

private lemma matDifferentiableAt_projCurrentPlus {N : ℕ} {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : ContDiffAt ℝ 2 φ x) :
    MatDifferentiableAt (projCurrentPlus φ) x := by
  have hfn : projCurrentPlus φ =
      fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y - Complex.I • projCurrent 1 φ y) :=
    funext fun y ↦ projCurrentPlus_def φ y
  rw [hfn]
  exact matDifferentiableAt_const_smul (1 / 2 : ℂ)
    (matDifferentiableAt_sub (matDifferentiableAt_projCurrent hφ 0)
      (matDifferentiableAt_const_smul Complex.I (matDifferentiableAt_projCurrent hφ 1)))

private lemma matDifferentiableAt_projCurrentMinus {N : ℕ} {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : ContDiffAt ℝ 2 φ x) :
    MatDifferentiableAt (projCurrentMinus φ) x := by
  have hfn : projCurrentMinus φ =
      fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y + Complex.I • projCurrent 1 φ y) :=
    funext fun y ↦ projCurrentMinus_def φ y
  rw [hfn]
  exact matDifferentiableAt_const_smul (1 / 2 : ℂ)
    (matDifferentiableAt_add (matDifferentiableAt_projCurrent hφ 0)
      (matDifferentiableAt_const_smul Complex.I (matDifferentiableAt_projCurrent hφ 1)))

private lemma trace_matCoordDeriv_eq_zero {N : ℕ}
    {A : Spacetime2D → Matrix (Fin N) (Fin N) ℂ} {x : Spacetime2D}
    (hA : MatDifferentiableAt A x) (htr : ∀ y, (A y).trace = 0) (μ : Fin 2) :
    (matCoordDeriv μ A x).trace = 0 := by
  have hfn : (fun y ↦ ∑ i : Fin N, A y i i) = fun _ ↦ (0 : ℂ) := funext fun y ↦ htr y
  have hd : ∀ i ∈ (Finset.univ : Finset (Fin N)), DifferentiableAt ℝ (fun y ↦ A y i i) x :=
    fun i _ ↦ (matDifferentiableAt_iff _ _).mp hA i i
  have hsum := congrArg (fun M : Spacetime2D →L[ℝ] ℂ ↦ M (EuclideanSpace.single μ 1))
    (fderiv_fun_sum hd)
  rw [show (fun y ↦ ∑ i ∈ Finset.univ, A y i i) = fun _ ↦ (0 : ℂ) from hfn,
    (hasFDerivAt_const (0 : ℂ) x).fderiv] at hsum
  simpa [Matrix.trace, Matrix.diag_apply, matCoordDeriv_apply, coordDeriv_def] using hsum.symm

/-- In $\mathbb{CP}^1$ ($N = 2$), $\mathrm{tr}(\comm{K_+}{K_-}\partial_+ K_+) = 0$ and
$\mathrm{tr}(\comm{K_+}{K_-}\partial_- K_-) = 0$ hold identically off-shell (Eqs. (2.82)–(2.83)). -/
theorem cp1_trace_commutator_matCoordDerivPM {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    (⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ *
        matCoordDerivPlus (projCurrentPlus φ) x).trace = 0 ∧
      (⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ *
        matCoordDerivMinus (projCurrentMinus φ) x).trace = 0 := by
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have h0 := cp1_trace_proj_matCoordDerivPM_zero hφ hunit
  have htr_kp : ∀ y, (projCurrentPlus φ y).trace = 0 := fun y ↦ by
    rw [projCurrentPlus_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
      trace_projCurrent, trace_projCurrent]
    simp
  have htr_km : ∀ y, (projCurrentMinus φ y).trace = 0 := fun y ↦ by
    rw [projCurrentMinus_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
      trace_projCurrent, trace_projCurrent]
    simp
  have htr_p : (matCoordDerivPlus (projCurrentPlus φ) x).trace = 0 := by
    rw [matCoordDerivPlus_def, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
      trace_matCoordDeriv_eq_zero (matDifferentiableAt_projCurrentPlus hφ) htr_kp 0,
      trace_matCoordDeriv_eq_zero (matDifferentiableAt_projCurrentPlus hφ) htr_kp 1]
    simp
  have htr_m : (matCoordDerivMinus (projCurrentMinus φ) x).trace = 0 := by
    rw [matCoordDerivMinus_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_smul,
      trace_matCoordDeriv_eq_zero (matDifferentiableAt_projCurrentMinus hφ) htr_km 0,
      trace_matCoordDeriv_eq_zero (matDifferentiableAt_projCurrentMinus hφ) htr_km 1]
    simp
  rw [cp1_commutator_projCurrentPM hφx hunit]
  constructor
  · rw [Matrix.smul_mul, sub_mul, one_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_smul, htr_p, h0.1]
    simp
  · rw [Matrix.smul_mul, sub_mul, one_mul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_smul, htr_m, h0.2]
    simp

/-- Squared commutator trace in $\mathbb{CP}^1$:
$\mathrm{tr}(\comm{K_+}{K_-}^2) = 2\,(|D_-\phi|^2 - |D_+\phi|^2)^2$ (Eq. (2.82)). -/
theorem cp1_trace_sq_commutator_projCurrentPM {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    (⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ *
        ⁅projCurrentPlus φ x, projCurrentMinus φ x⁆).trace =
      2 * ((‖covDerivMinus φ x‖ ^ 2 - ‖covDerivPlus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  rw [cp1_commutator_projCurrentPM hφ hunit, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_smul]
  have hP2 : (1 - (2 : ℂ) • projMatrix φ x) * (1 - (2 : ℂ) • projMatrix φ x) = 1 := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, smul_smul, projMatrix_sq hx]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_mul, smul_eq_mul]
    ring
  rw [hP2, Matrix.trace_one, Fintype.card_fin]
  simp only [smul_eq_mul]
  ring

/-- In $\mathbb{CP}^1$ ($N = 2$), the orthogonal subspace $\phi^\perp$ is one-dimensional, so
$\mathrm{tr}(K_+^2)\mathrm{tr}(K_-^2) - \mathrm{tr}(K_+ K_-)^2 =
-(|D_+\phi|^2 - |D_-\phi|^2)^2$ (Eq. (2.83)). -/
theorem cp1_trace_projCurrent_det {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D}
    (hφ : DifferentiableAt ℝ φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    (projCurrentPlus φ x * projCurrentPlus φ x).trace *
        (projCurrentMinus φ x * projCurrentMinus φ x).trace -
        (projCurrentPlus φ x * projCurrentMinus φ x).trace ^ 2 =
      -((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
  have hx : ‖φ x‖ ^ 2 = 1 := hunit.self_of_nhds
  have hp_orth : inner ℂ (φ x) (covDerivPlus φ x) = 0 := by
    rw [covDerivPlus_def, inner_smul_right, inner_sub_right, inner_smul_right,
      inner_multiplet_covDeriv hx 0, inner_multiplet_covDeriv hx 1]
    simp
  have hm_orth : inner ℂ (φ x) (covDerivMinus φ x) = 0 := by
    rw [covDerivMinus_def, inner_smul_right, inner_add_right, inner_smul_right,
      inner_multiplet_covDeriv hx 0, inner_multiplet_covDeriv hx 1]
    simp
  have h1_P : (1 - projMatrix φ x) * (1 - projMatrix φ x) = 1 - projMatrix φ x := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, projMatrix_sq hx]
    simp
  have htr_1P : (1 - projMatrix φ x).trace = 1 := by
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, trace_projMatrix hx]
    norm_num
  have hinner_eq :
      inner ℂ (covDerivPlus φ x) (covDerivMinus φ x) *
          inner ℂ (covDerivMinus φ x) (covDerivPlus φ x) =
        ((‖covDerivPlus φ x‖ ^ 2 * ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : (rankOneMat (covDerivPlus φ x) (covDerivPlus φ x) *
        rankOneMat (covDerivMinus φ x) (covDerivMinus φ x)).trace =
        inner ℂ (covDerivPlus φ x) (covDerivMinus φ x) *
          inner ℂ (covDerivMinus φ x) (covDerivPlus φ x) := by
      rw [rankOneMat_mul_rankOneMat, Matrix.trace_smul, trace_rankOneMat, smul_eq_mul]
    have h2 : (rankOneMat (covDerivPlus φ x) (covDerivPlus φ x) *
        rankOneMat (covDerivMinus φ x) (covDerivMinus φ x)).trace =
        ((‖covDerivPlus φ x‖ ^ 2 * ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [rankOneMat_perp_fin2 hx hp_orth, rankOneMat_perp_fin2 hx hm_orth,
        ← projMatrix_def, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1_P,
        Matrix.trace_smul, htr_1P, smul_eq_mul, mul_one]
      push_cast
      rfl
    exact h1.symm.trans h2
  have hTT : (projCurrentPlus φ x * projCurrentPlus φ x).trace *
      (projCurrentMinus φ x * projCurrentMinus φ x).trace =
      4 * ((‖covDerivPlus φ x‖ ^ 2 * ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) := by
    have hp := cpnStressTensorPP_eq_neg_trace hφ hunit
    have hm := cpnStressTensorMM_eq_neg_trace hφ hunit
    have hp' : (projCurrentPlus φ x * projCurrentPlus φ x).trace = -cpnStressTensorPP φ x := by
      rw [hp, neg_neg]
    have hm' : (projCurrentMinus φ x * projCurrentMinus φ x).trace = -cpnStressTensorMM φ x := by
      rw [hm, neg_neg]
    rw [hp', hm', cpnStressTensorPP_eq_inner, cpnStressTensorMM_eq_inner]
    calc (-(2 * inner ℂ (covDerivMinus φ x) (covDerivPlus φ x))) *
          (-(2 * inner ℂ (covDerivPlus φ x) (covDerivMinus φ x)))
        = 4 * (inner ℂ (covDerivPlus φ x) (covDerivMinus φ x) *
            inner ℂ (covDerivMinus φ x) (covDerivPlus φ x)) := by ring
      _ = 4 * ((‖covDerivPlus φ x‖ ^ 2 * ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) := by rw [hinner_eq]
  have htrPM : (projCurrentPlus φ x * projCurrentMinus φ x).trace =
      -((‖covDerivPlus φ x‖ ^ 2 + ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) := by
    have hL := cpnLagrangian_eq_neg_two_trace_projCurrentPM hφ hunit
    rw [cpnLagrangian_eq_covDerivPlus_add_covDerivMinus] at hL
    have hL' : ((2 * (‖covDerivPlus φ x‖ ^ 2 + ‖covDerivMinus φ x‖ ^ 2) : ℝ) : ℂ) =
        -2 * (projCurrentPlus φ x * projCurrentMinus φ x).trace := hL
    push_cast at hL' ⊢
    linear_combination hL' / 2
  rw [hTT, htrPM]
  push_cast
  ring

/-- Complexified $\mathbb{CP}^1$ Gaussian curvature $K = -\frac{(1 - z^2)^2}{2}$ (Eq. (2.83)). -/
theorem cp1_complex_gaussCurvature_eq {z : ℂ} (hzp : 1 + z ≠ 0) (hzm : 1 - z ≠ 0)
    {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1)
    (hne : ‖covDerivPlus φ x‖ ^ 2 ≠ ‖covDerivMinus φ x‖ ^ 2) :
    let K_p := projCurrentPlus φ x
    let K_m := projCurrentMinus φ x
    let trComm2 := (⁅K_p, K_m⁆ * ⁅K_p, K_m⁆).trace
    let trP := (⁅K_p, K_m⁆ * matCoordDerivPlus (projCurrentPlus φ) x).trace
    let trM := (⁅K_p, K_m⁆ * matCoordDerivMinus (projCurrentMinus φ) x).trace
    let detDen := (K_p * K_p).trace * (K_m * K_m).trace - (K_p * K_m).trace ^ 2
    ((1 - z ^ 2) ^ 2 / 4) * ((trP * trM + trComm2 ^ 2) / (trComm2 * detDen)) =
      -(1 - z ^ 2) ^ 2 / 2 := by
  have _ := hzp
  have _ := hzm
  intro K_p K_m trComm2 trP trM detDen
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have htr0 := cp1_trace_commutator_matCoordDerivPM hφ hunit
  have htrP : trP = 0 := htr0.1
  have htrM : trM = 0 := htr0.2
  have hcomm2 : trComm2 =
      2 * ((‖covDerivMinus φ x‖ ^ 2 - ‖covDerivPlus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 :=
    cp1_trace_sq_commutator_projCurrentPM hφx hunit
  have hdet : detDen = -((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 :=
    cp1_trace_projCurrent_det hφx hunit
  have hd_ne : ((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hcomm2_ne : trComm2 ≠ 0 := by
    rw [hcomm2]
    have hdiff : ((‖covDerivMinus φ x‖ ^ 2 - ‖covDerivPlus φ x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne.symm)
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 hdiff)
  have hdet_ne : detDen ≠ 0 := by
    rw [hdet]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hd_ne)
  rw [htrP, htrM, zero_mul, zero_add]
  have hdiff_sq : ((‖covDerivMinus φ x‖ ^ 2 - ‖covDerivPlus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 =
      ((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    push_cast; ring
  have hratio : trComm2 ^ 2 / (trComm2 * detDen) = -2 := by
    rw [hcomm2, hdet, hdiff_sq]
    field_simp [hd_ne]
  rw [hratio]
  ring

/-- Complexified $\mathbb{CP}^1$ mean curvature on instantons ($D_+\phi = 0$ or $D_-\phi = 0$):
$H^2 = -\frac{(z^2 - 1)^2}{2}$, i.e., $H = \pm \frac{i(z^2 - 1)}{\sqrt{2}}$ (Eq. (2.84)). -/
theorem cp1_complex_meanCurvature_instanton {z : ℂ} (hzp : 1 + z ≠ 0) (hzm : 1 - z ≠ 0)
    {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1)
    (hchiral : covDerivMinus φ x = 0 ∨ covDerivPlus φ x = 0)
    (hne : ‖covDerivPlus φ x‖ ^ 2 ≠ ‖covDerivMinus φ x‖ ^ 2)
    {sqComm : ℂ} (hsq : sqComm ^ 2 = -(⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ *
      ⁅projCurrentPlus φ x, projCurrentMinus φ x⁆).trace) :
    let K_p := projCurrentPlus φ x
    let K_m := projCurrentMinus φ x
    let trComm2 := (⁅K_p, K_m⁆ * ⁅K_p, K_m⁆).trace
    let trP := (⁅K_p, K_m⁆ * matCoordDerivPlus (projCurrentPlus φ) x).trace
    let trM := (⁅K_p, K_m⁆ * matCoordDerivMinus (projCurrentMinus φ) x).trace
    let detDen := (K_p * K_p).trace * (K_m * K_m).trace - (K_p * K_m).trace ^ 2
    let H := ((1 - z ^ 2) ^ 2 / 4) *
      (((K_m * K_m).trace / (1 - z) ^ 2) * trP - ((K_p * K_p).trace / (1 + z) ^ 2) * trM +
        2 * (K_p * K_m).trace * (trComm2 / (1 - z ^ 2))) /
      (sqComm * detDen)
    H ^ 2 = -(z ^ 2 - 1) ^ 2 / 2 ∧
      (H = -(Complex.I * (z ^ 2 - 1) / (Real.sqrt 2 : ℂ)) ∨
        H = Complex.I * (z ^ 2 - 1) / (Real.sqrt 2 : ℂ)) := by
  intro K_p K_m trComm2 trP trM detDen H
  have hφx : DifferentiableAt ℝ φ x := hφ.differentiableAt (by simp)
  have htr0 := cp1_trace_commutator_matCoordDerivPM hφ hunit
  have htrP : trP = 0 := htr0.1
  have htrM : trM = 0 := htr0.2
  have hcomm2 : trComm2 =
      2 * ((‖covDerivMinus φ x‖ ^ 2 - ‖covDerivPlus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 :=
    cp1_trace_sq_commutator_projCurrentPM hφx hunit
  have hdet : detDen = -((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 :=
    cp1_trace_projCurrent_det hφx hunit
  have hd_ne : ((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
  have hz2 : 1 - z ^ 2 ≠ 0 := by
    rw [show 1 - z ^ 2 = (1 + z) * (1 - z) by ring]
    exact mul_ne_zero hzp hzm
  have htrPM : (K_p * K_m).trace =
      -((‖covDerivPlus φ x‖ ^ 2 + ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) := by
    have hL := cpnLagrangian_eq_neg_two_trace_projCurrentPM hφx hunit
    rw [cpnLagrangian_eq_covDerivPlus_add_covDerivMinus] at hL
    have hL' : ((2 * (‖covDerivPlus φ x‖ ^ 2 + ‖covDerivMinus φ x‖ ^ 2) : ℝ) : ℂ) =
        -2 * (K_p * K_m).trace := hL
    push_cast at hL' ⊢
    linear_combination hL' / 2
  have hPM_sq : (K_p * K_m).trace ^ 2 =
      ((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    rw [htrPM]
    rcases hchiral with h | h <;> simp [h]
  have hPM_ne : (K_p * K_m).trace ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hPM_sq
    exact hd_ne (sq_eq_zero_iff.mp hPM_sq.symm)
  have hsq_ne : sqComm ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq
    have htr0' : trComm2 = 0 := neg_eq_zero.mp hsq.symm
    rw [hcomm2] at htr0'
    rcases mul_eq_zero.mp htr0' with h2 | hd
    · norm_num at h2
    · have : ((‖covDerivMinus φ x‖ ^ 2 - ‖covDerivPlus φ x‖ ^ 2 : ℝ) : ℂ) = 0 :=
        sq_eq_zero_iff.mp hd
      have : ‖covDerivMinus φ x‖ ^ 2 = ‖covDerivPlus φ x‖ ^ 2 :=
        sub_eq_zero.mp (Complex.ofReal_eq_zero.mp this)
      exact hne this.symm
  have hdet_ne : detDen ≠ 0 := by rw [hdet]; exact neg_ne_zero.mpr (pow_ne_zero 2 hd_ne)
  have hH_simp : H = (z ^ 2 - 1) * trComm2 / (2 * sqComm * (K_p * K_m).trace) := by
    dsimp only [H]
    rw [htrP, htrM, mul_zero, mul_zero, sub_self, zero_add, hdet, ← hPM_sq]
    field_simp [hz2, hsq_ne, hPM_ne]
    ring
  have hsq' : sqComm ^ 2 = -trComm2 := hsq
  have hdiff_sq : ((‖covDerivMinus φ x‖ ^ 2 - ‖covDerivPlus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 =
      ((‖covDerivPlus φ x‖ ^ 2 - ‖covDerivMinus φ x‖ ^ 2 : ℝ) : ℂ) ^ 2 := by
    push_cast; ring
  have hH2 : H ^ 2 = -(z ^ 2 - 1) ^ 2 / 2 := by
    rw [hH_simp, div_pow, mul_pow, mul_pow, mul_pow, hsq', hcomm2, hPM_sq, hdiff_sq]
    field_simp [hd_ne]
  refine ⟨hH2, ?_⟩
  have h2sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hrt2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hprod : (H - (-(Complex.I * (z ^ 2 - 1) / (Real.sqrt 2 : ℂ)))) *
      (H - Complex.I * (z ^ 2 - 1) / (Real.sqrt 2 : ℂ)) = 0 := by
    have hsub : H ^ 2 - (Complex.I * (z ^ 2 - 1) / (Real.sqrt 2 : ℂ)) ^ 2 = 0 := by
      rw [hH2, div_pow, mul_pow, Complex.I_sq, h2sq]
      ring
    calc (H - (-(Complex.I * (z ^ 2 - 1) / (Real.sqrt 2 : ℂ)))) *
          (H - Complex.I * (z ^ 2 - 1) / (Real.sqrt 2 : ℂ))
        = H ^ 2 - (Complex.I * (z ^ 2 - 1) / (Real.sqrt 2 : ℂ)) ^ 2 := by ring
      _ = 0 := hsub
  rcases mul_eq_zero.mp hprod with h1 | h2
  · left; exact sub_eq_zero.mp h1
  · right; exact sub_eq_zero.mp h2

/-- Relation between $[K_0, K_1]$ and $[K_+, K_-]$: $[K_0, K_1] = -2i [K_+, K_-]$. -/
theorem projCurrent_commutator_01_eq_pm {N : ℕ} (φ : Spacetime2D → Multiplet N)
    (x : Spacetime2D) :
    ⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ =
      (-2 * Complex.I) • ⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ := by
  rw [projCurrentPlus_def, projCurrentMinus_def, Ring.lie_def, Ring.lie_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma projCurrent_curl_eq {N : ℕ} {φ : Spacetime2D → Multiplet N} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    matCoordDeriv 0 (projCurrent 1 φ) x - matCoordDeriv 1 (projCurrent 0 φ) x =
      (2 : ℂ) • ⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ := by
  have hk0 := matDifferentiableAt_projCurrent hφ 0
  have hk1 := matDifferentiableAt_projCurrent hφ 1
  have hkm_eq : projCurrentMinus φ =
      fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y + Complex.I • projCurrent 1 φ y) :=
    funext fun y ↦ projCurrentMinus_def φ y
  have hkp_eq : projCurrentPlus φ =
      fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y - Complex.I • projCurrent 1 φ y) :=
    funext fun y ↦ projCurrentPlus_def φ y
  have hdp : matCoordDerivPlus (projCurrentMinus φ) x =
      (1 / 4 : ℂ) • ((matCoordDeriv 0 (projCurrent 0 φ) x +
          Complex.I • matCoordDeriv 0 (projCurrent 1 φ) x) -
        Complex.I • (matCoordDeriv 1 (projCurrent 0 φ) x +
          Complex.I • matCoordDeriv 1 (projCurrent 1 φ) x)) := by
    have hk1i := matDifferentiableAt_const_smul Complex.I hk1
    have hsum := matDifferentiableAt_add hk0 hk1i
    rw [matCoordDerivPlus_def, hkm_eq,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsum 0,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsum 1,
      matCoordDeriv_add hk0 hk1i 0, matCoordDeriv_add hk0 hk1i 1,
      matCoordDeriv_const_smul Complex.I hk1 0, matCoordDeriv_const_smul Complex.I hk1 1]
    ext i j; simp [smul_eq_mul]; ring
  have hdm : matCoordDerivMinus (projCurrentPlus φ) x =
      (1 / 4 : ℂ) • ((matCoordDeriv 0 (projCurrent 0 φ) x -
          Complex.I • matCoordDeriv 0 (projCurrent 1 φ) x) +
        Complex.I • (matCoordDeriv 1 (projCurrent 0 φ) x -
          Complex.I • matCoordDeriv 1 (projCurrent 1 φ) x)) := by
    have hk1i := matDifferentiableAt_const_smul Complex.I hk1
    have hsub := matDifferentiableAt_sub hk0 hk1i
    rw [matCoordDerivMinus_def, hkp_eq,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsub 0,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsub 1,
      matCoordDeriv_sub hk0 hk1i 0, matCoordDeriv_sub hk0 hk1i 1,
      matCoordDeriv_const_smul Complex.I hk1 0, matCoordDeriv_const_smul Complex.I hk1 1]
    ext i j; simp [smul_eq_mul]; ring
  have hc := projCurrent_commutator_eq_half_curl hφ hunit
  rw [hdp, hdm] at hc
  have h01 := congrArg (fun M ↦ (-2 * Complex.I) • M) hc
  rw [← projCurrent_commutator_01_eq_pm] at h01
  rw [h01]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma projCurrent_div_eq_zero_of_cpnEOM {N : ℕ} {φ : Spacetime2D → Multiplet N}
    {x : Spacetime2D} (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1)
    (heom : cpnEOM φ x) :
    matCoordDeriv 0 (projCurrent 0 φ) x + matCoordDeriv 1 (projCurrent 1 φ) x = 0 := by
  have hk0 := matDifferentiableAt_projCurrent hφ 0
  have hk1 := matDifferentiableAt_projCurrent hφ 1
  have hkm_eq : projCurrentMinus φ =
      fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y + Complex.I • projCurrent 1 φ y) :=
    funext fun y ↦ projCurrentMinus_def φ y
  have hkp_eq : projCurrentPlus φ =
      fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y - Complex.I • projCurrent 1 φ y) :=
    funext fun y ↦ projCurrentPlus_def φ y
  have hdiv : matCoordDerivPlus (projCurrentMinus φ) x +
      matCoordDerivMinus (projCurrentPlus φ) x =
      (1 / 2 : ℂ) • (matCoordDeriv 0 (projCurrent 0 φ) x +
        matCoordDeriv 1 (projCurrent 1 φ) x) := by
    have hk1i := matDifferentiableAt_const_smul Complex.I hk1
    have hsum := matDifferentiableAt_add hk0 hk1i
    have hsub := matDifferentiableAt_sub hk0 hk1i
    rw [matCoordDerivPlus_def, matCoordDerivMinus_def, hkm_eq, hkp_eq,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsum 0,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsum 1,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsub 0,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsub 1,
      matCoordDeriv_add hk0 hk1i 0, matCoordDeriv_add hk0 hk1i 1,
      matCoordDeriv_sub hk0 hk1i 0, matCoordDeriv_sub hk0 hk1i 1,
      matCoordDeriv_const_smul Complex.I hk1 0, matCoordDeriv_const_smul Complex.I hk1 1]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hzero := (projCurrentPM_div_iff_cpnEOM hφ hunit).mpr heom
  rw [hdiv] at hzero
  have h2 := congrArg ((2 : ℂ) • ·) hzero
  simpa [smul_smul] using h2

private lemma cp1_trace_commutator01_matCoordDeriv {φ : Spacetime2D → Multiplet 2}
    {x : Spacetime2D} (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) :
    (⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ *
        (matCoordDeriv 0 (projCurrent 0 φ) x - matCoordDeriv 1 (projCurrent 1 φ) x)).trace =
        0 ∧
      (⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ *
        (matCoordDeriv 0 (projCurrent 1 φ) x + matCoordDeriv 1 (projCurrent 0 φ) x)).trace =
        0 := by
  have hk0 := matDifferentiableAt_projCurrent hφ 0
  have hk1 := matDifferentiableAt_projCurrent hφ 1
  have hk1i := matDifferentiableAt_const_smul Complex.I hk1
  have hkp_eq : projCurrentPlus φ =
      fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y - Complex.I • projCurrent 1 φ y) :=
    funext fun y ↦ projCurrentPlus_def φ y
  have hkm_eq : projCurrentMinus φ =
      fun y ↦ (1 / 2 : ℂ) • (projCurrent 0 φ y + Complex.I • projCurrent 1 φ y) :=
    funext fun y ↦ projCurrentMinus_def φ y
  have hdp : matCoordDerivPlus (projCurrentPlus φ) x =
      (1 / 4 : ℂ) • ((matCoordDeriv 0 (projCurrent 0 φ) x -
          matCoordDeriv 1 (projCurrent 1 φ) x) -
        Complex.I • (matCoordDeriv 0 (projCurrent 1 φ) x +
          matCoordDeriv 1 (projCurrent 0 φ) x)) := by
    have hsub := matDifferentiableAt_sub hk0 hk1i
    rw [matCoordDerivPlus_def, hkp_eq,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsub 0,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsub 1,
      matCoordDeriv_sub hk0 hk1i 0, matCoordDeriv_sub hk0 hk1i 1,
      matCoordDeriv_const_smul Complex.I hk1 0, matCoordDeriv_const_smul Complex.I hk1 1]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hdm : matCoordDerivMinus (projCurrentMinus φ) x =
      (1 / 4 : ℂ) • ((matCoordDeriv 0 (projCurrent 0 φ) x -
          matCoordDeriv 1 (projCurrent 1 φ) x) +
        Complex.I • (matCoordDeriv 0 (projCurrent 1 φ) x +
          matCoordDeriv 1 (projCurrent 0 φ) x)) := by
    have hsum := matDifferentiableAt_add hk0 hk1i
    rw [matCoordDerivMinus_def, hkm_eq,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsum 0,
      matCoordDeriv_const_smul (1 / 2 : ℂ) hsum 1,
      matCoordDeriv_add hk0 hk1i 0, matCoordDeriv_add hk0 hk1i 1,
      matCoordDeriv_const_smul Complex.I hk1 0, matCoordDeriv_const_smul Complex.I hk1 1]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hpm := cp1_trace_commutator_matCoordDerivPM hφ hunit
  have hadd : (⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ *
      (matCoordDerivPlus (projCurrentPlus φ) x +
        matCoordDerivMinus (projCurrentMinus φ) x)).trace = 0 := by
    rw [mul_add, Matrix.trace_add, hpm.1, hpm.2, add_zero]
  have hsub : (⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ *
      (matCoordDerivPlus (projCurrentPlus φ) x -
        matCoordDerivMinus (projCurrentMinus φ) x)).trace = 0 := by
    rw [mul_sub, Matrix.trace_sub, hpm.1, hpm.2, sub_zero]
  have hsum_dp : matCoordDerivPlus (projCurrentPlus φ) x +
      matCoordDerivMinus (projCurrentMinus φ) x =
      (1 / 2 : ℂ) • (matCoordDeriv 0 (projCurrent 0 φ) x -
        matCoordDeriv 1 (projCurrent 1 φ) x) := by
    rw [hdp, hdm]
    ext i j; simp [smul_eq_mul]; ring
  have hsub_dp : matCoordDerivPlus (projCurrentPlus φ) x -
      matCoordDerivMinus (projCurrentMinus φ) x =
      (-Complex.I / 2 : ℂ) • (matCoordDeriv 0 (projCurrent 1 φ) x +
        matCoordDeriv 1 (projCurrent 0 φ) x) := by
    rw [hdp, hdm]
    ext i j; simp [smul_eq_mul]; ring
  rw [hsum_dp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hadd
  rw [hsub_dp, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul] at hsub
  have h01_a : (⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ *
      (matCoordDeriv 0 (projCurrent 0 φ) x - matCoordDeriv 1 (projCurrent 1 φ) x)).trace = 0 :=
    (mul_eq_zero.mp hadd).resolve_left (by norm_num)
  have h01_b : (⁅projCurrentPlus φ x, projCurrentMinus φ x⁆ *
      (matCoordDeriv 0 (projCurrent 1 φ) x + matCoordDeriv 1 (projCurrent 0 φ) x)).trace = 0 := by
    refine (mul_eq_zero.mp hsub).resolve_left ?_
    intro h0
    have him := congrArg Complex.im h0
    norm_num at him
  simp_rw [projCurrent_commutator_01_eq_pm, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  exact ⟨by rw [h01_a, mul_zero], by rw [h01_b, mul_zero]⟩

/-- Components of $\mathrm{tr}([K_0, K_1]\partial_\mu K_\nu)$ on $\mathbb{CP}^1$ equations of
motion. -/
theorem cp1_trace_commutator01_entries {φ : Spacetime2D → Multiplet 2} {x : Spacetime2D}
    (hφ : ContDiffAt ℝ 2 φ x) (hunit : ∀ᶠ y in 𝓝 x, ‖φ y‖ ^ 2 = 1) (heom : cpnEOM φ x) :
    (⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ * matCoordDeriv 0 (projCurrent 0 φ) x).trace = 0 ∧
    (⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ * matCoordDeriv 1 (projCurrent 1 φ) x).trace = 0 ∧
    (⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ * matCoordDeriv 0 (projCurrent 1 φ) x).trace =
      (⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ * ⁅projCurrent 0 φ x, projCurrent 1 φ x⁆).trace ∧
    (⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ * matCoordDeriv 1 (projCurrent 0 φ) x).trace =
      -(⁅projCurrent 0 φ x, projCurrent 1 φ x⁆ * ⁅projCurrent 0 φ x, projCurrent 1 φ x⁆).trace :=
  by
  have h01 := cp1_trace_commutator01_matCoordDeriv hφ hunit
  have hdiv := projCurrent_div_eq_zero_of_cpnEOM hφ hunit heom
  have hcurl := projCurrent_curl_eq hφ hunit
  have hd00_eq : matCoordDeriv 0 (projCurrent 0 φ) x =
      (1 / 2 : ℂ) • ((matCoordDeriv 0 (projCurrent 0 φ) x +
          matCoordDeriv 1 (projCurrent 1 φ) x) +
        (matCoordDeriv 0 (projCurrent 0 φ) x - matCoordDeriv 1 (projCurrent 1 φ) x)) := by
    ext i j; simp [smul_eq_mul]; ring
  have hd11_eq : matCoordDeriv 1 (projCurrent 1 φ) x =
      (1 / 2 : ℂ) • ((matCoordDeriv 0 (projCurrent 0 φ) x +
          matCoordDeriv 1 (projCurrent 1 φ) x) -
        (matCoordDeriv 0 (projCurrent 0 φ) x - matCoordDeriv 1 (projCurrent 1 φ) x)) := by
    ext i j; simp [smul_eq_mul]; ring
  have hd01_eq : matCoordDeriv 0 (projCurrent 1 φ) x =
      (1 / 2 : ℂ) • ((matCoordDeriv 0 (projCurrent 1 φ) x +
          matCoordDeriv 1 (projCurrent 0 φ) x) +
        (matCoordDeriv 0 (projCurrent 1 φ) x - matCoordDeriv 1 (projCurrent 0 φ) x)) := by
    ext i j; simp [smul_eq_mul]; ring
  have hd10_eq : matCoordDeriv 1 (projCurrent 0 φ) x =
      (1 / 2 : ℂ) • ((matCoordDeriv 0 (projCurrent 1 φ) x +
          matCoordDeriv 1 (projCurrent 0 φ) x) -
        (matCoordDeriv 0 (projCurrent 1 φ) x - matCoordDeriv 1 (projCurrent 0 φ) x)) := by
    ext i j; simp [smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hd00_eq, hdiv, zero_add, Matrix.mul_smul, Matrix.trace_smul, h01.1, smul_zero]
  · rw [hd11_eq, hdiv, zero_sub, Matrix.mul_smul, Matrix.mul_neg, Matrix.trace_smul,
      Matrix.trace_neg, h01.1, neg_zero, smul_zero]
  · rw [hd01_eq, hcurl, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_add, h01.2, zero_add, Matrix.trace_smul]
    simp [smul_eq_mul]
  · rw [hd10_eq, hcurl, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_sub, h01.2, zero_sub, Matrix.trace_smul]
    simp [smul_eq_mul]

end CP1AlgebraicCurvature

end

end Papers.arxiv_2509_05081

