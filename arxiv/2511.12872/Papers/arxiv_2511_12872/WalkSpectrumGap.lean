module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taisuke Hosaka, Etsuo Segawa, "Pulsation of
   quantum walk between two arbitrary graphs with weakly connected bridge", arXiv:2511.12872
   (v2), https://arxiv.org/abs/2511.12872. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12872.RandomWalkPerturbation

import Mathlib.Algebra.Order.Chebyshev

/-!
# Symmetric Walk Spectrum, Perturbation Gap, and Second Eigenpair

Formalizes the spectral gap analysis for `W_sym(ε) = M_ε^{1/2} W(ε) M_ε^{-1/2}` on
`bridgeGraph H₁ H₂ ξ₁ ξ₂` and proves Lemma `\ref{lem: eigenpair of W}` together with the uniform
spectral gap of `W_sym(ε)` used in Theorem `\ref{thm: prob}` of
`main.tex` (`arXiv:2511.12872v2`).

## Main declarations

- `Papers.arxiv_2511_12872.bridgeSymWalkMatrix`, `isSymm_bridgeSymWalkMatrix`,
  `isHermitian_bridgeSymWalkMatrix`, `bridgeSymWalkMatrix_eq_conj`,
  `bridgeWalkMatrix_eigval_eq_sym`, `bridgeSymWalkMatrix_zero`,
  `abs_bridgeSymWalkMatrix_sub_zero_le`, `bridgeSymWalkMatrix_sub_zero_mulVec_normSq_le`.
- `Papers.arxiv_2511_12872.sqrtDegUnitVec`, `unperturbedKerBasis₁`, `unperturbedKerBasis₂`,
  `unperturbedKerProj`, `unperturbedKerOrthProj`, `exists_bridgeSymWalkMatrix_zero_gap`.
- `Papers.arxiv_2511_12872.unperturbedDiffMode`, `exists_perturbed_walk_eigenpair`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Matrix

namespace Papers.arxiv_2511_12872

/-! ### Private Algebraic and Spectral Helpers -/

section Helpers

private lemma one_le_sqrt_of_one_le {x : ℝ} (hx : 1 ≤ x) : 1 ≤ Real.sqrt x := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hx

private lemma sqrt_add_sub_sqrt_le {d ε : ℝ} (hd : 1 ≤ d) (hε : 0 ≤ ε) :
    0 ≤ Real.sqrt (d + ε) - Real.sqrt d ∧ Real.sqrt (d + ε) - Real.sqrt d ≤ ε / 2 := by
  have h1 := one_le_sqrt_of_one_le hd
  have h2 := one_le_sqrt_of_one_le (show 1 ≤ d + ε by linarith)
  have hprod : (Real.sqrt (d + ε) - Real.sqrt d) * (Real.sqrt (d + ε) + Real.sqrt d) = ε := by
    nlinarith [Real.sq_sqrt (show 0 ≤ d by linarith), Real.sq_sqrt (show 0 ≤ d + ε by linarith)]
  exact ⟨by nlinarith [Real.sqrt_le_sqrt (show d ≤ d + ε by linarith)], by nlinarith⟩

private lemma abs_inv_sqrt_add_sub_le {a b ε : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hε : 0 ≤ ε) :
    |(Real.sqrt (a + ε) * Real.sqrt b)⁻¹ - (Real.sqrt a * Real.sqrt b)⁻¹| ≤ ε := by
  have hsa := one_le_sqrt_of_one_le ha; have hsb := one_le_sqrt_of_one_le hb
  have hsae := one_le_sqrt_of_one_le (show 1 ≤ a + ε by linarith)
  obtain ⟨hnn, hle⟩ := sqrt_add_sub_sqrt_le ha hε
  have hdiff : (Real.sqrt (a + ε) * Real.sqrt b)⁻¹ - (Real.sqrt a * Real.sqrt b)⁻¹ =
      -((Real.sqrt (a + ε) - Real.sqrt a) / (Real.sqrt (a + ε) * Real.sqrt a * Real.sqrt b)) := by
    field_simp [(show 0 < Real.sqrt a by linarith).ne', (show 0 < Real.sqrt b by linarith).ne',
      (show 0 < Real.sqrt (a + ε) by linarith).ne']; ring
  rw [hdiff, abs_neg, abs_of_nonneg (div_nonneg hnn (by positivity))]
  have hden := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hsae hsa) hsb
  exact (div_le_self hnn hden).trans (by linarith)

private lemma sum_degrees_eq_card_dart {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] :
    (∑ u : V, (H.degree u : ℝ)) = (Fintype.card H.Dart : ℝ) := by
  classical
  have hd (u : V) : (∑ d : H.Dart, if d.fst = u then (1 : ℝ) else 0) = (H.degree u : ℝ) := by
    simpa using H.weightedMeasure_one u
  simp_rw [← hd]; rw [Finset.sum_comm]; simp

private lemma two_le_card_dart {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (h2 : 2 ≤ Fintype.card V) :
    (2 : ℝ) ≤ Fintype.card H.Dart := by
  rw [← sum_degrees_eq_card_dart H]
  have hsum : (∑ _u : V, (1 : ℝ)) ≤ ∑ u : V, (H.degree u : ℝ) :=
    Finset.sum_le_sum fun u _ ↦ by exact_mod_cast hconn.degree_pos_of_two_le_card h2 u
  exact (show (2 : ℝ) ≤ Fintype.card V by exact_mod_cast h2).trans (by simpa using hsum)

private lemma orthonormalBasis_dotProduct {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ α)) (i j : ι) :
    dotProduct (⇑(b i)) (⇑(b j)) = if i = j then 1 else 0 := by
  have h := orthonormal_iff_ite.mp b.orthonormal i j
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h

private lemma orthonormalBasis_sum_dotProduct_smul {α ι : Type*} [Fintype α] [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ α)) (x : α → ℝ) :
    x = ∑ i : ι, (dotProduct (⇑(b i)) x) • ⇑(b i) := by
  ext u
  have hu := congrArg (fun z : EuclideanSpace ℝ α ↦ z.ofLp u) (b.sum_repr' (WithLp.toLp 2 x)).symm
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at hu ⊢
  rw [hu]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma dotProduct_sum_smul_orthonormal {α ι : Type*} [Fintype α] [Fintype ι]
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ α)) (c d : ι → ℝ) :
    dotProduct (∑ i : ι, c i • ⇑(b i)) (∑ j : ι, d j • ⇑(b j)) = ∑ i : ι, c i * d i := by
  classical
  rw [sum_dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_dotProduct, dotProduct_sum]
  simp_rw [dotProduct_smul, smul_eq_mul, orthonormalBasis_dotProduct b i]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Ne.symm hj])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp

private lemma spectral_expand_mulVec {α ι : Type*} [Fintype α] [Fintype ι]
    {A : Matrix α α ℝ} (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ α)) (μ : ι → ℝ)
    (heig : ∀ i, A *ᵥ ⇑(b i) = μ i • ⇑(b i)) (c : ι → ℝ) :
    let y : α → ℝ := ∑ i : ι, c i • ⇑(b i)
    dotProduct y y = ∑ i : ι, c i ^ 2 ∧
    dotProduct y (A *ᵥ y) = ∑ i : ι, μ i * c i ^ 2 ∧
    dotProduct (A *ᵥ y) (A *ᵥ y) = ∑ i : ι, μ i ^ 2 * c i ^ 2 := by
  intro y
  have hAy : A *ᵥ y = ∑ i : ι, (μ i * c i) • ⇑(b i) := by
    rw [Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mulVec_smul, heig i, smul_smul, mul_comm]
  refine ⟨by simpa [sq] using dotProduct_sum_smul_orthonormal b c c, ?_, ?_⟩
  · rw [hAy, dotProduct_sum_smul_orthonormal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · rw [hAy, dotProduct_sum_smul_orthonormal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_mulVec_of_isSymm {α : Type*} [Fintype α] {A : Matrix α α ℝ}
    (hA : A.IsSymm) (u v : α → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct (A *ᵥ u) v := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hA.apply i j]; ring

private lemma dotProduct_add_self_le {α : Type*} [Fintype α] (a b : α → ℝ) :
    dotProduct (a + b) (a + b) ≤ 2 * dotProduct a a + 2 * dotProduct b b := by
  simp only [dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ ↦ by nlinarith [sq_nonneg (a x - b x)]

private lemma abs_le_of_sq_le_dotProduct {α : Type*} [Fintype α] {v : α → ℝ} {r : ℝ}
    (hr : 0 ≤ r) (h : dotProduct v v ≤ r ^ 2) (x : α) : |v x| ≤ r := by
  have hsq : v x ^ 2 ≤ dotProduct v v := by
    simpa [dotProduct, sq] using Finset.single_le_sum (f := fun y ↦ v y * v y)
      (fun y _ ↦ mul_self_nonneg (v y)) (Finset.mem_univ x)
  exact abs_le_of_sq_le_sq (hsq.trans h) hr

private lemma bridgeGraph_connected {V₁ V₂ : Type*}
    (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) (ξ₁ : V₁) (ξ₂ : V₂)
    (hconn₁ : H₁.Connected) (hconn₂ : H₂.Connected) :
    (bridgeGraph H₁ H₂ ξ₁ ξ₂).Connected := by
  have : Nonempty (V₁ ⊕ V₂) := ⟨.inl ξ₁⟩
  refine SimpleGraph.Connected.mk fun x y ↦ ?_
  have h1 (u v : V₁) : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Reachable (.inl u) (.inl v) := by
    obtain ⟨p⟩ := hconn₁ u v
    exact ⟨p.map ⟨Sum.inl, fun h ↦ (SimpleGraph.bridgeJoin_adj_inl_inl H₁ H₂ ξ₁ ξ₂ _ _).mpr h⟩⟩
  have h2 (w z : V₂) : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Reachable (.inr w) (.inr z) := by
    obtain ⟨p⟩ := hconn₂ w z
    exact ⟨p.map ⟨Sum.inr, fun h ↦ (SimpleGraph.bridgeJoin_adj_inr_inr H₁ H₂ ξ₁ ξ₂ _ _).mpr h⟩⟩
  have hb : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Reachable (.inl ξ₁) (.inr ξ₂) :=
    SimpleGraph.Adj.reachable
      ((SimpleGraph.bridgeJoin_adj_inl_inr H₁ H₂ ξ₁ ξ₂ ξ₁ ξ₂).mpr ⟨rfl, rfl⟩)
  rcases x with u | w <;> rcases y with v | z
  · exact h1 u v
  · exact (h1 u ξ₁).trans (hb.trans (h2 ξ₂ z))
  · exact (h2 w ξ₂).trans (hb.symm.trans (h1 ξ₁ v))
  · exact h2 w z

end Helpers

/-! ### 1. Symmetric Bridge Walk Matrix `W_sym(ε)` and Perturbation Bound -/

section SymWalkMatrix

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

/-- Symmetric weighted random walk matrix `W_sym(ε) = D_εᵀ * S * D_ε` on
`bridgeGraph H₁ H₂ ξ₁ ξ₂`. -/
noncomputable def bridgeSymWalkMatrix (ε : ℝ) : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedSymWalkMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)

/-- Definitional expansion of `bridgeSymWalkMatrix`. -/
theorem bridgeSymWalkMatrix_def (ε : ℝ) :
    bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε =
      (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedSymWalkMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) := rfl

/-- Entrywise evaluation of `bridgeSymWalkMatrix`. -/
@[simp, grind =]
theorem bridgeSymWalkMatrix_apply (ε : ℝ) (x y : V₁ ⊕ V₂) :
    bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε x y =
      (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedSymWalkMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) x y := rfl

/-- `bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε` is symmetric for every `ε : ℝ`. -/
theorem isSymm_bridgeSymWalkMatrix (ε : ℝ) :
    (bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε).IsSymm :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).isSymm_weightedSymWalkMatrix (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)

/-- `bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε` is Hermitian for every `ε : ℝ`. -/
theorem isHermitian_bridgeSymWalkMatrix (ε : ℝ) :
    (bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε)

/-- Exact similarity `W_sym(ε) = M_ε^{1/2} * W(ε) * M_ε^{-1/2}` for `0 < ε`. -/
theorem bridgeSymWalkMatrix_eq_conj {ε : ℝ} (hε : 0 < ε) :
    bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε =
      Matrix.diagonal (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) *
        bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *
        Matrix.diagonal (fun x ↦ (Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x))⁻¹) :=
  (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedSymWalkMatrix_eq_conj_weightedWalkMatrix
    (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε)
    (bridgeWeight_symm H₁ H₂ ξ₁ ξ₂ ε) (bridgeWeight_pos H₁ H₂ ξ₁ ξ₂ hε)

private lemma one_le_bridgeMeasure
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 ≤ ε) (x : V₁ ⊕ V₂) :
    1 ≤ bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x := by
  rcases x with u | w
  · rw [bridgeMeasure_inl]
    have hd : (1 : ℝ) ≤ H₁.degree u := by exact_mod_cast hconn₁.degree_pos_of_two_le_card h2₁ u
    split_ifs <;> linarith
  · rw [bridgeMeasure_inr]
    have hd : (1 : ℝ) ≤ H₂.degree w := by exact_mod_cast hconn₂.degree_pos_of_two_le_card h2₂ w
    split_ifs <;> linarith

private lemma diag_invSqrt_mul_sqrt
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) {ε : ℝ} (hε : 0 ≤ ε) :
    Matrix.diagonal (fun x ↦ (Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x))⁻¹) *
      Matrix.diagonal (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) = 1 := by
  rw [Matrix.diagonal_mul_diagonal]; ext x y
  by_cases hxy : x = y
  · subst hxy
    have hm := one_le_bridgeMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε x
    simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (by linarith)).ne']
  · simp [hxy]

private lemma bridgeSymWalkMatrix_mulVec_sqrtMeasure
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε μ : ℝ} (hε : 0 < ε) {v : V₁ ⊕ V₂ → ℝ}
    (heig : bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ v = μ • v) :
    bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ
        (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * v x) =
      μ • (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * v x) := by
  let D := Matrix.diagonal fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)
  have hw : (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * v x) = D *ᵥ v := by
    ext x; simp [D, Matrix.mulVec_diagonal]
  have hconj : bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε * D = D * bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε := by
    rw [bridgeSymWalkMatrix_eq_conj H₁ H₂ ξ₁ ξ₂ hε, Matrix.mul_assoc _ _ D,
      diag_invSqrt_mul_sqrt H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le, Matrix.mul_one]
  rw [hw, Matrix.mulVec_mulVec, hconj, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]

private lemma bridgeWalkMatrix_mulVec_div_sqrtMeasure
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε μ : ℝ} (hε : 0 < ε) {g : V₁ ⊕ V₂ → ℝ}
    (heig : bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ g = μ • g) :
    bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ
        (fun x ↦ g x / Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) =
      μ • (fun x ↦ g x / Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) := by
  let Dinv := Matrix.diagonal fun x ↦ (Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x))⁻¹
  have hf : (fun x ↦ g x / Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) = Dinv *ᵥ g := by
    ext x; simp [Dinv, Matrix.mulVec_diagonal, div_eq_inv_mul]
  have hconj : bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε * Dinv =
      Dinv * bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε := by
    rw [bridgeSymWalkMatrix_eq_conj H₁ H₂ ξ₁ ξ₂ hε, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      diag_invSqrt_mul_sqrt H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le, Matrix.one_mul]
  rw [hf, Matrix.mulVec_mulVec, hconj, ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]

/-- Every real eigenvalue `μ` of `W(ε)` (`0 < ε`) is also an eigenvalue of `W_sym(ε)` via the
eigenvector similarity `w x = √(m_ε(x)) * v x`. -/
theorem bridgeWalkMatrix_eigval_eq_sym
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε μ : ℝ} (hε : 0 < ε) {v : V₁ ⊕ V₂ → ℝ} (hv : v ≠ 0)
    (heig : bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ v = μ • v) :
    ∃ w : V₁ ⊕ V₂ → ℝ, w ≠ 0 ∧ bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ w = μ • w := by
  refine ⟨fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * v x, ?_,
    bridgeSymWalkMatrix_mulVec_sqrtMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε heig⟩
  intro hw; apply hv; ext x
  have hm := one_le_bridgeMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le x
  exact (mul_eq_zero.mp (congrFun hw x)).resolve_left (Real.sqrt_pos.mpr (by linarith)).ne'

private lemma bridgeSymWalkMatrix_apply_eq_ite (ε : ℝ) (x y : V₁ ⊕ V₂) :
    bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε x y =
      if hxy : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Adj x y then
        Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ⟨(x, y), hxy⟩ /
            bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) *
          Real.sqrt (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε ⟨(y, x), hxy.symm⟩ /
            bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε y)
      else 0 := by
  rw [bridgeSymWalkMatrix_apply, SimpleGraph.weightedSymWalkMatrix_apply]
  split_ifs with hxy
  · rw [Finset.sum_eq_single (⟨(x, y), hxy⟩ : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart)
      (fun a _ ha ↦ by
        have hne : ¬ (a.fst = x ∧ a.snd = y) :=
          fun ⟨h1, h2⟩ ↦ ha (SimpleGraph.Dart.ext _ _ (Prod.ext h1 h2))
        simp [hne])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [SimpleGraph.weightedTransProb_apply, and_self, ↓reduceIte,
      SimpleGraph.Dart.fst_symm, ← bridgeMeasure_def]; rfl
  · exact Finset.sum_eq_zero fun a _ ↦ by
      have hne : ¬ (a.fst = x ∧ a.snd = y) := fun ⟨h1, h2⟩ ↦ hxy (h1 ▸ h2 ▸ a.adj)
      simp [hne]

/-- At `ε = 0`, `W_sym(0)` is the block-diagonal symmetric normalized adjacency matrix
`fromBlocks T(H₁) 0 0 T(H₂)`. -/
theorem bridgeSymWalkMatrix_zero :
    bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0 =
      Matrix.fromBlocks H₁.symNormAdjMatrix 0 0 H₂.symNormAdjMatrix := by
  ext (u | w) (v | z) <;> rw [bridgeSymWalkMatrix_apply_eq_ite]
  · simp only [Matrix.fromBlocks_apply₁₁, SimpleGraph.symNormAdjMatrix_apply]
    by_cases huv : H₁.Adj u v
    · have hadj := (SimpleGraph.bridgeJoin_adj_inl_inl H₁ H₂ ξ₁ ξ₂ u v).mpr huv
      have hm (a : V₁) : bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 (.inl a) = (H₁.degree a : ℝ) := by
        rw [bridgeMeasure_inl]; split_ifs <;> ring
      simp [hadj, huv, bridgeWeight_def, hm, one_div, Real.sqrt_inv]; ring
    · have hadj : ¬ (bridgeGraph H₁ H₂ ξ₁ ξ₂).Adj (.inl u) (.inl v) :=
        fun h ↦ huv ((SimpleGraph.bridgeJoin_adj_inl_inl H₁ H₂ ξ₁ ξ₂ u v).mp h)
      simp [hadj, huv]
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]; split_ifs <;> simp [bridgeWeight_def]
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]; split_ifs <;> simp [bridgeWeight_def]
  · simp only [Matrix.fromBlocks_apply₂₂, SimpleGraph.symNormAdjMatrix_apply]
    by_cases hwz : H₂.Adj w z
    · have hadj := (SimpleGraph.bridgeJoin_adj_inr_inr H₁ H₂ ξ₁ ξ₂ w z).mpr hwz
      have hm (a : V₂) : bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 (.inr a) = (H₂.degree a : ℝ) := by
        rw [bridgeMeasure_inr]; split_ifs <;> ring
      simp [hadj, hwz, bridgeWeight_def, hm, one_div, Real.sqrt_inv]; ring
    · have hadj : ¬ (bridgeGraph H₁ H₂ ξ₁ ξ₂).Adj (.inr w) (.inr z) :=
        fun h ↦ hwz ((SimpleGraph.bridgeJoin_adj_inr_inr H₁ H₂ ξ₁ ξ₂ w z).mp h)
      simp [hadj, hwz]

/-- Uniform entrywise perturbation bound `|(W_sym(ε) - W_sym(0))_{x, y}| ≤ ε` for all `0 ≤ ε`. -/
theorem abs_bridgeSymWalkMatrix_sub_zero_le
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 ≤ ε) (x y : V₁ ⊕ V₂) :
    |bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε x y - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0 x y| ≤ ε := by
  have hbridge {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
      |Real.sqrt (ε / (a + ε)) * Real.sqrt (ε / (b + ε))| ≤ ε := by
    rw [Real.sqrt_div hε, Real.sqrt_div hε, abs_of_nonneg (by positivity),
      div_mul_div_comm, Real.mul_self_sqrt hε]
    have h1 := one_le_sqrt_of_one_le (show 1 ≤ a + ε by linarith)
    have h2 := one_le_sqrt_of_one_le (show 1 ≤ b + ε by linarith)
    exact div_le_self hε (by nlinarith)
  have hcross (u : V₁) (z : V₂) :
      |bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε (.inl u) (.inr z) -
        bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0 (.inl u) (.inr z)| ≤ ε := by
    rw [bridgeSymWalkMatrix_zero, bridgeSymWalkMatrix_apply_eq_ite]
    simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, sub_zero]
    split_ifs with hadj
    · obtain ⟨hu, hz⟩ := (SimpleGraph.bridgeJoin_adj_inl_inr H₁ H₂ ξ₁ ξ₂ u z).mp hadj
      simp only [bridgeWeight_def, bridgeMeasure_inl, bridgeMeasure_inr, hu, hz, ↓reduceIte]
      exact hbridge (by exact_mod_cast hconn₁.degree_pos_of_two_le_card h2₁ ξ₁)
        (by exact_mod_cast hconn₂.degree_pos_of_two_le_card h2₂ ξ₂)
    · simpa using hε
  have hdiag {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) {p q : Prop} [Decidable p] [Decidable q]
      (hpq : ¬ (p ∧ q)) :
      |(Real.sqrt (if p then a + ε else a) * Real.sqrt (if q then b + ε else b))⁻¹ -
        (Real.sqrt a * Real.sqrt b)⁻¹| ≤ ε := by
    by_cases hp : p
    · have hq : ¬ q := fun hq ↦ hpq ⟨hp, hq⟩
      simp only [hp, hq, ↓reduceIte]; exact abs_inv_sqrt_add_sub_le ha hb hε
    · by_cases hq : q
      · simp only [hp, hq, ↓reduceIte]; simpa [mul_comm] using abs_inv_sqrt_add_sub_le hb ha hε
      · simp [hp, hq, hε]
  rcases x with u | w <;> rcases y with v | z
  · rw [bridgeSymWalkMatrix_zero, bridgeSymWalkMatrix_apply_eq_ite]
    simp only [Matrix.fromBlocks_apply₁₁, SimpleGraph.symNormAdjMatrix_apply]
    by_cases huv : H₁.Adj u v
    · have hadj := (SimpleGraph.bridgeJoin_adj_inl_inl H₁ H₂ ξ₁ ξ₂ u v).mpr huv
      simp only [hadj, ↓reduceDIte, huv, ↓reduceIte, bridgeWeight_def, one_div, Real.sqrt_inv,
        ← mul_inv, bridgeMeasure_inl]
      exact hdiag (by exact_mod_cast hconn₁.degree_pos_of_two_le_card h2₁ u)
        (by exact_mod_cast hconn₁.degree_pos_of_two_le_card h2₁ v)
        fun ⟨hu, hv⟩ ↦ H₁.ne_of_adj huv (hu.trans hv.symm)
    · have hadj : ¬ (bridgeGraph H₁ H₂ ξ₁ ξ₂).Adj (.inl u) (.inl v) :=
        fun h ↦ huv ((SimpleGraph.bridgeJoin_adj_inl_inl H₁ H₂ ξ₁ ξ₂ u v).mp h)
      simp [hadj, huv, hε]
  · exact hcross u z
  · rw [(isSymm_bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε).apply (.inl v) (.inr w),
      (isSymm_bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0).apply (.inl v) (.inr w)]
    exact hcross v w
  · rw [bridgeSymWalkMatrix_zero, bridgeSymWalkMatrix_apply_eq_ite]
    simp only [Matrix.fromBlocks_apply₂₂, SimpleGraph.symNormAdjMatrix_apply]
    by_cases hwz : H₂.Adj w z
    · have hadj := (SimpleGraph.bridgeJoin_adj_inr_inr H₁ H₂ ξ₁ ξ₂ w z).mpr hwz
      simp only [hadj, ↓reduceDIte, hwz, ↓reduceIte, bridgeWeight_def, one_div, Real.sqrt_inv,
        ← mul_inv, bridgeMeasure_inr]
      exact hdiag (by exact_mod_cast hconn₂.degree_pos_of_two_le_card h2₂ w)
        (by exact_mod_cast hconn₂.degree_pos_of_two_le_card h2₂ z)
        fun ⟨hw, hz⟩ ↦ H₂.ne_of_adj hwz (hw.trans hz.symm)
    · have hadj : ¬ (bridgeGraph H₁ H₂ ξ₁ ξ₂).Adj (.inr w) (.inr z) :=
        fun h ↦ hwz ((SimpleGraph.bridgeJoin_adj_inr_inr H₁ H₂ ξ₁ ξ₂ w z).mp h)
      simp [hadj, hwz, hε]

private lemma abs_sub_zero_mulVec_apply_le
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 ≤ ε) (y : V₁ ⊕ V₂ → ℝ) (x : V₁ ⊕ V₂) :
    |((bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ y) x| ≤
      ε * ∑ z : V₁ ⊕ V₂, |y z| := by
  let Δ := bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0
  calc |(Δ *ᵥ y) x| ≤ ∑ z : V₁ ⊕ V₂, |Δ x z * y z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ z : V₁ ⊕ V₂, |Δ x z| * |y z| := by simp_rw [abs_mul]
    _ ≤ ∑ z : V₁ ⊕ V₂, ε * |y z| := Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right
          (abs_bridgeSymWalkMatrix_sub_zero_le H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε x z)
          (abs_nonneg _)
    _ = ε * ∑ z : V₁ ⊕ V₂, |y z| := by rw [← Finset.mul_sum]

/-- Operator-norm squared bound for `W_sym(ε) - W_sym(0)`:
`‖(W_sym(ε) - W_sym(0)) y‖₂² ≤ (|V₁ ⊕ V₂| * ε)² ‖y‖₂²` for all `0 ≤ ε`. -/
theorem bridgeSymWalkMatrix_sub_zero_mulVec_normSq_le
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 ≤ ε) (y : V₁ ⊕ V₂ → ℝ) :
    let Δ := bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0
    dotProduct (Δ *ᵥ y) (Δ *ᵥ y) ≤ ((Fintype.card (V₁ ⊕ V₂) : ℝ) * ε) ^ 2 * dotProduct y y := by
  intro Δ
  have hcs : (∑ z : V₁ ⊕ V₂, |y z|) ^ 2 ≤ (Fintype.card (V₁ ⊕ V₂) : ℝ) * dotProduct y y := by
    simpa [dotProduct, sq_abs, sq] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (V₁ ⊕ V₂))) (f := fun z ↦ |y z|)
  have hcoord (x : V₁ ⊕ V₂) :
      ((Δ *ᵥ y) x) ^ 2 ≤ ε ^ 2 * ((Fintype.card (V₁ ⊕ V₂) : ℝ) * dotProduct y y) := by
    have habs := abs_sub_zero_mulVec_apply_le H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε y x
    have hsq : ((Δ *ᵥ y) x) ^ 2 ≤ ε ^ 2 * (∑ z : V₁ ⊕ V₂, |y z|) ^ 2 := by
      rw [← sq_abs ((Δ *ᵥ y) x), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg ε))
  calc dotProduct (Δ *ᵥ y) (Δ *ᵥ y)
      = ∑ x : V₁ ⊕ V₂, ((Δ *ᵥ y) x) ^ 2 := by simp [dotProduct, sq]
    _ ≤ ∑ _x : V₁ ⊕ V₂, ε ^ 2 * ((Fintype.card (V₁ ⊕ V₂) : ℝ) * dotProduct y y) :=
          Finset.sum_le_sum fun x _ ↦ hcoord x
    _ = ((Fintype.card (V₁ ⊕ V₂) : ℝ) * ε) ^ 2 * dotProduct y y := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma abs_dotProduct_bridgeSymWalkMatrix_sub_zero_le
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 ≤ ε) (y : V₁ ⊕ V₂ → ℝ) :
    let Δ := bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0
    |dotProduct y (Δ *ᵥ y)| ≤ (Fintype.card (V₁ ⊕ V₂) : ℝ) * ε * dotProduct y y := by
  intro Δ
  have hcs : (∑ z : V₁ ⊕ V₂, |y z|) ^ 2 ≤ (Fintype.card (V₁ ⊕ V₂) : ℝ) * dotProduct y y := by
    simpa [dotProduct, sq_abs, sq] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (V₁ ⊕ V₂))) (f := fun z ↦ |y z|)
  calc |dotProduct y (Δ *ᵥ y)| ≤ ∑ x : V₁ ⊕ V₂, |y x * (Δ *ᵥ y) x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x : V₁ ⊕ V₂, |y x| * |(Δ *ᵥ y) x| := by simp_rw [abs_mul]
    _ ≤ ∑ x : V₁ ⊕ V₂, |y x| * (ε * ∑ z : V₁ ⊕ V₂, |y z|) :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left
            (abs_sub_zero_mulVec_apply_le H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε y x) (abs_nonneg _)
    _ = ε * (∑ x : V₁ ⊕ V₂, |y x|) ^ 2 := by rw [← Finset.sum_mul]; ring
    _ ≤ ε * ((Fintype.card (V₁ ⊕ V₂) : ℝ) * dotProduct y y) := mul_le_mul_of_nonneg_left hcs hε
    _ = (Fintype.card (V₁ ⊕ V₂) : ℝ) * ε * dotProduct y y := by ring

end SymWalkMatrix

/-! ### 2. Unperturbed Kernel Decomposition and Spectral Gap -/

section UnperturbedGap

/-- Unit `1`-eigenvector `u ↦ √(deg_H(u)) / √|A(H)|` of `H.symNormAdjMatrix`. -/
noncomputable def sqrtDegUnitVec {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) : ℝ :=
  Real.sqrt (H.degree u) / Real.sqrt (Fintype.card H.Dart)

@[simp, grind =]
theorem sqrtDegUnitVec_apply {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    sqrtDegUnitVec H u = Real.sqrt (H.degree u) / Real.sqrt (Fintype.card H.Dart) := rfl

private lemma sqrtDegUnitVec_dot_self {V : Type*} [Fintype V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (h2 : 2 ≤ Fintype.card V) :
    dotProduct (sqrtDegUnitVec H) (sqrtDegUnitVec H) = 1 := by
  have hcard : (0 : ℝ) < Fintype.card H.Dart := by linarith [two_le_card_dart H hconn h2]
  simp only [dotProduct, sqrtDegUnitVec_apply, div_mul_div_comm,
    Real.mul_self_sqrt (Nat.cast_nonneg _), ← Finset.sum_div,
    sum_degrees_eq_card_dart H, div_self hcard.ne']

private lemma exists_symNormAdjMatrix_gap {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (hconn : H.Connected) (h2 : 2 ≤ Fintype.card V) :
    ∃ γ > 0, ∀ z : V → ℝ, dotProduct (sqrtDegUnitVec H) z = 0 →
      γ * dotProduct z z ≤ dotProduct z ((1 - H.symNormAdjMatrix) *ᵥ z) ∧
      γ ^ 2 * dotProduct z z ≤
        dotProduct ((1 - H.symNormAdjMatrix) *ᵥ z) ((1 - H.symNormAdjMatrix) *ᵥ z) := by
  let hT := H.isHermitian_symNormAdjMatrix
  let b := hT.eigenvectorBasis
  have hle1 (j : V) : hT.eigenvalues j ≤ 1 :=
    (abs_le.mp (H.abs_eigenvalues₀_symNormAdjMatrix_le_one
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm j))).2
  let S : Finset V := Finset.univ.filter fun j ↦ hT.eigenvalues j ≠ 1
  obtain ⟨γ, hγ, hγ_le⟩ : ∃ γ > 0, ∀ j : V, hT.eigenvalues j ≠ 1 → γ ≤ 1 - hT.eigenvalues j := by
    by_cases hS : S.Nonempty
    · refine ⟨S.inf' hS fun j ↦ 1 - hT.eigenvalues j, (Finset.lt_inf'_iff hS).mpr fun j hj ↦
        sub_pos.mpr ((hle1 j).lt_of_ne (Finset.mem_filter.mp hj).2), fun j hj ↦
        Finset.inf'_le (f := fun j ↦ 1 - hT.eigenvalues j)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
    · exact ⟨1, zero_lt_one, fun j hj ↦
        absurd ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩ hS⟩
  refine ⟨γ, hγ, fun z hz ↦ ?_⟩
  let c : V → ℝ := fun j ↦ dotProduct (⇑(b j)) z
  have hz_eq : z = ∑ j : V, c j • ⇑(b j) := orthonormalBasis_sum_dotProduct_smul b z
  have hcard : (0 : ℝ) < Fintype.card H.Dart := by linarith [two_le_card_dart H hconn h2]
  have hc_zero (j : V) (h1 : hT.eigenvalues j = 1) : c j = 0 := by
    obtain ⟨α, hα⟩ := (hconn.symNormAdjMatrix_mulVec_one_iff h2 ⇑(b j)).mp
      (by simpa [h1] using hT.mulVec_eigenvectorBasis j)
    have hb_eq : ⇑(b j) = (α * Real.sqrt (Fintype.card H.Dart)) • sqrtDegUnitVec H := by
      ext u; simp only [Pi.smul_apply, smul_eq_mul, sqrtDegUnitVec_apply, hα u]
      field_simp [(Real.sqrt_pos.mpr hcard).ne']
    simp only [c, hb_eq, smul_dotProduct, smul_eq_mul, hz, mul_zero]
  have hL_eig (j : V) : (1 - H.symNormAdjMatrix) *ᵥ ⇑(b j) = (1 - hT.eigenvalues j) • ⇑(b j) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hT.mulVec_eigenvectorBasis j]
    ext u; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  obtain ⟨hzz, hquad, hnorm⟩ := spectral_expand_mulVec b (fun j ↦ 1 - hT.eigenvalues j) hL_eig c
  rw [← hz_eq] at hzz hquad hnorm; rw [hzz, hquad, hnorm, Finset.mul_sum, Finset.mul_sum]
  refine ⟨Finset.sum_le_sum fun j _ ↦ ?_, Finset.sum_le_sum fun j _ ↦ ?_⟩
  · by_cases h1 : hT.eigenvalues j = 1
    · simp [hc_zero j h1]
    · nlinarith [hγ_le j h1, sq_nonneg (c j)]
  · by_cases h1 : hT.eigenvalues j = 1
    · simp [hc_zero j h1]
    · have hle := hγ_le j h1; nlinarith [show γ ^ 2 ≤ (1 - hT.eigenvalues j) ^ 2 by nlinarith,
        sq_nonneg (c j)]

section UnperturbedKerDefs

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]

/-- First orthonormal basis vector `(e₁, 0)` of `ker (I - W_sym(0))`. -/
noncomputable def unperturbedKerBasis₁ : V₁ ⊕ V₂ → ℝ := Sum.elim (sqrtDegUnitVec H₁) 0

/-- Second orthonormal basis vector `(0, e₂)` of `ker (I - W_sym(0))`. -/
noncomputable def unperturbedKerBasis₂ : V₁ ⊕ V₂ → ℝ := Sum.elim 0 (sqrtDegUnitVec H₂)

/-- Orthogonal projection `P₀` onto `ker (I - W_sym(0)) = span {E₁, E₂}`. -/
noncomputable def unperturbedKerProj (y : V₁ ⊕ V₂ → ℝ) : V₁ ⊕ V₂ → ℝ :=
  (dotProduct (unperturbedKerBasis₁ H₁) y) • unperturbedKerBasis₁ H₁ +
    (dotProduct (unperturbedKerBasis₂ H₂) y) • unperturbedKerBasis₂ H₂

/-- Complementary orthogonal projection `Q₀ = I - P₀` onto `ker (I - W_sym(0))^\perp`. -/
noncomputable def unperturbedKerOrthProj (y : V₁ ⊕ V₂ → ℝ) : V₁ ⊕ V₂ → ℝ :=
  y - unperturbedKerProj H₁ H₂ y

private lemma unperturbedKerBasis₁_dot_self (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁) :
    dotProduct (unperturbedKerBasis₁ (V₂ := V₂) H₁) (unperturbedKerBasis₁ H₁) = 1 := by
  rw [dotProduct, Fintype.sum_sum_type]
  simpa [unperturbedKerBasis₁, dotProduct] using sqrtDegUnitVec_dot_self H₁ hconn₁ h2₁

private lemma unperturbedKerBasis₂_dot_self (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    dotProduct (unperturbedKerBasis₂ (V₁ := V₁) H₂) (unperturbedKerBasis₂ H₂) = 1 := by
  rw [dotProduct, Fintype.sum_sum_type]
  simpa [unperturbedKerBasis₂, dotProduct] using sqrtDegUnitVec_dot_self H₂ hconn₂ h2₂

private lemma unperturbedKerBasis₁_dot_basis₂ :
    dotProduct (unperturbedKerBasis₁ H₁) (unperturbedKerBasis₂ H₂) = 0 := by
  rw [dotProduct, Fintype.sum_sum_type]; simp [unperturbedKerBasis₁, unperturbedKerBasis₂]

private lemma unperturbedKerOrthProj_dot_basis
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) (y : V₁ ⊕ V₂ → ℝ) :
    dotProduct (unperturbedKerBasis₁ H₁) (unperturbedKerOrthProj H₁ H₂ y) = 0 ∧
    dotProduct (unperturbedKerBasis₂ H₂) (unperturbedKerOrthProj H₁ H₂ y) = 0 := by
  have h21 : dotProduct (unperturbedKerBasis₂ H₂) (unperturbedKerBasis₁ H₁) = 0 := by
    rw [dotProduct_comm]; exact unperturbedKerBasis₁_dot_basis₂ H₁ H₂
  constructor <;> simp only [unperturbedKerOrthProj, unperturbedKerProj, dotProduct_sub,
    dotProduct_add, dotProduct_smul, smul_eq_mul, unperturbedKerBasis₁_dot_self H₁ hconn₁ h2₁,
    unperturbedKerBasis₂_dot_self H₂ hconn₂ h2₂, unperturbedKerBasis₁_dot_basis₂ H₁ H₂, h21,
    mul_one, mul_zero, add_zero, zero_add, sub_self]

private lemma exists_three_vec_orth_ker (b₀ b₁ b₂ : V₁ ⊕ V₂ → ℝ) :
    ∃ c : Fin 3 → ℝ, c ≠ 0 ∧
      dotProduct (unperturbedKerBasis₁ H₁) (c 0 • b₀ + c 1 • b₁ + c 2 • b₂) = 0 ∧
      dotProduct (unperturbedKerBasis₂ H₂) (c 0 • b₀ + c 1 • b₁ + c 2 • b₂) = 0 := by
  let Φ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun c i ↦
        if i = 0 then dotProduct (unperturbedKerBasis₁ H₁) (c 0 • b₀ + c 1 • b₁ + c 2 • b₂)
        else dotProduct (unperturbedKerBasis₂ H₂) (c 0 • b₀ + c 1 • b₁ + c 2 • b₂)
      map_add' := fun c d ↦ by
        ext i; dsimp only [Pi.add_apply]
        have hvec : (c 0 + d 0) • b₀ + (c 1 + d 1) • b₁ + (c 2 + d 2) • b₂ =
            (c 0 • b₀ + c 1 • b₁ + c 2 • b₂) + (d 0 • b₀ + d 1 • b₁ + d 2 • b₂) := by
          ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        split_ifs <;> rw [hvec, dotProduct_add]
      map_smul' := fun r c ↦ by
        ext i; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        have hvec : (r * c 0) • b₀ + (r * c 1) • b₁ + (r * c 2) • b₂ =
            r • (c 0 • b₀ + c 1 • b₁ + c 2 • b₂) := by
          ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        split_ifs <;> rw [hvec, dotProduct_smul, smul_eq_mul] }
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Φ) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    have hdom : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    have hcod : Module.finrank ℝ (LinearMap.range Φ) ≤ 2 := by
      simpa using Submodule.finrank_le (LinearMap.range Φ)
    omega
  have hne : LinearMap.ker Φ ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hker_pos; omega
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨c, hc_ne, by simpa [Φ] using congrFun (LinearMap.mem_ker.mp hc_mem) 0,
    by simpa [Φ] using congrFun (LinearMap.mem_ker.mp hc_mem) 1⟩

end UnperturbedKerDefs

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]

private lemma one_sub_bridgeSymWalkMatrix_zero_mulVec_proj (ξ₁ : V₁) (ξ₂ : V₂)
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) (y : V₁ ⊕ V₂ → ℝ) :
    (1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ unperturbedKerProj H₁ H₂ y = 0 := by
  have hW1 : bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0 *ᵥ unperturbedKerBasis₁ H₁ =
      unperturbedKerBasis₁ H₁ := by
    have he1 := (hconn₁.symNormAdjMatrix_mulVec_one_iff h2₁ (sqrtDegUnitVec H₁)).mpr
      ⟨(Real.sqrt (Fintype.card H₁.Dart))⁻¹, fun u ↦ by simp [div_eq_inv_mul]⟩
    rw [bridgeSymWalkMatrix_zero]; ext (u | w)
    · simpa [Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type, unperturbedKerBasis₁] using
        congrFun he1 u
    · simp [Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type, unperturbedKerBasis₁]
  have hW2 : bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0 *ᵥ unperturbedKerBasis₂ H₂ =
      unperturbedKerBasis₂ H₂ := by
    have he2 := (hconn₂.symNormAdjMatrix_mulVec_one_iff h2₂ (sqrtDegUnitVec H₂)).mpr
      ⟨(Real.sqrt (Fintype.card H₂.Dart))⁻¹, fun w ↦ by simp [div_eq_inv_mul]⟩
    rw [bridgeSymWalkMatrix_zero]; ext (u | w)
    · simp [Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type, unperturbedKerBasis₂]
    · simpa [Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type, unperturbedKerBasis₂] using
        congrFun he2 w
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, unperturbedKerProj, Matrix.mulVec_add,
    Matrix.mulVec_smul, Matrix.mulVec_smul, hW1, hW2, sub_self]

/-- Uniform spectral gap `γ > 0` for `I - W_sym(0)` on the orthogonal complement `Ran(Q₀)` of
`ker (I - W_sym(0))`. -/
theorem exists_bridgeSymWalkMatrix_zero_gap (ξ₁ : V₁) (ξ₂ : V₂)
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    ∃ γ > 0, ∀ y : V₁ ⊕ V₂ → ℝ,
      let q := unperturbedKerOrthProj H₁ H₂ y
      γ * dotProduct q q ≤
        dotProduct q ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ q) ∧
      γ ^ 2 * dotProduct q q ≤
        dotProduct ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ q)
          ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ q) := by
  obtain ⟨γ₁, hγ₁, hgap₁⟩ := exists_symNormAdjMatrix_gap H₁ hconn₁ h2₁
  obtain ⟨γ₂, hγ₂, hgap₂⟩ := exists_symNormAdjMatrix_gap H₂ hconn₂ h2₂
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun y ↦ ?_⟩; intro q
  let q₁ : V₁ → ℝ := fun u ↦ q (.inl u); let q₂ : V₂ → ℝ := fun w ↦ q (.inr w)
  obtain ⟨ho1, ho2⟩ := unperturbedKerOrthProj_dot_basis H₁ H₂ hconn₁ h2₁ hconn₂ h2₂ y
  have hq₁ : dotProduct (sqrtDegUnitVec H₁) q₁ = 0 := by
    rw [dotProduct, Fintype.sum_sum_type] at ho1
    simpa [unperturbedKerBasis₁, dotProduct, q₁] using ho1
  have hq₂ : dotProduct (sqrtDegUnitVec H₂) q₂ = 0 := by
    rw [dotProduct, Fintype.sum_sum_type] at ho2
    simpa [unperturbedKerBasis₂, dotProduct, q₂] using ho2
  have hLq_inl (u : V₁) : ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ q) (.inl u) =
      ((1 - H₁.symNormAdjMatrix) *ᵥ q₁) u := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      bridgeSymWalkMatrix_zero]; simp [Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type, q₁]
  have hLq_inr (w : V₂) : ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ q) (.inr w) =
      ((1 - H₂.symNormAdjMatrix) *ᵥ q₂) w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      bridgeSymWalkMatrix_zero]; simp [Matrix.mulVec_apply, dotProduct, Fintype.sum_sum_type, q₂]
  have hqq : dotProduct q q = dotProduct q₁ q₁ + dotProduct q₂ q₂ := by
    rw [dotProduct, Fintype.sum_sum_type]; rfl
  have hquad : dotProduct q ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ q) =
      dotProduct q₁ ((1 - H₁.symNormAdjMatrix) *ᵥ q₁) +
        dotProduct q₂ ((1 - H₂.symNormAdjMatrix) *ᵥ q₂) := by
    rw [dotProduct, Fintype.sum_sum_type]; simp only [hLq_inl, hLq_inr]; rfl
  have hnorm : dotProduct ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ q)
        ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ q) =
      dotProduct ((1 - H₁.symNormAdjMatrix) *ᵥ q₁) ((1 - H₁.symNormAdjMatrix) *ᵥ q₁) +
        dotProduct ((1 - H₂.symNormAdjMatrix) *ᵥ q₂) ((1 - H₂.symNormAdjMatrix) *ᵥ q₂) := by
    rw [dotProduct, Fintype.sum_sum_type]; simp only [hLq_inl, hLq_inr]; rfl
  obtain ⟨h1a, h1b⟩ := hgap₁ q₁ hq₁; obtain ⟨h2a, h2b⟩ := hgap₂ q₂ hq₂
  have hnn1 : 0 ≤ dotProduct q₁ q₁ := Finset.sum_nonneg fun u _ ↦ mul_self_nonneg (q₁ u)
  have hnn2 : 0 ≤ dotProduct q₂ q₂ := Finset.sum_nonneg fun w _ ↦ mul_self_nonneg (q₂ w)
  have hmin_pos : 0 < min γ₁ γ₂ := lt_min hγ₁ hγ₂
  have hmin1 := min_le_left γ₁ γ₂; have hmin2 := min_le_right γ₁ γ₂
  have hsq1 : min γ₁ γ₂ ^ 2 ≤ γ₁ ^ 2 := by nlinarith
  have hsq2 : min γ₁ γ₂ ^ 2 ≤ γ₂ ^ 2 := by nlinarith
  rw [hqq, hquad, hnorm]; exact ⟨by nlinarith, by nlinarith⟩

end UnperturbedGap

/-! ### 3. Unperturbed Difference Mode and Perturbed Eigenpair Theorem -/

section UnperturbedDiffMode

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]

/-- `L²(m₀)`-normalized unperturbed second mode
`f₀ = (-√(|A₂| / (|A₁|(|A₁| + |A₂|))) 1_{V₁}, √(|A₁| / (|A₂|(|A₁| + |A₂|))) 1_{V₂})`. -/
noncomputable def unperturbedDiffMode : V₁ ⊕ V₂ → ℝ :=
  Sum.elim
    (fun _ ↦ -Real.sqrt ((Fintype.card H₂.Dart : ℝ) /
      ((Fintype.card H₁.Dart : ℝ) *
        ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))))
    (fun _ ↦ Real.sqrt ((Fintype.card H₁.Dart : ℝ) /
      ((Fintype.card H₂.Dart : ℝ) *
        ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))))

@[simp, grind =]
theorem unperturbedDiffMode_inl (u : V₁) :
    unperturbedDiffMode H₁ H₂ (.inl u) =
      -Real.sqrt ((Fintype.card H₂.Dart : ℝ) /
        ((Fintype.card H₁.Dart : ℝ) *
          ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))) := rfl

@[simp, grind =]
theorem unperturbedDiffMode_inr (w : V₂) :
    unperturbedDiffMode H₁ H₂ (.inr w) =
      Real.sqrt ((Fintype.card H₁.Dart : ℝ) /
        ((Fintype.card H₂.Dart : ℝ) *
          ((Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)))) := rfl

private lemma unperturbedDiffMode_diff_sq
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) (u : V₁) (w : V₂) :
    (unperturbedDiffMode H₁ H₂ (.inl u) - unperturbedDiffMode H₁ H₂ (.inr w)) ^ 2 =
      1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ) := by
  set a : ℝ := (Fintype.card H₁.Dart : ℝ); set b : ℝ := (Fintype.card H₂.Dart : ℝ)
  have ha : 0 < a := by linarith [two_le_card_dart H₁ hconn₁ h2₁]
  have hb : 0 < b := by linarith [two_le_card_dart H₂ hconn₂ h2₂]
  have hab : 0 < a + b := by linarith
  simp only [unperturbedDiffMode_inl, unperturbedDiffMode_inr]
  have hcross : Real.sqrt (b / (a * (a + b))) * Real.sqrt (a / (b * (a + b))) = 1 / (a + b) := by
    rw [← Real.sqrt_mul (by positivity),
      show b / (a * (a + b)) * (a / (b * (a + b))) = (1 / (a + b)) ^ 2 by
        field_simp [ha.ne', hb.ne', hab.ne'], Real.sqrt_sq (by positivity)]
  calc (-Real.sqrt (b / (a * (a + b))) - Real.sqrt (a / (b * (a + b)))) ^ 2
      = Real.sqrt (b / (a * (a + b))) ^ 2 + Real.sqrt (a / (b * (a + b))) ^ 2 +
          2 * (Real.sqrt (b / (a * (a + b))) * Real.sqrt (a / (b * (a + b)))) := by ring
    _ = b / (a * (a + b)) + a / (b * (a + b)) + 2 * (1 / (a + b)) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hcross]
    _ = 1 / a + 1 / b := by field_simp [ha.ne', hb.ne', hab.ne']; ring

end UnperturbedDiffMode

section PerturbedEigenpair

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (H₁ : SimpleGraph V₁) (H₂ : SimpleGraph V₂) [DecidableRel H₁.Adj] [DecidableRel H₂.Adj]
  (ξ₁ : V₁) (ξ₂ : V₂)

private lemma bridgeSymWalkMatrix_quadForm_sub_eq {ε : ℝ} (hε : 0 ≤ ε) (z : V₁ ⊕ V₂ → ℝ) :
    let y : V₁ ⊕ V₂ → ℝ := fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * z x
    dotProduct y ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε) *ᵥ y) =
      (1 / 2 : ℝ) * ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
        bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a * (z a.fst - z a.snd) ^ 2 := by
  intro y
  have hsub := (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedSymWalkMatrix_quadForm_sub
    (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) (bridgeWeight_symm H₁ H₂ ξ₁ ξ₂ ε)
    (bridgeWeight_nonneg H₁ H₂ ξ₁ ξ₂ hε) z
  dsimp only at hsub; simp_rw [← bridgeMeasure_def] at hsub
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  simpa [dotProduct, sq, bridgeSymWalkMatrix_def, y] using hsub

private lemma bridgeSymWalkMatrix_quadForm_add_eq {ε : ℝ} (hε : 0 ≤ ε) (z : V₁ ⊕ V₂ → ℝ) :
    let y : V₁ ⊕ V₂ → ℝ := fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * z x
    dotProduct y ((1 + bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε) *ᵥ y) =
      (1 / 2 : ℝ) * ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
        bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a * (z a.fst + z a.snd) ^ 2 := by
  intro y
  have hadd := (bridgeGraph H₁ H₂ ξ₁ ξ₂).weightedSymWalkMatrix_quadForm_add
    (bridgeWeight H₁ H₂ ξ₁ ξ₂ ε) (bridgeWeight_symm H₁ H₂ ξ₁ ξ₂ ε)
    (bridgeWeight_nonneg H₁ H₂ ξ₁ ξ₂ hε) z
  dsimp only at hadd; simp_rw [← bridgeMeasure_def] at hadd
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  simpa [dotProduct, sq, bridgeSymWalkMatrix_def, y] using hadd

private lemma bridgeSymWalkMatrix_eigval_mem_Icc
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε μ : ℝ} (hε : 0 < ε) {v : V₁ ⊕ V₂ → ℝ} (hv : v ≠ 0)
    (heig : bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ v = μ • v) :
    -1 ≤ μ ∧ μ ≤ 1 := by
  let z : V₁ ⊕ V₂ → ℝ := fun x ↦ v x / Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)
  have hy_eq : (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * z x) = v := funext fun x ↦ by
    have hm := one_le_bridgeMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le x
    exact mul_div_cancel₀ (v x) (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsub := bridgeSymWalkMatrix_quadForm_sub_eq H₁ H₂ ξ₁ ξ₂ hε.le z
  have hadd := bridgeSymWalkMatrix_quadForm_add_eq H₁ H₂ ξ₁ ξ₂ hε.le z
  dsimp only at hsub hadd
  rw [hy_eq, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, heig, dotProduct_smul,
    smul_eq_mul] at hsub
  rw [hy_eq, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, heig, dotProduct_smul,
    smul_eq_mul] at hadd
  have hv_pos : 0 < dotProduct v v := by
    have ⟨x₀, hx₀⟩ : ∃ x₀, v x₀ ≠ 0 := by by_contra h; push Not at h; exact hv (funext h)
    exact Finset.sum_pos' (fun x _ ↦ mul_self_nonneg (v x))
      ⟨x₀, Finset.mem_univ x₀, mul_self_pos.mpr hx₀⟩
  have hnn (s : ℝ) : 0 ≤ (1 / 2 : ℝ) * ∑ a : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Dart,
      bridgeWeight H₁ H₂ ξ₁ ξ₂ ε a * (z a.fst + s * z a.snd) ^ 2 :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun a _ ↦
      mul_nonneg (bridgeWeight_nonneg H₁ H₂ ξ₁ ξ₂ hε.le a) (sq_nonneg _))
  have hr1 := hnn (-1); have hr2 := hnn 1
  simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at hr1 hr2
  exact ⟨by nlinarith, by nlinarith⟩

private lemma bridgeSymWalkMatrix_mulVec_one_iff
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 < ε) (v : V₁ ⊕ V₂ → ℝ) :
    bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ v = v ↔
      ∃ c : ℝ, ∀ x, v x = c * Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) := by
  constructor
  · intro heig
    let z : V₁ ⊕ V₂ → ℝ := fun x ↦ v x / Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)
    have hy_eq : (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * z x) = v := funext fun x ↦ by
      have hm := one_le_bridgeMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le x
      exact mul_div_cancel₀ (v x) (Real.sqrt_pos.mpr (by linarith)).ne'
    have hsub := bridgeSymWalkMatrix_quadForm_sub_eq H₁ H₂ ξ₁ ξ₂ hε.le z
    dsimp only at hsub
    rw [hy_eq, Matrix.sub_mulVec, Matrix.one_mulVec, heig, sub_self, dotProduct_zero] at hsub
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      mul_nonneg (bridgeWeight_nonneg H₁ H₂ ξ₁ ξ₂ hε.le a) (sq_nonneg _)).mp (by linarith)
    have hadj : ∀ {a b : V₁ ⊕ V₂}, (bridgeGraph H₁ H₂ ξ₁ ξ₂).Adj a b → z a = z b :=
      fun hab ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp
        (hall ⟨(_, _), hab⟩ (Finset.mem_univ _))).resolve_left
          (bridgeWeight_pos H₁ H₂ ξ₁ ξ₂ hε ⟨(_, _), hab⟩).ne'))
    have hwalk : ∀ {a b : V₁ ⊕ V₂} (p : (bridgeGraph H₁ H₂ ξ₁ ξ₂).Walk a b), z a = z b := by
      intro a b p; induction p with | nil => rfl | cons h _ ih => exact (hadj h).trans ih
    refine ⟨z (.inl ξ₁), fun x ↦ ?_⟩
    obtain ⟨p⟩ := bridgeGraph_connected H₁ H₂ ξ₁ ξ₂ hconn₁ hconn₂ (.inl ξ₁) x
    rw [← congrFun hy_eq x, ← hwalk p, mul_comm]
  · rintro ⟨c, hc⟩
    have h1 : bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ (fun _ ↦ c) = (1 : ℝ) • (fun _ ↦ c) := by
      rw [show (fun _ : V₁ ⊕ V₂ ↦ c) = c • (fun _ ↦ 1) by ext; simp, Matrix.mulVec_smul,
        bridgeWalkMatrix_mulVec_one H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le, one_smul]
    simpa [show v = fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * c from
      funext fun x ↦ by rw [hc x, mul_comm]] using
      bridgeSymWalkMatrix_mulVec_sqrtMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε h1

private lemma bridgeSymWalkMatrix_quadForm_diffMode
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 ≤ ε) (c : ℝ) :
    let z : V₁ ⊕ V₂ → ℝ := fun x ↦ unperturbedDiffMode H₁ H₂ x - c
    let y : V₁ ⊕ V₂ → ℝ := fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * z x
    dotProduct y ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε) *ᵥ y) =
      (1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ)) * ε := by
  intro z y; let e := bridgeDartEquiv H₁ H₂ ξ₁ ξ₂; let w := bridgeWeight H₁ H₂ ξ₁ ξ₂ ε
  rw [bridgeSymWalkMatrix_quadForm_sub_eq H₁ H₂ ξ₁ ξ₂ hε z,
    Fintype.sum_equiv e _ (fun d ↦ w (e.symm d) * (z (e.symm d).fst - z (e.symm d).snd) ^ 2)
      (fun _ ↦ by simp only [e.symm_apply_apply]; rfl),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
  have h1 : (∑ d₁ : H₁.Dart, w (e.symm (.inl d₁)) *
      (z (e.symm (.inl d₁)).fst - z (e.symm (.inl d₁)).snd) ^ 2) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [e, z]
  have h2 : (∑ d₂ : H₂.Dart, w (e.symm (.inr (.inl d₂))) *
      (z (e.symm (.inr (.inl d₂))).fst - z (e.symm (.inr (.inl d₂))).snd) ^ 2) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by simp [e, z]
  rw [h1, h2, zero_add, zero_add]
  simp only [w, e, bridgeWeight_symm_inr_inr, bridgeDartEquiv_symm_inr_inr_fst,
    bridgeDartEquiv_symm_inr_inr_snd, ↓reduceIte, Bool.false_eq_true, z]
  linear_combination ε * unperturbedDiffMode_diff_sq H₁ H₂ hconn₁ h2₁ hconn₂ h2₂ ξ₁ ξ₂

private lemma sum_bridgeMeasure_mul (ε : ℝ) (h : V₁ ⊕ V₂ → ℝ) :
    ∑ x : V₁ ⊕ V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * h x =
      (∑ x : V₁ ⊕ V₂, bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 x * h x) +
        ε * (h (.inl ξ₁) + h (.inr ξ₂)) := by
  have hstep (x : V₁ ⊕ V₂) :
      bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * h x = bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 x * h x +
        ((if x = .inl ξ₁ then ε * h x else 0) + (if x = .inr ξ₂ then ε * h x else 0)) := by
    rcases x with u | w
    · simp only [bridgeMeasure_inl, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero]
      split_ifs <;> ring
    · simp only [bridgeMeasure_inr, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, zero_add]
      split_ifs <;> ring
  simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]; ring

private lemma unperturbed_u0_g0_basis
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    let A : ℝ := (Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)
    let u₀ : V₁ ⊕ V₂ → ℝ := fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 x) / Real.sqrt A
    let g₀ : V₁ ⊕ V₂ → ℝ := fun x ↦
      Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 x) * unperturbedDiffMode H₁ H₂ x
    dotProduct u₀ u₀ = 1 ∧ dotProduct g₀ g₀ = 1 ∧ dotProduct u₀ g₀ = 0 ∧
    (∀ y, unperturbedKerProj H₁ H₂ y = (dotProduct u₀ y) • u₀ + (dotProduct g₀ y) • g₀) := by
  intro A u₀ g₀
  set a : ℝ := (Fintype.card H₁.Dart : ℝ); set b : ℝ := (Fintype.card H₂.Dart : ℝ)
  have ha : 0 < a := by linarith [two_le_card_dart H₁ hconn₁ h2₁]
  have hb : 0 < b := by linarith [two_le_card_dart H₂ hconn₂ h2₂]
  have hA : 0 < A := by dsimp [A]; linarith
  set c : ℝ := Real.sqrt (a / A); set s : ℝ := Real.sqrt (b / A)
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← add_div, div_self hA.ne']
  have hmu (u : V₁) : bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 (.inl u) = (H₁.degree u : ℝ) := by
    rw [bridgeMeasure_inl]; split_ifs <;> ring
  have hmw (w : V₂) : bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 (.inr w) = (H₂.degree w : ℝ) := by
    rw [bridgeMeasure_inr]; split_ifs <;> ring
  let E₁ := unperturbedKerBasis₁ (V₂ := V₂) H₁; let E₂ := unperturbedKerBasis₂ (V₁ := V₁) H₂
  have hu₀ : u₀ = c • E₁ + s • E₂ := by
    ext (u | w)
    · simp only [u₀, hmu, Pi.add_apply, Pi.smul_apply, smul_eq_mul, E₁, E₂, unperturbedKerBasis₁,
        unperturbedKerBasis₂, Sum.elim_inl, Pi.zero_apply, mul_zero, add_zero,
        sqrtDegUnitVec_apply, c, Real.sqrt_div ha.le]
      change Real.sqrt (H₁.degree u) / Real.sqrt A =
        Real.sqrt a / Real.sqrt A * (Real.sqrt (H₁.degree u) / Real.sqrt a)
      field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hA).ne']
    · simp only [u₀, hmw, Pi.add_apply, Pi.smul_apply, smul_eq_mul, E₁, E₂, unperturbedKerBasis₁,
        unperturbedKerBasis₂, Sum.elim_inr, Pi.zero_apply, mul_zero, zero_add,
        sqrtDegUnitVec_apply, s, Real.sqrt_div hb.le]
      change Real.sqrt (H₂.degree w) / Real.sqrt A =
        Real.sqrt b / Real.sqrt A * (Real.sqrt (H₂.degree w) / Real.sqrt b)
      field_simp [(Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr hA).ne']
  have hg₀ : g₀ = (-s) • E₁ + c • E₂ := by
    ext (u | w)
    · simp only [g₀, hmu, unperturbedDiffMode_inl, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        E₁, E₂, unperturbedKerBasis₁, unperturbedKerBasis₂, Sum.elim_inl, Pi.zero_apply, mul_zero,
        add_zero, sqrtDegUnitVec_apply, s]
      change Real.sqrt (H₁.degree u) * -Real.sqrt (b / (a * A)) =
        -(Real.sqrt (b / A)) * (Real.sqrt (H₁.degree u) / Real.sqrt a)
      rw [Real.sqrt_div hb.le, Real.sqrt_div hb.le, Real.sqrt_mul ha.le A]
      field_simp [(Real.sqrt_pos.mpr ha).ne', (Real.sqrt_pos.mpr hA).ne']
    · simp only [g₀, hmw, unperturbedDiffMode_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        E₁, E₂, unperturbedKerBasis₁, unperturbedKerBasis₂, Sum.elim_inr, Pi.zero_apply, mul_zero,
        zero_add, sqrtDegUnitVec_apply, c]
      change Real.sqrt (H₂.degree w) * Real.sqrt (a / (b * A)) =
        Real.sqrt (a / A) * (Real.sqrt (H₂.degree w) / Real.sqrt b)
      rw [Real.sqrt_div ha.le, Real.sqrt_div ha.le, Real.sqrt_mul hb.le A]
      field_simp [(Real.sqrt_pos.mpr hb).ne', (Real.sqrt_pos.mpr hA).ne']
  have he11 : dotProduct E₁ E₁ = 1 := unperturbedKerBasis₁_dot_self (V₂ := V₂) H₁ hconn₁ h2₁
  have he22 : dotProduct E₂ E₂ = 1 := unperturbedKerBasis₂_dot_self (V₁ := V₁) H₂ hconn₂ h2₂
  have he12 : dotProduct E₁ E₂ = 0 := unperturbedKerBasis₁_dot_basis₂ H₁ H₂
  have he21 : dotProduct E₂ E₁ = 0 := by rw [dotProduct_comm]; exact he12
  refine ⟨?_, ?_, ?_, fun y ↦ ?_⟩
  · rw [hu₀]; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, he11, he22, he12, he21]; linear_combination hcs
  · rw [hg₀]; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, he11, he22, he12, he21]; linear_combination hcs
  · rw [hu₀, hg₀]; simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, he11, he22, he12, he21]; ring
  · rw [hu₀, hg₀]; simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, unperturbedKerProj]
    ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (dotProduct E₁ y * E₁ x + dotProduct E₂ y * E₂ x) * (-hcs)

private lemma test_vec_normSq_ge_one
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) {ε : ℝ} (hε : 0 < ε) :
    let S_m := (Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) + 2 * ε
    let c_ε := (∑ x, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * unperturbedDiffMode H₁ H₂ x) / S_m
    let y : V₁ ⊕ V₂ → ℝ := fun x ↦
      Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * (unperturbedDiffMode H₁ H₂ x - c_ε)
    dotProduct (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) y = 0 ∧ 1 ≤ dotProduct y y := by
  intro S_m c_ε y
  let m := bridgeMeasure H₁ H₂ ξ₁ ξ₂; let f₀ := unperturbedDiffMode H₁ H₂
  let A : ℝ := (Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)
  have hA_pos : 0 < A := by
    dsimp [A]; linarith [two_le_card_dart H₁ hconn₁ h2₁, two_le_card_dart H₂ hconn₂ h2₂]
  have hSm_pos : 0 < S_m := by dsimp [S_m]; linarith
  have hsum_m : (∑ x : V₁ ⊕ V₂, m ε x) = S_m := sum_bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε
  have hm_nn (x : V₁ ⊕ V₂) : 0 ≤ m ε x :=
    le_trans zero_le_one (one_le_bridgeMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le x)
  have hm0_nn (x : V₁ ⊕ V₂) : 0 ≤ m 0 x :=
    le_trans zero_le_one (one_le_bridgeMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ le_rfl x)
  constructor
  · have hterm (x : V₁ ⊕ V₂) : Real.sqrt (m ε x) * y x = m ε x * f₀ x - c_ε * m ε x := by
      calc Real.sqrt (m ε x) * y x
          = (Real.sqrt (m ε x) * Real.sqrt (m ε x)) * (f₀ x - c_ε) := by dsimp [y, m, f₀]; ring
        _ = _ := by rw [Real.mul_self_sqrt (hm_nn x)]; ring
    change ∑ x, Real.sqrt (m ε x) * y x = 0
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_m]
    dsimp only [c_ε, m, f₀]; rw [div_mul_cancel₀ _ hSm_pos.ne', sub_self]
  · obtain ⟨_, hg0_g0, hu0_g0, _⟩ := unperturbed_u0_g0_basis H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
    have hsq0 : ∑ x, m 0 x * f₀ x ^ 2 = 1 := by
      rw [← hg0_g0, dotProduct]
      exact Finset.sum_congr rfl fun x _ ↦ by nlinarith [Real.sq_sqrt (hm0_nn x)]
    have hlin0 : ∑ x, m 0 x * f₀ x = 0 := by
      have hdiv : (∑ x, m 0 x * f₀ x) / Real.sqrt A =
          dotProduct (fun x ↦ Real.sqrt (m 0 x) / Real.sqrt A)
            (fun x ↦ Real.sqrt (m 0 x) * f₀ x) := by
        rw [Finset.sum_div, dotProduct]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        calc m 0 x * f₀ x / Real.sqrt A
            = (Real.sqrt (m 0 x) * Real.sqrt (m 0 x)) * f₀ x / Real.sqrt A := by
                rw [Real.mul_self_sqrt (hm0_nn x)]
          _ = _ := by ring
      exact (div_eq_zero_iff.mp (hdiv.trans hu0_g0)).resolve_right (Real.sqrt_pos.mpr hA_pos).ne'
    let fa := f₀ (.inl ξ₁); let fb := f₀ (.inr ξ₂)
    have hsum_sq : ∑ x, m ε x * f₀ x ^ 2 = 1 + ε * (fa ^ 2 + fb ^ 2) := by
      have h := sum_bridgeMeasure_mul H₁ H₂ ξ₁ ξ₂ ε (fun x ↦ f₀ x ^ 2)
      change ∑ x, m ε x * f₀ x ^ 2 = (∑ x, m 0 x * f₀ x ^ 2) + _ at h; rw [hsq0] at h; exact h
    have hsum_lin : ∑ x, m ε x * f₀ x = ε * (fa + fb) := by
      have h := sum_bridgeMeasure_mul H₁ H₂ ξ₁ ξ₂ ε f₀
      change ∑ x, m ε x * f₀ x = (∑ x, m 0 x * f₀ x) + _ at h
      rw [hlin0, zero_add] at h; exact h
    have hyy : dotProduct y y = (1 + ε * (fa ^ 2 + fb ^ 2)) - (ε * (fa + fb)) ^ 2 / S_m := by
      have hterm (x : V₁ ⊕ V₂) :
          y x * y x = m ε x * f₀ x ^ 2 - 2 * c_ε * (m ε x * f₀ x) + c_ε ^ 2 * m ε x := by
        calc y x * y x = (Real.sqrt (m ε x) * Real.sqrt (m ε x)) * (f₀ x - c_ε) ^ 2 := by
              dsimp [y, m, f₀]; ring
          _ = m ε x * (f₀ x - c_ε) ^ 2 := by rw [Real.mul_self_sqrt (hm_nn x)]
          _ = _ := by ring
      rw [dotProduct]; simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum_sq, hsum_lin, hsum_m]
      have hc : c_ε = ε * (fa + fb) / S_m := by dsimp only [c_ε]; rw [← hsum_lin]
      rw [hc]; field_simp [hSm_pos.ne']; ring
    rw [hyy]
    have h2e : 2 * ε ≤ S_m := by dsimp [S_m]; linarith
    have h1 : (ε * (fa + fb)) ^ 2 ≤ (2 * ε) * (ε * (fa ^ 2 + fb ^ 2)) := by
      nlinarith [sq_nonneg (ε * (fa - fb))]
    have h2 := mul_le_mul_of_nonneg_right h2e (by positivity : 0 ≤ ε * (fa ^ 2 + fb ^ 2))
    have hdiv : (ε * (fa + fb)) ^ 2 / S_m ≤ ε * (fa ^ 2 + fb ^ 2) :=
      (div_le_iff₀ hSm_pos).mpr (by linarith [h1.trans h2])
    linarith

private lemma bridgeSymWalkMatrix_third_eigval_le
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {γ ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ y : V₁ ⊕ V₂ → ℝ,
      let q := unperturbedKerOrthProj H₁ H₂ y
      γ * dotProduct q q ≤
        dotProduct q ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ q))
    (hε_small : (Fintype.card (V₁ ⊕ V₂) : ℝ) * ε < γ / 2)
    (b : OrthonormalBasis (Fin (Fintype.card (V₁ ⊕ V₂))) ℝ (EuclideanSpace ℝ (V₁ ⊕ V₂)))
    (lam_fn : Fin (Fintype.card (V₁ ⊕ V₂)) → ℝ)
    (hant : Antitone lam_fn)
    (hL_eig : ∀ k, (1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε) *ᵥ ⇑(b k) = (1 - lam_fn k) • ⇑(b k))
    (hN4 : 4 ≤ Fintype.card (V₁ ⊕ V₂)) :
    lam_fn ⟨2, by omega⟩ ≤ 1 - γ / 2 := by
  let N := Fintype.card (V₁ ⊕ V₂); let W := bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂
  let k0 : Fin N := ⟨0, by omega⟩; let k1 : Fin N := ⟨1, by omega⟩; let k2 : Fin N := ⟨2, by omega⟩
  have h01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
  have h02 : k0 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k2] at this
  have h12 : k1 ≠ k2 := fun h ↦ by have := congrArg Fin.val h; simp [k1, k2] at this
  obtain ⟨c, hc_ne, hc1, hc2⟩ := exists_three_vec_orth_ker H₁ H₂ ⇑(b k0) ⇑(b k1) ⇑(b k2)
  let y : V₁ ⊕ V₂ → ℝ := c 0 • ⇑(b k0) + c 1 • ⇑(b k1) + c 2 • ⇑(b k2)
  have hq_eq : unperturbedKerOrthProj H₁ H₂ y = y := by
    simp [unperturbedKerOrthProj, unperturbedKerProj, y, hc1, hc2]
  let d : Fin N → ℝ := fun k ↦
    if k = k0 then c 0 else if k = k1 then c 1 else if k = k2 then c 2 else 0
  have hy_sum : y = ∑ k : Fin N, d k • ⇑(b k) := by
    rw [← Finset.sum_subset (s₁ := {k0, k1, k2}) (Finset.subset_univ _)]
    · rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
        Finset.sum_singleton, ← add_assoc]; simp [d, h01.symm, h02.symm, h12.symm, y]
    · intro k _ hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [d, hk.1, hk.2.1, hk.2.2]
  obtain ⟨hyy, hquad, _⟩ := spectral_expand_mulVec b (fun k ↦ 1 - lam_fn k) hL_eig d
  rw [← hy_sum] at hyy hquad
  have hyy_pos : 0 < dotProduct y y := by
    have ⟨i, hi⟩ : ∃ i : Fin 3, c i ≠ 0 := by by_contra h; push Not at h; exact hc_ne (funext h)
    rw [hyy]; fin_cases i
    · exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨k0, Finset.mem_univ _, by simpa [d] using sq_pos_of_ne_zero hi⟩
    · exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨k1, Finset.mem_univ _, by simpa [d, h01.symm] using sq_pos_of_ne_zero hi⟩
    · exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨k2, Finset.mem_univ _, by simpa [d, h02.symm, h12.symm] using sq_pos_of_ne_zero hi⟩
  have hupper : dotProduct y ((1 - W ε) *ᵥ y) ≤ (1 - lam_fn k2) * dotProduct y y := by
    rw [hquad, hyy, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k = k0 ∨ k = k1 ∨ k = k2
    · have hle2 : k ≤ k2 := by rcases hk with rfl | rfl | rfl <;> simp [Fin.le_def, k0, k1, k2]
      nlinarith [hant hle2, sq_nonneg (d k)]
    · push Not at hk; simp [d, hk.1, hk.2.1, hk.2.2]
  have hlower0 : γ * dotProduct y y ≤ dotProduct y ((1 - W 0) *ᵥ y) := by
    simpa [hq_eq, W] using hgap y
  have hpert := abs_dotProduct_bridgeSymWalkMatrix_sub_zero_le H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁
    hconn₂ h2₂ hε.le y
  have hdecomp : dotProduct y ((1 - W ε) *ᵥ y) =
      dotProduct y ((1 - W 0) *ᵥ y) - dotProduct y ((W ε - W 0) *ᵥ y) := by
    rw [← dotProduct_sub, ← Matrix.sub_mulVec]; congr 2; abel
  have habs_le : dotProduct y ((W ε - W 0) *ᵥ y) ≤ (γ / 2) * dotProduct y y :=
    (le_abs_self _).trans (hpert.trans (by nlinarith))
  nlinarith

private lemma exists_bridgeSymWalkMatrix_second_eigenpair
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {γ ε : ℝ} (hε : 0 < ε)
    (hgap : ∀ y : V₁ ⊕ V₂ → ℝ,
      let q := unperturbedKerOrthProj H₁ H₂ y
      γ * dotProduct q q ≤
        dotProduct q ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ q))
    (hε_small : (Fintype.card (V₁ ⊕ V₂) : ℝ) * ε < γ / 2) :
    ∃ (lam : ℝ) (g : V₁ ⊕ V₂ → ℝ),
      bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ g = lam • g ∧
      dotProduct g g = 1 ∧
      dotProduct (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) g = 0 ∧
      0 ≤ dotProduct (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 x) *
          unperturbedDiffMode H₁ H₂ x) g ∧
      (1 - γ / 2 < lam ∧ lam < 1) ∧
      1 - lam ≤ (1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ)) * ε ∧
      ∀ μ : ℝ, (∃ v : V₁ ⊕ V₂ → ℝ, v ≠ 0 ∧
        bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ v = μ • v) →
        (-1 ≤ μ ∧ μ ≤ 1) ∧ (μ ≠ 1 → μ ≠ lam → μ ≤ 1 - γ / 2) := by
  let N : ℕ := Fintype.card (V₁ ⊕ V₂)
  have hN4 : 4 ≤ N := by simp only [N, Fintype.card_sum]; omega
  let W := bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂
  let hW := isHermitian_bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε
  let e : Fin N ≃ V₁ ⊕ V₂ := Fintype.equivOfCardEq (Fintype.card_fin N)
  let b : OrthonormalBasis (Fin N) ℝ (EuclideanSpace ℝ (V₁ ⊕ V₂)) :=
    hW.eigenvectorBasis.reindex e.symm
  let lam_fn : Fin N → ℝ := hW.eigenvalues₀
  have hb_eig (k : Fin N) : W ε *ᵥ ⇑(b k) = lam_fn k • ⇑(b k) := by
    have h := hW.mulVec_eigenvectorBasis (e k)
    have hbk : ⇑(b k) = ⇑(hW.eigenvectorBasis (e k)) := by simp [b]
    have hev : hW.eigenvalues (e k) = lam_fn k := by
      simp [Matrix.IsHermitian.eigenvalues, e, lam_fn]
    rw [hbk, ← hev]; exact h
  have hL_eig (k : Fin N) : (1 - W ε) *ᵥ ⇑(b k) = (1 - lam_fn k) • ⇑(b k) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hb_eig k]
    ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hlam_bd (k : Fin N) : -1 ≤ lam_fn k ∧ lam_fn k ≤ 1 := by
    refine bridgeSymWalkMatrix_eigval_mem_Icc H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε ?_ (hb_eig k)
    intro h0; have h1 := orthonormalBasis_dotProduct b k k; simp [h0] at h1
  let k0 : Fin N := ⟨0, by omega⟩; let k1 : Fin N := ⟨1, by omega⟩; let k2 : Fin N := ⟨2, by omega⟩
  have h01 : k0 ≠ k1 := fun h ↦ by have := congrArg Fin.val h; simp [k0, k1] at this
  have hlam0 : lam_fn k0 = 1 := by
    let u : V₁ ⊕ V₂ → ℝ := fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)
    have hu_eig : W ε *ᵥ u = u :=
      (bridgeSymWalkMatrix_mulVec_one_iff H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε u).mpr
        ⟨1, fun x ↦ by simp [u]⟩
    let c : Fin N → ℝ := fun k ↦ dotProduct (⇑(b k)) u
    have hu_eq : u = ∑ k : Fin N, c k • ⇑(b k) := orthonormalBasis_sum_dotProduct_smul b u
    obtain ⟨huu, huWu, _⟩ := spectral_expand_mulVec b lam_fn hb_eig c
    rw [← hu_eq] at huu huWu; rw [hu_eig] at huWu
    have hle : dotProduct u u ≤ lam_fn k0 * dotProduct u u := calc
      dotProduct u u = ∑ k, lam_fn k * c k ^ 2 := huWu
      _ ≤ ∑ k, lam_fn k0 * c k ^ 2 := Finset.sum_le_sum fun k _ ↦ by
            nlinarith [hW.eigenvalues₀_antitone (show k0 ≤ k from Nat.zero_le k.val),
              sq_nonneg (c k)]
      _ = lam_fn k0 * dotProduct u u := by rw [huu, Finset.mul_sum]
    have hm := one_le_bridgeMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le (.inl ξ₁)
    have hu_pos : 0 < dotProduct u u := Finset.sum_pos' (fun x _ ↦ mul_self_nonneg (u x))
      ⟨.inl ξ₁, Finset.mem_univ _, mul_self_pos.mpr (Real.sqrt_pos.mpr (by linarith)).ne'⟩
    exact le_antisymm (hlam_bd k0).2 (by nlinarith)
  obtain ⟨c0, hc0⟩ := (bridgeSymWalkMatrix_mulVec_one_iff H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε
    ⇑(b k0)).mp (by simpa [hlam0] using hb_eig k0)
  have hc0_ne : c0 ≠ 0 := by
    rintro rfl; have h00 := orthonormalBasis_dotProduct b k0 k0
    have hzero : (⇑(b k0) : V₁ ⊕ V₂ → ℝ) = 0 := funext fun x ↦ by simpa using hc0 x
    simp [hzero] at h00
  have horth_sqrt {y : V₁ ⊕ V₂ → ℝ} :
      dotProduct (⇑(b k0)) y = 0 ↔
        dotProduct (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) y = 0 := by
    have hrel : (⇑(b k0) : V₁ ⊕ V₂ → ℝ) =
        c0 • (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) := funext hc0
    rw [hrel, smul_dotProduct, smul_eq_mul, mul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left hc0_ne, fun h ↦ Or.inr h⟩
  have hlam1_lt_one : lam_fn k1 < 1 := by
    refine (hlam_bd k1).2.lt_of_ne fun h1 ↦ ?_
    obtain ⟨ck, hck⟩ := (bridgeSymWalkMatrix_mulVec_one_iff H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε
      ⇑(b k1)).mp (by simpa [h1] using hb_eig k1)
    have h0k : dotProduct (⇑(b k0)) (⇑(b k1)) = 0 := by
      simpa [h01] using orthonormalBasis_dotProduct b k0 k1
    have hsq_k : dotProduct (⇑(b k1)) (⇑(b k1)) = 1 := by
      simpa using orthonormalBasis_dotProduct b k1 k1
    have hrel : (⇑(b k1) : V₁ ⊕ V₂ → ℝ) = (ck / c0) • ⇑(b k0) := by
      ext x; rw [hck x, Pi.smul_apply, smul_eq_mul, hc0 x]; field_simp [hc0_ne]
    rw [hrel, dotProduct_smul, smul_eq_mul, orthonormalBasis_dotProduct b k0 k0] at h0k
    simp only [↓reduceIte, mul_one] at h0k
    rw [hrel, h0k, zero_smul, zero_dotProduct] at hsq_k; norm_num at hsq_k
  have hlam1_upper :
      1 - lam_fn k1 ≤ (1 / (Fintype.card H₁.Dart : ℝ) + 1 / (Fintype.card H₂.Dart : ℝ)) * ε := by
    set S_m := (Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ) + 2 * ε
    set c_ε := (∑ x, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * unperturbedDiffMode H₁ H₂ x) / S_m
    let y : V₁ ⊕ V₂ → ℝ := fun x ↦
      Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) * (unperturbedDiffMode H₁ H₂ x - c_ε)
    obtain ⟨hy_orth, hy_ge⟩ := test_vec_normSq_ge_one H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε
    have hy_b0 : dotProduct (⇑(b k0)) y = 0 := horth_sqrt.mpr hy_orth
    let c : Fin N → ℝ := fun k ↦ dotProduct (⇑(b k)) y
    have hy_eq : y = ∑ k : Fin N, c k • ⇑(b k) := orthonormalBasis_sum_dotProduct_smul b y
    obtain ⟨hyy, hquad, _⟩ := spectral_expand_mulVec b (fun k ↦ 1 - lam_fn k) hL_eig c
    rw [← hy_eq] at hyy hquad
    have hquad_ge : (1 - lam_fn k1) * dotProduct y y ≤ dotProduct y ((1 - W ε) *ᵥ y) := by
      rw [hyy, hquad, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      by_cases hk : k = k0
      · subst hk; simp [c, hy_b0]
      · have hk1 : k1 ≤ k := by change 1 ≤ k.val; have : k.val ≠ 0 := fun h ↦ hk (Fin.ext h); omega
        nlinarith [hW.eigenvalues₀_antitone hk1, sq_nonneg (c k)]
    have hq_eq := bridgeSymWalkMatrix_quadForm_diffMode H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le c_ε
    nlinarith [(hlam_bd k1).2]
  have hlam2_le : lam_fn k2 ≤ 1 - γ / 2 :=
    bridgeSymWalkMatrix_third_eigval_le H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε hgap hε_small b
      lam_fn hW.eigenvalues₀_antitone hL_eig hN4
  let g₀ : V₁ ⊕ V₂ → ℝ := fun x ↦
    Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 x) * unperturbedDiffMode H₁ H₂ x
  let sgn : ℝ := if 0 ≤ dotProduct g₀ ⇑(b k1) then 1 else -1
  let g : V₁ ⊕ V₂ → ℝ := sgn • ⇑(b k1)
  have hsgn_sq : sgn * sgn = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hlam1_gt : 1 - γ / 2 < lam_fn k1 := by
    have h1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (two_le_card_dart H₁ hconn₁ h2₁)
    have h2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (two_le_card_dart H₂ hconn₂ h2₂)
    have hN_ge : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    nlinarith
  refine ⟨lam_fn k1, g, ?_, ?_, ?_, ?_, ⟨hlam1_gt, hlam1_lt_one⟩, hlam1_upper, ?_⟩
  · rw [Matrix.mulVec_smul, hb_eig k1, smul_comm]
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      orthonormalBasis_dotProduct b k1 k1]; simp [hsgn_sq]
  · exact horth_sqrt.mp (by rw [dotProduct_smul, smul_eq_mul,
      orthonormalBasis_dotProduct b k0 k1]; simp [h01])
  · rw [dotProduct_smul, smul_eq_mul]; dsimp [sgn]; split_ifs <;> linarith
  · rintro μ ⟨v, hv, hveig⟩
    refine ⟨bridgeSymWalkMatrix_eigval_mem_Icc H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε hv hveig,
      fun hμ1 hμlam ↦ ?_⟩
    have ⟨k, hk_ne⟩ : ∃ k : Fin N, dotProduct (⇑(b k)) v ≠ 0 := by
      by_contra hall; push Not at hall
      have hv0 := orthonormalBasis_sum_dotProduct_smul b v
      simp_rw [hall, zero_smul, Finset.sum_const_zero] at hv0; exact hv hv0
    have hμ_eq : μ = lam_fn k := by
      have h1 : dotProduct (⇑(b k)) (W ε *ᵥ v) = μ * dotProduct (⇑(b k)) v := by
        rw [hveig, dotProduct_smul, smul_eq_mul]
      have h2 : dotProduct (⇑(b k)) (W ε *ᵥ v) = lam_fn k * dotProduct (⇑(b k)) v := by
        rw [dotProduct_mulVec_of_isSymm (isSymm_bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε),
          hb_eig k, smul_dotProduct, smul_eq_mul]
      exact mul_right_cancel₀ hk_ne (h1.symm.trans h2)
    have hk2 : k2 ≤ k := by
      have hne0 : k.val ≠ 0 := fun h0 ↦
        hμ1 (hμ_eq.trans (by rw [show k = k0 from Fin.ext h0, hlam0]))
      have hne1 : k.val ≠ 1 := fun h1 ↦
        hμlam (hμ_eq.trans (by rw [show k = k1 from Fin.ext h1]))
      change 2 ≤ k.val; omega
    exact hμ_eq.le.trans ((hW.eigenvalues₀_antitone hk2).trans hlam2_le)

private lemma abs_dotProduct_u0_le
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {ε : ℝ} (hε : 0 < ε) {g : V₁ ⊕ V₂ → ℝ} (hgg : dotProduct g g = 1)
    (hg_orth : dotProduct (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) g = 0) :
    let A := (Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)
    |dotProduct (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 x) / Real.sqrt A) g| ≤ ε := by
  intro A; let m := bridgeMeasure H₁ H₂ ξ₁ ξ₂
  have hA : 4 ≤ A := by
    dsimp [A]; linarith [two_le_card_dart H₁ hconn₁ h2₁, two_le_card_dart H₂ hconn₂ h2₂]
  have hrewrite :
      dotProduct (fun x ↦ Real.sqrt (m 0 x) / Real.sqrt A) g =
        (Real.sqrt A)⁻¹ * ∑ x : V₁ ⊕ V₂, (Real.sqrt (m 0 x) - Real.sqrt (m ε x)) * g x := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have h0 : (∑ x : V₁ ⊕ V₂, Real.sqrt (m ε x) * g x) = 0 := hg_orth
    rw [h0, sub_zero, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let δ₁ := Real.sqrt (H₁.degree ξ₁) - Real.sqrt ((H₁.degree ξ₁ : ℝ) + ε)
  let δ₂ := Real.sqrt (H₂.degree ξ₂) - Real.sqrt ((H₂.degree ξ₂ : ℝ) + ε)
  have hsum_two :
      (∑ x : V₁ ⊕ V₂, (Real.sqrt (m 0 x) - Real.sqrt (m ε x)) * g x) =
        δ₁ * g (.inl ξ₁) + δ₂ * g (.inr ξ₂) := by
    rw [Fintype.sum_sum_type]
    have hs1 : (∑ u : V₁, (Real.sqrt (m 0 (.inl u)) - Real.sqrt (m ε (.inl u))) * g (.inl u)) =
        δ₁ * g (.inl ξ₁) := by
      rw [Finset.sum_eq_single ξ₁ (fun u _ hu ↦ by simp [m, bridgeMeasure_inl, hu])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [m, bridgeMeasure_inl, δ₁]
    have hs2 : (∑ w : V₂, (Real.sqrt (m 0 (.inr w)) - Real.sqrt (m ε (.inr w))) * g (.inr w)) =
        δ₂ * g (.inr ξ₂) := by
      rw [Finset.sum_eq_single ξ₂ (fun w _ hw ↦ by simp [m, bridgeMeasure_inr, hw])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [m, bridgeMeasure_inr, δ₂]
    rw [hs1, hs2]
  obtain ⟨h1nn, h1le⟩ := sqrt_add_sub_sqrt_le
    (show (1 : ℝ) ≤ H₁.degree ξ₁ by exact_mod_cast hconn₁.degree_pos_of_two_le_card h2₁ ξ₁) hε.le
  obtain ⟨h2nn, h2le⟩ := sqrt_add_sub_sqrt_le
    (show (1 : ℝ) ≤ H₂.degree ξ₂ by exact_mod_cast hconn₂.degree_pos_of_two_le_card h2₂ ξ₂) hε.le
  have habs1 : |δ₁| ≤ ε / 2 := by
    dsimp [δ₁]; rw [← abs_neg, neg_sub, abs_of_nonneg h1nn]; exact h1le
  have habs2 : |δ₂| ≤ ε / 2 := by
    dsimp [δ₂]; rw [← abs_neg, neg_sub, abs_of_nonneg h2nn]; exact h2le
  have hg_abs (x : V₁ ⊕ V₂) : |g x| ≤ 1 :=
    abs_le_of_sq_le_dotProduct zero_le_one (by rw [hgg, one_pow]) x
  rw [hrewrite, hsum_two, abs_mul, abs_inv, abs_of_nonneg (Real.sqrt_nonneg A)]
  have htri : |δ₁ * g (.inl ξ₁) + δ₂ * g (.inr ξ₂)| ≤ ε := by
    calc _ ≤ |δ₁ * g (.inl ξ₁)| + |δ₂ * g (.inr ξ₂)| := abs_add_le _ _
      _ ≤ (ε / 2) * 1 + (ε / 2) * 1 := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul habs1 (hg_abs _) (abs_nonneg _) (by linarith))
            (mul_le_mul habs2 (hg_abs _) (abs_nonneg _) (by linarith))
      _ = ε := by ring
  have hinv_le : (Real.sqrt A)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_sqrt_of_one_le (by linarith))
  nlinarith [abs_nonneg (δ₁ * g (.inl ξ₁) + δ₂ * g (.inr ξ₂))]

private lemma eigvec_diff_abs_le
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂)
    {γ ε lam : ℝ} (hγ : 0 < γ) (hε : 0 < ε) {g : V₁ ⊕ V₂ → ℝ}
    (hgap : γ ^ 2 * dotProduct (unperturbedKerOrthProj H₁ H₂ g) (unperturbedKerOrthProj H₁ H₂ g) ≤
      dotProduct ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ unperturbedKerOrthProj H₁ H₂ g)
        ((1 - bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ 0) *ᵥ unperturbedKerOrthProj H₁ H₂ g))
    (hg_eig : bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ g = lam • g)
    (hgg : dotProduct g g = 1)
    (hg_orth : dotProduct (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x)) g = 0)
    (hg_sign : 0 ≤ dotProduct (fun x ↦ Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ 0 x) *
      unperturbedDiffMode H₁ H₂ x) g)
    (hlam_lt : lam < 1) (hlam_sub : 1 - lam ≤ 2 * ε) :
    let N : ℝ := (Fintype.card (V₁ ⊕ V₂) : ℝ)
    let C_g : ℝ := Real.sqrt (2 * (1 + 2 * (4 + N ^ 2) / γ ^ 2))
    ∀ x, |g x / Real.sqrt (bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x) - unperturbedDiffMode H₁ H₂ x| ≤
      (C_g + 1) * ε := by
  intro N C_g
  let W := bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂; let m := bridgeMeasure H₁ H₂ ξ₁ ξ₂
  let f₀ := unperturbedDiffMode H₁ H₂
  let A : ℝ := (Fintype.card H₁.Dart : ℝ) + (Fintype.card H₂.Dart : ℝ)
  let u₀ : V₁ ⊕ V₂ → ℝ := fun x ↦ Real.sqrt (m 0 x) / Real.sqrt A
  let g₀ : V₁ ⊕ V₂ → ℝ := fun x ↦ Real.sqrt (m 0 x) * f₀ x
  let q := unperturbedKerOrthProj H₁ H₂ g
  obtain ⟨hu0_u0, hg0_g0, hu0_g0, hP_eq⟩ :=
    unperturbed_u0_g0_basis H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
  change dotProduct u₀ u₀ = 1 at hu0_u0; change dotProduct g₀ g₀ = 1 at hg0_g0
  change dotProduct u₀ g₀ = 0 at hu0_g0
  change ∀ y, unperturbedKerProj H₁ H₂ y = (dotProduct u₀ y) • u₀ + (dotProduct g₀ y) • g₀ at hP_eq
  have hu0_g : |dotProduct u₀ g| ≤ ε :=
    abs_dotProduct_u0_le H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε hgg hg_orth
  have hqq_le : dotProduct q q ≤ 2 * (4 + N ^ 2) / γ ^ 2 * ε ^ 2 := by
    have hLq : (1 - W 0) *ᵥ q = (1 - lam) • g + (W ε - W 0) *ᵥ g := by
      have hp := one_sub_bridgeSymWalkMatrix_zero_mulVec_proj H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ g
      have hq : (1 - W 0) *ᵥ q = (1 - W 0) *ᵥ g := by
        simp [q, unperturbedKerOrthProj, Matrix.mulVec_sub, W, hp]
      have hs : (1 - W 0) *ᵥ g = (1 - W ε) *ᵥ g + (W ε - W 0) *ᵥ g := by
        rw [← Matrix.add_mulVec]; congr 1; abel
      rw [hq, hs, Matrix.sub_mulVec, Matrix.one_mulVec, hg_eig, sub_smul, one_smul]
    have ha_n : dotProduct ((1 - lam) • g) ((1 - lam) • g) ≤ 4 * ε ^ 2 := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hgg, mul_one]; nlinarith
    have hb_n : dotProduct ((W ε - W 0) *ᵥ g) ((W ε - W 0) *ᵥ g) ≤ N ^ 2 * ε ^ 2 := by
      have h := bridgeSymWalkMatrix_sub_zero_mulVec_normSq_le H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
        hε.le g
      dsimp only at h; rw [hgg, mul_one, mul_pow] at h; exact h
    have hgap' : γ ^ 2 * dotProduct q q ≤ dotProduct ((1 - W 0) *ᵥ q) ((1 - W 0) *ᵥ q) := hgap
    rw [hLq] at hgap'
    have htri := dotProduct_add_self_le ((1 - lam) • g) ((W ε - W 0) *ᵥ g)
    rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hγ)]; linarith
  have hg_diff : ∀ x, |g x - g₀ x| ≤ C_g * ε := by
    have hg_dec : g = (dotProduct u₀ g) • u₀ + (dotProduct g₀ g) • g₀ + q := by
      dsimp [q, unperturbedKerOrthProj]; rw [hP_eq g]; abel
    obtain ⟨ho1, ho2⟩ := unperturbedKerOrthProj_dot_basis H₁ H₂ hconn₁ h2₁ hconn₂ h2₂ g
    have hq_P (w : V₁ ⊕ V₂ → ℝ) (hw : unperturbedKerProj H₁ H₂ w = w) : dotProduct q w = 0 := by
      rw [← hw, unperturbedKerProj, dotProduct_add, dotProduct_smul, dotProduct_smul,
        dotProduct_comm q, dotProduct_comm q, ho1, ho2]; simp
    have hq_u0 : dotProduct q u₀ = 0 := hq_P u₀ (by
      rw [hP_eq u₀, hu0_u0, dotProduct_comm g₀ u₀, hu0_g0, one_smul, zero_smul, add_zero])
    have hq_g0 : dotProduct q g₀ = 0 := hq_P g₀ (by
      rw [hP_eq g₀, hu0_g0, hg0_g0, zero_smul, one_smul, zero_add])
    have hpyth (α β : ℝ) :
        dotProduct (α • u₀ + β • g₀ + q) (α • u₀ + β • g₀ + q) =
          α ^ 2 + β ^ 2 + dotProduct q q := by
      have hg0_u0 : dotProduct g₀ u₀ = 0 := by rw [dotProduct_comm]; exact hu0_g0
      have hu0_q : dotProduct u₀ q = 0 := by rw [dotProduct_comm]; exact hq_u0
      have hg0_q : dotProduct g₀ q = 0 := by rw [dotProduct_comm]; exact hq_g0
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hu0_u0, hg0_g0, hu0_g0, hg0_u0, hq_u0, hq_g0, hu0_q, hg0_q]; ring
    have hpg : (dotProduct u₀ g) ^ 2 + (dotProduct g₀ g) ^ 2 + dotProduct q q = 1 := by
      have h := hpyth (dotProduct u₀ g) (dotProduct g₀ g); rw [← hg_dec, hgg] at h; exact h.symm
    have hsub : g - g₀ = (dotProduct u₀ g) • u₀ + (dotProduct g₀ g - 1) • g₀ + q := by
      conv_lhs => rw [hg_dec]
      ext x; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hpd : dotProduct (g - g₀) (g - g₀) =
        (dotProduct u₀ g) ^ 2 + (dotProduct g₀ g - 1) ^ 2 + dotProduct q q := by
      rw [hsub]; exact hpyth _ _
    have hq_nn : 0 ≤ dotProduct q q := Finset.sum_nonneg fun x _ ↦ mul_self_nonneg (q x)
    have hdot_le1 : dotProduct g₀ g ≤ 1 := by nlinarith [sq_nonneg (dotProduct u₀ g)]
    have hu0_sq : (dotProduct u₀ g) ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs (dotProduct u₀ g)]; exact pow_le_pow_left₀ (abs_nonneg _) hu0_g 2
    have hnormSq : dotProduct (g - g₀) (g - g₀) ≤ (C_g * ε) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    exact abs_le_of_sq_le_dotProduct (mul_nonneg (Real.sqrt_nonneg _) hε.le) hnormSq
  intro x
  have hsm0 : 1 ≤ Real.sqrt (m 0 x) :=
    one_le_sqrt_of_one_le (one_le_bridgeMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ le_rfl x)
  have hsme : 1 ≤ Real.sqrt (m ε x) :=
    one_le_sqrt_of_one_le (one_le_bridgeMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le x)
  have hsplit : g x / Real.sqrt (m ε x) - f₀ x =
      (g x - g₀ x) / Real.sqrt (m ε x) +
        g₀ x * ((Real.sqrt (m ε x))⁻¹ - (Real.sqrt (m 0 x))⁻¹) := by
    dsimp [g₀]
    field_simp [(show 0 < Real.sqrt (m 0 x) by linarith).ne',
      (show 0 < Real.sqrt (m ε x) by linarith).ne']; ring
  have ht1 : |(g x - g₀ x) / Real.sqrt (m ε x)| ≤ C_g * ε := by
    rw [abs_div, abs_of_pos (by linarith : 0 < Real.sqrt (m ε x))]
    exact (div_le_self (abs_nonneg _) hsme).trans (hg_diff x)
  have hg0_abs : |g₀ x| ≤ 1 := abs_le_of_sq_le_dotProduct zero_le_one (by rw [hg0_g0, one_pow]) x
  have hinv_diff : |(Real.sqrt (m ε x))⁻¹ - (Real.sqrt (m 0 x))⁻¹| ≤ ε := by
    rcases x with u | w
    · simp only [m, bridgeMeasure_inl]
      by_cases hu : u = ξ₁
      · subst hu; simpa using abs_inv_sqrt_add_sub_le (a := (H₁.degree u : ℝ)) (b := 1)
          (by exact_mod_cast hconn₁.degree_pos_of_two_le_card h2₁ u) le_rfl hε.le
      · simp [hu, hε.le]
    · simp only [m, bridgeMeasure_inr]
      by_cases hw : w = ξ₂
      · subst hw; simpa using abs_inv_sqrt_add_sub_le (a := (H₂.degree w : ℝ)) (b := 1)
          (by exact_mod_cast hconn₂.degree_pos_of_two_le_card h2₂ w) le_rfl hε.le
      · simp [hw, hε.le]
  have ht2 : |g₀ x * ((Real.sqrt (m ε x))⁻¹ - (Real.sqrt (m 0 x))⁻¹)| ≤ ε := by
    rw [abs_mul]; exact (mul_le_mul hg0_abs hinv_diff (abs_nonneg _) zero_le_one).trans (by simp)
  rw [hsplit]; exact (abs_add_le _ _).trans (by linarith)

/-- **Lemma (`lem: eigenpair of W`) and spectral gap of `W_sym(ε)`**: for connected simple graphs
`H₁`, `H₂` with `2 ≤ |V₁|, |V₂|`, there exist `γ, ε₀, C > 0` such that for all `0 < ε < ε₀`,
`W(ε)` admits an exact eigenpair `(lam, f)` normalized in `L²(m_ε)` and `m_ε`-orthogonal to `1`
satisfying `1 - γ / 2 < lam < 1`, `lam = 1 - (1/|A₁| + 1/|A₂|) ε + O(ε²)`,
`‖f - unperturbedDiffMode H₁ H₂‖_∞ ≤ C ε`, and every eigenvalue `μ ∉ {1, lam}` of `W_sym(ε)`
satisfies `-1 ≤ μ ≤ 1 - γ / 2`. -/
theorem exists_perturbed_walk_eigenpair
    (hconn₁ : H₁.Connected) (h2₁ : 2 ≤ Fintype.card V₁)
    (hconn₂ : H₂.Connected) (h2₂ : 2 ≤ Fintype.card V₂) :
    ∃ γ > 0, ∃ ε₀ > 0, ∃ C > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∃ lam : ℝ, ∃ f : V₁ ⊕ V₂ → ℝ,
        bridgeWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ f = lam • f ∧
        (∑ x, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * f x ^ 2 = 1) ∧
        (∑ x, bridgeMeasure H₁ H₂ ξ₁ ξ₂ ε x * f x = 0) ∧
        (1 - γ / 2 < lam ∧ lam < 1) ∧
        |lam - (1 - (1 / (Fintype.card H₁.Dart : ℝ) +
          1 / (Fintype.card H₂.Dart : ℝ)) * ε)| ≤ C * ε ^ 2 ∧
        (∀ x, |f x - unperturbedDiffMode H₁ H₂ x| ≤ C * ε) ∧
        ∀ μ : ℝ, (∃ v : V₁ ⊕ V₂ → ℝ, v ≠ 0 ∧
          bridgeSymWalkMatrix H₁ H₂ ξ₁ ξ₂ ε *ᵥ v = μ • v) →
          (-1 ≤ μ ∧ μ ≤ 1) ∧ (μ ≠ 1 → μ ≠ lam → μ ≤ 1 - γ / 2) := by
  obtain ⟨γ, hγ, hgap⟩ :=
    exists_bridgeSymWalkMatrix_zero_gap H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
  set N : ℝ := (Fintype.card (V₁ ⊕ V₂) : ℝ)
  have hN_pos : 0 < N := by
    have : 4 ≤ Fintype.card (V₁ ⊕ V₂) := by rw [Fintype.card_sum]; omega
    change (0 : ℝ) < (Fintype.card (V₁ ⊕ V₂) : ℝ)
    exact_mod_cast (show 0 < Fintype.card (V₁ ⊕ V₂) by omega)
  let ε₀ : ℝ := γ / (2 * N)
  let C_g : ℝ := Real.sqrt (2 * (1 + 2 * (4 + N ^ 2) / γ ^ 2))
  let C : ℝ := 8 * (C_g + 1); have hCg_nn : 0 ≤ C_g := Real.sqrt_nonneg _
  refine ⟨γ, hγ, ε₀, div_pos hγ (by positivity), C, by positivity, fun ε hε hε_lt ↦ ?_⟩
  let m := bridgeMeasure H₁ H₂ ξ₁ ξ₂
  have hε_small : N * ε < γ / 2 := by
    have h1 := (lt_div_iff₀ (show (0 : ℝ) < 2 * N by positivity)).mp hε_lt; linarith
  obtain ⟨lam, g, hg_eig, hgg, hg_orth, hg_sign, hlam_rng, hlam_upper, hspec⟩ :=
    exists_bridgeSymWalkMatrix_second_eigenpair H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂
      hε (fun y ↦ (hgap y).1) hε_small
  have hd1 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (two_le_card_dart H₁ hconn₁ h2₁)
  have hd2 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) (two_le_card_dart H₂ hconn₂ h2₂)
  let f : V₁ ⊕ V₂ → ℝ := fun x ↦ g x / Real.sqrt (m ε x)
  have hf_diff : ∀ x, |f x - unperturbedDiffMode H₁ H₂ x| ≤ (C_g + 1) * ε :=
    eigvec_diff_abs_le H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hγ hε (hgap g).2 hg_eig hgg hg_orth
      hg_sign hlam_rng.2 (by nlinarith)
  have hm_pos (x : V₁ ⊕ V₂) : 0 < m ε x :=
    lt_of_lt_of_le zero_lt_one (one_le_bridgeMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε.le x)
  have hf_norm : ∑ x : V₁ ⊕ V₂, m ε x * f x ^ 2 = 1 := by
    rw [← hgg, dotProduct]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    dsimp [f]; rw [div_pow, Real.sq_sqrt (hm_pos x).le, mul_div_cancel₀ _ (hm_pos x).ne', sq]
  have hf_orth : ∑ x : V₁ ⊕ V₂, m ε x * f x = 0 := by
    rw [← hg_orth, dotProduct]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    calc m ε x * f x = (Real.sqrt (m ε x) * Real.sqrt (m ε x)) * (g x / Real.sqrt (m ε x)) := by
            dsimp [f]; rw [Real.mul_self_sqrt (hm_pos x).le]
      _ = Real.sqrt (m ε x) * g x := by field_simp [(Real.sqrt_pos.mpr (hm_pos x)).ne']
  have hlam_approx :
      |lam - (1 - (1 / (Fintype.card H₁.Dart : ℝ) +
        1 / (Fintype.card H₂.Dart : ℝ)) * ε)| ≤ C * ε ^ 2 := by
    have hsub := bridgeSymWalkMatrix_quadForm_sub_eq H₁ H₂ ξ₁ ξ₂ hε.le f
    dsimp only at hsub
    have hy_eq : (fun x ↦ Real.sqrt (m ε x) * f x) = g := funext fun x ↦
      mul_div_cancel₀ (g x) (Real.sqrt_pos.mpr (hm_pos x)).ne'
    rw [hy_eq, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hg_eig, dotProduct_smul,
      smul_eq_mul, hgg, mul_one] at hsub
    let e := bridgeDartEquiv H₁ H₂ ξ₁ ξ₂; let w := bridgeWeight H₁ H₂ ξ₁ ξ₂ ε
    have hge_bridge : ε * (f (.inl ξ₁) - f (.inr ξ₂)) ^ 2 ≤ 1 - lam := by
      rw [hsub, Fintype.sum_equiv e _ (fun d ↦ w (e.symm d) *
          (f (e.symm d).fst - f (e.symm d).snd) ^ 2)
          (fun _ ↦ by simp only [e.symm_apply_apply]; rfl),
        Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
      have hw_nn (a) : 0 ≤ w a := bridgeWeight_nonneg H₁ H₂ ξ₁ ξ₂ hε.le a
      have h1nn : 0 ≤ ∑ d₁ : H₁.Dart, w (e.symm (.inl d₁)) *
          (f (e.symm (.inl d₁)).fst - f (e.symm (.inl d₁)).snd) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw_nn _) (sq_nonneg _)
      have h2nn : 0 ≤ ∑ d₂ : H₂.Dart, w (e.symm (.inr (.inl d₂))) *
          (f (e.symm (.inr (.inl d₂))).fst - f (e.symm (.inr (.inl d₂))).snd) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hw_nn _) (sq_nonneg _)
      simp only [w, e, bridgeWeight_symm_inr_inr, bridgeDartEquiv_symm_inr_inr_fst,
        bridgeDartEquiv_symm_inr_inr_snd, ↓reduceIte, Bool.false_eq_true]
      linarith [show (f (.inr ξ₂) - f (.inl ξ₁)) ^ 2 = (f (.inl ξ₁) - f (.inr ξ₂)) ^ 2 by ring]
    set D := f (.inl ξ₁) - f (.inr ξ₂)
    set D₀ := unperturbedDiffMode H₁ H₂ (.inl ξ₁) - unperturbedDiffMode H₁ H₂ (.inr ξ₂)
    have hD0_sq := unperturbedDiffMode_diff_sq H₁ H₂ hconn₁ h2₁ hconn₂ h2₂ ξ₁ ξ₂
    have hD0_abs : |D₀| ≤ 2 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
    have hD_diff : |D - D₀| ≤ 2 * (C_g + 1) * ε := by
      have hrew : D - D₀ = (f (.inl ξ₁) - unperturbedDiffMode H₁ H₂ (.inl ξ₁)) -
          (f (.inr ξ₂) - unperturbedDiffMode H₁ H₂ (.inr ξ₂)) := by dsimp [D, D₀]; ring
      rw [hrew]; exact (abs_sub _ _).trans (by linarith [hf_diff (.inl ξ₁), hf_diff (.inr ξ₂)])
    have hprod_le : |D₀ * (D - D₀)| ≤ 4 * (C_g + 1) * ε := by
      rw [abs_mul]
      exact (mul_le_mul hD0_abs hD_diff (abs_nonneg _) (by norm_num)).trans (by linarith)
    have hmul : ε * (D₀ ^ 2 - 8 * (C_g + 1) * ε) ≤ ε * D ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [(abs_le.mp hprod_le).1, sq_nonneg (D - D₀)]) hε.le
    rw [hD0_sq] at hmul; rw [abs_le]; exact ⟨by dsimp [C]; nlinarith, by linarith⟩
  refine ⟨lam, f,
    bridgeWalkMatrix_mulVec_div_sqrtMeasure H₁ H₂ ξ₁ ξ₂ hconn₁ h2₁ hconn₂ h2₂ hε hg_eig,
    hf_norm, hf_orth, hlam_rng, hlam_approx, fun x ↦ ?_, hspec⟩
  have := hf_diff x; dsimp [C]; nlinarith

end PerturbedEigenpair

end Papers.arxiv_2511_12872
