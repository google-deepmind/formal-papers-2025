module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dubbs, "Test Set Sizing for the
   Ridge Regression", arXiv:2504.19231 (v2), https://arxiv.org/abs/2504.19231. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_19231.InverseWishartMoments

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.LinearAlgebra.Matrix.Swap
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Wishart.Bartlett

/-!
# Inverse-Wishart Second Moments (Section 2, Part 2: Proposition 1 Equations 3 and 4)

Formalizes the exact second moments of standard and general inverse-Wishart traces and deduces
Equations (3) and (4) of Proposition 1 in Alexander Dubbs,
*Test Set Sizing for the Ridge Regression* (`arXiv:2504.19231v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2504.19231».integral_sq_trace_inverseWishartMeasure_one`,
  `Papers.«arxiv-2504.19231».expect_sq_trace_cov_mul_inv_gram`:
  exact value of `E[tr(S (Xᵀ X)⁻¹)²]`.
* `Papers.«arxiv-2504.19231».integral_trace_sq_inverseWishartMeasure_one`,
  `Papers.«arxiv-2504.19231».expect_trace_sq_cov_mul_inv_gram`:
  exact value of `E[tr((S (Xᵀ X)⁻¹)²)]`.
* `Papers.«arxiv-2504.19231».prop1_eq3_isBigO_expect_sq_trace_cov_mul_inv_gram`:
  Proposition 1, Equation (3) (`E[tr(S (Xᵀ X)⁻¹)²] = n² / p² + O(p⁻³)`).
* `Papers.«arxiv-2504.19231».prop1_eq4_isBigO_expect_trace_sq_cov_mul_inv_gram`:
  Proposition 1, Equation (4) (`E[tr((S (Xᵀ X)⁻¹)²)] = n / p² + O(p⁻³)`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2504_19231

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti TauCeti.Probability
open scoped Asymptotics ENNReal NNReal MatrixOrder Topology

/-! ### 1. Diagonal second moment and entrywise integrability at the standard scale -/

/-- For `(n : ℝ) + 3 < p`, every diagonal entry of `inverseWishartMeasure p 1` is square-integrable
and has second moment `1 / ((p - n - 1) * (p - n - 3))`. -/
theorem integrable_and_integral_diag_sq_inverseWishartMeasure_one {n : ℕ} {p : ℝ}
    (hp : (n : ℝ) + 3 < p) (i : Fin n) :
    Integrable (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        ((B₀ : Matrix (Fin n) (Fin n) ℝ) i i) ^ 2) (inverseWishartMeasure p 1) ∧
      (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
          ((B₀ : Matrix (Fin n) (Fin n) ℝ) i i) ^ 2 ∂inverseWishartMeasure p 1) =
        1 / ((p - (n : ℝ) - 1) * (p - (n : ℝ) - 3)) := by
  have hmap := map_coe_apply_inverseWishartMeasure_one (by linarith : (n : ℝ) - 1 < p) i
  set a : ℝ := (p - (n : ℝ) + 1) / 2
  have ha2 : 2 < a := by simp only [a]; linarith
  have hint_ig : Integrable (fun x : ℝ ↦ x ^ 2) (inverseGammaMeasure a (1 / 2)) :=
    (integrable_pow_inverseGammaMeasure_iff (by linarith) (by norm_num) 2).2
      (by norm_num; exact ha2)
  have hmeas_sq : Measurable fun x : ℝ ↦ x ^ 2 := by fun_prop
  have hint : Integrable (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      (B₀.1 i i) ^ 2) (inverseWishartMeasure p 1) := by
    rw [← hmap] at hint_ig
    exact (integrable_map_measure hmeas_sq.aestronglyMeasurable
      (selfAdjoint.measurable_coe_apply i i).aemeasurable).1 hint_ig
  refine ⟨hint, ?_⟩
  have heq : (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        (B₀.1 i i) ^ 2 ∂inverseWishartMeasure p 1) =
      ∫ x : ℝ, x ^ 2 ∂inverseGammaMeasure a (1 / 2) := by
    rw [← hmap, integral_map (selfAdjoint.measurable_coe_apply i i).aemeasurable
      hmeas_sq.aestronglyMeasurable]
  have ha_sub1 : a - 1 = (p - (n : ℝ) - 1) / 2 := by simp only [a]; ring
  have ha_sub2 : a - 2 = (p - (n : ℝ) - 3) / 2 := by simp only [a]; ring
  rw [heq, integral_sq_inverseGammaMeasure (by norm_num) ha2, ha_sub1, ha_sub2]
  have hne1 : p - (n : ℝ) - 1 ≠ 0 := by linarith
  have hne3 : p - (n : ℝ) - 3 ≠ 0 := by linarith
  field_simp [hne1, hne3]

private lemma integrable_diag_mul_diag_inverseWishartMeasure_one {n : ℕ} {p : ℝ}
    (hp : (n : ℝ) + 3 < p) (i j : Fin n) :
    Integrable (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      B₀.1 i i * B₀.1 j j) (inverseWishartMeasure p 1) := by
  have hi := (integrable_and_integral_diag_sq_inverseWishartMeasure_one hp i).1
  have hj := (integrable_and_integral_diag_sq_inverseWishartMeasure_one hp j).1
  refine ((hi.add hj).div_const 2).mono'
    ((selfAdjoint.measurable_coe_apply i i).mul
      (selfAdjoint.measurable_coe_apply j j)).aestronglyMeasurable ?_
  filter_upwards [ae_posDef_inverseWishartMeasure p (1 : Matrix (Fin n) (Fin n) ℝ)] with B₀ hB₀
  simp only [Pi.add_apply]
  rw [Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hB₀.posSemidef.diag_nonneg hB₀.posSemidef.diag_nonneg)]
  nlinarith [sq_nonneg (B₀.1 i i - B₀.1 j j)]

private lemma integrable_entry_sq_inverseWishartMeasure_one {n : ℕ} {p : ℝ}
    (hp : (n : ℝ) + 3 < p) (i j : Fin n) :
    Integrable (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      (B₀.1 i j) ^ 2) (inverseWishartMeasure p 1) := by
  refine (integrable_diag_mul_diag_inverseWishartMeasure_one hp i j).mono'
    ((selfAdjoint.measurable_coe_apply i j).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_posDef_inverseWishartMeasure p (1 : Matrix (Fin n) (Fin n) ℝ)] with B₀ hB₀
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simpa [RCLike.normSq_apply, sq] using hB₀.posSemidef.normSq_le i j

/-! ### 2. Cholesky-coordinate formulas for the last two indices in dimension `q + 2` -/

private lemma lt_or_eq_or_eq_last_two {q : ℕ} (k : Fin (q + 2)) :
    k < Fin.castSucc (Fin.last q) ∨ k = Fin.castSucc (Fin.last q) ∨ k = Fin.last (q + 1) := by
  rcases lt_trichotomy k.1 q with h | h | h
  · exact Or.inl (Fin.lt_def.2 h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · refine Or.inr (Or.inr (Fin.ext ?_)); simp only [Fin.val_last]; have := k.isLt; omega

private lemma sum_fin_eq_add_last_two {q : ℕ} (f : Fin (q + 2) → ℝ)
    (hf : ∀ k : Fin (q + 2), k < Fin.castSucc (Fin.last q) → f k = 0) :
    ∑ k : Fin (q + 2), f k = f (Fin.castSucc (Fin.last q)) + f (Fin.last (q + 1)) := by
  set i₀ : Fin (q + 2) := Fin.castSucc (Fin.last q)
  set i₁ : Fin (q + 2) := Fin.last (q + 1)
  have hne : i₀ ≠ i₁ := Fin.ne_of_lt (Fin.castSucc_lt_last (Fin.last q))
  rw [← Finset.sum_subset (Finset.subset_univ {i₀, i₁}), Finset.sum_pair hne]
  intro k _ hk
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
  rcases lt_or_eq_or_eq_last_two k with hlt | heq | heq
  · exact hf k hlt
  · exact (hk.1 heq).elim
  · exact (hk.2 heq).elim

private lemma inv_coe_lowerTriangleGram_last_two_relations {q : ℕ}
    {x : lowerTriangle (q + 2) → ℝ} (hx : x ∈ posDiagLowerRegion (q + 2)) :
    let i₀ : Fin (q + 2) := Fin.castSucc (Fin.last q)
    let i₁ : Fin (q + 2) := Fin.last (q + 1)
    let hle : i₀ ≤ i₁ := (Fin.castSucc_lt_last (Fin.last q)).le
    let Ginv : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ :=
      (lowerTriangleGram (q + 2) x : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)⁻¹
    (Ginv i₁ i₀) ^ 2 =
        (x ⟨(i₀, i₀), le_rfl⟩ ^ 2)⁻¹ * ((x ⟨(i₁, i₁), le_rfl⟩ ^ 2)⁻¹) ^ 2 *
          (x ⟨(i₁, i₀), hle⟩) ^ 2 ∧
      Ginv i₁ i₁ * Ginv i₀ i₀ =
        (x ⟨(i₀, i₀), le_rfl⟩ ^ 2)⁻¹ * (x ⟨(i₁, i₁), le_rfl⟩ ^ 2)⁻¹ + (Ginv i₁ i₀) ^ 2 := by
  dsimp only
  set i₀ : Fin (q + 2) := Fin.castSucc (Fin.last q)
  set i₁ : Fin (q + 2) := Fin.last (q + 1)
  have hlt : i₀ < i₁ := Fin.castSucc_lt_last (Fin.last q)
  have hle : i₀ ≤ i₁ := hlt.le
  set Ginv : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ :=
    (lowerTriangleGram (q + 2) x : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ)⁻¹
  set L := lowerTriangleMatrix (q + 2) x with hLdef
  have htri : L.IsLowerTriangular := isLowerTriangular_lowerTriangleMatrix x
  have hdiag : ∀ i : Fin (q + 2), L i i = x ⟨(i, i), le_rfl⟩ :=
    fun i ↦ lowerTriangleMatrix_apply_of_le x le_rfl
  have h10 : L i₁ i₀ = x ⟨(i₁, i₀), hle⟩ := lowerTriangleMatrix_apply_of_le x hle
  have hpos : ∀ i : Fin (q + 2), 0 < L i i := fun i ↦ by
    rw [hdiag i]; exact (mem_posDiagLowerRegion _).1 hx i
  have hdet : IsUnit L.det := by
    rw [Matrix.det_of_isLowerTriangular L htri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ (hpos i).ne'
  have hinvtri : L⁻¹.IsLowerTriangular := by
    have : Invertible L := Matrix.invertibleOfIsUnitDet L hdet
    exact Matrix.blockTriangular_inv_of_blockTriangular htri
  have hinvdiag : ∀ i : Fin (q + 2), L⁻¹ i i = (L i i)⁻¹ := fun i ↦ by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul L hdet) i) i
    rw [Matrix.mul_apply_diag_of_isLowerTriangular hinvtri htri, Matrix.one_apply_eq] at h
    have hne : L i i ≠ 0 := (hpos i).ne'
    field_simp; exact h
  have hinv10 : L⁻¹ i₁ i₀ = -(L i₁ i₀) * (L i₀ i₀)⁻¹ * (L i₁ i₁)⁻¹ := by
    have h := congrFun (congrFun (Matrix.nonsing_inv_mul L hdet) i₁) i₀
    rw [Matrix.one_apply_ne hlt.ne', Matrix.mul_apply,
      sum_fin_eq_add_last_two _ fun k hk ↦ by rw [htri (by simpa using hk), mul_zero]] at h
    have h0ne : L i₀ i₀ ≠ 0 := (hpos i₀).ne'
    rw [hinvdiag i₁] at h
    calc L⁻¹ i₁ i₀ = (L⁻¹ i₁ i₀ * L i₀ i₀) * (L i₀ i₀)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ h0ne, mul_one]
      _ = (-(L i₁ i₁)⁻¹ * L i₁ i₀) * (L i₀ i₀)⁻¹ := by congr 1; linarith
      _ = -(L i₁ i₀) * (L i₀ i₀)⁻¹ * (L i₁ i₁)⁻¹ := by ring
  have hgram : Ginv = L⁻¹ᵀ * L⁻¹ := by
    dsimp only [Ginv]
    rw [coe_lowerTriangleGram, ← hLdef, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv]
  have hGentry : ∀ a b : Fin (q + 2), i₀ ≤ a →
      Ginv a b = L⁻¹ i₀ a * L⁻¹ i₀ b + L⁻¹ i₁ a * L⁻¹ i₁ b := fun a b ha ↦ by
    rw [hgram, Matrix.mul_apply, sum_fin_eq_add_last_two]
    · simp only [Matrix.transpose_apply, i₀, i₁]
    · intro k hk
      rw [Matrix.transpose_apply, hinvtri (by simpa using lt_of_lt_of_le hk ha), zero_mul]
  have h01 : L⁻¹ i₀ i₁ = 0 := hinvtri (by simpa using hlt)
  have hG11 : Ginv i₁ i₁ = (x ⟨(i₁, i₁), le_rfl⟩ ^ 2)⁻¹ := by
    rw [hGentry i₁ i₁ hle, h01, zero_mul, zero_add, hinvdiag i₁, hdiag i₁]; ring
  have hG10 : Ginv i₁ i₀ =
      -x ⟨(i₁, i₀), hle⟩ * (x ⟨(i₀, i₀), le_rfl⟩)⁻¹ * ((x ⟨(i₁, i₁), le_rfl⟩)⁻¹) ^ 2 := by
    rw [hGentry i₁ i₀ hle, h01, zero_mul, zero_add, hinvdiag i₁, hinv10, hdiag i₀, hdiag i₁, h10]
    ring
  have hG00 : Ginv i₀ i₀ = (x ⟨(i₀, i₀), le_rfl⟩ ^ 2)⁻¹ +
      (x ⟨(i₁, i₀), hle⟩) ^ 2 * (x ⟨(i₀, i₀), le_rfl⟩ ^ 2)⁻¹ *
        (x ⟨(i₁, i₁), le_rfl⟩ ^ 2)⁻¹ := by
    rw [hGentry i₀ i₀ le_rfl, hinvdiag i₀, hinv10, hdiag i₀, hdiag i₁, h10]; ring
  have hsq10 : (Ginv i₁ i₀) ^ 2 =
      (x ⟨(i₀, i₀), le_rfl⟩ ^ 2)⁻¹ * ((x ⟨(i₁, i₁), le_rfl⟩ ^ 2)⁻¹) ^ 2 *
        (x ⟨(i₁, i₀), hle⟩) ^ 2 := by rw [hG10]; ring
  refine ⟨hsq10, ?_⟩
  rw [hG11, hG00, hsq10]; ring

/-! ### 3. Marginal moments of the Bartlett coordinates -/

private lemma map_inv_sq_bartlettCoordinateMeasure_diag {n : ℕ} {p : ℝ}
    (hp : (n : ℝ) - 1 < p) (i : Fin n) :
    (bartlettCoordinateMeasure (p := n) p ⟨(i, i), le_rfl⟩).map (fun t : ℝ ↦ (t ^ 2)⁻¹) =
      inverseGammaMeasure ((p - (i.1 : ℝ)) / 2) (1 / 2) := by
  have hi : (i.1 : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hk : 0 < p - (i.1 : ℝ) := by linarith
  have hsq : (fun t : ℝ ↦ (t ^ 2)⁻¹) = Inv.inv ∘ fun t : ℝ ↦ t ^ 2 := rfl
  rw [hsq, ← Measure.map_map measurable_inv (by fun_prop),
    map_sq_bartlettCoordinateMeasure_of_eq hp rfl, chiSquaredMeasure_eq_gammaMeasure hk,
    inverseGammaMeasure_of_pos (by linarith) (by norm_num)]

private lemma integral_inv_sq_bartlettCoordinateMeasure_diag {n : ℕ} {p : ℝ}
    (hp : (n : ℝ) - 1 < p) (i : Fin n) (hpi : (i.1 : ℝ) + 2 < p) :
    ∫ t : ℝ, (t ^ 2)⁻¹ ∂bartlettCoordinateMeasure (p := n) p ⟨(i, i), le_rfl⟩ =
      1 / (p - (i.1 : ℝ) - 2) := by
  have h := integral_map (μ := bartlettCoordinateMeasure (p := n) p ⟨(i, i), le_rfl⟩)
    (φ := fun t : ℝ ↦ (t ^ 2)⁻¹) (f := id) (by fun_prop) aestronglyMeasurable_id
  rw [map_inv_sq_bartlettCoordinateMeasure_diag hp i] at h
  simp only [id_eq] at h
  have hsub : (p - (i.1 : ℝ)) / 2 - 1 = (p - (i.1 : ℝ) - 2) / 2 := by ring
  rw [← h, integral_id_inverseGammaMeasure (by norm_num) (by linarith), hsub]
  have hne : p - (i.1 : ℝ) - 2 ≠ 0 := by linarith
  field_simp [hne]

private lemma integral_sq_inv_sq_bartlettCoordinateMeasure_diag {n : ℕ} {p : ℝ}
    (hp : (n : ℝ) - 1 < p) (i : Fin n) (hpi : (i.1 : ℝ) + 4 < p) :
    ∫ t : ℝ, ((t ^ 2)⁻¹) ^ 2 ∂bartlettCoordinateMeasure (p := n) p ⟨(i, i), le_rfl⟩ =
      1 / ((p - (i.1 : ℝ) - 2) * (p - (i.1 : ℝ) - 4)) := by
  have h := integral_map (μ := bartlettCoordinateMeasure (p := n) p ⟨(i, i), le_rfl⟩)
    (φ := fun t : ℝ ↦ (t ^ 2)⁻¹) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) (by fun_prop)
  rw [map_inv_sq_bartlettCoordinateMeasure_diag hp i] at h
  have hsub1 : (p - (i.1 : ℝ)) / 2 - 1 = (p - (i.1 : ℝ) - 2) / 2 := by ring
  have hsub2 : (p - (i.1 : ℝ)) / 2 - 2 = (p - (i.1 : ℝ) - 4) / 2 := by ring
  rw [← h, integral_sq_inverseGammaMeasure (by norm_num) (by linarith), hsub1, hsub2]
  have hne1 : p - (i.1 : ℝ) - 2 ≠ 0 := by linarith
  have hne2 : p - (i.1 : ℝ) - 4 ≠ 0 := by linarith
  field_simp [hne1, hne2]

private lemma integral_prod_three_bartlettCoordinateMeasure {q : ℕ} {p : ℝ}
    (hp : ((q + 2 : ℕ) : ℝ) - 1 < p)
    {c₀ c₁ c₂ : lowerTriangle (q + 2)} (h01 : c₀ ≠ c₁) (h02 : c₀ ≠ c₂) (h12 : c₁ ≠ c₂)
    (f₀ f₁ f₂ : ℝ → ℝ) (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    (∫ x : lowerTriangle (q + 2) → ℝ, f₀ (x c₀) * f₁ (x c₁) * f₂ (x c₂)
        ∂Measure.pi (bartlettCoordinateMeasure (p := q + 2) p)) =
      (∫ t : ℝ, f₀ t ∂bartlettCoordinateMeasure p c₀) *
        (∫ t : ℝ, f₁ t ∂bartlettCoordinateMeasure p c₁) *
        (∫ t : ℝ, f₂ t ∂bartlettCoordinateMeasure p c₂) := by
  let _ : ∀ ij : lowerTriangle (q + 2),
      IsProbabilityMeasure (bartlettCoordinateMeasure (p := q + 2) p ij) :=
    fun ij ↦ isProbabilityMeasure_bartlettCoordinateMeasure hp ij
  set μ := Measure.pi (bartlettCoordinateMeasure (p := q + 2) p)
  let c : Fin 3 → lowerTriangle (q + 2) := ![c₀, c₁, c₂]
  let f : Fin 3 → ℝ → ℝ := ![f₀, f₁, f₂]
  have hinj : Function.Injective c := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exfalso
    · exact h01 hab
    · exact h02 hab
    · exact h01.symm hab
    · exact h12 hab
    · exact h02.symm hab
    · exact h12.symm hab
  have hmeas_f : ∀ k : Fin 3, Measurable (f k) := fun k ↦ by fin_cases k <;> assumption
  have hind : iIndepFun (fun (k : Fin 3) (x : lowerTriangle (q + 2) → ℝ) ↦ f k (x (c k))) μ :=
    ((iIndepFun_pi (μ := bartlettCoordinateMeasure (p := q + 2) p)
      fun _ ↦ aemeasurable_id).precomp hinj).comp f hmeas_f
  have hprod := hind.integral_fun_prod_eq_prod_integral fun k ↦
    ((hmeas_f k).comp (measurable_pi_apply (c k))).aestronglyMeasurable
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, c, f] at hprod
  rw [hprod]
  have heval (ij : lowerTriangle (q + 2)) (g : ℝ → ℝ) (hg : Measurable g) :
      (∫ x : lowerTriangle (q + 2) → ℝ, g (x ij) ∂μ) =
        ∫ t : ℝ, g t ∂bartlettCoordinateMeasure p ij := by
    rw [← (measurePreserving_eval (μ := bartlettCoordinateMeasure (p := q + 2) p) ij).map_eq,
      integral_map (measurable_pi_apply ij).aemeasurable hg.aestronglyMeasurable]
  rw [heval c₀ f₀ hf₀, heval c₁ f₁ hf₁, heval c₂ f₂ hf₂]

private lemma integral_last_two_inverseWishartMeasure_one {q : ℕ} {p : ℝ}
    (hp : ((q + 2 : ℕ) : ℝ) + 3 < p) :
    let i₀ : Fin (q + 2) := Fin.castSucc (Fin.last q)
    let i₁ : Fin (q + 2) := Fin.last (q + 1)
    (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ),
        (B₀.1 i₁ i₀) ^ 2 ∂inverseWishartMeasure p 1) =
        1 / ((p - ((q + 2 : ℕ) : ℝ)) * (p - ((q + 2 : ℕ) : ℝ) - 1) *
          (p - ((q + 2 : ℕ) : ℝ) - 3)) ∧
      (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ),
          B₀.1 i₁ i₁ * B₀.1 i₀ i₀ ∂inverseWishartMeasure p 1) =
        (p - ((q + 2 : ℕ) : ℝ) - 2) / ((p - ((q + 2 : ℕ) : ℝ)) *
          (p - ((q + 2 : ℕ) : ℝ) - 1) * (p - ((q + 2 : ℕ) : ℝ) - 3)) := by
  dsimp only
  set i₀ : Fin (q + 2) := Fin.castSucc (Fin.last q)
  set i₁ : Fin (q + 2) := Fin.last (q + 1)
  have hn' : ((q + 2 : ℕ) : ℝ) - 1 < p := by linarith
  let _ : ∀ ij : lowerTriangle (q + 2),
      IsProbabilityMeasure (bartlettCoordinateMeasure (p := q + 2) p ij) :=
    fun ij ↦ isProbabilityMeasure_bartlettCoordinateMeasure hn' ij
  set μ := Measure.pi (bartlettCoordinateMeasure (p := q + 2) p)
  let Φ : (lowerTriangle (q + 2) → ℝ) →
      selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) :=
    fun x ↦ symmetricInv (lowerTriangleGram (q + 2) x)
  have hΦ : Measurable Φ := measurable_symmetricInv.comp (measurable_lowerTriangleGram _)
  have hIW : inverseWishartMeasure p (1 : Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) = μ.map Φ := by
    rw [inverseWishartMeasure_def, inv_one,
      nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hn',
      Measure.map_map measurable_symmetricInv (measurable_lowerTriangleGram _)]; rfl
  have hlt : i₀ < i₁ := Fin.castSucc_lt_last (Fin.last q)
  set c₀ : lowerTriangle (q + 2) := ⟨(i₀, i₀), le_rfl⟩
  set c₁ : lowerTriangle (q + 2) := ⟨(i₁, i₁), le_rfl⟩
  set c₂ : lowerTriangle (q + 2) := ⟨(i₁, i₀), hlt.le⟩
  have h01 : c₀ ≠ c₁ := fun h ↦ hlt.ne (congrArg (fun c : lowerTriangle (q + 2) ↦ c.1.1) h)
  have h02 : c₀ ≠ c₂ := fun h ↦ hlt.ne (congrArg (fun c : lowerTriangle (q + 2) ↦ c.1.1) h)
  have h12 : c₁ ≠ c₂ := fun h ↦ hlt.ne' (congrArg (fun c : lowerTriangle (q + 2) ↦ c.1.2) h)
  have hpos : ∀ᵐ x ∂μ, x ∈ posDiagLowerRegion (q + 2) :=
    ae_iff.2 pi_bartlettCoordinateMeasure_compl_posDiagLowerRegion
  have hi₀_val : (i₀.1 : ℝ) = q := by simp [i₀]
  have hi₁_val : (i₁.1 : ℝ) = (q : ℝ) + 1 := by simp [i₁]
  have h_int_c₀ : ∫ t : ℝ, (t ^ 2)⁻¹ ∂bartlettCoordinateMeasure p c₀ =
      1 / (p - ((q + 2 : ℕ) : ℝ)) := by
    rw [integral_inv_sq_bartlettCoordinateMeasure_diag hn' i₀
      (by rw [hi₀_val]; push_cast at hp; linarith), hi₀_val]; push_cast; ring
  have h_int_c₁ : ∫ t : ℝ, (t ^ 2)⁻¹ ∂bartlettCoordinateMeasure p c₁ =
      1 / (p - ((q + 2 : ℕ) : ℝ) - 1) := by
    rw [integral_inv_sq_bartlettCoordinateMeasure_diag hn' i₁
      (by rw [hi₁_val]; push_cast at hp; linarith), hi₁_val]; push_cast; ring
  have h_int_c₁_sq : ∫ t : ℝ, ((t ^ 2)⁻¹) ^ 2 ∂bartlettCoordinateMeasure p c₁ =
      1 / ((p - ((q + 2 : ℕ) : ℝ) - 1) * (p - ((q + 2 : ℕ) : ℝ) - 3)) := by
    rw [integral_sq_inv_sq_bartlettCoordinateMeasure_diag hn' i₁
      (by rw [hi₁_val]; push_cast at hp; linarith), hi₁_val]; push_cast; ring
  have h_int_c₂ : ∫ t : ℝ, t ^ 2 ∂bartlettCoordinateMeasure p c₂ = 1 := by
    rw [bartlettCoordinateMeasure_of_ne p (show c₂.1.1 ≠ c₂.1.2 from hlt.ne'),
      integral_sq_gaussianReal 0 1]; norm_num
  have hmeas_inv_sq : Measurable fun t : ℝ ↦ (t ^ 2)⁻¹ := by fun_prop
  have hmeas_sq10 : Measurable
      (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        (B₀.1 i₁ i₀) ^ 2) := (selfAdjoint.measurable_coe_apply i₁ i₀).pow_const 2
  have hmeas_prod10 : Measurable
      (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ) ↦
        B₀.1 i₁ i₁ * B₀.1 i₀ i₀) :=
    (selfAdjoint.measurable_coe_apply i₁ i₁).mul (selfAdjoint.measurable_coe_apply i₀ i₀)
  have h1 : (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin (q + 2)) (Fin (q + 2)) ℝ),
        (B₀.1 i₁ i₀) ^ 2 ∂inverseWishartMeasure p 1) =
      1 / ((p - ((q + 2 : ℕ) : ℝ)) * (p - ((q + 2 : ℕ) : ℝ) - 1) *
        (p - ((q + 2 : ℕ) : ℝ) - 3)) := by
    rw [hIW, integral_map hΦ.aemeasurable hmeas_sq10.aestronglyMeasurable]
    have hae1 : (fun x : lowerTriangle (q + 2) → ℝ ↦ ((Φ x).1 i₁ i₀) ^ 2)
        =ᵐ[μ] fun x ↦ (x c₀ ^ 2)⁻¹ * ((x c₁ ^ 2)⁻¹) ^ 2 * (x c₂) ^ 2 := by
      filter_upwards [hpos] with x hx
      simpa [Φ, coe_symmetricInv, c₀, c₁, c₂, i₀, i₁] using
        (inv_coe_lowerTriangleGram_last_two_relations hx).1
    rw [integral_congr_ae hae1,
      integral_prod_three_bartlettCoordinateMeasure hn' h01 h02 h12
        (fun t ↦ (t ^ 2)⁻¹) (fun t ↦ ((t ^ 2)⁻¹) ^ 2) (fun t ↦ t ^ 2)
        hmeas_inv_sq (hmeas_inv_sq.pow_const 2) (by fun_prop),
      h_int_c₀, h_int_c₁_sq, h_int_c₂]
    simp only [one_div, mul_one, ← mul_inv, mul_assoc]
  refine ⟨h1, ?_⟩
  have h1_pull : (∫ x : lowerTriangle (q + 2) → ℝ, ((Φ x).1 i₁ i₀) ^ 2 ∂μ) =
        1 / ((p - ((q + 2 : ℕ) : ℝ)) * (p - ((q + 2 : ℕ) : ℝ) - 1) *
          (p - ((q + 2 : ℕ) : ℝ) - 3)) := by
    rw [← h1, hIW, integral_map hΦ.aemeasurable hmeas_sq10.aestronglyMeasurable]
  rw [hIW, integral_map hΦ.aemeasurable hmeas_prod10.aestronglyMeasurable]
  have hae2 : (fun x : lowerTriangle (q + 2) → ℝ ↦
        (Φ x).1 i₁ i₁ * (Φ x).1 i₀ i₀ - ((Φ x).1 i₁ i₀) ^ 2)
      =ᵐ[μ] fun x ↦ (x c₀ ^ 2)⁻¹ * (x c₁ ^ 2)⁻¹ * (fun _ : ℝ ↦ (1 : ℝ)) (x c₂) := by
    filter_upwards [hpos] with x hx
    have hrel := (inv_coe_lowerTriangleGram_last_two_relations hx).2
    simp only [Φ, coe_symmetricInv, c₀, c₁, i₀, i₁, mul_one] at hrel ⊢; linarith
  have hint_prod : Integrable (fun x : lowerTriangle (q + 2) → ℝ ↦
      (Φ x).1 i₁ i₁ * (Φ x).1 i₀ i₀) μ := by
    have h := integrable_diag_mul_diag_inverseWishartMeasure_one hp i₁ i₀; rw [hIW] at h
    exact (integrable_map_measure hmeas_prod10.aestronglyMeasurable hΦ.aemeasurable).1 h
  have hint_sq : Integrable (fun x : lowerTriangle (q + 2) → ℝ ↦ ((Φ x).1 i₁ i₀) ^ 2) μ := by
    have h := integrable_entry_sq_inverseWishartMeasure_one hp i₁ i₀; rw [hIW] at h
    exact (integrable_map_measure hmeas_sq10.aestronglyMeasurable hΦ.aemeasurable).1 h
  have hsub_int := integral_sub hint_prod hint_sq
  rw [integral_congr_ae hae2,
    integral_prod_three_bartlettCoordinateMeasure hn' h01 h02 h12
      (fun t ↦ (t ^ 2)⁻¹) (fun t ↦ (t ^ 2)⁻¹) (fun _ ↦ 1)
      hmeas_inv_sq hmeas_inv_sq measurable_const,
    h_int_c₀, h_int_c₁, integral_const, probReal_univ, smul_eq_mul, mul_one, mul_one,
    h1_pull] at hsub_int
  have hne0 : p - ((q + 2 : ℕ) : ℝ) ≠ 0 := by linarith
  have hne1 : p - ((q + 2 : ℕ) : ℝ) - 1 ≠ 0 := by linarith
  have hne3 : p - ((q + 2 : ℕ) : ℝ) - 3 ≠ 0 := by linarith
  calc (∫ x : lowerTriangle (q + 2) → ℝ, (Φ x).1 i₁ i₁ * (Φ x).1 i₀ i₀ ∂μ)
      = 1 / (p - ((q + 2 : ℕ) : ℝ)) * (1 / (p - ((q + 2 : ℕ) : ℝ) - 1)) +
          1 / ((p - ((q + 2 : ℕ) : ℝ)) * (p - ((q + 2 : ℕ) : ℝ) - 1) *
            (p - ((q + 2 : ℕ) : ℝ) - 3)) := by linarith
    _ = (p - ((q + 2 : ℕ) : ℝ) - 2) / ((p - ((q + 2 : ℕ) : ℝ)) *
          (p - ((q + 2 : ℕ) : ℝ) - 1) * (p - ((q + 2 : ℕ) : ℝ) - 3)) := by
        field_simp [hne0, hne1, hne3]; ring

/-! ### 4. Swap invariance and general off-diagonal second moments -/

private lemma integral_entry_pair_swap_eq {n : ℕ} {p : ℝ} (φ : ℝ → ℝ → ℝ)
    (hφ : Measurable (Function.uncurry φ)) (u v a b c d : Fin n) :
    (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        φ (B₀.1 a b) (B₀.1 c d) ∂inverseWishartMeasure p 1) =
      ∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        φ (B₀.1 (Equiv.swap u v a) (Equiv.swap u v b))
          (B₀.1 (Equiv.swap u v c) (Equiv.swap u v d)) ∂inverseWishartMeasure p 1 := by
  set C : Matrix.GeneralLinearGroup (Fin n) ℝ := Matrix.GeneralLinearGroup.swap ℝ u v
  have horth : (C : Matrix (Fin n) (Fin n) ℝ) * (C : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
    simp only [C, Matrix.GeneralLinearGroup.val_swap, Matrix.transpose_swap, Matrix.swap_mul_self]
  have hmap : (inverseWishartMeasure p (1 : Matrix (Fin n) (Fin n) ℝ)).map
      (Matrix.GeneralLinearGroup.symmetricCongruence C) = inverseWishartMeasure p 1 := by
    rw [map_symmetricCongruence_inverseWishartMeasure, Matrix.mul_one, horth]
  have hmeasC : Measurable (Matrix.GeneralLinearGroup.symmetricCongruence C) :=
    (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable
  have hmeas_g : Measurable
      (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦ φ (B₀.1 a b) (B₀.1 c d)) :=
    hφ.comp ((selfAdjoint.measurable_coe_apply a b).prodMk (selfAdjoint.measurable_coe_apply c d))
  have h := integral_map (μ := inverseWishartMeasure p (1 : Matrix (Fin n) (Fin n) ℝ))
    (φ := Matrix.GeneralLinearGroup.symmetricCongruence C)
    (f := fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦ φ (B₀.1 a b) (B₀.1 c d))
    hmeasC.aemeasurable hmeas_g.aestronglyMeasurable
  rw [hmap] at h
  refine h.trans (congrArg (integral (inverseWishartMeasure p 1)) (funext fun B₀ ↦ ?_))
  have hswap (x y : Fin n) :
      (Matrix.GeneralLinearGroup.symmetricCongruence C B₀).1 x y =
        B₀.1 (Equiv.swap u v x) (Equiv.swap u v y) := by
    rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
      Matrix.GeneralLinearGroup.val_swap, Matrix.transpose_swap, Matrix.swap,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]; simp
  rw [hswap a b, hswap c d]

/-- For `(n : ℝ) + 3 < p` and `i ≠ j` in `Fin n`, the off-diagonal entry squared `(B₀ i j) ^ 2` has
expectation `1 / ((p - n) * (p - n - 1) * (p - n - 3))` under `inverseWishartMeasure p 1`. -/
theorem integral_offDiag_sq_inverseWishartMeasure_one {n : ℕ} {p : ℝ}
    (hp : (n : ℝ) + 3 < p) {i j : Fin n} (hij : i ≠ j) :
    (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        ((B₀ : Matrix (Fin n) (Fin n) ℝ) i j) ^ 2 ∂inverseWishartMeasure p 1) =
      1 / ((p - (n : ℝ)) * (p - (n : ℝ) - 1) * (p - (n : ℝ) - 3)) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by
    have : 2 ≤ n := by
      by_contra h; exact hij (@Subsingleton.elim _ (Fin.subsingleton_iff_le_one.2 (by omega)) i j)
    omega⟩
  set i₀ : Fin (q + 2) := Fin.castSucc (Fin.last q)
  set i₁ : Fin (q + 2) := Fin.last (q + 1)
  set j' : Fin (q + 2) := Equiv.swap i i₁ j
  have hj'1 : j' ≠ i₁ := fun h ↦ hij.symm (by simpa [j'] using congrArg (Equiv.swap i i₁) h)
  have h01 : i₀ ≠ i₁ := Fin.ne_of_lt (Fin.castSucc_lt_last (Fin.last q))
  have hstep1 := integral_entry_pair_swap_eq (p := p) (fun x _ ↦ x ^ 2)
    (measurable_fst.pow_const 2) i i₁ i j i j
  simp only [Equiv.swap_apply_left] at hstep1
  have hstep2 := integral_entry_pair_swap_eq (p := p) (fun x _ ↦ x ^ 2)
    (measurable_fst.pow_const 2) j' i₀ i₁ j' i₁ j'
  rw [Equiv.swap_apply_of_ne_of_ne hj'1.symm h01.symm, Equiv.swap_apply_left] at hstep2
  exact hstep1.trans (hstep2.trans (integral_last_two_inverseWishartMeasure_one hp).1)

/-- For `(n : ℝ) + 3 < p` and `i ≠ j` in `Fin n`, the product `B₀ i i * B₀ j j` of two distinct
diagonal entries has expectation `(p - n - 2) / ((p - n) * (p - n - 1) * (p - n - 3))` under
`inverseWishartMeasure p 1`. -/
theorem integral_diag_mul_diag_of_ne_inverseWishartMeasure_one {n : ℕ} {p : ℝ}
    (hp : (n : ℝ) + 3 < p) {i j : Fin n} (hij : i ≠ j) :
    (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        (B₀ : Matrix (Fin n) (Fin n) ℝ) i i * (B₀ : Matrix (Fin n) (Fin n) ℝ) j j
        ∂inverseWishartMeasure p 1) =
      (p - (n : ℝ) - 2) / ((p - (n : ℝ)) * (p - (n : ℝ) - 1) * (p - (n : ℝ) - 3)) := by
  obtain ⟨q, rfl⟩ : ∃ q, n = q + 2 := ⟨n - 2, by
    have : 2 ≤ n := by
      by_contra h; exact hij (@Subsingleton.elim _ (Fin.subsingleton_iff_le_one.2 (by omega)) i j)
    omega⟩
  set i₀ : Fin (q + 2) := Fin.castSucc (Fin.last q)
  set i₁ : Fin (q + 2) := Fin.last (q + 1)
  set j' : Fin (q + 2) := Equiv.swap i i₁ j
  have hj'1 : j' ≠ i₁ := fun h ↦ hij.symm (by simpa [j'] using congrArg (Equiv.swap i i₁) h)
  have h01 : i₀ ≠ i₁ := Fin.ne_of_lt (Fin.castSucc_lt_last (Fin.last q))
  have hstep1 := integral_entry_pair_swap_eq (p := p) (fun x y ↦ x * y)
    (measurable_fst.mul measurable_snd) i i₁ i i j j
  simp only [Equiv.swap_apply_left] at hstep1
  have hstep2 := integral_entry_pair_swap_eq (p := p) (fun x y ↦ x * y)
    (measurable_fst.mul measurable_snd) j' i₀ i₁ i₁ j' j'
  rw [Equiv.swap_apply_of_ne_of_ne hj'1.symm h01.symm, Equiv.swap_apply_left] at hstep2
  exact hstep1.trans (hstep2.trans (integral_last_two_inverseWishartMeasure_one hp).2)

/-! ### 5. Exact trace second moments under `inverseWishartMeasure` and `HasGaussianRows` -/

private lemma sum_sum_ite_eq {n : ℕ} (d c : ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, if i = j then d else c) =
      (n : ℝ) * d + (n : ℝ) * ((n : ℝ) - 1) * c := by
  have hrow (i : Fin n) : (∑ j : Fin n, if i = j then d else c) = (n : ℝ) * c + (d - c) := by
    have hsplit : ∀ j : Fin n, (if i = j then d else c) = c + if j = i then d - c else 0 := by
      intro j; by_cases hij : i = j <;> simp [hij, ne_comm]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq' Finset.univ i]; simp
  simp_rw [hrow]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma fun_sq_trace_eq_sum {n : ℕ} :
    (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        ((B₀ : Matrix (Fin n) (Fin n) ℝ).trace) ^ 2) =
      fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        ∑ i : Fin n, ∑ j : Fin n, B₀.1 i i * B₀.1 j j := by
  ext B₀; simp only [Matrix.trace, Matrix.diag, sq, Finset.sum_mul_sum]

private lemma integrable_sq_trace_inverseWishartMeasure_one {n : ℕ} {p : ℝ}
    (hp : (n : ℝ) + 3 < p) :
    Integrable (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      ((B₀ : Matrix (Fin n) (Fin n) ℝ).trace) ^ 2) (inverseWishartMeasure p 1) := by
  rw [fun_sq_trace_eq_sum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_diag_mul_diag_inverseWishartMeasure_one hp i j

/-- For `(n : ℝ) + 3 < p`, the expected squared trace of a standard inverse-Wishart matrix is
`n * (n * p - n^2 - 2 * n + 2) / ((p - n) * (p - n - 1) * (p - n - 3))`. -/
theorem integral_sq_trace_inverseWishartMeasure_one {n : ℕ} {p : ℝ} (hp : (n : ℝ) + 3 < p) :
    (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        ((B₀ : Matrix (Fin n) (Fin n) ℝ).trace) ^ 2 ∂inverseWishartMeasure p 1) =
      (n : ℝ) * ((n : ℝ) * p - (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) /
        ((p - (n : ℝ)) * (p - (n : ℝ) - 1) * (p - (n : ℝ) - 3)) := by
  rw [fun_sq_trace_eq_sum, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_diag_mul_diag_inverseWishartMeasure_one hp i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_diag_mul_diag_inverseWishartMeasure_one hp _ j]
  have hterm (i j : Fin n) :
      (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
          B₀.1 i i * B₀.1 j j ∂inverseWishartMeasure p 1) =
        if i = j then 1 / ((p - (n : ℝ) - 1) * (p - (n : ℝ) - 3))
        else (p - (n : ℝ) - 2) / ((p - (n : ℝ)) * (p - (n : ℝ) - 1) * (p - (n : ℝ) - 3)) := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, ← sq]
      exact (integrable_and_integral_diag_sq_inverseWishartMeasure_one hp i).2
    · simp only [hij, ↓reduceIte]
      exact integral_diag_mul_diag_of_ne_inverseWishartMeasure_one hp hij
  simp_rw [hterm, sum_sum_ite_eq]
  have hne0 : p - (n : ℝ) ≠ 0 := by linarith
  have hne1 : p - (n : ℝ) - 1 ≠ 0 := by linarith
  have hne3 : p - (n : ℝ) - 3 ≠ 0 := by linarith
  field_simp [hne0, hne1, hne3]; ring

private lemma fun_trace_sq_eq_sum {n : ℕ} :
    (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        ((B₀ : Matrix (Fin n) (Fin n) ℝ) ^ 2).trace) =
      fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
        ∑ i : Fin n, ∑ j : Fin n, (B₀.1 i j) ^ 2 := by
  ext B₀
  have hsymm : B₀.1ᵀ = B₀.1 := by
    have h := selfAdjoint.mem_iff.1 B₀.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  simp only [Matrix.trace, Matrix.diag, sq, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.transpose_apply B₀.1 i j, hsymm]

private lemma integrable_trace_sq_inverseWishartMeasure_one {n : ℕ} {p : ℝ}
    (hp : (n : ℝ) + 3 < p) :
    Integrable (fun B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦
      ((B₀ : Matrix (Fin n) (Fin n) ℝ) ^ 2).trace) (inverseWishartMeasure p 1) := by
  rw [fun_trace_sq_eq_sum]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_entry_sq_inverseWishartMeasure_one hp i j

/-- For `(n : ℝ) + 3 < p`, the expected trace of the square of a standard inverse-Wishart matrix is
`n * (p - 1) / ((p - n) * (p - n - 1) * (p - n - 3))`. -/
theorem integral_trace_sq_inverseWishartMeasure_one {n : ℕ} {p : ℝ} (hp : (n : ℝ) + 3 < p) :
    (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
        ((B₀ : Matrix (Fin n) (Fin n) ℝ) ^ 2).trace ∂inverseWishartMeasure p 1) =
      (n : ℝ) * (p - 1) / ((p - (n : ℝ)) * (p - (n : ℝ) - 1) * (p - (n : ℝ) - 3)) := by
  rw [fun_trace_sq_eq_sum, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      integrable_entry_sq_inverseWishartMeasure_one hp i j]
  simp_rw [integral_finsetSum Finset.univ fun j _ ↦
    integrable_entry_sq_inverseWishartMeasure_one hp _ j]
  have hterm (i j : Fin n) :
      (∫ B₀ : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ),
          (B₀.1 i j) ^ 2 ∂inverseWishartMeasure p 1) =
        if i = j then 1 / ((p - (n : ℝ) - 1) * (p - (n : ℝ) - 3))
        else 1 / ((p - (n : ℝ)) * (p - (n : ℝ) - 1) * (p - (n : ℝ) - 3)) := by
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      exact (integrable_and_integral_diag_sq_inverseWishartMeasure_one hp i).2
    · simp only [hij, ↓reduceIte]
      exact integral_offDiag_sq_inverseWishartMeasure_one hp hij
  simp_rw [hterm, sum_sum_ite_eq]
  have hne0 : p - (n : ℝ) ≠ 0 := by linarith
  have hne1 : p - (n : ℝ) - 1 ≠ 0 := by linarith
  have hne3 : p - (n : ℝ) - 3 ≠ 0 := by linarith
  field_simp [hne0, hne1, hne3]; ring

private lemma transpose_mul_mul_eq_one_of_mul_transpose_eq_inv' {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) {C : Matrix.GeneralLinearGroup (Fin n) ℝ}
    (hC : (C : Matrix (Fin n) (Fin n) ℝ) * (C : Matrix (Fin n) (Fin n) ℝ)ᵀ = S⁻¹) :
    (C : Matrix (Fin n) (Fin n) ℝ)ᵀ * S * (C : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  set M : Matrix (Fin n) (Fin n) ℝ := (C : Matrix (Fin n) (Fin n) ℝ)
  have hMdet : IsUnit M.det := isUnit_iff_ne_zero.2 (Matrix.GeneralLinearGroup.det_ne_zero C)
  have hMt : IsUnit Mᵀ.det := by rwa [Matrix.det_transpose]
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit
  have hSeq : S = (M * Mᵀ)⁻¹ := by rw [hC, Matrix.nonsing_inv_nonsing_inv S hSdet]
  rw [hSeq, Matrix.mul_inv_rev, ← Matrix.mul_assoc Mᵀ (Mᵀ)⁻¹ M⁻¹,
    Matrix.mul_nonsing_inv Mᵀ hMt, Matrix.one_mul, Matrix.nonsing_inv_mul M hMdet]

private lemma integrable_and_expect_of_symmCongr_invariant {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hX : HasGaussianRows P X S) (hS : S.PosDef) (hnp : n ≤ p)
    {F G : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) → ℝ}
    (hF : Measurable F) (hG_int : Integrable G (inverseWishartMeasure (p : ℝ) 1))
    (hinv : ∀ (C : Matrix.GeneralLinearGroup (Fin n) ℝ),
      (C : Matrix (Fin n) (Fin n) ℝ) * (C : Matrix (Fin n) (Fin n) ℝ)ᵀ = S⁻¹ →
      ∀ B₀, F (Matrix.GeneralLinearGroup.symmetricCongruence C B₀) = G B₀) :
    Integrable (fun ω ↦ F (symmetricInv (wishartGram (matrixRow (X ω))))) P ∧
      (∫ ω, F (symmetricInv (wishartGram (matrixRow (X ω)))) ∂P) =
        ∫ B₀, G B₀ ∂inverseWishartMeasure (p : ℝ) 1 := by
  have hlaw := hX.hasLaw_inverseWishartMeasure hS hnp
  obtain ⟨C, hC⟩ := hS.inv.exists_generalLinearGroup_mul_transpose_eq
  have hmap : inverseWishartMeasure (p : ℝ) S⁻¹ =
      (inverseWishartMeasure (p : ℝ) (1 : Matrix (Fin n) (Fin n) ℝ)).map
        (Matrix.GeneralLinearGroup.symmetricCongruence C) := by
    rw [map_symmetricCongruence_inverseWishartMeasure, Matrix.mul_one, hC]
  have hmeasC : Measurable (Matrix.GeneralLinearGroup.symmetricCongruence C) :=
    (Matrix.GeneralLinearGroup.symmetricCongruence C).continuous.measurable
  have hcomp : F ∘ Matrix.GeneralLinearGroup.symmetricCongruence C = G := funext (hinv C hC)
  have hint_S : Integrable F (inverseWishartMeasure (p : ℝ) S⁻¹) := by
    rw [hmap]
    refine (integrable_map_measure hF.aestronglyMeasurable hmeasC.aemeasurable).2 ?_
    rwa [hcomp]
  refine ⟨?_, ?_⟩
  · rw [← hlaw.map_eq] at hint_S
    exact (integrable_map_measure hF.aestronglyMeasurable hlaw.aemeasurable).1 hint_S
  · change (∫ ω, (F ∘ fun ω ↦ symmetricInv (wishartGram (matrixRow (X ω)))) ω ∂P) = _
    rw [hlaw.integral_comp hF.aestronglyMeasurable, hmap,
      integral_map hmeasC.aemeasurable hF.aestronglyMeasurable]
    exact congrArg (integral (inverseWishartMeasure (p : ℝ) 1)) hcomp

/-- Under `HasGaussianRows P X S` with `S.PosDef` and `n + 3 < p`, `((S * (Xᵀ X)⁻¹).trace) ^ 2` is
integrable and has expectation
`n * (n * p - n^2 - 2 * n + 2) / ((p - n) * (p - n - 1) * (p - n - 3))`. -/
theorem integrable_and_expect_sq_trace_cov_mul_inv_gram {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hX : HasGaussianRows P X S) (hS : S.PosDef)
    (hp : n + 3 < p) :
    Integrable (fun ω ↦ ((S * ((X ω)ᵀ * X ω)⁻¹).trace) ^ 2) P ∧
      (∫ ω, ((S * ((X ω)ᵀ * X ω)⁻¹).trace) ^ 2 ∂P) =
        (n : ℝ) * ((n : ℝ) * (p : ℝ) - (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) /
          (((p : ℝ) - n) * ((p : ℝ) - n - 1) * ((p : ℝ) - n - 3)) := by
  have hpR : (n : ℝ) + 3 < p := by exact_mod_cast hp
  have hcont_B : Continuous
      (fun B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦ S * B.1) :=
    (LinearMap.mulLeft ℝ S ∘ₗ
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)).subtype).toContinuousLinearMap.continuous
  have htrans := integrable_and_expect_of_symmCongr_invariant hX hS (by omega)
    (F := fun B ↦ ((S * B.1).trace) ^ 2) (G := fun B₀ ↦ (B₀.1.trace) ^ 2)
    (((hcont_B.matrix_trace).pow 2).measurable)
    (integrable_sq_trace_inverseWishartMeasure_one hpR) fun C hC B₀ ↦ by
      have h1 := transpose_mul_mul_eq_one_of_mul_transpose_eq_inv' hS hC
      change ((S * (Matrix.GeneralLinearGroup.symmetricCongruence C B₀ :
        Matrix (Fin n) (Fin n) ℝ)).trace) ^ 2 = _
      rw [Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply,
        ← Matrix.mul_assoc S, Matrix.trace_mul_cycle S, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  simpa only [coe_symmetricInv, coe_wishartGram_matrixRow,
    integral_sq_trace_inverseWishartMeasure_one hpR] using htrans

/-- Exact formula for `E[tr(S (Xᵀ X)⁻¹)²]` under `HasGaussianRows P X S` (`S.PosDef`,
`n + 3 < p`). -/
theorem expect_sq_trace_cov_mul_inv_gram {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hX : HasGaussianRows P X S) (hS : S.PosDef)
    (hp : n + 3 < p) :
    (∫ ω, ((S * ((X ω)ᵀ * X ω)⁻¹).trace) ^ 2 ∂P) =
      (n : ℝ) * ((n : ℝ) * (p : ℝ) - (n : ℝ) ^ 2 - 2 * (n : ℝ) + 2) /
        (((p : ℝ) - n) * ((p : ℝ) - n - 1) * ((p : ℝ) - n - 3)) :=
  (integrable_and_expect_sq_trace_cov_mul_inv_gram hX hS hp).2

/-- Under `HasGaussianRows P X S` with `S.PosDef` and `n + 3 < p`, `((S * (Xᵀ X)⁻¹) ^ 2).trace` is
integrable and has expectation `n * (p - 1) / ((p - n) * (p - n - 1) * (p - n - 3))`. -/
theorem integrable_and_expect_trace_sq_cov_mul_inv_gram {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hX : HasGaussianRows P X S) (hS : S.PosDef)
    (hp : n + 3 < p) :
    Integrable (fun ω ↦ ((S * ((X ω)ᵀ * X ω)⁻¹) ^ 2).trace) P ∧
      (∫ ω, ((S * ((X ω)ᵀ * X ω)⁻¹) ^ 2).trace ∂P) =
        (n : ℝ) * ((p : ℝ) - 1) /
          (((p : ℝ) - n) * ((p : ℝ) - n - 1) * ((p : ℝ) - n - 3)) := by
  have hpR : (n : ℝ) + 3 < p := by exact_mod_cast hp
  have hcont_B : Continuous
      (fun B : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ) ↦ S * B.1) :=
    (LinearMap.mulLeft ℝ S ∘ₗ
      (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) ℝ)).subtype).toContinuousLinearMap.continuous
  have htrans := integrable_and_expect_of_symmCongr_invariant hX hS (by omega)
    (F := fun B ↦ ((S * B.1) ^ 2).trace) (G := fun B₀ ↦ (B₀.1 ^ 2).trace)
    (((hcont_B.pow 2).matrix_trace).measurable)
    (integrable_trace_sq_inverseWishartMeasure_one hpR) fun C hC B₀ ↦ by
      set M : Matrix (Fin n) (Fin n) ℝ := (C : Matrix (Fin n) (Fin n) ℝ)
      have h1 := transpose_mul_mul_eq_one_of_mul_transpose_eq_inv' hS hC
      change ((S * (Matrix.GeneralLinearGroup.symmetricCongruence C B₀ :
        Matrix (Fin n) (Fin n) ℝ)) ^ 2).trace = _
      rw [sq, sq, Matrix.GeneralLinearGroup.coe_symmetricCongruence_apply]
      have hmid : (S * (M * B₀.1 * Mᵀ)) * (S * (M * B₀.1 * Mᵀ)) =
          S * M * (B₀.1 * (Mᵀ * S * M) * B₀.1 * Mᵀ) := by simp only [Matrix.mul_assoc]
      rw [hmid, h1, Matrix.mul_one, Matrix.trace_mul_comm (S * M),
        Matrix.mul_assoc (B₀.1 * B₀.1) Mᵀ (S * M), ← Matrix.mul_assoc Mᵀ S M, h1, Matrix.mul_one]
  simpa only [coe_symmetricInv, coe_wishartGram_matrixRow,
    integral_trace_sq_inverseWishartMeasure_one hpR] using htrans

/-- Exact formula for `E[tr((S (Xᵀ X)⁻¹)²)]` under `HasGaussianRows P X S` (`S.PosDef`,
`n + 3 < p`). -/
theorem expect_trace_sq_cov_mul_inv_gram {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p n : ℕ} {X : Ω → Matrix (Fin p) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hX : HasGaussianRows P X S) (hS : S.PosDef)
    (hp : n + 3 < p) :
    (∫ ω, ((S * ((X ω)ᵀ * X ω)⁻¹) ^ 2).trace ∂P) =
      (n : ℝ) * ((p : ℝ) - 1) /
        (((p : ℝ) - n) * ((p : ℝ) - n - 1) * ((p : ℝ) - n - 3)) :=
  (integrable_and_expect_trace_sq_cov_mul_inv_gram hX hS hp).2

/-! ### 6. Proposition 1 Equations (3) and (4): Asymptotic expansions -/

private lemma isBigO_of_eventually_quadratic_div (n : ℕ) {f : ℕ → ℝ} (A B C : ℝ)
    (hf : ∀ p : ℕ, n + 3 < p →
      f p = (A * (p : ℝ) ^ 2 + B * (p : ℝ) + C) /
        ((((p : ℝ) - n) * ((p : ℝ) - n - 1) * ((p : ℝ) - n - 3)) * (p : ℝ) ^ 2)) :
    f =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨8 * (|A| + |B| + |C|), ?_⟩
  filter_upwards [eventually_ge_atTop (2 * (n + 3) + 1)] with p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hhalf : (p : ℝ) / 2 ≤ (p : ℝ) - n - 3 := by
    have : (2 * (n + 3) : ℝ) ≤ p := by exact_mod_cast (show 2 * (n + 3) ≤ p by omega)
    linarith
  set D : ℝ := ((p : ℝ) - n) * ((p : ℝ) - n - 1) * ((p : ℝ) - n - 3)
  have hpos : (0 : ℝ) ≤ (p : ℝ) / 2 := by linarith
  have h12 : ((p : ℝ) / 2) * ((p : ℝ) / 2) ≤ ((p : ℝ) - n) * ((p : ℝ) - n - 1) :=
    mul_le_mul (by linarith) (by linarith) hpos (by linarith)
  have hD : ((p : ℝ) / 2) ^ 3 ≤ D := by
    calc ((p : ℝ) / 2) ^ 3 = ((p : ℝ) / 2) * ((p : ℝ) / 2) * ((p : ℝ) / 2) := by ring
      _ ≤ D := mul_le_mul h12 hhalf hpos (le_trans (mul_nonneg hpos hpos) h12)
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hnum : |A * (p : ℝ) ^ 2 + B * (p : ℝ) + C| ≤ (|A| + |B| + |C|) * (p : ℝ) ^ 2 := by
    have hp_sq : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    have h1_sq : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
    calc |A * (p : ℝ) ^ 2 + B * (p : ℝ) + C|
        ≤ |A * (p : ℝ) ^ 2| + |B * (p : ℝ)| + |C| := by
          linarith [abs_add_le (A * (p : ℝ) ^ 2 + B * (p : ℝ)) C,
            abs_add_le (A * (p : ℝ) ^ 2) (B * (p : ℝ))]
      _ = |A| * (p : ℝ) ^ 2 + |B| * (p : ℝ) + |C| * 1 := by
          rw [abs_mul, abs_mul, abs_of_pos (sq_pos_of_pos hp0), abs_of_pos hp0, mul_one]
      _ ≤ (|A| + |B| + |C|) * (p : ℝ) ^ 2 := by
          nlinarith [abs_nonneg A, abs_nonneg B, abs_nonneg C]
  rw [hf p (by omega), Real.norm_eq_abs, Real.norm_of_nonneg (by positivity),
    abs_div, abs_of_pos (mul_pos hD0 (by positivity))]
  calc |A * (p : ℝ) ^ 2 + B * (p : ℝ) + C| / (D * (p : ℝ) ^ 2)
      ≤ ((|A| + |B| + |C|) * (p : ℝ) ^ 2) / (((p : ℝ) / 2) ^ 3 * (p : ℝ) ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul_of_nonneg_right hD (by positivity))
    _ = 8 * (|A| + |B| + |C|) * ((p : ℝ) ^ 3)⁻¹ := by
        have hp_ne : (p : ℝ) ≠ 0 := hp0.ne'; field_simp [hp_ne]; ring

/-- **Proposition 1, Equation (3)** (`sn-article.tex` line 150): For a sequence of `p × n`
matrices `X p` with independent centered Gaussian rows of positive-definite covariance `S`,
`E[tr(S (Xᵀ X)⁻¹)²] = n² / p² + O(p⁻³)` as `p → ∞`. -/
theorem prop1_eq3_isBigO_expect_sq_trace_cov_mul_inv_gram {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ} (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦ (∫ ω, ((S * ((X p ω)ᵀ * X p ω)⁻¹).trace) ^ 2 ∂P p) - (n : ℝ) ^ 2 / (p : ℝ) ^ 2)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹) := by
  refine isBigO_of_eventually_quadratic_div n ((n : ℝ) ^ 2 * (2 * (n : ℝ) + 2) + 2 * (n : ℝ))
    (-(n : ℝ) ^ 2 * (3 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 3))
    ((n : ℝ) ^ 3 * ((n : ℝ) + 1) * ((n : ℝ) + 3)) fun p hp ↦ ?_
  have hpR : (n : ℝ) + 3 < p := by exact_mod_cast hp
  rw [expect_sq_trace_cov_mul_inv_gram (hX p) hS hp,
    div_sub_div _ _ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne'
      (sq_pos_of_pos (by linarith)).ne']
  congr 1; ring

/-- **Proposition 1, Equation (4)** (`sn-article.tex` line 151): For a sequence of `p × n`
matrices `X p` with independent centered Gaussian rows of positive-definite covariance `S`,
`E[tr((S (Xᵀ X)⁻¹)²)] = n / p² + O(p⁻³)` as `p → ∞`. -/
theorem prop1_eq4_isBigO_expect_trace_sq_cov_mul_inv_gram {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {Ω : ℕ → Type*} [∀ p, MeasurableSpace (Ω p)] {P : ∀ p, Measure (Ω p)}
    {X : ∀ p, Ω p → Matrix (Fin p) (Fin n) ℝ} (hX : ∀ p, HasGaussianRows (P p) (X p) S) :
    (fun p : ℕ ↦ (∫ ω, ((S * ((X p ω)ᵀ * X p ω)⁻¹) ^ 2).trace ∂P p) - (n : ℝ) / (p : ℝ) ^ 2)
      =O[atTop] (fun p : ℕ ↦ ((p : ℝ) ^ 3)⁻¹) := by
  refine isBigO_of_eventually_quadratic_div n ((n : ℝ) * (3 * (n : ℝ) + 3))
    (-(n : ℝ) * (3 * (n : ℝ) ^ 2 + 8 * (n : ℝ) + 3))
    ((n : ℝ) ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 3)) fun p hp ↦ ?_
  have hpR : (n : ℝ) + 3 < p := by exact_mod_cast hp
  rw [expect_trace_sq_cov_mul_inv_gram (hX p) hS hp,
    div_sub_div _ _ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)).ne'
      (sq_pos_of_pos (by linarith)).ne']
  congr 1; ring

end Papers.arxiv_2504_19231
end
