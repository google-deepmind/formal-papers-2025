/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Jasper, Dustin G. Mixon, "Nearly tight
   weighted 2-designs in complex projective spaces of every dimension", arXiv:2501.14938,
   https://arxiv.org/abs/2501.14938. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpherePacking.ComplexEquiangular
public import Papers.arxiv_2501_14938.BodmannHaas

import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Zauner's Conjecture Bound for Weighted `2`-Designs (`arXiv:2501.14938`)

Frame-operator identity, weighted Welch sum-of-squares identity, lower bound `d ^ 2 ≤ n(d)`,
and exact equality characterization `n(d) = d ^ 2 ↔ Projectivization.ZaunerConjectureFor d`.

## Main declarations

* `rankOneMat`, `weightedTwoDesign_matrix_identity`
* `sq_le_minWeightedTwoDesignSize`
* `zaunerConjectureFor_of_minWeightedTwoDesignSize_eq_sq`
* `minWeightedTwoDesignSize_eq_sq_of_zaunerConjectureFor`
* `minWeightedTwoDesignSize_eq_sq_iff_zaunerConjectureFor`

## Source correspondence

* `main.tex` (`arXiv:2501.14938`):
  * `\label{prop.bound of zauner}` (`main.tex:56-59`): `sq_le_minWeightedTwoDesignSize`,
    `zaunerConjectureFor_of_minWeightedTwoDesignSize_eq_sq`,
    `minWeightedTwoDesignSize_eq_sq_iff_zaunerConjectureFor`.
  * `\label{prop.known constructions}` part (a) (`main.tex:80`):
    `minWeightedTwoDesignSize_eq_sq_of_zaunerConjectureFor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14938

open scoped BigOperators ComplexOrder Matrix

noncomputable section ZaunerAndDesignBound

/-- Rank-one Hermitian projector `x x^*` in `M_d(ℂ)` associated with `x : EuclideanSpace ℂ (Fin d)`.
-/
def rankOneMat {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec x (star x)

/-- Definitional unfolding of `rankOneMat`. -/
theorem rankOneMat_def {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    rankOneMat x = Matrix.vecMulVec x (star x) := by
  rfl

/-- Entrywise formula for `rankOneMat`. -/
@[simp]
theorem rankOneMat_apply {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) (i j : Fin d) :
    rankOneMat x i j = x i * star (x j) := by
  rfl

/-- Every `rankOneMat x` is positive semidefinite. -/
theorem rankOneMat_posSemidef {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    (rankOneMat x).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star _

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.sq_norm]

/-- Trace of `rankOneMat x` equals `‖x‖ ^ 2`. -/
theorem rankOneMat_trace {d : ℕ} (x : EuclideanSpace ℂ (Fin d)) :
    (rankOneMat x).trace = (‖x‖ ^ 2 : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq, Matrix.trace]
  simp only [Matrix.diag, rankOneMat_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact complex_mul_star_self (x i)

/-- Quadratic form `x^* (y y^*) x = ‖⟨x, y⟩‖^2`. -/
theorem star_dotProduct_rankOneMat_mulVec {d : ℕ} (x y : EuclideanSpace ℂ (Fin d)) :
    star (x : Fin d → ℂ) ⬝ᵥ (rankOneMat y *ᵥ (x : Fin d → ℂ)) = (‖inner ℂ x y‖ ^ 2 : ℝ) := by
  have h1 : star (x : Fin d → ℂ) ⬝ᵥ (rankOneMat y *ᵥ (x : Fin d → ℂ)) =
      (∑ i : Fin d, star (x i) * y i) * star (∑ j : Fin d, star (x j) * y j) := by
    simp only [dotProduct, Matrix.mulVec, rankOneMat_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h2 : inner ℂ x y = ∑ i : Fin d, star (x i) * y i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  rw [h1, ← h2]
  exact complex_mul_star_self (inner ℂ x y)

/-- Matrix-operator frame identity for any weighted `2`-design:
`∑ k, w_k (x_k^* M x_k) x_k x_k^* = (1 / 2) ((Tr M) I + M)`. -/
theorem weightedTwoDesign_matrix_identity {d n : ℕ}
    {x : Fin n → EuclideanSpace ℂ (Fin d)} {w : Fin n → ℝ}
    (hxw : IsWeightedTwoDesign d n x w) (M : Matrix (Fin d) (Fin d) ℂ) :
    (∑ k : Fin n, ((w k : ℂ) * (star (x k : Fin d → ℂ) ⬝ᵥ (M *ᵥ (x k : Fin d → ℂ)))) •
        rankOneMat (x k)) =
      (1 / 2 : ℂ) • (M.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + M) := by
  rw [isWeightedTwoDesign_iff, isWeightedTwoDesignOn_iff_matrix_entries] at hxw
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
    rankOneMat_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  calc ∑ k : Fin n, ∑ t : Fin d, ∑ t' : Fin d,
        (w k : ℂ) * (star (x k t) * (M t t' * x k t')) * (x k a * star (x k b))
      = ∑ t : Fin d, ∑ t' : Fin d, M t t' *
          ∑ k : Fin n, (w k : ℂ) * (x k a * x k t') * star (x k t * x k b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [star_mul']
        ring
    _ = ∑ t : Fin d, ∑ t' : Fin d, M t t' * ((1 / 2 : ℂ) *
          ((if a = t ∧ t' = b then (1 : ℂ) else 0) +
            (if a = b ∧ t' = t then (1 : ℂ) else 0))) := by
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
        rw [hxw.2.2 a t' t b]
    _ = (1 / 2 : ℂ) * (M.trace * (if a = b then 1 else 0) + M a b) := by
        have h1 : (∑ t : Fin d, ∑ t' : Fin d,
            M t t' * (if a = t ∧ t' = b then (1 : ℂ) else 0)) = M a b := by
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp
            · intro t' _ ht'b; simp [ht'b]
            · intro hb; exact False.elim (hb (Finset.mem_univ b))
          · intro t _ hta
            refine Finset.sum_eq_zero fun t' _ ↦ ?_
            simp [Ne.symm hta]
          · intro ha; exact False.elim (ha (Finset.mem_univ a))
        have h2 : (∑ t : Fin d, ∑ t' : Fin d,
            M t t' * (if a = b ∧ t' = t then (1 : ℂ) else 0)) =
            M.trace * (if a = b then 1 else 0) := by
          by_cases hab : a = b
          · simp only [hab, ↓reduceIte, true_and, mul_one, Matrix.trace, Matrix.diag]
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            rw [Finset.sum_eq_single t]
            · simp
            · intro t' _ ht't; simp [ht't]
            · intro ht; exact False.elim (ht (Finset.mem_univ t))
          · simp [hab]
        simp_rw [mul_add, ← mul_assoc, mul_comm _ (1 / 2 : ℂ), mul_assoc, Finset.sum_add_distrib,
          ← Finset.mul_sum, h1, h2, add_comm]

private lemma span_rankOneMat_eq_top_of_isWeightedTwoDesign {d n : ℕ}
    {x : Fin n → EuclideanSpace ℂ (Fin d)} {w : Fin n → ℝ}
    (hxw : IsWeightedTwoDesign d n x w) :
    ⊤ ≤ Submodule.span ℂ (Set.range fun k : Fin n ↦ rankOneMat (x k)) := by
  intro M _
  let c : ℂ := M.trace / ((d : ℂ) + 1)
  let N : Matrix (Fin d) (Fin d) ℂ := (2 : ℂ) • (M - c • (1 : Matrix (Fin d) (Fin d) ℂ))
  have hd_ne : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (d : ℝ) + 1).ne'
  have htr : N.trace = 2 * c := by
    simp only [N, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
      smul_eq_mul, c]
    field_simp [hd_ne]
    ring
  have hN : (1 / 2 : ℂ) • (N.trace • (1 : Matrix (Fin d) (Fin d) ℂ) + N) = M := by
    rw [htr]
    ext a b
    simp only [N, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul]
    ring
  rw [← hN, ← weightedTwoDesign_matrix_identity hxw N]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- For every `1 ≤ d`, any weighted `2`-design for `ℂℙ^{d-1}` requires at least `d ^ 2` points:
`d ^ 2 ≤ n(d)`. -/
theorem sq_le_minWeightedTwoDesignSize {d : ℕ} (hd : 1 ≤ d) :
    d ^ 2 ≤ minWeightedTwoDesignSize d := by
  classical
  obtain ⟨x, w, hxw⟩ := exists_isWeightedTwoDesign_minWeightedTwoDesignSize hd
  have hspan := span_rankOneMat_eq_top_of_isWeightedTwoDesign hxw
  have htop : Submodule.span ℂ (Set.range fun k ↦ rankOneMat (x k)) = ⊤ :=
    top_le_iff.mp hspan
  have hfin : d ^ 2 = Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) := by
    rw [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  calc d ^ 2 = Module.finrank ℂ (⊤ : Submodule ℂ (Matrix (Fin d) (Fin d) ℂ)) := by
        rw [finrank_top, hfin]
    _ = Module.finrank ℂ (Submodule.span ℂ (Set.range fun k ↦ rankOneMat (x k))) := by rw [htop]
    _ ≤ (Set.range fun k : Fin (minWeightedTwoDesignSize d) ↦ rankOneMat (x k)).toFinset.card :=
        finrank_span_le_card _
    _ ≤ Finset.univ.card := by
        rw [Set.toFinset_range]
        exact Finset.card_image_le
    _ = minWeightedTwoDesignSize d := Fintype.card_fin _

/-- If `n(d) = d ^ 2` (`1 ≤ d`), then a SIC-POVM (`Projectivization.ZaunerConjectureFor d`)
exists in `ℂℙ^{d-1}`. -/
theorem zaunerConjectureFor_of_minWeightedTwoDesignSize_eq_sq {d : ℕ} (hd : 1 ≤ d)
    (h : minWeightedTwoDesignSize d = d ^ 2) :
    Projectivization.ZaunerConjectureFor d := by
  obtain ⟨x₀, w₀, hxw₀⟩ := exists_isWeightedTwoDesign_minWeightedTwoDesignSize hd
  let x : Fin (d ^ 2) → EuclideanSpace ℂ (Fin d) := x₀ ∘ Fin.cast h.symm
  let w : Fin (d ^ 2) → ℝ := w₀ ∘ Fin.cast h.symm
  have hxw : IsWeightedTwoDesign d (d ^ 2) x w := by
    rw [isWeightedTwoDesign_iff, isWeightedTwoDesignOn_iff_matrix_entries]
    rw [isWeightedTwoDesign_iff, isWeightedTwoDesignOn_iff_matrix_entries] at hxw₀
    refine ⟨fun k ↦ hxw₀.1 (Fin.cast h.symm k), fun k ↦ hxw₀.2.1 (Fin.cast h.symm k),
      fun s s' t t' ↦ ?_⟩
    let eqv : Fin (d ^ 2) ≃ Fin (minWeightedTwoDesignSize d) := (Fin.castOrderIso h.symm).toEquiv
    simpa [x, w, eqv] using
      (eqv.sum_comp (fun k ↦ (w₀ k : ℂ) * (x₀ k s * x₀ k s') * star (x₀ k t * x₀ k t'))).trans
        (hxw₀.2.2 s s' t t')
  have hnorm : ∀ k : Fin (d ^ 2), ‖x k‖ = 1 :=
    (isWeightedTwoDesignOn_iff.mp (isWeightedTwoDesign_iff.mp hxw)).1
  have hspan := span_rankOneMat_eq_top_of_isWeightedTwoDesign hxw
  have hcard : Fintype.card (Fin (d ^ 2)) = Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) := by
    rw [Fintype.card_fin, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one, sq]
  have hli : LinearIndependent ℂ (fun k : Fin (d ^ 2) ↦ rankOneMat (x k)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard
  have hone : ∑ k : Fin (d ^ 2), (w k : ℂ) • rankOneMat (x k) =
      (((d : ℂ) + 1) / 2) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have hM := weightedTwoDesign_matrix_identity hxw 1
    have hdot : ∀ k : Fin (d ^ 2),
        star (x k : Fin d → ℂ) ⬝ᵥ ((1 : Matrix (Fin d) (Fin d) ℂ) *ᵥ (x k : Fin d → ℂ)) = 1 :=
      fun k ↦ by
        have hself : star (x k : Fin d → ℂ) ⬝ᵥ (x k : Fin d → ℂ) = (‖x k‖ ^ 2 : ℝ) := by
          rw [EuclideanSpace.norm_sq_eq, dotProduct, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Pi.star_apply, mul_comm]
          exact complex_mul_star_self (x k i)
        rw [Matrix.one_mulVec, hself, hnorm k, one_pow, Complex.ofReal_one]
    simp_rw [hdot, mul_one] at hM
    rw [hM, Matrix.trace_one, Fintype.card_fin]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1_ne : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (d : ℝ) + 1).ne'
  have hweight_inner : ∀ j k : Fin (d ^ 2),
      (w k : ℝ) * ‖inner ℂ (x k) (x j)‖ ^ 2 =
        w k / ((d : ℝ) + 1) + if k = j then (1 / 2 : ℝ) else 0 := by
    intro j k
    have hM := weightedTwoDesign_matrix_identity hxw (rankOneMat (x j))
    simp_rw [star_dotProduct_rankOneMat_mulVec] at hM
    have hj_tr : (rankOneMat (x j)).trace = 1 := by
      rw [rankOneMat_trace, hnorm j, one_pow, Complex.ofReal_one]
    have hone' : (1 : Matrix (Fin d) (Fin d) ℂ) =
        (2 / ((d : ℂ) + 1)) • ∑ k : Fin (d ^ 2), (w k : ℂ) • rankOneMat (x k) := by
      rw [hone, smul_smul]
      have hmul : (2 / ((d : ℂ) + 1)) * (((d : ℂ) + 1) / 2) = 1 := by
        field_simp [hd1_ne]
      rw [hmul, one_smul]
    have hdiv : ∀ k : Fin (d ^ 2),
        (1 / 2 : ℂ) * (2 / ((d : ℂ) + 1)) * (w k : ℂ) = (w k : ℂ) / ((d : ℂ) + 1) :=
      fun k ↦ by field_simp [hd1_ne]
    have hhalf : ∑ k : Fin (d ^ 2), ((w k : ℂ) / ((d : ℂ) + 1)) • rankOneMat (x k) =
        (1 / 2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [hone', smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [smul_smul, hdiv]
    have hcomb : ∑ k : Fin (d ^ 2),
        ((w k : ℂ) * (‖inner ℂ (x k) (x j)‖ ^ 2 : ℝ) -
          ((w k : ℂ) / ((d : ℂ) + 1) + if k = j then (1 / 2 : ℂ) else 0)) •
          rankOneMat (x k) = 0 := by
      simp only [sub_smul, add_smul, ite_smul, zero_smul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hM, hj_tr,
        one_smul, hhalf, smul_add]
      ext a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply]
      ring
    have hcoeff := sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ hcomb k)
    have hreal : ((w k * ‖inner ℂ (x k) (x j)‖ ^ 2 : ℝ) : ℂ) =
        ((w k / ((d : ℝ) + 1) + if k = j then (1 / 2 : ℝ) else 0 : ℝ) : ℂ) := by
      push_cast
      split_ifs at hcoeff ⊢ <;> simpa using hcoeff
    exact Complex.ofReal_injective hreal
  have hw_eq : ∀ j : Fin (d ^ 2), w j = ((d : ℝ) + 1) / (2 * (d : ℝ)) := by
    intro j
    have hjj := hweight_inner j j
    have hself : ‖inner ℂ (x j) (x j)‖ ^ 2 = 1 := by
      simp only [inner_self_eq_norm_sq_to_K, hnorm j]
      norm_num
    simp only [hself, mul_one, ↓reduceIte] at hjj
    field_simp [hd_pos.ne', (by positivity : (0 : ℝ) < (d : ℝ) + 1).ne'] at hjj ⊢
    linarith
  refine Projectivization.zaunerConjectureFor_iff_exists_unitVectors.mpr ⟨x, ?_⟩
  refine ⟨hnorm, fun k j hkj ↦ ?_⟩
  have hkj' := hweight_inner j k
  simp only [hkj, ↓reduceIte, add_zero, hw_eq k] at hkj'
  have hw_pos : 0 < ((d : ℝ) + 1) / (2 * (d : ℝ)) := by positivity
  exact mul_left_cancel₀ hw_pos.ne' (hkj'.trans (by rw [mul_div_assoc', mul_one]))

private lemma sum_norm_sub_symmetricProj_sq {d n : ℕ}
    (x : Fin n → EuclideanSpace ℂ (Fin d)) (hx : ∀ k, ‖x k‖ = 1) (w : Fin n → ℝ) :
    (∑ s : Fin d, ∑ s' : Fin d, ∑ t : Fin d, ∑ t' : Fin d,
      ‖(∑ k : Fin n, (w k : ℂ) * (x k s * x k s') * star (x k t * x k t')) -
        (1 / 2 : ℂ) * ((if s = t ∧ s' = t' then (1 : ℂ) else 0) +
          (if s = t' ∧ s' = t then (1 : ℂ) else 0))‖ ^ 2) =
      (∑ j : Fin n, ∑ k : Fin n, w j * w k * ‖inner ℂ (x j) (x k)‖ ^ 4) -
        2 * (∑ k : Fin n, w k) + (d : ℝ) * ((d : ℝ) + 1) / 2 := by
  let R := Fin d × Fin d
  let D : R → R → ℂ := fun p q ↦
    ∑ k : Fin n, (w k : ℂ) * (x k p.1 * x k p.2) * star (x k q.1 * x k q.2)
  let P : R → R → ℂ := fun p q ↦
    (1 / 2 : ℂ) * ((if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0) +
      (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0))
  have hP_star : ∀ p q : R, star (P p q) = P p q := fun p q ↦ by
    simp only [P, star_mul', star_div₀, star_one, star_ofNat]
    split_ifs <;> simp [add_comm]
  have hnorm_x : ∀ k : Fin n, (∑ s : Fin d, x k s * star (x k s)) = 1 := fun k ↦ by
    have hn := EuclideanSpace.norm_sq_eq (x k)
    rw [hx k, one_pow] at hn
    have hc : (∑ s : Fin d, x k s * star (x k s)) =
        ((∑ s : Fin d, ‖x k s‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun s _ ↦ complex_mul_star_self (x k s)
    rw [hc, ← hn, Complex.ofReal_one]
  have hD_sq : (∑ p : R, ∑ q : R, D p q * star (D p q)) =
      ((∑ j : Fin n, ∑ k : Fin n, w j * w k * ‖inner ℂ (x j) (x k)‖ ^ 4 : ℝ) : ℂ) := by
    have hinner : ∀ j k : Fin n,
        (∑ p : R, (x j p.1 * x j p.2) * (star (x k p.2) * star (x k p.1))) *
          (∑ q : R, (star (x j q.2) * star (x j q.1)) * (x k q.1 * x k q.2)) =
        ((‖inner ℂ (x j) (x k)‖ ^ 4 : ℝ) : ℂ) := fun j k ↦ by
      have hik : inner ℂ (x j) (x k) = ∑ s : Fin d, star (x j s) * x k s := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [mul_comm]
      have hki : star (inner ℂ (x j) (x k)) = ∑ s : Fin d, x j s * star (x k s) := by
        rw [hik, star_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp [mul_comm]
      have h1 : (∑ p : R, (x j p.1 * x j p.2) * (star (x k p.2) * star (x k p.1))) =
          star (inner ℂ (x j) (x k)) ^ 2 := by
        rw [Fintype.sum_prod_type, sq, hki, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        ring
      have h2 : (∑ q : R, (star (x j q.2) * star (x j q.1)) * (x k q.1 * x k q.2)) =
          inner ℂ (x j) (x k) ^ 2 := by
        rw [Fintype.sum_prod_type, sq, hik, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t' _ ↦ ?_
        ring
      rw [h1, h2, show (star (inner ℂ (x j) (x k))) ^ 2 * (inner ℂ (x j) (x k)) ^ 2 =
          (inner ℂ (x j) (x k) * star (inner ℂ (x j) (x k))) ^ 2 by ring,
        complex_mul_star_self, ← Complex.ofReal_pow, ← pow_mul]
    have hsplit : ∀ p q : R, D p q * star (D p q) = ∑ j : Fin n, ∑ k : Fin n,
        ((w j : ℂ) * (w k : ℂ)) *
          ((x j p.1 * x j p.2) * (star (x k p.2) * star (x k p.1))) *
          ((star (x j q.2) * star (x j q.1)) * (x k q.1 * x k q.2)) := fun p q ↦ by
      dsimp only [D]
      simp only [star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.conj_ofReal]
      ring
    simp_rw [hsplit]
    calc ∑ p : R, ∑ q : R, ∑ j : Fin n, ∑ k : Fin n,
          ((w j : ℂ) * (w k : ℂ)) *
            ((x j p.1 * x j p.2) * (star (x k p.2) * star (x k p.1))) *
            ((star (x j q.2) * star (x j q.1)) * (x k q.1 * x k q.2))
        = ∑ m : Fin n × Fin n, ∑ r : R × R,
            ((w m.1 : ℂ) * (w m.2 : ℂ)) *
              ((x m.1 r.1.1 * x m.1 r.1.2) * (star (x m.2 r.1.2) * star (x m.2 r.1.1))) *
              ((star (x m.1 r.2.2) * star (x m.1 r.2.1)) * (x m.2 r.2.1 * x m.2 r.2.2)) := by
          rw [← Fintype.sum_prod_type' (f := fun p q : R ↦ ∑ j : Fin n, ∑ k : Fin n, _)]
          simp_rw [← Fintype.sum_prod_type' (f := fun j k : Fin n ↦ _)]
          exact Finset.sum_comm
      _ = ∑ m : Fin n × Fin n, ((w m.1 : ℂ) * (w m.2 : ℂ)) *
            ((∑ p : R, (x m.1 p.1 * x m.1 p.2) * (star (x m.2 p.2) * star (x m.2 p.1))) *
              (∑ q : R, (star (x m.1 q.2) * star (x m.1 q.1)) * (x m.2 q.1 * x m.2 q.2))) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Fintype.sum_prod_type, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
          ring
      _ = ∑ m : Fin n × Fin n, ((w m.1 : ℂ) * (w m.2 : ℂ)) *
            ((‖inner ℂ (x m.1) (x m.2)‖ ^ 4 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun m _ ↦ by rw [hinner, mul_assoc]
      _ = ((∑ j : Fin n, ∑ k : Fin n, w j * w k * ‖inner ℂ (x j) (x k)‖ ^ 4 : ℝ) : ℂ) := by
          rw [Fintype.sum_prod_type]
          push_cast
          rfl
  have hDP : (∑ p : R, ∑ q : R, D p q * star (P p q)) = ((∑ k : Fin n, w k : ℝ) : ℂ) := by
    have hsplit : ∀ p q : R, D p q * star (P p q) = ∑ k : Fin n,
        (w k : ℂ) * ((x k p.1 * x k p.2) * star (x k q.1 * x k q.2) * P p q) := fun p q ↦ by
      dsimp only [D]
      rw [hP_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hsplit]
    rw [← Fintype.sum_prod_type' (f := fun p q : R ↦ ∑ k : Fin n, _), Finset.sum_comm,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    have hk_sum : (∑ r : R × R, (x k r.1.1 * x k r.1.2) * star (x k r.2.1 * x k r.2.2) *
        P r.1 r.2) = 1 := by
      rw [Fintype.sum_prod_type]
      have h1 : (∑ p : R, ∑ q : R,
          (x k p.1 * x k p.2) * star (x k q.1 * x k q.2) *
            (if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0)) = 1 := by
        dsimp only [R]
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        calc ∑ s : Fin d, ∑ s' : Fin d, ∑ t : Fin d, ∑ t' : Fin d,
              (x k s * x k s') * star (x k t * x k t') *
                (if s = t ∧ s' = t' then (1 : ℂ) else 0)
            = ∑ s : Fin d, ∑ s' : Fin d,
                (x k s * x k s') * star (x k s * x k s') := by
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [Finset.sum_eq_single s]
              · rw [Finset.sum_eq_single s']
                · simp
                · intro t' _ ht's; simp [Ne.symm ht's]
                · intro hs'; exact False.elim (hs' (Finset.mem_univ s'))
              · intro t _ hts
                refine Finset.sum_eq_zero fun t' _ ↦ ?_
                simp [Ne.symm hts]
              · intro hs; exact False.elim (hs (Finset.mem_univ s))
          _ = (∑ s : Fin d, x k s * star (x k s)) * (∑ s' : Fin d, x k s' * star (x k s')) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [star_mul']
              ring
          _ = 1 := by rw [hnorm_x k, mul_one]
      have h2 : (∑ p : R, ∑ q : R,
          (x k p.1 * x k p.2) * star (x k q.1 * x k q.2) *
            (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0)) = 1 := by
        dsimp only [R]
        rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type]
        calc ∑ s : Fin d, ∑ s' : Fin d, ∑ t : Fin d, ∑ t' : Fin d,
              (x k s * x k s') * star (x k t * x k t') *
                (if s = t' ∧ s' = t then (1 : ℂ) else 0)
            = ∑ s : Fin d, ∑ s' : Fin d,
                (x k s * x k s') * star (x k s' * x k s) := by
              refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [Finset.sum_eq_single s']
              · rw [Finset.sum_eq_single s]
                · simp
                · intro t' _ ht's; simp [Ne.symm ht's]
                · intro hs; exact False.elim (hs (Finset.mem_univ s))
              · intro t _ hts'
                refine Finset.sum_eq_zero fun t' _ ↦ ?_
                simp [Ne.symm hts']
              · intro hs'; exact False.elim (hs' (Finset.mem_univ s'))
          _ = (∑ s : Fin d, x k s * star (x k s)) * (∑ s' : Fin d, x k s' * star (x k s')) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s' _ ↦ ?_
              rw [star_mul']
              ring
          _ = 1 := by rw [hnorm_x k, mul_one]
      calc ∑ p : R, ∑ q : R,
            (x k p.1 * x k p.2) * star (x k q.1 * x k q.2) * P p q
          = (1 / 2 : ℂ) * ((∑ p : R, ∑ q : R,
              (x k p.1 * x k p.2) * star (x k q.1 * x k q.2) *
                (if p.1 = q.1 ∧ p.2 = q.2 then (1 : ℂ) else 0)) +
              (∑ p : R, ∑ q : R,
              (x k p.1 * x k p.2) * star (x k q.1 * x k q.2) *
                (if p.1 = q.2 ∧ p.2 = q.1 then (1 : ℂ) else 0))) := by
            simp only [P, mul_add, mul_left_comm _ (1 / 2 : ℂ), Finset.sum_add_distrib,
              ← Finset.mul_sum]
        _ = 1 := by rw [h1, h2]; norm_num
    rw [hk_sum, mul_one]
  have hP_sq : (∑ p : R, ∑ q : R, P p q * star (P p q)) =
      (((d : ℝ) * ((d : ℝ) + 1) / 2 : ℝ) : ℂ) := by
    let I1 : R → R → ℂ := fun p q ↦ if p.1 = q.1 ∧ p.2 = q.2 then 1 else 0
    let I2 : R → R → ℂ := fun p q ↦ if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0
    have hsplit : ∀ p q : R, P p q * star (P p q) =
        (1 / 4 : ℂ) * (I1 p q + 2 * (I1 p q * I2 p q) + I2 p q) := fun p q ↦ by
      rw [hP_star]
      dsimp only [P, I1, I2]
      split_ifs <;> ring
    have hI1 : (∑ p : R, ∑ q : R, I1 p q) = (d : ℂ) ^ 2 := by
      have hrow : ∀ p : R, (∑ q : R, I1 p q) = 1 := fun p ↦ by
        rw [Finset.sum_eq_single p]
        · simp [I1]
        · intro q _ hqp
          simp only [I1]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hqp (Prod.ext h.1.symm h.2.symm))
        · intro hp; exact False.elim (hp (Finset.mem_univ p))
      dsimp only [R] at hrow ⊢
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
    have hI2 : (∑ p : R, ∑ q : R, I2 p q) = (d : ℂ) ^ 2 := by
      have hrow : ∀ p : R, (∑ q : R, I2 p q) = 1 := fun p ↦ by
        rw [Finset.sum_eq_single (p.2, p.1)]
        · simp [I2]
        · intro q _ hqp
          simp only [I2]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (hqp (Prod.ext h.2.symm h.1.symm))
        · intro hp; exact False.elim (hp (Finset.mem_univ (p.2, p.1)))
      dsimp only [R] at hrow ⊢
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, mul_one, Nat.cast_mul, sq]
    have hI12 : (∑ p : R, ∑ q : R, I1 p q * I2 p q) = (d : ℂ) := by
      have hrow : ∀ p : R, (∑ q : R, I1 p q * I2 p q) = if p.1 = p.2 then 1 else 0 := fun p ↦ by
        rw [Finset.sum_eq_single p]
        · by_cases hp : p.1 = p.2 <;> simp [I1, I2, hp, Ne.symm]
        · intro q _ hqp
          have h0 : I1 p q = 0 :=
            ite_eq_right_iff.mpr fun h ↦ False.elim (hqp (Prod.ext h.1.symm h.2.symm))
          simp [h0]
        · intro hp; exact False.elim (hp (Finset.mem_univ p))
      dsimp only [R] at hrow ⊢
      simp_rw [hrow, Fintype.sum_prod_type]
      have hdiag : ∀ s : Fin d, (∑ s' : Fin d, if s = s' then (1 : ℂ) else 0) = 1 := fun s ↦ by
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hs'; simp [Ne.symm hs']
        · intro hs; exact False.elim (hs (Finset.mem_univ s))
      simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hI1, hI2, hI12]
    push_cast
    ring
  have hre : ((∑ s : Fin d, ∑ s' : Fin d, ∑ t : Fin d, ∑ t' : Fin d,
      ‖D (s, s') (t, t') - P (s, s') (t, t')‖ ^ 2 : ℝ) : ℂ) =
      ((∑ j : Fin n, ∑ k : Fin n, w j * w k * ‖inner ℂ (x j) (x k)‖ ^ 4) -
        2 * (∑ k : Fin n, w k) + (d : ℝ) * ((d : ℝ) + 1) / 2 : ℝ) := by
    have hsum_eq : (∑ s : Fin d, ∑ s' : Fin d, ∑ t : Fin d, ∑ t' : Fin d,
        ((‖D (s, s') (t, t') - P (s, s') (t, t')‖ ^ 2 : ℝ) : ℂ)) =
        ∑ p : R, ∑ q : R, ((D p q * star (D p q) + P p q * star (P p q)) -
          (D p q * star (P p q) + P p q * star (D p q))) := by
      symm
      dsimp only [R]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦
        Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun t' _ ↦ ?_
      rw [← complex_mul_star_self (D (s, s') (t, t') - P (s, s') (t, t')), star_sub]
      ring
    have hPD : (∑ p : R, ∑ q : R, P p q * star (D p q)) = ((∑ k : Fin n, w k : ℝ) : ℂ) := by
      have hconj := congrArg star hDP
      simp only [star_sum, star_mul', star_star] at hconj
      simpa only [Complex.star_def, Complex.conj_ofReal, mul_comm] using hconj
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_sum]
    rw [hsum_eq]
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hD_sq, hP_sq, hDP, hPD]
    push_cast
    ring
  exact Complex.ofReal_injective hre

/-- If a SIC-POVM exists in `ℂℙ^{d-1}` (`Projectivization.ZaunerConjectureFor d`, `1 ≤ d`), then
the minimum size of a weighted `2`-design is `n(d) = d ^ 2`. -/
theorem minWeightedTwoDesignSize_eq_sq_of_zaunerConjectureFor {d : ℕ} (hd : 1 ≤ d)
    (hZ : Projectivization.ZaunerConjectureFor d) :
    minWeightedTwoDesignSize d = d ^ 2 := by
  obtain ⟨x, hx⟩ := Projectivization.zaunerConjectureFor_iff_exists_unitVectors.mp hZ
  let w : Fin (d ^ 2) → ℝ := fun _ ↦ ((d : ℝ) + 1) / (2 * (d : ℝ))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw_nonneg : ∀ k, 0 ≤ w k := fun _ ↦ by positivity
  have hsum_zero : (∑ s : Fin d, ∑ s' : Fin d, ∑ t : Fin d, ∑ t' : Fin d,
      ‖(∑ k : Fin (d ^ 2), (w k : ℂ) * (x k s * x k s') * star (x k t * x k t')) -
        (1 / 2 : ℂ) * ((if s = t ∧ s' = t' then (1 : ℂ) else 0) +
          (if s = t' ∧ s' = t then (1 : ℂ) else 0))‖ ^ 2) = 0 := by
    rw [sum_norm_sub_symmetricProj_sq x hx.norm_eq_one w]
    have h4 : (∑ j : Fin (d ^ 2), ∑ k : Fin (d ^ 2),
        ‖inner ℂ (x j) (x k)‖ ^ 4) =
        ((d ^ 2 : ℕ) : ℝ) + ((d ^ 2 : ℕ) : ℝ) * (((d ^ 2 : ℕ) : ℝ) - 1) *
          (1 / ((d : ℝ) + 1)) ^ 2 := hx.sum_norm_inner_pow_four
    have hcalc : (∑ j : Fin (d ^ 2), ∑ k : Fin (d ^ 2), w j * w k * ‖inner ℂ (x j) (x k)‖ ^ 4) =
        (((d : ℝ) + 1) / (2 * (d : ℝ))) ^ 2 *
          (∑ j : Fin (d ^ 2), ∑ k : Fin (d ^ 2), ‖inner ℂ (x j) (x k)‖ ^ 4) := by
      simp_rw [w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hcalc, h4]
    have hsw : (∑ k : Fin (d ^ 2), w k) = (d : ℝ) ^ 2 * (((d : ℝ) + 1) / (2 * (d : ℝ))) := by
      simp [w]
    rw [hsw]
    push_cast
    field_simp [hd_pos.ne', (by positivity : (0 : ℝ) < (d : ℝ) + 1).ne']
    ring
  have hterm_zero : ∀ s s' t t' : Fin d,
      (∑ k : Fin (d ^ 2), (w k : ℂ) * (x k s * x k s') * star (x k t * x k t')) =
        (1 / 2 : ℂ) * ((if s = t ∧ s' = t' then (1 : ℂ) else 0) +
          (if s = t' ∧ s' = t then (1 : ℂ) else 0)) := by
    have hnn : ∀ a b c d' : Fin d, 0 ≤ ‖(∑ k : Fin (d ^ 2),
        (w k : ℂ) * (x k a * x k b) * star (x k c * x k d')) -
        (1 / 2 : ℂ) * ((if a = c ∧ b = d' then (1 : ℂ) else 0) +
          (if a = d' ∧ b = c then (1 : ℂ) else 0))‖ ^ 2 := fun _ _ _ _ ↦ sq_nonneg _
    intro s s' t t'
    have h1 := ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun d' _ ↦
        hnn a b c d').mp hsum_zero) s (Finset.mem_univ s)
    have h2 := ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      Finset.sum_nonneg fun c _ ↦ Finset.sum_nonneg fun d' _ ↦ hnn s b c d').mp h1)
      s' (Finset.mem_univ s')
    have h3 := ((Finset.sum_eq_zero_iff_of_nonneg fun c _ ↦
      Finset.sum_nonneg fun d' _ ↦ hnn s s' c d').mp h2) t (Finset.mem_univ t)
    have h4 := ((Finset.sum_eq_zero_iff_of_nonneg fun d' _ ↦ hnn s s' t d').mp h3)
      t' (Finset.mem_univ t')
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h4))
  have hdes : IsWeightedTwoDesign d (d ^ 2) x w := by
    rw [isWeightedTwoDesign_iff, isWeightedTwoDesignOn_iff_matrix_entries]
    exact ⟨hx.norm_eq_one, hw_nonneg, hterm_zero⟩
  have hle : minWeightedTwoDesignSize d ≤ d ^ 2 := by
    rw [minWeightedTwoDesignSize_def]
    exact Nat.sInf_le ⟨x, w, hdes⟩
  exact le_antisymm hle (sq_le_minWeightedTwoDesignSize hd)

/-- For every `1 ≤ d`, `n(d) = d ^ 2` iff a SIC-POVM exists in `ℂℙ^{d-1}`
(`Projectivization.ZaunerConjectureFor d`). -/
theorem minWeightedTwoDesignSize_eq_sq_iff_zaunerConjectureFor {d : ℕ} (hd : 1 ≤ d) :
    minWeightedTwoDesignSize d = d ^ 2 ↔ Projectivization.ZaunerConjectureFor d :=
  ⟨zaunerConjectureFor_of_minWeightedTwoDesignSize_eq_sq hd,
    minWeightedTwoDesignSize_eq_sq_of_zaunerConjectureFor hd⟩

end ZaunerAndDesignBound

end Papers.arxiv_2501_14938
