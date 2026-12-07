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

public import Papers.arxiv_2501_19261.SchmidtOrbits

import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Algebra.UnitaryGroup
import TauCeti.Topology.Instances.Matrix

/-!
# Exact Schmidt-Orbit Averages, Proposition 2, and Bipartite Asymptotics

This module proves the exact closed-form Schmidt-orbit average of linear stabilizer entropy
(Proposition 2, Eqs. 28–29) and Appendix H
(lines 1869–1880) via $S_4$ representation-theoretic combinatorics, derives separable, maximally
entangled, and stabilizer-flat corollaries, and proves repaired equal-dimension and
asymmetric-dimension asymptotic expansions (Eqs. 31–34).

## Main declarations

- `Papers.arxiv_2501_19261.schmidtBasisVec`,
  `Papers.arxiv_2501_19261.trace_permOp_prod_schmidtRef_kroneckerPower`:
  Schmidt-reference permutation trace formula on 4 copies.
- `Papers.arxiv_2501_19261.schmidtAlpha`, `Papers.arxiv_2501_19261.schmidtBeta`,
  `Papers.arxiv_2501_19261.schmidtGamma`, `Papers.arxiv_2501_19261.schmidtDelta`,
  `Papers.arxiv_2501_19261.schmidtMu`,
  `Papers.arxiv_2501_19261.schmidtOrbitAvgM_schmidtRef_appH`,
  `Papers.arxiv_2501_19261.schmidtOrbitAvgM_schmidtRef`:
  Proposition 2 and Appendix H closed-form Schmidt-orbit averages.
- `Papers.arxiv_2501_19261.schmidtOrbitAvgM_separable`,
  `Papers.arxiv_2501_19261.schmidtOrbitAvgM_maxEntangled`,
  `Papers.arxiv_2501_19261.schmidtOrbitAvgM_stabilizerFlat`,
  `Papers.arxiv_2501_19261.schmidtOrbitAvgM_eqDim_sub_approx31Repaired`,
  `Papers.arxiv_2501_19261.abs_schmidtOrbitAvgM_asym_sub_approx32_le`:
  separable/maximally-entangled/flat corollaries and repaired asymptotic bounds.

## Source correspondence

- `IEVH_quantum_ACCEPTED.tex` (`arXiv:2501.19261v4`):
  - Section 4 (lines 480–620, Eqs. 28–34) and Appendix H (lines 1810–1882).

## Formalization Notes

- Section 4, Eq. (31) (line 544): equal-dimension expansion omits
  $+\frac{864}{d^{5/2}} \sum_i \lambda_i^4$.
- Section 4, Eq. (32) (line 551): asymmetric-dimension expansion states remainder
  $O(1 / (d^2 d_A^2))$ instead of $O(1 / (d\,d_A^3) + d_A / d^2)$.
- Appendix H (line 1879): $\gamma''$ prints without the overall minus sign.
-/

public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator Kronecker BigOperators

namespace Papers.arxiv_2501_19261

/-- Canonical Schmidt basis vector
$\sum_{i \in r} \sqrt{\lambda_i}\,|\iota(i), \kappa(i)\rangle$. -/
@[nolint defsWithUnderscore]
noncomputable def schmidtBasisVec {r m n : Type*} [Fintype r] [DecidableEq m] [DecidableEq n]
    (ι : r ↪ m) (κ : r ↪ n) (lam : r → ℝ) : EuclideanSpace ℂ (m × n) :=
  WithLp.toLp 2 fun p : m × n ↦
    ∑ i : r, if p.1 = ι i ∧ p.2 = κ i then (Real.sqrt (lam i) : ℂ) else 0

/-- Definitional unfolding of `schmidtBasisVec`. -/
lemma schmidtBasisVec_def {r m n : Type*} [Fintype r] [DecidableEq m] [DecidableEq n]
    (ι : r ↪ m) (κ : r ↪ n) (lam : r → ℝ) :
    schmidtBasisVec ι κ lam = WithLp.toLp 2 fun p : m × n ↦
      ∑ i : r, if p.1 = ι i ∧ p.2 = κ i then (Real.sqrt (lam i) : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `schmidtBasisVec`. -/
@[simp, grind =]
lemma schmidtBasisVec_apply {r m n : Type*} [Fintype r] [DecidableEq m] [DecidableEq n]
    (ι : r ↪ m) (κ : r ↪ n) (lam : r → ℝ) (p : m × n) :
    (schmidtBasisVec ι κ lam).ofLp p =
      ∑ i : r, if p.1 = ι i ∧ p.2 = κ i then (Real.sqrt (lam i) : ℂ) else 0 := by rfl

/-- Exact permutation-product trace on the 4-copy density matrix of `schmidtBasisVec`:
$\mathrm{Tr}((T_\pi^A \otimes T_\sigma^B) (\psi^{\boldsymbol{\lambda}})^{\otimes 4}) =
\prod_{L \in \mathrm{parts}(\sigma^{-1}\pi)} \sum_i \lambda_i^L$. -/
theorem trace_permOp_prod_schmidtBasisVec_kroneckerPower {r m n : Type*} [Fintype r]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (π σ : Equiv.Perm (Fin 4)) (ι : r ↪ m) (κ : r ↪ n)
    {lam : r → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) :
    ((permOp m π ⊗ₖ permOp n σ) *
      Matrix.reindex (bipartiteCopyEquiv m n 4) (bipartiteCopyEquiv m n 4)
        ((Matrix.pureStateDensity (schmidtBasisVec ι κ lam)).kroneckerPower (Fin 4))).trace =
      ((σ⁻¹ * π).partition.parts.map fun L ↦ ∑ i : r, (lam i : ℂ) ^ L).prod := by
  classical
  let ψ := schmidtBasisVec ι κ lam
  have hsum :
      ((permOp m π ⊗ₖ permOp n σ) *
        Matrix.reindex (bipartiteCopyEquiv m n 4) (bipartiteCopyEquiv m n 4)
          ((Matrix.pureStateDensity ψ).kroneckerPower (Fin 4))).trace =
        ∑ wA : Fin 4 → m, ∑ wB : Fin 4 → n,
          ∏ k : Fin 4, ψ.ofLp (wA (π k), wB (σ k)) * star (ψ.ofLp (wA k, wB k)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.kroneckerMap_apply, permOp_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      bipartiteCopyEquiv_symm_apply, Matrix.kroneckerPower_apply, Matrix.pureStateDensity_apply,
      ψ]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun wA _ ↦ Finset.sum_congr rfl fun wB _ ↦ ?_
    have hA (vA : Fin 4 → m) :
        ((fun k ↦ vA (π⁻¹ k)) = wA) ↔ vA = fun k ↦ wA (π k) :=
      ⟨fun h ↦ funext fun k ↦ by simpa using congrFun h (π k),
       fun h ↦ by subst h; funext k; simp⟩
    have hB (vB : Fin 4 → n) :
        ((fun k ↦ vB (σ⁻¹ k)) = wB) ↔ vB = fun k ↦ wB (σ k) :=
      ⟨fun h ↦ funext fun k ↦ by simpa using congrFun h (σ k),
       fun h ↦ by subst h; funext k; simp⟩
    simp_rw [hA, hB]
    simp
  have hψ_val (i : r) : ψ.ofLp (ι i, κ i) = (Real.sqrt (lam i) : ℂ) := by
    simp only [ψ, schmidtBasisVec_apply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [ι.injective.eq_iff, hj.symm]) (by simp)]
    simp
  have hψ_zero (x : m) (y : n) (hxy : ¬∃ i : r, x = ι i ∧ y = κ i) : ψ.ofLp (x, y) = 0 := by
    simp only [ψ, schmidtBasisVec_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    exact ite_eq_right_iff.mpr fun h ↦ absurd ⟨i, h⟩ hxy
  have hcollapse :
      ∑ wA : Fin 4 → m, ∑ wB : Fin 4 → n,
        (∏ k : Fin 4, ψ.ofLp (wA (π k), wB (σ k)) * star (ψ.ofLp (wA k, wB k))) =
      ∑ b : Fin 4 → r, ∏ k : Fin 4,
        (Matrix.diagonal (fun i : r ↦ (lam i : ℂ))) (b ((π * σ⁻¹) k)) (b k) := by
    have hzero :
        ∀ (wA : Fin 4 → m) (wB : Fin 4 → n),
          (¬∃ b : Fin 4 → r, wA = (fun k ↦ ι (b k)) ∧ wB = (fun k ↦ κ (b k))) →
          (∏ k : Fin 4, ψ.ofLp (wA (π k), wB (σ k)) * star (ψ.ofLp (wA k, wB k))) = 0 := by
      intro wA wB hne
      have hk : ∃ k : Fin 4, ¬∃ i : r, wA k = ι i ∧ wB k = κ i := by
        by_contra! hall
        choose b hb using hall
        exact hne ⟨b, funext fun k ↦ (hb k).1, funext fun k ↦ (hb k).2⟩
      rcases hk with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hψ_zero _ _ hk])
    let emb : (Fin 4 → r) ↪ (Fin 4 → m) × (Fin 4 → n) :=
      { toFun := fun b ↦ (fun k ↦ ι (b k), fun k ↦ κ (b k))
        inj' := fun b₁ b₂ h ↦ funext fun k ↦ ι.injective (congrFun (congrArg Prod.fst h) k) }
    rw [← Fintype.sum_prod_type', ← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))
      fun p _ hp ↦ hzero p.1 p.2 (fun ⟨b, h1, h2⟩ ↦ hp (Finset.mem_map.mpr
        ⟨b, Finset.mem_univ b, Prod.ext h1.symm h2.symm⟩))]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change (∏ k : Fin 4, ψ.ofLp (ι (b (π k)), κ (b (σ k))) *
        star (ψ.ofLp (ι (b k), κ (b k)))) =
      ∏ k : Fin 4, Matrix.diagonal (fun i : r ↦ (lam i : ℂ)) (b ((π * σ⁻¹) k)) (b k)
    by_cases hmatch : ∀ k : Fin 4, b (π k) = b (σ k)
    · have hconj : ∀ k : Fin 4, b ((π * σ⁻¹) k) = b k := fun k ↦ by
        simpa [Equiv.Perm.mul_apply] using hmatch (σ⁻¹ k)
      have hL :
          (∏ k : Fin 4, ψ.ofLp (ι (b (π k)), κ (b (σ k))) *
            star (ψ.ofLp (ι (b k), κ (b k)))) =
          ∏ k : Fin 4, (lam (b k) : ℂ) := by
        have h1 : (∏ k : Fin 4, ψ.ofLp (ι (b (π k)), κ (b (σ k)))) =
            ∏ k : Fin 4, (Real.sqrt (lam (b k)) : ℂ) := by
          have h2 : (∏ k : Fin 4, ψ.ofLp (ι (b (π k)), κ (b (σ k)))) =
              ∏ k : Fin 4, ψ.ofLp (ι (b (σ k)), κ (b (σ k))) :=
            Finset.prod_congr rfl fun k _ ↦ by rw [hmatch k]
          rw [h2, Equiv.prod_comp σ (fun k ↦ ψ.ofLp (ι (b k), κ (b k)))]
          exact Finset.prod_congr rfl fun k _ ↦ hψ_val (b k)
        rw [Finset.prod_mul_distrib, h1, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        rw [hψ_val, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (hnonneg _)]
      rw [hL]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hck : b (π (σ⁻¹ k)) = b k := by simpa [Equiv.Perm.mul_apply] using hconj k
      rw [Equiv.Perm.mul_apply, hck, Matrix.diagonal_apply_eq]
    · push Not at hmatch
      rcases hmatch with ⟨k₀, hk₀⟩
      have hL : ψ.ofLp (ι (b (π k₀)), κ (b (σ k₀))) = 0 :=
        hψ_zero _ _ fun ⟨i, hi1, hi2⟩ ↦ hk₀ ((ι.injective hi1).trans (κ.injective hi2).symm)
      have hR : (Matrix.diagonal (fun i : r ↦ (lam i : ℂ)))
          (b ((π * σ⁻¹) (σ k₀))) (b (σ k₀)) = 0 := by
        simp [Equiv.Perm.mul_apply, hk₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hL]),
        Finset.prod_eq_zero (Finset.mem_univ (σ k₀)) hR]
  rw [hsum, hcollapse, sum_prod_perm_eq_prod_partition_trace_pow]
  have hpart : (π * σ⁻¹).partition.parts = (σ⁻¹ * π).partition.parts := by
    have hc : IsConj (σ⁻¹ * π) (π * σ⁻¹) := isConj_iff.mpr ⟨σ, by group⟩
    exact congrArg Nat.Partition.parts (Equiv.Perm.partition_eq_of_isConj.mp hc).symm
  rw [hpart]
  congr 1
  refine Multiset.map_congr rfl fun L _ ↦ ?_
  rw [Matrix.diagonal_pow, Matrix.trace_diagonal]
  simp

/-- Specialized 4-copy permutation trace for `schmidtRefState ι lam`. -/
theorem trace_permOp_prod_schmidtRef_kroneckerPower {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (π σ : Equiv.Perm (Fin 4)) (ι : m ↪ n)
    {lam : m → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) :
    ((permOp m π ⊗ₖ permOp n σ) *
      Matrix.reindex (bipartiteCopyEquiv m n 4) (bipartiteCopyEquiv m n 4)
        ((schmidtRefState ι lam).kroneckerPower (Fin 4))).trace =
      ((σ⁻¹ * π).partition.parts.map fun L ↦ ∑ i : m, (lam i : ℂ) ^ L).prod := by
  have heq : schmidtRefVec ι lam = schmidtBasisVec (Function.Embedding.refl m) ι lam := by
    ext ⟨x, y⟩
    simp only [schmidtRefVec_apply, schmidtBasisVec_apply, Function.Embedding.refl_apply]
    rw [Finset.sum_eq_single x (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1.symm hi)
      (by simp)]
    simp
  rw [schmidtRefState_def, heq]
  exact trace_permOp_prod_schmidtBasisVec_kroneckerPower π σ (Function.Embedding.refl m) ι hnonneg

/-! ### Part 3: Proposition 2 (Eqs. 28–29) and Appendix H -/

private abbrev P4 := Fin 4 × Fin 4 × Fin 4 × Fin 4

private def p4App (p : P4) (i : Fin 4) : Fin 4 :=
  match i.1 with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2.1 | _ => p.2.2.2

private def p4Mul (p q : P4) : P4 :=
  (p4App p (p4App q 0), p4App p (p4App q 1), p4App p (p4App q 2), p4App p (p4App q 3))

private def p4Pre (p : P4) (y : Fin 4) : Fin 4 :=
  if p.1 = y then 0 else if p.2.1 = y then 1 else if p.2.2.1 = y then 2 else 3

private def p4Inv (p : P4) : P4 := (p4Pre p 0, p4Pre p 1, p4Pre p 2, p4Pre p 3)

private def isP4 (p : P4) : Bool :=
  decide (p4Mul p (p4Inv p) = (0, 1, 2, 3) ∧ p4Mul (p4Inv p) p = (0, 1, 2, 3))

private lemma p4App_eq_of_mul_id {p q : P4} (h : p4Mul p q = (0, 1, 2, 3)) (x : Fin 4) :
    p4App p (p4App q x) = x := by
  fin_cases x
  · exact congrArg Prod.fst h
  · exact congrArg (fun r : P4 ↦ r.2.1) h
  · exact congrArg (fun r : P4 ↦ r.2.2.1) h
  · exact congrArg (fun r : P4 ↦ r.2.2.2) h

private def p4ToPerm (p : P4) : Equiv.Perm (Fin 4) :=
  if hp : isP4 p = true then
    { toFun := p4App p
      invFun := p4App (p4Inv p)
      left_inv := fun x ↦ p4App_eq_of_mul_id ((decide_eq_true_eq.mp hp).2) x
      right_inv := fun x ↦ p4App_eq_of_mul_id ((decide_eq_true_eq.mp hp).1) x }
  else 1

private def permToP4 (π : Equiv.Perm (Fin 4)) : P4 := (π 0, π 1, π 2, π 3)

private lemma p4App_permToP4 (π : Equiv.Perm (Fin 4)) (x : Fin 4) :
    p4App (permToP4 π) x = π x := by
  fin_cases x <;> rfl

private lemma permToP4_inj : Function.Injective permToP4 := fun σ τ h ↦
  Equiv.ext fun x ↦ by rw [← p4App_permToP4 σ x, ← p4App_permToP4 τ x, h]

private lemma permToP4_mul (σ π : Equiv.Perm (Fin 4)) :
    permToP4 (σ * π) = p4Mul (permToP4 σ) (permToP4 π) := by
  conv_rhs => simp only [p4Mul, p4App_permToP4]
  rfl

private lemma p4Pre_permToP4 (σ : Equiv.Perm (Fin 4)) (y : Fin 4) :
    p4Pre (permToP4 σ) y = σ⁻¹ y := by
  obtain ⟨x, rfl⟩ := σ.surjective y
  change p4Pre (permToP4 σ) (σ x) = σ.symm (σ x)
  rw [Equiv.symm_apply_apply]
  dsimp [p4Pre, permToP4]
  fin_cases x <;> simp [σ.injective.eq_iff]

private lemma permToP4_inv (σ : Equiv.Perm (Fin 4)) :
    permToP4 σ⁻¹ = p4Inv (permToP4 σ) :=
  Prod.ext (p4Pre_permToP4 σ 0).symm
    (Prod.ext (p4Pre_permToP4 σ 1).symm
      (Prod.ext (p4Pre_permToP4 σ 2).symm (p4Pre_permToP4 σ 3).symm))

private lemma permToP4_p4ToPerm {p : P4} (hp : isP4 p = true) :
    permToP4 (p4ToPerm p) = p := by
  simp only [p4ToPerm, hp, ↓reduceDIte]; rfl

private def p4Tag (p : P4) : Fin 5 :=
  let fix := (if p.1 = 0 then 1 else 0) + (if p.2.1 = 1 then 1 else 0) +
    (if p.2.2.1 = 2 then 1 else 0) + (if p.2.2.2 = 3 then 1 else 0)
  match fix with | 4 => 0 | 2 => 1 | 1 => 3 | _ => if p4Mul p p = (0, 1, 2, 3) then 2 else 4

private def p4QTag (p : P4) : Fin 3 :=
  match (p4Tag p).1 with | 1 => 0 | 4 => 0 | 3 => 1 | _ => 2

private def s4List : List P4 :=
  [ (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
    (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
    (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
    (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0) ]

private def s4RepP4 : Fin 5 → P4
  | 0 => (0,1,2,3) | 1 => (0,1,3,2) | 2 => (1,0,3,2) | 3 => (0,2,3,1) | 4 => (1,2,3,0)

private def s4Reps5 : Fin 5 → Equiv.Perm (Fin 4)
  | 0 => 1
  | 1 => Equiv.swap 2 3
  | 2 => Equiv.swap 0 1 * Equiv.swap 2 3
  | 3 => Equiv.swap 1 3 * Equiv.swap 1 2
  | 4 => List.formPerm [0, 1, 2, 3]

private def s4RepParts5 : Fin 5 → List ℕ
  | 0 => [1, 1, 1, 1] | 1 => [2, 1, 1] | 2 => [2, 2] | 3 => [3, 1] | 4 => [4]

private def s4List_ok : Bool :=
  s4List.Nodup && decide (s4List.length = 24) && s4List.all isP4 &&
  s4List.all (fun p ↦ s4List.any (fun g ↦ decide (p4Mul g (s4RepP4 (p4Tag p)) = p4Mul p g)))

private lemma s4List_ok_eq : s4List_ok = true := by decide

private lemma s4List_nodup : s4List.Nodup := by
  have h := s4List_ok_eq
  simp only [s4List_ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

private lemma s4List_isP4 {p : P4} (hp : p ∈ s4List) : isP4 p = true := by
  have h := s4List_ok_eq
  simp only [s4List_ok, Bool.and_eq_true, List.all_eq_true] at h
  exact h.1.2 p hp

private lemma s4Perms_nodup : (s4List.map p4ToPerm).Nodup := by
  refine List.Nodup.of_map permToP4 ?_
  rw [List.map_map]
  change (List.map (fun p ↦ permToP4 (p4ToPerm p)) s4List).Nodup
  rw [List.map_congr_left (fun p hp ↦ permToP4_p4ToPerm (s4List_isP4 hp)), List.map_id']
  exact s4List_nodup

private lemma s4Perms_univ : (s4List.map p4ToPerm).toFinset = Finset.univ := by
  refine Finset.eq_univ_of_card _ ?_
  rw [List.toFinset_card_of_nodup s4Perms_nodup, List.length_map, Fintype.card_perm,
    Fintype.card_fin]
  have h := s4List_ok_eq
  simp only [s4List_ok, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1.1.2]; decide

private lemma isConj_s4Rep_p4Tag (π : Equiv.Perm (Fin 4)) :
    IsConj (s4Reps5 (p4Tag (permToP4 π))) π := by
  have hmem : π ∈ s4List.map p4ToPerm :=
    List.mem_toFinset.mp (s4Perms_univ.symm ▸ Finset.mem_univ π)
  rcases List.mem_map.mp hmem with ⟨p, hp, rfl⟩
  have hpt := permToP4_p4ToPerm (s4List_isP4 hp)
  have hconj_all : s4List.all (fun x ↦ s4List.any (fun g ↦
      decide (p4Mul g (s4RepP4 (p4Tag x)) = p4Mul x g))) = true := by
    have h := s4List_ok_eq
    simp only [s4List_ok, Bool.and_eq_true] at h
    exact h.2
  obtain ⟨g, hg, hconj⟩ := List.any_eq_true.mp (List.all_eq_true.mp hconj_all p hp)
  have hgt := permToP4_p4ToPerm (s4List_isP4 hg)
  have hrep : ∀ u : Fin 5, permToP4 (s4Reps5 u) = s4RepP4 u := by decide
  rw [hpt]
  have hmul : p4ToPerm g * s4Reps5 (p4Tag p) = p4ToPerm p * p4ToPerm g := by
    apply permToP4_inj
    rw [permToP4_mul, permToP4_mul, hgt, hpt, hrep]
    exact decide_eq_true_eq.mp hconj
  exact isConj_iff.mpr ⟨p4ToPerm g, mul_inv_eq_of_eq_mul hmul⟩

private lemma perm_partition_parts_eq_p4Tag (π : Equiv.Perm (Fin 4)) :
    π.partition.parts = ↑(s4RepParts5 (p4Tag (permToP4 π))) := by
  have hc : ∀ t : Fin 5, (s4Reps5 t).cycleType = match t with
      | 0 => 0 | 1 => {2} | 2 => {2, 2} | 3 => {3} | 4 => {4}
    | ⟨0, _⟩ => by simp [s4Reps5]
    | ⟨1, _⟩ => by
      change (Equiv.swap (2 : Fin 4) 3).cycleType = {2}
      exact Equiv.Perm.isSwap_iff_cycleType.mp (by rw [Equiv.Perm.swap_isSwap_iff]; decide)
    | ⟨2, _⟩ => Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
    | ⟨3, _⟩ =>
      (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)).cycleType
    | ⟨4, _⟩ => by
      have hcyc : (List.formPerm [(0 : Fin 4), 1, 2, 3]).IsCycle :=
        List.isCycle_formPerm (by decide) (by decide)
      have hsupp : (List.formPerm [(0 : Fin 4), 1, 2, 3]).support = Finset.univ := by
        rw [List.support_formPerm_of_nodup _ (by decide) (by decide)]; decide
      change (List.formPerm [(0 : Fin 4), 1, 2, 3]).cycleType = {4}
      rw [hcyc.cycleType, hsupp]; decide
  have hpart := Equiv.Perm.partition_eq_of_isConj.mp (isConj_s4Rep_p4Tag π)
  rw [← congrArg Nat.Partition.parts hpart, Equiv.Perm.parts_partition, Fintype.card_fin,
    ← Equiv.Perm.sum_cycleType, hc]
  generalize p4Tag (permToP4 π) = t
  fin_cases t <;> decide

private lemma pauliQTwirlCoeff_eq_qTag (d : ℂ) (π : Equiv.Perm (Fin 4)) :
    pauliQTwirlCoeff d π =
      (match (p4QTag (permToP4 π)).1 with
      | 0 => -d
      | 1 => 3
      | _ => d ^ 2 - 6) / (d ^ 2 * (d ^ 2 - 9)) := by
  rcases isConj_iff.mp (isConj_s4Rep_p4Tag π) with ⟨g, hg⟩
  have hsgn : Equiv.Perm.sign π = match (p4Tag (permToP4 π)).1 with
      | 1 => -1 | 4 => -1 | _ => 1 := by
    conv_lhs => rw [← hg, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
      mul_right_comm, Int.units_mul_self, one_mul]
    have hrep : ∀ t : Fin 5, Equiv.Perm.sign (s4Reps5 t) =
        match t.1 with | 1 => -1 | 4 => -1 | _ => 1 := by decide
    exact hrep _
  have hord : orderOf π = match (p4Tag (permToP4 π)).1 with
      | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | _ => 4 := by
    conv_lhs => rw [← hg, ← MulAut.conj_apply, MulEquiv.orderOf_eq]
    have hrep : ∀ t : Fin 5, orderOf (s4Reps5 t) =
        match t.1 with | 0 => 1 | 1 => 2 | 2 => 2 | 3 => 3 | _ => 4 := by
      intro t; rw [← Equiv.Perm.lcm_cycleType]
      fin_cases t
      · simp [s4Reps5]
      · have hct : (Equiv.swap (2 : Fin 4) 3).cycleType = {2} :=
          Equiv.Perm.isSwap_iff_cycleType.mp (by rw [Equiv.Perm.swap_isSwap_iff]; decide)
        simp [s4Reps5, hct]
      · have hct : (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3).cycleType = {2, 2} :=
          Equiv.Perm.cycleType_swap_mul_swap_of_nodup (by decide)
        simp [s4Reps5, hct]
      · have hct : (Equiv.swap (1 : Fin 4) 3 * Equiv.swap 1 2).cycleType = {3} :=
          (Equiv.Perm.isThreeCycle_swap_mul_swap_same (by decide) (by decide) (by decide)).cycleType
        simp [s4Reps5, hct]
      · have hcyc : (List.formPerm [(0 : Fin 4), 1, 2, 3]).IsCycle :=
          List.isCycle_formPerm (by decide) (by decide)
        have hsupp : (List.formPerm [(0 : Fin 4), 1, 2, 3]).support = Finset.univ := by
          rw [List.support_formPerm_of_nodup _ (by decide) (by decide)]; decide
        change (List.formPerm [(0 : Fin 4), 1, 2, 3]).cycleType.lcm = 4
        rw [hcyc.cycleType, hsupp]; decide
    exact hrep _
  rw [pauliQTwirlCoeff_def, hsgn, hord, p4QTag]
  rcases h : p4Tag (permToP4 π) with ⟨k, hk⟩
  interval_cases k <;> simp

private def s4PairCount (t : Fin 5) (a b : Fin 3) : ℕ :=
  (s4List.map fun p ↦ (s4List.filter fun q ↦
    p4Tag (p4Mul (p4Inv q) p) == t && p4QTag p == a && p4QTag q == b).length).sum

private def s4PairCountExpected : Fin 5 → Fin 3 → Fin 3 → ℕ
  | 0, 0, 0 => 12 | 0, 1, 1 => 8  | 0, 2, 2 => 4
  | 1, 0, 1 => 48 | 1, 0, 2 => 24 | 1, 1, 0 => 48 | 1, 2, 0 => 24
  | 2, 0, 0 => 36 | 2, 1, 1 => 24 | 2, 2, 2 => 12
  | 3, 0, 0 => 96 | 3, 1, 1 => 32 | 3, 1, 2 => 32 | 3, 2, 1 => 32
  | 4, 0, 1 => 48 | 4, 0, 2 => 24 | 4, 1, 0 => 48 | 4, 2, 0 => 24
  | _, _, _ => 0

private lemma s4PairCount_eq_expected :
    ∀ t : Fin 5, ∀ a b : Fin 3, s4PairCount t a b = s4PairCountExpected t a b := by decide

/-- Coefficient $\alpha$ of Proposition 2 (Section 4, Eq. 29). -/
@[nolint defsWithUnderscore]
noncomputable def schmidtAlpha (dA dB : ℝ) : ℝ :=
  1 - (4 / 3) * (8 / (dA * dB) + 5 / ((dA + 3) * (dB + 3)) - 1 / ((dA - 3) * (dB - 3)))

/-- Definitional unfolding of `schmidtAlpha`. -/
lemma schmidtAlpha_def (dA dB : ℝ) :
    schmidtAlpha dA dB =
      1 - (4 / 3) * (8 / (dA * dB) + 5 / ((dA + 3) * (dB + 3)) - 1 / ((dA - 3) * (dB - 3))) := by
  rfl

/-- Coefficient $\beta$ of Proposition 2 (Section 4, Eq. 29). -/
@[nolint defsWithUnderscore]
noncomputable def schmidtBeta (dA dB : ℝ) : ℝ :=
  8 / ((dA + 3) * (dB + 3)) + 16 / (dA * dB)

/-- Definitional unfolding of `schmidtBeta`. -/
lemma schmidtBeta_def (dA dB : ℝ) :
    schmidtBeta dA dB = 8 / ((dA + 3) * (dB + 3)) + 16 / (dA * dB) := by rfl

/-- Coefficient $\gamma$ of Proposition 2 (Section 4, Eq. 29). -/
@[nolint defsWithUnderscore]
noncomputable def schmidtGamma (dA dB : ℝ) : ℝ :=
  -(4 * (dA * dB + 9) / ((dA ^ 2 - 9) * (dB ^ 2 - 9)) + 8 / (dA * dB))

/-- Definitional unfolding of `schmidtGamma`. -/
lemma schmidtGamma_def (dA dB : ℝ) :
    schmidtGamma dA dB = -(4 * (dA * dB + 9) / ((dA ^ 2 - 9) * (dB ^ 2 - 9)) + 8 / (dA * dB)) := by
  rfl

/-- Coefficient $\delta$ of Proposition 2 (Section 4, Eq. 29). -/
@[nolint defsWithUnderscore]
noncomputable def schmidtDelta (dA dB : ℝ) : ℝ :=
  -(96 * (dA ^ 2 + dA * dB + dB ^ 2 - 9) / (dA * (dA ^ 2 - 9) * dB * (dB ^ 2 - 9)))

/-- Definitional unfolding of `schmidtDelta`. -/
lemma schmidtDelta_def (dA dB : ℝ) :
    schmidtDelta dA dB =
      -(96 * (dA ^ 2 + dA * dB + dB ^ 2 - 9) / (dA * (dA ^ 2 - 9) * dB * (dB ^ 2 - 9))) := by
  rfl

/-- Coefficient $\mu$ of Proposition 2 (Section 4, Eq. 29). -/
@[nolint defsWithUnderscore]
noncomputable def schmidtMu (dA dB : ℝ) : ℝ :=
  24 * (dA + dB) / ((dA ^ 2 - 9) * (dB ^ 2 - 9))

/-- Definitional unfolding of `schmidtMu`. -/
lemma schmidtMu_def (dA dB : ℝ) :
    schmidtMu dA dB = 24 * (dA + dB) / ((dA ^ 2 - 9) * (dB ^ 2 - 9)) := by rfl

/-- Appendix H coefficient $\alpha''$ (Eq. 1877). -/
@[nolint defsWithUnderscore]
noncomputable def schmidtAlpha'' (dA dB : ℝ) : ℝ :=
  1 - (1 / 3) * (8 / (dA * dB) + 2 / ((dA + 3) * (dB + 3)) + 2 / ((dA - 3) * (dB - 3)))

/-- Definitional unfolding of `schmidtAlpha''`. -/
lemma schmidtAlpha''_def (dA dB : ℝ) :
    schmidtAlpha'' dA dB =
      1 - (1 / 3) * (8 / (dA * dB) + 2 / ((dA + 3) * (dB + 3)) + 2 / ((dA - 3) * (dB - 3))) := by
  rfl

/-- Appendix H coefficient $\beta''$ (Eq. 1878). -/
@[nolint defsWithUnderscore]
noncomputable def schmidtBeta'' (dA dB : ℝ) : ℝ :=
  24 * (dA + dB) / ((dA ^ 2 - 9) * (dB ^ 2 - 9))

/-- Definitional unfolding of `schmidtBeta''`. -/
lemma schmidtBeta''_def (dA dB : ℝ) :
    schmidtBeta'' dA dB = 24 * (dA + dB) / ((dA ^ 2 - 9) * (dB ^ 2 - 9)) := by rfl

/-- Appendix H coefficient $\gamma''$ (Eq. 1879). -/
@[nolint defsWithUnderscore]
noncomputable def schmidtGamma'' (dA dB : ℝ) : ℝ :=
  4 * (dA * dB + 9) / ((dA ^ 2 - 9) * (dB ^ 2 - 9)) + 8 / (dA * dB)

/-- Definitional unfolding of `schmidtGamma''`. -/
lemma schmidtGamma''_def (dA dB : ℝ) :
    schmidtGamma'' dA dB = 4 * (dA * dB + 9) / ((dA ^ 2 - 9) * (dB ^ 2 - 9)) + 8 / (dA * dB) := by
  rfl

private lemma two_pow_sub_three_ne_zero (n : ℕ) : (2 : ℝ) ^ n - 3 ≠ 0 := by
  intro h
  have hnat : (2 : ℕ) ^ n = 3 := Nat.cast_injective (by simpa using sub_eq_zero.mp h :
    ((2 ^ n : ℕ) : ℝ) = 3)
  cases n with
  | zero => norm_num at hnat
  | succ k => have : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega); omega

private lemma two_pow_sq_sub_nine_real_ne_zero (n : ℕ) : ((2 : ℝ) ^ n) ^ 2 - 9 ≠ 0 := by
  have hfac : ((2 : ℝ) ^ n) ^ 2 - 9 = ((2 : ℝ) ^ n - 3) * ((2 : ℝ) ^ n + 3) := by ring
  rw [hfac]; exact mul_ne_zero (two_pow_sub_three_ne_zero n) (by positivity)

private lemma twoPow_denoms_ne_zero (nA nB : ℕ) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    dA ≠ 0 ∧ dB ≠ 0 ∧ dA - 3 ≠ 0 ∧ dB - 3 ≠ 0 ∧
      dA + 3 ≠ 0 ∧ dB + 3 ≠ 0 ∧ dA ^ 2 - 9 ≠ 0 ∧ dB ^ 2 - 9 ≠ 0 := by
  intro dA dB
  exact ⟨pow_ne_zero nA (by norm_num), pow_ne_zero nB (by norm_num),
    two_pow_sub_three_ne_zero nA, two_pow_sub_three_ne_zero nB,
    by positivity, by positivity,
    two_pow_sq_sub_nine_real_ne_zero nA, two_pow_sq_sub_nine_real_ne_zero nB⟩

private noncomputable def qR (d : ℝ) : Fin 3 → ℝ
  | 0 => -d / (d ^ 2 * (d ^ 2 - 9))
  | 1 => 3 / (d ^ 2 * (d ^ 2 - 9))
  | 2 => (d ^ 2 - 6) / (d ^ 2 * (d ^ 2 - 9))

private noncomputable def valR (s2 s3 s4 : ℝ) : Fin 5 → ℝ
  | 0 => 1
  | 1 => s2
  | 2 => s2 ^ 2
  | 3 => s3
  | 4 => s4

private lemma appH_alg {dA dB s2 s3 s4 : ℝ}
    (hdA0 : dA ≠ 0) (hdB0 : dB ≠ 0) (hdA3m : dA - 3 ≠ 0) (hdB3m : dB - 3 ≠ 0)
    (hdA3p : dA + 3 ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    1 - dA * dB * ∑ t : Fin 5, ∑ a : Fin 3, ∑ b : Fin 3,
        (s4PairCountExpected t a b : ℝ) * qR dA a * qR dB b * valR s2 s3 s4 t =
      schmidtAlpha'' dA dB + schmidtBeta'' dA dB * s2 - schmidtGamma'' dA dB * s2 ^ 2 +
        schmidtDelta dA dB * s3 + schmidtMu dA dB * s4 := by
  rw [schmidtAlpha''_def, schmidtBeta''_def, schmidtGamma''_def, schmidtDelta_def, schmidtMu_def]
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, s4PairCountExpected, qR, valR,
    Nat.cast_zero, zero_mul, add_zero, zero_add]
  rw [show dA ^ 2 - 9 = (dA - 3) * (dA + 3) by ring,
    show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]
  field_simp [hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p]
  ring

/-- **Appendix H formula** (Eqs. 1869–1880, with the corrected
$-\gamma'' (\sum_i \lambda_i^2)^2$ sign at line 1871): exact polynomial in $\sum_i \lambda_i^k$. -/
theorem schmidtOrbitAvgM_schmidtRef_appH {nA nB : ℕ} (ι : QubitIdx nA ↪ QubitIdx nB)
    {lam : QubitIdx nA → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    let s2 : ℝ := ∑ i, lam i ^ 2
    let s3 : ℝ := ∑ i, lam i ^ 3
    let s4 : ℝ := ∑ i, lam i ^ 4
    schmidtOrbitAvgM (schmidtRefState ι lam) =
      schmidtAlpha'' dA dB + schmidtBeta'' dA dB * s2 - schmidtGamma'' dA dB * s2 ^ 2 +
        schmidtDelta dA dB * s3 + schmidtMu dA dB * s4 := by
  intro dA dB s2 s3 s4
  let _ : SecondCountableTopology (Matrix.unitaryGroup (QubitIdx nA) ℂ) :=
    (⟨rfl⟩ : Topology.IsInducing (Subtype.val : _ → Matrix _ _ ℂ)).secondCountableTopology
  let μ := (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nA) ℂ)).prod
    (TauCeti.haarProb (Matrix.unitaryGroup (QubitIdx nB) ℂ))
  let s2C : ℂ := (s2 : ℂ)
  let s3C : ℂ := (s3 : ℂ)
  let s4C : ℂ := (s4 : ℂ)
  let dAC : ℂ := (dA : ℂ)
  let dBC : ℂ := (dB : ℂ)
  have hsumC' : ∑ i : QubitIdx nA, (lam i : ℂ) = 1 := by
    simpa [← Complex.ofReal_sum] using congrArg Complex.ofReal hsum
  have hs2C : ∑ i : QubitIdx nA, (lam i : ℂ) ^ 2 = s2C := by simp [s2C, s2, ← Complex.ofReal_pow]
  have hs3C : ∑ i : QubitIdx nA, (lam i : ℂ) ^ 3 = s3C := by simp [s3C, s3, ← Complex.ofReal_pow]
  have hs4C : ∑ i : QubitIdx nA, (lam i : ℂ) ^ 4 = s4C := by simp [s4C, s4, ← Complex.ofReal_pow]
  let valT : Fin 5 → ℂ
    | 0 => 1 | 1 => s2C | 2 => s2C ^ 2 | 3 => s3C | 4 => s4C
  have htau (π σ : Equiv.Perm (Fin 4)) :
      ((σ⁻¹ * π).partition.parts.map fun L ↦ ∑ i : QubitIdx nA, (lam i : ℂ) ^ L).prod =
        valT (p4Tag (p4Mul (p4Inv (permToP4 σ)) (permToP4 π))) := by
    rw [← permToP4_inv, ← permToP4_mul, perm_partition_parts_eq_p4Tag]
    rcases h : p4Tag (permToP4 (σ⁻¹ * π)) with ⟨k, hk⟩
    interval_cases k <;> simp [s4RepParts5, valT, hsumC', hs2C, hs3C, hs4C]
    ring
  let qC (d : ℂ) : Fin 3 → ℂ
    | 0 => -d / (d ^ 2 * (d ^ 2 - 9))
    | 1 => 3 / (d ^ 2 * (d ^ 2 - 9))
    | 2 => (d ^ 2 - 6) / (d ^ 2 * (d ^ 2 - 9))
  have hqA (π : Equiv.Perm (Fin 4)) :
      pauliQTwirlCoeff dAC π = qC dAC (p4QTag (permToP4 π)) := by
    rw [pauliQTwirlCoeff_eq_qTag]
    rcases h : p4QTag (permToP4 π) with ⟨k, hk⟩; interval_cases k <;> rfl
  have hqB (σ : Equiv.Perm (Fin 4)) :
      pauliQTwirlCoeff dBC σ = qC dBC (p4QTag (permToP4 σ)) := by
    rw [pauliQTwirlCoeff_eq_qTag]
    rcases h : p4QTag (permToP4 σ) with ⟨k, hk⟩; interval_cases k <;> rfl
  have hI :
      (∫ p : Matrix.unitaryGroup (QubitIdx nA) ℂ × Matrix.unitaryGroup (QubitIdx nB) ℂ,
        (pauliQ (nA + nB) * (Matrix.reindex (qubitSplitEquiv nA nB).symm
          (qubitSplitEquiv nA nB).symm (bipartiteUnitaryConj p.1 p.2
            (schmidtRefState ι lam))).kroneckerPower (Fin 4)).trace ∂μ) =
      ∑ t : Fin 5, ∑ a : Fin 3, ∑ b : Fin 3,
        (s4PairCountExpected t a b : ℂ) * qC dAC a * qC dBC b * valT t := by
    rw [haarIntegral_trace_pauliQ_bipartiteUnitaryConj]
    have htr (π σ : Equiv.Perm (Fin 4)) :
        pauliQTwirlCoeff dAC π * pauliQTwirlCoeff dBC σ *
          ((permOp (QubitIdx nA) π ⊗ₖ permOp (QubitIdx nB) σ) *
            Matrix.reindex (bipartiteCopyEquiv (QubitIdx nA) (QubitIdx nB) 4)
              (bipartiteCopyEquiv (QubitIdx nA) (QubitIdx nB) 4)
              ((schmidtRefState ι lam).kroneckerPower (Fin 4))).trace =
          qC dAC (p4QTag (permToP4 π)) * qC dBC (p4QTag (permToP4 σ)) *
            valT (p4Tag (p4Mul (p4Inv (permToP4 σ)) (permToP4 π))) := by
      rw [trace_permOp_prod_schmidtRef_kroneckerPower π σ ι hnonneg, htau, hqA, hqB]
    have hcastA : ((2 : ℂ) ^ nA) = dAC := by simp [dAC, dA]
    have hcastB : ((2 : ℂ) ^ nB) = dBC := by simp [dBC, dB]
    simp_rw [hcastA, hcastB, htr]
    rw [← s4Perms_univ, List.sum_toFinset _ s4Perms_nodup, List.map_map,
      ← List.sum_toFinset _ s4List_nodup]
    simp only [Function.comp_def]
    have hsimp (p : P4) (hp : p ∈ s4List) :
        (∑ σ : Equiv.Perm (Fin 4),
          qC dAC (p4QTag (permToP4 (p4ToPerm p))) * qC dBC (p4QTag (permToP4 σ)) *
            valT (p4Tag (p4Mul (p4Inv (permToP4 σ)) (permToP4 (p4ToPerm p))))) =
        ∑ t : Fin 5, ∑ a : Fin 3, ∑ b : Fin 3,
          ((s4List.filter fun q ↦ p4Tag (p4Mul (p4Inv q) p) == t && p4QTag p == a &&
            p4QTag q == b).length : ℂ) * qC dAC a * qC dBC b * valT t := by
      rw [permToP4_p4ToPerm (s4List_isP4 hp), ← s4Perms_univ,
        List.sum_toFinset _ s4Perms_nodup, List.map_map, ← List.sum_toFinset _ s4List_nodup]
      simp only [Function.comp_def]
      have hterm (q : P4) (hq : q ∈ s4List) :
          qC dAC (p4QTag p) * qC dBC (p4QTag (permToP4 (p4ToPerm q))) *
            valT (p4Tag (p4Mul (p4Inv (permToP4 (p4ToPerm q))) p)) =
          ∑ t : Fin 5, ∑ a : Fin 3, ∑ b : Fin 3,
            (if p4Tag (p4Mul (p4Inv q) p) = t ∧ p4QTag p = a ∧ p4QTag q = b then (1 : ℂ) else 0) *
              qC dAC a * qC dBC b * valT t := by
        rw [permToP4_p4ToPerm (s4List_isP4 hq)]
        rw [Finset.sum_eq_single (p4Tag (p4Mul (p4Inv q) p)) (fun t _ ht ↦
          Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ht.symm]) (by simp)]
        rw [Finset.sum_eq_single (p4QTag p) (fun a _ ha ↦
          Finset.sum_eq_zero fun b _ ↦ by simp [ha.symm]) (by simp)]
        rw [Finset.sum_eq_single (p4QTag q) (fun b _ hb ↦ by simp [hb.symm]) (by simp)]
        simp
      rw [Finset.sum_congr rfl fun q hq ↦ hterm q (List.mem_toFinset.mp hq)]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [← Finset.sum_mul]
      congr 3
      let pred : P4 → Bool := fun q ↦
        p4Tag (p4Mul (p4Inv q) p) == t && p4QTag p == a && p4QTag q == b
      have hsum :
          (∑ x ∈ s4List.toFinset,
            if p4Tag (p4Mul (p4Inv x) p) = t ∧ p4QTag p = a ∧ p4QTag x = b
            then (1 : ℂ) else 0) =
          ((s4List.toFinset.filter (fun x ↦ pred x = true)).card : ℂ) := by
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hp : pred x = true ↔
            (p4Tag (p4Mul (p4Inv x) p) = t ∧ p4QTag p = a ∧ p4QTag x = b) := by
          simp [pred, Bool.and_eq_true, beq_iff_eq, and_assoc]
        by_cases hx : pred x = true
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (hp.mp hx) h), Nat.cast_one]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx),
            ite_eq_right_iff.mpr (fun h ↦ absurd (hp.mpr h) hx), Nat.cast_zero]
      have hlen :
          (s4List.toFinset.filter (fun x ↦ pred x = true)).card =
            (s4List.filter pred).length := by
        rw [← List.toFinset_card_of_nodup (s4List_nodup.filter pred)]
        congr 1; ext x; simp
      rw [hsum, hlen]
    simp only [s4Perms_univ]
    rw [Finset.sum_congr rfl fun p hp ↦ hsimp p (List.mem_toFinset.mp hp)]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [← Finset.sum_mul]
    have hcnt : (∑ p ∈ s4List.toFinset, ((s4List.filter fun q ↦
        p4Tag (p4Mul (p4Inv q) p) == t && p4QTag p == a && p4QTag q == b).length : ℂ)) =
        (s4PairCountExpected t a b : ℂ) := by
      rw [← Nat.cast_sum, List.sum_toFinset _ s4List_nodup, ← s4PairCount,
        s4PairCount_eq_expected t a b]
    rw [hcnt]
  have hM : schmidtOrbitAvgM (schmidtRefState ι lam) =
      1 - dA * dB * (∫ p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
        Matrix.unitaryGroup (QubitIdx nB) ℂ,
        (pauliQ (nA + nB) * (Matrix.reindex (qubitSplitEquiv nA nB).symm
          (qubitSplitEquiv nA nB).symm (bipartiteUnitaryConj p.1 p.2
            (schmidtRefState ι lam))).kroneckerPower (Fin 4)).trace ∂μ).re := by
    rw [schmidtOrbitAvgM_def, schmidtOrbitAvg_def]
    have hcont_lin : Continuous (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
        Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
        (pauliQ (nA + nB) * (Matrix.reindex (qubitSplitEquiv nA nB).symm
          (qubitSplitEquiv nA nB).symm (bipartiteUnitaryConj p.1 p.2
            (schmidtRefState ι lam))).kroneckerPower (Fin 4)).trace) := by
      have hc1 : Continuous (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
          Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
          Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm
            (bipartiteUnitaryConj p.1 p.2 (schmidtRefState ι lam))) :=
        continuous_matrix fun i j ↦ (continuous_bipartiteUnitaryConj _).matrix_elem _ _
      have hc2 : Continuous (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
          Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
          (Matrix.reindex (qubitSplitEquiv nA nB).symm (qubitSplitEquiv nA nB).symm
            (bipartiteUnitaryConj p.1 p.2 (schmidtRefState ι lam))).kroneckerPower (Fin 4)) :=
        continuous_matrix fun σ τ ↦ by
          simp only [Matrix.kroneckerPower_apply]
          exact continuous_finsetProd _ fun r _ ↦ hc1.matrix_elem (σ r) (τ r)
      exact (continuous_const.matrix_mul hc2).matrix_trace
    have hint_c : Integrable (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
        Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
        (pauliQ (nA + nB) * (Matrix.reindex (qubitSplitEquiv nA nB).symm
          (qubitSplitEquiv nA nB).symm (bipartiteUnitaryConj p.1 p.2
            (schmidtRefState ι lam))).kroneckerPower (Fin 4)).trace) μ := by
      dsimp only [μ]
      rw [← haarProb_prod_eq (Matrix.unitaryGroup (QubitIdx nA) ℂ)
        (Matrix.unitaryGroup (QubitIdx nB) ℂ)]
      exact TauCeti.integrable_continuousMap _ ⟨_, hcont_lin⟩
    have hre := Complex.reCLM.integral_comp_comm hint_c
    simp_rw [bipartiteStabilizerEntropy_def, linearStabilizerEntropy_def, stabilizerPurity_def]
    have hint_sp : Integrable (fun p : Matrix.unitaryGroup (QubitIdx nA) ℂ ×
        Matrix.unitaryGroup (QubitIdx nB) ℂ ↦
        (2 : ℝ) ^ (nA + nB) * (pauliQ (nA + nB) * (Matrix.reindex (qubitSplitEquiv nA nB).symm
          (qubitSplitEquiv nA nB).symm (bipartiteUnitaryConj p.1 p.2
            (schmidtRefState ι lam))).kroneckerPower (Fin 4)).trace.re) μ :=
      (Complex.reCLM.integrable_comp hint_c).const_mul _
    change (∫ p, 1 - (2 : ℝ) ^ (nA + nB) * _ ∂μ) = _
    rw [integral_sub (integrable_const _) hint_sp, integral_const, probReal_univ, one_smul,
      integral_const_mul]
    congr 1
    rw [show (2 : ℝ) ^ (nA + nB) = dA * dB by rw [pow_add], ← Complex.reCLM_apply, ← hre]
    rfl
  rw [hM, hI]
  obtain ⟨hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p, _, _⟩ := twoPow_denoms_ne_zero nA nB
  have hqC_eq (d : ℝ) (a : Fin 3) : qC (d : ℂ) a = (qR d a : ℂ) := by
    fin_cases a <;> simp [qC, qR]
  have hvalT_eq (t : Fin 5) : valT t = (valR s2 s3 s4 t : ℂ) := by
    fin_cases t <;> simp [valT, valR, s2C, s3C, s4C]
  have hCtoR :
      (∑ t : Fin 5, ∑ a : Fin 3, ∑ b : Fin 3,
        (s4PairCountExpected t a b : ℂ) * qC dAC a * qC dBC b * valT t).re =
      ∑ t : Fin 5, ∑ a : Fin 3, ∑ b : Fin 3,
        (s4PairCountExpected t a b : ℝ) * qR dA a * qR dB b * valR s2 s3 s4 t := by
    have hsumC :
        (∑ t : Fin 5, ∑ a : Fin 3, ∑ b : Fin 3,
          (s4PairCountExpected t a b : ℂ) * qC dAC a * qC dBC b * valT t) =
        ((∑ t : Fin 5, ∑ a : Fin 3, ∑ b : Fin 3,
          (s4PairCountExpected t a b : ℝ) * qR dA a * qR dB b * valR s2 s3 s4 t : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hqC_eq dA a, hqC_eq dB b, hvalT_eq t]
    rw [hsumC, Complex.ofReal_re]
  rw [hCtoR]
  exact appH_alg hdA0 hdB0 hdA3m hdB3m hdA3p hdB3p

private lemma schmidtRef_alg {dA dB e s3 s4 : ℝ}
    (hdA0 : dA ≠ 0) (hdB0 : dB ≠ 0) (hdA3m : dA - 3 ≠ 0) (hdB3m : dB - 3 ≠ 0)
    (hdA3p : dA + 3 ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    schmidtAlpha'' dA dB + schmidtBeta'' dA dB * (1 - e) - schmidtGamma'' dA dB * (1 - e) ^ 2 +
        schmidtDelta dA dB * s3 + schmidtMu dA dB * s4 =
      schmidtAlpha dA dB + schmidtBeta dA dB * e + schmidtGamma dA dB * e ^ 2 +
        schmidtDelta dA dB * s3 + schmidtMu dA dB * s4 := by
  rw [schmidtAlpha_def, schmidtBeta_def, schmidtGamma_def, schmidtAlpha''_def,
    schmidtBeta''_def, schmidtGamma''_def]
  rw [show dA ^ 2 - 9 = (dA - 3) * (dA + 3) by ring,
    show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]
  field_simp [hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p]
  ring

/-- **Proposition 2** (Section 4, Eqs. 28–29):
$\bar{M}(\psi^{\boldsymbol{\lambda}}) = \alpha + \beta e + \gamma e^2 + \delta \sum_i \lambda_i^3 +
\mu \sum_i \lambda_i^4$, where $e = 1 - \sum_i \lambda_i^2$. -/
theorem schmidtOrbitAvgM_schmidtRef {nA nB : ℕ} (ι : QubitIdx nA ↪ QubitIdx nB)
    {lam : QubitIdx nA → ℝ} (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    let e : ℝ := linearEntanglementEntropy (schmidtRefState ι lam)
    schmidtOrbitAvgM (schmidtRefState ι lam) =
      schmidtAlpha dA dB + schmidtBeta dA dB * e + schmidtGamma dA dB * e ^ 2 +
        schmidtDelta dA dB * (∑ i, lam i ^ 3) + schmidtMu dA dB * (∑ i, lam i ^ 4) := by
  intro dA dB e
  rw [schmidtOrbitAvgM_schmidtRef_appH ι hnonneg hsum]
  have he : ∑ i, lam i ^ 2 = 1 - e := by
    dsimp [e]; rw [linearEntanglementEntropy_schmidtRefState ι hnonneg]; ring
  rw [he]
  obtain ⟨hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p, _, _⟩ := twoPow_denoms_ne_zero nA nB
  exact schmidtRef_alg hdA0 hdB0 hdA3m hdB3m hdA3p hdB3p

/-! ### Part 4: Separable, Maximally Entangled, Stabilizer-Flat, and Repaired Asymptotics -/

private lemma separable_alg {dA dB : ℝ}
    (hdA0 : dA ≠ 0) (hdB0 : dB ≠ 0) (hdA3m : dA - 3 ≠ 0) (hdB3m : dB - 3 ≠ 0)
    (hdA3p : dA + 3 ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    schmidtAlpha dA dB + schmidtBeta dA dB * 0 + schmidtGamma dA dB * 0 ^ 2 +
        schmidtDelta dA dB * 1 + schmidtMu dA dB * 1 =
      1 - 16 / ((dA + 3) * (dB + 3)) := by
  rw [schmidtAlpha_def, schmidtBeta_def, schmidtGamma_def, schmidtDelta_def, schmidtMu_def]
  rw [show dA ^ 2 - 9 = (dA - 3) * (dA + 3) by ring,
    show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]
  field_simp [hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p]
  ring

/-- Separable-state corollary (Section 4, Eq. 30, line 535):
$\bar{M}((1, 0, \dots, 0)) = 1 - \frac{16}{(d_A + 3)(d_B + 3)}$. -/
theorem schmidtOrbitAvgM_separable {nA nB : ℕ} (ι : QubitIdx nA ↪ QubitIdx nB)
    (x₀ : QubitIdx nA) :
    schmidtOrbitAvgM (schmidtRefState ι (fun i ↦ if i = x₀ then (1 : ℝ) else 0)) =
      1 - 16 / (((2 : ℝ) ^ nA + 3) * ((2 : ℝ) ^ nB + 3)) := by
  let lam : QubitIdx nA → ℝ := fun i ↦ if i = x₀ then 1 else 0
  have hnonneg : ∀ i, 0 ≤ lam i := fun i ↦ by dsimp [lam]; split_ifs <;> norm_num
  have hsum : ∑ i, lam i = 1 := by simp [lam]
  have hs2 : ∑ i, lam i ^ 2 = 1 := by
    have hsq : ∀ i, lam i ^ 2 = lam i := fun i ↦ by dsimp [lam]; split_ifs <;> norm_num
    simp_rw [hsq, hsum]
  have hs3 : ∑ i, lam i ^ 3 = 1 := by
    have hc : ∀ i, lam i ^ 3 = lam i := fun i ↦ by dsimp [lam]; split_ifs <;> norm_num
    simp_rw [hc, hsum]
  have hs4 : ∑ i, lam i ^ 4 = 1 := by
    have hq : ∀ i, lam i ^ 4 = lam i := fun i ↦ by dsimp [lam]; split_ifs <;> norm_num
    simp_rw [hq, hsum]
  rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum,
    linearEntanglementEntropy_schmidtRefState ι hnonneg, hs2, hs3, hs4, sub_self]
  obtain ⟨hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p, _, _⟩ := twoPow_denoms_ne_zero nA nB
  exact separable_alg hdA0 hdB0 hdA3m hdB3m hdA3p hdB3p

private lemma maxEntangled_alg {dA dB : ℝ}
    (hdA0 : dA ≠ 0) (hdB0 : dB ≠ 0) (hdA3m : dA - 3 ≠ 0) (hdB3m : dB - 3 ≠ 0)
    (hdA3p : dA + 3 ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    schmidtAlpha dA dB + schmidtBeta dA dB * (1 - dA⁻¹) + schmidtGamma dA dB * (1 - dA⁻¹) ^ 2 +
        schmidtDelta dA dB * dA⁻¹ ^ 2 + schmidtMu dA dB * dA⁻¹ ^ 3 =
      (dA ^ 3 * dB ^ 3 - 9 * dA ^ 3 * dB - 4 * dA ^ 2 * dB ^ 2 + 24 * dA ^ 2 +
        12 * dA * dB - 24) / (dA ^ 3 * (dB - 3) * dB * (dB + 3)) := by
  rw [schmidtAlpha_def, schmidtBeta_def, schmidtGamma_def, schmidtDelta_def, schmidtMu_def]
  rw [show dA ^ 2 - 9 = (dA - 3) * (dA + 3) by ring,
    show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]
  field_simp [hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p]
  ring

/-- Maximally-entangled-state corollary (Section 4, line 539):
$\bar{M}((1/d_A, \dots, 1/d_A)) = \frac{d_A^3 d_B^3 - 9 d_A^3 d_B - 4 d_A^2 d_B^2 + 24 d_A^2 +
12 d_A d_B - 24}{d_A^3 (d_B - 3) d_B (d_B + 3)}$. -/
theorem schmidtOrbitAvgM_maxEntangled {nA nB : ℕ} (ι : QubitIdx nA ↪ QubitIdx nB) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    schmidtOrbitAvgM (schmidtRefState ι (fun _ ↦ dA⁻¹)) =
      (dA ^ 3 * dB ^ 3 - 9 * dA ^ 3 * dB - 4 * dA ^ 2 * dB ^ 2 + 24 * dA ^ 2 +
        12 * dA * dB - 24) / (dA ^ 3 * (dB - 3) * dB * (dB + 3)) := by
  intro dA dB
  obtain ⟨hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p, _, _⟩ := twoPow_denoms_ne_zero nA nB
  have hcard : (Fintype.card (QubitIdx nA) : ℝ) = dA := by simp [dA]
  have hnonneg : ∀ _ : QubitIdx nA, 0 ≤ dA⁻¹ := fun _ ↦ inv_nonneg.mpr (by positivity)
  have hsum : ∑ _ : QubitIdx nA, dA⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_inv_cancel₀ hdA0]
  have hs2 : ∑ _ : QubitIdx nA, dA⁻¹ ^ 2 = dA⁻¹ := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; field_simp [hdA0]
  have hs3 : ∑ _ : QubitIdx nA, dA⁻¹ ^ 3 = dA⁻¹ ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; field_simp [hdA0]
  have hs4 : ∑ _ : QubitIdx nA, dA⁻¹ ^ 4 = dA⁻¹ ^ 3 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; field_simp [hdA0]
  rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum,
    linearEntanglementEntropy_schmidtRefState ι hnonneg, hs2, hs3, hs4]
  exact maxEntangled_alg hdA0 hdB0 hdA3m hdB3m hdA3p hdB3p

/-- Existence of a subset of `QubitIdx nA` of cardinality `2^E` whenever `E ≤ nA`. -/
theorem exists_finset_card_two_pow {nA E : ℕ} (hE : E ≤ nA) :
    ∃ S : Finset (QubitIdx nA), S.card = 2 ^ E := by
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (QubitIdx nA)))
    (n := 2 ^ E)
    (by rw [Finset.card_univ, card_qubitIdx]; exact Nat.pow_le_pow_right (by norm_num) hE)
  exact ⟨S, hS⟩

/-- Stabilizer flat-spectrum corollary (Section 4, line 558): when $\lambda_i = 2^{-E}$ on a
subset $S$ of size $2^E$ and $0$ outside, $e = 1 - 2^{-E}$ and
$\bar{M}(\psi^{\boldsymbol{\lambda}})$ reduces to a polynomial purely in $e$. -/
theorem schmidtOrbitAvgM_stabilizerFlat {nA nB E : ℕ} (ι : QubitIdx nA ↪ QubitIdx nB)
    {S : Finset (QubitIdx nA)} (hS : S.card = 2 ^ E) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    let lam : QubitIdx nA → ℝ := fun i ↦ if i ∈ S then ((2 : ℝ) ^ E)⁻¹ else 0
    let e : ℝ := 1 - (2⁻¹ : ℝ) ^ E
    linearEntanglementEntropy (schmidtRefState ι lam) = e ∧
    (∑ i, lam i ^ 3) = (1 - e) ^ 2 ∧
    (∑ i, lam i ^ 4) = (1 - e) ^ 3 ∧
    schmidtOrbitAvgM (schmidtRefState ι lam) =
      schmidtAlpha dA dB + schmidtBeta dA dB * e + schmidtGamma dA dB * e ^ 2 +
        schmidtDelta dA dB * (1 - e) ^ 2 + schmidtMu dA dB * (1 - e) ^ 3 := by
  intro dA dB lam e
  have h2E0 : (2 : ℝ) ^ E ≠ 0 := pow_ne_zero E (by norm_num)
  have hScard : (S.card : ℝ) = (2 : ℝ) ^ E := by exact_mod_cast hS
  have hnonneg : ∀ i, 0 ≤ lam i := fun i ↦ by dsimp [lam]; split_ifs <;> positivity
  have hsum : ∑ i, lam i = 1 := by
    simp only [lam, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      hScard, mul_inv_cancel₀ h2E0]
  have hs_pow (k : ℕ) (hk : 1 ≤ k) : ∑ i, lam i ^ k = ((2⁻¹ : ℝ) ^ E) ^ (k - 1) := by
    have hite (i : QubitIdx nA) : lam i ^ k = if i ∈ S then (((2 : ℝ) ^ E)⁻¹) ^ k else 0 := by
      dsimp [lam]; split_ifs with hi
      · rfl
      · rw [zero_pow (by omega)]
    simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      hScard, inv_pow]
    conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    field_simp [h2E0]
  have hs2 : ∑ i, lam i ^ 2 = (2⁻¹ : ℝ) ^ E := by simpa using hs_pow 2 (by omega)
  have hs3 : ∑ i, lam i ^ 3 = (1 - e) ^ 2 := by
    rw [hs_pow 3 (by omega)]; dsimp [e]; ring
  have hs4 : ∑ i, lam i ^ 4 = (1 - e) ^ 3 := by
    rw [hs_pow 4 (by omega)]; dsimp [e]; ring
  have he : linearEntanglementEntropy (schmidtRefState ι lam) = e := by
    rw [linearEntanglementEntropy_schmidtRefState ι hnonneg, hs2]
  exact ⟨he, hs3, hs4, by
    rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum, he, hs3, hs4]⟩

private lemma simplex_moment_bounds {ι : Type*} [Fintype ι] {lam : ι → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let e := 1 - ∑ i, lam i ^ 2
    let s3 := ∑ i, lam i ^ 3
    let s4 := ∑ i, lam i ^ 4
    0 ≤ e ∧ e ≤ 1 ∧ 0 ≤ s3 ∧ s3 ≤ 1 ∧ 0 ≤ s4 ∧ s4 ≤ 1 := by
  have hle1 (i : ι) : lam i ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
  have hs2_ge : 0 ≤ ∑ i, lam i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (lam i)
  have hs2_le : ∑ i, lam i ^ 2 ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hnonneg i, hle1 i]
  have hs3_ge : 0 ≤ ∑ i, lam i ^ 3 := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hnonneg i) 3
  have hs3_le : ∑ i, lam i ^ 3 ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ ↦ by nlinarith [hnonneg i, hle1 i, sq_nonneg (lam i)]
  have hs4_ge : 0 ≤ ∑ i, lam i ^ 4 := Finset.sum_nonneg fun i _ ↦ pow_nonneg (hnonneg i) 4
  have hs4_le : ∑ i, lam i ^ 4 ≤ 1 := by
    rw [← hsum]
    exact Finset.sum_le_sum fun i _ ↦ by
      have : lam i ^ 2 ≤ 1 := by nlinarith [hnonneg i, hle1 i]
      nlinarith [hnonneg i, hle1 i, sq_nonneg (lam i)]
  exact ⟨sub_nonneg.mpr hs2_le, by linarith, hs3_ge, hs3_le, hs4_ge, hs4_le⟩

private lemma poly_rem_bounds {e s3 s4 : ℝ}
    (he0 : 0 ≤ e) (he1 : e ≤ 1) (hs30 : 0 ≤ s3) (hs31 : s3 ≤ 1)
    (hs40 : 0 ≤ s4) (hs41 : s4 ≤ 1) :
    |24 * (1 - e + s4)| ≤ 48 ∧ |-36 * e ^ 2 + 72 * e - 96 * s3 - 48| ≤ 144 := by
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨?_, ?_⟩⟩
  · nlinarith [sq_nonneg (e - 1)]
  · nlinarith [sq_nonneg (e - 1)]

private lemma approx31_alg {x e s3 s4 : ℝ}
    (hx0 : x ≠ 0) (hx3m : x - 3 ≠ 0) (hx3p : x + 3 ≠ 0) :
    schmidtAlpha x x + schmidtBeta x x * e + schmidtGamma x x * e ^ 2 +
        schmidtDelta x x * s3 + schmidtMu x x * s4 -
        (1 - (12 * e ^ 2 - 24 * e + 16) / x ^ 2 - 48 * (e - 1) / x ^ 3 -
          36 * (3 * e ^ 2 - 6 * e + 4) / (x ^ 2) ^ 2 - 864 * (e - 1) / x ^ 5 -
          (48 / x ^ 3) * ((6 / x) * s3 - s4) + (864 / x ^ 5) * s4) =
      (9 * x * (5 * x ^ 2 - 27) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48) +
        486 * (x ^ 2 - 6) * (24 * (1 - e + s4))) / (x ^ 5 * (x ^ 2 - 9) ^ 2) := by
  rw [schmidtAlpha_def, schmidtBeta_def, schmidtGamma_def, schmidtDelta_def, schmidtMu_def]
  rw [show x ^ 2 - 9 = (x - 3) * (x + 3) by ring]
  field_simp [hx0, hx3m, hx3p]
  ring

/-- Repaired equal-dimension asymptotic approximation (Section 4, Eq. 31,
with the missing $+ \frac{864}{2^{5m}} \sum_i \lambda_i^4$ term
restored): exact algebraic remainder identity for $n_A = n_B = m$. -/
theorem schmidtOrbitAvgM_eqDim_sub_approx31Repaired {m : ℕ}
    (ι : QubitIdx m ↪ QubitIdx m) {lam : QubitIdx m → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let x : ℝ := (2 : ℝ) ^ m
    let d : ℝ := (2 : ℝ) ^ (2 * m)
    let e : ℝ := linearEntanglementEntropy (schmidtRefState ι lam)
    let s3 : ℝ := ∑ i, lam i ^ 3
    let s4 : ℝ := ∑ i, lam i ^ 4
    let approx31 : ℝ :=
      1 - (12 * e ^ 2 - 24 * e + 16) / d - 48 * (e - 1) / (2 : ℝ) ^ (3 * m) -
        36 * (3 * e ^ 2 - 6 * e + 4) / d ^ 2 - 864 * (e - 1) / (2 : ℝ) ^ (5 * m) -
        (48 / (2 : ℝ) ^ (3 * m)) * ((6 / x) * s3 - s4) + (864 / (2 : ℝ) ^ (5 * m)) * s4
    schmidtOrbitAvgM (schmidtRefState ι lam) - approx31 =
      (9 * x * (5 * x ^ 2 - 27) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48) +
        486 * (x ^ 2 - 6) * (24 * (1 - e + s4))) / (x ^ 5 * (x ^ 2 - 9) ^ 2) := by
  intro x d e s3 s4 approx31
  rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum]
  have hx0 : x ≠ 0 := pow_ne_zero m (by norm_num)
  have hx3m : x - 3 ≠ 0 := two_pow_sub_three_ne_zero m
  have hx3p : x + 3 ≠ 0 := by positivity
  have hd : d = x ^ 2 := by dsimp [d, x]; rw [← pow_mul]; ring_nf
  have h3 : (2 : ℝ) ^ (3 * m) = x ^ 3 := by dsimp [x]; rw [← pow_mul, mul_comm]
  have h5 : (2 : ℝ) ^ (5 * m) = x ^ 5 := by dsimp [x]; rw [← pow_mul, mul_comm]
  dsimp only [approx31]
  rw [hd, h3, h5]
  exact approx31_alg hx0 hx3m hx3p

/-- Uniform $O(1 / d^3)$ remainder bound for the repaired equal-dimension Eq. (31) expansion when
$m \ge 2$ ($d = 2^{2m} \ge 16$). -/
theorem abs_schmidtOrbitAvgM_eqDim_sub_approx31Repaired_le {m : ℕ} (hm : 2 ≤ m)
    (ι : QubitIdx m ↪ QubitIdx m) {lam : QubitIdx m → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let x : ℝ := (2 : ℝ) ^ m
    let d : ℝ := (2 : ℝ) ^ (2 * m)
    let e : ℝ := linearEntanglementEntropy (schmidtRefState ι lam)
    let s3 : ℝ := ∑ i, lam i ^ 3
    let s4 : ℝ := ∑ i, lam i ^ 4
    let approx31 : ℝ :=
      1 - (12 * e ^ 2 - 24 * e + 16) / d - 48 * (e - 1) / (2 : ℝ) ^ (3 * m) -
        36 * (3 * e ^ 2 - 6 * e + 4) / d ^ 2 - 864 * (e - 1) / (2 : ℝ) ^ (5 * m) -
        (48 / (2 : ℝ) ^ (3 * m)) * ((6 / x) * s3 - s4) + (864 / (2 : ℝ) ^ (5 * m)) * s4
    |schmidtOrbitAvgM (schmidtRefState ι lam) - approx31| ≤ 65000 / d ^ 3 := by
  intro x d e s3 s4 approx31
  rw [schmidtOrbitAvgM_eqDim_sub_approx31Repaired ι hnonneg hsum]
  have hx4 : (4 : ℝ) ≤ x := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hd : d = x ^ 2 := by dsimp [d, x]; rw [← pow_mul]; ring_nf
  have he : e = 1 - ∑ i, lam i ^ 2 := linearEntanglementEntropy_schmidtRefState ι hnonneg
  obtain ⟨he0, he1, hs30, hs31, hs40, hs41⟩ := simplex_moment_bounds hnonneg hsum
  rw [← he] at he0 he1
  obtain ⟨hP1, hP2⟩ := poly_rem_bounds he0 he1 hs30 hs31 hs40 hs41
  have hnum :
      |9 * x * (5 * x ^ 2 - 27) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48) +
        486 * (x ^ 2 - 6) * (24 * (1 - e + s4))| ≤ 12312 * x ^ 3 := by
    have ha : |9 * x * (5 * x ^ 2 - 27)| = 9 * x * (5 * x ^ 2 - 27) :=
      abs_of_nonneg (by nlinarith)
    have hb : |486 * (x ^ 2 - 6)| = 486 * (x ^ 2 - 6) := abs_of_nonneg (by nlinarith)
    have h1 : |9 * x * (5 * x ^ 2 - 27) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)| ≤
        9 * x * (5 * x ^ 2) * 144 := by
      rw [abs_mul, ha]
      exact mul_le_mul (by nlinarith) hP2 (abs_nonneg _) (by positivity)
    have h2 : |486 * (x ^ 2 - 6) * (24 * (1 - e + s4))| ≤ 486 * x ^ 2 * 48 := by
      rw [abs_mul, hb]
      exact mul_le_mul (by nlinarith) hP1 (abs_nonneg _) (by positivity)
    have h3 : 486 * x ^ 2 * 48 ≤ 5832 * x ^ 3 := by nlinarith
    exact (abs_add_le _ _).trans (by linarith)
  have hden : (49 / 256 : ℝ) * x ^ 9 ≤ |x ^ 5 * (x ^ 2 - 9) ^ 2| := by
    have hx9_pos : 0 < x ^ 2 - 9 := by nlinarith
    have hpos : 0 < x ^ 5 * (x ^ 2 - 9) ^ 2 := by positivity
    rw [abs_of_pos hpos]
    have hsub : (7 / 16 : ℝ) * x ^ 2 ≤ x ^ 2 - 9 := by nlinarith
    have hsq : (49 / 256 : ℝ) * x ^ 4 ≤ (x ^ 2 - 9) ^ 2 := by nlinarith
    have hx5 : 0 ≤ x ^ 5 := by positivity
    nlinarith
  rw [abs_div, hd]
  have hdiv : |9 * x * (5 * x ^ 2 - 27) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48) +
        486 * (x ^ 2 - 6) * (24 * (1 - e + s4))| / |x ^ 5 * (x ^ 2 - 9) ^ 2| ≤
      (12312 * x ^ 3) / ((49 / 256 : ℝ) * x ^ 9) :=
    div_le_div₀ (by positivity) hnum (by positivity) hden
  refine hdiv.trans ?_
  have hxpos : 0 < x := by positivity
  rw [show (x ^ 2) ^ 3 = x ^ 6 by ring, div_le_div_iff₀ (by positivity) (by positivity)]
  calc 12312 * x ^ 3 * x ^ 6 = 12312 * x ^ 9 := by ring
    _ ≤ (65000 * (49 / 256)) * x ^ 9 := by gcongr; norm_num
    _ = 65000 * ((49 / 256) * x ^ 9) := by ring

private lemma approx33_alg {x e s3 s4 : ℝ}
    (hx0 : x ≠ 0) (hx3m : x - 3 ≠ 0) (hx3p : x + 3 ≠ 0) :
    schmidtAlpha x x + schmidtBeta x x * e + schmidtGamma x x * e ^ 2 +
        schmidtDelta x x * s3 + schmidtMu x x * s4 - (1 - (12 * e ^ 2 - 24 * e + 16) / x ^ 2) =
      (2 * x ^ 3 * (24 * (1 - e + s4)) +
        3 * (x ^ 2 - 3) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)) / (x ^ 2 * (x ^ 2 - 9) ^ 2) := by
  rw [schmidtAlpha_def, schmidtBeta_def, schmidtGamma_def, schmidtDelta_def, schmidtMu_def]
  rw [show x ^ 2 - 9 = (x - 3) * (x + 3) by ring]
  field_simp [hx0, hx3m, hx3p]
  ring

/-- Leading $O(1 / d^{3/2})$ equal-dimension approximation bound (Section 4, Eq. 33, line 618):
$|\bar{M}(\psi^{\boldsymbol{\lambda}}) - (1 - \frac{12e^2 - 24e + 16}{d})| \le
\frac{1100}{2^{3m}}$ for $m \ge 2$. -/
theorem abs_schmidtOrbitAvgM_eqDim_sub_approx33_le {m : ℕ} (hm : 2 ≤ m)
    (ι : QubitIdx m ↪ QubitIdx m) {lam : QubitIdx m → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let d : ℝ := (2 : ℝ) ^ (2 * m)
    let e : ℝ := linearEntanglementEntropy (schmidtRefState ι lam)
    |schmidtOrbitAvgM (schmidtRefState ι lam) - (1 - (12 * e ^ 2 - 24 * e + 16) / d)| ≤
      1100 / (2 : ℝ) ^ (3 * m) := by
  intro d e
  set x : ℝ := (2 : ℝ) ^ m
  set s3 : ℝ := ∑ i, lam i ^ 3
  set s4 : ℝ := ∑ i, lam i ^ 4
  have hx0 : x ≠ 0 := pow_ne_zero m (by norm_num)
  have hx3m : x - 3 ≠ 0 := two_pow_sub_three_ne_zero m
  have hx3p : x + 3 ≠ 0 := by positivity
  have hx4 : (4 : ℝ) ≤ x := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hd : d = x ^ 2 := by dsimp [d, x]; rw [← pow_mul]; ring_nf
  have h3 : (2 : ℝ) ^ (3 * m) = x ^ 3 := by dsimp [x]; rw [← pow_mul, mul_comm]
  have halg : schmidtOrbitAvgM (schmidtRefState ι lam) - (1 - (12 * e ^ 2 - 24 * e + 16) / d) =
      (2 * x ^ 3 * (24 * (1 - e + s4)) +
        3 * (x ^ 2 - 3) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)) /
        (x ^ 2 * (x ^ 2 - 9) ^ 2) := by
    rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum, hd]
    exact approx33_alg hx0 hx3m hx3p
  rw [halg, h3, abs_div]
  have he : e = 1 - ∑ i, lam i ^ 2 := linearEntanglementEntropy_schmidtRefState ι hnonneg
  obtain ⟨he0, he1, hs30, hs31, hs40, hs41⟩ := simplex_moment_bounds hnonneg hsum
  rw [← he] at he0 he1
  obtain ⟨hP1, hP2⟩ := poly_rem_bounds he0 he1 hs30 hs31 hs40 hs41
  have hnum : |2 * x ^ 3 * (24 * (1 - e + s4)) +
      3 * (x ^ 2 - 3) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)| ≤ 204 * x ^ 3 := by
    have h1 : |2 * x ^ 3 * (24 * (1 - e + s4))| ≤ 2 * x ^ 3 * 48 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hP1 (by positivity)
    have h2 : |3 * (x ^ 2 - 3) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)| ≤ 3 * x ^ 2 * 144 := by
      rw [abs_mul, abs_of_nonneg (by nlinarith)]
      exact mul_le_mul (by nlinarith) hP2 (abs_nonneg _) (by positivity)
    exact (abs_add_le _ _).trans (by nlinarith)
  have hden : (49 / 256 : ℝ) * x ^ 6 ≤ |x ^ 2 * (x ^ 2 - 9) ^ 2| := by
    have hx9_pos : 0 < x ^ 2 - 9 := by nlinarith
    have hpos : 0 < x ^ 2 * (x ^ 2 - 9) ^ 2 := by positivity
    rw [abs_of_pos hpos]
    have hsub : (7 / 16 : ℝ) * x ^ 2 ≤ x ^ 2 - 9 := by nlinarith
    have hsq : (49 / 256 : ℝ) * x ^ 4 ≤ (x ^ 2 - 9) ^ 2 := by nlinarith
    nlinarith [show 0 ≤ x ^ 2 by positivity]
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc 204 * x ^ 3 * x ^ 3 = 204 * x ^ 6 := by ring
    _ ≤ (1100 * (49 / 256)) * x ^ 6 := by gcongr; norm_num
    _ = 1100 * ((49 / 256) * x ^ 6) := by ring

private lemma approx32_alg {dA dB e s3 s4 : ℝ}
    (hdA0 : dA ≠ 0) (hdB0 : dB ≠ 0) (hdA3m : dA - 3 ≠ 0) (hdB3m : dB - 3 ≠ 0)
    (hdA3p : dA + 3 ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    schmidtAlpha dA dB + schmidtBeta dA dB * e + schmidtGamma dA dB * e ^ 2 +
        schmidtDelta dA dB * s3 + schmidtMu dA dB * s4 -
        (1 - (12 * e ^ 2 - 24 * e + 16) / (dA * dB) - 24 * (e - 1) / (dA * dB * dA) -
          12 * (3 * e ^ 2 - 6 * e + 4) / (dA * dB * dA ^ 2) -
          (24 / (dA * dB * dA)) * ((4 / dA) * s3 - s4)) =
      (dA * (dA ^ 3 * dB + 9 * dA ^ 2 + 9 * dB ^ 2 - 81) * (24 * (1 - e + s4)) +
        (dA ^ 4 + dA ^ 3 * dB + 9 * dB ^ 2 - 81) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)) /
        (dA ^ 3 * dB * (dA ^ 2 - 9) * (dB ^ 2 - 9)) := by
  rw [schmidtAlpha_def, schmidtBeta_def, schmidtGamma_def, schmidtDelta_def, schmidtMu_def]
  rw [show dA ^ 2 - 9 = (dA - 3) * (dA + 3) by ring,
    show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]
  field_simp [hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p]
  ring

/-- Repaired asymmetric-dimension asymptotic bound (Section 4, Eq. 32, line 551):
for $n_B \ge n_A \ge 2$ ($d_A = 2^{n_A}$, $d_B = 2^{n_B}$, $d = d_A d_B$), the true remainder
scales as $O(\frac{1}{d\,d_A^3} + \frac{d_A}{d^2})$ rather than $O(\frac{1}{d^2 d_A^2})$. -/
theorem abs_schmidtOrbitAvgM_asym_sub_approx32_le {nA nB : ℕ} (hnA : 2 ≤ nA) (hnB : nA ≤ nB)
    (ι : QubitIdx nA ↪ QubitIdx nB) {lam : QubitIdx nA → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    let d : ℝ := dA * dB
    let e : ℝ := linearEntanglementEntropy (schmidtRefState ι lam)
    let s3 : ℝ := ∑ i, lam i ^ 3
    let s4 : ℝ := ∑ i, lam i ^ 4
    let approx32 : ℝ :=
      1 - (12 * e ^ 2 - 24 * e + 16) / d - 24 * (e - 1) / (d * dA) -
        12 * (3 * e ^ 2 - 6 * e + 4) / (d * dA ^ 2) - (24 / (d * dA)) * ((4 / dA) * s3 - s4)
    |schmidtOrbitAvgM (schmidtRefState ι lam) - approx32| ≤
      4000 * (1 / (d * dA ^ 3) + dA / d ^ 2) := by
  intro dA dB d e s3 s4 approx32
  obtain ⟨hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p, _, _⟩ := twoPow_denoms_ne_zero nA nB
  have hdA4 : (4 : ℝ) ≤ dA := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ nA := pow_le_pow_right₀ (by norm_num) hnA
  have hdB4 : (4 : ℝ) ≤ dB := le_trans hdA4 (pow_le_pow_right₀ (by norm_num) hnB)
  have halg : schmidtOrbitAvgM (schmidtRefState ι lam) - approx32 =
      (dA * (dA ^ 3 * dB + 9 * dA ^ 2 + 9 * dB ^ 2 - 81) * (24 * (1 - e + s4)) +
        (dA ^ 4 + dA ^ 3 * dB + 9 * dB ^ 2 - 81) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)) /
        (dA ^ 3 * dB * (dA ^ 2 - 9) * (dB ^ 2 - 9)) := by
    rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum]
    exact approx32_alg hdA0 hdB0 hdA3m hdB3m hdA3p hdB3p
  rw [halg, abs_div]
  have he : e = 1 - ∑ i, lam i ^ 2 := linearEntanglementEntropy_schmidtRefState ι hnonneg
  obtain ⟨he0, he1, hs30, hs31, hs40, hs41⟩ := simplex_moment_bounds hnonneg hsum
  rw [← he] at he0 he1
  obtain ⟨hP1, hP2⟩ := poly_rem_bounds he0 he1 hs30 hs31 hs40 hs41
  have hdA_sq : 16 ≤ dA ^ 2 := by nlinarith
  have hdB_sq : 16 ≤ dB ^ 2 := by nlinarith
  have hdA_cu : 64 ≤ dA ^ 3 := by nlinarith
  have hdA_qu : 256 ≤ dA ^ 4 := by nlinarith
  have hdA3B : 256 ≤ dA ^ 3 * dB := by nlinarith
  have hc1_nn : 0 ≤ dA ^ 3 * dB + 9 * dA ^ 2 + 9 * dB ^ 2 - 81 := by linarith
  have hc2_nn : 0 ≤ dA ^ 4 + dA ^ 3 * dB + 9 * dB ^ 2 - 81 := by linarith
  have hnum :
      |dA * (dA ^ 3 * dB + 9 * dA ^ 2 + 9 * dB ^ 2 - 81) * (24 * (1 - e + s4)) +
        (dA ^ 4 + dA ^ 3 * dB + 9 * dB ^ 2 - 81) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)| ≤
        756 * dA * dB ^ 2 + 147 * dA ^ 4 * dB := by
    have h1 : |dA * (dA ^ 3 * dB + 9 * dA ^ 2 + 9 * dB ^ 2 - 81) * (24 * (1 - e + s4))| ≤
        48 * dA ^ 4 * dB + 432 * dA ^ 3 + 432 * dA * dB ^ 2 := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hc1_nn)]
      refine (mul_le_mul_of_nonneg_left hP1 (by positivity)).trans ?_
      rw [show dA * (dA ^ 3 * dB + 9 * dA ^ 2 + 9 * dB ^ 2 - 81) * 48 =
        48 * dA ^ 4 * dB + 432 * dA ^ 3 + 432 * dA * dB ^ 2 - 3888 * dA by ring]
      linarith
    have h2 : |(dA ^ 4 + dA ^ 3 * dB + 9 * dB ^ 2 - 81) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)| ≤
        144 * dA ^ 4 + 144 * dA ^ 3 * dB + 1296 * dB ^ 2 := by
      rw [abs_mul, abs_of_nonneg hc2_nn]
      refine (mul_le_mul_of_nonneg_left hP2 hc2_nn).trans ?_
      rw [show (dA ^ 4 + dA ^ 3 * dB + 9 * dB ^ 2 - 81) * 144 =
        144 * dA ^ 4 + 144 * dA ^ 3 * dB + 1296 * dB ^ 2 - 11664 by ring]
      linarith
    have h16 : 16 ≤ dA * dB := by nlinarith
    have hsub1 : 432 * dA ^ 3 ≤ 27 * dA ^ 4 * dB := by
      calc 432 * dA ^ 3 = 27 * 16 * dA ^ 3 := by ring
        _ ≤ 27 * (dA * dB) * dA ^ 3 := by gcongr
        _ = 27 * dA ^ 4 * dB := by ring
    have hsub2 : 144 * dA ^ 4 ≤ 36 * dA ^ 4 * dB := by
      calc 144 * dA ^ 4 = 36 * 4 * dA ^ 4 := by ring
        _ ≤ 36 * dB * dA ^ 4 := by gcongr
        _ = 36 * dA ^ 4 * dB := by ring
    have hsub3 : 144 * dA ^ 3 * dB ≤ 36 * dA ^ 4 * dB := by
      calc 144 * dA ^ 3 * dB = 36 * 4 * dA ^ 3 * dB := by ring
        _ ≤ 36 * dA * dA ^ 3 * dB := by gcongr
        _ = 36 * dA ^ 4 * dB := by ring
    have hsub4 : 1296 * dB ^ 2 ≤ 324 * dA * dB ^ 2 := by
      calc 1296 * dB ^ 2 = 324 * 4 * dB ^ 2 := by ring
        _ ≤ 324 * dA * dB ^ 2 := by gcongr
    exact (abs_add_le _ _).trans (by linarith)
  have hden : (49 / 256 : ℝ) * (dA ^ 5 * dB ^ 3) ≤ |dA ^ 3 * dB * (dA ^ 2 - 9) * (dB ^ 2 - 9)| := by
    have hA : (7 / 16 : ℝ) * dA ^ 2 ≤ dA ^ 2 - 9 := by linarith
    have hB : (7 / 16 : ℝ) * dB ^ 2 ≤ dB ^ 2 - 9 := by linarith
    have hApos : 0 < dA ^ 2 - 9 := by linarith
    have hBpos : 0 < dB ^ 2 - 9 := by linarith
    have hpos : 0 < dA ^ 3 * dB * (dA ^ 2 - 9) * (dB ^ 2 - 9) := by positivity
    rw [abs_of_pos hpos]
    have hAB : (49 / 256 : ℝ) * (dA ^ 2 * dB ^ 2) ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := by
      calc (49 / 256 : ℝ) * (dA ^ 2 * dB ^ 2) =
            ((7 / 16 : ℝ) * dA ^ 2) * ((7 / 16 : ℝ) * dB ^ 2) := by ring
        _ ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := by gcongr
    calc (49 / 256 : ℝ) * (dA ^ 5 * dB ^ 3) =
          (dA ^ 3 * dB) * ((49 / 256 : ℝ) * (dA ^ 2 * dB ^ 2)) := by ring
      _ ≤ (dA ^ 3 * dB) * ((dA ^ 2 - 9) * (dB ^ 2 - 9)) := by gcongr
      _ = dA ^ 3 * dB * (dA ^ 2 - 9) * (dB ^ 2 - 9) := by ring
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
  have hrhs : 4000 * (1 / (d * dA ^ 3) + dA / d ^ 2) =
      4000 * (dA * dB ^ 2 + dA ^ 4 * dB) / (dA ^ 5 * dB ^ 3) := by
    dsimp [d]; field_simp [hdA0, hdB0]
  have h756 : 756 * dA * dB ^ 2 + 147 * dA ^ 4 * dB ≤ 756 * (dA * dB ^ 2 + dA ^ 4 * dB) := by
    have : 0 ≤ dA ^ 4 * dB := by positivity
    linarith
  calc (756 * dA * dB ^ 2 + 147 * dA ^ 4 * dB) / ((49 / 256 : ℝ) * (dA ^ 5 * dB ^ 3))
      ≤ (756 * (dA * dB ^ 2 + dA ^ 4 * dB)) / ((49 / 256 : ℝ) * (dA ^ 5 * dB ^ 3)) := by gcongr
    _ ≤ 4000 * (dA * dB ^ 2 + dA ^ 4 * dB) / (dA ^ 5 * dB ^ 3) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hp : 0 ≤ (dA * dB ^ 2 + dA ^ 4 * dB) * (dA ^ 5 * dB ^ 3) := by positivity
        calc 756 * (dA * dB ^ 2 + dA ^ 4 * dB) * (dA ^ 5 * dB ^ 3) =
              756 * ((dA * dB ^ 2 + dA ^ 4 * dB) * (dA ^ 5 * dB ^ 3)) := by ring
          _ ≤ (4000 * (49 / 256)) * ((dA * dB ^ 2 + dA ^ 4 * dB) * (dA ^ 5 * dB ^ 3)) := by
              gcongr; norm_num
          _ = 4000 * (dA * dB ^ 2 + dA ^ 4 * dB) * ((49 / 256) * (dA ^ 5 * dB ^ 3)) := by ring
    _ = 4000 * (1 / (d * dA ^ 3) + dA / d ^ 2) := hrhs.symm

private lemma approx34_alg {dA dB e s3 s4 : ℝ}
    (hdA0 : dA ≠ 0) (hdB0 : dB ≠ 0) (hdA3m : dA - 3 ≠ 0) (hdB3m : dB - 3 ≠ 0)
    (hdA3p : dA + 3 ≠ 0) (hdB3p : dB + 3 ≠ 0) :
    schmidtAlpha dA dB + schmidtBeta dA dB * e + schmidtGamma dA dB * e ^ 2 +
        schmidtDelta dA dB * s3 + schmidtMu dA dB * s4 -
        (1 - (12 * e ^ 2 - 24 * e + 16) / (dA * dB)) =
      (dA * dB * (dA + dB) * (24 * (1 - e + s4)) +
        (dA ^ 2 + dA * dB + dB ^ 2 - 9) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)) /
        (dA * dB * (dA ^ 2 - 9) * (dB ^ 2 - 9)) := by
  rw [schmidtAlpha_def, schmidtBeta_def, schmidtGamma_def, schmidtDelta_def, schmidtMu_def]
  rw [show dA ^ 2 - 9 = (dA - 3) * (dA + 3) by ring,
    show dB ^ 2 - 9 = (dB - 3) * (dB + 3) by ring]
  field_simp [hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p]
  ring

/-- Leading asymmetric-dimension approximation bound (Section 4, Eq. 34, line 619):
for $n_B \ge n_A \ge 2$,
$|\bar{M}(\psi^{\boldsymbol{\lambda}}) - (1 - \frac{12e^2 - 24e + 16}{d})| \le
630 (\frac{1}{d\,d_A} + \frac{d_A}{d^2})$. -/
theorem abs_schmidtOrbitAvgM_asym_sub_approx34_le {nA nB : ℕ} (hnA : 2 ≤ nA) (hnB : nA ≤ nB)
    (ι : QubitIdx nA ↪ QubitIdx nB) {lam : QubitIdx nA → ℝ}
    (hnonneg : ∀ i, 0 ≤ lam i) (hsum : ∑ i, lam i = 1) :
    let dA : ℝ := (2 : ℝ) ^ nA
    let dB : ℝ := (2 : ℝ) ^ nB
    let d : ℝ := dA * dB
    let e : ℝ := linearEntanglementEntropy (schmidtRefState ι lam)
    |schmidtOrbitAvgM (schmidtRefState ι lam) - (1 - (12 * e ^ 2 - 24 * e + 16) / d)| ≤
      630 * (1 / (d * dA) + dA / d ^ 2) := by
  intro dA dB d e
  set s3 : ℝ := ∑ i, lam i ^ 3
  set s4 : ℝ := ∑ i, lam i ^ 4
  obtain ⟨hdA0, hdB0, hdA3m, hdB3m, hdA3p, hdB3p, _, _⟩ := twoPow_denoms_ne_zero nA nB
  have hdA4 : (4 : ℝ) ≤ dA := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ nA := pow_le_pow_right₀ (by norm_num) hnA
  have hdB4 : (4 : ℝ) ≤ dB := le_trans hdA4 (pow_le_pow_right₀ (by norm_num) hnB)
  have halg : schmidtOrbitAvgM (schmidtRefState ι lam) - (1 - (12 * e ^ 2 - 24 * e + 16) / d) =
      (dA * dB * (dA + dB) * (24 * (1 - e + s4)) +
        (dA ^ 2 + dA * dB + dB ^ 2 - 9) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)) /
        (dA * dB * (dA ^ 2 - 9) * (dB ^ 2 - 9)) := by
    rw [schmidtOrbitAvgM_schmidtRef ι hnonneg hsum]
    exact approx34_alg hdA0 hdB0 hdA3m hdB3m hdA3p hdB3p
  rw [halg, abs_div]
  have he : e = 1 - ∑ i, lam i ^ 2 := linearEntanglementEntropy_schmidtRefState ι hnonneg
  obtain ⟨he0, he1, hs30, hs31, hs40, hs41⟩ := simplex_moment_bounds hnonneg hsum
  rw [← he] at he0 he1
  obtain ⟨hP1, hP2⟩ := poly_rem_bounds he0 he1 hs30 hs31 hs40 hs41
  have hdA_sq : 16 ≤ dA ^ 2 := by nlinarith
  have hdB_sq : 16 ≤ dB ^ 2 := by nlinarith
  have hc2_nn : 0 ≤ dA ^ 2 + dA * dB + dB ^ 2 - 9 := by
    have : 0 ≤ dA * dB := by positivity
    linarith
  have hnum :
      |dA * dB * (dA + dB) * (24 * (1 - e + s4)) +
        (dA ^ 2 + dA * dB + dB ^ 2 - 9) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)| ≤
        120 * (dA * dB ^ 2 + dA ^ 2 * dB) := by
    have h1 : |dA * dB * (dA + dB) * (24 * (1 - e + s4))| ≤ 48 * (dA * dB ^ 2 + dA ^ 2 * dB) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_mul_of_nonneg_left hP1 (by positivity)).trans (le_of_eq (by ring))
    have h2 : |(dA ^ 2 + dA * dB + dB ^ 2 - 9) * (-36 * e ^ 2 + 72 * e - 96 * s3 - 48)| ≤
        144 * (dA ^ 2 + dA * dB + dB ^ 2) := by
      rw [abs_mul, abs_of_nonneg hc2_nn]
      refine (mul_le_mul_of_nonneg_left hP2 hc2_nn).trans ?_
      rw [show (dA ^ 2 + dA * dB + dB ^ 2 - 9) * 144 =
        144 * (dA ^ 2 + dA * dB + dB ^ 2) - 1296 by ring]
      linarith
    have ha : 4 * dA ^ 2 ≤ dA ^ 2 * dB := by
      calc 4 * dA ^ 2 ≤ dB * dA ^ 2 := by gcongr
        _ = dA ^ 2 * dB := by ring
    have hb : 4 * (dA * dB) ≤ dA * dB ^ 2 := by
      calc 4 * (dA * dB) ≤ dB * (dA * dB) := by gcongr
        _ = dA * dB ^ 2 := by ring
    have hc : 4 * dB ^ 2 ≤ dA * dB ^ 2 := by gcongr
    have hpos_AB : 0 ≤ dA ^ 2 * dB := by positivity
    have hsub : 144 * (dA ^ 2 + dA * dB + dB ^ 2) ≤ 72 * (dA * dB ^ 2 + dA ^ 2 * dB) := by linarith
    exact (abs_add_le _ _).trans (by linarith)
  have hden : (49 / 256 : ℝ) * (dA ^ 3 * dB ^ 3) ≤ |dA * dB * (dA ^ 2 - 9) * (dB ^ 2 - 9)| := by
    have hA : (7 / 16 : ℝ) * dA ^ 2 ≤ dA ^ 2 - 9 := by linarith
    have hB : (7 / 16 : ℝ) * dB ^ 2 ≤ dB ^ 2 - 9 := by linarith
    have hApos : 0 < dA ^ 2 - 9 := by linarith
    have hBpos : 0 < dB ^ 2 - 9 := by linarith
    have hpos : 0 < dA * dB * (dA ^ 2 - 9) * (dB ^ 2 - 9) := by positivity
    rw [abs_of_pos hpos]
    have hAB : (49 / 256 : ℝ) * (dA ^ 2 * dB ^ 2) ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := by
      calc (49 / 256 : ℝ) * (dA ^ 2 * dB ^ 2) =
            ((7 / 16 : ℝ) * dA ^ 2) * ((7 / 16 : ℝ) * dB ^ 2) := by ring
        _ ≤ (dA ^ 2 - 9) * (dB ^ 2 - 9) := by gcongr
    calc (49 / 256 : ℝ) * (dA ^ 3 * dB ^ 3) =
          (dA * dB) * ((49 / 256 : ℝ) * (dA ^ 2 * dB ^ 2)) := by ring
      _ ≤ (dA * dB) * ((dA ^ 2 - 9) * (dB ^ 2 - 9)) := by gcongr
      _ = dA * dB * (dA ^ 2 - 9) * (dB ^ 2 - 9) := by ring
  refine (div_le_div₀ (by positivity) hnum (by positivity) hden).trans ?_
  have hrhs : 630 * (1 / (d * dA) + dA / d ^ 2) =
      630 * (dA * dB ^ 2 + dA ^ 2 * dB) / (dA ^ 3 * dB ^ 3) := by
    dsimp [d]; field_simp [hdA0, hdB0]
  rw [hrhs, div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ (dA * dB ^ 2 + dA ^ 2 * dB) * (dA ^ 3 * dB ^ 3) := by positivity
  calc 120 * (dA * dB ^ 2 + dA ^ 2 * dB) * (dA ^ 3 * dB ^ 3) =
        120 * ((dA * dB ^ 2 + dA ^ 2 * dB) * (dA ^ 3 * dB ^ 3)) := by ring
    _ ≤ (630 * (49 / 256)) * ((dA * dB ^ 2 + dA ^ 2 * dB) * (dA ^ 3 * dB ^ 3)) := by
        gcongr; norm_num
    _ = 630 * (dA * dB ^ 2 + dA ^ 2 * dB) * ((49 / 256) * (dA ^ 3 * dB ^ 3)) := by ring

end Papers.arxiv_2501_19261
