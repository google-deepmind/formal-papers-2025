module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher D. Sinclair, Jonathan M. Wells,
   "Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer",
   arXiv:2509.05487 (v2), https://arxiv.org/abs/2509.05487. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05487.MainTheorem
public import PaperLib.Analysis.SpecialFunctions.SelbergIntegral
public import PaperLib.Analysis.SpecialFunctions.MehtaIntegral
public import TauCeti.RingTheory.Polynomial.Hermite.Real

import PaperLib.Analysis.CompactAbelianProjection.Weissler
import PaperLib.Analysis.SpecialFunctions.LogCosine
import PaperLib.Probability.RandomMatrix.GunsonTorusIntegral
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# Explicit Hyperpfaffian Evaluations for Beta-Ensembles

Formalizes Section 4.3 (`pfaffianext2_revised.tex`, lines 1085–1223) of Christopher D. Sinclair and
Jonathan M. Wells, *Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer*
(`arXiv:2509.05487v2`).

## Main declarations

* `hyperpfaffian_diagonal_ιMulti`, `hyperpfaffianVec_diagonal_ιMulti`, `hyperpfaffian_reindex`,
  `hyperpfaffian_map_perm`, `hyperpfaffianVec_map_perm`, `hyperpfaffian_diagonal_perm`,
  `hyperpfaffianVec_diagonal_perm`: diagonal multivector hyperpfaffian evaluation and
  basis-permutation congruence (Section 4.3 opening, lines 1103–1111).
* `betaPartitionFn_volume_indicator_Icc_eq_restrict`,
  `realGramVector_volume_indicator_Icc_eq_restrict`, `betaPartitionFn_selberg_eval`,
  `hyperpfaffianVec_selberg_eval`, `hyperpfaffianVec_selberg_eval_normalized`: Proposition 4.5
  (lines 1131–1136, repaired), Selberg / Beta-moment hyperpfaffian evaluations.
* `betaPartitionFn_gaussian_eval`, `hyperpfaffianVec_mehta_moments`,
  `hyperpfaffianVec_mehta_moments_filter`: Proposition 4.6 (lines 1144–1153, repaired), Mehta /
  standard-normal moment hyperpfaffian evaluations.
* `hermiteℝ_eq_map_hermite`, `isCompleteMonicFamily_hermiteℝ`,
  `hyperpfaffianVec_hermite_gaussian_eval`: Proposition 4.7 (`\label{thm:hermite-eval}`, lines
  1158–1165), Hermite Wronskian Mehta evaluation.
* `hyperpfaffianVec_circular_dyson_eval`, `hyperpfaffianVec_circular_dyson_eval_filter`,
  `hyperpfaffianVec_circular_dyson_eval_real`, `hyperpfaffianVec_circular_dyson_eval_int`,
  `hyperpfaffianVec_circular_dyson_eval_int_filter`: Proposition 4.8 (`\label{thm:eval}`, lines
  1189–1196), Dyson/Gunson circular hyperpfaffian evaluations over `ℂ`, `ℝ`, and `ℤ`.
* `hyperpfaffianVec_circular_one_point_circle`, `hyperpfaffianVec_circular_one_point_eval`,
  `hyperpfaffianVec_circular_one_point_eval_filter`: Proposition 4.9 (lines 1207–1213, repaired),
  one-point circular hyperpfaffian evaluation from `R_1 = M`, lifted to all `y : ℂ`.
* `hyperpfaffianVec_monomial_vanishing_shifted`, `hyperpfaffianVec_monomial_vanishing`:
  Proposition 4.10 (lines 1217–1222, repaired), self-wedge vanishing hyperpfaffians for `2 ≤ M`.

## Source correspondence

* `arXiv:2509.05487v2`, Section 4.3 (`pfaffianext2_revised.tex`, lines 1103–1111):
  `hyperpfaffian_diagonal_ιMulti` through `hyperpfaffianVec_diagonal_perm`.
* `arXiv:2509.05487v2`, Section 4.3, Proposition 4.5 (lines 1131–1136):
  `betaPartitionFn_selberg_eval`, `hyperpfaffianVec_selberg_eval`,
  `hyperpfaffianVec_selberg_eval_normalized`.
* `arXiv:2509.05487v2`, Section 4.3, Proposition 4.6 (lines 1144–1153):
  `betaPartitionFn_gaussian_eval`, `hyperpfaffianVec_mehta_moments`,
  `hyperpfaffianVec_mehta_moments_filter`.
* `arXiv:2509.05487v2`, Section 4.3, Proposition 4.7 (`\label{thm:hermite-eval}`, lines 1158–1165):
  `isCompleteMonicFamily_hermiteℝ`, `hyperpfaffianVec_hermite_gaussian_eval`.
* `arXiv:2509.05487v2`, Section 4.3, Proposition 4.8 (`\label{thm:eval}`, lines 1189–1196):
  `hyperpfaffianVec_circular_dyson_eval` through `hyperpfaffianVec_circular_dyson_eval_int_filter`.
* `arXiv:2509.05487v2`, Section 4.3, Proposition 4.9 (lines 1207–1213):
  `hyperpfaffianVec_circular_one_point_circle`, `hyperpfaffianVec_circular_one_point_eval`,
  `hyperpfaffianVec_circular_one_point_eval_filter`.
* `arXiv:2509.05487v2`, Section 4.3, Proposition 6 (lines 1217–1222):
  `hyperpfaffianVec_monomial_vanishing_shifted`, `hyperpfaffianVec_monomial_vanishing`.
-/

public section

noncomputable section

open MeasureTheory Polynomial Matrix Set
open scoped BigOperators Nat

namespace Papers.arxiv_2509_05487

/-! ### 1. Diagonal Multivector Hyperpfaffian and Basis-Permutation Congruence -/

private lemma basis_repr_sum_smul {R E ι : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [Fintype ι] (B : Module.Basis ι R E) (f : ι → R) (s : ι) :
    B.repr (∑ t : ι, f t • B t) s = f s := by
  classical
  simp [map_sum, map_smul, Module.Basis.repr_self, Finset.sum_apply, Finsupp.single_apply]

private lemma blockSubset_ofFinEmbEquiv_symm {L M : ℕ} (m : Fin M) :
    Set.powersetCard.ofFinEmbEquiv.symm (exteriorPower.blockSubset L M m) =
      OrderEmbedding.ofStrictMono
        (fun j : Fin L ↦ (⟨L * m.val + j.val, by
          calc
            L * m.val + j.val < L * m.val + L := Nat.add_lt_add_left j.isLt _
            _ = L * (m.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ L * M := Nat.mul_le_mul_left L (Nat.succ_le_of_lt m.isLt)⟩ : Fin (L * M)))
        (fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h (L * m.val))) := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  symm
  refine Finset.orderEmbOfFin_unique' _ fun j ↦ ?_
  change (⟨L * m.val + j.val, _⟩ : Fin (L * M)) ∈ exteriorPower.blockSubset L M m
  rw [exteriorPower.mem_blockSubset_iff]
  dsimp only
  refine ⟨Nat.le_add_right _ _, ?_⟩
  rw [Nat.mul_add, Nat.mul_one]
  exact Nat.add_lt_add_left j.isLt _

private lemma blockBasis_eq_ιMulti {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {L M : ℕ} (b : Module.Basis (Fin (L * M)) R V) (m : Fin M) :
    exteriorPower.blockBasis L M b m =
      exteriorPower.ιMulti R L fun j : Fin L ↦ b ⟨L * m.val + j.val, by
        calc
          L * m.val + j.val < L * m.val + L := Nat.add_lt_add_left j.isLt _
          _ = L * (m.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ L * M := Nat.mul_le_mul_left L (Nat.succ_le_of_lt m.isLt)⟩ := by
  rw [exteriorPower.blockBasis_def, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    blockSubset_ofFinEmbEquiv_symm]
  rfl

/-- **Diagonal multivector hyperpfaffian evaluation** (`R`-module `ιMulti` form, Section 4.3,
L1103–1111): for `0 < L`, `hyperpfaffian L M b (∑ m, c m • b_{Lm} ∧ ⋯ ∧ b_{Lm+L-1}) = ∏ m, c m`.
-/
theorem hyperpfaffian_diagonal_ιMulti {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {L M : ℕ} (hL0 : 0 < L) (b : Module.Basis (Fin (L * M)) R V) (c : Fin M → R) :
    exteriorPower.hyperpfaffian L M b
      (∑ m : Fin M, c m • exteriorPower.ιMulti R L fun j : Fin L ↦ b ⟨L * m.val + j.val, by
        calc
          L * m.val + j.val < L * m.val + L := Nat.add_lt_add_left j.isLt _
          _ = L * (m.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ L * M := Nat.mul_le_mul_left L (Nat.succ_le_of_lt m.isLt)⟩) = ∏ m : Fin M, c m := by
  simp_rw [← blockBasis_eq_ιMulti]
  exact exteriorPower.hyperpfaffian_diagonal hL0 b c

/-- **Diagonal multivector hyperpfaffian evaluation** (coordinate `Pi.basisFun` form, L1103–1111).
-/
theorem hyperpfaffianVec_diagonal_ιMulti {R : Type*} [CommRing R] {L M : ℕ} (hL0 : 0 < L)
    (c : Fin M → R) :
    hyperpfaffianVec L M (∑ m : Fin M, c m • exteriorPower.ιMulti R L fun j : Fin L ↦
      Pi.basisFun R (Fin (L * M)) ⟨L * m.val + j.val, by
        calc
          L * m.val + j.val < L * m.val + L := Nat.add_lt_add_left j.isLt _
          _ = L * (m.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ L * M := Nat.mul_le_mul_left L (Nat.succ_le_of_lt m.isLt)⟩) = ∏ m : Fin M, c m := by
  rw [hyperpfaffianVec_def]
  exact hyperpfaffian_diagonal_ιMulti hL0 (Pi.basisFun R (Fin (L * M))) c

private lemma det_basis_reindex {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {N : ℕ} (b : Module.Basis (Fin N) R V) (σ : Equiv.Perm (Fin N)) :
    b.det (b.reindex σ) = ((Equiv.Perm.sign σ : ℤ) : R) := by
  rw [Module.Basis.det_apply]
  have hmat : b.toMatrix (b.reindex σ) =
      (1 : Matrix (Fin N) (Fin N) R).submatrix id σ.symm := by
    ext i j
    simp only [Module.Basis.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_self,
      Finsupp.single_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [hmat, Matrix.det_permute', Matrix.det_one, mul_one, Equiv.Perm.sign_symm]

private lemma det_equiv_perm_toLinearMap {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {N : ℕ} (b : Module.Basis (Fin N) R V) (σ : Equiv.Perm (Fin N)) :
    LinearMap.det (b.equiv b σ).toLinearMap = ((Equiv.Perm.sign σ : ℤ) : R) := by
  rw [← LinearMap.det_toMatrix b]
  have hmat : LinearMap.toMatrix b b (b.equiv b σ).toLinearMap =
      (1 : Matrix (Fin N) (Fin N) R).submatrix id σ := by
    ext i j
    simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, Module.Basis.equiv_apply,
      Module.Basis.repr_self, Finsupp.single_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  rw [hmat, Matrix.det_permute', Matrix.det_one, mul_one]

/-- **Basis-permutation congruence** for `exteriorPower.hyperpfaffian` under reindexing by
`σ : Equiv.Perm (Fin (L * M))` when `Even L`. -/
theorem hyperpfaffian_reindex {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {L M : ℕ} (hL : Even L) (b : Module.Basis (Fin (L * M)) R V)
    (σ : Equiv.Perm (Fin (L * M))) (ω : ⋀[R]^L V) :
    exteriorPower.hyperpfaffian L M b ω =
      ((Equiv.Perm.sign σ : ℤ) : R) * exteriorPower.hyperpfaffian L M (b.reindex σ) ω := by
  rw [exteriorPower.hyperpfaffian_change_basis hL b (b.reindex σ) ω, det_basis_reindex]

/-- **Basis-permutation equivariance** for `exteriorPower.hyperpfaffian` under the coordinate
permutation linear map `b.equiv b σ` when `Even L`. -/
theorem hyperpfaffian_map_perm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {L M : ℕ} (hL : Even L) (b : Module.Basis (Fin (L * M)) R V)
    (σ : Equiv.Perm (Fin (L * M))) (ω : ⋀[R]^L V) :
    exteriorPower.hyperpfaffian L M b (exteriorPower.map L (b.equiv b σ).toLinearMap ω) =
      ((Equiv.Perm.sign σ : ℤ) : R) * exteriorPower.hyperpfaffian L M b ω := by
  rw [exteriorPower.hyperpfaffian_map hL, det_equiv_perm_toLinearMap]

/-- **Coordinate permutation equivariance** for `hyperpfaffianVec` under permutation matrices. -/
theorem hyperpfaffianVec_map_perm {R : Type*} [CommRing R] {L M : ℕ} (hL : Even L)
    (σ : Equiv.Perm (Fin (L * M))) (ω : ⋀[R]^L (Fin (L * M) → R)) :
    hyperpfaffianVec L M (exteriorPower.map L
      (Matrix.of fun i j : Fin (L * M) ↦ if i = σ j then (1 : R) else 0).toLin' ω) =
      ((Equiv.Perm.sign σ : ℤ) : R) * hyperpfaffianVec L M ω := by
  let P : Matrix (Fin (L * M)) (Fin (L * M)) R :=
    Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hP_eq : P = (1 : Matrix (Fin (L * M)) (Fin (L * M)) R).submatrix id σ := by
    ext i j
    simp [P, Matrix.one_apply]
  have hdet : P.det = ((Equiv.Perm.sign σ : ℤ) : R) := by
    rw [hP_eq, Matrix.det_permute', Matrix.det_one, mul_one]
  rw [hyperpfaffianVec_map_toLin' hL P ω, hdet]

/-- **Permuted diagonal multivector hyperpfaffian evaluation** (`R`-module form, L1106–1111):
for `Even L`, `0 < L`, and any basis permutation `σ : Equiv.Perm (Fin (L * M))`,
`hyperpfaffian L M b (∑ m, c m • b_{σ(Lm)} ∧ ⋯ ∧ b_{σ(Lm+L-1)}) = sign σ * ∏ m, c m`. -/
theorem hyperpfaffian_diagonal_perm {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {L M : ℕ} (hL : Even L) (hL0 : 0 < L) (b : Module.Basis (Fin (L * M)) R V)
    (σ : Equiv.Perm (Fin (L * M))) (c : Fin M → R) :
    exteriorPower.hyperpfaffian L M b
      (∑ m : Fin M, c m • exteriorPower.ιMulti R L fun j : Fin L ↦ b (σ ⟨L * m.val + j.val, by
        calc
          L * m.val + j.val < L * m.val + L := Nat.add_lt_add_left j.isLt _
          _ = L * (m.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ L * M := Nat.mul_le_mul_left L (Nat.succ_le_of_lt m.isLt)⟩)) =
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ m : Fin M, c m := by
  have hmap : (∑ m : Fin M, c m • exteriorPower.ιMulti R L fun j : Fin L ↦
        b (σ ⟨L * m.val + j.val, by
          calc
            L * m.val + j.val < L * m.val + L := Nat.add_lt_add_left j.isLt _
            _ = L * (m.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ L * M := Nat.mul_le_mul_left L (Nat.succ_le_of_lt m.isLt)⟩)) =
      exteriorPower.map L (b.equiv b σ).toLinearMap
        (∑ m : Fin M, c m • exteriorPower.ιMulti R L fun j : Fin L ↦ b ⟨L * m.val + j.val, by
          calc
            L * m.val + j.val < L * m.val + L := Nat.add_lt_add_left j.isLt _
            _ = L * (m.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ ≤ L * M := Nat.mul_le_mul_left L (Nat.succ_le_of_lt m.isLt)⟩) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, exteriorPower.map_apply_ιMulti]
    congr 2
    funext j
    simp [Module.Basis.equiv_apply]
  rw [hmap, hyperpfaffian_map_perm hL b σ, hyperpfaffian_diagonal_ιMulti hL0 b c]

/-- **Permuted diagonal multivector hyperpfaffian evaluation** (`Pi.basisFun` form, L1106–1111). -/
theorem hyperpfaffianVec_diagonal_perm {R : Type*} [CommRing R] {L M : ℕ} (hL : Even L)
    (hL0 : 0 < L) (σ : Equiv.Perm (Fin (L * M))) (c : Fin M → R) :
    hyperpfaffianVec L M (∑ m : Fin M, c m • exteriorPower.ιMulti R L fun j : Fin L ↦
      Pi.basisFun R (Fin (L * M)) (σ ⟨L * m.val + j.val, by
        calc
          L * m.val + j.val < L * m.val + L := Nat.add_lt_add_left j.isLt _
          _ = L * (m.val + 1) := by rw [Nat.mul_add, Nat.mul_one]
          _ ≤ L * M := Nat.mul_le_mul_left L (Nat.succ_le_of_lt m.isLt)⟩)) =
      ((Equiv.Perm.sign σ : ℤ) : R) * ∏ m : Fin M, c m := by
  rw [hyperpfaffianVec_def]
  exact hyperpfaffian_diagonal_perm hL hL0 (Pi.basisFun R (Fin (L * M))) σ c

/-! ### 2. Proposition 4.5: Selberg Integral and Beta-Moment Hyperpfaffian Evaluation -/

/-- Bridge identifying the Jacobi-weighted `β`-ensemble partition function on `(ℝ, volume)`
with weight `1_{[0,1]} w` with the partition function on `(ℝ, volume.restrict (Icc 0 1))`. -/
theorem betaPartitionFn_volume_indicator_Icc_eq_restrict (M β : ℕ) (w : ℝ → ℝ) :
    betaPartitionFn volume Complex.ofReal M β ((Icc (0 : ℝ) 1).indicator w) =
      betaPartitionFn (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal M β w := by
  rw [betaPartitionFn_def, betaPartitionFn_def]
  congr 1
  have hpi : (Measure.pi fun _ : Fin M ↦ volume.restrict (Icc (0 : ℝ) 1)) =
      (Measure.pi fun _ : Fin M ↦ (volume : Measure ℝ)).restrict
        (Set.pi Set.univ fun _ : Fin M ↦ Icc (0 : ℝ) 1) := by
    rw [Measure.restrict_pi_pi]
  rw [hpi]
  have hrew :
      (fun x : Fin M → ℝ ↦
        (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, ‖(x k : ℂ) - (x j : ℂ)‖ ^ β) *
          ∏ l : Fin M, (Icc (0 : ℝ) 1).indicator w (x l)) =
      (Set.pi Set.univ fun _ : Fin M ↦ Icc (0 : ℝ) 1).indicator fun x : Fin M → ℝ ↦
        (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, ‖(x k : ℂ) - (x j : ℂ)‖ ^ β) *
          ∏ l : Fin M, w (x l) := by
    ext x
    by_cases hx : x ∈ Set.pi Set.univ fun _ : Fin M ↦ Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      congr 1
      exact Finset.prod_congr rfl fun l _ ↦ Set.indicator_of_mem (hx l (Set.mem_univ l)) w
    · rw [Set.indicator_of_notMem hx]
      obtain ⟨l, hl⟩ := by simpa only [Set.mem_pi, Set.mem_univ, true_imp_iff, not_forall] using hx
      have h0 : (∏ k : Fin M, (Icc (0 : ℝ) 1).indicator w (x k)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ l) (Set.indicator_of_notMem hl w)
      rw [h0, mul_zero]
  rw [hrew, MeasureTheory.integral_indicator (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]

/-- Bridge identifying the Jacobi-weighted `realGramVector` on `(ℝ, volume)` with weight
`1_{[0,1]} w` with `realGramVector` on `(ℝ, volume.restrict (Icc 0 1))`. -/
theorem realGramVector_volume_indicator_Icc_eq_restrict (L M : ℕ) (p : Fin (L * M) → ℝ[X])
    (w : ℝ → ℝ) :
    realGramVector volume id L M p ((Icc (0 : ℝ) 1).indicator w) =
      realGramVector (volume.restrict (Icc (0 : ℝ) 1)) id L M p w := by
  apply ((Pi.basisFun ℝ (Fin (L * M))).exteriorPower L).repr.injective
  ext t
  rw [repr_realGramVector, repr_realGramVector]
  dsimp only [id_eq]
  have hrew :
      (fun x : ℝ ↦
        wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm t k)) x *
          (Icc (0 : ℝ) 1).indicator w x) =
      (Icc (0 : ℝ) 1).indicator fun x : ℝ ↦
        wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm t k)) x * w x := by
    ext x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp [hx]
    · simp [hx]
  rw [hrew, MeasureTheory.integral_indicator measurableSet_Icc]

/-- Evaluation of the Jacobi `β`-ensemble partition function on `[0, 1]` via Selberg's integral.
-/
theorem betaPartitionFn_selberg_eval (M L : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaPartitionFn (volume.restrict (Icc (0 : ℝ) 1)) Complex.ofReal M (L ^ 2)
        (fun x ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      ((M.factorial : ℝ)⁻¹) * ∏ n : Fin M,
        (Real.Gamma (a + n * ((L : ℝ) ^ 2 / 2)) * Real.Gamma (b + n * ((L : ℝ) ^ 2 / 2)) *
          Real.Gamma (((n : ℝ) + 1) * ((L : ℝ) ^ 2 / 2) + 1)) /
        (Real.Gamma (a + b + ((M : ℝ) + n - 1) * ((L : ℝ) ^ 2 / 2)) *
          Real.Gamma (1 + (L : ℝ) ^ 2 / 2)) := by
  rw [betaPartitionFn_def]
  congr 1
  have hrew :
      (fun x : Fin M → ℝ ↦
        (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, ‖(x k : ℂ) - (x j : ℂ)‖ ^ (L ^ 2)) *
          ∏ l : Fin M, (x l ^ (a - 1) * (1 - x l) ^ (b - 1))) =
      fun x : Fin M → ℝ ↦
        (∏ n : Fin M, x n ^ (a - 1) * (1 - x n) ^ (b - 1)) *
          (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, |x k - x j| ^ (2 * ((L : ℝ) ^ 2 / 2))) := by
    ext x
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show (2 * ((L : ℝ) ^ 2 / 2)) = ((L ^ 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hrew]
  exact Real.selberg_integral_pi_Icc M ha hb (by positivity)

private lemma integral_Icc_pow_mul_rpow_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (k : ℕ) :
    ∫ x in Icc (0 : ℝ) 1, x ^ k * (x ^ (a - 1) * (1 - x) ^ (b - 1)) =
      ProbabilityTheory.beta (a + k) b := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioo]
  have hcongr : EqOn (fun x : ℝ ↦ x ^ k * (x ^ (a - 1) * (1 - x) ^ (b - 1)))
      (fun x : ℝ ↦ x ^ ((a + k) - 1) * (1 - x) ^ (b - 1)) (Ioo (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only
    rw [← mul_assoc, ← Real.rpow_natCast x k, ← Real.rpow_add hx.1]
    congr 2
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr]
  exact Real.integral_Ioo_rpow_one_sub_rpow (by positivity) hb

private lemma integrable_Icc_pow_mul_rpow_one_sub_rpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * (x ^ (a - 1) * (1 - x) ^ (b - 1)))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  change IntegrableOn (fun x : ℝ ↦ x ^ k * (x ^ (a - 1) * (1 - x) ^ (b - 1))) (Icc (0 : ℝ) 1)
  rw [← MeasureTheory.integrableOn_congr_set_ae Ioo_ae_eq_Icc]
  have hcongr : EqOn (fun x : ℝ ↦ x ^ ((a + k) - 1) * (1 - x) ^ (b - 1))
      (fun x : ℝ ↦ x ^ k * (x ^ (a - 1) * (1 - x) ^ (b - 1))) (Ioo (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only
    rw [← mul_assoc, ← Real.rpow_natCast x k, ← Real.rpow_add hx.1]
    congr 2
    ring
  exact (Real.integrableOn_Ioo_rpow_one_sub_rpow (by positivity) hb).congr_fun
    hcongr measurableSet_Ioo

/-- **Proposition 4.5 (unnormalized Selberg / Beta hyperpfaffian evaluation, repaired)**:
for `0 < a`, `0 < b`, `Even L`, and `0 < L`, evaluating the partition function of the Jacobi
`β`-ensemble (`β = L ^ 2`) on `[0, 1]` yields the Beta-moment hyperpfaffian identity with the
repaired index shift `subsetSum t - L * (L - 1) / 2` and without the spurious uncompensated
`/ B(a, b)` divisor. -/
theorem hyperpfaffianVec_selberg_eval {L : ℕ} (M : ℕ) (hL : Even L) (hL0 : 0 < L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
      ((subsetVandermonde t : ℝ) *
        ProbabilityTheory.beta (a + ((subsetSum t - L * (L - 1) / 2 : ℕ) : ℝ)) b) •
        (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t) =
      ((M.factorial : ℝ)⁻¹) * ∏ n : Fin M,
        (Real.Gamma (a + n * ((L : ℝ) ^ 2 / 2)) * Real.Gamma (b + n * ((L : ℝ) ^ 2 / 2)) *
          Real.Gamma (((n : ℝ) + 1) * ((L : ℝ) ^ 2 / 2) + 1)) /
        (Real.Gamma (a + b + ((M : ℝ) + n - 1) * ((L : ℝ) ^ 2 / 2)) *
          Real.Gamma (1 + (L : ℝ) ^ 2 / 2)) := by
  let μ₁ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  let w : ℝ → ℝ := fun x ↦ x ^ (a - 1) * (1 - x) ^ (b - 1)
  have hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : ℝ ↦ x ^ k * w x) μ₁ :=
    fun k _ ↦ integrable_Icc_pow_mul_rpow_one_sub_rpow ha hb k
  have hpf := betaPartitionFn_eq_hyperpfaffianVec_real μ₁ id hL hL0
    (isCompleteMonicFamily_monomialFamily ℝ (L * M)) hmom
  have hgram :
      realGramVector μ₁ id L M (monomialFamily ℝ (L * M)) w =
        ∑ t : Set.powersetCard (Fin (L * M)) L,
          ((subsetVandermonde t : ℝ) *
            ProbabilityTheory.beta (a + ((subsetSum t - L * (L - 1) / 2 : ℕ) : ℝ)) b) •
            (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t := by
    apply ((Pi.basisFun ℝ (Fin (L * M))).exteriorPower L).repr.injective
    ext t
    rw [repr_realGramVector, basis_repr_sum_smul]
    dsimp only [id_eq]
    have hpt : (fun x : ℝ ↦ wronskianEval
          (fun k ↦ monomialFamily ℝ (L * M) (Set.powersetCard.ofFinEmbEquiv.symm t k)) x * w x) =
        fun x : ℝ ↦ (subsetVandermonde t : ℝ) *
          (x ^ (subsetSum t - L * (L - 1) / 2) * w x) := by
      ext x
      rw [wronskianEval_monomialFamily, mul_assoc]
    rw [hpt, MeasureTheory.integral_const_mul,
      integral_Icc_pow_mul_rpow_one_sub_rpow ha hb (subsetSum t - L * (L - 1) / 2)]
  rw [← hgram, ← hpf]
  simpa only [id_eq] using betaPartitionFn_selberg_eval M L ha hb

/-- **Proposition 4.5 (normalized Beta-moment form, repaired)**: normalizing each Beta-moment
coefficient inside `PF` by `B(a, b)` scales the Selberg Gamma product by `(B(a, b)⁻¹)^M`. -/
theorem hyperpfaffianVec_selberg_eval_normalized {L : ℕ} (M : ℕ) (hL : Even L) (hL0 : 0 < L)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
      (ProbabilityTheory.beta (a + ((subsetSum t - L * (L - 1) / 2 : ℕ) : ℝ)) b /
        ProbabilityTheory.beta a b * (subsetVandermonde t : ℝ)) •
        (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t) =
      ((ProbabilityTheory.beta a b)⁻¹) ^ M * (((M.factorial : ℝ)⁻¹) * ∏ n : Fin M,
        (Real.Gamma (a + n * ((L : ℝ) ^ 2 / 2)) * Real.Gamma (b + n * ((L : ℝ) ^ 2 / 2)) *
          Real.Gamma (((n : ℝ) + 1) * ((L : ℝ) ^ 2 / 2) + 1)) /
        (Real.Gamma (a + b + ((M : ℝ) + n - 1) * ((L : ℝ) ^ 2 / 2)) *
          Real.Gamma (1 + (L : ℝ) ^ 2 / 2))) := by
  have hvec :
      (∑ t : Set.powersetCard (Fin (L * M)) L,
        (ProbabilityTheory.beta (a + ((subsetSum t - L * (L - 1) / 2 : ℕ) : ℝ)) b /
          ProbabilityTheory.beta a b * (subsetVandermonde t : ℝ)) •
          (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t) =
      (ProbabilityTheory.beta a b)⁻¹ •
        ∑ t : Set.powersetCard (Fin (L * M)) L,
          ((subsetVandermonde t : ℝ) *
            ProbabilityTheory.beta (a + ((subsetSum t - L * (L - 1) / 2 : ℕ) : ℝ)) b) •
            (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_smul, div_eq_mul_inv]
    congr 1
    ring
  rw [hvec, hyperpfaffianVec_smul, hyperpfaffianVec_selberg_eval M hL hL0 ha hb]

/-! ### 3. Proposition 4.6: Mehta Integral and Normal Moments Hyperpfaffian Evaluation -/

/-- Evaluation of the normalized standard-Gaussian `β`-ensemble partition function (`β = L ^ 2`)
via Mehta's integral (`Real.mehta_integral_gaussian_nat`). -/
theorem betaPartitionFn_gaussian_eval (M L : ℕ) (hL : Even L) :
    betaPartitionFn volume Complex.ofReal M (L ^ 2)
        (fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))) =
      ((M.factorial : ℝ)⁻¹) *
        ∏ n : Fin M, ((((n.val + 1) * (L ^ 2 / 2)).factorial : ℝ) / ((L ^ 2 / 2).factorial : ℝ))
    := by
  rw [betaPartitionFn_def]
  congr 1
  have hLsq : L ^ 2 = 2 * (L ^ 2 / 2) :=
    (Nat.two_mul_div_two_of_even (by rw [sq]; exact hL.mul_left L)).symm
  have hrew :
      (fun x : Fin M → ℝ ↦
        (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, ‖(x k : ℂ) - (x j : ℂ)‖ ^ (L ^ 2)) *
          ∏ l : Fin M, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x l ^ 2 / 2))) =
      fun x : Fin M → ℝ ↦
        (∏ n : Fin M, (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x n ^ 2 / 2))) *
          (∏ j : Fin M, ∏ k ∈ Finset.Ioi j,
            |x k - x j| ^ (2 * ((L ^ 2 / 2 : ℕ) : ℝ))) := by
    ext x
    rw [mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.rpow_natCast]
    conv_lhs => rw [hLsq]
    push_cast
    rfl
  rw [hrew]
  exact Real.mehta_integral_gaussian_nat M (L ^ 2 / 2)

/-- **Proposition 4.6 (full-sum normal-moment hyperpfaffian, repaired)**: for `Even L` and `0 < L`,
using the shifted exponent `m_t = subsetSum t - L * (L - 1) / 2` and standard-normal odd double
factorial `(m_t - 1)‼` when `Even m_t`. -/
theorem hyperpfaffianVec_mehta_moments {L : ℕ} (M : ℕ) (hL : Even L) (hL0 : 0 < L) :
    hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
      ((if Even (subsetSum t - L * (L - 1) / 2) then
        (((subsetSum t - L * (L - 1) / 2) - 1 : ℕ)‼ : ℝ) else 0) *
          (subsetVandermonde t : ℝ)) •
        (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t) =
      ((M.factorial : ℝ)⁻¹) *
        ∏ n : Fin M, ((((n.val + 1) * (L ^ 2 / 2)).factorial : ℝ) / ((L ^ 2 / 2).factorial : ℝ))
    := by
  let w : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))
  have hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : ℝ ↦ x ^ k * w x) volume := fun k _ ↦ by
    have hrew : (fun x : ℝ ↦ x ^ k * w x) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ k * Real.exp (-(x ^ 2 / 2))) := by
      ext x
      dsimp [w]
      ring
    rw [hrew]
    exact (Real.integrable_pow_mul_exp_neg_sq_div_two k).const_mul _
  have hpf := betaPartitionFn_eq_hyperpfaffianVec_real volume id hL hL0
    (isCompleteMonicFamily_monomialFamily ℝ (L * M)) hmom
  have hgram :
      realGramVector volume id L M (monomialFamily ℝ (L * M)) w =
        ∑ t : Set.powersetCard (Fin (L * M)) L,
          ((if Even (subsetSum t - L * (L - 1) / 2) then
            (((subsetSum t - L * (L - 1) / 2) - 1 : ℕ)‼ : ℝ) else 0) *
              (subsetVandermonde t : ℝ)) •
            (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t := by
    apply ((Pi.basisFun ℝ (Fin (L * M))).exteriorPower L).repr.injective
    ext t
    rw [repr_realGramVector, basis_repr_sum_smul]
    dsimp only [id_eq]
    have hpt : (fun x : ℝ ↦ wronskianEval
          (fun k ↦ monomialFamily ℝ (L * M) (Set.powersetCard.ofFinEmbEquiv.symm t k)) x * w x) =
        fun x : ℝ ↦ ((subsetVandermonde t : ℝ) * (Real.sqrt (2 * Real.pi))⁻¹) *
          (x ^ (subsetSum t - L * (L - 1) / 2) * Real.exp (-(x ^ 2 / 2))) := by
      ext x
      rw [wronskianEval_monomialFamily]
      dsimp [w]
      ring
    rw [hpt, MeasureTheory.integral_const_mul, mul_assoc,
      Real.integral_pow_mul_exp_neg_sq_div_two (subsetSum t - L * (L - 1) / 2), mul_comm]
  rw [← hgram, ← hpf]
  simpa only [id_eq] using betaPartitionFn_gaussian_eval M L hL

/-- **Proposition 4.6 (filtered-subset form over `E`, repaired)**: restricting the sum to
`E = {t | Even (subsetSum t - L * (L - 1) / 2)}`. -/
theorem hyperpfaffianVec_mehta_moments_filter {L : ℕ} (M : ℕ) (hL : Even L) (hL0 : 0 < L) :
    hyperpfaffianVec L M (∑ t ∈ Finset.univ.filter
        (fun t : Set.powersetCard (Fin (L * M)) L ↦ Even (subsetSum t - L * (L - 1) / 2)),
      ((((subsetSum t - L * (L - 1) / 2) - 1 : ℕ)‼ : ℝ) * (subsetVandermonde t : ℝ)) •
        (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t) =
      ((M.factorial : ℝ)⁻¹) *
        ∏ n : Fin M, ((((n.val + 1) * (L ^ 2 / 2)).factorial : ℝ) / ((L ^ 2 / 2).factorial : ℝ))
    := by
  have hsum :
      (∑ t ∈ Finset.univ.filter
          (fun t : Set.powersetCard (Fin (L * M)) L ↦ Even (subsetSum t - L * (L - 1) / 2)),
        ((((subsetSum t - L * (L - 1) / 2) - 1 : ℕ)‼ : ℝ) * (subsetVandermonde t : ℝ)) •
          (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t) =
      ∑ t : Set.powersetCard (Fin (L * M)) L,
        ((if Even (subsetSum t - L * (L - 1) / 2) then
          (((subsetSum t - L * (L - 1) / 2) - 1 : ℕ)‼ : ℝ) else 0) *
            (subsetVandermonde t : ℝ)) •
          (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  exact hyperpfaffianVec_mehta_moments M hL hL0

/-! ### 4. Proposition 4.7 (`thm:hermite-eval`): Hermite Wronskian Gaussian Evaluation -/

/-- Compatibility lemma identifying `TauCeti.hermiteℝ n` with
`(Polynomial.hermite n).map (Int.castRingHom ℝ)` without unfolding `TauCeti.hermiteℝ`. -/
theorem hermiteℝ_eq_map_hermite (n : ℕ) :
    TauCeti.hermiteℝ n = (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  refine Polynomial.funext fun x ↦ ?_
  rw [TauCeti.eval_hermiteℝ, Polynomial.eval_map, Polynomial.aeval_def,
    RingHom.eq_intCast' (algebraMap ℤ ℝ)]

/-- Completeness and monicity of the real probabilists' Hermite polynomial family
`n ↦ TauCeti.hermiteℝ n.val` on `Fin N`. -/
theorem isCompleteMonicFamily_hermiteℝ (N : ℕ) :
    Polynomial.IsCompleteMonicFamily (fun n : Fin N ↦ TauCeti.hermiteℝ n.val) := by
  refine (Polynomial.isCompleteMonicFamily_iff _).mpr fun n ↦ ?_
  refine ⟨?_, ?_⟩
  · rw [hermiteℝ_eq_map_hermite]
    exact (Polynomial.hermite_monic n.val).map (Int.castRingHom ℝ)
  · exact Polynomial.natDegree_eq_of_degree_eq_some (TauCeti.degree_hermiteℝ n.val)

/-- **Proposition 4.7 (`thm:hermite-eval`, L1158–1165)**: Mehta evaluation of the hyperpfaffian
of the standard-Gaussian Hermite Wronskian Gram `L`-vector. -/
theorem hyperpfaffianVec_hermite_gaussian_eval {L : ℕ} (M : ℕ) (hL : Even L) (hL0 : 0 < L) :
    hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
      ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) *
        wronskianEval (fun k ↦ TauCeti.hermiteℝ (Set.powersetCard.ofFinEmbEquiv.symm t k).val) x) •
        (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t) =
      ((M.factorial : ℝ)⁻¹) *
        ∏ n : Fin M, ((((n.val + 1) * (L ^ 2 / 2)).factorial : ℝ) / ((L ^ 2 / 2).factorial : ℝ))
    := by
  let w : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2 / 2))
  let h : Fin (L * M) → ℝ[X] := fun n ↦ TauCeti.hermiteℝ n.val
  have hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun x : ℝ ↦ x ^ k * w x) volume := fun k _ ↦ by
    have hrew : (fun x : ℝ ↦ x ^ k * w x) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (x ^ k * Real.exp (-(x ^ 2 / 2))) := by
      ext x
      dsimp [w]
      ring
    rw [hrew]
    exact (Real.integrable_pow_mul_exp_neg_sq_div_two k).const_mul _
  have hpf := betaPartitionFn_eq_hyperpfaffianVec_real volume id hL hL0
    (isCompleteMonicFamily_hermiteℝ (L * M)) hmom
  have hgram :
      realGramVector volume id L M h w =
        ∑ t : Set.powersetCard (Fin (L * M)) L,
          ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ x : ℝ, Real.exp (-(x ^ 2 / 2)) *
            wronskianEval
              (fun k ↦ TauCeti.hermiteℝ (Set.powersetCard.ofFinEmbEquiv.symm t k).val) x) •
            (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t := by
    apply ((Pi.basisFun ℝ (Fin (L * M))).exteriorPower L).repr.injective
    ext t
    rw [repr_realGramVector, basis_repr_sum_smul, ← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [w, h, id_eq]
    ring
  rw [← hgram, ← hpf]
  simpa only [id_eq] using betaPartitionFn_gaussian_eval M L hL

/-! ### 5. Proposition 4.8 (`thm:eval`): Dyson / Gunson Circular Hyperpfaffian Evaluation -/

private lemma complex_I_pow_even_mul_even_sq {L M : ℕ} (hL : Even L) :
    (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ M = 1 := by
  obtain ⟨r, rfl⟩ := hL
  have hhalf : (r + r) ^ 2 / 2 = 2 * r ^ 2 := by
    rw [show (r + r) ^ 2 = 2 * (2 * r ^ 2) by ring, Nat.mul_div_right _ (by decide : 0 < 2)]
  have hevM : Even (M * (M - 1)) := by
    rcases Nat.even_or_odd M with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
  obtain ⟨q, hq⟩ := hevM
  rw [← pow_mul, hhalf, show (M - 1) * (2 * r ^ 2) * M = (M * (M - 1)) * (2 * r ^ 2) by ring,
    hq, show (q + q) * (2 * r ^ 2) = 4 * (q * r ^ 2) by ring, pow_mul, Complex.I_pow_four, one_pow]

private lemma subsetSum_shift_sub_gauge {L M : ℕ} (hL : Even L) (hM : 1 ≤ M)
    (t : Set.powersetCard (Fin (L * M)) L) :
    ((subsetSum t - L * (L - 1) / 2 : ℕ) : ℤ) - (((M - 1) * (L ^ 2 / 2) : ℕ) : ℤ) =
      (subsetSum t : ℤ) - ((L * (L * M - 1) / 2 : ℕ) : ℤ) := by
  have hle := choose_two_le_subsetSum t
  have hcast : ((subsetSum t - L * (L - 1) / 2 : ℕ) : ℤ) =
      (subsetSum t : ℤ) - ((L * (L - 1) / 2 : ℕ) : ℤ) := Int.ofNat_sub hle
  obtain ⟨r, rfl⟩ := hL
  have h1 : (r + r) * (r + r - 1) / 2 = r * (2 * r - 1) := by
    rw [show (r + r) * (r + r - 1) = 2 * (r * (2 * r - 1)) by ring,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  have h2 : (r + r) ^ 2 / 2 = 2 * r ^ 2 := by
    rw [show (r + r) ^ 2 = 2 * (2 * r ^ 2) by ring, Nat.mul_div_right _ (by decide : 0 < 2)]
  have h3 : (r + r) * ((r + r) * M - 1) / 2 = r * (2 * r * M - 1) := by
    rw [show (r + r) * ((r + r) * M - 1) = 2 * (r * (2 * r * M - 1)) by ring,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  have hnat : r * (2 * r - 1) + (M - 1) * (2 * r ^ 2) = r * (2 * r * M - 1) := by
    rcases r with _ | r
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
      simp only [Nat.add_sub_cancel]
      have hk1 : 1 ≤ 2 * (r + 1) := by omega
      have hk2 : 1 ≤ 2 * (r + 1) * (k + 1) := by nlinarith
      zify [hk1, hk2]
      ring
  rw [hcast, sub_sub, ← Int.natCast_add, h1, h2, h3, hnat]

/-- **Proposition 4.8 (`thm:eval`, L1189–1196, complex Dyson/Gunson circular hyperpfaffian)**:
for `Even L` and `0 < L`, the hyperpfaffian of `∑_{Σ t = L(LM-1)/2} Δ̃ t e_t` over `ℂ` equals
`(M!)⁻¹ * multinomial(L^2 / 2, ..., L^2 / 2)`. -/
theorem hyperpfaffianVec_circular_dyson_eval {L : ℕ} (M : ℕ) (hL : Even L) (hL0 : 0 < L) :
    hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
      (if subsetSum t = L * (L * M - 1) / 2 then (subsetVandermonde t : ℂ) else 0) •
        (Pi.basisFun ℂ (Fin (L * M))).exteriorPower L t) =
      ((M.factorial : ℂ)⁻¹) * (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Nat.multinomial]
  let c : Circle → ℂ := fun z ↦ Complex.I / (z : ℂ)
  let u : Circle → ℂ := complexEnsembleWeight c M (L ^ 2) (fun _ ↦ 1)
  have hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun z : Circle ↦ (z : ℂ) ^ k * u z)
      (TauCeti.haarProb Circle) := fun k _ ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    simp_rw [u, complexEnsembleWeight_apply]
    exact (continuous_subtype_val.pow k).mul
      (((continuous_const.div continuous_subtype_val Circle.coe_ne_zero).pow _).mul
        continuous_const)
  have hZ := unifiedPartitionFn_eq_hyperpfaffianVec (TauCeti.haarProb Circle)
    (fun z : Circle ↦ (z : ℂ)) hL hL0 (isCompleteMonicFamily_monomialFamily ℂ (L * M)) hmom
  have hLsq : Even (L ^ 2) := by rw [sq]; exact hL.mul_left L
  have hZ_val : unifiedPartitionFn (TauCeti.haarProb Circle) (fun z : Circle ↦ (z : ℂ)) M
      (L ^ 2) u =
      ((M.factorial : ℂ)⁻¹) * (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) := by
    rw [show u = complexEnsembleWeight c M (L ^ 2) (fun _ ↦ 1) from rfl,
      ← ofReal_circularPartitionFn_eq_unifiedPartitionFn M hLsq,
      circularPartitionFn_eq_multinomial M hLsq]
    simp
  have hgram :
      gramVector (TauCeti.haarProb Circle) (fun z : Circle ↦ (z : ℂ)) L M
          (monomialFamily ℂ (L * M)) u =
        (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) •
          ∑ t : Set.powersetCard (Fin (L * M)) L,
            (if subsetSum t = L * (L * M - 1) / 2 then (subsetVandermonde t : ℂ) else 0) •
              (Pi.basisFun ℂ (Fin (L * M))).exteriorPower L t := by
    apply ((Pi.basisFun ℂ (Fin (L * M))).exteriorPower L).repr.injective
    ext t
    rw [repr_gramVector, map_smul, Finsupp.smul_apply, smul_eq_mul, basis_repr_sum_smul]
    have hpt : (fun z : Circle ↦ wronskianEval
          (fun k ↦ monomialFamily ℂ (L * M) (Set.powersetCard.ofFinEmbEquiv.symm t k)) (z : ℂ) *
          u z) =
        fun z : Circle ↦ (Complex.I ^ ((M - 1) * (L ^ 2 / 2)) * (subsetVandermonde t : ℂ)) *
          (z : ℂ) ^ ((subsetSum t : ℤ) - ((L * (L * M - 1) / 2 : ℕ) : ℤ)) := by
      ext z
      have hz : (z : ℂ) ≠ 0 := Circle.coe_ne_zero z
      rw [wronskianEval_monomialFamily]
      dsimp only [u]
      rw [complexEnsembleWeight_apply]
      dsimp only [c]
      rw [Complex.ofReal_one, mul_one, div_pow, div_eq_mul_inv,
        ← subsetSum_shift_sub_gauge hL hM t, zpow_sub₀ hz, zpow_natCast, zpow_natCast]
      ring
    rw [hpt, MeasureTheory.integral_const_mul, Circle.integral_zpow_haarProb]
    simp only [sub_eq_zero, Int.ofNat_inj]
    split_ifs <;> ring
  rw [hZ_val, hgram, hyperpfaffianVec_smul, complex_I_pow_even_mul_even_sq hL, one_mul] at hZ
  exact hZ.symm

/-- **Proposition 4.8 (`thm:eval`, filtered-sum form over `ℂ`)**. -/
theorem hyperpfaffianVec_circular_dyson_eval_filter {L : ℕ} (M : ℕ) (hL : Even L) (hL0 : 0 < L) :
    hyperpfaffianVec L M (∑ t ∈ Finset.univ.filter
        (fun t : Set.powersetCard (Fin (L * M)) L ↦ subsetSum t = L * (L * M - 1) / 2),
      (subsetVandermonde t : ℂ) • (Pi.basisFun ℂ (Fin (L * M))).exteriorPower L t) =
      ((M.factorial : ℂ)⁻¹) * (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) := by
  have hsum :
      (∑ t ∈ Finset.univ.filter
          (fun t : Set.powersetCard (Fin (L * M)) L ↦ subsetSum t = L * (L * M - 1) / 2),
        (subsetVandermonde t : ℂ) • (Pi.basisFun ℂ (Fin (L * M))).exteriorPower L t) =
      ∑ t : Set.powersetCard (Fin (L * M)) L,
        (if subsetSum t = L * (L * M - 1) / 2 then (subsetVandermonde t : ℂ) else 0) •
          (Pi.basisFun ℂ (Fin (L * M))).exteriorPower L t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  exact hyperpfaffianVec_circular_dyson_eval M hL hL0

/-- **Proposition 4.8 (`thm:eval`, real form over `ℝ`)**. -/
theorem hyperpfaffianVec_circular_dyson_eval_real {L : ℕ} (M : ℕ) (hL : Even L) (hL0 : 0 < L) :
    hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
      (if subsetSum t = L * (L * M - 1) / 2 then (subsetVandermonde t : ℝ) else 0) •
        (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t) =
      ((M.factorial : ℝ)⁻¹) * (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℝ) := by
  apply Complex.ofReal_injective
  have hmap :
      ((hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
        (if subsetSum t = L * (L * M - 1) / 2 then (subsetVandermonde t : ℝ) else 0) •
          (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t) : ℝ) : ℂ) =
      hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
        (if subsetSum t = L * (L * M - 1) / 2 then (subsetVandermonde t : ℂ) else 0) •
          (Pi.basisFun ℂ (Fin (L * M))).exteriorPower L t) := by
    change Complex.ofRealHom (hyperpfaffianVec L M _) = _
    rw [hyperpfaffianVec_def, hyperpfaffianVec_def, exteriorPower.hyperpfaffian_def,
      exteriorPower.hyperpfaffian_def, RingHom.map_hyperpfaffianCoeff]
    congr 1
    funext t
    simp only [Function.comp_apply]
    rw [basis_repr_sum_smul, basis_repr_sum_smul]
    split_ifs <;> simp
  rw [hmap, hyperpfaffianVec_circular_dyson_eval M hL hL0]
  simp

/-- **Proposition 4.8 (`thm:eval`, integer divided-power form over `ℤ`)**:
`M! * PF_ℤ(∑_{Σ t = L(LM-1)/2} Δ̃ t e_t) = multinomial(L^2 / 2, ..., L^2 / 2)`. -/
theorem hyperpfaffianVec_circular_dyson_eval_int {L : ℕ} (M : ℕ) (hL : Even L) (hL0 : 0 < L) :
    (M.factorial : ℤ) * hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
      (if subsetSum t = L * (L * M - 1) / 2 then subsetVandermonde t else 0) •
        (Pi.basisFun ℤ (Fin (L * M))).exteriorPower L t) =
      (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℤ) := by
  apply (Int.cast_injective (α := ℝ))
  have hmap :
      ((hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
        (if subsetSum t = L * (L * M - 1) / 2 then subsetVandermonde t else 0) •
          (Pi.basisFun ℤ (Fin (L * M))).exteriorPower L t) : ℤ) : ℝ) =
      hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
        (if subsetSum t = L * (L * M - 1) / 2 then (subsetVandermonde t : ℝ) else 0) •
          (Pi.basisFun ℝ (Fin (L * M))).exteriorPower L t) := by
    change (Int.castRingHom ℝ) (hyperpfaffianVec L M _) = _
    rw [hyperpfaffianVec_def, hyperpfaffianVec_def, exteriorPower.hyperpfaffian_def,
      exteriorPower.hyperpfaffian_def, RingHom.map_hyperpfaffianCoeff]
    congr 1
    funext t
    simp only [Function.comp_apply]
    rw [basis_repr_sum_smul, basis_repr_sum_smul]
    split_ifs <;> simp
  rw [Int.cast_mul, Int.cast_natCast, hmap, hyperpfaffianVec_circular_dyson_eval_real M hL hL0,
    ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)), one_mul,
    Int.cast_natCast]

/-- **Proposition 4.8 (`thm:eval`, filtered integer form over `ℤ`)**. -/
theorem hyperpfaffianVec_circular_dyson_eval_int_filter {L : ℕ} (M : ℕ) (hL : Even L)
    (hL0 : 0 < L) :
    (M.factorial : ℤ) * hyperpfaffianVec L M (∑ t ∈ Finset.univ.filter
        (fun t : Set.powersetCard (Fin (L * M)) L ↦ subsetSum t = L * (L * M - 1) / 2),
      subsetVandermonde t • (Pi.basisFun ℤ (Fin (L * M))).exteriorPower L t) =
      (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℤ) := by
  have hsum :
      (∑ t ∈ Finset.univ.filter
          (fun t : Set.powersetCard (Fin (L * M)) L ↦ subsetSum t = L * (L * M - 1) / 2),
        subsetVandermonde t • (Pi.basisFun ℤ (Fin (L * M))).exteriorPower L t) =
      ∑ t : Set.powersetCard (Fin (L * M)) L,
        (if subsetSum t = L * (L * M - 1) / 2 then subsetVandermonde t else 0) •
          (Pi.basisFun ℤ (Fin (L * M))).exteriorPower L t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  exact hyperpfaffianVec_circular_dyson_eval_int M hL hL0

/-! ### 6. Proposition 4.9: One-Point Circular Hyperpfaffian Evaluation from `R_1 = M` -/

private lemma subsetSum_shift_sub_one_point {L M : ℕ} (hL : Even L) (hM : 2 ≤ M)
    (u : Set.powersetCard (Fin (L * (M - 1))) L) :
    ((subsetSum u - L * (L - 1) / 2 : ℕ) : ℤ) - (((M - 1) * (L ^ 2 / 2) : ℕ) : ℤ) =
      ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) - ((L ^ 2 / 2 : ℕ) : ℤ) := by
  have hle := choose_two_le_subsetSum u
  have hcast : ((subsetSum u - L * (L - 1) / 2 : ℕ) : ℤ) =
      (subsetSum u : ℤ) - ((L * (L - 1) / 2 : ℕ) : ℤ) := Int.ofNat_sub hle
  obtain ⟨r, rfl⟩ := hL
  have h1 : (r + r) * (r + r - 1) / 2 = r * (2 * r - 1) := by
    rw [show (r + r) * (r + r - 1) = 2 * (r * (2 * r - 1)) by ring,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  have h2 : (r + r) ^ 2 / 2 = 2 * r ^ 2 := by
    rw [show (r + r) ^ 2 = 2 * (2 * r ^ 2) by ring, Nat.mul_div_right _ (by decide : 0 < 2)]
  have h3 : (r + r) * ((r + r) * (M - 1) - 1) / 2 = r * (2 * r * (M - 1) - 1) := by
    rw [show (r + r) * ((r + r) * (M - 1) - 1) = 2 * (r * (2 * r * (M - 1) - 1)) by ring,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  have hnat : r * (2 * r - 1) + (M - 1) * (2 * r ^ 2) =
      r * (2 * r * (M - 1) - 1) + 2 * r ^ 2 := by
    rcases r with _ | r
    · simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
      simp only [show k + 2 - 1 = k + 1 by omega]
      have hk1 : 1 ≤ 2 * (r + 1) := by omega
      have hk2 : 1 ≤ 2 * (r + 1) * (k + 1) := by nlinarith
      zify [hk1, hk2]
      ring
  rw [hcast, sub_sub, sub_sub, ← Int.natCast_add, ← Int.natCast_add, h1, h2, h3, hnat]

private lemma delta_revSubsetEquiv {L M : ℕ} (hL : Even L)
    (u : Set.powersetCard (Fin (L * (M - 1))) L) :
    ((subsetSum (exteriorPower.revSubsetEquiv (L * (M - 1)) L u) : ℤ) -
        ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) =
      -((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) := by
  have hadd := subsetSum_revSubsetEquiv_add u
  obtain ⟨r, rfl⟩ := hL
  have h3 : (r + r) * ((r + r) * (M - 1) - 1) / 2 = r * (2 * r * (M - 1) - 1) := by
    rw [show (r + r) * ((r + r) * (M - 1) - 1) = 2 * (r * (2 * r * (M - 1) - 1)) by ring,
      Nat.mul_div_right _ (by decide : 0 < 2)]
  have hsum : r * (2 * r * (M - 1) - 1) + r * (2 * r * (M - 1) - 1) =
      (r + r) * ((r + r) * (M - 1) - 1) := by ring
  omega

private lemma integral_sub_pow_mul_zpow_haarProb {h : ℕ} (d : ℤ) (y : Circle) :
    ∫ x : Circle, ((x : ℂ) - (y : ℂ)) ^ (2 * h) * (x : ℂ) ^ (d - (h : ℤ))
        ∂(TauCeti.haarProb Circle) =
      if Int.natAbs d ≤ h then
        ((2 * h).choose (d + (h : ℤ)).toNat : ℂ) * (-(y : ℂ)) ^ (d + (h : ℤ)).toNat
      else 0 := by
  have hpow (x : Circle) :
      ((x : ℂ) - (y : ℂ)) ^ (2 * h) * (x : ℂ) ^ (d - (h : ℤ)) =
        ∑ k ∈ Finset.range (2 * h + 1),
          (((2 * h).choose k : ℂ) * (-(y : ℂ)) ^ (2 * h - k)) *
            (x : ℂ) ^ ((k : ℤ) + d - (h : ℤ)) := by
    rw [sub_eq_add_neg, add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hx : (x : ℂ) ≠ 0 := Circle.coe_ne_zero x
    rw [← zpow_natCast (x : ℂ) k, show (k : ℤ) + d - (h : ℤ) = (k : ℤ) + (d - (h : ℤ)) by ring,
      zpow_add₀ hx]
    ring
  simp_rw [hpow]
  have hint : ∀ k ∈ Finset.range (2 * h + 1),
      Integrable (fun x : Circle ↦ (((2 * h).choose k : ℂ) * (-(y : ℂ)) ^ (2 * h - k)) *
        (x : ℂ) ^ ((k : ℤ) + d - (h : ℤ))) (TauCeti.haarProb Circle) := fun k _ ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul
      (continuous_subtype_val.zpow₀ _ fun z ↦ Or.inl (Circle.coe_ne_zero z))
  rw [MeasureTheory.integral_finsetSum _ hint]
  have hterm : ∀ k ∈ Finset.range (2 * h + 1),
      (∫ x : Circle, (((2 * h).choose k : ℂ) * (-(y : ℂ)) ^ (2 * h - k)) *
          (x : ℂ) ^ ((k : ℤ) + d - (h : ℤ)) ∂(TauCeti.haarProb Circle)) =
        if (k : ℤ) = (h : ℤ) - d then
          ((2 * h).choose k : ℂ) * (-(y : ℂ)) ^ (2 * h - k) else 0 := fun k _ ↦ by
    rw [MeasureTheory.integral_const_mul, Circle.integral_zpow_haarProb]
    have heq : (k : ℤ) + d - (h : ℤ) = 0 ↔ (k : ℤ) = (h : ℤ) - d := by omega
    rw [if_congr heq rfl rfl]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm]
  by_cases hd : Int.natAbs d ≤ h
  · rw [ite_eq_left hd]
    let k₀ : ℕ := ((h : ℤ) - d).toNat
    have hk₀_int : (k₀ : ℤ) = (h : ℤ) - d := Int.toNat_of_nonneg (by omega)
    have hk₀_mem : k₀ ∈ Finset.range (2 * h + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single k₀]
    · have hk₀_eq : (k₀ : ℤ) = (h : ℤ) - d := hk₀_int
      rw [ite_eq_left hk₀_eq]
      have hsub_eq : 2 * h - k₀ = (d + (h : ℤ)).toNat := by omega
      rw [hsub_eq, ← hsub_eq, Nat.choose_symm (by omega : k₀ ≤ 2 * h)]
    · intro k _ hk
      have hne : (k : ℤ) ≠ (h : ℤ) - d := fun hkd ↦ hk (Int.ofNat.inj (hkd.trans hk₀_int.symm))
      exact ite_eq_right hne
    · intro hnot
      exact absurd hk₀_mem hnot
  · rw [ite_eq_right hd]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_lt : k < 2 * h + 1 := Finset.mem_range.mp hk
    have hne : (k : ℤ) ≠ (h : ℤ) - d := by omega
    exact ite_eq_right hne

private lemma circleBetaGauge' :
    IsBetaGauge (fun z : Circle ↦ (z : ℂ)) (fun z : Circle ↦ Complex.I / (z : ℂ)) :=
  circleBetaGauge

private lemma hyperpfaffianVec_circular_one_point_direct {L M : ℕ} (hM : 1 ≤ M) (hL : Even L)
    (hL0 : 0 < L) (y : Circle) :
    hyperpfaffianVec L (M - 1) (∑ u : Set.powersetCard (Fin (L * (M - 1))) L,
      (if Int.natAbs ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) ≤ L ^ 2 / 2 then
        (((L ^ 2).choose (((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) +
          (L ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-(y : ℂ)) ^ (((subsetSum u : ℤ) -
            ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) + (L ^ 2 / 2 : ℕ)).toNat) *
          (subsetVandermonde u : ℂ)) else 0) •
        (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u) =
      (((M - 1).factorial : ℂ)⁻¹) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) *
        (y : ℂ) ^ (L ^ 2 * (M - 1) / 2) := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · have hne : ((L ^ 2 / 2).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [Nat.multinomial, div_self hne]
  have hM2' : 2 ≤ M := hM2
  let c : Circle → ℂ := fun z ↦ Complex.I / (z : ℂ)
  let w : Circle → ℂ := complexEnsembleWeight c M (L ^ 2) (fun _ ↦ 1)
  have hmom : ∀ k ≤ L ^ 2 * (M - 1), Integrable (fun z : Circle ↦ (z : ℂ) ^ k * w z)
      (TauCeti.haarProb Circle) := fun k _ ↦ by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    simp_rw [w, complexEnsembleWeight_apply]
    exact (continuous_subtype_val.pow k).mul
      (((continuous_const.div continuous_subtype_val Circle.coe_ne_zero).pow _).mul
        continuous_const)
  have hR1 := betaCorrelationFn_eq_norm_mul_hyperpfaffian_of_isBetaGauge
    (TauCeti.haarProb Circle) circleBetaGauge' hM hL hL0
    (isCompleteMonicFamily_monomialFamily ℂ (L * (M - 1))) hmom ![y]
  have hLsq : Even (L ^ 2) := by rw [sq]; exact hL.mul_left L
  have hLsq_eq : L ^ 2 = 2 * (L ^ 2 / 2) := (Nat.two_mul_div_two_of_even hLsq).symm
  have hpow_eq : L ^ 2 * (M - 1) / 2 = (M - 1) * (L ^ 2 / 2) := by
    conv_lhs => rw [hLsq_eq, mul_assoc, mul_comm (L ^ 2 / 2) (M - 1),
      Nat.mul_div_right _ (by decide : 0 < 2)]
  have hR1_val : (betaCorrelationFn (TauCeti.haarProb Circle) (fun z : Circle ↦ (z : ℂ)) hM
      (L ^ 2) (fun _ ↦ 1) ![y] : ℂ) = (M : ℂ) := by
    rw [← circularCorrelationFn_def, circularCorrelationFn_one hM hLsq y, Complex.ofReal_natCast]
  have hZ_val : (betaPartitionFn (TauCeti.haarProb Circle) (fun z : Circle ↦ (z : ℂ)) M
      (L ^ 2) (fun _ ↦ 1) : ℂ) =
      ((M.factorial : ℂ)⁻¹) * (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) := by
    rw [← circularPartitionFn_def, circularPartitionFn_eq_multinomial M hLsq]
    simp
  have hgram :
      correlationGramVector (TauCeti.haarProb Circle) (fun z : Circle ↦ (z : ℂ)) L (M - 1)
          (monomialFamily ℂ (L * (M - 1))) w ![y] =
        (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) •
          ∑ u : Set.powersetCard (Fin (L * (M - 1))) L,
            (if Int.natAbs ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) ≤
                L ^ 2 / 2 then
              (((L ^ 2).choose (((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) +
                (L ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-(y : ℂ)) ^ (((subsetSum u : ℤ) -
                  ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) + (L ^ 2 / 2 : ℕ)).toNat) *
                (subsetVandermonde u : ℂ)) else 0) •
              (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u := by
    apply ((Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L).repr.injective
    ext u
    rw [repr_correlationGramVector, map_smul, Finsupp.smul_apply, smul_eq_mul,
      basis_repr_sum_smul]
    have hpt :
        (fun x : Circle ↦ (∏ j : Fin 1, ((x : ℂ) - (![y] j : ℂ)) ^ (L ^ 2)) *
          wronskianEval (fun k ↦ monomialFamily ℂ (L * (M - 1))
            (Set.powersetCard.ofFinEmbEquiv.symm u k)) (x : ℂ) * w x) =
        fun x : Circle ↦ (Complex.I ^ ((M - 1) * (L ^ 2 / 2)) * (subsetVandermonde u : ℂ)) *
          (((x : ℂ) - (y : ℂ)) ^ (2 * (L ^ 2 / 2)) *
            (x : ℂ) ^ (((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) -
              ((L ^ 2 / 2 : ℕ) : ℤ))) := by
      ext x
      have hx : (x : ℂ) ≠ 0 := Circle.coe_ne_zero x
      rw [Fin.prod_univ_one, Matrix.cons_val_zero, wronskianEval_monomialFamily, ← hLsq_eq]
      dsimp only [w]
      rw [complexEnsembleWeight_apply]
      dsimp only [c]
      rw [Complex.ofReal_one, mul_one, div_pow, div_eq_mul_inv,
        ← subsetSum_shift_sub_one_point hL hM2' u, zpow_sub₀ hx, zpow_natCast, zpow_natCast]
      ring
    rw [hpt, MeasureTheory.integral_const_mul, integral_sub_pow_mul_zpow_haarProb, ← hLsq_eq]
    split_ifs <;> ring
  rw [hR1_val, hZ_val, hgram, hyperpfaffianVec_smul] at hR1
  have hvan : ((∏ j : Fin 1, ∏ k ∈ Finset.Ioi j,
      ‖(![y] k : ℂ) - (![y] j : ℂ)‖ ^ (L ^ 2) : ℝ) : ℂ) = 1 := by simp
  rw [hvan, mul_one, Fin.prod_univ_one, Matrix.cons_val_zero, Complex.ofReal_one, mul_one] at hR1
  have hmulI : ((Complex.I / (y : ℂ)) ^ ((M - 1) * (L ^ 2 / 2))) *
      ((Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ (M - 1)) =
      ((y : ℂ) ^ ((M - 1) * (L ^ 2 / 2)))⁻¹ := by
    rw [div_pow]
    have hcombine : Complex.I ^ ((M - 1) * (L ^ 2 / 2)) *
        (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ (M - 1) =
        (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ M := by
      rw [← pow_succ', Nat.sub_add_cancel hM]
    calc
      Complex.I ^ ((M - 1) * (L ^ 2 / 2)) / (y : ℂ) ^ ((M - 1) * (L ^ 2 / 2)) *
          (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ (M - 1)
        = ((y : ℂ) ^ ((M - 1) * (L ^ 2 / 2)))⁻¹ *
            (Complex.I ^ ((M - 1) * (L ^ 2 / 2)) *
              (Complex.I ^ ((M - 1) * (L ^ 2 / 2))) ^ (M - 1)) := by ring
      _ = ((y : ℂ) ^ ((M - 1) * (L ^ 2 / 2)))⁻¹ := by
            rw [hcombine, complex_I_pow_even_mul_even_sq hL, mul_one]
  have hZne : ((M.factorial : ℂ)⁻¹) *
      (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) ≠ 0 := by
    have hz := (circularPartitionFn_pos M hLsq).ne'
    intro heq
    apply hz
    apply Complex.ofReal_injective
    rw [circularPartitionFn_eq_multinomial M hLsq]
    simpa using heq
  have hy_ne : (y : ℂ) ^ ((M - 1) * (L ^ 2 / 2)) ≠ 0 := pow_ne_zero _ (Circle.coe_ne_zero y)
  have hM_fac : (M.factorial : ℂ) = (M : ℂ) * ((M - 1).factorial : ℂ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hM, Nat.factorial_succ, Nat.sub_add_cancel hM]
    push_cast
    rfl
  have hR1' : (M : ℂ) =
      ((M.factorial : ℂ)⁻¹ *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ))⁻¹ *
        ((y : ℂ) ^ ((M - 1) * (L ^ 2 / 2)))⁻¹ *
        hyperpfaffianVec L (M - 1) (∑ u : Set.powersetCard (Fin (L * (M - 1))) L,
          (if Int.natAbs ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) ≤
              L ^ 2 / 2 then
            (((L ^ 2).choose (((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) +
              (L ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-(y : ℂ)) ^ (((subsetSum u : ℤ) -
                ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) + (L ^ 2 / 2 : ℕ)).toNat) *
              (subsetVandermonde u : ℂ)) else 0) •
            (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u) := by
    rw [hR1, show ∀ a b c d : ℂ, a * b * (c * d) = a * (b * c) * d from fun _ _ _ _ ↦ by ring,
      hmulI]
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1ne : ((M - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hmult_eq :
      (y : ℂ) ^ ((M - 1) * (L ^ 2 / 2)) *
        (((M.factorial : ℂ)⁻¹ *
          (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ)) * (M : ℂ)) =
        (((M - 1).factorial : ℂ)⁻¹) *
          (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) *
          (y : ℂ) ^ ((M - 1) * (L ^ 2 / 2)) := by
    rw [hM_fac, mul_inv]
    field_simp [hMne, hM1ne]
  rw [hpow_eq, ← hmult_eq, hR1']
  set Z : ℂ :=
    (M.factorial : ℂ)⁻¹ * (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ)
  set Y : ℂ := (y : ℂ) ^ ((M - 1) * (L ^ 2 / 2))
  rw [← mul_assoc Z, ← mul_assoc Z, mul_inv_cancel₀ hZne, one_mul, ← mul_assoc Y,
    mul_inv_cancel₀ hy_ne, one_mul]

/-- **Proposition 4.9 (unit-circle form, L1207–1213, repaired)**: for `1 ≤ M`, `Even L`, `0 < L`,
and `y : Circle`, using `revSubsetEquiv` to transform `(-y) ^ (δu + L^2 / 2).toNat` into the
repaired paper exponent `(-y) ^ (L^2 / 2 - δu).toNat`. -/
theorem hyperpfaffianVec_circular_one_point_circle {L M : ℕ} (hM : 1 ≤ M) (hL : Even L)
    (hL0 : 0 < L) (y : Circle) :
    hyperpfaffianVec L (M - 1) (∑ u : Set.powersetCard (Fin (L * (M - 1))) L,
      (if Int.natAbs ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) ≤ L ^ 2 / 2 then
        (((L ^ 2).choose (((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) +
          (L ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-(y : ℂ)) ^ (((L ^ 2 / 2 : ℕ) : ℤ) -
            ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ))).toNat *
          (subsetVandermonde u : ℂ)) else 0) •
        (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u) =
      (((M - 1).factorial : ℂ)⁻¹) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) *
        (y : ℂ) ^ (L ^ 2 * (M - 1) / 2) := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · have hne : ((L ^ 2 / 2).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    simp [Nat.multinomial, div_self hne]
  let d : Set.powersetCard (Fin (L * (M - 1))) L → ℤ := fun u ↦
    (subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)
  let c : Set.powersetCard (Fin (L * (M - 1))) L → ℂ := fun u ↦
    if Int.natAbs (d u) ≤ L ^ 2 / 2 then
      (((L ^ 2).choose ((d u + (L ^ 2 / 2 : ℕ)).toNat) : ℂ) *
        (-(y : ℂ)) ^ ((d u + (L ^ 2 / 2 : ℕ)).toNat) * (subsetVandermonde u : ℂ))
    else 0
  have hrev_val : ∀ u : Set.powersetCard (Fin (L * (M - 1))) L,
      c (exteriorPower.revSubsetEquiv (L * (M - 1)) L u) =
        if Int.natAbs (d u) ≤ L ^ 2 / 2 then
          (((L ^ 2).choose ((d u + (L ^ 2 / 2 : ℕ)).toNat) : ℂ) *
            (-(y : ℂ)) ^ (((L ^ 2 / 2 : ℕ) : ℤ) - d u).toNat * (subsetVandermonde u : ℂ))
        else 0 := fun u ↦ by
    simp only [c, d, delta_revSubsetEquiv hL u, Int.natAbs_neg, subsetVandermonde_revSubsetEquiv]
    split_ifs with hd
    · have hd' : Int.natAbs (d u) ≤ L ^ 2 / 2 := hd
      have hadd_sub : (-d u + (L ^ 2 / 2 : ℕ)).toNat = (((L ^ 2 / 2 : ℕ) : ℤ) - d u).toNat := by
        congr 1; ring
      have hsymm : (L ^ 2).choose (((L ^ 2 / 2 : ℕ) : ℤ) - d u).toNat =
          (L ^ 2).choose (d u + (L ^ 2 / 2 : ℕ)).toNat := by
        have hLsq : L ^ 2 = 2 * (L ^ 2 / 2) :=
          (Nat.two_mul_div_two_of_even (by rw [sq]; exact hL.mul_left L)).symm
        have hle : (((L ^ 2 / 2 : ℕ) : ℤ) - d u).toNat ≤ L ^ 2 := by omega
        have hcompl : L ^ 2 - (((L ^ 2 / 2 : ℕ) : ℤ) - d u).toNat =
            (d u + (L ^ 2 / 2 : ℕ)).toNat := by omega
        rw [← Nat.choose_symm hle, hcompl]
      rw [hadd_sub, hsymm]
    · rfl
  have hpf_rev := exteriorPower.hyperpfaffianCoeff_rev (R := ℂ) (m := M - 1) hL c
  have hlhs_eq :
      hyperpfaffianVec L (M - 1) (∑ u : Set.powersetCard (Fin (L * (M - 1))) L,
        (if Int.natAbs (d u) ≤ L ^ 2 / 2 then
          (((L ^ 2).choose ((d u + (L ^ 2 / 2 : ℕ)).toNat) : ℂ) *
            (-(y : ℂ)) ^ (((L ^ 2 / 2 : ℕ) : ℤ) - d u).toNat * (subsetVandermonde u : ℂ))
        else 0) • (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u) =
      exteriorPower.hyperpfaffianCoeff L (M - 1)
        (fun u ↦ c (exteriorPower.revSubsetEquiv (L * (M - 1)) L u)) := by
    rw [hyperpfaffianVec_def, exteriorPower.hyperpfaffian_def]
    congr 1
    funext u
    rw [hrev_val u, basis_repr_sum_smul]
  have hrhs_eq :
      exteriorPower.hyperpfaffianCoeff L (M - 1) c =
        hyperpfaffianVec L (M - 1) (∑ u : Set.powersetCard (Fin (L * (M - 1))) L,
          (c u) • (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u) := by
    rw [hyperpfaffianVec_def, exteriorPower.hyperpfaffian_def]
    congr 1
    funext u
    rw [basis_repr_sum_smul]
  rw [hlhs_eq, hpf_rev, hrhs_eq]
  exact hyperpfaffianVec_circular_one_point_direct hM hL hL0 y

private lemma infinite_range_circle_coe : (Set.range (Subtype.val : Circle → ℂ)).Infinite := by
  have hmono : Set.InjOn (fun θ : ℝ ↦ (Circle.exp θ : ℂ)) (Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ₁ h₁ θ₂ h₂ heq
    have him := congrArg Complex.im heq
    simp only [Circle.coe_exp, Complex.exp_mul_I] at him
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by
      simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using him
    have hsin_inj : Set.InjOn Real.sin (Ioo (0 : ℝ) (Real.pi / 2)) :=
      Real.strictMonoOn_sin.injOn.mono fun x hx ↦
        Set.mem_Icc.mpr ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩
    exact hsin_inj h₁ h₂ hsin
  have himg : ((fun θ : ℝ ↦ (Circle.exp θ : ℂ)) '' Ioo (0 : ℝ) (Real.pi / 2)).Infinite :=
    (Set.Ioo_infinite (by positivity : (0 : ℝ) < Real.pi / 2)).image hmono
  refine himg.mono ?_
  rintro _ ⟨θ, _, rfl⟩
  exact ⟨Circle.exp θ, rfl⟩

/-- **Proposition 4.9 (general complex polynomial lift, L1207–1213, repaired)**: for `1 ≤ M`,
`Even L`, `0 < L`, and **all** `y : ℂ`, the one-point circular hyperpfaffian identity holds on `ℂ`
by polynomial lifting from `Circle`. -/
theorem hyperpfaffianVec_circular_one_point_eval {L M : ℕ} (hM : 1 ≤ M) (hL : Even L)
    (hL0 : 0 < L) (y : ℂ) :
    hyperpfaffianVec L (M - 1) (∑ u : Set.powersetCard (Fin (L * (M - 1))) L,
      (if Int.natAbs ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) ≤ L ^ 2 / 2 then
        (((L ^ 2).choose (((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) +
          (L ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-y) ^ (((L ^ 2 / 2 : ℕ) : ℤ) -
            ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ))).toNat *
          (subsetVandermonde u : ℂ)) else 0) •
        (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u) =
      (((M - 1).factorial : ℂ)⁻¹) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) *
        y ^ (L ^ 2 * (M - 1) / 2) := by
  let d : Set.powersetCard (Fin (L * (M - 1))) L → ℤ := fun u ↦
    (subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)
  let cPoly : Set.powersetCard (Fin (L * (M - 1))) L → ℂ[X] := fun u ↦
    if Int.natAbs (d u) ≤ L ^ 2 / 2 then
      Polynomial.C ((L ^ 2).choose ((d u + (L ^ 2 / 2 : ℕ)).toNat) : ℂ) *
        (-Polynomial.X) ^ (((L ^ 2 / 2 : ℕ) : ℤ) - d u).toNat *
        Polynomial.C (subsetVandermonde u : ℂ)
    else 0
  let pLHS : ℂ[X] := exteriorPower.hyperpfaffianCoeff L (M - 1) cPoly
  let pRHS : ℂ[X] :=
    Polynomial.C ((((M - 1).factorial : ℂ)⁻¹) *
      (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ)) *
      Polynomial.X ^ (L ^ 2 * (M - 1) / 2)
  have heval_LHS (z : ℂ) :
      pLHS.eval z = hyperpfaffianVec L (M - 1) (∑ u : Set.powersetCard (Fin (L * (M - 1))) L,
        (if Int.natAbs (d u) ≤ L ^ 2 / 2 then
          (((L ^ 2).choose ((d u + (L ^ 2 / 2 : ℕ)).toNat) : ℂ) *
            (-z) ^ (((L ^ 2 / 2 : ℕ) : ℤ) - d u).toNat * (subsetVandermonde u : ℂ))
        else 0) • (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u) := by
    change (Polynomial.evalRingHom z) pLHS = _
    rw [show pLHS = exteriorPower.hyperpfaffianCoeff L (M - 1) cPoly from rfl,
      RingHom.map_hyperpfaffianCoeff, hyperpfaffianVec_def, exteriorPower.hyperpfaffian_def]
    congr 1
    funext u
    simp only [Function.comp_apply]
    rw [basis_repr_sum_smul]
    dsimp only [cPoly]
    split_ifs <;> simp
  have heval_RHS (z : ℂ) :
      pRHS.eval z = (((M - 1).factorial : ℂ)⁻¹) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) *
        z ^ (L ^ 2 * (M - 1) / 2) := by
    simp [pRHS]
  have hpoly_eq : pLHS = pRHS := by
    refine Polynomial.eq_of_infinite_eval_eq pLHS pRHS ?_
    refine infinite_range_circle_coe.mono ?_
    rintro _ ⟨w, rfl⟩
    let w' : Circle := w
    change pLHS.eval (w' : ℂ) = pRHS.eval (w' : ℂ)
    rw [heval_LHS, heval_RHS]
    exact hyperpfaffianVec_circular_one_point_circle hM hL hL0 w'
  simpa only [heval_LHS y, heval_RHS y] using congrArg (Polynomial.eval y) hpoly_eq

/-- **Proposition 4.9 (filtered-subset form for all `y : ℂ`, repaired)**. -/
theorem hyperpfaffianVec_circular_one_point_eval_filter {L M : ℕ} (hM : 1 ≤ M) (hL : Even L)
    (hL0 : 0 < L) (y : ℂ) :
    hyperpfaffianVec L (M - 1) (∑ u ∈ Finset.univ.filter
        (fun u : Set.powersetCard (Fin (L * (M - 1))) L ↦
          Int.natAbs ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) ≤ L ^ 2 / 2),
      (((L ^ 2).choose (((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) +
        (L ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-y) ^ (((L ^ 2 / 2 : ℕ) : ℤ) -
          ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ))).toNat *
        (subsetVandermonde u : ℂ)) •
        (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u) =
      (((M - 1).factorial : ℂ)⁻¹) *
        (Nat.multinomial Finset.univ (fun _ : Fin M ↦ L ^ 2 / 2) : ℂ) *
        y ^ (L ^ 2 * (M - 1) / 2) := by
  have hsum :
      (∑ u ∈ Finset.univ.filter
          (fun u : Set.powersetCard (Fin (L * (M - 1))) L ↦
            Int.natAbs ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) ≤ L ^ 2 / 2),
        (((L ^ 2).choose (((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) +
          (L ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-y) ^ (((L ^ 2 / 2 : ℕ) : ℤ) -
            ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ))).toNat *
          (subsetVandermonde u : ℂ)) •
          (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u) =
      ∑ u : Set.powersetCard (Fin (L * (M - 1))) L,
        (if Int.natAbs ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ)) ≤
            L ^ 2 / 2 then
          (((L ^ 2).choose (((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ) +
            (L ^ 2 / 2 : ℕ)).toNat) : ℂ) * (-y) ^ (((L ^ 2 / 2 : ℕ) : ℤ) -
              ((subsetSum u : ℤ) - ((L * (L * (M - 1) - 1) / 2 : ℕ) : ℤ))).toNat *
            (subsetVandermonde u : ℂ)) else 0) •
          (Pi.basisFun ℂ (Fin (L * (M - 1)))).exteriorPower L u := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> simp
  rw [hsum]
  exact hyperpfaffianVec_circular_one_point_eval hM hL hL0 y

/-! ### 7. Proposition 4.10: Self-Wedge Vanishing Hyperpfaffians (`2 ≤ M`) -/

/-- **Proposition 4.10 (shifted exponent form, L1217–1222, repaired)**: for `Even L`, `2 ≤ M`,
any `[CommRing R]`, and any `x : R`, the monomial blade `polyBlade L (monomialFamily R (L * M)) x`
has zero hyperpfaffian. -/
theorem hyperpfaffianVec_monomial_vanishing_shifted {R : Type*} [CommRing R] {L M : ℕ}
    (hL : Even L) (hM : 2 ≤ M) (x : R) :
    hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
      (x ^ (subsetSum t - L * (L - 1) / 2) * (subsetVandermonde t : R)) •
        (Pi.basisFun R (Fin (L * M))).exteriorPower L t) = 0 := by
  have hsum :
      (∑ t : Set.powersetCard (Fin (L * M)) L,
        (x ^ (subsetSum t - L * (L - 1) / 2) * (subsetVandermonde t : R)) •
          (Pi.basisFun R (Fin (L * M))).exteriorPower L t) =
      polyBlade L (monomialFamily R (L * M)) x := by
    rw [polyBlade_monomialFamily]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm (x ^ _)]
  rw [hsum]
  exact hyperpfaffianVec_polyBlade_eq_zero hL hM (monomialFamily R (L * M)) x

/-- **Proposition 4.10 (unshifted exponent form, L1217–1222, repaired)**: for `Even L`, `2 ≤ M`,
any `[CommRing R]`, and any `x : R`, factoring `x ^ (L * (L - 1) / 2)` out of `x ^ subsetSum t`
shows the unshifted monomial-sum hyperpfaffian also vanishes. -/
theorem hyperpfaffianVec_monomial_vanishing {R : Type*} [CommRing R] {L M : ℕ}
    (hL : Even L) (hM : 2 ≤ M) (x : R) :
    hyperpfaffianVec L M (∑ t : Set.powersetCard (Fin (L * M)) L,
      (x ^ subsetSum t * (subsetVandermonde t : R)) •
        (Pi.basisFun R (Fin (L * M))).exteriorPower L t) = 0 := by
  have hvec :
      (∑ t : Set.powersetCard (Fin (L * M)) L,
        (x ^ subsetSum t * (subsetVandermonde t : R)) •
          (Pi.basisFun R (Fin (L * M))).exteriorPower L t) =
      x ^ (L * (L - 1) / 2) • ∑ t : Set.powersetCard (Fin (L * M)) L,
        (x ^ (subsetSum t - L * (L - 1) / 2) * (subsetVandermonde t : R)) •
          (Pi.basisFun R (Fin (L * M))).exteriorPower L t := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_smul]
    congr 1
    have hpow : x ^ subsetSum t = x ^ (L * (L - 1) / 2) * x ^ (subsetSum t - L * (L - 1) / 2) := by
      rw [← pow_add, Nat.add_sub_of_le (choose_two_le_subsetSum t)]
    rw [hpow, mul_assoc]
  rw [hvec, hyperpfaffianVec_smul, hyperpfaffianVec_monomial_vanishing_shifted hL hM x, mul_zero]

end Papers.arxiv_2509_05487

end
