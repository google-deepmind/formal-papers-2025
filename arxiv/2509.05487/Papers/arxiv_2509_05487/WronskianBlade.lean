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

public import PaperLib.LinearAlgebra.Determinant.ConfluentVandermondeExt
public import PaperLib.LinearAlgebra.Determinant.PfaffianPath
public import PaperLib.LinearAlgebra.ExteriorPower.Hyperpfaffian
public import PaperLib.LinearAlgebra.ExteriorPower.HyperpfaffianEquivariance
public import PaperLib.LinearAlgebra.ExteriorPower.HyperpfaffianProjection
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Exterior Algebra, Hyperpfaffians, Confluent Vandermonde Blades, and Wronskians

Formalizes Section 3 (`\label{sec:alg}`, lines 333–568) and Lemma 5.1 (`\label{lemma:wrons}`,
lines 1291–1306) of Christopher D. Sinclair and Jonathan M. Wells, *Hyperpfaffian Correlations
for Beta-Ensembles: Beta an Even Square Integer* (`arXiv:2509.05487v2`).

## Main declarations

* `Papers.«arxiv-2509.05487».subsetSum`, `Papers.«arxiv-2509.05487».subsetVandermonde`,
  `Papers.«arxiv-2509.05487».IsOrderedSetPartition`,
  `Papers.«arxiv-2509.05487».orderedPartitionSign`: subset sum `\Sigma\mathfrak{t}`, exact integer
  Vandermonde quotient `\widetilde{\Delta}\mathfrak{t}` (with characteristic-zero product,
  positivity, and reversal symmetries), and ordered set partitions with shuffle signs.
* `Papers.«arxiv-2509.05487».hodgeStar`, `Papers.«arxiv-2509.05487».vecToDual`,
  `Papers.«arxiv-2509.05487».exteriorDotPairing`,
  `Papers.«arxiv-2509.05487».exteriorDotPairing_map_toLin'`: Hodge star isomorphism on exterior
  powers, dual wedge pairing `[b_1 \wedge \cdots \wedge b_n, a_1 \wedge \cdots \wedge a_n]` agreeing
  with Hodge-star `exteriorPower.wedgePairing` and `exteriorPower.ιMultiDual`, and matrix transpose
  adjointness.
* `Papers.«arxiv-2509.05487».hyperpfaffianVec`, `Papers.«arxiv-2509.05487».matrixBivectorVec`,
  `Papers.«arxiv-2509.05487».matrixBivectorVec_blockDiagSkew2`,
  `Papers.«arxiv-2509.05487».matrixBivectorVec_upperOnesAlt`:
  coordinate hyperpfaffian `\mathrm{PF}(\omega)`, divided-power top-integral characterization,
  odd-degree wedge-power vanishing, symmetric-group and exterior Pfaffian identities, diagonal and
  upper-ones evaluations (bridging `Matrix.blockDiagSkew2` and `Matrix.upperOnesAlt` with
  `Matrix.pfaffian_blockDiagSkew2` and `Matrix.pfaffian_upperOnesAlt`), and matrix action
  equivariance.
* `Papers.«arxiv-2509.05487».polyBlade`, `Papers.«arxiv-2509.05487».wronskianEval`,
  `Papers.«arxiv-2509.05487».monomialFamily`,
  `Papers.«arxiv-2509.05487».topIntegral_prod_polyBlade`,
  `Papers.«arxiv-2509.05487».polyBlade_eq_sum_wronskianEval`,
  `Papers.«arxiv-2509.05487».wronskianEval_monomialFamily`: polynomial Hasse-jet `L`-blade curve
  `\omega(x)`, confluent Vandermonde blade determinant identity, Grassmann Wronskian coordinate
  expansion, and exact monomial Wronskian formula.
* `Papers.«arxiv-2509.05487».wronskianEval_mul_scalar`,
  `Papers.«arxiv-2509.05487».analyticWronskian`, `Papers.«arxiv-2509.05487».analyticWronskian_poly`,
  `Papers.«arxiv-2509.05487».analyticWronskian_mul_scalar`: polynomial and `(L - 1)`-differentiable
  function Wronskian gauge-scaling identities via the lower-triangular Hasse-Leibniz matrix.

## Source correspondence

* `arXiv:2509.05487v2`, Subsection 3.1 (`pfaffianext2_revised.tex`, lines 335–362) and
  Subsection 3.5 (lines 559–563): `subsetSum`, `subsetSum_eq_sum_val`, `choose_two_le_subsetSum`,
  `subsetSum_revSubsetEquiv_add`, `subsetVandermonde`, `subsetVandermonde_cast_eq_prod`,
  `subsetVandermonde_pos`, `subsetVandermonde_revSubsetEquiv`, `IsOrderedSetPartition`,
  `orderedPartitionSign`, `basis_prod_orderedPartition`.
* `arXiv:2509.05487v2`, Subsection 3.2 (`pfaffianext2_revised.tex`, lines 363–424):
  `basis_mul_compl_eq_sign`, `hodgeStar`, `hodgeStar_exteriorPower_compl`,
  `wedgePairing_hodgeStar_basis`, `vecToDual`, `exteriorDotPairing`,
  `exteriorDotPairing_ιMulti_ιMulti`, `exteriorDotPairing_eq_wedgePairing_hodgeStar`,
  `exteriorDotPairing_map_toLin'`, `exteriorDotPairing_ιMulti_map_toLin'`.
* `arXiv:2509.05487v2`, Subsection 3.3 (`pfaffianext2_revised.tex`, lines 426–503,
  `\label{eq:pfaffs}`): `hyperpfaffianVec`, `factorial_mul_hyperpfaffianVec`,
  `factorial_mul_hyperpfaffianVec_sum`, `hyperpfaffianVec_eq_inv_factorial_mul_topIntegral`,
  `hyperpfaffianVec_eq_rat_inv_factorial_mul_topIntegral`, `odd_degree_mul_self_eq_zero`,
  `odd_degree_pow_eq_zero`, `odd_degree_divided_topIntegral_eq_zero`, `matrixBivectorVec`,
  `hyperpfaffianVec_two_matrixBivectorVec`, `two_pow_mul_factorial_mul_pfaffian`,
  `pfaffian_eq_inv_two_pow_factorial_mul_sum`, `matrixBivectorVec_blockDiagSkew2`,
  `matrixBivectorVec_upperOnesAlt` (together with `Matrix.pfaffian_blockDiagSkew2` and
  `Matrix.pfaffian_upperOnesAlt`), `hyperpfaffianVec_diagonal`, `hyperpfaffianVec_upperOnes_two`,
  `topIntegral_ιMulti_mulVec`, `hyperpfaffianVec_map_toLin'`.
* `arXiv:2509.05487v2`, Subsections 3.4–3.5 (`pfaffianext2_revised.tex`, lines 504–568):
  `isCompleteMonicFamily_comp_cast`, `polyBlade`, `wronskianEval`,
  `prod_factorial_mul_wronskianEval`, `repr_polyBlade`, `polyBlade_eq_sum_wronskianEval`,
  `topIntegral_prod_polyBlade`, `topIntegral_prod_polyBlade_eq`, `monomialFamily`,
  `hasseWronskian_monomialFamily`, `wronskianEval_monomialFamily`, `polyBlade_monomialFamily`.
* `arXiv:2509.05487v2`, Subsection 5.1 (`pfaffianext2_revised.tex`, lines 1291–1306,
  `\label{lemma:wrons}`): `wronskianEval_mul_scalar`, `analyticWronskian`,
  `analyticWronskian_poly`, `inv_factorial_mul_iteratedDeriv_mul`, `analyticWronskian_mul_scalar`,
  `analyticWronskian_mul_scalar_of_contDiff`.

## Formalization notes

* `arXiv:2509.05487v2`, Section 3.5, unnumbered Lemma (`pfaffianext2_revised.tex`, lines 559–568):
  for `\mathfrak{t} \in {[N) \choose L}` and `\mathbf{m}(x) = (1, x, \ldots, x^{N-1})`, line 566
  writes `\mathrm{Wr}(\mathbf{m}_{\mathfrak{t}}(x)) = \widetilde{\Delta}\mathfrak{t}`
  `x^{\Sigma\mathfrak{t}}`. Each row `D^\ell (x^{\mathfrak{t}(k)})` reduces the degree by `\ell`, so
  the total exponent of `x` in the `L \times L` determinant is `\Sigma\mathfrak{t} - L(L-1)/2`
  rather than `\Sigma\mathfrak{t}` (at `L = 2`, `\mathfrak{t} = \{0, 1\}`, `x = 2`,
  `\mathrm{Wr}(1, x; 2) = 1`, while `\widetilde{\Delta}\mathfrak{t}\, x^{\Sigma\mathfrak{t}} = 2`).
  Formalized in repaired form as `wronskianEval_monomialFamily` (with counterexample witness
  `monomial_wronskian_exponent_shift_witness`).
-/

public section
noncomputable section
open Polynomial Matrix PaperLib

namespace Papers.arxiv_2509_05487

/-! ### 1. Index Subsets, Subset Sums, and Integer Vandermonde Quotients -/

/-- Sum of indices `\Sigma\mathfrak{t} = \sum_{k < L} \mathfrak{t}(k)` of an `L`-element subset
`t : Set.powersetCard (Fin N) L`. -/
def subsetSum {N L : ℕ} (t : Set.powersetCard (Fin N) L) : ℕ :=
  ∑ k : Fin L, (Set.powersetCard.ofFinEmbEquiv.symm t k : ℕ)

/-- Definitional unfolding of `subsetSum` via the strictly increasing enumeration of `t`. -/
theorem subsetSum_def {N L : ℕ} (t : Set.powersetCard (Fin N) L) :
    subsetSum t = ∑ k : Fin L, (Set.powersetCard.ofFinEmbEquiv.symm t k : ℕ) := by rfl

/-- Finset-sum representation `subsetSum t = ∑ x ∈ t.val, (x : ℕ)`. -/
theorem subsetSum_eq_sum_val {N L : ℕ} (t : Set.powersetCard (Fin N) L) :
    subsetSum t = ∑ x ∈ t.val, (x : ℕ) := by
  rw [subsetSum_def]
  refine Finset.sum_nbij (fun k ↦ Set.powersetCard.ofFinEmbEquiv.symm t k)
    (fun k _ ↦ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨k, rfl⟩)
    (fun _ _ _ _ h ↦ (Set.powersetCard.ofFinEmbEquiv.symm t).injective h)
    (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨k, rfl⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t x).mpr hx
  exact ⟨k, Finset.mem_univ k, rfl⟩

@[simp, grind =]
theorem subsetSum_zero_card {N : ℕ} (t : Set.powersetCard (Fin N) 0) :
    subsetSum t = 0 := by simp [subsetSum_def]

private theorem strictMono_val_ofFinEmb {N L : ℕ} (t : Set.powersetCard (Fin N) L) :
    StrictMono (fun k : Fin L ↦ (Set.powersetCard.ofFinEmbEquiv.symm t k : ℕ)) :=
  fun _ _ h ↦ (Set.powersetCard.ofFinEmbEquiv.symm t).strictMono h

/-- Lower bound `L * (L - 1) / 2 ≤ subsetSum t` for every `L`-element subset `t` of `Fin N`,
achieved by `{0, 1, …, L - 1}` and guarding natural subtraction in monomial Wronskians. -/
theorem choose_two_le_subsetSum {N L : ℕ} (t : Set.powersetCard (Fin N) L) :
    L * (L - 1) / 2 ≤ subsetSum t := by
  exact Polynomial.choose_two_le_sum_of_strictMono (strictMono_val_ofFinEmb t)

/-- Index-reversal identity `subsetSum (revSubsetEquiv N L t) + subsetSum t = L * (N - 1)`. -/
theorem subsetSum_revSubsetEquiv_add {N L : ℕ} (t : Set.powersetCard (Fin N) L) :
    subsetSum (exteriorPower.revSubsetEquiv N L t) + subsetSum t = L * (N - 1) := by
  rw [subsetSum_eq_sum_val, subsetSum_eq_sum_val, exteriorPower.coe_revSubsetEquiv,
    Finset.sum_map, ← Finset.sum_add_distrib]
  have hterm : ∀ x ∈ t.val, ((Fin.revPerm.toEmbedding x : Fin N) : ℕ) + (x : ℕ) = N - 1 := by
    intro x _; have hx : (x : ℕ) < N := x.isLt; change N - (x.val + 1) + x.val = N - 1; omega
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, t.prop, smul_eq_mul]

/-- Exact integer Vandermonde quotient `\widetilde{\Delta}\mathfrak{t}` associated to an `L`-subset
`t : Set.powersetCard (Fin N) L`, defined via `Polynomial.monomialWronskianCoeff`. -/
def subsetVandermonde {N L : ℕ} (t : Set.powersetCard (Fin N) L) : ℤ :=
  Polynomial.monomialWronskianCoeff (fun k : Fin L ↦ (Set.powersetCard.ofFinEmbEquiv.symm t k : ℕ))

/-- Definitional unfolding of `subsetVandermonde`. -/
theorem subsetVandermonde_def {N L : ℕ} (t : Set.powersetCard (Fin N) L) :
    subsetVandermonde t =
      Polynomial.monomialWronskianCoeff
        (fun k : Fin L ↦ (Set.powersetCard.ofFinEmbEquiv.symm t k : ℕ)) := by rfl

@[simp, grind =]
theorem subsetVandermonde_zero_card {N : ℕ} (t : Set.powersetCard (Fin N) 0) :
    subsetVandermonde t = 1 := by
  rw [subsetVandermonde_def, Polynomial.monomialWronskianCoeff_fin_zero]

@[simp, grind =]
theorem subsetVandermonde_one_card {N : ℕ} (t : Set.powersetCard (Fin N) 1) :
    subsetVandermonde t = 1 := by
  rw [subsetVandermonde_def, Polynomial.monomialWronskianCoeff_fin_one]

/-- Over any field `K` of characteristic zero, `subsetVandermonde t` equals the scaled Vandermonde
product `∏_{j < k} (t(k) - t(j)) / (k - j)`. -/
theorem subsetVandermonde_cast_eq_prod {K : Type*} [Field K] [CharZero K] {N L : ℕ}
    (t : Set.powersetCard (Fin N) L) :
    (subsetVandermonde t : K) =
      ∏ j : Fin L, ∏ k ∈ Finset.Ioi j,
        (((Set.powersetCard.ofFinEmbEquiv.symm t k : ℕ) : K) -
          ((Set.powersetCard.ofFinEmbEquiv.symm t j : ℕ) : K)) /
          (((k : ℕ) : K) - ((j : ℕ) : K)) := by
  rw [subsetVandermonde_def, Polynomial.monomialWronskianCoeff_cast_eq_prod]

/-- Strict positivity `0 < subsetVandermonde t` for every `t : Set.powersetCard (Fin N) L`. -/
theorem subsetVandermonde_pos {N L : ℕ} (t : Set.powersetCard (Fin N) L) :
    0 < subsetVandermonde t := by
  exact Polynomial.monomialWronskianCoeff_pos_of_strictMono (strictMono_val_ofFinEmb t)

/-- Nonvanishing of `subsetVandermonde t` in `ℤ`. -/
theorem subsetVandermonde_ne_zero {N L : ℕ} (t : Set.powersetCard (Fin N) L) :
    subsetVandermonde t ≠ 0 := (subsetVandermonde_pos t).ne'

private theorem ofFinEmbEquiv_symm_revSubsetEquiv {N L : ℕ} (t : Set.powersetCard (Fin N) L) :
    Set.powersetCard.ofFinEmbEquiv.symm (exteriorPower.revSubsetEquiv N L t) =
      OrderEmbedding.ofStrictMono
        (fun k : Fin L ↦ Fin.rev (Set.powersetCard.ofFinEmbEquiv.symm t (Fin.rev k)))
        (fun _ _ h ↦ Fin.rev_lt_rev.mpr
          ((Set.powersetCard.ofFinEmbEquiv.symm t).strictMono (Fin.rev_lt_rev.mpr h))) := by
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; symm
  refine Finset.orderEmbOfFin_unique' _ fun k ↦ ?_
  rw [exteriorPower.coe_revSubsetEquiv, Finset.mem_map]
  exact ⟨Set.powersetCard.ofFinEmbEquiv.symm t (Fin.rev k),
    (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨Fin.rev k, rfl⟩, rfl⟩

/-- Index-reversal invariance `subsetVandermonde (revSubsetEquiv N L t) = subsetVandermonde t`. -/
@[simp, grind =]
theorem subsetVandermonde_revSubsetEquiv {N L : ℕ} (t : Set.powersetCard (Fin N) L) :
    subsetVandermonde (exteriorPower.revSubsetEquiv N L t) = subsetVandermonde t := by
  rw [subsetVandermonde_def, subsetVandermonde_def, ofFinEmbEquiv_symm_revSubsetEquiv]
  have hfun : (fun k : Fin L ↦ ((OrderEmbedding.ofStrictMono
          (fun k : Fin L ↦ Fin.rev (Set.powersetCard.ofFinEmbEquiv.symm t (Fin.rev k)))
          (fun _ _ h ↦ Fin.rev_lt_rev.mpr
            ((Set.powersetCard.ofFinEmbEquiv.symm t).strictMono (Fin.rev_lt_rev.mpr h))) k :
            Fin N) : ℕ)) =
      fun k : Fin L ↦ N - 1 - (Set.powersetCard.ofFinEmbEquiv.symm t (Fin.rev k) : ℕ) := by
    funext k
    have hk := (Set.powersetCard.ofFinEmbEquiv.symm t (Fin.rev k)).isLt
    change N - ((Set.powersetCard.ofFinEmbEquiv.symm t (Fin.rev k) : ℕ) + 1) = _; omega
  rw [hfun]
  exact Polynomial.monomialWronskianCoeff_rev_sub fun k ↦
    (Set.powersetCard.ofFinEmbEquiv.symm t k).isLt

/-- An ordered set partition `\vec{\mathfrak{u}} = (\mathfrak{u}_0, \ldots, \mathfrak{u}_{M-1})` of
`Fin N` with prescribed block cardinalities `j : Fin M → ℕ`: pairwise disjoint subsets of sizes
`j m` whose union is `Finset.univ` (`∑ m, j m = N`). -/
def IsOrderedSetPartition {N M : ℕ} (j : Fin M → ℕ)
    (u : (m : Fin M) → Set.powersetCard (Fin N) (j m)) : Prop :=
  Pairwise (fun m₁ m₂ ↦ Disjoint (u m₁).val (u m₂).val) ∧ ∑ m : Fin M, j m = N

@[simp, grind =]
theorem isOrderedSetPartition_iff {N M : ℕ} (j : Fin M → ℕ)
    (u : (m : Fin M) → Set.powersetCard (Fin N) (j m)) :
    IsOrderedSetPartition j u ↔
      Pairwise (fun m₁ m₂ ↦ Disjoint (u m₁).val (u m₂).val) ∧ ∑ m : Fin M, j m = N := by rfl

/-- Shuffle sign `\mathrm{sgn}(\vec{\mathfrak{u}}) ∈ {-1, 1}` of an ordered family of subsets
`u : (m : Fin M) → Set.powersetCard (Fin N) (j m)`, defined via top-degree exterior integration on
`Fin N → ℤ`. -/
def orderedPartitionSign {N M : ℕ} {j : Fin M → ℕ}
    (u : (m : Fin M) → Set.powersetCard (Fin N) (j m)) : ℤ :=
  (Pi.basisFun ℤ (Fin N)).topIntegral
    (List.ofFn fun m : Fin M ↦ (Pi.basisFun ℤ (Fin N)).ExteriorAlgebra (u m).val).prod

/-- Definitional unfolding of `orderedPartitionSign`. -/
theorem orderedPartitionSign_def {N M : ℕ} {j : Fin M → ℕ}
    (u : (m : Fin M) → Set.powersetCard (Fin N) (j m)) :
    orderedPartitionSign u =
      (Pi.basisFun ℤ (Fin N)).topIntegral
        (List.ofFn fun m : Fin M ↦ (Pi.basisFun ℤ (Fin N)).ExteriorAlgebra (u m).val).prod := by rfl

private def disjointSign {N : ℕ} :
    ∀ {M : ℕ} {j : Fin M → ℕ} (u : (m : Fin M) → Set.powersetCard (Fin N) (j m)),
      Pairwise (fun m₁ m₂ ↦ Disjoint (u m₁).val (u m₂).val) → ℤˣ
  | 0, _, _, _ => 1
  | _ + 1, j, u, hdisj =>
    let u' : (m : Fin _) → Set.powersetCard (Fin N) (j m.succ) := fun m ↦ u m.succ
    let U' : Finset (Fin N) := Finset.univ.biUnion fun m ↦ (u' m).val
    let t' : Set.powersetCard (Fin N) U'.card := ⟨U', rfl⟩
    have h0U' : Disjoint (u 0).val t'.val := by
      change Disjoint (u 0).val U'; rw [Finset.disjoint_biUnion_right]
      exact fun m _ ↦ hdisj (Fin.succ_ne_zero m).symm
    disjointSign u' (fun _ _ hne ↦ hdisj (Fin.succ_injective _ |>.ne hne)) *
      (Set.powersetCard.permOfDisjoint h0U').sign

private theorem basis_list_prod_disjoint {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {N : ℕ} (bS : Module.Basis (Fin N) R V) :
    ∀ {M : ℕ} {j : Fin M → ℕ} (u : (m : Fin M) → Set.powersetCard (Fin N) (j m))
      (hdisj : Pairwise (fun m₁ m₂ ↦ Disjoint (u m₁).val (u m₂).val)),
      (List.ofFn fun m : Fin M ↦ bS.ExteriorAlgebra (u m).val).prod =
        (disjointSign u hdisj : ℤ) •
          bS.ExteriorAlgebra (Finset.univ.biUnion fun m : Fin M ↦ (u m).val)
  | 0, _, _, _ => by
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.biUnion_empty,
      disjointSign, Units.val_one, one_zsmul]
    rw [ExteriorAlgebra.basis_apply_ofCard (n := 0) bS Finset.card_empty]
    simp [ExteriorAlgebra.ιMulti_family]
  | M + 1, j, u, hdisj => by
    let u' : (m : Fin M) → Set.powersetCard (Fin N) (j m.succ) := fun m ↦ u m.succ
    let U' : Finset (Fin N) := Finset.univ.biUnion fun m : Fin M ↦ (u' m).val
    let t' : Set.powersetCard (Fin N) U'.card := ⟨U', rfl⟩
    have h0U' : Disjoint (u 0).val t'.val := by
      change Disjoint (u 0).val U'; rw [Finset.disjoint_biUnion_right]
      exact fun m _ ↦ hdisj (Fin.succ_ne_zero m).symm
    rw [List.ofFn_succ, List.prod_cons,
      basis_list_prod_disjoint bS u' (fun _ _ hne ↦ hdisj (Fin.succ_injective _ |>.ne hne)),
      mul_smul_comm, show bS.ExteriorAlgebra U' = bS.ExteriorAlgebra t'.val from rfl,
      ExteriorAlgebra.basis_mul_of_disjoint bS (u 0) t' h0U', Units.smul_def, smul_smul,
      ← Units.val_mul]
    change (disjointSign u hdisj : ℤ) • _ = (disjointSign u hdisj : ℤ) • _
    congr 2; ext x
    simp only [Set.powersetCard.coe_disjUnion, Finset.mem_disjUnion, t', U', Finset.mem_biUnion,
      Finset.mem_univ, true_and, u']
    refine ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun ⟨m, hm⟩ ↦ ⟨m.succ, hm⟩), ?_⟩
    rintro ⟨m, hm⟩; cases m using Fin.cases with
    | zero => exact Or.inl hm
    | succ k => exact Or.inr ⟨k, hm⟩

/-- For any ordered set partition `u` of `Fin N`, `orderedPartitionSign u` is `±1` and wedging the
block basis blades `b.ExteriorAlgebra (u m).val` in order yields
`orderedPartitionSign u • b.ExteriorAlgebra Finset.univ`. -/
theorem basis_prod_orderedPartition {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {N M : ℕ} {j : Fin M → ℕ} {u : (m : Fin M) → Set.powersetCard (Fin N) (j m)}
    (hu : IsOrderedSetPartition j u) (b : Module.Basis (Fin N) R V) :
    (orderedPartitionSign u = 1 ∨ orderedPartitionSign u = -1) ∧
      (List.ofFn fun m : Fin M ↦ b.ExteriorAlgebra (u m).val).prod =
        orderedPartitionSign u • b.ExteriorAlgebra Finset.univ := by
  let ε := disjointSign u hu.1
  have hbi : Finset.univ.biUnion (fun m : Fin M ↦ (u m).val) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_biUnion (fun m₁ _ m₂ _ hne ↦ hu.1 hne)]
    have hc : ∀ m : Fin M, ((u m).val).card = j m := fun m ↦ (u m).prop
    simp_rw [hc]; rw [hu.2, Fintype.card_fin]
  have hsign : orderedPartitionSign u = (ε : ℤ) := by
    rw [orderedPartitionSign_def, basis_list_prod_disjoint (Pi.basisFun ℤ (Fin N)) u hu.1, hbi,
      map_zsmul, (Pi.basisFun ℤ (Fin N)).topIntegral_basis_univ, smul_eq_mul, mul_one]
  exact ⟨by rcases Int.units_eq_one_or ε with h | h <;> simp [hsign, h],
    by rw [basis_list_prod_disjoint b u hu.1, hbi, ← hsign]⟩

/-! ### 2. Hodge Star, Dual Wedge Pairing, and Transpose Adjointness -/

private theorem compl_compl_powersetCard {α : Type*} [Fintype α] [DecidableEq α] {n m : ℕ}
    (h₁ : n + m = Fintype.card α) (h₂ : m + n = Fintype.card α) (t : Set.powersetCard α n) :
    Set.powersetCard.compl h₁ (Set.powersetCard.compl h₂ t) = t :=
  Subtype.ext (by ext x; simp)

/-- Complement wedge sign identity `\mathbf{e}_{\mathfrak{t}} \wedge \mathbf{e}_{\mathfrak{t}'} =`
`\mathrm{sgn}(\mathfrak{t})\,\mathbf{e}_{(N]}`. -/
theorem basis_mul_compl_eq_sign {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {N n m : ℕ} (h : m + n = Fintype.card (Fin N))
    (b : Module.Basis (Fin N) R V) (t : Set.powersetCard (Fin N) n) :
    b.ExteriorAlgebra t.val * b.ExteriorAlgebra (Set.powersetCard.compl h t).val =
      (Set.powersetCard.sign t : ℤ) • b.ExteriorAlgebra Finset.univ := by
  let t' := Set.powersetCard.compl h t
  have hnm : n + m = Fintype.card (Fin N) := by omega
  have hdisj : Disjoint t.val t'.val :=
    (Set.powersetCard.disjoint_iff_eq_compl hnm).mpr (compl_compl_powersetCard hnm h t).symm
  rw [ExteriorAlgebra.basis_mul_of_disjoint b t t' hdisj, Units.smul_def,
    ← Set.powersetCard.sign_eq_permOfDisjoint_sign hnm t t' hdisj]
  congr 2; ext x
  simp only [Set.powersetCard.coe_disjUnion, Finset.mem_disjUnion, Finset.mem_univ, iff_true]
  exact (em (x ∈ t.val)).imp id fun hx ↦ (Set.powersetCard.mem_compl (s := t) (a := x)).mpr hx

/-- Basis-dependent Hodge star linear equivalence `\ast : ⋀[R]^m V ≃ₗ[R] ⋀[R]^n V` (`n + m = N`),
characterized on basis wedges by `\ast \mathbf{e}_{\mathfrak{t}'} = \mathrm{sgn}(\mathfrak{t})`
`\mathbf{e}_{\mathfrak{t}}`. -/
def hodgeStar {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {N n m : ℕ} (b : Module.Basis (Fin N) R V) (h : n + m = Fintype.card (Fin N)) :
    ⋀[R]^m V ≃ₗ[R] ⋀[R]^n V :=
  LinearEquiv.ofLinearMap
    ((b.exteriorPower m).constr R fun s ↦
      Set.powersetCard.sign (Set.powersetCard.compl h s) •
        b.exteriorPower n (Set.powersetCard.compl h s))
    ((b.exteriorPower n).constr R fun t ↦
      Set.powersetCard.sign t •
        b.exteriorPower m (Set.powersetCard.compl (Nat.add_comm n m ▸ h) t))
    (by refine (b.exteriorPower n).ext fun t ↦ ?_
        rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.map_smul_of_tower,
          Module.Basis.constr_basis, compl_compl_powersetCard h _ t, smul_smul, ← sq,
          Int.units_sq, one_smul, LinearMap.id_apply])
    (by refine (b.exteriorPower m).ext fun s ↦ ?_
        rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.map_smul_of_tower,
          Module.Basis.constr_basis, compl_compl_powersetCard _ h s, smul_smul, ← sq,
          Int.units_sq, one_smul, LinearMap.id_apply])

/-- Action of `hodgeStar` on basis blades `b.exteriorPower m s`. -/
@[grind =]
theorem hodgeStar_exteriorPower {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {N n m : ℕ} (b : Module.Basis (Fin N) R V) (h : n + m = Fintype.card (Fin N))
    (s : Set.powersetCard (Fin N) m) :
    hodgeStar b h (b.exteriorPower m s) =
      Set.powersetCard.sign (Set.powersetCard.compl h s) •
        b.exteriorPower n (Set.powersetCard.compl h s) := by
  exact Module.Basis.constr_basis (b.exteriorPower m) R _ s

/-- Defining action `\ast \mathbf{e}_{\mathfrak{t}'} = \mathrm{sgn}(\mathfrak{t})`
`\mathbf{e}_{\mathfrak{t}}` of `hodgeStar` on complementary basis blades. -/
@[grind =]
theorem hodgeStar_exteriorPower_compl {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {N n m : ℕ} (b : Module.Basis (Fin N) R V) (h : n + m = Fintype.card (Fin N))
    (t : Set.powersetCard (Fin N) n) :
    hodgeStar b h (b.exteriorPower m (Set.powersetCard.compl (Nat.add_comm n m ▸ h) t)) =
      Set.powersetCard.sign t • b.exteriorPower n t := by
  rw [hodgeStar_exteriorPower, compl_compl_powersetCard h _ t]

/-- Kronecker-delta duality `[\ast \mathbf{e}_{\mathfrak{t}}, \mathbf{e}_{\mathfrak{u}}] =`
`\delta_{\mathfrak{t}, \mathfrak{u}}` via `exteriorPower.wedgePairing` and `hodgeStar`. -/
theorem wedgePairing_hodgeStar_basis {R : Type*} [CommRing R] [Nontrivial R] {N L m : ℕ}
    (h : m + L = Fintype.card (Fin N)) (t u : Set.powersetCard (Fin N) L) :
    let b := Pi.basisFun R (Fin N)
    have hfin : m + L = Module.finrank R (Fin N → R) := by
      rw [Module.finrank_fin_fun]; simpa using h
    exteriorPower.wedgePairing
        (b.reindex (finCongr (Module.finrank_fin_fun R).symm)).exteriorPowerTopEquiv
        hfin (hodgeStar b h (b.exteriorPower L t)) (b.exteriorPower L u) =
      if t = u then 1 else 0 := by
  intro b hfin
  let bTop := b.reindex (finCongr (Module.finrank_fin_fun R).symm)
  let t' : Set.powersetCard (Fin N) m := Set.powersetCard.compl h t
  have htop_val : bTop.exteriorPowerTopEquiv b.topVector = 1 := by
    rw [b.topVector_eq_ιMulti (Module.finrank_fin_fun R),
      show b ∘ finCongr (Module.finrank_fin_fun R) = ⇑bTop by ext i; simp [bTop],
      bTop.exteriorPowerTopEquiv_apply_ιMulti, bTop.det_self]
  rw [hodgeStar_exteriorPower, show Set.powersetCard.compl h t = t' from rfl,
    Units.smul_def, map_zsmul, LinearMap.smul_apply,
    exteriorPower.wedgePairing_exteriorPower_apply bTop.exteriorPowerTopEquiv hfin b t' u,
    htop_val, one_smul, Units.smul_def, smul_smul, ← Units.val_mul]
  have hdisj_iff : Disjoint t'.val u.val ↔ t = u := by
    rw [Set.powersetCard.disjoint_iff_eq_compl h]
    exact ⟨fun heq ↦ by
        have := congrArg (Set.powersetCard.compl (Nat.add_comm m L ▸ h)) heq
        rwa [compl_compl_powersetCard _ h t, compl_compl_powersetCard _ h u] at this,
      fun htu ↦ htu ▸ rfl⟩
  by_cases htu : t = u
  · rw [ite_eq_left (hdisj_iff.mpr htu), ite_eq_left htu, ← sq, Int.units_sq, Units.val_one,
      one_smul]
  · rw [ite_eq_right (mt hdisj_iff.mp htu), ite_eq_right htu, smul_zero]

/-- Standard dot-product embedding `v ↦ (w ↦ v ⬝ᵥ w)` of `Fin N → R` into its algebraic dual. -/
def vecToDual (R : Type*) [CommRing R] (N : ℕ) :
    (Fin N → R) →ₗ[R] Module.Dual R (Fin N → R) where
  toFun v :=
    { toFun := fun w ↦ v ⬝ᵥ w
      map_add' := fun _ _ ↦ dotProduct_add _ _ _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul, smul_eq_mul] }
  map_add' _ _ := LinearMap.ext fun _ ↦ by dsimp; exact add_dotProduct _ _ _
  map_smul' _ _ := LinearMap.ext fun _ ↦ by dsimp; simp [smul_dotProduct, smul_eq_mul]

@[simp, grind =]
theorem vecToDual_apply {R : Type*} [CommRing R] {N : ℕ} (v w : Fin N → R) :
    vecToDual R N v w = v ⬝ᵥ w := by rfl

/-- Canonical bilinear coordinate pairing `[β, α]` on `⋀[R]^n (Fin N → R)` induced by the standard
dot product on `Fin N → R` via `exteriorPower.pairingDual`. -/
def exteriorDotPairing {R : Type*} [CommRing R] {N : ℕ} (n : ℕ) :
    ⋀[R]^n (Fin N → R) →ₗ[R] ⋀[R]^n (Fin N → R) →ₗ[R] R :=
  (exteriorPower.pairingDual R (Fin N → R) n).comp (exteriorPower.map n (vecToDual R N))

/-- Definitional unfolding of `exteriorDotPairing`. -/
theorem exteriorDotPairing_def {R : Type*} [CommRing R] {N : ℕ} (n : ℕ) :
    exteriorDotPairing (R := R) (N := N) n =
      (exteriorPower.pairingDual R (Fin N → R) n).comp
        (exteriorPower.map n (vecToDual R N)) := by rfl

/-- Determinant evaluation `[b_1 \wedge \cdots \wedge b_n, a_1 \wedge \cdots \wedge a_n] =`
`\det [b_j \cdot a_k]_{j, k}` on decomposable `n`-blades. -/
@[simp, grind =]
theorem exteriorDotPairing_ιMulti_ιMulti {R : Type*} [CommRing R] {N n : ℕ}
    (b a : Fin n → Fin N → R) :
    exteriorDotPairing n (exteriorPower.ιMulti R n b) (exteriorPower.ιMulti R n a) =
      (Matrix.of fun j k : Fin n ↦ b j ⬝ᵥ a k).det := by
  rw [exteriorDotPairing_def, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]; rfl

/-- On standard basis `n`-wedges, `exteriorDotPairing n (e_t)` coincides with the coordinate
functional `exteriorPower.ιMultiDual R n (Pi.basisFun R (Fin N)) t`. -/
@[grind =]
theorem exteriorDotPairing_basis_left {R : Type*} [CommRing R] {N n : ℕ}
    (t : Set.powersetCard (Fin N) n) (α : ⋀[R]^n (Fin N → R)) :
    exteriorDotPairing n ((Pi.basisFun R (Fin N)).exteriorPower n t) α =
      exteriorPower.ιMultiDual R n (Pi.basisFun R (Fin N)) t α := by
  let b := Pi.basisFun R (Fin N)
  let L₁ : ⋀[R]^n (Fin N → R) →ₗ[R] R := exteriorDotPairing n (b.exteriorPower n t)
  let L₂ : ⋀[R]^n (Fin N → R) →ₗ[R] R := exteriorPower.ιMultiDual R n b t
  change L₁ α = L₂ α; refine LinearMap.congr_fun ((b.exteriorPower n).ext fun u ↦ ?_) α
  simp only [L₁, L₂, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
  rw [exteriorDotPairing_ιMulti_ιMulti, exteriorPower.ιMultiDual_apply_ιMulti,
    ← Matrix.det_transpose]; congr 1; ext j k
  simp [b, Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- Orthonormality `[e_t, e_u] = \delta_{t, u}` of standard exterior basis elements under
`exteriorDotPairing`. -/
theorem exteriorDotPairing_basis_basis {R : Type*} [CommRing R] {N n : ℕ}
    (t u : Set.powersetCard (Fin N) n) :
    exteriorDotPairing (R := R) n ((Pi.basisFun R (Fin N)).exteriorPower n t)
        ((Pi.basisFun R (Fin N)).exteriorPower n u) = if t = u then 1 else 0 := by
  rw [exteriorDotPairing_basis_left, ← exteriorPower.basis_repr_apply, Module.Basis.repr_self,
    Finsupp.single_apply]; exact if_congr eq_comm rfl rfl

/-- Agreement between `exteriorDotPairing` and Hodge-star `exteriorPower.wedgePairing` on
`⋀[R]^L (Fin N → R)`. -/
theorem exteriorDotPairing_eq_wedgePairing_hodgeStar {R : Type*} [CommRing R] [Nontrivial R]
    {N L m : ℕ} (h : m + L = Fintype.card (Fin N)) (β α : ⋀[R]^L (Fin N → R)) :
    let b := Pi.basisFun R (Fin N)
    have hfin : m + L = Module.finrank R (Fin N → R) := by
      rw [Module.finrank_fin_fun]; simpa using h
    exteriorDotPairing L β α =
      exteriorPower.wedgePairing
        (b.reindex (finCongr (Module.finrank_fin_fun R).symm)).exteriorPowerTopEquiv
        hfin (hodgeStar b h β) α := by
  intro b hfin
  let B₁ : ⋀[R]^L (Fin N → R) →ₗ[R] ⋀[R]^L (Fin N → R) →ₗ[R] R := exteriorDotPairing L
  let B₂ : ⋀[R]^L (Fin N → R) →ₗ[R] ⋀[R]^L (Fin N → R) →ₗ[R] R :=
    (exteriorPower.wedgePairing
      (b.reindex (finCongr (Module.finrank_fin_fun R).symm)).exteriorPowerTopEquiv hfin).comp
      (hodgeStar b h).toLinearMap
  change B₁ β α = B₂ β α
  refine LinearMap.congr_fun (LinearMap.congr_fun ((b.exteriorPower L).ext fun t ↦
    (b.exteriorPower L).ext fun u ↦ ?_) β) α
  change exteriorDotPairing L (b.exteriorPower L t) (b.exteriorPower L u) = _
  rw [exteriorDotPairing_basis_basis]; exact (wedgePairing_hodgeStar_basis h t u).symm

/-- **Matrix transpose adjointness on `⋀[R]^n (Fin N → R)`.** For any `B : Matrix (Fin N) (Fin N) R`
and `β, α : ⋀[R]^n (Fin N → R)`, `[β, B · α] = [Bᵀ · β, α]`. -/
theorem exteriorDotPairing_map_toLin' {R : Type*} [CommRing R] {N n : ℕ}
    (B : Matrix (Fin N) (Fin N) R) (β α : ⋀[R]^n (Fin N → R)) :
    exteriorDotPairing n β (exteriorPower.map n B.toLin' α) =
      exteriorDotPairing n (exteriorPower.map n Bᵀ.toLin' β) α := by
  let b := Pi.basisFun R (Fin N)
  let L₁ : ⋀[R]^n (Fin N → R) →ₗ[R] ⋀[R]^n (Fin N → R) →ₗ[R] R :=
    (exteriorDotPairing n).compl₂ (exteriorPower.map n B.toLin')
  let L₂ : ⋀[R]^n (Fin N → R) →ₗ[R] ⋀[R]^n (Fin N → R) →ₗ[R] R :=
    (exteriorDotPairing n).comp (exteriorPower.map n Bᵀ.toLin')
  change L₁ β α = L₂ β α
  refine LinearMap.congr_fun (LinearMap.congr_fun ((b.exteriorPower n).ext fun t ↦
    (b.exteriorPower n).ext fun u ↦ ?_) β) α
  simp only [L₁, L₂, LinearMap.compl₂_apply, LinearMap.comp_apply, exteriorPower.basis_apply,
    exteriorPower.ιMulti_family, exteriorPower.map_apply_ιMulti, exteriorDotPairing_ιMulti_ιMulti]
  congr 1; ext j k; simp [Matrix.toLin'_apply, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Decomposable-blade form `[b_1 ∧ ⋯ ∧ b_n, B · (a_1 ∧ ⋯ ∧ a_n)] =`
`[Bᵀ · (b_1 ∧ ⋯ ∧ b_n), a_1 ∧ ⋯ ∧ a_n]` of transpose adjointness. -/
theorem exteriorDotPairing_ιMulti_map_toLin' {R : Type*} [CommRing R] {N n : ℕ}
    (B : Matrix (Fin N) (Fin N) R) (b a : Fin n → Fin N → R) :
    exteriorDotPairing n (exteriorPower.ιMulti R n b)
        (exteriorPower.map n B.toLin' (exteriorPower.ιMulti R n a)) =
      exteriorDotPairing n (exteriorPower.map n Bᵀ.toLin' (exteriorPower.ιMulti R n b))
        (exteriorPower.ιMulti R n a) := exteriorDotPairing_map_toLin' B _ _

/-! ### 3. Coordinate Hyperpfaffians, Pfaffian Examples, and Matrix Equivariance -/

/-- Coordinate-space hyperpfaffian `\mathrm{PF}(\omega)` of an `L`-vector
`ω : ⋀[R]^L (Fin (L * M) → R)` with respect to the standard basis `Pi.basisFun R (Fin (L * M))`. -/
def hyperpfaffianVec {R : Type*} [CommRing R] (L M : ℕ) (ω : ⋀[R]^L (Fin (L * M) → R)) : R :=
  exteriorPower.hyperpfaffian L M (Pi.basisFun R (Fin (L * M))) ω

/-- Definitional unfolding of `hyperpfaffianVec`. -/
theorem hyperpfaffianVec_def {R : Type*} [CommRing R] (L M : ℕ) (ω : ⋀[R]^L (Fin (L * M) → R)) :
    hyperpfaffianVec L M ω =
      exteriorPower.hyperpfaffian L M (Pi.basisFun R (Fin (L * M))) ω := by rfl

@[simp, grind =]
theorem hyperpfaffianVec_zero_blocks {R : Type*} [CommRing R] (L : ℕ)
    (ω : ⋀[R]^L (Fin (L * 0) → R)) : hyperpfaffianVec L 0 ω = 1 := by
  exact exteriorPower.hyperpfaffian_zero_blocks L _ ω

@[simp, grind =]
theorem hyperpfaffianVec_zero_succ {R : Type*} [CommRing R] (L M : ℕ) :
    hyperpfaffianVec (R := R) L (M + 1) 0 = 0 := by
  exact exteriorPower.hyperpfaffian_zero_succ L M _

@[simp, grind =]
theorem hyperpfaffianVec_smul {R : Type*} [CommRing R] (L M : ℕ) (c : R)
    (ω : ⋀[R]^L (Fin (L * M) → R)) :
    hyperpfaffianVec L M (c • ω) = c ^ M * hyperpfaffianVec L M ω := by
  exact exteriorPower.hyperpfaffian_smul L M _ c ω

/-- Characteristic-free divided-power top-integral identity
`M! * hyperpfaffianVec L M ω = \ast(\omega^{\wedge M})` for even positive `L`. -/
theorem factorial_mul_hyperpfaffianVec {R : Type*} [CommRing R] {L M : ℕ}
    (hL : Even L) (hL0 : 0 < L) (ω : ⋀[R]^L (Fin (L * M) → R)) :
    (M.factorial : R) * hyperpfaffianVec L M ω =
      (Pi.basisFun R (Fin (L * M))).topIntegral
        ((ω : ExteriorAlgebra R (Fin (L * M) → R)) ^ M) := by
  exact exteriorPower.factorial_mul_hyperpfaffian hL hL0 _ ω

/-- Multilinear sum expansion of `M! * hyperpfaffianVec L M (∑ i ∈ S, ω i)` for even positive `L`.
-/
theorem factorial_mul_hyperpfaffianVec_sum {R ι : Type*} [CommRing R] {L M : ℕ}
    (hL : Even L) (hL0 : 0 < L) (S : Finset ι) (ω : ι → ⋀[R]^L (Fin (L * M) → R)) :
    (M.factorial : R) * hyperpfaffianVec L M (∑ i ∈ S, ω i) =
      ∑ f : Fin M → S, (Pi.basisFun R (Fin (L * M))).topIntegral
        (List.ofFn fun m : Fin M ↦ (ω (f m) : ExteriorAlgebra R (Fin (L * M) → R))).prod := by
  exact exteriorPower.factorial_mul_hyperpfaffian_sum hL hL0 _ S ω

/-- Divided-power top-integral formula `\mathrm{PF}(\omega) = \ast(\omega^{\wedge M} / M!)` over
any field `K` of characteristic zero for even positive `L`. -/
theorem hyperpfaffianVec_eq_inv_factorial_mul_topIntegral {K : Type*} [Field K] [CharZero K]
    {L M : ℕ} (hL : Even L) (hL0 : 0 < L) (ω : ⋀[K]^L (Fin (L * M) → K)) :
    hyperpfaffianVec L M ω =
      (M.factorial : K)⁻¹ *
        (Pi.basisFun K (Fin (L * M))).topIntegral
          ((ω : ExteriorAlgebra K (Fin (L * M) → K)) ^ M) := by
  exact exteriorPower.hyperpfaffian_eq_inv_factorial_mul_topIntegral hL hL0 _ ω

/-- Divided-power top-integral formula `\mathrm{PF}(\omega) = \ast(\omega^{\wedge M} / M!)` over
any commutative `ℚ`-algebra `R` for even positive `L`. -/
theorem hyperpfaffianVec_eq_rat_inv_factorial_mul_topIntegral {R : Type*} [CommRing R]
    [Algebra ℚ R] {L M : ℕ} (hL : Even L) (hL0 : 0 < L) (ω : ⋀[R]^L (Fin (L * M) → R)) :
    hyperpfaffianVec L M ω =
      (M.factorial : ℚ)⁻¹ •
        (Pi.basisFun R (Fin (L * M))).topIntegral
          ((ω : ExteriorAlgebra R (Fin (L * M) → R)) ^ M) := by
  exact exteriorPower.hyperpfaffian_eq_rat_inv_factorial_mul_topIntegral hL hL0 _ ω

/-- Every odd-degree exterior element `ω : ⋀[R]^L V` satisfies `ω ∧ ω = 0` in
`ExteriorAlgebra R V` over any commutative ring `R`. -/
theorem odd_degree_mul_self_eq_zero {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {L : ℕ} (hL : Odd L) (ω : ⋀[R]^L V) :
    (ω : ExteriorAlgebra R V) * (ω : ExteriorAlgebra R V) = 0 := by
  have hL0 : 0 < L := by obtain ⟨k, rfl⟩ := hL; omega
  have hanticomm : ∀ u v : Fin L → V,
      ExteriorAlgebra.ιMulti R L u * ExteriorAlgebra.ιMulti R L v +
        ExteriorAlgebra.ιMulti R L v * ExteriorAlgebra.ιMulti R L u = 0 := fun u v ↦ by
    rw [TauCeti.ExteriorAlgebra.ιMulti_mul_ιMulti_eq_neg_one_pow_smul, (hL.mul hL).neg_one_pow,
      neg_one_smul, neg_add_cancel]
  have hspan : ∀ z : ⋀[R]^L V, z ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R L)) :=
    fun z ↦ by rw [exteriorPower.ιMulti_span]; trivial
  have hanti_mem : ∀ x y : ⋀[R]^L V,
      (x : ExteriorAlgebra R V) * (y : ExteriorAlgebra R V) +
        (y : ExteriorAlgebra R V) * (x : ExteriorAlgebra R V) = 0 := fun x y ↦ by
    induction hspan x using Submodule.span_induction with
    | mem _ hmem =>
      obtain ⟨u, rfl⟩ := hmem
      induction hspan y using Submodule.span_induction with
      | mem _ hmemy =>
        obtain ⟨v, rfl⟩ := hmemy
        simpa [exteriorPower.ιMulti_apply_coe] using hanticomm u v
      | zero => simp
      | add y₁ y₂ _ _ ihy₁ ihy₂ =>
        have hr : (exteriorPower.ιMulti R L u : ExteriorAlgebra R V) * (y₁ + y₂) +
            (y₁ + y₂) * (exteriorPower.ιMulti R L u : ExteriorAlgebra R V) =
            ((exteriorPower.ιMulti R L u : ExteriorAlgebra R V) * y₁ +
              y₁ * (exteriorPower.ιMulti R L u : ExteriorAlgebra R V)) +
            ((exteriorPower.ιMulti R L u : ExteriorAlgebra R V) * y₂ +
              y₂ * (exteriorPower.ιMulti R L u : ExteriorAlgebra R V)) := by noncomm_ring
        rw [Submodule.coe_add, hr, ihy₁, ihy₂, add_zero]
      | smul r _ _ ihy =>
        simp only [SetLike.val_smul, mul_smul_comm, smul_mul_assoc, ← smul_add, ihy, smul_zero]
    | zero => simp
    | add x₁ x₂ _ _ ihx₁ ihx₂ =>
      have hr : ((x₁ : ExteriorAlgebra R V) + x₂) * y + y * ((x₁ : ExteriorAlgebra R V) + x₂) =
          ((x₁ : ExteriorAlgebra R V) * y + y * x₁) +
          ((x₂ : ExteriorAlgebra R V) * y + y * x₂) := by noncomm_ring
      rw [Submodule.coe_add, hr, ihx₁, ihx₂, add_zero]
    | smul r _ _ ihx =>
      simp only [SetLike.val_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, ihx, smul_zero]
  induction hspan ω using Submodule.span_induction with
  | mem _ hmem =>
    obtain ⟨v, rfl⟩ := hmem
    rw [← exteriorPower.coe_wedge, exteriorPower.wedge_ιMulti]
    have h0 : exteriorPower.ιMulti R (L + L) (Fin.append v v) = 0 :=
      (exteriorPower.ιMulti R (L + L)).map_eq_zero_of_eq (Fin.append v v)
        (i := Fin.castAdd L ⟨0, hL0⟩) (j := Fin.natAdd L ⟨0, hL0⟩)
        (by rw [Fin.append_left, Fin.append_right])
        (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
    rw [h0, ZeroMemClass.coe_zero]
  | zero => simp
  | add x y _ _ ihx ihy =>
    have hr : ((x : ExteriorAlgebra R V) + y) * ((x : ExteriorAlgebra R V) + y) =
        (x : ExteriorAlgebra R V) * x + ((x : ExteriorAlgebra R V) * y + y * x) +
        (y : ExteriorAlgebra R V) * y := by noncomm_ring
    rw [Submodule.coe_add, hr, ihx, hanti_mem x y, ihy, add_zero, add_zero]
  | smul r _ _ ihx => rw [SetLike.val_smul, smul_mul_smul_comm, ihx, smul_zero]

/-- For odd degree `L` and `2 ≤ M`, the `M`-th exterior power `(ω : ExteriorAlgebra R V) ^ M`
vanishes identically. -/
theorem odd_degree_pow_eq_zero {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {L M : ℕ} (hL : Odd L) (hM : 2 ≤ M) (ω : ⋀[R]^L V) :
    (ω : ExteriorAlgebra R V) ^ M = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  rw [pow_add, sq, odd_degree_mul_self_eq_zero hL ω, mul_zero]

/-- **Odd-degree divided-power vanishing.** When `Odd L` and `2 ≤ M`, the divided-power top
integral `\ast(\omega^{\wedge M} / M!)` vanishes over any commutative `ℚ`-algebra `R`. -/
theorem odd_degree_divided_topIntegral_eq_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {L M : ℕ} (hL : Odd L) (hM : 2 ≤ M) (ω : ⋀[R]^L (Fin (L * M) → R)) :
    (M.factorial : ℚ)⁻¹ •
      (Pi.basisFun R (Fin (L * M))).topIntegral
        ((ω : ExteriorAlgebra R (Fin (L * M) → R)) ^ M) = 0 := by
  rw [odd_degree_pow_eq_zero hL hM ω, map_zero, smul_zero]

/-- Coordinate bivector `∑_{m < n} A_{m, n} (e_m ∧ e_n) ∈ ⋀[R]^2 (Fin (2 * M) → R)` associated to a
`2M × 2M` matrix `A`. -/
def matrixBivectorVec {R : Type*} [CommRing R] {M : ℕ}
    (A : Matrix (Fin (2 * M)) (Fin (2 * M)) R) : ⋀[R]^2 (Fin (2 * M) → R) :=
  exteriorPower.bivectorOfMatrix (Pi.basisFun R (Fin (2 * M))) A

/-- Definitional unfolding of `matrixBivectorVec`. -/
theorem matrixBivectorVec_def {R : Type*} [CommRing R] {M : ℕ}
    (A : Matrix (Fin (2 * M)) (Fin (2 * M)) R) :
    matrixBivectorVec A = exteriorPower.bivectorOfMatrix (Pi.basisFun R (Fin (2 * M))) A := by rfl

/-- Agreement `\mathrm{PF}(\alpha) = \mathrm{Pf}(A)` between `hyperpfaffianVec 2 M` on
`matrixBivectorVec A` and `Matrix.pfaffian A`. -/
@[simp, grind =]
theorem hyperpfaffianVec_two_matrixBivectorVec {R : Type*} [CommRing R] {M : ℕ}
    (A : Matrix (Fin (2 * M)) (Fin (2 * M)) R) :
    hyperpfaffianVec 2 M (matrixBivectorVec A) = A.pfaffian := by
  exact exteriorPower.hyperpfaffian_two_bivectorOfMatrix _ A

/-- Characteristic-free symmetric-group Pfaffian expansion
`2^M * M! * A.pfaffian = ∑_{\sigma \in S_{2M}} \mathrm{sgn}(\sigma) \prod_{m < M}`
`A_{\sigma(2m), \sigma(2m+1)}` for every alternating `2M × 2M` matrix `A`. -/
theorem two_pow_mul_factorial_mul_pfaffian {R : Type*} [CommRing R] {M : ℕ}
    {A : Matrix (Fin (2 * M)) (Fin (2 * M)) R} (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) :
    (2 : R) ^ M * (M.factorial : R) * A.pfaffian =
      ∑ σ : Equiv.Perm (Fin (2 * M)),
        (Equiv.Perm.sign σ : ℤ) •
          ∏ m : Fin M, A (σ ⟨2 * m.val, by omega⟩) (σ ⟨2 * m.val + 1, by omega⟩) := by
  classical
  let b := Pi.basisFun R (Fin (2 * M))
  rw [← hyperpfaffianVec_two_matrixBivectorVec A, mul_assoc,
    factorial_mul_hyperpfaffianVec (by decide : Even 2) (by decide : 0 < 2),
    ← smul_eq_mul, ← map_smul, ← smul_pow]
  have h2α : (2 : R) • (matrixBivectorVec A : ExteriorAlgebra R (Fin (2 * M) → R)) =
      ∑ p : Fin (2 * M) × Fin (2 * M),
        A p.1 p.2 • (ExteriorAlgebra.ι R (b p.1) * ExteriorAlgebra.ι R (b p.2)) := by
    rw [matrixBivectorVec_def, exteriorPower.bivectorOfMatrix_eq_sum_Ioi, Submodule.coe_sum,
      Fintype.sum_prod_type]
    have hrow : ∀ i : Fin (2 * M),
        ∑ j : Fin (2 * M), A i j • (ExteriorAlgebra.ι R (b i) * ExteriorAlgebra.ι R (b j)) =
          (∑ j ∈ Finset.Iio i, A i j • (ExteriorAlgebra.ι R (b i) * ExteriorAlgebra.ι R (b j))) +
          (∑ j ∈ Finset.Ioi i, A i j • (ExteriorAlgebra.ι R (b i) * ExteriorAlgebra.ι R (b j))) :=
      fun i ↦ by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
          lt_asymm (Finset.mem_Iio.mp hj₁) (Finset.mem_Ioi.mp hj₂))]; symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, not_or, not_lt] at hj
        rw [le_antisymm hj.2 hj.1, hd i, zero_smul]
    simp_rw [hrow, Finset.sum_add_distrib]
    have hswap : (∑ x : Fin (2 * M), ∑ j ∈ Finset.Iio x,
          A x j • (ExteriorAlgebra.ι R (b x) * ExteriorAlgebra.ι R (b j))) =
        ∑ i : Fin (2 * M), ∑ j ∈ Finset.Ioi i,
          A i j • (ExteriorAlgebra.ι R (b i) * ExteriorAlgebra.ι R (b j)) := by
      rw [Finset.sum_sigma' Finset.univ (fun x : Fin (2 * M) ↦ Finset.Iio x),
        Finset.sum_sigma' Finset.univ (fun i : Fin (2 * M) ↦ Finset.Ioi i)]
      refine Finset.sum_nbij (fun p ↦ ⟨p.2, p.1⟩)
        (fun p hp ↦ Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Ioi.mpr (Finset.mem_Iio.mp (Finset.mem_sigma.mp hp).2)⟩)
        (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl)
        (fun ⟨i, j⟩ hq ↦ ⟨⟨j, i⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_Iio.mpr (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2)⟩, rfl⟩)
        (fun ⟨x, j⟩ _ ↦ ?_)
      have hskew : A x j = -A j x := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hA j) x
      have hcliff : ExteriorAlgebra.ι R (b x) * ExteriorAlgebra.ι R (b j) =
          -(ExteriorAlgebra.ι R (b j) * ExteriorAlgebra.ι R (b x)) :=
        eq_neg_of_add_eq_zero_left (by
          have hsq := ExteriorAlgebra.ι_sq_zero (R := R) (b j + b x)
          rwa [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero,
            ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq)
      rw [hskew, hcliff, neg_smul, smul_neg, neg_neg]
    rw [hswap, ← two_smul R]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [SetLike.val_smul, exteriorPower.ιMulti_apply_coe]; simp [ExteriorAlgebra.ιMulti_apply, b]
  rw [h2α]
  let pairEquiv : (Fin (2 * M) → Fin (2 * M)) ≃ (Fin M → Fin (2 * M) × Fin (2 * M)) :=
    { toFun := fun f m ↦ (f ⟨2 * m.val, by omega⟩, f ⟨2 * m.val + 1, by omega⟩)
      invFun := fun g k ↦
        if k.val % 2 = 0 then (g ⟨k.val / 2, by omega⟩).1 else (g ⟨k.val / 2, by omega⟩).2
      left_inv := fun f ↦ funext fun k ↦ by
        dsimp only; by_cases hk : k.val % 2 = 0
        · rw [ite_eq_left hk]; exact congrArg f (Fin.ext (by simp only []; omega))
        · rw [ite_eq_right hk]; exact congrArg f (Fin.ext (by simp only []; omega))
      right_inv := fun g ↦ funext fun m ↦ Prod.ext
        (by dsimp only; rw [ite_eq_left (by omega)]
            exact congrArg Prod.fst (congrArg g (Fin.ext (by simp only []; omega))))
        (by dsimp only; rw [ite_eq_right (by omega)]
            exact congrArg Prod.snd (congrArg g (Fin.ext (by simp only []; omega)))) }
  have hexp : ∀ K : ℕ,
      (∑ p : Fin (2 * M) × Fin (2 * M),
        A p.1 p.2 • (ExteriorAlgebra.ι R (b p.1) * ExteriorAlgebra.ι R (b p.2))) ^ K =
      ∑ g : Fin K → Fin (2 * M) × Fin (2 * M), (∏ m : Fin K, A (g m).1 (g m).2) •
        (List.ofFn fun m : Fin K ↦
          ExteriorAlgebra.ι R (b (g m).1) * ExteriorAlgebra.ι R (b (g m).2)).prod := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      rw [pow_succ', ih, Finset.sum_mul]; simp_rw [Finset.mul_sum, smul_mul_smul_comm]
      let eCons : ((Fin (2 * M) × Fin (2 * M)) × (Fin K → Fin (2 * M) × Fin (2 * M))) ≃
          (Fin (K + 1) → Fin (2 * M) × Fin (2 * M)) :=
        { toFun := fun pq ↦ Fin.cons pq.1 pq.2
          invFun := fun g ↦ (g 0, Fin.tail g)
          left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
          right_inv := fun g ↦ Fin.cons_self_tail g }
      rw [← Finset.sum_product', Finset.univ_product_univ, ← Equiv.sum_comp eCons]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [eCons, Fin.prod_univ_succ, List.ofFn_succ]
  have hι_prod : ∀ f : Fin (2 * M) → Fin (2 * M),
      (List.ofFn fun m : Fin M ↦ ExteriorAlgebra.ι R (b (pairEquiv f m).1) *
        ExteriorAlgebra.ι R (b (pairEquiv f m).2)).prod =
      ExteriorAlgebra.ιMulti R (2 * M) (b ∘ f) := fun f ↦ by
    rw [ExteriorAlgebra.ιMulti_apply]
    have hlist : ∀ K : ℕ, ∀ h : Fin (2 * K) → ExteriorAlgebra R (Fin (2 * M) → R),
        (List.ofFn fun m : Fin K ↦ h ⟨2 * m.val, by omega⟩ * h ⟨2 * m.val + 1, by omega⟩).prod =
          (List.ofFn h).prod := by
      intro K; induction K with
      | zero => intro _; simp
      | succ K ih =>
        intro h
        have hshift : (List.ofFn fun i : Fin K ↦
              h ⟨2 * i.succ.val, by omega⟩ * h ⟨2 * i.succ.val + 1, by omega⟩) =
            List.ofFn fun m : Fin K ↦
              h ⟨(⟨2 * m.val, by omega⟩ : Fin (2 * K)).val + 2, by omega⟩ *
                h ⟨(⟨2 * m.val + 1, by omega⟩ : Fin (2 * K)).val + 2, by omega⟩ := rfl
        rw [List.ofFn_succ, List.prod_cons, hshift,
          ih (fun k : Fin (2 * K) ↦ h ⟨k.val + 2, by omega⟩)]
        have h2 : List.ofFn h = h ⟨0, by omega⟩ :: h ⟨1, by omega⟩ ::
            List.ofFn (fun k : Fin (2 * K) ↦ h ⟨k.val + 2, by omega⟩) := by
          apply List.ext_getElem; · simp
          intro n _ _; rcases n with _ | _ | n <;> simp only [List.getElem_cons_zero,
            List.getElem_cons_succ, List.getElem_ofFn]
        rw [h2, List.prod_cons, List.prod_cons, mul_assoc]; congr 2
    exact hlist M (fun k ↦ ExteriorAlgebra.ι R (b (f k)))
  rw [hexp M, map_sum, ← Equiv.sum_comp pairEquiv]
  have hsum_top : (∑ f : Fin (2 * M) → Fin (2 * M),
        b.topIntegral ((∏ m : Fin M, A (pairEquiv f m).1 (pairEquiv f m).2) •
          (List.ofFn fun m : Fin M ↦ ExteriorAlgebra.ι R (b (pairEquiv f m).1) *
            ExteriorAlgebra.ι R (b (pairEquiv f m).2)).prod)) =
      ∑ f : Fin (2 * M) → Fin (2 * M),
        (∏ m : Fin M, A (pairEquiv f m).1 (pairEquiv f m).2) • b.det (b ∘ f) :=
    Finset.sum_congr rfl fun f _ ↦ by rw [hι_prod, map_smul, b.topIntegral_ιMulti]
  rw [hsum_top]
  have hsub : (∑ f : Fin (2 * M) → Fin (2 * M),
        (∏ m : Fin M, A (pairEquiv f m).1 (pairEquiv f m).2) • b.det (b ∘ f)) =
      ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * M) → Fin (2 * M) ↦ Function.Injective f),
        (∏ m : Fin M, A (pairEquiv f m).1 (pairEquiv f m).2) • b.det (b ∘ f) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun f _ hnot ↦ ?_
    have hninj : ¬ Function.Injective f :=
      fun hf ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    unfold Function.Injective at hninj; push Not at hninj; obtain ⟨i, j, hij, hne⟩ := hninj
    rw [b.det.map_eq_zero_of_eq (b ∘ f) (by simp [hij]) hne, smul_zero]
  rw [hsub]; symm
  refine Finset.sum_nbij (fun σ : Equiv.Perm (Fin (2 * M)) ↦ (σ : Fin (2 * M) → Fin (2 * M)))
    (fun σ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.injective⟩)
    (fun _ _ _ _ h ↦ Equiv.ext (congrFun h))
    (fun f hf ↦ ⟨Equiv.ofBijective f
      (Finite.injective_iff_bijective.mp (Finset.mem_filter.mp hf).2), Finset.mem_univ _, rfl⟩)
    (fun σ _ ↦ ?_)
  have hdet : b.det (b ∘ ⇑σ) = (Equiv.Perm.sign σ : R) := by
    rw [Module.Basis.det_apply]
    have hmat : b.toMatrix (b ∘ ⇑σ) =
        (1 : Matrix (Fin (2 * M)) (Fin (2 * M)) R).submatrix σ.symm id := by
      ext i j; simp only [Module.Basis.toMatrix_apply, Function.comp_apply, Module.Basis.repr_self,
        Finsupp.single_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
      exact if_congr ⟨fun h ↦ by rw [← h]; simp, fun h ↦ by rw [← h]; simp⟩ rfl rfl
    rw [hmat, Matrix.det_permute, Matrix.det_one, mul_one, show σ.symm = σ⁻¹ from rfl, map_inv,
      inv_eq_iff_mul_eq_one.mpr (by rw [← sq, Int.units_sq])]
  simp only [pairEquiv, Equiv.coe_fn_mk, hdet, smul_eq_mul, zsmul_eq_mul, mul_comm]

/-- Symmetric-group formula `\mathrm{Pf}(A) = (2^M M!)⁻¹ ∑_{\sigma \in S_{2M}} \mathrm{sgn}(\sigma)`
`\prod_{m < M} A_{\sigma(2m), \sigma(2m+1)}` over any field `K` of characteristic zero. -/
theorem pfaffian_eq_inv_two_pow_factorial_mul_sum {K : Type*} [Field K] [CharZero K] {M : ℕ}
    {A : Matrix (Fin (2 * M)) (Fin (2 * M)) K} (hA : Aᵀ = -A) (hd : ∀ i, A i i = 0) :
    A.pfaffian =
      ((2 : K) ^ M * (M.factorial : K))⁻¹ *
        ∑ σ : Equiv.Perm (Fin (2 * M)),
          (Equiv.Perm.sign σ : K) *
            ∏ m : Fin M, A (σ ⟨2 * m.val, by omega⟩) (σ ⟨2 * m.val + 1, by omega⟩) := by
  have h := two_pow_mul_factorial_mul_pfaffian hA hd; simp_rw [zsmul_eq_mul] at h
  have hne : (2 : K) ^ M * (M.factorial : K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero M two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M))
  rw [← h, inv_mul_cancel_left₀ hne]

/-- Bivector identification for the canonical `2M × 2M` block-diagonal skew-symmetric matrix
`Matrix.blockDiagSkew2 c`, bridging `Matrix.pfaffian_blockDiagSkew2` with
`hyperpfaffianVec_diagonal` (`eq:pfaffs`). -/
theorem matrixBivectorVec_blockDiagSkew2 {R : Type*} [CommRing R] {M : ℕ} (c : Fin M → R) :
    matrixBivectorVec (Matrix.blockDiagSkew2 c) =
      ∑ m : Fin M, c m • exteriorPower.blockBasis 2 M (Pi.basisFun R (Fin (2 * M))) m := by
  apply ((Pi.basisFun R (Fin (2 * M))).exteriorPower 2).repr.injective; ext s
  rw [matrixBivectorVec_def, exteriorPower.repr_bivectorOfMatrix, ← Module.Basis.coord_apply,
    map_sum]
  let i := Set.powersetCard.ofFinEmbEquiv.symm s 0
  let j := Set.powersetCard.ofFinEmbEquiv.symm s 1
  have hij : i.val < j.val :=
    (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide : (0 : Fin 2) < 1)
  have hcoord : ∀ m : Fin M,
      ((Pi.basisFun R (Fin (2 * M))).exteriorPower 2).coord s
          (c m • exteriorPower.blockBasis 2 M (Pi.basisFun R (Fin (2 * M))) m) =
        if exteriorPower.blockSubset 2 M m = s then c m else 0 := fun m ↦ by
    rw [exteriorPower.blockBasis_def, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
      smul_eq_mul, Finsupp.single_apply]; split_ifs <;> simp
  rw [Finset.sum_congr rfl fun m _ ↦ hcoord m]; change Matrix.blockDiagSkew2 c i j = _
  rw [Matrix.blockDiagSkew2_apply]
  by_cases hdiv : i.val / 2 = j.val / 2
  · have hi0 : i.val % 2 = 0 := by omega
    have hj1 : j.val % 2 = 1 := by omega
    let m₀ : Fin M := ⟨i.val / 2, by omega⟩
    have hs_eq : exteriorPower.blockSubset 2 M m₀ = s := Subtype.ext (by
      ext x; change x ∈ exteriorPower.blockSubset 2 M m₀ ↔ x ∈ s
      rw [exteriorPower.mem_blockSubset_iff,
        ← Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]
      refine ⟨fun hx ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
      · have hxi_or_j : x.val = i.val ∨ x.val = j.val := by simp only [m₀] at hx; omega
        exact hxi_or_j.elim (fun hxi ↦ ⟨0, Fin.ext hxi.symm⟩) (fun hxj ↦ ⟨1, Fin.ext hxj.symm⟩)
      · subst hk; fin_cases k
        · change 2 * m₀.val ≤ i.val ∧ i.val < 2 * (m₀.val + 1); simp only [m₀]; omega
        · change 2 * m₀.val ≤ j.val ∧ j.val < 2 * (m₀.val + 1); simp only [m₀]; omega)
    rw [ite_eq_left hdiv, ite_eq_left ⟨hi0, hj1⟩, Finset.sum_eq_single m₀]
    · exact (ite_eq_left hs_eq).symm
    · intro m _ hm
      exact ite_eq_right fun hm_eq ↦ hm
        (exteriorPower.blockSubset_injective (by decide : 0 < 2) M (hm_eq.trans hs_eq.symm))
    · simp
  · rw [ite_eq_right hdiv]; symm
    refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun hm_eq ↦ hdiv ?_
    have hi_mem : i ∈ exteriorPower.blockSubset 2 M m := hm_eq.symm ▸
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s i).mp ⟨0, rfl⟩
    have hj_mem : j ∈ exteriorPower.blockSubset 2 M m := hm_eq.symm ▸
      (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s j).mp ⟨1, rfl⟩
    rw [exteriorPower.mem_blockSubset_iff] at hi_mem hj_mem; omega

/-- Bivector identification for the canonical `2M × 2M` upper-ones alternating matrix
`Matrix.upperOnesAlt R (2 * M)`, bridging `Matrix.pfaffian_upperOnesAlt` with
`hyperpfaffianVec_upperOnes_two` (`eq:pfaffs`). -/
theorem matrixBivectorVec_upperOnesAlt (R : Type*) [CommRing R] (M : ℕ) :
    matrixBivectorVec (Matrix.upperOnesAlt R (2 * M)) =
      ∑ s : Set.powersetCard (Fin (2 * M)) 2,
        (Pi.basisFun R (Fin (2 * M))).exteriorPower 2 s := by
  rw [matrixBivectorVec_def, exteriorPower.bivectorOfMatrix_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hlt := (Set.powersetCard.ofFinEmbEquiv.symm s).strictMono (by decide : (0 : Fin 2) < 1)
  rw [Matrix.upperOnesAlt_apply_of_lt R hlt, one_smul]

/-- **Diagonal `L`-vector hyperpfaffian evaluation.** For `0 < L`, the coordinate hyperpfaffian of
`∑ m, c m • blockBasis L M b m` equals `∏ m, c m`. -/
theorem hyperpfaffianVec_diagonal {R : Type*} [CommRing R] {L M : ℕ} (hL0 : 0 < L)
    (c : Fin M → R) :
    hyperpfaffianVec L M
      (∑ m : Fin M, c m • exteriorPower.blockBasis L M (Pi.basisFun R (Fin (L * M))) m) =
      ∏ m : Fin M, c m := by exact exteriorPower.hyperpfaffian_diagonal hL0 _ c

/-- **Upper-ones bivector hyperpfaffian evaluation.** -/
theorem hyperpfaffianVec_upperOnes_two {R : Type*} [CommRing R] (M : ℕ) :
    hyperpfaffianVec 2 M
      (∑ t : Set.powersetCard (Fin (2 * M)) 2,
        (Pi.basisFun R (Fin (2 * M))).exteriorPower 2 t) = 1 := by
  exact exteriorPower.hyperpfaffian_upperOnes_two _

/-- Volume-form determinant formula `\det(B) = \ast(B e_0 \wedge \cdots \wedge B e_{N-1})`. -/
theorem topIntegral_ιMulti_mulVec {R : Type*} [CommRing R] {N : ℕ} (B : Matrix (Fin N) (Fin N) R) :
    (Pi.basisFun R (Fin N)).topIntegral
      (ExteriorAlgebra.ιMulti R N fun m ↦ B *ᵥ Pi.basisFun R (Fin N) m) = B.det := by
  rw [(Pi.basisFun R (Fin N)).topIntegral_ιMulti, Module.Basis.det_apply]
  congr 1; ext i j; simp [Module.Basis.toMatrix_apply, Pi.basisFun_apply]

/-- **Matrix action equivariance of `hyperpfaffianVec`.** For even degree `L` and any
`B : Matrix (Fin (L * M)) (Fin (L * M)) R`,
`hyperpfaffianVec L M (exteriorPower.map L B.toLin' ω) = B.det * hyperpfaffianVec L M ω`. -/
theorem hyperpfaffianVec_map_toLin' {R : Type*} [CommRing R] {L M : ℕ} (hL : Even L)
    (B : Matrix (Fin (L * M)) (Fin (L * M)) R) (ω : ⋀[R]^L (Fin (L * M) → R)) :
    hyperpfaffianVec L M (exteriorPower.map L B.toLin' ω) = B.det * hyperpfaffianVec L M ω := by
  rw [hyperpfaffianVec_def, hyperpfaffianVec_def, exteriorPower.hyperpfaffian_map hL,
    LinearMap.det_toLin']

/-! ### 4. Confluent Vandermonde Blade Curves and Polynomial Wronskians -/

/-- Reindexing a complete monic polynomial family along `Fin.cast h` preserves
`Polynomial.IsCompleteMonicFamily`. -/
theorem isCompleteMonicFamily_comp_cast {R : Type*} [Semiring R] {N₁ N₂ : ℕ} (h : N₁ = N₂)
    {p : Fin N₂ → R[X]} (hp : Polynomial.IsCompleteMonicFamily p) :
    Polynomial.IsCompleteMonicFamily (p ∘ Fin.cast h) :=
  (Polynomial.isCompleteMonicFamily_iff _).mpr fun n ↦
    (Polynomial.isCompleteMonicFamily_iff _).mp hp (Fin.cast h n)

/-- Polynomial Hasse-jet `L`-blade curve
`\omega(x) = \mathbf{p}(x) \wedge D^1\mathbf{p}(x) \wedge \cdots \wedge D^{L-1}\mathbf{p}(x)` in
`⋀[R]^L (Fin N → R)`. -/
def polyBlade {R : Type*} [CommRing R] {N : ℕ} (L : ℕ) (p : Fin N → R[X]) (x : R) :
    ⋀[R]^L (Fin N → R) :=
  exteriorPower.ιMulti R L (fun ℓ i ↦ (Polynomial.hasseDeriv ℓ.val (p i)).eval x)

/-- Definitional unfolding of `polyBlade`. -/
theorem polyBlade_def {R : Type*} [CommRing R] {N : ℕ} (L : ℕ) (p : Fin N → R[X]) (x : R) :
    polyBlade L p x =
      exteriorPower.ιMulti R L (fun ℓ i ↦ (Polynomial.hasseDeriv ℓ.val (p i)).eval x) := by rfl

/-- Self-wedge vanishing `\omega(x) \wedge \omega(x) = 0` for `1 ≤ L`. -/
theorem polyBlade_mul_self_eq_zero {R : Type*} [CommRing R] {N L : ℕ} (hL : 1 ≤ L)
    (p : Fin N → R[X]) (x : R) :
    (polyBlade L p x : ExteriorAlgebra R (Fin N → R)) *
      (polyBlade L p x : ExteriorAlgebra R (Fin N → R)) = 0 := by
  rw [polyBlade_def, ← exteriorPower.coe_wedge, exteriorPower.wedge_ιMulti]
  have h0 : exteriorPower.ιMulti R (L + L)
      (Fin.append (fun ℓ i ↦ (Polynomial.hasseDeriv ℓ.val (p i)).eval x)
        (fun ℓ i ↦ (Polynomial.hasseDeriv ℓ.val (p i)).eval x)) = 0 :=
    (exteriorPower.ιMulti R (L + L)).map_eq_zero_of_eq _
      (i := Fin.castAdd L ⟨0, hL⟩) (j := Fin.natAdd L ⟨0, hL⟩)
      (by rw [Fin.append_left, Fin.append_right])
      (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
  rw [h0, ZeroMemClass.coe_zero]

/-- Vanishing `hyperpfaffianVec L M (polyBlade L p x) = 0` for even `L` and `2 ≤ M`. -/
theorem hyperpfaffianVec_polyBlade_eq_zero {R : Type*} [CommRing R] {L M : ℕ}
    (hL : Even L) (hM : 2 ≤ M) (p : Fin (L * M) → R[X]) (x : R) :
    hyperpfaffianVec L M (polyBlade L p x) = 0 := by
  rw [hyperpfaffianVec_def, polyBlade_def]
  exact exteriorPower.hyperpfaffian_ιMulti_eq_zero hL hM _ _

/-- Pointwise renormalized (Hasse) polynomial Wronskian
`\mathrm{Wr}(f; x) = \det [D^\ell f_k(x)]_{\ell, k < L}`. -/
def wronskianEval {R : Type*} [CommRing R] {L : ℕ} (f : Fin L → R[X]) (x : R) : R :=
  (Polynomial.hasseWronskian f).eval x

/-- Definitional unfolding of `wronskianEval`. -/
theorem wronskianEval_def {R : Type*} [CommRing R] {L : ℕ} (f : Fin L → R[X]) (x : R) :
    wronskianEval f x = (Polynomial.hasseWronskian f).eval x := by rfl

@[simp, grind =]
theorem wronskianEval_zero {R : Type*} [CommRing R] (f : Fin 0 → R[X]) (x : R) :
    wronskianEval f x = 1 := by
  rw [wronskianEval_def, Polynomial.hasseWronskian_fin_zero, Polynomial.eval_one]

@[simp, grind =]
theorem wronskianEval_one {R : Type*} [CommRing R] (f : Fin 1 → R[X]) (x : R) :
    wronskianEval f x = (f 0).eval x := by rw [wronskianEval_def, Polynomial.hasseWronskian_fin_one]

/-- Explicit `2 × 2` Wronskian formula `wronskianEval f x = f_0(x) f_1'(x) - f_0'(x) f_1(x)`. -/
theorem wronskianEval_two {R : Type*} [CommRing R] (f : Fin 2 → R[X]) (x : R) :
    wronskianEval f x =
      (f 0).eval x * (f 1).derivative.eval x - (f 0).derivative.eval x * (f 1).eval x := by
  rw [wronskianEval_def, Polynomial.hasseWronskian_fin_two, Polynomial.wronskian]; simp

/-- Matrix determinant form `wronskianEval f x = \det [D^\ell f_k(x)]_{\ell, k < L}`. -/
theorem wronskianEval_eq_det {R : Type*} [CommRing R] {L : ℕ} (f : Fin L → R[X]) (x : R) :
    wronskianEval f x =
      (Matrix.of fun ℓ k : Fin L ↦ (Polynomial.hasseDeriv ℓ.val (f k)).eval x).det := by
  rw [wronskianEval_def, Polynomial.hasseWronskian_def, ← Polynomial.coe_evalRingHom,
    RingHom.map_det]; rfl

/-- Comparison between `wronskianEval` and the ordinary derivative Wronskian by the factorial
product `∏ ℓ : Fin L, ℓ!`. -/
theorem prod_factorial_mul_wronskianEval {R : Type*} [CommRing R] {L : ℕ}
    (f : Fin L → R[X]) (x : R) :
    (∏ ℓ : Fin L, (ℓ.val.factorial : R)) * wronskianEval f x =
      (Matrix.of fun ℓ k : Fin L ↦ (Polynomial.derivative^[ℓ.val] (f k)).eval x).det := by
  have h := congrArg (Polynomial.evalRingHom x) (Polynomial.prod_factorial_mul_hasseWronskian f)
  rw [map_mul, map_prod, Derivation.wronskian_def, RingHom.map_det] at h
  have hfac : (∏ ℓ : Fin L, (Polynomial.evalRingHom x) ((ℓ.val.factorial : ℕ) : R[X])) =
      ∏ ℓ : Fin L, (ℓ.val.factorial : R) := Finset.prod_congr rfl fun ℓ _ ↦ by simp
  have hmat : (Polynomial.evalRingHom x).mapMatrix
        (Matrix.of fun i j : Fin L ↦ (⇑(Polynomial.derivative' : Derivation R R[X] R[X]))^[i.val]
          (f j)) =
      Matrix.of fun ℓ k : Fin L ↦ (Polynomial.derivative^[ℓ.val] (f k)).eval x := by ext ℓ k; rfl
  rw [hfac, hmat] at h; exact h

/-- **Grassmann coordinate extraction for `polyBlade`.** The `t`-coordinate of `polyBlade L p x`
in `(Pi.basisFun R (Fin N)).exteriorPower L` equals `wronskianEval (p ∘ t) x`. -/
@[simp, grind =]
theorem repr_polyBlade {R : Type*} [CommRing R] {N L : ℕ} (p : Fin N → R[X]) (x : R)
    (t : Set.powersetCard (Fin N) L) :
    ((Pi.basisFun R (Fin N)).exteriorPower L).repr (polyBlade L p x) t =
      wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm t k)) x := by
  rw [exteriorPower.basis_repr_apply, polyBlade_def, exteriorPower.ιMultiDual_apply_ιMulti,
    wronskianEval_eq_det]; rfl

/-- **Grassmann coordinate expansion of `polyBlade`.** -/
theorem polyBlade_eq_sum_wronskianEval {R : Type*} [CommRing R] {N L : ℕ}
    (p : Fin N → R[X]) (x : R) :
    polyBlade L p x =
      ∑ t : Set.powersetCard (Fin N) L,
        wronskianEval (fun k ↦ p (Set.powersetCard.ofFinEmbEquiv.symm t k)) x •
          (Pi.basisFun R (Fin N)).exteriorPower L t := by
  conv_lhs => rw [← ((Pi.basisFun R (Fin N)).exteriorPower L).sum_repr (polyBlade L p x)]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [repr_polyBlade]

private theorem prod_polyBlade_eq_ιMulti {R : Type*} [CommRing R] {N L : ℕ} (p : Fin N → R[X]) :
    ∀ {M : ℕ} (x : Fin M → R),
      (List.ofFn fun m : Fin M ↦ (polyBlade L p (x m) : ExteriorAlgebra R (Fin N → R))).prod =
        ExteriorAlgebra.ιMulti R (L * M) (fun q i ↦
          let ml := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm L M) q)
          (Polynomial.hasseDeriv ml.2.val (p i)).eval (x ml.1))
  | 0, _ => by simp [ExteriorAlgebra.ιMulti_apply]
  | M + 1, x => by
    rw [List.ofFn_succ, List.prod_cons,
      show (fun i : Fin M ↦ (polyBlade L p (x i.succ) : ExteriorAlgebra R (Fin N → R))) =
        fun m : Fin M ↦ (polyBlade L p (Fin.tail x m) : ExteriorAlgebra R (Fin N → R)) from rfl,
      prod_polyBlade_eq_ιMulti p (Fin.tail x), polyBlade_def, exteriorPower.ιMulti_apply_coe]
    let v₀ : Fin L → Fin N → R := fun ℓ i ↦ (Polynomial.hasseDeriv ℓ.val (p i)).eval (x 0)
    let wTail : Fin (L * M) → Fin N → R := fun q i ↦
      let ml := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm L M) q)
      (Polynomial.hasseDeriv ml.2.val (p i)).eval (Fin.tail x ml.1)
    have happ : ExteriorAlgebra.ιMulti R (L + L * M) (Fin.append v₀ wTail) =
        ExteriorAlgebra.ιMulti R L v₀ * ExteriorAlgebra.ιMulti R (L * M) wTail :=
      TauCeti.ExteriorAlgebra.ιMulti_comp_append
        (LinearMap.id : (Fin N → R) →ₗ[R] (Fin N → R)) v₀ wTail
    change ExteriorAlgebra.ιMulti R L v₀ * ExteriorAlgebra.ιMulti R (L * M) wTail = _
    have hsplit : L * (M + 1) = L + L * M := by ring
    rw [← happ, ← TauCeti.ExteriorAlgebra.ιMulti_comp_cast hsplit.symm]
    congr 1; funext q i; simp only [Function.comp_apply]
    have hval_fp : ∀ (K : ℕ) (m : Fin K) (ℓ : Fin L),
        ((finProdFinEquiv (m, ℓ) : Fin (K * L)) : ℕ) = ℓ.val + L * m.val :=
      fun _ _ _ ↦ by simp [finProdFinEquiv]
    let q' : Fin (L * (M + 1)) := Fin.cast hsplit.symm q
    let ml := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm L (M + 1)) q')
    have hq_val : q.val = ml.2.val + L * ml.1.val := by
      have h1 := congrArg Fin.val
        (finProdFinEquiv.apply_symm_apply (Fin.cast (Nat.mul_comm L (M + 1)) q'))
      rw [hval_fp] at h1; simpa [q', ml] using h1.symm
    by_cases hlt : q.val < L
    · have hcast : q = Fin.castAdd (L * M) ⟨q.val, hlt⟩ := Fin.ext rfl
      have hml1 : ml.1 = 0 := Fin.ext (by
        by_contra hne
        have hpos : 1 ≤ ml.1.val := Nat.pos_of_ne_zero (by simpa using hne)
        have hge : L ≤ L * ml.1.val := by simpa using Nat.mul_le_mul_left L hpos
        omega)
      have hml2 : ml.2 = ⟨q.val, hlt⟩ := Fin.ext (by
        have h0 : ml.1.val = 0 := congrArg Fin.val hml1
        rw [h0, mul_zero, add_zero] at hq_val; exact hq_val.symm)
      conv_lhs => rw [hcast, Fin.append_left]
      change v₀ ⟨q.val, hlt⟩ i = (Polynomial.hasseDeriv ml.2.val (p i)).eval (x ml.1)
      rw [hml1, hml2]
    · let r : Fin (L * M) := ⟨q.val - L, by have := q.isLt; omega⟩
      have hcast : q = Fin.natAdd L r := Fin.ext (by simp [r]; omega)
      let ml_r := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm L M) r)
      have hr_val : r.val = ml_r.2.val + L * ml_r.1.val := by
        have h1 := congrArg Fin.val
          (finProdFinEquiv.apply_symm_apply (Fin.cast (Nat.mul_comm L M) r))
        rw [hval_fp] at h1; simpa [ml_r] using h1.symm
      have hpair : (ml.1, ml.2) = (ml_r.1.succ, ml_r.2) :=
        finProdFinEquiv.injective (Fin.ext (by
          rw [hval_fp, hval_fp, Fin.val_succ, mul_add, mul_one, ← add_assoc, ← hr_val, ← hq_val]
          exact (Nat.sub_add_cancel (not_lt.mp hlt)).symm))
      conv_lhs => rw [hcast, Fin.append_right]
      change (Polynomial.hasseDeriv ml_r.2.val (p i)).eval (x ml_r.1.succ) =
        (Polynomial.hasseDeriv ml.2.val (p i)).eval (x ml.1)
      rw [congrArg Prod.fst hpair, congrArg Prod.snd hpair]

/-- **Confluent Vandermonde Blade Determinant Identity.** For any complete monic family
`p : Fin (L * M) → R[X]` and any node tuple `x : Fin M → R`,
`\ast(\omega(x_0) \wedge \cdots \wedge \omega(x_{M-1})) = \prod_{j < k} (x_k - x_j)^{L^2}`. -/
theorem topIntegral_prod_polyBlade {R : Type*} [CommRing R] {L M : ℕ}
    {p : Fin (L * M) → R[X]} (hp : Polynomial.IsCompleteMonicFamily p) (x : Fin M → R) :
    (Pi.basisFun R (Fin (L * M))).topIntegral
      (List.ofFn fun m : Fin M ↦
        (polyBlade L p (x m) : ExteriorAlgebra R (Fin (L * M) → R))).prod =
      ∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (x k - x j) ^ (L ^ 2) := by
  rw [prod_polyBlade_eq_ιMulti p x, (Pi.basisFun R (Fin (L * M))).topIntegral_ιMulti,
    Module.Basis.det_apply]
  let e : Fin (M * L) ≃ Fin (L * M) := finCongr (Nat.mul_comm M L)
  rw [← Matrix.det_submatrix_equiv_self e]
  have hmat :
      ((Pi.basisFun R (Fin (L * M))).toMatrix fun q i ↦
        (Polynomial.hasseDeriv
          (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm L M) q)).2.val (p i)).eval
          (x (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm L M) q)).1)).submatrix e e =
      Matrix.hasseConfluentVandermonde (p ∘ Fin.cast (Nat.mul_comm M L)) x := by
    ext n q; simp [Module.Basis.toMatrix_apply, e, Matrix.hasseConfluentVandermonde_apply]
  rw [hmat]; exact Matrix.det_hasseConfluentVandermonde (isCompleteMonicFamily_comp_cast _ hp) x

/-- Independence of `\ast(\omega(x_0) \wedge \cdots \wedge \omega(x_{M-1}))` from the choice of
complete monic polynomial family `p, q : Fin (L * M) → R[X]`. -/
theorem topIntegral_prod_polyBlade_eq {R : Type*} [CommRing R] {L M : ℕ}
    {p q : Fin (L * M) → R[X]} (hp : Polynomial.IsCompleteMonicFamily p)
    (hq : Polynomial.IsCompleteMonicFamily q) (x : Fin M → R) :
    (Pi.basisFun R (Fin (L * M))).topIntegral
      (List.ofFn fun m : Fin M ↦
        (polyBlade L p (x m) : ExteriorAlgebra R (Fin (L * M) → R))).prod =
    (Pi.basisFun R (Fin (L * M))).topIntegral
      (List.ofFn fun m : Fin M ↦
        (polyBlade L q (x m) : ExteriorAlgebra R (Fin (L * M) → R))).prod := by
  rw [topIntegral_prod_polyBlade hp x, topIntegral_prod_polyBlade hq x]

/-- Standard complete monic monomial family `\mathbf{m}(x) = (1, X, \ldots, X^{N-1})`. -/
def monomialFamily (R : Type*) [CommRing R] (N : ℕ) : Fin N → R[X] :=
  fun n ↦ Polynomial.X ^ (n : ℕ)

/-- Definitional unfolding of `monomialFamily`. -/
theorem monomialFamily_def (R : Type*) [CommRing R] (N : ℕ) :
    monomialFamily R N = fun n : Fin N ↦ Polynomial.X ^ (n : ℕ) := by rfl

@[simp, grind =]
theorem monomialFamily_apply (R : Type*) [CommRing R] (N : ℕ) (n : Fin N) :
    monomialFamily R N n = Polynomial.X ^ (n : ℕ) := by rfl

/-- Over any nontrivial commutative ring `R`, `monomialFamily R N` is a complete monic family. -/
theorem isCompleteMonicFamily_monomialFamily (R : Type*) [CommRing R] [Nontrivial R] (N : ℕ) :
    Polynomial.IsCompleteMonicFamily (monomialFamily R N) := by
  exact Polynomial.isCompleteMonicFamily_X_pow N

/-- Exact polynomial Hasse-Wronskian of the `t`-indexed monomial subfamily. -/
theorem hasseWronskian_monomialFamily {R : Type*} [CommRing R] {N L : ℕ}
    (t : Set.powersetCard (Fin N) L) :
    Polynomial.hasseWronskian
      (fun k ↦ monomialFamily R N (Set.powersetCard.ofFinEmbEquiv.symm t k)) =
      Polynomial.C (subsetVandermonde t : R) *
        Polynomial.X ^ (subsetSum t - L * (L - 1) / 2) := by
  simp only [monomialFamily_apply, subsetVandermonde_def, subsetSum_def]
  exact Polynomial.hasseWronskian_monomial _

/-- **Repaired Monomial Wronskian Formula.** For any `t : Set.powersetCard (Fin N) L` and `x : R`,
`\mathrm{Wr}(\mathbf{m}_{\mathfrak{t}}; x) = \widetilde{\Delta}\mathfrak{t} \cdot`
`x^{\Sigma\mathfrak{t} - L(L-1)/2}`. -/
theorem wronskianEval_monomialFamily {R : Type*} [CommRing R] {N L : ℕ}
    (t : Set.powersetCard (Fin N) L) (x : R) :
    wronskianEval (fun k ↦ monomialFamily R N (Set.powersetCard.ofFinEmbEquiv.symm t k)) x =
      (subsetVandermonde t : R) * x ^ (subsetSum t - L * (L - 1) / 2) := by
  rw [wronskianEval_def, hasseWronskian_monomialFamily, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]

/-- Explicit Grassmann coordinate expansion of the monomial blade curve
`polyBlade L (monomialFamily R N) x`. -/
theorem polyBlade_monomialFamily {R : Type*} [CommRing R] {N L : ℕ} (x : R) :
    polyBlade L (monomialFamily R N) x =
      ∑ t : Set.powersetCard (Fin N) L,
        ((subsetVandermonde t : R) * x ^ (subsetSum t - L * (L - 1) / 2)) •
          (Pi.basisFun R (Fin N)).exteriorPower L t := by
  rw [polyBlade_eq_sum_wronskianEval]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [wronskianEval_monomialFamily]

/-! ### 5. Wronskian Gauge Scaling for Polynomials and Differentiable Functions -/

/-- **Polynomial Wronskian gauge-scaling identity.** Multiplying every polynomial in
`f : Fin L → R[X]` by `g : R[X]` scales `wronskianEval` at `x` by `g.eval x ^ L`. -/
theorem wronskianEval_mul_scalar {R : Type*} [CommRing R] {L : ℕ}
    (g : R[X]) (f : Fin L → R[X]) (x : R) :
    wronskianEval (fun k ↦ g * f k) x = g.eval x ^ L * wronskianEval f x := by
  rw [wronskianEval_def, wronskianEval_def, Polynomial.hasseWronskian_mul_scalar,
    Polynomial.eval_mul, Polynomial.eval_pow]

/-- Pointwise renormalized analytic Wronskian
`\mathrm{Wr}(f_0, \ldots, f_{L-1}; x) = \det [(\ell!)⁻¹ f_k^{(\ell)}(x)]_{\ell, k < L}` of an
`L`-tuple of functions `f : Fin L → 𝕜 → 𝕜` over a nontrivially normed field `𝕜`. -/
def analyticWronskian {𝕜 : Type*} [NontriviallyNormedField 𝕜] {L : ℕ}
    (f : Fin L → 𝕜 → 𝕜) (x : 𝕜) : 𝕜 :=
  (Matrix.of fun ℓ k : Fin L ↦ ((ℓ.val.factorial : 𝕜)⁻¹) * iteratedDeriv ℓ.val (f k) x).det

/-- Definitional unfolding of `analyticWronskian`. -/
theorem analyticWronskian_def {𝕜 : Type*} [NontriviallyNormedField 𝕜] {L : ℕ}
    (f : Fin L → 𝕜 → 𝕜) (x : 𝕜) :
    analyticWronskian f x =
      (Matrix.of fun ℓ k : Fin L ↦
        ((ℓ.val.factorial : 𝕜)⁻¹) * iteratedDeriv ℓ.val (f k) x).det := by rfl

@[simp, grind =]
theorem analyticWronskian_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (f : Fin 0 → 𝕜 → 𝕜) (x : 𝕜) :
    analyticWronskian f x = 1 := by rw [analyticWronskian_def, Matrix.det_fin_zero]

@[simp, grind =]
theorem analyticWronskian_one {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (f : Fin 1 → 𝕜 → 𝕜) (x : 𝕜) :
    analyticWronskian f x = f 0 x := by rw [analyticWronskian_def, Matrix.det_fin_one]; simp

/-- **Compatibility between `analyticWronskian` and `wronskianEval` on polynomials.** -/
theorem analyticWronskian_poly {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {L : ℕ}
    (f : Fin L → 𝕜[X]) (x : 𝕜) :
    analyticWronskian (fun k y ↦ (f k).eval y) x = wronskianEval f x := by
  rw [analyticWronskian_def, wronskianEval_eq_det]; congr 1; ext ℓ k
  rw [Matrix.of_apply, Matrix.of_apply, Polynomial.iteratedDeriv_eq_factorial_mul_eval_hasseDeriv,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ.val))]

/-- Pointwise normalized Leibniz product rule
`(\ell!)⁻¹ (g \cdot f)^{(\ell)}(x) = ∑_{j = 0}^\ell ((\ell - j)!)⁻¹ g^{(\ell - j)}(x) \cdot`
`(j!)⁻¹ f^{(j)}(x)` under `ContDiffAt 𝕜 ℓ` at `x`. -/
theorem inv_factorial_mul_iteratedDeriv_mul {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {ℓ : ℕ} {g f : 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 (ℓ : ℕ) g x) (hf : ContDiffAt 𝕜 (ℓ : ℕ) f x) :
    ((ℓ.factorial : 𝕜)⁻¹) * iteratedDeriv ℓ (fun y ↦ g y * f y) x =
      ∑ j ∈ Finset.range (ℓ + 1),
        ((((ℓ - j).factorial : 𝕜)⁻¹) * iteratedDeriv (ℓ - j) g x) *
          (((j.factorial : 𝕜)⁻¹) * iteratedDeriv j f x) := by
  have hmul_eq : (fun y ↦ g y * f y) = f * g := funext fun y ↦ mul_comm (g y) (f y)
  rw [hmul_eq, iteratedDeriv_mul hf hg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hchoose : (ℓ.choose j : 𝕜) * (j.factorial : 𝕜) * ((ℓ - j).factorial : 𝕜) =
      (ℓ.factorial : 𝕜) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjle
  have hfac_j : (j.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hfac_sub : ((ℓ - j).factorial : 𝕜) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (ℓ - j))
  have hfac_l : (ℓ.factorial : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hinv : ((ℓ.factorial : 𝕜)⁻¹) * (ℓ.choose j : 𝕜) =
      ((j.factorial : 𝕜)⁻¹) * (((ℓ - j).factorial : 𝕜)⁻¹) := by
    apply mul_left_cancel₀ (mul_ne_zero hfac_j hfac_sub)
    have h1 : (j.factorial : 𝕜) * ((ℓ - j).factorial : 𝕜) *
        (((ℓ.factorial : 𝕜)⁻¹) * (ℓ.choose j : 𝕜)) = ((ℓ.factorial : 𝕜)⁻¹) *
          ((ℓ.choose j : 𝕜) * (j.factorial : 𝕜) * ((ℓ - j).factorial : 𝕜)) := by ring
    have h2 : (j.factorial : 𝕜) * ((ℓ - j).factorial : 𝕜) *
        (((j.factorial : 𝕜)⁻¹) * (((ℓ - j).factorial : 𝕜)⁻¹)) =
        ((j.factorial : 𝕜) * (j.factorial : 𝕜)⁻¹) *
          (((ℓ - j).factorial : 𝕜) * ((ℓ - j).factorial : 𝕜)⁻¹) := by ring
    rw [h1, hchoose, inv_mul_cancel₀ hfac_l, h2, mul_inv_cancel₀ hfac_j, mul_inv_cancel₀ hfac_sub,
      mul_one]
  calc ((ℓ.factorial : 𝕜)⁻¹) * ((ℓ.choose j : 𝕜) * iteratedDeriv j f x * iteratedDeriv (ℓ - j) g x)
      = (((ℓ.factorial : 𝕜)⁻¹) * (ℓ.choose j : 𝕜)) *
          iteratedDeriv (ℓ - j) g x * iteratedDeriv j f x := by ring
    _ = ((((ℓ - j).factorial : 𝕜)⁻¹) * iteratedDeriv (ℓ - j) g x) *
          (((j.factorial : 𝕜)⁻¹) * iteratedDeriv j f x) := by rw [hinv]; ring

/-- **Differentiable Wronskian gauge-scaling identity.** Let `g` and `f_0, …, f_{L-1}` satisfy
`ContDiffAt 𝕜 (L - 1 : ℕ)` at `x : 𝕜`. Then
`\mathrm{Wr}(g f_0, \ldots, g f_{L-1}; x) = g(x)^L \, \mathrm{Wr}(f_0, \ldots, f_{L-1}; x)`, proved
by factoring the Wronskian matrix as a lower-triangular normalized Leibniz matrix with diagonal
`g(x)` times the Wronskian matrix of `f`. -/
theorem analyticWronskian_mul_scalar {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {L : ℕ} {g : 𝕜 → 𝕜} {f : Fin L → 𝕜 → 𝕜} {x : 𝕜}
    (hg : ContDiffAt 𝕜 (L - 1 : ℕ) g x)
    (hf : ∀ k : Fin L, ContDiffAt 𝕜 (L - 1 : ℕ) (f k) x) :
    analyticWronskian (fun k y ↦ g y * f k y) x = g x ^ L * analyticWronskian f x := by
  rw [analyticWronskian_def, analyticWronskian_def]
  let T : Matrix (Fin L) (Fin L) 𝕜 := Matrix.of fun ℓ j ↦
    if j ≤ ℓ then (((ℓ.val - j.val).factorial : 𝕜)⁻¹) * iteratedDeriv (ℓ.val - j.val) g x else 0
  let W : Matrix (Fin L) (Fin L) 𝕜 :=
    Matrix.of fun j k ↦ ((j.val.factorial : 𝕜)⁻¹) * iteratedDeriv j.val (f k) x
  have hmul : Matrix.of (fun ℓ k : Fin L ↦
        ((ℓ.val.factorial : 𝕜)⁻¹) * iteratedDeriv ℓ.val (fun y ↦ g y * f k y) x) = T * W := by
    ext ℓ k
    have hle : (ℓ.val : WithTop ℕ∞) ≤ (L - 1 : ℕ) := by
      exact_mod_cast (show ℓ.val ≤ L - 1 by have := ℓ.isLt; omega)
    rw [Matrix.of_apply, inv_factorial_mul_iteratedDeriv_mul (hg.of_le hle) ((hf k).of_le hle),
      Matrix.mul_apply]; symm
    have hrhs : ∑ j : Fin L, T ℓ j * W j k =
        ∑ j ∈ Finset.univ.filter (· ≤ ℓ),
          ((((ℓ.val - j.val).factorial : 𝕜)⁻¹) * iteratedDeriv (ℓ.val - j.val) g x) *
            (((j.val.factorial : 𝕜)⁻¹) * iteratedDeriv j.val (f k) x) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [T, W, Matrix.of_apply]; split_ifs <;> simp
    rw [hrhs]
    refine Finset.sum_nbij (fun j : Fin L ↦ j.val)
      (fun j hj ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun m hm ↦ ⟨⟨m, by have := ℓ.isLt; have := Finset.mem_range.mp hm; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          show m ≤ ℓ.val by have := Finset.mem_range.mp hm; omega⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have htri : T.IsLowerTriangular := fun ℓ j hlt ↦ by
    have hlj : ℓ < j := hlt; simp [T, not_le.mpr hlj]
  have hdetT : T.det = g x ^ L := by rw [Matrix.det_of_isLowerTriangular T htri]; simp [T]
  rw [hmul, Matrix.det_mul, hdetT]

/-- Global `(L - 1)`-differentiable function equality for `analyticWronskian` under scalar
multiplication. -/
theorem analyticWronskian_mul_scalar_of_contDiff {𝕜 : Type*}
    [NontriviallyNormedField 𝕜] [CharZero 𝕜] {L : ℕ} {g : 𝕜 → 𝕜} {f : Fin L → 𝕜 → 𝕜}
    (hg : ContDiff 𝕜 (L - 1 : ℕ) g)
    (hf : ∀ k : Fin L, ContDiff 𝕜 (L - 1 : ℕ) (f k)) :
    analyticWronskian (fun k y ↦ g y * f k y) =
      fun x ↦ g x ^ L * analyticWronskian f x :=
  funext fun x ↦ analyticWronskian_mul_scalar (x := x) hg.contDiffAt (fun k ↦ (hf k).contDiffAt)

/-! ### 6. Concrete Non-Vacuity and Errata Exponent-Shift Witnesses -/

/-- **Non-vacuity witness (`L = 2, M = 2, N = 4`) for `topIntegral_prod_polyBlade` and family
invariance.** Both `monomialFamily ℤ 4` and `![1, X + 1, X ^ 2 - 2 * X, X ^ 3 + 5]` are complete
monic families on `Fin 4`, and at `x = ![1, 3]` their `2`-blade exterior product integrates to
`(3 - 1) ^ 4 = 16 ≠ 0`. -/
theorem topIntegral_prod_polyBlade_two_two_witness :
    let q : Fin (2 * 2) → ℤ[X] :=
      ![1, Polynomial.X + 1, Polynomial.X ^ 2 - 2 * Polynomial.X, Polynomial.X ^ 3 + 5]
    let x : Fin 2 → ℤ := ![1, 3]
    Polynomial.IsCompleteMonicFamily (monomialFamily ℤ (2 * 2)) ∧
      Polynomial.IsCompleteMonicFamily q ∧
      (Pi.basisFun ℤ (Fin (2 * 2))).topIntegral
        (List.ofFn fun m : Fin 2 ↦
          (polyBlade 2 (monomialFamily ℤ (2 * 2)) (x m) : ExteriorAlgebra ℤ _)).prod = 16 ∧
      (Pi.basisFun ℤ (Fin (2 * 2))).topIntegral
        (List.ofFn fun m : Fin 2 ↦
          (polyBlade 2 q (x m) : ExteriorAlgebra ℤ _)).prod = 16 := by
  intro q x
  have hmon : Polynomial.IsCompleteMonicFamily (monomialFamily ℤ (2 * 2)) :=
    isCompleteMonicFamily_monomialFamily ℤ (2 * 2)
  have hdeg2 : (-(Polynomial.C (2 : ℤ) * Polynomial.X ^ 1)).natDegree <
      ((Polynomial.X : ℤ[X]) ^ 2).natDegree := by
    rw [Polynomial.natDegree_neg, Polynomial.natDegree_X_pow]
    exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (2 : ℤ) 1) (by decide)
  have hq : Polynomial.IsCompleteMonicFamily q :=
    (Polynomial.isCompleteMonicFamily_iff _).mpr fun n ↦ by
      fin_cases n
      · exact ⟨Polynomial.monic_one, Polynomial.natDegree_one⟩
      · have hq1 : q 1 = Polynomial.X + Polynomial.C (1 : ℤ) := by simp [q]
        exact ⟨hq1 ▸ Polynomial.monic_X_add_C 1, hq1 ▸ Polynomial.natDegree_X_add_C 1⟩
      · have hq2 : q 2 = (Polynomial.X : ℤ[X]) ^ 2 + -(Polynomial.C 2 * Polynomial.X ^ 1) := by
          simp [q, sub_eq_add_neg]
        exact ⟨hq2 ▸ (Polynomial.monic_X_pow (R := ℤ) 2).add_of_left
          (Polynomial.degree_lt_degree hdeg2),
          hq2 ▸ (Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg2).trans
            (Polynomial.natDegree_X_pow (R := ℤ) 2)⟩
      · have hq3 : q 3 = Polynomial.X ^ 3 + Polynomial.C (5 : ℤ) := by simp [q]
        exact ⟨hq3 ▸ Polynomial.monic_X_pow_add_C 5 (by decide : 3 ≠ 0),
          hq3 ▸ Polynomial.natDegree_X_pow_add_C (n := 3) (r := (5 : ℤ))⟩
  have hval : (∏ j : Fin 2, ∏ k ∈ Finset.Ioi j, (x k - x j) ^ (2 ^ 2)) = 16 := by decide
  exact ⟨hmon, hq, by rw [topIntegral_prod_polyBlade hmon x, hval],
    by rw [topIntegral_prod_polyBlade hq x, hval]⟩

/-- **Monomial Wronskian exponent-shift witness (`L = 2, N = 4`).** For `t = {0, 1}` at `x = 2`,
`wronskianEval` evaluates to `1 = subsetVandermonde t * 2 ^ (subsetSum t - 1)`, strictly
distinguishing `subsetSum t - L * (L - 1) / 2 = 0` from the unshifted exponent `subsetSum t = 1`
(`subsetVandermonde t * 2 ^ subsetSum t = 2 ≠ 1`); for `u = {1, 3}` at `x = 2`, it is `16`. -/
theorem monomial_wronskian_exponent_shift_witness :
    let t : Set.powersetCard (Fin 4) 2 := ⟨{0, 1}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    let u : Set.powersetCard (Fin 4) 2 := ⟨{1, 3}, Set.powersetCard.mem_iff.mpr (by decide)⟩
    wronskianEval (fun k ↦ monomialFamily ℤ 4 (Set.powersetCard.ofFinEmbEquiv.symm t k)) 2 = 1 ∧
      wronskianEval (fun k ↦ monomialFamily ℤ 4 (Set.powersetCard.ofFinEmbEquiv.symm t k)) 2 ≠
        (subsetVandermonde t : ℤ) * (2 : ℤ) ^ subsetSum t ∧
      wronskianEval (fun k ↦ monomialFamily ℤ 4 (Set.powersetCard.ofFinEmbEquiv.symm u k)) 2 =
        16 := by
  intro t u
  have ht_sum : subsetSum t = 1 := by rw [subsetSum_eq_sum_val]; decide
  have hu_sum : subsetSum u = 4 := by rw [subsetSum_eq_sum_val]; decide
  have ht_emb : Set.powersetCard.ofFinEmbEquiv.symm t = OrderEmbedding.ofStrictMono ![0, 1]
      (Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k; decide) := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; symm
    exact Finset.orderEmbOfFin_unique' _ fun k ↦ by fin_cases k <;> decide
  have hu_emb : Set.powersetCard.ofFinEmbEquiv.symm u = OrderEmbedding.ofStrictMono ![1, 3]
      (Fin.strictMono_iff_lt_succ.mpr fun k ↦ by fin_cases k; decide) := by
    rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]; symm
    exact Finset.orderEmbOfFin_unique' _ fun k ↦ by fin_cases k <;> decide
  have ht_vand : subsetVandermonde t = 1 := by
    rw [subsetVandermonde_def, ht_emb, Polynomial.monomialWronskianCoeff_def, Matrix.det_fin_two]
    decide
  have hu_vand : subsetVandermonde u = 2 := by
    rw [subsetVandermonde_def, hu_emb, Polynomial.monomialWronskianCoeff_def, Matrix.det_fin_two]
    decide
  exact ⟨by rw [wronskianEval_monomialFamily, ht_vand, ht_sum]; norm_num,
    by rw [wronskianEval_monomialFamily, ht_vand, ht_sum]; norm_num,
    by rw [wronskianEval_monomialFamily, hu_vand, hu_sum]; norm_num⟩

/-- **Non-polynomial `1`-differentiable Wronskian scaling witness (`L = 2`) over `ℝ`.** Smooth
non-polynomial functions `g = exp` and `f = ![cos, sin]` satisfy scaled Wronskian `= g x ^ 2 ≠ 0`.
-/
theorem analyticWronskian_mul_scalar_real_witness :
    ∃ (g : ℝ → ℝ) (f : Fin 2 → ℝ → ℝ), ContDiff ℝ (2 - 1 : ℕ) g ∧
      (∀ k : Fin 2, ContDiff ℝ (2 - 1 : ℕ) (f k)) ∧ (∀ p : ℝ[X], g ≠ fun y ↦ p.eval y) ∧
      ∀ x : ℝ, analyticWronskian (fun k y ↦ g y * f k y) x = g x ^ 2 ∧ g x ^ 2 ≠ 0 := by
  refine ⟨Real.exp, ![Real.cos, Real.sin], Real.contDiff_exp,
    fun k ↦ by fin_cases k <;> [exact Real.contDiff_cos; exact Real.contDiff_sin], ?_, fun x ↦ ?_⟩
  · intro p hp
    have hpoly : ∀ n : ℕ, iteratedDeriv n (fun y : ℝ ↦ p.eval y) 0 =
        (n.factorial : ℝ) * p.coeff n :=
      fun n ↦ by simpa using Polynomial.iteratedDeriv_eval_zero p n
    have hexp_d : iteratedDeriv (p.natDegree + 1) Real.exp 0 = 1 := by
      rw [iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.exp_zero]
    rw [hp, hpoly (p.natDegree + 1), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      mul_zero] at hexp_d; exact zero_ne_one hexp_d
  · have htrig_wr : analyticWronskian (![Real.cos, Real.sin] : Fin 2 → ℝ → ℝ) x = 1 := by
      rw [analyticWronskian_def, Matrix.det_fin_two]
      simp only [Matrix.of_apply, Fin.val_zero, Fin.val_one, Nat.factorial, Nat.cast_one, inv_one,
        one_mul, iteratedDeriv_zero, iteratedDeriv_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.deriv_cos, Real.deriv_sin]
      linarith [Real.cos_sq_add_sin_sq x]
    have htrig_diff : ∀ k : Fin 2,
        ContDiffAt ℝ (2 - 1 : ℕ) ((![Real.cos, Real.sin] : Fin 2 → ℝ → ℝ) k) x := fun k ↦ by
      fin_cases k <;> [exact Real.contDiff_cos.contDiffAt; exact Real.contDiff_sin.contDiffAt]
    exact ⟨by rw [analyticWronskian_mul_scalar Real.contDiff_exp.contDiffAt htrig_diff, htrig_wr,
      mul_one], pow_ne_zero 2 (Real.exp_ne_zero x)⟩

end Papers.arxiv_2509_05487

end
