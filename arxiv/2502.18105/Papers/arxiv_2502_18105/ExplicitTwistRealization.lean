module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston Nieuviarts, "Emergence of Lorentz
   symmetry from an almost-commutative twisted spectral triple", arXiv:2502.18105 (v3),
   https://arxiv.org/abs/2502.18105. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_18105.PinRealization

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.SimpleRing.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.CentralSimple.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Dimension
import TauCeti.LinearAlgebra.CliffordAlgebra.OrthogonalBasis

/-!
# Explicit Matrix Clifford Equivalence, Twist Operator `K`, and Repaired `K`-`J`-`Γ` Laws

Formalization of the general matrix Clifford equivalence and explicit `K`-`J`-`Γ` structural
relations in Section 3.4 (`L1530–1599`) of Gaston Nieuviarts, *Emergence of Lorentz symmetry from
an almost-commutative twisted spectral triple* (`arXiv:2502.18105v3`), under standard Lean axioms:

1. Universal `ℂ`-algebra homomorphism `cliffordHomOfAnticomm`, commutation law
   `matrixBasisProd_mul_generator`, isomorphism `cliffordEquivMatrixOfAnticomm` identifying
   `Cl(ℝ^{2m}, sig)` with `Matrix N N ℂ` (`|N| = 2^m`), and the `2^(2m)`-element matrix basis
   `matrixBasisProd_basis_of_anticomm`.
2. Repaired explicit twist matrix `explicitTwistMatrix`, its fundamental-twist
   properties (`K² = 1`, `K† = K`, `K γ^a K = sig a • γ^a`, `ρ`-implementation), the repaired
   `K`-`J`-`Γ` sign laws (`repaired_propRelKJG`), and grading-subspace
   exchange (`odd_twist_exchanges_grading_subspaces`, Remark `\label{RQZZ}`).

## Main declarations

* `Papers.arxiv_2502_18105.cliffordHomOfAnticomm`,
  `Papers.arxiv_2502_18105.matrixBasisProd_mul_generator`,
  `Papers.arxiv_2502_18105.cliffordEquivMatrixOfAnticomm`,
  `Papers.arxiv_2502_18105.matrixBasisProd_basis_of_anticomm`
* `Papers.arxiv_2502_18105.explicitTwistMatrix`,
  `Papers.arxiv_2502_18105.explicitTwistMatrix_props`,
  `Papers.arxiv_2502_18105.repaired_propRelKJG`,
  `Papers.arxiv_2502_18105.odd_twist_exchanges_grading_subspaces`

## Source correspondence

* `Emergence_of_Lorentz_symmetry_from_an_almost-commutative_twisted_spectral_triple.tex`
  (`arXiv:2502.18105v3`), §3.4 (`L1530–1599`).

## Formalization Notes

* `\label{ExplicitK}` (`L1536`) and `\label{PropRelKJG}` (`L1560`, `L1566`, `L1574`) of
  `arXiv:2502.18105v3`: for even `n` with `(2 * m - n) % 4 = 2`, the unphased product
  `∏ γ^{(i)}` satisfies `P² = -1` and `P† = -P`; restoring the phase `i` repairs both `K² = 1`
  and `K† = K`, and yields `K J = -J K` (`explicitTwistMatrix`, `repaired_propRelKJG`).
-/

public section

noncomputable section

open Complex Matrix
open scoped InnerProductSpace ComplexStarModule Matrix TensorProduct

namespace Papers.arxiv_2502_18105

/-! ### 1. Matrix Clifford Homomorphisms, Equivalences, and Basis -/

section MatrixCliffordEquiv

private lemma signedBilinForm_basis_eval {d : ℕ} (sig : Fin d → ℝ) (a b : Fin d) :
    PseudoEuclidean.signedBilinForm sig
        (Pi.basisFun ℝ (Fin d) a) (Pi.basisFun ℝ (Fin d) b) =
      if a = b then sig a else 0 := by
  simp only [PseudoEuclidean.signedBilinForm_apply, Pi.basisFun_apply]
  by_cases hab : a = b
  · subst hab
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    refine (Finset.sum_eq_single a (fun i _ hia ↦ ?_) (fun h ↦ absurd (Finset.mem_univ a) h)).trans
      (by simp)
    simp [hia]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hia : i = a
    · simp [hia, Ne.symm hab]
    · simp [hia]

private lemma lift_signed_matrix_cond {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (sig : Fin d → ℝ) (γ : Fin d → Matrix N N ℂ)
    (hanti : ∀ a b : Fin d, γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) :
    let e := Pi.basisFun ℝ (Fin d)
    let g := PseudoEuclidean.signedBilinForm sig
    let f : (ℂ ⊗[ℝ] (Fin d → ℝ)) →ₗ[ℂ] Matrix N N ℂ :=
      (complexVectorBasis e).constr ℂ γ
    ∀ w : ℂ ⊗[ℝ] (Fin d → ℝ),
      f w * f w = algebraMap ℂ (Matrix N N ℂ) (((bilinQuadForm g).baseChange ℂ) w) := by
  intro e g f w
  have hg : g.IsSymm := PseudoEuclidean.isSymm_signedBilinForm sig
  let b := complexVectorBasis e
  have hfb : ∀ a : Fin d, f (b a) = γ a := fun a ↦ Module.Basis.constr_basis b ℂ γ a
  let Q := (bilinQuadForm g).baseChange ℂ
  have hpol_b : ∀ i j : Fin d, QuadraticMap.polar Q (b i) (b j) =
      if i = j then (2 * sig i : ℂ) else 0 := fun i j ↦ by
    have hassoc :=
      associated_baseChange_complexVectorBasis hg e (signedBilinForm_basis_eval sig) i j
    rw [QuadraticMap.associated_apply, invOf_smul_eq_iff, ← QuadraticMap.polar] at hassoc
    rw [hassoc]
    split_ifs <;> simp
  have hanti_all : ∀ x y : ℂ ⊗[ℝ] (Fin d → ℝ),
      f x * f y + f y * f x = algebraMap ℂ (Matrix N N ℂ) (QuadraticMap.polar Q x y) := by
    intro x y
    have hx : x = ∑ i : Fin d, b.repr x i • b i := (b.sum_repr x).symm
    have hy : y = ∑ j : Fin d, b.repr y j • b j := (b.sum_repr y).symm
    have hfx : f x = ∑ i : Fin d, b.repr x i • γ i := by
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hfb i]
    have hfy : f y = ∑ j : Fin d, b.repr y j • γ j := by
      conv_lhs => rw [hy, map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, hfb j]
    have hcomb :
        f x * f y + f y * f x =
          ∑ i : Fin d, ∑ j : Fin d,
            (b.repr x i * b.repr y j) • (γ i * γ j + γ j * γ i) := by
      rw [hfx, hfy, Finset.sum_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i ↦ (b.repr y j * b.repr x i) • (γ j * γ i))]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (b.repr y j) (b.repr x i), smul_add]
    have hpolar_sum :
        QuadraticMap.polar Q x y =
          ∑ i : Fin d, ∑ j : Fin d,
            b.repr x i * (b.repr y j * QuadraticMap.polar Q (b i) (b j)) := by
      change QuadraticMap.polarBilin Q x y = _
      conv_lhs => rw [hx, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      conv_lhs => rw [hy, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply]
    have hsmul_rhs : ∀ (c : ℂ) (i j : Fin d),
        c • (γ i * γ j + γ j * γ i) =
          algebraMap ℂ (Matrix N N ℂ) (c * QuadraticMap.polar Q (b i) (b j)) := fun c i j ↦ by
      rw [hanti i j, hpol_b i j, smul_smul, Algebra.algebraMap_eq_smul_one]
    calc f x * f y + f y * f x
        = ∑ i : Fin d, ∑ j : Fin d,
            (b.repr x i * b.repr y j) • (γ i * γ j + γ j * γ i) := hcomb
      _ = ∑ i : Fin d, ∑ j : Fin d,
            algebraMap ℂ (Matrix N N ℂ)
              (b.repr x i * (b.repr y j * QuadraticMap.polar Q (b i) (b j))) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hsmul_rhs, mul_assoc]
      _ = algebraMap ℂ (Matrix N N ℂ) (QuadraticMap.polar Q x y) := by
            rw [hpolar_sum, map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ (map_sum _ _ _).symm
  have h2 : (2 : ℂ) • (f w * f w) = (2 : ℂ) • algebraMap ℂ (Matrix N N ℂ) (Q w) := by
    rw [two_smul, hanti_all w w, two_smul, ← map_add]
    congr 1
    rw [QuadraticMap.polar_self, two_nsmul]
  simpa [smul_smul] using congrArg ((2 : ℂ)⁻¹ • ·) h2

/-- Universal `ℂ`-algebra homomorphism `Cl(ℝ^d, sig) →ₐ[ℂ] Matrix N N ℂ` sending `e_a ↦ γ^a`
from the Clifford anticommutation relations. -/
def cliffordHomOfAnticomm {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (sig : Fin d → ℝ) (γ : Fin d → Matrix N N ℂ)
    (hanti : ∀ a b : Fin d, γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) :
    CliffordAlgebra ((bilinQuadForm (PseudoEuclidean.signedBilinForm sig)).baseChange ℂ) →ₐ[ℂ]
      Matrix N N ℂ :=
  CliffordAlgebra.lift ((bilinQuadForm (PseudoEuclidean.signedBilinForm sig)).baseChange ℂ)
    ⟨(complexVectorBasis (Pi.basisFun ℝ (Fin d))).constr ℂ γ,
      lift_signed_matrix_cond sig γ hanti⟩

theorem cliffordHomOfAnticomm_realVec {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (sig : Fin d → ℝ) (γ : Fin d → Matrix N N ℂ)
    (hanti : ∀ a b : Fin d, γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) (a : Fin d) :
    cliffordHomOfAnticomm sig γ hanti
        (realVec (bilinQuadForm (PseudoEuclidean.signedBilinForm sig))
          (Pi.basisFun ℝ (Fin d) a)) = γ a := by
  dsimp only [cliffordHomOfAnticomm]
  rw [realVec_apply, CliffordAlgebra.lift_ι_apply, ← complexVectorBasis_apply,
    Module.Basis.constr_basis]

@[simp] theorem cliffordHomOfAnticomm_realVec_single {d : ℕ} {N : Type*} [Fintype N]
    [DecidableEq N] (sig : Fin d → ℝ) (γ : Fin d → Matrix N N ℂ)
    (hanti : ∀ a b : Fin d, γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) (a : Fin d) :
    cliffordHomOfAnticomm sig γ hanti
        (realVec (bilinQuadForm (PseudoEuclidean.signedBilinForm sig))
          (Pi.single a 1)) = γ a := by
  rw [← Pi.basisFun_apply]
  exact cliffordHomOfAnticomm_realVec sig γ hanti a

theorem cliffordHomOfAnticomm_orderedBasisProd {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (sig : Fin d → ℝ) (γ : Fin d → Matrix N N ℂ)
    (hanti : ∀ a b : Fin d, γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) (s : Finset (Fin d)) :
    cliffordHomOfAnticomm sig γ hanti
        (orderedBasisProd (g := PseudoEuclidean.signedBilinForm sig)
          (Pi.basisFun ℝ (Fin d)) s) = matrixBasisProd γ s := by
  rw [orderedBasisProd_def, matrixBasisProd_def, map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ ↦ cliffordHomOfAnticomm_realVec sig γ hanti a

/-- Commutation relation between an ordered matrix product `matrixBasisProd γ s` and any generator
`γ a`: `B_s γ^a = (-1)^{|s| - 1} γ^a B_s` when `a ∈ s`, and `(-1)^{|s|} γ^a B_s` when `a ∉ s`. -/
theorem matrixBasisProd_mul_generator {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (sig : Fin d → ℝ) (γ : Fin d → Matrix N N ℂ)
    (hanti : ∀ a b : Fin d, γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) (s : Finset (Fin d)) (a : Fin d) :
    matrixBasisProd γ s * γ a =
      ((-1 : ℂ) ^ (if a ∈ s then s.card - 1 else s.card)) • (γ a * matrixBasisProd γ s) := by
  let e := Pi.basisFun ℝ (Fin d)
  let g := PseudoEuclidean.signedBilinForm sig
  have hg : g.IsSymm := PseudoEuclidean.isSymm_signedBilinForm sig
  have hb : (QuadraticMap.associated ((bilinQuadForm g).baseChange ℂ)).IsOrthoᵢ
      (complexVectorBasis e) := fun i j hij ↦ by
    dsimp [Function.onFun]
    rw [associated_baseChange_complexVectorBasis hg e (signedBilinForm_basis_eval sig),
      ite_eq_right_iff.mpr fun h ↦ absurd h hij]
  let hom := cliffordHomOfAnticomm sig γ hanti
  have hord : hom (CliffordAlgebra.basis ((bilinQuadForm g).baseChange ℂ)
      (complexVectorBasis e) s) = matrixBasisProd γ s := by
    rw [← orderedBasisProd_eq_basis hg e (signedBilinForm_basis_eval sig) s]
    exact cliffordHomOfAnticomm_orderedBasisProd sig γ hanti s
  have hgen : hom (CliffordAlgebra.ι ((bilinQuadForm g).baseChange ℂ)
      (complexVectorBasis e a)) = γ a := by
    rw [complexVectorBasis_apply, ← realVec_apply]
    exact cliffordHomOfAnticomm_realVec sig γ hanti a
  by_cases ha : a ∈ s
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h)]
    have hcl := congrArg hom (CliffordAlgebra.basis_mul_ι_of_mem hb ha)
    rwa [map_mul, map_smul, map_mul, hord, hgen] at hcl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)]
    have hcl := congrArg hom (CliffordAlgebra.basis_mul_ι_of_notMem hb ha)
    rwa [map_mul, map_smul, map_mul, hord, hgen] at hcl

/-- Universal `ℂ`-algebra isomorphism `Cl(ℝ^{2m}, sig) ≃ₐ[ℂ] Matrix N N ℂ` (`|N| = 2^m`) sending
`e_a ↦ γ^a` for any family `γ` satisfying `{γ^a, γ^b} = 2 δ_{ab} sig a • 1`. -/
def cliffordEquivMatrixOfAnticomm {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (hcard : Fintype.card N = 2 ^ m) (sig : Fin (2 * m) → ℝ)
    (hsig : PseudoEuclidean.IsCausalSignVec sig) (γ : Fin (2 * m) → Matrix N N ℂ)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) :
    CliffordAlgebra ((bilinQuadForm (PseudoEuclidean.signedBilinForm sig)).baseChange ℂ) ≃ₐ[ℂ]
      Matrix N N ℂ :=
  let e := Pi.basisFun ℝ (Fin (2 * m))
  let g := PseudoEuclidean.signedBilinForm sig
  let hg : g.IsSymm := PseudoEuclidean.isSymm_signedBilinForm sig
  let hom := cliffordHomOfAnticomm sig γ hanti
  have : Nonempty N := Fintype.card_pos_iff.mp (by rw [hcard]; exact Nat.two_pow_pos m)
  have hnd := (nondegenerate_baseChange_of_orthoBasis hg e hsig (signedBilinForm_basis_eval sig)).2
  have : FiniteDimensional ℂ (ℂ ⊗[ℝ] (Fin (2 * m) → ℝ)) :=
    Module.Finite.of_basis (complexVectorBasis e)
  have heven : Even (Module.finrank ℂ (ℂ ⊗[ℝ] (Fin (2 * m) → ℝ))) := by
    refine ⟨m, ?_⟩
    rw [Module.finrank_eq_card_basis (complexVectorBasis e), Fintype.card_fin, two_mul]
  have : IsSimpleRing (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :=
    CliffordAlgebra.isSimpleRing_of_even_finrank hnd heven
  have hinj : Function.Injective hom := RingHom.injective hom.toRingHom
  have hfin_cl : Module.finrank ℂ (CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) =
      2 ^ (2 * m) := by
    rw [CliffordAlgebra.finrank_eq_two_pow, Module.finrank_eq_card_basis (complexVectorBasis e),
      Fintype.card_fin]
  have hfin_mat : Module.finrank ℂ (Matrix N N ℂ) = 2 ^ (2 * m) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one, hcard, ← pow_add, two_mul]
  AlgEquiv.ofBijective hom
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := hom.toLinearMap) (hfin_cl.trans hfin_mat.symm)).mp hinj⟩

theorem cliffordEquivMatrixOfAnticomm_realVec {m : ℕ} {N : Type*} [Fintype N]
    [DecidableEq N] (hcard : Fintype.card N = 2 ^ m) (sig : Fin (2 * m) → ℝ)
    (hsig : PseudoEuclidean.IsCausalSignVec sig) (γ : Fin (2 * m) → Matrix N N ℂ)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) (a : Fin (2 * m)) :
    cliffordEquivMatrixOfAnticomm hcard sig hsig γ hanti
        (realVec (bilinQuadForm (PseudoEuclidean.signedBilinForm sig))
          (Pi.basisFun ℝ (Fin (2 * m)) a)) = γ a := by
  dsimp only [cliffordEquivMatrixOfAnticomm]
  exact cliffordHomOfAnticomm_realVec sig γ hanti a

@[simp] theorem cliffordEquivMatrixOfAnticomm_realVec_single {m : ℕ} {N : Type*} [Fintype N]
    [DecidableEq N] (hcard : Fintype.card N = 2 ^ m) (sig : Fin (2 * m) → ℝ)
    (hsig : PseudoEuclidean.IsCausalSignVec sig) (γ : Fin (2 * m) → Matrix N N ℂ)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) (a : Fin (2 * m)) :
    cliffordEquivMatrixOfAnticomm hcard sig hsig γ hanti
        (realVec (bilinQuadForm (PseudoEuclidean.signedBilinForm sig))
          (Pi.single a 1)) = γ a := by
  rw [← Pi.basisFun_apply]
  exact cliffordEquivMatrixOfAnticomm_realVec hcard sig hsig γ hanti a

theorem cliffordEquivMatrixOfAnticomm_orderedBasisProd {m : ℕ} {N : Type*} [Fintype N]
    [DecidableEq N] (hcard : Fintype.card N = 2 ^ m) (sig : Fin (2 * m) → ℝ)
    (hsig : PseudoEuclidean.IsCausalSignVec sig) (γ : Fin (2 * m) → Matrix N N ℂ)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) (s : Finset (Fin (2 * m))) :
    cliffordEquivMatrixOfAnticomm hcard sig hsig γ hanti
        (orderedBasisProd (g := PseudoEuclidean.signedBilinForm sig)
          (Pi.basisFun ℝ (Fin (2 * m))) s) = matrixBasisProd γ s := by
  dsimp only [cliffordEquivMatrixOfAnticomm]
  exact cliffordHomOfAnticomm_orderedBasisProd sig γ hanti s

/-- The `2^(2m)` ordered matrix products `{matrixBasisProd γ s | s : Finset (Fin (2 * m))}` form
a `ℂ`-vector space basis of `Matrix N N ℂ` (`|N| = 2^m`). -/
def matrixBasisProd_basis_of_anticomm {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (hcard : Fintype.card N = 2 ^ m) (sig : Fin (2 * m) → ℝ)
    (hsig : PseudoEuclidean.IsCausalSignVec sig) (γ : Fin (2 * m) → Matrix N N ℂ)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) :
    Module.Basis (Finset (Fin (2 * m))) ℂ (Matrix N N ℂ) :=
  let e := Pi.basisFun ℝ (Fin (2 * m))
  let Ψ := cliffordEquivMatrixOfAnticomm hcard sig hsig γ hanti
  (CliffordAlgebra.basis ((bilinQuadForm (PseudoEuclidean.signedBilinForm sig)).baseChange ℂ)
    (complexVectorBasis e)).map Ψ.toLinearEquiv

@[simp] theorem matrixBasisProd_basis_of_anticomm_apply {m : ℕ} {N : Type*} [Fintype N]
    [DecidableEq N] (hcard : Fintype.card N = 2 ^ m) (sig : Fin (2 * m) → ℝ)
    (hsig : PseudoEuclidean.IsCausalSignVec sig) (γ : Fin (2 * m) → Matrix N N ℂ)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1) (s : Finset (Fin (2 * m))) :
    matrixBasisProd_basis_of_anticomm hcard sig hsig γ hanti s = matrixBasisProd γ s := by
  change (cliffordEquivMatrixOfAnticomm hcard sig hsig γ hanti)
      ((CliffordAlgebra.basis ((bilinQuadForm (PseudoEuclidean.signedBilinForm sig)).baseChange ℂ)
        (complexVectorBasis (Pi.basisFun ℝ (Fin (2 * m))))) s) = matrixBasisProd γ s
  rw [← orderedBasisProd_eq_basis (PseudoEuclidean.isSymm_signedBilinForm sig)
      (Pi.basisFun ℝ (Fin (2 * m))) (signedBilinForm_basis_eval sig) s]
  exact cliffordEquivMatrixOfAnticomm_orderedBasisProd hcard sig hsig γ hanti s

end MatrixCliffordEquiv

/-! ### 2. Repaired Explicit `K`, `PropRelKJG`, and `\label{RQZZ}` -/

section ExplicitTwistAndRel

/-- Repaired explicit fundamental twist operator `\label{ExplicitK}` (`L1532–1538`):
for `n = #{a | sig a = 1}` odd, `i^{-n(n-1)/2} ∏_{sig a = 1} γ^a`;
for `n` even, `(if negCount % 4 = 2 then i else 1) ∏_{sig a ≠ 1} γ^a`
where `negCount = 2m - n`. -/
@[expose] def explicitTwistMatrix {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin (2 * m) → Matrix N N ℂ) (sig : Fin (2 * m) → ℝ) : Matrix N N ℂ :=
  let posSet := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a = 1
  let negSet := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a ≠ 1
  if Odd posSet.card then
    Complex.I ^ (-((posSet.card * (posSet.card - 1) / 2 : ℕ) : ℤ)) • matrixBasisProd γ posSet
  else
    (if negSet.card % 4 = 2 then Complex.I else (1 : ℂ)) • matrixBasisProd γ negSet

theorem explicitTwistMatrix_def {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin (2 * m) → Matrix N N ℂ) (sig : Fin (2 * m) → ℝ) :
    explicitTwistMatrix γ sig =
      let posSet := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a = 1
      let negSet := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a ≠ 1
      if Odd posSet.card then
        Complex.I ^ (-((posSet.card * (posSet.card - 1) / 2 : ℕ) : ℤ)) •
          matrixBasisProd γ posSet
      else
        (if negSet.card % 4 = 2 then Complex.I else (1 : ℂ)) • matrixBasisProd γ negSet := rfl

private lemma zpow_I_sq' (k : ℤ) : Complex.I ^ k * Complex.I ^ k = (-1 : ℂ) ^ k := by
  rw [← zpow_add₀ Complex.I_ne_zero, ← two_mul, _root_.zpow_mul, zpow_two, Complex.I_mul_I]

private lemma star_zpow_I' (k : ℤ) : star (Complex.I ^ k) = (-1 : ℂ) ^ k * Complex.I ^ k := by
  rw [Complex.star_def, map_zpow₀, Complex.conj_I, neg_eq_neg_one_mul, mul_zpow, mul_comm]

private lemma neg_one_zpow_neg' (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, _root_.zpow_mul, zpow_two]; norm_num
  rw [_root_.zpow_neg]; exact inv_eq_of_mul_eq_one_right hsq

private lemma neg_one_pow_tri_neg_even {k : ℕ} (hk : Even k) :
    (-1 : ℂ) ^ (k * (k - 1) / 2) * ((-1 : ℝ) ^ k : ℂ) =
      if k % 4 = 2 then (-1 : ℂ) else (1 : ℂ) := by
  obtain ⟨r, hr⟩ := hk
  have hk2 : k = 2 * r := by omega
  subst hk2
  have hpow : ((-1 : ℝ) ^ (2 * r) : ℂ) = 1 := by rw [pow_mul]; norm_num
  have htri : (2 * r) * (2 * r - 1) / 2 = r * (2 * r - 1) := by
    rw [mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [hpow, mul_one, htri]
  rcases Nat.even_or_odd r with ⟨s, hs⟩ | ⟨s, hs⟩
  · have hmod : (2 * r) % 4 ≠ 2 := by omega
    have hev : Even (r * (2 * r - 1)) := Even.mul_right ⟨s, hs⟩ _
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hmod), hev.neg_one_pow]
  · have hmod : (2 * r) % 4 = 2 := by omega
    have hodd1 : Odd (2 * r - 1) := ⟨2 * s, by omega⟩
    have hr_odd : Odd r := ⟨s, hs⟩
    have hodd : Odd (r * (2 * r - 1)) := hr_odd.mul hodd1
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hmod h), hodd.neg_one_pow]

private lemma neg_one_pow_tri_odd {n : ℕ} (hodd : Odd n) :
    (-1 : ℂ) ^ (n * (n - 1) / 2) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n * (3 * n - 1) / 2) := by
  obtain ⟨r, rfl⟩ := hodd
  have h1 : (2 * r + 1) * (2 * r + 1 - 1) / 2 + (2 * r + 1) =
      r * (2 * r + 1) + (2 * r + 1) := by
    rw [Nat.add_sub_cancel, show (2 * r + 1) * (2 * r) = 2 * (r * (2 * r + 1)) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  have h2 : (2 * r + 1) * (3 * (2 * r + 1) - 1) / 2 = (2 * r + 1) * (3 * r + 1) := by
    rw [show 3 * (2 * r + 1) - 1 = 2 * (3 * r + 1) by omega, ← mul_assoc,
      mul_comm (2 * r + 1) 2, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
  have hsq2 : (-1 : ℂ) ^ (2 * (r * (2 * r + 1))) = 1 := by rw [pow_mul]; norm_num
  rw [← pow_add, h1, h2,
    show (2 * r + 1) * (3 * r + 1) = (r * (2 * r + 1) + (2 * r + 1)) + 2 * (r * (2 * r + 1))
      by ring]
  nth_rw 2 [pow_add]
  rw [hsq2, mul_one]

/-- Repaired properties of `\label{ExplicitK}`: `explicitTwistMatrix γ sig` satisfies BOTH `K² = 1`
and `K† = K`, and conjugates each generator as `K γ^a K = sig a • γ^a`. -/
theorem explicitTwistMatrix_props {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin (2 * m) → Matrix N N ℂ) (sig : Fin (2 * m) → ℝ)
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1)
    (hadj : ∀ a : Fin (2 * m), Matrix.conjTranspose (γ a) = (sig a : ℂ) • γ a) :
    let K := explicitTwistMatrix γ sig
    K * K = 1 ∧ Matrix.conjTranspose K = K ∧ K ∈ Matrix.unitaryGroup N ℂ ∧
      (∀ a : Fin (2 * m), K * γ a * K = (sig a : ℂ) • γ a) := by
  intro K
  let posSet := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a = 1
  let negSet := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a ≠ 1
  have hdisj : Disjoint posSet negSet := Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ h2 h1
  have hunion : posSet ∪ negSet = Finset.univ := by
    ext a
    simp only [Finset.mem_union, posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hcard_sum : posSet.card + negSet.card = 2 * m := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin] at h
    exact h.symm
  have hK_sq_adj : K * K = 1 ∧ Matrix.conjTranspose K = K := by
    by_cases hodd : Odd posSet.card
    · obtain ⟨hsq0, hadj0⟩ := matrixBasisProd_sq_and_conjTranspose γ sig hanti hadj posSet
      have hprod_pos : ((∏ a ∈ posSet, sig a : ℝ) : ℂ) = 1 := by
        rw [Finset.prod_eq_one fun a ha ↦ (Finset.mem_filter.mp ha).2, Complex.ofReal_one]
      rw [hprod_pos, mul_one] at hsq0 hadj0
      let k : ℤ := (posSet.card * (posSet.card - 1) / 2 : ℕ)
      have hK_eq : K = Complex.I ^ (-k) • matrixBasisProd γ posSet := by
        simp [K, explicitTwistMatrix_def, hodd, posSet, k]
      have hsq : K * K = 1 := by
        rw [hK_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq0, smul_smul,
          zpow_I_sq' (-k), neg_one_zpow_neg' k, ← zpow_natCast (-1 : ℂ),
          ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + k = 2 * k by ring, _root_.zpow_mul,
          show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow, one_smul]
      have hadjK : Matrix.conjTranspose K = K := by
        rw [hK_eq, Matrix.conjTranspose_smul, hadj0, smul_smul, star_zpow_I' (-k),
          neg_one_zpow_neg' k, ← zpow_natCast (-1 : ℂ)]
        congr 1
        calc ((-1 : ℂ) ^ k * Complex.I ^ (-k)) * (-1 : ℂ) ^ k
            = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * Complex.I ^ (-k) := by ring
          _ = (-1 : ℂ) ^ (2 * k) * Complex.I ^ (-k) := by
              rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), two_mul]
          _ = Complex.I ^ (-k) := by
              rw [_root_.zpow_mul, show (-1 : ℂ) ^ (2 : ℤ) = 1 by norm_num, _root_.one_zpow,
                one_mul]
      exact ⟨hsq, hadjK⟩
    · have heven_pos : Even posSet.card := Nat.not_odd_iff_even.mp hodd
      have heven_neg : Even negSet.card := by
        obtain ⟨r, hr⟩ := heven_pos
        exact ⟨m - r, by omega⟩
      obtain ⟨hsq0, hadj0⟩ := matrixBasisProd_sq_and_conjTranspose γ sig hanti hadj negSet
      have hprod_neg : ((∏ a ∈ negSet, sig a : ℝ) : ℂ) = ((-1 : ℝ) ^ negSet.card : ℂ) := by
        rw [Finset.prod_eq_pow_card fun a ha ↦
          (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a).resolve_left
            (Finset.mem_filter.mp ha).2, Complex.ofReal_pow, Complex.ofReal_neg,
          Complex.ofReal_one]
      have hsgn : (-1 : ℂ) ^ (negSet.card * (negSet.card - 1) / 2) *
          ((∏ a ∈ negSet, sig a : ℝ) : ℂ) =
          if negSet.card % 4 = 2 then (-1 : ℂ) else (1 : ℂ) := by
        rw [hprod_neg]
        simpa using neg_one_pow_tri_neg_even heven_neg
      rw [hsgn] at hsq0 hadj0
      have hK_eq : K = (if negSet.card % 4 = 2 then Complex.I else (1 : ℂ)) •
          matrixBasisProd γ negSet := by
        simp [K, explicitTwistMatrix_def, hodd, posSet, negSet]
      by_cases hmod : negSet.card % 4 = 2 <;> simp only [hmod, ↓reduceIte] at hK_eq hsq0 hadj0
      · exact ⟨by rw [hK_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hsq0,
            smul_smul, Complex.I_mul_I, neg_one_mul, neg_neg, one_smul],
          by rw [hK_eq, Matrix.conjTranspose_smul, hadj0, smul_smul, Complex.star_def,
            Complex.conj_I, neg_mul, mul_neg, neg_neg, mul_one]⟩
      · exact ⟨by rw [hK_eq, one_smul, hsq0, one_smul],
          by rw [hK_eq, one_smul, hadj0, one_smul]⟩
  have hK_unit : K ∈ Matrix.unitaryGroup N ℂ :=
    Matrix.mem_unitaryGroup_iff'.mpr
      (by rw [Matrix.star_eq_conjTranspose, hK_sq_adj.2, hK_sq_adj.1])
  have hK_conj : ∀ a : Fin (2 * m), K * γ a * K = (sig a : ℂ) • γ a := fun a ↦ by
    by_cases hodd : Odd posSet.card
    · let c := Complex.I ^ (-((posSet.card * (posSet.card - 1) / 2 : ℕ) : ℤ))
      have hK_eq : K = c • matrixBasisProd γ posSet := by
        simp [K, explicitTwistMatrix_def, hodd, posSet, c]
      have hcomm := matrixBasisProd_mul_generator sig γ hanti posSet a
      by_cases ha : a ∈ posSet
      · have hsa : sig a = 1 := (Finset.mem_filter.mp ha).2
        have heven1 : Even (posSet.card - 1) := by
          obtain ⟨r, hr⟩ := hodd; have : 1 ≤ posSet.card := Finset.card_pos.mpr ⟨a, ha⟩
          exact ⟨r, by omega⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), heven1.neg_one_pow, one_smul] at hcomm
        calc K * γ a * K = (c • matrixBasisProd γ posSet * γ a) * K := by rw [hK_eq]
          _ = (c • (γ a * matrixBasisProd γ posSet)) * K := by
              rw [Algebra.smul_mul_assoc, hcomm]
          _ = γ a * (K * K) := by rw [← Algebra.mul_smul_comm, ← hK_eq, Matrix.mul_assoc]
          _ = (sig a : ℂ) • γ a := by
              rw [hK_sq_adj.1, Matrix.mul_one, hsa, Complex.ofReal_one, one_smul]
      · have hsa : sig a = -1 :=
          (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a).resolve_left
            (by simpa [posSet] using ha)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), hodd.neg_one_pow, neg_one_smul] at hcomm
        calc K * γ a * K = (c • matrixBasisProd γ posSet * γ a) * K := by rw [hK_eq]
          _ = (-(c • (γ a * matrixBasisProd γ posSet))) * K := by
              rw [Algebra.smul_mul_assoc, hcomm, smul_neg]
          _ = -(γ a * (K * K)) := by
              rw [Matrix.neg_mul, ← Algebra.mul_smul_comm, ← hK_eq, Matrix.mul_assoc]
          _ = (sig a : ℂ) • γ a := by
              rw [hK_sq_adj.1, Matrix.mul_one, hsa, Complex.ofReal_neg, Complex.ofReal_one,
                neg_one_smul]
    · have heven_pos : Even posSet.card := Nat.not_odd_iff_even.mp hodd
      have heven_neg : Even negSet.card := by obtain ⟨r, hr⟩ := heven_pos; exact ⟨m - r, by omega⟩
      let c : ℂ := if negSet.card % 4 = 2 then Complex.I else (1 : ℂ)
      have hK_eq : K = c • matrixBasisProd γ negSet := by
        simp [K, explicitTwistMatrix_def, hodd, posSet, negSet, c]
      have hcomm := matrixBasisProd_mul_generator sig γ hanti negSet a
      by_cases ha : a ∈ negSet
      · have hsa_ne : sig a ≠ 1 := (Finset.mem_filter.mp ha).2
        have hsa : sig a = -1 :=
          (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a).resolve_left hsa_ne
        have hodd1 : Odd (negSet.card - 1) := by
          obtain ⟨r, hr⟩ := heven_neg; have : 1 ≤ negSet.card := Finset.card_pos.mpr ⟨a, ha⟩
          exact ⟨r - 1, by omega⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd ha h), hodd1.neg_one_pow, neg_one_smul] at hcomm
        calc K * γ a * K = (c • matrixBasisProd γ negSet * γ a) * K := by rw [hK_eq]
          _ = (-(c • (γ a * matrixBasisProd γ negSet))) * K := by
              rw [Algebra.smul_mul_assoc, hcomm, smul_neg]
          _ = -(γ a * (K * K)) := by
              rw [Matrix.neg_mul, ← Algebra.mul_smul_comm, ← hK_eq, Matrix.mul_assoc]
          _ = (sig a : ℂ) • γ a := by
              rw [hK_sq_adj.1, Matrix.mul_one, hsa, Complex.ofReal_neg, Complex.ofReal_one,
                neg_one_smul]
      · have hsa : sig a = 1 := by simpa [negSet] using ha
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha), heven_neg.neg_one_pow, one_smul] at hcomm
        calc K * γ a * K = (c • matrixBasisProd γ negSet * γ a) * K := by rw [hK_eq]
          _ = (c • (γ a * matrixBasisProd γ negSet)) * K := by
              rw [Algebra.smul_mul_assoc, hcomm]
          _ = γ a * (K * K) := by rw [← Algebra.mul_smul_comm, ← hK_eq, Matrix.mul_assoc]
          _ = (sig a : ℂ) • γ a := by
              rw [hK_sq_adj.1, Matrix.mul_one, hsa, Complex.ofReal_one, one_smul]
  exact ⟨hK_sq_adj.1, hK_sq_adj.2, hK_unit, hK_conj⟩

/-- The explicit twist matrix `K = explicitTwistMatrix γ sig` implements the Clifford twist
automorphism `ρ` under any compatible matrix representation `Ψ`. -/
theorem explicitTwistMatrix_implements_twist {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    {V : Type*} [AddCommGroup V] [Module ℝ V] {g : LinearMap.BilinForm ℝ V}
    (γ : Fin (2 * m) → Matrix N N ℂ) (sig : Fin (2 * m) → ℝ)
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1)
    (hadj : ∀ a : Fin (2 * m), Matrix.conjTranspose (γ a) = (sig a : ℂ) • γ a)
    (e : Module.Basis (Fin (2 * m)) ℝ V)
    (he : ∀ a b : Fin (2 * m), g (e a) (e b) = if a = b then sig a else 0)
    (Ψ : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ) ≃ₐ[ℂ] Matrix N N ℂ)
    (hΨ : ∀ a : Fin (2 * m), Ψ (realVec (bilinQuadForm g) (e a)) = γ a)
    (x : CliffordAlgebra ((bilinQuadForm g).baseChange ℂ)) :
    let K := explicitTwistMatrix γ sig
    Ψ (cliffordTwistAlg e hsig he x) = K * Ψ x * Matrix.conjTranspose K := by
  intro K
  obtain ⟨hKsq, hKadj, _, hKconj⟩ := explicitTwistMatrix_props γ sig hsig hanti hadj
  let conjK : Matrix N N ℂ →ₐ[ℂ] Matrix N N ℂ :=
    { toFun := fun M ↦ K * M * Matrix.conjTranspose K
      map_one' := by rw [Matrix.mul_one, hKadj, hKsq]
      map_mul' := fun A B ↦ by
        simp only [Matrix.mul_assoc]
        congr 2
        rw [← Matrix.mul_assoc (Matrix.conjTranspose K) K (B * Matrix.conjTranspose K),
          hKadj, hKsq, Matrix.one_mul]
      map_zero' := by simp
      map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun z ↦ by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          Matrix.mul_one, hKadj, hKsq] }
  have hΨhom : Ψ.toAlgHom.comp (cliffordTwistAlg e hsig he).toAlgHom = conjK.comp Ψ.toAlgHom := by
    apply cliffordAlgHom_ext
    intro v
    have hv : v = ∑ a : Fin (2 * m), e.repr v a • e a := (e.sum_repr v).symm
    rw [hv]
    simp only [AlgHom.coe_comp, Function.comp_apply, map_sum, realVec_smul_eq_complex_smul,
      map_smul]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg ((e.repr v a : ℂ) • ·) ?_
    change Ψ (cliffordTwistAlg e hsig he (realVec (bilinQuadForm g) (e a))) =
      K * Ψ (realVec (bilinQuadForm g) (e a)) * Matrix.conjTranspose K
    rw [cliffordTwistAlg_realVec_basis, map_smul, hΨ a, hKadj, hKconj a]
  exact AlgHom.congr_fun hΨhom x

private lemma antiunitary_smul_matrixBasisProd {d : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (J : EuclideanSpace ℂ N ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ N) (γ : Fin d → Matrix N N ℂ)
    (hJγ : ∀ (a : Fin d) (ψ : EuclideanSpace ℂ N),
      J (Matrix.toEuclideanCLM (𝕜 := ℂ) (γ a) ψ) = -Matrix.toEuclideanCLM (𝕜 := ℂ) (γ a) (J ψ))
    (s : Finset (Fin d)) (ψ : EuclideanSpace ℂ N) :
    J (Matrix.toEuclideanCLM (𝕜 := ℂ) (matrixBasisProd γ s) ψ) =
      ((-1 : ℂ) ^ s.card) • Matrix.toEuclideanCLM (𝕜 := ℂ) (matrixBasisProd γ s) (J ψ) := by
  have hlist : ∀ (l : List (Fin d)) (φ : EuclideanSpace ℂ N),
      J (Matrix.toEuclideanCLM (𝕜 := ℂ) (l.map γ).prod φ) =
        ((-1 : ℂ) ^ l.length) • Matrix.toEuclideanCLM (𝕜 := ℂ) (l.map γ).prod (J φ) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro φ
      simp only [List.map_cons, List.prod_cons, map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)),
        ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
      rw [hJγ a, ih φ, map_smul, ← neg_smul, ← neg_one_mul, List.length_cons, pow_succ']
  rw [matrixBasisProd_def, hlist (s.sort (· ≤ ·)) ψ, s.length_sort (· ≤ ·)]

/-- Repaired Proposition `\label{PropRelKJG}` (`L1551–1586`) relating
`K = explicitTwistMatrix γ sig`, `Γ = explicitGradingMatrix n γ`, and `J`:
- For `n` odd: `K Γ = -Γ K` (`ε' = -1`) and `K J = (-1)^{n(3n-1)/2} J K`.
- For `n` even: `K Γ = Γ K` (`ε' = 1`) and `K J = (if (2m - n) % 4 = 2 then -1 else 1) J K`
  (correcting `L1560` where `K J = J K` fails when `(2m - n) % 4 = 2`). -/
theorem repaired_propRelKJG {m : ℕ} {N : Type*} [Fintype N] [DecidableEq N]
    (γ : Fin (2 * m) → Matrix N N ℂ) (sig : Fin (2 * m) → ℝ)
    (hsig : PseudoEuclidean.IsCausalSignVec sig)
    (hanti : ∀ a b : Fin (2 * m), γ a * γ b + γ b * γ a =
      (if a = b then (2 * sig a : ℂ) else 0) • 1)
    (hadj : ∀ a : Fin (2 * m), Matrix.conjTranspose (γ a) = (sig a : ℂ) • γ a)
    (J : EuclideanSpace ℂ N ≃ₗᵢ⋆[ℂ] EuclideanSpace ℂ N)
    (hJγ : ∀ (a : Fin (2 * m)) (ψ : EuclideanSpace ℂ N),
      J (Matrix.toEuclideanCLM (𝕜 := ℂ) (γ a) ψ) = -Matrix.toEuclideanCLM (𝕜 := ℂ) (γ a) (J ψ)) :
    let posSet := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a = 1
    let negSet := Finset.univ.filter fun a : Fin (2 * m) ↦ sig a ≠ 1
    let n := posSet.card
    let K := explicitTwistMatrix γ sig
    let Γ := explicitGradingMatrix n γ
    let K_CLM := Matrix.toEuclideanCLM (𝕜 := ℂ) K
    (Odd n →
      K * Γ = -(Γ * K) ∧
        (∀ ψ : EuclideanSpace ℂ N,
          K_CLM (J ψ) = ((-1 : ℂ) ^ (n * (3 * n - 1) / 2)) • J (K_CLM ψ)) ∧
        (∀ ψ : EuclideanSpace ℂ N,
          J (K_CLM ψ) = ((-1 : ℂ) ^ (n * (3 * n - 1) / 2)) • K_CLM (J ψ))) ∧
    (Even n →
      K * Γ = Γ * K ∧
        (∀ ψ : EuclideanSpace ℂ N,
          K_CLM (J ψ) = (if negSet.card % 4 = 2 then (-1 : ℂ) else 1) • J (K_CLM ψ)) ∧
        (∀ ψ : EuclideanSpace ℂ N,
          J (K_CLM ψ) = (if negSet.card % 4 = 2 then (-1 : ℂ) else 1) • K_CLM (J ψ))) := by
  intro posSet negSet n K Γ K_CLM
  have hKγ := (explicitTwistMatrix_props γ sig hsig hanti hadj).2.2.2
  have hKsq := (explicitTwistMatrix_props γ sig hsig hanti hadj).1
  have hK_conj_prod : ∀ l : List (Fin (2 * m)),
      K * (l.map γ).prod * K = (l.map fun a ↦ (sig a : ℂ) • γ a).prod := fun l ↦ by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, Matrix.mul_one]
      exact hKsq
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      calc K * (γ a * (l.map γ).prod) * K
          = (K * γ a * K) * (K * (l.map γ).prod * K) := by
            simp only [Matrix.mul_assoc]; congr 2
            rw [← Matrix.mul_assoc K K _, hKsq, Matrix.one_mul]
        _ = ((sig a : ℂ) • γ a) * (l.map fun b ↦ (sig b : ℂ) • γ b).prod := by rw [hKγ a, ih]
  have hprod_sig_smul : ∀ l : List (Fin (2 * m)),
      (l.map fun a ↦ (sig a : ℂ) • γ a).prod = ((l.map sig).prod : ℂ) • (l.map γ).prod := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
        smul_smul, Complex.ofReal_mul, mul_comm (sig a : ℂ)]
  have hK_conj_univ : K * matrixBasisProd γ Finset.univ * K =
      ((-1 : ℂ) ^ (2 * m - n)) • matrixBasisProd γ Finset.univ := by
    let l := (Finset.univ : Finset (Fin (2 * m))).sort (· ≤ ·)
    have hnodup : l.Nodup := Finset.univ.sort_nodup (· ≤ ·)
    have hprod_sig : (l.map sig).prod = (-1 : ℝ) ^ (2 * m - n) := by
      rw [← List.prod_toFinset sig hnodup, Finset.sort_toFinset]
      have hdisj : Disjoint posSet negSet := Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ h2 h1
      have hunion : posSet ∪ negSet = Finset.univ := by
        ext a; simp only [Finset.mem_union, posSet, negSet, Finset.mem_filter, Finset.mem_univ,
          true_and]
        tauto
      have hcard_neg : negSet.card = 2 * m - n := by
        have h := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_fin] at h
        omega
      rw [← hunion, Finset.prod_union hdisj,
        Finset.prod_eq_one (fun a ha ↦ (Finset.mem_filter.mp ha).2), one_mul,
        Finset.prod_eq_pow_card fun a ha ↦
          (PseudoEuclidean.isCausalSignVec_iff_eq_one_or_neg_one.mp hsig a).resolve_left
            (Finset.mem_filter.mp ha).2, hcard_neg]
    rw [matrixBasisProd_def, hK_conj_prod, hprod_sig_smul, hprod_sig, Complex.ofReal_pow,
      Complex.ofReal_neg, Complex.ofReal_one]
  have hKΓ_gen : K * Γ = ((-1 : ℂ) ^ (2 * m - n)) • (Γ * K) := by
    have h1 : K * Γ = K * Γ * (K * K) := by rw [hKsq, Matrix.mul_one]
    have hKΓK : K * Γ * K = ((-1 : ℂ) ^ (2 * m - n)) • Γ := by
      dsimp only [Γ]
      rw [explicitGradingMatrix_def, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hK_conj_univ,
        smul_comm]
    calc K * Γ = (K * Γ * K) * K := by nth_rw 1 [h1]; simp only [Matrix.mul_assoc]
      _ = ((-1 : ℂ) ^ (2 * m - n)) • (Γ * K) := by rw [hKΓK, Algebra.smul_mul_assoc]
  have hparity : ∀ (hn : n ≤ 2 * m), (-1 : ℂ) ^ (2 * m - n) = (-1 : ℂ) ^ n := fun hn ↦ by
    have hsum : (2 * m - n) + n = 2 * m := Nat.sub_add_cancel hn
    have h2 : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul]; norm_num
    have h1 : (-1 : ℂ) ^ (2 * m - n) * (-1 : ℂ) ^ n = 1 := by rw [← pow_add, hsum, h2]
    calc (-1 : ℂ) ^ (2 * m - n) = (-1 : ℂ) ^ (2 * m - n) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
      _ = ((-1 : ℂ) ^ (2 * m - n) * (-1 : ℂ) ^ n) * (-1 : ℂ) ^ n := by ring
      _ = (-1 : ℂ) ^ n := by rw [h1, one_mul]
  have hn_le : n ≤ 2 * m := (Finset.card_filter_le _ _).trans (by rw [Finset.card_fin])
  have hdisj : Disjoint posSet negSet := Finset.disjoint_filter.mpr fun a _ h1 h2 ↦ h2 h1
  have hunion : posSet ∪ negSet = Finset.univ := by
    ext a
    simp only [Finset.mem_union, posSet, negSet, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hcard_neg : negSet.card = 2 * m - n := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_fin] at h
    omega
  have hk_self : ∀ φ : EuclideanSpace ℂ N, K_CLM (K_CLM φ) = φ := fun φ ↦ by
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.mul_def,
      ← map_mul (Matrix.toEuclideanCLM (𝕜 := ℂ)), hKsq, map_one, one_apply_eq_self]
  constructor
  · intro hodd
    have hKΓ : K * Γ = -(Γ * K) := by
      rw [hKΓ_gen, hparity hn_le, hodd.neg_one_pow, neg_one_smul]
    have hJ_K : ∀ ψ : EuclideanSpace ℂ N,
        J (K_CLM ψ) = ((-1 : ℂ) ^ (n * (3 * n - 1) / 2)) • K_CLM (J ψ) := fun ψ ↦ by
      let k : ℤ := (n * (n - 1) / 2 : ℕ)
      have hK_eq : K = Complex.I ^ (-k) • matrixBasisProd γ posSet := by
        simp [K, explicitTwistMatrix_def, hodd, posSet, n, k]
      have hsign_eq : starRingEnd ℂ (Complex.I ^ (-k)) * (-1 : ℂ) ^ n =
          (-1 : ℂ) ^ (n * (3 * n - 1) / 2) * Complex.I ^ (-k) := by
        rw [← Complex.star_def, star_zpow_I' (-k), neg_one_zpow_neg' k]
        have hk_int : ((-1 : ℂ) ^ k) * (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n * (3 * n - 1) / 2) := by
          have hnat : (-1 : ℂ) ^ k = (-1 : ℂ) ^ (n * (n - 1) / 2) := by
            dsimp only [k]; exact zpow_natCast (-1 : ℂ) _
          rw [hnat]; exact neg_one_pow_tri_odd hodd
        calc ((-1 : ℂ) ^ k * Complex.I ^ (-k)) * (-1 : ℂ) ^ n
            = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ n) * Complex.I ^ (-k) := by ring
          _ = (-1 : ℂ) ^ (n * (3 * n - 1) / 2) * Complex.I ^ (-k) := by rw [hk_int]
      dsimp only [K_CLM]
      rw [hK_eq, map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)), smul_apply,
        map_smulₛₗ, antiunitary_smul_matrixBasisProd J γ hJγ posSet ψ, smul_smul,
        show posSet.card = n from rfl, hsign_eq, ← smul_smul,
        ← smul_apply, ← map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ))]
    refine ⟨hKΓ, fun ψ ↦ ?_, hJ_K⟩
    calc K_CLM (J ψ) = K_CLM (J (K_CLM (K_CLM ψ))) := by rw [hk_self]
      _ = K_CLM (((-1 : ℂ) ^ (n * (3 * n - 1) / 2)) • K_CLM (J (K_CLM ψ))) := by rw [hJ_K]
      _ = ((-1 : ℂ) ^ (n * (3 * n - 1) / 2)) • K_CLM (K_CLM (J (K_CLM ψ))) := map_smul _ _ _
      _ = ((-1 : ℂ) ^ (n * (3 * n - 1) / 2)) • J (K_CLM ψ) := by rw [hk_self]
  · intro heven
    have hKΓ : K * Γ = Γ * K := by
      rw [hKΓ_gen, hparity hn_le, heven.neg_one_pow, one_smul]
    have heven_neg : Even negSet.card := by
      obtain ⟨r, hr⟩ := heven; rw [hcard_neg]; exact ⟨m - r, by omega⟩
    have hnot : ¬ Odd posSet.card := Nat.not_odd_iff_even.mpr heven
    have hJ_K : ∀ ψ : EuclideanSpace ℂ N,
        J (K_CLM ψ) = (if negSet.card % 4 = 2 then (-1 : ℂ) else 1) • K_CLM (J ψ) := fun ψ ↦ by
      let c : ℂ := if negSet.card % 4 = 2 then Complex.I else (1 : ℂ)
      have hK_eq : K = c • matrixBasisProd γ negSet := by
        simp [K, explicitTwistMatrix_def, hnot, posSet, negSet, c]
      have hsign_eq : starRingEnd ℂ c * (-1 : ℂ) ^ negSet.card =
          (if negSet.card % 4 = 2 then (-1 : ℂ) else 1) * c := by
        rw [← Complex.star_def, heven_neg.neg_one_pow, mul_one]
        by_cases hmod : negSet.card % 4 = 2 <;> simp [c, hmod]
      dsimp only [K_CLM]
      rw [hK_eq, map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ)), smul_apply,
        map_smulₛₗ, antiunitary_smul_matrixBasisProd J γ hJγ negSet ψ, smul_smul, hsign_eq,
        ← smul_smul, ← smul_apply, ← map_smul (Matrix.toEuclideanCLM (𝕜 := ℂ))]
    refine ⟨hKΓ, fun ψ ↦ ?_, hJ_K⟩
    calc K_CLM (J ψ) = K_CLM (J (K_CLM (K_CLM ψ))) := by rw [hk_self]
      _ = K_CLM ((if negSet.card % 4 = 2 then (-1 : ℂ) else 1) • K_CLM (J (K_CLM ψ))) := by
          rw [hJ_K]
      _ = (if negSet.card % 4 = 2 then (-1 : ℂ) else 1) • K_CLM (K_CLM (J (K_CLM ψ))) :=
          map_smul _ _ _
      _ = (if negSet.card % 4 = 2 then (-1 : ℂ) else 1) • J (K_CLM ψ) := by rw [hk_self]

/-- Remark `\label{RQZZ}` (`L1588–1591`): when `K² = 1` and `K Γ = -Γ K` (`ε' = -1`), conjugation
by `K` negates the grading `Γ` and exchanges the chiral projections `p₊ = (1 + Γ)/2` and
`p₋ = (1 - Γ)/2`. -/
theorem odd_twist_exchanges_grading_subspaces {N : Type*} [Fintype N] [DecidableEq N]
    {K Γ : Matrix N N ℂ} (hKsq : K * K = 1) (hKΓ : K * Γ = -(Γ * K)) :
    let pPlus : Matrix N N ℂ := (2 : ℂ)⁻¹ • (1 + Γ)
    let pMinus : Matrix N N ℂ := (2 : ℂ)⁻¹ • (1 - Γ)
    K * Γ * K = -Γ ∧ K * pPlus * K = pMinus ∧ K * pMinus * K = pPlus := by
  intro pPlus pMinus
  have hKΓK : K * Γ * K = -Γ := by
    rw [hKΓ, Matrix.neg_mul, Matrix.mul_assoc, hKsq, Matrix.mul_one]
  refine ⟨hKΓK, ?_, ?_⟩
  · dsimp only [pPlus, pMinus]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, hKsq, hKΓK, ← sub_eq_add_neg]
  · dsimp only [pPlus, pMinus]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one, hKsq, hKΓK, sub_neg_eq_add]

end ExplicitTwistAndRel

end Papers.arxiv_2502_18105
