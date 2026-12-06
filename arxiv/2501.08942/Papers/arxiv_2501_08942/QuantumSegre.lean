module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Bazlov, Runyang Chen, "Quantum Segre
   maps via cocycle twists", arXiv:2501.08942 (v1), https://arxiv.org/abs/2501.08942v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2501_08942.QuantumProjectiveSpace

/-!
# Quantum Segre Maps via Cocycle Twists

This module formalizes Section 4.4 of Bazlov–Chen (`arXiv:2501.08942v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`): the quantum Segre map
`(s_{n, m})_μ : (𝒜^{(n+1)(m+1)-1})_{μ^f} →ₐ[F] (𝒜^n ⊗ 𝒜^m)_μ` (Definition 4.4) and its
uniqueness, the general `(q, q', α)` deformation matrix and map `𝒜^N_g →ₐ[F] 𝒜^n_q ⊗_α 𝒜^m_{q'}`,
Proposition 4.5 for factorizable cocycles `μ = ν × ξ` (identifying the pullback matrix with the
Kronecker product `q ⊗ₖ q'`, the codomain with `𝒜^n_q ⊗ 𝒜^m_{q'}`, and the map with the
Arici–Galuppi–Gateva-Ivanova noncommutative Segre map), and concrete non-degenerate `ℚ`-witnesses
covering both extreme cases `α = 1` and `q = q' = 1`.

## Main declarations

* `quantumSegreMap`, `quantumSegreMap_ofUntwisted_X`, `quantumSegreMap_unique`: The twisted
  Segre algebra homomorphism `(s_{n, m})_μ` (Definition 4.4).
* `generalQuantumSegreMatrix`, `generalQuantumSegreMatrix_all_ones`, `generalQuantumSegreMap`,
  `generalQuantumSegreMap_gen`: General `(q, q', α)` deformation matrix and twisted-tensor
  quantum Segre map `𝒜^N_g →ₐ[F] 𝒜^n_q ⊗_α 𝒜^m_{q'}`.
* `factorizableQuantumSegreMatrix_eq_kronecker`, `kroneckerMultAntisymMatrix`,
  `factorizableQuantumSegre_codomainEquiv`, `factorizableCanonicalCodomainEquiv`, `aggiSegreMap`,
  `factorizableQuantumSegre_coincides_AGGI`, `factorizableQuantumSegre_canonical_coincides_AGGI`:
  Proposition 4.5 (parts 1–3) for factorizable cocycles and coincidence with the AGGI map.
* `ratQuantumLineMatrix`, `extremeCaseA_noncommutative_witness`,
  `extremeCaseB_noncommutative_witness`: Non-degenerate `ℚ`-witnesses for both extreme cases.

## Source correspondence (`arXiv:2501.08942v1`)

* Definition 4.4 (`Segre_maps_via_twists.tex:870–882`) — `quantumSegreMap`,
  `quantumSegreMap_ofUntwisted_X`, `quantumSegreMap_unique`.
* Introduction display & extreme cases (a), (b) (`Segre_maps_via_twists.tex:190–205`) —
  `generalQuantumSegreMatrix`, `generalQuantumSegreMap`, `extremeCaseA_noncommutative_witness`,
  `extremeCaseB_noncommutative_witness`.
* Proposition 4.5 (1)–(3) (`Segre_maps_via_twists.tex:884–897`) —
  `factorizableQuantumSegreMatrix_eq_kronecker`, `factorizableQuantumSegre_codomainEquiv`,
  `aggiSegreMap`, `factorizableQuantumSegre_coincides_AGGI`.

## Formalization Notes

None.
-/

public section

open DirectSum TensorProduct MvPolynomial
open scoped Kronecker

namespace Papers.arxiv_2501_08942

/-! ### Quantum Segre maps and the factorizable / Kronecker-product case -/

section QuantumSegreMap

variable (F : Type*) [CommRing F]

/-- Linear reindexing equivalence `(Fin (n + 1) × Fin (m + 1)) ≃ Fin ((n + 1) * (m + 1))` via
`finProdFinEquiv` (lexicographic order `(i, j) ↦ i * (m + 1) + j`). -/
abbrev segreIndexEquiv (n m : ℕ) : Fin (n + 1) × Fin (m + 1) ≃ Fin ((n + 1) * (m + 1)) :=
  finProdFinEquiv

/-- The quantum Segre algebra homomorphism
`(𝒜^{(n+1)(m+1)-1})_{μ^f} →ₐ[F] (𝒜^n ⊗ 𝒜^m)_μ` obtained by twisting `classicalSegreMapFin F n m`
via `twistCompatibleAlgHom`. -/
@[expose] noncomputable def quantumSegreMap {n m : ℕ}
    (μ : MonoidTwoCocycle (FreeAbMonoid (Fin (n + 1)) × FreeAbMonoid (Fin (m + 1))) Fˣ) :
    CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
        (μ.comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1)))) →ₐ[F]
      CocycleTwist
        (tensorGrading (polyMultiGrading F (Fin (n + 1))) (polyMultiGrading F (Fin (m + 1)))) μ :=
  twistCompatibleAlgHom (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
    (tensorGrading (polyMultiGrading F (Fin (n + 1))) (polyMultiGrading F (Fin (m + 1))))
    (segreGradingHom (Fin (n + 1)) (Fin (m + 1)))
    (classicalSegreMapFin F n m)
    (classicalSegreMap_isGradeCompatible F (Fin (n + 1)) (Fin (m + 1))) μ

/-- On twisted generators `z_{ij}'`, `quantumSegreMap F μ` sends `ofUntwisted (X (i, j))` to
`ofUntwisted (X i ⊗ₜ X j)`. -/
@[simp, grind =]
theorem quantumSegreMap_ofUntwisted_X {n m : ℕ}
    (μ : MonoidTwoCocycle (FreeAbMonoid (Fin (n + 1)) × FreeAbMonoid (Fin (m + 1))) Fˣ)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    quantumSegreMap F μ (CocycleTwist.ofUntwisted (MvPolynomial.X (i, j))) =
      CocycleTwist.ofUntwisted
        ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) F) ⊗ₜ[F]
          (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) F)) := by
  simp [quantumSegreMap]

/-- `quantumSegreMap F μ` is the unique `F`-algebra homomorphism sending
`CocycleTwist.ofUntwisted (MvPolynomial.X (i, j))` to
`CocycleTwist.ofUntwisted (MvPolynomial.X i ⊗ₜ[F] MvPolynomial.X j)` for all `i, j`. -/
theorem quantumSegreMap_unique {n m : ℕ}
    (μ : MonoidTwoCocycle (FreeAbMonoid (Fin (n + 1)) × FreeAbMonoid (Fin (m + 1))) Fˣ)
    (ψ : CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
        (μ.comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1)))) →ₐ[F]
      CocycleTwist
        (tensorGrading (polyMultiGrading F (Fin (n + 1))) (polyMultiGrading F (Fin (m + 1)))) μ)
    (hψ : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
      ψ (CocycleTwist.ofUntwisted (MvPolynomial.X (i, j))) =
        CocycleTwist.ofUntwisted
          ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) F) ⊗ₜ[F]
            (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) F))) :
    ψ = quantumSegreMap F μ := by
  let L : MvPolynomial (Fin (n + 1) × Fin (m + 1)) F →ₗ[F]
      CocycleTwist
        (tensorGrading (polyMultiGrading F (Fin (n + 1))) (polyMultiGrading F (Fin (m + 1)))) μ :=
    ψ.toLinearMap ∘ₗ (twistLinearEquiv _ _).toLinearMap
  let R : MvPolynomial (Fin (n + 1) × Fin (m + 1)) F →ₗ[F]
      CocycleTwist
        (tensorGrading (polyMultiGrading F (Fin (n + 1))) (polyMultiGrading F (Fin (m + 1)))) μ :=
    (quantumSegreMap F μ).toLinearMap ∘ₗ (twistLinearEquiv _ _).toLinearMap
  suffices hLR : L = R from AlgHom.ext fun x ↦ congr($hLR x.toUntwisted)
  refine MvPolynomial.linearMap_ext fun d ↦ LinearMap.ext fun r ↦ ?_
  change ψ (CocycleTwist.ofUntwisted (MvPolynomial.monomial d r)) =
    quantumSegreMap F μ (CocycleTwist.ofUntwisted (MvPolynomial.monomial d r))
  have hsmul : MvPolynomial.monomial d r = r • MvPolynomial.monomial d 1 := by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, ofUntwisted_smul, map_smul, map_smul]
  congr 1
  clear hsmul r
  induction d using Finsupp.induction_linear with
  | zero =>
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1, ofUntwisted_one, map_one, map_one]
  | add d₁ d₂ ih₁ ih₂ =>
    have hd₁ := monomial_mem_polyMultiGrading F d₁ (1 : F)
    have hd₂ := monomial_mem_polyMultiGrading F d₂ (1 : F)
    have hmul :
        (CocycleTwist.ofUntwisted (MvPolynomial.monomial d₁ (1 : F)) :
          CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
            (μ.comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1))))) *
        CocycleTwist.ofUntwisted (MvPolynomial.monomial d₂ 1) =
        ((μ.comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1)))
            (Multiplicative.ofAdd (fun p ↦ d₁ p))
            (Multiplicative.ofAdd (fun p ↦ d₂ p)) : Fˣ) : F) •
          CocycleTwist.ofUntwisted (MvPolynomial.monomial (d₁ + d₂) 1) := by
      rw [ofUntwisted_mul_ofUntwisted hd₁ hd₂, MvPolynomial.monomial_mul_monomial, mul_one]
    let u : Fˣ := μ.comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1)))
      (Multiplicative.ofAdd (fun p ↦ d₁ p)) (Multiplicative.ofAdd (fun p ↦ d₂ p))
    have hinv : CocycleTwist.ofUntwisted (MvPolynomial.monomial (d₁ + d₂) (1 : F)) =
        ((u⁻¹ : Fˣ) : F) •
          ((CocycleTwist.ofUntwisted (MvPolynomial.monomial d₁ 1) :
              CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
                (μ.comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1))))) *
            CocycleTwist.ofUntwisted (MvPolynomial.monomial d₂ 1)) := by
      rw [hmul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [hinv, map_smul, map_smul, map_mul, map_mul, ih₁, ih₂]
  | single p k =>
    induction k with
    | zero =>
      rw [Finsupp.single_zero, MvPolynomial.monomial_zero', MvPolynomial.C_1,
        ofUntwisted_one, map_one, map_one]
    | succ k ihk =>
      have hadd : Finsupp.single p (k + 1) = Finsupp.single p k + Finsupp.single p 1 := by
        rw [← Finsupp.single_add]
      have hd₁ := monomial_mem_polyMultiGrading F (Finsupp.single p k) (1 : F)
      have hd₂ := monomial_mem_polyMultiGrading F (Finsupp.single p 1) (1 : F)
      have hmul :
          (CocycleTwist.ofUntwisted (MvPolynomial.monomial (Finsupp.single p k) (1 : F)) :
            CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
              (μ.comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1))))) *
          CocycleTwist.ofUntwisted (MvPolynomial.monomial (Finsupp.single p 1) 1) =
          ((μ.comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1)))
              (Multiplicative.ofAdd (fun q ↦ Finsupp.single p k q))
              (Multiplicative.ofAdd (fun q ↦ Finsupp.single p 1 q)) : Fˣ) : F) •
            CocycleTwist.ofUntwisted (MvPolynomial.monomial (Finsupp.single p (k + 1)) 1) := by
        rw [ofUntwisted_mul_ofUntwisted hd₁ hd₂, MvPolynomial.monomial_mul_monomial, mul_one,
          ← hadd]
      let u : Fˣ := μ.comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1)))
        (Multiplicative.ofAdd (fun q ↦ Finsupp.single p k q))
        (Multiplicative.ofAdd (fun q ↦ Finsupp.single p 1 q))
      have hinv :
          CocycleTwist.ofUntwisted (MvPolynomial.monomial (Finsupp.single p (k + 1)) (1 : F)) =
          ((u⁻¹ : Fˣ) : F) •
            ((CocycleTwist.ofUntwisted (MvPolynomial.monomial (Finsupp.single p k) 1) :
                CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
                  (μ.comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1))))) *
              CocycleTwist.ofUntwisted (MvPolynomial.monomial (Finsupp.single p 1) 1)) := by
        rw [hmul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      have hsingle1 : MvPolynomial.monomial (Finsupp.single p 1) (1 : F) = MvPolynomial.X p := by
        rw [← MvPolynomial.X_pow_eq_monomial, pow_one]
      rw [hinv, map_smul, map_smul, map_mul, map_mul, ihk, hsingle1, hψ p.1 p.2,
        quantumSegreMap_ofUntwisted_X]

/-! ### General `(q, q', α)` deformation matrix and quantum Segre map -/

/-- The multiplicatively antisymmetric matrix `g` on `Fin ((n + 1) * (m + 1))` associated to a
triple `(q, q', α)` (with `q : MultAntisymMatrix (Fin (n + 1)) Fˣ`,
`q' : MultAntisymMatrix (Fin (m + 1)) Fˣ`, and pairing matrix
`α : Matrix (Fin (n + 1)) (Fin (m + 1)) Fˣ`): on index pairs `(i, j)` and `(i', j')`,
`g_{(i, j), (i', j')} = q_{i i'} * q'_{j j'} * α_{i' j} / α_{i j'}` (matching the antisymmetrization
of `(matrixCocycle q × matrixCocycle q') * pairingRightCocycle α` pulled back along `f`). -/
@[expose] def generalQuantumSegreMatrix {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ)
    (α : Matrix (Fin (n + 1)) (Fin (m + 1)) Fˣ) :
    MultAntisymMatrix (Fin ((n + 1) * (m + 1))) Fˣ :=
  ⟨Matrix.of fun u v ↦
      let p₁ := finProdFinEquiv.symm u
      let p₂ := finProdFinEquiv.symm v
      q.1 p₁.1 p₂.1 * q'.1 p₁.2 p₂.2 * (α p₂.1 p₁.2 / α p₁.1 p₂.2),
    ⟨fun u ↦ by
      simp only [Matrix.of_apply, q.diag, q'.diag, one_mul, div_self'],
     fun u v ↦ by
      simp only [Matrix.of_apply]
      set p₁ := finProdFinEquiv.symm u
      set p₂ := finProdFinEquiv.symm v
      calc (q.1 p₁.1 p₂.1 * q'.1 p₁.2 p₂.2 * (α p₂.1 p₁.2 / α p₁.1 p₂.2)) *
            (q.1 p₂.1 p₁.1 * q'.1 p₂.2 p₁.2 * (α p₁.1 p₂.2 / α p₂.1 p₁.2))
          = (q.1 p₁.1 p₂.1 * q.1 p₂.1 p₁.1) * (q'.1 p₁.2 p₂.2 * q'.1 p₂.2 p₁.2) *
              ((α p₂.1 p₁.2 / α p₁.1 p₂.2) * (α p₁.1 p₂.2 / α p₂.1 p₁.2)) := by ac_rfl
        _ = 1 := by
            rw [q.mul_swap, q'.mul_swap, div_mul_div_comm, mul_comm (α p₂.1 p₁.2), div_self',
              one_mul, one_mul]⟩⟩

/-- Entry evaluation of `generalQuantumSegreMatrix` on `finProdFinEquiv (i, j)` and
`finProdFinEquiv (i', j')`. -/
@[simp, grind =]
theorem generalQuantumSegreMatrix_apply {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ)
    (α : Matrix (Fin (n + 1)) (Fin (m + 1)) Fˣ)
    (i i' : Fin (n + 1)) (j j' : Fin (m + 1)) :
    (generalQuantumSegreMatrix F q q' α).1 (finProdFinEquiv (i, j)) (finProdFinEquiv (i', j')) =
      q.1 i i' * q'.1 j j' * (α i' j / α i j') := by
  simp only [generalQuantumSegreMatrix, Matrix.of_apply, Equiv.symm_apply_apply]

/-- When `α` is the all-ones matrix, `generalQuantumSegreMatrix F q q' 1` is precisely the
Kronecker product `q ⊗ₖ q'` (reindexed via `finProdFinEquiv`). -/
theorem generalQuantumSegreMatrix_all_ones {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ) :
    (generalQuantumSegreMatrix F q q' (Matrix.of fun _ _ ↦ (1 : Fˣ))).1 =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (q.1 ⊗ₖ q'.1) := by
  ext u v
  rcases finProdFinEquiv.surjective u with ⟨⟨i, j⟩, rfl⟩
  rcases finProdFinEquiv.surjective v with ⟨⟨i', j'⟩, rfl⟩
  simp [Matrix.reindex_apply, Matrix.submatrix_apply]

/-- The general noncommutative Segre algebra homomorphism `𝒜^N_g →ₐ[F] 𝒜^n_q ⊗_α 𝒜^m_{q'}`
for a pair of multiplicatively antisymmetric matrices `(q, q')` and pairing matrix `α`, mapping
the generator `X_{ij}` to `gen q.1 i ⊗_α gen q'.1 j`. -/
@[expose] noncomputable def generalQuantumSegreMap {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ)
    (α : Matrix (Fin (n + 1)) (Fin (m + 1)) Fˣ) :
    QuantumProjectiveSpace F
        ((generalQuantumSegreMatrix F q q' α).1.submatrix
          (Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))))
          (Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))))) →ₐ[F]
      TwistedTensorProduct (QuantumProjectiveSpace.multiGrading q.2)
        (QuantumProjectiveSpace.multiGrading q'.2)
        (matrixToBimultPairingEquiv (Fin (n + 1)) (Fin (m + 1)) Fˣ α) :=
  QuantumProjectiveSpace.lift
    (fun k ↦
      let p := finProdFinEquiv.symm
        (Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))) k)
      TwistedTensorProduct.tmul (QuantumProjectiveSpace.multiGrading q.2)
        (QuantumProjectiveSpace.multiGrading q'.2)
        (matrixToBimultPairingEquiv (Fin (n + 1)) (Fin (m + 1)) Fˣ α)
        (QuantumProjectiveSpace.gen q.1 p.1) (QuantumProjectiveSpace.gen q'.1 p.2))
    (fun k₁ k₂ _ ↦ by
      set u₁ := Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))) k₁
      set u₂ := Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))) k₂
      set p₁ := finProdFinEquiv.symm u₁
      set p₂ := finProdFinEquiv.symm u₂
      have hp₁_x := QuantumProjectiveSpace.gen_mem_multiGrading q.2 p₁.1
      have hp₂_x := QuantumProjectiveSpace.gen_mem_multiGrading q.2 p₂.1
      have hp₁_y := QuantumProjectiveSpace.gen_mem_multiGrading q'.2 p₁.2
      have hp₂_y := QuantumProjectiveSpace.gen_mem_multiGrading q'.2 p₂.2
      rw [TwistedTensorProduct.tmul_mul_tmul _ _ _ _ _ hp₁_x hp₂_y,
        TwistedTensorProduct.tmul_mul_tmul _ _ _ _ _ hp₂_x hp₁_y,
        QuantumProjectiveSpace.gen_mul_comm q.2 p₁.1 p₂.1,
        QuantumProjectiveSpace.gen_mul_comm q'.2 p₁.2 p₂.2,
        TwistedTensorProduct.smul_tmul, TwistedTensorProduct.tmul_smul,
        smul_smul, smul_smul, smul_smul]
      have hpair₁ : matrixToBimultPairingEquiv (Fin (n + 1)) (Fin (m + 1)) Fˣ α
          (freeAbGen p₁.1) (freeAbGen p₂.2) = α p₁.1 p₂.2 :=
        matrixToBimultPairingEquiv_freeAbGen _ _ _
      have hpair₂ : matrixToBimultPairingEquiv (Fin (n + 1)) (Fin (m + 1)) Fˣ α
          (freeAbGen p₂.1) (freeAbGen p₁.2) = α p₂.1 p₁.2 :=
        matrixToBimultPairingEquiv_freeAbGen _ _ _
      rw [hpair₁, hpair₂]
      congr 1
      have hu : (((generalQuantumSegreMatrix F q q' α).1 u₂ u₁ : Fˣ) * (α p₂.1 p₁.2 : Fˣ)) =
          α p₁.1 p₂.2 * (q.1 p₂.1 p₁.1 * q'.1 p₂.2 p₁.2) := by
        simp only [generalQuantumSegreMatrix, Matrix.of_apply]
        change (q.1 p₂.1 p₁.1 * q'.1 p₂.2 p₁.2 * (α p₁.1 p₂.2 / α p₂.1 p₁.2)) * α p₂.1 p₁.2 =
          α p₁.1 p₂.2 * (q.1 p₂.1 p₁.1 * q'.1 p₂.2 p₁.2)
        rw [mul_assoc, div_mul_cancel, mul_comm (α p₁.1 p₂.2)]
      simpa only [Matrix.submatrix_apply, Units.val_mul, mul_assoc] using
        congrArg (Units.val : Fˣ → F) hu.symm)

/-- On generators indexed by `(i, j)`, `generalQuantumSegreMap` sends `gen _ (cast (i, j))` to
`gen q i ⊗_α gen q' j`. -/
theorem generalQuantumSegreMap_gen {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ)
    (α : Matrix (Fin (n + 1)) (Fin (m + 1)) Fˣ)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    generalQuantumSegreMap F q q' α
        (QuantumProjectiveSpace.gen _
          (Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm
            (finProdFinEquiv (i, j)))) =
      TwistedTensorProduct.tmul (QuantumProjectiveSpace.multiGrading q.2)
        (QuantumProjectiveSpace.multiGrading q'.2)
        (matrixToBimultPairingEquiv (Fin (n + 1)) (Fin (m + 1)) Fˣ α)
        (QuantumProjectiveSpace.gen q.1 i) (QuantumProjectiveSpace.gen q'.1 j) := by
  have hcast : Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m)))
      (Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm
        (finProdFinEquiv (i, j))) = finProdFinEquiv (i, j) := by
    ext; rfl
  simp only [generalQuantumSegreMap, QuantumProjectiveSpace.lift_gen, hcast,
    Equiv.symm_apply_apply]

/-! ### Factorizable cocycle case, Kronecker product, and AGGI coincidence -/

/-- Reindexing equivalence `FreeAbMonoid (Fin (n + 1) × Fin (m + 1)) ≃*
FreeAbMonoid (Fin ((n + 1) * (m + 1)))` induced by `finProdFinEquiv`. -/
@[expose] def segreFreeAbEquiv (n m : ℕ) :
    FreeAbMonoid (Fin (n + 1) × Fin (m + 1)) ≃* FreeAbMonoid (Fin ((n + 1) * (m + 1))) :=
  freeAbMonoidCongr finProdFinEquiv

/-- Reindexing equivalence of polynomial rings `F[z_{ij}] ≃ₐ[F] F[z_0, ..., z_N]` with
`N = (n + 1)(m + 1) - 1`. -/
@[expose] noncomputable def segrePolyRenameEquiv (n m : ℕ) :
    MvPolynomial (Fin (n + 1) × Fin (m + 1)) F ≃ₐ[F]
      MvPolynomial (Fin (((n + 1) * (m + 1) - 1) + 1)) F :=
  MvPolynomial.renameEquiv F
    (finProdFinEquiv.trans
      (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm))

/-- For a factorizable cocycle `μ = cocycleProd ν ξ` on `ℕ^{n+1} × ℕ^{m+1}` where `ν`
corresponds to `q` and `ξ` corresponds to `q'` via `matrixToCohomologyFinEquiv`, the pullback
cocycle `μ^f` on `ℕ^{(n+1)(m+1)}` corresponds to the Kronecker product matrix `q ⊗ₖ q'`
(reindexed along `finProdFinEquiv`). -/
theorem factorizableQuantumSegreMatrix_eq_kronecker {n m : ℕ}
    (ν : MonoidTwoCocycle (FreeAbMonoid (Fin (n + 1))) Fˣ)
    (ξ : MonoidTwoCocycle (FreeAbMonoid (Fin (m + 1))) Fˣ)
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ)
    (hν : matrixToCohomologyFinEquiv (n + 1) Fˣ q = cohomologyMk ν)
    (hξ : matrixToCohomologyFinEquiv (m + 1) Fˣ q' = cohomologyMk ξ) :
    ((matrixToCohomologyFinEquiv ((n + 1) * (m + 1)) Fˣ).symm
        ((secondCohomologyCongr (segreFreeAbEquiv n m)).symm
          (cohomologyMk ((cocycleProd ν ξ).comap
            (segreGradingHom (Fin (n + 1)) (Fin (m + 1))))))).1 =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (q.1 ⊗ₖ q'.1) := by
  have hβν : ∀ i i' : Fin (n + 1), antisymMap ν (freeAbGen i) (freeAbGen i') = q.1 i i' := by
    intro i i'
    have h := congrArg (fun c ↦ antisymCohomologyHom c (freeAbGen i) (freeAbGen i')) hν
    rw [matrixToCohomologyFinEquiv_apply, antisymCohomologyHom_mk, antisymCohomologyHom_mk,
      antisymMap_matrixCocycle_freeAbGen q.2] at h
    exact h.symm
  have hβξ : ∀ j j' : Fin (m + 1), antisymMap ξ (freeAbGen j) (freeAbGen j') = q'.1 j j' := by
    intro j j'
    have h := congrArg (fun c ↦ antisymCohomologyHom c (freeAbGen j) (freeAbGen j')) hξ
    rw [matrixToCohomologyFinEquiv_apply, antisymCohomologyHom_mk, antisymCohomologyHom_mk,
      antisymMap_matrixCocycle_freeAbGen q'.2] at h
    exact h.symm
  ext u v
  rcases finProdFinEquiv.surjective u with ⟨⟨i, j⟩, rfl⟩
  rcases finProdFinEquiv.surjective v with ⟨⟨i', j'⟩, rfl⟩
  rw [matrixToCohomologyFinEquiv_symm_val_apply, secondCohomologyCongr_symm_mk,
    antisymCohomologyHom_mk, antisymMap_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.kronecker_apply]
  simp only [Equiv.symm_apply_apply, MonoidTwoCocycle.comap_apply, MulEquiv.coe_toMonoidHom]
  have hsymm_gen : ∀ a b,
      (segreFreeAbEquiv n m).symm (freeAbGen (finProdFinEquiv (a, b))) = freeAbGen (a, b) := by
    intro a b
    rw [segreFreeAbEquiv, freeAbMonoidCongr_symm, freeAbMonoidCongr_freeAbGen,
      Equiv.symm_apply_apply]
  rw [hsymm_gen i j, hsymm_gen i' j', segreGradingHom_freeAbGen, segreGradingHom_freeAbGen,
    cocycleProd_apply, cocycleProd_apply, mul_div_mul_comm]
  rw [← antisymMap_apply ν, ← antisymMap_apply ξ, hβν i i', hβξ j j']

/-- The Kronecker product `q ⊗ₖ q'` reindexed onto `Fin (((n + 1) * (m + 1) - 1) + 1)` is a
multiplicatively antisymmetric matrix. -/
@[expose] def kroneckerMultAntisymMatrix {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ) :
    MultAntisymMatrix (Fin (((n + 1) * (m + 1) - 1) + 1)) Fˣ :=
  let e := finProdFinEquiv.trans
    (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm)
  ⟨Matrix.reindex e e (q.1 ⊗ₖ q'.1),
    ⟨fun k ↦ by
      simp [Matrix.reindex_apply, Matrix.submatrix_apply],
     fun k₁ k₂ ↦ by
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
      calc (q.1 (e.symm k₁).1 (e.symm k₂).1 * q'.1 (e.symm k₁).2 (e.symm k₂).2) *
            (q.1 (e.symm k₂).1 (e.symm k₁).1 * q'.1 (e.symm k₂).2 (e.symm k₁).2)
          = (q.1 (e.symm k₁).1 (e.symm k₂).1 * q.1 (e.symm k₂).1 (e.symm k₁).1) *
              (q'.1 (e.symm k₁).2 (e.symm k₂).2 * q'.1 (e.symm k₂).2 (e.symm k₁).2) := by ac_rfl
        _ = 1 := by rw [q.mul_swap, q'.mul_swap, mul_one]⟩⟩

/-- For a factorizable cocycle `μ = cocycleProd ν ξ` with `ν` and `ξ` corresponding to `q` and `q'`
respectively via `matrixToCohomologyFinEquiv`, the twisted tensor product `(𝒜^n ⊗ 𝒜^m)_μ` is
isomorphic as an `F`-algebra to the tensor product
`QuantumProjectiveSpace F q.1 ⊗[F] QuantumProjectiveSpace F q'.1`. -/
theorem factorizableQuantumSegre_codomainEquiv {n m : ℕ}
    (ν : MonoidTwoCocycle (FreeAbMonoid (Fin (n + 1))) Fˣ)
    (ξ : MonoidTwoCocycle (FreeAbMonoid (Fin (m + 1))) Fˣ)
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ)
    (hν : matrixToCohomologyFinEquiv (n + 1) Fˣ q = cohomologyMk ν)
    (hξ : matrixToCohomologyFinEquiv (m + 1) Fˣ q' = cohomologyMk ξ) :
    Nonempty
      (CocycleTwist
          (tensorGrading (polyMultiGrading F (Fin (n + 1))) (polyMultiGrading F (Fin (m + 1))))
          (cocycleProd ν ξ) ≃ₐ[F]
        QuantumProjectiveSpace F q.1 ⊗[F] QuantumProjectiveSpace F q'.1) := by
  have hcoh_ν : IsCohomologous ν (matrixCocycle q.1) := hν.symm
  have hcoh_ξ : IsCohomologous ξ (matrixCocycle q'.1) := hξ.symm
  obtain ⟨eν⟩ := nonempty_gradedAlgEquiv_of_isCohomologous (polyMultiGrading F (Fin (n + 1))) hcoh_ν
  obtain ⟨eξ⟩ := nonempty_gradedAlgEquiv_of_isCohomologous (polyMultiGrading F (Fin (m + 1))) hcoh_ξ
  let e₁ := (cocycleTwistProdGradedAlgEquiv (polyMultiGrading F (Fin (n + 1)))
    (polyMultiGrading F (Fin (m + 1))) ν ξ).toAlgEquiv
  let e₂ := Algebra.TensorProduct.congr
    (eν.toAlgEquiv.trans (QuantumProjectiveSpace.twistAlgEquiv q.2).symm)
    (eξ.toAlgEquiv.trans (QuantumProjectiveSpace.twistAlgEquiv q'.2).symm)
  exact ⟨e₁.trans e₂⟩

/-- Explicit generator-preserving isomorphism `(𝒜^n ⊗ 𝒜^m)_{μ_q × μ_{q'}} ≃ₐ[F] 𝒜^n_q ⊗ 𝒜^m_{q'}`
for the canonical upper-triangular cocycle representatives `μ_q` and `μ_{q'}`. -/
@[expose]
noncomputable def factorizableCanonicalCodomainEquiv {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ) :
    CocycleTwist
        (tensorGrading (polyMultiGrading F (Fin (n + 1))) (polyMultiGrading F (Fin (m + 1))))
        (cocycleProd (matrixCocycle q.1) (matrixCocycle q'.1)) ≃ₐ[F]
      QuantumProjectiveSpace F q.1 ⊗[F] QuantumProjectiveSpace F q'.1 :=
  (cocycleTwistProdGradedAlgEquiv (polyMultiGrading F (Fin (n + 1)))
    (polyMultiGrading F (Fin (m + 1))) (matrixCocycle q.1) (matrixCocycle q'.1)).toAlgEquiv.trans
    (Algebra.TensorProduct.congr
      (QuantumProjectiveSpace.twistAlgEquiv q.2).symm
      (QuantumProjectiveSpace.twistAlgEquiv q'.2).symm)

/-- Evaluation of `factorizableCanonicalCodomainEquiv` on `ofUntwisted (X i ⊗ₜ X j)`. -/
@[simp, grind =]
theorem factorizableCanonicalCodomainEquiv_X_tmul_X {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    factorizableCanonicalCodomainEquiv F q q'
        (CocycleTwist.ofUntwisted
          ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) F) ⊗ₜ[F]
            (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) F))) =
      QuantumProjectiveSpace.gen q.1 i ⊗ₜ[F] QuantumProjectiveSpace.gen q'.1 j := by
  simp [factorizableCanonicalCodomainEquiv]

/-- The Arici–Galuppi–Gateva-Ivanova noncommutative Segre algebra homomorphism
`𝒜^N_{q ⊗ₖ q'} →ₐ[F] 𝒜^n_q ⊗[F] 𝒜^m_{q'}` sending `X_{(i, j)} ↦ X_i ⊗ₜ Y_j`. -/
@[expose] noncomputable def aggiSegreMap {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ) :
    QuantumProjectiveSpace F (kroneckerMultAntisymMatrix F q q').1 →ₐ[F]
      QuantumProjectiveSpace F q.1 ⊗[F] QuantumProjectiveSpace F q'.1 :=
  let e := finProdFinEquiv.trans
    (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm)
  QuantumProjectiveSpace.lift
    (fun k ↦ QuantumProjectiveSpace.gen q.1 (e.symm k).1 ⊗ₜ[F]
      QuantumProjectiveSpace.gen q'.1 (e.symm k).2)
    (fun k₁ k₂ _ ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        QuantumProjectiveSpace.gen_mul_comm q.2 (e.symm k₁).1 (e.symm k₂).1,
        QuantumProjectiveSpace.gen_mul_comm q'.2 (e.symm k₁).2 (e.symm k₂).2,
        TensorProduct.smul_tmul', TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]
      congr 1
      have hsc : ((q'.1 (e.symm k₂).2 (e.symm k₁).2 : F) * (q.1 (e.symm k₂).1 (e.symm k₁).1 : F)) =
          ((kroneckerMultAntisymMatrix F q q').1 k₂ k₁ : F) := by
        change ((q'.1 (e.symm k₂).2 (e.symm k₁).2 : F) * (q.1 (e.symm k₂).1 (e.symm k₁).1 : F)) =
          (((q.1 (e.symm k₂).1 (e.symm k₁).1 * q'.1 (e.symm k₂).2 (e.symm k₁).2 : Fˣ) : F))
        rw [Units.val_mul, mul_comm]
      rw [hsc])

/-- `aggiSegreMap` sends the generator indexed by `(i, j)` to `gen q i ⊗ₜ gen q' j`. -/
theorem aggiSegreMap_gen {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ)
    (i : Fin (n + 1)) (j : Fin (m + 1)) :
    aggiSegreMap F q q'
        (QuantumProjectiveSpace.gen _
          (Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm
            (finProdFinEquiv (i, j)))) =
      QuantumProjectiveSpace.gen q.1 i ⊗ₜ[F] QuantumProjectiveSpace.gen q'.1 j := by
  have hcast : Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m)))
      (Fin.cast (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm
        (finProdFinEquiv (i, j))) = finProdFinEquiv (i, j) := by
    ext; rfl
  simp only [aggiSegreMap, QuantumProjectiveSpace.lift_gen, Equiv.symm_trans_apply,
    finCongr_symm, finCongr_apply, hcast, Equiv.symm_apply_apply]

/-- Grade-compatibility of the polynomial rename equivalence `segrePolyRenameEquiv F n m` with the
reindexing isomorphism of free abelian monoids `Fin (n+1) × Fin (m+1) ≃ Fin (N+1)`. -/
private lemma segrePolyRenameEquiv_isGradeCompatible (n m : ℕ) :
    let e := finProdFinEquiv.trans
      (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm)
    IsGradeCompatible (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
      (polyMultiGrading F (Fin (((n + 1) * (m + 1) - 1) + 1)))
      (freeAbMonoidCongr e).toMonoidHom (segrePolyRenameEquiv F n m).toAlgHom := by
  intro e x P hP
  rw [eq_monomial_of_mem_polyMultiGrading F hP, segrePolyRenameEquiv,
    AlgEquiv.coe_toAlgHom, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_monomial]
  have hdeg : Multiplicative.ofAdd
      (fun k ↦ ((Finsupp.equivFunOnFinite.symm x.toAdd).mapDomain e) k) =
      (freeAbMonoidCongr e).toMonoidHom x := by
    apply Multiplicative.toAdd.injective
    ext k
    change ((Finsupp.equivFunOnFinite.symm x.toAdd).mapDomain e) k = (freeAbMonoidCongr e x).toAdd k
    rw [toAdd_freeAbMonoidCongr]
    simp [Finsupp.mapDomain_equiv_apply]
  rw [← hdeg]
  exact monomial_mem_polyMultiGrading F _ _

/-- For a factorizable cocycle `μ = cocycleProd ν ξ` with `ν` and `ξ` corresponding to `q` and
`q'`, there exist generator-preserving `F`-algebra isomorphisms identifying the domain `(𝒜^N)_{μ^f}`
with `𝒜^N_{q ⊗ₖ q'}` and the codomain `(𝒜^n ⊗ 𝒜^m)_μ` with `𝒜^n_q ⊗ 𝒜^m_{q'}` under which
`quantumSegreMap F (cocycleProd ν ξ)` coincides strictly with `aggiSegreMap F q q'`. -/
theorem factorizableQuantumSegre_coincides_AGGI {n m : ℕ}
    (ν : MonoidTwoCocycle (FreeAbMonoid (Fin (n + 1))) Fˣ)
    (ξ : MonoidTwoCocycle (FreeAbMonoid (Fin (m + 1))) Fˣ)
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ)
    (hν : matrixToCohomologyFinEquiv (n + 1) Fˣ q = cohomologyMk ν)
    (hξ : matrixToCohomologyFinEquiv (m + 1) Fˣ q' = cohomologyMk ξ) :
    let e := finProdFinEquiv.trans
      (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm)
    ∃ (Φ_dom : QuantumProjectiveSpace F (kroneckerMultAntisymMatrix F q q').1 ≃ₐ[F]
          CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
            ((cocycleProd ν ξ).comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1)))))
      (Φ_cod : CocycleTwist
          (tensorGrading (polyMultiGrading F (Fin (n + 1))) (polyMultiGrading F (Fin (m + 1))))
          (cocycleProd ν ξ) ≃ₐ[F]
        QuantumProjectiveSpace F q.1 ⊗[F] QuantumProjectiveSpace F q'.1),
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
        Φ_dom (QuantumProjectiveSpace.gen _ (e (i, j))) =
          CocycleTwist.ofUntwisted (MvPolynomial.X (i, j))) ∧
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
        Φ_cod (CocycleTwist.ofUntwisted
            ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) F) ⊗ₜ[F]
              (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) F))) =
          QuantumProjectiveSpace.gen q.1 i ⊗ₜ[F] QuantumProjectiveSpace.gen q'.1 j) ∧
      Φ_cod.toAlgHom.comp ((quantumSegreMap F (cocycleProd ν ξ)).comp Φ_dom.toAlgHom) =
        aggiSegreMap F q q' := by
  intro e
  have hcoh_ν : IsCohomologous ν (matrixCocycle q.1) := hν.symm
  have hcoh_ξ : IsCohomologous ξ (matrixCocycle q'.1) := hξ.symm
  obtain ⟨h₁, _, hh₁_gen, hh₁_eq⟩ := exists_coboundary_gen_eq_one_of_isCohomologous hcoh_ν
  obtain ⟨h₂, _, hh₂_gen, hh₂_eq⟩ := exists_coboundary_gen_eq_one_of_isCohomologous hcoh_ξ
  have hh₁ : ∀ x y, ν x y = (h₁ x * h₁ y / h₁ (x * y)) * matrixCocycle q.1 x y := fun x y ↦ by
    simpa [coboundary_apply] using congrFun₂ (congrArg MonoidTwoCocycle.toFun hh₁_eq) x y
  have hh₂ : ∀ x y, ξ x y = (h₂ x * h₂ y / h₂ (x * y)) * matrixCocycle q'.1 x y := fun x y ↦ by
    simpa [coboundary_apply] using congrFun₂ (congrArg MonoidTwoCocycle.toFun hh₂_eq) x y
  let eν := coboundaryGradedAlgEquiv (polyMultiGrading F (Fin (n + 1))) h₁ hh₁
  let eξ := coboundaryGradedAlgEquiv (polyMultiGrading F (Fin (m + 1))) h₂ hh₂
  let Φ_cod : CocycleTwist
      (tensorGrading (polyMultiGrading F (Fin (n + 1))) (polyMultiGrading F (Fin (m + 1))))
      (cocycleProd ν ξ) ≃ₐ[F]
    QuantumProjectiveSpace F q.1 ⊗[F] QuantumProjectiveSpace F q'.1 :=
    (cocycleTwistProdGradedAlgEquiv (polyMultiGrading F (Fin (n + 1)))
      (polyMultiGrading F (Fin (m + 1))) ν ξ).toAlgEquiv.trans
      (Algebra.TensorProduct.congr
        (eν.toAlgEquiv.trans (QuantumProjectiveSpace.twistAlgEquiv q.2).symm)
        (eξ.toAlgEquiv.trans (QuantumProjectiveSpace.twistAlgEquiv q'.2).symm))
  have hΦ_cod : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
      Φ_cod (CocycleTwist.ofUntwisted
          ((MvPolynomial.X i : MvPolynomial (Fin (n + 1)) F) ⊗ₜ[F]
            (MvPolynomial.X j : MvPolynomial (Fin (m + 1)) F))) =
        QuantumProjectiveSpace.gen q.1 i ⊗ₜ[F] QuantumProjectiveSpace.gen q'.1 j := by
    intro i j
    simp only [Φ_cod, AlgEquiv.trans_apply, GradedAlgEquiv.coe_toAlgEquiv,
      cocycleTwistProdGradedAlgEquiv_ofUntwisted_tmul]
    change ((eν.toAlgEquiv.trans (QuantumProjectiveSpace.twistAlgEquiv q.2).symm)
        (CocycleTwist.ofUntwisted (MvPolynomial.X i))) ⊗ₜ[F]
      ((eξ.toAlgEquiv.trans (QuantumProjectiveSpace.twistAlgEquiv q'.2).symm)
        (CocycleTwist.ofUntwisted (MvPolynomial.X j))) = _
    simp only [AlgEquiv.trans_apply, GradedAlgEquiv.coe_toAlgEquiv]
    have hxi : eν (CocycleTwist.ofUntwisted (MvPolynomial.X i)) =
        CocycleTwist.ofUntwisted (MvPolynomial.X i) := by
      rw [coboundaryGradedAlgEquiv_ofUntwisted h₁ hh₁ (X_mem_polyMultiGrading F i),
        hh₁_gen i, Units.val_one, one_smul]
    have hyj : eξ (CocycleTwist.ofUntwisted (MvPolynomial.X j)) =
        CocycleTwist.ofUntwisted (MvPolynomial.X j) := by
      rw [coboundaryGradedAlgEquiv_ofUntwisted h₂ hh₂ (X_mem_polyMultiGrading F j),
        hh₂_gen j, Units.val_one, one_smul]
    rw [hxi, hyj, QuantumProjectiveSpace.twistAlgEquiv_symm_ofUntwisted_X,
      QuantumProjectiveSpace.twistAlgEquiv_symm_ofUntwisted_X]
  let μ_pull := (cocycleProd ν ξ).comap (segreGradingHom (Fin (n + 1)) (Fin (m + 1)))
  let μ_ren := μ_pull.comap (freeAbMonoidCongr e).symm.toMonoidHom
  have hcoh_dom : IsCohomologous (matrixCocycle (kroneckerMultAntisymMatrix F q q').1) μ_ren := by
    have hmat := factorizableQuantumSegreMatrix_eq_kronecker F ν ξ q q' hν hξ
    have hβ_eq : antisymCohomologyHom
          (cohomologyMk (matrixCocycle (kroneckerMultAntisymMatrix F q q').1)) =
        antisymCohomologyHom (cohomologyMk μ_ren) := by
      refine antisymPairing_freeAbMonoid_ext fun k₁ k₂ ↦ ?_
      rw [antisymCohomologyHom_mk, antisymCohomologyHom_mk,
        antisymMap_matrixCocycle_freeAbGen (kroneckerMultAntisymMatrix F q q').2 k₁ k₂]
      let c := finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm
      have hsub := congrFun₂ hmat (c.symm k₁) (c.symm k₂)
      rw [matrixToCohomologyFinEquiv_symm_val_apply, secondCohomologyCongr_symm_mk,
        antisymCohomologyHom_mk] at hsub
      have hsymm : ∀ k, (freeAbMonoidCongr e).symm (freeAbGen k) =
          (segreFreeAbEquiv n m).symm (freeAbGen (c.symm k)) := by
        intro k
        rw [freeAbMonoidCongr_symm, freeAbMonoidCongr_freeAbGen,
          segreFreeAbEquiv, freeAbMonoidCongr_symm, freeAbMonoidCongr_freeAbGen]
        rfl
      have hleft : (kroneckerMultAntisymMatrix F q q').1 k₁ k₂ =
          (Matrix.reindex finProdFinEquiv finProdFinEquiv (q.1 ⊗ₖ q'.1))
            (c.symm k₁) (c.symm k₂) := rfl
      rw [hleft, ← hsub, antisymMap_apply, antisymMap_apply]
      simp only [μ_ren, μ_pull, MonoidTwoCocycle.comap_apply, MulEquiv.coe_toMonoidHom, hsymm]
    exact (antisymCohomologyHom_bijective _ _).1 hβ_eq
  obtain ⟨h₃, _, hh₃_gen, hh₃_eq⟩ := exists_coboundary_gen_eq_one_of_isCohomologous hcoh_dom
  have hh₃ : ∀ x y, matrixCocycle (kroneckerMultAntisymMatrix F q q').1 x y =
      (h₃ x * h₃ y / h₃ (x * y)) * μ_ren x y := fun x y ↦ by
    simpa [coboundary_apply] using congrFun₂ (congrArg MonoidTwoCocycle.toFun hh₃_eq) x y
  let e_cob := coboundaryGradedAlgEquiv
    (polyMultiGrading F (Fin (((n + 1) * (m + 1) - 1) + 1))) h₃ hh₃
  let e_ren_bwd : CocycleTwist (polyMultiGrading F (Fin (((n + 1) * (m + 1) - 1) + 1))) μ_ren →ₐ[F]
      CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1))) μ_pull :=
    twistCompatibleAlgHom
      (polyMultiGrading F (Fin (((n + 1) * (m + 1) - 1) + 1)))
      (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
      (freeAbMonoidCongr e).symm.toMonoidHom
      (segrePolyRenameEquiv F n m).symm.toAlgHom
      (by
        intro x P hP
        rw [eq_monomial_of_mem_polyMultiGrading F hP, segrePolyRenameEquiv,
          AlgEquiv.coe_toAlgHom, MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply,
          MvPolynomial.rename_monomial]
        have hdeg : Multiplicative.ofAdd
            (fun p ↦ ((Finsupp.equivFunOnFinite.symm x.toAdd).mapDomain e.symm) p) =
            (freeAbMonoidCongr e).symm.toMonoidHom x := by
          apply Multiplicative.toAdd.injective
          ext p
          change ((Finsupp.equivFunOnFinite.symm x.toAdd).mapDomain e.symm) p =
            ((freeAbMonoidCongr e).symm x).toAdd p
          rw [freeAbMonoidCongr_symm, toAdd_freeAbMonoidCongr]
          simp [Finsupp.mapDomain_equiv_apply]
        rw [← hdeg]
        exact monomial_mem_polyMultiGrading F _ _) μ_pull
  have he_ren_bij : Function.Bijective e_ren_bwd := by
    constructor
    · intro x y h
      apply CocycleTwist.ext
      exact (segrePolyRenameEquiv F n m).symm.injective (congrArg CocycleTwist.toUntwisted h)
    · intro y
      refine ⟨CocycleTwist.ofUntwisted (segrePolyRenameEquiv F n m y.toUntwisted), ?_⟩
      apply CocycleTwist.ext
      exact (segrePolyRenameEquiv F n m).symm_apply_apply y.toUntwisted
  let e_ren_eq :
      CocycleTwist (polyMultiGrading F (Fin (((n + 1) * (m + 1) - 1) + 1))) μ_ren ≃ₐ[F]
        CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1))) μ_pull :=
    AlgEquiv.ofBijective e_ren_bwd he_ren_bij
  let Φ_dom : QuantumProjectiveSpace F (kroneckerMultAntisymMatrix F q q').1 ≃ₐ[F]
      CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1))) μ_pull :=
    ((QuantumProjectiveSpace.twistAlgEquiv (kroneckerMultAntisymMatrix F q q').2).trans
      e_cob.toAlgEquiv).trans e_ren_eq
  have hΦ_dom : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
      Φ_dom (QuantumProjectiveSpace.gen _ (e (i, j))) =
        CocycleTwist.ofUntwisted (MvPolynomial.X (i, j)) := by
    intro i j
    simp only [Φ_dom, AlgEquiv.trans_apply, GradedAlgEquiv.coe_toAlgEquiv,
      QuantumProjectiveSpace.twistAlgEquiv_gen]
    rw [coboundaryGradedAlgEquiv_ofUntwisted h₃ hh₃ (X_mem_polyMultiGrading F (e (i, j))),
      hh₃_gen (e (i, j)), Units.val_one, one_smul]
    change e_ren_bwd (CocycleTwist.ofUntwisted (MvPolynomial.X (e (i, j)))) = _
    apply CocycleTwist.ext
    change (segrePolyRenameEquiv F n m).symm (MvPolynomial.X (e (i, j))) = MvPolynomial.X (i, j)
    simp only [segrePolyRenameEquiv, MvPolynomial.renameEquiv_symm, MvPolynomial.renameEquiv_apply,
      MvPolynomial.rename_X, e, Equiv.symm_apply_apply]
  refine ⟨Φ_dom, Φ_cod, hΦ_dom, hΦ_cod, ?_⟩
  refine QuantumProjectiveSpace.algHom_ext fun k ↦ ?_
  rcases e.surjective k with ⟨⟨i, j⟩, rfl⟩
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hΦ_dom i j,
    quantumSegreMap_ofUntwisted_X, hΦ_cod i j]
  exact (aggiSegreMap_gen F q q' i j).symm

/-- Canonical representative form for factorizable quantum Segre maps: for `μ = μ_q × μ_{q'}`,
`quantumSegreMap F (cocycleProd (matrixCocycle q.1) (matrixCocycle q'.1))` identifies directly with
`aggiSegreMap F q q'`. -/
theorem factorizableQuantumSegre_canonical_coincides_AGGI {n m : ℕ}
    (q : MultAntisymMatrix (Fin (n + 1)) Fˣ)
    (q' : MultAntisymMatrix (Fin (m + 1)) Fˣ) :
    let e := finProdFinEquiv.trans
      (finCongr (Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos n) (Nat.succ_pos m))).symm)
    ∃ (Φ_dom : QuantumProjectiveSpace F (kroneckerMultAntisymMatrix F q q').1 ≃ₐ[F]
          CocycleTwist (polyMultiGrading F (Fin (n + 1) × Fin (m + 1)))
            ((cocycleProd (matrixCocycle q.1) (matrixCocycle q'.1)).comap
              (segreGradingHom (Fin (n + 1)) (Fin (m + 1))))),
      (∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
        Φ_dom (QuantumProjectiveSpace.gen _ (e (i, j))) =
          CocycleTwist.ofUntwisted (MvPolynomial.X (i, j))) ∧
      (factorizableCanonicalCodomainEquiv F q q').toAlgHom.comp
          ((quantumSegreMap F (cocycleProd (matrixCocycle q.1) (matrixCocycle q'.1))).comp
            Φ_dom.toAlgHom) =
        aggiSegreMap F q q' := by
  intro e
  obtain ⟨Φ_dom, _, hdom, _, _⟩ :=
    factorizableQuantumSegre_coincides_AGGI F (matrixCocycle q.1) (matrixCocycle q'.1) q q' rfl rfl
  refine ⟨Φ_dom, hdom, ?_⟩
  refine QuantumProjectiveSpace.algHom_ext fun k ↦ ?_
  rcases e.surjective k with ⟨⟨i, j⟩, rfl⟩
  change factorizableCanonicalCodomainEquiv F q q'
      (quantumSegreMap F (cocycleProd (matrixCocycle q.1) (matrixCocycle q'.1))
        (Φ_dom (QuantumProjectiveSpace.gen _ (e (i, j))))) = _
  rw [hdom i j, quantumSegreMap_ofUntwisted_X, factorizableCanonicalCodomainEquiv_X_tmul_X]
  exact (aggiSegreMap_gen F q q' i j).symm

/-! ### Non-degenerate `ℚ`-witnesses for extreme cases (a) `α = 1` and (b) `q = q' = 1` -/

/-- Non-degenerate `2 × 2` multiplicatively antisymmetric matrix over `ℚˣ` with off-diagonal
entries `2` and `1/2`, witnessing a genuinely noncommutative quantum projective line `𝒜^1_q`. -/
@[expose] def ratQuantumLineMatrix : MultAntisymMatrix (Fin 2) ℚˣ :=
  let twoU : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  ⟨Matrix.of fun i j ↦ if i < j then twoU else if j < i then twoU⁻¹ else 1,
    ⟨fun i ↦ by simp, fun i j ↦ by
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, not_lt_of_gt hij]
      · simp
      · simp [hji, not_lt_of_gt hji]⟩⟩

/-- Extreme case (a) witness (`α = 1`, `n = m = 1` over `ℚ`): the Kronecker product
`ratQuantumLineMatrix ⊗ₖ ratQuantumLineMatrix` is strictly non-trivial (its `(0, 1)` entry is
`2 ≠ 1`), so the factorizable quantum Segre map embeds a classical product of two noncommutative
quantum projective lines into a genuinely noncommutative quantum `ℙ³`. -/
theorem extremeCaseA_noncommutative_witness :
    (kroneckerMultAntisymMatrix ℚ ratQuantumLineMatrix ratQuantumLineMatrix).1 0 1 ≠ 1 := by
  have heval :
      ((kroneckerMultAntisymMatrix ℚ ratQuantumLineMatrix ratQuantumLineMatrix).1 0 1 : ℚ) =
        2 := by
    have h0 : finProdFinEquiv.symm (0 : Fin (2 * 2)) = ((0 : Fin 2), (0 : Fin 2)) := rfl
    have h1 : finProdFinEquiv.symm (1 : Fin (2 * 2)) = ((0 : Fin 2), (1 : Fin 2)) := rfl
    change (((ratQuantumLineMatrix.1 (finProdFinEquiv.symm (0 : Fin (2 * 2))).1
        (finProdFinEquiv.symm (1 : Fin (2 * 2))).1 *
      ratQuantumLineMatrix.1 (finProdFinEquiv.symm (0 : Fin (2 * 2))).2
        (finProdFinEquiv.symm (1 : Fin (2 * 2))).2 : ℚˣ) : ℚ)) = 2
    rw [h0, h1]
    norm_num [ratQuantumLineMatrix]
  intro h
  have hval := congrArg (Units.val : ℚˣ → ℚ) h
  rw [heval, Units.val_one] at hval
  norm_num at hval

/-- Extreme case (b) witness (`q = q' = 1`, nontrivial pairing `α` with `α_{0,0} = 2`, `α_{i,j} = 1`
otherwise, `n = m = 1` over `ℚ`): even when both factors are classical projective lines
(`q = q' = 1`), `generalQuantumSegreMatrix` has non-unit entry
`g_{(0, 1), (1, 0)} = 2 ≠ 1`, realizing a quantum product of two classical projective spaces inside
a genuinely noncommutative quantum `ℙ³`. -/
theorem extremeCaseB_noncommutative_witness :
    let twoU : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    let α : Matrix (Fin 2) (Fin 2) ℚˣ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then twoU else 1
    (generalQuantumSegreMatrix ℚ (1 : MultAntisymMatrix (Fin 2) ℚˣ)
        (1 : MultAntisymMatrix (Fin 2) ℚˣ) α).1
      (finProdFinEquiv (0, 1)) (finProdFinEquiv (1, 0)) ≠ 1 := by
  intro twoU α h
  have hval := congrArg (Units.val : ℚˣ → ℚ) h
  rw [generalQuantumSegreMatrix_apply] at hval
  have h1 : (1 : MultAntisymMatrix (Fin 2) ℚˣ).1 0 1 = 1 := rfl
  have h2 : (1 : MultAntisymMatrix (Fin 2) ℚˣ).1 1 0 = 1 := rfl
  rw [h1, h2] at hval
  norm_num [α, twoU] at hval

end QuantumSegreMap

end Papers.arxiv_2501_08942
