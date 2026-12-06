module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.BipartiteReduction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Mermin–Peres Magic Square and $\mathbb{C}^5$ Separation for Arbitrary-State Quantum CSPs

This module formalizes the Mermin–Peres magic square game and establishes under standard Lean
axioms that the literal arbitrary-state wording
$\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y}^{\mathbb{H}})$
fails in odd local Hilbert-space dimension $d = 5$ ($\mathbb{H} = \mathbb{C}^5$), motivating the
Schmidt-rank subspace quantification $1 \le r \le \dim_{\mathbb{C}}(\mathbb{H})$ in
`thm_quantum_csp_is_csp_repaired`:

1. **Mermin–Peres magic square CSP (`merminPeresSig`, `merminPeresTemplate`,
   `merminPeresInstance`)**:
   - Two ternary relation symbols over $\mathbb{Z}/2\mathbb{Z}$ encoding even-parity row
     constraints (`false`) and odd-parity column constraints (`true`) on the $3 \times 3$ grid
     $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$.
   - `not_homomorphic_merminPeres` and `merminPeresInstance_not_mem_CSP`: no classical
     homomorphism $\mathbf{X}_{\mathrm{MP}} \to \mathbf{Y}_{\mathrm{MP}}$ exists.
2. **Odd-dimension determinant obstruction (`not_homomorphic_merminPeres_of_odd_finrank`)**:
   - On any finite-dimensional complex Hilbert space $H$ of odd dimension
     $d = \dim_{\mathbb{C}}(H)$, no homomorphism
     $\mathbf{X}_{\mathrm{MP}} \to \mathbf{Y}_{\mathrm{MP}}^H$ exists: converting binary PVMs to
     $\pm 1$-valued involutions $A_v = E_{v,0} - E_{v,1}$ (with $\det(A_v)^2 = 1$) yields row
     products $+I_H$ (determinant $+1$) and column products $-I_H$ (determinant $(-1)^d = -1$),
     contradicting commutativity of determinants over the $3 \times 3$ grid.
3. **Explicit $4 \times 4$ real Pauli witness (`hom_merminPeres_quantumStructure_C4`)**:
   - Nine real symmetric involutive $4 \times 4$ two-qubit Pauli matrices with entries in
     $\{-1, 0, 1\}$ yield commuting binary PVMs on $\mathbb{C}^4$ witnessing
     $\mathbf{X}_{\mathrm{MP}} \to \mathbf{Y}_{\mathrm{MP}}^{\mathbb{C}^4}$.
4. **$\mathbb{C}^5$ separation (`thm2_arbitrary_state_counterexample_C5`)**:
   - Embedding the rank-$4$ maximally entangled strategy into $\mathbb{C}^5 \otimes \mathbb{C}^5$
     via `bipartiteQuantumCSP_of_homomorphic_dim_le` places $\mathbf{X}_{\mathrm{MP}}$ in
     $\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{C}^5}(\mathbf{Y}_{\mathrm{MP}})$, whereas
     `not_homomorphic_merminPeres_of_odd_finrank` excludes $\mathbf{X}_{\mathrm{MP}}$ from
     $\mathrm{CSP}(\mathbf{Y}_{\mathrm{MP}}^{\mathbb{C}^5})$.

## Main declarations

- `Papers.arxiv_2503_23206.merminPeresSig`
- `Papers.arxiv_2503_23206.merminPeresTemplate`
- `Papers.arxiv_2503_23206.merminPeresInstance`
- `Papers.arxiv_2503_23206.not_homomorphic_merminPeres`
- `Papers.arxiv_2503_23206.merminPeresInstance_not_mem_CSP`
- `Papers.arxiv_2503_23206.not_homomorphic_merminPeres_of_odd_finrank`
- `Papers.arxiv_2503_23206.hom_merminPeres_quantumStructure_C4`
- `Papers.arxiv_2503_23206.thm2_arbitrary_state_counterexample_C5`

## Source correspondence

- Section 2.2, Theorem 2:
  explicit $\mathbb{C}^5$ counterexample to the unquantified arbitrary-state identity
  $\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) = \mathrm{CSP}(\mathbf{Y}^{\mathbb{H}})$,
  showing why `thm_quantum_csp_is_csp_repaired` quantifies over Schmidt ranks $1 \le r \le d$.
-/

public section

open scoped InnerProductSpace ComplexOrder Matrix

namespace Papers.arxiv_2503_23206

/-! ## Section 1: The Mermin–Peres Magic Square CSP -/

/-- Relational signature of the Mermin–Peres magic square: two ternary relation symbols indexed
by `Bool` (`false` for even-parity row constraints, `true` for odd-parity column constraints). -/
@[expose] def merminPeresSig : RelSignature where
  Symbol := Bool
  arity _ := 3

@[simp] lemma merminPeresSig_symbol : merminPeresSig.Symbol = Bool := rfl
@[simp] lemma merminPeresSig_arity (b : Bool) : merminPeresSig.arity b = 3 := rfl

/-- The Mermin–Peres magic square template over $\mathbb{Z}/2\mathbb{Z}$, where `false` selects
even-parity triples $y_0 + y_1 + y_2 = 0$ and `true` selects odd-parity triples
$y_0 + y_1 + y_2 = 1$. -/
@[expose] def merminPeresTemplate : RelStructure merminPeresSig where
  Carrier := ZMod 2
  rel
    | false => {y : Fin 3 → ZMod 2 | y 0 + y 1 + y 2 = 0}
    | true => {y : Fin 3 → ZMod 2 | y 0 + y 1 + y 2 = 1}

@[simp] lemma merminPeresTemplate_carrier : merminPeresTemplate.Carrier = ZMod 2 := rfl

instance instFintypeMerminPeresTemplateCarrier : Fintype merminPeresTemplate.Carrier :=
  inferInstanceAs (Fintype (ZMod 2))

instance instDecidableEqMerminPeresTemplateCarrier : DecidableEq merminPeresTemplate.Carrier :=
  inferInstanceAs (DecidableEq (ZMod 2))

@[simp, grind =] lemma mem_merminPeresTemplate_rel_false (y : Fin 3 → ZMod 2) :
    y ∈ merminPeresTemplate.rel false ↔ y 0 + y 1 + y 2 = 0 := Iff.rfl

@[simp, grind =] lemma mem_merminPeresTemplate_rel_true (y : Fin 3 → ZMod 2) :
    y ∈ merminPeresTemplate.rel true ↔ y 0 + y 1 + y 2 = 1 := Iff.rfl

/-- The $3 \times 3$ Mermin–Peres magic square CSP instance on $\mathrm{Fin}\,3 \times
\mathrm{Fin}\,3$, with the three rows constrained by `false` (even parity) and the three columns
constrained by `true` (odd parity). -/
@[expose] def merminPeresInstance : RelStructure merminPeresSig where
  Carrier := Fin 3 × Fin 3
  rel
    | false => {x : Fin 3 → Fin 3 × Fin 3 | ∃ i : Fin 3, x = fun j => (i, j)}
    | true => {x : Fin 3 → Fin 3 × Fin 3 | ∃ j : Fin 3, x = fun i => (i, j)}

@[simp] lemma merminPeresInstance_carrier : merminPeresInstance.Carrier = (Fin 3 × Fin 3) := rfl

instance instFintypeMerminPeresInstanceCarrier : Fintype merminPeresInstance.Carrier :=
  inferInstanceAs (Fintype (Fin 3 × Fin 3))

instance instDecidableEqMerminPeresInstanceCarrier : DecidableEq merminPeresInstance.Carrier :=
  inferInstanceAs (DecidableEq (Fin 3 × Fin 3))

@[simp, grind =] lemma mem_merminPeresInstance_rel_false (x : Fin 3 → Fin 3 × Fin 3) :
    x ∈ merminPeresInstance.rel false ↔ ∃ i : Fin 3, x = fun j => (i, j) := Iff.rfl

@[simp, grind =] lemma mem_merminPeresInstance_rel_true (x : Fin 3 → Fin 3 × Fin 3) :
    x ∈ merminPeresInstance.rel true ↔ ∃ j : Fin 3, x = fun i => (i, j) := Iff.rfl

/-- The Mermin–Peres magic square instance admits no classical homomorphism into the parity
template over $\mathbb{Z}/2\mathbb{Z}$, since the sum of all nine variables equals $0$ along rows
and $1 + 1 + 1 = 1$ along columns. -/
theorem not_homomorphic_merminPeres : ¬ Homomorphic merminPeresInstance merminPeresTemplate := by
  rintro ⟨f⟩
  let g : Fin 3 × Fin 3 → ZMod 2 := f
  have hrow : ∀ i : Fin 3, g (i, 0) + g (i, 1) + g (i, 2) = 0 := fun i => f.map_rel false ⟨i, rfl⟩
  have hcol : ∀ j : Fin 3, g (0, j) + g (1, j) + g (2, j) = 1 := fun j => f.map_rel true ⟨j, rfl⟩
  have hsum_row :
      (g (0, 0) + g (0, 1) + g (0, 2)) + (g (1, 0) + g (1, 1) + g (1, 2)) +
        (g (2, 0) + g (2, 1) + g (2, 2)) = 0 := by
    have h0 := hrow 0; have h1 := hrow 1; have h2 := hrow 2; rw [h0, h1, h2]; decide
  have hsum_col :
      (g (0, 0) + g (1, 0) + g (2, 0)) + (g (0, 1) + g (1, 1) + g (2, 1)) +
        (g (0, 2) + g (1, 2) + g (2, 2)) = 1 := by
    have h0 := hcol 0; have h1 := hcol 1; have h2 := hcol 2; rw [h0, h1, h2]; decide
  have heq :
      (g (0, 0) + g (0, 1) + g (0, 2)) + (g (1, 0) + g (1, 1) + g (1, 2)) +
        (g (2, 0) + g (2, 1) + g (2, 2)) =
      (g (0, 0) + g (1, 0) + g (2, 0)) + (g (0, 1) + g (1, 1) + g (2, 1)) +
        (g (0, 2) + g (1, 2) + g (2, 2)) := by ring
  rw [hsum_row, hsum_col] at heq
  exact absurd heq (by decide)

/-- The Mermin–Peres magic square instance is a $\mathrm{NO}$-instance of the classical parity
CSP $\mathrm{CSP}(\mathbf{Y}_{\mathrm{MP}})$. -/
theorem merminPeresInstance_not_mem_CSP : merminPeresInstance ∉ CSP merminPeresTemplate := by
  rw [mem_CSP_iff]
  exact not_homomorphic_merminPeres

/-! ## Section 2: Odd-Dimension Determinant Obstruction -/

private lemma sum_zmod_two {M : Type*} [AddCommMonoid M] (g : ZMod 2 → M) :
    ∑ u : ZMod 2, g u = g 0 + g 1 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]

private def zmod2SignInt (u : ZMod 2) : ℤ := if u = 0 then 1 else -1

private lemma zmod2SignInt_add :
    ∀ u v : ZMod 2, zmod2SignInt (u + v) = zmod2SignInt u * zmod2SignInt v := by decide

private def zmod2Sign (u : ZMod 2) : ℂ := (zmod2SignInt u : ℂ)

private lemma zmod2Sign_zero : zmod2Sign 0 = 1 := by simp [zmod2Sign, zmod2SignInt]

private lemma zmod2Sign_one : zmod2Sign 1 = -1 := by
  have h : (1 : ZMod 2) ≠ 0 := by decide
  simp [zmod2Sign, zmod2SignInt, h]

private lemma zmod2Sign_triple (y : Fin 3 → ZMod 2) :
    zmod2Sign (y 0) * zmod2Sign (y 1) * zmod2Sign (y 2) = zmod2Sign (y 0 + y 1 + y 2) := by
  simp only [zmod2Sign, ← Int.cast_mul, ← zmod2SignInt_add]

private lemma list_ofFn_prod_fin_three {M : Type*} [Monoid M] (g : Fin 3 → M) :
    (List.ofFn g).prod = g 0 * g 1 * g 2 := by
  simp [List.ofFn_succ, mul_assoc]

private lemma mul_three_sum_eq_sum_pi {R : Type*} [Semiring R] {U : Type*} [Fintype U]
    (f₀ f₁ f₂ : U → R) :
    (∑ u₀ : U, f₀ u₀) * (∑ u₁ : U, f₁ u₁) * (∑ u₂ : U, f₂ u₂) =
      ∑ y : Fin 3 → U, f₀ (y 0) * f₁ (y 1) * f₂ (y 2) := by
  let e₂ : U × (Fin 2 → U) ≃ (Fin 3 → U) := Fin.consEquiv (fun _ => U)
  let e₁ : U × (Fin 1 → U) ≃ (Fin 2 → U) := Fin.consEquiv (fun _ => U)
  let e₀ : U ≃ (Fin 1 → U) := (Equiv.funUnique (Fin 1) U).symm
  have hlhs : (∑ u₀ : U, f₀ u₀) * (∑ u₁ : U, f₁ u₁) * (∑ u₂ : U, f₂ u₂) =
      ∑ u₀ : U, ∑ u₁ : U, ∑ u₂ : U, f₀ u₀ * f₁ u₁ * f₂ u₂ := by
    rw [mul_assoc, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u₀ _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
  have hrhs : (∑ y : Fin 3 → U, f₀ (y 0) * f₁ (y 1) * f₂ (y 2)) =
      ∑ u₀ : U, ∑ u₁ : U, ∑ u₂ : U, f₀ u₀ * f₁ u₁ * f₂ u₂ := by
    rw [← e₂.sum_comp (fun y : Fin 3 → U => f₀ (y 0) * f₁ (y 1) * f₂ (y 2)),
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₀ _ => ?_
    rw [← e₁.sum_comp (fun y : Fin 2 → U =>
      f₀ (e₂ (u₀, y) 0) * f₁ (e₂ (u₀, y) 1) * f₂ (e₂ (u₀, y) 2)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u₁ _ => ?_
    rw [← e₀.sum_comp (fun y : Fin 1 → U =>
      f₀ (e₂ (u₀, e₁ (u₁, y)) 0) * f₁ (e₂ (u₀, e₁ (u₁, y)) 1) * f₂ (e₂ (u₀, e₁ (u₁, y)) 2))]
    rfl
  exact hlhs.trans hrhs.symm

/-- For any binary PVM $P$ on $H$, the difference $A = E_0 - E_1$ is an involution ($A^2 = 1$). -/
lemma pvm_zmod2_sub_mul_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (P : PVM H (ZMod 2)) :
    (P.E 0 - P.E 1) * (P.E 0 - P.E 1) = 1 := by
  calc
    (P.E 0 - P.E 1) * (P.E 0 - P.E 1)
        = (P.E 0 * P.E 0 - P.E 1 * P.E 0) - (P.E 0 * P.E 1 - P.E 1 * P.E 1) := by
          rw [mul_sub, sub_mul, sub_mul]
    _ = P.E 0 + P.E 1 := by
          rw [P.mul_self 0, P.mul_self 1, P.mul_eq_zero (by decide),
            P.mul_eq_zero (by decide), sub_zero, zero_sub, sub_neg_eq_add]
    _ = 1 := by rw [← sum_zmod_two P.E, P.sum_eq_one]

/-- For any binary PVM $P$ on $H$, the involution $A = E_0 - E_1$ satisfies $\det(A)^2 = 1$. -/
lemma pvm_zmod2_det_sub_mul_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (P : PVM H (ZMod 2)) :
    LinearMap.det (P.E 0 - P.E 1) * LinearMap.det (P.E 0 - P.E 1) = 1 := by
  rw [← LinearMap.det.map_mul, pvm_zmod2_sub_mul_self P, LinearMap.det.map_one]

private lemma pvm_zmod2_sub_eq_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (P : PVM H (ZMod 2)) :
    P.E 0 - P.E 1 = ∑ u : ZMod 2, zmod2Sign u • P.E u := by
  rw [sum_zmod_two, zmod2Sign_zero, zmod2Sign_one, one_smul, neg_one_smul, sub_eq_add_neg]

private lemma merminPeres_triple_prod_false {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {E : Fin 3 → PVM H (ZMod 2)}
    (hE : E ∈ (quantumStructure H merminPeresTemplate).rel false) :
    ((E 0).E 0 - (E 0).E 1) * ((E 1).E 0 - (E 1).E 1) * ((E 2).E 0 - (E 2).E 1) = 1 := by
  have hzero := fun (y : Fin 3 → ZMod 2) hy =>
    (list_ofFn_prod_fin_three (fun k => (E k).E (y k))).symm.trans
      (quantumStructure_rel_list_prod_eq_zero hE (y := y) hy)
  rcases hE with ⟨F, hsupp, hmarg⟩
  let F' : PVM H (Fin 3 → ZMod 2) := F
  have hprod : ∀ y : Fin 3 → ZMod 2,
      (E 0).E (y 0) * (E 1).E (y 1) * (E 2).E (y 2) = F'.E y := fun y =>
    (list_ofFn_prod_fin_three (fun k => (E k).E (y k))).symm.trans
      (quantumStructure_rel_list_prod_eq hmarg y)
  rw [pvm_zmod2_sub_eq_sum (E 0), pvm_zmod2_sub_eq_sum (E 1), pvm_zmod2_sub_eq_sum (E 2),
    mul_three_sum_eq_sum_pi]
  have hterm : ∀ y : Fin 3 → ZMod 2,
      (zmod2Sign (y 0) • (E 0).E (y 0)) * (zmod2Sign (y 1) • (E 1).E (y 1)) *
        (zmod2Sign (y 2) • (E 2).E (y 2)) = F'.E y := fun y => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, zmod2Sign_triple]
    by_cases hy : y ∈ merminPeresTemplate.rel false
    · have hy0 : y 0 + y 1 + y 2 = 0 := hy
      rw [hprod y, hy0, zmod2Sign_zero, one_smul]
    · have hFy : F'.E y = 0 := hsupp y hy
      rw [hzero y hy, hFy, smul_zero]
  simp_rw [hterm]
  exact F'.sum_eq_one

private lemma merminPeres_triple_prod_true {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {E : Fin 3 → PVM H (ZMod 2)}
    (hE : E ∈ (quantumStructure H merminPeresTemplate).rel true) :
    ((E 0).E 0 - (E 0).E 1) * ((E 1).E 0 - (E 1).E 1) * ((E 2).E 0 - (E 2).E 1) =
      (-1 : ℂ) • (1 : H →ₗ[ℂ] H) := by
  have hzero := fun (y : Fin 3 → ZMod 2) hy =>
    (list_ofFn_prod_fin_three (fun k => (E k).E (y k))).symm.trans
      (quantumStructure_rel_list_prod_eq_zero hE (y := y) hy)
  rcases hE with ⟨F, hsupp, hmarg⟩
  let F' : PVM H (Fin 3 → ZMod 2) := F
  have hprod : ∀ y : Fin 3 → ZMod 2,
      (E 0).E (y 0) * (E 1).E (y 1) * (E 2).E (y 2) = F'.E y := fun y =>
    (list_ofFn_prod_fin_three (fun k => (E k).E (y k))).symm.trans
      (quantumStructure_rel_list_prod_eq hmarg y)
  rw [pvm_zmod2_sub_eq_sum (E 0), pvm_zmod2_sub_eq_sum (E 1), pvm_zmod2_sub_eq_sum (E 2),
    mul_three_sum_eq_sum_pi]
  have hterm : ∀ y : Fin 3 → ZMod 2,
      (zmod2Sign (y 0) • (E 0).E (y 0)) * (zmod2Sign (y 1) • (E 1).E (y 1)) *
        (zmod2Sign (y 2) • (E 2).E (y 2)) = (-1 : ℂ) • F'.E y := fun y => by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, zmod2Sign_triple]
    by_cases hy : y ∈ merminPeresTemplate.rel true
    · have hy1 : y 0 + y 1 + y 2 = 1 := hy
      rw [hprod y, hy1, zmod2Sign_one]
    · have hFy : F'.E y = 0 := hsupp y hy
      rw [hzero y hy, hFy, smul_zero, smul_zero]
  simp_rw [hterm, ← Finset.smul_sum, F'.sum_eq_one]

/-- On any finite-dimensional complex Hilbert space $H$ of odd dimension, there is no
homomorphism from the Mermin–Peres magic square instance into $\mathbf{Y}_{\mathrm{MP}}^H$. -/
theorem not_homomorphic_merminPeres_of_odd_finrank
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (hodd : Odd (Module.finrank ℂ H)) :
    ¬ Homomorphic merminPeresInstance (quantumStructure H merminPeresTemplate) := by
  rintro ⟨f⟩
  let P : Fin 3 × Fin 3 → PVM H (ZMod 2) := f
  let A : Fin 3 × Fin 3 → (H →ₗ[ℂ] H) := fun v => (P v).E 0 - (P v).E 1
  have hrow_op : ∀ i : Fin 3, A (i, 0) * A (i, 1) * A (i, 2) = 1 := fun i =>
    merminPeres_triple_prod_false (f.map_rel false ⟨i, rfl⟩)
  have hcol_op : ∀ j : Fin 3, A (0, j) * A (1, j) * A (2, j) = (-1 : ℂ) • 1 := fun j =>
    merminPeres_triple_prod_true (f.map_rel true ⟨j, rfl⟩)
  let d : Fin 3 × Fin 3 → ℂ := fun v => LinearMap.det (A v)
  have hrow_det : ∀ i : Fin 3, d (i, 0) * d (i, 1) * d (i, 2) = 1 := fun i => by
    dsimp [d]
    rw [← LinearMap.det.map_mul, ← LinearMap.det.map_mul, hrow_op i, LinearMap.det.map_one]
  have hcol_det : ∀ j : Fin 3, d (0, j) * d (1, j) * d (2, j) = -1 := fun j => by
    dsimp [d]
    rw [← LinearMap.det.map_mul, ← LinearMap.det.map_mul, hcol_op j, LinearMap.det_smul,
      LinearMap.det.map_one, mul_one, hodd.neg_one_pow]
  have hprod_rows :
      (d (0, 0) * d (0, 1) * d (0, 2)) * (d (1, 0) * d (1, 1) * d (1, 2)) *
        (d (2, 0) * d (2, 1) * d (2, 2)) = (1 : ℂ) * 1 * 1 :=
    congr_arg₂ (· * ·) (congr_arg₂ (· * ·) (hrow_det 0) (hrow_det 1)) (hrow_det 2)
  have hprod_cols :
      (d (0, 0) * d (1, 0) * d (2, 0)) * (d (0, 1) * d (1, 1) * d (2, 1)) *
        (d (0, 2) * d (1, 2) * d (2, 2)) = (-1 : ℂ) * (-1) * (-1) :=
    congr_arg₂ (· * ·) (congr_arg₂ (· * ·) (hcol_det 0) (hcol_det 1)) (hcol_det 2)
  have heq : (1 : ℂ) * 1 * 1 = (-1 : ℂ) * (-1) * (-1) := by
    calc
      (1 : ℂ) * 1 * 1 =
          (d (0, 0) * d (0, 1) * d (0, 2)) * (d (1, 0) * d (1, 1) * d (1, 2)) *
            (d (2, 0) * d (2, 1) * d (2, 2)) := hprod_rows.symm
      _ = (d (0, 0) * d (1, 0) * d (2, 0)) * (d (0, 1) * d (1, 1) * d (2, 1)) *
            (d (0, 2) * d (1, 2) * d (2, 2)) := by ring
      _ = (-1 : ℂ) * (-1) * (-1) := hprod_cols
  norm_num at heq

/-! ## Section 3: Explicit $4 \times 4$ Real Pauli Witness on $\mathbb{C}^4$ -/

private def pauliI2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, 1]
private def pauliZ2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]
private def pauliX2 : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
private def pauliW2 : Matrix (Fin 2) (Fin 2) ℤ := pauliX2 * pauliZ2

private def kron2 (P Q : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 4) (Fin 4) ℤ :=
  fun i j => P ⟨i.1 / 2, by omega⟩ ⟨j.1 / 2, by omega⟩ *
    Q ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩

private def mpIntMat : Fin 3 × Fin 3 → Matrix (Fin 4) (Fin 4) ℤ
  | (0, 0) => kron2 pauliI2 pauliZ2
  | (0, 1) => kron2 pauliZ2 pauliI2
  | (0, 2) => kron2 pauliZ2 pauliZ2
  | (1, 0) => kron2 pauliX2 pauliI2
  | (1, 1) => kron2 pauliI2 pauliX2
  | (1, 2) => kron2 pauliX2 pauliX2
  | (2, 0) => -kron2 pauliX2 pauliZ2
  | (2, 1) => -kron2 pauliZ2 pauliX2
  | (2, 2) => -kron2 pauliW2 pauliW2

private lemma mpIntMat_props :
    (∀ v : Fin 3 × Fin 3, mpIntMat v * mpIntMat v = 1) ∧
    (∀ v : Fin 3 × Fin 3, (mpIntMat v).transpose = mpIntMat v) ∧
    (∀ i a b : Fin 3, mpIntMat (i, a) * mpIntMat (i, b) = mpIntMat (i, b) * mpIntMat (i, a)) ∧
    (∀ j a b : Fin 3, mpIntMat (a, j) * mpIntMat (b, j) = mpIntMat (b, j) * mpIntMat (a, j)) ∧
    (∀ i : Fin 3, mpIntMat (i, 0) * mpIntMat (i, 1) * mpIntMat (i, 2) = 1) ∧
    (∀ j : Fin 3, mpIntMat (0, j) * mpIntMat (1, j) * mpIntMat (2, j) = -1) := by decide

private def mpScaledProj (v : Fin 3 × Fin 3) (u : ZMod 2) : Matrix (Fin 4) (Fin 4) ℤ :=
  1 + zmod2SignInt u • mpIntMat v

private def mpScaledJoint (t : Fin 3 → Fin 3 × Fin 3) (y : Fin 3 → ZMod 2) :
    Matrix (Fin 4) (Fin 4) ℤ :=
  mpScaledProj (t 0) (y 0) * mpScaledProj (t 1) (y 1) * mpScaledProj (t 2) (y 2)

private noncomputable def intMatToC4Op (M : Matrix (Fin 4) (Fin 4) ℤ) :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  Matrix.toEuclideanLin ((RingHom.mapMatrix (Int.castRingHom ℂ)) M)

private lemma intMatToC4Op_zero : intMatToC4Op 0 = 0 := by
  simp [intMatToC4Op]

private lemma intMatToC4Op_one : intMatToC4Op 1 = 1 := by
  dsimp [intMatToC4Op]
  rw [map_one, Matrix.toEuclideanLin_eq_toLin_orthonormal (m := Fin 4) (n := Fin 4) (𝕜 := ℂ),
    Matrix.toLin_one]
  rfl

private lemma intMatToC4Op_add (M N : Matrix (Fin 4) (Fin 4) ℤ) :
    intMatToC4Op (M + N) = intMatToC4Op M + intMatToC4Op N := by
  dsimp [intMatToC4Op]; rw [map_add, map_add]

private lemma intMatToC4Op_sum {α : Type*} (s : Finset α) (f : α → Matrix (Fin 4) (Fin 4) ℤ) :
    intMatToC4Op (∑ a ∈ s, f a) = ∑ a ∈ s, intMatToC4Op (f a) := by
  dsimp [intMatToC4Op]; rw [map_sum, map_sum]

private lemma intMatToC4Op_nsmul (n : ℕ) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    intMatToC4Op (n • M) = (n : ℂ) • intMatToC4Op M := by
  dsimp [intMatToC4Op]; rw [map_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]

private lemma intMatToC4Op_neg (M : Matrix (Fin 4) (Fin 4) ℤ) :
    intMatToC4Op (-M) = -intMatToC4Op M := by
  dsimp [intMatToC4Op]; rw [map_neg, map_neg]

private lemma intMatToC4Op_zsmul (z : ℤ) (M : Matrix (Fin 4) (Fin 4) ℤ) :
    intMatToC4Op (z • M) = (z : ℂ) • intMatToC4Op M := by
  dsimp [intMatToC4Op]; rw [map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul]

private lemma intMatToC4Op_mul (M N : Matrix (Fin 4) (Fin 4) ℤ) :
    intMatToC4Op (M * N) = intMatToC4Op M * intMatToC4Op N := by
  let b := (EuclideanSpace.basisFun (Fin 4) ℂ).toBasis
  dsimp [intMatToC4Op]
  rw [map_mul, Matrix.toEuclideanLin_eq_toLin_orthonormal (m := Fin 4) (n := Fin 4) (𝕜 := ℂ),
    Matrix.toLin_mul b b b]
  rfl

private lemma intMatToC4Op_isSelfAdjoint {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : M.transpose = M) : IsSelfAdjoint (intMatToC4Op M) := by
  rw [IsSelfAdjoint, LinearMap.star_eq_adjoint]
  dsimp [intMatToC4Op]
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  congr 1; ext i j
  simp only [Matrix.conjTranspose_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
    Int.coe_castRingHom, Complex.star_def, map_intCast]
  exact congr_arg Int.cast (congr_fun (congr_fun hM i) j)

private noncomputable def pvmOfScaledIntMat {U : Type*} [Fintype U]
    (k : ℕ) (hk : (k : ℂ) ≠ 0) (M : U → Matrix (Fin 4) (Fin 4) ℤ)
    (hidem : ∀ u, M u * M u = k • M u) (hsym : ∀ u, (M u).transpose = M u)
    (horth : ∀ ⦃u v⦄, u ≠ v → M u * M v = 0) (hsum : ∑ u : U, M u = k • 1) :
    PVM (EuclideanSpace ℂ (Fin 4)) U where
  E u := (1 / (k : ℂ)) • intMatToC4Op (M u)
  isStarProjection u := by
    rw [isStarProjection_iff]
    refine ⟨?_, ?_⟩
    · rw [IsIdempotentElem, smul_mul_smul_comm, ← intMatToC4Op_mul, hidem u,
        intMatToC4Op_nsmul, smul_smul]
      congr 1; field_simp [hk]
    · rw [IsSelfAdjoint, star_smul, (intMatToC4Op_isSelfAdjoint (hsym u)).star_eq]; simp
  mul_eq_zero _ _ huv := by
    rw [smul_mul_smul_comm, ← intMatToC4Op_mul, horth huv, intMatToC4Op_zero, smul_zero]
  sum_eq_one := by
    rw [← Finset.smul_sum, ← intMatToC4Op_sum, hsum, intMatToC4Op_nsmul, intMatToC4Op_one,
      smul_smul, one_div_mul_cancel hk, one_smul]

/-- The $4 \times 4$ real two-qubit Pauli involution $A_v$ on $\mathbb{C}^4$ associated with grid
cell $v \in \mathrm{Fin}\,3 \times \mathrm{Fin}\,3$. -/
noncomputable def mpC4Op (v : Fin 3 × Fin 3) :
    EuclideanSpace ℂ (Fin 4) →ₗ[ℂ] EuclideanSpace ℂ (Fin 4) :=
  intMatToC4Op (mpIntMat v)

/-- Each two-qubit Mermin–Peres operator $A_v$ on $\mathbb{C}^4$ is a self-adjoint involution. -/
lemma mpC4Op_involution (v : Fin 3 × Fin 3) :
    mpC4Op v * mpC4Op v = 1 ∧ IsSelfAdjoint (mpC4Op v) := by
  refine ⟨?_, intMatToC4Op_isSelfAdjoint (mpIntMat_props.2.1 v)⟩
  dsimp [mpC4Op]
  rw [← intMatToC4Op_mul, mpIntMat_props.1 v, intMatToC4Op_one]

/-- The binary Mermin–Peres PVM on $\mathbb{C}^4$ at grid cell $v$, with projectors
$\frac{1}{2}(I \pm A_v)$. -/
noncomputable def mpPVM (v : Fin 3 × Fin 3) :
    PVM (EuclideanSpace ℂ (Fin 4)) (ZMod 2) :=
  pvmOfScaledIntMat 2 (by norm_num) (mpScaledProj v)
    (by revert v; decide) (by revert v; decide) (by revert v; decide) (by revert v; decide)

/-- Outcome-$0$ projector of `mpPVM v`: $E_0 = \frac{1}{2}(I + A_v)$. -/
lemma mpPVM_E_zero (v : Fin 3 × Fin 3) :
    (mpPVM v).E 0 = (1 / 2 : ℂ) • (1 + mpC4Op v) := by
  change ((1 : ℂ) / (2 : ℂ)) • intMatToC4Op (mpScaledProj v 0) = _
  simp only [mpScaledProj, zmod2SignInt, ↓reduceIte, one_smul, intMatToC4Op_add,
    intMatToC4Op_one, mpC4Op]

/-- Outcome-$1$ projector of `mpPVM v`: $E_1 = \frac{1}{2}(I - A_v)$. -/
lemma mpPVM_E_one (v : Fin 3 × Fin 3) :
    (mpPVM v).E 1 = (1 / 2 : ℂ) • (1 - mpC4Op v) := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  change ((1 : ℂ) / (2 : ℂ)) • intMatToC4Op (mpScaledProj v 1) = _
  simp only [mpScaledProj, zmod2SignInt, h1, ↓reduceIte, neg_one_smul, intMatToC4Op_add,
    intMatToC4Op_neg, intMatToC4Op_one, sub_eq_add_neg, mpC4Op]

private lemma mpJoint_E_formula (t : Fin 3 → Fin 3 × Fin 3) (y : Fin 3 → ZMod 2) :
    ((1 : ℂ) / (8 : ℂ)) • intMatToC4Op (mpScaledJoint t y) =
      (1 / 8 : ℂ) • ((1 + (-1 : ℂ) ^ (y 0).val • mpC4Op (t 0)) *
        (1 + (-1 : ℂ) ^ (y 1).val • mpC4Op (t 1)) *
        (1 + (-1 : ℂ) ^ (y 2).val • mpC4Op (t 2))) := by
  have hsign : ∀ u : ZMod 2, (zmod2SignInt u : ℂ) = (-1 : ℂ) ^ u.val := fun u => by
    have hu : u = 0 ∨ u = 1 := by revert u; decide
    rcases hu with rfl | rfl
    · simp [zmod2SignInt]
    · have h1 : (1 : ZMod 2) ≠ 0 := by decide
      have hv : (1 : ZMod 2).val = 1 := rfl
      simp [zmod2SignInt, h1, hv]
  simp only [mpScaledJoint, mpScaledProj, intMatToC4Op_mul, intMatToC4Op_add,
    intMatToC4Op_zsmul, intMatToC4Op_one, hsign, mpC4Op]

/-- Joint PVM on $\mathbb{C}^4$ for row $i$ of the Mermin–Peres magic square. -/
noncomputable def mpRowJointPVM (i : Fin 3) :
    PVM (EuclideanSpace ℂ (Fin 4)) (Fin 3 → ZMod 2) :=
  pvmOfScaledIntMat 8 (by norm_num) (mpScaledJoint fun j => (i, j))
    (by revert i; decide) (by revert i; decide) (by revert i; decide) (by revert i; decide)

/-- Joint PVM on $\mathbb{C}^4$ for column $j$ of the Mermin–Peres magic square. -/
noncomputable def mpColJointPVM (j : Fin 3) :
    PVM (EuclideanSpace ℂ (Fin 4)) (Fin 3 → ZMod 2) :=
  pvmOfScaledIntMat 8 (by norm_num) (mpScaledJoint fun i => (i, j))
    (by revert j; decide) (by revert j; decide) (by revert j; decide) (by revert j; decide)

/-- Explicit product formula for `mpRowJointPVM`:
$F_{\mathbf{y}} = \frac{1}{8}(I + (-1)^{y_0} A_{i,0})(I + (-1)^{y_1} A_{i,1})
(I + (-1)^{y_2} A_{i,2})$. -/
lemma mpRowJointPVM_E (i : Fin 3) (y : Fin 3 → ZMod 2) :
    (mpRowJointPVM i).E y =
      (1 / 8 : ℂ) • ((1 + (-1 : ℂ) ^ (y 0).val • mpC4Op (i, 0)) *
        (1 + (-1 : ℂ) ^ (y 1).val • mpC4Op (i, 1)) *
        (1 + (-1 : ℂ) ^ (y 2).val • mpC4Op (i, 2))) :=
  mpJoint_E_formula (fun j => (i, j)) y

/-- Explicit product formula for `mpColJointPVM`:
$F_{\mathbf{y}} = \frac{1}{8}(I + (-1)^{y_0} A_{0,j})(I + (-1)^{y_1} A_{1,j})
(I + (-1)^{y_2} A_{2,j})$. -/
lemma mpColJointPVM_E (j : Fin 3) (y : Fin 3 → ZMod 2) :
    (mpColJointPVM j).E y =
      (1 / 8 : ℂ) • ((1 + (-1 : ℂ) ^ (y 0).val • mpC4Op (0, j)) *
        (1 + (-1 : ℂ) ^ (y 1).val • mpC4Op (1, j)) *
        (1 + (-1 : ℂ) ^ (y 2).val • mpC4Op (2, j))) :=
  mpJoint_E_formula (fun i => (i, j)) y

/-- Explicit real two-qubit Pauli homomorphism $\mathbf{X}_{\mathrm{MP}} \to
\mathbf{Y}_{\mathrm{MP}}^{\mathbb{C}^4}$ on $H = \mathbb{C}^4$. -/
theorem hom_merminPeres_quantumStructure_C4 :
    Homomorphic merminPeresInstance
      (quantumStructure (EuclideanSpace ℂ (Fin 4)) merminPeresTemplate) := by
  refine ⟨⟨mpPVM, fun b x hx => ?_⟩⟩
  cases b with
  | false =>
    rcases hx with ⟨i, rfl⟩
    have hsupp_int : ∀ (r : Fin 3) (y : Fin 3 → ZMod 2),
        y 0 + y 1 + y 2 ≠ 0 → mpScaledJoint (fun j => (r, j)) y = 0 := by decide
    have hmarg_int : ∀ (r a : Fin 3) (u : ZMod 2),
        (∑ z : Fin 3 → ZMod 2 with z a = u, mpScaledJoint (fun j => (r, j)) z) =
          4 • mpScaledProj (r, a) u := by decide
    refine ⟨mpRowJointPVM i, fun y hy => ?_, fun a u => ?_⟩
    · let y' : Fin 3 → ZMod 2 := y
      change ((1 : ℂ) / (8 : ℂ)) • intMatToC4Op (mpScaledJoint (fun j => (i, j)) y') = 0
      rw [hsupp_int i y' hy, intMatToC4Op_zero, smul_zero]
    · let a' : Fin 3 := a; let u' : ZMod 2 := u
      change ((1 : ℂ) / (2 : ℂ)) • intMatToC4Op (mpScaledProj (i, a') u') =
        ∑ z : Fin 3 → ZMod 2 with z a' = u',
          ((1 : ℂ) / (8 : ℂ)) • intMatToC4Op (mpScaledJoint (fun j => (i, j)) z)
      rw [← Finset.smul_sum, ← intMatToC4Op_sum, hmarg_int i a' u', intMatToC4Op_nsmul, smul_smul]
      norm_num
  | true =>
    rcases hx with ⟨j, rfl⟩
    have hsupp_int : ∀ (c : Fin 3) (y : Fin 3 → ZMod 2),
        y 0 + y 1 + y 2 ≠ 1 → mpScaledJoint (fun i => (i, c)) y = 0 := by decide
    have hmarg_int : ∀ (c a : Fin 3) (u : ZMod 2),
        (∑ z : Fin 3 → ZMod 2 with z a = u, mpScaledJoint (fun i => (i, c)) z) =
          4 • mpScaledProj (a, c) u := by decide
    refine ⟨mpColJointPVM j, fun y hy => ?_, fun a u => ?_⟩
    · let y' : Fin 3 → ZMod 2 := y
      change ((1 : ℂ) / (8 : ℂ)) • intMatToC4Op (mpScaledJoint (fun i => (i, j)) y') = 0
      rw [hsupp_int j y' hy, intMatToC4Op_zero, smul_zero]
    · let a' : Fin 3 := a; let u' : ZMod 2 := u
      change ((1 : ℂ) / (2 : ℂ)) • intMatToC4Op (mpScaledProj (a', j) u') =
        ∑ z : Fin 3 → ZMod 2 with z a' = u',
          ((1 : ℂ) / (8 : ℂ)) • intMatToC4Op (mpScaledJoint (fun i => (i, j)) z)
      rw [← Finset.smul_sum, ← intMatToC4Op_sum, hmarg_int j a' u', intMatToC4Op_nsmul, smul_smul]
      norm_num

/-! ## Section 4: $\mathbb{C}^5$ Counterexample to Arbitrary-State Theorem 2 -/

private lemma finrank_euclideanSpace_C5 :
    Module.finrank ℂ (EuclideanSpace ℂ (Fin 5)) = 5 := by
  rw [Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 5) ℂ).toBasis, Fintype.card_fin]

/-- The Mermin–Peres magic square instance admits a perfect arbitrary-state bipartite quantum
strategy over $\mathbb{C}^5$, obtained by embedding a maximally entangled state of Schmidt rank $4$
inside $\mathbb{C}^5 \otimes \mathbb{C}^5$. -/
theorem merminPeresInstance_mem_bipartiteQuantumCSP_C5 :
    merminPeresInstance ∈
      bipartiteQuantumCSP (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate := by
  refine bipartiteQuantumCSP_of_homomorphic_dim_le (EuclideanSpace ℂ (Fin 5))
    (r := 4) (by omega) ?_ hom_merminPeres_quantumStructure_C4
  rw [finrank_euclideanSpace_C5]; omega

/-- The Mermin–Peres magic square instance has no homomorphism into the quantum structure
$\mathbf{Y}_{\mathrm{MP}}^{\mathbb{C}^5}$, since $\dim_{\mathbb{C}}(\mathbb{C}^5) = 5$ is odd. -/
theorem merminPeresInstance_not_mem_CSP_quantumStructure_C5 :
    merminPeresInstance ∉
      CSP (quantumStructure (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate) := by
  rw [mem_CSP_iff]
  refine not_homomorphic_merminPeres_of_odd_finrank (EuclideanSpace ℂ (Fin 5)) ?_
  rw [finrank_euclideanSpace_C5]
  exact ⟨2, rfl⟩

universe u in
private def merminPeresInstanceULift : RelStructure merminPeresSig where
  Carrier := ULift.{u} (Fin 3 × Fin 3)
  rel
    | false => {x | ∃ i : Fin 3, x = fun j => ULift.up (i, j)}
    | true => {x | ∃ j : Fin 3, x = fun i => ULift.up (i, j)}

universe u in
private def merminPeresUpHom : Hom merminPeresInstance merminPeresInstanceULift.{u} where
  toFun := ULift.up
  map_rel' b _ hx := by cases b <;> { rcases hx with ⟨k, rfl⟩; exact ⟨k, rfl⟩ }

universe u in
private def merminPeresDownHom : Hom merminPeresInstanceULift.{u} merminPeresInstance where
  toFun := ULift.down
  map_rel' b _ hx := by cases b <;> { rcases hx with ⟨k, rfl⟩; exact ⟨k, rfl⟩ }

universe u in
/-- Separation $\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{C}^5}(\mathbf{Y}_{\mathrm{MP}}) \neq
\mathrm{CSP}(\mathbf{Y}_{\mathrm{MP}}^{\mathbb{C}^5})$ at every carrier universe level. -/
theorem bipartiteQuantumCSP_C5_ne_CSP_quantumStructure_C5 :
    (bipartiteQuantumCSP (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate :
      Set (RelStructure.{u, 0} merminPeresSig)) ≠
      CSP (quantumStructure (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate) := by
  intro heq
  have hmem : merminPeresInstanceULift.{u} ∈
      bipartiteQuantumCSP (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate := by
    rcases hom_merminPeres_quantumStructure_C4 with ⟨f4⟩
    refine bipartiteQuantumCSP_of_homomorphic_dim_le (EuclideanSpace ℂ (Fin 5))
      (r := 4) (by omega) ?_ ⟨f4.comp merminPeresDownHom⟩
    rw [finrank_euclideanSpace_C5]; omega
  rw [heq, mem_CSP_iff] at hmem
  rcases hmem with ⟨f5⟩
  exact merminPeresInstance_not_mem_CSP_quantumStructure_C5
    (mem_CSP_iff _ _ |>.mpr ⟨f5.comp merminPeresUpHom⟩)

/-- Complete $\mathbb{C}^5$ separation for the Mermin–Peres magic square game:
$\mathbf{X}_{\mathrm{MP}} \in \mathrm{CSP}_{\mathrm{bip}}^{\mathbb{C}^5}(\mathbf{Y}_{\mathrm{MP}})$,
$\mathbf{X}_{\mathrm{MP}} \notin \mathrm{CSP}(\mathbf{Y}_{\mathrm{MP}}^{\mathbb{C}^5})$, and
consequently
$\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{C}^5}(\mathbf{Y}_{\mathrm{MP}}) \neq
\mathrm{CSP}(\mathbf{Y}_{\mathrm{MP}}^{\mathbb{C}^5})$. -/
theorem thm2_arbitrary_state_counterexample_C5 :
    merminPeresInstance ∈
        bipartiteQuantumCSP (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate ∧
      merminPeresInstance ∉
        CSP (quantumStructure (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate) ∧
      bipartiteQuantumCSP (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate ≠
        CSP (quantumStructure (EuclideanSpace ℂ (Fin 5)) merminPeresTemplate) :=
  ⟨merminPeresInstance_mem_bipartiteQuantumCSP_C5,
    merminPeresInstance_not_mem_CSP_quantumStructure_C5,
    bipartiteQuantumCSP_C5_ne_CSP_quantumStructure_C5⟩

end Papers.arxiv_2503_23206
