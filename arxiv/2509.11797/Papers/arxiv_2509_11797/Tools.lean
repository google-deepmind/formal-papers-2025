module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthieu Cornillault, Samuel Belliard,
   "Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
   thermodynamic limits", arXiv:2509.11797, https://arxiv.org/abs/2509.11797v3, DOI:
   https://doi.org/10.21468/SciPostPhys.20.3.076. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.VandermondeDividedDiff
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Topology.Algebra.Polynomial

/-!
# Symmetric Functions, Vandermonde Inverse, and Rational Residue Sums

This module formalizes Appendix D of Cornillault and Belliard,
*Modified rational six vertex model on a rectangular lattice : new formula, homogeneous and
thermodynamic limits* (`arXiv:2509.11797`), in Lean with standard axioms:

1. **Elementary and complete homogeneous symmetric functions**: `elemSymm`,
   `compSymm`, index deletion `omitElem`, strict/weak monotone tuple expansions, polynomial and
   analytic generating functions,
   and alternating reciprocity.
2. **Vandermonde determinant and explicit inverse** (Appendix D.2): ordered determinant
   `vandermonde_det_eq_prod_Ioi`, explicit inverse `vandermondeInv`, two-sided matrix inversion,
   and orthogonality sums with flexible degree variants.
3. **Simple-pole rational residue sums**: `ratSimpleResidue`, residue-sum
   vanishing `sum_ratSimpleResidue_eq_zero`, partial-fraction expansion, punctured complex limit
   characterization, and cobounded decay of $z F(z)$.

## Main declarations

* `elemSymm`, `omitElem`, `elemSymmOmit`, `elemSymmGen`, `compSymm`,
  `elemSymm_eq_sum_strictMono`, `compSymm_eq_sum_monotone`
* `elemSymmGen_eq_prod`, `prod_sub_eq_sum_elemSymm`, `hasSum_compSymm_mul_pow`,
  `sum_neg_one_pow_elemSymm_mul_compSymm_eq_zero`, `sum_compSymm_mul_elemSymm_neg_eq_zero`
* `vandermonde_det_eq_prod_Ioi`, `vandermonde_full_prod_eq_zero`,
  `vandermonde_full_prod_ne_det_witness`, `vandermondeInv`, `vandermonde_mul_vandermondeInv`,
  `vandermondeInv_mul_vandermonde`, `vandermonde_inv_eq_vandermondeInv`,
  `sum_pow_mul_elemSymm_div_prod_sub`, `sum_pow_mul_elemSymm_omit_eq_ite`
* `ratSimpleResidue`, `sum_ratSimpleResidue_eq_zero`, `sum_eval_div_prod_sub_eq_zero`,
  `eval_div_prod_sub_eq_sum_ratSimpleResidue`, `tendsto_mul_sub_eval_div_prod_ratSimpleResidue`,
  `tendsto_mul_eval_div_prod_cobounded_zero`

## Source correspondence

* Appendix D (`\label{mathematicaltools}`, lines 2082–2256 of `article_hiver_2024.tex`):
  - Subsection D.1 -> `elemSymm`, `compSymm`, `elemSymm_eq_sum_strictMono`,
    `compSymm_eq_sum_monotone`, `elemSymmGen_eq_prod`, `hasSum_compSymm_mul_pow`,
    `coeff_truncCompSymm_mul_elemSymm`, `sum_neg_one_pow_elemSymm_mul_compSymm_eq_zero`,
    `sum_compSymm_mul_elemSymm_neg_eq_zero`
  - Subsection D.2 -> `vandermonde_det_eq_prod_Ioi`, `vandermondeInv`,
    `vandermonde_mul_vandermondeInv`, `vandermondeInv_mul_vandermonde`,
    `vandermonde_inv_eq_vandermondeInv`, `sum_pow_mul_elemSymm_div_prod_sub`,
    `sum_pow_mul_elemSymm_omit_eq_ite`, `sum_pow_mul_elemSymmOmit_eq_ite`
  - Subsection D.3 -> `ratSimpleResidue`, `sum_ratSimpleResidue_eq_zero`,
    `sum_eval_div_prod_sub_eq_zero`, `sum_eval_div_derivative_eq_zero`,
    `eval_div_prod_sub_eq_sum_ratSimpleResidue`,
    `tendsto_mul_sub_eval_div_prod_ratSimpleResidue`, `tendsto_mul_eval_div_prod_cobounded_zero`

## Formalization Notes

* In Appendix D.2 (line 2120 of `article_hiver_2024.tex`), $\det V(\bar{x})$ is written with an
  unrestricted product $\prod_{1 \leqslant i, j \leqslant N} (x_j - x_i)$, which vanishes for
  $N \geqslant 1$ via $i = j$ (`vandermonde_full_prod_eq_zero`,
  `vandermonde_full_prod_ne_det_witness`). As indicated on line 2122 ($\Delta(\bar{x})$ at $c = 1$,
  defined on line 276 over $1 \leqslant i < j \leqslant n$), the intended index range is $i < j$
  (`vandermonde_det_eq_prod_Ioi`).
-/

@[expose] public section

open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2509_11797

/-! ### Part 1: Elementary and Complete Homogeneous Symmetric Functions -/

section OmitElem

/-- Omitting the $k$-th entry of an $(N + 1)$-tuple $x$, corresponding to $\bar{x}_k$. -/
def omitElem {α : Type*} {N : ℕ} (x : Fin (N + 1) → α) (k : Fin (N + 1)) : Fin N → α :=
  x ∘ k.succAbove

theorem omitElem_def {α : Type*} {N : ℕ} (x : Fin (N + 1) → α) (k : Fin (N + 1)) :
    omitElem x k = x ∘ k.succAbove := rfl

@[simp, grind =]
theorem omitElem_apply {α : Type*} {N : ℕ} (x : Fin (N + 1) → α) (k : Fin (N + 1)) (i : Fin N) :
    omitElem x k i = x (k.succAbove i) := rfl

private lemma univ_erase_eq_map_succAboveEmb {N : ℕ} (k : Fin (N + 1)) :
    (Finset.univ : Finset (Fin (N + 1))).erase k = Finset.univ.map k.succAboveEmb := by ext j; simp

private lemma filter_ne_eq_erase {N : ℕ} (j : Fin N) :
    ({k : Fin N | k ≠ j} : Finset (Fin N)) = Finset.univ.erase j := by ext k; simp

end OmitElem

section SymmetricSemiring

variable {R : Type*} [CommSemiring R]

/-- The $r$-th elementary symmetric function $e_r(\bar{x})$ of $x : \mathrm{Fin}\,N \to R$. -/
def elemSymm {N : ℕ} (x : Fin N → R) (r : ℕ) : R := (Finset.univ.val.map x).esymm r

theorem elemSymm_def {N : ℕ} (x : Fin N → R) (r : ℕ) :
    elemSymm x r = (Finset.univ.val.map x).esymm r := rfl

/-- Subset-product expansion of `elemSymm` over $r$-element subsets of $\mathrm{Fin}\,N$. -/
theorem elemSymm_eq_sum_powersetCard {N : ℕ} (x : Fin N → R) (r : ℕ) :
    elemSymm x r = ∑ s ∈ (Finset.univ : Finset (Fin N)).powersetCard r, ∏ i ∈ s, x i :=
  Finset.esymm_map_val x Finset.univ r

@[simp, grind =]
theorem elemSymm_zero {N : ℕ} (x : Fin N → R) : elemSymm x 0 = 1 := by simp [elemSymm]

@[simp]
theorem elemSymm_one {N : ℕ} (x : Fin N → R) : elemSymm x 1 = ∑ i : Fin N, x i := by
  rw [elemSymm_eq_sum_powersetCard, Finset.powersetCard_one]; simp

/-- The top elementary symmetric function $e_N(\bar{x})$ equals $\prod_{i=0}^{N-1} x_i$. -/
theorem elemSymm_self {N : ℕ} (x : Fin N → R) : elemSymm x N = ∏ i : Fin N, x i := by
  have hpow : (Finset.univ : Finset (Fin N)).powersetCard N = {Finset.univ} := by
    convert Finset.powersetCard_self (Finset.univ : Finset (Fin N))
    exact (Finset.card_fin N).symm
  rw [elemSymm_eq_sum_powersetCard, hpow, Finset.sum_singleton]

/-- For $r > N$, the $r$-th elementary symmetric function of $N$ variables vanishes. -/
theorem elemSymm_of_gt {N : ℕ} {x : Fin N → R} {r : ℕ} (hr : N < r) : elemSymm x r = 0 := by
  rw [elemSymm, Multiset.esymm_of_card_lt]; simpa using hr

/-- Permutation invariance of `elemSymm`. -/
theorem elemSymm_comp_perm {N : ℕ} (x : Fin N → R) (σ : Equiv.Perm (Fin N)) (r : ℕ) :
    elemSymm (x ∘ σ) r = elemSymm x r := by
  rw [elemSymm_eq_sum_powersetCard, elemSymm_eq_sum_powersetCard]
  refine Finset.sum_bij (fun s _ ↦ s.map σ.toEmbedding) ?_ ?_ ?_ fun s _ ↦ by
    rw [Finset.prod_map]; rfl
  · intro s hs; simp only [Finset.mem_powersetCard_univ] at hs ⊢; simpa using hs
  · intro _ _ _ _ h; exact Finset.map_injective σ.toEmbedding h
  · intro t ht
    refine ⟨t.map σ.symm.toEmbedding, ?_, by ext a; simp⟩
    simp only [Finset.mem_powersetCard_univ] at ht ⊢; simpa using ht

/-- Homogeneous scaling of degree $r$ for `elemSymm`. -/
theorem elemSymm_smul {N : ℕ} (c : R) (x : Fin N → R) (r : ℕ) :
    elemSymm (fun i ↦ c * x i) r = c ^ r * elemSymm x r := by
  have h := Multiset.pow_smul_esymm c r (Finset.univ.val.map x)
  simpa [elemSymm, Multiset.map_map, Function.comp_def, smul_eq_mul] using h.symm

/-- Strictly increasing tuple expansion of `elemSymm` over `StrictMono` maps `Fin r → Fin N`. -/
theorem elemSymm_eq_sum_strictMono {N : ℕ} (x : Fin N → R) (r : ℕ) :
    elemSymm x r =
      ∑ f ∈ (Finset.univ : Finset (Fin r → Fin N)) with StrictMono f, ∏ a : Fin r, x (f a) := by
  rw [elemSymm_eq_sum_powersetCard]
  refine Finset.sum_bij (fun s hs ↦ ⇑(s.orderEmbOfFin (Finset.mem_powersetCard_univ.mp hs)))
    (fun s hs ↦ by simp [(s.orderEmbOfFin (Finset.mem_powersetCard_univ.mp hs)).strictMono])
    ?_ ?_ ?_
  · intro s₁ _ s₂ _ h
    have hrange := congr_arg Set.range h
    rw [Finset.range_orderEmbOfFin, Finset.range_orderEmbOfFin] at hrange
    exact Finset.coe_inj.mp hrange
  · intro f hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let s : Finset (Fin N) := Finset.univ.map ⟨f, hf.injective⟩
    have hs : s.card = r := by simp [s]
    exact ⟨s, Finset.mem_powersetCard_univ.mpr hs,
      (Finset.orderEmbOfFin_unique hs (fun a ↦ by simp [s]) hf).symm⟩
  · intro s hs
    have hcard := Finset.mem_powersetCard_univ.mp hs
    have hmap : Finset.univ.map (s.orderEmbOfFin hcard).toEmbedding = s := by
      ext a; simp only [Finset.mem_map, Finset.mem_univ, true_and]
      change (∃ b, (s.orderEmbOfFin hcard) b = a) ↔ a ∈ s
      rw [← Set.mem_range, Finset.range_orderEmbOfFin s hcard, Finset.mem_coe]
    conv_lhs => rw [← hmap]
    rw [Finset.prod_map]; rfl

/-- Elementary symmetric function of $x$ with index $k$ omitted, defined uniformly for any $N$. -/
def elemSymmOmit {N : ℕ} (x : Fin N → R) (k : Fin N) (r : ℕ) : R :=
  ((Finset.univ.erase k).val.map x).esymm r

theorem elemSymmOmit_def {N : ℕ} (x : Fin N → R) (k : Fin N) (r : ℕ) :
    elemSymmOmit x k r = ((Finset.univ.erase k).val.map x).esymm r := rfl

@[simp]
theorem elemSymmOmit_succ_eq {N : ℕ} (x : Fin (N + 1) → R) (k : Fin (N + 1)) (r : ℕ) :
    elemSymmOmit x k r = elemSymm (omitElem x k) r := by
  rw [elemSymmOmit, univ_erase_eq_map_succAboveEmb, Finset.map_val, Multiset.map_map]; rfl

private lemma multiset_esymm_cons (a : R) (m : Multiset R) (r : ℕ) :
    (a ::ₘ m).esymm (r + 1) = m.esymm (r + 1) + a * m.esymm r := by
  rw [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add]
  congr 1; simp [Multiset.esymm, Multiset.map_map, Multiset.sum_map_mul_left]

/-- Deletion recurrence $e_{r+1}(\bar{x}) = e_{r+1}(\bar{x}_k) + x_k e_r(\bar{x}_k)$. -/
theorem elemSymm_succ_eq_add_omitElem {N : ℕ} (x : Fin (N + 1) → R) (k : Fin (N + 1)) (r : ℕ) :
    elemSymm x (r + 1) = elemSymm (omitElem x k) (r + 1) + x k * elemSymm (omitElem x k) r := by
  have hcons : (Finset.univ : Finset (Fin (N + 1))).val =
      k ::ₘ ((Finset.univ : Finset (Fin (N + 1))).erase k).val :=
    (Multiset.cons_erase (Finset.mem_univ k)).symm
  rw [elemSymm, hcons, Multiset.map_cons, multiset_esymm_cons, ← elemSymmOmit_def,
    ← elemSymmOmit_def, elemSymmOmit_succ_eq, elemSymmOmit_succ_eq]

/-- The polynomial generating function $E_{\bar{x}}(t) = \sum_{r=0}^N e_r(\bar{x}) t^r$. -/
def elemSymmGen {N : ℕ} (x : Fin N → R) (t : R) : R :=
  ∑ r ∈ Finset.range (N + 1), elemSymm x r * t ^ r

theorem elemSymmGen_def {N : ℕ} (x : Fin N → R) (t : R) :
    elemSymmGen x t = ∑ r ∈ Finset.range (N + 1), elemSymm x r * t ^ r := rfl

/-- Generating-function product formula $\sum_{r=0}^N e_r(\bar{x}) t^r = \prod_i (1 + x_i t)$. -/
theorem elemSymmGen_eq_prod {N : ℕ} (x : Fin N → R) (t : R) :
    elemSymmGen x t = ∏ i : Fin N, (1 + x i * t) := by
  induction N with
  | zero => simp [elemSymmGen]
  | succ n ih =>
    let x' := omitElem x 0
    let S₁ := ∑ k ∈ Finset.range (n + 1), elemSymm x' (k + 1) * t ^ (k + 1)
    let S₀ := ∑ k ∈ Finset.range (n + 1), elemSymm x' k * t ^ k
    have hprod : ∏ i : Fin (n + 1), (1 + x i * t) =
        (1 + x 0 * t) * ∏ i : Fin n, (1 + x' i * t) := by simp [Fin.prod_univ_succ, x']
    rw [hprod, ← ih x', elemSymmGen, elemSymmGen, Finset.sum_range_succ', elemSymm_zero, pow_zero,
      mul_one]
    have hsplit : ∑ k ∈ Finset.range (n + 1), elemSymm x (k + 1) * t ^ (k + 1) =
        S₁ + (x 0 * t) * S₀ := by
      dsimp [S₁, S₀]; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [elemSymm_succ_eq_add_omitElem x 0 k, pow_succ]; ring
    have hfirst : 1 + S₁ = S₀ := by
      dsimp [S₁, S₀]
      rw [Finset.sum_range_succ, elemSymm_of_gt (Nat.lt_succ_self n), zero_mul, add_zero,
        Finset.sum_range_succ', elemSymm_zero, pow_zero, mul_one, add_comm]
    rw [hsplit]
    change (S₁ + (x 0 * t) * S₀) + 1 = (1 + x 0 * t) * S₀
    calc (S₁ + (x 0 * t) * S₀) + 1 = (1 + S₁) + (x 0 * t) * S₀ := by ring
      _ = (1 + x 0 * t) * S₀ := by rw [hfirst]; ring

/-- The $r$-th complete homogeneous symmetric function $h_r(\bar{x})$ of $x$. -/
def compSymm {N : ℕ} (x : Fin N → R) (r : ℕ) : R := Finset.completeHomog Finset.univ x r

theorem compSymm_def {N : ℕ} (x : Fin N → R) (r : ℕ) :
    compSymm x r = Finset.completeHomog Finset.univ x r := rfl

/-- Sum over symmetric multisets `Sym (Fin N) r` for `compSymm`. -/
theorem compSymm_eq_sum_sym {N : ℕ} (x : Fin N → R) (r : ℕ) :
    compSymm x r = ∑ m : Sym (Fin N) r, (m.1.map x).prod := by
  rw [compSymm, Finset.completeHomog_def]
  rw [show (Finset.univ : Finset (Fin N)).sym r = Finset.univ by ext m; simp]

@[simp, grind =]
theorem compSymm_zero {N : ℕ} (x : Fin N → R) : compSymm x 0 = 1 :=
  Finset.completeHomog_zero Finset.univ x

@[simp]
theorem compSymm_one {N : ℕ} (x : Fin N → R) : compSymm x 1 = ∑ i : Fin N, x i :=
  Finset.completeHomog_one Finset.univ x

@[simp]
theorem compSymm_empty_succ (x : Fin 0 → R) (r : ℕ) : compSymm x (r + 1) = 0 :=
  Finset.completeHomog_empty_succ x r

/-- Permutation invariance of `compSymm`. -/
theorem compSymm_comp_perm {N : ℕ} (x : Fin N → R) (σ : Equiv.Perm (Fin N)) (r : ℕ) :
    compSymm (x ∘ σ) r = compSymm x r := by
  rw [compSymm, show x ∘ ⇑σ = x ∘ σ.toEmbedding from rfl,
    ← Finset.completeHomog_map σ.toEmbedding Finset.univ x r]; simp [compSymm]

private lemma multiset_prod_map_smul {N : ℕ} (c : R) (x : Fin N → R) (m : Multiset (Fin N)) :
    (m.map (fun i ↦ c * x i)).prod = c ^ m.card * (m.map x).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, ih, pow_succ]; ring

/-- Homogeneous scaling of degree $r$ for `compSymm`. -/
theorem compSymm_smul {N : ℕ} (c : R) (x : Fin N → R) (r : ℕ) :
    compSymm (fun i ↦ c * x i) r = c ^ r * compSymm x r := by
  rw [compSymm_eq_sum_sym, compSymm_eq_sum_sym, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [multiset_prod_map_smul, m.2]

/-- Convolution expansion $h_r(\bar{x}) = \sum_{j=0}^r x_k^j h_{r-j}(\bar{x}_k)$. -/
theorem compSymm_eq_sum_omitElem {N : ℕ} (x : Fin (N + 1) → R) (k : Fin (N + 1)) (r : ℕ) :
    compSymm x r = ∑ j ∈ Finset.range (r + 1), x k ^ j * compSymm (omitElem x k) (r - j) := by
  have huniv : (Finset.univ : Finset (Fin (N + 1))) = insert k (Finset.univ.erase k) :=
    (Finset.insert_erase (Finset.mem_univ k)).symm
  rw [compSymm, huniv, Finset.completeHomog_insert (Finset.notMem_erase k _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [univ_erase_eq_map_succAboveEmb, Finset.completeHomog_map]; rfl

/-- Pascal deletion recurrence $h_{r+1}(\bar{x}) = h_{r+1}(\bar{x}_k) + x_k h_r(\bar{x})$. -/
theorem compSymm_succ_eq_add_omitElem {N : ℕ} (x : Fin (N + 1) → R) (k : Fin (N + 1)) (r : ℕ) :
    compSymm x (r + 1) = compSymm (omitElem x k) (r + 1) + x k * compSymm x r := by
  have huniv : (Finset.univ : Finset (Fin (N + 1))) = insert k (Finset.univ.erase k) :=
    (Finset.insert_erase (Finset.mem_univ k)).symm
  rw [compSymm, huniv, Finset.completeHomog_insert_succ (Finset.notMem_erase k _), ← huniv,
    univ_erase_eq_map_succAboveEmb, Finset.completeHomog_map]; rfl

private lemma list_ofFn_sort_get {N r : ℕ} (m : Sym (Fin N) r) :
    List.ofFn (fun a : Fin r ↦
      (m.1.sort (· ≤ ·)).get (a.cast (by rw [Multiset.length_sort, m.2]))) =
      m.1.sort (· ≤ ·) := by
  apply List.ext_getElem (by rw [List.length_ofFn, Multiset.length_sort, m.2])
  intro i _ _; simp; rfl

/-- Weakly increasing tuple expansion of `compSymm` over `Monotone` maps `Fin r → Fin N`. -/
theorem compSymm_eq_sum_monotone {N : ℕ} (x : Fin N → R) (r : ℕ) :
    compSymm x r =
      ∑ f ∈ (Finset.univ : Finset (Fin r → Fin N)) with Monotone f, ∏ a : Fin r, x (f a) := by
  rw [compSymm_eq_sum_sym]; symm
  refine Finset.sum_bij (fun f _ ↦ ⟨Finset.univ.val.map f, by simp⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ by rw [Multiset.map_map]; rfl)
  · intro f₁ hf₁ f₂ hf₂ h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
    have hperm : (List.ofFn f₁).Perm (List.ofFn f₂) := by
      rw [← Multiset.coe_eq_coe]
      have hfn : ∀ g : Fin r → Fin N, (↑(List.ofFn g) : Multiset (Fin N)) =
          Finset.univ.val.map g := fun g ↦ by rw [List.ofFn_eq_map]; rfl
      rw [hfn, hfn]; exact congr_arg Subtype.val h
    exact List.ofFn_injective (hperm.eq_of_pairwise'
      (List.pairwise_ofFn.mpr fun _ _ hij ↦ hf₁ hij.le)
      (List.pairwise_ofFn.mpr fun _ _ hij ↦ hf₂ hij.le))
  · intro m _
    let g : Fin r → Fin N := fun a ↦
      (m.1.sort (· ≤ ·)).get (a.cast (by rw [Multiset.length_sort, m.2]))
    have hg_mono : Monotone g := fun a b hab ↦
      (m.1.pairwise_sort (· ≤ ·)).rel_get_of_le (Fin.le_def.mpr hab)
    refine ⟨g, by simp [hg_mono], Subtype.ext ?_⟩
    have hfn : Finset.univ.val.map g = ↑(List.ofFn g) := by rw [List.ofFn_eq_map]; rfl
    change Finset.univ.val.map g = m.1; rw [hfn, list_ofFn_sort_get, Multiset.sort_eq]

end SymmetricSemiring

section SymmetricRing

variable {R : Type*} [CommRing R]

/-- Sign-alternation of `elemSymm` under negation: $e_r(-\bar{x}) = (-1)^r e_r(\bar{x})$. -/
theorem elemSymm_neg {N : ℕ} (x : Fin N → R) (r : ℕ) :
    elemSymm (-x) r = (-1 : R) ^ r * elemSymm x r := by
  rw [show (-x) = fun i ↦ (-1 : R) * x i from funext fun _ ↦ by simp, elemSymm_smul]

/-- Sign-alternation of `compSymm` under negation: $h_r(-\bar{x}) = (-1)^r h_r(\bar{x})$. -/
theorem compSymm_neg {N : ℕ} (x : Fin N → R) (r : ℕ) :
    compSymm (-x) r = (-1 : R) ^ r * compSymm x r := by
  rw [show (-x) = fun i ↦ (-1 : R) * x i from funext fun _ ↦ by simp, compSymm_smul]

/-- Signed generating-function identity $E_{\bar{x}}(-t) = \prod_{i=0}^{N-1} (1 - x_i t)$. -/
theorem elemSymmGen_neg {N : ℕ} (x : Fin N → R) (t : R) :
    elemSymmGen x (-t) = ∏ i : Fin N, (1 - x i * t) := by
  rw [elemSymmGen_eq_prod]; exact Finset.prod_congr rfl fun _ _ ↦ by ring

/-- Monic nodal product $\prod_i (z - x_i) = \sum_{r=0}^N (-1)^r e_r(\bar{x}) z^{N-r}$. -/
theorem prod_sub_eq_sum_elemSymm {N : ℕ} (x : Fin N → R) (z : R) :
    ∏ i : Fin N, (z - x i) =
      ∑ r ∈ Finset.range (N + 1), (-1 : R) ^ r * elemSymm x r * z ^ (N - r) := by
  have heval := congr_arg (Polynomial.evalRingHom z)
    (Multiset.prod_X_sub_X_eq_sum_esymm (Finset.univ.val.map x))
  have hlhs : Polynomial.evalRingHom z
      (((Finset.univ.val.map x).map fun t ↦ Polynomial.X - Polynomial.C t).prod) =
        ∏ i : Fin N, (z - x i) := by
    rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
    change (Finset.univ.val.map fun i : Fin N ↦
      Polynomial.eval z (Polynomial.X - Polynomial.C (x i))).prod = _
    simp [Finset.prod]
  rw [show (Finset.univ.val.map x).card = N by simp, hlhs, map_sum] at heval
  exact heval.trans (Finset.sum_congr rfl fun r _ ↦ by simp [elemSymm, mul_assoc])

private lemma sum_alt_elemSymm_compSymm_succ_step {N : ℕ} (x : Fin (N + 1) → R) (m : ℕ) :
    ∑ r ∈ Finset.range (m + 2), (-1 : R) ^ r * elemSymm x r * compSymm x (m + 1 - r) =
      ∑ r ∈ Finset.range (m + 2),
        (-1 : R) ^ r * elemSymm (omitElem x 0) r * compSymm (omitElem x 0) (m + 1 - r) := by
  let x' := omitElem x 0
  let S' : ℕ → R := fun k ↦
    ∑ r ∈ Finset.range (k + 1), (-1 : R) ^ r * elemSymm x' r * compSymm x (k - r)
  have h1 : ∑ r ∈ Finset.range (m + 2), (-1 : R) ^ r * elemSymm x r * compSymm x (m + 1 - r) =
      S' (m + 1) - x 0 * S' m := by
    rw [Finset.sum_range_succ', pow_zero, elemSymm_zero, one_mul, one_mul, Nat.sub_zero]
    have hsplit : ∑ r ∈ Finset.range (m + 1),
          (-1 : R) ^ (r + 1) * elemSymm x (r + 1) * compSymm x (m + 1 - (r + 1)) =
        (∑ r ∈ Finset.range (m + 1),
          (-1 : R) ^ (r + 1) * elemSymm x' (r + 1) * compSymm x (m + 1 - (r + 1))) -
          x 0 * S' m := by
      dsimp [S']; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [elemSymm_succ_eq_add_omitElem x 0 r, Nat.succ_sub_succ, pow_succ]; ring
    have hcomb : S' (m + 1) = compSymm x (m + 1) + ∑ r ∈ Finset.range (m + 1),
        (-1 : R) ^ (r + 1) * elemSymm x' (r + 1) * compSymm x (m + 1 - (r + 1)) := by
      dsimp [S']
      rw [Finset.sum_range_succ', pow_zero, elemSymm_zero, one_mul, one_mul, Nat.sub_zero, add_comm]
    rw [hsplit, hcomb]; ring
  have h2 : S' (m + 1) =
      (∑ r ∈ Finset.range (m + 2), (-1 : R) ^ r * elemSymm x' r * compSymm x' (m + 1 - r)) +
        x 0 * S' m := by
    dsimp [S']; rw [Finset.sum_range_succ (n := m + 1), Finset.sum_range_succ (n := m + 1)]
    simp only [Nat.sub_self, compSymm_zero, mul_one]
    have hinner :
        ∑ r ∈ Finset.range (m + 1), (-1 : R) ^ r * elemSymm x' r * compSymm x (m + 1 - r) =
          (∑ r ∈ Finset.range (m + 1), (-1 : R) ^ r * elemSymm x' r * compSymm x' (m + 1 - r)) +
            x 0 * S' m := by
      dsimp [S']; rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hlt : r < m + 1 := Finset.mem_range.mp hr
      rw [show m + 1 - r = (m - r) + 1 by omega, compSymm_succ_eq_add_omitElem x 0 (m - r)]; ring
    rw [hinner]; ring
  rw [h1, h2]; ring

/-- Alternating reciprocity $\sum_{r=0}^n (-1)^r e_r(\bar{x}) h_{n-r}(\bar{x}) = 0$ for $n > 0$. -/
theorem sum_neg_one_pow_elemSymm_mul_compSymm_eq_zero {N : ℕ} (x : Fin N → R) {n : ℕ}
    (hn : 0 < n) :
    ∑ r ∈ Finset.range (n + 1), (-1 : R) ^ r * elemSymm x r * compSymm x (n - r) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction N with
  | zero =>
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    cases r with
    | zero => simp [compSymm_empty_succ]
    | succ r => rw [elemSymm_of_gt (Nat.zero_lt_succ r)]; ring
  | succ N ih => rw [sum_alt_elemSymm_compSymm_succ_step x m]; exact ih (omitElem x 0)

/-- Kronecker-delta form $\sum_{r=0}^n (-1)^r e_r(\bar{x}) h_{n-r}(\bar{x}) = \delta_{n, 0}$. -/
theorem sum_neg_one_pow_elemSymm_mul_compSymm {N : ℕ} (x : Fin N → R) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 1), (-1 : R) ^ r * elemSymm x r * compSymm x (n - r) =
      if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, sum_neg_one_pow_elemSymm_mul_compSymm_eq_zero x (Nat.pos_of_ne_zero hn)]

/-- Reindexed reciprocity $\sum_{l=0}^n h_l(\bar{x}) e_{n-l}(-\bar{x}) = 0$ for $n > 0$. -/
theorem sum_compSymm_mul_elemSymm_neg_eq_zero {N : ℕ} (x : Fin N → R) {n : ℕ} (hn : 0 < n) :
    ∑ l ∈ Finset.range (n + 1), compSymm x l * elemSymm (-x) (n - l) = 0 := by
  rw [← Finset.sum_range_reflect]; simp only [Nat.add_sub_cancel]
  have heq : (∑ j ∈ Finset.range (n + 1), compSymm x (n - j) * elemSymm (-x) (n - (n - j))) =
      ∑ r ∈ Finset.range (n + 1), (-1 : R) ^ r * elemSymm x r * compSymm x (n - r) :=
    Finset.sum_congr rfl fun r hr ↦ by
      rw [Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), elemSymm_neg]; ring
  rw [heq]; exact sum_neg_one_pow_elemSymm_mul_compSymm_eq_zero x hn

/-- Kronecker-delta form of $\sum_{l=0}^n h_l(\bar{x}) e_{n-l}(-\bar{x})$ for $n \in \mathbb{N}$. -/
theorem sum_compSymm_mul_elemSymm_neg {N : ℕ} (x : Fin N → R) (n : ℕ) :
    ∑ l ∈ Finset.range (n + 1), compSymm x l * elemSymm (-x) (n - l) =
      if n = 0 then 1 else 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn, sum_compSymm_mul_elemSymm_neg_eq_zero x (Nat.pos_of_ne_zero hn)]

private lemma coeff_sum_C_mul_X_pow (c : ℕ → R) (K k : ℕ) :
    (∑ r ∈ Finset.range (K + 1), Polynomial.C (c r) * Polynomial.X ^ r).coeff k =
      if k ≤ K then c k else 0 := by
  rw [Polynomial.finsetSum_coeff]
  by_cases hk : k ≤ K
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k (fun b _ hb ↦ by rw [Polynomial.coeff_C_mul_X_pow]; simp [hb.symm])
      (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim),
      Polynomial.coeff_C_mul_X_pow]; simp
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbK : b ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [Polynomial.coeff_C_mul_X_pow]; simp [show k ≠ b by omega]

/-- Truncated polynomial generating-function reciprocity $H_{\bar{x}}(X) E_{\bar{x}}(-X) \equiv 1
\pmod{X^{M+1}}$: for every $n \leqslant M$, the $X^n$-coefficient equals $\delta_{n, 0}$. -/
theorem coeff_truncCompSymm_mul_elemSymm {N M : ℕ} (x : Fin N → R) {n : ℕ} (hn : n ≤ M) :
    ((∑ r ∈ Finset.range (M + 1), Polynomial.C (compSymm x r) * Polynomial.X ^ r) *
      (∑ r ∈ Finset.range (N + 1),
        Polynomial.C ((-1 : R) ^ r * elemSymm x r) * Polynomial.X ^ r)).coeff n =
      if n = 0 then 1 else 0 := by
  rw [Polynomial.coeff_mul]
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      (∑ r ∈ Finset.range (M + 1), Polynomial.C (compSymm x r) * Polynomial.X ^ r).coeff p.1 *
        (∑ r ∈ Finset.range (N + 1),
          Polynomial.C ((-1 : R) ^ r * elemSymm x r) * Polynomial.X ^ r).coeff p.2 =
        compSymm x p.1 * elemSymm (-x) p.2 := by
    intro p hp
    have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rw [coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow, elemSymm_neg]
    simp only [show p.1 ≤ M by omega, ↓reduceIte]
    split_ifs with hp2
    · rfl
    · rw [elemSymm_of_gt (Nat.lt_of_not_ge hp2)]; ring
  rw [Finset.sum_congr rfl hterm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    sum_compSymm_mul_elemSymm_neg]

end SymmetricRing

section AnalyticGeneratingFunction

private lemma summable_norm_and_hasSum_compSymm {K : Type*} [NormedField K] {N : ℕ}
    (x : Fin N → K) (t : K) (hxt : ∀ i : Fin N, ‖x i * t‖ < 1) :
    Summable (fun r ↦ ‖compSymm x r * t ^ r‖) ∧
      HasSum (fun r ↦ compSymm x r * t ^ r) (∏ i : Fin N, (1 - x i * t)⁻¹) := by
  induction N with
  | zero =>
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun r hr ↦ ?_, ?_⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.notMem_singleton.mp hr)
      simp [compSymm_empty_succ]
    · rw [show (∏ i : Fin 0, (1 - x i * t)⁻¹) = compSymm x 0 * t ^ 0 by simp]
      refine hasSum_single 0 fun r hr ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr; simp [compSymm_empty_succ]
  | succ n ih =>
    let x' := omitElem x 0
    obtain ⟨h_norm', h_ih⟩ := ih x' fun i ↦ hxt ((0 : Fin (n + 1)).succAbove i)
    have h_geom : HasSum (fun j ↦ (x 0 * t) ^ j) (1 - x 0 * t)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hxt 0)
    have hf_norm := summable_norm_geometric_of_norm_lt_one (hxt 0)
    have hconv : ∀ r, compSymm x r * t ^ r =
        ∑ j ∈ Finset.range (r + 1), (x 0 * t) ^ j * (compSymm x' (r - j) * t ^ (r - j)) := by
      intro r; rw [compSymm_eq_sum_omitElem x 0 r, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show t ^ r = t ^ j * t ^ (r - j) by rw [← pow_add, Nat.add_sub_of_le hle], mul_pow]; ring
    have hsum_norm : Summable (fun r ↦ ‖compSymm x r * t ^ r‖) := by
      simp_rw [hconv]
      exact summable_norm_sum_mul_range_of_summable_norm (f := fun j ↦ (x 0 * t) ^ j)
        (g := fun r ↦ compSymm x' r * t ^ r) hf_norm h_norm'
    have hcauchy := hasSum_sum_range_mul_of_summable_norm' (f := fun j ↦ (x 0 * t) ^ j)
      (g := fun r ↦ compSymm x' r * t ^ r) hf_norm h_geom.summable h_norm' h_ih.summable
    have hprod_eq : (1 - x 0 * t)⁻¹ * (∏ i : Fin n, (1 - x' i * t)⁻¹) =
        ∏ i : Fin (n + 1), (1 - x i * t)⁻¹ := by simp [Fin.prod_univ_succ, x', omitElem, mul_comm]
    rw [h_geom.tsum_eq, h_ih.tsum_eq, hprod_eq] at hcauchy
    exact ⟨hsum_norm, hcauchy.congr_fun hconv⟩

/-- Analytic generating function for complete homogeneous symmetric functions over any normed
field $K$: when $\|x_i t\| < 1$ for all $i$, $\sum_{r=0}^\infty h_r(\bar{x}) t^r$ converges to
$\prod_{i=0}^{N-1} (1 - x_i t)^{-1}$. -/
theorem hasSum_compSymm_mul_pow {K : Type*} [NormedField K] {N : ℕ} (x : Fin N → K) (t : K)
    (hxt : ∀ i : Fin N, ‖x i * t‖ < 1) :
    HasSum (fun r ↦ compSymm x r * t ^ r) (∏ i : Fin N, (1 - x i * t)⁻¹) :=
  (summable_norm_and_hasSum_compSymm x t hxt).2

/-- Infinite-sum evaluation $\sum_{r=0}^\infty h_r(\bar{x}) t^r =
\prod_{i=0}^{N-1} (1 - x_i t)^{-1}$ over any normed field $K$ when $\|x_i t\| < 1$ for all $i$. -/
theorem tsum_compSymm_mul_pow {K : Type*} [NormedField K] {N : ℕ} (x : Fin N → K) (t : K)
    (hxt : ∀ i : Fin N, ‖x i * t‖ < 1) :
    (∑' r : ℕ, compSymm x r * t ^ r) = ∏ i : Fin N, (1 - x i * t)⁻¹ :=
  (hasSum_compSymm_mul_pow x t hxt).tsum_eq

end AnalyticGeneratingFunction

/-! ### Part 2: Vandermonde Matrix, Determinant, and Explicit Inverse -/

section VandermondeDet

/-- Sharp Vandermonde determinant $\det V(\bar{x}) = \prod_{0 \leqslant i < j < N} (x_j - x_i)$. -/
theorem vandermonde_det_eq_prod_Ioi {R : Type*} [CommRing R] {N : ℕ} (x : Fin N → R) :
    (Matrix.vandermonde x).det = ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x j - x i) :=
  Matrix.det_vandermonde x

/-- Unrestricted double product $\prod_{i, j} (x_j - x_i) = 0$ for $N \geqslant 1$ via $j = i$. -/
theorem vandermonde_full_prod_eq_zero {R : Type*} [CommRing R] {N : ℕ} (hN : 0 < N)
    (x : Fin N → R) : (∏ i : Fin N, ∏ j : Fin N, (x j - x i)) = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩)
    (Finset.prod_eq_zero (Finset.mem_univ ⟨0, hN⟩) (sub_self _))

/-- Concrete witness $x = (0, 1) \in \mathbb{C}^2$ showing $\prod_{i, j} (x_j - x_i) = 0 \neq
\det V(\bar{x}) = 1$. -/
theorem vandermonde_full_prod_ne_det_witness :
    let x : Fin 2 → ℂ := ![0, 1]
    Function.Injective x ∧ (∏ i : Fin 2, ∏ j : Fin 2, (x j - x i)) = 0 ∧
      (Matrix.vandermonde x).det = 1 ∧
      (∏ i : Fin 2, ∏ j : Fin 2, (x j - x i)) ≠ (Matrix.vandermonde x).det := by
  have hdet : (Matrix.vandermonde (![0, 1] : Fin 2 → ℂ)).det = 1 := by
    rw [Matrix.det_vandermonde, Fin.prod_univ_two]
    have h0 : Finset.Ioi (0 : Fin 2) = {1} := by ext j; fin_cases j <;> simp
    have h1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext j; fin_cases j <;> simp
    rw [h0, h1]; norm_num
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    vandermonde_full_prod_eq_zero (by omega) _, hdet, ?_⟩
  rw [vandermonde_full_prod_eq_zero (by omega), hdet]; exact zero_ne_one

end VandermondeDet

section VandermondeInverse

variable {K : Type*} [Field K]

/-- Explicit inverse of the $N \times N$ Vandermonde matrix $V(\bar{x})$, with $(i, j)$-entry
$(-1)^{N - 1 - i} e_{N - 1 - i}(\bar{x}_j) / \prod_{k \neq j} (x_j - x_k)$. -/
def vandermondeInv {N : ℕ} (x : Fin N → K) : Matrix (Fin N) (Fin N) K :=
  match N, x with
  | 0, _ => 1
  | n + 1, x => Matrix.of fun i j ↦
      (-1 : K) ^ (n - i.1) * elemSymm (omitElem x j) (n - i.1) /
        ∏ k : Fin (n + 1) with k ≠ j, (x j - x k)

theorem vandermondeInv_succ_def {N : ℕ} (x : Fin (N + 1) → K) :
    vandermondeInv x = Matrix.of fun i j ↦
      (-1 : K) ^ (N - i.1) * elemSymm (omitElem x j) (N - i.1) /
        ∏ k : Fin (N + 1) with k ≠ j, (x j - x k) := rfl

@[simp, grind =]
theorem vandermondeInv_succ_apply {N : ℕ} (x : Fin (N + 1) → K) (i j : Fin (N + 1)) :
    vandermondeInv x i j = (-1 : K) ^ (N - i.1) * elemSymm (omitElem x j) (N - i.1) /
      ∏ k : Fin (N + 1) with k ≠ j, (x j - x k) := rfl

/-- Uniform entry formula for `vandermondeInv` at arbitrary dimension $N$ via `elemSymmOmit`. -/
theorem vandermondeInv_apply {N : ℕ} (x : Fin N → K) (i j : Fin N) :
    vandermondeInv x i j = (-1 : K) ^ (N - 1 - i.1) * elemSymmOmit x j (N - 1 - i.1) /
      ∏ k : Fin N with k ≠ j, (x j - x k) := by
  cases N with
  | zero => exact i.elim0
  | succ n => simp

private lemma coeff_lagrange_basis_eq_vandermondeInv {N : ℕ} (x : Fin (N + 1) → K)
    (i j : Fin (N + 1)) :
    (Lagrange.basis Finset.univ x j).coeff i.1 = vandermondeInv x i j := by
  rw [Lagrange.basis]
  let s := (Finset.univ : Finset (Fin (N + 1))).erase j
  have hfac : ∏ k ∈ s, Lagrange.basisDivisor (x j) (x k) =
      Polynomial.C (∏ k ∈ s, (x j - x k))⁻¹ * ∏ k ∈ s, (Polynomial.X - Polynomial.C (x k)) := by
    simp only [Lagrange.basisDivisor, Finset.prod_mul_distrib, ← map_prod, Finset.prod_inv_distrib]
  have hprod_erase : (∏ k ∈ s, (Polynomial.X - Polynomial.C (x k))) =
      ((Finset.univ.val.map (omitElem x j)).map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
    dsimp [s]; rw [univ_erase_eq_map_succAboveEmb, Finset.prod_map]
    change (Finset.univ.val.map fun a ↦ Polynomial.X - Polynomial.C (omitElem x j a)).prod = _
    rw [Multiset.map_map]; rfl
  have hi_le : i.1 ≤ (Finset.univ.val.map (omitElem x j)).card := by simp; omega
  rw [hfac, Polynomial.coeff_C_mul, hprod_erase, Multiset.prod_X_sub_C_coeff _ hi_le,
    show (Finset.univ.val.map (omitElem x j)).card = N by simp, vandermondeInv_succ_apply,
    filter_ne_eq_erase, elemSymm, div_eq_mul_inv, mul_comm]

/-- Right inverse identity $V(\bar{x}) \cdot V(\bar{x})^{-1} = I_N$ for pairwise distinct nodes. -/
theorem vandermonde_mul_vandermondeInv {N : ℕ} {x : Fin N → K} (hx : Function.Injective x) :
    Matrix.vandermonde x * vandermondeInv x = 1 := by
  cases N with
  | zero => ext i _; exact i.elim0
  | succ n =>
    have hvs : Set.InjOn x ↑(Finset.univ : Finset (Fin (n + 1))) := hx.injOn
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    simp_rw [Matrix.vandermonde_apply,
      fun r ↦ (coeff_lagrange_basis_eq_vandermondeInv x r j).symm]
    have hdeg : (Lagrange.basis Finset.univ x j).natDegree < n + 1 := by
      rw [Lagrange.natDegree_basis hvs (Finset.mem_univ j)]; simp
    have heval : (Lagrange.basis Finset.univ x j).eval (x i) =
        ∑ r : Fin (n + 1), x i ^ r.1 * (Lagrange.basis Finset.univ x j).coeff r.1 := by
      rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [← heval]
    by_cases hij : i = j
    · subst hij; simp [Lagrange.eval_basis_self hvs (Finset.mem_univ i)]
    · simp [hij, Lagrange.eval_basis_of_ne (Ne.symm hij) (Finset.mem_univ i)]

/-- Left inverse identity $V(\bar{x})^{-1} \cdot V(\bar{x}) = I_N$ for pairwise distinct nodes. -/
theorem vandermondeInv_mul_vandermonde {N : ℕ} {x : Fin N → K} (hx : Function.Injective x) :
    vandermondeInv x * Matrix.vandermonde x = 1 :=
  mul_eq_one_comm.mp (vandermonde_mul_vandermondeInv hx)

/-- Explicit matrix inverse $(V(\bar{x}))^{-1} = \mathrm{vandermondeInv}\,x$ for injective $x$. -/
theorem vandermonde_inv_eq_vandermondeInv {N : ℕ} {x : Fin N → K} (hx : Function.Injective x) :
    (Matrix.vandermonde x)⁻¹ = vandermondeInv x :=
  Matrix.inv_eq_right_inv (vandermonde_mul_vandermondeInv hx)

/-- Vandermonde orthogonality sum on $\mathrm{Fin}\,(N + 1)$: for injective $x$,
$\sum_k x_k^j (-1)^{N-i} e_{N-i}(\bar{x}_k) (\prod_{q \neq k} (x_k - x_q))^{-1} = \delta_{i, j}$. -/
theorem sum_pow_mul_elemSymm_div_prod_sub {N : ℕ} {x : Fin (N + 1) → K}
    (hx : Function.Injective x) (i j : Fin (N + 1)) :
    ∑ k : Fin (N + 1),
        x k ^ j.1 * (-1 : K) ^ (N - i.1) * elemSymm (x ∘ k.succAbove) (N - i.1) *
          (∏ q : Fin (N + 1) with q ≠ k, (x k - x q))⁻¹ = if i = j then 1 else 0 := by
  have hentry := congr_fun (congr_fun (vandermondeInv_mul_vandermonde hx) i) j
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry; rw [← hentry]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [vandermondeInv_succ_apply, Matrix.vandermonde_apply, omitElem_def, div_eq_mul_inv]; ring

/-- Flexible natural-exponent Vandermonde orthogonality sum on $\mathrm{Fin}\,(N + 1)$: for
injective $x$, $d \leqslant N$, and $l \in \mathbb{N}$, the sum equals $\delta_{d + l, N}$. -/
theorem sum_pow_mul_elemSymm_omit_eq_ite {N : ℕ} {x : Fin (N + 1) → K}
    (hx : Function.Injective x) {d : ℕ} (hd : d ≤ N) (l : ℕ) :
    ∑ k : Fin (N + 1),
        x k ^ d * (-1 : K) ^ l * elemSymm (x ∘ k.succAbove) l *
          (∏ q : Fin (N + 1) with q ≠ k, (x k - x q))⁻¹ = if d + l = N then 1 else 0 := by
  by_cases hl : l ≤ N
  · let i : Fin (N + 1) := ⟨N - l, by omega⟩
    let j : Fin (N + 1) := ⟨d, by omega⟩
    have hi : N - i.1 = l := by simp [i]; omega
    have hij : (i = j) ↔ (d + l = N) := by simp only [Fin.ext_iff, i, j]; omega
    simpa only [hi, show j.1 = d from rfl, hij] using sum_pow_mul_elemSymm_div_prod_sub hx i j
  · simp only [show d + l ≠ N by omega, ↓reduceIte]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [elemSymm_of_gt (Nat.lt_of_not_ge hl)]; ring

/-- Dimension-uniform Vandermonde orthogonality sum on $\mathrm{Fin}\,N$ for $d < N$. -/
theorem sum_pow_mul_elemSymmOmit_eq_ite {N : ℕ} {x : Fin N → K}
    (hx : Function.Injective x) {d : ℕ} (hd : d < N) (l : ℕ) :
    ∑ k : Fin N,
        x k ^ d * (-1 : K) ^ l * elemSymmOmit x k l *
          (∏ q : Fin N with q ≠ k, (x k - x q))⁻¹ = if d + l + 1 = N then 1 else 0 := by
  cases N with
  | zero => exact (Nat.not_lt_zero d hd).elim
  | succ n =>
    simp_rw [elemSymmOmit_succ_eq, omitElem_def, show (d + l + 1 = n + 1) ↔ (d + l = n) by omega]
    exact sum_pow_mul_elemSymm_omit_eq_ite hx (Nat.lt_succ_iff.mp hd) l

end VandermondeInverse

/-! ### Part 3: Simple-Pole Rational Residue Sums and Complex-Analytic Characterization -/

section RationalResidues

variable {K : Type*} [Field K]

/-- Algebraic simple-pole residue $P(a_k) / \prod_{j \neq k} (a_k - a_j)$ at the node $a_k$. -/
def ratSimpleResidue (P : Polynomial K) {q : ℕ} (a : Fin q → K) (k : Fin q) : K :=
  P.eval (a k) / ∏ j : Fin q with j ≠ k, (a k - a j)

theorem ratSimpleResidue_def (P : Polynomial K) {q : ℕ} (a : Fin q → K) (k : Fin q) :
    ratSimpleResidue P a k = P.eval (a k) / ∏ j : Fin q with j ≠ k, (a k - a j) := rfl

@[simp]
theorem ratSimpleResidue_zero {q : ℕ} (a : Fin q → K) (k : Fin q) :
    ratSimpleResidue (0 : Polynomial K) a k = 0 := by simp [ratSimpleResidue]

/-- Derivative of $\prod_j (z - a_j)$ at $a_k$ equals $\prod_{j \neq k} (a_k - a_j)$. -/
theorem eval_derivative_prod_X_sub_C {q : ℕ} (a : Fin q → K) (k : Fin q) :
    (∏ j : Fin q, (Polynomial.X - Polynomial.C (a j))).derivative.eval (a k) =
      ∏ j : Fin q with j ≠ k, (a k - a j) := by
  rw [Polynomial.derivative_prod_finset, Polynomial.eval_finsetSum, Finset.sum_eq_single k]
  · simp [filter_ne_eq_erase, Polynomial.eval_prod]
  · intro m _ hmk; simp only [Polynomial.derivative_X_sub_C, mul_one, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hmk.symm, Finset.mem_univ k⟩) (by simp)
  · intro hk; exact (hk (Finset.mem_univ k)).elim

/-- Expression of `ratSimpleResidue` as $P(a_k) / Q'(a_k)$ for $Q(z) = \prod_j (z - a_j)$. -/
theorem ratSimpleResidue_eq_eval_div_derivative (P : Polynomial K) {q : ℕ} (a : Fin q → K)
    (k : Fin q) : ratSimpleResidue P a k =
      P.eval (a k) / (∏ j : Fin q, (Polynomial.X - Polynomial.C (a j))).derivative.eval (a k) := by
  rw [ratSimpleResidue, eval_derivative_prod_X_sub_C]

/-- Monomial divided-difference vanishing: for injective $a$ and $d + 1 < q$,
$\sum_k a_k^d / \prod_{j \neq k} (a_k - a_j) = 0$. -/
theorem sum_pow_div_prod_sub_eq_zero {q : ℕ} {a : Fin q → K} (ha : Function.Injective a)
    {d : ℕ} (hd : d + 1 < q) : ∑ k : Fin q, a k ^ d / ∏ j : Fin q with j ≠ k, (a k - a j) = 0 := by
  have h := sum_pow_mul_elemSymmOmit_eq_ite ha (show d < q by omega) 0
  simp only [show d + 0 + 1 ≠ q by omega, ↓reduceIte] at h; rw [← h]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [pow_zero, show elemSymmOmit a k 0 = 1 by simp [elemSymmOmit], mul_one, mul_one,
      div_eq_mul_inv]

/-- Vanishing of the sum of simple-pole residues for injective $a$ when
$P \neq 0 \implies \mathrm{natDegree}\,P + 1 < q$. -/
theorem sum_ratSimpleResidue_eq_zero {P : Polynomial K} {q : ℕ} {a : Fin q → K}
    (ha : Function.Injective a) (hdeg : P ≠ 0 → P.natDegree + 1 < q) :
    ∑ k : Fin q, ratSimpleResidue P a k = 0 := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · have hlt : P.natDegree + 1 < q := hdeg hP
    have hsum : ∑ k : Fin q, ratSimpleResidue P a k =
        ∑ d ∈ Finset.range (P.natDegree + 1),
          P.coeff d * ∑ k : Fin q, a k ^ d / ∏ j : Fin q with j ≠ k, (a k - a j) := by
      simp_rw [ratSimpleResidue, Polynomial.eval_eq_sum_range, div_eq_mul_inv, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum]
    exact Finset.sum_eq_zero fun d hd ↦ by
      rw [sum_pow_div_prod_sub_eq_zero ha (by have := Finset.mem_range.mp hd; omega), mul_zero]

/-- Expanded quotient form $\sum_k P(a_k) / \prod_{j \neq k} (a_k - a_j) = 0$ when $a$ is injective
and $P \neq 0 \implies \mathrm{natDegree}\,P + 1 < q$. -/
theorem sum_eval_div_prod_sub_eq_zero {P : Polynomial K} {q : ℕ} {a : Fin q → K}
    (ha : Function.Injective a) (hdeg : P ≠ 0 → P.natDegree + 1 < q) :
    ∑ k : Fin q, P.eval (a k) / ∏ j : Fin q with j ≠ k, (a k - a j) = 0 :=
  sum_ratSimpleResidue_eq_zero ha hdeg

/-- `WithBot`-degree version of simple-pole residue vanishing when $\deg P + 1 < q$. -/
theorem sum_ratSimpleResidue_eq_zero_of_degree {P : Polynomial K} {q : ℕ} {a : Fin q → K}
    (ha : Function.Injective a) (hdeg : P.degree + 1 < (q : WithBot ℕ)) :
    ∑ k : Fin q, ratSimpleResidue P a k = 0 := by
  refine sum_ratSimpleResidue_eq_zero ha fun hP ↦ ?_
  rw [Polynomial.degree_eq_natDegree hP] at hdeg; exact_mod_cast hdeg

/-- Simple-pole residue vanishing for $Q(z) = c \prod_k (z - a_k)$ ($c \neq 0$) with injective $a$
and $\deg P + 1 < \deg Q$: $\sum_k P(a_k) / Q'(a_k) = 0$. -/
theorem sum_eval_div_derivative_eq_zero {P Q : Polynomial K} {q : ℕ} {a : Fin q → K} {c : K}
    (hc : c ≠ 0) (hQ : Q = Polynomial.C c * ∏ j : Fin q, (Polynomial.X - Polynomial.C (a j)))
    (ha : Function.Injective a) (hdeg : P.degree + 1 < Q.degree) :
    ∑ k : Fin q, P.eval (a k) / Q.derivative.eval (a k) = 0 := by
  have hQdeg : Q.degree = (q : WithBot ℕ) := by
    rw [hQ, Polynomial.degree_mul, Polynomial.degree_C hc, zero_add, Polynomial.degree_prod]
    simp [Polynomial.degree_X_sub_C]
  rw [hQdeg] at hdeg
  have hfactor : (∑ k : Fin q, P.eval (a k) / Q.derivative.eval (a k)) =
      c⁻¹ * ∑ k : Fin q, ratSimpleResidue P a k := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hQ, Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C,
      eval_derivative_prod_X_sub_C, ratSimpleResidue, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  rw [hfactor, sum_ratSimpleResidue_eq_zero_of_degree ha hdeg, mul_zero]

/-- Partial-fraction decomposition of $P(z) / \prod_k (z - a_k)$ into simple-pole terms
when $P = 0 \lor \mathrm{natDegree}\,P < q$, $a$ is injective, and $\forall k, z \neq a_k$. -/
theorem eval_div_prod_sub_eq_sum_ratSimpleResidue {P : Polynomial K} {q : ℕ} {a : Fin q → K}
    {z : K} (hdeg : P = 0 ∨ P.natDegree < q) (ha : Function.Injective a) (hz : ∀ k, z ≠ a k) :
    P.eval z / ∏ k : Fin q, (z - a k) = ∑ k : Fin q, ratSimpleResidue P a k / (z - a k) := by
  have hdeg_lt : P.degree < ((Finset.univ : Finset (Fin q)).card : WithBot ℕ) := by
    rw [Finset.card_fin]; rcases hdeg with rfl | hlt
    · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe q
    · exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)
  have hinterp := congr_arg (Polynomial.eval z)
    (Lagrange.eq_interpolate (s := Finset.univ) ha.injOn hdeg_lt (f := P))
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at hinterp
  rw [hinterp, div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← div_eq_mul_inv, Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis,
    Polynomial.eval_prod]
  let s := (Finset.univ : Finset (Fin q)).erase k
  have hbasis_eval : (∏ j ∈ s, (Lagrange.basisDivisor (a k) (a j)).eval z) =
      (∏ j ∈ s, (z - a j)) / ∏ j : Fin q with j ≠ k, (a k - a j) := by
    rw [filter_ne_eq_erase, div_eq_mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by simp [Lagrange.basisDivisor, mul_comm]
  have hdenom_split : (∏ j : Fin q, (z - a j)) = (z - a k) * ∏ j ∈ s, (z - a j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ z - a j) (Finset.mem_univ k)).symm
  have herase_ne : (∏ j ∈ s, (z - a j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hz j)
  rw [hbasis_eval, hdenom_split, ratSimpleResidue]
  set E : K := ∏ j ∈ s, (z - a j)
  set D : K := ∏ j : Fin q with j ≠ k, (a k - a j)
  calc
    P.eval (a k) * (E / D) / ((z - a k) * E) = (P.eval (a k) / D) * (E * E⁻¹) / (z - a k) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    _ = (P.eval (a k) / D) / (z - a k) := by rw [mul_inv_cancel₀ herase_ne, mul_one]

end RationalResidues

section ComplexAnalyticResidues

private lemma tendsto_prod_finset {ι α : Type*} {l : Filter α} (s : Finset ι) (f : ι → α → ℂ)
    (g : ι → ℂ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun z ↦ ∏ i ∈ s, f i z) l (𝓝 (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι) (f : ι → α → ℂ)
    (g : ι → ℂ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (g i))) :
    Filter.Tendsto (fun z ↦ ∑ i ∈ s, f i z) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Complex-analytic simple-pole limit characterization of `ratSimpleResidue` as $z \to a_k$
within $\mathbb{C} \setminus \{a_k\}$. -/
theorem tendsto_mul_sub_eval_div_prod_ratSimpleResidue (P : Polynomial ℂ) {q : ℕ}
    {a : Fin q → ℂ} (ha : Function.Injective a) (k : Fin q) :
    Filter.Tendsto (fun z : ℂ ↦ (z - a k) * (P.eval z / ∏ j : Fin q, (z - a j)))
      (nhdsWithin (a k) {a k}ᶜ) (𝓝 (ratSimpleResidue P a k)) := by
  let s := (Finset.univ : Finset (Fin q)).erase k
  let g : ℂ → ℂ := fun z ↦ P.eval z / ∏ j ∈ s, (z - a j)
  have hden_tendsto : Filter.Tendsto (fun z : ℂ ↦ ∏ j ∈ s, (z - a j)) (𝓝 (a k))
      (𝓝 (∏ j ∈ s, (a k - a j))) :=
    tendsto_prod_finset _ _ _ fun _ _ ↦ continuous_id.continuousAt.sub continuous_const.continuousAt
  have hden_ne : (∏ j ∈ s, (a k - a j)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    sub_ne_zero.mpr fun h ↦ (Finset.mem_erase.mp hj).1 (ha h).symm
  have hg_val : g (a k) = ratSimpleResidue P a k := by
    simp [g, s, ratSimpleResidue, filter_ne_eq_erase]
  have htendsto_g : Filter.Tendsto g (nhdsWithin (a k) {a k}ᶜ) (𝓝 (ratSimpleResidue P a k)) :=
    hg_val ▸ (P.continuous.continuousAt.tendsto.div hden_tendsto hden_ne).mono_left
      nhdsWithin_le_nhds
  refine htendsto_g.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hsplit : (∏ j : Fin q, (z - a j)) = (z - a k) * ∏ j ∈ s, (z - a j) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ z - a j) (Finset.mem_univ k)).symm
  dsimp [g]; rw [hsplit, ← mul_div_mul_left (P.eval z) _ (sub_ne_zero.mpr hz), mul_div_assoc]

private lemma tendsto_mul_pow_div_prod_cobounded_zero {q : ℕ} (a : Fin q → ℂ) {d : ℕ}
    (hd : d + 1 < q) : Filter.Tendsto (fun z : ℂ ↦ z * (z ^ d / ∏ k : Fin q, (z - a k)))
      (Bornology.cobounded ℂ) (𝓝 0) := by
  have hinv : Filter.Tendsto (fun z : ℂ ↦ z⁻¹) (Bornology.cobounded ℂ) (𝓝 (0 : ℂ)) :=
    Filter.tendsto_inv₀_cobounded
  have hpow : Filter.Tendsto (fun z : ℂ ↦ (z⁻¹) ^ (q - 1 - d)) (Bornology.cobounded ℂ) (𝓝 0) := by
    simpa [zero_pow (show q - 1 - d ≠ 0 by omega)] using hinv.pow (q - 1 - d)
  have hden : Filter.Tendsto (fun z : ℂ ↦ ∏ k : Fin q, (1 - a k * z⁻¹))
      (Bornology.cobounded ℂ) (𝓝 (1 : ℂ)) := by
    simpa using tendsto_prod_finset Finset.univ (fun k z ↦ 1 - a k * z⁻¹) (fun _ ↦ 1) fun k _ ↦ by
      simpa using tendsto_const_nhds.sub (hinv.const_mul (a k))
  have hquot := hpow.div hden one_ne_zero; rw [zero_div] at hquot; refine hquot.congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually
    (Filter.eventually_gt_atTop 0)] with z hz_norm
  have hz : z ≠ 0 := norm_pos_iff.mp hz_norm
  have hprod : (∏ k : Fin q, (z - a k)) = z ^ q * ∏ k : Fin q, (1 - a k * z⁻¹) := by
    simp_rw [fun k ↦ show z - a k = z * (1 - a k * z⁻¹) by field_simp [hz],
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  rw [hprod, show z ^ q = z ^ (d + 1) * z ^ (q - 1 - d) by rw [← pow_add]; congr 1; omega]
  set Pz : ℂ := ∏ k : Fin q, (1 - a k * z⁻¹)
  calc
    (z⁻¹) ^ (q - 1 - d) / Pz
        = (z ^ (d + 1) * (z ^ (d + 1))⁻¹) * ((z ^ (q - 1 - d))⁻¹ * Pz⁻¹) := by
          rw [mul_inv_cancel₀ (pow_ne_zero _ hz), one_mul, inv_pow, div_eq_mul_inv]
    _ = z * (z ^ d * ((z ^ (d + 1))⁻¹ * (z ^ (q - 1 - d))⁻¹ * Pz⁻¹)) := by rw [pow_succ']; ring
    _ = z * (z ^ d / (z ^ (d + 1) * z ^ (q - 1 - d) * Pz)) := by
          rw [div_eq_mul_inv, mul_inv, mul_inv]

/-- Large-$|z|$ decay of $z P(z) / \prod_{k=0}^{q-1} (z - a_k)$ along `Bornology.cobounded ℂ` when
$\deg P + 1 < q$, formalizing $R \max_{|z|=R} |F(z)| \to 0$ as $R \to \infty$. -/
theorem tendsto_mul_eval_div_prod_cobounded_zero (P : Polynomial ℂ) {q : ℕ} (a : Fin q → ℂ)
    (hdeg : P ≠ 0 → P.natDegree + 1 < q) :
    Filter.Tendsto (fun z : ℂ ↦ z * (P.eval z / ∏ k : Fin q, (z - a k)))
      (Bornology.cobounded ℂ) (𝓝 0) := by
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  · have hlt : P.natDegree + 1 < q := hdeg hP
    have hsum : (fun z : ℂ ↦ z * (P.eval z / ∏ k : Fin q, (z - a k))) =
        fun z : ℂ ↦ ∑ d ∈ Finset.range (P.natDegree + 1),
          P.coeff d * (z * (z ^ d / ∏ k : Fin q, (z - a k))) := by
      ext z; rw [Polynomial.eval_eq_sum_range, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv]; ring
    rw [hsum]
    simpa using tendsto_sum_finset (Finset.range (P.natDegree + 1))
      (fun d z ↦ P.coeff d * (z * (z ^ d / ∏ k : Fin q, (z - a k)))) (fun _ ↦ 0) fun d hd ↦ by
        have hd_lt : d + 1 < q := by have := Finset.mem_range.mp hd; omega
        simpa using (tendsto_mul_pow_div_prod_cobounded_zero a hd_lt).const_mul (P.coeff d)

/-- Non-degenerate three-variable complex benchmark witness on $a = (1, 2, 4) \in \mathbb{C}^3$. -/
theorem complex_three_node_tools_witness :
    let a : Fin 3 → ℂ := ![1, 2, 4]
    let t : ℂ := (8 : ℂ)⁻¹
    let P : Polynomial ℂ := Polynomial.X + Polynomial.C 3
    Function.Injective a ∧
      HasSum (fun r ↦ compSymm a r * t ^ r) (∏ i : Fin 3, (1 - a i * t)⁻¹) ∧
      Matrix.vandermonde a * vandermondeInv a = 1 ∧
      ∑ k : Fin 3, ratSimpleResidue P a k = 0 := by
  intro a t P
  have ha : Function.Injective a := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [a] at hij ⊢
  have ht : ∀ i : Fin 3, ‖a i * t‖ < 1 := fun i ↦ by fin_cases i <;> norm_num [a, t]
  have hdeg : P ≠ 0 → P.natDegree + 1 < 3 := fun _ ↦ by
    have hd : P.natDegree ≤ 1 := by dsimp [P]; compute_degree!
    omega
  exact ⟨ha, hasSum_compSymm_mul_pow a t ht, vandermonde_mul_vandermondeInv ha,
    sum_ratSimpleResidue_eq_zero ha hdeg⟩

end ComplexAnalyticResidues

end Papers.arxiv_2509_11797
