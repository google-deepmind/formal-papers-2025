module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijie Gu, "A Generalization of Diophantine
   Tuples", arXiv:2508.18550 (v5), https://arxiv.org/abs/2508.18550. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.Variety.AffineZariski
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.KrullDimension

import PaperLib.AlgebraicGeometry.Variety.PolynomialImageDim
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import TauCeti.RingTheory.Polynomial.GaussLemma

/-!
# Affine Variety Dimension Bounds and Parametric Square-Polynomial Loci

This module formalizes the affine variety dimension bound over algebraically closed fields and the
dimension and finite-field point-counting bounds for parametric families of univariate polynomials
specializing to squares in `Zijie Gu, "A Generalisation of Diophantine Tuples", arXiv:2508.18550v5`.

Given an algebraically closed field `K` and a univariate polynomial
`g : (MvPolynomial (Fin t) K)[X]` whose coefficients depend polynomially on `t` parameters
`l : Fin t → K`, `squareParamLocus g` denotes the set of parameter tuples `l` for which
the specialized polynomial `g.map (MvPolynomial.eval l) ∈ K[X]` is a square in `K[X]`. Whenever
`(squareParamLocus g)ᶜ` is nonempty, resultant and odd-degree coefficient elimination produces a
nonzero polynomial `P : MvPolynomial (Fin t) K` of controlled total degree vanishing on
`squareParamLocus g`. Combining this elimination polynomial with the affine Zariski Krull dimension
bound and the Schwartz–Zippel lemma yields both the strict Zariski dimension bound
`dim(zariskiClosure (squareParamLocus g)) < t` and the explicit `O(q ^ (t - 1))` cardinality bound
for `F`-rational parameter tuples over any finite subfield `F`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2508_18550`:

* `topologicalKrullDim_affineZariski_subspace_le`,
  `topologicalKrullDim_affineZariski_subspace_lt_of_isClosed_of_ssubset_univ`:
  any subset `V ⊆ Fin n → K` over an algebraically closed field `K` has Zariski subspace Krull
  dimension at most `n`, and strictly less than `n` when `V` is Zariski closed and `V ⊂ Set.univ`.
* `squareParamLocus`, `squareParamLocus_def`, `mem_squareParamLocus_iff`:
  the locus of parameter tuples `l : Fin t → K` at which `g.map (MvPolynomial.eval l)` is a square
  in `K[X]`.
* `exists_mvPolynomial_ne_zero_eval_eq_zero_of_mem_squareParamLocus`: explicit nonzero
  elimination polynomial `P : MvPolynomial (Fin t) K` of total degree at most `(4 * E + 1) * B`
  vanishing on `squareParamLocus g` whenever `(squareParamLocus g)ᶜ` is nonempty.
* `topologicalKrullDim_zariskiClosure_squareParamLocus_lt`: when
  `(squareParamLocus g)ᶜ` is nonempty, `MvPolynomial.zariskiClosure K (squareParamLocus g)` is a
  proper subset of `Fin t → K` of Zariski Krull dimension strictly less than `t`.
* `card_filter_squareParamLocus_le`, `exists_const_card_filter_squareParamLocus_le`:
  explicit `(4 * E + 1) * B * q ^ (t - 1)` and uniform `O(q ^ (t - 1))` cardinality bounds on
  `F`-rational parameter tuples specializing `g` to a square over `K`.
* `infinite_squareParamLocus_counterexample`: counterexample over
  `AlgebraicClosure (ZMod 5)` showing that the un-intersected locus `squareParamLocus g ⊆ K ^ 2`
  can be infinite even when its complement is nonempty.

## Source correspondence

Source file: `A_Generalization_of_Diophantine_Tuples.tex`
(`arXiv:2508.18550v5`, staged revision dated 2025-12-02):

* Theorem 4.5 (lines 292–295): `topologicalKrullDim_affineZariski_subspace_le`,
  `topologicalKrullDim_affineZariski_subspace_lt_of_isClosed_of_ssubset_univ`.
* Corollary 4.6 (lines 297–327): `squareParamLocus`,
  `exists_mvPolynomial_ne_zero_eval_eq_zero_of_mem_squareParamLocus`,
  `topologicalKrullDim_zariskiClosure_squareParamLocus_lt`,
  `card_filter_squareParamLocus_le`,
  `exists_const_card_filter_squareParamLocus_le`,
  `infinite_squareParamLocus_counterexample`.

## Formalization notes

* Statement discrepancy in Corollary 4.6: the source defines
  `A = {(l_1, ..., l_t) ∈ K ^ t | g(l_1, ..., l_t; x) is a square polynomial over K}` over the
  algebraically closed field `K = \overline{\mathbb{F}_q}` (writing `\overline{A} ≠ ∅` for
  nonemptiness of the complement `K ^ t \ A`) and states `\mathrm{Card}(A) = O(q ^ (t - 1))`. Over
  the infinite field `K`, `A` itself can be infinite even when `Aᶜ` is nonempty, as witnessed on
  `t = 2`, `K = AlgebraicClosure (ZMod 5)`, and `g(l_0, l_1; X) = (l_0 X + 1)(l_1 X + 1)` by
  `infinite_squareParamLocus_counterexample` (diagonal tuples `(c, c)` lie in `A` for
  every `c ∈ K`). In its downstream application in the source proof of
  Lemma 4.4, the parameters `(a_2, ..., a_m)` range over `\mathbb{F}_q ^ t`
  rather than `K ^ t`. We formalize both the geometric dimension bound `dim(zariskiClosure A) < t`
  on `K ^ t` (`topologicalKrullDim_zariskiClosure_squareParamLocus_lt`) and the
  repaired finite-field cardinality bounds on `A ∩ F ^ t`
  (`card_filter_squareParamLocus_le` and `exists_const_card_filter_squareParamLocus_le`).
-/

public section

namespace Papers.arxiv_2508_18550

open Order Set TopologicalSpace Topology Polynomial

/-! ### Affine variety dimension bounds over algebraically closed fields -/

section VarietyDimBounds

/-- Over an algebraically closed field `K`, any subset `V ⊆ Fin n → K` equipped with the subspace
topology induced by `AlgebraicGeometry.affineZariskiTopology K (Fin n)` has topological Krull
dimension at most `n`. -/
theorem topologicalKrullDim_affineZariski_subspace_le {K : Type*} [Field K] [IsAlgClosed K]
    {n : ℕ} (V : Set (Fin n → K)) :
    @topologicalKrullDim V
      (TopologicalSpace.induced Subtype.val
        (AlgebraicGeometry.affineZariskiTopology K (Fin n))) ≤
      (n : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  calc
    topologicalKrullDim V ≤ topologicalKrullDim (Fin n → K) :=
      topologicalKrullDim_subspace_le (Fin n → K) V
    _ = (Nat.card (Fin n) : WithBot ℕ∞) := AlgebraicGeometry.topologicalKrullDim_affineZariski_eq
    _ = (n : WithBot ℕ∞) := by simp

/-- Over an algebraically closed field `K`, any proper Zariski-closed subset `V ⊂ Set.univ` of
`Fin n → K` has topological Krull dimension strictly less than `n`. -/
theorem topologicalKrullDim_affineZariski_subspace_lt_of_isClosed_of_ssubset_univ
    {K : Type*} [Field K] [IsAlgClosed K] {n : ℕ} {V : Set (Fin n → K)}
    (hV : @IsClosed (Fin n → K) (AlgebraicGeometry.affineZariskiTopology K (Fin n)) V)
    (hss : V ⊂ Set.univ) :
    @topologicalKrullDim V
      (TopologicalSpace.induced Subtype.val
        (AlgebraicGeometry.affineZariskiTopology K (Fin n))) <
      (n : WithBot ℕ∞) := by
  let _ : TopologicalSpace (Fin n → K) := AlgebraicGeometry.affineZariskiTopology K (Fin n)
  change Order.krullDim (IrreducibleCloseds V) < (n : WithBot ℕ∞)
  by_cases hempty : IsEmpty (IrreducibleCloseds V)
  · rw [Order.krullDim_eq_bot]
    exact WithBot.bot_lt_coe (n : ℕ∞)
  · rw [not_isEmpty_iff] at hempty
    let topX : IrreducibleCloseds (Fin n → K) :=
      ⟨Set.univ, AlgebraicGeometry.isIrreducible_affineZariski_univ, isClosed_univ⟩
    let φ : IrreducibleCloseds V → IrreducibleCloseds (Fin n → K) :=
      IrreducibleCloseds.map Subtype.val continuous_subtype_val
    have hφ : StrictMono φ :=
      IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal
    have hlt_top (Z : IrreducibleCloseds V) : φ Z < topX := by
      change closure (Subtype.val '' (Z : Set V)) < (Set.univ : Set (Fin n → K))
      refine lt_of_le_of_lt ?_ hss
      exact closure_minimal (Subtype.coe_image_subset V Z) hV
    have hlen_lt (p : LTSeries (IrreducibleCloseds V)) : p.length + 1 ≤ n := by
      let q : LTSeries (IrreducibleCloseds (Fin n → K)) :=
        (p.map φ hφ).snoc topX (by simpa using hlt_top p.last)
      have hq : (q.length : WithBot ℕ∞) ≤ topologicalKrullDim (Fin n → K) :=
        q.length_le_krullDim
      rw [AlgebraicGeometry.topologicalKrullDim_affineZariski_eq, Nat.card_fin] at hq
      have hq' : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤ ((n : ℕ) : WithBot ℕ∞) := by
        simpa [q] using hq
      exact_mod_cast hq'
    obtain ⟨Z₀⟩ := hempty
    have hn_pos : 1 ≤ n := by
      simpa using hlen_lt (RelSeries.singleton _ Z₀)
    have hle_pred : Order.krullDim (IrreducibleCloseds V) ≤ ((n - 1 : ℕ) : WithBot ℕ∞) := by
      rw [Order.krullDim]
      refine iSup_le fun p ↦ ?_
      have hp : p.length ≤ n - 1 := by
        have := hlen_lt p
        omega
      exact_mod_cast hp
    refine lt_of_le_of_lt hle_pred ?_
    exact_mod_cast Nat.sub_lt hn_pos Nat.one_pos

end VarietyDimBounds

/-! ### Parametric square-polynomial locus and elimination polynomial -/

section Defs

/-- For a univariate polynomial `g : (MvPolynomial (Fin t) K)[X]` over a field `K`,
`squareParamLocus g` is the set of parameter tuples `l : Fin t → K` for which the specialized
polynomial `g.map (MvPolynomial.eval l) ∈ K[X]` is a square in `K[X]`. -/
def squareParamLocus {K : Type*} [Field K] {t : ℕ}
    (g : (MvPolynomial (Fin t) K)[X]) : Set (Fin t → K) :=
  {l : Fin t → K | IsSquare (g.map (MvPolynomial.eval l))}

/-- Definitional equality for `squareParamLocus`. -/
theorem squareParamLocus_def {K : Type*} [Field K] {t : ℕ}
    (g : (MvPolynomial (Fin t) K)[X]) :
    squareParamLocus g = {l : Fin t → K | IsSquare (g.map (MvPolynomial.eval l))} := by
  rfl

/-- Membership characterization for `squareParamLocus`. -/
@[simp, grind =]
theorem mem_squareParamLocus_iff {K : Type*} [Field K] {t : ℕ}
    {g : (MvPolynomial (Fin t) K)[X]} {l : Fin t → K} :
    l ∈ squareParamLocus g ↔ IsSquare (g.map (MvPolynomial.eval l)) := by
  rfl

end Defs

/-! #### Coefficient total-degree bounds for divisors and resultants -/

section DegreeHelpers

private noncomputable def maxCoeffTotalDegree {σ K : Type*} [CommSemiring K]
    (F : (MvPolynomial σ K)[X]) : ℕ :=
  F.support.sup fun i ↦ (F.coeff i).totalDegree

private lemma totalDegree_finset_sum_le {σ K ι : Type*} [CommSemiring K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private lemma coeff_totalDegree_le_maxCoeffTotalDegree {σ K : Type*} [CommSemiring K]
    (F : (MvPolynomial σ K)[X]) (i : ℕ) :
    (F.coeff i).totalDegree ≤ maxCoeffTotalDegree F := by
  by_cases hi : i ∈ F.support
  · exact Finset.le_sup (f := fun j ↦ (F.coeff j).totalDegree) hi
  · rw [notMem_support_iff.mp hi, MvPolynomial.totalDegree_zero]
    exact Nat.zero_le _

private lemma maxCoeffTotalDegree_le_iff {σ K : Type*} [CommSemiring K]
    {F : (MvPolynomial σ K)[X]} {B : ℕ} :
    maxCoeffTotalDegree F ≤ B ↔ ∀ i, (F.coeff i).totalDegree ≤ B := by
  refine ⟨fun h i ↦ (coeff_totalDegree_le_maxCoeffTotalDegree F i).trans h, fun h ↦ ?_⟩
  exact Finset.sup_le fun i _ ↦ h i

private lemma add_maxCoeffTotalDegree_le_mul {σ K : Type*} [Field K]
    {F₁ F₂ : (MvPolynomial σ K)[X]} (hF₁ : F₁ ≠ 0) (hF₂ : F₂ ≠ 0) :
    maxCoeffTotalDegree F₁ + maxCoeffTotalDegree F₂ ≤ maxCoeffTotalDegree (F₁ * F₂) := by
  classical
  let d₁ := maxCoeffTotalDegree F₁
  let d₂ := maxCoeffTotalDegree F₂
  rcases Nat.eq_zero_or_pos (d₁ + d₂) with hzero | hpos
  · rw [hzero]
    exact Nat.zero_le _
  obtain ⟨m₁, hm₁_mem, hm₁_eq⟩ :=
    Finset.exists_mem_eq_sup F₁.support (support_nonempty.mpr hF₁)
      (fun i ↦ (F₁.coeff i).totalDegree)
  obtain ⟨m₂, hm₂_mem, hm₂_eq⟩ :=
    Finset.exists_mem_eq_sup F₂.support (support_nonempty.mpr hF₂)
      (fun i ↦ (F₂.coeff i).totalDegree)
  let S₁ := F₁.support.filter fun i ↦ (F₁.coeff i).totalDegree = d₁
  let S₂ := F₂.support.filter fun i ↦ (F₂.coeff i).totalDegree = d₂
  have hS₁_ne : S₁.Nonempty := ⟨m₁, Finset.mem_filter.mpr ⟨hm₁_mem, hm₁_eq.symm⟩⟩
  have hS₂_ne : S₂.Nonempty := ⟨m₂, Finset.mem_filter.mpr ⟨hm₂_mem, hm₂_eq.symm⟩⟩
  let i₁ := S₁.min' hS₁_ne
  let i₂ := S₂.min' hS₂_ne
  have hi₁_mem : i₁ ∈ S₁ := Finset.min'_mem S₁ hS₁_ne
  have hi₂_mem : i₂ ∈ S₂ := Finset.min'_mem S₂ hS₂_ne
  have hi₁_supp : i₁ ∈ F₁.support := (Finset.mem_filter.mp hi₁_mem).1
  have hi₁_deg : (F₁.coeff i₁).totalDegree = d₁ := (Finset.mem_filter.mp hi₁_mem).2
  have hi₂_supp : i₂ ∈ F₂.support := (Finset.mem_filter.mp hi₂_mem).1
  have hi₂_deg : (F₂.coeff i₂).totalDegree = d₂ := (Finset.mem_filter.mp hi₂_mem).2
  let mainTerm := F₁.coeff i₁ * F₂.coeff i₂
  let restTerm := ∑ pq ∈ (Finset.antidiagonal (i₁ + i₂)).erase (i₁, i₂),
    F₁.coeff pq.1 * F₂.coeff pq.2
  have hmain_deg : mainTerm.totalDegree = d₁ + d₂ := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (mem_support_iff.mp hi₁_supp)
      (mem_support_iff.mp hi₂_supp), hi₁_deg, hi₂_deg]
  have hrest_lt : restTerm.totalDegree < d₁ + d₂ := by
    refine lt_of_le_of_lt (totalDegree_finset_sum_le _ _) ?_
    rw [Finset.sup_lt_iff hpos]
    intro pq hpq
    obtain ⟨hpq_ne, hpq_anti⟩ := Finset.mem_erase.mp hpq
    have hpq_sum : pq.1 + pq.2 = i₁ + i₂ := Finset.mem_antidiagonal.mp hpq_anti
    by_cases h10 : F₁.coeff pq.1 = 0
    · simpa [h10] using hpos
    by_cases h20 : F₂.coeff pq.2 = 0
    · simpa [h20] using hpos
    have hlt_or : pq.1 < i₁ ∨ pq.2 < i₂ := by
      have hne_pair : pq.1 ≠ i₁ ∨ pq.2 ≠ i₂ := by
        by_contra hall
        push Not at hall
        exact hpq_ne (Prod.ext hall.1 hall.2)
      omega
    rcases hlt_or with hlt1 | hlt2
    · have hdeg1_lt : (F₁.coeff pq.1).totalDegree < d₁ := by
        have hle := coeff_totalDegree_le_maxCoeffTotalDegree F₁ pq.1
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hmem : pq.1 ∈ S₁ := Finset.mem_filter.mpr ⟨mem_support_iff.mpr h10, heq⟩
        exact (not_le_of_gt hlt1) (Finset.min'_le S₁ pq.1 hmem)
      exact lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _)
        (Nat.add_lt_add_of_lt_of_le hdeg1_lt (coeff_totalDegree_le_maxCoeffTotalDegree F₂ pq.2))
    · have hdeg2_lt : (F₂.coeff pq.2).totalDegree < d₂ := by
        have hle := coeff_totalDegree_le_maxCoeffTotalDegree F₂ pq.2
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hmem : pq.2 ∈ S₂ := Finset.mem_filter.mpr ⟨mem_support_iff.mpr h20, heq⟩
        exact (not_le_of_gt hlt2) (Finset.min'_le S₂ pq.2 hmem)
      exact lt_of_le_of_lt (MvPolynomial.totalDegree_mul _ _)
        (Nat.add_lt_add_of_le_of_lt (coeff_totalDegree_le_maxCoeffTotalDegree F₁ pq.1) hdeg2_lt)
  have hcoeff_split : (F₁ * F₂).coeff (i₁ + i₂) = mainTerm + restTerm := by
    have hmem_anti : (i₁, i₂) ∈ Finset.antidiagonal (i₁ + i₂) := Finset.mem_antidiagonal.mpr rfl
    rw [coeff_mul, ← Finset.add_sum_erase _ _ hmem_anti]
  have hsum_ge : d₁ + d₂ ≤ (mainTerm + restTerm).totalDegree := by
    have hsub : mainTerm = (mainTerm + restTerm) + (-restTerm) := by ring
    have hineq : mainTerm.totalDegree ≤
        max (mainTerm + restTerm).totalDegree restTerm.totalDegree := by
      conv_lhs => rw [hsub]
      simpa [MvPolynomial.totalDegree_neg] using
        MvPolynomial.totalDegree_add (mainTerm + restTerm) (-restTerm)
    rw [hmain_deg] at hineq
    omega
  exact hsum_ge.trans (hcoeff_split ▸ coeff_totalDegree_le_maxCoeffTotalDegree (F₁ * F₂) (i₁ + i₂))

private lemma coeff_totalDegree_le_of_dvd {σ K : Type*} [Field K]
    {D g : (MvPolynomial σ K)[X]} {B : ℕ} (hdvd : D ∣ g) (hg0 : g ≠ 0)
    (hgB : ∀ i, (g.coeff i).totalDegree ≤ B) :
    ∀ i, (D.coeff i).totalDegree ≤ B := by
  obtain ⟨C_div, rfl⟩ := hdvd
  have hD0 : D ≠ 0 := left_ne_zero_of_mul hg0
  have hC0 : C_div ≠ 0 := right_ne_zero_of_mul hg0
  rw [← maxCoeffTotalDegree_le_iff] at hgB ⊢
  exact (Nat.le_add_right _ _).trans ((add_maxCoeffTotalDegree_le_mul hD0 hC0).trans hgB)

private lemma totalDegree_finset_prod_le {σ K ι : Type*} [CommRing K]
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private lemma totalDegree_det_le {σ K : Type*} [CommRing K] {N B : ℕ}
    (M : Matrix (Fin N) (Fin N) (MvPolynomial σ K))
    (hM : ∀ i j, (M i j).totalDegree ≤ B) :
    M.det.totalDegree ≤ N * B := by
  rw [Matrix.det_apply]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun π _ ↦ ?_)
  have hsign : (Equiv.Perm.sign π • ∏ i : Fin N, M (π i) i).totalDegree =
      (∏ i : Fin N, M (π i) i).totalDegree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hs | hs <;> simp [hs]
  rw [hsign]
  refine (totalDegree_finset_prod_le Finset.univ _).trans ?_
  calc
    ∑ i : Fin N, (M (π i) i).totalDegree ≤ ∑ _i : Fin N, B :=
      Finset.sum_le_sum fun i _ ↦ hM (π i) i
    _ = N * B := by simp

private lemma totalDegree_resultant_le {σ K : Type*} [CommRing K]
    {f₁ f₂ : (MvPolynomial σ K)[X]} {m n B : ℕ}
    (hf₁ : ∀ i, (f₁.coeff i).totalDegree ≤ B)
    (hf₂ : ∀ i, (f₂.coeff i).totalDegree ≤ B) :
    (f₁.resultant f₂ m n).totalDegree ≤ (m + n) * B := by
  rw [Polynomial.resultant]
  refine totalDegree_det_le _ fun i j ↦ ?_
  dsimp only [Polynomial.sylvester, Matrix.of_apply]
  induction j using Fin.addCases with
  | left j₁ =>
    simp only [Fin.addCases_left]
    split_ifs
    · exact hf₂ _
    · simp
  | right j₂ =>
    simp only [Fin.addCases_right]
    split_ifs
    · exact hf₁ _
    · simp

private lemma coeff_derivative_totalDegree_le {σ K : Type*} [CommRing K]
    {F : (MvPolynomial σ K)[X]} {B : ℕ} (hF : ∀ i, (F.coeff i).totalDegree ≤ B) (i : ℕ) :
    ((derivative F).coeff i).totalDegree ≤ B := by
  have hcast : ((i : MvPolynomial σ K) + 1) = MvPolynomial.C ((i : K) + 1) := by simp
  rw [coeff_derivative, hcast]
  calc
    (F.coeff (i + 1) * MvPolynomial.C ((i : K) + 1)).totalDegree
      ≤ (F.coeff (i + 1)).totalDegree +
          (MvPolynomial.C ((i : K) + 1) : MvPolynomial σ K).totalDegree :=
      MvPolynomial.totalDegree_mul _ _
    _ ≤ B + 0 := Nat.add_le_add (hF (i + 1)) (MvPolynomial.totalDegree_C ((i : K) + 1)).le
    _ = B := Nat.add_zero B

end DegreeHelpers

/-! #### Characteristic `2` square criterion over algebraically closed fields -/

section CharTwo

private lemma isSquare_iff_coeff_odd_eq_zero {K : Type*} [Field K] [IsAlgClosed K] [CharP K 2]
    (f : K[X]) :
    IsSquare f ↔ ∀ k : ℕ, f.coeff (2 * k + 1) = 0 := by
  have htwo_poly : (2 : K[X]) = 0 := by
    have htwo_K : (2 : K) = 0 := by simpa using CharP.cast_eq_zero K 2
    rw [← C_ofNat, htwo_K, map_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, rfl⟩ k
    have hsq : ∀ p : K[X], (p * p).coeff (2 * k + 1) = 0 := by
      intro p
      refine Polynomial.induction_on' p (fun a b ha hb ↦ ?_) (fun n c ↦ ?_)
      · have hexp : (a + b) * (a + b) = a * a + b * b := by
          calc
            (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := by ring
            _ = a * a + b * b := by rw [htwo_poly, zero_mul, add_zero]
        rw [hexp, coeff_add, ha, hb, add_zero]
      · rw [monomial_mul_monomial, coeff_monomial, Finsupp.single_apply]
        split_ifs with heq
        · omega
        · rfl
    exact hsq h
  · intro hodd
    have hsum : f = ∑ i ∈ f.support, monomial i (f.coeff i) := f.as_sum_support
    rw [hsum]
    have hadd_sq : ∀ {a b : K[X]}, IsSquare a → IsSquare b → IsSquare (a + b) := by
      rintro a b ⟨x, rfl⟩ ⟨y, rfl⟩
      refine ⟨x + y, ?_⟩
      calc
        x * x + y * y = x * x + y * y + 2 * (x * y) := by rw [htwo_poly, zero_mul, add_zero]
        _ = (x + y) * (x + y) := by ring
    refine Finset.sum_induction _ IsSquare (fun _ _ ↦ hadd_sq) ⟨0, by simp⟩ fun i hi ↦ ?_
    rcases Nat.even_or_odd' i with ⟨m, rfl | rfl⟩
    · obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (f.coeff (2 * m))
      refine ⟨monomial m r, ?_⟩
      rw [monomial_mul_monomial, ← two_mul, hr]
    · exact absurd (hodd m) (mem_support_iff.mp hi)

end CharTwo

/-! #### Odd-multiplicity irreducible factor and inseparable reduction (`ringChar K ≠ 2`) -/

section OddMultiplicityFactor

private lemma exists_odd_irreducible_factor_of_isPrimitive {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {F : R[X]} (hprim : F.IsPrimitive)
    (hnot_sq : ¬ ∃ (c : R) (S : R[X]), F = C c * S ^ 2) :
    ∃ (Q H : R[X]) (m : ℕ),
      Irreducible Q ∧ Q.IsPrimitive ∧ 1 ≤ Q.natDegree ∧ Odd m ∧ F = Q ^ m * H ∧ ¬ (Q ∣ H) := by
  induction hn : F.natDegree using Nat.strong_induction_on generalizing F with
  | _ N ih =>
    have hF0 : F ≠ 0 := hprim.ne_zero
    have hN_pos : 1 ≤ N := by
      by_contra hle
      have hdeg0 : F.natDegree = 0 := by omega
      exact hnot_sq ⟨F.coeff 0, 1, by simpa using eq_C_of_natDegree_eq_zero hdeg0⟩
    have hF_not_unit : ¬ IsUnit F :=
      not_isUnit_of_natDegree_pos F (hn ▸ hN_pos)
    obtain ⟨Q, hQ_irr, hQF⟩ := WfDvdMonoid.exists_irreducible_factor hF_not_unit hF0
    have hQ_prim : Q.IsPrimitive := isPrimitive_of_dvd hprim hQF
    have hQ_deg_pos : 1 ≤ Q.natDegree := by
      by_contra hle
      have h0 : Q.natDegree = 0 := by omega
      have hQ_C : Q = C (Q.coeff 0) := eq_C_of_natDegree_eq_zero h0
      have hu : IsUnit (Q.coeff 0) :=
        isPrimitive_iff_isUnit_of_C_dvd.mp hQ_prim (Q.coeff 0) (hQ_C ▸ dvd_rfl)
      exact hQ_irr.not_isUnit (hQ_C ▸ isUnit_C.mpr hu)
    by_cases hQ2 : Q ^ 2 ∣ F
    · obtain ⟨F₁, hF₁_eq⟩ := hQ2
      have hF₁_prim : F₁.IsPrimitive := isPrimitive_of_dvd hprim ⟨Q ^ 2, by rw [hF₁_eq, mul_comm]⟩
      have hF₁_not_sq : ¬ ∃ (c : R) (S : R[X]), F₁ = C c * S ^ 2 := by
        rintro ⟨c, S, rfl⟩
        exact hnot_sq ⟨c, Q * S, by rw [hF₁_eq]; ring⟩
      have hQ2_ne : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ_irr.ne_zero
      have hdeg_lt : F₁.natDegree < N := by
        have hdeg_eq : N = (Q ^ 2).natDegree + F₁.natDegree := by
          rw [← hn, hF₁_eq, natDegree_mul hQ2_ne hF₁_prim.ne_zero]
        have hQ2_deg : 2 ≤ (Q ^ 2).natDegree := by
          rw [natDegree_pow]
          omega
        omega
      obtain ⟨Q', H₁, m₁, hQ'_irr, hQ'_prim, hQ'_deg, hm₁_odd, hF₁_fac, hQ'_ndvd⟩ :=
        ih F₁.natDegree hdeg_lt hF₁_prim hF₁_not_sq rfl
      have hQ'_prime : Prime Q' := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ'_irr
      by_cases hassoc : Associated Q' Q
      · obtain ⟨u, hu⟩ := hassoc
        refine ⟨Q', (u : R[X]) ^ 2 * H₁, m₁ + 2, hQ'_irr, hQ'_prim, hQ'_deg,
          hm₁_odd.add_even even_two, ?_, ?_⟩
        · rw [hF₁_eq, ← hu, hF₁_fac]
          ring
        · intro hdvd
          have hu2 : IsUnit ((u : R[X]) ^ 2) := (Units.isUnit u).pow 2
          exact hQ'_ndvd (( hu2.dvd_mul_left ).mp hdvd)
      · refine ⟨Q', Q ^ 2 * H₁, m₁, hQ'_irr, hQ'_prim, hQ'_deg, hm₁_odd, ?_, ?_⟩
        · rw [hF₁_eq, hF₁_fac]
          ring
        · intro hdvd
          rcases hQ'_prime.dvd_or_dvd hdvd with hdvd_Q2 | hdvd_H₁
          · obtain ⟨u, hu⟩ := hQ'_prime.dvd_of_dvd_pow hdvd_Q2
            rcases hQ_irr.isUnit_or_isUnit hu with hQ'_u | hu_u
            · exact hQ'_irr.not_isUnit hQ'_u
            · exact hassoc (hu ▸ associated_mul_unit_right Q' u hu_u)
          · exact hQ'_ndvd hdvd_H₁
    · obtain ⟨H, hH_eq⟩ := hQF
      refine ⟨Q, H, 1, hQ_irr, hQ_prim, hQ_deg_pos, odd_one, by simpa using hH_eq, ?_⟩
      rintro ⟨H', rfl⟩
      exact hQ2 ⟨H', by rw [hH_eq]; ring⟩

private lemma exists_odd_irreducible_factor {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {g : R[X]} (hg0 : g ≠ 0)
    (hnot_sq : ¬ ∃ (c : R) (S : R[X]), g = C c * S ^ 2) :
    ∃ (Q H : R[X]) (m : ℕ),
      Irreducible Q ∧ Q.IsPrimitive ∧ 1 ≤ Q.natDegree ∧ Odd m ∧ g = Q ^ m * H ∧ ¬ (Q ∣ H) := by
  let _ : NormalizedGCDMonoid R := Classical.arbitrary (NormalizedGCDMonoid R)
  have hg_split : g = C g.content * g.primPart := g.eq_C_content_mul_primPart
  have hpp_not_sq : ¬ ∃ (c : R) (S : R[X]), g.primPart = C c * S ^ 2 := by
    rintro ⟨c, S, hpp⟩
    refine hnot_sq ⟨g.content * c, S, ?_⟩
    conv_lhs => rw [hg_split, hpp]
    rw [map_mul, mul_assoc]
  obtain ⟨Q, H₀, m, hQ_irr, hQ_prim, hQ_deg, hm_odd, hpp_fac, hQ_ndvd⟩ :=
    exists_odd_irreducible_factor_of_isPrimitive (isPrimitive_primPart g) hpp_not_sq
  refine ⟨Q, C g.content * H₀, m, hQ_irr, hQ_prim, hQ_deg, hm_odd, ?_, ?_⟩
  · conv_lhs => rw [hg_split, hpp_fac]
    ring
  · intro hdvd
    have hQ_prime : Prime Q := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ_irr
    rcases hQ_prime.dvd_or_dvd hdvd with hdvd_C | hdvd_H₀
    · have hcont_ne : C g.content ≠ 0 :=
        C_ne_zero.mpr (content_eq_zero_iff.not.mpr hg0)
      have hdeg_le := natDegree_le_of_dvd hdvd_C hcont_ne
      rw [natDegree_C] at hdeg_le
      omega
    · exact hQ_ndvd hdvd_H₀

private lemma exists_expand_derivative_ne_zero {R : Type*} [CommRing R] [IsDomain R]
    (q : ℕ) [ExpChar R q] {Q : R[X]} (hQ_deg : 1 ≤ Q.natDegree) :
    ∃ (r : ℕ) (Q₀ : R[X]),
      expand R (q ^ r) Q₀ = Q ∧ 1 ≤ Q₀.natDegree ∧ derivative Q₀ ≠ 0 := by
  have hq_ne : q ≠ 0 := expChar_ne_zero R q
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_ne
  induction hn : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | _ N ih =>
    by_cases hder : derivative Q = 0
    · rcases ‹ExpChar R q› with _ | ⟨hq_prime⟩
      · have hdeg0 : Q.natDegree = 0 := derivative_eq_zero.mp hder
        omega
      · have hexp : expand R q (contract q Q) = Q := expand_contract' q hder
        let Q₁ := contract q Q
        have hdeg_mul : Q₁.natDegree * q = N := by
          rw [← natDegree_expand q Q₁, hexp, hn]
        have hQ₁_pos : 1 ≤ Q₁.natDegree := by
          by_contra h0
          have hzero : Q₁.natDegree = 0 := by omega
          rw [hzero, zero_mul] at hdeg_mul
          omega
        have hQ₁_lt : Q₁.natDegree < N := by
          calc
            Q₁.natDegree = Q₁.natDegree * 1 := (mul_one _).symm
            _ < Q₁.natDegree * q := Nat.mul_lt_mul_of_pos_left hq_prime.one_lt hQ₁_pos
            _ = N := hdeg_mul
        obtain ⟨r₁, Q₀, hQ₀_exp, hQ₀_deg, hQ₀_der⟩ :=
          ih Q₁.natDegree hQ₁_lt hQ₁_pos rfl
        refine ⟨r₁ + 1, Q₀, ?_, hQ₀_deg, hQ₀_der⟩
        rw [pow_succ', expand_mul, hQ₀_exp, hexp]
    · exact ⟨0, Q, by simp, hQ_deg, hder⟩

private lemma rootMultiplicity_pow_eq {K : Type*} [Field K] {f : K[X]} (hf : f ≠ 0)
    (a : K) (m : ℕ) :
    (f ^ m).rootMultiplicity a = m * f.rootMultiplicity a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', rootMultiplicity_mul (mul_ne_zero hf (pow_ne_zero m hf)), ih,
      Nat.succ_mul, add_comm]

private lemma not_isSquare_map_of_resultant_ne_zero {R K : Type*} [CommRing R] [Field K]
    [IsAlgClosed K] {q r m : ℕ} [ExpChar K q] (hq_odd : Odd q) (hm_odd : Odd m)
    (hqr_pos : 0 < q ^ r) {g Q Q₀ H : R[X]} (hg_fac : g = Q ^ m * H)
    (hQ₀_exp : expand R (q ^ r) Q₀ = Q) (hQ_deg : 1 ≤ Q.natDegree) (hQ₀_deg : 1 ≤ Q₀.natDegree)
    (φ : R →+* K) (hφ₁ : φ Q₀.leadingCoeff ≠ 0)
    (hφ₂ : φ (Q₀.resultant (derivative Q₀) Q₀.natDegree (derivative Q₀).natDegree) ≠ 0)
    (hφ₃ : φ (Q.resultant H Q.natDegree H.natDegree) ≠ 0) :
    ¬ IsSquare (g.map φ) := by
  let q₀ : K[X] := Q₀.map φ
  let q_poly : K[X] := Q.map φ
  let h_poly : K[X] := H.map φ
  have hq₀_deg : q₀.natDegree = Q₀.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero φ hφ₁
  have hq₀_ne : q₀ ≠ 0 := by
    intro h0
    have : q₀.natDegree = 0 := by simp [h0]
    omega
  have hq_exp : q_poly = expand K (q ^ r) q₀ := by
    dsimp only [q_poly, q₀]
    rw [← hQ₀_exp, map_expand]
  have hq_ne : q_poly ≠ 0 := by
    rw [hq_exp]
    exact (expand_ne_zero hqr_pos).mpr hq₀_ne
  have hq₀_sep : q₀.Separable := by
    obtain ⟨u, v, _, _, huv⟩ := exists_mul_add_mul_eq_C_resultant q₀ (derivative q₀)
      (m := Q₀.natDegree) (n := (derivative Q₀).natDegree) hq₀_deg.le
      (by rw [derivative_map]; exact natDegree_map_le) (Or.inl (by omega))
    have hres_eq :
        q₀.resultant (derivative q₀) Q₀.natDegree (derivative Q₀).natDegree =
          φ (Q₀.resultant (derivative Q₀) Q₀.natDegree (derivative Q₀).natDegree) := by
      dsimp only [q₀]
      rw [derivative_map, resultant_map_map]
    rw [hres_eq] at huv
    set c₂ := φ (Q₀.resultant (derivative Q₀) Q₀.natDegree (derivative Q₀).natDegree)
    exact ⟨C c₂⁻¹ * u, C c₂⁻¹ * v, by
      calc
        C c₂⁻¹ * u * q₀ + C c₂⁻¹ * v * derivative q₀
          = C c₂⁻¹ * (q₀ * u + derivative q₀ * v) := by ring
        _ = C c₂⁻¹ * C c₂ := by rw [huv]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hφ₂, map_one]⟩
  have hq₀_deg_ne : q₀.degree ≠ 0 := by
    rw [degree_eq_natDegree hq₀_ne]
    exact_mod_cast (show q₀.natDegree ≠ 0 by omega)
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root q₀ hq₀_deg_ne
  obtain ⟨β, hβ_pow⟩ := IsAlgClosed.exists_pow_nat_eq α hqr_pos
  have hq₀_mult : q₀.rootMultiplicity α = 1 := by
    refine le_antisymm (rootMultiplicity_le_one_of_separable hq₀_sep α) ?_
    rw [IsRoot.def] at hα_root
    exact Nat.pos_of_ne_zero ((rootMultiplicity_eq_zero_iff.not).mpr (by simp [hq₀_ne, hα_root]))
  have hq_mult : q_poly.rootMultiplicity β = q ^ r := by
    rw [hq_exp, rootMultiplicity_expand_pow, hβ_pow, hq₀_mult, mul_one]
  have hh_eval_ne : h_poly.eval β ≠ 0 := by
    obtain ⟨u', v', _, _, huv'⟩ := exists_mul_add_mul_eq_C_resultant q_poly h_poly
      (m := Q.natDegree) (n := H.natDegree) natDegree_map_le natDegree_map_le
      (Or.inl (by omega))
    have hres_eq :
        q_poly.resultant h_poly Q.natDegree H.natDegree =
          φ (Q.resultant H Q.natDegree H.natDegree) := by
      dsimp only [q_poly, h_poly]
      rw [resultant_map_map]
    rw [hres_eq] at huv'
    have hq_eval_zero : q_poly.eval β = 0 := by
      rw [hq_exp, expand_eval, hβ_pow]
      exact hα_root
    intro hh0
    have hev := congrArg (eval β) huv'
    simp only [eval_add, eval_mul, eval_C, hq_eval_zero, hh0, zero_mul, add_zero] at hev
    exact hφ₃ hev.symm
  have hh_ne : h_poly ≠ 0 := fun h0 ↦ hh_eval_ne (by simp [h0])
  have hh_mult : h_poly.rootMultiplicity β = 0 := rootMultiplicity_eq_zero hh_eval_ne
  have hg_map_eq : g.map φ = q_poly ^ m * h_poly := by simp [hg_fac, q_poly, h_poly]
  have hg_map_ne : g.map φ ≠ 0 := by
    rw [hg_map_eq]
    exact mul_ne_zero (pow_ne_zero m hq_ne) hh_ne
  have hg_mult : (g.map φ).rootMultiplicity β = m * q ^ r := by
    rw [hg_map_eq, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero m hq_ne) hh_ne),
      rootMultiplicity_pow_eq hq_ne β m, hq_mult, hh_mult, add_zero]
  have hmult_odd : Odd ((g.map φ).rootMultiplicity β) := by
    rw [hg_mult]
    exact hm_odd.mul hq_odd.pow
  rintro ⟨s, hs⟩
  have hs_ne : s ≠ 0 := fun h0 ↦ hg_map_ne (by simp [hs, h0])
  have hmult_even : Even ((g.map φ).rootMultiplicity β) := by
    rw [hs, rootMultiplicity_mul (mul_ne_zero hs_ne hs_ne)]
    exact ⟨s.rootMultiplicity β, rfl⟩
  exact (Nat.not_even_iff_odd.mpr hmult_odd) hmult_even

private lemma exists_elim_of_expChar_odd {K : Type*} [Field K] [IsAlgClosed K]
    (q : ℕ) [ExpChar K q] (hq_odd : Odd q) {t E B : ℕ}
    (g : (MvPolynomial (Fin t) K)[X])
    (hcompl : (squareParamLocus g)ᶜ.Nonempty)
    (hdegX : g.natDegree ≤ E)
    (hdegL : ∀ i, (g.coeff i).totalDegree ≤ B) :
    ∃ P : MvPolynomial (Fin t) K,
      P ≠ 0 ∧ P.totalDegree ≤ (4 * E + 1) * B ∧
      ∀ l ∈ squareParamLocus g, MvPolynomial.eval l P = 0 := by
  let R := MvPolynomial (Fin t) K
  let L := FractionRing R
  have _ : ExpChar R q := expChar_of_injective_ringHom (MvPolynomial.C_injective (Fin t) K) q
  have _ : ExpChar L q := expChar_of_injective_algebraMap (IsFractionRing.injective R L) q
  have hq_ne : q ≠ 0 := expChar_ne_zero K q
  have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_ne
  obtain ⟨l₀, hl₀⟩ := hcompl
  rw [Set.mem_compl_iff, mem_squareParamLocus_iff] at hl₀
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hl₀ ⟨0, by simp⟩
  have hnot_sq : ¬ ∃ (c : R) (S : R[X]), g = C c * S ^ 2 := by
    rintro ⟨c, S, rfl⟩
    obtain ⟨r, hr⟩ := IsAlgClosed.isSquare (MvPolynomial.eval l₀ c)
    refine hl₀ ⟨C r * S.map (MvPolynomial.eval l₀), ?_⟩
    simp only [Polynomial.map_mul, Polynomial.map_C, hr, sq, map_mul]
    ring
  obtain ⟨Q, H, m, hQ_irr, hQ_prim, hQ_deg, hm_odd, hg_fac, hQ_ndvd⟩ :=
    exists_odd_irreducible_factor hg0 hnot_sq
  obtain ⟨r, Q₀, hQ₀_exp, hQ₀_deg, hQ₀_der⟩ :=
    exists_expand_derivative_ne_zero q hQ_deg
  have hqr_pos : 0 < q ^ r := pow_pos hq_pos r
  -- Transfer irreducibility, separability, and coprimality to `L[X]`
  have hQL_irr : Irreducible (Q.map (algebraMap R L)) :=
    (hQ_prim.irreducible_iff_irreducible_map_fraction_map (K := L)).mp hQ_irr
  have hQ₀L_irr : Irreducible (Q₀.map (algebraMap R L)) := by
    refine of_irreducible_expand_pow hq_ne (n := r) ?_
    rwa [← map_expand, hQ₀_exp]
  have hQ₀L_der_ne : derivative (Q₀.map (algebraMap R L)) ≠ 0 := by
    rw [derivative_map]
    exact (Polynomial.map_eq_zero_iff (IsFractionRing.injective R L)).not.mpr hQ₀_der
  have hQ₀L_sep : (Q₀.map (algebraMap R L)).Separable :=
    (separable_iff_derivative_ne_zero hQ₀L_irr).mpr hQ₀L_der_ne
  have hQL_HL_coprime : IsCoprime (Q.map (algebraMap R L)) (H.map (algebraMap R L)) :=
    ((hQ_irr.isRelPrime_iff_not_dvd.mpr hQ_ndvd).map_fraction_map (K := L)).isCoprime
  -- Construct `P = P₁ * P₂ * P₃` in `R`
  let P₁ : R := Q₀.leadingCoeff
  let P₂ : R := Q₀.resultant (derivative Q₀) Q₀.natDegree (derivative Q₀).natDegree
  let P₃ : R := Q.resultant H Q.natDegree H.natDegree
  let P : R := P₁ * P₂ * P₃
  have hP₁_ne : P₁ ≠ 0 := leadingCoeff_ne_zero.mpr (by
    intro h0
    simp [h0] at hQ₀_deg)
  have hP₂_ne : P₂ ≠ 0 := by
    intro h0
    have hresL : (Q₀.map (algebraMap R L)).resultant
        (derivative (Q₀.map (algebraMap R L))) ≠ 0 :=
      resultant_ne_zero _ _ hQ₀L_sep
    rw [derivative_map,
      natDegree_map_eq_of_injective (IsFractionRing.injective R L) Q₀,
      natDegree_map_eq_of_injective (IsFractionRing.injective R L) (derivative Q₀),
      resultant_map_map] at hresL
    exact hresL (by simp [P₂, h0])
  have hP₃_ne : P₃ ≠ 0 := by
    intro h0
    have hresL : (Q.map (algebraMap R L)).resultant (H.map (algebraMap R L)) ≠ 0 :=
      resultant_ne_zero _ _ hQL_HL_coprime
    rw [natDegree_map_eq_of_injective (IsFractionRing.injective R L) Q,
      natDegree_map_eq_of_injective (IsFractionRing.injective R L) H,
      resultant_map_map] at hresL
    exact hresL (by simp [P₃, h0])
  have hP_ne : P ≠ 0 := mul_ne_zero (mul_ne_zero hP₁_ne hP₂_ne) hP₃_ne
  -- Bound `P.totalDegree ≤ (4 * E + 1) * B`
  have hQ_dvd : Q ∣ g := by
    obtain ⟨m', rfl⟩ := hm_odd
    exact ⟨Q ^ (2 * m') * H, by rw [hg_fac]; ring⟩
  have hH_dvd : H ∣ g := ⟨Q ^ m, by rw [hg_fac, mul_comm]⟩
  have hQ_degE : Q.natDegree ≤ E := (natDegree_le_of_dvd hQ_dvd hg0).trans hdegX
  have hH_degE : H.natDegree ≤ E := (natDegree_le_of_dvd hH_dvd hg0).trans hdegX
  have hQ₀_degE : Q₀.natDegree ≤ E := by
    have hmul : Q₀.natDegree * q ^ r = Q.natDegree := by
      rw [← natDegree_expand (q ^ r) Q₀, hQ₀_exp]
    exact (Nat.le_mul_of_pos_right Q₀.natDegree hqr_pos).trans (hmul.trans_le hQ_degE)
  have hQ_coeffB : ∀ i, (Q.coeff i).totalDegree ≤ B :=
    coeff_totalDegree_le_of_dvd hQ_dvd hg0 hdegL
  have hH_coeffB : ∀ i, (H.coeff i).totalDegree ≤ B :=
    coeff_totalDegree_le_of_dvd hH_dvd hg0 hdegL
  have hQ₀_coeffB : ∀ i, (Q₀.coeff i).totalDegree ≤ B := fun i ↦ by
    rw [← coeff_expand_mul hqr_pos Q₀ i, hQ₀_exp]
    exact hQ_coeffB (i * q ^ r)
  have hP₁_deg : P₁.totalDegree ≤ B := hQ₀_coeffB Q₀.natDegree
  have hP₂_deg : P₂.totalDegree ≤ 2 * E * B := by
    refine (totalDegree_resultant_le hQ₀_coeffB
      (coeff_derivative_totalDegree_le hQ₀_coeffB)).trans ?_
    refine Nat.mul_le_mul_right B ?_
    have hder_le := natDegree_derivative_le Q₀
    omega
  have hP₃_deg : P₃.totalDegree ≤ 2 * E * B := by
    refine (totalDegree_resultant_le hQ_coeffB hH_coeffB).trans ?_
    refine Nat.mul_le_mul_right B ?_
    omega
  have hP_deg : P.totalDegree ≤ (4 * E + 1) * B := by
    calc
      P.totalDegree ≤ (P₁ * P₂).totalDegree + P₃.totalDegree := MvPolynomial.totalDegree_mul _ _
      _ ≤ P₁.totalDegree + P₂.totalDegree + P₃.totalDegree :=
        Nat.add_le_add_right (MvPolynomial.totalDegree_mul _ _) _
      _ ≤ B + 2 * E * B + 2 * E * B :=
        Nat.add_le_add (Nat.add_le_add hP₁_deg hP₂_deg) hP₃_deg
      _ = (4 * E + 1) * B := by ring
  -- Show `P` vanishes on `squareParamLocus g`
  refine ⟨P, hP_ne, hP_deg, fun l hl ↦ ?_⟩
  by_contra heval_ne
  let φ : R →+* K := (MvPolynomial.eval l : R →+* K)
  change φ P ≠ 0 at heval_ne
  have hφP₁ : φ P₁ ≠ 0 := fun h0 ↦ heval_ne (by simp [P, map_mul, h0])
  have hφP₂ : φ P₂ ≠ 0 := fun h0 ↦ heval_ne (by simp [P, map_mul, h0])
  have hφP₃ : φ P₃ ≠ 0 := fun h0 ↦ heval_ne (by simp [P, map_mul, h0])
  exact not_isSquare_map_of_resultant_ne_zero hq_odd hm_odd hqr_pos hg_fac hQ₀_exp hQ_deg hQ₀_deg
    φ hφP₁ hφP₂ hφP₃ (mem_squareParamLocus_iff.mp hl)

end OddMultiplicityFactor

/-! #### Main elimination polynomial theorem -/

/-- Let `K` be an algebraically closed field and `g : (MvPolynomial (Fin t) K)[X]` a univariate
polynomial of degree at most `E` in `X` whose coefficients have total degree at most `B` in the
`t` parameters. If `(squareParamLocus g)ᶜ` is nonempty, then there exists a nonzero polynomial
`P : MvPolynomial (Fin t) K` of total degree at most `(4 * E + 1) * B` vanishing on
`squareParamLocus g`. -/
theorem exists_mvPolynomial_ne_zero_eval_eq_zero_of_mem_squareParamLocus
    {K : Type*} [Field K] [IsAlgClosed K] {t E B : ℕ}
    (g : (MvPolynomial (Fin t) K)[X])
    (hcompl : (squareParamLocus g)ᶜ.Nonempty)
    (hdegX : g.natDegree ≤ E)
    (hdegL : ∀ i, (g.coeff i).totalDegree ≤ B) :
    ∃ P : MvPolynomial (Fin t) K,
      P ≠ 0 ∧ P.totalDegree ≤ (4 * E + 1) * B ∧
      ∀ l ∈ squareParamLocus g, MvPolynomial.eval l P = 0 := by
  by_cases hchar2 : ringChar K = 2
  · have _ : CharP K 2 := hchar2 ▸ ringChar.charP K
    obtain ⟨l₀, hl₀⟩ := hcompl
    rw [Set.mem_compl_iff, mem_squareParamLocus_iff, isSquare_iff_coeff_odd_eq_zero] at hl₀
    push Not at hl₀
    obtain ⟨k, hk⟩ := hl₀
    rw [coeff_map] at hk
    refine ⟨g.coeff (2 * k + 1), ?_, ?_, ?_⟩
    · exact fun h0 ↦ hk (by simp [h0])
    · exact (hdegL (2 * k + 1)).trans (Nat.le_mul_of_pos_left B (by omega))
    · intro l hl
      have hsq := (isSquare_iff_coeff_odd_eq_zero _).mp (mem_squareParamLocus_iff.mp hl) k
      rwa [coeff_map] at hsq
  · have _ : CharP K (ringChar K) := ringChar.charP K
    rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | h0
    · have _ : ExpChar K (ringChar K) := ExpChar.prime hp
      exact exists_elim_of_expChar_odd (ringChar K) (hp.odd_of_ne_two hchar2) g hcompl hdegX hdegL
    · have _ : CharZero K := (CharP.ringChar_zero_iff_CharZero (R := K)).mp h0
      exact exists_elim_of_expChar_odd 1 odd_one g hcompl hdegX hdegL

/-! ### Zariski dimension and finite-field cardinality bounds -/

/-- Over an algebraically closed field `K`, if `(squareParamLocus g)ᶜ` is nonempty for
`g : (MvPolynomial (Fin t) K)[X]`, then `MvPolynomial.zariskiClosure K (squareParamLocus g)` is a
proper subset of `Set.univ` of topological Krull dimension strictly less than `t`. -/
theorem topologicalKrullDim_zariskiClosure_squareParamLocus_lt
    {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (g : (MvPolynomial (Fin t) K)[X])
    (hcompl : (squareParamLocus g)ᶜ.Nonempty) :
    MvPolynomial.zariskiClosure K (squareParamLocus g) ⊂ Set.univ ∧
      @topologicalKrullDim (MvPolynomial.zariskiClosure K (squareParamLocus g))
        (TopologicalSpace.induced Subtype.val
          (AlgebraicGeometry.affineZariskiTopology K (Fin t))) <
        (t : WithBot ℕ∞) := by
  obtain ⟨P, hP_ne, _, hP_van⟩ :=
    exists_mvPolynomial_ne_zero_eval_eq_zero_of_mem_squareParamLocus g hcompl le_rfl
      (coeff_totalDegree_le_maxCoeffTotalDegree g)
  have hP_mem : P ∈ MvPolynomial.vanishingIdeal K (squareParamLocus g) := by
    intro l hl
    simpa [MvPolynomial.aeval_eq_eval] using hP_van l hl
  have hss : MvPolynomial.zariskiClosure K (squareParamLocus g) ⊂ Set.univ := by
    rw [Set.ssubset_univ_iff]
    intro huniv
    have hbot : MvPolynomial.vanishingIdeal K (squareParamLocus g) = ⊥ := by
      rw [← MvPolynomial.vanishingIdeal_zariskiClosure, huniv, MvPolynomial.vanishingIdeal_univ]
    rw [hbot, Ideal.mem_bot] at hP_mem
    exact hP_ne hP_mem
  have hclosed : @IsClosed (Fin t → K) (AlgebraicGeometry.affineZariskiTopology K (Fin t))
      (MvPolynomial.zariskiClosure K (squareParamLocus g)) := by
    rw [AlgebraicGeometry.isClosed_affineZariski_iff_zariskiClosure]
    exact (MvPolynomial.zariskiClosure K).idempotent (squareParamLocus g)
  exact ⟨hss,
    topologicalKrullDim_affineZariski_subspace_lt_of_isClosed_of_ssubset_univ hclosed hss⟩

private lemma card_filter_squareParamLocus_le_of_pos
    {F K : Type*} [Field F] [Fintype F] [Field K] [IsAlgClosed K] [Algebra F K]
    {t E B : ℕ} (ht : 1 ≤ t) (g : (MvPolynomial (Fin t) K)[X])
    [DecidablePred fun l : Fin t → F ↦ IsSquare (g.map (MvPolynomial.eval (algebraMap F K ∘ l)))]
    (hcompl : (squareParamLocus g)ᶜ.Nonempty)
    (hdegX : g.natDegree ≤ E)
    (hdegL : ∀ i, (g.coeff i).totalDegree ≤ B) :
    (Finset.univ.filter fun l : Fin t → F ↦
      IsSquare (g.map (MvPolynomial.eval (algebraMap F K ∘ l)))).card ≤
      (4 * E + 1) * B * Fintype.card F ^ (t - 1) := by
  classical
  obtain ⟨P, hP_ne, hP_deg, hP_van⟩ :=
    exists_mvPolynomial_ne_zero_eval_eq_zero_of_mem_squareParamLocus g hcompl hdegX hdegL
  let S : Finset K := (Finset.univ : Finset F).image (algebraMap F K)
  have hinj : Function.Injective (algebraMap F K) := RingHom.injective (algebraMap F K)
  have hS_card : S.card = Fintype.card F := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hP_ne S
  have hq_pos : 0 < Fintype.card F := Fintype.card_pos
  have hq_rat : (0 : ℚ≥0) < (Fintype.card F : ℚ≥0) := Nat.cast_pos.mpr hq_pos
  have hqt_ne : ((Fintype.card F : ℚ≥0) ^ t) ≠ 0 := pow_ne_zero t hq_rat.ne'
  have hpow : (Fintype.card F : ℚ≥0) ^ t =
      (Fintype.card F : ℚ≥0) ^ (t - 1) * (Fintype.card F : ℚ≥0) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ]
  rw [hS_card] at hsz
  have hmul := mul_le_mul_of_nonneg_right hsz (pow_nonneg hq_rat.le t)
  rw [div_mul_cancel₀ _ hqt_ne, hpow,
    div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ hq_rat.ne'] at hmul
  have hcard_zero :
      ((Fintype.piFinset fun _ : Fin t ↦ S).filter fun x ↦ MvPolynomial.eval x P = 0).card ≤
        P.totalDegree * Fintype.card F ^ (t - 1) := by
    exact_mod_cast hmul
  have hcard_le :
      (Finset.univ.filter fun l : Fin t → F ↦
        IsSquare (g.map (MvPolynomial.eval (algebraMap F K ∘ l)))).card ≤
      ((Fintype.piFinset fun _ : Fin t ↦ S).filter fun x ↦ MvPolynomial.eval x P = 0).card := by
    refine Finset.card_le_card_of_injOn (fun l : Fin t → F ↦ algebraMap F K ∘ l) ?_ ?_
    · intro l hl
      rw [Finset.mem_coe, Finset.mem_filter] at hl ⊢
      refine ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_image.mpr ⟨l i, Finset.mem_univ _, rfl⟩,
        hP_van _ hl.2⟩
    · intro l₁ _ l₂ _ heq
      funext i
      exact hinj (congr_fun heq i)
  exact hcard_le.trans (hcard_zero.trans (Nat.mul_le_mul_right _ hP_deg))

/-- Over any finite field `F` and algebraically closed `F`-algebra field `K`, if
`g : (MvPolynomial (Fin t) K)[X]` has degree at most `E` in `X`, coefficient total degree at most
`B` in the `t` parameters, and nonempty non-square locus `(squareParamLocus g)ᶜ` in `Fin t → K`,
then at most `(4 * E + 1) * B * Fintype.card F ^ (t - 1)` tuples `l : Fin t → F` specialize `g` to
a square polynomial over `K`. -/
theorem card_filter_squareParamLocus_le
    {F K : Type*} [Field F] [Fintype F] [Field K] [IsAlgClosed K] [Algebra F K]
    {t E B : ℕ} (g : (MvPolynomial (Fin t) K)[X])
    [DecidablePred fun l : Fin t → F ↦ IsSquare (g.map (MvPolynomial.eval (algebraMap F K ∘ l)))]
    (hcompl : (squareParamLocus g)ᶜ.Nonempty)
    (hdegX : g.natDegree ≤ E)
    (hdegL : ∀ i, (g.coeff i).totalDegree ≤ B) :
    (Finset.univ.filter fun l : Fin t → F ↦
      IsSquare (g.map (MvPolynomial.eval (algebraMap F K ∘ l)))).card ≤
      (4 * E + 1) * B * Fintype.card F ^ (t - 1) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · obtain ⟨l₀, hl₀⟩ := hcompl
    have hempty : (Finset.univ.filter fun l : Fin 0 → F ↦
        IsSquare (g.map (MvPolynomial.eval (algebraMap F K ∘ l)))) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro l _
      have heq : algebraMap F K ∘ l = l₀ := Subsingleton.elim _ _
      rw [heq]
      exact hl₀
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _
  · exact card_filter_squareParamLocus_le_of_pos ht g hcompl hdegX hdegL

section UniformBigO

universe u

/-- For fixed `t ≥ 1`, `X`-degree bound `E`, and parameter total-degree bound `B`, there exists a
nonnegative constant `C : ℝ` such that for every finite field `F` and every
`g : (MvPolynomial (Fin t) (AlgebraicClosure F))[X]` satisfying those degree bounds and
`(squareParamLocus g)ᶜ.Nonempty`, the number of `F`-rational parameter tuples specializing `g` to a
square over `AlgebraicClosure F` is at most `C * (Fintype.card F : ℝ) ^ (t - 1)`. -/
theorem exists_const_card_filter_squareParamLocus_le (t E B : ℕ) (ht : 1 ≤ t) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type u) [Field F] [Fintype F]
        (g : (MvPolynomial (Fin t) (AlgebraicClosure F))[X])
        [DecidablePred fun l : Fin t → F ↦
          IsSquare (g.map (MvPolynomial.eval (algebraMap F (AlgebraicClosure F) ∘ l)))],
        (squareParamLocus g)ᶜ.Nonempty →
        g.natDegree ≤ E →
        (∀ i, (g.coeff i).totalDegree ≤ B) →
        ((Finset.univ.filter fun l : Fin t → F ↦
          IsSquare (g.map (MvPolynomial.eval
            (algebraMap F (AlgebraicClosure F) ∘ l)))).card : ℝ) ≤
          C * (Fintype.card F : ℝ) ^ (t - 1) := by
  refine ⟨((4 * E + 1) * B : ℕ), Nat.cast_nonneg _, fun F _ _ g _ hcompl hdegX hdegL ↦ ?_⟩
  have hnat := card_filter_squareParamLocus_le_of_pos (F := F) ht g hcompl hdegX hdegL
  exact_mod_cast hnat

end UniformBigO

/-! ### Counterexample for `K ^ t` versus `F ^ t` -/

section Counterexample

/-- Local primality instance for `ZMod 5`. -/
local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Over `K := AlgebraicClosure (ZMod 5)` with `t = 2`, the parametric polynomial
`g(l_0, l_1; X) = (l_0 X + 1)(l_1 X + 1)` has both a nonempty non-square locus
(`(squareParamLocus g)ᶜ.Nonempty`, witnessed at `(1, 0)`) and an infinite square locus
(`(squareParamLocus g).Infinite`, witnessed along the diagonal `(c, c)` for `c ∈ K`), showing that
the finite cardinality bound holds on `F ^ t` rather than on all of `K ^ t`. -/
theorem infinite_squareParamLocus_counterexample :
    let g : (MvPolynomial (Fin 2) (AlgebraicClosure (ZMod 5)))[X] :=
      (Polynomial.C (MvPolynomial.X 0) * Polynomial.X + 1) *
        (Polynomial.C (MvPolynomial.X 1) * Polynomial.X + 1)
    (squareParamLocus g)ᶜ.Nonempty ∧ (squareParamLocus g).Infinite := by
  dsimp only
  set K := AlgebraicClosure (ZMod 5)
  set g : (MvPolynomial (Fin 2) K)[X] :=
    (Polynomial.C (MvPolynomial.X 0) * Polynomial.X + 1) *
      (Polynomial.C (MvPolynomial.X 1) * Polynomial.X + 1)
  refine ⟨⟨![1, 0], ?_⟩, ?_⟩
  · rw [Set.mem_compl_iff, mem_squareParamLocus_iff]
    rintro ⟨h, hh⟩
    have heval : g.map (MvPolynomial.eval (![1, 0] : Fin 2 → K)) = Polynomial.X + 1 := by
      simp [g]
    rw [heval] at hh
    have hX1_ne : (Polynomial.X + 1 : K[X]) ≠ 0 := by
      intro h0
      have hc := congrArg (eval 0) h0
      simp at hc
    have hh_ne : h ≠ 0 := fun h0 ↦ hX1_ne (by simp [hh, h0])
    have hdeg := congrArg Polynomial.natDegree hh
    rw [← C_1, natDegree_X_add_C, natDegree_mul hh_ne hh_ne] at hdeg
    omega
  · have hinj : Function.Injective (fun c : K ↦ (![c, c] : Fin 2 → K)) := by
      intro c₁ c₂ heq
      simpa using congr_fun heq 0
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨c, rfl⟩
    rw [mem_squareParamLocus_iff]
    refine ⟨Polynomial.C c * Polynomial.X + 1, ?_⟩
    simp [g]

end Counterexample

end Papers.arxiv_2508_18550
