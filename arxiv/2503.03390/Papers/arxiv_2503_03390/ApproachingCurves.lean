module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
   R. Magdalena-Benedicto, "Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
   New Techniques and Applications", arXiv:2503.03390v1, https://arxiv.org/abs/2503.03390v1.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_03390.Defs

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Topology.Algebra.Monoid.Defs
import Papers.arxiv_2503_03390.PuiseuxCovering
import Papers.arxiv_2503_03390.PuiseuxEval
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Analysis.Polynomial.Puiseux.Nonmonic.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Approaching Algebraic Space Curves and Projected Infinity Branches

This module proves the characterization of approaching algebraic space curves, their symmetry,
common points at infinity, transitivity via a shared infinity branch, the equivalence between
planar and spatial infinity branches under a valid `x₃`-projection, and non-verticality of the
projected plane curve for Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang, and R. Magdalena-Benedicto
(*Infinity Branches and Asymptotic Analysis of Algebraic Space Curves: New Techniques and
Applications*, `arXiv:2503.03390`), proved entirely under standard Lean axioms.

## Main results

* `approachesAt_of_exists_convergent_branch`, `exists_convergent_branch_of_approachesAt`,
  `theorem_T_curvas_aprox`: Theorem 1, characterizing `ApproachesAt J B` for
  any algebraic space curve `V(J)` by existence of a convergent infinity branch `Bbar` of `V(J)`.
* `curvesApproach_symm`: symmetry of `CurvesApproach` between algebraic space curves.
* `spaceInfinityPoint_mem_projectiveClosure`, `exists_common_infinityPoint_of_curvesApproach`:
  projective closure membership of `spaceInfinityPoint B` and existence of a common point at
  infinity for approaching curves.
* `corollary_C_approaching_curves`: Corollary 1, two algebraic space
  curves approaching the same branch `B` have convergent branches and approach each other.
* `theorem_T_space_projected_branches`: Theorem 2, equivalence
  between planar infinity branches of `V(fp)` and spatial infinity branches of `V(I)` under a valid
  `x₃`-projection and `HasAllInfinityPointsStandard I`.
* `remark_R_algoritmo_no_vertical_plane_inf`: Remark 4 item 2, showing that
  `(0 : 1 : 0)` is not a point at infinity of the projected plane curve `V(fp)`.

## Source correspondence

From `SpacialCurves-Method.tex` (`arXiv:2503.03390`):
* Theorem 1 and surrounding prose: `approachesAt_of_exists_convergent_branch`,
  `exists_convergent_branch_of_approachesAt`, `theorem_T_curvas_aprox`, `curvesApproach_symm`,
  `exists_common_infinityPoint_of_curvesApproach`.
* Corollary 1: `corollary_C_approaching_curves`.
* Theorem 2: `theorem_T_space_projected_branches`.
* Remark 4 item 2: `remark_R_algoritmo_no_vertical_plane_inf`.
-/

public section

open Filter Topology Bornology
open scoped LaurentSeries LinearAlgebra.Projectivization Polynomial

namespace Papers.arxiv_2503_03390

/-! ### Section 1: Squarefree Reduction and General Nonmonic Laurent-Puiseux Covering -/

private lemma finset_sum_coeff_local {R ι : Type*} [Semiring R] (s : Finset ι)
    (p : ι → Polynomial R) (n : ℕ) :
    (∑ i ∈ s, p i).coeff n = ∑ i ∈ s, (p i).coeff n := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff R n) p s

private lemma fin2_sum_le_totalDegree {f : MvPolynomial (Fin 2) ℂ} {m : Fin 2 →₀ ℕ}
    (hm : m ∈ f.support) : m 0 + m 1 ≤ f.totalDegree := by
  have hsum : m.sum (fun _ k ↦ k) = m 0 + m 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
  exact hsum ▸ MvPolynomial.le_totalDegree hm

private lemma exists_poly_eval_ne_zero_of_gt {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : ℂ, B < ‖z‖ → p.eval z ≠ 0 := by
  refine ⟨(∑ r ∈ p.roots.toFinset, ‖r‖) + 1,
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos,
    fun z hz h0 ↦ ?_⟩
  have hmem : z ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr h0)
  have hle : ‖z‖ ≤ ∑ r ∈ p.roots.toFinset, ‖r‖ :=
    Finset.single_le_sum (f := fun r ↦ ‖r‖) (fun _ _ ↦ norm_nonneg _) hmem
  linarith

private lemma natDegree_mvPolyToPolyX2_pos {f : MvPolynomial (Fin 2) ℂ}
    (hf : 0 < MvPolynomial.degreeOf 1 f) : 0 < (mvPolyToPolyX2 f).natDegree := by
  have hf_ne : f ≠ 0 := by rintro rfl; simp at hf
  rw [MvPolynomial.degreeOf_eq_sup] at hf
  obtain ⟨m, hm_supp, hm_eq⟩ :=
    Finset.exists_mem_eq_sup f.support (MvPolynomial.support_nonempty.mpr hf_ne)
      (fun m : Fin 2 →₀ ℕ ↦ m 1)
  have hcoeff_ne : (mvPolyToPolyX2 f).coeff (m 1) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (m 0)) h0
    rw [coeff_mvPolyToPolyX2, finset_sum_coeff_local, Polynomial.coeff_zero,
      Finset.sum_eq_single m] at hc
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc
      exact (MvPolynomial.mem_support_iff.mp hm_supp) hc
    · intro m' hm' hne
      rw [Finset.mem_filter] at hm'
      rw [Polynomial.coeff_C_mul_X_pow]
      have hm'0 : m' 0 ≠ m 0 := fun heq ↦ hne (by
        ext k; fin_cases k
        · exact heq
        · exact hm'.2)
      simp [Ne.symm hm'0]
    · intro hnot
      have hmem : m ∈ f.support.filter (fun m' : Fin 2 →₀ ℕ ↦ m' 1 = m 1) :=
        Finset.mem_filter.mpr ⟨hm_supp, rfl⟩
      exact absurd hmem hnot
  exact lt_of_lt_of_le (hm_eq ▸ hf) (Polynomial.le_natDegree_of_ne_zero hcoeff_ne)

private lemma exists_clear_denominators (g : Polynomial (FractionRing (Polynomial ℂ))) :
    ∃ (d : Polynomial ℂ) (q : Polynomial (Polynomial ℂ)),
      d ≠ 0 ∧ Polynomial.C (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ)) d) * g =
        q.map (algebraMap (Polynomial ℂ) (FractionRing (Polynomial ℂ))) := by
  classical
  let R := Polynomial ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hmul : ∀ i : g.support, ∃ (b : nonZeroDivisors R) (a : R), ι a = ι (b : R) * g.coeff i := by
    intro i
    obtain ⟨b, a, ha⟩ := IsLocalization.exists_integer_multiple (nonZeroDivisors R) (g.coeff i)
    exact ⟨b, a, by simpa [Algebra.smul_def, ι] using ha⟩
  choose b a hba using hmul
  let bfun : ℕ → R := fun i ↦ if hi : i ∈ g.support then (b ⟨i, hi⟩ : R) else 1
  let afun : ℕ → R := fun i ↦ if hi : i ∈ g.support then a ⟨i, hi⟩ else 0
  let d : R := ∏ i ∈ g.support, bfun i
  have hd_ne : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi ↦ by
    simp only [bfun, hi, ↓reduceDIte]; exact nonZeroDivisors.ne_zero (b ⟨i, hi⟩).2
  let q : Polynomial R :=
    ∑ i ∈ g.support, Polynomial.C ((∏ j ∈ g.support.erase i, bfun j) * afun i) * Polynomial.X ^ i
  refine ⟨d, q, hd_ne, ?_⟩
  ext n
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  dsimp only [q]
  rw [finset_sum_coeff_local]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  by_cases hn : n ∈ g.support
  · simp only [hn, ↓reduceIte, map_mul, afun, ↓reduceDIte]
    rw [hba ⟨n, hn⟩, ← mul_assoc, ← map_mul]
    have hbfun : bfun n = (b ⟨n, hn⟩ : R) := by simp only [bfun, hn, ↓reduceDIte]
    have hprod : (∏ j ∈ g.support.erase n, bfun j) * (b ⟨n, hn⟩ : R) = d := by
      rw [mul_comm, ← hbfun]; exact Finset.mul_prod_erase g.support bfun hn
    rw [hprod]
  · simp only [hn, ↓reduceIte, map_zero, Polynomial.notMem_support_iff.mp hn, mul_zero]

private lemma separable_finset_prod_normalized_irreducible {K : Type*} [Field K] [CharZero K]
    [DecidableEq K] (S : Finset (Polynomial K))
    (hS : ∀ p ∈ S, Irreducible p ∧ normalize p = p) :
    (∏ p ∈ S, p).Separable := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha]
    obtain ⟨ha_irr, ha_norm⟩ := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, Irreducible p ∧ normalize p = p :=
      fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)
    have hcop : IsCoprime a (∏ p ∈ S, p) := IsCoprime.prod_right fun p hp ↦ by
      obtain ⟨hp_irr, hp_norm⟩ := hS' p hp
      refine ha_irr.coprime_iff_not_dvd.mpr fun hdvd ↦ ?_
      have hassoc : Associated p a := (hp_irr.dvd_iff.mp hdvd).resolve_left ha_irr.not_isUnit
      have heq : p = a := by
        rw [← hp_norm, ← ha_norm]
        exact normalize_eq_normalize_iff.mpr ⟨hassoc.dvd, hassoc.symm.dvd⟩
      exact ha (heq ▸ hp)
    exact Polynomial.Separable.mul ha_irr.separable (ih hS') hcop

private lemma multiset_prod_dvd_toFinset_prod_pow {R : Type*} [CommMonoid R] [DecidableEq R]
    (M : Multiset R) : M.prod ∣ (∏ p ∈ M.toFinset, p) ^ M.card := by
  let Q := ∏ p ∈ M.toFinset, p
  suffices ∀ N : Multiset R, (∀ a ∈ N, a ∈ M.toFinset) → N.prod ∣ Q ^ N.card from
    this M fun _ ha ↦ Multiset.mem_toFinset.mpr ha
  intro N
  induction N using Multiset.induction_on with
  | empty => intro _; simp
  | cons a N ih =>
    intro hmem
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (Finset.dvd_prod_of_mem _ (hmem a (Multiset.mem_cons_self a N)))
      (ih fun b hb ↦ hmem b (Multiset.mem_cons_of_mem hb))

private lemma exists_squarefree_poly_of_degreeOf_pos {f : MvPolynomial (Fin 2) ℂ}
    (hf : 0 < MvPolynomial.degreeOf 1 f) :
    ∃ (Q : Polynomial (Polynomial ℂ)) (c : Polynomial ℂ),
      0 < Q.natDegree ∧ Q.discr ≠ 0 ∧ c ≠ 0 ∧
      ∀ z y : ℂ, c.eval z ≠ 0 → MvPolynomial.eval ![z, y] f = 0 →
        (Q.map (Polynomial.evalRingHom z)).eval y = 0 := by
  classical
  let R := Polynomial ℂ
  let K := FractionRing R
  let ι : R →+* K := algebraMap R K
  have hι_inj : Function.Injective ι := IsFractionRing.injective R K
  let P : Polynomial R := mvPolyToPolyX2 f
  let PK : Polynomial K := P.map ι
  have hPK_pos : 0 < PK.natDegree :=
    (Polynomial.natDegree_map_eq_of_injective hι_inj P).symm ▸ natDegree_mvPolyToPolyX2_pos hf
  have hPK_ne : PK ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hPK_pos; omega
  let M := UniqueFactorizationMonoid.normalizedFactors PK
  let S : Finset (Polynomial K) := M.toFinset
  let QK : Polynomial K := ∏ p ∈ S, p
  have hS_prop : ∀ p ∈ S, Irreducible p ∧ normalize p = p := fun p hp ↦
    ⟨UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp hp),
      UniqueFactorizationMonoid.normalize_normalized_factor p (Multiset.mem_toFinset.mp hp)⟩
  have hQK_sep : QK.Separable := separable_finset_prod_normalized_irreducible S hS_prop
  have hQK_ne : QK ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hS_prop p hp).1.ne_zero
  have hQK_pos : 0 < QK.natDegree := by
    have hnot_unit : ¬ IsUnit PK := fun hu ↦ by
      have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
    obtain ⟨p, hpM⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hPK_ne hnot_unit
    have hpS : p ∈ S := Multiset.mem_toFinset.mpr hpM
    have hp_pos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      exact (hS_prop p hpS).1.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree (hS_prop p hpS).1.ne_zero, hd0]; rfl))
    exact lt_of_lt_of_le hp_pos
      (Polynomial.natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ hpS) hQK_ne)
  obtain ⟨RK, hRK⟩ : PK ∣ QK ^ M.card :=
    (UniqueFactorizationMonoid.prod_normalizedFactors hPK_ne).symm.dvd.trans
      (multiset_prod_dvd_toFinset_prod_pow M)
  obtain ⟨d₁, Q, hd₁_ne, hQ_map⟩ := exists_clear_denominators QK
  obtain ⟨d₂, S_poly, hd₂_ne, hS_map⟩ := exists_clear_denominators RK
  have hιd₁ : ι d₁ ≠ 0 := fun h0 ↦ hd₁_ne (hι_inj (by simpa using h0))
  have hQ_pos : 0 < Q.natDegree := by
    have h1 : (Q.map ι).natDegree = Q.natDegree :=
      Polynomial.natDegree_map_eq_of_injective hι_inj Q
    rw [← h1, ← hQ_map, Polynomial.natDegree_C_mul hιd₁]
    exact hQK_pos
  have hQ_sep : (Q.map ι).Separable := by
    rw [← hQ_map]
    have hcop : IsCoprime (Polynomial.C (ι d₁)) QK :=
      ⟨Polynomial.C (ι d₁)⁻¹, 0,
        by rw [← Polynomial.C_mul, inv_mul_cancel₀ hιd₁, map_one, zero_mul, add_zero]⟩
    have hCsep : (Polynomial.C (ι d₁)).Separable :=
      (Polynomial.separable_C (ι d₁)).mpr (isUnit_iff_ne_zero.mpr hιd₁)
    exact Polynomial.Separable.mul hCsep hQK_sep hcop
  have hQ_discr : Q.discr ≠ 0 := by
    have hlc : ι Q.leadingCoeff ≠ 0 := fun h0 ↦ by
      have hQ0 : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp (hι_inj (by simpa using h0))
      rw [hQ0, Polynomial.natDegree_zero] at hQ_pos; omega
    have hmap := (Polynomial.separable_map_iff_map_discr_ne_zero Q ι hlc).mp hQ_sep
    exact fun h0 ↦ hmap (by simp [h0])
  have hid_R : Polynomial.C d₂ * Q ^ M.card = Polynomial.C (d₁ ^ M.card) * P * S_poly := by
    apply Polynomial.map_injective ι hι_inj
    rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_C, map_pow, ← hQ_map, ← hS_map]
    change Polynomial.C (ι d₂) * (Polynomial.C (ι d₁) * QK) ^ M.card =
      Polynomial.C (ι d₁ ^ M.card) * PK * (Polynomial.C (ι d₂) * RK)
    rw [mul_pow, hRK, Polynomial.C_pow]
    ring
  refine ⟨Q, d₂, hQ_pos, hQ_discr, hd₂_ne, fun z y hdz hfy ↦ ?_⟩
  have hev := congrArg (fun p : Polynomial R ↦ (p.map (Polynomial.evalRingHom z)).eval y) hid_R
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.coe_evalRingHom] at hev
  have hP0 : (P.map (Polynomial.evalRingHom z)).eval y = 0 :=
    (eval_mvPolyToPolyX2 f z y).trans hfy
  rw [hP0, mul_zero, zero_mul] at hev
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev).resolve_left hdz)

private noncomputable def nonmonicCoeff (Q : Polynomial (Polynomial ℂ)) (E d i : ℕ) (w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range ((Q.coeff i).natDegree + 1), (Q.coeff i).coeff j * w ^ (E + d - i - j)

private noncomputable def nonmonicPoly (Q : Polynomial (Polynomial ℂ)) (E d : ℕ) (w : ℂ) :
    Polynomial ℂ :=
  ∑ i ∈ Finset.range (d + 1), Polynomial.C (nonmonicCoeff Q E d i w) * Polynomial.X ^ i

private lemma coeff_nonmonicPoly (Q : Polynomial (Polynomial ℂ)) (E d i : ℕ) (w : ℂ) :
    (nonmonicPoly Q E d w).coeff i = if i ≤ d then nonmonicCoeff Q E d i w else 0 := by
  rw [nonmonicPoly, finset_sum_coeff_local]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [Finset.mem_range]

private lemma nonmonicPoly_eq_C_mul_scaleRoots (Q : Polynomial (Polynomial ℂ)) (E : ℕ)
    (hE : ∀ i ≤ Q.natDegree, (Q.coeff i).natDegree ≤ E) {w : ℂ} (hw : w ≠ 0)
    (hlc : (Q.coeff Q.natDegree).eval w⁻¹ ≠ 0) :
    nonmonicPoly Q E Q.natDegree w =
      Polynomial.C (w ^ E) * ((Q.map (Polynomial.evalRingHom w⁻¹)).scaleRoots w) := by
  set d := Q.natDegree
  have hdeg_map : (Q.map (Polynomial.evalRingHom w⁻¹)).natDegree = d := by
    refine Polynomial.natDegree_map_of_leadingCoeff_ne_zero _ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.leadingCoeff]; exact hlc
  ext i
  rw [coeff_nonmonicPoly, Polynomial.coeff_C_mul, Polynomial.coeff_scaleRoots, hdeg_map,
    Polynomial.coeff_map, Polynomial.coe_evalRingHom]
  split_ifs with hi
  · rw [nonmonicCoeff, Polynomial.eval_eq_sum_range, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ (Q.coeff i).natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hE_i : (Q.coeff i).natDegree ≤ E := hE i hi
    have hpow : w ^ (E + d - i - j) = w ^ E * ((w⁻¹) ^ j * w ^ (d - i)) := by
      have h1 : w ^ (E + d - i) = w ^ E * w ^ (d - i) := by rw [← pow_add]; congr 1; omega
      have h2 : E + d - i = (E + d - i - j) + j := by omega
      conv_rhs => rw [mul_left_comm, ← h1, h2, pow_add, inv_pow]
      field_simp [pow_ne_zero j hw]
    rw [hpow]; ring
  · push Not at hi
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, Polynomial.eval_zero, zero_mul, mul_zero]

private lemma norm_invRoot_lt_of_gt_aux (N : ℕ+) {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : r⁻¹ ^ (N : ℕ) < ‖z‖) : ‖invRoot N z‖ < r := by
  have hz_ne : z ≠ 0 := norm_pos_iff.mp ((pow_pos (inv_pos.mpr hr) (N : ℕ)).trans hz)
  have hpow : ‖invRoot N z‖ ^ (N : ℕ) < r ^ (N : ℕ) := by
    rw [norm_invRoot_pow N hz_ne]
    calc ‖z‖⁻¹ < (r⁻¹ ^ (N : ℕ))⁻¹ := inv_strictAnti₀ (pow_pos (inv_pos.mpr hr) _) hz
      _ = r ^ (N : ℕ) := by rw [← inv_pow, inv_inv]
  exact lt_of_pow_lt_pow_left₀ (N : ℕ) hr.le hpow

private lemma exists_nonmonic_puiseux_covering {f : MvPolynomial (Fin 2) ℂ}
    (hf : 0 < MvPolynomial.degreeOf 1 f) :
    ∃ (M : ℝ) (d : ℕ) (N : ℕ+) (k : ℕ) (s : Fin d → PowerSeries ℂ) (r₀ : ℝ),
      0 < M ∧ 0 < r₀ ∧ (∀ i, (s i).OnOpenDisc r₀) ∧
      (∀ z : ℂ, M < ‖z‖ → ‖invRoot N z‖ < r₀) ∧
      (∀ z y : ℂ, M < ‖z‖ → MvPolynomial.eval ![z, y] f = 0 →
        ∃ i : Fin d,
          invRoot N z ^ k * (z⁻¹ * y) = PowerSeries.evalAt (A := ℂ) (s i) (invRoot N z)) := by
  obtain ⟨Q, c, hQ_pos, hQ_discr, hc_ne, hQ_vanish⟩ := exists_squarefree_poly_of_degreeOf_pos hf
  set d := Q.natDegree
  let E : ℕ := Finset.sup (Finset.range (d + 1)) (fun i ↦ (Q.coeff i).natDegree)
  have hE : ∀ i ≤ d, (Q.coeff i).natDegree ≤ E := fun i hi ↦
    Finset.le_sup (f := fun j ↦ (Q.coeff j).natDegree) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  set m_d := (Q.coeff d).natDegree
  have hm_d_le : m_d ≤ E := hE d le_rfl
  set a := E - m_d
  let u : ℂ × ℂ → ℂ := fun b ↦
    ∑ j ∈ Finset.range (m_d + 1), (Q.coeff d).coeff j * b.2 ^ (m_d - j)
  have hu_ana : AnalyticOnNhd ℂ u Set.univ := fun _ _ ↦
    Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.mul (analyticAt_snd.pow _)
  have hu0_val : u (0, 0) = (Q.coeff d).leadingCoeff := by
    dsimp only [u]
    rw [Finset.sum_eq_single m_d]
    · rw [Nat.sub_self, pow_zero, mul_one, Polynomial.leadingCoeff]
    · intro j hj hne
      have hj_lt : j < m_d := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hne
      rw [zero_pow (Nat.sub_ne_zero_of_lt hj_lt), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m_d)) hnot
  have hQd_ne : Q.coeff d ≠ 0 := fun h0 ↦ by
    have hQ0 : Q = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    have hd0 : d = 0 := by rw [show d = Q.natDegree from rfl, hQ0, Polynomial.natDegree_zero]
    omega
  have hu0_ne : u (0, 0) ≠ 0 := hu0_val ▸ Polynomial.leadingCoeff_ne_zero.mpr hQd_ne
  obtain ⟨R_u, hR_u_pos, hR_u_ne⟩ := Metric.eventually_nhds_iff.mp
    ((((hu_ana (0, 0) (Set.mem_univ _)).comp
      (analyticAt_const.prod analyticAt_id)).continuousAt).eventually_ne hu0_ne)
  obtain ⟨B_discr, hB_discr_pos, hdiscr_ne⟩ := exists_poly_eval_ne_zero_of_gt hQ_discr
  obtain ⟨B_c, -, hc_ne_gt⟩ := exists_poly_eval_ne_zero_of_gt hc_ne
  let R : ℝ := min R_u B_discr⁻¹
  have hR_pos : 0 < R := lt_min hR_u_pos (inv_pos.mpr hB_discr_pos)
  let R' : ℝ := min (R / 2) (1 / 2)
  have hR'_pos : 0 < R' := lt_min (half_pos hR_pos) (by norm_num)
  let n : ℕ := d.factorial
  have hn_pos : 0 < n := Nat.factorial_pos d
  have hn_ne : n ≠ 0 := Nat.factorial_ne_zero d
  have hR'_pow : R' ^ n ≤ R :=
    (pow_le_pow_of_le_one hR'_pos.le ((min_le_right _ _).trans (by norm_num)) hn_pos).trans
      (by rw [pow_one]; exact (min_le_left _ _).trans (half_le_self hR_pos.le))
  let U : Set ℂ := Metric.ball (0 : ℂ) 1
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_sc : SimplyConnectedSpace U :=
    ((convex_ball (0 : ℂ) 1).isSimplyConnected
      ⟨0, Metric.mem_ball_self one_pos⟩).simplyConnectedSpace
  let F : ℂ × ℂ → Polynomial ℂ := fun b ↦ nonmonicPoly Q E d b.2
  have hF_ana : ∀ i ≤ d,
      AnalyticOnNhd ℂ (fun b : ℂ × ℂ ↦ (F b).coeff i) (U ×ˢ Metric.ball 0 R) := fun i hi ↦ by
    have hfun : (fun b : ℂ × ℂ ↦ (F b).coeff i) = fun b : ℂ × ℂ ↦ nonmonicCoeff Q E d i b.2 := by
      ext b; simp [F, coeff_nonmonicPoly, hi]
    rw [hfun]
    exact Finset.analyticOnNhd_fun_sum _ fun _ _ ↦
      analyticOnNhd_const.mul (AnalyticOnNhd.pow (fun _ _ ↦ analyticAt_snd) _)
  have hu_ne_ball : ∀ b ∈ U ×ˢ Metric.ball (0 : ℂ) R, u b ≠ 0 := fun b hb ↦ by
    simpa [u] using hR_u_ne (lt_of_lt_of_le (Metric.mem_ball.mp hb.2) (min_le_left _ _))
  have hF_lc : ∀ b ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}), (F b).coeff d = b.2 ^ a * u b := by
    intro b _
    simp only [F, coeff_nonmonicPoly, le_refl, ↓reduceIte, nonmonicCoeff, u, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m_d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hexp : E + d - d - j = a + (m_d - j) := by omega
    rw [hexp, pow_add]; ring
  have hQd_eval_ne : ∀ b ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}),
      (Q.coeff d).eval b.2⁻¹ ≠ 0 := fun b hb h0 ↦ by
    have hw_ne : b.2 ≠ 0 := hb.2.2
    have hlc_zero : (F b).coeff d = 0 := by
      simp only [F, coeff_nonmonicPoly, le_refl, ↓reduceIte, nonmonicCoeff]
      have hsum : ∑ j ∈ Finset.range (m_d + 1), (Q.coeff d).coeff j * b.2 ^ (E + d - d - j) =
          b.2 ^ E * (Q.coeff d).eval b.2⁻¹ := by
        rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ m_d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hexp : E = (E + d - d - j) + j := by omega
        rw [mul_left_comm]
        congr 1
        conv_rhs => rw [hexp, pow_add, inv_pow]
        field_simp [pow_ne_zero j hw_ne]
      rw [hsum, h0, mul_zero]
    have hlc_val := hF_lc b hb
    rw [hlc_zero] at hlc_val
    exact mul_ne_zero (pow_ne_zero a hw_ne) (hu_ne_ball b ⟨hb.1, hb.2.1⟩) hlc_val.symm
  have hF_deg : ∀ b ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}), (F b).natDegree = d := fun b hb ↦ by
    have hw_ne : b.2 ≠ 0 := hb.2.2
    have hlc_eval := hQd_eval_ne b hb
    change (nonmonicPoly Q E d b.2).natDegree = d
    rw [nonmonicPoly_eq_C_mul_scaleRoots Q E hE hw_ne hlc_eval,
      Polynomial.natDegree_C_mul (pow_ne_zero E hw_ne), Polynomial.natDegree_scaleRoots,
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (by rw [Polynomial.coe_evalRingHom, Polynomial.leadingCoeff]; exact hlc_eval)]
  have hF_discr : ∀ b ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}), (F b).discr ≠ 0 := fun b hb ↦ by
    have hw_ne : b.2 ≠ 0 := hb.2.2
    have hw_R : ‖b.2‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hb.2.1
    have hgt_B : B_discr < ‖b.2⁻¹‖ := by
      rw [norm_inv]
      simpa using inv_strictAnti₀ (norm_pos_iff.mpr hw_ne) (lt_of_lt_of_le hw_R (min_le_right _ _))
    have hlc_eval := hQd_eval_ne b hb
    have hdeg_map : (Q.map (Polynomial.evalRingHom b.2⁻¹)).natDegree = d :=
      Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
        (by rw [Polynomial.coe_evalRingHom, Polynomial.leadingCoeff]; exact hlc_eval)
    change (nonmonicPoly Q E d b.2).discr ≠ 0
    rw [nonmonicPoly_eq_C_mul_scaleRoots Q E hE hw_ne hlc_eval,
      TauCeti.discr_C_mul (b.2 ^ E) (pow_ne_zero E hw_ne),
      Polynomial.discr_scaleRoots, Polynomial.discr_map_of_natDegree_eq _ hdeg_map]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero E hw_ne))
      (mul_ne_zero (pow_ne_zero _ hw_ne) (hdiscr_ne b.2⁻¹ hgt_B))
  obtain ⟨r, g, -, hg, hr⟩ :=
    TauCeti.Polynomial.exists_analyticOnNhd_nonmonic_powerSubstitution (E := ℂ) (U := U)
      (F := F) (u := u) (d := d) (n := n) (a := a) (R := R) (R' := R')
      hU_open hn_ne hR'_pow dvd_rfl hF_ana hF_deg hF_discr
      (hu_ana.mono (Set.subset_univ _)) hu_ne_ball hF_lc
  have hg_slice : ∀ i : Fin d, AnalyticAt ℂ (fun w : ℂ ↦ g i (0, w)) 0 := fun i ↦
    ((hg i).1 _ ⟨Metric.mem_ball_self one_pos, Metric.mem_ball_self hR'_pos⟩).comp
      (analyticAt_const.prod analyticAt_id)
  choose s rs hrs_pos hs_disc hs_eq using fun i ↦ analyticAt_to_powerSeries (hg_slice i)
  have : Nonempty (Fin d) := ⟨⟨0, hQ_pos⟩⟩
  let r₀ : ℝ := min R' (Finset.univ.inf' Finset.univ_nonempty rs)
  have hr₀_pos : 0 < r₀ :=
    lt_min hR'_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hrs_pos i)
  have hr₀_le_R' : r₀ ≤ R' := min_le_left _ _
  have hr₀_le_rs : ∀ i : Fin d, r₀ ≤ rs i := fun i ↦
    (min_le_right _ _).trans (Finset.inf'_le rs (Finset.mem_univ i))
  let N : ℕ+ := ⟨n, hn_pos⟩
  let M : ℝ := max (r₀⁻¹ ^ (N : ℕ)) B_c
  have hM_pos : 0 < M := lt_of_lt_of_le (pow_pos (inv_pos.mpr hr₀_pos) _) (le_max_left _ _)
  refine ⟨M, d, N, n * a, s, r₀, hM_pos, hr₀_pos, fun i ↦ (hs_disc i).mono (hr₀_le_rs i),
    fun z hz ↦ norm_invRoot_lt_of_gt_aux N hr₀_pos (lt_of_le_of_lt (le_max_left _ _) hz), ?_⟩
  intro z y hz hfy
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (hM_pos.trans hz)
  have hQ0 : (Q.map (Polynomial.evalRingHom z)).eval y = 0 :=
    hQ_vanish z y (hc_ne_gt z (lt_of_le_of_lt (le_max_right _ _) hz)) hfy
  let w : ℂ := invRoot N z
  have hw_lt : ‖w‖ < r₀ := norm_invRoot_lt_of_gt_aux N hr₀_pos (lt_of_le_of_lt (le_max_left _ _) hz)
  have hw_punct : ((0 : ℂ), w) ∈ U ×ˢ (Metric.ball (0 : ℂ) R' \ {0}) :=
    ⟨Metric.mem_ball_self one_pos,
      ⟨by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hw_lt hr₀_le_R',
        Set.mem_compl_singleton_iff.mpr (invRoot_ne_zero N z)⟩⟩
  have hw_pow : w ^ n = z⁻¹ := invRoot_pow N hz_ne
  have hzinv_punct : ((0 : ℂ), z⁻¹) ∈ U ×ˢ (Metric.ball (0 : ℂ) R \ {0}) := by
    refine ⟨Metric.mem_ball_self one_pos, ?_, Set.mem_compl_singleton_iff.mpr (inv_ne_zero hz_ne)⟩
    rw [Metric.mem_ball, dist_zero_right, ← hw_pow, norm_pow]
    exact (pow_lt_pow_left₀ hw_lt (norm_nonneg _) hn_ne).trans_le
      ((pow_le_pow_left₀ hr₀_pos.le hr₀_le_R' n).trans hR'_pow)
  have hlc_eval : (Q.coeff d).eval z ≠ 0 := by simpa [inv_inv] using hQd_eval_ne _ hzinv_punct
  have hdeg_map : (Q.map (Polynomial.evalRingHom z)).natDegree = d :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero _
      (by rw [Polynomial.coe_evalRingHom, Polynomial.leadingCoeff]; exact hlc_eval)
  have hF0 : (F (0, w ^ n)).eval (z⁻¹ * y) = 0 := by
    change (nonmonicPoly Q E d (w ^ n)).eval (z⁻¹ * y) = 0
    rw [hw_pow, nonmonicPoly_eq_C_mul_scaleRoots Q E hE (inv_ne_zero hz_ne)
      (by rw [inv_inv]; exact hlc_eval), inv_inv, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.scaleRoots_eval_mul, hdeg_map, hQ0, mul_zero, mul_zero]
  have hfac := (hr _ hw_punct).2
  rw [hfac, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod] at hF0
  have hcoeff_ne : (F (0, w ^ n)).coeff d ≠ 0 := by
    rw [hw_pow, hF_lc _ hzinv_punct]
    exact mul_ne_zero (pow_ne_zero a (inv_ne_zero hz_ne))
      (hu_ne_ball _ ⟨hzinv_punct.1, hzinv_punct.2.1⟩)
  obtain ⟨i, -, hi0⟩ := Finset.prod_eq_zero_iff.mp ((mul_eq_zero.mp hF0).resolve_left hcoeff_ne)
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi0
  refine ⟨i, ?_⟩
  have hw_rs : w ∈ Metric.ball (0 : ℂ) (rs i) := by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hw_lt (hr₀_le_rs i)
  rw [hs_eq i w hw_rs, (hg i).2 hw_punct, hi0]

private lemma powerSeries_shift_local {h : PowerSeries ℂ} {R : ℝ} (hh : h.OnOpenDisc R)
    {k : ℕ} (hk : ∀ j < k, PowerSeries.coeff j h = 0) :
    ∃ s : PowerSeries ℂ, s.OnOpenDisc R ∧ PowerSeries.coeff 0 s = PowerSeries.coeff k h ∧
      h = PowerSeries.X ^ k * s := by
  let s : PowerSeries ℂ := PowerSeries.mk (fun j ↦ PowerSeries.coeff (j + k) h)
  refine ⟨s, ?_, by simp [s], ?_⟩
  · rw [PowerSeries.onOpenDisc_iff]
    intro r hr hrR
    have hres : h.IsRestricted r := (PowerSeries.onOpenDisc_iff.mp hh) r hr hrR
    rw [PowerSeries.isRestricted_iff'] at hres ⊢
    have hsc := (hres.comp (Filter.tendsto_add_atTop_nat k)).mul_const (r ^ k)⁻¹
    rw [zero_mul] at hsc
    refine hsc.congr fun j ↦ ?_
    simp only [s, PowerSeries.coeff_mk, Function.comp_apply, pow_add]
    field_simp [pow_ne_zero k hr.ne']
  · ext m
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hm
    · simp [s, Nat.sub_add_cancel hm]
    · push Not at hm; exact hk m hm

private lemma evalAt_pow_X_aux (k : ℕ) (w : ℂ) :
    PowerSeries.evalAt ((PowerSeries.X : PowerSeries ℂ) ^ k) w = w ^ k := by
  induction k with
  | zero => simp [PowerSeries.evalAt_one]
  | succ k ih =>
    have h1 : (PowerSeries.X : PowerSeries ℂ).OnOpenDisc (‖w‖ + 1) := PowerSeries.onOpenDisc_X
    rw [pow_succ, PowerSeries.OnOpenDisc.evalAt_mul (h1.pow k) h1 (lt_add_one ‖w‖), ih,
      PowerSeries.evalAt_X, pow_succ]

private lemma exists_convergent_branch_of_bounded_seq {N : ℕ+} {k : ℕ} {s : PowerSeries ℂ}
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hs : s.OnOpenDisc r₀)
    {z y : ℕ → ℂ} (hz_norm : Tendsto (fun m ↦ ‖z m‖) atTop atTop)
    (hbdd : ∃ C : ℝ, ∀ m, ‖y m / z m‖ ≤ C)
    (heq : ∀ m, ‖invRoot N (z m)‖ < r₀ ∧ z m ≠ 0 ∧
      invRoot N (z m) ^ k * ((z m)⁻¹ * y m) =
        PowerSeries.evalAt (A := ℂ) s (invRoot N (z m))) :
    ∃ φ : TauCeti.puiseuxField ℂ, IsConvergentAtZero φ ∧ ∀ m, y m = branchEval φ (z m) := by
  obtain ⟨C, hC⟩ := hbdd
  have hcoeff_zero : ∀ j < k, PowerSeries.coeff j s = 0 := by
    by_contra hnot
    push Not at hnot
    classical
    let j₀ : ℕ := Nat.find hnot
    have hj₀ : j₀ < k ∧ PowerSeries.coeff j₀ s ≠ 0 := Nat.find_spec hnot
    have hj₀_lt : ∀ j < j₀, PowerSeries.coeff j s = 0 := fun j hj ↦ by
      by_contra hne; exact Nat.find_min hnot hj ⟨hj.trans hj₀.1, hne⟩
    obtain ⟨s', hs'_disc, hs'0, hfac⟩ := powerSeries_shift_local hs hj₀_lt
    have hw_lim : Tendsto (fun m ↦ invRoot N (z m)) atTop (𝓝 (0 : ℂ)) :=
      (tendsto_invRoot_cobounded N).comp (tendsto_norm_atTop_iff_cobounded.mp hz_norm)
    have hs'_lim : Tendsto (fun m ↦ ‖PowerSeries.evalAt (A := ℂ) s' (invRoot N (z m))‖)
        atTop (𝓝 ‖PowerSeries.coeff j₀ s‖) := by
      have hval : PowerSeries.evalAt (A := ℂ) s' 0 = PowerSeries.coeff j₀ s := by
        rw [PowerSeries.evalAt_at_zero, ← PowerSeries.coeff_zero_eq_constantCoeff, hs'0]; simp
      rw [← hval]
      exact ((evalAt_analyticOnNhd hr₀ hs'_disc 0
        (Metric.mem_ball_self hr₀)).continuousAt.tendsto.comp hw_lim).norm
    have hrhs_lim : Tendsto (fun m ↦ ‖invRoot N (z m)‖ ^ (k - j₀) * max C 0) atTop (𝓝 0) := by
      have hpow : Tendsto (fun m ↦ ‖invRoot N (z m)‖ ^ (k - j₀)) atTop (𝓝 0) := by
        simpa [zero_pow (Nat.sub_ne_zero_of_lt hj₀.1)] using (hw_lim.norm).pow (k - j₀)
      simpa using hpow.mul_const (max C 0)
    have hle : ∀ m, ‖PowerSeries.evalAt (A := ℂ) s' (invRoot N (z m))‖ ≤
        ‖invRoot N (z m)‖ ^ (k - j₀) * max C 0 := fun m ↦ by
      obtain ⟨hw_lt, -, hmeq⟩ := heq m
      rw [hfac, PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow j₀) hs'_disc hw_lt,
        evalAt_pow_X_aux] at hmeq
      rw [show invRoot N (z m) ^ k = invRoot N (z m) ^ j₀ * invRoot N (z m) ^ (k - j₀) by
        rw [← pow_add, Nat.add_sub_of_le hj₀.1.le], mul_assoc] at hmeq
      have hcancel := mul_left_cancel₀ (pow_ne_zero j₀ (invRoot_ne_zero N (z m))) hmeq
      rw [← hcancel, norm_mul, norm_pow, ← div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left ((hC m).trans (le_max_left _ _))
        (pow_nonneg (norm_nonneg _) _)
    exact hj₀.2 (norm_le_zero_iff.mp (le_of_tendsto_of_tendsto hs'_lim hrhs_lim
      (Eventually.of_forall hle)))
  obtain ⟨s', hs'_disc, -, hfac⟩ := powerSeries_shift_local hs hcoeff_zero
  let φ : TauCeti.puiseuxField ℂ :=
    TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ s')
  have hφ : IsConvergentAtZero φ :=
    (isConvergentAtZero_iff_onOpenDisc φ).mpr ⟨N, s', r₀, hr₀, hs'_disc, rfl⟩
  refine ⟨φ, hφ, fun m ↦ ?_⟩
  obtain ⟨hw_lt, hz_ne, hmeq⟩ := heq m
  rw [hfac, PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_X.pow k) hs'_disc hw_lt,
    evalAt_pow_X_aux] at hmeq
  have hcancel := mul_left_cancel₀ (pow_ne_zero k (invRoot_ne_zero N (z m))) hmeq
  rw [branchEval_def, evalAtInv_eq_evalAt hφ rfl, ← hcancel, mul_inv_cancel_left₀ hz_ne]

/-! ### Section 2: Theorem 1, Symmetry, Infinity Points, and Corollary -/

private lemma dist_branchPoint_eq_dist_branchTail (B₁ B₂ : SpaceInfinityBranch) (z : ℂ) :
    dist (branchPoint B₁ z) (branchPoint B₂ z) = dist (branchTail B₁ z) (branchTail B₂ z) := by
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp [PiLp.sub_apply]

/-- If `V(J)` has an infinity branch `Bbar` converging to `B`, then `V(J)` approaches `B`
(sufficiency direction of Theorem 1). -/
theorem approachesAt_of_exists_convergent_branch
    {J : Ideal (MvPolynomial (Fin 3) ℂ)} {B Bbar : SpaceInfinityBranch}
    (hJ : IsSpaceInfinityBranchOf J Bbar) (hconv : BranchesConverge B Bbar) :
    ApproachesAt J B := by
  obtain ⟨M, hM, hmem⟩ := (isSpaceInfinityBranchOf_iff J Bbar).mp hJ
  rw [approachesAt_iff]
  refine ⟨⟨spaceBranchCoords Bbar ((M + 1 : ℝ) : ℂ), hmem _ ?_⟩, ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  · refine squeeze_zero' (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
      ((branchesConverge_iff B Bbar).mp hconv)
    filter_upwards [eventually_cobounded_le_norm (E := ℂ) (M + 1)] with z hz
    rw [← dist_branchPoint_eq_dist_branchTail]
    exact Metric.infDist_le_dist_of_mem
      (mem_spaceCurveEuclidean.mpr (by simpa only [branchPoint_apply] using hmem z (by linarith)))

/-- If an algebraic space curve `V(J)` approaches `B`, then `V(J)` has an infinity branch `Bbar`
converging to `B` (necessity direction of Theorem 1). -/
theorem exists_convergent_branch_of_approachesAt
    {J : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hJ : IsAlgebraicSpaceCurve J) (happ : ApproachesAt J B) :
    ∃ Bbar : SpaceInfinityBranch, IsSpaceInfinityBranchOf J Bbar ∧ BranchesConverge B Bbar := by
  obtain ⟨-, -, ⟨p₁, hp₁_mem, hp₁_deg⟩, ⟨p₂, hp₂_mem, hp₂_deg⟩⟩ :=
    (isAlgebraicSpaceCurve_iff J).mp hJ
  obtain ⟨M₁, d₁, N₁, k₁, s₁, r₁, hM₁, hr₁, hs₁_disc, hr₁_inv, hcov₁⟩ :=
    exists_nonmonic_puiseux_covering hp₁_deg
  obtain ⟨M₂, d₂, N₂, k₂, s₂, r₂, hM₂, hr₂, hs₂_disc, hr₂_inv, hcov₂⟩ :=
    exists_nonmonic_puiseux_covering hp₂_deg
  obtain ⟨⟨q₀, hq₀⟩, hinf⟩ := (approachesAt_iff J B).mp happ
  have hne_e : (spaceCurveEuclidean J).Nonempty :=
    ⟨WithLp.toLp 2 q₀, mem_spaceCurveEuclidean.mpr hq₀⟩
  let z : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ)
  have hz_ne : ∀ m, z m ≠ 0 := fun m ↦ Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hz_norm : Tendsto (fun m ↦ ‖z m‖) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr
      fun m ↦ (Complex.norm_natCast (m + 1)).symm
  have hz_cob : Tendsto z atTop (cobounded ℂ) := tendsto_norm_atTop_iff_cobounded.mp hz_norm
  have hex_q : ∀ m : ℕ, ∃ q ∈ spaceCurveEuclidean J,
      dist (branchPoint B (z m)) q <
        Metric.infDist (branchPoint B (z m)) (spaceCurveEuclidean J) + ((m + 1 : ℕ) : ℝ)⁻¹ :=
    fun m ↦ (Metric.infDist_lt_iff hne_e).mp (lt_add_of_pos_right _ (inv_pos.mpr (by positivity)))
  choose qe hqe_mem hqe_dist using hex_q
  let q : ℕ → Fin 3 → ℂ := fun m i ↦ qe m i
  have hq_mem : ∀ m, q m ∈ spaceCurveLocus J := fun m ↦ mem_spaceCurveEuclidean.mp (hqe_mem m)
  have hdist_lim : Tendsto (fun m ↦ dist (branchPoint B (z m)) (qe m)) atTop (𝓝 0) := by
    have hinv_nat : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    have hrhs : Tendsto (fun m : ℕ ↦
        Metric.infDist (branchPoint B (z m)) (spaceCurveEuclidean J) + ((m + 1 : ℕ) : ℝ)⁻¹)
        atTop (𝓝 0) := by simpa using (hinf.comp hz_cob).add hinv_nat
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun m ↦ (hqe_dist m).le) hrhs
  have hcoord_lim : ∀ i : Fin 3,
      Tendsto (fun m ↦ q m i - spaceBranchCoords B (z m) i) atTop (𝓝 0) := fun i ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hdist_lim
    rw [dist_eq_norm, norm_sub_rev]
    simpa [q] using PiLp.norm_apply_le (branchPoint B (z m) - qe m) i
  have h0_lim : Tendsto (fun m ↦ q m 0 - z m) atTop (𝓝 0) := by simpa using hcoord_lim 0
  have h1_lim : Tendsto (fun m ↦ q m 1 - branchEval B.φ₂ (z m)) atTop (𝓝 0) := by
    simpa using hcoord_lim 1
  have h2_lim : Tendsto (fun m ↦ q m 2 - branchEval B.φ₃ (z m)) atTop (𝓝 0) := by
    simpa using hcoord_lim 2
  have hq0_re : Tendsto (fun m ↦ (q m 0).re) atTop atTop := by
    rw [tendsto_atTop]
    intro A
    filter_upwards [(tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).eventually
        (eventually_ge_atTop (A + 1)),
      (tendsto_zero_iff_norm_tendsto_zero.mp h0_lim).eventually (Iio_mem_nhds one_pos)]
      with m hmA hm1
    simp only [Function.comp_apply] at hmA
    have hre_diff : |(q m 0 - z m).re| ≤ ‖q m 0 - z m‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, show (z m).re = ((m + 1 : ℕ) : ℝ) by simp [z]] at hre_diff
    linarith [(abs_le.mp hre_diff).1]
  have hq0_norm : Tendsto (fun m ↦ ‖q m 0‖) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Complex.re_le_norm (q m 0)) hq0_re
  have hinv_lim : Tendsto (fun m ↦ (z m)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Function.comp_def, norm_inv] using tendsto_inv_atTop_zero.comp hz_norm
  have hq0_div : Tendsto (fun m ↦ q m 0 / z m) atTop (𝓝 1) := by
    refine (by simpa using tendsto_const_nhds.add (h0_lim.mul hinv_lim) :
        Tendsto (fun m ↦ 1 + (q m 0 - z m) * (z m)⁻¹) atTop (𝓝 1)).congr fun m ↦ ?_
    field_simp [hz_ne m]; ring
  have hratio_lim : ∀ (φ : TauCeti.puiseuxField ℂ) (hφ : IsConvergentAtZero φ)
      (y : ℕ → ℂ), Tendsto (fun m ↦ y m - branchEval φ (z m)) atTop (𝓝 0) →
      Tendsto (fun m ↦ y m / q m 0) atTop (𝓝 (puiseuxCoeff φ 0)) := fun φ hφ y hy_lim ↦ by
    have hy_div_z : Tendsto (fun m ↦ y m / z m) atTop (𝓝 (puiseuxCoeff φ 0)) := by
      have hsum : Tendsto (fun m ↦ (y m - branchEval φ (z m)) * (z m)⁻¹ + evalAtInv φ (z m))
          atTop (𝓝 (puiseuxCoeff φ 0)) := by
        simpa using (hy_lim.mul hinv_lim).add ((evalAtInv_tendsto_coeff_zero hφ).comp hz_cob)
      refine hsum.congr fun m ↦ ?_
      rw [branchEval_def]; field_simp [hz_ne m]; ring
    have hq_div := hy_div_z.div hq0_div one_ne_zero
    rw [div_one] at hq_div
    refine hq_div.congr' ?_
    filter_upwards [hq0_norm.eventually (eventually_gt_atTop 0)] with m hm
    dsimp only [Pi.div_apply]
    field_simp [hz_ne m, norm_pos_iff.mp hm]
  obtain ⟨m₀, hm₀⟩ :=
    eventually_atTop.mp (hq0_norm.eventually (eventually_gt_atTop (max M₁ M₂)))
  have hp₁_van : ∀ m, MvPolynomial.eval ![q m 0, q m 1] p₁ = 0 := fun m ↦ by
    have h := mem_spaceCurveLocus.mp (hq_mem m) _ hp₁_mem
    rw [MvPolynomial.eval_rename] at h
    rwa [show q m ∘ ![0, 1] = ![q m 0, q m 1] by ext k; fin_cases k <;> rfl] at h
  have hp₂_van : ∀ m, MvPolynomial.eval ![q m 0, q m 2] p₂ = 0 := fun m ↦ by
    have h := mem_spaceCurveLocus.mp (hq_mem m) _ hp₂_mem
    rw [MvPolynomial.eval_rename] at h
    rwa [show q m ∘ ![0, 2] = ![q m 0, q m 2] by ext k; fin_cases k <;> rfl] at h
  have hex_pair : ∀ k : ℕ, ∃ p : Fin d₁ × Fin d₂,
      invRoot N₁ (q (k + m₀) 0) ^ k₁ * ((q (k + m₀) 0)⁻¹ * q (k + m₀) 1) =
        PowerSeries.evalAt (A := ℂ) (s₁ p.1) (invRoot N₁ (q (k + m₀) 0)) ∧
      invRoot N₂ (q (k + m₀) 0) ^ k₂ * ((q (k + m₀) 0)⁻¹ * q (k + m₀) 2) =
        PowerSeries.evalAt (A := ℂ) (s₂ p.2) (invRoot N₂ (q (k + m₀) 0)) := fun k ↦ by
    have hgt := hm₀ (k + m₀) (Nat.le_add_left m₀ k)
    obtain ⟨i, hi⟩ := hcov₁ _ _ (lt_of_le_of_lt (le_max_left _ _) hgt) (hp₁_van (k + m₀))
    obtain ⟨j, hj⟩ := hcov₂ _ _ (lt_of_le_of_lt (le_max_right _ _) hgt) (hp₂_van (k + m₀))
    exact ⟨(i, j), hi, hj⟩
  choose idx hidx₁ hidx₂ using hex_pair
  obtain ⟨⟨i₀, j₀⟩, hinf_fiber⟩ := Finite.exists_infinite_fiber idx
  have hinf_set : {k : ℕ | idx k = (i₀, j₀)}.Infinite := Set.infinite_coe_iff.mp hinf_fiber
  let σ : ℕ → ℕ := Nat.nth (fun k ↦ idx k = (i₀, j₀))
  have hσ_mono : StrictMono σ := Nat.nth_strictMono hinf_set
  have hσ_mem : ∀ k, idx (σ k) = (i₀, j₀) := fun k ↦ Nat.nth_mem_of_infinite hinf_set k
  let τ : ℕ → ℕ := fun k ↦ σ k + m₀
  have hτ_tendsto : Tendsto τ atTop atTop :=
    (tendsto_add_atTop_nat m₀).comp hσ_mono.tendsto_atTop
  have hbdd_of_lim : ∀ (f : ℕ → ℂ) (L : ℂ), Tendsto f atTop (𝓝 L) →
      ∃ C : ℝ, ∀ k, ‖f k‖ ≤ C := fun f L hf ↦ by
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((hf.norm).eventually (Iio_mem_nhds (lt_add_one ‖L‖)))
    refine ⟨max (‖L‖ + 1) (∑ n ∈ Finset.range K, ‖f n‖), fun n ↦ ?_⟩
    by_cases hn : K ≤ n
    · exact (hK n hn).le.trans (le_max_left _ _)
    · exact (Finset.single_le_sum (f := fun m ↦ ‖f m‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (lt_of_not_ge hn))).trans (le_max_right _ _)
  obtain ⟨φbar₂, hconv₂, hbar₂⟩ := exists_convergent_branch_of_bounded_seq hr₁ (hs₁_disc i₀)
    (hq0_norm.comp hτ_tendsto)
    (hbdd_of_lim _ _ ((hratio_lim B.φ₂ B.hconv₂ (fun m ↦ q m 1) h1_lim).comp hτ_tendsto))
    (fun k ↦ by
      have hgt₁ := lt_of_le_of_lt (le_max_left _ _) (hm₀ (τ k) (Nat.le_add_left m₀ (σ k)))
      exact ⟨hr₁_inv _ hgt₁, norm_pos_iff.mp (hM₁.trans hgt₁),
        by simpa [τ, congrArg Prod.fst (hσ_mem k)] using hidx₁ (σ k)⟩)
  obtain ⟨φbar₃, hconv₃, hbar₃⟩ := exists_convergent_branch_of_bounded_seq hr₂ (hs₂_disc j₀)
    (hq0_norm.comp hτ_tendsto)
    (hbdd_of_lim _ _ ((hratio_lim B.φ₃ B.hconv₃ (fun m ↦ q m 2) h2_lim).comp hτ_tendsto))
    (fun k ↦ by
      have hgt₂ := lt_of_le_of_lt (le_max_right _ _) (hm₀ (τ k) (Nat.le_add_left m₀ (σ k)))
      exact ⟨hr₂_inv _ hgt₂, norm_pos_iff.mp (hM₂.trans hgt₂),
        by simpa [τ, congrArg Prod.snd (hσ_mem k)] using hidx₂ (σ k)⟩)
  let Bbar : SpaceInfinityBranch := ⟨φbar₂, φbar₃, hconv₂, hconv₃⟩
  have hcoords_eq : ∀ k, spaceBranchCoords Bbar (q (τ k) 0) = q (τ k) := fun k ↦ by
    ext idx; fin_cases idx
    · simp
    · simpa [Bbar] using (hbar₂ k).symm
    · simpa [Bbar] using (hbar₃ k).symm
  have hBbar_mem : IsSpaceInfinityBranchOf J Bbar := by
    rcases isSpaceInfinityBranchOf_or_eventually_not_mem J Bbar with h | ⟨M, -, hnot⟩
    · exact h
    · exfalso
      obtain ⟨k, hk⟩ := ((hq0_norm.comp hτ_tendsto).eventually (eventually_gt_atTop M)).exists
      exact hnot (q (τ k) 0) hk (by rw [hcoords_eq k]; exact hq_mem (τ k))
  have htrunc_eq : ∀ (φ φbar : TauCeti.puiseuxField ℂ) (hφ : IsConvergentAtZero φ)
      (hφbar : IsConvergentAtZero φbar) (y : ℕ → ℂ),
      Tendsto (fun m ↦ y m - branchEval φ (z m)) atTop (𝓝 0) →
      (∀ k, y (τ k) = branchEval φbar (q (τ k) 0)) →
      truncNonneg φ = truncNonneg φbar := fun φ φbar hφ hφbar y hy_lim hy_bar ↦ by
    obtain ⟨M_L, L, -, -, hLip⟩ := branchEval_lipschitz_rightHalfPlane hφbar
    have hsub_lip : Tendsto
        (fun k ↦ branchEval φbar (q (τ k) 0) - branchEval φbar (z (τ k))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hz_re : Tendsto (fun k ↦ (z (τ k)).re) atTop atTop :=
        ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).comp hτ_tendsto).congr
          fun k ↦ by simp [z]
      have h0_norm := (tendsto_zero_iff_norm_tendsto_zero.mp h0_lim).comp hτ_tendsto
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa using h0_norm.const_mul L)
      filter_upwards [(hq0_re.comp hτ_tendsto).eventually (eventually_gt_atTop M_L),
        hz_re.eventually (eventually_gt_atTop M_L)] with k hqre hzre
      exact hLip _ _ hqre hzre
    have hneg_y : Tendsto (fun k ↦ branchEval φ (z (τ k)) - y (τ k)) atTop (𝓝 0) := by
      simpa using (hy_lim.comp hτ_tendsto).neg
    have hdiff_lim : Tendsto
        (fun k ↦ branchEval φ (z (τ k)) - branchEval φbar (z (τ k))) atTop (𝓝 0) :=
      (by simpa using hneg_y.add hsub_lip :
          Tendsto (fun k ↦ (branchEval φ (z (τ k)) - y (τ k)) +
            (branchEval φbar (q (τ k) 0) - branchEval φbar (z (τ k)))) atTop (𝓝 0)).congr
        fun k ↦ by rw [hy_bar k]; ring
    exact tendsto_branchEval_sub_zero_of_seq hφ hφbar (hz_norm.comp hτ_tendsto) hdiff_lim
  exact ⟨Bbar, hBbar_mem, (remark_R_distance0_iff B Bbar).mpr
    ⟨htrunc_eq B.φ₂ Bbar.φ₂ B.hconv₂ Bbar.hconv₂ (fun m ↦ q m 1) h1_lim hbar₂,
      htrunc_eq B.φ₃ Bbar.φ₃ B.hconv₃ Bbar.hconv₃ (fun m ↦ q m 2) h2_lim hbar₃⟩⟩

/-- **Theorem 1**: an algebraic space curve `V(J)` approaches an infinity
branch `B` if and only if `V(J)` has an infinity branch `Bbar` converging to `B`. -/
theorem theorem_T_curvas_aprox
    {J : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hJ : IsAlgebraicSpaceCurve J) :
    ApproachesAt J B ↔
      ∃ Bbar : SpaceInfinityBranch, IsSpaceInfinityBranchOf J Bbar ∧ BranchesConverge B Bbar :=
  ⟨exists_convergent_branch_of_approachesAt hJ,
    fun ⟨_, hBbar, hconv⟩ ↦ approachesAt_of_exists_convergent_branch hBbar hconv⟩

/-- Approaching between two algebraic space curves is symmetric. -/
theorem curvesApproach_symm
    {I J : Ideal (MvPolynomial (Fin 3) ℂ)}
    (hI : IsAlgebraicSpaceCurve I) (hJ : IsAlgebraicSpaceCurve J) :
    CurvesApproach I J ↔ CurvesApproach J I := by
  constructor <;> intro h
  · obtain ⟨B, hBI, hBJ⟩ := (curvesApproach_iff I J).mp h
    obtain ⟨Bbar, hBbarJ, hconv⟩ := exists_convergent_branch_of_approachesAt hJ hBJ
    exact (curvesApproach_iff J I).mpr
      ⟨Bbar, hBbarJ, approachesAt_of_exists_convergent_branch hBI (branchesConverge_symm hconv)⟩
  · obtain ⟨B, hBJ, hBI⟩ := (curvesApproach_iff J I).mp h
    obtain ⟨Bbar, hBbarI, hconv⟩ := exists_convergent_branch_of_approachesAt hI hBI
    exact (curvesApproach_iff I J).mpr
      ⟨Bbar, hBbarI, approachesAt_of_exists_convergent_branch hBJ (branchesConverge_symm hconv)⟩

/-- The point at infinity `spaceInfinityPoint B` of any infinity branch of `V(I)` belongs to the
projective closure `projectiveClosure I ⊆ ℙ³(ℂ)`. -/
theorem spaceInfinityPoint_mem_projectiveClosure
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hB : IsSpaceInfinityBranchOf I B) :
    spaceInfinityPoint B ∈ projectiveClosure I := by
  obtain ⟨M, hM, hmem⟩ := (isSpaceInfinityBranchOf_iff I B).mp hB
  let z : ℕ → ℂ := fun m ↦ ((m + 1 : ℕ) : ℂ)
  have hz_norm : Tendsto (fun m ↦ ‖z m‖) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr
      fun m ↦ (Complex.norm_natCast (m + 1)).symm
  have hlim := (remark_R_definfinitybranch_projective_tendsto B).comp
    (tendsto_norm_atTop_iff_cobounded.mp hz_norm)
  have hev : ∀ᶠ m in atTop,
      Projectivization.mk ℂ ![1, branchEval B.φ₂ (z m) / z m, branchEval B.φ₃ (z m) / z m,
        (z m)⁻¹] (by intro h; have := congrFun h 0; simp at this) ∈ projectiveClosure I := by
    filter_upwards [hz_norm.eventually (eventually_gt_atTop M)] with m hm
    have hzm_ne : z m ≠ 0 := norm_pos_iff.mp (hM.trans hm)
    have hmk : Projectivization.mk ℂ ![1, branchEval B.φ₂ (z m) / z m,
          branchEval B.φ₃ (z m) / z m, (z m)⁻¹]
          (by intro h; have := congrFun h 0; simp at this) =
        Projectivization.mk ℂ ![spaceBranchCoords B (z m) 0, spaceBranchCoords B (z m) 1,
            spaceBranchCoords B (z m) 2, 1]
          (by intro h; have := congrFun h 3; simp at this) := by
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨(Units.mk0 (z m) hzm_ne)⁻¹, ?_⟩
      ext idx; simp only [spaceBranchCoords_zero, spaceBranchCoords_one, spaceBranchCoords_two]
      fin_cases idx
      · simp [Units.smul_def, smul_eq_mul, inv_mul_cancel₀ hzm_ne]
      · simp [Units.smul_def, smul_eq_mul, div_eq_inv_mul]
      · simp [Units.smul_def, smul_eq_mul, div_eq_inv_mul]
      · simp [Units.smul_def]
    exact hmk.symm ▸ mem_projectiveClosure_of_mem_spaceCurveLocus (hmem (z m) hm)
  exact (isClosed_projectiveClosure I).mem_of_tendsto hlim hev

/-- Two approaching curves share a common point at infinity `P ∈ C₁* ∩ C₂* ∩ {x₄ = 0}`. -/
theorem exists_common_infinityPoint_of_curvesApproach
    {I J : Ideal (MvPolynomial (Fin 3) ℂ)}
    (hJ : IsAlgebraicSpaceCurve J) (happ : CurvesApproach I J) :
    ∃ P : ℙ ℂ (Fin 4 → ℂ),
      P ∈ projectiveClosure I ∧ P ∈ projectiveClosure J ∧
      (∀ v ∈ P.submodule, v 3 = 0) := by
  obtain ⟨B, hBI, hBJ⟩ := (curvesApproach_iff I J).mp happ
  obtain ⟨Bbar, hBbarJ, hconv⟩ := exists_convergent_branch_of_approachesAt hJ hBJ
  refine ⟨spaceInfinityPoint B, spaceInfinityPoint_mem_projectiveClosure hBI, ?_, ?_⟩
  · rw [remark_R_distance0_same_infinityPoint hconv]
    exact spaceInfinityPoint_mem_projectiveClosure hBbarJ
  · intro v hv
    rw [spaceInfinityPoint_def, Projectivization.submodule_mk, Submodule.mem_span_singleton] at hv
    obtain ⟨c, rfl⟩ := hv
    simp

/-- **Corollary 1**: if two algebraic space curves `V(J₁)` and `V(J₂)`
both approach the same infinity branch `B`, then they have infinity branches `B₁` and `B₂`
converging to `B` and to each other, and `V(J₁)` and `V(J₂)` approach each other. -/
theorem corollary_C_approaching_curves
    {J₁ J₂ : Ideal (MvPolynomial (Fin 3) ℂ)} {B : SpaceInfinityBranch}
    (hJ₁ : IsAlgebraicSpaceCurve J₁) (hJ₂ : IsAlgebraicSpaceCurve J₂)
    (h1 : ApproachesAt J₁ B) (h2 : ApproachesAt J₂ B) :
    ∃ B₁ B₂ : SpaceInfinityBranch,
      IsSpaceInfinityBranchOf J₁ B₁ ∧ IsSpaceInfinityBranchOf J₂ B₂ ∧
      BranchesConverge B B₁ ∧ BranchesConverge B B₂ ∧
      BranchesConverge B₁ B₂ ∧ CurvesApproach J₁ J₂ ∧ CurvesApproach J₂ J₁ := by
  obtain ⟨B₁, hB₁, hconv₁⟩ := exists_convergent_branch_of_approachesAt hJ₁ h1
  obtain ⟨B₂, hB₂, hconv₂⟩ := exists_convergent_branch_of_approachesAt hJ₂ h2
  have hconv₁₂ : BranchesConverge B₁ B₂ :=
    branchesConverge_trans (branchesConverge_symm hconv₁) hconv₂
  exact ⟨B₁, B₂, hB₁, hB₂, hconv₁, hconv₂, hconv₁₂,
    (curvesApproach_iff J₁ J₂).mpr
      ⟨B₁, hB₁, approachesAt_of_exists_convergent_branch hB₂ hconv₁₂⟩,
    (curvesApproach_iff J₂ J₁).mpr
      ⟨B₂, hB₂, approachesAt_of_exists_convergent_branch hB₁ (branchesConverge_symm hconv₁₂)⟩⟩

/-! ### Section 3: Theorem 2 and Remark 4 -/

/-- **Theorem 2** (`SpacialCurves-Method.tex:380-399`): under a valid `x₃`-projection
`IsValidX3Projection I fp h₁ h₂` and `HasAllInfinityPointsStandard I`, a planar infinity branch
`Bp` (on which `h₂` is eventually nonzero) is an infinity branch of `V(fp)` if and only if it
lifts to a spatial infinity branch of `V(I)` with third coordinate
`r₃(z) = h₁(z, r₂(z)) / h₂(z, r₂(z))` for sufficiently large `‖z‖`. -/
theorem theorem_T_space_projected_branches
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {fp h₁ h₂ : MvPolynomial (Fin 2) ℂ}
    (hproj : IsValidX3Projection I fp h₁ h₂)
    (hstd : HasAllInfinityPointsStandard I)
    (Bp : PlaneInfinityBranch)
    (hden : ∀ᶠ z in cobounded ℂ, MvPolynomial.eval (planeBranchCoords Bp z) h₂ ≠ 0) :
    IsPlaneInfinityBranchOf fp Bp ↔
      ∃ (φ₃ : TauCeti.puiseuxField ℂ) (h₃ : IsConvergentAtZero φ₃),
        IsSpaceInfinityBranchOf I ⟨Bp.φ₂, φ₃, Bp.hconv₂, h₃⟩ ∧
          ∀ᶠ z in cobounded ℂ,
            branchEval φ₃ z =
              MvPolynomial.eval (planeBranchCoords Bp z) h₁ /
                MvPolynomial.eval (planeBranchCoords Bp z) h₂ := by
  constructor
  · exact fun hBp ↦ planeBranch_lift_to_space_with_eval hproj hstd hBp hden
  · rintro ⟨φ₃, h₃, hB, -⟩
    obtain ⟨hproj_fwd, -⟩ := (isValidX3Projection_iff I fp h₁ h₂).mp hproj
    obtain ⟨M, hM, hmem⟩ := (isSpaceInfinityBranchOf_iff I _).mp hB
    rw [isPlaneInfinityBranchOf_iff]
    exact ⟨M, hM, fun z hz ↦ by
      simpa [planeBranchCoords_def, spaceBranchCoords_def] using (hproj_fwd _ (hmem z hz)).1⟩

private lemma norm_coeff_prod_X_sub_C_le {B : ℝ} (hB : 0 ≤ B) (R : Multiset ℂ)
    (hR : ∀ r ∈ R, ‖r‖ ≤ B) :
    ∀ k : ℕ, ‖(R.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod.coeff k‖ ≤ (1 + B) ^ R.card := by
  induction R using Multiset.induction_on with
  | empty =>
    intro k
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    rw [Polynomial.coeff_one]; split_ifs <;> simp
  | cons a R ih =>
    intro k
    have ha : ‖a‖ ≤ B := hR a (Multiset.mem_cons_self a R)
    have ih' := ih fun r hr ↦ hR r (Multiset.mem_cons_of_mem hr)
    set g := (R.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', sub_mul,
      Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    have hXg : ‖(Polynomial.X * g).coeff k‖ ≤ (1 + B) ^ R.card := by
      cases k with
      | zero => rw [Polynomial.coeff_X_mul_zero, norm_zero]; positivity
      | succ k => rw [Polynomial.coeff_X_mul]; exact ih' k
    calc ‖(Polynomial.X * g).coeff k - a * g.coeff k‖
        ≤ ‖(Polynomial.X * g).coeff k‖ + ‖a * g.coeff k‖ :=
          norm_sub_le ((Polynomial.X * g).coeff k) (a * g.coeff k)
      _ = ‖(Polynomial.X * g).coeff k‖ + ‖a‖ * ‖g.coeff k‖ := by rw [norm_mul]
      _ ≤ (1 + B) ^ R.card + B * (1 + B) ^ R.card :=
        add_le_add hXg (mul_le_mul ha (ih' k) (norm_nonneg _) hB)
      _ = (1 + B) * (1 + B) ^ R.card := by ring

/-- **Remark 4 item 2**: under a valid `x₃`-projection
`IsValidX3Projection I fp h₁ h₂` with `HasAllInfinityPointsStandard I` and finitely many zeros of
`h₂` on `V(fp)`, the point `(0 : 1 : 0)` is not a point at infinity of the plane curve `V(fp)`,
i.e., the coefficient of `x₂ ^ fp.totalDegree` in `fp` is nonzero. -/
theorem remark_R_algoritmo_no_vertical_plane_inf
    {I : Ideal (MvPolynomial (Fin 3) ℂ)} {fp h₁ h₂ : MvPolynomial (Fin 2) ℂ}
    (hproj : IsValidX3Projection I fp h₁ h₂)
    (hstd : HasAllInfinityPointsStandard I)
    (hd : 0 < fp.totalDegree)
    (hdenFin : {p : Fin 2 → ℂ | p ∈ planeCurveLocus fp ∧ MvPolynomial.eval p h₂ = 0}.Finite) :
    fp.coeff (Finsupp.single (1 : Fin 2) fp.totalDegree) ≠ 0 := by
  intro hvert
  obtain ⟨-, hproj_lift⟩ := (isValidX3Projection_iff I fp h₁ h₂).mp hproj
  set d := fp.totalDegree
  let c : ℕ → ℂ → ℂ := fun j w ↦
    ∑ m ∈ fp.support.filter (fun m ↦ m 0 = j), fp.coeff m * w ^ (d - m 0 - m 1)
  let P : ℂ → Polynomial ℂ := fun w ↦
    ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j w) * Polynomial.X ^ j
  have hP_coeff : ∀ w j, (P w).coeff j = if j ≤ d then c j w else 0 := fun w j ↦ by
    dsimp only [P]; rw [finset_sum_coeff_local]
    simp only [Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_ite_eq]; simp [Finset.mem_range]
  have hP_eval : ∀ {w : ℂ}, w ≠ 0 → ∀ u : ℂ,
      (P w).eval u = w ^ d * MvPolynomial.eval ![u / w, w⁻¹] fp := fun {w} hw u ↦ by
    dsimp only [P]
    rw [← Polynomial.coe_evalRingHom, map_sum, MvPolynomial.eval_eq', Finset.mul_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, c, Finset.sum_mul]
    rw [show ∑ j ∈ Finset.range (d + 1), ∑ m ∈ fp.support.filter (fun m : Fin 2 →₀ ℕ ↦ m 0 = j),
          fp.coeff m * w ^ (d - m 0 - m 1) * u ^ j =
        ∑ j ∈ Finset.range (d + 1), ∑ m ∈ fp.support.filter (fun m : Fin 2 →₀ ℕ ↦ m 0 = j),
          fp.coeff m * w ^ (d - m 0 - m 1) * u ^ (m 0) from
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun m hm ↦ by
        rw [(Finset.mem_filter.mp hm).2], ← Finset.sum_biUnion]
    · have hunion : (Finset.range (d + 1)).biUnion
          (fun j ↦ fp.support.filter (fun m : Fin 2 →₀ ℕ ↦ m 0 = j)) = fp.support := by
        ext m; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
        exact ⟨fun ⟨_, _, hm, _⟩ ↦ hm,
          fun hm ↦ ⟨m 0, by have := fin2_sum_le_totalDegree hm; omega, hm, rfl⟩⟩
      rw [hunion]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hdeg := fin2_sum_le_totalDegree hm
      rw [Fin.prod_univ_two, show (![u / w, w⁻¹] : Fin 2 → ℂ) 0 = u / w from rfl,
        show (![u / w, w⁻¹] : Fin 2 → ℂ) 1 = w⁻¹ from rfl, div_pow, inv_pow]
      conv_rhs => rw [show d = (d - m 0 - m 1) + m 0 + m 1 by omega, pow_add, pow_add]
      field_simp [pow_ne_zero (m 0) hw, pow_ne_zero (m 1) hw]
    · intro i _ j _ hij; change Disjoint _ _; rw [Finset.disjoint_left]
      intro m hmi hmj
      exact hij ((Finset.mem_filter.mp hmi).2.symm.trans (Finset.mem_filter.mp hmj).2)
  have hc0 : c 0 0 = 0 := Finset.sum_eq_zero fun m hm ↦ by
    rw [Finset.mem_filter] at hm
    have hlt : m 0 + m 1 < d := (lt_or_eq_of_le (fin2_sum_le_totalDegree hm.1)).resolve_right
      fun heq ↦ (MvPolynomial.mem_support_iff.mp hm.1) (by
        have hs : m = Finsupp.single (1 : Fin 2) d := by
          ext k; fin_cases k
          · simp [hm.2]
          · change m 1 = (Finsupp.single (1 : Fin 2) d) 1; rw [Finsupp.single_eq_same]; omega
        exact hs ▸ hvert)
    rw [zero_pow (by omega), mul_zero]
  have hex_k : ∃ k₀ : ℕ, 1 ≤ k₀ ∧ k₀ ≤ d ∧ c k₀ 0 ≠ 0 := by
    have hfp_ne : fp ≠ 0 := by rintro rfl; simp [d] at hd
    obtain ⟨m, hm_supp, hm_deg⟩ := Finset.exists_mem_eq_sup fp.support
      (MvPolynomial.support_nonempty.mpr hfp_ne) (fun m : Fin 2 →₀ ℕ ↦ m.sum fun _ k ↦ k)
    have hm_sum : m 0 + m 1 = d := by
      rw [← show m.sum (fun _ k ↦ k) = m 0 + m 1 by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two], ← hm_deg]; rfl
    have hm0_pos : 1 ≤ m 0 := by
      by_contra h0
      exact (MvPolynomial.mem_support_iff.mp hm_supp) (by
        have hs : m = Finsupp.single (1 : Fin 2) d := by
          ext k; fin_cases k
          · simp; omega
          · change m 1 = (Finsupp.single (1 : Fin 2) d) 1; rw [Finsupp.single_eq_same]; omega
        exact hs ▸ hvert)
    refine ⟨m 0, hm0_pos, by omega, ?_⟩
    have hval : c (m 0) 0 = fp.coeff m := by
      dsimp only [c]; rw [Finset.sum_eq_single m]
      · rw [show d - m 0 - m 1 = 0 by omega, pow_zero, mul_one]
      · intro m' hm' hne; rw [Finset.mem_filter] at hm'
        have hlt' : m' 0 + m' 1 < d :=
          (lt_or_eq_of_le (fin2_sum_le_totalDegree hm'.1)).resolve_right fun heq ↦ hne (by
            ext k; fin_cases k
            · exact hm'.2
            · change m' 1 = m 1; omega)
        rw [zero_pow (by omega), mul_zero]
      · intro hnot
        have hmem : m ∈ fp.support.filter (fun m' : Fin 2 →₀ ℕ ↦ m' 0 = m 0) :=
          Finset.mem_filter.mpr ⟨hm_supp, rfl⟩
        exact absurd hmem hnot
    rw [hval]; exact MvPolynomial.mem_support_iff.mp hm_supp
  obtain ⟨k₀, hk₀_ge, hk₀_le, hck₀_ne⟩ := hex_k
  have hc_cont : ∀ j, Continuous (c j) := fun j ↦ by
    classical
    suffices ∀ s : Finset (Fin 2 →₀ ℕ),
        Continuous (fun w : ℂ ↦ ∑ m ∈ s, fp.coeff m * w ^ (d - m 0 - m 1)) from this _
    intro s; induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert m s hm ih =>
      rw [show (fun w : ℂ ↦ ∑ m' ∈ insert m s, fp.coeff m' * w ^ (d - m' 0 - m' 1)) =
          fun w : ℂ ↦ fp.coeff m * w ^ (d - m 0 - m 1) +
            ∑ m' ∈ s, fp.coeff m' * w ^ (d - m' 0 - m' 1) from
        funext fun _ ↦ Finset.sum_insert hm]
      exact (continuous_const.mul (continuous_pow _)).add ih
  have hsmall_root : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ < δ → ∃ u : ℂ, ‖u‖ < ε ∧ (P w).eval u = 0 := fun ε hε ↦ by
    have hpos : 0 < ‖c k₀ 0‖ / 2 := half_pos (norm_pos_iff.mpr hck₀_ne)
    have h1_ev : ∀ᶠ w in 𝓝 (0 : ℂ), ‖c k₀ 0‖ / 2 < ‖c k₀ w‖ :=
      ((hc_cont k₀).continuousAt.norm).eventually
        (Ioi_mem_nhds (half_lt_self (norm_pos_iff.mpr hck₀_ne)))
    have h2_ev : ∀ᶠ w in 𝓝 (0 : ℂ), ‖c 0 w‖ * (1 + ε⁻¹) ^ d < ‖c k₀ 0‖ / 2 :=
      (((hc_cont 0).continuousAt.norm).mul continuousAt_const).eventually
        (Iio_mem_nhds (by simpa [hc0] using hpos))
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.mp (h1_ev.and h2_ev)
    refine ⟨δ, hδ, fun w _ hw_lt ↦ ?_⟩
    obtain ⟨hck_gt, hc0_lt⟩ := hδ_prop (by simpa [dist_zero_right] using hw_lt)
    by_cases hc0w : c 0 w = 0
    · exact ⟨0, by simpa using hε, by
        rw [← Polynomial.coeff_zero_eq_eval_zero, hP_coeff w 0]; simpa using hc0w⟩
    · by_contra hno; push Not at hno
      let Q : Polynomial ℂ :=
        ∑ j ∈ Finset.range (d + 1), Polynomial.C (c j w) * Polynomial.X ^ (d - j)
      have hQ_coeff : ∀ r ≤ d, Q.coeff r = c (d - r) w := fun r hr ↦ by
        dsimp only [Q]; rw [finset_sum_coeff_local]; simp only [Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single (d - r)]
        · simp [Nat.sub_sub_self hr]
        · intro j hj hne
          have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp [show r ≠ d - j by omega]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      have hQ_deg : Q.natDegree = d := le_antisymm
        (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun r hr ↦ by
          dsimp only [Q]; rw [finset_sum_coeff_local]
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Polynomial.coeff_C_mul_X_pow]; simp [show r ≠ d - j by omega])
        (Polynomial.le_natDegree_of_ne_zero (by rw [hQ_coeff d le_rfl, Nat.sub_self]; exact hc0w))
      have hQ_lc : Q.leadingCoeff = c 0 w := by
        rw [Polynomial.leadingCoeff, hQ_deg, hQ_coeff d le_rfl, Nat.sub_self]
      have hQ_ne : Q ≠ 0 := fun h0 ↦ by
        rw [h0, Polynomial.leadingCoeff_zero] at hQ_lc; exact hc0w hQ_lc.symm
      have hQ_splits : Q.Splits := IsAlgClosed.splits Q
      have hQ_card : Q.roots.card = d := by
        rw [Polynomial.Splits.natDegree_eq_card_roots hQ_splits] at hQ_deg; exact hQ_deg
      have hroots_bdd : ∀ v ∈ Q.roots, ‖v‖ ≤ ε⁻¹ := fun v hv ↦ by
        have hQv : Q.eval v = 0 := (Polynomial.mem_roots hQ_ne).mp hv
        by_cases hv0 : v = 0
        · rw [hv0, norm_zero]; positivity
        · have hQP : Q.eval v = v ^ d * (P w).eval v⁻¹ := by
            change (Polynomial.evalRingHom v)
                (∑ j ∈ Finset.range (d + 1), Polynomial.C (c j w) * Polynomial.X ^ (d - j)) =
              v ^ d * (Polynomial.evalRingHom v⁻¹)
                (∑ j ∈ Finset.range (d + 1), Polynomial.C (c j w) * Polynomial.X ^ j)
            rw [map_sum, map_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X, inv_pow]
            conv_rhs => rw [show d = (d - j) + j by omega, pow_add]
            field_simp [pow_ne_zero j hv0]
          rw [hQP] at hQv
          have hv_ge : ε ≤ ‖v⁻¹‖ := by
            by_contra hlt; push Not at hlt
            exact hno v⁻¹ hlt ((mul_eq_zero.mp hQv).resolve_left (pow_ne_zero d hv0))
          rw [norm_inv] at hv_ge
          exact (le_inv_comm₀ hε (norm_pos_iff.mpr hv0)).mp hv_ge
      have hQ_ck : ‖c k₀ w‖ ≤ ‖c 0 w‖ * (1 + ε⁻¹) ^ d := by
        rw [← show Q.coeff (d - k₀) = c k₀ w by
          rw [hQ_coeff (d - k₀) (Nat.sub_le d k₀), Nat.sub_sub_self hk₀_le]]
        conv_lhs => rw [Polynomial.Splits.eq_prod_roots hQ_splits]
        rw [Polynomial.coeff_C_mul, hQ_lc, norm_mul]
        have hbd := norm_coeff_prod_X_sub_C_le (inv_nonneg.mpr hε.le) Q.roots hroots_bdd (d - k₀)
        rw [hQ_card] at hbd
        exact mul_le_mul_of_nonneg_left (by convert hbd) (norm_nonneg _)
      linarith
  let M_den : ℝ := (∑ p ∈ hdenFin.toFinset, ‖p 1‖) + 1
  have hM_den_pos : 0 < M_den :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have hex_seq : ∀ n : ℕ, ∃ (w u : ℂ), 0 < ‖w‖ ∧ ‖w‖ < M_den⁻¹ ∧
      ‖w‖ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ ∧ ‖u‖ < ((n + 1 : ℕ) : ℝ)⁻¹ ∧ (P w).eval u = 0 := fun n ↦ by
    have hε : 0 < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    obtain ⟨δ, hδ, hδ_root⟩ := hsmall_root _ hε
    let r : ℝ := min (δ / 2) (min (M_den⁻¹ / 2) ((n + 1 : ℕ) : ℝ)⁻¹)
    have hr_pos : 0 < r :=
      lt_min (half_pos hδ) (lt_min (half_pos (inv_pos.mpr hM_den_pos)) hε)
    have hr_norm : ‖(r : ℂ)‖ = r := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr_pos]
    obtain ⟨u, hu_lt, hPu⟩ := hδ_root (r : ℂ) (by rw [hr_norm]; exact hr_pos)
      (by rw [hr_norm]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ))
    refine ⟨(r : ℂ), u, ?_, ?_, ?_, hu_lt, hPu⟩
    · rw [hr_norm]; exact hr_pos
    · rw [hr_norm]
      exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
        (half_lt_self (inv_pos.mpr hM_den_pos))
    · rw [hr_norm]; exact (min_le_right _ _).trans (min_le_right _ _)
  choose w u hw_pos hw_M hw_le hu_lt hPu using hex_seq
  have hw_ne : ∀ n, w n ≠ 0 := fun n ↦ norm_pos_iff.mp (hw_pos n)
  have hfp_mem : ∀ n, ![u n / w n, (w n)⁻¹] ∈ planeCurveLocus fp := fun n ↦ by
    rw [mem_planeCurveLocus]
    have h := hP_eval (hw_ne n) (u n); rw [hPu n] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero d (hw_ne n))
  have hh₂_ne : ∀ n, MvPolynomial.eval ![u n / w n, (w n)⁻¹] h₂ ≠ 0 := fun n h0 ↦ by
    have hle : ‖(w n)⁻¹‖ ≤ ∑ p ∈ hdenFin.toFinset, ‖p 1‖ :=
      Finset.single_le_sum (f := fun p : Fin 2 → ℂ ↦ ‖p 1‖) (fun _ _ ↦ norm_nonneg _)
        (hdenFin.mem_toFinset.mpr ⟨hfp_mem n, h0⟩)
    have hgt : M_den < ‖(w n)⁻¹‖ := by
      rw [norm_inv]; simpa using inv_strictAnti₀ (hw_pos n) (hw_M n)
    linarith
  let x₃ : ℕ → ℂ := fun n ↦
    MvPolynomial.eval ![u n / w n, (w n)⁻¹] h₁ / MvPolynomial.eval ![u n / w n, (w n)⁻¹] h₂
  have hx_mem : ∀ n, ![u n / w n, (w n)⁻¹, x₃ n] ∈ spaceCurveLocus I := fun n ↦ by
    have h01 : (![(![u n / w n, (w n)⁻¹, x₃ n] : Fin 3 → ℂ) 0,
        (![u n / w n, (w n)⁻¹, x₃ n] : Fin 3 → ℂ) 1] : Fin 2 → ℂ) = ![u n / w n, (w n)⁻¹] := by
      ext k; fin_cases k <;> rfl
    refine hproj_lift ![u n / w n, (w n)⁻¹, x₃ n] (h01 ▸ hfp_mem n) (h01 ▸ hh₂_ne n) ?_
    rw [h01]; exact sub_eq_zero.mpr (mul_div_cancel₀ _ (hh₂_ne n))
  let qv : ℕ → Fin 4 → ℂ := fun n ↦ ![u n, 1, w n * x₃ n, w n]
  have hqv_ge : ∀ n, (1 : ℝ) ≤ ‖qv n‖ := fun n ↦ by simpa [qv] using norm_le_pi_norm (qv n) 1
  have hqv_pos : ∀ n, 0 < ‖qv n‖ := fun n ↦ lt_of_lt_of_le one_pos (hqv_ge n)
  let vn : ℕ → Fin 4 → ℂ := fun n ↦ ((‖qv n‖ : ℝ) : ℂ)⁻¹ • qv n
  have hvn_sphere : ∀ n, vn n ∈ Metric.sphere (0 : Fin 4 → ℂ) 1 := fun n ↦ by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hqv_pos n), inv_mul_cancel₀ (hqv_pos n).ne']
  have hvn_ne : ∀ n, vn n ≠ 0 := fun n h ↦ by
    have h1 : ‖vn n‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hvn_sphere n
    rw [h, norm_zero] at h1; norm_num at h1
  have hvn_proj : ∀ n, Projectivization.mk ℂ (vn n) (hvn_ne n) ∈ projectiveClosure I := fun n ↦ by
    have hmk : Projectivization.mk ℂ (vn n) (hvn_ne n) =
        Projectivization.mk ℂ ![u n / w n, (w n)⁻¹, x₃ n, 1]
          (by intro h; have := congrFun h 3; simp at this) := by
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (((‖qv n‖ : ℝ) : ℂ)⁻¹ * w n)
        (mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (hqv_pos n).ne')) (hw_ne n)), ?_⟩
      ext idx; fin_cases idx
      · simp [Units.smul_def, vn, qv, mul_assoc, mul_div_cancel₀ _ (hw_ne n)]
      · simp [Units.smul_def, vn, qv, mul_assoc, mul_inv_cancel₀ (hw_ne n)]
      · simp [Units.smul_def, vn, qv, mul_assoc]
      · simp [Units.smul_def, vn, qv]
    rw [hmk]; exact mem_projectiveClosure_of_mem_spaceCurveLocus (hx_mem n)
  obtain ⟨v, hv_sphere, φ, hφ_mono, hv_lim⟩ :=
    (isCompact_sphere (0 : Fin 4 → ℂ) 1).tendsto_subseq hvn_sphere
  have hv_ne : v ≠ 0 := fun h ↦ by
    have h1 : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv_sphere
    rw [h, norm_zero] at h1; norm_num at h1
  have hinv_lim : Tendsto (fun k : ℕ ↦ (((φ k + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).comp hφ_mono.tendsto_atTop
  have hcoord_zero : ∀ i : Fin 4, (∀ n, ‖qv n i‖ ≤ ((n + 1 : ℕ) : ℝ)⁻¹) → v i = 0 := fun i hi ↦ by
    refine tendsto_nhds_unique ((tendsto_pi_nhds.mp hv_lim) i) ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hinv_lim
    change ‖((‖qv (φ k)‖ : ℝ) : ℂ)⁻¹ * qv (φ k) i‖ ≤ _
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hqv_pos _)]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ (hqv_ge _)) (norm_nonneg _)).trans
      (by rw [one_mul]; exact hi (φ k))
  have hproj_lim : Tendsto (fun k ↦ Projectivization.mk ℂ (vn (φ k)) (hvn_ne (φ k)))
      atTop (𝓝 (Projectivization.mk ℂ v hv_ne)) := by
    have hsub : Tendsto (fun k ↦ (⟨vn (φ k), hvn_ne (φ k)⟩ : {w : Fin 4 → ℂ // w ≠ 0}))
        atTop (𝓝 ⟨v, hv_ne⟩) := tendsto_subtype_rng.mpr hv_lim
    simpa [Function.comp_def, Projectivization.mk'_eq_mk] using
      (Projectivization.continuous_mk' (K := ℂ) (V := Fin 4 → ℂ)).continuousAt.tendsto.comp hsub
  have hv_mem : Projectivization.mk ℂ v hv_ne ∈ projectiveClosure I :=
    (isClosed_projectiveClosure I).mem_of_tendsto hproj_lim
      (Eventually.of_forall fun k ↦ hvn_proj (φ k))
  exact (hasAllInfinityPointsStandard_iff I).mp hstd _ hv_mem v
    (by rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v) hv_ne
    (hcoord_zero 3 fun n ↦ hw_le n) (hcoord_zero 0 fun n ↦ (hu_lt n).le)

end Papers.arxiv_2503_03390
