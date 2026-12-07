module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.Defs
public import PaperLib.Combinatorics.Graph.Symanzik

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tropical Approximation and Weight Factor Bounds

Formalizes Section 2.4 (`feynsamp.tex:201-234`) of `feynsamp.tex`
(`arXiv:2504.09613v2`) under standard Lean axioms.

## Main declarations

- General tropical bounds: `monomialEval`, `tropicalApprox`, `minCoeff`,
  `tropicalApprox_mul_le_eval`, `eval_le_sum_coeff_mul_tropicalApprox`.
- Symanzik bounds: `firstSymanzikTrop`, `firstSymanzikTrop_eq_sup_spanningTrees`,
  `inv_spanningTreeCount_le_firstSymanzikTrop_div`, `secondSymanzikTrop`,
  `support_secondSymanzikMvPoly`, `coeff_secondSymanzikMvPoly_pos`,
  `secondSymanzikTrop_eq_max_terms`, `secondSymanzikMinScale`,
  `secondSymanzikMinScale_mul_trop_le`.
- Weight factor `W` & `W_max`: `tropWeight`, `symanzikQuot`, `symanzikTropQuot`, `symanzikWeight`,
  `weightBound`, `tropWeight_le_weightBound`, `symanzikWeight_le_weightBound`,
  `exists_weightBound_both_cases_banana`.

## Source correspondence
Section 2.4 (`feynsamp.tex:201-234`): general polynomial bounds (`208-209`), Symanzik tropical
quotients (`211-222`), and the piecewise bound `W ≤ W_max` (`230-232`).

## Formalization notes
None.
-/

public section

namespace Papers.arxiv_2504_09613

open Set
open scoped Graph

/-! ### 1. General Tropical Approximation of Multivariate Polynomials -/

section TropicalApprox
variable {β : Type*}

/-- Evaluation of a monomial exponent vector `m : β →₀ ℕ` at `x : β → ℝ`. -/
noncomputable def monomialEval (x : β → ℝ) (m : β →₀ ℕ) : ℝ := m.prod fun j k ↦ (x j) ^ k
/-- Unfolding characterization of `monomialEval`. -/
theorem monomialEval_def (x : β → ℝ) (m : β →₀ ℕ) :
    monomialEval x m = m.prod fun j k ↦ (x j) ^ k := by rw [monomialEval]
/-- Monomial evaluations are nonnegative when all coordinates are nonnegative. -/
theorem monomialEval_nonneg {x : β → ℝ} (hx : ∀ j, 0 ≤ x j) (m : β →₀ ℕ) : 0 ≤ monomialEval x m :=
  monomialEval_def x m ▸ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx j) (m j)
/-- Monomial evaluations are strictly positive when all coordinates are strictly positive. -/
theorem monomialEval_pos {x : β → ℝ} (hx : ∀ j, 0 < x j) (m : β →₀ ℕ) : 0 < monomialEval x m :=
  monomialEval_def x m ▸ Finset.prod_pos fun j _ ↦ pow_pos (hx j) (m j)
/-- `monomialEval x m` equals `MvPolynomial.eval x (MvPolynomial.monomial m 1)`. -/
theorem monomialEval_eq_eval_monomial (x : β → ℝ) (m : β →₀ ℕ) :
    monomialEval x m = MvPolynomial.eval x (MvPolynomial.monomial m 1) := by
  rw [monomialEval_def, MvPolynomial.eval_monomial, one_mul]

/-- Tropical approximation `p^tr(x) = max_{m ∈ supp p} ∏_j x_j^{m_j}` (and `0` if `p = 0`). -/
noncomputable def tropicalApprox (p : MvPolynomial β ℝ) (x : β → ℝ) : ℝ :=
  if h : p.support.Nonempty then p.support.sup' h (monomialEval x) else 0
/-- Unfolding characterization of `tropicalApprox`. -/
theorem tropicalApprox_def (p : MvPolynomial β ℝ) (x : β → ℝ) : tropicalApprox p x =
    if h : p.support.Nonempty then p.support.sup' h (monomialEval x) else 0 := by
  rw [tropicalApprox]
/-- Characterization of `tropicalApprox` when `p` has nonempty support. -/
theorem tropicalApprox_of_nonempty {p : MvPolynomial β ℝ} (hp : p.support.Nonempty) (x : β → ℝ) :
    tropicalApprox p x = p.support.sup' hp (monomialEval x) := by
  rw [tropicalApprox_def]; split_ifs; rfl
private lemma tropicalApprox_nonneg_on {E : Set β} {p : MvPolynomial β ℝ}
    (hp : ∀ m ∈ p.support, ∀ e ∈ m.support, e ∈ E) {x : β → ℝ} (hx : ∀ e ∈ E, 0 ≤ x e) :
    0 ≤ tropicalApprox p x := by
  rw [tropicalApprox_def]; split_ifs with hne
  · refine le_trans ?_ (Finset.le_sup' _ hne.choose_spec); rw [monomialEval_def]
    exact Finset.prod_nonneg fun e he ↦ pow_nonneg (hx e (hp _ hne.choose_spec e he)) _
  · exact le_rfl
private lemma tropicalApprox_pos_on {E : Set β} {p : MvPolynomial β ℝ} (hne : p.support.Nonempty)
    (hp : ∀ m ∈ p.support, ∀ e ∈ m.support, e ∈ E) {x : β → ℝ} (hx : ∀ e ∈ E, 0 < x e) :
    0 < tropicalApprox p x := by
  rw [tropicalApprox_of_nonempty hne]
  refine lt_of_lt_of_le ?_ (Finset.le_sup' _ hne.choose_spec); rw [monomialEval_def]
  exact Finset.prod_pos fun e he ↦ pow_pos (hx e (hp _ hne.choose_spec e he)) _
/-- Tropical approximations are nonnegative when all coordinates are nonnegative. -/
theorem tropicalApprox_nonneg (p : MvPolynomial β ℝ) {x : β → ℝ} (hx : ∀ j, 0 ≤ x j) :
    0 ≤ tropicalApprox p x :=
  tropicalApprox_nonneg_on (E := Set.univ) (fun _ _ _ _ ↦ Set.mem_univ _) fun e _ ↦ hx e
/-- Tropical approximations are strictly positive for nonzero polynomials at positive points. -/
theorem tropicalApprox_pos {p : MvPolynomial β ℝ} (hp : p.support.Nonempty) {x : β → ℝ}
    (hx : ∀ j, 0 < x j) : 0 < tropicalApprox p x :=
  tropicalApprox_pos_on (E := Set.univ) hp (fun _ _ _ _ ↦ Set.mem_univ _) fun e _ ↦ hx e

/-- Minimal coefficient `a_min` over `p.support` (and `0` if `p = 0`). -/
noncomputable def minCoeff (p : MvPolynomial β ℝ) : ℝ :=
  if h : p.support.Nonempty then p.support.inf' h (fun m ↦ p.coeff m) else 0
/-- Unfolding characterization of `minCoeff`. -/
theorem minCoeff_def (p : MvPolynomial β ℝ) : minCoeff p =
    if h : p.support.Nonempty then p.support.inf' h (fun m ↦ p.coeff m) else 0 := by rw [minCoeff]
/-- `minCoeff p` is strictly positive when `p ≠ 0` has strictly positive support coefficients. -/
theorem minCoeff_pos_of_pos {p : MvPolynomial β ℝ} (hp : p.support.Nonempty)
    (hcoeff : ∀ m ∈ p.support, 0 < p.coeff m) : 0 < minCoeff p := by
  rw [minCoeff_def]; split_ifs; exact (Finset.lt_inf'_iff hp).mpr hcoeff
/-- `minCoeff p` bounds every coefficient in `p.support` from below. -/
theorem minCoeff_le_coeff {p : MvPolynomial β ℝ} {m : β →₀ ℕ} (hm : m ∈ p.support) :
    minCoeff p ≤ p.coeff m := by
  rw [minCoeff_def]; split_ifs with h <;> [exact Finset.inf'_le _ hm; exact absurd ⟨m, hm⟩ h]
private lemma minCoeff_eq_of_forall_eq {p : MvPolynomial β ℝ} (hp : p.support.Nonempty) {c : ℝ}
    (hc : ∀ m ∈ p.support, p.coeff m = c) : minCoeff p = c := by
  rw [minCoeff_def]; split_ifs
  exact le_antisymm ((Finset.inf'_le _ hp.choose_spec).trans_eq (hc _ hp.choose_spec))
    (Finset.le_inf' hp _ fun m hm ↦ (hc m hm).ge)
private lemma eval_eq_sum_monomialEval (p : MvPolynomial β ℝ) (x : β → ℝ) :
    MvPolynomial.eval x p = ∑ m ∈ p.support, p.coeff m * monomialEval x m := by
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]; simp only [MvPolynomial.eval_monomial, monomialEval_def]
private lemma tropicalApprox_mul_le_eval_on {E : Set β} {p : MvPolynomial β ℝ}
    (hp : p.support.Nonempty) (hsup : ∀ m ∈ p.support, ∀ e ∈ m.support, e ∈ E)
    (hcoeff : ∀ m ∈ p.support, 0 ≤ p.coeff m) {x : β → ℝ} (hx : ∀ e ∈ E, 0 ≤ x e) :
    minCoeff p * tropicalApprox p x ≤ MvPolynomial.eval x p := by
  have hm : ∀ m ∈ p.support, 0 ≤ monomialEval x m := fun m hm ↦ monomialEval_def x m ▸
    Finset.prod_nonneg fun e he ↦ pow_nonneg (hx e (hsup m hm e he)) _
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_mem_eq_sup' hp (monomialEval x)
  rw [tropicalApprox_of_nonempty hp, eval_eq_sum_monomialEval, hmax]
  exact (mul_le_mul_of_nonneg_right (minCoeff_le_coeff hm₀) (hm m₀ hm₀)).trans
    (Finset.single_le_sum (fun m h ↦ mul_nonneg (hcoeff m h) (hm m h)) hm₀)
/-- Lower bound `a_min * p^tr(x) ≤ p(x)` for polynomials with nonnegative support coefficients. -/
theorem tropicalApprox_mul_le_eval {p : MvPolynomial β ℝ} (hp : p.support.Nonempty)
    (hcoeff : ∀ m ∈ p.support, 0 ≤ p.coeff m) {x : β → ℝ} (hx : ∀ j, 0 ≤ x j) :
    minCoeff p * tropicalApprox p x ≤ MvPolynomial.eval x p :=
  tropicalApprox_mul_le_eval_on hp (fun _ _ _ _ ↦ Set.mem_univ _) hcoeff fun e _ ↦ hx e
/-- Upper bound `p(x) ≤ (∑_{m ∈ supp p} a_m) * p^tr(x)` for nonnegative coefficients. -/
theorem eval_le_sum_coeff_mul_tropicalApprox {p : MvPolynomial β ℝ}
    (hcoeff : ∀ m ∈ p.support, 0 ≤ p.coeff m) (x : β → ℝ) :
    MvPolynomial.eval x p ≤ (∑ m ∈ p.support, p.coeff m) * tropicalApprox p x := by
  rw [eval_eq_sum_monomialEval]; by_cases hp : p.support.Nonempty
  · rw [Finset.sum_mul, tropicalApprox_of_nonempty hp]
    exact Finset.sum_le_sum fun m hm ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' (monomialEval x) hm) (hcoeff m hm)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hp]; simp

end TropicalApprox

/-! ### 2. Tropical Symanzik Polynomials and Ratios -/

section SymanzikTrop
variable {α β : Type*}

private lemma finsum_single_ne_zero_iff {S : Set β} (hS : S.Finite) {e : β} :
    (∑ᶠ f ∈ S, Finsupp.single f 1) e ≠ 0 ↔ e ∈ S := by
  classical
  rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_apply']
  simp [Finsupp.single_apply, Finset.sum_ite_eq', hS.mem_toFinset]
private lemma X_eq_monomial (e : β) :
    (MvPolynomial.X e : MvPolynomial β ℝ) = MvPolynomial.monomial (Finsupp.single e 1) 1 := by
  rw [← pow_one (MvPolynomial.X e : MvPolynomial β ℝ), MvPolynomial.X_pow_eq_monomial]
private lemma finprod_X_eq_monomial (S : Set β) (hS : S.Finite) :
    ∏ᶠ e ∈ S, (MvPolynomial.X e : MvPolynomial β ℝ) =
      MvPolynomial.monomial (∑ᶠ e ∈ S, Finsupp.single e 1) 1 := by
  classical
  rw [finprod_mem_eq_finite_toFinset_prod _ hS, finsum_mem_eq_finite_toFinset_sum _ hS]
  induction hS.toFinset using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      X_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
private lemma monomialEval_sum_finsupp_single (S : Set β) (hS : S.Finite) (x : β → ℝ) :
    monomialEval x (∑ᶠ e ∈ S, Finsupp.single e 1) = ∏ᶠ e ∈ S, x e := by
  rw [monomialEval_eq_eval_monomial, ← finprod_X_eq_monomial S hS]
  simp [finprod_mem_eq_finite_toFinset_prod _ hS]

/-- Tropical approximation `U^tr(x)` of the first Symanzik polynomial `U_G(x)`. -/
noncomputable def firstSymanzikTrop (G : Graph α β) (x : β → ℝ) : ℝ :=
  tropicalApprox (G.firstSymanzikMvPoly : MvPolynomial β ℝ) x
/-- Unfolding characterization of `firstSymanzikTrop`. -/
theorem firstSymanzikTrop_def (G : Graph α β) (x : β → ℝ) : firstSymanzikTrop G x =
    tropicalApprox (G.firstSymanzikMvPoly : MvPolynomial β ℝ) x := by rw [firstSymanzikTrop]
private lemma supportedOn_firstSymanzikMvPoly (G : Graph α β) [Finite E(G)] {m : β →₀ ℕ}
    (hm : m ∈ (G.firstSymanzikMvPoly : MvPolynomial β ℝ).support) {e : β} (he : e ∈ m.support) :
    e ∈ E(G) := by
  rw [← Finset.mem_coe, G.support_firstSymanzikMvPoly] at hm; obtain ⟨T, _, rfl⟩ := hm
  exact ((finsum_single_ne_zero_iff ((Set.toFinite E(G)).sdiff (t := T))).mp
    (Finsupp.mem_support_iff.mp he)).1
/-- `firstSymanzikTrop G x` equals the maximum of `∏_{e ∈ E(G) \ T} x_e` over spanning trees. -/
theorem firstSymanzikTrop_eq_sup_spanningTrees (G : Graph α β) [Finite E(G)]
    (hT : G.spanningTreeSets.Nonempty) (x : β → ℝ) : firstSymanzikTrop G x =
      G.finite_spanningTreeSets.toFinset.sup'
        (G.finite_spanningTreeSets.toFinset_nonempty.mpr hT) (fun T ↦ ∏ᶠ e ∈ E(G) \ T, x e) := by
  classical
  have hsupp : (G.firstSymanzikMvPoly : MvPolynomial β ℝ).support =
      G.finite_spanningTreeSets.toFinset.image fun T ↦ ∑ᶠ e ∈ E(G) \ T, Finsupp.single e 1 := by
    ext m; rw [← Finset.mem_coe, G.support_firstSymanzikMvPoly, Set.mem_ofPred_eq]
    simp [G.finite_spanningTreeSets.mem_toFinset, eq_comm]
  have hne : (G.firstSymanzikMvPoly : MvPolynomial β ℝ).support.Nonempty := ⟨_, hsupp ▸
    Finset.mem_image_of_mem _ (G.finite_spanningTreeSets.mem_toFinset.mpr hT.some_mem)⟩
  rw [firstSymanzikTrop_def, tropicalApprox_of_nonempty hne, Finset.sup'_congr hne hsupp
    (fun _ _ ↦ rfl), Finset.sup'_image]
  exact Finset.sup'_congr _ rfl fun T _ ↦
    monomialEval_sum_finsupp_single (E(G) \ T) ((Set.toFinite E(G)).sdiff (t := T)) x
/-- `firstSymanzikTrop G x` is nonnegative when `x_e ≥ 0` on `E(G)`. -/
theorem firstSymanzikTrop_nonneg (G : Graph α β) [Finite E(G)] {x : β → ℝ}
    (hx : ∀ e ∈ E(G), 0 ≤ x e) : 0 ≤ firstSymanzikTrop G x := firstSymanzikTrop_def G x ▸
  tropicalApprox_nonneg_on (fun _ hm _ he ↦ supportedOn_firstSymanzikMvPoly G hm he) hx
private lemma firstSymanzikMvPoly_support_nonempty {G : Graph α β} [Finite E(G)]
    (hG : G.Connected) : (G.firstSymanzikMvPoly : MvPolynomial β ℝ).support.Nonempty := by
  obtain ⟨T, hT⟩ := (Set.ncard_pos G.finite_spanningTreeSets).mp
    (G.spanningTreeCount_def ▸ hG.spanningTreeCount_pos)
  exact ⟨_, by rw [← Finset.mem_coe, G.support_firstSymanzikMvPoly]; exact ⟨T, hT, rfl⟩⟩
/-- `firstSymanzikTrop G x` is strictly positive on connected graphs for `x_e > 0` on `E(G)`. -/
theorem firstSymanzikTrop_pos {G : Graph α β} [Finite E(G)] (hG : G.Connected) {x : β → ℝ}
    (hx : ∀ e ∈ E(G), 0 < x e) : 0 < firstSymanzikTrop G x :=
  firstSymanzikTrop_def G x ▸ tropicalApprox_pos_on (firstSymanzikMvPoly_support_nonempty hG)
    (fun _ hm _ he ↦ supportedOn_firstSymanzikMvPoly G hm he) hx
private lemma coeff_firstSymanzikMvPoly_eq_one (G : Graph α β) [Finite E(G)] {m : β →₀ ℕ}
    (hm : m ∈ (G.firstSymanzikMvPoly : MvPolynomial β ℝ).support) :
    (G.firstSymanzikMvPoly : MvPolynomial β ℝ).coeff m = 1 := by
  classical
  rw [← Finset.mem_coe, G.support_firstSymanzikMvPoly] at hm
  rw [G.coeff_firstSymanzikMvPoly]; exact ite_eq_left_iff.mpr fun h ↦ absurd hm h
/-- Upper bound `U^tr(x) ≤ U(x)` when `x_e ≥ 0` on `E(G)`. -/
theorem firstSymanzikTrop_le_firstSymanzikPoly {G : Graph α β} [Finite E(G)] (hG : G.Connected)
    {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 ≤ x e) : firstSymanzikTrop G x ≤ G.firstSymanzikPoly x := by
  have hsupp := firstSymanzikMvPoly_support_nonempty hG
  have hle := tropicalApprox_mul_le_eval_on hsupp
    (fun _ hm _ he ↦ supportedOn_firstSymanzikMvPoly G hm he)
    (fun _ hm ↦ zero_le_one.trans_eq (coeff_firstSymanzikMvPoly_eq_one G hm).symm) hx
  rwa [minCoeff_eq_of_forall_eq hsupp (fun _ hm ↦ coeff_firstSymanzikMvPoly_eq_one G hm), one_mul,
    G.eval_firstSymanzikMvPoly, ← firstSymanzikTrop_def] at hle
/-- Upper bound `U(x) ≤ #T * U^tr(x)` for all edge parameters `x`. -/
theorem firstSymanzikPoly_le_spanningTreeCount_mul_trop (G : Graph α β) [Finite E(G)]
    (x : β → ℝ) : G.firstSymanzikPoly x ≤ (G.spanningTreeCount : ℝ) * firstSymanzikTrop G x := by
  have hle := eval_le_sum_coeff_mul_tropicalApprox (p := G.firstSymanzikMvPoly)
    (fun _ hm ↦ zero_le_one.trans_eq (coeff_firstSymanzikMvPoly_eq_one G hm).symm) x
  have hcard : (∑ m ∈ (G.firstSymanzikMvPoly : MvPolynomial β ℝ).support,
      (G.firstSymanzikMvPoly : MvPolynomial β ℝ).coeff m) = (G.spanningTreeCount : ℝ) := by
    rw [← G.firstSymanzikPoly_one_eq_spanningTreeCount, ← G.eval_firstSymanzikMvPoly,
      eval_eq_sum_monomialEval]; simp [monomialEval_def]
  rwa [hcard, G.eval_firstSymanzikMvPoly, ← firstSymanzikTrop_def] at hle
/-- Two-sided ratio bound `1 / #T ≤ U^tr / U ≤ 1` on connected graphs for `x_e > 0` on `E(G)`. -/
theorem inv_spanningTreeCount_le_firstSymanzikTrop_div {G : Graph α β} [Finite E(G)]
    (hG : G.Connected) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) :
    1 / (G.spanningTreeCount : ℝ) ≤ firstSymanzikTrop G x / G.firstSymanzikPoly x ∧
      firstSymanzikTrop G x / G.firstSymanzikPoly x ≤ 1 := by
  have hU := G.firstSymanzikPoly_pos hG hx
  have hN : 0 < (G.spanningTreeCount : ℝ) := Nat.cast_pos.mpr hG.spanningTreeCount_pos
  refine ⟨?_, (div_le_one hU).mpr
    (firstSymanzikTrop_le_firstSymanzikPoly hG fun e he ↦ (hx e he).le)⟩
  rw [div_le_div_iff₀ hN hU, one_mul]
  exact (firstSymanzikPoly_le_spanningTreeCount_mul_trop G x).trans_eq (mul_comm _ _)

/-- Tropical approximation `F^tr(x)` of the second Symanzik polynomial `F_G(x)`. -/
noncomputable def secondSymanzikTrop (G : Graph α β) (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m x : β → ℝ) : ℝ :=
  tropicalApprox (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)) x
/-- Unfolding characterization of `secondSymanzikTrop`. -/
theorem secondSymanzikTrop_def (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D))
    (m x : β → ℝ) : secondSymanzikTrop G D P m x = tropicalApprox
      (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)) x := by rw [secondSymanzikTrop]
private lemma sum_pos_iff_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 < ∑ i ∈ s, f i ↔ ∃ i ∈ s, 0 < f i :=
  ⟨fun hpos ↦ by by_contra hn; push Not at hn; linarith [Finset.sum_nonpos hn],
    fun ⟨i, hi, h⟩ ↦ lt_of_lt_of_le h (Finset.single_le_sum hf hi)⟩
private lemma sum_ite_sq_pos_iff {ι : Type*} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (a : ι → ℝ) : (0 < ∑ i ∈ s, if P i then (a i) ^ 2 else 0) ↔ ∃ i ∈ s, a i ≠ 0 ∧ P i := by
  rw [sum_pos_iff_of_nonneg s (fun _ _ ↦ by split_ifs <;> positivity)]
  exact exists_congr fun i ↦ and_congr_right fun _ ↦ by split_ifs with h <;> simp [h, sq_pos_iff]
/-- Support characterization of `G.secondSymanzikMvPoly` (active 2-forests & massive pairs). -/
theorem support_secondSymanzikMvPoly (G : Graph α β) [Finite E(G)] (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {q : β →₀ ℕ} :
    q ∈ (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).support ↔
      (∃ F ∈ G.twoForestSets, ‖G.twoForestCutFlow F P‖ ≠ 0 ∧
        q = ∑ᶠ e ∈ E(G) \ F, Finsupp.single e 1) ∨
      (∃ T ∈ G.spanningTreeSets, ∃ e ∈ E(G), m e ≠ 0 ∧
        q = (∑ᶠ f ∈ E(G) \ T, Finsupp.single f 1) + Finsupp.single e 1) := by
  classical
  have hcoeff : (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).coeff q =
      (∑ F ∈ G.finite_twoForestSets.toFinset, if ∑ᶠ e ∈ E(G) \ F, Finsupp.single e 1 = q
        then ‖G.twoForestCutFlow F P‖ ^ 2 else 0) +
      ∑ T ∈ G.finite_spanningTreeSets.toFinset, ∑ e ∈ (Set.toFinite E(G)).toFinset,
        if (∑ᶠ f ∈ E(G) \ T, Finsupp.single f 1) + Finsupp.single e 1 = q
        then (m e) ^ 2 else 0 := by
    rw [Graph.secondSymanzikMvPoly_def, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
      finsum_mem_eq_finite_toFinset_sum _ G.finite_twoForestSets, MvPolynomial.coeff_sum]
    congr 1
    · refine Finset.sum_congr rfl fun F _ ↦ ?_
      rw [finprod_X_eq_monomial _ (Set.toFinite E(G)).sdiff,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
    · rw [Graph.firstSymanzikMvPoly_def, finsum_mem_eq_finite_toFinset_sum _
        G.finite_spanningTreeSets, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite E(G)),
        Finset.sum_mul]; simp_rw [Finset.mul_sum, MvPolynomial.coeff_sum]
      refine Finset.sum_congr rfl fun T _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
      rw [finprod_X_eq_monomial _ (Set.toFinite E(G)).sdiff, X_eq_monomial e,
        MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, one_mul,
        MvPolynomial.coeff_monomial]
  have hpos : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (a + b ≠ 0 ↔ 0 < a ∨ 0 < b) := fun _ _ ↦
    ⟨fun h ↦ by_contra fun hn ↦ h (by simp only [not_or, not_lt] at hn; linarith),
      fun h ↦ by rcases h with h | h <;> linarith⟩
  rw [MvPolynomial.mem_support_iff, hcoeff, hpos (by positivity) (by positivity),
    sum_ite_sq_pos_iff, sum_pos_iff_of_nonneg _ (fun _ _ ↦ by positivity)]
  simp_rw [sum_ite_sq_pos_iff, G.finite_twoForestSets.mem_toFinset,
    G.finite_spanningTreeSets.mem_toFinset, (Set.toFinite E(G)).mem_toFinset, eq_comm (b := q)]
private lemma supportedOn_secondSymanzikMvPoly (G : Graph α β) [Finite E(G)] (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {q : β →₀ ℕ}
    (hq : q ∈ (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).support) {j : β}
    (hj : j ∈ q.support) : j ∈ E(G) := by
  classical
  rcases (support_secondSymanzikMvPoly G D P m).mp hq with ⟨F, _, _, rfl⟩ | ⟨T, _, e, he, _, rfl⟩
  · exact ((finsum_single_ne_zero_iff ((Set.toFinite E(G)).sdiff (t := F))).mp
      (Finsupp.mem_support_iff.mp hj)).1
  · rcases Finset.mem_union.mp (Finsupp.support_add hj) with h1 | h2
    · exact ((finsum_single_ne_zero_iff ((Set.toFinite E(G)).sdiff (t := T))).mp
        (Finsupp.mem_support_iff.mp h1)).1
    · rwa [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
/-- `secondSymanzikTrop` is nonnegative when `x_e ≥ 0` on `E(G)`. -/
theorem secondSymanzikTrop_nonneg (G : Graph α β) [Finite E(G)] (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 ≤ x e) :
    0 ≤ secondSymanzikTrop G D P m x := secondSymanzikTrop_def G D P m x ▸
  tropicalApprox_nonneg_on (fun _ hq _ hj ↦ supportedOn_secondSymanzikMvPoly G D P m hq hj) hx
/-- `secondSymanzikTrop` is strictly positive when its support is nonempty and `x_e > 0`. -/
theorem secondSymanzikTrop_pos {G : Graph α β} [Finite E(G)] {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} {m : β → ℝ}
    (hp : (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).support.Nonempty)
    {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) : 0 < secondSymanzikTrop G D P m x :=
  secondSymanzikTrop_def G D P m x ▸ tropicalApprox_pos_on hp
    (fun _ hq _ hj ↦ supportedOn_secondSymanzikMvPoly G D P m hq hj) hx
private lemma nonnegC_mul {p₁ p₂ : MvPolynomial β ℝ} (h₁ : ∀ r, 0 ≤ p₁.coeff r)
    (h₂ : ∀ r, 0 ≤ p₂.coeff r) (r : β →₀ ℕ) : 0 ≤ (p₁ * p₂).coeff r := by
  classical
  rw [MvPolynomial.coeff_mul]; exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (h₁ x.1) (h₂ x.2)
/-- Every support monomial of `G.secondSymanzikMvPoly` has strictly positive coefficient. -/
theorem coeff_secondSymanzikMvPoly_pos (G : Graph α β) (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) {q : β →₀ ℕ}
    (hq : q ∈ (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).support) :
    0 < (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).coeff q := by
  classical
  let Pnn : MvPolynomial β ℝ → Prop := fun p ↦ ∀ r, 0 ≤ p.coeff r
  have h0 : Pnn 0 := fun _ ↦ by simp
  have hadd : ∀ p₁ p₂, Pnn p₁ → Pnn p₂ → Pnn (p₁ + p₂) := fun _ _ ha hb r ↦ by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]; exact add_nonneg (ha r) (hb r)
  have hC : ∀ c : ℝ, 0 ≤ c → Pnn (MvPolynomial.C c) := fun c hc r ↦ by
    rw [MvPolynomial.coeff_C]; split_ifs <;> [exact hc; exact le_rfl]
  have hX : ∀ e : β, Pnn (MvPolynomial.X e) := fun e r ↦ by
    rw [MvPolynomial.coeff_X]; split_ifs <;> norm_num
  have hfp : ∀ S : Set β, Pnn (∏ᶠ e ∈ S, MvPolynomial.X e) := fun S ↦ finprod_mem_induction
    Pnn (fun r ↦ by simpa using hC 1 zero_le_one r) (fun _ _ ↦ nonnegC_mul) fun e _ ↦ hX e
  have hnn : Pnn (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)) := by
    rw [Graph.secondSymanzikMvPoly_def, Graph.firstSymanzikMvPoly_def]
    exact hadd _ _
      (finsum_mem_induction Pnn h0 hadd fun F _ ↦ nonnegC_mul (hC _ (sq_nonneg _)) (hfp _))
      (nonnegC_mul (finsum_mem_induction Pnn h0 hadd fun T _ ↦ hfp _)
        (finsum_mem_induction Pnn h0 hadd fun e _ ↦ nonnegC_mul (hC _ (sq_nonneg _)) (hX e)))
  exact lt_of_le_of_ne (hnn q) (MvPolynomial.mem_support_iff.mp hq).symm
private lemma monomialEval_tree_add_single (G : Graph α β) [Finite E(G)] (x : β → ℝ) (T : Set β)
    (e : β) : monomialEval x ((∑ᶠ f ∈ E(G) \ T, Finsupp.single f 1) + Finsupp.single e 1) =
      (∏ᶠ f ∈ E(G) \ T, x f) * x e := by
  rw [monomialEval_eq_eval_monomial, ← one_mul (1 : ℝ), ← MvPolynomial.monomial_mul_monomial,
    ← X_eq_monomial e, map_mul, ← monomialEval_eq_eval_monomial,
    monomialEval_sum_finsupp_single _ (Set.toFinite E(G)).sdiff x, MvPolynomial.eval_X]
/-- Lower bound on `secondSymanzikTrop` from any active spanning 2-forest term. -/
theorem le_secondSymanzikTrop_of_mem_twoForestSets {G : Graph α β} [Finite E(G)] {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} {m : β → ℝ} (x : β → ℝ) {F : Set β}
    (hF : F ∈ G.twoForestSets) (hP : ‖G.twoForestCutFlow F P‖ ≠ 0) :
    ∏ᶠ e ∈ E(G) \ F, x e ≤ secondSymanzikTrop G D P m x := by
  have hq := (support_secondSymanzikMvPoly G D P m).mpr (Or.inl ⟨F, hF, hP, rfl⟩)
  rw [secondSymanzikTrop_def, tropicalApprox_of_nonempty ⟨_, hq⟩,
    ← monomialEval_sum_finsupp_single (E(G) \ F) ((Set.toFinite E(G)).sdiff (t := F)) x]
  exact Finset.le_sup' (monomialEval x) hq
/-- Lower bound on `secondSymanzikTrop` from any spanning tree and massive edge pair. -/
theorem le_secondSymanzikTrop_of_massive {G : Graph α β} [Finite E(G)] {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} {m : β → ℝ} (x : β → ℝ) {T : Set β} {e : β}
    (hT : T ∈ G.spanningTreeSets) (he : e ∈ E(G)) (hm : m e ≠ 0) :
    (∏ᶠ f ∈ E(G) \ T, x f) * x e ≤ secondSymanzikTrop G D P m x := by
  have hq := (support_secondSymanzikMvPoly G D P m).mpr (Or.inr ⟨T, hT, e, he, hm, rfl⟩)
  rw [secondSymanzikTrop_def, tropicalApprox_of_nonempty ⟨_, hq⟩,
    ← monomialEval_tree_add_single G x T e]
  exact Finset.le_sup' (monomialEval x) hq
/-- Upper bound on `secondSymanzikTrop` when every active 2-forest and massive term is `≤ B`. -/
theorem secondSymanzikTrop_le {G : Graph α β} [Finite E(G)] {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} {m : β → ℝ} {x : β → ℝ} {B : ℝ}
    (hp : (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).support.Nonempty)
    (hF : ∀ F ∈ G.twoForestSets, ‖G.twoForestCutFlow F P‖ ≠ 0 → ∏ᶠ e ∈ E(G) \ F, x e ≤ B)
    (hM : ∀ T ∈ G.spanningTreeSets, ∀ e ∈ E(G), m e ≠ 0 →
      (∏ᶠ f ∈ E(G) \ T, x f) * x e ≤ B) : secondSymanzikTrop G D P m x ≤ B := by
  rw [secondSymanzikTrop_def, tropicalApprox_of_nonempty hp]
  refine Finset.sup'_le hp _ fun q hq ↦ ?_
  rcases (support_secondSymanzikMvPoly G D P m).mp hq with ⟨F, hFm, hP, rfl⟩ | ⟨T, hTm, e, he, hm,
    rfl⟩
  · exact (monomialEval_sum_finsupp_single _ (Set.toFinite E(G)).sdiff x).symm ▸ hF F hFm hP
  · exact (monomialEval_tree_add_single G x T e).symm ▸ hM T hTm e he hm
/-- Expresses `secondSymanzikTrop` as the maximum over active 2-forest and massive terms. -/
theorem secondSymanzikTrop_eq_max_terms (G : Graph α β) [Finite E(G)] (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m x : β → ℝ)
    (hp : (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).support.Nonempty) :
    let sF := (G.finite_twoForestSets.toFinset.filter fun F ↦ ‖G.twoForestCutFlow F P‖ ≠ 0).image
      fun F ↦ ∏ᶠ e ∈ E(G) \ F, x e
    let sM := ((G.finite_spanningTreeSets.toFinset ×ˢ (Set.toFinite E(G)).toFinset).filter
      fun p : Set β × β ↦ m p.2 ≠ 0).image fun p ↦ (∏ᶠ f ∈ E(G) \ p.1, x f) * x p.2
    ∃ hne : (sF ∪ sM).Nonempty, secondSymanzikTrop G D P m x = (sF ∪ sM).max' hne := by
  classical
  intro sF sM
  have memF : ∀ {F}, F ∈ G.twoForestSets → ‖G.twoForestCutFlow F P‖ ≠ 0 →
      (∏ᶠ e ∈ E(G) \ F, x e) ∈ sF ∪ sM := fun hF hP ↦ Finset.mem_union_left _ <|
    Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
      ⟨G.finite_twoForestSets.mem_toFinset.mpr hF, hP⟩, rfl⟩
  have memM : ∀ {T e}, T ∈ G.spanningTreeSets → e ∈ E(G) → m e ≠ 0 →
      ((∏ᶠ f ∈ E(G) \ T, x f) * x e) ∈ sF ∪ sM := fun {T e} hT he hm ↦
    Finset.mem_union_right _ <| Finset.mem_image.mpr ⟨(T, e), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨G.finite_spanningTreeSets.mem_toFinset.mpr hT,
        (Set.toFinite E(G)).mem_toFinset.mpr he⟩, hm⟩, rfl⟩
  have hne : (sF ∪ sM).Nonempty := by
    obtain ⟨_, hq⟩ := hp; rcases (support_secondSymanzikMvPoly G D P m).mp hq with
      ⟨_, hF, hP, _⟩ | ⟨_, hT, _, he, hm, _⟩ <;> [exact ⟨_, memF hF hP⟩; exact ⟨_, memM hT he hm⟩]
  refine ⟨hne, le_antisymm (secondSymanzikTrop_le hp (fun _ hF hP ↦ Finset.le_max' _ _
    (memF hF hP)) (fun _ hT _ he hm ↦ Finset.le_max' _ _ (memM hT he hm)))
    (Finset.max'_le _ _ _ fun _ hv ↦ ?_)⟩
  simp only [sF, sM, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    G.finite_twoForestSets.mem_toFinset, G.finite_spanningTreeSets.mem_toFinset,
    (Set.toFinite E(G)).mem_toFinset] at hv
  rcases hv with ⟨_, ⟨hF, hP⟩, rfl⟩ | ⟨_, ⟨⟨hT, he⟩, hm⟩, rfl⟩
  · exact le_secondSymanzikTrop_of_mem_twoForestSets x hF hP
  · exact le_secondSymanzikTrop_of_massive x hT he hm

/-- Minimal scale `P_min^2` of the second Symanzik polynomial. -/
noncomputable def secondSymanzikMinScale (G : Graph α β) (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m : β → ℝ) : ℝ :=
  minCoeff (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2))
/-- Unfolding characterization of `secondSymanzikMinScale`. -/
theorem secondSymanzikMinScale_def (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D))
    (m : β → ℝ) : secondSymanzikMinScale G D P m =
      minCoeff (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)) := by rw [secondSymanzikMinScale]
/-- Strict positivity of `secondSymanzikMinScale` when the polynomial is nonzero. -/
theorem secondSymanzikMinScale_pos {G : Graph α β} {D : ℕ} {P : α → EuclideanSpace ℝ (Fin D)}
    {m : β → ℝ} (hp : (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).support.Nonempty) :
    0 < secondSymanzikMinScale G D P m := secondSymanzikMinScale_def G D P m ▸
  minCoeff_pos_of_pos hp fun _ hq ↦ coeff_secondSymanzikMvPoly_pos G D P m hq
/-- Lower bound `P_min^2 * F^tr(x) ≤ F(x)` when `x_e ≥ 0` on `E(G)`. -/
theorem secondSymanzikMinScale_mul_trop_le {G : Graph α β} [Finite E(G)] {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} {m : β → ℝ}
    (hp : (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).support.Nonempty)
    {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 ≤ x e) :
    secondSymanzikMinScale G D P m * secondSymanzikTrop G D P m x ≤
      G.secondSymanzikPoly D P (fun e ↦ (m e) ^ 2) x := by
  have hle := tropicalApprox_mul_le_eval_on hp (fun _ hq _ hj ↦
    supportedOn_secondSymanzikMvPoly G D P m hq hj)
    (fun _ hq ↦ (coeff_secondSymanzikMvPoly_pos G D P m hq).le) hx
  rwa [← secondSymanzikMinScale_def, ← secondSymanzikTrop_def,
    G.eval_secondSymanzikMvPoly D P _ x] at hle

end SymanzikTrop

/-! ### 3. Weight Factor `W` and Piecewise Bound `W_max` -/

section WeightBounds
variable {α β : Type*}

/-- Tropical importance weight factor `W = (U^tr / U)^{D/2} * (V^tr / V)^{ω₀}`. -/
noncomputable def tropWeight (U Utr V Vtr : ℝ) (D : ℕ) (ω₀ : ℝ) : ℝ :=
  (Utr / U) ^ ((D : ℝ) / 2) * (Vtr / V) ^ ω₀
/-- Unfolding characterization of `tropWeight`. -/
theorem tropWeight_def (U Utr V Vtr : ℝ) (D : ℕ) (ω₀ : ℝ) :
    tropWeight U Utr V Vtr D ω₀ = (Utr / U) ^ ((D : ℝ) / 2) * (Vtr / V) ^ ω₀ := by rw [tropWeight]
/-- `tropWeight` is nonnegative when `U, Utr, V, Vtr ≥ 0`. -/
theorem tropWeight_nonneg {U Utr V Vtr : ℝ} (hU : 0 ≤ U) (hUtr : 0 ≤ Utr) (hV : 0 ≤ V)
    (hVtr : 0 ≤ Vtr) (D : ℕ) (ω₀ : ℝ) : 0 ≤ tropWeight U Utr V Vtr D ω₀ := by
  rw [tropWeight_def]; positivity
/-- Symanzik quotient `V(x) = F(x) / U(x)`. -/
noncomputable def symanzikQuot (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D))
    (m x : β → ℝ) : ℝ := G.secondSymanzikPoly D P (fun e ↦ (m e) ^ 2) x / G.firstSymanzikPoly x
/-- Unfolding characterization of `symanzikQuot`. -/
theorem symanzikQuot_def (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D))
    (m x : β → ℝ) : symanzikQuot G D P m x = G.secondSymanzikPoly D P (fun e ↦ (m e) ^ 2) x /
    G.firstSymanzikPoly x := by rw [symanzikQuot]
/-- Tropical Symanzik quotient `V^tr(x) = F^tr(x) / U^tr(x)`. -/
noncomputable def symanzikTropQuot (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D))
    (m x : β → ℝ) : ℝ := secondSymanzikTrop G D P m x / firstSymanzikTrop G x
/-- Unfolding characterization of `symanzikTropQuot`. -/
theorem symanzikTropQuot_def (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D))
    (m x : β → ℝ) : symanzikTropQuot G D P m x =
      secondSymanzikTrop G D P m x / firstSymanzikTrop G x := by rw [symanzikTropQuot]
/-- Graph-level tropical importance weight factor `W(x)`. -/
noncomputable def symanzikWeight (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D))
    (m ν x : β → ℝ) : ℝ := tropWeight (G.firstSymanzikPoly x) (firstSymanzikTrop G x)
  (symanzikQuot G D P m x) (symanzikTropQuot G D P m x) D (superficialDeg G D ν)
/-- Unfolding characterization of `symanzikWeight`. -/
theorem symanzikWeight_def (G : Graph α β) (D : ℕ) (P : α → EuclideanSpace ℝ (Fin D))
    (m ν x : β → ℝ) : symanzikWeight G D P m ν x = tropWeight (G.firstSymanzikPoly x)
    (firstSymanzikTrop G x) (symanzikQuot G D P m x) (symanzikTropQuot G D P m x) D
    (superficialDeg G D ν) := by rw [symanzikWeight]
/-- `symanzikWeight` is nonnegative when `x_e ≥ 0` on `E(G)`. -/
theorem symanzikWeight_nonneg (G : Graph α β) [Finite E(G)] (D : ℕ)
    (P : α → EuclideanSpace ℝ (Fin D)) (m ν : β → ℝ) {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 ≤ x e) :
    0 ≤ symanzikWeight G D P m ν x := by
  have hF : 0 ≤ G.secondSymanzikPoly D P (fun e ↦ (m e) ^ 2) x := by
    rw [← G.eval_secondSymanzikMvPoly, eval_eq_sum_monomialEval]
    exact Finset.sum_nonneg fun q hq ↦ mul_nonneg (coeff_secondSymanzikMvPoly_pos G D P m hq).le
      (monomialEval_def x q ▸ Finset.prod_nonneg fun e he ↦
        pow_nonneg (hx e (supportedOn_secondSymanzikMvPoly G D P m hq he)) _)
  rw [symanzikWeight_def]
  exact tropWeight_nonneg (G.firstSymanzikPoly_nonneg hx) (firstSymanzikTrop_nonneg G hx)
    (div_nonneg hF (G.firstSymanzikPoly_nonneg hx))
    (div_nonneg (secondSymanzikTrop_nonneg G D P m hx) (firstSymanzikTrop_nonneg G hx)) D _
/-- Piecewise upper bound `W_max` on the tropical weight factor. -/
noncomputable def weightBound (numTrees : ℕ) (minScale : ℝ) (D : ℕ) (ω₀ : ℝ) : ℝ :=
  if (D : ℝ) / 2 ≥ ω₀ then minScale ^ (-ω₀)
  else (numTrees : ℝ) ^ (ω₀ - (D : ℝ) / 2) * minScale ^ (-ω₀)
/-- Unfolding characterization of `weightBound`. -/
theorem weightBound_def (numTrees : ℕ) (minScale : ℝ) (D : ℕ) (ω₀ : ℝ) :
    weightBound numTrees minScale D ω₀ = if (D : ℝ) / 2 ≥ ω₀ then minScale ^ (-ω₀)
      else (numTrees : ℝ) ^ (ω₀ - (D : ℝ) / 2) * minScale ^ (-ω₀) := by rw [weightBound]
/-- `weightBound` is strictly positive when `0 < numTrees` and `0 < minScale`. -/
theorem weightBound_pos {numTrees : ℕ} (hN : 0 < numTrees) {minScale : ℝ} (hP : 0 < minScale)
    (D : ℕ) (ω₀ : ℝ) : 0 < weightBound numTrees minScale D ω₀ := by
  rw [weightBound_def]; split_ifs <;> positivity
/-- Abstract algebraic bound `W ≤ W_max` from the `U^tr / U` and `F^tr / F` estimates. -/
theorem tropWeight_le_weightBound {U Utr F Ftr V Vtr PminSq ω₀ : ℝ} {numTrees D : ℕ}
    (hU : 0 < U) (hUtr : 0 < Utr) (hF : 0 < F) (hFtr : 0 ≤ Ftr) (hV : V = F / U)
    (hVtr : Vtr = Ftr / Utr) (hω₀ : 0 < ω₀) (hP : 0 < PminSq) (hN : 0 < numTrees)
    (hlow : 1 / (numTrees : ℝ) ≤ Utr / U) (hhigh : Utr / U ≤ 1) (hPF : PminSq * Ftr ≤ F) :
    tropWeight U Utr V Vtr D ω₀ ≤ weightBound numTrees PminSq D ω₀ := by
  have hq : 0 < Utr / U := div_pos hUtr hU
  have hW_eq : tropWeight U Utr V Vtr D ω₀ = (Utr / U) ^ ((D : ℝ) / 2 - ω₀) * (Ftr / F) ^ ω₀ := by
    rw [tropWeight_def, hV, hVtr, show (Ftr / Utr) / (F / U) = (Ftr / F) * (Utr / U)⁻¹ by
      field_simp [hU.ne', hUtr.ne', hF.ne'], Real.mul_rpow (div_nonneg hFtr hF.le)
      (inv_pos.mpr hq).le, Real.inv_rpow hq.le, ← Real.rpow_neg hq.le, mul_comm ((Ftr / F) ^ ω₀),
      ← mul_assoc, ← Real.rpow_add hq, ← sub_eq_add_neg]
  have hF_le : (Ftr / F) ^ ω₀ ≤ PminSq ^ (-ω₀) := by
    rw [Real.rpow_neg hP.le, ← Real.inv_rpow hP.le]
    refine Real.rpow_le_rpow (div_nonneg hFtr hF.le) ?_ hω₀.le
    rw [← one_div, div_le_div_iff₀ hF hP, one_mul, mul_comm]; exact hPF
  rw [hW_eq, weightBound_def]; split_ifs with hcase
  · exact (mul_le_mul (Real.rpow_le_one hq.le hhigh (sub_nonneg.mpr hcase)) hF_le (by positivity)
      zero_le_one).trans_eq (one_mul _)
  · have hNpos : (0 : ℝ) < numTrees := Nat.cast_pos.mpr hN
    refine mul_le_mul ?_ hF_le (by positivity) (by positivity)
    rw [show (D : ℝ) / 2 - ω₀ = -(ω₀ - (D : ℝ) / 2) by ring, Real.rpow_neg hq.le,
      ← Real.inv_rpow hq.le]
    exact Real.rpow_le_rpow (inv_pos.mpr hq).le (inv_le_of_inv_le₀ hNpos (by rwa [← one_div]))
      (sub_nonneg.mpr (lt_of_not_ge hcase).le)
/-- Graph-level bound `W(x) ≤ W_max` for connected graphs with `ω₀ > 0`, `F ≢ 0`, `x > 0`. -/
theorem symanzikWeight_le_weightBound {G : Graph α β} [Finite E(G)] (hG : G.Connected) {D : ℕ}
    {P : α → EuclideanSpace ℝ (Fin D)} {m ν : β → ℝ} (hω₀ : 0 < superficialDeg G D ν)
    (hsupp : (G.secondSymanzikMvPoly D P (fun e ↦ (m e) ^ 2)).support.Nonempty)
    {x : β → ℝ} (hx : ∀ e ∈ E(G), 0 < x e) : symanzikWeight G D P m ν x ≤
      weightBound G.spanningTreeCount (secondSymanzikMinScale G D P m) D
        (superficialDeg G D ν) := by
  have hPF := secondSymanzikMinScale_mul_trop_le hsupp (fun e he ↦ (hx e he).le)
  have hF : 0 < G.secondSymanzikPoly D P (fun e ↦ (m e) ^ 2) x := lt_of_lt_of_le
    (mul_pos (secondSymanzikMinScale_pos hsupp) (secondSymanzikTrop_pos hsupp hx)) hPF
  obtain ⟨hlow, hhigh⟩ := inv_spanningTreeCount_le_firstSymanzikTrop_div hG hx
  exact symanzikWeight_def G D P m ν x ▸ tropWeight_le_weightBound (G.firstSymanzikPoly_pos hG hx)
    (firstSymanzikTrop_pos hG hx) hF (secondSymanzikTrop_pos hsupp hx).le
    (symanzikQuot_def G D P m x) (symanzikTropQuot_def G D P m x) hω₀
    (secondSymanzikMinScale_pos hsupp) hG.spanningTreeCount_pos hlow hhigh hPF

private lemma spanningTreeSets_banana_univ_fin2 :
    (Graph.banana (0 : Fin 2) 1 (Set.univ : Set Bool)).spanningTreeSets = {{false}, {true}} := by
  let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
  have hV : V(G).ncard = 2 := by
    rw [show V(G) = {(0 : Fin 2), 1} from by ext x; simp [G], Set.ncard_pair (by decide)]
  ext T; rw [G.mem_spanningTreeSets_iff_connected_and_ncard]
  simp only [mem_insert_iff, mem_singleton_iff]; refine ⟨fun ⟨_, _, hc⟩ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨e, rfl⟩ := Set.ncard_eq_one.mp (by omega : T.ncard = 1); cases e <;> simp
  · have htr (c : Bool) : G.restrict {c} = Graph.banana (0 : Fin 2) 1 {c} := by ext <;> simp [G]
    rcases h with rfl | rfl <;> exact ⟨by simp [G], htr _ ▸ Graph.componentCount_eq_one_iff.mp
      (Graph.componentCount_banana (singleton_nonempty _)), by rw [Set.ncard_singleton, hV]⟩
/-- Joint non-vacuity witness on the 2-edge banana graph realizing both branches of `W_max`. -/
theorem exists_weightBound_both_cases_banana :
    let G : Graph (Fin 2) Bool := Graph.banana 0 1 Set.univ
    let P : Fin 2 → EuclideanSpace ℝ (Fin 2) := 0
    let m : Bool → ℝ := fun b ↦ if b then 0 else 1; let ν₁ : Bool → ℝ := fun _ ↦ 1
    let ν₂ : Bool → ℝ := fun _ ↦ 2; let x : Bool → ℝ := fun _ ↦ 1
    G.Connected ∧ G.spanningTreeCount = 2 ∧ secondSymanzikMinScale G 2 P m = 1 ∧
      (G.secondSymanzikMvPoly 2 P (fun e ↦ (m e) ^ 2)).support.Nonempty ∧
      (superficialDeg G 2 ν₁ = 1 ∧ ((2 : ℕ) : ℝ) / 2 ≥ superficialDeg G 2 ν₁ ∧
        weightBound G.spanningTreeCount (secondSymanzikMinScale G 2 P m) 2
          (superficialDeg G 2 ν₁) = 1 ∧ symanzikWeight G 2 P m ν₁ x ≤ 1) ∧
      (superficialDeg G 2 ν₂ = 3 ∧ superficialDeg G 2 ν₂ > ((2 : ℕ) : ℝ) / 2 ∧
        weightBound G.spanningTreeCount (secondSymanzikMinScale G 2 P m) 2
          (superficialDeg G 2 ν₂) = 4 ∧ symanzikWeight G 2 P m ν₂ x ≤ 4) := by
  intro G P m ν₁ ν₂ x
  have hE : E(G) = Set.univ := by ext b; simp [G]
  have hconn : G.Connected := Graph.componentCount_eq_one_iff.mp
    (Graph.componentCount_banana (Set.univ_nonempty (α := Bool)))
  have hpair : ({false} : Set Bool) ≠ {true} := ne_of_apply_ne (false ∈ ·) (by simp)
  have hcnt : G.spanningTreeCount = 2 := by
    rw [Graph.spanningTreeCount_def, spanningTreeSets_banana_univ_fin2, Set.ncard_pair hpair]
  have hcyc : G.cyclomaticNumber = 1 := by
    rw [Graph.cyclomaticNumber_def, show V(G) = {(0 : Fin 2), 1} from by ext v; simp [G], hE,
      Graph.componentCount_banana (Set.univ_nonempty (α := Bool)), Set.ncard_pair (by decide),
      Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_bool]
  let μ₁ : Bool →₀ ℕ := Finsupp.single true 1 + Finsupp.single false 1
  let μ₂ : Bool →₀ ℕ := Finsupp.single false 2
  have hneμ : μ₁ ≠ μ₂ := fun h ↦ by have := DFunLike.congr_fun h true; simp [μ₁, μ₂] at this
  have hF_mv : G.secondSymanzikMvPoly 2 P (fun e ↦ (m e) ^ 2) =
      MvPolynomial.monomial μ₁ 1 + MvPolynomial.monomial μ₂ 1 := by
    have hm : (∑ᶠ e ∈ E(G), MvPolynomial.C ((m e) ^ 2) * MvPolynomial.X e) =
        MvPolynomial.X false := by
      rw [hE, finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ]; simp [m]
    rw [Graph.secondSymanzikMvPoly_def, finsum_mem_eq_zero_of_forall_eq_zero fun F _ ↦ by
      rw [Graph.twoForestCutFlow_def]; split_ifs <;> simp [P], zero_add,
      Graph.firstSymanzikMvPoly_def, spanningTreeSets_banana_univ_fin2, finsum_mem_pair hpair,
      show E(G) \ {false} = {true} from by ext b; cases b <;> simp [hE],
      show E(G) \ {true} = {false} from by ext b; cases b <;> simp [hE],
      finprod_mem_singleton, finprod_mem_singleton, hm, add_mul]
    simp_rw [X_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    simp only [μ₁, μ₂, show (Finsupp.single false 1 + Finsupp.single false 1 : Bool →₀ ℕ) =
      Finsupp.single false 2 by ext b; cases b <;> simp]
  have hsupp : (G.secondSymanzikMvPoly 2 P (fun e ↦ (m e) ^ 2)).support.Nonempty := ⟨μ₂,
    MvPolynomial.mem_support_iff.mpr <| by rw [hF_mv]; simp [AddMonoidAlgebra.coeff_add,
      MvPolynomial.coeff_monomial, hneμ]⟩
  have hmin : secondSymanzikMinScale G 2 P m = 1 := secondSymanzikMinScale_def G 2 P m ▸
    minCoeff_eq_of_forall_eq hsupp fun q hq ↦ by
      rw [MvPolynomial.mem_support_iff, hF_mv] at hq
      simp only [hF_mv, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply,
        MvPolynomial.coeff_monomial] at hq ⊢
      split_ifs at hq ⊢ with h1 h2 h2 <;> simp_all
  have hω : ∀ c : ℝ, superficialDeg G 2 (fun _ ↦ c) = 2 * c - 1 := fun c ↦ by
    rw [superficialDeg_def, hE, finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ]
    simp [hcyc, two_mul]
  have hω₁ : superficialDeg G 2 ν₁ = 1 := by rw [show ν₁ = fun _ ↦ 1 from rfl, hω]; norm_num
  have hω₂ : superficialDeg G 2 ν₂ = 3 := by rw [show ν₂ = fun _ ↦ 2 from rfl, hω]; norm_num
  have hW₁ : weightBound G.spanningTreeCount (secondSymanzikMinScale G 2 P m) 2
      (superficialDeg G 2 ν₁) = 1 := by
    rw [weightBound_def, hω₁, hmin, ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num) h]; norm_num
  have hW₂ : weightBound G.spanningTreeCount (secondSymanzikMinScale G 2 P m) 2
      (superficialDeg G 2 ν₂) = 4 := by
    rw [weightBound_def, hω₂, hmin, hcnt, ite_eq_right_iff.mpr (by norm_num)]; norm_num
  exact ⟨hconn, hcnt, hmin, hsupp,
    ⟨hω₁, by rw [hω₁]; norm_num, hW₁, hW₁ ▸ symanzikWeight_le_weightBound hconn
      (by rw [hω₁]; norm_num) hsupp (fun _ _ ↦ by norm_num [x])⟩,
    ⟨hω₂, by rw [hω₂]; norm_num, hW₂, hW₂ ▸ symanzikWeight_le_weightBound hconn
      (by rw [hω₂]; norm_num) hsupp (fun _ _ ↦ by norm_num [x])⟩⟩

end WeightBounds
end Papers.arxiv_2504_09613
