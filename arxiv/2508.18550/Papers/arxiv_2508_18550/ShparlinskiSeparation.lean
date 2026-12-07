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

public import Papers.arxiv_2508_18550.CharacterConversion
public import Papers.arxiv_2508_18550.SquareLocus

/-!
# Shparlinski Variable Separation for Higher-Weight Character Sums

This module formalizes Shparlinski's variable-separation method for higher-weight character sums
$R(\varepsilon)$ ($\mathrm{wt}(\varepsilon) > 1$) in Zijie Gu's *A Generalisation of Diophantine
Tuples* (`arXiv:2508.18550v5`, staged revision dated `2025-12-02`):

1. **Odd-characteristic cardinality & separating coordinate**:
   `three_le_card_of_ringChar_ne_two` and `exists_separating_coord_of_one_lt_hammingWt`.
2. **Coordinate splitting, polynomials $F, G$, dilation bijection, and factored sum**:
   `finComplEquiv`, `splitCoordEquiv`, `shparlinskiPolyF`, `shparlinskiPolyG`,
   `shparlinskiParamPolyF`, `shparlinskiParamPolyG`, `shparlinskiDilationEquiv`, and
   `genDiophantineCharSum_eq_factored_sum`.
3. **Degree bounds, unconditional non-squareness, and $O(q^{m - 2})$ square-locus bounds**:
   explicit degree bounds, dyadic-power specializations proving nonemptiness of
   `(squareParamLocus (shparlinskiParamPolyF i₀ ℬ f))ᶜ` and
   `(squareParamLocus (shparlinskiParamPolyG i₀ d 𝒞 f))ᶜ` for all admissible $f$, and
   $O(|F|^{m - 2})$ bounds `card_filter_isSquare_shparlinskiPolyF_le` and
   `card_filter_isSquare_shparlinskiPolyG_le`.
4. **$\{0, 1\}$ specialization formulas and $f(0) = 0$ counterexample**:
   `shparlinski_zero_one_specialization_not_isSquare_of_eval_zero_ne_zero` and
   `shparlinski_zero_one_specialization_isSquare_counterexample`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2508_18550`:

- `three_le_card_of_ringChar_ne_two`, `exists_separating_coord_of_one_lt_hammingWt`
- `finComplEquiv`, `splitCoordEquiv`, `splitCoordEquiv_apply_of_ne`, `shparlinskiPolyF`,
  `shparlinskiPolyG`, `shparlinskiParamPolyF`, `shparlinskiParamPolyG`,
  `eval_shparlinskiPolyF_eq_prod_splitCoordEquiv`, `eval_shparlinskiPolyG_eq_prod_splitCoordEquiv`,
  `map_eval_shparlinskiParamPolyF`, `map_eval_shparlinskiParamPolyG`,
  `map_eval_comp_shparlinskiParamPolyF`, `map_eval_comp_shparlinskiParamPolyG`
- `shparlinskiDilationEquiv`, `prod_shparlinskiDilationEquiv_of_mem`,
  `prod_shparlinskiDilationEquiv_of_notMem`, `genDiophantineCharSum_eq_factored_sum`
- `natDegree_shparlinskiPolyF_le`, `natDegree_shparlinskiPolyG_le`,
  `natDegree_shparlinskiParamPolyF_le`, `natDegree_shparlinskiParamPolyG_le`,
  `coeff_shparlinskiParamPolyF_totalDegree_le`, `coeff_shparlinskiParamPolyG_totalDegree_le`,
  `nonempty_compl_squareParamLocus_shparlinskiParamPolyF`,
  `nonempty_compl_squareParamLocus_shparlinskiParamPolyG`,
  `card_filter_isSquare_shparlinskiPolyF_le`, `card_filter_isSquare_shparlinskiPolyG_le`
- `shparlinskiPolyF_zero_one_eq`, `shparlinskiPolyG_zero_one_eq`,
  `shparlinski_zero_one_specialization_not_isSquare_of_eval_zero_ne_zero`,
  `shparlinski_zero_one_specialization_isSquare_counterexample`

## Source correspondence

`A_Generalization_of_Diophantine_Tuples.tex`, Section 4,
Lemma 4.4 (lines 281–290 and 357–412).

## Formalization notes

- Proof-step note in Lemma 4.4 (lines 399–409): specializing $a_i = 1$ on
  $A_F \setminus \{1\}$ (resp. $A_G$) and $0$ outside yields $F(a) = f(a) f(0)^{|\mathscr{B}| - 1}$
  and $G(b) = f(b^d) f(0)^{|\mathscr{C}| - 1}$, which are non-squares when $f(0) \ne 0$
  (`shparlinski_zero_one_specialization_not_isSquare_of_eval_zero_ne_zero`). Because
  admissibility (Definition 1.3 and Theorem 4.7) allows $f(0) = 0$ (e.g. $f(X) = X(X + 1)$),
  this $\{0, 1\}$ specialization vanishes whenever $f(0) = 0$ and $|\mathscr{B}| \ge 2$ (witnessed
  by `shparlinski_zero_one_specialization_isSquare_counterexample`). Evaluating at generic dyadic
  powers $l_j = t_0^{2^j}$ over $\overline{F}^\times$ proves nonemptiness of the non-square
  parameter loci unconditionally for every admissible $f$
  (`nonempty_compl_squareParamLocus_shparlinskiParamPolyF` and
  `nonempty_compl_squareParamLocus_shparlinskiParamPolyG`).
-/

public section

namespace Papers.arxiv_2508_18550

open Polynomial

/-- Every finite field `F` of characteristic `≠ 2` has cardinality at least `3`. -/
theorem three_le_card_of_ringChar_ne_two {F : Type*} [Field F] [Fintype F]
    (hchar : ringChar F ≠ 2) : 3 ≤ Fintype.card F := by
  have _ : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨n, hp, hcard⟩ := FiniteField.card F (ringChar F)
  have hp3 : 3 ≤ ringChar F := by have := hp.two_le; omega
  exact (Nat.pow_le_pow_left hp3 1).trans ((Nat.pow_le_pow_right (by omega) n.pos).trans hcard.ge)

/-- For `1 ≤ d` and `ε : subsetFamily m d → Fin 2` with `1 < hammingWt ε`, we have
`d < m`, `2 ≤ m`, and an index `i₀ : Fin m` partitioning `vecSupport ε` into disjoint nonempty
subsets `ℬ` (`i₀ ∈ A`) and `𝒞` (`i₀ ∉ A`). -/
theorem exists_separating_coord_of_one_lt_hammingWt {d m : ℕ} (hd : 1 ≤ d)
    {ε : subsetFamily m d → Fin 2} (hwt : 1 < hammingWt ε) :
    ∃ i₀ : Fin m, d < m ∧ 2 ≤ m ∧
      let ℬ := (vecSupport ε).filter (fun A ↦ i₀ ∈ A.1)
      let 𝒞 := (vecSupport ε).filter (fun A ↦ i₀ ∉ A.1)
      ℬ.Nonempty ∧ 𝒞.Nonempty ∧ Disjoint ℬ 𝒞 ∧
        ℬ ∪ 𝒞 = vecSupport ε ∧ ℬ.card + 𝒞.card = hammingWt ε := by
  obtain ⟨A₁, A₂, hne, hε₁, hε₂⟩ := one_lt_hammingWt_iff.mp hwt
  have hc₁ : A₁.1.card = d := mem_subsetFamily_iff.mp A₁.2
  have hc₂ : A₂.1.card = d := mem_subsetFamily_iff.mp A₂.2
  obtain ⟨i₀, hi₀₁, hi₀₂⟩ := Finset.not_subset.mp fun hsub ↦
    hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [hc₁, hc₂])))
  have hdm : d < m := by
    have hc : (insert i₀ A₂.1).card = d + 1 := by rw [Finset.card_insert_of_notMem hi₀₂, hc₂]
    have hle : (insert i₀ A₂.1).card ≤ m := by
      simpa using Finset.card_le_card (Finset.subset_univ (insert i₀ A₂.1))
    omega
  refine ⟨i₀, hdm, by omega,
    ⟨A₁, Finset.mem_filter.mpr ⟨mem_vecSupport_iff_eq_one.mpr hε₁, hi₀₁⟩⟩,
    ⟨A₂, Finset.mem_filter.mpr ⟨mem_vecSupport_iff_eq_one.mpr hε₂, hi₀₂⟩⟩,
    Finset.disjoint_filter.mpr (fun _ _ h1 h2 ↦ h2 h1),
    Finset.filter_union_filter_not_eq (fun A ↦ i₀ ∈ A.1) (vecSupport ε), ?_⟩
  rw [hammingWt_def]
  exact Finset.card_filter_add_card_filter_not (s := vecSupport ε)
    (fun A : subsetFamily m d ↦ i₀ ∈ A.1)

section CoordSplitting

variable {F : Type*} {m : ℕ}

/-- Order-preserving bijection `Fin (m - 1) ≃ {i : Fin m // i ≠ i₀}` skipping `i₀ : Fin m`. -/
def finComplEquiv (i₀ : Fin m) : Fin (m - 1) ≃ {i : Fin m // i ≠ i₀} where
  toFun j := if hj : (j : ℕ) < (i₀ : ℕ) then
      ⟨⟨j, by have := i₀.isLt; omega⟩, fun h ↦ by have hv := congrArg Fin.val h; simp at hv; omega⟩
    else ⟨⟨j + 1, by have := j.isLt; have := i₀.isLt; omega⟩, fun h ↦ by
      have hv := congrArg Fin.val h; simp at hv; omega⟩
  invFun i := if hi : (i.1 : ℕ) < (i₀ : ℕ) then
      ⟨i.1, by have := i.1.isLt; have := i₀.isLt; omega⟩
    else ⟨i.1 - 1, by have := i.1.isLt; have := Fin.val_ne_of_ne i.2; omega⟩
  left_inv j := by
    ext; by_cases hj : (j : ℕ) < (i₀ : ℕ)
    · simp [hj]
    · simp [hj, show ¬ ((j : ℕ) + 1 < (i₀ : ℕ)) by omega]
  right_inv := fun ⟨i, hi⟩ ↦ by
    ext; have hne := Fin.val_ne_of_ne hi; by_cases hlt : (i : ℕ) < (i₀ : ℕ)
    · simp [hlt]
    · simp [hlt, show ¬ ((i : ℕ) - 1 < (i₀ : ℕ)) by omega]; omega

/-- Reassembly equivalence `F × (Fin (m - 1) → F) ≃ (Fin m → F)` sending `(a₀, l)` to the tuple
taking value `a₀` at `i₀` and `l ((finComplEquiv i₀).symm ⟨i, h⟩)` at `i ≠ i₀`. -/
def splitCoordEquiv (i₀ : Fin m) : F × (Fin (m - 1) → F) ≃ (Fin m → F) where
  toFun p i := if h : i = i₀ then p.1 else p.2 ((finComplEquiv i₀).symm ⟨i, h⟩)
  invFun a := (a i₀, fun j ↦ a (finComplEquiv i₀ j).1)
  left_inv := fun ⟨_, _⟩ ↦ by
    ext
    · simp
    · rename_i j; simp [(finComplEquiv i₀ j).2]
  right_inv a := by
    ext i; rcases eq_or_ne i i₀ with rfl | h
    · simp
    · simp [h]

/-- Definitional formula for `splitCoordEquiv`. -/
theorem splitCoordEquiv_def (i₀ : Fin m) (p : F × (Fin (m - 1) → F)) (i : Fin m) :
    splitCoordEquiv i₀ p i =
      if h : i = i₀ then p.1 else p.2 ((finComplEquiv i₀).symm ⟨i, h⟩) := by rfl

@[simp, grind =]
theorem splitCoordEquiv_apply_self (i₀ : Fin m) (a₀ : F) (l : Fin (m - 1) → F) :
    splitCoordEquiv i₀ (a₀, l) i₀ = a₀ := by simp [splitCoordEquiv_def]

theorem splitCoordEquiv_apply_of_ne (i₀ : Fin m) (a₀ : F) (l : Fin (m - 1) → F) {i : Fin m}
    (hi : i ≠ i₀) : splitCoordEquiv i₀ (a₀, l) i = l ((finComplEquiv i₀).symm ⟨i, hi⟩) := by
  simp [splitCoordEquiv_def, hi]

@[simp, grind =]
theorem splitCoordEquiv_apply_finComplEquiv (i₀ : Fin m) (a₀ : F) (l : Fin (m - 1) → F)
    (j : Fin (m - 1)) : splitCoordEquiv i₀ (a₀, l) (finComplEquiv i₀ j).1 = l j := by
  simp [splitCoordEquiv_def, (finComplEquiv i₀ j).2]

@[simp, grind =]
theorem splitCoordEquiv_symm_apply (i₀ : Fin m) (a : Fin m → F) :
    (splitCoordEquiv i₀).symm a = (a i₀, fun j ↦ a (finComplEquiv i₀ j).1) := by rfl

end CoordSplitting

section CommSemiringPolys

variable {F : Type*} [CommSemiring F] {d m : ℕ}

/-- Shparlinski's specialized univariate polynomial $F(X) \in F[X]$ in $a_{i_0}$. -/
noncomputable def shparlinskiPolyF (i₀ : Fin m) (ℬ : Finset (subsetFamily m d)) (f : F[X])
    (l : Fin (m - 1) → F) : F[X] :=
  ∏ A ∈ ℬ, f.comp
    (C (∏ i ∈ A.1.erase i₀, if h : i = i₀ then 1 else l ((finComplEquiv i₀).symm ⟨i, h⟩)) * X)

/-- Definitional formula for `shparlinskiPolyF`. -/
theorem shparlinskiPolyF_def (i₀ : Fin m) (ℬ : Finset (subsetFamily m d)) (f : F[X])
    (l : Fin (m - 1) → F) : shparlinskiPolyF i₀ ℬ f l = ∏ A ∈ ℬ, f.comp (C (∏ i ∈ A.1.erase i₀,
      if h : i = i₀ then 1 else l ((finComplEquiv i₀).symm ⟨i, h⟩)) * X) := by rfl

/-- Shparlinski's specialized univariate polynomial $G(X) \in F[X]$ in the dilation variable $b$.
-/
noncomputable def shparlinskiPolyG (i₀ : Fin m) (d : ℕ) (𝒞 : Finset (subsetFamily m d))
    (f : F[X]) (l : Fin (m - 1) → F) : F[X] :=
  ∏ A ∈ 𝒞, f.comp
    (C (∏ i ∈ A.1, if h : i = i₀ then 1 else l ((finComplEquiv i₀).symm ⟨i, h⟩)) * X ^ d)

/-- Definitional formula for `shparlinskiPolyG`. -/
theorem shparlinskiPolyG_def (i₀ : Fin m) (d : ℕ) (𝒞 : Finset (subsetFamily m d))
    (f : F[X]) (l : Fin (m - 1) → F) : shparlinskiPolyG i₀ d 𝒞 f l = ∏ A ∈ 𝒞, f.comp (C (∏ i ∈ A.1,
      if h : i = i₀ then 1 else l ((finComplEquiv i₀).symm ⟨i, h⟩)) * X ^ d) := by rfl

@[simp]
theorem eval_shparlinskiPolyF (i₀ : Fin m) (ℬ : Finset (subsetFamily m d)) (f : F[X])
    (l : Fin (m - 1) → F) (a₀ : F) : (shparlinskiPolyF i₀ ℬ f l).eval a₀ = ∏ A ∈ ℬ, f.eval
      ((∏ i ∈ A.1.erase i₀,
        if h : i = i₀ then 1 else l ((finComplEquiv i₀).symm ⟨i, h⟩)) * a₀) := by
  simp [shparlinskiPolyF_def, eval_prod, eval_comp]

@[simp]
theorem eval_shparlinskiPolyG (i₀ : Fin m) (d : ℕ) (𝒞 : Finset (subsetFamily m d))
    (f : F[X]) (l : Fin (m - 1) → F) (b : F) :
    (shparlinskiPolyG i₀ d 𝒞 f l).eval b = ∏ A ∈ 𝒞, f.eval
      ((∏ i ∈ A.1, if h : i = i₀ then 1 else l ((finComplEquiv i₀).symm ⟨i, h⟩)) * b ^ d) := by
  simp [shparlinskiPolyG_def, eval_prod, eval_comp]

/-- When every `A ∈ ℬ` contains `i₀`, evaluating `shparlinskiPolyF i₀ ℬ f l` at `a₀` recovers
`∏ A ∈ ℬ, f.eval (∏ i ∈ A.1, splitCoordEquiv i₀ (a₀, l) i)`. -/
theorem eval_shparlinskiPolyF_eq_prod_splitCoordEquiv (i₀ : Fin m)
    {ℬ : Finset (subsetFamily m d)} (hℬ : ∀ A ∈ ℬ, i₀ ∈ A.1) (f : F[X])
    (l : Fin (m - 1) → F) (a₀ : F) : (shparlinskiPolyF i₀ ℬ f l).eval a₀ =
      ∏ A ∈ ℬ, f.eval (∏ i ∈ A.1, splitCoordEquiv i₀ (a₀, l) i) := by
  rw [eval_shparlinskiPolyF]
  refine Finset.prod_congr rfl fun A hA ↦ congrArg f.eval ?_
  rw [← Finset.mul_prod_erase A.1 (splitCoordEquiv i₀ (a₀, l)) (hℬ A hA),
    splitCoordEquiv_apply_self, mul_comm]
  exact congrArg (a₀ * ·) (Finset.prod_congr rfl fun i hi ↦ by
    simp [splitCoordEquiv_def, Finset.ne_of_mem_erase hi])

/-- When no `A ∈ 𝒞` contains `i₀`, evaluating `shparlinskiPolyG i₀ d 𝒞 f l` at `b` recovers
`∏ A ∈ 𝒞, f.eval (b ^ d * ∏ i ∈ A.1, splitCoordEquiv i₀ (a₀, l) i)` for any `a₀ : F`. -/
theorem eval_shparlinskiPolyG_eq_prod_splitCoordEquiv (i₀ : Fin m)
    {𝒞 : Finset (subsetFamily m d)} (h𝒞 : ∀ A ∈ 𝒞, i₀ ∉ A.1) (f : F[X])
    (l : Fin (m - 1) → F) (a₀ b : F) : (shparlinskiPolyG i₀ d 𝒞 f l).eval b =
      ∏ A ∈ 𝒞, f.eval (b ^ d * ∏ i ∈ A.1, splitCoordEquiv i₀ (a₀, l) i) := by
  rw [eval_shparlinskiPolyG]
  refine Finset.prod_congr rfl fun A hA ↦ congrArg f.eval ?_
  rw [mul_comm]
  exact congrArg (b ^ d * ·) (Finset.prod_congr rfl fun i hi ↦ by
    have hne : i ≠ i₀ := fun heq ↦ h𝒞 A hA (heq ▸ hi)
    simp [splitCoordEquiv_def, hne])

end CommSemiringPolys

section FieldPolys

variable {F : Type*} [Field F] {d m : ℕ}

/-- Parametric lift of `shparlinskiPolyF` to `(MvPolynomial (Fin (m - 1)) (AlgebraicClosure F))[X]`,
replacing `l j` by `MvPolynomial.X j`. -/
noncomputable def shparlinskiParamPolyF (i₀ : Fin m) (ℬ : Finset (subsetFamily m d))
    (f : F[X]) : (MvPolynomial (Fin (m - 1)) (AlgebraicClosure F))[X] :=
  ∏ A ∈ ℬ, ((f.map (algebraMap F (AlgebraicClosure F))).map MvPolynomial.C).comp
    (C (∏ i ∈ A.1.erase i₀,
      if h : i = i₀ then 1 else MvPolynomial.X ((finComplEquiv i₀).symm ⟨i, h⟩)) * X)

/-- Definitional formula for `shparlinskiParamPolyF`. -/
theorem shparlinskiParamPolyF_def (i₀ : Fin m) (ℬ : Finset (subsetFamily m d)) (f : F[X]) :
    shparlinskiParamPolyF i₀ ℬ f =
      ∏ A ∈ ℬ, ((f.map (algebraMap F (AlgebraicClosure F))).map MvPolynomial.C).comp
        (C (∏ i ∈ A.1.erase i₀,
          if h : i = i₀ then 1 else MvPolynomial.X ((finComplEquiv i₀).symm ⟨i, h⟩)) * X) := by rfl

/-- Parametric lift of `shparlinskiPolyG` to `(MvPolynomial (Fin (m - 1)) (AlgebraicClosure F))[X]`,
replacing `l j` by `MvPolynomial.X j`. -/
noncomputable def shparlinskiParamPolyG (i₀ : Fin m) (d : ℕ) (𝒞 : Finset (subsetFamily m d))
    (f : F[X]) : (MvPolynomial (Fin (m - 1)) (AlgebraicClosure F))[X] :=
  ∏ A ∈ 𝒞, ((f.map (algebraMap F (AlgebraicClosure F))).map MvPolynomial.C).comp
    (C (∏ i ∈ A.1,
      if h : i = i₀ then 1 else MvPolynomial.X ((finComplEquiv i₀).symm ⟨i, h⟩)) * X ^ d)

/-- Definitional formula for `shparlinskiParamPolyG`. -/
theorem shparlinskiParamPolyG_def (i₀ : Fin m) (d : ℕ) (𝒞 : Finset (subsetFamily m d))
    (f : F[X]) : shparlinskiParamPolyG i₀ d 𝒞 f =
      ∏ A ∈ 𝒞, ((f.map (algebraMap F (AlgebraicClosure F))).map MvPolynomial.C).comp
        (C (∏ i ∈ A.1,
          if h : i = i₀ then 1 else MvPolynomial.X ((finComplEquiv i₀).symm ⟨i, h⟩)) * X ^ d) := by
  rfl

private lemma map_prod_comp_param_eq {R S ι : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (s : Finset ι) {p : R[X]} {q : S[X]} (hpq : p.map φ = q)
    (T : ι → Finset (Fin m)) (i₀ : Fin m) (u : Fin (m - 1) → R) (v : Fin (m - 1) → S)
    (huv : ∀ j, φ (u j) = v j) (k : ℕ) :
    (∏ a ∈ s, p.comp (C (∏ i ∈ T a,
        if h : i = i₀ then 1 else u ((finComplEquiv i₀).symm ⟨i, h⟩)) * X ^ k)).map φ =
      ∏ a ∈ s, q.comp (C (∏ i ∈ T a,
        if h : i = i₀ then 1 else v ((finComplEquiv i₀).symm ⟨i, h⟩)) * X ^ k) := by
  rw [Polynomial.map_prod]; refine Finset.prod_congr rfl fun a _ ↦ ?_
  rw [Polynomial.map_comp, hpq, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]
  congr 3; rw [map_prod]; exact Finset.prod_congr rfl fun i _ ↦ by split_ifs <;> simp [huv]

/-- Specializing `shparlinskiParamPolyF i₀ ℬ f` at `l' : Fin (m - 1) → AlgebraicClosure F` yields
`shparlinskiPolyF i₀ ℬ (f.map (algebraMap F (AlgebraicClosure F))) l'`. -/
theorem map_eval_shparlinskiParamPolyF (i₀ : Fin m) (ℬ : Finset (subsetFamily m d))
    (f : F[X]) (l' : Fin (m - 1) → AlgebraicClosure F) :
    (shparlinskiParamPolyF i₀ ℬ f).map (MvPolynomial.eval l') =
      shparlinskiPolyF i₀ ℬ (f.map (algebraMap F (AlgebraicClosure F))) l' := by
  have hC : ((f.map (algebraMap F (AlgebraicClosure F))).map MvPolynomial.C).map
      (MvPolynomial.eval l') = f.map (algebraMap F (AlgebraicClosure F)) := by ext; simp
  simpa [shparlinskiParamPolyF_def, shparlinskiPolyF_def] using map_prod_comp_param_eq
    (MvPolynomial.eval l') ℬ hC (fun A ↦ A.1.erase i₀) i₀ MvPolynomial.X l' (by simp) 1

/-- Specializing `shparlinskiParamPolyG i₀ d 𝒞 f` at `l' : Fin (m - 1) → AlgebraicClosure F` yields
`shparlinskiPolyG i₀ d 𝒞 (f.map (algebraMap F (AlgebraicClosure F))) l'`. -/
theorem map_eval_shparlinskiParamPolyG (i₀ : Fin m) (d : ℕ)
    (𝒞 : Finset (subsetFamily m d)) (f : F[X]) (l' : Fin (m - 1) → AlgebraicClosure F) :
    (shparlinskiParamPolyG i₀ d 𝒞 f).map (MvPolynomial.eval l') =
      shparlinskiPolyG i₀ d 𝒞 (f.map (algebraMap F (AlgebraicClosure F))) l' := by
  have hC : ((f.map (algebraMap F (AlgebraicClosure F))).map MvPolynomial.C).map
      (MvPolynomial.eval l') = f.map (algebraMap F (AlgebraicClosure F)) := by ext; simp
  exact map_prod_comp_param_eq (MvPolynomial.eval l') 𝒞 hC Subtype.val i₀ MvPolynomial.X l'
    (by simp) d

/-- Specializing `shparlinskiParamPolyF i₀ ℬ f` at `l : Fin (m - 1) → F` agrees with mapping
`shparlinskiPolyF i₀ ℬ f l` to `AlgebraicClosure F`. -/
@[simp]
theorem map_eval_comp_shparlinskiParamPolyF (i₀ : Fin m) (ℬ : Finset (subsetFamily m d))
    (f : F[X]) (l : Fin (m - 1) → F) :
    (shparlinskiParamPolyF i₀ ℬ f).map
        (MvPolynomial.eval (algebraMap F (AlgebraicClosure F) ∘ l)) =
      (shparlinskiPolyF i₀ ℬ f l).map (algebraMap F (AlgebraicClosure F)) := by
  rw [map_eval_shparlinskiParamPolyF]
  simpa [shparlinskiPolyF_def] using (map_prod_comp_param_eq (algebraMap F (AlgebraicClosure F))
    ℬ (p := f) rfl (fun A ↦ A.1.erase i₀) i₀ l (algebraMap F (AlgebraicClosure F) ∘ l)
    (fun _ ↦ rfl) 1).symm

/-- Specializing `shparlinskiParamPolyG i₀ d 𝒞 f` at `l : Fin (m - 1) → F` agrees with mapping
`shparlinskiPolyG i₀ d 𝒞 f l` to `AlgebraicClosure F`. -/
@[simp]
theorem map_eval_comp_shparlinskiParamPolyG (i₀ : Fin m) (d : ℕ)
    (𝒞 : Finset (subsetFamily m d)) (f : F[X]) (l : Fin (m - 1) → F) :
    (shparlinskiParamPolyG i₀ d 𝒞 f).map
        (MvPolynomial.eval (algebraMap F (AlgebraicClosure F) ∘ l)) =
      (shparlinskiPolyG i₀ d 𝒞 f l).map (algebraMap F (AlgebraicClosure F)) := by
  rw [map_eval_shparlinskiParamPolyG]
  exact (map_prod_comp_param_eq (algebraMap F (AlgebraicClosure F)) 𝒞 (p := f) rfl Subtype.val i₀
    l (algebraMap F (AlgebraicClosure F) ∘ l) (fun _ ↦ rfl) d).symm

end FieldPolys

section FactoredSum

variable {F : Type*} [Field F] {d m : ℕ}

/-- Shparlinski's multiplicative dilation bijection on `F ^ m` for `b : Fˣ`, scaling coordinate
`i₀` by `(b ^ (d - 1))⁻¹` and every other coordinate by `b`. -/
def shparlinskiDilationEquiv (d : ℕ) (i₀ : Fin m) (b : Fˣ) : (Fin m → F) ≃ (Fin m → F) where
  toFun a i := if i = i₀ then a i₀ * ((b : F) ^ (d - 1))⁻¹ else a i * (b : F)
  invFun a i := if i = i₀ then a i₀ * (b : F) ^ (d - 1) else a i * (b : F)⁻¹
  left_inv a := by
    ext i; rcases eq_or_ne i i₀ with rfl | h
    · simp
    · simp [h]
  right_inv a := by
    ext i; rcases eq_or_ne i i₀ with rfl | h
    · simp
    · simp [h]

/-- Definitional formula for `shparlinskiDilationEquiv`. -/
theorem shparlinskiDilationEquiv_def (d : ℕ) (i₀ : Fin m) (b : Fˣ) (a : Fin m → F) (i : Fin m) :
    shparlinskiDilationEquiv d i₀ b a i =
      if i = i₀ then a i₀ * ((b : F) ^ (d - 1))⁻¹ else a i * (b : F) := by rfl

/-- For `A` containing `i₀`, `∏ i ∈ A.1, a i` is invariant under `shparlinskiDilationEquiv d i₀ b`.
-/
theorem prod_shparlinskiDilationEquiv_of_mem (i₀ : Fin m) (b : Fˣ) (a : Fin m → F)
    {A : subsetFamily m d} (hi₀ : i₀ ∈ A.1) :
    ∏ i ∈ A.1, shparlinskiDilationEquiv d i₀ b a i = ∏ i ∈ A.1, a i := by
  have hcard : (A.1.erase i₀).card = d - 1 := by
    rw [Finset.card_erase_of_mem hi₀, mem_subsetFamily_iff.mp A.2]
  have hhead : shparlinskiDilationEquiv d i₀ b a i₀ = a i₀ * ((b : F) ^ (d - 1))⁻¹ := by
    simp [shparlinskiDilationEquiv_def]
  have herase : ∏ i ∈ A.1.erase i₀, shparlinskiDilationEquiv d i₀ b a i =
      (∏ i ∈ A.1.erase i₀, a i) * (b : F) ^ (d - 1) := by
    rw [Finset.prod_congr rfl (g := fun i ↦ a i * (b : F)) fun i hi ↦ by
      simp [shparlinskiDilationEquiv_def, Finset.ne_of_mem_erase hi],
      Finset.prod_mul_distrib, Finset.prod_const, hcard]
  rw [← Finset.mul_prod_erase A.1 _ hi₀, hhead, herase]
  calc
    a i₀ * ((b : F) ^ (d - 1))⁻¹ * ((∏ i ∈ A.1.erase i₀, a i) * (b : F) ^ (d - 1))
      = (a i₀ * ∏ i ∈ A.1.erase i₀, a i) * (((b : F) ^ (d - 1))⁻¹ * (b : F) ^ (d - 1)) := by ring
    _ = ∏ i ∈ A.1, a i := by
          rw [inv_mul_cancel₀ (pow_ne_zero (d - 1) b.ne_zero), mul_one,
            Finset.mul_prod_erase A.1 a hi₀]

/-- For `A` not containing `i₀`, `shparlinskiDilationEquiv d i₀ b` scales `∏ i ∈ A.1, a i` by
`(b : F) ^ d`. -/
theorem prod_shparlinskiDilationEquiv_of_notMem (i₀ : Fin m) (b : Fˣ) (a : Fin m → F)
    {A : subsetFamily m d} (hi₀ : i₀ ∉ A.1) :
    ∏ i ∈ A.1, shparlinskiDilationEquiv d i₀ b a i = (b : F) ^ d * ∏ i ∈ A.1, a i := by
  rw [Finset.prod_congr rfl (g := fun i ↦ a i * (b : F)) fun i hi ↦ by
    have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hi)
    simp [shparlinskiDilationEquiv_def, hne],
    Finset.prod_mul_distrib, Finset.prod_const, mem_subsetFamily_iff.mp A.2, mul_comm]

/-- Shparlinski's factored double-sum formula for `genDiophantineCharSum`. -/
theorem genDiophantineCharSum_eq_factored_sum [Fintype F] [DecidableEq F] (i₀ : Fin m) (f : F[X])
    (ε : subsetFamily m d → Fin 2) :
    let ℬ := (vecSupport ε).filter (fun A ↦ i₀ ∈ A.1)
    let 𝒞 := (vecSupport ε).filter (fun A ↦ i₀ ∉ A.1)
    genDiophantineCharSum F f ε = ((Fintype.card F : ℝ) - 1)⁻¹ *
      ∑ l : Fin (m - 1) → F,
        (∑ a₀ : F, (quadraticChar F ((shparlinskiPolyF i₀ ℬ f l).eval a₀) : ℝ)) *
        (∑ b : Fˣ, (quadraticChar F ((shparlinskiPolyG i₀ d 𝒞 f l).eval (b : F)) : ℝ)) := by
  intro ℬ 𝒞
  have hdisj : Disjoint ℬ 𝒞 := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hunion : ℬ ∪ 𝒞 = vecSupport ε :=
    Finset.filter_union_filter_not_eq (fun A ↦ i₀ ∈ A.1) (vecSupport ε)
  have hℬ : ∀ A ∈ ℬ, i₀ ∈ A.1 := fun _ hA ↦ (Finset.mem_filter.mp hA).2
  have h𝒞 : ∀ A ∈ 𝒞, i₀ ∉ A.1 := fun _ hA ↦ (Finset.mem_filter.mp hA).2
  have hdil : ∀ b : Fˣ, genDiophantineCharSum F f ε = ∑ a : Fin m → F,
      (∏ A ∈ ℬ, (quadraticChar F (f.eval (∏ i ∈ A.1, a i)) : ℝ)) *
      (∏ A ∈ 𝒞, (quadraticChar F (f.eval ((b : F) ^ d * ∏ i ∈ A.1, a i)) : ℝ)) := fun b ↦ by
    rw [genDiophantineCharSum_eq_sum_prod_vecSupport,
      ← Equiv.sum_comp (shparlinskiDilationEquiv d i₀ b)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← hunion, Finset.prod_union hdisj]
    exact congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun A hA ↦ by
        rw [prod_shparlinskiDilationEquiv_of_mem i₀ b a (hℬ A hA)])
      (Finset.prod_congr rfl fun A hA ↦ by
        rw [prod_shparlinskiDilationEquiv_of_notMem i₀ b a (h𝒞 A hA)])
  have hcard_units : ((Fintype.card Fˣ : ℕ) : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  have hcard_ne : (Fintype.card F : ℝ) - 1 ≠ 0 := by
    have hlt : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
    linarith
  rw [show genDiophantineCharSum F f ε =
      ((Fintype.card F : ℝ) - 1)⁻¹ * ∑ _b : Fˣ, genDiophantineCharSum F f ε by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_units,
      inv_mul_cancel_left₀ hcard_ne]]
  congr 1
  have hstep : ∀ b : Fˣ, genDiophantineCharSum F f ε = ∑ l : Fin (m - 1) → F, ∑ a₀ : F,
      (quadraticChar F ((shparlinskiPolyF i₀ ℬ f l).eval a₀) : ℝ) *
      (quadraticChar F ((shparlinskiPolyG i₀ d 𝒞 f l).eval (b : F)) : ℝ) := fun b ↦ by
    rw [hdil b, ← Equiv.sum_comp (splitCoordEquiv i₀), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun a₀ _ ↦ ?_
    rw [eval_shparlinskiPolyF_eq_prod_splitCoordEquiv i₀ hℬ f l a₀,
      eval_shparlinskiPolyG_eq_prod_splitCoordEquiv i₀ h𝒞 f l a₀ (b : F),
      map_prod, map_prod, Int.cast_prod, Int.cast_prod]
  rw [Finset.sum_congr rfl fun b _ ↦ hstep b, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.sum_mul_sum, Finset.sum_comm]

end FactoredSum

section DegreeBounds

private lemma natDegree_prod_comp_C_mul_X_pow_le {R ι : Type*} [CommSemiring R] (s : Finset ι)
    {p : R[X]} {D : ℕ} (hp : p.natDegree ≤ D) (c : ι → R) (k : ℕ) :
    (∏ a ∈ s, p.comp (C (c a) * X ^ k)).natDegree ≤ k * s.card * D := by
  classical
  have hprod : ∀ t : Finset ι, (∏ a ∈ t, p.comp (C (c a) * X ^ k)).natDegree ≤
      ∑ a ∈ t, (p.comp (C (c a) * X ^ k)).natDegree := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      exact natDegree_mul_le.trans (Nat.add_le_add_left ih _)
  refine (hprod s).trans ?_
  calc
    ∑ a ∈ s, (p.comp (C (c a) * X ^ k)).natDegree ≤ ∑ _a ∈ s, (D * k) :=
        Finset.sum_le_sum fun _ _ ↦ natDegree_comp_le.trans
          (Nat.mul_le_mul hp (natDegree_mul_le.trans (by simpa using natDegree_X_pow_le k)))
    _ = k * s.card * D := by rw [Finset.sum_const, smul_eq_mul]; ring

/-- The `X`-degree of `shparlinskiPolyF i₀ ℬ f l` is at most `ℬ.card * f.natDegree`. -/
theorem natDegree_shparlinskiPolyF_le {F : Type*} [CommSemiring F] {d m : ℕ} (i₀ : Fin m)
    (ℬ : Finset (subsetFamily m d)) (f : F[X]) (l : Fin (m - 1) → F) :
    (shparlinskiPolyF i₀ ℬ f l).natDegree ≤ ℬ.card * f.natDegree := by
  simpa [shparlinskiPolyF_def] using natDegree_prod_comp_C_mul_X_pow_le ℬ le_rfl
    (fun A : subsetFamily m d ↦
      ∏ i ∈ A.1.erase i₀, if h : i = i₀ then 1 else l ((finComplEquiv i₀).symm ⟨i, h⟩)) 1

/-- The `X`-degree of `shparlinskiPolyG i₀ d 𝒞 f l` is at most `d * 𝒞.card * f.natDegree`. -/
theorem natDegree_shparlinskiPolyG_le {F : Type*} [CommSemiring F] {m : ℕ} (i₀ : Fin m) (d : ℕ)
    (𝒞 : Finset (subsetFamily m d)) (f : F[X]) (l : Fin (m - 1) → F) :
    (shparlinskiPolyG i₀ d 𝒞 f l).natDegree ≤ d * 𝒞.card * f.natDegree :=
  natDegree_prod_comp_C_mul_X_pow_le 𝒞 le_rfl _ d

/-- The `X`-degree of `shparlinskiParamPolyF i₀ ℬ f` is at most `ℬ.card * f.natDegree`. -/
theorem natDegree_shparlinskiParamPolyF_le {F : Type*} [Field F] {d m : ℕ} (i₀ : Fin m)
    (ℬ : Finset (subsetFamily m d)) (f : F[X]) :
    (shparlinskiParamPolyF i₀ ℬ f).natDegree ≤ ℬ.card * f.natDegree := by
  have hf_le : (((f.map (algebraMap F (AlgebraicClosure F))).map
      (MvPolynomial.C : AlgebraicClosure F →+*
        MvPolynomial (Fin (m - 1)) (AlgebraicClosure F)))).natDegree ≤ f.natDegree :=
    natDegree_map_le.trans natDegree_map_le
  simpa [shparlinskiParamPolyF_def] using natDegree_prod_comp_C_mul_X_pow_le ℬ hf_le
    (fun A : subsetFamily m d ↦ ∏ i ∈ A.1.erase i₀,
      if h : i = i₀ then 1 else MvPolynomial.X ((finComplEquiv i₀).symm ⟨i, h⟩)) 1

/-- The `X`-degree of `shparlinskiParamPolyG i₀ d 𝒞 f` is at most `d * 𝒞.card * f.natDegree`. -/
theorem natDegree_shparlinskiParamPolyG_le {F : Type*} [Field F] {m : ℕ} (i₀ : Fin m) (d : ℕ)
    (𝒞 : Finset (subsetFamily m d)) (f : F[X]) :
    (shparlinskiParamPolyG i₀ d 𝒞 f).natDegree ≤ d * 𝒞.card * f.natDegree :=
  natDegree_prod_comp_C_mul_X_pow_le 𝒞 (natDegree_map_le.trans natDegree_map_le) _ d

private lemma totalDegree_finset_sum_le {σ K ι : Type*} [CommSemiring K] (s : Finset ι)
    (g : ι → MvPolynomial σ K) : (∑ i ∈ s, g i).totalDegree ≤ s.sup fun i ↦ (g i).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)

private lemma coeff_prod_totalDegree_le {σ K ι : Type*} [CommSemiring K] (s : Finset ι)
    (P : ι → (MvPolynomial σ K)[X]) (M : ℕ)
    (hP : ∀ a ∈ s, ∀ r, ((P a).coeff r).totalDegree ≤ M) (r : ℕ) :
    ((∏ a ∈ s, P a).coeff r).totalDegree ≤ s.card * M := by
  classical
  induction s using Finset.induction_on generalizing r with
  | empty => rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_mul, Finset.card_insert_of_notMem ha, Nat.succ_mul, add_comm]
    exact (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun pq _ ↦
      (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add
        (hP a (Finset.mem_insert_self a s) pq.1)
        (ih (fun b hb ↦ hP b (Finset.mem_insert_of_mem hb)) pq.2)))

private lemma coeff_map_C_comp_C_mul_X_pow_totalDegree_le {σ K : Type*} [CommSemiring K]
    (p : K[X]) (c : MvPolynomial σ K) (k B : ℕ) (hc : c.totalDegree ≤ B) (r : ℕ) :
    (((p.map MvPolynomial.C).comp (C c * X ^ k)).coeff r).totalDegree ≤ p.natDegree * B := by
  classical
  have hp_eq : p.map (MvPolynomial.C : K →+* MvPolynomial σ K) =
      ∑ j ∈ p.support, C (MvPolynomial.C (p.coeff j)) * X ^ j := by
    conv_lhs => rw [p.as_sum_support_C_mul_X_pow]; simp [Polynomial.map_sum]
  have hcsum : ∀ t : Finset ℕ, (∑ j ∈ t,
      ((C (MvPolynomial.C (p.coeff j)) * X ^ j).comp (C c * X ^ k))).coeff r =
      ∑ j ∈ t, ((C (MvPolynomial.C (p.coeff j)) * X ^ j).comp (C c * X ^ k)).coeff r := fun t ↦ by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coeff_add, ih]
  rw [hp_eq, sum_comp, hcsum]
  refine (totalDegree_finset_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  rw [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← pow_mul, ← mul_assoc, ← C_mul,
    coeff_C_mul, coeff_X_pow, mul_boole]
  split_ifs
  · exact (MvPolynomial.totalDegree_mul _ _).trans
      ((Nat.add_le_add (MvPolynomial.totalDegree_C (p.coeff j)).le
        (MvPolynomial.totalDegree_pow c j)).trans
        (by rw [zero_add]; exact Nat.mul_le_mul (le_natDegree_of_mem_supp j hj) hc))
  · simp

private lemma prod_param_monomial_totalDegree_le {K : Type*} [Field K] {m : ℕ} (i₀ : Fin m)
    (S : Finset (Fin m)) :
    (∏ i ∈ S, if h : i = i₀ then (1 : MvPolynomial (Fin (m - 1)) K)
      else MvPolynomial.X ((finComplEquiv i₀).symm ⟨i, h⟩)).totalDegree ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, add_comm]
    refine (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add ?_ ih)
    split_ifs <;> simp [MvPolynomial.totalDegree_X]

/-- When every `A ∈ ℬ` contains `i₀`, every `X`-coefficient of `shparlinskiParamPolyF i₀ ℬ f` has
total degree at most `(d - 1) * ℬ.card * f.natDegree` in the `m - 1` parameters. -/
theorem coeff_shparlinskiParamPolyF_totalDegree_le {F : Type*} [Field F] {d m : ℕ} (i₀ : Fin m)
    {ℬ : Finset (subsetFamily m d)} (hℬ : ∀ A ∈ ℬ, i₀ ∈ A.1) (f : F[X]) (r : ℕ) :
    ((shparlinskiParamPolyF i₀ ℬ f).coeff r).totalDegree ≤ (d - 1) * ℬ.card * f.natDegree := by
  rw [shparlinskiParamPolyF_def]
  refine (coeff_prod_totalDegree_le ℬ _ (f.natDegree * (d - 1)) (fun A hA s ↦ ?_) r).trans_eq
    (by ring)
  have hc_deg := (prod_param_monomial_totalDegree_le (K := AlgebraicClosure F) i₀
    (A.1.erase i₀)).trans_eq
      (by rw [Finset.card_erase_of_mem (hℬ A hA), mem_subsetFamily_iff.mp A.2])
  have h1 := coeff_map_C_comp_C_mul_X_pow_totalDegree_le
    (f.map (algebraMap F (AlgebraicClosure F))) _ 1 (d - 1) hc_deg s
  rw [pow_one] at h1
  exact h1.trans (Nat.mul_le_mul_right (d - 1) natDegree_map_le)

/-- Every `X`-coefficient of `shparlinskiParamPolyG i₀ d 𝒞 f` has total degree at most
`d * 𝒞.card * f.natDegree` in the `m - 1` parameters. -/
theorem coeff_shparlinskiParamPolyG_totalDegree_le {F : Type*} [Field F] {m : ℕ} (i₀ : Fin m)
    (d : ℕ) (𝒞 : Finset (subsetFamily m d)) (f : F[X]) (r : ℕ) :
    ((shparlinskiParamPolyG i₀ d 𝒞 f).coeff r).totalDegree ≤ d * 𝒞.card * f.natDegree := by
  rw [shparlinskiParamPolyG_def]
  refine (coeff_prod_totalDegree_le 𝒞 _ (f.natDegree * d) (fun A _ s ↦ ?_) r).trans_eq (by ring)
  have hc_deg := (prod_param_monomial_totalDegree_le (K := AlgebraicClosure F) i₀ A.1).trans_eq
    (mem_subsetFamily_iff.mp A.2)
  exact (coeff_map_C_comp_C_mul_X_pow_totalDegree_le
    (f.map (algebraMap F (AlgebraicClosure F))) _ d d hc_deg s).trans
      (Nat.mul_le_mul_right d natDegree_map_le)

end DegreeBounds

section UniversalNonSquare

private lemma sum_two_pow_inj : ∀ {t : ℕ} {S₁ S₂ : Finset (Fin t)},
    (∑ j ∈ S₁, 2 ^ (j : ℕ)) = ∑ j ∈ S₂, 2 ^ (j : ℕ) → S₁ = S₂
  | 0, S₁, S₂, _ => Subsingleton.elim _ _
  | t + 1, S₁, S₂, hsum => by
    have hsplit : ∀ S : Finset (Fin (t + 1)),
        ∑ j ∈ S, 2 ^ (j : ℕ) = (if 0 ∈ S then 1 else 0) +
          2 * ∑ j ∈ S.preimage Fin.succ (Fin.succ_injective t).injOn, 2 ^ (j : ℕ) := fun S ↦ by
      have h0 : ∑ j ∈ S.erase 0, 2 ^ (j : ℕ) =
          2 * ∑ j ∈ S.preimage Fin.succ (Fin.succ_injective t).injOn, 2 ^ (j : ℕ) := by
        rw [Finset.mul_sum]; symm
        refine Finset.sum_bij (fun j _ ↦ j.succ) (fun j hj ↦ Finset.mem_erase.mpr
          ⟨Fin.succ_ne_zero j, Finset.mem_preimage.mp hj⟩)
          (fun _ _ _ _ h ↦ Fin.succ_injective t h) (fun i hi ↦ ?_)
          (fun j _ ↦ by rw [Fin.val_succ, pow_succ, mul_comm])
        obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hi
        exact ⟨i.pred hne, Finset.mem_preimage.mpr (by simpa using hmem), Fin.succ_pred i hne⟩
      by_cases hm : (0 : Fin (t + 1)) ∈ S
      · rw [← Finset.add_sum_erase S _ hm, Fin.val_zero, pow_zero, h0]; simp [hm]
      · rw [← Finset.erase_eq_of_notMem hm, h0]; simp [hm]
    rw [hsplit S₁, hsplit S₂] at hsum
    have h0_iff : (0 : Fin (t + 1)) ∈ S₁ ↔ (0 : Fin (t + 1)) ∈ S₂ := by
      by_cases h1 : (0 : Fin (t + 1)) ∈ S₁ <;> by_cases h2 : (0 : Fin (t + 1)) ∈ S₂ <;>
        simp only [h1, h2, ↓reduceIte] at hsum ⊢ <;> omega
    have hpre := sum_two_pow_inj (S₁ := S₁.preimage Fin.succ (Fin.succ_injective t).injOn)
      (S₂ := S₂.preimage Fin.succ (Fin.succ_injective t).injOn) (by
        by_cases h1 : (0 : Fin (t + 1)) ∈ S₁
        · have h2 := h0_iff.mp h1; simp only [h1, h2, ↓reduceIte] at hsum; omega
        · have h2 := mt h0_iff.mpr h1; simp only [h1, h2, ↓reduceIte] at hsum; omega)
    ext i; cases i using Fin.cases with
    | zero => exact h0_iff
    | succ j => simpa using Finset.ext_iff.mp hpre j

private lemma ringChar_algClosure_ne_two {F : Type*} [Field F] (hchar : ringChar F ≠ 2) :
    ringChar (AlgebraicClosure F) ≠ 2 := by
  intro h2
  have h0K : ((2 : ℕ) : AlgebraicClosure F) = 0 :=
    (ringChar.spec (AlgebraicClosure F) 2).mpr (h2 ▸ dvd_rfl)
  have hdvd : ringChar F ∣ 2 := (ringChar.spec F 2).mp
    ((algebraMap F (AlgebraicClosure F)).injective (by rw [map_natCast, h0K, map_zero]))
  have hne1 : ringChar F ≠ 1 := CharP.ringChar_ne_one
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  have hpos : 0 < ringChar F := Nat.pos_of_dvd_of_pos hdvd (by omega)
  omega

private def toComplFinset {m : ℕ} (i₀ : Fin m) (S : Finset (Fin m)) : Finset (Fin (m - 1)) :=
  Finset.univ.filter fun j : Fin (m - 1) ↦ (finComplEquiv i₀ j).1 ∈ S

private lemma toComplFinset_eq_iff_of_notMem {m : ℕ} (i₀ : Fin m) {S₁ S₂ : Finset (Fin m)}
    (h₁ : i₀ ∉ S₁) (h₂ : i₀ ∉ S₂) :
    toComplFinset i₀ S₁ = toComplFinset i₀ S₂ ↔ S₁ = S₂ := by
  refine ⟨fun heq ↦ Finset.ext fun i ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases eq_or_ne i i₀ with rfl | hi
  · simp [h₁, h₂]
  · let j : Fin (m - 1) := (finComplEquiv i₀).symm ⟨i, hi⟩
    have hj : (finComplEquiv i₀ j).1 = i := by
      change (finComplEquiv i₀ ((finComplEquiv i₀).symm ⟨i, hi⟩)).1 = i
      rw [Equiv.apply_symm_apply]
    simpa [toComplFinset, hj] using Finset.ext_iff.mp heq j

private lemma prod_notMem_eq_prod_toComplFinset {R : Type*} [CommMonoid R] {m : ℕ} (i₀ : Fin m)
    {S : Finset (Fin m)} (hi₀ : i₀ ∉ S) (l : Fin (m - 1) → R) :
    (∏ i ∈ S, if h : i = i₀ then 1 else l ((finComplEquiv i₀).symm ⟨i, h⟩)) =
      ∏ j ∈ toComplFinset i₀ S, l j := by
  symm; refine Finset.prod_bij (fun j _ ↦ (finComplEquiv i₀ j).1)
    (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    (fun j₁ _ j₂ _ h12 ↦ (finComplEquiv i₀).injective (Subtype.ext h12))
    (fun i hi ↦ ?_) (fun j _ ↦ by simp [(finComplEquiv i₀ j).2])
  have hne : i ≠ i₀ := fun heq ↦ hi₀ (heq ▸ hi)
  refine ⟨(finComplEquiv i₀).symm ⟨i, hne⟩, ?_, by rw [Equiv.apply_symm_apply]⟩
  rw [toComplFinset, Finset.mem_filter]
  exact ⟨Finset.mem_univ _, by rw [Equiv.apply_symm_apply]; exact hi⟩

private lemma exists_not_isSquare_prod_comp_pow {K : Type*} [Field K] [IsAlgClosed K]
    (hchar : ringChar K ≠ 2) {p : K[X]} {α₀ : K} (hα₀ : α₀ ≠ 0)
    (hodd : Odd (rootMultiplicity α₀ p)) {k : ℕ} (hk : 0 < k) {t : ℕ}
    {ι : Type*} {ℐ : Finset ι} (hℐ : ℐ.Nonempty) {S : ι → Finset (Fin t)} (hinj : Set.InjOn S ℐ) :
    ∃ l₀ : Fin t → K, ¬ IsSquare (∏ a ∈ ℐ, p.comp (C (∏ j ∈ S a, l₀ j) * X ^ k)) := by
  classical
  obtain ⟨a₀, ha₀⟩ := hℐ
  have hp_ne : p ≠ 0 := (rootMultiplicity_pos'.mp hodd.pos).1
  let w : ι → ℕ := fun a ↦ ∑ j ∈ S a, 2 ^ (j : ℕ)
  have hw_ne : ∀ a ∈ ℐ.erase a₀, w a ≠ w a₀ := fun a ha heq ↦
    (Finset.mem_erase.mp ha).1 (hinj (Finset.mem_erase.mp ha).2 ha₀ (sum_two_pow_inj heq))
  let P : ι → K → K[X] := fun a α ↦ C α₀ * X ^ w a - C α * X ^ w a₀
  have hP_ne : ∀ a ∈ ℐ.erase a₀, ∀ α : K, P a α ≠ 0 := fun a ha α h0 ↦
    hα₀ (by simpa [P, coeff_X_pow, hw_ne a ha] using congrArg (fun q : K[X] ↦ q.coeff (w a)) h0)
  let Bad : Finset K :=
    insert 0 ((ℐ.erase a₀).biUnion fun a ↦ p.roots.toFinset.biUnion fun α ↦ (P a α).roots.toFinset)
  obtain ⟨t₀, ht₀_notMem⟩ := Infinite.exists_notMem_finset Bad
  have ht₀_ne : t₀ ≠ 0 := fun h0 ↦ ht₀_notMem (h0 ▸ Finset.mem_insert_self 0 _)
  let l₀ : Fin t → K := fun j ↦ t₀ ^ (2 ^ (j : ℕ))
  refine ⟨l₀, ?_⟩
  have hc_eq : ∀ a : ι, ∏ j ∈ S a, l₀ j = t₀ ^ w a := fun a ↦ by
    simp [l₀, w, Finset.prod_pow_eq_pow_sum]
  have hc_ne : ∀ a : ι, (∏ j ∈ S a, l₀ j) ≠ 0 := fun a ↦ by
    rw [hc_eq a]; exact pow_ne_zero _ ht₀_ne
  obtain ⟨β₀, hβ₀_pow⟩ := IsAlgClosed.exists_pow_nat_eq (α₀ * (∏ j ∈ S a₀, l₀ j)⁻¹) hk
  have hβ₀ : (∏ j ∈ S a₀, l₀ j) * β₀ ^ k = α₀ := by
    rw [hβ₀_pow, mul_comm, inv_mul_cancel_right₀ (hc_ne a₀)]
  have hodd₀ : Odd (rootMultiplicity β₀ (p.comp (C (∏ j ∈ S a₀, l₀ j) * X ^ k))) :=
    odd_rootMultiplicity_comp_C_mul_X_pow hchar hα₀ hodd (hc_ne a₀) hk hβ₀
  have hq₀_ne : p.comp (C (∏ j ∈ S a₀, l₀ j) * X ^ k) ≠ 0 := (rootMultiplicity_pos'.mp hodd₀.pos).1
  have heval_other : ∀ a ∈ ℐ.erase a₀,
      (p.comp (C (∏ j ∈ S a, l₀ j) * X ^ k)).eval β₀ ≠ 0 := fun a ha hev0 ↦ by
    rw [eval_comp, eval_mul, eval_C, eval_pow, eval_X] at hev0
    set α := (∏ j ∈ S a, l₀ j) * β₀ ^ k
    have hα_mem : α ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots hp_ne).mpr hev0)
    have hP_eval : (P a α).eval t₀ = 0 := by
      simp only [P, eval_sub, eval_mul, eval_C, eval_pow, eval_X, ← hc_eq a, ← hc_eq a₀]
      calc
        α₀ * (∏ j ∈ S a, l₀ j) - ((∏ j ∈ S a, l₀ j) * β₀ ^ k) * (∏ j ∈ S a₀, l₀ j)
          = (∏ j ∈ S a, l₀ j) * (α₀ - (∏ j ∈ S a₀, l₀ j) * β₀ ^ k) := by ring
        _ = 0 := by rw [hβ₀, sub_self, mul_zero]
    have ht₀_root : t₀ ∈ (P a α).roots.toFinset :=
      Multiset.mem_toFinset.mpr ((mem_roots (hP_ne a ha α)).mpr hP_eval)
    exact ht₀_notMem (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_biUnion.mpr ⟨α, hα_mem, ht₀_root⟩⟩))
  let R_rest : K[X] := ∏ a ∈ ℐ.erase a₀, p.comp (C (∏ j ∈ S a, l₀ j) * X ^ k)
  have hrest_eval : R_rest.eval β₀ ≠ 0 := by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr heval_other
  have hrest_ne : R_rest ≠ 0 := fun h0 ↦ hrest_eval (by simp [h0])
  have hprod_fac : (∏ a ∈ ℐ, p.comp (C (∏ j ∈ S a, l₀ j) * X ^ k)) =
      p.comp (C (∏ j ∈ S a₀, l₀ j) * X ^ k) * R_rest := (Finset.mul_prod_erase ℐ _ ha₀).symm
  rw [isSquare_iff_forall_even_rootMultiplicity (hprod_fac ▸ mul_ne_zero hq₀_ne hrest_ne)]
  intro hall
  have hmult_eq : rootMultiplicity β₀ (∏ a ∈ ℐ, p.comp (C (∏ j ∈ S a, l₀ j) * X ^ k)) =
      rootMultiplicity β₀ (p.comp (C (∏ j ∈ S a₀, l₀ j) * X ^ k)) := by
    rw [hprod_fac, rootMultiplicity_mul (mul_ne_zero hq₀_ne hrest_ne),
      rootMultiplicity_eq_zero (show ¬ IsRoot R_rest β₀ from hrest_eval), add_zero]
  exact (Nat.not_even_iff_odd.mpr hodd₀) (hmult_eq ▸ hall β₀)

variable {F : Type*} [Field F] {d m : ℕ}

/-- Over any field `F` of characteristic `≠ 2`, for every admissible `f : F[X]` and nonempty
`ℬ ⊆ subsetFamily m d` with `∀ A ∈ ℬ, i₀ ∈ A.1`,
`(squareParamLocus (shparlinskiParamPolyF i₀ ℬ f))ᶜ` over `AlgebraicClosure F` is nonempty. -/
theorem nonempty_compl_squareParamLocus_shparlinskiParamPolyF (hchar : ringChar F ≠ 2)
    (i₀ : Fin m) {ℬ : Finset (subsetFamily m d)} (hℬ_ne : ℬ.Nonempty)
    (hℬ : ∀ A ∈ ℬ, i₀ ∈ A.1) {f : F[X]} (hf : IsAdmissible f) :
    (squareParamLocus (shparlinskiParamPolyF i₀ ℬ f))ᶜ.Nonempty := by
  obtain ⟨α₀, hα₀, hodd⟩ := hf.exists_odd_rootMultiplicity_ne_zero_algClosure
  have hinj : Set.InjOn (fun A : subsetFamily m d ↦ toComplFinset i₀ (A.1.erase i₀)) ℬ := by
    intro A₁ hA₁ A₂ hA₂ heq
    have herase := (toComplFinset_eq_iff_of_notMem i₀ (Finset.notMem_erase i₀ A₁.1)
      (Finset.notMem_erase i₀ A₂.1)).mp heq
    exact Subtype.ext (by
      rw [← Finset.insert_erase (hℬ A₁ hA₁), ← Finset.insert_erase (hℬ A₂ hA₂), herase])
  obtain ⟨l₀, hnsq⟩ := exists_not_isSquare_prod_comp_pow (ringChar_algClosure_ne_two hchar)
    hα₀ hodd (k := 1) Nat.one_pos hℬ_ne hinj
  refine ⟨l₀, ?_⟩
  rw [Set.mem_compl_iff, mem_squareParamLocus_iff, map_eval_shparlinskiParamPolyF,
    shparlinskiPolyF_def]
  rwa [Finset.prod_congr rfl fun A _ ↦ by
    rw [← pow_one X, prod_notMem_eq_prod_toComplFinset i₀ (Finset.notMem_erase i₀ A.1) l₀]]

/-- Over any field `F` of characteristic `≠ 2` and `1 ≤ d`, for every admissible `f : F[X]` and
nonempty `𝒞 ⊆ subsetFamily m d` with `∀ A ∈ 𝒞, i₀ ∉ A.1`,
`(squareParamLocus (shparlinskiParamPolyG i₀ d 𝒞 f))ᶜ` over `AlgebraicClosure F` is nonempty. -/
theorem nonempty_compl_squareParamLocus_shparlinskiParamPolyG (hchar : ringChar F ≠ 2)
    (hd : 1 ≤ d) (i₀ : Fin m) {𝒞 : Finset (subsetFamily m d)} (h𝒞_ne : 𝒞.Nonempty)
    (h𝒞 : ∀ A ∈ 𝒞, i₀ ∉ A.1) {f : F[X]} (hf : IsAdmissible f) :
    (squareParamLocus (shparlinskiParamPolyG i₀ d 𝒞 f))ᶜ.Nonempty := by
  obtain ⟨α₀, hα₀, hodd⟩ := hf.exists_odd_rootMultiplicity_ne_zero_algClosure
  have hinj : Set.InjOn (fun A : subsetFamily m d ↦ toComplFinset i₀ A.1) 𝒞 :=
    fun A₁ hA₁ A₂ hA₂ heq ↦
      Subtype.ext ((toComplFinset_eq_iff_of_notMem i₀ (h𝒞 A₁ hA₁) (h𝒞 A₂ hA₂)).mp heq)
  obtain ⟨l₀, hnsq⟩ := exists_not_isSquare_prod_comp_pow (ringChar_algClosure_ne_two hchar)
    hα₀ hodd (k := d) (Nat.pos_of_ne_zero (by omega : d ≠ 0)) h𝒞_ne hinj
  refine ⟨l₀, ?_⟩
  rw [Set.mem_compl_iff, mem_squareParamLocus_iff, map_eval_shparlinskiParamPolyG,
    shparlinskiPolyG_def]
  rwa [Finset.prod_congr rfl fun A hA ↦ by
    rw [prod_notMem_eq_prod_toComplFinset i₀ (h𝒞 A hA) l₀]]

/-- Over a finite field `F` of characteristic `≠ 2`, for any admissible `f : F[X]` and nonempty
`ℬ ⊆ subsetFamily m d` with `∀ A ∈ ℬ, i₀ ∈ A.1`, at most
`(4 * (ℬ.card * f.natDegree) + 1) * ((d - 1) * ℬ.card * f.natDegree) * Fintype.card F ^ (m - 2)`
tuples `l : Fin (m - 1) → F` make `shparlinskiPolyF i₀ ℬ f l` a square over `AlgebraicClosure F`.
-/
theorem card_filter_isSquare_shparlinskiPolyF_le [Fintype F] (hchar : ringChar F ≠ 2) (i₀ : Fin m)
    {ℬ : Finset (subsetFamily m d)} (hℬ_ne : ℬ.Nonempty) (hℬ : ∀ A ∈ ℬ, i₀ ∈ A.1)
    {f : F[X]} (hf : IsAdmissible f)
    [DecidablePred fun l : Fin (m - 1) → F ↦
      IsSquare ((shparlinskiPolyF i₀ ℬ f l).map (algebraMap F (AlgebraicClosure F)))] :
    (Finset.univ.filter fun l : Fin (m - 1) → F ↦
        IsSquare ((shparlinskiPolyF i₀ ℬ f l).map (algebraMap F (AlgebraicClosure F)))).card ≤
      (4 * (ℬ.card * f.natDegree) + 1) * ((d - 1) * ℬ.card * f.natDegree) *
        Fintype.card F ^ (m - 2) := by
  classical
  have hset : (Finset.univ.filter fun l : Fin (m - 1) → F ↦
      IsSquare ((shparlinskiPolyF i₀ ℬ f l).map (algebraMap F (AlgebraicClosure F)))) =
      Finset.univ.filter fun l : Fin (m - 1) → F ↦ IsSquare ((shparlinskiParamPolyF i₀ ℬ f).map
        (MvPolynomial.eval (algebraMap F (AlgebraicClosure F) ∘ l))) := Finset.ext fun l ↦ by simp
  rw [hset, show m - 2 = m - 1 - 1 by omega]
  exact card_filter_squareParamLocus_le (shparlinskiParamPolyF i₀ ℬ f)
    (nonempty_compl_squareParamLocus_shparlinskiParamPolyF hchar i₀ hℬ_ne hℬ hf)
    (natDegree_shparlinskiParamPolyF_le i₀ ℬ f)
    (coeff_shparlinskiParamPolyF_totalDegree_le i₀ hℬ f)

/-- Over a finite field `F` of characteristic `≠ 2` and `1 ≤ d`, for any admissible `f : F[X]` and
nonempty `𝒞 ⊆ subsetFamily m d` with `∀ A ∈ 𝒞, i₀ ∉ A.1`, at most
`(4 * (d * 𝒞.card * f.natDegree) + 1) * (d * 𝒞.card * f.natDegree) * Fintype.card F ^ (m - 2)`
tuples `l : Fin (m - 1) → F` make `shparlinskiPolyG i₀ d 𝒞 f l` a square over `AlgebraicClosure F`.
-/
theorem card_filter_isSquare_shparlinskiPolyG_le [Fintype F] (hchar : ringChar F ≠ 2) (hd : 1 ≤ d)
    (i₀ : Fin m) {𝒞 : Finset (subsetFamily m d)} (h𝒞_ne : 𝒞.Nonempty)
    (h𝒞 : ∀ A ∈ 𝒞, i₀ ∉ A.1) {f : F[X]} (hf : IsAdmissible f)
    [DecidablePred fun l : Fin (m - 1) → F ↦
      IsSquare ((shparlinskiPolyG i₀ d 𝒞 f l).map (algebraMap F (AlgebraicClosure F)))] :
    (Finset.univ.filter fun l : Fin (m - 1) → F ↦
        IsSquare ((shparlinskiPolyG i₀ d 𝒞 f l).map (algebraMap F (AlgebraicClosure F)))).card ≤
      (4 * (d * 𝒞.card * f.natDegree) + 1) * (d * 𝒞.card * f.natDegree) *
        Fintype.card F ^ (m - 2) := by
  classical
  have hset : (Finset.univ.filter fun l : Fin (m - 1) → F ↦
      IsSquare ((shparlinskiPolyG i₀ d 𝒞 f l).map (algebraMap F (AlgebraicClosure F)))) =
      Finset.univ.filter fun l : Fin (m - 1) → F ↦ IsSquare ((shparlinskiParamPolyG i₀ d 𝒞 f).map
        (MvPolynomial.eval (algebraMap F (AlgebraicClosure F) ∘ l))) := Finset.ext fun l ↦ by simp
  rw [hset, show m - 2 = m - 1 - 1 by omega]
  exact card_filter_squareParamLocus_le (shparlinskiParamPolyG i₀ d 𝒞 f)
    (nonempty_compl_squareParamLocus_shparlinskiParamPolyG hchar hd i₀ h𝒞_ne h𝒞 hf)
    (natDegree_shparlinskiParamPolyG_le i₀ d 𝒞 f)
    (coeff_shparlinskiParamPolyG_totalDegree_le i₀ d 𝒞 f)

end UniversalNonSquare

section ZeroOneSpecialization

private lemma prod_comp_zero_one_eq {F ι : Type*} [CommSemiring F] {m : ℕ} (i₀ : Fin m)
    {ℐ : Finset ι} {S : ι → Finset (Fin m)} {c : ℕ} (hcard : ∀ a ∈ ℐ, (S a).card = c)
    (hnotMem : ∀ a ∈ ℐ, i₀ ∉ S a) (hinj : Set.InjOn S ℐ) {a₀ : ι} (ha₀ : a₀ ∈ ℐ) (f : F[X])
    (k : ℕ) :
    let l₀ : Fin (m - 1) → F := fun j ↦ if (finComplEquiv i₀ j).1 ∈ S a₀ then 1 else 0
    (∏ a ∈ ℐ, f.comp
      (C (∏ i ∈ S a, if h : i = i₀ then 1 else l₀ ((finComplEquiv i₀).symm ⟨i, h⟩)) * X ^ k)) =
      f.comp (X ^ k) * C (f.eval 0) ^ (ℐ.card - 1) := by
  classical
  intro l₀; rw [← Finset.mul_prod_erase ℐ _ ha₀]
  have hself : (∏ i ∈ S a₀,
      if h : i = i₀ then (1 : F) else l₀ ((finComplEquiv i₀).symm ⟨i, h⟩)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have hne : i ≠ i₀ := fun heq ↦ hnotMem a₀ ha₀ (heq ▸ hi)
      simp [l₀, hne, hi]
  have hother : ∀ a ∈ ℐ.erase a₀, (∏ i ∈ S a,
      if h : i = i₀ then (1 : F) else l₀ ((finComplEquiv i₀).symm ⟨i, h⟩)) = 0 := fun a ha ↦ by
    obtain ⟨hne_a, ha_mem⟩ := Finset.mem_erase.mp ha
    obtain ⟨i₁, hi₁_a, hi₁_nota₀⟩ := Finset.not_subset.mp fun hsub ↦ hne_a (hinj ha_mem ha₀
      (Finset.eq_of_subset_of_card_le hsub (by rw [hcard a ha_mem, hcard a₀ ha₀])))
    refine Finset.prod_eq_zero hi₁_a ?_
    have hne : i₁ ≠ i₀ := fun heq ↦ hnotMem a ha_mem (heq ▸ hi₁_a)
    simp [l₀, hne, hi₁_nota₀]
  have hcomp_zero : f.comp (0 : F[X]) = C (f.eval 0) := by rw [← C_0, comp_C]
  have hprod_other : (∏ a ∈ ℐ.erase a₀, f.comp
      (C (∏ i ∈ S a,
        if h : i = i₀ then 1 else l₀ ((finComplEquiv i₀).symm ⟨i, h⟩)) * X ^ k)) =
      C (f.eval 0) ^ (ℐ.card - 1) := by
    rw [Finset.prod_congr rfl fun a ha ↦ by rw [hother a ha, map_zero, zero_mul, hcomp_zero],
      Finset.prod_const, Finset.card_erase_of_mem ha₀]
  rw [hself, map_one, one_mul, hprod_other]

/-- Choosing `A_F ∈ ℬ` (`∀ A ∈ ℬ, i₀ ∈ A.1`) and setting complementary coordinates to `1` on
`A_F \ {i₀}` and `0` outside `A_F` evaluates `shparlinskiPolyF i₀ ℬ f` to
`f * C (f.eval 0) ^ (ℬ.card - 1)`. -/
theorem shparlinskiPolyF_zero_one_eq {F : Type*} [CommSemiring F] {d m : ℕ} (i₀ : Fin m)
    {ℬ : Finset (subsetFamily m d)} (hℬ : ∀ A ∈ ℬ, i₀ ∈ A.1)
    {A_F : subsetFamily m d} (hAF : A_F ∈ ℬ) (f : F[X]) :
    let l_F : Fin (m - 1) → F :=
      fun j ↦ if (finComplEquiv i₀ j).1 ∈ A_F.1.erase i₀ then 1 else 0
    shparlinskiPolyF i₀ ℬ f l_F = f * C (f.eval 0) ^ (ℬ.card - 1) := by
  intro l_F
  have hinj : Set.InjOn (fun A : subsetFamily m d ↦ A.1.erase i₀) ℬ := by
    intro A₁ hA₁ A₂ hA₂ heq; dsimp at heq
    exact Subtype.ext (by
      rw [← Finset.insert_erase (hℬ A₁ hA₁), ← Finset.insert_erase (hℬ A₂ hA₂), heq])
  simpa [shparlinskiPolyF_def, l_F] using prod_comp_zero_one_eq i₀ (c := d - 1)
    (fun A hA ↦ by rw [Finset.card_erase_of_mem (hℬ A hA), mem_subsetFamily_iff.mp A.2])
    (fun A _ ↦ Finset.notMem_erase i₀ A.1) hinj hAF f 1

/-- Choosing `A_G ∈ 𝒞` (`∀ A ∈ 𝒞, i₀ ∉ A.1`) and setting complementary coordinates to `1` on `A_G`
and `0` outside `A_G` evaluates `shparlinskiPolyG i₀ d 𝒞 f` to
`f.comp (X ^ d) * C (f.eval 0) ^ (𝒞.card - 1)`. -/
theorem shparlinskiPolyG_zero_one_eq {F : Type*} [CommSemiring F] {d m : ℕ} (i₀ : Fin m)
    {𝒞 : Finset (subsetFamily m d)} (h𝒞 : ∀ A ∈ 𝒞, i₀ ∉ A.1)
    {A_G : subsetFamily m d} (hAG : A_G ∈ 𝒞) (f : F[X]) :
    let l_G : Fin (m - 1) → F := fun j ↦ if (finComplEquiv i₀ j).1 ∈ A_G.1 then 1 else 0
    shparlinskiPolyG i₀ d 𝒞 f l_G = f.comp (X ^ d) * C (f.eval 0) ^ (𝒞.card - 1) :=
  prod_comp_zero_one_eq i₀ (fun A _ ↦ mem_subsetFamily_iff.mp A.2) h𝒞
    (fun _ _ _ _ h ↦ Subtype.ext h) hAG f d

private lemma not_isSquare_mul_C_of_not_isSquare {K : Type*} [Field K] [IsAlgClosed K]
    {p : K[X]} (hp : ¬ IsSquare p) {c : K} (hc : c ≠ 0) : ¬ IsSquare (p * C c) := by
  rintro ⟨g, hg⟩; obtain ⟨u, hu⟩ := IsAlgClosed.isSquare c⁻¹
  refine hp ⟨g * C u, ?_⟩
  calc
    p = p * C (c * c⁻¹) := by rw [mul_inv_cancel₀ hc, map_one, mul_one]
    _ = (p * C c) * C (u * u) := by rw [C_mul, mul_assoc, hu]
    _ = (g * C u) * (g * C u) := by rw [hg, C_mul]; ring

/-- Whenever an admissible polynomial `f : F[X]` over a field `F` of characteristic `≠ 2` satisfies
`f.eval 0 ≠ 0` and `1 ≤ d`, the `{0, 1}` coordinate specializations at `A_F ∈ ℬ` (`i₀ ∈ A`) and
`A_G ∈ 𝒞` (`i₀ ∉ A`) evaluate `shparlinskiPolyF` and `shparlinskiPolyG` to
`f * C (f.eval 0) ^ (ℬ.card - 1)` and `f.comp (X ^ d) * C (f.eval 0) ^ (𝒞.card - 1)`, both
non-squares over `AlgebraicClosure F`. -/
theorem shparlinski_zero_one_specialization_not_isSquare_of_eval_zero_ne_zero
    {F : Type*} [Field F] (hchar : ringChar F ≠ 2) {d m : ℕ} (hd : 1 ≤ d) (i₀ : Fin m)
    {ℬ 𝒞 : Finset (subsetFamily m d)} (hℬ : ∀ A ∈ ℬ, i₀ ∈ A.1) (h𝒞 : ∀ A ∈ 𝒞, i₀ ∉ A.1)
    {A_F A_G : subsetFamily m d} (hAF : A_F ∈ ℬ) (hAG : A_G ∈ 𝒞)
    {f : F[X]} (hf : IsAdmissible f) (hf0 : f.eval 0 ≠ 0) :
    let l_F : Fin (m - 1) → F :=
      fun j ↦ if (finComplEquiv i₀ j).1 ∈ A_F.1.erase i₀ then 1 else 0
    let l_G : Fin (m - 1) → F := fun j ↦ if (finComplEquiv i₀ j).1 ∈ A_G.1 then 1 else 0
    (shparlinskiPolyF i₀ ℬ f l_F = f * C (f.eval 0) ^ (ℬ.card - 1) ∧
        ¬ IsSquare ((shparlinskiPolyF i₀ ℬ f l_F).map (algebraMap F (AlgebraicClosure F)))) ∧
      (shparlinskiPolyG i₀ d 𝒞 f l_G = f.comp (X ^ d) * C (f.eval 0) ^ (𝒞.card - 1) ∧
        ¬ IsSquare ((shparlinskiPolyG i₀ d 𝒞 f l_G).map (algebraMap F (AlgebraicClosure F)))) := by
  intro l_F l_G
  have heqF := shparlinskiPolyF_zero_one_eq i₀ hℬ hAF f
  have heqG := shparlinskiPolyG_zero_one_eq i₀ h𝒞 hAG f
  have hcF : algebraMap F (AlgebraicClosure F) (f.eval 0 ^ (ℬ.card - 1)) ≠ 0 :=
    (_root_.map_ne_zero (algebraMap F (AlgebraicClosure F))).mpr (pow_ne_zero _ hf0)
  have hcG : algebraMap F (AlgebraicClosure F) (f.eval 0 ^ (𝒞.card - 1)) ≠ 0 :=
    (_root_.map_ne_zero (algebraMap F (AlgebraicClosure F))).mpr (pow_ne_zero _ hf0)
  refine ⟨⟨heqF, ?_⟩, ⟨heqG, ?_⟩⟩
  · rw [heqF, ← C_pow, Polynomial.map_mul, map_C]
    exact not_isSquare_mul_C_of_not_isSquare hf.not_isSquare_algClosure hcF
  · rw [heqG, ← C_pow, Polynomial.map_mul, map_C]
    exact not_isSquare_mul_C_of_not_isSquare
      (hf.not_isSquare_comp_X_pow_algClosure hchar (Nat.pos_of_ne_zero (by omega : d ≠ 0))) hcG

/-- Local primality instance for `ZMod 7`. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Counterexample to the `{0, 1}` specialization when `f(0) = 0`: on `F = ZMod 7`, `d = 2`,
`m = 3`, `f = X * (X + 1)` (admissible), `ε = fun _ ↦ 1` (`1 < wt(ε)`), `i₀ = 0`, and
`A_F = {0, 1} ∈ ℬ`, setting complementary coordinates to `1` on `A_F \ {0}` and `0` outside `A_F`
makes `shparlinskiPolyF` equal to `0`, a square over `AlgebraicClosure (ZMod 7)`. -/
theorem shparlinski_zero_one_specialization_isSquare_counterexample :
    let f : (ZMod 7)[X] := X * (X + 1)
    let ε : subsetFamily 3 2 → Fin 2 := fun _ ↦ 1
    let ℬ : Finset (subsetFamily 3 2) :=
      (vecSupport ε).filter (fun A ↦ (0 : Fin 3) ∈ A.1)
    let A_F : subsetFamily 3 2 := ⟨{0, 1}, by rw [mem_subsetFamily_iff]; decide⟩
    let l_F : Fin (3 - 1) → ZMod 7 :=
      fun j ↦ if (finComplEquiv (0 : Fin 3) j).1 ∈ A_F.1.erase 0 then 1 else 0
    IsAdmissible f ∧ 1 < hammingWt ε ∧ A_F ∈ ℬ ∧
      shparlinskiPolyF (0 : Fin 3) ℬ f l_F = 0 ∧
      IsSquare ((shparlinskiPolyF (0 : Fin 3) ℬ f l_F).map
        (algebraMap (ZMod 7) (AlgebraicClosure (ZMod 7)))) := by
  intro f ε ℬ A_F l_F
  have hAF_mem : A_F ∈ ℬ :=
    Finset.mem_filter.mpr ⟨mem_vecSupport_iff_eq_one.mpr rfl, by decide⟩
  let A₂ : subsetFamily 3 2 := ⟨{0, 2}, by rw [mem_subsetFamily_iff]; decide⟩
  have hA₂_mem : A₂ ∈ ℬ :=
    Finset.mem_filter.mpr ⟨mem_vecSupport_iff_eq_one.mpr rfl, by decide⟩
  have hcard_B : 2 ≤ ℬ.card := Finset.one_lt_card.mpr ⟨A_F, hAF_mem, A₂, hA₂_mem, by decide⟩
  have hwt : 1 < hammingWt ε := by
    let A₃ : subsetFamily 3 2 := ⟨{1, 2}, by rw [mem_subsetFamily_iff]; decide⟩
    exact one_lt_hammingWt_iff.mpr ⟨A_F, A₃, by decide, rfl, rfl⟩
  have hℬ : ∀ A ∈ ℬ, (0 : Fin 3) ∈ A.1 := fun _ hA ↦ (Finset.mem_filter.mp hA).2
  have hpoly_zero : shparlinskiPolyF (0 : Fin 3) ℬ f l_F = 0 := by
    rw [shparlinskiPolyF_zero_one_eq (0 : Fin 3) hℬ hAF_mem f]
    have hf0 : f.eval 0 = 0 := by simp [f]
    rw [hf0, map_zero, zero_pow (by omega : ℬ.card - 1 ≠ 0), mul_zero]
  refine ⟨isAdmissible_X_mul_X_add_one, hwt, hAF_mem, hpoly_zero, ?_⟩
  rw [hpoly_zero, Polynomial.map_zero]; exact ⟨0, by simp⟩

end ZeroOneSpecialization

end Papers.arxiv_2508_18550
