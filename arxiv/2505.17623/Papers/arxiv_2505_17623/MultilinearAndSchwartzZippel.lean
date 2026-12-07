module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Rahimi, Babak H. Khalaj, Mohammad Ali
   Maddah-Ali, "\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted
   Party", arXiv:2505.17623, https://arxiv.org/abs/2505.17623. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Tactic.Positivity

/-!
# Multilinear Extensions and the Schwartz–Zippel Lemma

Formalizes Section 2 Definition 2.2 (`main.tex:206-213`), Equation (1)
(`main.tex:216-221`), and Lemma 2.1 (Schwartz–Zippel Lemma for
multilinear polynomials, `main.tex:223-230`) of `arXiv:2505.17623`.

Directly reuses `Cslib.BitString.multilinearExtension` and `Cslib.BitString.indicatorPoly` from
`CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension`, together with
`MvPolynomial.card_filter_eval_eq_mul_card_le` from
`CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel`.

## Main definitions

* `Papers.arxiv_2505_17623.IsMultilinear`: a multivariate polynomial of individual degree at
  most `1` in every variable (`f ∈ MvPolynomial.restrictDegree ι R 1`).
* `Papers.arxiv_2505_17623.IsMultilinearExtension`: Definition 2.2 —
  a multilinear polynomial agreeing with `e : (ι → Bool) → R` on `{0, 1}^ι`.
* `Papers.arxiv_2505_17623.mle`: 1:1 transparent abbreviation for
  `Cslib.BitString.multilinearExtension`.
* `Papers.arxiv_2505_17623.lagrangeBasisEval`: the Lagrange basis factor
  `χ_y(x) = ∏ i, (x i * y i + (1 - x i) * (1 - y i))` (Equation (1) and Section 2.3).

## Main results

* `Papers.arxiv_2505_17623.eval_mle_eq_equation`: Equation (1).
* `Papers.arxiv_2505_17623.mle_unique`,
  `Papers.arxiv_2505_17623.eq_of_isMultilinear_of_eval_bitPoint_eq`: uniqueness of multilinear
  extensions over any integral domain.
* `Papers.arxiv_2505_17623.schwartz_zippel_multilinear`: Lemma 2.1,
  bounding `Pr[f(r) = g(r)] ≤ v / |F|` for distinct `v`-variate multilinear polynomials over a
  finite field `F`.
* `Papers.arxiv_2505_17623.schwartz_zippel_multilinear_detect_ge`: complementary lower bound
  `(|F| - v) / |F| ≤ Pr[f(r) ≠ g(r)]` used in Section 3.1.1 (`main.tex:381`).
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial Cslib.BitString
open scoped ENNReal

/-! ### Definition 2.2: Multilinear Extension (MLE) and Uniqueness -/

/-- A multivariate polynomial is multilinear iff every variable has individual degree at most `1`
(Definition 2.2, `main.tex:206-213`). -/
@[expose] def IsMultilinear {ι R : Type*} [CommRing R] (f : MvPolynomial ι R) : Prop :=
  f ∈ MvPolynomial.restrictDegree ι R 1

/-- Characterization of `IsMultilinear` in terms of `MvPolynomial.degreeOf`. -/
theorem isMultilinear_iff_degreeOf {ι R : Type*} [CommRing R] {f : MvPolynomial ι R} :
    IsMultilinear f ↔ ∀ i : ι, f.degreeOf i ≤ 1 := by
  simp only [IsMultilinear, MvPolynomial.mem_restrictDegree, MvPolynomial.degreeOf_le_iff]
  exact ⟨fun h i s hs => h s hs i, fun h s hs i => h i s hs⟩

/-- A multivariate polynomial `f` is a multilinear extension (MLE) of `e : (ι → Bool) → R` iff
`f` agrees with `e` on the Boolean hypercube `{0, 1}^ι` and is multilinear
(Definition 2.2, `main.tex:206-213`). -/
@[expose] def IsMultilinearExtension {ι R : Type*} [CommRing R]
    (e : (ι → Bool) → R) (f : MvPolynomial ι R) : Prop :=
  (∀ b : ι → Bool, MvPolynomial.eval (bitPoint b) f = e b) ∧ IsMultilinear f

/-- The canonical multilinear extension (MLE) of `e : (ι → Bool) → R`, referencing
`Cslib.BitString.multilinearExtension` directly (`main.tex:216-221`). -/
noncomputable abbrev mle {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (e : (ι → Bool) → R) : MvPolynomial ι R :=
  Cslib.BitString.multilinearExtension e

/-- The Lagrange basis polynomial `χ_y(x) = ∏ i, (x i * y i + (1 - x i) * (1 - y i))` evaluated at
`x : ι → R` (`main.tex:219`, `main.tex:278`). -/
@[expose] def lagrangeBasisEval {ι R : Type*} [CommRing R] [Fintype ι]
    (y : ι → Bool) (x : ι → R) : R :=
  ∏ i : ι, (x i * bitVal R (y i) + (1 - x i) * (1 - bitVal R (y i)))

/-- The Lagrange basis factor `χ_y(x)` agrees with evaluating `Cslib.BitString.indicatorPoly y`
at `x`. -/
theorem lagrangeBasisEval_eq_eval_indicatorPoly {ι R : Type*} [CommRing R] [Fintype ι]
    (y : ι → Bool) (x : ι → R) :
    lagrangeBasisEval y x = MvPolynomial.eval x (indicatorPoly y : MvPolynomial ι R) := by
  rw [lagrangeBasisEval, eval_indicatorPoly_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases y i <;> simp [bitVal]

/-- `mle e` satisfies both defining properties of Definition 2.2. -/
theorem mle_isMultilinearExtension {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (e : (ι → Bool) → R) :
    IsMultilinearExtension e (mle e) :=
  ⟨eval_multilinearExtension e, multilinearExtension_mem_restrictDegree e⟩

/-- **Equation (1) (`main.tex:216-221`).** The multilinear extension
evaluates at any point `x : ι → R` as
`∑ y ∈ {0,1}^ι, e y * ∏ i, (x i * y i + (1 - x i) * (1 - y i))`. -/
theorem eval_mle_eq_equation {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (e : (ι → Bool) → R) (x : ι → R) :
    MvPolynomial.eval x (mle e) = ∑ y : ι → Bool, e y * lagrangeBasisEval y x := by
  rw [mle, eval_multilinearExtension_eq_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [lagrangeBasisEval_eq_eval_indicatorPoly]

/-- A multilinear polynomial over an integral domain that vanishes on the entire Boolean hypercube
`{0, 1}^ι` is identically zero. -/
theorem eq_zero_of_isMultilinear_of_eval_bitPoint_eq_zero {ι R : Type*} [CommRing R] [IsDomain R]
    [Finite ι] {f : MvPolynomial ι R} (hf : IsMultilinear f)
    (heval : ∀ b : ι → Bool, MvPolynomial.eval (bitPoint b) f = 0) :
    f = 0 := by
  classical
  let S : ι → Finset R := fun _ => ({0, 1} : Finset R)
  have hcard : ∀ i : ι, (S i).card = 2 := fun _ =>
    Finset.card_pair (zero_ne_one (α := R))
  have hdeg : ∀ i : ι, f.degreeOf i < (S i).card := fun i => by
    rw [hcard i]
    exact Nat.lt_succ_of_le (isMultilinear_iff_degreeOf.mp hf i)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset f S hdeg fun x hx => ?_
  let b : ι → Bool := fun i => decide (x i = 1)
  have hbx : bitPoint b = x := by
    funext i
    have hi : x i = 0 ∨ x i = 1 := by
      simpa [S] using hx i
    rcases hi with h0 | h1
    · simp [b, bitPoint, bitVal, h0, zero_ne_one]
    · simp [b, bitPoint, bitVal, h1]
  rw [← hbx]
  exact heval b

/-- **Uniqueness of multilinear polynomials on the Boolean hypercube** (`main.tex:216`,
`main.tex:376`, `main.tex:492`): two multilinear polynomials over an integral domain that agree on
`{0, 1}^ι` are equal as formal polynomials. -/
theorem eq_of_isMultilinear_of_eval_bitPoint_eq {ι R : Type*} [CommRing R] [IsDomain R]
    [Finite ι] {f g : MvPolynomial ι R} (hf : IsMultilinear f) (hg : IsMultilinear g)
    (heval : ∀ b : ι → Bool, MvPolynomial.eval (bitPoint b) f = MvPolynomial.eval (bitPoint b) g) :
    f = g := by
  have hsub : IsMultilinear (f - g) := Submodule.sub_mem _ hf hg
  have hzero : f - g = 0 :=
    eq_zero_of_isMultilinear_of_eval_bitPoint_eq_zero hsub fun b => by
      simp [heval b]
  exact sub_eq_zero.mp hzero

/-- **Uniqueness of MLE (`main.tex:216`)**: any multilinear extension of `e : (ι → Bool) → R`
over an integral domain equals `mle e`. -/
theorem mle_unique {ι R : Type*} [CommRing R] [IsDomain R] [Fintype ι] [DecidableEq ι]
    {e : (ι → Bool) → R} {f : MvPolynomial ι R} (hf : IsMultilinearExtension e f) :
    f = mle e :=
  eq_of_isMultilinear_of_eval_bitPoint_eq hf.2 (multilinearExtension_mem_restrictDegree e)
    fun b => by rw [hf.1 b, mle, eval_multilinearExtension]

/-! ### Lemma 2.1: Schwartz–Zippel Lemma for Multilinear Polynomials -/

/-- **Lemma 2.1 (Schwartz–Zippel Lemma for multilinear polynomials,
`main.tex:223-230`).** Let `f, g` be distinct `v`-variate multilinear polynomials over a finite
field `F`. If `r` is sampled uniformly at random from `F^v`, then
`Pr[f(r) = g(r)] ≤ v / |F|`. -/
theorem schwartz_zippel_multilinear {F : Type*} [Field F] [Fintype F]
    {v : ℕ} {f g : MvPolynomial (Fin v) F} (hne : f ≠ g)
    (hf : IsMultilinear f) (hg : IsMultilinear g) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin v → F)).toOuterMeasure
        {r : Fin v → F | MvPolynomial.eval r f = MvPolynomial.eval r g} ≤
      (v : ℝ≥0∞) / Fintype.card F := by
  classical
  have hcount :
      (Finset.univ.filter fun r : Fin v → F =>
        MvPolynomial.eval r f = MvPolynomial.eval r g).card * Fintype.card F ≤
      (v * 1) * Fintype.card F ^ v :=
    MvPolynomial.card_filter_eval_eq_mul_card_le hne
      (isMultilinear_iff_degreeOf.mp hf) (isMultilinear_iff_degreeOf.mp hg)
  rw [mul_one] at hcount
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, Fintype.card_fin]
  have hF_ne_zero : (Fintype.card F : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hF_ne_top : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow_ne_zero : ((Fintype.card F ^ v : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero v Fintype.card_ne_zero)
  have hpow_ne_top : ((Fintype.card F ^ v : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hpow_ne_zero) (Or.inl hpow_ne_top),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hF_ne_zero) (Or.inl hF_ne_top)]
  exact_mod_cast hcount

/-- General-index version of Lemma 2.1 for any finite index type `ι`: for distinct multilinear
polynomials `f, g : MvPolynomial ι F`, `Pr[f(r) = g(r)] ≤ |ι| / |F|`. -/
theorem schwartz_zippel_multilinear_fintype {ι F : Type*} [Field F] [Fintype F]
    [Fintype ι] [DecidableEq ι] {f g : MvPolynomial ι F} (hne : f ≠ g)
    (hf : IsMultilinear f) (hg : IsMultilinear g) :
    (Cslib.Probability.PMF.uniformOfFintype (ι → F)).toOuterMeasure
        {r : ι → F | MvPolynomial.eval r f = MvPolynomial.eval r g} ≤
      (Fintype.card ι : ℝ≥0∞) / Fintype.card F := by
  classical
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hne' : MvPolynomial.rename e f ≠ MvPolynomial.rename e g := fun h =>
    hne (MvPolynomial.rename_injective e e.injective h)
  have hdeg_rename : ∀ (p : MvPolynomial ι F), IsMultilinear p →
      IsMultilinear (MvPolynomial.rename e p) := fun p hp => by
    rw [isMultilinear_iff_degreeOf] at hp ⊢
    intro j
    rw [← e.apply_symm_apply j, MvPolynomial.degreeOf_rename_of_injective e.injective]
    exact hp (e.symm j)
  have hsz := schwartz_zippel_multilinear hne' (hdeg_rename f hf) (hdeg_rename g hg)
  have heq :
      (Cslib.Probability.PMF.uniformOfFintype (ι → F)).toOuterMeasure
        {r : ι → F | MvPolynomial.eval r f = MvPolynomial.eval r g} =
      (Cslib.Probability.PMF.uniformOfFintype (Fin (Fintype.card ι) → F)).toOuterMeasure
        {r : Fin (Fintype.card ι) → F |
          MvPolynomial.eval r (MvPolynomial.rename e f) =
            MvPolynomial.eval r (MvPolynomial.rename e g)} := by
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype,
      Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype]
    congr 1
    · congr 1
      refine Finset.card_bij (fun r _ => r ∘ e.symm) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and,
          MvPolynomial.eval_rename] at hr ⊢
        simpa [Function.comp_assoc] using hr
      · intro r₁ _ r₂ _ h
        funext i
        have := congrFun h (e i)
        simpa using this
      · intro r' hr'
        refine ⟨r' ∘ e, ?_, by funext j; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, Set.mem_ofPred_eq, true_and,
          MvPolynomial.eval_rename] at hr' ⊢
        exact hr'
    · congr 1
      simp only [Fintype.card_fun, Fintype.card_fin]
  rw [heq]
  exact hsz

/-- Complementary detection probability form of Lemma 2.1 (`main.tex:381`): two distinct
`v`-variate multilinear polynomials over a finite field `F` disagree at a uniform random point
with probability at least `(|F| - v) / |F|` (in `ℝ≥0∞`, `1 - v / |F|`). -/
theorem schwartz_zippel_multilinear_detect_ge {F : Type*} [Field F] [Fintype F]
    {v : ℕ} {f g : MvPolynomial (Fin v) F} (hne : f ≠ g)
    (hf : IsMultilinear f) (hg : IsMultilinear g) (hv : v ≤ Fintype.card F) :
    ((Fintype.card F - v : ℕ) : ℝ≥0∞) / Fintype.card F ≤
      (Cslib.Probability.PMF.uniformOfFintype (Fin v → F)).toOuterMeasure
        {r : Fin v → F | MvPolynomial.eval r f ≠ MvPolynomial.eval r g} := by
  classical
  have hcount :
      (Finset.univ.filter fun r : Fin v → F =>
        MvPolynomial.eval r f = MvPolynomial.eval r g).card * Fintype.card F ≤
      v * Fintype.card F ^ v := by
    simpa only [mul_one] using MvPolynomial.card_filter_eval_eq_mul_card_le hne
      (isMultilinear_iff_degreeOf.mp hf) (isMultilinear_iff_degreeOf.mp hg)
  have hsplit :
      (Finset.univ.filter fun r : Fin v → F =>
        MvPolynomial.eval r f = MvPolynomial.eval r g).card +
      (Finset.univ.filter fun r : Fin v → F =>
        MvPolynomial.eval r f ≠ MvPolynomial.eval r g).card =
      Fintype.card F ^ v := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin v → F)))
      (p := fun r => MvPolynomial.eval r f = MvPolynomial.eval r g)
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h
  have hne_count :
      (Fintype.card F - v) * Fintype.card F ^ v ≤
      (Finset.univ.filter fun r : Fin v → F =>
        MvPolynomial.eval r f ≠ MvPolynomial.eval r g).card * Fintype.card F := by
    have h1 : (Fintype.card F - v) * Fintype.card F ^ v + v * Fintype.card F ^ v =
        Fintype.card F ^ v * Fintype.card F := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hv, mul_comm]
    have h2 : (Finset.univ.filter fun r : Fin v → F =>
        MvPolynomial.eval r f = MvPolynomial.eval r g).card * Fintype.card F +
      (Finset.univ.filter fun r : Fin v → F =>
        MvPolynomial.eval r f ≠ MvPolynomial.eval r g).card * Fintype.card F =
      Fintype.card F ^ v * Fintype.card F := by
      rw [← Nat.add_mul, hsplit]
    omega
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, Fintype.card_fin]
  have hF_ne_zero : (Fintype.card F : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hF_ne_top : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow_ne_zero : ((Fintype.card F ^ v : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero v Fintype.card_ne_zero)
  have hpow_ne_top : ((Fintype.card F ^ v : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hF_ne_zero) (Or.inl hF_ne_top),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hpow_ne_zero) (Or.inl hpow_ne_top)]
  exact_mod_cast hne_count

end Papers.arxiv_2505_17623
