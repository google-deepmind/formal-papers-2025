module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu, Qi Wang, "On the
   cross-correlation properties of large-size families of Costas arrays", arXiv:2506.12559,
   https://arxiv.org/abs/2506.12559. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Runfeng Liu and Qi Wang,
"On the cross-correlation properties of large-size families of Costas arrays",
arXiv:2506.12559 (v2), https://arxiv.org/abs/2506.12559.
Original paper copyright (c) 2025 Runfeng Liu and Qi Wang, licensed under Creative Commons
Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_12559.KummerCover

import PaperLib.NumberTheory.ExponentialSum.KummerCount
import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.FunctionField.Place.Extension.Radical
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Residue
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot

/-!
# Weil Multiplicative Character Sum Bound (`arXiv:2506.12559v2`)

This module completes the proof of the general Weil multiplicative character sum bound (Lidl and
Niederreiter 1997, Theorem 5.41), corresponding to Lemma 2 (`\label{lem-weilbound}`) of Runfeng
Liu and Qi Wang, *On the cross-correlation properties of large-size families of Costas arrays*
(`arXiv:2506.12559v2`), under standard Lean axioms via Sylvester resultants, Chinese remainder
polynomiality of monic $L$-series, Euler product factorization on Kummer covers of
$\mathbb{F}_p(X)$, and the Riemann Hypothesis for function fields over finite fields.

## Main declarations

* `Papers.«arxiv-2506.12559».norm_sum_mulChar_eval_poly_le_of_not_exists_C_mul_pow`: repaired Weil
  multiplicative character sum bound
  $\left\|\sum_{x \in \mathbb{F}_p} \psi(a f(x))\right\| \le (d - 1)\sqrt{p}$ for
  $f \in \mathbb{F}_p[X]$ not of the form $c g^m$.
* `Papers.«arxiv-2506.12559».norm_sum_mulChar_eval_poly_le`: repaired Weil multiplicative
  character sum bound for $f \in \mathbb{F}_p[X]$ not an $m$-th power over
  $\overline{\mathbb{F}_p}[X]$.

## Source correspondence

Section `\label{sec-pre}` of `fca-rev.tex` (`arXiv:2506.12559v2`):
* Lemma 2 (`\label{lem-weilbound}`, lines 241–247):
  `norm_sum_mulChar_eval_poly_le_of_not_exists_C_mul_pow`, `norm_sum_mulChar_eval_poly_le`.

## Formalization notes

In `fca-rev.tex` (`arXiv:2506.12559v2`, Section 2, Lemma 2,
line 242), the cited condition from Lidl and Niederreiter (1997, Theorem 5.41) that
$f \in \mathbb{F}_p[x]$ is not of the form $c g(x)^m$ (or equivalently not an $m$-th power over
$\overline{\mathbb{F}_p}[x]$) is stated as "suppose that $f$ is not an $m$-th power of a
polynomial". See `Papers.«arxiv-2506.12559».counterexample_weil_bound_unscaled_power_mod_five`
and `Papers.«arxiv-2506.12559».counterexample_weil_bound_splittingField_power_mod_five` in
`Papers/arxiv-2506.12559/KummerCover.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2506_12559

open Polynomial Finset TauCeti ZMod
open scoped BigOperators IntermediateField PowerSeries

attribute [local instance 10] Classical.decEq Classical.propDecidable

/-! ### 1. Polynomial resultant weight `polyWeight`, CRT polynomiality, and Euler product -/

section PolyWeightAndLSeries

variable {p : ℕ} [Fact p.Prime]

private noncomputable def polyWeight (χ : MulChar (ZMod p) ℂ) (f g : (ZMod p)[X]) : ℂ :=
  χ ((-1 : ZMod p) ^ (f.natDegree * g.natDegree) * Algebra.norm (ZMod p) (AdjoinRoot.mk f g))

private lemma polyWeight_one (χ : MulChar (ZMod p) ℂ) (f : (ZMod p)[X]) :
    polyWeight χ f 1 = 1 := by
  simp [polyWeight]

private lemma polyWeight_mul (χ : MulChar (ZMod p) ℂ) (f : (ZMod p)[X]) {g₁ g₂ : (ZMod p)[X]}
    (hg₁ : g₁.Monic) (hg₂ : g₂.Monic) :
    polyWeight χ f (g₁ * g₂) = polyWeight χ f g₁ * polyWeight χ f g₂ := by
  rw [polyWeight, polyWeight, polyWeight, ← map_mul]
  congr 1
  rw [hg₁.natDegree_mul hg₂, mul_add, pow_add, map_mul (AdjoinRoot.mk f),
    map_mul (Algebra.norm (ZMod p))]
  ring

private lemma polyWeight_X_sub_C (χ : MulChar (ZMod p) ℂ) {f : (ZMod p)[X]} (hf : f.Monic)
    (x : ZMod p) : polyWeight χ f (X - C x) = χ (f.eval x) := by
  rw [polyWeight, natDegree_X_sub_C, mul_one]
  let b := (AdjoinRoot.powerBasis' hf).basis
  have hmk : AdjoinRoot.mk f (X - C x) =
      algebraMap (ZMod p) (AdjoinRoot f) (-1) * (AdjoinRoot.of f x - AdjoinRoot.root f) := by
    rw [map_sub, AdjoinRoot.mk_X, AdjoinRoot.mk_C, AdjoinRoot.algebraMap_eq, map_neg, map_one]
    ring
  have hdim : Fintype.card (Fin (AdjoinRoot.powerBasis' hf).dim) = f.natDegree := by
    rw [Fintype.card_fin, AdjoinRoot.powerBasis'_dim hf]
  have hnorm_neg1 : Algebra.norm (ZMod p) (algebraMap (ZMod p) (AdjoinRoot f) (-1)) =
      (-1 : ZMod p) ^ f.natDegree := by
    rw [Algebra.norm_algebraMap_of_basis b (-1), hdim]
  rw [hmk, map_mul (Algebra.norm (ZMod p)), hnorm_neg1, AdjoinRoot.norm_algebraMap_sub_root hf x,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

private lemma norm_adjoinRoot_swap {q f : (ZMod p)[X]} (hqm : q.Monic) (hfm : f.Monic) :
    Algebra.norm (ZMod p) (AdjoinRoot.mk q f) =
      (-1 : ZMod p) ^ (f.natDegree * q.natDegree) * Algebra.norm (ZMod p) (AdjoinRoot.mk f q) := by
  rw [AdjoinRoot.norm_mk_eq_resultant hqm f, Polynomial.resultant_comm,
    mul_comm q.natDegree f.natDegree, ← AdjoinRoot.norm_mk_eq_resultant hfm q]

private lemma norm_residue_adicOfIrreducible_eq {q : (ZMod p)[X]} (hqm : q.Monic)
    (hqi : Irreducible q) {f : (ZMod p)[X]} (hfm : f.Monic)
    (hmem : algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f ∈
      (Place.adicOfIrreducible hqi).integers) :
    Algebra.norm (ZMod p) (IsLocalRing.residue (Place.adicOfIrreducible hqi).integers ⟨_, hmem⟩) =
      (-1 : ZMod p) ^ (f.natDegree * q.natDegree) * Algebra.norm (ZMod p) (AdjoinRoot.mk f q) := by
  revert hmem; rw [Place.adicOfIrreducible_def hqi]; intro hmem
  let P := Place.ofPrime (ZMod p) (RatFunc (ZMod p))
    (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hqi)
  rw [show IsLocalRing.residue P.integers ⟨_, hmem⟩ = algebraMap (ZMod p)[X] P.ResidueField f by
      rw [Place.algebraMap_residueField]; congr 1,
    ← Place.quotientAlgEquivResidueFieldOfPrime_mk, Algebra.norm_eq_of_algEquiv,
    ← Ideal.quotientEquivAlgOfEq_mk (ZMod p)
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible_asIdeal hqi).symm,
    Algebra.norm_eq_of_algEquiv]
  exact norm_adjoinRoot_swap hqm hfm

private lemma polyWeight_eq_zero_of_dvd (χ : MulChar (ZMod p) ℂ) {f q : (ZMod p)[X]}
    (hfm : f.Monic) (hqm : q.Monic) (hqi : Irreducible q) (hdvd : q ∣ f) :
    polyWeight χ f q = 0 := by
  have _ : Fact (Irreducible q) := ⟨hqi⟩
  let _ : Module.Finite (ZMod p) (AdjoinRoot q) := (AdjoinRoot.powerBasis hqi.ne_zero).finite
  have hnorm0 : Algebra.norm (ZMod p) (AdjoinRoot.mk q f) = 0 := by
    rw [AdjoinRoot.mk_eq_zero.mpr hdvd, Algebra.norm_zero]
  rw [polyWeight, ← norm_adjoinRoot_swap hqm hfm, hnorm0, MulChar.map_nonunit _ not_isUnit_zero]

private noncomputable def polyLPoly (χ : MulChar (ZMod p) ℂ) (f : (ZMod p)[X])
    (degBound : ℕ) : ℂ[X] :=
  ∑ i ∈ range (degBound + 1), monomial i (PowerSeries.coeff i (monicLSeries (polyWeight χ f)))

private lemma coeff_polyLPoly (χ : MulChar (ZMod p) ℂ) (f : (ZMod p)[X]) (degBound k : ℕ) :
    (polyLPoly χ f degBound).coeff k =
      if k ≤ degBound then PowerSeries.coeff k (monicLSeries (polyWeight χ f)) else 0 := by
  simp only [polyLPoly, finsetSum_coeff, coeff_monomial]
  by_cases hk : k ≤ degBound
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro x _ hxk
      exact Finsupp.single_eq_of_ne hxk.symm
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)) hnot
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxk : x ≠ k := fun h ↦ hk (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hx))
    exact Finsupp.single_eq_of_ne hxk.symm

private lemma natDegree_polyLPoly_le (χ : MulChar (ZMod p) ℂ) (f : (ZMod p)[X]) (degBound : ℕ) :
    (polyLPoly χ f degBound).natDegree ≤ degBound :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ by rw [coeff_polyLPoly]; simp [not_le.mpr hk]

private lemma coeff_one_monicLSeries_polyWeight (χ : MulChar (ZMod p) ℂ) {f : (ZMod p)[X]}
    (hf : f.Monic) :
    PowerSeries.coeff 1 (monicLSeries (polyWeight χ f)) = ∑ x : ZMod p, χ (f.eval x) := by
  rw [coeff_monicLSeries, monicPolys_one,
    sum_image fun _ _ _ _ h ↦ by simpa using congrArg (fun g : (ZMod p)[X] ↦ g.coeff 0) h]
  exact sum_congr rfl fun x _ ↦ polyWeight_X_sub_C χ hf x

private noncomputable def polyFromCoeffs (d : ℕ) (c : Fin d → ZMod p) : (ZMod p)[X] :=
  ∑ i : Fin d, C (c i) * X ^ (i : ℕ)

private lemma degree_polyFromCoeffs_lt (d : ℕ) (c : Fin d → ZMod p) :
    (polyFromCoeffs d c).degree < (d : WithBot ℕ) :=
  (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr fun i _ ↦
    (degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.isLt))

private lemma polyFromCoeffs_inj (d : ℕ) : Function.Injective (polyFromCoeffs (p := p) d) := by
  intro c₁ c₂ h; ext i
  have hi := congrArg (fun g : (ZMod p)[X] ↦ g.coeff i.1) h
  simp only [polyFromCoeffs, finsetSum_coeff, coeff_C_mul_X_pow] at hi
  rw [sum_eq_single i (fun j _ hj ↦ by simp [show i.1 ≠ j.1 from fun e ↦ hj (Fin.ext e.symm)])
    (fun hm ↦ absurd (mem_univ _) hm),
    sum_eq_single i (fun j _ hj ↦ by simp [show i.1 ≠ j.1 from fun e ↦ hj (Fin.ext e.symm)])
    (fun hm ↦ absurd (mem_univ _) hm)] at hi
  simpa using hi

private lemma norm_adjoinRoot_eq_prod {f : (ZMod p)[X]} (hfm : f.Monic) (g : (ZMod p)[X]) :
    let nf := UniqueFactorizationMonoid.normalizedFactors f
    Algebra.norm (ZMod p) (AdjoinRoot.mk f g) =
      ∏ q ∈ nf.toFinset, (Algebra.norm (ZMod p) (AdjoinRoot.mk q g)) ^ nf.count q := by
  intro nf; let S := nf.toFinset
  have hf_prod : f = ∏ q ∈ S, q ^ nf.count q := by
    have hmul := eq_leadingCoeff_mul_prod_count (f := f)
    rwa [hfm.leadingCoeff, map_one, one_mul] at hmul
  have hlc_prod : ∏ q ∈ S, (q ^ nf.count q).leadingCoeff ≠ 0 := by
    rw [prod_eq_one fun q hq ↦
      ((mem_normalizedFactors_props hfm.ne_zero hq).2.1.pow _).leadingCoeff]
    exact one_ne_zero
  rw [AdjoinRoot.norm_mk_eq_resultant hfm g,
    show f.natDegree = (∏ q ∈ S, q ^ nf.count q).natDegree by rw [← hf_prod]]
  nth_rw 1 [hf_prod]
  rw [Polynomial.resultant_prod_left S (fun q ↦ q ^ nf.count q) g g.natDegree hlc_prod le_rfl]
  refine prod_congr rfl fun q hq ↦ ?_
  have hqm := (mem_normalizedFactors_props hfm.ne_zero hq).2.1
  rw [show (q ^ nf.count q).natDegree = (q ^ nf.count q).natDegree from rfl]
  rw [Polynomial.resultant_pow_left (f := q) (m := nf.count q) (g := g) (n := g.natDegree)
    (by simp [hqm.leadingCoeff]) le_rfl, ← AdjoinRoot.norm_mk_eq_resultant hqm g]

private lemma coeff_monicLSeries_polyWeight_split (ξ : MulChar (ZMod p) ℂ) {f : (ZMod p)[X]}
    (hfm : f.Monic) {n : ℕ}
    (hn : (∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree) ≤ n) :
    let nf := UniqueFactorizationMonoid.normalizedFactors f
    let S := nf.toFinset
    let d_rad := ∑ q ∈ S, q.natDegree
    PowerSeries.coeff n (monicLSeries (polyWeight ξ f)) =
      ξ ((-1 : ZMod p) ^ (f.natDegree * n)) *
        ∑ _ ∈ (monicPolys (n - d_rad) : Finset (ZMod p)[X]),
          ∑ c : Fin d_rad → ZMod p,
            ξ (∏ q ∈ S, (Algebra.norm (ZMod p)
              (AdjoinRoot.mk q (polyFromCoeffs d_rad c))) ^ nf.count q) := by
  intro nf S d_rad
  let R : (ZMod p)[X] := ∏ q ∈ S, q
  have hRm : R.Monic := monic_prod_of_monic _ _ fun q hq ↦
    (mem_normalizedFactors_props hfm.ne_zero hq).2.1
  have hRdeg : R.natDegree = d_rad :=
    natDegree_prod_of_monic _ _ fun q hq ↦ (mem_normalizedFactors_props hfm.ne_zero hq).2.1
  have hRdeg' : R.degree = (d_rad : WithBot ℕ) := by rw [degree_eq_natDegree hRm.ne_zero, hRdeg]
  rw [coeff_monicLSeries]
  let φ : (ZMod p)[X] × (Fin d_rad → ZMod p) → (ZMod p)[X] :=
    fun p_hc ↦ R * p_hc.1 + polyFromCoeffs d_rad p_hc.2
  let dom := (monicPolys (p := p) (n - d_rad)) ×ˢ (univ : Finset (Fin d_rad → ZMod p))
  have hinj : Set.InjOn φ (dom : Set ((ZMod p)[X] × (Fin d_rad → ZMod p))) := by
    rintro ⟨h₁, c₁⟩ _ ⟨h₂, c₂⟩ _ h_eq
    have hr : ∀ c : Fin d_rad → ZMod p, (polyFromCoeffs d_rad c).degree < R.degree := fun c ↦
      hRdeg' ▸ degree_polyFromCoeffs_lt d_rad c
    refine Prod.ext ?_ (polyFromCoeffs_inj d_rad ?_)
    · have hdiv := congrArg (· /ₘ R) h_eq; dsimp only [φ] at hdiv
      rwa [hRm.divByMonic_mul_add, hRm.divByMonic_mul_add, (divByMonic_eq_zero_iff hRm).mpr (hr _),
        (divByMonic_eq_zero_iff hRm).mpr (hr _), add_zero, add_zero] at hdiv
    · have hmod := congrArg (· %ₘ R) h_eq; dsimp only [φ] at hmod
      rwa [hRm.modByMonic_mul_add, hRm.modByMonic_mul_add,
        (modByMonic_eq_self_iff hRm).mpr (hr _), (modByMonic_eq_self_iff hRm).mpr (hr _)] at hmod
  have himg : dom.image φ = (monicPolys n : Finset (ZMod p)[X]) := by
    refine Finset.eq_of_subset_of_card_le (fun g hg ↦ ?_) ?_
    · obtain ⟨⟨h, c⟩, hmem, rfl⟩ := mem_image.mp hg
      obtain ⟨hhm, hhd⟩ := mem_monicPolys.mp (mem_product.mp hmem).1
      have hdn : d_rad ≤ n := hn
      have hRh_deg : (R * h).natDegree = n := by rw [hRm.natDegree_mul hhm, hRdeg, hhd]; omega
      have hc_lt : (polyFromCoeffs d_rad c).degree < (R * h).degree := by
        rw [degree_eq_natDegree (hRm.mul hhm).ne_zero, hRh_deg]
        exact (degree_polyFromCoeffs_lt d_rad c).trans_le (WithBot.coe_le_coe.mpr hdn)
      exact mem_monicPolys.mpr ⟨(hRm.mul hhm).add_of_left hc_lt,
        by rw [natDegree_add_eq_left_of_degree_lt hc_lt, hRh_deg]⟩
    · rw [card_image_of_injOn hinj, card_product, card_monicPolys, card_monicPolys, card_univ,
        Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add, Nat.sub_add_cancel hn]
  rw [← himg, sum_image hinj, sum_product, mul_sum]
  refine sum_congr rfl fun h hh ↦ ?_
  rw [mul_sum]; refine sum_congr rfl fun c _ ↦ ?_
  have hdeg_g : (R * h + polyFromCoeffs d_rad c).natDegree = n := by
    have hg_mem : φ (h, c) ∈ dom.image φ := mem_image_of_mem φ (mem_product.mpr ⟨hh, mem_univ c⟩)
    rw [himg] at hg_mem; exact (mem_monicPolys.mp hg_mem).2
  rw [polyWeight, hdeg_g, map_mul, norm_adjoinRoot_eq_prod hfm]
  congr 2; refine prod_congr rfl fun q hq ↦ ?_
  dsimp only [φ]
  have hRq : AdjoinRoot.mk q R = 0 := AdjoinRoot.mk_eq_zero.mpr (Finset.dvd_prod_of_mem _ hq)
  rw [map_add, map_mul, hRq, zero_mul, zero_add]

private lemma sum_norm_pow_polyFromCoeffs_eq_zero (ξ : MulChar (ZMod p) ℂ) {f : (ZMod p)[X]}
    (hfm : f.Monic)
    (hq₀ : ∃ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
      ξ ^ (UniqueFactorizationMonoid.normalizedFactors f).count q₀ ≠ 1) :
    let nf := UniqueFactorizationMonoid.normalizedFactors f
    let S := nf.toFinset
    let d_rad := ∑ q ∈ S, q.natDegree
    ∑ c : Fin d_rad → ZMod p,
      ξ (∏ q ∈ S, (Algebra.norm (ZMod p)
        (AdjoinRoot.mk q (polyFromCoeffs d_rad c))) ^ nf.count q) = 0 := by
  intro nf S d_rad; obtain ⟨q₀, hq₀S, hq₀_ne⟩ := hq₀
  let R : (ZMod p)[X] := ∏ q ∈ S, q
  have hRm : R.Monic := monic_prod_of_monic _ _ fun q hq ↦
    (mem_normalizedFactors_props hfm.ne_zero hq).2.1
  have hRdeg' : R.degree = (d_rad : WithBot ℕ) := by
    rw [degree_eq_natDegree hRm.ne_zero,
      natDegree_prod_of_monic _ _ fun q hq ↦ (mem_normalizedFactors_props hfm.ne_zero hq).2.1]
  let pb (q : S) := AdjoinRoot.powerBasis' (mem_normalizedFactors_props hfm.ne_zero q.2).2.1
  have _ : ∀ q : S, Module.Finite (ZMod p) (AdjoinRoot q.1) := fun q ↦
    Module.Finite.of_basis (pb q).basis
  let _ : ∀ q : S, Module.Free (ZMod p) (AdjoinRoot q.1) := fun q ↦
    Module.Free.of_basis (pb q).basis
  have _ : ∀ q : S, Finite (AdjoinRoot q.1) := fun q ↦ Module.finite_of_finite (ZMod p)
  let _ : ∀ q : S, Fintype (AdjoinRoot q.1) := fun q ↦ Fintype.ofFinite (AdjoinRoot q.1)
  let crt : (Fin d_rad → ZMod p) → (Π q : S, AdjoinRoot q.1) :=
    fun c q ↦ AdjoinRoot.mk q.1 (polyFromCoeffs d_rad c)
  have hcrt_inj : Function.Injective crt := fun c₁ c₂ h_eq ↦ by
    have hlin : polyFromCoeffs d_rad (c₁ - c₂) =
        polyFromCoeffs d_rad c₁ - polyFromCoeffs d_rad c₂ := by
      simp only [polyFromCoeffs, Pi.sub_apply, map_sub, sub_mul, sum_sub_distrib]
    have hRdvd : R ∣ polyFromCoeffs d_rad (c₁ - c₂) := by
      refine Finset.prod_dvd_of_isRelPrime (fun q₁ hq₁ q₂ hq₂ hne ↦ ?_) fun q hq ↦ ?_
      · obtain ⟨hq₁_irr, hq₁_mon, _, _⟩ := mem_normalizedFactors_props hfm.ne_zero hq₁
        obtain ⟨hq₂_irr, hq₂_mon, _, _⟩ := mem_normalizedFactors_props hfm.ne_zero hq₂
        exact (hq₁_irr.coprime_iff_not_dvd.mpr fun hdvd ↦ hne (eq_of_monic_of_associated hq₁_mon
          hq₂_mon (hq₁_irr.associated_of_dvd hq₂_irr hdvd))).isRelPrime
      · exact AdjoinRoot.mk_eq_zero.mp (by
          rw [hlin, map_sub, sub_eq_zero]; exact congrFun h_eq ⟨q, hq⟩)
    have h0 := Polynomial.eq_zero_of_dvd_of_degree_lt hRdvd
      (hRdeg' ▸ degree_polyFromCoeffs_lt d_rad (c₁ - c₂))
    exact sub_eq_zero.mp (polyFromCoeffs_inj d_rad (by simpa [polyFromCoeffs] using h0))
  have hcrt_bij : Function.Bijective crt := (Fintype.bijective_iff_injective_and_card crt).mpr
    ⟨hcrt_inj, by
      have hcard_q : ∀ q : S, Fintype.card (AdjoinRoot q.1) = p ^ q.1.natDegree := fun q ↦ by
        have hqm := (mem_normalizedFactors_props hfm.ne_zero q.2).2.1
        rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card,
          (AdjoinRoot.powerBasis' hqm).finrank, AdjoinRoot.powerBasis'_dim hqm]
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_pi,
        prod_congr rfl fun q _ ↦ hcard_q q, prod_pow_eq_pow_sum,
        Finset.sum_coe_sort S (fun q ↦ q.natDegree)]⟩
  let e_crt := Equiv.ofBijective crt hcrt_bij
  rw [← Equiv.sum_comp e_crt.symm]
  have hrew : ∀ z : (Π q : S, AdjoinRoot q.1),
      ξ (∏ q ∈ S, (Algebra.norm (ZMod p)
        (AdjoinRoot.mk q (polyFromCoeffs d_rad (e_crt.symm z)))) ^ nf.count q) =
      ∏ q : S, (ξ ^ nf.count q.1) (Algebra.norm (ZMod p) (z q)) := fun z ↦ by
    rw [← Finset.prod_coe_sort S (fun q ↦ (Algebra.norm (ZMod p)
      (AdjoinRoot.mk q (polyFromCoeffs d_rad (e_crt.symm z)))) ^ nf.count q), map_prod]
    refine prod_congr rfl fun q _ ↦ ?_
    rw [show AdjoinRoot.mk q.1 (polyFromCoeffs d_rad (e_crt.symm z)) = z q from
      congrFun (e_crt.apply_symm_apply z) q, map_pow]
    exact (MulChar.pow_apply' ξ (Nat.one_le_iff_ne_zero.mp
      (mem_normalizedFactors_props hfm.ne_zero q.2).2.2.2) (Algebra.norm (ZMod p) (z q))).symm
  rw [sum_congr rfl fun z _ ↦ hrew z, ← Fintype.prod_sum (fun (q : S) (w : AdjoinRoot q.1) ↦
    (ξ ^ nf.count q.1) (Algebra.norm (ZMod p) w))]
  let pb₀ := AdjoinRoot.powerBasis' (mem_normalizedFactors_props hfm.ne_zero hq₀S).2.1
  have _ : Module.Finite (ZMod p) (AdjoinRoot q₀) := Module.Finite.of_basis pb₀.basis
  have _ : Finite (AdjoinRoot q₀) := Module.finite_of_finite (ZMod p)
  let _ : Fintype (AdjoinRoot q₀) := Fintype.ofFinite (AdjoinRoot q₀)
  have hfact_q₀ : (∑ w : AdjoinRoot q₀, (ξ ^ nf.count q₀) (Algebra.norm (ZMod p) w)) = 0 := by
    have _ : Fact (Irreducible q₀) := ⟨(mem_normalizedFactors_props hfm.ne_zero hq₀S).1⟩
    let ηL : MulChar (AdjoinRoot q₀) ℂ :=
      { toFun := fun w ↦ (ξ ^ nf.count q₀) (Algebra.norm (ZMod p) w)
        map_one' := by simp, map_mul' := fun x y ↦ by rw [map_mul, map_mul]
        map_nonunit' := fun w hw ↦ by
          have hw0 : w = 0 := not_ne_iff.mp fun hne ↦ hw (isUnit_iff_ne_zero.mpr hne)
          rw [hw0, Algebra.norm_zero, MulChar.map_nonunit _ not_isUnit_zero] }
    exact MulChar.sum_eq_zero_of_ne_one (χ := ηL) fun h1 ↦ hq₀_ne <| by
      ext u
      obtain ⟨w, hw⟩ :=
        FiniteField.norm_surjective (K := ZMod p) (K' := AdjoinRoot q₀) (u : ZMod p)
      have hwu : IsUnit w := isUnit_iff_ne_zero.mpr fun hw0 ↦ by
        rw [hw0, Algebra.norm_zero] at hw; exact u.ne_zero hw.symm
      have h_app := congrArg (fun χ' : MulChar (AdjoinRoot q₀) ℂ ↦ χ' w) h1
      rw [MulChar.one_apply hwu] at h_app
      change (ξ ^ nf.count q₀) (Algebra.norm (ZMod p) w) = 1 at h_app
      rw [hw] at h_app
      rw [MulChar.one_apply_coe]
      exact h_app
  exact prod_eq_zero (mem_univ (⟨q₀, hq₀S⟩ : S)) hfact_q₀

private lemma coeff_monicLSeries_polyWeight_eq_zero (ξ : MulChar (ZMod p) ℂ) {f : (ZMod p)[X]}
    (hfm : f.Monic)
    (hq₀ : ∃ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
      ξ ^ (UniqueFactorizationMonoid.normalizedFactors f).count q₀ ≠ 1)
    {n : ℕ}
    (hn : (∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree) ≤ n) :
    PowerSeries.coeff n (monicLSeries (polyWeight ξ f)) = 0 := by
  rw [coeff_monicLSeries_polyWeight_split ξ hfm hn, sum_norm_pow_polyFromCoeffs_eq_zero ξ hfm hq₀]
  simp

private lemma coe_polyLPoly_eq {χ : MulChar (ZMod p) ℂ} {f : (ZMod p)[X]} (hfm : f.Monic)
    (hq₀ : ∃ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
      χ ^ (UniqueFactorizationMonoid.normalizedFactors f).count q₀ ≠ 1) :
    let d_roots := ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree
    ((polyLPoly χ f (d_roots - 1) : ℂ[X]) : PowerSeries ℂ) = monicLSeries (polyWeight χ f) := by
  intro d_roots
  have hq₀_pos : 0 < d_roots := by
    obtain ⟨q, hq, _⟩ := hq₀
    exact lt_of_lt_of_le (natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_irreducible (mem_normalizedFactors_props hfm.ne_zero hq).1))
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) hq)
  ext n; rw [coeff_coe, coeff_polyLPoly]
  split_ifs with hle
  · rfl
  · exact (coeff_monicLSeries_polyWeight_eq_zero χ hfm hq₀ (by change d_roots ≤ n; omega)).symm

private lemma map_zetaSeries_complex_eq_seqZeta {L : Type*} [Field L] [Algebra (ZMod p) L]
    (hL : IsFunctionField (ZMod p) L) :
    PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) L) =
      PowerSeries.seqZeta (fun n ↦ (placeDegreeDivSum (ZMod p) L n : ℂ)) := by
  rw [show PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) L) =
      PowerSeries.map (Rat.castHom ℂ)
        (PowerSeries.map (Int.castRingHom ℚ) (zetaSeries (ZMod p) L)) by ext k; simp,
    map_zetaSeries_eq_seqZeta hL, map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by simp

private lemma prod_eulerFactor_complex_eq_seqZeta {ι : Type*} (S : Finset ι) (deg : ι → ℕ)
    (hpos : ∀ i ∈ S, 0 < deg i) :
    (∏ i ∈ S, PowerSeries.eulerFactor ℂ (deg i)) =
      PowerSeries.seqZeta (fun n ↦ ∑ i ∈ S, if deg i ∣ n then (deg i : ℂ) else 0) := by
  rw [PowerSeries.seqZeta_sum]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [← show PowerSeries.map (Rat.castHom ℂ) (PowerSeries.eulerFactor ℚ (deg i)) =
      PowerSeries.eulerFactor ℂ (deg i) by ext k; simp [PowerSeries.coeff_eulerFactor],
    PowerSeries.eulerFactor_eq_seqZeta (hpos i hi), map_ratCast_seqZeta]
  exact PowerSeries.seqZeta_congr fun _ _ ↦ by split_ifs <;> simp

private lemma exists_factor_pow_ne_one_of_mem_Ico {χ : MulChar (ZMod p) ℂ} {f : (ZMod p)[X]}
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ orderOf χ →
      ∃ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        ¬ ℓ ∣ (UniqueFactorizationMonoid.normalizedFactors f).count q)
    {j : ℕ} (hj : j ∈ Ico 1 (orderOf χ)) :
    ∃ q₀ ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
      (χ ^ j) ^ (UniqueFactorizationMonoid.normalizedFactors f).count q₀ ≠ 1 := by
  let nf := UniqueFactorizationMonoid.normalizedFactors f
  by_contra hall; push Not at hall
  obtain ⟨hj1, hjd⟩ := mem_Ico.mp hj
  let d := orderOf χ; let g := Nat.gcd d j; let t := d / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right d hj1
  have ht_gt : 1 < t := by
    have hmul : g * t = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d j)
    have hgt : g < d := lt_of_le_of_lt (Nat.gcd_le_right d hj1) hjd
    nlinarith
  obtain ⟨ℓ, hℓ, hℓt⟩ := Nat.exists_prime_and_dvd ht_gt.ne'
  obtain ⟨q, hqS, hq_nd⟩ := hcop ℓ hℓ (hℓt.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d j)))
  have hd_dvd : d ∣ j * nf.count q :=
    orderOf_dvd_of_pow_eq_one (by rw [pow_mul]; exact hall q hqS)
  have ht_dvd : t ∣ (j / g) * nf.count q := (Nat.mul_dvd_mul_iff_left hg_pos).mp (by
    rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d j), ← mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_right d j)])
  exact hq_nd (((Nat.coprime_div_gcd_div_gcd hg_pos).coprime_dvd_left hℓt).dvd_of_dvd_mul_left
    (hℓt.trans ht_dvd))

private noncomputable def ratFuncToPoly {F : Type*} [Field F] (P : Place F (RatFunc F)) : F[X] :=
  match (Place.ratFuncEquivMonicIrreducible F).symm P with
  | none => 0
  | some q => q.1

private lemma ratFuncToPoly_spec {F : Type*} [Field F] {P : Place F (RatFunc F)}
    (hne : P ≠ Place.infty F) :
    ∃ (q : F[X]) (_ : q.Monic) (hqi : Irreducible q),
      ratFuncToPoly P = q ∧ P = Place.adicOfIrreducible hqi := by
  rcases hopt : (Place.ratFuncEquivMonicIrreducible F).symm P with _ | ⟨q, hqm, hqi⟩
  · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
    rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_none] at this
    exact absurd this hne
  · have := congrArg (Place.ratFuncEquivMonicIrreducible F) hopt
    rw [Equiv.apply_symm_apply, Place.ratFuncEquivMonicIrreducible_some] at this
    exact ⟨q, hqm, hqi, by simp [ratFuncToPoly, hopt], this⟩

private lemma kummer_good_poly_fibre_sum {χ : MulChar (ZMod p) ℂ}
    {f : (ZMod p)[X]} (hfm : f.Monic)
    [Fact (Irreducible (X ^ orderOf χ - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f) :
      (RatFunc (ZMod p))[X]))]
    [FiniteDimensional (RatFunc (ZMod p))
      (AdjoinRoot (X ^ orderOf χ - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f) :
        (RatFunc (ZMod p))[X]))]
    {q : (ZMod p)[X]} (hqm : q.Monic) (hqi : Irreducible q) (hqf : ¬ q ∣ f)
    {n : ℕ} (hqn : q.natDegree ∣ n) (hn : 0 < n) :
    let F := RatFunc (ZMod p)
    let u : F := algebraMap (ZMod p)[X] F f
    let K := AdjoinRoot (X ^ orderOf χ - C u : F[X])
    let fib := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K)
      (Place.adicOfIrreducible hqi)).toFinset
    (∑ Q ∈ fib, if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      (q.natDegree : ℂ) + ∑ j ∈ Ico 1 (orderOf χ),
        (q.natDegree : ℂ) * (polyWeight (χ ^ j) f q) ^ (n / q.natDegree) := by
  intro F u K fib
  let d := orderOf χ; have hd_pos : 0 < d := ExponentialSum.orderOf_mulChar_pos χ
  have hd_dvd := ExponentialSum.orderOf_mulChar_dvd_card_sub_one χ
  have hirr : Irreducible (X ^ d - C u : F[X]) := Fact.out
  let y : K := AdjoinRoot.root (X ^ d - C u : F[X])
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hgen : F⟮y⟯ = ⊤ := IntermediateField.adjoin_root_eq_top _
  have hmin : minpoly F y = X ^ d - C u :=
    (minpoly.eq_of_irreducible_of_monic hirr (by rw [aeval_def]; exact AdjoinRoot.eval₂_root _)
      (monic_X_pow_sub_C u hd_pos.ne')).symm
  let P := Place.adicOfIrreducible hqi
  have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
  have hq_pos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
  let k := n / q.natDegree
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos
  have hk_mul : q.natDegree * k = n := Nat.mul_div_cancel' hqn
  have hterm : ∀ Q ∈ fib, (if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      (q.natDegree : ℂ) * (if Place.relativeDegree (ZMod p) F Q ∣ k then
        (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) := fun Q hQ ↦ by
    have hQr : Q.restrict (ZMod p) F = P := (Set.Finite.mem_toFinset _).mp hQ
    have hQdeg : Q.degree = q.natDegree * Place.relativeDegree (ZMod p) F Q := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q, hQr, hP_deg]
    have hdvd_iff : Q.degree ∣ n ↔ Place.relativeDegree (ZMod p) F Q ∣ k := by
      rw [hQdeg, ← hk_mul, mul_dvd_mul_iff_left hq_pos.ne']
    by_cases hdiv : Place.relativeDegree (ZMod p) F Q ∣ k
    · rw [ite_eq_left (hdvd_iff.mpr hdiv), ite_eq_left hdiv, hQdeg, Nat.cast_mul]
    · simp [hdiv, mt hdvd_iff.mp hdiv]
  rw [sum_congr rfl hterm, ← mul_sum]
  have hPord0 : P.ord u = 0 := by
    change P.ord (algebraMap (ZMod p)[X] F f) = 0
    rw [Place.ord_adicOfIrreducible_algebraMap hqi, multiplicity_eq_zero_of_not_dvd hqf,
      Nat.cast_zero]
  have hu_mem : u ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by rw [hPord0])
  let c₀ : P.ResidueField := IsLocalRing.residue P.integers ⟨u, hu_mem⟩
  have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ by
    have hpos := (P.mem_maximalIdeal_iff_ord_pos
      (RatFunc.algebraMap_ne_zero hfm.ne_zero)).mp ((IsLocalRing.residue_eq_zero_iff _).mp h0)
    change 0 < P.ord u at hpos; omega
  let φ : P.integers[X] := X ^ d - C ⟨u, hu_mem⟩
  have hφ_min : φ.map (algebraMap P.integers F) = minpoly F y := by
    rw [hmin]; simp only [φ, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]; rfl
  have _ := P.finiteDimensional_residueField hF
  have _ : Finite P.ResidueField := Module.finite_of_finite (ZMod p)
  have hdL : (d : P.ResidueField) ≠ 0 := by
    rw [← map_natCast (algebraMap (ZMod p) P.ResidueField)]
    exact (_root_.map_ne_zero _).mpr (ExponentialSum.natCast_ne_zero_of_dvd_card_sub_one hd_dvd)
  have hmonP : (X ^ d - C c₀ : P.ResidueField[X]).Monic := monic_X_pow_sub_C c₀ hd_pos.ne'
  let Sfac :=
    (UniqueFactorizationMonoid.normalizedFactors (X ^ d - C c₀ : P.ResidueField[X])).toFinset
  have hprod_fac : ∏ γ : Sfac, (γ : P.ResidueField[X]) =
      φ.map (IsLocalRing.residue P.integers) := by
    have hndup := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors
      hmonP.ne_zero).mp (separable_X_pow_sub_C c₀ hdL hc₀_ne).squarefree
    rw [show φ.map (IsLocalRing.residue P.integers) = X ^ d - C c₀ by simp [φ, c₀],
      prod_coe_sort Sfac (fun γ ↦ γ), prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hndup, Multiset.map_id',
      UniqueFactorizationMonoid.prod_normalizedFactors_eq hmonP.ne_zero, hmonP.normalize_eq_self]
  obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue (k := ZMod p)
    (k' := ZMod p) hF P hgen hφ_min (ι := Sfac) (γ := Subtype.val)
    (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
      (Multiset.mem_toFinset.mp i.2)).2.1)
    (fun i ↦ ((Polynomial.mem_normalizedFactors_iff hmonP.ne_zero).mp
      (Multiset.mem_toFinset.mp i.2)).1)
    Subtype.val_injective hprod_fac
  have hsum_fib : (∑ Q ∈ fib, if Place.relativeDegree (ZMod p) F Q ∣ k then
      (Place.relativeDegree (ZMod p) F Q : ℂ) else 0) =
      ∑ γ ∈ Sfac, if γ.natDegree ∣ k then (γ.natDegree : ℂ) else 0 :=
    (Finset.sum_bij (fun γ hγ ↦ (e ⟨γ, hγ⟩).1)
      (fun γ hγ ↦ (Set.Finite.mem_toFinset _).mpr (e ⟨γ, hγ⟩).2)
      (fun _ _ _ _ h ↦ congrArg Subtype.val (e.injective (Subtype.ext h)))
      (fun Q hQ ↦ ⟨(e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).1,
        (e.symm ⟨Q, (Set.Finite.mem_toFinset _).mp hQ⟩).2, by simp⟩)
      fun γ hγ ↦ by rw [he ⟨γ, hγ⟩]).symm
  rw [hsum_fib, ExponentialSum.sum_natDegree_factors_X_pow_sub_C χ hc₀_ne hk_pos,
    mul_add, mul_one, mul_sum]
  exact congrArg _ (sum_congr rfl fun j _ ↦ by
    rw [polyWeight, norm_residue_adicOfIrreducible_eq hqm hqi hfm hu_mem])

private noncomputable def badRatFuncPlaces (f : (ZMod p)[X]) (hf : f ≠ 0) :
    Finset (Place (ZMod p) (RatFunc (ZMod p))) :=
  insert (Place.infty (ZMod p))
    ((UniqueFactorizationMonoid.normalizedFactors f).toFinset.attach.image fun q ↦
      Place.adicOfIrreducible (mem_normalizedFactors_props hf q.2).1)

private noncomputable def badKummerPlaces (K : Type*) [Field K] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K]
    [FiniteDimensional (RatFunc (ZMod p)) K] (f : (ZMod p)[X]) (hf : f ≠ 0) :
    Finset (Place (ZMod p) K) :=
  (badRatFuncPlaces f hf).biUnion fun P ↦
    (Place.finite_setOf_restrict_eq (ZMod p) (RatFunc (ZMod p)) (k' := ZMod p) (F' := K)
      P).toFinset

private lemma mem_badKummerPlaces_iff (K : Type*) [Field K] [Algebra (ZMod p) K]
    [Algebra (RatFunc (ZMod p)) K] [IsScalarTower (ZMod p) (RatFunc (ZMod p)) K]
    [FiniteDimensional (RatFunc (ZMod p)) K] {f : (ZMod p)[X]} (hf : f ≠ 0) (Q : Place (ZMod p) K) :
    Q ∈ badKummerPlaces K f hf ↔
      Q.restrict (ZMod p) (RatFunc (ZMod p)) ∈ badRatFuncPlaces f hf := by
  simp only [badKummerPlaces, mem_biUnion, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨P, hP, hQr⟩ ↦ hQr ▸ hP, fun h ↦ ⟨Q.restrict (ZMod p) _, h, rfl⟩⟩

private lemma mem_badRatFuncPlaces_adic_iff {f q : (ZMod p)[X]} (hf : f ≠ 0) (hqm : q.Monic)
    (hqi : Irreducible q) :
    Place.adicOfIrreducible hqi ∈ badRatFuncPlaces f hf ↔
      q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
  simp only [badRatFuncPlaces, mem_insert, mem_image, mem_attach, true_and, Subtype.exists]
  constructor
  · rintro (hinf | ⟨q', hq', hpeq⟩)
    · exact absurd hinf (Place.adicOfIrreducible_ne_infty hqi)
    · have hass := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff
        (mem_normalizedFactors_props hf hq').1 hqi).mp hpeq
      rwa [← eq_of_monic_of_associated (mem_normalizedFactors_props hf hq').2.1 hqm hass]
  · intro hq; exact Or.inr ⟨q, hq, rfl⟩

private lemma restrict_eq_adic_of_ratFuncToPoly_eq {f q : (ZMod p)[X]} (hf : f ≠ 0)
    {P : Place (ZMod p) (RatFunc (ZMod p))} (hPnot : P ∉ badRatFuncPlaces f hf)
    (hto : ratFuncToPoly P = q) :
    ∃ (_ : q.Monic) (hqi : Irreducible q), P = Place.adicOfIrreducible hqi := by
  have hPne : P ≠ Place.infty (ZMod p) := fun h ↦
    hPnot (h ▸ by rw [badRatFuncPlaces]; exact mem_insert_self _ _)
  obtain ⟨q', hq'm, hq'i, hto', hPeq⟩ := ratFuncToPoly_spec hPne
  have hqq : q' = q := hto'.symm.trans hto; subst hqq
  exact ⟨hq'm, hq'i, hPeq⟩

private lemma placeDegreeDivSum_filter_eq {L : Type*} [Field L] [Algebra (ZMod p) L]
    (hL : IsFunctionField (ZMod p) L) (S_bad : Finset (Place (ZMod p) L))
    {n : ℕ} (hn : 0 < n) :
    (placeDegreeDivSum (ZMod p) L n : ℂ) =
      (∑ Q ∈ S_bad, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
        ∑ Q ∈ (Place.finite_setOf_degree_le hL n).toFinset.filter (· ∉ S_bad),
          if Q.degree ∣ n then (Q.degree : ℂ) else 0 := by
  have hsupp : (Function.support fun Q : Place (ZMod p) L ↦
      if Q.degree ∣ n then Q.degree else 0) ⊆
      ((Place.finite_setOf_degree_le hL n).toFinset : Set (Place (ZMod p) L)) := fun Q hQ ↦ by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hQ
    exact (Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hQ.1)
  rw [placeDegreeDivSum_def, finsum_eq_sum_of_support_subset _ hsupp, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_zero]
  rw [← sum_filter_add_sum_filter_not _ (· ∈ S_bad),
    sum_subset (fun _ hQ ↦ (mem_filter.mp hQ).2) (fun Q hQ hnot ↦ by
      by_cases hdvd : Q.degree ∣ n
      · exact absurd (mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_of_dvd hn hdvd), hQ⟩) hnot
      · simp [hdvd])]

private lemma placeDegreeDivSum_kummer_eq {χ : MulChar (ZMod p) ℂ}
    {f : (ZMod p)[X]} (hfm : f.Monic)
    [Fact (Irreducible (X ^ orderOf χ - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f) :
      (RatFunc (ZMod p))[X]))]
    [FiniteDimensional (RatFunc (ZMod p))
      (AdjoinRoot (X ^ orderOf χ - C (algebraMap (ZMod p)[X] (RatFunc (ZMod p)) f) :
        (RatFunc (ZMod p))[X]))]
    {n : ℕ} (hn : 0 < n) :
    let F := RatFunc (ZMod p)
    let K := AdjoinRoot (X ^ orderOf χ - C (algebraMap (ZMod p)[X] F f) : F[X])
    let S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
    let S_K := badKummerPlaces K f hfm.ne_zero
    (placeDegreeDivSum (ZMod p) K n : ℂ) =
      (∑ Q ∈ S_K, if Q.degree ∣ n then (Q.degree : ℂ) else 0) +
        (∑ q ∈ (monicIrredsLe n : Finset (ZMod p)[X]),
          if q ∉ S ∧ q.natDegree ∣ n then (q.natDegree : ℂ) else 0) +
        ∑ j ∈ Ico 1 (orderOf χ), monicTraceSum (polyWeight (χ ^ j) f) n := by
  intro F K S S_K
  let nf := UniqueFactorizationMonoid.normalizedFactors f; let S_F := badRatFuncPlaces f hfm.ne_zero
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  have hnot_dvd : ∀ {q : (ZMod p)[X]}, q.Monic → Irreducible q → q ∉ S → ¬ q ∣ f :=
    fun hqm hqi hqS hdvd ↦ hqS <| by
      have hmul : f = ∏ q' ∈ S, q' ^ nf.count q' := by
        have h1 := eq_leadingCoeff_mul_prod_count (f := f)
        rwa [hfm.leadingCoeff, map_one, one_mul] at h1
      obtain ⟨q', hq'S, hq'dvd⟩ := Prime.exists_mem_finset_dvd hqi.prime (hmul ▸ hdvd)
      obtain ⟨hq'_irr, hq'_mon, _, _⟩ := mem_normalizedFactors_props hfm.ne_zero hq'S
      rwa [eq_of_monic_of_associated hqm hq'_mon
        (hqi.associated_of_dvd hq'_irr (hqi.prime.dvd_of_dvd_pow hq'dvd))]
  let toPoly_K : Place (ZMod p) K → (ZMod p)[X] := fun Q ↦ ratFuncToPoly (Q.restrict (ZMod p) F)
  rw [placeDegreeDivSum_filter_eq hK S_K hn, add_assoc]; congr 1
  let T_K := (Place.finite_setOf_degree_le hK n).toFinset.filter (· ∉ S_K)
  rw [← sum_fiberwise_of_maps_to (t := (monicIrredsLe n : Finset (ZMod p)[X])) (g := toPoly_K)
    (fun Q hQ ↦ by
      obtain ⟨hQdeg, hQnot⟩ := mem_filter.mp hQ
      have hQne : Q.restrict (ZMod p) F ≠ Place.infty (ZMod p) := fun h ↦
        (mem_badKummerPlaces_iff K hfm.ne_zero Q).not.mp hQnot
          (h ▸ by rw [badRatFuncPlaces]; exact mem_insert_self _ _)
      obtain ⟨q, hqm, hqi, hto, hQr⟩ := ratFuncToPoly_spec hQne
      change ratFuncToPoly (Q.restrict (ZMod p) F) ∈ _; rw [hto, mem_monicIrredsLe]
      refine ⟨hqm, hqi, le_trans ?_ ((Set.Finite.mem_toFinset _).mp hQdeg)⟩
      rw [← Place.degree_adicOfIrreducible hqi, ← hQr,
        Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q]
      exact Nat.le_mul_of_pos_right _ (Place.one_le_relativeDegree (ZMod p) F Q))]
  have hfibre : ∀ q ∈ (monicIrredsLe n : Finset (ZMod p)[X]),
      (∑ Q ∈ T_K.filter (fun Q ↦ toPoly_K Q = q), if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
      (if q ∉ S ∧ q.natDegree ∣ n then (q.natDegree : ℂ) else 0) +
        ∑ j ∈ Ico 1 (orderOf χ), if q.natDegree ∣ n then
          (q.natDegree : ℂ) * (polyWeight (χ ^ j) f q) ^ (n / q.natDegree) else 0 := by
    intro q hq; obtain ⟨hqm, hqi, _⟩ := mem_monicIrredsLe.mp hq
    let P := Place.adicOfIrreducible hqi
    have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
    have hq_pos := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hqi)
    by_cases hqS : q ∈ S
    · have hPS : P ∈ S_F := (mem_badRatFuncPlaces_adic_iff hfm.ne_zero hqm hqi).mpr hqS
      have hempty : T_K.filter (fun Q ↦ toPoly_K Q = q) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro Q hQ; obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
        have hQnot : Q.restrict (ZMod p) F ∉ S_F :=
          (mem_badKummerPlaces_iff K hfm.ne_zero Q).not.mp (mem_filter.mp hQT).2
        exact hQnot ((restrict_eq_adic_of_ratFuncToPoly_eq hfm.ne_zero hQnot hto).2.2 ▸ hPS)
      rw [hempty, sum_empty, ite_eq_right (by simp [hqS]), zero_add]
      by_cases hqn : q.natDegree ∣ n
      · exact (sum_eq_zero fun j _ ↦ by
          simp [hqn, polyWeight_eq_zero_of_dvd (χ ^ j) hfm hqm hqi
            (mem_normalizedFactors_props hfm.ne_zero hqS).2.2.1,
            zero_pow (Nat.div_pos (Nat.le_of_dvd hn hqn) hq_pos).ne']).symm
      · simp [hqn]
    · have hPgood : P ∉ S_F := mt (mem_badRatFuncPlaces_adic_iff hfm.ne_zero hqm hqi).mp hqS
      let fib := (Place.finite_setOf_restrict_eq (ZMod p) F (k' := ZMod p) (F' := K) P).toFinset
      have hsub_fib : T_K.filter (fun Q ↦ toPoly_K Q = q) ⊆ fib := fun Q hQ ↦ by
        obtain ⟨hQT, hto⟩ := mem_filter.mp hQ
        have hQnot : Q.restrict (ZMod p) F ∉ S_F :=
          (mem_badKummerPlaces_iff K hfm.ne_zero Q).not.mp (mem_filter.mp hQT).2
        exact (Set.Finite.mem_toFinset _).mpr
          (restrict_eq_adic_of_ratFuncToPoly_eq hfm.ne_zero hQnot hto).2.2
      rw [show (∑ Q ∈ T_K.filter (fun Q ↦ toPoly_K Q = q),
            if Q.degree ∣ n then (Q.degree : ℂ) else 0) =
          ∑ Q ∈ fib, if Q.degree ∣ n then (Q.degree : ℂ) else 0 by
        refine sum_subset hsub_fib fun Q hQ hnot ↦ ?_
        by_cases hdvd : Q.degree ∣ n
        · exfalso; apply hnot
          have hQr : Q.restrict (ZMod p) F = P := (Set.Finite.mem_toFinset _).mp hQ
          refine mem_filter.mpr ⟨mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
            (Nat.le_of_dvd hn hdvd),
            (mem_badKummerPlaces_iff K hfm.ne_zero Q).not.mpr (hQr ▸ hPgood)⟩, ?_⟩
          simp only [toPoly_K, ratFuncToPoly, hQr, show P = Place.adicOfIrreducible hqi from rfl,
            Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible (ZMod p) ⟨q, hqm, hqi⟩]
        · simp [hdvd]]
      by_cases hqn : q.natDegree ∣ n
      · simp only [hqS, not_false_eq_true, hqn, and_self, ↓reduceIte]
        exact kummer_good_poly_fibre_sum hfm hqm hqi (hnot_dvd hqm hqi hqS) hqn hn
      · simp only [hqn, and_false, ↓reduceIte, sum_const_zero, add_zero]
        exact sum_eq_zero fun Q hQ ↦ by simp [show ¬ Q.degree ∣ n from fun hdvd ↦ hqn <| by
          rw [Place.degree_eq_degree_restrict_mul_relativeDegree (ZMod p) F Q,
            (Set.Finite.mem_toFinset _).mp hQ, hP_deg] at hdvd
          exact dvd_trans (dvd_mul_right _ _) hdvd]
  rw [sum_congr rfl hfibre, sum_add_distrib, sum_comm]; simp only [monicTraceSum_def]

private lemma placeDegreeDivSum_ratFunc_eq {f : (ZMod p)[X]} (hf : f ≠ 0) {n : ℕ} (hn : 0 < n) :
    let F := RatFunc (ZMod p)
    let S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
    let S_F := badRatFuncPlaces f hf
    (placeDegreeDivSum (ZMod p) F n : ℂ) =
      (∑ P ∈ S_F, if P.degree ∣ n then (P.degree : ℂ) else 0) +
        ∑ q ∈ (monicIrredsLe n : Finset (ZMod p)[X]),
          if q ∉ S ∧ q.natDegree ∣ n then (q.natDegree : ℂ) else 0 := by
  intro F S S_F; have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  rw [placeDegreeDivSum_filter_eq hF S_F hn]; congr 1
  let T_F := (Place.finite_setOf_degree_le hF n).toFinset.filter (· ∉ S_F)
  rw [← sum_fiberwise_of_maps_to (t := (monicIrredsLe n : Finset (ZMod p)[X])) (g := ratFuncToPoly)
    fun P hP ↦ by
      obtain ⟨hPdeg, hPnot⟩ := mem_filter.mp hP
      have hPne : P ≠ Place.infty (ZMod p) := fun h ↦
        hPnot (h ▸ by dsimp only [S_F]; rw [badRatFuncPlaces]; exact mem_insert_self _ _)
      obtain ⟨q, hqm, hqi, hto, hPeq⟩ := ratFuncToPoly_spec hPne
      rw [hto, mem_monicIrredsLe]
      exact ⟨hqm, hqi, by
        rw [← Place.degree_adicOfIrreducible hqi, ← hPeq]
        exact (Set.Finite.mem_toFinset _).mp hPdeg⟩]
  refine sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hqm, hqi, hqle⟩ := mem_monicIrredsLe.mp hq
  let P := Place.adicOfIrreducible hqi
  have hP_deg : P.degree = q.natDegree := Place.degree_adicOfIrreducible hqi
  by_cases hqS : q ∈ S
  · have hPS : P ∈ S_F := (mem_badRatFuncPlaces_adic_iff hf hqm hqi).mpr hqS
    have hempty : T_F.filter (fun P' ↦ ratFuncToPoly P' = q) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro P' hP'; obtain ⟨hP'T, hto⟩ := mem_filter.mp hP'
      exact (mem_filter.mp hP'T).2
        ((restrict_eq_adic_of_ratFuncToPoly_eq hf (mem_filter.mp hP'T).2 hto).2.2 ▸ hPS)
    rw [hempty, sum_empty, ite_eq_right (by simp [hqS])]
  · have hPgood : P ∉ S_F := mt (mem_badRatFuncPlaces_adic_iff hf hqm hqi).mp hqS
    have hsing : T_F.filter (fun P' ↦ ratFuncToPoly P' = q) = {P} := by
      ext P'; simp only [mem_filter, mem_singleton, T_F, Set.Finite.mem_toFinset]
      refine ⟨fun ⟨⟨_, hP'not⟩, hto⟩ ↦ (restrict_eq_adic_of_ratFuncToPoly_eq hf hP'not hto).2.2, ?_⟩
      rintro rfl; refine ⟨⟨by change P.degree ≤ n; rw [hP_deg]; exact hqle, hPgood⟩, ?_⟩
      simp only [ratFuncToPoly, show P = Place.adicOfIrreducible hqi from rfl,
        Place.ratFuncEquivMonicIrreducible_symm_adicOfIrreducible (ZMod p) ⟨q, hqm, hqi⟩]
    rw [hsing, sum_singleton, hP_deg]; simp [hqS]

private lemma kummer_poly_trace_sum {χ : MulChar (ZMod p) ℂ} (hχ : 1 < orderOf χ)
    {f : (ZMod p)[X]} (hfm : f.Monic)
    (hcop : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ orderOf χ →
      ∃ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset,
        ¬ ℓ ∣ (UniqueFactorizationMonoid.normalizedFactors f).count q) :
    ‖∑ x : ZMod p, χ (f.eval x)‖ ≤
      (((∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree : ℕ) : ℝ) -
          1) *
        Real.sqrt p := by
  let d := orderOf χ; have hd_pos : 0 < d := by omega
  have hd_dvd : d ∣ p - 1 := by
    simpa [ZMod.card] using ExponentialSum.orderOf_mulChar_dvd_card_sub_one χ
  let S := (UniqueFactorizationMonoid.normalizedFactors f).toFinset
  have hd_roots_pos : 0 < ∑ q ∈ S, q.natDegree := by
    obtain ⟨ℓ, hℓ, hℓd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    obtain ⟨q, hq, _⟩ := hcop ℓ hℓ hℓd
    exact lt_of_lt_of_le (natDegree_pos_iff_degree_pos.mpr
      (degree_pos_of_irreducible (mem_normalizedFactors_props hfm.ne_zero hq).1))
      (single_le_sum (fun _ _ ↦ Nat.zero_le _) hq)
  let d_roots := ∑ q ∈ S, q.natDegree
  let F := RatFunc (ZMod p); let u : F := algebraMap (ZMod p)[X] F f
  let _ : Fact (Irreducible (X ^ d - C u : F[X])) :=
    ⟨irreducible_X_pow_sub_C_ratFunc_poly hd_pos hd_dvd hfm.ne_zero hcop⟩
  let K := AdjoinRoot (X ^ d - C u : F[X])
  let _ : FiniteDimensional F K :=
    (AdjoinRoot.powerBasis (monic_X_pow_sub_C u hd_pos.ne').ne_zero).finite
  have hF : IsFunctionField (ZMod p) F := IsFunctionField.ratFunc (ZMod p)
  have hK : IsFunctionField (ZMod p) K := hF.finite_extension
  have hexK := isIntegrallyClosedIn_adjoinRoot_ratFunc_poly hd_pos hd_dvd hfm.ne_zero hcop
  let S_F := badRatFuncPlaces f hfm.ne_zero; let S_K := badKummerPlaces K f hfm.ne_zero
  have hSF_pos : ∀ P ∈ S_F, 0 < P.degree := fun P _ ↦ P.one_le_degree_of_isFunctionField hF
  have hSK_pos : ∀ Q ∈ S_K, 0 < Q.degree := fun Q _ ↦ Q.one_le_degree_of_isFunctionField hK
  have hZ_rel :
      PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) *
          (∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) =
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) F) *
          (∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
          ∏ j ∈ Ico 1 d, monicLSeries (polyWeight (χ ^ j) f) := by
    rw [map_zetaSeries_complex_eq_seqZeta hK, map_zetaSeries_complex_eq_seqZeta hF,
      prod_eulerFactor_complex_eq_seqZeta S_F Place.degree hSF_pos,
      prod_eulerFactor_complex_eq_seqZeta S_K Place.degree hSK_pos]
    simp_rw [monicLSeries_eq_seqZeta (polyWeight_one _ _)
      (fun _ _ h₁ h₂ ↦ polyWeight_mul _ _ h₁ h₂)]
    rw [← PowerSeries.seqZeta_sum, ← PowerSeries.seqZeta_add_apply,
      ← PowerSeries.seqZeta_add_apply, ← PowerSeries.seqZeta_add_apply]
    exact PowerSeries.seqZeta_congr fun n hn ↦ by
      rw [placeDegreeDivSum_kummer_eq hfm (Nat.pos_of_ne_zero hn),
        placeDegreeDivSum_ratFunc_eq hfm.ne_zero (Nat.pos_of_ne_zero hn)]; ring
  have hcoe_L : ∀ j ∈ Ico 1 d,
      ((polyLPoly (χ ^ j) f (d_roots - 1) : ℂ[X]) : PowerSeries ℂ) =
        monicLSeries (polyWeight (χ ^ j) f) := fun j hj ↦
    coe_polyLPoly_eq hfm (exists_factor_pow_ne_one_of_mem_Ico hcop hj)
  have hLK_coe : (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) := by
    rw [show (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ) =
        PowerSeries.map (Int.castRingHom ℂ) (clearedZetaSeries (ZMod p) K) by
        rw [← coe_zetaPolynomial hK (exists_divisor_degree_eq_one hK hexK)]; ext k; simp,
      clearedZetaSeries_def]
    simp only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast, Nat.card_zmod]
  have hLF_coe : (1 : PowerSeries ℂ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) *
        PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) F) := by
    have h1 := congrArg (PowerSeries.map (Int.castRingHom ℂ))
      (clearedZetaSeries_ratFunc (k := ZMod p))
    rw [map_one, clearedZetaSeries_def] at h1
    simpa only [map_mul, map_sub, map_one, PowerSeries.map_X, map_natCast, Nat.card_zmod] using
      h1.symm
  have hpoly_ps :
      (((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
          ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) : ℂ[X]) : PowerSeries ℂ) =
      (((∏ P ∈ S_F, (1 - (X : ℂ[X]) ^ P.degree)) *
          ∏ j ∈ Ico 1 d, polyLPoly (χ ^ j) f (d_roots - 1) : ℂ[X]) : PowerSeries ℂ) := by
    change coeToPowerSeries.ringHom _ = coeToPowerSeries.ringHom _
    simp only [map_mul, map_prod, map_sub, map_one, map_pow, coeToPowerSeries.ringHom_apply, coe_X]
    rw [prod_congr rfl hcoe_L, hLK_coe]
    have hmulF := PowerSeries.prod_eulerFactor_mul_prod ℂ S_F Place.degree hSF_pos
    have hmulK := PowerSeries.prod_eulerFactor_mul_prod ℂ S_K Place.degree hSK_pos
    calc _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X)) *
            (PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) *
              ∏ P ∈ S_F, PowerSeries.eulerFactor ℂ P.degree) *
            (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
            ∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree) := by
              linear_combination -((1 - PowerSeries.X) *
                (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) *
                PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) K) *
                ∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree)) * hmulF
      _ = ((1 - PowerSeries.X) * (1 - PowerSeries.C (p : ℂ) * PowerSeries.X) *
            PowerSeries.map (Int.castRingHom ℂ) (zetaSeries (ZMod p) F)) *
          ((∏ Q ∈ S_K, PowerSeries.eulerFactor ℂ Q.degree) *
            ∏ Q ∈ S_K, (1 - PowerSeries.X ^ Q.degree)) *
          (∏ P ∈ S_F, (1 - PowerSeries.X ^ P.degree)) *
          ∏ j ∈ Ico 1 d, monicLSeries (polyWeight (χ ^ j) f) := by rw [hZ_rel]; ring
      _ = _ := by rw [← hLF_coe, hmulK, one_mul, one_mul]
  let P := polyLPoly χ f (d_roots - 1)
  have hP_dvd : P ∣ (zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree) := by
    rw [coe_injective ℂ hpoly_ps]
    have hdvd := dvd_prod_of_mem (fun j ↦ polyLPoly (χ ^ j) f (d_roots - 1))
      (mem_Ico.mpr ⟨le_rfl, hχ⟩)
    rw [pow_one] at hdvd; exact hdvd.mul_left _
  have hP_c0 : P.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) (hcoe_L 1 (mem_Ico.mpr ⟨le_rfl, hχ⟩))
    rwa [pow_one, coeff_coe, coeff_zero_monicLSeries, polyWeight_one] at h
  have hP_c1 : P.coeff 1 = ∑ x : ZMod p, χ (f.eval x) := by
    have h := congrArg (PowerSeries.coeff 1) (hcoe_L 1 (mem_Ico.mpr ⟨le_rfl, hχ⟩))
    rwa [pow_one, coeff_coe, coeff_one_monicLSeries_polyWeight χ hfm] at h
  have hdeg_cast : ((d_roots - 1 : ℕ) : ℝ) = ((d_roots : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hd_roots_pos, Nat.cast_one]
  change ‖∑ x : ZMod p, χ (f.eval x)‖ ≤ (((d_roots : ℕ) : ℝ) - 1) * Real.sqrt p
  rw [← hP_c1, ← hdeg_cast]
  refine norm_coeff_one_le_of_roots_bound (Real.sqrt_nonneg p) hP_c0
    (natDegree_polyLPoly_le χ f (d_roots - 1)) fun ω _ hω_eval ↦ ?_
  obtain ⟨R, hR⟩ := hP_dvd
  have hev : ((zetaPolynomial (ZMod p) K).map (Int.castRingHom ℂ) *
      ∏ Q ∈ S_K, (1 - (X : ℂ[X]) ^ Q.degree)).eval ω⁻¹ = 0 := by
    rw [hR, eval_mul, hω_eval, zero_mul]
  rcases mul_eq_zero.mp (by rwa [eval_mul] at hev) with hLK0 | hinf0
  · have hnorm := norm_eq_inv_sqrt_of_aeval_zetaPolynomial_eq_zero hK hexK
      (by rw [aeval_def, ← eval_map]; exact hLK0)
    rw [Nat.card_zmod, norm_inv, inv_inj] at hnorm; exact hnorm.le
  · rw [eval_prod, prod_eq_zero_iff] at hinf0; obtain ⟨Q, hQ, hQ0⟩ := hinf0
    simp only [eval_sub, eval_one, eval_pow, eval_X, sub_eq_zero] at hQ0
    have h1 : ‖ω⁻¹‖ ^ Q.degree = 1 := by rw [← norm_pow, hQ0.symm, norm_one]
    have hnorm_inv : ‖ω⁻¹‖ = 1 := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_one₀ (norm_nonneg _) hlt (hSK_pos Q hQ).ne').ne h1
      · exact (one_lt_pow₀ hgt (hSK_pos Q hQ).ne').ne' h1
    rw [norm_inv, inv_eq_one] at hnorm_inv
    exact hnorm_inv ▸ Real.one_le_sqrt.mpr (by exact_mod_cast (Fact.out : p.Prime).one_le)

end PolyWeightAndLSeries

/-! ### 2. Main Weil multiplicative character sum bound -/

section MainTheorem

variable {p : ℕ} [Fact p.Prime]

private lemma norm_mulChar_unit_eq_one (ψ : MulChar (ZMod p) ℂ) {c : ZMod p} (hc : c ≠ 0) :
    ‖ψ c‖ = 1 := by
  have hpow : (ψ c) ^ (p - 1) = 1 := by
    have hu := congrArg Units.val (pow_card_eq_one (x := Units.mk0 c hc))
    rw [Fintype.card_units, ZMod.card, Units.val_pow_eq_pow_val, Units.val_one] at hu
    rw [← map_pow, show c ^ (p - 1) = 1 from hu, map_one]
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  have hnorm_pow : ‖ψ c‖ ^ (p - 1) = 1 := by rw [← norm_pow, hpow, norm_one]
  by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (pow_lt_one₀ (norm_nonneg _) hlt hp1.ne').ne hnorm_pow
  · exact (one_lt_pow₀ hgt hp1.ne').ne' hnorm_pow

private lemma normalizedFactors_finset_prod_pow (T : Finset (ZMod p)[X]) (e : (ZMod p)[X] → ℕ)
    (hT : ∀ q ∈ T, Irreducible q ∧ q.Monic) :
    UniqueFactorizationMonoid.normalizedFactors (∏ q ∈ T, q ^ e q) =
      ∑ q ∈ T, e q • ({q} : Multiset (ZMod p)[X]) := by
  induction T using Finset.induction with
  | empty => simp
  | insert q T hq ih =>
    have hq_pr := hT q (mem_insert_self _ _)
    have hT_pr : ∀ q' ∈ T, Irreducible q' ∧ q'.Monic := fun q' hq' ↦ hT q' (mem_insert_of_mem hq')
    have hprod_ne : (∏ q' ∈ T, q' ^ e q') ≠ 0 :=
      prod_ne_zero_iff.mpr fun q' hq' ↦ pow_ne_zero _ (hT_pr q' hq').1.ne_zero
    rw [prod_insert hq, sum_insert hq,
      UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero _ hq_pr.1.ne_zero) hprod_ne,
      UniqueFactorizationMonoid.normalizedFactors_pow,
      UniqueFactorizationMonoid.normalizedFactors_irreducible hq_pr.1,
      hq_pr.2.normalize_eq_self, ih hT_pr]

/-- **Repaired Weil multiplicative character sum bound (scalar form)**: for any prime $p$,
multiplicative character $\psi$ of $\mathbb{F}_p$ of order $m > 1$, polynomial
$f \in \mathbb{F}_p[X]$ not of the form $c g^m$, and $a \in \mathbb{F}_p$,
$\left\|\sum_{x \in \mathbb{F}_p} \psi(a f(x))\right\| \le (d - 1)\sqrt{p}$, where $d$ is the
number of distinct roots of $f$ in its splitting field over $\mathbb{F}_p$. -/
theorem norm_sum_mulChar_eval_poly_le_of_not_exists_C_mul_pow
    {ψ : MulChar (ZMod p) ℂ} (hψ : 1 < orderOf ψ)
    {f : (ZMod p)[X]}
    (hf : ¬ ∃ (c : ZMod p) (g : (ZMod p)[X]), f = C c * g ^ orderOf ψ)
    (a : ZMod p) :
    ‖∑ x : ZMod p, ψ (a * f.eval x)‖ ≤
      (((f.map (algebraMap (ZMod p) f.SplittingField)).roots.toFinset.card : ℝ) - 1) *
        Real.sqrt p := by
  have hf_ne : f ≠ 0 := fun h0 ↦ hf ⟨0, 0, by simp [h0, zero_pow (by omega : orderOf ψ ≠ 0)]⟩
  rw [card_toFinset_roots_map_splittingField_eq_sum_natDegree hf_ne]
  let nf := UniqueFactorizationMonoid.normalizedFactors f; let S := nf.toFinset
  have hnot_all_dvd : ¬ ∀ q ∈ S, orderOf ψ ∣ nf.count q := fun hall ↦ by
    refine hf ⟨f.leadingCoeff, ∏ q ∈ S, q ^ (nf.count q / orderOf ψ), ?_⟩
    conv_lhs => rw [eq_leadingCoeff_mul_prod_count (f := f)]
    change C f.leadingCoeff * ∏ q ∈ S, q ^ nf.count q =
      C f.leadingCoeff * (∏ q ∈ S, q ^ (nf.count q / orderOf ψ)) ^ orderOf ψ
    rw [← Finset.prod_pow]
    exact congrArg (C f.leadingCoeff * ·)
      (prod_congr rfl fun q hq ↦ by rw [← pow_mul, Nat.div_mul_cancel (hall q hq)])
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [zero_mul, MulChar.map_zero, sum_const_zero, norm_zero]
    obtain ⟨q₀, hq₀⟩ : S.Nonempty := by
      by_contra hsempty; rw [not_nonempty_iff_eq_empty] at hsempty
      exact hnot_all_dvd fun q hq ↦ by simp [S, hsempty] at hq
    have hd_ge1 : 1 ≤ ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree :=
      lt_of_lt_of_le (natDegree_pos_iff_degree_pos.mpr
        (degree_pos_of_irreducible (mem_normalizedFactors_props hf_ne hq₀).1))
        (single_le_sum (fun _ _ ↦ Nat.zero_le _) hq₀)
    have hd_ge1' : (1 : ℝ) ≤
        ((∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree : ℕ) : ℝ) :=
      by exact_mod_cast hd_ge1
    exact mul_nonneg (by linarith) (Real.sqrt_nonneg p)
  · let f₁ : (ZMod p)[X] := C f.leadingCoeff⁻¹ * f
    have hlc_ne : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf_ne
    have hf₁_mon : f₁.Monic := by
      rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc_ne]
    have hnf₁ : UniqueFactorizationMonoid.normalizedFactors f₁ = nf :=
      (associated_unit_mul_left f _
        (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc_ne)))).normalizedFactors_eq
    have hmul_sum : ‖∑ x : ZMod p, ψ (a * f.eval x)‖ = ‖∑ x : ZMod p, ψ (f₁.eval x)‖ := by
      have hterm : ∀ x : ZMod p, ψ (a * f.eval x) = ψ (a * f.leadingCoeff) * ψ (f₁.eval x) :=
        fun x ↦ by
          rw [← map_mul]; congr 1; simp only [f₁, eval_mul, eval_C]
          rw [mul_assoc a f.leadingCoeff (f.leadingCoeff⁻¹ * eval x f),
            ← mul_assoc f.leadingCoeff f.leadingCoeff⁻¹ (eval x f),
            mul_inv_cancel₀ hlc_ne, one_mul]
      rw [sum_congr rfl fun x _ ↦ hterm x, ← mul_sum, norm_mul,
        norm_mulChar_unit_eq_one ψ (mul_ne_zero ha0 hlc_ne), one_mul]
    let m := orderOf ψ; let g₀ := Nat.gcd m (S.gcd (fun q ↦ nf.count q))
    have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg₀_dvd_m : g₀ ∣ m := Nat.gcd_dvd_left m _
    have hg₀_dvd_e : ∀ q ∈ S, g₀ ∣ nf.count q := fun q hq ↦
      (Nat.gcd_dvd_right m _).trans (Finset.gcd_dvd hq)
    have hg₀_lt : g₀ < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hg₀_dvd_m) fun heq ↦
      hnot_all_dvd fun q hq ↦ by change m ∣ nf.count q; rw [← heq]; exact hg₀_dvd_e q hq
    let ψ₁ : MulChar (ZMod p) ℂ := ψ ^ g₀
    have hψ₁_ord : orderOf ψ₁ = m / g₀ := by
      rw [orderOf_pow' ψ hg₀_pos.ne', Nat.gcd_eq_right hg₀_dvd_m]
    have hψ₁_gt : 1 < orderOf ψ₁ := by
      rw [hψ₁_ord]; obtain ⟨k, hk⟩ := hg₀_dvd_m
      have hk1 : k ≠ 1 := fun h1 ↦ hg₀_lt.ne (by rw [hk, h1, mul_one])
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by
        have hm_gt : 1 < m := hψ; rw [hk, h0, mul_zero] at hm_gt; omega
      rw [hk, Nat.mul_div_cancel_left k hg₀_pos]; omega
    let f₀ : (ZMod p)[X] := ∏ q ∈ S, q ^ (nf.count q / g₀)
    have hf₀_mon : f₀.Monic := monic_prod_of_monic _ _ fun q hq ↦
      (mem_normalizedFactors_props hf_ne hq).2.1.pow _
    have hf₁_eq_pow : f₁ = f₀ ^ g₀ := by
      have hf₁_prod : f₁ = ∏ q ∈ S, q ^ nf.count q := by
        have h1 := eq_leadingCoeff_mul_prod_count (f := f₁)
        rwa [hf₁_mon.leadingCoeff, map_one, one_mul, hnf₁] at h1
      dsimp only [f₀]; rw [hf₁_prod, ← Finset.prod_pow]
      exact prod_congr rfl fun q hq ↦ by rw [← pow_mul, Nat.div_mul_cancel (hg₀_dvd_e q hq)]
    have hsum_eq : (∑ x : ZMod p, ψ (f₁.eval x)) = ∑ x : ZMod p, ψ₁ (f₀.eval x) :=
      sum_congr rfl fun x _ ↦ by
        rw [hf₁_eq_pow, eval_pow, MulChar.pow_apply' ψ hg₀_pos.ne' (f₀.eval x), map_pow]
    have hnf₀ := normalizedFactors_finset_prod_pow S (fun q ↦ nf.count q / g₀) fun q hq ↦
      ⟨(mem_normalizedFactors_props hf_ne hq).1, (mem_normalizedFactors_props hf_ne hq).2.1⟩
    have hcount₀ : ∀ q ∈ S, (UniqueFactorizationMonoid.normalizedFactors f₀).count q =
        nf.count q / g₀ := fun q hqS ↦ by
      change (UniqueFactorizationMonoid.normalizedFactors
        (∏ q' ∈ S, q' ^ (nf.count q' / g₀))).count q = nf.count q / g₀
      rw [hnf₀, Multiset.count_sum', Finset.sum_eq_single q (fun q' _ hne ↦ by
        simp [Multiset.count_nsmul, Multiset.count_singleton, ite_eq_right hne.symm])
        (fun hnot ↦ absurd hqS hnot)]
      simp [Multiset.count_nsmul]
    have hS₀ : (UniqueFactorizationMonoid.normalizedFactors f₀).toFinset = S := by
      ext q; rw [Multiset.mem_toFinset, ← Multiset.count_pos]
      by_cases hqS : q ∈ S
      · simp only [hqS, iff_true]; rw [hcount₀ q hqS]
        exact Nat.div_pos (Nat.le_of_dvd
          (mem_normalizedFactors_props hf_ne hqS).2.2.2 (hg₀_dvd_e q hqS)) hg₀_pos
      · simp only [hqS, iff_false, not_lt, Nat.le_zero]
        change (UniqueFactorizationMonoid.normalizedFactors
          (∏ q' ∈ S, q' ^ (nf.count q' / g₀))).count q = 0
        rw [hnf₀, Multiset.count_sum']
        exact Finset.sum_eq_zero fun q' hq'S ↦ by
          have hne : q ≠ q' := fun h ↦ hqS (h ▸ hq'S)
          simp [hne]
    have hcop₀ : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ orderOf ψ₁ →
        ∃ q ∈ (UniqueFactorizationMonoid.normalizedFactors f₀).toFinset,
          ¬ ℓ ∣ (UniqueFactorizationMonoid.normalizedFactors f₀).count q := fun ℓ hℓ hℓd ↦ by
      by_contra hall; push Not at hall
      have hℓ_dvd_e : ∀ q ∈ S, g₀ * ℓ ∣ nf.count q := fun q hqS ↦ by
        have h1 := hall q (hS₀ ▸ hqS); rw [hcount₀ q hqS] at h1
        exact (Nat.dvd_div_iff_mul_dvd (hg₀_dvd_e q hqS)).mp h1
      have hℓ_dvd_m := (Nat.dvd_div_iff_mul_dvd hg₀_dvd_m).mp (hψ₁_ord ▸ hℓd)
      exact hℓ.not_dvd_one ((Nat.mul_dvd_mul_iff_left hg₀_pos).mp
        (by simpa using Nat.dvd_gcd hℓ_dvd_m (Finset.dvd_gcd hℓ_dvd_e)))
    have hsum_deg :
        (∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f₀).toFinset, q.natDegree) =
          ∑ q ∈ (UniqueFactorizationMonoid.normalizedFactors f).toFinset, q.natDegree := by
      rw [hS₀]
    rw [hmul_sum, hsum_eq, ← hsum_deg]; exact kummer_poly_trace_sum hψ₁_gt hf₀_mon hcop₀

/-- **Repaired Weil multiplicative character sum bound (algebraic-closure form)**: for any
prime $p$, multiplicative character $\psi$ of $\mathbb{F}_p$ of order $m > 1$, polynomial
$f \in \mathbb{F}_p[X]$ that is not an $m$-th power over $\overline{\mathbb{F}_p}[X]$, and
$a \in \mathbb{F}_p$,
$\left\|\sum_{x \in \mathbb{F}_p} \psi(a f(x))\right\| \le (d - 1)\sqrt{p}$, where $d$ is the
number of distinct roots of $f$ in its splitting field over $\mathbb{F}_p$. -/
theorem norm_sum_mulChar_eval_poly_le
    {ψ : MulChar (ZMod p) ℂ} (hψ : 1 < orderOf ψ)
    {f : (ZMod p)[X]}
    (hf : ¬ ∃ g : (AlgebraicClosure (ZMod p))[X],
      f.map (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))) = g ^ orderOf ψ)
    (a : ZMod p) :
    ‖∑ x : ZMod p, ψ (a * f.eval x)‖ ≤
      (((f.map (algebraMap (ZMod p) f.SplittingField)).roots.toFinset.card : ℝ) - 1) *
        Real.sqrt p :=
  norm_sum_mulChar_eval_poly_le_of_not_exists_C_mul_pow hψ
    ((not_exists_C_mul_pow_iff_not_exists_map_eq_pow_algebraicClosure (by omega) f).mpr hf) a

end MainTheorem

end Papers.arxiv_2506_12559
