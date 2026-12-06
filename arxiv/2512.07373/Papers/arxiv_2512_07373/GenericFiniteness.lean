module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.CopositivityCriterion
public import Papers.arxiv_2512_07373.ZariskiClosure

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Pi
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Localization.FractionRing
import Papers.arxiv_2512_07373.CopositivityExamples

/-!
# Generic Finiteness of Viro Critical Solutions

Formalization of Proposition 4.3 (`main.tex:2019-2029`) from Feliu, Ferrer, and Telek
(`arXiv:2512.07373v3`, `main.tex`, updated 2026-07-07), proved completely under standard
Lean axioms via transcendence-basis reduction on the pivot-minor elimination variety.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

section GenericFiniteness

/-- Lifted exponent matrix $A^h \in \mathbb{Z}^{(n+1) \times \mathcal{A}}$ adjoining row $h$ at the
top of the support exponent matrix (`main.tex:2024`). -/
def liftedExpMatrix {n : ℕ} [DecidableEq (Fin n → ℤ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (h : ↑(Apos ∪ Aneg) → ℤ) :
    Matrix (Fin (n + 1)) ↑(Apos ∪ Aneg) ℤ :=
  Matrix.of fun k a ↦ Fin.cases (h a) (fun i ↦ a.1 i) k

theorem liftedExpMatrix_def {n : ℕ} [DecidableEq (Fin n → ℤ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (h : ↑(Apos ∪ Aneg) → ℤ) :
    liftedExpMatrix Apos Aneg h = Matrix.of fun k a ↦ Fin.cases (h a) (fun i ↦ a.1 i) k := by
  rfl

/-- Complex critical system $F(c \star t^h, x)$ on $\mathbb{C}^{\times} \times
(\mathbb{C}^{\times})^n$ (`main.tex:2025-2027`). -/
noncomputable def complexViroCritSystem {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (h : ↑(Apos ∪ Aneg) → ℤ)
    (c : ↑(Apos ∪ Aneg) → ℂ) (t : ℂ) (x : Fin n → ℂ) : Fin (n + 1) → ℂ :=
  fun k ↦ ∑ a : ↑(Apos ∪ Aneg),
    (Fin.cases (1 : ℂ) (fun i ↦ (a.1 i : ℂ)) k) *
      ((signVec (castSupport Apos) (castSupport Aneg) (castUnionSupportEquiv Apos Aneg a) : ℝ) :
        ℂ) * (c a * t ^ (h a) * complexMonomial a.1 x)

theorem complexViroCritSystem_def {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (h : ↑(Apos ∪ Aneg) → ℤ)
    (c : ↑(Apos ∪ Aneg) → ℂ) (t : ℂ) (x : Fin n → ℂ) :
    complexViroCritSystem Apos Aneg h c t x = fun k ↦ ∑ a : ↑(Apos ∪ Aneg),
      (Fin.cases (1 : ℂ) (fun i ↦ (a.1 i : ℂ)) k) *
        ((signVec (castSupport Apos) (castSupport Aneg) (castUnionSupportEquiv Apos Aneg a) : ℝ) :
          ℂ) * (c a * t ^ (h a) * complexMonomial a.1 x) := by rfl

private lemma complexMonomial_ofReal' {n : ℕ} (a : Fin n → ℤ) (x : Fin n → ℝ) :
    complexMonomial a (fun i ↦ (x i : ℂ)) = (Signomial.monomialRpow (castExp a) x : ℂ) := by
  rw [complexMonomial_def, castExp_def, monomialRpow_intCast, zpowMonomial_def,
    Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ (Complex.ofReal_zpow (x i) (a i)).symm

private lemma complexViroCritSystem_ofReal_eq_zero_iff {n : ℕ} [DecidableEq (Fin n → ℤ)]
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℤ)} (c : ↑(Apos ∪ Aneg) → ℝ)
    (h : ↑(Apos ∪ Aneg) → ℤ) {t : ℝ} (_ht : 0 < t) {x : Fin n → ℝ}
    (_hx : x ∈ Signomial.posOrthant n) :
    complexViroCritSystem Apos Aneg h (realToComplexCoeff c) (t : ℂ) (fun i ↦ (x i : ℂ)) = 0 ↔
      critSystem (castSupport Apos) (castSupport Aneg)
        (viroCoeff (castSignedFun Apos Aneg c)
          (castSignedFun Apos Aneg (fun a ↦ (h a : ℝ))) t) x = 0 := by
  let eIdx := castUnionSupportEquiv Apos Aneg
  have hsum_eq (k : Fin (n + 1)) :
      complexViroCritSystem Apos Aneg h (realToComplexCoeff c) (t : ℂ) (fun i ↦ (x i : ℂ)) k =
        ((critSystem (castSupport Apos) (castSupport Aneg)
          (viroCoeff (castSignedFun Apos Aneg c)
            (castSignedFun Apos Aneg (fun a ↦ (h a : ℝ))) t) x k : ℝ) : ℂ) := by
    dsimp only [complexViroCritSystem]
    rw [critSystem_eq_critMatrix_mulVec, Matrix.mulVec, dotProduct, Complex.ofReal_sum]
    refine Fintype.sum_equiv eIdx _ _ fun a ↦ ?_
    have he : (eIdx a).1 = castExp a.1 := coe_castUnionSupportEquiv Apos Aneg a
    have hcast : (Fin.cases (1 : ℂ) (fun i ↦ (a.1 i : ℂ)) k) =
        ((Fin.cases (1 : ℝ) (fun i ↦ ((eIdx a).1 i : ℝ)) k : ℝ) : ℂ) := by
      refine Fin.cases (by simp) (fun i ↦ ?_) k
      simp [he, castExp_apply]
    have he_sub : eIdx a = ⟨castExp a.1, he ▸ (eIdx a).2⟩ := Subtype.ext he
    have hpow : (t : ℂ) ^ h a =
        ((t ^ castSignedFun Apos Aneg (fun a ↦ (h a : ℝ)) (eIdx a) : ℝ) : ℂ) := by
      rw [he_sub, castSignedFun_castExp, Real.rpow_intCast]
      exact (Complex.ofReal_zpow t (h a)).symm
    have hc : realToComplexCoeff c a = ((castSignedFun Apos Aneg c (eIdx a) : ℝ) : ℂ) := by
      rw [realToComplexCoeff_apply, he_sub, castSignedFun_castExp]
    have hv : viroCoeff (castSignedFun Apos Aneg c)
          (castSignedFun Apos Aneg (fun a ↦ (h a : ℝ))) t (eIdx a) =
        castSignedFun Apos Aneg c (eIdx a) *
          t ^ castSignedFun Apos Aneg (fun a ↦ (h a : ℝ)) (eIdx a) :=
      viroCoeff_apply _ _ _ _
    simp only [hv, complexMonomial_ofReal', he]
    rw [hcast, hc, hpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_mul]
    congr 1; simp only [critMatrix_def, Matrix.of_apply]; ring
  constructor
  · intro h0; ext k
    have := congrFun h0 k; rw [hsum_eq k, Pi.zero_apply, Complex.ofReal_eq_zero] at this
    exact this
  · intro h0; ext k
    rw [hsum_eq k, congrFun h0 k, Pi.zero_apply, Complex.ofReal_zero, Pi.zero_apply]

private lemma exists_real_viroCritSol {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆ interior (supportHull (castSupport Apos)))
    {cR : ↑(Apos ∪ Aneg) → ℝ} (hcR : cR ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℤ}
    (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} (fun a ↦ (h a : ℝ))) :
    ∃ (t : ℝ) (x : Fin n → ℝ), 0 < t ∧ x ∈ Signomial.posOrthant n ∧
      complexViroCritSystem Apos Aneg h (realToComplexCoeff cR) (t : ℂ) (fun i ↦ (x i : ℂ)) =
        0 := by
  obtain ⟨⟨t, ht_mem, ht_pos, _⟩, _⟩ := cor_copositivity_interior hdisj hneg
    (hint.trans interior_subset_intrinsicInterior) hcR hh
  rw [mem_laurentInteriorCritParamSet_iff_posSingSet, laurentToSignomial_viroLaurent,
    viroSignomial_def] at ht_mem
  obtain ⟨_, x, hx_sing⟩ := ht_mem
  have hx_orth : x ∈ Signomial.posOrthant n := (mem_posSingSet_iff.mp hx_sing).1
  refine ⟨t, x, ht_pos, hx_orth, (complexViroCritSystem_ofReal_eq_zero_iff cR h ht_pos hx_orth).mpr
    ((critSystem_eq_zero_iff hx_orth).mpr hx_sing)⟩

private lemma exists_affineBasis_castSupport {n : ℕ} {A : Finset (Fin n → ℤ)}
    (hfull : IsFullDim (castSupport A)) (hAne : A.Nonempty) :
    ∃ b : Fin (n + 1) → ↑A, Function.Injective b ∧
      IsUnit (Matrix.of (m := Fin (n + 1)) (n := Fin (n + 1)) (α := ℝ)
        fun k j ↦ Fin.cases (1 : ℝ) (fun i ↦ ((b j).1 i : ℝ)) k).det := by
  classical
  have hcast_ne : ((castSupport A : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)).Nonempty := by
    obtain ⟨a₀, ha₀⟩ := hAne; exact ⟨castExp a₀, mem_castSupport_castExp_iff.mpr ha₀⟩
  obtain ⟨t, ht_sub, _, ht_indep, ht_ncard⟩ :=
    exists_affineIndependent_of_finiteDimensional ℝ (Fin n → ℝ)
      ((castSupport A : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))
  have ht_fin : t.Finite := (Finset.finite_toSet (castSupport A)).subset ht_sub
  let : Fintype t := ht_fin.fintype
  have hspan_ne : affineSpan ℝ ((castSupport A : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) ≠ ⊥ := by
    rw [ne_eq, affineSpan_eq_bot]; exact hcast_ne.ne_empty
  have hfinDim : (affineSpan ℝ ((castSupport A : Finset (Fin n → ℝ)) : Set (Fin n → ℝ))).finDim =
      (n : WithBot ℕ) := by
    rw [AffineSubspace.finDim_eq_finrank hspan_ne,
      ← Convex.affineDim_eq_finrank_direction_affineSpan, ← supportDim_eq_affineDim_coe,
      isFullDim_iff.mp hfull]
  have hcard_t : Fintype.card t = n + 1 := by
    rw [hfinDim, Set.ncard_eq_toFinset_card t ht_fin, Set.Finite.card_toFinset] at ht_ncard
    exact ht_ncard
  let eFin : Fin (n + 1) ≃ t := (Fintype.equivFinOfCardEq hcard_t).symm
  let b : Fin (n + 1) → ↑A := fun j ↦
    ⟨(mem_castSupport_iff.mp (ht_sub (eFin j).2)).choose,
      (mem_castSupport_iff.mp (ht_sub (eFin j).2)).choose_spec.1⟩
  have hb_cast (j : Fin (n + 1)) : castExp (b j).1 = (eFin j).1 :=
    (mem_castSupport_iff.mp (ht_sub (eFin j).2)).choose_spec.2
  have hb_inj : Function.Injective b := fun j₁ j₂ h ↦
    eFin.injective (Subtype.ext (by rw [← hb_cast j₁, ← hb_cast j₂, h]))
  have hb_aff : AffineIndependent ℝ (fun j : Fin (n + 1) ↦ castExp (b j).1) := by
    have heq : (fun j : Fin (n + 1) ↦ castExp (b j).1) = (Subtype.val ∘ ⇑eFin.toEmbedding) :=
      funext hb_cast
    rw [heq]; exact ht_indep.comp_embedding eFin.toEmbedding
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun k j ↦ Fin.cases (1 : ℝ) (fun i ↦ ((b j).1 i : ℝ)) k
  refine ⟨b, hb_inj, (Matrix.isUnit_iff_isUnit_det M).mp ?_⟩
  rw [← Matrix.mulVec_injective_iff_isUnit, Matrix.mulVec_injective_iff,
    Fintype.linearIndependent_iff]
  intro g hg
  have hsum0 : ∑ j : Fin (n + 1), g j = 0 := by
    simpa [M, Matrix.col, Finset.sum_apply, Function.swap] using congrFun hg 0
  have hlin := Fintype.linearIndependent_iff.mp
    ((affineIndependent_iff_linearIndependent_vsub ℝ (fun j ↦ castExp (b j).1) 0).mp hb_aff)
  have hsum_v : ∑ j : {x : Fin (n + 1) // x ≠ 0},
      g j.1 • (castExp (b j.1).1 -ᵥ castExp (b 0).1) = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply,
      Pi.zero_apply, castExp_apply]
    have hi : ∑ j : Fin (n + 1), g j * ((b j).1 i : ℝ) = 0 := by
      simpa [M, Matrix.col, Finset.sum_apply, Function.swap] using congrFun hg i.succ
    have hsplit : ∑ j : {x : Fin (n + 1) // x ≠ 0}, g j.1 * (((b j.1).1 i : ℝ) - (b 0).1 i) =
        ∑ j : Fin (n + 1), g j * (((b j).1 i : ℝ) - (b 0).1 i) := by
      have h1 : (∑ j : {x : Fin (n + 1) // x ≠ 0}, g j.1 * (((b j.1).1 i : ℝ) - (b 0).1 i)) =
          ∑ x ∈ Finset.univ.erase (0 : Fin (n + 1)), g x * (((b x).1 i : ℝ) - (b 0).1 i) :=
        (Finset.sum_subtype (Finset.univ.erase (0 : Fin (n + 1))) (p := fun x ↦ x ≠ 0)
          (fun x ↦ by simp) (fun x ↦ g x * (((b x).1 i : ℝ) - (b 0).1 i))).symm
      rw [h1, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin (n + 1)))]; simp
    rw [hsplit]
    have hsub : ∑ j : Fin (n + 1), g j * (((b j).1 i : ℝ) - ((b 0).1 i : ℝ)) =
        (∑ j : Fin (n + 1), g j * ((b j).1 i : ℝ)) -
          (∑ j : Fin (n + 1), g j) * ((b 0).1 i : ℝ) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsub, hi, hsum0, zero_mul, sub_zero]
  have hne0 : ∀ j : Fin (n + 1), j ≠ 0 → g j = 0 := fun j hj ↦ hlin (fun x ↦ g x.1) hsum_v ⟨j, hj⟩
  intro j
  by_cases hj : j = 0
  · subst hj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (n + 1)))] at hsum0
    have hrest : ∑ x ∈ Finset.univ.erase (0 : Fin (n + 1)), g x = 0 :=
      Finset.sum_eq_zero fun x hx ↦ hne0 x (Finset.ne_of_mem_erase hx)
    linarith
  · exact hne0 j hj

private lemma isAlgebraic_fractionRing_mvPolynomial {κ : Type*} :
    Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun k : κ ↦
      algebraMap (MvPolynomial κ ℂ) (FractionRing (MvPolynomial κ ℂ)) (MvPolynomial.X k)))
      (FractionRing (MvPolynomial κ ℂ)) := by
  let S := MvPolynomial κ ℂ
  let L := FractionRing S
  let S₀ : Subalgebra ℂ L :=
    Algebra.adjoin ℂ (Set.range fun k : κ ↦ algebraMap S L (MvPolynomial.X k))
  have hmem (s : S) : algebraMap S L s ∈ S₀ := by
    induction s using MvPolynomial.induction_on with
    | C r => exact S₀.algebraMap_mem r
    | add p q hp hq => rw [map_add]; exact S₀.add_mem hp hq
    | mul_X p k hp =>
      rw [map_mul]; exact S₀.mul_mem hp (Algebra.subset_adjoin ⟨k, rfl⟩)
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨a, b, hb, hy⟩ := IsFractionRing.div_surjective (A := S) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbL : algebraMap S L b ≠ 0 :=
    (map_ne_zero_iff (algebraMap S L) (IsFractionRing.injective S L)).mpr hb0
  let p : Polynomial S₀ :=
    Polynomial.C ⟨algebraMap S L b, hmem b⟩ * Polynomial.X -
      Polynomial.C ⟨algebraMap S L a, hmem a⟩
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have hc1 := congrArg (fun q : Polynomial S₀ ↦ q.coeff 1) h0
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_succ, sub_zero, Polynomial.coeff_zero, Subtype.ext_iff,
      ZeroMemClass.coe_zero] at hc1
    exact hbL hc1
  refine ⟨p, hp0, ?_⟩
  have hdiv : algebraMap S L a = algebraMap S L b * y := by
    rw [← hy, mul_div_cancel₀ _ hbL]
  rw [Polynomial.aeval_def, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_C, Polynomial.eval₂_X]
  change algebraMap S L b * y - algebraMap S L a = 0
  rw [hdiv, sub_self]

private noncomputable def gfZprod (I₁ : Type*) (n M_exp : ℕ) : MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ :=
  ∏ j : Fin (n + 1), MvPolynomial.X (Sum.inr j) ^ (2 * M_exp)

private lemma gfZprod_ne_zero {I₁ : Type*} (n M_exp : ℕ) : gfZprod I₁ n M_exp ≠ 0 := fun h0 ↦ by
  have hev := congrArg (MvPolynomial.eval (fun _ : I₁ ⊕ Fin (n + 1) ↦ (1 : ℂ))) h0
  simp only [gfZprod, map_prod, map_pow, MvPolynomial.eval_X, one_pow, Finset.prod_const_one,
    map_zero, one_ne_zero] at hev

private lemma gfZprod_aeval {I₁ : Type*} (n M_exp : ℕ) (w : I₁ → ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.aeval (Sum.elim w z) (gfZprod I₁ n M_exp) =
      ∏ j : Fin (n + 1), z j ^ (2 * M_exp) := by
  simp [gfZprod, map_prod]

private noncomputable def gfClearPoly {A I₁ : Type*}
    (n M_exp : ℕ) (numPoly : A → MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ) (Q : MvPolynomial A ℂ) :
    MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ :=
  ∑ m ∈ Q.support, MvPolynomial.C (Q.coeff m) *
    (∏ a ∈ m.support, (numPoly a) ^ (m a)) *
    gfZprod I₁ n M_exp ^ (Q.totalDegree - m.sum fun _ k ↦ k)

private lemma gfClearPoly_aeval {A I₁ : Type*} (n M_exp : ℕ)
    (numPoly : A → MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ) (param : (I₁ → ℂ) → (Fin (n + 1) → ℂ) → A → ℂ)
    (hnum : ∀ (w : I₁ → ℂ) {z : Fin (n + 1) → ℂ}, (∀ j, z j ≠ 0) → ∀ a,
      MvPolynomial.aeval (Sum.elim w z) (numPoly a) = param w z a * ∏ j, z j ^ (2 * M_exp))
    (Q : MvPolynomial A ℂ) (w : I₁ → ℂ) {z : Fin (n + 1) → ℂ} (hz : ∀ j, z j ≠ 0) :
    MvPolynomial.aeval (Sum.elim w z) (gfClearPoly n M_exp numPoly Q) =
      MvPolynomial.aeval (param w z) Q * (∏ j, z j ^ (2 * M_exp)) ^ Q.totalDegree := by
  conv_rhs => lhs; rw [Q.as_sum]
  rw [map_sum, Finset.sum_mul]
  simp only [gfClearPoly, map_sum, map_mul, map_prod, map_pow, MvPolynomial.aeval_C,
    gfZprod_aeval]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have hprod_eq :
      (∏ a ∈ m.support, (MvPolynomial.aeval (Sum.elim w z) (numPoly a)) ^ (m a)) =
        (∏ a ∈ m.support, (param w z a) ^ (m a)) *
          (∏ j : Fin (n + 1), z j ^ (2 * M_exp)) ^ (m.sum fun _ k ↦ k) := by
    simp_rw [hnum w hz, mul_pow, Finset.prod_mul_distrib]
    congr 1; rw [Finset.prod_pow_eq_pow_sum]; rfl
  rw [hprod_eq, mul_assoc, mul_assoc, ← pow_add,
    Nat.add_sub_of_le (MvPolynomial.le_totalDegree hm)]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

private lemma gfPhi_clear {A I₁ : Type*} (n M_exp : ℕ)
    (numPoly : A → MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ) (Q : MvPolynomial A ℂ) :
    let B := MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ
    let L := FractionRing B
    let Φ : MvPolynomial A ℂ →ₐ[ℂ] L :=
      MvPolynomial.aeval fun a ↦ algebraMap B L (numPoly a) / algebraMap B L (gfZprod I₁ n M_exp)
    Φ Q * algebraMap B L (gfZprod I₁ n M_exp ^ Q.totalDegree) =
      algebraMap B L (gfClearPoly n M_exp numPoly Q) := by
  intro B L Φ
  have hZprod_L_ne : algebraMap B L (gfZprod I₁ n M_exp) ≠ 0 :=
    (map_ne_zero_iff (algebraMap B L) (IsFractionRing.injective B L)).mpr (gfZprod_ne_zero n M_exp)
  conv_lhs => lhs; rw [Q.as_sum]
  rw [map_sum, Finset.sum_mul]
  simp only [gfClearPoly, map_sum, map_mul, map_prod, map_pow]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have hdeg := MvPolynomial.le_totalDegree hm
  have hprod_L :
      (∏ a ∈ m.support,
        (algebraMap B L (numPoly a) / algebraMap B L (gfZprod I₁ n M_exp)) ^ (m a)) =
        (∏ a ∈ m.support, (algebraMap B L (numPoly a)) ^ (m a)) /
          (algebraMap B L (gfZprod I₁ n M_exp)) ^ (m.sum fun _ k ↦ k) := by
    simp_rw [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]; rfl
  have hpow_split : algebraMap B L (gfZprod I₁ n M_exp) ^ Q.totalDegree =
      algebraMap B L (gfZprod I₁ n M_exp) ^ (m.sum fun _ k ↦ k) *
        algebraMap B L (gfZprod I₁ n M_exp) ^ (Q.totalDegree - m.sum fun _ k ↦ k) := by
    rw [← pow_add, Nat.add_sub_of_le hdeg]
  have hc_alg : (algebraMap ℂ L) (Q.coeff m) = algebraMap B L (MvPolynomial.C (Q.coeff m)) := by
    rw [IsScalarTower.algebraMap_apply ℂ B L, MvPolynomial.algebraMap_eq]
  have hcancel : ((∏ a ∈ m.support, algebraMap B L (numPoly a) ^ m a) /
        algebraMap B L (gfZprod I₁ n M_exp) ^ m.sum fun _ k ↦ k) *
      (algebraMap B L (gfZprod I₁ n M_exp) ^ (m.sum fun _ k ↦ k) *
        algebraMap B L (gfZprod I₁ n M_exp) ^ (Q.totalDegree - m.sum fun _ k ↦ k)) =
      (∏ a ∈ m.support, algebraMap B L (numPoly a) ^ m a) *
        algebraMap B L (gfZprod I₁ n M_exp) ^ (Q.totalDegree - m.sum fun _ k ↦ k) := by
    rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hZprod_L_ne)]
  rw [hprod_L, hc_alg, mul_assoc, hpow_split, hcancel, ← map_pow]
  ring

private lemma gfPoly_root_of_param {A I₁ : Type*} (n M_exp : ℕ)
    (numPoly : A → MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ) (param : (I₁ → ℂ) → (Fin (n + 1) → ℂ) → A → ℂ)
    (hnum : ∀ (w : I₁ → ℂ) {z : Fin (n + 1) → ℂ}, (∀ j, z j ≠ 0) → ∀ a,
      MvPolynomial.aeval (Sum.elim w z) (numPoly a) = param w z a * ∏ j, z j ^ (2 * M_exp))
    (j : Fin (n + 1)) (Rj : Polynomial (MvPolynomial A ℂ))
    (hRj0 : (Rj.eval₂ ((MvPolynomial.aeval fun a ↦
      algebraMap (MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ)
        (FractionRing (MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ)) (numPoly a) /
      algebraMap (MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ)
        (FractionRing (MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ)) (gfZprod I₁ n M_exp)).toRingHom)
      (algebraMap (MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ)
        (FractionRing (MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ)) (MvPolynomial.X (Sum.inr j)))) = 0)
    (c : A → ℂ) (w : I₁ → ℂ) {z : Fin (n + 1) → ℂ} (hz : ∀ k, z k ≠ 0) (hc_eq : param w z = c) :
    (Rj.map (MvPolynomial.eval c)).eval (z j) = 0 := by
  classical
  let B := MvPolynomial (I₁ ⊕ Fin (n + 1)) ℂ
  let L := FractionRing B
  let Φ : MvPolynomial A ℂ →ₐ[ℂ] L :=
    MvPolynomial.aeval fun a ↦ algebraMap B L (numPoly a) / algebraMap B L (gfZprod I₁ n M_exp)
  have hRj0' : Rj.eval₂ Φ.toRingHom (algebraMap B L (MvPolynomial.X (Sum.inr j))) = 0 := hRj0
  let Dj : ℕ := Rj.support.sup fun d ↦ (Rj.coeff d).totalDegree
  let Tj : B := ∑ d ∈ Rj.support,
    gfClearPoly n M_exp numPoly (Rj.coeff d) *
      gfZprod I₁ n M_exp ^ (Dj - (Rj.coeff d).totalDegree) *
      (MvPolynomial.X (Sum.inr j)) ^ d
  have hTj_L : algebraMap B L Tj = 0 := by
    have hmul_eq : algebraMap B L Tj = algebraMap B L (gfZprod I₁ n M_exp) ^ Dj *
        Rj.eval₂ Φ.toRingHom (algebraMap B L (MvPolynomial.X (Sum.inr j))) := by
      rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.mul_sum]
      simp only [Tj, map_sum, map_mul, map_pow]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdeg_le : (Rj.coeff d).totalDegree ≤ Dj :=
        Finset.le_sup (f := fun d ↦ (Rj.coeff d).totalDegree) hd
      have hclr : Φ (Rj.coeff d) * algebraMap B L (gfZprod I₁ n M_exp ^ (Rj.coeff d).totalDegree) =
          algebraMap B L (gfClearPoly n M_exp numPoly (Rj.coeff d)) :=
        gfPhi_clear n M_exp numPoly (Rj.coeff d)
      rw [← hclr]
      have hZpow : algebraMap B L (gfZprod I₁ n M_exp) ^ Dj =
          algebraMap B L (gfZprod I₁ n M_exp ^ (Rj.coeff d).totalDegree) *
            algebraMap B L (gfZprod I₁ n M_exp) ^ (Dj - (Rj.coeff d).totalDegree) := by
        rw [map_pow, ← pow_add, Nat.add_sub_of_le hdeg_le]
      rw [hZpow]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      ring
    rw [hmul_eq, hRj0', mul_zero]
  have hTj_B : Tj = 0 := (IsFractionRing.injective B L) (hTj_L.trans (map_zero _).symm)
  have hev := congrArg (MvPolynomial.aeval (Sum.elim w z)) hTj_B
  have hZ_nz : MvPolynomial.aeval (Sum.elim w z) (gfZprod I₁ n M_exp) ≠ 0 := by
    rw [gfZprod_aeval]; exact Finset.prod_ne_zero_iff.mpr fun k _ ↦ pow_ne_zero _ (hz k)
  have haeval_c (q : MvPolynomial A ℂ) : MvPolynomial.aeval c q = MvPolynomial.eval c q := by
    induction q using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p a hp => simp [map_mul, hp]
  have hsum_eval : MvPolynomial.aeval (Sum.elim w z) Tj =
      (Rj.map (MvPolynomial.eval c)).eval (z j) *
        (MvPolynomial.aeval (Sum.elim w z) (gfZprod I₁ n M_exp)) ^ Dj := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul]
    simp only [Tj, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, Sum.elim_inr]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [gfClearPoly_aeval n M_exp numPoly param hnum (Rj.coeff d) w hz, hc_eq, haeval_c,
      ← gfZprod_aeval n M_exp w z]
    have hdeg_le : (Rj.coeff d).totalDegree ≤ Dj :=
      Finset.le_sup (f := fun d ↦ (Rj.coeff d).totalDegree) hd
    have hpow : (MvPolynomial.aeval (Sum.elim w z) (gfZprod I₁ n M_exp)) ^ Dj =
        (MvPolynomial.aeval (Sum.elim w z) (gfZprod I₁ n M_exp)) ^ (Rj.coeff d).totalDegree *
          (MvPolynomial.aeval (Sum.elim w z) (gfZprod I₁ n M_exp)) ^
            (Dj - (Rj.coeff d).totalDegree) := by
      rw [← pow_add, Nat.add_sub_of_le hdeg_le]
    rw [hpow]; ring
  rw [map_zero, hsum_eval] at hev
  exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero Dj hZ_nz)

/-- **Proposition 4.3 (generic finiteness of Viro critical solutions)**
(`main.tex:2019-2029`): under full dimensionality,
$\varnothing \neq \mathcal{A}_- \subseteq \mathrm{int}(\mathrm{conv}(\mathcal{A}_+))$, and an
integer lifting height $h \colon \mathcal{A} \to \mathbb{Z}$ on $\mathcal{A}_-$, there is a nonzero
polynomial $P \in \mathbb{R}[\mathcal{A}]$ whose nonvanishing locus
$U \subseteq \mathbb{R}^{\mathcal{A}}_{>0}$ is open and dense and such that for every $c \in U$,
$F(c \star t^h, x) = 0$ has finitely many solutions $(t, x) \in \mathbb{C}^\times \times
(\mathbb{C}^\times)^n$, proved under standard Lean axioms. -/
theorem exists_zariskiOpen_dense_posCoeffOrthant_finite_complexViroCritSolutions {n : ℕ}
    [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg)
    (hfull : IsFullDim (castSupport (Apos ∪ Aneg))) (hneg : Aneg.Nonempty)
    (hint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆ interior (supportHull (castSupport Apos)))
    {h : ↑(Apos ∪ Aneg) → ℤ}
    (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} (fun a ↦ (h a : ℝ))) :
    ∃ P : MvPolynomial ↑(Apos ∪ Aneg) ℝ, P ≠ 0 ∧
      let U : Set (↑(Apos ∪ Aneg) → ℝ) :=
        {c ∈ posCoeffOrthant ↑(Apos ∪ Aneg) | MvPolynomial.eval c P ≠ 0}
      IsOpen U ∧ U ⊆ posCoeffOrthant ↑(Apos ∪ Aneg) ∧ posCoeffOrthant ↑(Apos ∪ Aneg) ⊆ closure U ∧
      ∀ c ∈ U, {tx : ℂ × (Fin n → ℂ) |
        tx.1 ≠ 0 ∧ tx.2 ∈ complexTorus n ∧
          complexViroCritSystem Apos Aneg h (realToComplexCoeff c) tx.1 tx.2 = 0}.Finite := by
  classical
  let A : Finset (Fin n → ℤ) := Apos ∪ Aneg
  have hAne : A.Nonempty := by obtain ⟨b, hb⟩ := hneg; exact ⟨b, Finset.mem_union_right _ hb⟩
  obtain ⟨b, hb_inj, hM_unit⟩ := exists_affineBasis_castSupport hfull hAne
  let σA : ↑A → ℝ := fun a ↦
    signVec (castSupport Apos) (castSupport Aneg) (castUnionSupportEquiv Apos Aneg a)
  have hσ_mul (a : ↑A) : σA a * σA a = 1 := signVec_mul_self _ _ _
  let M_R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun k j ↦ Fin.cases (1 : ℝ) (fun i ↦ ((b j).1 i : ℝ)) k
  let M_C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := M_R.map (algebraMap ℝ ℂ)
  have hM_C_unit : IsUnit M_C.det := by
    have hdet : M_C.det = (M_R.det : ℂ) := by
      simpa [M_C] using (RingHom.map_det (algebraMap ℝ ℂ) M_R).symm
    rw [hdet, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.mpr (isUnit_iff_ne_zero.mp hM_unit)
  let I₀ : Finset ↑A := Finset.univ.image b
  let I₁ : Finset ↑A := Finset.univ \ I₀
  let bInv : ∀ a : ↑A, a ∈ I₀ → Fin (n + 1) := fun a ha ↦ (Finset.mem_image.mp ha).choose
  have hbInv_spec {a : ↑A} (ha : a ∈ I₀) : b (bInv a ha) = a :=
    (Finset.mem_image.mp ha).choose_spec.2
  let colR (d : ↑A) : Fin (n + 1) → ℝ := fun k ↦ Fin.cases (1 : ℝ) (fun i ↦ (d.1 i : ℝ)) k
  let colC (d : ↑A) : Fin (n + 1) → ℂ := fun k ↦ Fin.cases (1 : ℂ) (fun i ↦ (d.1 i : ℂ)) k
  let K_R (j : Fin (n + 1)) (d : ↑I₁) : ℝ := -((M_R⁻¹ *ᵥ colR d.1) j)
  have hM_mul_colR (d : ↑I₁) : M_R *ᵥ (fun j ↦ (M_R⁻¹ *ᵥ colR d.1) j) = colR d.1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M_R hM_unit, Matrix.one_mulVec]
  let zMon (a : ↑A) (z : Fin (n + 1) → ℂ) : ℂ :=
    ∏ j : Fin (n + 1), z j ^ (liftedExpMatrix Apos Aneg h j a)
  have hzMon_eq (a : ↑A) (t : ℂ) (x : Fin n → ℂ) :
      zMon a (Fin.cons t x) = t ^ (h a) * complexMonomial a.1 x := by
    dsimp only [zMon]; rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [liftedExpMatrix, Matrix.of_apply, Fin.cases_zero, Fin.cons_succ, Fin.cases_succ,
      complexMonomial_def]
  have hzMon_ne_zero (a : ↑A) {z : Fin (n + 1) → ℂ} (hz : ∀ j, z j ≠ 0) : zMon a z ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ zpow_ne_zero _ (hz j)
  let paramC (w : ↑I₁ → ℂ) (z : Fin (n + 1) → ℂ) (a : ↑A) : ℂ :=
    if ha : a ∈ I₀ then
      ∑ d : ↑I₁, (σA a * σA d.1 * K_R (bInv a ha) d : ℂ) * w d *
        ∏ j : Fin (n + 1), z j ^ (liftedExpMatrix Apos Aneg h j d.1 -
          liftedExpMatrix Apos Aneg h j a)
    else w ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩
  have hparamC_of_sol {c : ↑A → ℂ} {z : Fin (n + 1) → ℂ} (hz : ∀ j, z j ≠ 0)
      (hsol : complexViroCritSystem Apos Aneg h c (z 0) (Fin.tail z) = 0) :
      c = paramC (fun d : ↑I₁ ↦ c d.1) z := by
    have hz_cons : Fin.cons (z 0) (Fin.tail z) = z := by
      ext j; refine Fin.cases rfl (fun _ ↦ rfl) j
    let u : ↑A → ℂ := fun a ↦ (σA a : ℂ) * c a
    have hsys : ∀ k : Fin (n + 1), ∑ a : ↑A, colC a k * (u a * zMon a z) = 0 := fun k ↦ by
      have hk := congrFun hsol k
      rw [complexViroCritSystem_def, Pi.zero_apply] at hk
      rw [← hk]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hzM : zMon a z = z 0 ^ (h a) * complexMonomial a.1 (Fin.tail z) := by
        simpa [hz_cons] using hzMon_eq a (z 0) (Fin.tail z)
      rw [hzM]; dsimp [colC, u, σA]; ring
    have hsplit_eq : M_C *ᵥ (fun j ↦ u (b j) * zMon (b j) z) =
        -(∑ d : ↑I₁, (u d.1 * zMon d.1 z) • colC d.1) := by
      ext k; have hk := hsys k
      rw [← Finset.sum_sdiff (Finset.subset_univ I₀), add_comm] at hk
      have hI₀_sum : ∑ a ∈ I₀, colC a k * (u a * zMon a z) =
          (M_C *ᵥ fun j ↦ u (b j) * zMon (b j) z) k := by
        rw [Finset.sum_image (fun x _ y _ heq ↦ hb_inj heq), Matrix.mulVec, dotProduct]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hMC : M_C k j = colC (b j) k := by
          dsimp [M_C, M_R, colC]; refine Fin.cases (by simp) (fun i ↦ by simp) k
        rw [hMC]
      have hI₁_sum : ∑ a ∈ I₁, colC a k * (u a * zMon a z) =
          (∑ d : ↑I₁, (u d.1 * zMon d.1 z) • colC d.1) k := by
        rw [Finset.sum_apply, ← Finset.sum_attach I₁]
        exact Finset.sum_congr rfl fun d _ ↦ by simp [mul_comm]
      have hhk : (∑ a ∈ I₀, colC a k * (u a * zMon a z)) +
          ∑ a ∈ I₁, colC a k * (u a * zMon a z) = 0 := by simpa [I₁] using hk
      rw [hI₀_sum, hI₁_sum] at hhk; simpa using eq_neg_of_add_eq_zero_left hhk
    have hinv_eq := congrArg (M_C⁻¹ *ᵥ ·) hsplit_eq
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_C hM_C_unit, Matrix.one_mulVec,
      Matrix.mulVec_neg, Matrix.mulVec_sum] at hinv_eq
    ext a
    by_cases ha : a ∈ I₀
    · simp only [paramC, ha, ↓reduceDIte]
      let j := bInv a ha
      have hj := congrFun hinv_eq j; rw [hbInv_spec ha] at hj
      have hMC_inv_col (d : ↑I₁) : (M_C⁻¹ *ᵥ colC d.1) j = ((M_R⁻¹ *ᵥ colR d.1) j : ℂ) := by
        have h1 : M_C *ᵥ (fun l ↦ ((M_R⁻¹ *ᵥ colR d.1) l : ℂ)) = colC d.1 := by
          ext k
          have hcast : (M_C *ᵥ fun l ↦ ((M_R⁻¹ *ᵥ colR d.1) l : ℂ)) k =
              (((M_R *ᵥ fun l ↦ (M_R⁻¹ *ᵥ colR d.1) l) k : ℝ) : ℂ) := by
            simp only [Matrix.mulVec, dotProduct, M_C, Matrix.map_apply, Complex.ofReal_sum,
              Complex.ofReal_mul]; rfl
          rw [hcast, congrFun (hM_mul_colR d) k]
          refine Fin.cases (by simp [colR, colC]) (fun i ↦ by simp [colR, colC]) k
        have h2 := congrArg (M_C⁻¹ *ᵥ ·) h1
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M_C hM_C_unit, Matrix.one_mulVec] at h2
        exact (congrFun h2 j).symm
      have hstep : u a * zMon a z =
          (∑ d : ↑I₁, (K_R j d : ℂ) * u d.1 *
            ∏ k : Fin (n + 1), z k ^ (liftedExpMatrix Apos Aneg h k d.1 -
              liftedExpMatrix Apos Aneg h k a)) * zMon a z := by
        rw [hj, Pi.neg_apply, Finset.sum_apply, ← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hMC_inv_col d]
        have hmon_mul :
            (∏ k : Fin (n + 1), z k ^ (liftedExpMatrix Apos Aneg h k d.1 -
              liftedExpMatrix Apos Aneg h k a)) * zMon a z = zMon d.1 z := by
          simp only [zMon, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [← zpow_add₀ (hz k), sub_add_cancel]
        rw [mul_assoc ((K_R j d : ℂ) * u d.1), hmon_mul]; dsimp [K_R]; simp; ring
      have hu_a : u a = ∑ d : ↑I₁, (K_R j d : ℂ) * u d.1 *
          ∏ k : Fin (n + 1), z k ^ (liftedExpMatrix Apos Aneg h k d.1 -
            liftedExpMatrix Apos Aneg h k a) := mul_right_cancel₀ (hzMon_ne_zero a hz) hstep
      have hca : c a = (σA a : ℂ) * u a := by
        dsimp [u]; rw [← mul_assoc, ← Complex.ofReal_mul, hσ_mul a, Complex.ofReal_one, one_mul]
      rw [hca, hu_a, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp [u, j]; ring
    · simp only [paramC, ha, ↓reduceDIte]
  let M_exp : ℕ := 1 + (Finset.univ : Finset (Fin (n + 1) × ↑A)).sup
    (fun ja ↦ (liftedExpMatrix Apos Aneg h ja.1 ja.2).natAbs)
  have hM_bound (k : Fin (n + 1)) (d a : ↑A) : 0 ≤
      (liftedExpMatrix Apos Aneg h k d - liftedExpMatrix Apos Aneg h k a) + (2 * M_exp : ℕ) := by
    have hle (y : ↑A) : (liftedExpMatrix Apos Aneg h k y).natAbs ≤ M_exp :=
      Nat.le_trans (Finset.le_sup (f := fun ja : Fin (n + 1) × ↑A ↦
        (liftedExpMatrix Apos Aneg h ja.1 ja.2).natAbs) (Finset.mem_univ (k, y)))
        (Nat.le_add_left _ 1)
    have hd := hle d; have ha := hle a
    have h1 := neg_abs_le (liftedExpMatrix Apos Aneg h k d)
    have h2 := le_abs_self (liftedExpMatrix Apos Aneg h k a)
    omega
  let shiftPow (k : Fin (n + 1)) (d a : ↑A) : ℕ :=
    ((liftedExpMatrix Apos Aneg h k d - liftedExpMatrix Apos Aneg h k a) + (2 * M_exp : ℕ)).toNat
  let B := MvPolynomial (↑I₁ ⊕ Fin (n + 1)) ℂ
  let L := FractionRing B
  let numPoly (a : ↑A) : B :=
    if ha : a ∈ I₀ then
      ∑ d : ↑I₁, MvPolynomial.C ((σA a * σA d.1 * K_R (bInv a ha) d : ℝ) : ℂ) *
        MvPolynomial.X (Sum.inl d) *
        ∏ j : Fin (n + 1), MvPolynomial.X (Sum.inr j) ^ (shiftPow j d.1 a)
    else
      MvPolynomial.X (Sum.inl ⟨a, Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩⟩) *
        gfZprod ↑I₁ n M_exp
  have hnumPoly_eval (w : ↑I₁ → ℂ) {z : Fin (n + 1) → ℂ} (hz : ∀ j, z j ≠ 0) (a : ↑A) :
      MvPolynomial.aeval (Sum.elim w z) (numPoly a) =
        paramC w z a * (∏ j : Fin (n + 1), z j ^ (2 * M_exp)) := by
    by_cases ha : a ∈ I₀
    · simp only [numPoly, paramC, ha, ↓reduceDIte, map_sum, map_mul, map_prod, map_pow,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, Finset.sum_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hprod : (∏ j : Fin (n + 1), z j ^ shiftPow j d.1 a) =
          (∏ j : Fin (n + 1), z j ^ (liftedExpMatrix Apos Aneg h j d.1 -
            liftedExpMatrix Apos Aneg h j a)) * ∏ j : Fin (n + 1), z j ^ (2 * M_exp) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [← zpow_natCast, show ((shiftPow j d.1 a : ℕ) : ℤ) =
          (liftedExpMatrix Apos Aneg h j d.1 - liftedExpMatrix Apos Aneg h j a) +
            (2 * M_exp : ℕ) from Int.toNat_of_nonneg (hM_bound j d.1 a),
          zpow_add₀ (hz j), zpow_natCast]
      rw [hprod]; push_cast; ring
    · simp only [numPoly, paramC, ha, ↓reduceDIte, map_mul, MvPolynomial.aeval_X,
        Sum.elim_inl, gfZprod_aeval]
  let Φ : MvPolynomial ↑A ℂ →ₐ[ℂ] L :=
    MvPolynomial.aeval fun a : ↑A ↦
      algebraMap B L (numPoly a) / algebraMap B L (gfZprod ↑I₁ n M_exp)
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]; intro Q hQ
    have hclear0 : algebraMap B L (gfClearPoly n M_exp numPoly Q) = 0 := by
      rw [← gfPhi_clear n M_exp numPoly Q, hQ, zero_mul]
    have hclearB : gfClearPoly n M_exp numPoly Q = 0 :=
      (IsFractionRing.injective B L) (hclear0.trans (map_zero _).symm)
    let Spos_C : ↑A → Set ℂ := fun _ ↦ ((↑) : ℝ → ℂ) '' Set.Ioi 0
    have hSpos_inf (a : ↑A) : (Spos_C a).Infinite :=
      (Set.Ioo_infinite zero_lt_one |>.mono Set.Ioo_subset_Ioi_self).image
        Complex.ofReal_injective.injOn
    have hQ_van : Q ∈ MvPolynomial.vanishingIdeal ℂ (Set.univ.pi Spos_C) := by
      intro cC hcC
      choose cR hcR_pos hcR_eq using fun a : ↑A ↦ hcC a trivial
      have hcR_orth : cR ∈ posCoeffOrthant ↑A := mem_posCoeffOrthant_iff.mpr hcR_pos
      have hcC_eq : cC = realToComplexCoeff cR :=
        funext fun a ↦ (hcR_eq a).symm.trans (realToComplexCoeff_apply cR a).symm
      obtain ⟨t, x, ht_pos, hx_orth, hcritC⟩ :=
        exists_real_viroCritSol hdisj hneg hint hcR_orth hh
      let z : Fin (n + 1) → ℂ := Fin.cons (t : ℂ) (fun i ↦ (x i : ℂ))
      have hz_nz : ∀ j, z j ≠ 0 := Fin.cases (Complex.ofReal_ne_zero.mpr ht_pos.ne')
        (fun i ↦ Complex.ofReal_ne_zero.mpr (Signomial.mem_posOrthant_iff.mp hx_orth i).ne')
      have hsol_z :
          complexViroCritSystem Apos Aneg h (realToComplexCoeff cR) (z 0) (Fin.tail z) = 0 := by
        simpa [z] using hcritC
      have hparam_eq := (hparamC_of_sol hz_nz hsol_z).symm
      have hev := congrArg (MvPolynomial.aeval (Sum.elim (fun d : ↑I₁ ↦ cC d.1) z)) hclearB
      have hparam_cC : paramC (fun d : ↑I₁ ↦ cC d.1) z = cC := by
        rw [hcC_eq]; exact hparam_eq
      rw [map_zero, gfClearPoly_aeval n M_exp numPoly paramC hnumPoly_eval Q _ hz_nz,
        hparam_cC] at hev
      have hZ_nz : (∏ j : Fin (n + 1), z j ^ (2 * M_exp)) ^ Q.totalDegree ≠ 0 :=
        pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hz_nz j))
      simpa using (mul_eq_zero.mp hev).resolve_right hZ_nz
    exact Ideal.mem_bot.mp (MvPolynomial.vanishingIdeal_pi_eq_bot (k := ℂ) hSpos_inf ▸ hQ_van)
  let xA : ↑A → L := fun a ↦ Φ (MvPolynomial.X a)
  have hΦ_aeval : MvPolynomial.aeval xA = Φ := MvPolynomial.algHom_ext fun a ↦ by simp [xA]
  have hxA_indep : AlgebraicIndependent ℂ xA :=
    algebraicIndependent_iff.mpr fun Q hQ ↦ hΦ_inj (by rwa [← hΦ_aeval, map_zero])
  have hS_alg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range fun k : ↑I₁ ⊕ Fin (n + 1) ↦
      algebraMap B L (MvPolynomial.X k))) L := isAlgebraic_fractionRing_mvPolynomial
  have htrdeg_le : Algebra.trdeg ℂ L ≤ Cardinal.mk ↑A := by
    calc Algebra.trdeg ℂ L
        ≤ Cardinal.mk (Set.range fun k : ↑I₁ ⊕ Fin (n + 1) ↦ algebraMap B L (MvPolynomial.X k)) :=
          Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ _
      _ ≤ Cardinal.mk (↑I₁ ⊕ Fin (n + 1)) := Cardinal.mk_range_le
      _ = (Fintype.card (↑I₁ ⊕ Fin (n + 1)) : Cardinal) := Cardinal.mk_fintype _
      _ = (Fintype.card ↑A : Cardinal) := by
        have hI0_card : I₀.card = n + 1 := by
          rw [Finset.card_image_of_injective _ hb_inj, Finset.card_fin]
        have hI1_card : I₁.card + I₀.card = Fintype.card ↑A := by
          dsimp only [I₁]
          rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
            Finset.sdiff_union_of_subset (Finset.subset_univ I₀), Finset.card_univ]
        have hcard_nat : Fintype.card (↑I₁ ⊕ Fin (n + 1)) = Fintype.card ↑A := by
          simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hI1_card ⊢
          omega
        exact congrArg (Nat.cast : ℕ → Cardinal) hcard_nat
      _ = Cardinal.mk ↑A := (Cardinal.mk_fintype _).symm
  have hxA_tb : IsTranscendenceBasis ℂ xA :=
    hxA_indep.isTranscendenceBasis_of_trdeg_le_of_finite htrdeg_le
  have hxA_alg : Algebra.IsAlgebraic (Algebra.adjoin ℂ (Set.range xA)) L := hxA_tb.isAlgebraic
  let S_A : Subalgebra ℂ L := Algebra.adjoin ℂ (Set.range xA)
  have hΦ_range : Φ.range = S_A := by
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro _ ⟨Q, rfl⟩
      induction Q using MvPolynomial.induction_on with
      | C r =>
        change Φ (MvPolynomial.C r) ∈ S_A
        rw [MvPolynomial.C_eq_algebraMap, AlgHom.commutes]
        exact S_A.algebraMap_mem r
      | add p q hp hq => rw [map_add]; exact S_A.add_mem hp hq
      | mul_X p a hp => rw [map_mul]; exact S_A.mul_mem hp (Algebra.subset_adjoin ⟨a, rfl⟩)
    · rintro _ ⟨a, rfl⟩; exact ⟨MvPolynomial.X a, rfl⟩
  let Φ_sub : MvPolynomial ↑A ℂ →ₐ[ℂ] S_A :=
    Φ.codRestrict S_A fun Q ↦ hΦ_range ▸ ⟨Q, rfl⟩
  have hΦ_sub_bij : Function.Bijective Φ_sub :=
    ⟨fun _ _ h ↦ hΦ_inj (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
      rw [← hΦ_range] at hy; obtain ⟨Q, hQ⟩ := hy; exact ⟨Q, Subtype.ext hQ⟩⟩
  let eSA : MvPolynomial ↑A ℂ ≃ₐ[ℂ] S_A := AlgEquiv.ofBijective Φ_sub hΦ_sub_bij
  have hpoly_j (j : Fin (n + 1)) : ∃ Rj : Polynomial (MvPolynomial ↑A ℂ), Rj ≠ 0 ∧
      ∀ (c : ↑A → ℂ) {z : Fin (n + 1) → ℂ}, (∀ k, z k ≠ 0) →
        complexViroCritSystem Apos Aneg h c (z 0) (Fin.tail z) = 0 →
        (Rj.map (MvPolynomial.eval c)).eval (z j) = 0 := by
    let yj : L := algebraMap B L (MvPolynomial.X (Sum.inr j))
    obtain ⟨pj, hpj_ne, hpj_eval⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := S_A) yj)
    let Rj : Polynomial (MvPolynomial ↑A ℂ) := pj.map eSA.symm.toRingHom
    have hRj_ne : Rj ≠ 0 := fun h0 ↦ hpj_ne ((Polynomial.map_eq_zero_iff eSA.symm.injective).mp h0)
    have hRj0 : Rj.eval₂ Φ.toRingHom yj = 0 := by
      have heq_map : Rj.map Φ.toRingHom = pj.map S_A.val.toRingHom := by
        rw [Polynomial.map_map]; congr 1; ext Q
        have : Φ (eSA.symm Q) = (eSA (eSA.symm Q)).1 := rfl
        simpa using this
      rw [← Polynomial.eval_map, heq_map, Polynomial.eval_map]; exact hpj_eval
    refine ⟨Rj, hRj_ne, fun c {z} hz hsol ↦ ?_⟩
    exact gfPoly_root_of_param n M_exp numPoly paramC hnumPoly_eval j Rj hRj0 c
      (fun d : ↑I₁ ↦ c d.1) hz (hparamC_of_sol hz hsol).symm
  choose R hR_ne hR_van using hpoly_j
  let Q : MvPolynomial ↑A ℂ := ∏ j : Fin (n + 1), (R j).leadingCoeff
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦
    Polynomial.leadingCoeff_ne_zero.mpr (hR_ne j)
  let rePart : MvPolynomial ↑A ℝ := ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m).re
  let imPart : MvPolynomial ↑A ℝ := ∑ m ∈ Q.support, MvPolynomial.monomial m (Q.coeff m).im
  let P : MvPolynomial ↑A ℝ := rePart ^ 2 + imPart ^ 2
  have hre_im_eval (c : ↑A → ℝ) :
      MvPolynomial.eval c rePart = (MvPolynomial.eval (realToComplexCoeff c) Q).re ∧
      MvPolynomial.eval c imPart = (MvPolynomial.eval (realToComplexCoeff c) Q).im := by
    have hsumQ : MvPolynomial.eval (realToComplexCoeff c) Q =
        ∑ m ∈ Q.support, Q.coeff m * ((∏ a ∈ m.support, c a ^ m a : ℝ) : ℂ) := by
      conv_lhs => rw [Q.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp only [MvPolynomial.eval_monomial, Finsupp.prod, realToComplexCoeff_apply,
        Complex.ofReal_prod, Complex.ofReal_pow]
    have hre : MvPolynomial.eval c rePart =
        ∑ m ∈ Q.support, (Q.coeff m).re * ∏ a ∈ m.support, c a ^ m a := by
      simp only [rePart, map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
    have him : MvPolynomial.eval c imPart =
        ∑ m ∈ Q.support, (Q.coeff m).im * ∏ a ∈ m.support, c a ^ m a := by
      simp only [imPart, map_sum, MvPolynomial.eval_monomial, Finsupp.prod]
    have hmul_re (z : ℂ) (r : ℝ) : (z * (r : ℂ)).re = z.re * r := by simp
    have hmul_im (z : ℂ) (r : ℝ) : (z * (r : ℂ)).im = z.im * r := by simp
    rw [hsumQ, Complex.re_sum, Complex.im_sum, hre, him]
    exact ⟨Finset.sum_congr rfl fun m _ ↦ (hmul_re _ _).symm,
      Finset.sum_congr rfl fun m _ ↦ (hmul_im _ _).symm⟩
  have hP_eval (c : ↑A → ℝ) :
      MvPolynomial.eval c P =
        (MvPolynomial.eval (realToComplexCoeff c) Q).re ^ 2 +
          (MvPolynomial.eval (realToComplexCoeff c) Q).im ^ 2 := by
    simp only [P, map_add, map_pow, (hre_im_eval c).1, (hre_im_eval c).2]
  have hP_ne_zero_iff (c : ↑A → ℝ) :
      MvPolynomial.eval c P ≠ 0 ↔ MvPolynomial.eval (realToComplexCoeff c) Q ≠ 0 := by
    rw [hP_eval c, ne_eq, add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _),
      sq_eq_zero_iff, sq_eq_zero_iff, not_iff_not, Complex.ext_iff, Complex.zero_re,
      Complex.zero_im]
  have hP_ne : P ≠ 0 := by
    by_contra h0
    let Spos_C : ↑A → Set ℂ := fun _ ↦ ((↑) : ℝ → ℂ) '' Set.Ioi 0
    have hSpos_inf (a : ↑A) : (Spos_C a).Infinite :=
      (Set.Ioo_infinite zero_lt_one |>.mono Set.Ioo_subset_Ioi_self).image
        Complex.ofReal_injective.injOn
    have hQ_van : Q ∈ MvPolynomial.vanishingIdeal ℂ (Set.univ.pi Spos_C) := by
      intro cC hcC
      choose cR _ hcR_eq using fun a : ↑A ↦ hcC a trivial
      have hcC_eq : cC = realToComplexCoeff cR :=
        funext fun a ↦ (hcR_eq a).symm.trans (realToComplexCoeff_apply cR a).symm
      rw [hcC_eq]; by_contra hne
      have hev := congrArg (MvPolynomial.eval cR) h0
      rw [map_zero] at hev; exact (hP_ne_zero_iff cR).mpr hne hev
    exact hQ_ne
      (Ideal.mem_bot.mp (MvPolynomial.vanishingIdeal_pi_eq_bot (k := ℂ) hSpos_inf ▸ hQ_van))
  have hopen_orth : IsOpen (posCoeffOrthant ↑A) := by
    rw [posCoeffOrthant_def, show {c : ↑A → ℝ | ∀ a, 0 < c a} = ⋂ a : ↑A, {c | 0 < c a} by
      ext; simp]
    exact isOpen_iInter_of_finite fun a ↦ isOpen_lt continuous_const (continuous_apply a)
  have hP_cont : Continuous (fun c : ↑A → ℝ ↦ MvPolynomial.eval c P) := by
    rw [show (fun c : ↑A → ℝ ↦ MvPolynomial.eval c P) =
        fun c ↦ ∑ m ∈ P.support, P.coeff m * ∏ a ∈ m.support, c a ^ m a from funext fun c ↦ by
      conv_lhs => rw [P.as_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [MvPolynomial.eval_monomial, Finsupp.prod]]
    refine continuous_finsetSum _ fun m _ ↦ continuous_const.mul ?_
    induction m.support using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact ((continuous_apply a).pow _).mul ih
  let U : Set (↑A → ℝ) := {c ∈ posCoeffOrthant ↑A | MvPolynomial.eval c P ≠ 0}
  refine ⟨P, hP_ne, ?_, fun _ h ↦ h.1, fun c₀ hc₀ ↦ ?_, fun c hcU ↦ ?_⟩
  · exact hopen_orth.inter (isOpen_ne_fun hP_cont continuous_const)
  · rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen_orth c₀ hc₀
    let r := min (ε / 2) (δ / 2)
    have hr_pos : 0 < r := lt_min (half_pos hε) (half_pos hδ_pos)
    let boxR : ↑A → Set ℝ := fun a ↦ Set.Ioo (c₀ a - r) (c₀ a + r)
    have hbox_inf (a : ↑A) : (boxR a).Infinite := Set.Ioo_infinite (by linarith)
    have hnot_van : P ∉ MvPolynomial.vanishingIdeal ℝ (Set.univ.pi boxR) := by
      rw [MvPolynomial.vanishingIdeal_pi_eq_bot (k := ℝ) hbox_inf, Ideal.mem_bot]; exact hP_ne
    have hnot_eval : ¬ (∀ c ∈ Set.univ.pi boxR, MvPolynomial.eval c P = 0) := fun hall ↦
      hnot_van fun c hc ↦ by simpa [MvPolynomial.aeval_def] using hall c hc
    push Not at hnot_eval
    obtain ⟨c, hc_box, hcP⟩ := hnot_eval
    have hr_lt : r < min ε δ :=
      lt_min (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos))
    have hc_dist : dist c c₀ < min ε δ := by
      rw [dist_pi_lt_iff (lt_min hε hδ_pos)]; intro a
      rw [Real.dist_eq, abs_lt]
      have ha := hc_box a trivial; dsimp [boxR] at ha
      exact ⟨by linarith [ha.1, hr_lt], by linarith [ha.2, hr_lt]⟩
    have hc_orth : c ∈ posCoeffOrthant ↑A :=
      hball (lt_of_lt_of_le hc_dist (min_le_right ε δ))
    exact ⟨c, ⟨hc_orth, by simpa using hcP⟩,
      lt_of_lt_of_le (dist_comm c c₀ ▸ hc_dist) (min_le_left ε δ)⟩
  · have hQ_nz : MvPolynomial.eval (realToComplexCoeff c) Q ≠ 0 :=
      (hP_ne_zero_iff c).mp hcU.2
    have hQj_nz (j : Fin (n + 1)) :
        MvPolynomial.eval (realToComplexCoeff c) (R j).leadingCoeff ≠ 0 := by
      have hprod : MvPolynomial.eval (realToComplexCoeff c) Q =
          ∏ j : Fin (n + 1), MvPolynomial.eval (realToComplexCoeff c) (R j).leadingCoeff := by
        simp [Q, map_prod]
      rw [hprod, Finset.prod_ne_zero_iff] at hQ_nz; exact hQ_nz j (Finset.mem_univ j)
    have hRj_map_ne (j : Fin (n + 1)) :
        (R j).map (MvPolynomial.eval (realToComplexCoeff c)) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff (R j).natDegree) h0
      rw [Polynomial.coeff_map, Polynomial.coeff_natDegree, Polynomial.coeff_zero] at hc
      exact hQj_nz j hc
    let SjF : Fin (n + 1) → Finset ℂ := fun j ↦
      ((R j).map (MvPolynomial.eval (realToComplexCoeff c))).roots.toFinset
    let fPi : (∀ j ∈ (Finset.univ : Finset (Fin (n + 1))), ℂ) → (Fin (n + 1) → ℂ) :=
      fun g j ↦ g j (Finset.mem_univ j)
    have hpi_fin : (fPi '' (Finset.univ.pi SjF : Set _)).Finite :=
      (Finset.finite_toSet (Finset.univ.pi SjF)).image fPi
    let emb : ℂ × (Fin n → ℂ) → (Fin (n + 1) → ℂ) := fun tx ↦ Fin.cons tx.1 tx.2
    have hemb_inj : Function.Injective emb := fun a b hab ↦
      Prod.ext (by simpa [emb] using congrFun hab 0)
        (funext fun i ↦ by simpa [emb] using congrFun hab i.succ)
    refine Set.Finite.of_injOn ?_ hemb_inj.injOn hpi_fin
    intro tx htx
    have htx_nz : ∀ k, emb tx k ≠ 0 :=
      Fin.cases htx.1 (fun i ↦ mem_complexTorus_iff.mp htx.2.1 i)
    have hsol_emb :
        complexViroCritSystem Apos Aneg h (realToComplexCoeff c) (emb tx 0) (Fin.tail (emb tx)) =
          0 := by simpa [emb] using htx.2.2
    refine ⟨fun j _ ↦ emb tx j, Finset.mem_pi.mpr fun j _ ↦ ?_, rfl⟩
    simp only [SjF, Multiset.mem_toFinset, Polynomial.mem_roots (hRj_map_ne j),
      Polynomial.IsRoot.def]
    exact hR_van j (realToComplexCoeff c) htx_nz hsol_emb

end GenericFiniteness

end Papers.arxiv_2512_07373
