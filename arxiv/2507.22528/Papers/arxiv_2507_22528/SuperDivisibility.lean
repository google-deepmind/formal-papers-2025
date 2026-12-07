module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Tuan Hiep, Khai-Hoan Nguyen-Dang,
   "Supersymmetric Schur polynomials have saturated Newton polytopes", arXiv:2507.22528v2,
   https://arxiv.org/abs/2507.22528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22528.Supersymmetry

import Mathlib.Algebra.MvPolynomial.Equiv
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.RingTheory.MvPolynomial.Symmetric.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basis

/-!
# Linear-factor divisibility and symmetric Schur expansion (`SuperSchur.tex`, L298–300)

This module proves that any supersymmetric polynomial vanishing under `cancelSubst 0` is divisible
by the linear-factor product `∏ i : Fin k, ∏ j : Fin ℓ, (X (Sum.inl i) + X (Sum.inr j))` over any
commutative ring `R`, together with regularity of each linear factor and the `(S_k × S_ℓ)`-invariant
Schur-product expansion lemma `mem_span_rename_schur_mul_schur_of_biSymmetric`.
-/

public section

namespace Papers.arxiv_2507_22528

open Finset MvPolynomial

private lemma isRegular_of_injective_map {A B : Type*} [Ring A] [Ring B]
    (f : A →+* B) (hf : Function.Injective f) {a : A} (hreg : IsRegular (f a)) :
    IsRegular a :=
  ⟨fun x y hxy ↦ hf (hreg.left (by
      have h := congrArg f hxy
      simpa [map_mul] using h)),
   fun x y hxy ↦ hf (hreg.right (by
      have h := congrArg f hxy
      simpa [map_mul] using h))⟩

private noncomputable def evalVarEquiv (k : ℕ) {ℓ : ℕ} (R : Type*) [CommRing R] (j₀ : Fin ℓ) :
    MvPolynomial (Fin k ⊕ Fin ℓ) R ≃ₐ[R]
      Polynomial (MvPolynomial {v : Fin k ⊕ Fin ℓ // v ≠ Sum.inr j₀} R) :=
  (MvPolynomial.renameEquiv R (Equiv.optionSubtypeNe (Sum.inr j₀)).symm).trans
    (MvPolynomial.optionEquivLeft R _)

private lemma evalVarEquiv_X_inr_self {k ℓ : ℕ} (R : Type*) [CommRing R] (j₀ : Fin ℓ) :
    evalVarEquiv k R j₀ (X (Sum.inr j₀)) = Polynomial.X := by
  simp [evalVarEquiv]

private lemma evalVarEquiv_X_ne {k ℓ : ℕ} (R : Type*) [CommRing R] {j₀ : Fin ℓ}
    {v : Fin k ⊕ Fin ℓ} (hv : v ≠ Sum.inr j₀) :
    evalVarEquiv k R j₀ (X v) = Polynomial.C (X ⟨v, hv⟩) := by
  simp [evalVarEquiv, hv]

/-- Each linear factor `X (Sum.inl i) + X (Sum.inr j)` is regular in
`MvPolynomial (Fin k ⊕ Fin ℓ) R` over any commutative ring `R`. -/
lemma isRegular_X_inl_add_X_inr {k ℓ : ℕ} (R : Type*) [CommRing R]
    (i : Fin k) (j : Fin ℓ) :
    IsRegular ((X (Sum.inl i) + X (Sum.inr j) : MvPolynomial (Fin k ⊕ Fin ℓ) R)) := by
  have hmon : (evalVarEquiv k R j (X (Sum.inl i) + X (Sum.inr j))).Monic := by
    rw [map_add, evalVarEquiv_X_ne R Sum.inl_ne_inr, evalVarEquiv_X_inr_self, add_comm,
      ← sub_neg_eq_add, ← map_neg]
    exact Polynomial.monic_X_sub_C _
  exact isRegular_of_injective_map (evalVarEquiv k R j).toRingHom
    (evalVarEquiv k R j).injective hmon.isRegular

private noncomputable def cancelAtAlgHom {k ℓ : ℕ} (R : Type*) [CommRing R]
    (i₀ : Fin k) (j₀ : Fin ℓ) :
    MvPolynomial (Fin k ⊕ Fin ℓ) R →ₐ[R]
      MvPolynomial {v : Fin k ⊕ Fin ℓ // v ≠ Sum.inr j₀} R :=
  ((Polynomial.aeval (-X (⟨Sum.inl i₀, Sum.inl_ne_inr⟩ :
    {v : Fin k ⊕ Fin ℓ // v ≠ Sum.inr j₀}))).restrictScalars R).comp
      (evalVarEquiv k R j₀).toAlgHom

private lemma cancelAtAlgHom_X_inr_self {k ℓ : ℕ} (R : Type*) [CommRing R]
    (i₀ : Fin k) (j₀ : Fin ℓ) :
    cancelAtAlgHom R i₀ j₀ (X (Sum.inr j₀)) = -X ⟨Sum.inl i₀, Sum.inl_ne_inr⟩ := by
  simp [cancelAtAlgHom, evalVarEquiv_X_inr_self]

private lemma cancelAtAlgHom_X_ne {k ℓ : ℕ} (R : Type*) [CommRing R]
    (i₀ : Fin k) {j₀ : Fin ℓ} {v : Fin k ⊕ Fin ℓ} (hv : v ≠ Sum.inr j₀) :
    cancelAtAlgHom R i₀ j₀ (X v) = X ⟨v, hv⟩ := by
  simp [cancelAtAlgHom, evalVarEquiv_X_ne R hv]

private lemma dvd_X_inl_add_X_inr_iff {k ℓ : ℕ} {R : Type*} [CommRing R]
    (i₀ : Fin k) (j₀ : Fin ℓ) (p : MvPolynomial (Fin k ⊕ Fin ℓ) R) :
    (X (Sum.inl i₀) + X (Sum.inr j₀)) ∣ p ↔ cancelAtAlgHom R i₀ j₀ p = 0 := by
  have hlin : evalVarEquiv k R j₀ (X (Sum.inl i₀) + X (Sum.inr j₀)) =
      Polynomial.X - Polynomial.C (-X ⟨Sum.inl i₀, Sum.inl_ne_inr⟩) := by
    rw [map_add, evalVarEquiv_X_ne R Sum.inl_ne_inr, evalVarEquiv_X_inr_self, add_comm,
      ← sub_neg_eq_add, ← map_neg]
  have hdvd : (X (Sum.inl i₀) + X (Sum.inr j₀)) ∣ p ↔
      evalVarEquiv k R j₀ (X (Sum.inl i₀) + X (Sum.inr j₀)) ∣ evalVarEquiv k R j₀ p := by
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨evalVarEquiv k R j₀ q, map_mul _ _ _⟩
    · rintro ⟨q, hq⟩
      refine ⟨(evalVarEquiv k R j₀).symm q, ?_⟩
      have h := congrArg (evalVarEquiv k R j₀).symm hq
      simpa [map_mul] using h
  rw [hdvd, hlin, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot, ← Polynomial.coe_aeval_eq_eval]
  rfl

private lemma cancelAtAlgHom_eq_zero_of_isSupersymmetric {k ℓ : ℕ} {R : Type*} [CommRing R]
    {h : MvPolynomial (Fin k ⊕ Fin ℓ) R} (hh : IsSupersymmetric h)
    (h0 : MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R)) h = 0)
    (i₀ : Fin k) (j₀ : Fin ℓ) :
    cancelAtAlgHom R i₀ j₀ h = 0 := by
  have hk : 0 < k := Fin.pos i₀
  have hℓ : 0 < ℓ := Fin.pos j₀
  refine MvPolynomial.rename_injective (Subtype.val : {v // v ≠ Sum.inr j₀} → Fin k ⊕ Fin ℓ)
    Subtype.val_injective ?_
  rw [map_zero]
  let xVar : Fin k → MvPolynomial (Fin k ⊕ Fin ℓ) R := fun i ↦ X (Sum.inl i)
  let yVar : Fin ℓ → MvPolynomial (Fin k ⊕ Fin ℓ) R := fun j ↦ X (Sum.inr j)
  have hcomp :
      (MvPolynomial.rename (Subtype.val : {v // v ≠ Sum.inr j₀} → Fin k ⊕ Fin ℓ) :
          MvPolynomial {v // v ≠ Sum.inr j₀} R →ₐ[R] MvPolynomial (Fin k ⊕ Fin ℓ) R).comp
          (cancelAtAlgHom R i₀ j₀) =
        MvPolynomial.aeval
          (Sum.elim (Function.update xVar i₀ (X (Sum.inl i₀)))
            (Function.update yVar j₀ (-X (Sum.inl i₀)))) := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    rcases v with i | j
    · rw [AlgHom.comp_apply, cancelAtAlgHom_X_ne R i₀ Sum.inl_ne_inr]
      simp only [MvPolynomial.rename_X, MvPolynomial.aeval_X, Sum.elim_inl]
      by_cases hi : i = i₀ <;> simp [hi, xVar]
    · by_cases hj : j = j₀
      · subst hj
        rw [AlgHom.comp_apply, cancelAtAlgHom_X_inr_self]
        simp only [map_neg, MvPolynomial.rename_X, MvPolynomial.aeval_X, Sum.elim_inr,
          Function.update_self]
      · have hne : (Sum.inr j : Fin k ⊕ Fin ℓ) ≠ Sum.inr j₀ := fun heq ↦ hj (Sum.inr.inj heq)
        rw [AlgHom.comp_apply, cancelAtAlgHom_X_ne R i₀ hne]
        simp only [MvPolynomial.rename_X, MvPolynomial.aeval_X, Sum.elim_inr,
          Function.update_of_ne hj, yVar]
  change ((MvPolynomial.rename (Subtype.val : {v // v ≠ Sum.inr j₀} → Fin k ⊕ Fin ℓ) :
      MvPolynomial {v // v ≠ Sum.inr j₀} R →ₐ[R] MvPolynomial (Fin k ⊕ Fin ℓ) R).comp
      (cancelAtAlgHom R i₀ j₀)) h = 0
  rw [hcomp, hh.aeval_cancel_at i₀ j₀ xVar yVar (X (Sum.inl i₀))]
  let iLast : Fin k := ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩
  let jLast : Fin ℓ := ⟨ℓ - 1, Nat.sub_lt hℓ Nat.one_pos⟩
  let π : Equiv.Perm (Fin k) := Equiv.swap i₀ iLast
  let τ : Equiv.Perm (Fin ℓ) := Equiv.swap j₀ jLast
  have hperm : MvPolynomial.rename (Equiv.sumCongr π τ) h = h := by
    have hc : Equiv.sumCongr π τ =
        (Equiv.sumCongr π (Equiv.refl (Fin ℓ))).trans (Equiv.sumCongr (Equiv.refl (Fin k)) τ) := by
      ext (i | j) <;> rfl
    rw [hc, Equiv.coe_trans, ← MvPolynomial.rename_rename, hh.rename_inl π, hh.rename_inr τ]
  conv_lhs => rw [← hperm]
  rw [← AlgHom.comp_apply, MvPolynomial.aeval_comp_rename]
  have heq_subst :
      (Sum.elim (Function.update xVar i₀ 0) (Function.update yVar j₀ 0) ∘
          ⇑(Equiv.sumCongr π τ)) =
        (MvPolynomial.rename (Equiv.sumCongr π τ) ∘
          cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R)) := by
    funext v
    rcases v with i | j
    · dsimp only [Function.comp_apply]
      simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
      by_cases hi : i = iLast
      · subst hi
        have h1 : π iLast = i₀ := Equiv.swap_apply_right i₀ iLast
        rw [cancelSubst_inl, ite_eq_left (rfl : iLast.1 = k - 1), h1, Function.update_self,
          map_zero]
      · have hi_val : i.1 ≠ k - 1 := fun hval ↦ hi (Fin.ext hval)
        have hpi : π i ≠ i₀ :=
          fun heq ↦ hi (π.injective (heq.trans (Equiv.swap_apply_right i₀ iLast).symm))
        rw [cancelSubst_inl, ite_eq_right hi_val, Function.update_of_ne hpi, MvPolynomial.rename_X]
        rfl
    · dsimp only [Function.comp_apply]
      simp only [Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
      by_cases hj : j = jLast
      · subst hj
        have h1 : τ jLast = j₀ := Equiv.swap_apply_right j₀ jLast
        rw [cancelSubst_inr, ite_eq_left (rfl : jLast.1 = ℓ - 1), h1, Function.update_self,
          neg_zero, map_zero]
      · have hj_val : j.1 ≠ ℓ - 1 := fun hval ↦ hj (Fin.ext hval)
        have htau : τ j ≠ j₀ :=
          fun heq ↦ hj (τ.injective (heq.trans (Equiv.swap_apply_right j₀ jLast).symm))
        rw [cancelSubst_inr, ite_eq_right hj_val, Function.update_of_ne htau, MvPolynomial.rename_X]
        rfl
  have hcomp2 :
      MvPolynomial.aeval (MvPolynomial.rename (Equiv.sumCongr π τ) ∘
          cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R)) =
        (MvPolynomial.rename (Equiv.sumCongr π τ) :
            MvPolynomial (Fin k ⊕ Fin ℓ) R →ₐ[R] MvPolynomial (Fin k ⊕ Fin ℓ) R).comp
          (MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R))) := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    simp
  rw [heq_subst, hcomp2, AlgHom.comp_apply, h0, map_zero]

private lemma isRegular_cancelAt_X_inl_add_X_inr {k ℓ : ℕ} (R : Type*) [CommRing R]
    (i₀ : Fin k) (j₀ : Fin ℓ) {i : Fin k} {j : Fin ℓ} (hne : (i, j) ≠ (i₀, j₀)) :
    IsRegular (cancelAtAlgHom R i₀ j₀ (X (Sum.inl i) + X (Sum.inr j))) := by
  by_cases hj : j = j₀
  · subst hj
    have hi : i ≠ i₀ := fun heq ↦ hne (Prod.ext heq rfl)
    rw [map_add, cancelAtAlgHom_X_ne R i₀ Sum.inl_ne_inr, cancelAtAlgHom_X_inr_self,
      ← sub_eq_add_neg]
    let v0 : {v : Fin k ⊕ Fin ℓ // v ≠ Sum.inr j} := ⟨Sum.inl i, Sum.inl_ne_inr⟩
    let v1 : {v : Fin k ⊕ Fin ℓ // v ≠ Sum.inr j} := ⟨Sum.inl i₀, Sum.inl_ne_inr⟩
    have hvne : v1 ≠ v0 := fun heq ↦ hi (Sum.inl.inj (congrArg Subtype.val heq)).symm
    let e := (Equiv.optionSubtypeNe v0).symm
    let Φ : MvPolynomial {v : Fin k ⊕ Fin ℓ // v ≠ Sum.inr j} R ≃ₐ[R]
        Polynomial (MvPolynomial {w : {v // v ≠ Sum.inr j} // w ≠ v0} R) :=
      (MvPolynomial.renameEquiv R e).trans (MvPolynomial.optionEquivLeft R _)
    have hmon : (Φ (X v0 - X v1)).Monic := by
      have h1 : Φ (X v0) = Polynomial.X := by simp [Φ, e]
      have h2 : Φ (X v1) = Polynomial.C (X ⟨v1, hvne⟩) := by
        simp [Φ, e, hvne]
      rw [map_sub, h1, h2]
      exact Polynomial.monic_X_sub_C _
    exact isRegular_of_injective_map Φ.toRingHom Φ.injective hmon.isRegular
  · have hvne : (Sum.inr j : Fin k ⊕ Fin ℓ) ≠ Sum.inr j₀ := fun heq ↦ hj (Sum.inr.inj heq)
    rw [map_add, cancelAtAlgHom_X_ne R i₀ Sum.inl_ne_inr, cancelAtAlgHom_X_ne R i₀ hvne]
    let v0 : {v : Fin k ⊕ Fin ℓ // v ≠ Sum.inr j₀} := ⟨Sum.inr j, hvne⟩
    let v1 : {v : Fin k ⊕ Fin ℓ // v ≠ Sum.inr j₀} := ⟨Sum.inl i, Sum.inl_ne_inr⟩
    have hv10 : v1 ≠ v0 := fun heq ↦ Sum.inl_ne_inr (congrArg Subtype.val heq)
    let e := (Equiv.optionSubtypeNe v0).symm
    let Φ : MvPolynomial {v : Fin k ⊕ Fin ℓ // v ≠ Sum.inr j₀} R ≃ₐ[R]
        Polynomial (MvPolynomial {w : {v // v ≠ Sum.inr j₀} // w ≠ v0} R) :=
      (MvPolynomial.renameEquiv R e).trans (MvPolynomial.optionEquivLeft R _)
    have hmon : (Φ (X v1 + X v0)).Monic := by
      have h1 : Φ (X v0) = Polynomial.X := by simp [Φ, e]
      have h2 : Φ (X v1) = Polynomial.C (X ⟨v1, hv10⟩) := by
        simp [Φ, e, hv10]
      rw [map_add, h1, h2, add_comm, ← sub_neg_eq_add, ← map_neg]
      exact Polynomial.monic_X_sub_C _
    exact isRegular_of_injective_map Φ.toRingHom Φ.injective hmon.isRegular

/-- Any supersymmetric polynomial vanishing under `cancelSubst 0` is divisible by
`∏ i : Fin k, ∏ j : Fin ℓ, (X (Sum.inl i) + X (Sum.inr j))` over any commutative ring `R`. -/
lemma prod_X_inl_add_X_inr_dvd_of_isSupersymmetric {k ℓ : ℕ} {R : Type*} [CommRing R]
    {h : MvPolynomial (Fin k ⊕ Fin ℓ) R} (hh : IsSupersymmetric h)
    (h0 : MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin k ⊕ Fin ℓ) R)) h = 0) :
    (∏ i : Fin k, ∏ j : Fin ℓ, (X (Sum.inl i) + X (Sum.inr j))) ∣ h := by
  classical
  have hfin : ∀ S : Finset (Fin k × Fin ℓ),
      (∏ p ∈ S, (X (Sum.inl p.1) + X (Sum.inr p.2))) ∣ h := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p₀ S hp₀ ih =>
      obtain ⟨q, hq⟩ := ih
      rw [Finset.prod_insert hp₀]
      have hdvd_q : (X (Sum.inl p₀.1) + X (Sum.inr p₀.2)) ∣ q := by
        rw [dvd_X_inl_add_X_inr_iff]
        have hzero : cancelAtAlgHom R p₀.1 p₀.2
            ((∏ p ∈ S, (X (Sum.inl p.1) + X (Sum.inr p.2))) * q) = 0 := by
          rw [← hq]
          exact cancelAtAlgHom_eq_zero_of_isSupersymmetric hh h0 p₀.1 p₀.2
        rw [map_mul, map_prod] at hzero
        have hreg : IsRegular
            (∏ p ∈ S, cancelAtAlgHom R p₀.1 p₀.2 (X (Sum.inl p.1) + X (Sum.inr p.2))) := by
          refine Finset.prod_induction _ (fun x ↦ IsRegular x)
            (fun _ _ ha hb ↦ ha.mul hb) isRegular_one fun p hp ↦ ?_
          exact isRegular_cancelAt_X_inl_add_X_inr R p₀.1 p₀.2
            (fun heq ↦ hp₀ (by cases p; cases p₀; exact heq ▸ hp))
        exact hreg.left (by simpa [mul_zero] using hzero)
      obtain ⟨r, hr⟩ := hdvd_q
      refine ⟨r, ?_⟩
      rw [hq, hr]
      ring
  have hprod := hfin (Finset.univ : Finset (Fin k × Fin ℓ))
  rwa [Fintype.prod_prod_type] at hprod

/-- Every symmetric polynomial in `MvPolynomial (Fin N) R` lies in the `R`-span of the Schur
polynomials `TauCeti.diagramSchurPoly N R μ` with `μ.colLen 0 ≤ N`. -/
lemma mem_span_diagramSchurPoly_of_isSymmetric {N : ℕ} {R : Type*} [CommRing R]
    {g : MvPolynomial (Fin N) R} (hg : g.IsSymmetric) :
    g ∈ Submodule.span R
      {TauCeti.diagramSchurPoly N R μ | (μ : YoungDiagram) (_ : μ.colLen 0 ≤ N)} := by
  classical
  rw [← MvPolynomial.sum_homogeneousComponent g]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  have hsym : (MvPolynomial.homogeneousComponent d g).IsSymmetric := by
    intro π; rw [MvPolynomial.rename_homogeneousComponent, hg π]
  let p : TauCeti.symmetricHomogeneousSubmodule (Fin N) R d :=
    ⟨MvPolynomial.homogeneousComponent d g,
      TauCeti.mem_symmetricHomogeneousSubmodule.mpr
        ⟨hsym, MvPolynomial.homogeneousComponent_isHomogeneous d g⟩⟩
  have hrepr := congrArg Subtype.val ((TauCeti.schurPolyBasis (Fin N) R d).sum_repr p)
  simp only [Submodule.coe_sum, Submodule.coe_smul, TauCeti.coe_schurPolyBasis] at hrepr
  change _ = MvPolynomial.homogeneousComponent d g at hrepr
  rw [← hrepr]
  refine Submodule.sum_mem _ fun μ _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  refine ⟨YoungDiagram.ofPartition μ.1, ?_, ?_⟩
  · rw [YoungDiagram.colLen_zero_ofPartition]; simpa using μ.2
  · rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly]

private lemma map_homogeneousComponent {σ R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (p : MvPolynomial σ R) :
    MvPolynomial.map f (MvPolynomial.homogeneousComponent n p) =
      MvPolynomial.homogeneousComponent n (MvPolynomial.map f p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [MvPolynomial.map_monomial,
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial c rfl),
      MvPolynomial.homogeneousComponent_of_mem (MvPolynomial.isHomogeneous_monomial (f c) rfl)]
    split_ifs <;> simp [MvPolynomial.map_monomial]
  | add p q hp hq => simp [map_add, hp, hq]

private lemma sumAlgEquiv_rename_sumCongr_left {k ℓ : ℕ} {R : Type*} [CommRing R]
    (π : Equiv.Perm (Fin k)) (q : MvPolynomial (Fin k ⊕ Fin ℓ) R) :
    MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)
        (MvPolynomial.rename (Equiv.sumCongr π (Equiv.refl (Fin ℓ))) q) =
      MvPolynomial.rename π (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ) q) := by
  have hcomp :
      (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).toAlgHom.comp
          (MvPolynomial.rename (Equiv.sumCongr π (Equiv.refl (Fin ℓ)))) =
        ((MvPolynomial.rename π : MvPolynomial (Fin k) (MvPolynomial (Fin ℓ) R) →ₐ[
            MvPolynomial (Fin ℓ) R] _).restrictScalars R).comp
          (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).toAlgHom := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    rcases v with i | j <;> simp
  exact DFunLike.congr_fun hcomp q

private lemma sumAlgEquiv_rename_sumCongr_right {k ℓ : ℕ} {R : Type*} [CommRing R]
    (τ : Equiv.Perm (Fin ℓ)) (q : MvPolynomial (Fin k ⊕ Fin ℓ) R) :
    MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)
        (MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin k)) τ) q) =
      MvPolynomial.map
        (MvPolynomial.rename τ : MvPolynomial (Fin ℓ) R →ₐ[R] MvPolynomial (Fin ℓ) R).toRingHom
        (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ) q) := by
  have hL :
      (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).toAlgHom.comp
          (MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin k)) τ)) =
        (MvPolynomial.mapAlgHom
          (MvPolynomial.rename τ : MvPolynomial (Fin ℓ) R →ₐ[R] MvPolynomial (Fin ℓ) R)).comp
          (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).toAlgHom := by
    refine MvPolynomial.algHom_ext fun v ↦ ?_
    rcases v with i | j <;> simp
  exact DFunLike.congr_fun hL q

private lemma sumAlgEquiv_symm_smul_map {k ℓ : ℕ} {R : Type*} [CommRing R]
    (c : MvPolynomial (Fin ℓ) R) (p : MvPolynomial (Fin k) R) :
    (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm
        (c • MvPolynomial.map MvPolynomial.C p) =
      MvPolynomial.rename Sum.inl p * MvPolynomial.rename Sum.inr c := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul]
  have h1 : (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm (MvPolynomial.C c) =
      MvPolynomial.rename Sum.inr c := by
    have hcomp := congrArg (AlgHom.comp (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm.toAlgHom)
      (MvPolynomial.sumAlgEquiv_comp_rename_inr R (Fin k) (Fin ℓ))
    have hc := DFunLike.congr_fun hcomp c
    change (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm
        (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ) (MvPolynomial.rename Sum.inr c)) =
      (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm
        (IsScalarTower.toAlgHom R (MvPolynomial (Fin ℓ) R) _ c) at hc
    rw [AlgEquiv.symm_apply_apply] at hc
    exact hc.symm
  have h2 : (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm (MvPolynomial.map MvPolynomial.C p) =
      MvPolynomial.rename Sum.inl p := by
    have hcomp := congrArg (AlgHom.comp (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm.toAlgHom)
      (MvPolynomial.sumAlgEquiv_comp_rename_inl R (Fin k) (Fin ℓ))
    have hc := DFunLike.congr_fun hcomp p
    change (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm
        (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ) (MvPolynomial.rename Sum.inl p)) =
      (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm
        (MvPolynomial.mapAlgHom (Algebra.ofId R (MvPolynomial (Fin ℓ) R)) p) at hc
    rw [AlgEquiv.symm_apply_apply] at hc
    exact hc.symm
  rw [h1, h2, mul_comm]

/-- Every `(S_k × S_ℓ)`-invariant polynomial in `MvPolynomial (Fin k ⊕ Fin ℓ) R` lies in the
`R`-span of products `rename Sum.inl (diagramSchurPoly k R α) * rename Sum.inr
(diagramSchurPoly ℓ R β)` with `α.colLen 0 ≤ k` and `β.colLen 0 ≤ ℓ`. -/
lemma mem_span_rename_schur_mul_schur_of_biSymmetric {k ℓ : ℕ} {R : Type*} [CommRing R]
    {q : MvPolynomial (Fin k ⊕ Fin ℓ) R}
    (hqL : ∀ π : Equiv.Perm (Fin k),
      MvPolynomial.rename (Equiv.sumCongr π (Equiv.refl (Fin ℓ))) q = q)
    (hqR : ∀ τ : Equiv.Perm (Fin ℓ),
      MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin k)) τ) q = q) :
    q ∈ Submodule.span R
      {MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly k R α) *
          MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly ℓ R β) |
        (α : YoungDiagram) (β : YoungDiagram) (_ : α.colLen 0 ≤ k) (_ : β.colLen 0 ≤ ℓ)} := by
  let q' : MvPolynomial (Fin k) (MvPolynomial (Fin ℓ) R) :=
    MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ) q
  have hq'_sym : q'.IsSymmetric := by
    intro π; rw [← sumAlgEquiv_rename_sumCongr_left π q, hqL π]
  have hq'_map : ∀ τ : Equiv.Perm (Fin ℓ),
      MvPolynomial.map
        (MvPolynomial.rename τ : MvPolynomial (Fin ℓ) R →ₐ[R] MvPolynomial (Fin ℓ) R).toRingHom
        q' = q' := by
    intro τ; rw [← sumAlgEquiv_rename_sumCongr_right τ q, hqR τ]
  have hsum : q =
      ∑ d ∈ Finset.range (q'.totalDegree + 1),
        (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm (MvPolynomial.homogeneousComponent d q')
          := by
    have h1 := MvPolynomial.sum_homogeneousComponent q'
    apply_fun (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm at h1
    simpa [q', map_sum] using h1.symm
  rw [hsum]
  refine Submodule.sum_mem _ fun d _ ↦ ?_
  have hsym_d : (MvPolynomial.homogeneousComponent d q').IsSymmetric := by
    intro π; rw [MvPolynomial.rename_homogeneousComponent, hq'_sym π]
  let p : TauCeti.symmetricHomogeneousSubmodule (Fin k) (MvPolynomial (Fin ℓ) R) d :=
    ⟨MvPolynomial.homogeneousComponent d q',
      TauCeti.mem_symmetricHomogeneousSubmodule.mpr
        ⟨hsym_d, MvPolynomial.homogeneousComponent_isHomogeneous d q'⟩⟩
  let B := TauCeti.schurPolyBasis (Fin k) (MvPolynomial (Fin ℓ) R) d
  have hrepr : (p : MvPolynomial (Fin k) (MvPolynomial (Fin ℓ) R)) =
      ∑ α, B.repr p α • TauCeti.schurPoly (Fin k) (MvPolynomial (Fin ℓ) R) α.1 := by
    have h := congrArg Subtype.val (B.sum_repr p)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    have hcoe : ∀ α, (B α : MvPolynomial (Fin k) (MvPolynomial (Fin ℓ) R)) =
        TauCeti.schurPoly (Fin k) (MvPolynomial (Fin ℓ) R) α.1 :=
      fun α ↦ TauCeti.coe_schurPolyBasis α
    simp_rw [hcoe] at h
    exact h.symm
  have hcoeff_sym : ∀ α, (B.repr p α).IsSymmetric := by
    intro α τ
    let φA : MvPolynomial (Fin ℓ) R →ₐ[R] MvPolynomial (Fin ℓ) R := MvPolynomial.rename τ
    let φ : MvPolynomial (Fin ℓ) R →+* MvPolynomial (Fin ℓ) R := φA.toRingHom
    have hp_map : MvPolynomial.map φ p.1 = p.1 := by
      change MvPolynomial.map φ (MvPolynomial.homogeneousComponent d q') =
        MvPolynomial.homogeneousComponent d q'
      rw [map_homogeneousComponent, hq'_map τ]
    have hmap_sum :
        (p : MvPolynomial (Fin k) (MvPolynomial (Fin ℓ) R)) =
          ∑ ν : d.Partition,
            (if hν : ν.parts.card ≤ Fintype.card (Fin k) then φ (B.repr p ⟨ν, hν⟩) else 0) •
              TauCeti.schurPoly (Fin k) (MvPolynomial (Fin ℓ) R) ν := by
      conv_lhs => rw [← hp_map, hrepr]
      change (MvPolynomial.mapAlgHom φA)
          (∑ α, B.repr p α • TauCeti.schurPoly (Fin k) (MvPolynomial (Fin ℓ) R) α.1) = _
      rw [map_sum]
      classical
      rw [← Fintype.sum_subtype_add_sum_subtype
        (fun ν : d.Partition ↦ ν.parts.card ≤ Fintype.card (Fin k)),
        Fintype.sum_eq_zero
          (fun ν : {ν : d.Partition // ¬ ν.parts.card ≤ Fintype.card (Fin k)} ↦ _)
          (fun ν ↦ by rw [dite_eq_right ν.2, zero_smul]), add_zero]
      refine Fintype.sum_congr _ _ fun α ↦ ?_
      change (MvPolynomial.map φ)
          (B.repr p α • TauCeti.schurPoly (Fin k) (MvPolynomial (Fin ℓ) R) α.1) = _
      rw [dite_eq_left α.2, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C,
        TauCeti.map_schurPoly, ← MvPolynomial.smul_eq_C_mul]
    have hr := (TauCeti.schurPolyBasis_repr_of_coe_eq_sum hmap_sum α).symm
    rw [dite_eq_left α.2] at hr
    exact hr
  have hmap_d :
      (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm (MvPolynomial.homogeneousComponent d q') =
        ∑ α, (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm
          (B.repr p α • TauCeti.schurPoly (Fin k) (MvPolynomial (Fin ℓ) R) α.1) := by
    change (MvPolynomial.sumAlgEquiv R (Fin k) (Fin ℓ)).symm p.1 = _
    rw [hrepr, map_sum]
  rw [hmap_d]
  refine Submodule.sum_mem _ fun α _ ↦ ?_
  have hschur_map :
      TauCeti.schurPoly (Fin k) (MvPolynomial (Fin ℓ) R) α.1 =
        MvPolynomial.map MvPolynomial.C
          (TauCeti.diagramSchurPoly k R (YoungDiagram.ofPartition α.1)) := by
    rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
      TauCeti.map_diagramSchurPoly]
  rw [hschur_map, sumAlgEquiv_symm_smul_map]
  have hmem : ∀ y ∈ Submodule.span R
      {TauCeti.diagramSchurPoly ℓ R μ | (μ : YoungDiagram) (_ : μ.colLen 0 ≤ ℓ)},
      MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly k R (YoungDiagram.ofPartition α.1)) *
          MvPolynomial.rename Sum.inr y ∈
        Submodule.span R
          {MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly k R α) *
              MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly ℓ R β) |
            (α : YoungDiagram) (β : YoungDiagram) (_ : α.colLen 0 ≤ k) (_ : β.colLen 0 ≤ ℓ)} := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem _ hmy =>
      obtain ⟨β, hβ, rfl⟩ := hmy
      refine Submodule.subset_span ⟨YoungDiagram.ofPartition α.1, β, ?_, hβ, rfl⟩
      rw [YoungDiagram.colLen_zero_ofPartition]; simpa using α.2
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [map_add, mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul r _ _ ih => rw [map_smul, mul_smul_comm]; exact Submodule.smul_mem _ _ ih
  exact hmem (B.repr p α) (mem_span_diagramSchurPoly_of_isSymmetric (hcoeff_sym α))

end Papers.arxiv_2507_22528
