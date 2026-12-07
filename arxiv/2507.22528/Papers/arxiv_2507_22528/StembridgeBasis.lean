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

public import Papers.arxiv_2507_22528.HookFactorization
public import Papers.arxiv_2507_22528.Supersymmetry

import Papers.arxiv_2507_22528.SuperDivisibility
import TauCeti.Combinatorics.Young.Partitions

/-!
# The Stembridge Basis Theorem (`SuperSchur.tex`, L298–300)

This module formalizes the full **Stembridge Basis Theorem** (`SuperSchur.tex`, L298–300) over
any commutative ring `R`, proving that the supersymmetric Schur polynomials
`{superSchurPoly k ℓ R lam | lam.IsHookPartition k ℓ}` form an `R`-linear basis of the algebra
of supersymmetric polynomials in `k` even (`x`) variables and `ℓ` odd (`y`) variables.

## Main declarations

* `supersymmetricSubalgebra`, `supersymmetricSubmodule`, `mem_supersymmetricSubalgebra_iff`,
  `mem_supersymmetricSubmodule_iff`: the `R`-subalgebra and `R`-submodule of supersymmetric
  polynomials in `MvPolynomial (Fin k ⊕ Fin ℓ) R`.
* `submodule_span_superSchurPoly_eq_isSupersymmetric`: the hook supersymmetric Schur polynomials
  span `supersymmetricSubmodule k ℓ R` over any commutative ring `R`.
* `supersymmetricBasis`, `supersymmetricBasis_apply`: the Stembridge `R`-linear basis of
  `supersymmetricSubalgebra k ℓ R`.
-/

public section

namespace Papers.arxiv_2507_22528

open Finset MvPolynomial TauCeti

/-! ### Supersymmetric subalgebra and submodule -/

/-- The `R`-subalgebra of supersymmetric polynomials in `MvPolynomial (Fin k ⊕ Fin ℓ) R`. -/
noncomputable def supersymmetricSubalgebra (k ℓ : ℕ) (R : Type*) [CommRing R] :
    Subalgebra R (MvPolynomial (Fin k ⊕ Fin ℓ) R) where
  carrier := Set.ofPred IsSupersymmetric
  algebraMap_mem' r := (isSupersymmetric_iff _).mpr
    ⟨fun _ ↦ by simp, fun _ ↦ by simp, fun _ _ _ ↦ by simp⟩
  mul_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2, ha3⟩ := (isSupersymmetric_iff a).mp ha
    obtain ⟨hb1, hb2, hb3⟩ := (isSupersymmetric_iff b).mp hb
    exact (isSupersymmetric_iff _).mpr
      ⟨fun π ↦ by rw [map_mul, ha1 π, hb1 π],
       fun τ ↦ by rw [map_mul, ha2 τ, hb2 τ],
       fun hk hℓ t ↦ by rw [map_mul, map_mul, ha3 hk hℓ t, hb3 hk hℓ t]⟩
  add_mem' {a b} ha hb := by
    obtain ⟨ha1, ha2, ha3⟩ := (isSupersymmetric_iff a).mp ha
    obtain ⟨hb1, hb2, hb3⟩ := (isSupersymmetric_iff b).mp hb
    exact (isSupersymmetric_iff _).mpr
      ⟨fun π ↦ by rw [map_add, ha1 π, hb1 π],
       fun τ ↦ by rw [map_add, ha2 τ, hb2 τ],
       fun hk hℓ t ↦ by rw [map_add, map_add, ha3 hk hℓ t, hb3 hk hℓ t]⟩

/-- Membership in `supersymmetricSubalgebra k ℓ R` characterizes `IsSupersymmetric`. -/
@[simp]
theorem mem_supersymmetricSubalgebra_iff {k ℓ : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin k ⊕ Fin ℓ) R) :
    f ∈ supersymmetricSubalgebra k ℓ R ↔ IsSupersymmetric f :=
  Iff.rfl

/-- The `R`-submodule of supersymmetric polynomials in `MvPolynomial (Fin k ⊕ Fin ℓ) R`. -/
noncomputable def supersymmetricSubmodule (k ℓ : ℕ) (R : Type*) [CommRing R] :
    Submodule R (MvPolynomial (Fin k ⊕ Fin ℓ) R) :=
  (supersymmetricSubalgebra k ℓ R).toSubmodule

/-- Membership in `supersymmetricSubmodule k ℓ R` characterizes `IsSupersymmetric`. -/
@[simp]
theorem mem_supersymmetricSubmodule_iff {k ℓ : ℕ} {R : Type*} [CommRing R]
    (f : MvPolynomial (Fin k ⊕ Fin ℓ) R) :
    f ∈ supersymmetricSubmodule k ℓ R ↔ IsSupersymmetric f :=
  Iff.rfl

/-! ### Restriction, symmetric expansion, and the Stembridge Basis Theorem -/

private noncomputable def restrictLastAlgHom (k' ℓ' : ℕ) (R : Type*) [CommRing R] :
    MvPolynomial (Fin (k' + 1) ⊕ Fin (ℓ' + 1)) R →ₐ[R] MvPolynomial (Fin k' ⊕ Fin ℓ') R :=
  MvPolynomial.aeval
    (Sum.elim (Fin.snoc (fun i : Fin k' ↦ X (Sum.inl i)) 0)
      (Fin.snoc (fun j : Fin ℓ' ↦ X (Sum.inr j)) 0))

private lemma restrictLastAlgHom_superSchurPoly (k' ℓ' : ℕ) (R : Type*) [CommRing R]
    (lam : YoungDiagram) :
    restrictLastAlgHom k' ℓ' R (superSchurPoly (k' + 1) (ℓ' + 1) R lam) =
      superSchurPoly k' ℓ' R lam := by
  rw [superSchurPoly_eq_sum_schur_mul_skewSchur, superSchurPoly_eq_sum_schur_mul_skewSchur,
    map_sum]
  refine Finset.sum_congr rfl fun μ hμ ↦ ?_
  have hle : μ ≤ lam := YoungDiagram.mem_subdiagrams.mp hμ
  have hle_t : μ.transpose ≤ lam.transpose := YoungDiagram.transpose_mono hle
  rw [map_mul]
  have hL : restrictLastAlgHom k' ℓ' R
        (MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly (k' + 1) R μ)) =
      MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly k' R μ) := by
    have hcomm :
        MvPolynomial.aeval (Sum.elim (Fin.snoc (fun i : Fin k' ↦ X (Sum.inl i)) 0)
            (Fin.snoc (fun j : Fin ℓ' ↦ X (Sum.inr j)) 0) ∘ Sum.inl) =
          (MvPolynomial.rename (Sum.inl : Fin k' → Fin k' ⊕ Fin ℓ') :
              MvPolynomial (Fin k') R →ₐ[R] MvPolynomial (Fin k' ⊕ Fin ℓ') R).comp
            (MvPolynomial.aeval (Fin.snoc (fun i : Fin k' ↦ (X i : MvPolynomial (Fin k') R)) 0))
              := by
      refine MvPolynomial.algHom_ext fun i ↦ ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Function.comp_apply, Sum.elim_inl,
        Fin.snoc]
      split_ifs <;> simp
    rw [restrictLastAlgHom, MvPolynomial.aeval_rename, hcomm, AlgHom.comp_apply,
      TauCeti.aeval_snoc_zero_diagramSchurPoly]
  have hR : restrictLastAlgHom k' ℓ' R
        (MvPolynomial.rename Sum.inr (TauCeti.skewSchurPoly (ℓ' + 1) R μ.transpose lam.transpose)) =
      MvPolynomial.rename Sum.inr (TauCeti.skewSchurPoly ℓ' R μ.transpose lam.transpose) := by
    rw [TauCeti.skewSchurPoly_eq_sum_natCard_lrTableau_smul_diagramSchurPoly hle_t,
      TauCeti.skewSchurPoly_eq_sum_natCard_lrTableau_smul_diagramSchurPoly hle_t,
      map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_smul, map_smul, map_smul]
    congr 1
    have hcomm :
        MvPolynomial.aeval (Sum.elim (Fin.snoc (fun i : Fin k' ↦ X (Sum.inl i)) 0)
            (Fin.snoc (fun j : Fin ℓ' ↦ X (Sum.inr j)) 0) ∘ Sum.inr) =
          (MvPolynomial.rename (Sum.inr : Fin ℓ' → Fin k' ⊕ Fin ℓ') :
              MvPolynomial (Fin ℓ') R →ₐ[R] MvPolynomial (Fin k' ⊕ Fin ℓ') R).comp
            (MvPolynomial.aeval (Fin.snoc (fun j : Fin ℓ' ↦ (X j : MvPolynomial (Fin ℓ') R)) 0))
              := by
      refine MvPolynomial.algHom_ext fun j ↦ ?_
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Function.comp_apply, Sum.elim_inr,
        Fin.snoc]
      split_ifs <;> simp
    rw [restrictLastAlgHom, MvPolynomial.aeval_rename, hcomm, AlgHom.comp_apply,
      TauCeti.aeval_snoc_zero_diagramSchurPoly]
  rw [hL, hR]

private lemma isSupersymmetric_restrictLastAlgHom {k' ℓ' : ℕ} {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin (k' + 1) ⊕ Fin (ℓ' + 1)) R} (hf : IsSupersymmetric f) :
    IsSupersymmetric (restrictLastAlgHom k' ℓ' R f) := by
  let liftL {m : ℕ} (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun i ↦ if hi : i.1 < m then (π ⟨i.1, hi⟩).castSucc else Fin.last m
      invFun := fun i ↦ if hi : i.1 < m then (π.symm ⟨i.1, hi⟩).castSucc else Fin.last m
      left_inv := fun i ↦ by
        by_cases hi : i.1 < m
        · simp [hi]
        · have : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
          simp [this]
      right_inv := fun i ↦ by
        by_cases hi : i.1 < m
        · simp [hi]
        · have : i = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
          simp [this] }
  have h_liftL_cast : ∀ {m : ℕ} (π : Equiv.Perm (Fin m)) (i : Fin m),
      liftL π i.castSucc = (π i).castSucc := fun {m} π i ↦ by
    change (if hi : i.1 < m then (π ⟨i.1, hi⟩).castSucc else Fin.last m) = _
    rw [dite_eq_left i.isLt]
  have h_liftL_last : ∀ {m : ℕ} (π : Equiv.Perm (Fin m)),
      liftL π (Fin.last m) = Fin.last m := fun {m} π ↦ by
    change (if hi : m < m then _ else Fin.last m) = Fin.last m
    simp
  refine (isSupersymmetric_iff _).mpr ⟨fun π ↦ ?_, fun τ ↦ ?_, fun hk' hℓ' t ↦ ?_⟩
  · conv_rhs => rw [← hf.rename_inl (liftL π)]
    rw [restrictLastAlgHom, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v ↦ ?_) f
    rcases v with i | j
    · induction i using Fin.lastCases with
      | last =>
        simp [AlgHom.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, h_liftL_last]
      | cast i =>
        simp [AlgHom.comp_apply, Equiv.sumCongr_apply, Sum.map_inl, h_liftL_cast]
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.rename_X,
        Equiv.sumCongr_apply, Sum.map_inr, Equiv.refl_apply, Sum.elim_inr]
      induction j using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast j => simp [Fin.snoc_castSucc]
  · conv_rhs => rw [← hf.rename_inr (liftL τ)]
    rw [restrictLastAlgHom, ← AlgHom.comp_apply, ← AlgHom.comp_apply]
    refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v ↦ ?_) f
    rcases v with i | j
    · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.rename_X,
        Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply, Sum.elim_inl]
      induction i using Fin.lastCases with
      | last => simp [Fin.snoc_last]
      | cast i => simp [Fin.snoc_castSucc]
    · induction j using Fin.lastCases with
      | last =>
        simp [AlgHom.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, h_liftL_last]
      | cast j =>
        simp [AlgHom.comp_apply, Equiv.sumCongr_apply, Sum.map_inr, h_liftL_cast]
  · let x₀ : Fin (k' + 1) → MvPolynomial (Fin k' ⊕ Fin ℓ') R :=
      Fin.snoc (fun i ↦ X (Sum.inl i)) 0
    let y₀ : Fin (ℓ' + 1) → MvPolynomial (Fin k' ⊕ Fin ℓ') R :=
      Fin.snoc (fun j ↦ X (Sum.inr j)) 0
    let i₀ : Fin (k' + 1) := ⟨k' - 1, by omega⟩
    let j₀ : Fin (ℓ' + 1) := ⟨ℓ' - 1, by omega⟩
    have hsub : ∀ s : MvPolynomial (Fin k' ⊕ Fin ℓ') R,
        MvPolynomial.aeval (cancelSubst s) (restrictLastAlgHom k' ℓ' R f) =
          MvPolynomial.aeval (Sum.elim (Function.update x₀ i₀ s)
            (Function.update y₀ j₀ (-s))) f := by
      intro s
      rw [restrictLastAlgHom, ← AlgHom.comp_apply]
      refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun v ↦ ?_) f
      rcases v with i | j
      · by_cases hi : i.1 < k'
        · have heq : i = (⟨i.1, hi⟩ : Fin k').castSucc := rfl
          rw [heq, AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl, Fin.snoc_castSucc,
            MvPolynomial.aeval_X, MvPolynomial.aeval_X, Sum.elim_inl]
          by_cases hii : i.1 = k' - 1
          · have h1 : (⟨i.1, hi⟩ : Fin k').castSucc = i₀ := Fin.ext hii
            rw [h1, Function.update_self, cancelSubst_inl, ite_eq_left hii]
          · have h1 : (⟨i.1, hi⟩ : Fin k').castSucc ≠ i₀ := fun he ↦ hii (congrArg Fin.val he)
            rw [Function.update_of_ne h1, cancelSubst_inl, ite_eq_right hii]
            dsimp only [x₀]
            rw [Fin.snoc_castSucc]
        · have hi_last : i = Fin.last k' := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hi_last
          have hne : Fin.last k' ≠ i₀ := fun he ↦ by
            have := congrArg Fin.val he; simp only [Fin.val_last, i₀] at this; omega
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inl,
            Function.update_of_ne hne, x₀, Fin.snoc_last, map_zero]
      · by_cases hj : j.1 < ℓ'
        · have heq : j = (⟨j.1, hj⟩ : Fin ℓ').castSucc := rfl
          rw [heq, AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inr, Fin.snoc_castSucc,
            MvPolynomial.aeval_X, MvPolynomial.aeval_X, Sum.elim_inr]
          by_cases hjj : j.1 = ℓ' - 1
          · have h1 : (⟨j.1, hj⟩ : Fin ℓ').castSucc = j₀ := Fin.ext hjj
            rw [h1, Function.update_self, cancelSubst_inr, ite_eq_left hjj]
          · have h1 : (⟨j.1, hj⟩ : Fin ℓ').castSucc ≠ j₀ := fun he ↦ hjj (congrArg Fin.val he)
            rw [Function.update_of_ne h1, cancelSubst_inr, ite_eq_right hjj]
            dsimp only [y₀]
            rw [Fin.snoc_castSucc]
        · have hj_last : j = Fin.last ℓ' := Fin.ext (by simp only [Fin.val_last]; omega)
          subst hj_last
          have hne : Fin.last ℓ' ≠ j₀ := fun he ↦ by
            have := congrArg Fin.val he; simp only [Fin.val_last, j₀] at this; omega
          simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Sum.elim_inr,
            Function.update_of_ne hne, y₀, Fin.snoc_last, map_zero]
    rw [hsub t, hsub 0, neg_zero]
    exact hf.aeval_cancel_at i₀ j₀ x₀ y₀ t

/-- **Stembridge Basis Theorem (spanning, `SuperSchur.tex`, L298–300)**: over any commutative ring
`R`, the supersymmetric Schur polynomials `{superSchurPoly k ℓ R lam | lam.IsHookPartition k ℓ}`
span the `R`-module `supersymmetricSubmodule k ℓ R` of all supersymmetric polynomials. -/
theorem submodule_span_superSchurPoly_eq_isSupersymmetric (k ℓ : ℕ) (R : Type*) [CommRing R] :
    Submodule.span R
        (Set.range fun lam : {lam : YoungDiagram // lam.IsHookPartition k ℓ} ↦
          superSchurPoly k ℓ R lam.1) =
      supersymmetricSubmodule k ℓ R := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨lam, rfl⟩
    exact isSupersymmetric_superSchurPoly k ℓ R lam.1
  · intro f hf
    rw [mem_supersymmetricSubmodule_iff] at hf
    induction k generalizing ℓ with
    | zero =>
      let e : Fin 0 ⊕ Fin ℓ ≃ Fin ℓ := Equiv.emptySum (Fin 0) (Fin ℓ)
      let g : MvPolynomial (Fin ℓ) R := MvPolynomial.rename e f
      have hg : g.IsSymmetric := by
        intro τ
        have hcomp : (⇑τ ∘ ⇑e) = ⇑e ∘ ⇑(Equiv.sumCongr (Equiv.refl (Fin 0)) τ) := by
          ext (i | j)
          · exact Fin.elim0 i
          · rfl
        rw [MvPolynomial.rename_rename, hcomp, ← MvPolynomial.rename_rename, hf.rename_inr τ]
      have hfg : MvPolynomial.rename Sum.inr g = f := by
        have hcomp : (Sum.inr ∘ ⇑e : Fin 0 ⊕ Fin ℓ → Fin 0 ⊕ Fin ℓ) = id := by
          ext (i | j)
          · exact Fin.elim0 i
          · rfl
        rw [MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id_apply]
      rw [← hfg]
      have hmem : ∀ y ∈ Submodule.span R
          {TauCeti.diagramSchurPoly ℓ R μ | (μ : YoungDiagram) (_ : μ.colLen 0 ≤ ℓ)},
          MvPolynomial.rename Sum.inr y ∈ Submodule.span R
            (Set.range fun lam : {lam : YoungDiagram // lam.IsHookPartition 0 ℓ} ↦
              superSchurPoly 0 ℓ R lam.1) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem _ hmy =>
          obtain ⟨β, hβ, rfl⟩ := hmy
          refine Submodule.subset_span ⟨⟨hookGlue 0 ℓ ⊥ β, isHookPartition_hookGlue hβ⟩, ?_⟩
          have hgl := superSchurPoly_hookGlue_eq 0 ℓ R (by rw [YoungDiagram.colLen_bot]) hβ
          simp only [Finset.univ_eq_empty, Finset.prod_empty, TauCeti.diagramSchurPoly_bot, map_one,
            one_mul] at hgl
          dsimp only
          exact hgl
        | zero => simp
        | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
        | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
      exact hmem g (mem_span_diagramSchurPoly_of_isSymmetric hg)
    | succ k' ih =>
      cases ℓ with
      | zero =>
        let e : Fin (k' + 1) ⊕ Fin 0 ≃ Fin (k' + 1) := Equiv.sumEmpty (Fin (k' + 1)) (Fin 0)
        let g : MvPolynomial (Fin (k' + 1)) R := MvPolynomial.rename e f
        have hg : g.IsSymmetric := by
          intro π
          have hcomp : (⇑π ∘ ⇑e) = ⇑e ∘ ⇑(Equiv.sumCongr π (Equiv.refl (Fin 0))) := by
            ext (i | j)
            · rfl
            · exact Fin.elim0 j
          rw [MvPolynomial.rename_rename, hcomp, ← MvPolynomial.rename_rename, hf.rename_inl π]
        have hfg : MvPolynomial.rename Sum.inl g = f := by
          have hcomp : (Sum.inl ∘ ⇑e : Fin (k' + 1) ⊕ Fin 0 → Fin (k' + 1) ⊕ Fin 0) = id := by
            ext (i | j)
            · rfl
            · exact Fin.elim0 j
          rw [MvPolynomial.rename_rename, hcomp, MvPolynomial.rename_id_apply]
        rw [← hfg]
        have hmem : ∀ y ∈ Submodule.span R
            {TauCeti.diagramSchurPoly (k' + 1) R μ |
              (μ : YoungDiagram) (_ : μ.colLen 0 ≤ k' + 1)},
            MvPolynomial.rename Sum.inl y ∈ Submodule.span R
              (Set.range fun lam : {lam : YoungDiagram // lam.IsHookPartition (k' + 1) 0} ↦
                superSchurPoly (k' + 1) 0 R lam.1) := by
          intro y hy
          induction hy using Submodule.span_induction with
          | mem _ hmy =>
            obtain ⟨α, hα, rfl⟩ := hmy
            have hhook : α.IsHookPartition (k' + 1) 0 :=
              YoungDiagram.isHookPartition_iff_colLen_le.mpr hα
            refine Submodule.subset_span ⟨⟨α, hhook⟩, ?_⟩
            dsimp only
            exact superSchurPoly_zero_right (k' + 1) R α
          | zero => simp
          | add _ _ _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
          | smul r _ _ ih => rw [map_smul]; exact Submodule.smul_mem _ _ ih
        exact hmem g (mem_span_diagramSchurPoly_of_isSymmetric hg)
      | succ ℓ' =>
        let res := restrictLastAlgHom k' ℓ' R
        have hf₀ : res f ∈ Submodule.span R
            (Set.range fun lam : {lam : YoungDiagram // lam.IsHookPartition k' ℓ'} ↦
              superSchurPoly k' ℓ' R lam.1) :=
          ih ℓ' (isSupersymmetric_restrictLastAlgHom hf)
        have hex : ∀ x ∈ Submodule.span R
            (Set.range fun lam : {lam : YoungDiagram // lam.IsHookPartition k' ℓ'} ↦
              superSchurPoly k' ℓ' R lam.1),
            ∃ g ∈ Submodule.span R
              (Set.range fun lam :
                  {lam : YoungDiagram // lam.IsHookPartition (k' + 1) (ℓ' + 1)} ↦
                superSchurPoly (k' + 1) (ℓ' + 1) R lam.1), res g = x := by
          intro x hx
          induction hx using Submodule.span_induction with
          | mem _ hmx =>
            obtain ⟨lam, rfl⟩ := hmx
            have hhook : lam.1.IsHookPartition (k' + 1) (ℓ' + 1) :=
              lam.2.mono (Nat.le_succ _) (Nat.le_succ _)
            refine ⟨superSchurPoly (k' + 1) (ℓ' + 1) R lam.1,
              Submodule.subset_span ⟨⟨lam.1, hhook⟩, rfl⟩,
              restrictLastAlgHom_superSchurPoly k' ℓ' R lam.1⟩
          | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
          | add _ _ _ _ ih₁ ih₂ =>
            obtain ⟨g₁, hg₁, hres₁⟩ := ih₁
            obtain ⟨g₂, hg₂, hres₂⟩ := ih₂
            exact ⟨g₁ + g₂, Submodule.add_mem _ hg₁ hg₂, by rw [map_add, hres₁, hres₂]⟩
          | smul r _ _ ihx =>
            obtain ⟨g₁, hg₁, hres₁⟩ := ihx
            exact ⟨r • g₁, Submodule.smul_mem _ _ hg₁, by rw [map_smul, hres₁]⟩
        obtain ⟨g, hg_span, hg_res⟩ := hex (res f) hf₀
        have hg_super : IsSupersymmetric g := by
          have hg_sub : g ∈ supersymmetricSubmodule (k' + 1) (ℓ' + 1) R := by
            refine Submodule.span_le.mpr ?_ hg_span
            rintro _ ⟨lam, rfl⟩
            exact isSupersymmetric_superSchurPoly (k' + 1) (ℓ' + 1) R lam.1
          exact (mem_supersymmetricSubmodule_iff g).mp hg_sub
        let h := f - g
        have hh_super : IsSupersymmetric h :=
          (supersymmetricSubmodule (k' + 1) (ℓ' + 1) R).sub_mem hf hg_super
        have hh_res : res h = 0 := by rw [map_sub, sub_eq_zero, hg_res]
        have hh_cancel0 :
            MvPolynomial.aeval (cancelSubst (0 : MvPolynomial (Fin (k' + 1) ⊕ Fin (ℓ' + 1)) R)) h =
              0 := by
          let ι : Fin k' ⊕ Fin ℓ' → Fin (k' + 1) ⊕ Fin (ℓ' + 1) :=
            Sum.map Fin.castSucc Fin.castSucc
          have hcomp :
              (MvPolynomial.rename ι : MvPolynomial (Fin k' ⊕ Fin ℓ') R →ₐ[R]
                  MvPolynomial (Fin (k' + 1) ⊕ Fin (ℓ' + 1)) R).comp res =
                MvPolynomial.aeval
                  (cancelSubst (0 : MvPolynomial (Fin (k' + 1) ⊕ Fin (ℓ' + 1)) R)) := by
            refine MvPolynomial.algHom_ext fun v ↦ ?_
            rcases v with i | j
            · by_cases hi : i.1 < k'
              · have hi' : Fin.castSucc ⟨i.1, hi⟩ = i := rfl
                have hne : i.1 ≠ k' + 1 - 1 := by omega
                rw [AlgHom.comp_apply, MvPolynomial.aeval_X, cancelSubst_inl, ite_eq_right hne]
                dsimp only [res, restrictLastAlgHom]
                rw [MvPolynomial.aeval_X, ← hi', Sum.elim_inl, Fin.snoc_castSucc,
                  MvPolynomial.rename_X]
                change X (Sum.map Fin.castSucc Fin.castSucc (Sum.inl ⟨i.1, hi⟩)) = X (Sum.inl i)
                rw [Sum.map_inl, hi']
              · have hi_last : i = Fin.last k' := Fin.ext (by simp only [Fin.val_last]; omega)
                subst hi_last
                have heq : (Fin.last k').1 = k' + 1 - 1 := by simp [Fin.val_last]
                rw [AlgHom.comp_apply, MvPolynomial.aeval_X, cancelSubst_inl, ite_eq_left heq]
                simp [res, restrictLastAlgHom]
            · by_cases hj : j.1 < ℓ'
              · have hj' : Fin.castSucc ⟨j.1, hj⟩ = j := rfl
                have hne : j.1 ≠ ℓ' + 1 - 1 := by omega
                rw [AlgHom.comp_apply, MvPolynomial.aeval_X, cancelSubst_inr, ite_eq_right hne]
                dsimp only [res, restrictLastAlgHom]
                rw [MvPolynomial.aeval_X, ← hj', Sum.elim_inr, Fin.snoc_castSucc,
                  MvPolynomial.rename_X]
                change X (Sum.map Fin.castSucc Fin.castSucc (Sum.inr ⟨j.1, hj⟩)) = X (Sum.inr j)
                rw [Sum.map_inr, hj']
              · have hj_last : j = Fin.last ℓ' := Fin.ext (by simp only [Fin.val_last]; omega)
                subst hj_last
                have heq : (Fin.last ℓ').1 = ℓ' + 1 - 1 := by simp [Fin.val_last]
                rw [AlgHom.comp_apply, MvPolynomial.aeval_X, cancelSubst_inr, ite_eq_left heq]
                simp [res, restrictLastAlgHom]
          rw [← hcomp, AlgHom.comp_apply, hh_res, map_zero]
        obtain ⟨q, hq⟩ := prod_X_inl_add_X_inr_dvd_of_isSupersymmetric hh_super hh_cancel0
        let Δ : MvPolynomial (Fin (k' + 1) ⊕ Fin (ℓ' + 1)) R :=
          ∏ i : Fin (k' + 1), ∏ j : Fin (ℓ' + 1), (X (Sum.inl i) + X (Sum.inr j))
        have hΔ_reg : IsRegular Δ := by
          refine Finset.prod_induction _ (fun x ↦ IsRegular x)
            (fun _ _ ha hb ↦ ha.mul hb) isRegular_one fun i _ ↦ ?_
          refine Finset.prod_induction _ (fun x ↦ IsRegular x)
            (fun _ _ ha hb ↦ ha.mul hb) isRegular_one fun j _ ↦ ?_
          exact isRegular_X_inl_add_X_inr R i j
        have hΔ_left : ∀ π : Equiv.Perm (Fin (k' + 1)),
            MvPolynomial.rename (Equiv.sumCongr π (Equiv.refl (Fin (ℓ' + 1)))) Δ = Δ := by
          intro π
          simp only [Δ, map_prod, map_add, MvPolynomial.rename_X, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
          exact Equiv.prod_comp π
            (fun i ↦ ∏ j : Fin (ℓ' + 1), (X (Sum.inl i) + X (Sum.inr j)))
        have hΔ_right : ∀ τ : Equiv.Perm (Fin (ℓ' + 1)),
            MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin (k' + 1))) τ) Δ = Δ := by
          intro τ
          simp only [Δ, map_prod, map_add, MvPolynomial.rename_X, Equiv.sumCongr_apply,
            Sum.map_inl, Sum.map_inr, Equiv.refl_apply]
          exact Finset.prod_congr rfl fun i _ ↦
            Equiv.prod_comp τ (fun j ↦ (X (Sum.inl i) + X (Sum.inr j)))
        have hq_left : ∀ π : Equiv.Perm (Fin (k' + 1)),
            MvPolynomial.rename (Equiv.sumCongr π (Equiv.refl (Fin (ℓ' + 1)))) q = q := by
          intro π
          refine hΔ_reg.left ?_
          calc Δ * MvPolynomial.rename (Equiv.sumCongr π (Equiv.refl (Fin (ℓ' + 1)))) q
              = MvPolynomial.rename (Equiv.sumCongr π (Equiv.refl (Fin (ℓ' + 1)))) (Δ * q) := by
                rw [map_mul, hΔ_left π]
            _ = h := by rw [← hq, hh_super.rename_inl π]
            _ = Δ * q := hq
        have hq_right : ∀ τ : Equiv.Perm (Fin (ℓ' + 1)),
            MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin (k' + 1))) τ) q = q := by
          intro τ
          refine hΔ_reg.left ?_
          calc Δ * MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin (k' + 1))) τ) q
              = MvPolynomial.rename (Equiv.sumCongr (Equiv.refl (Fin (k' + 1))) τ) (Δ * q) := by
                rw [map_mul, hΔ_right τ]
            _ = h := by rw [← hq, hh_super.rename_inr τ]
            _ = Δ * q := hq
        have hq_span := mem_span_rename_schur_mul_schur_of_biSymmetric hq_left hq_right
        have hh_span : h ∈ Submodule.span R
            (Set.range fun lam : {lam : YoungDiagram // lam.IsHookPartition (k' + 1) (ℓ' + 1)} ↦
              superSchurPoly (k' + 1) (ℓ' + 1) R lam.1) := by
          have hmul : ∀ y ∈ Submodule.span R
              {MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly (k' + 1) R α) *
                  MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly (ℓ' + 1) R β) |
                (α : YoungDiagram) (β : YoungDiagram)
                  (_ : α.colLen 0 ≤ k' + 1) (_ : β.colLen 0 ≤ ℓ' + 1)},
              Δ * y ∈ Submodule.span R
                (Set.range fun lam :
                    {lam : YoungDiagram // lam.IsHookPartition (k' + 1) (ℓ' + 1)} ↦
                  superSchurPoly (k' + 1) (ℓ' + 1) R lam.1) := by
            intro y hy
            induction hy using Submodule.span_induction with
            | mem _ hmy =>
              obtain ⟨α, β, hα, hβ, rfl⟩ := hmy
              refine Submodule.subset_span
                ⟨⟨hookGlue (k' + 1) (ℓ' + 1) α β, isHookPartition_hookGlue hβ⟩, ?_⟩
              dsimp only
              rw [superSchurPoly_hookGlue_eq (k' + 1) (ℓ' + 1) R hα hβ]
              ring
            | zero => simp
            | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
            | smul r _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
          rw [hq]
          exact hmul q hq_span
        have hf_eq : f = g + h := (add_sub_cancel g f).symm
        rw [hf_eq]
        exact Submodule.add_mem _ hg_span hh_span

/-- **The Stembridge Basis Theorem (`SuperSchur.tex`, L298–300)**: over any commutative ring `R`,
the supersymmetric Schur polynomials `{S_λ(x, y) | λ ∈ H(k, ℓ)}` form an `R`-linear basis for the
ring `supersymmetricSubalgebra k ℓ R` of supersymmetric polynomials in `x` and `y`. -/
noncomputable def supersymmetricBasis (k ℓ : ℕ) (R : Type*) [CommRing R] :
    Module.Basis {lam : YoungDiagram // lam.IsHookPartition k ℓ} R
      (supersymmetricSubalgebra k ℓ R) :=
  Module.Basis.mk
    (v := fun lam ↦ ⟨superSchurPoly k ℓ R lam.1, isSupersymmetric_superSchurPoly k ℓ R lam.1⟩)
    ((linearIndependent_superSchurPoly_of_isHookPartition_graded k ℓ R).of_comp
      (supersymmetricSubmodule k ℓ R).subtype)
    (by
      rintro ⟨f, hf⟩ -
      have hf' : f ∈ Submodule.span R
          (Set.range fun lam : {lam : YoungDiagram // lam.IsHookPartition k ℓ} ↦
            superSchurPoly k ℓ R lam.1) := by
        rw [submodule_span_superSchurPoly_eq_isSupersymmetric]
        exact hf
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hf' ⊢
      obtain ⟨c, hc⟩ := hf'
      refine ⟨c, Subtype.ext ?_⟩
      change ((c.sum fun i a ↦ a • (⟨superSchurPoly k ℓ R i.1,
        isSupersymmetric_superSchurPoly k ℓ R i.1⟩ :
          supersymmetricSubalgebra k ℓ R) : supersymmetricSubalgebra k ℓ R) :
          MvPolynomial (Fin k ⊕ Fin ℓ) R) = f
      rw [← hc]
      simp only [Finsupp.sum]
      classical
      have hsum_coe : ∀ s : Finset {lam : YoungDiagram // lam.IsHookPartition k ℓ},
          ((∑ x ∈ s, c x • (⟨superSchurPoly k ℓ R x.1,
              isSupersymmetric_superSchurPoly k ℓ R x.1⟩ :
            supersymmetricSubalgebra k ℓ R) : supersymmetricSubalgebra k ℓ R) :
            MvPolynomial (Fin k ⊕ Fin ℓ) R) =
            ∑ x ∈ s, c x • superSchurPoly k ℓ R x.1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih => simp [Finset.sum_insert hx, ih]
      exact hsum_coe c.support)

/-- Evaluating the Stembridge basis at `lam` yields `superSchurPoly k ℓ R lam.1`. -/
@[simp]
theorem supersymmetricBasis_apply (k ℓ : ℕ) (R : Type*) [CommRing R]
    (lam : {lam : YoungDiagram // lam.IsHookPartition k ℓ}) :
    ((supersymmetricBasis k ℓ R lam : supersymmetricSubalgebra k ℓ R) :
        MvPolynomial (Fin k ⊕ Fin ℓ) R) =
      superSchurPoly k ℓ R lam.1 := by
  rw [supersymmetricBasis, Module.Basis.mk_apply]

end Papers.arxiv_2507_22528
