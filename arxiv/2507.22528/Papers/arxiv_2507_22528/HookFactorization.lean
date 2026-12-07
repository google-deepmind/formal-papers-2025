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

import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.OfRowLens
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.DualJacobiTrudi
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.JacobiTrudi

/-!
# Berele–Regev Rectangle Factorization for Hook-Glued Young Diagrams

This module defines the hook-gluing operation `hookGlue k ℓ α β` around a `k × ℓ` rectangle and
proves the Berele–Regev rectangle factorization theorem (`superSchurPoly_hookGlue_eq`) over any
commutative ring `R`, used in `StembridgeBasis.lean` to prove the Stembridge Basis Theorem.

## Main declarations

* `hookGlue`, `isHookPartition_hookGlue`: hook gluing of `α` (`α.colLen 0 ≤ k`) and `β`
  (`β.colLen 0 ≤ ℓ`) around the `k × ℓ` rectangle.
* `superSchurPoly_hookGlue_eq`:
  `S_{hookGlue k ℓ α β}(x, y) = (∏ i, ∏ j, (x_i + y_j)) * s_α(x) * s_β(y)`.
-/

public section

namespace Papers.arxiv_2507_22528

open Finset MvPolynomial TauCeti

/-! ### Hook-gluing of Young diagrams and Berele–Regev rectangle factorization -/

private def hookGlueRowLens (k ℓ : ℕ) (α β : YoungDiagram) : Fin (k + β.rowLen 0) → ℕ :=
  fun i ↦ if i.1 < k then ℓ + α.rowLen i.1 else min ℓ (β.transpose.rowLen (i.1 - k))

private lemma hookGlueRowLens_antitone (k ℓ : ℕ) (α β : YoungDiagram) :
    Antitone (hookGlueRowLens k ℓ α β) := by
  intro i j hij
  dsimp only [hookGlueRowLens]
  split_ifs with hi hj hj
  · exact Nat.add_le_add_left (α.rowLen_anti i.1 j.1 hij) ℓ
  · omega
  · exact (min_le_left _ _).trans (Nat.le_add_right ℓ _)
  · exact min_le_min_left ℓ (β.transpose.rowLen_anti _ _ (Nat.sub_le_sub_right hij k))

/-- Glue Young diagrams `α` and `β` around the `k × ℓ` rectangle: row `i < k` has length
`ℓ + α.rowLen i`, and row `i ≥ k` has length `min ℓ (β.transpose.rowLen (i - k))` (which equals
`β.transpose.rowLen (i - k)` whenever `β.colLen 0 ≤ ℓ`). -/
def hookGlue (k ℓ : ℕ) (α β : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (hookGlueRowLens k ℓ α β) (hookGlueRowLens_antitone k ℓ α β)

private lemma rowLen_hookGlue_lt {k ℓ : ℕ} {α β : YoungDiagram} {i : ℕ} (hi : i < k) :
    (hookGlue k ℓ α β).rowLen i = ℓ + α.rowLen i := by
  have hi' : i < k + β.rowLen 0 := lt_of_lt_of_le hi (Nat.le_add_right _ _)
  rw [hookGlue, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hi'⟩]
  simp [hookGlueRowLens, hi]

private lemma rowLen_hookGlue_ge {k ℓ : ℕ} {α β : YoungDiagram} {i : ℕ}
    (hi : k ≤ i) (hβ : β.colLen 0 ≤ ℓ) :
    (hookGlue k ℓ α β).rowLen i = β.transpose.rowLen (i - k) := by
  by_cases hlt : i < k + β.rowLen 0
  · rw [hookGlue, YoungDiagram.rowLen_ofRowLensFin _ _ ⟨i, hlt⟩]
    simp only [hookGlueRowLens, not_lt.mpr hi, ↓reduceIte]
    refine min_eq_right ((β.transpose.rowLen_anti 0 (i - k) (Nat.zero_le _)).trans ?_)
    rwa [YoungDiagram.rowLen_transpose]
  · have hle : k + β.rowLen 0 ≤ i := not_lt.mp hlt
    rw [hookGlue, YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ hle]
    symm
    exact YoungDiagram.rowLen_eq_zero_of_colLen_le (by rw [YoungDiagram.colLen_transpose]; omega)

private lemma colLen_hookGlue_le (k ℓ : ℕ) (α β : YoungDiagram) :
    (hookGlue k ℓ α β).colLen 0 ≤ k + β.rowLen 0 :=
  YoungDiagram.colLen_zero_ofRowLensFin_le _ _

/-- Any glued diagram `hookGlue k ℓ α β` with `β.colLen 0 ≤ ℓ` lies in the `(k, ℓ)`-hook. -/
theorem isHookPartition_hookGlue {k ℓ : ℕ} {α β : YoungDiagram} (hβ : β.colLen 0 ≤ ℓ) :
    (hookGlue k ℓ α β).IsHookPartition k ℓ := by
  rw [YoungDiagram.isHookPartition_iff, rowLen_hookGlue_ge le_rfl hβ, Nat.sub_self,
    YoungDiagram.rowLen_transpose]
  exact hβ

private lemma superHsymm_zero_right (k : ℕ) (R : Type*) [CommRing R] (m : ℤ) :
    superHsymm k 0 R m = MvPolynomial.rename Sum.inl (TauCeti.hsymmInt (Fin k) R m) := by
  by_cases hm : 0 ≤ m
  · rw [superHsymm_def, ite_eq_left hm, TauCeti.hsymmInt_of_nonneg hm]
    have hmem : (m.toNat, 0) ∈ Finset.antidiagonal m.toNat := Finset.mem_antidiagonal.mpr rfl
    rw [Finset.sum_eq_single_of_mem (m.toNat, 0) hmem]
    · simp
    · rintro ⟨a, b⟩ hab hne
      have hb0 : b ≠ 0 := fun hb ↦
        hne (Prod.ext (by have := Finset.mem_antidiagonal.mp hab; omega) hb)
      have he0 : MvPolynomial.esymm (Fin 0) R b = 0 := by
        rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]
      simp [he0]
  · have hlt : m < 0 := not_le.mp hm
    rw [superHsymm_of_neg k 0 R hlt, TauCeti.hsymmInt_of_neg hlt, map_zero]

private lemma superHsymm_succ_right (k ℓ : ℕ) (R : Type*) [CommRing R] (m : ℤ) :
    superHsymm k (ℓ + 1) R m =
      MvPolynomial.rename (Sum.map id Fin.castSucc) (superHsymm k ℓ R m) +
        X (Sum.inr (Fin.last ℓ)) *
          MvPolynomial.rename (Sum.map id Fin.castSucc) (superHsymm k ℓ R (m - 1)) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hm
    subst hn
    have hseries :
        PowerSeries.mk (fun r ↦ superHsymm k (ℓ + 1) R r) =
          PowerSeries.mk (fun r ↦
              MvPolynomial.rename (Sum.map id Fin.castSucc) (superHsymm k ℓ R r)) *
            (1 + PowerSeries.C (X (Sum.inr (Fin.last ℓ)) :
              MvPolynomial (Fin k ⊕ Fin (ℓ + 1)) R) * PowerSeries.X) := by
      have hes : ∀ (σ : Type) [Fintype σ] (f : σ → MvPolynomial (Fin k ⊕ Fin (ℓ + 1)) R),
          PowerSeries.mk (fun r ↦ MvPolynomial.aeval f (MvPolynomial.esymm σ R r)) =
            ∏ i : σ, (1 + PowerSeries.C (f i) * PowerSeries.X) := by
        intro σ _ f
        have h := congrArg (PowerSeries.map (MvPolynomial.aeval f).toRingHom)
          (TauCeti.mk_esymm_eq_prod_one_add_X (σ := σ) (R := R))
        have hmap : PowerSeries.map (MvPolynomial.aeval f).toRingHom
            (PowerSeries.mk fun n ↦ MvPolynomial.esymm σ R n) =
            PowerSeries.mk fun r ↦ MvPolynomial.aeval f (MvPolynomial.esymm σ R r) :=
          PowerSeries.ext fun n ↦ by simp
        rw [hmap] at h
        simpa [map_prod, map_add, map_one, map_mul, PowerSeries.map_C] using h
      have hH_succ :
          PowerSeries.mk (fun r ↦ superHsymm k (ℓ + 1) R r) =
            PowerSeries.mk (fun r ↦ MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin k) R r)) *
              PowerSeries.mk (fun r ↦
                MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin (ℓ + 1)) R r)) := by
        refine PowerSeries.ext fun r ↦ ?_
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, superHsymm_def,
          ite_eq_left (Int.natCast_nonneg r), Int.toNat_natCast]
        simp only [PowerSeries.coeff_mk]
      have hH_prev :
          PowerSeries.mk (fun r ↦
              MvPolynomial.rename (Sum.map id Fin.castSucc) (superHsymm k ℓ R r)) =
            PowerSeries.mk (fun r ↦ MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin k) R r)) *
              PowerSeries.mk (fun r ↦
                MvPolynomial.rename (Sum.inr ∘ Fin.castSucc) (MvPolynomial.esymm (Fin ℓ) R r)) := by
        refine PowerSeries.ext fun r ↦ ?_
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, superHsymm_def,
          ite_eq_left (Int.natCast_nonneg r), Int.toNat_natCast, map_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [PowerSeries.coeff_mk, map_mul, MvPolynomial.rename_rename]
        rfl
      have hE_succ :
          PowerSeries.mk (fun r ↦
              MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin (ℓ + 1)) R r)) =
            PowerSeries.mk (fun r ↦
                MvPolynomial.rename (Sum.inr ∘ Fin.castSucc) (MvPolynomial.esymm (Fin ℓ) R r)) *
              (1 + PowerSeries.C (X (Sum.inr (Fin.last ℓ)) :
                MvPolynomial (Fin k ⊕ Fin (ℓ + 1)) R) * PowerSeries.X) := by
        have h1 := hes (Fin (ℓ + 1)) (fun j ↦ X (Sum.inr j))
        have h2 := hes (Fin ℓ) (fun j ↦ X (Sum.inr j.castSucc))
        have heq1 : (fun r ↦ MvPolynomial.aeval (fun j : Fin (ℓ + 1) ↦
              (X (Sum.inr j) : MvPolynomial (Fin k ⊕ Fin (ℓ + 1)) R))
            (MvPolynomial.esymm (Fin (ℓ + 1)) R r)) =
            fun r ↦ MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin (ℓ + 1)) R r) := by
          funext r; rw [MvPolynomial.rename_eq_aeval]; rfl
        have heq2 : (fun r ↦ MvPolynomial.aeval (fun j : Fin ℓ ↦
              (X (Sum.inr j.castSucc) : MvPolynomial (Fin k ⊕ Fin (ℓ + 1)) R))
            (MvPolynomial.esymm (Fin ℓ) R r)) =
            fun r ↦ MvPolynomial.rename (Sum.inr ∘ Fin.castSucc)
              (MvPolynomial.esymm (Fin ℓ) R r) := by
          funext r; rw [MvPolynomial.rename_eq_aeval]; rfl
        rw [heq1] at h1
        rw [heq2] at h2
        rw [h1, Fin.prod_univ_castSucc, ← h2]
      rw [hH_succ, hH_prev, hE_succ, mul_assoc]
    have hc := congrArg (PowerSeries.coeff n) hseries
    rw [PowerSeries.coeff_mk, mul_add, mul_one, map_add, PowerSeries.coeff_mk,
      mul_left_comm, PowerSeries.coeff_C_mul] at hc
    cases n with
    | zero =>
      rw [PowerSeries.coeff_zero_mul_X, mul_zero, add_zero] at hc
      simpa using hc
    | succ m' =>
      rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk] at hc
      simpa [Nat.cast_add] using hc
  · have hlt : m < 0 := not_le.mp hm
    rw [superHsymm_of_neg k (ℓ + 1) R hlt, superHsymm_of_neg k ℓ R hlt,
      superHsymm_of_neg k ℓ R (by omega), map_zero, mul_zero, add_zero]

private lemma strictAnti_perm_of_injective {k : ℕ} {b : Fin k → ℕ} (hb : Function.Injective b) :
    ∃ σ : Equiv.Perm (Fin k), StrictAnti (b ∘ σ) := by
  let S : Finset ℕ := Finset.univ.image b
  have hcard : S.card = k := (Finset.card_image_of_injective _ hb).trans (Fintype.card_fin k)
  let e : Fin k ≃o S := S.orderIsoOfFin hcard
  let f : Fin k ≃ S :=
    Equiv.ofBijective (fun i ↦ ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ hb (congrArg Subtype.val h), fun ⟨y, hy⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨i, rfl⟩⟩
  refine ⟨Fin.revPerm.trans (e.toEquiv.trans f.symm), fun i j hij ↦ ?_⟩
  have hrev : Fin.revPerm j < Fin.revPerm i := Fin.rev_lt_rev.mpr hij
  have he : (e (Fin.revPerm j) : ℕ) < (e (Fin.revPerm i) : ℕ) := e.strictMono hrev
  change b (f.symm (e (Fin.revPerm j))) < b (f.symm (e (Fin.revPerm i)))
  have hfb (s : S) : b (f.symm s) = s.1 := congrArg Subtype.val (f.apply_symm_apply s)
  rwa [hfb, hfb]

private lemma det_superHsymm_topLeft_zero (k : ℕ) (η : Fin k → ℕ) :
    (Matrix.of fun i j : Fin k ↦
        superHsymm k 0 ℤ ((η i : ℤ) - (i : ℕ) + (j : ℕ))).det *
      MvPolynomial.rename Sum.inl (TauCeti.alternant (Fin k) ℤ fun j ↦ k - 1 - (j : ℕ)) =
    MvPolynomial.rename Sum.inl
      (TauCeti.alternant (Fin k) ℤ fun j ↦ η j + (k - 1 - (j : ℕ))) := by
  simp only [superHsymm_zero_right]
  have hdet :
      (Matrix.of fun i j : Fin k ↦
          MvPolynomial.rename (Sum.inl : Fin k → Fin k ⊕ Fin 0)
            (TauCeti.hsymmInt (Fin k) ℤ ((η i : ℤ) - (i : ℕ) + (j : ℕ)))).det =
        MvPolynomial.rename Sum.inl
          (Matrix.of fun i j : Fin k ↦
            TauCeti.hsymmInt (Fin k) ℤ ((η i : ℤ) - (i : ℕ) + (j : ℕ))).det :=
    (AlgHom.map_det (MvPolynomial.rename (Sum.inl : Fin k → Fin k ⊕ Fin 0) :
      MvPolynomial (Fin k) ℤ →ₐ[ℤ] MvPolynomial (Fin k ⊕ Fin 0) ℤ) _).symm
  rw [hdet, ← map_mul]
  congr 1
  let b : Fin k → ℕ := fun i ↦ η i + (k - 1 - (i : ℕ))
  by_cases hb : Function.Injective b
  · obtain ⟨σ, hanti⟩ := strictAnti_perm_of_injective hb
    obtain ⟨μ, hμk, hμ⟩ := YoungDiagram.exists_eq_betaNumber_of_strictAnti hanti
    have hrow_eq :
        (Matrix.of fun i j : Fin k ↦
          TauCeti.hsymmInt (Fin k) ℤ ((η (σ i) : ℤ) - (σ i : ℕ) + (j : ℕ))) =
        Matrix.of fun i j : Fin k ↦
          TauCeti.hsymmInt (Fin k) ℤ ((μ.rowLen i.1 : ℤ) - (i : ℕ) + (j : ℕ)) := by
      ext i j
      simp only [Matrix.of_apply]
      have hi := hμ i
      simp only [YoungDiagram.betaNumber_def, Function.comp_apply, b] at hi
      have h1 : (μ.rowLen i.1 : ℤ) - (i : ℕ) = (η (σ i) : ℤ) - (σ i : ℕ) := by
        have := i.isLt; have := (σ i).isLt; omega
      rw [h1]
    have hperm_det :
        (Matrix.of fun i j : Fin k ↦
            TauCeti.hsymmInt (Fin k) ℤ ((η i : ℤ) - (i : ℕ) + (j : ℕ))).det =
          (Equiv.Perm.sign σ : ℤ) *
            (Matrix.of fun i j : Fin k ↦
              TauCeti.hsymmInt (Fin k) ℤ ((μ.rowLen i.1 : ℤ) - (i : ℕ) + (j : ℕ))).det := by
      have hdp := Matrix.det_permute σ (Matrix.of fun i j : Fin k ↦
        TauCeti.hsymmInt (Fin k) ℤ ((η i : ℤ) - (i : ℕ) + (j : ℕ)))
      have hsub :
          (Matrix.of fun i j : Fin k ↦
              TauCeti.hsymmInt (Fin k) ℤ ((η i : ℤ) - (i : ℕ) + (j : ℕ))).submatrix σ id =
            Matrix.of fun i j : Fin k ↦
              TauCeti.hsymmInt (Fin k) ℤ ((η (σ i) : ℤ) - (σ i : ℕ) + (j : ℕ)) := rfl
      rw [hsub, hrow_eq] at hdp
      rw [hdp, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, ← sq, Int.units_sq,
        Units.val_one, Int.cast_one, one_mul]
    have hschur := TauCeti.diagramSchurPoly_eq_det_hsymmInt (R := ℤ) k μ hμk
    have hbi := TauCeti.diagramSchurPoly_mul_alternant (R := ℤ) k μ hμk
    have halt : TauCeti.alternant (Fin k) ℤ (b ∘ σ) =
        Equiv.Perm.sign σ • TauCeti.alternant (Fin k) ℤ b :=
      TauCeti.alternant_comp_perm σ b
    have hβ : (fun j : Fin k ↦ μ.betaNumber k j.1) = b ∘ σ := funext hμ
    rw [hβ, halt] at hbi
    rw [hperm_det, ← hschur, mul_assoc, hbi, Units.smul_def, zsmul_eq_mul, ← mul_assoc,
      ← Int.cast_mul, ← Units.val_mul, ← sq, Int.units_sq,
      Units.val_one, Int.cast_one, one_mul]
  · rw [TauCeti.alternant_eq_zero_of_not_injective hb]
    simp only [Function.Injective, not_forall] at hb
    obtain ⟨i₁, i₂, heq, hne⟩ := hb
    have hzero : (Matrix.of fun i j : Fin k ↦
        TauCeti.hsymmInt (Fin k) ℤ ((η i : ℤ) - (i : ℕ) + (j : ℕ))).det = 0 := by
      refine Matrix.det_zero_of_row_eq hne (funext fun j ↦ ?_)
      simp only [Matrix.of_apply]
      have h1 : (η i₁ : ℤ) - (i₁ : ℕ) = (η i₂ : ℤ) - (i₂ : ℕ) := by
        dsimp only [b] at heq
        have := i₁.isLt; have := i₂.isLt; omega
      rw [h1]
    rw [hzero, zero_mul]

private lemma prod_X_inl_add_eq_sum_esymm {k ℓ : ℕ}
    (z : MvPolynomial (Fin k ⊕ Fin ℓ) ℤ) :
    (∏ i : Fin k, (X (Sum.inl i) + z)) =
      ∑ r ∈ Finset.range (k + 1),
        z ^ (k - r) * MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) ℤ r) := by
  rw [Finset.prod_add]
  simp only [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_univ, Fintype.card_fin]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.powerset (Finset.univ : Finset (Fin k)))
    (t := Finset.range (k + 1)) (g := Finset.card)
    (fun T hT ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      have := Finset.card_le_card (Finset.mem_powerset.mp hT)
      simpa using this)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hfilt : (Finset.powerset (Finset.univ : Finset (Fin k))).filter (fun T ↦ T.card = r) =
      Finset.powersetCard r Finset.univ := by ext T; simp
  rw [hfilt, MvPolynomial.esymm, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [(Finset.mem_powersetCard.mp hT).2, map_prod, mul_comm]
  simp [MvPolynomial.rename_X]

private lemma det_superHsymm_topLeft_succ_expand (k ℓ' : ℕ) (η : Fin k → ℕ) :
    (Matrix.of fun i j : Fin k ↦
        superHsymm k (ℓ' + 1) ℤ (((ℓ' + 1 : ℕ) : ℤ) + (η i : ℤ) - (i : ℕ) + (j : ℕ))).det =
      ∑ g : Fin k → Bool,
        (X (Sum.inr (Fin.last ℓ')) : MvPolynomial (Fin k ⊕ Fin (ℓ' + 1)) ℤ) ^
            (Finset.univ.filter fun i : Fin k ↦ g i = true).card *
          MvPolynomial.rename (Sum.map id Fin.castSucc) (Matrix.of fun i j : Fin k ↦
            superHsymm k ℓ' ℤ
              ((ℓ' : ℤ) + ((η i + if g i then 0 else 1 : ℕ) : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  let ι : Fin k ⊕ Fin ℓ' → Fin k ⊕ Fin (ℓ' + 1) := Sum.map id Fin.castSucc
  let z : MvPolynomial (Fin k ⊕ Fin (ℓ' + 1)) ℤ := X (Sum.inr (Fin.last ℓ'))
  let row0 : Fin k → Fin k → MvPolynomial (Fin k ⊕ Fin (ℓ' + 1)) ℤ :=
    fun i j ↦ MvPolynomial.rename ι
      (superHsymm k ℓ' ℤ ((ℓ' : ℤ) + (η i + 1 : ℕ) - (i : ℕ) + (j : ℕ)))
  let row1 : Fin k → Fin k → MvPolynomial (Fin k ⊕ Fin (ℓ' + 1)) ℤ :=
    fun i j ↦ MvPolynomial.rename ι
      (superHsymm k ℓ' ℤ ((ℓ' : ℤ) + (η i : ℕ) - (i : ℕ) + (j : ℕ)))
  have hmat_eq :
      (Matrix.of fun i j : Fin k ↦
          superHsymm k (ℓ' + 1) ℤ (((ℓ' + 1 : ℕ) : ℤ) + (η i : ℤ) - (i : ℕ) + (j : ℕ))) =
        Matrix.of fun i j : Fin k ↦ row0 i j + z * row1 i j := by
    ext i j
    simp only [Matrix.of_apply, row0, row1, z, ι]
    rw [superHsymm_succ_right]
    have h0 : (((ℓ' + 1 : ℕ) : ℤ) + (η i : ℤ) - (i : ℕ) + (j : ℕ)) =
        (ℓ' : ℤ) + ((η i + 1 : ℕ) : ℤ) - (i : ℕ) + (j : ℕ) := by omega
    have h1 : (((ℓ' + 1 : ℕ) : ℤ) + (η i : ℤ) - (i : ℕ) + (j : ℕ) - 1) =
        (ℓ' : ℤ) + (η i : ℤ) - (i : ℕ) + (j : ℕ) := by omega
    rw [h1, h0]
  rw [hmat_eq]
  have hml := (Matrix.detRowAlternating (R := MvPolynomial (Fin k ⊕ Fin (ℓ' + 1)) ℤ)
    (n := Fin k)).toMultilinearMap.map_sum_finset
      (fun i (b : Bool) ↦ if b then (fun j ↦ z * row1 i j) else row0 i)
      (fun _ : Fin k ↦ (Finset.univ : Finset Bool))
  have hrow_sum : (fun i : Fin k ↦ ∑ b : Bool, if b then (fun j ↦ z * row1 i j) else row0 i) =
      (Matrix.of fun i j : Fin k ↦ row0 i j + z * row1 i j) := by
    ext i j; simp [add_comm]
  change Matrix.detRowAlternating (Matrix.of fun i j : Fin k ↦ row0 i j + z * row1 i j) = _
  rw [← hrow_sum]
  simp only [AlternatingMap.coe_multilinearMap] at hml
  rw [hml, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hscal :
      (Matrix.of fun i j : Fin k ↦ (if g i then (fun j ↦ z * row1 i j) else row0 i) j) =
        Matrix.diagonal (fun i : Fin k ↦ if g i then z else 1) *
          Matrix.of fun i j : Fin k ↦ MvPolynomial.rename ι (superHsymm k ℓ' ℤ
            ((ℓ' : ℤ) + ((η i + if g i then 0 else 1 : ℕ) : ℤ) - (i : ℕ) + (j : ℕ))) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul]
    cases hg : g i <;> simp [row0, row1]
  change (Matrix.of fun i j : Fin k ↦
    (if g i then (fun j ↦ z * row1 i j) else row0 i) j).det = _
  rw [hscal, Matrix.det_mul, Matrix.det_diagonal, AlgHom.map_det (MvPolynomial.rename ι :
    MvPolynomial (Fin k ⊕ Fin ℓ') ℤ →ₐ[ℤ] MvPolynomial (Fin k ⊕ Fin (ℓ' + 1)) ℤ)]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ)
    (p := fun i : Fin k ↦ g i = true)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ g i = true), (if g i then z else 1) =
      z ^ (Finset.univ.filter fun i : Fin k ↦ g i = true).card :=
    Finset.prod_eq_pow_card fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ g i = true), (if g i then z else 1) =
      1 := Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
  rw [h1, h2, mul_one]

private lemma det_superHsymm_topLeft (k ℓ : ℕ) (η : Fin k → ℕ) :
    (Matrix.of fun i j : Fin k ↦
        superHsymm k ℓ ℤ ((ℓ : ℤ) + (η i : ℤ) - (i : ℕ) + (j : ℕ))).det *
      MvPolynomial.rename Sum.inl (TauCeti.alternant (Fin k) ℤ fun j ↦ k - 1 - (j : ℕ)) =
    (∏ i : Fin k, ∏ j : Fin ℓ, (X (Sum.inl i) + X (Sum.inr j))) *
      MvPolynomial.rename Sum.inl
        (TauCeti.alternant (Fin k) ℤ fun j ↦ η j + (k - 1 - (j : ℕ))) := by
  induction ℓ generalizing η with
  | zero =>
    simpa only [Nat.cast_zero, zero_add, Finset.univ_eq_empty, Finset.prod_empty,
      Finset.prod_const_one, one_mul] using det_superHsymm_topLeft_zero k η
  | succ ℓ' ih =>
    let ι : Fin k ⊕ Fin ℓ' → Fin k ⊕ Fin (ℓ' + 1) := Sum.map id Fin.castSucc
    let z : MvPolynomial (Fin k ⊕ Fin (ℓ' + 1)) ℤ := X (Sum.inr (Fin.last ℓ'))
    have hι_inl : MvPolynomial.rename ι (MvPolynomial.rename Sum.inl
        (TauCeti.alternant (Fin k) ℤ fun j ↦ k - 1 - (j : ℕ))) =
        MvPolynomial.rename Sum.inl (TauCeti.alternant (Fin k) ℤ fun j ↦ k - 1 - (j : ℕ)) := by
      rw [MvPolynomial.rename_rename]; rfl
    rw [det_superHsymm_topLeft_succ_expand k ℓ' η, Finset.sum_mul]
    have hterm : ∀ g : Fin k → Bool,
        z ^ (Finset.univ.filter fun i : Fin k ↦ g i = true).card *
          MvPolynomial.rename ι (Matrix.of fun i j : Fin k ↦
            superHsymm k ℓ' ℤ
              ((ℓ' : ℤ) + ((η i + if g i then 0 else 1 : ℕ) : ℤ) - (i : ℕ) + (j : ℕ))).det *
          MvPolynomial.rename Sum.inl (TauCeti.alternant (Fin k) ℤ fun j ↦ k - 1 - (j : ℕ)) =
        (∏ i : Fin k, ∏ j : Fin ℓ', (X (Sum.inl i) + X (Sum.inr j.castSucc))) *
          (z ^ (Finset.univ.filter fun i : Fin k ↦ g i = true).card *
            MvPolynomial.rename Sum.inl (TauCeti.alternant (Fin k) ℤ fun j ↦
              (η j + (k - 1 - (j : ℕ))) + if g j = false then 1 else 0)) := by
      intro g
      rw [mul_assoc, ← hι_inl, ← map_mul, ih (fun i ↦ η i + if g i then 0 else 1), map_mul]
      have hP : MvPolynomial.rename ι (∏ i : Fin k, ∏ j : Fin ℓ',
            (X (Sum.inl i) + X (Sum.inr j) : MvPolynomial (Fin k ⊕ Fin ℓ') ℤ)) =
          ∏ i : Fin k, ∏ j : Fin ℓ', (X (Sum.inl i) + X (Sum.inr j.castSucc)) := by
        simp [map_prod, map_add, MvPolynomial.rename_X, ι]
      have hA : MvPolynomial.rename ι (MvPolynomial.rename Sum.inl
            (TauCeti.alternant (Fin k) ℤ fun j ↦
              (η j + if g j then 0 else 1) + (k - 1 - (j : ℕ)))) =
          MvPolynomial.rename Sum.inl (TauCeti.alternant (Fin k) ℤ fun j ↦
            (η j + (k - 1 - (j : ℕ))) + if g j = false then 1 else 0) := by
        rw [MvPolynomial.rename_rename]
        have hcomp : ι ∘ (Sum.inl : Fin k → Fin k ⊕ Fin ℓ') = Sum.inl := rfl
        rw [hcomp]
        congr 2
        funext j
        cases hg : g j <;> simp
        omega
      rw [hP, hA]
      ring
    rw [Finset.sum_congr rfl fun g _ ↦ hterm g, ← Finset.mul_sum]
    let eBool : (Fin k → Bool) ≃ Finset (Fin k) :=
      { toFun := fun g ↦ Finset.univ.filter fun i ↦ g i = false
        invFun := fun T i ↦ !decide (i ∈ T)
        left_inv := fun g ↦ funext fun i ↦ by cases hg : g i <;> simp [hg]
        right_inv := fun T ↦ Finset.ext fun i ↦ by simp }
    have hsum_set :
        (∑ g : Fin k → Bool,
            z ^ (Finset.univ.filter fun i : Fin k ↦ g i = true).card *
              MvPolynomial.rename Sum.inl (TauCeti.alternant (Fin k) ℤ fun j ↦
                (η j + (k - 1 - (j : ℕ))) + if g j = false then 1 else 0)) =
          ∑ r ∈ Finset.range (k + 1), z ^ (k - r) *
            ∑ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)),
              MvPolynomial.rename Sum.inl (TauCeti.alternant (Fin k) ℤ fun j ↦
                (η j + (k - 1 - (j : ℕ))) + if j ∈ T then 1 else 0) := by
      rw [← Equiv.sum_comp eBool.symm]
      have hrew : ∀ T : Finset (Fin k),
          (Finset.univ.filter fun i : Fin k ↦ eBool.symm T i = true).card = k - T.card ∧
          (fun j : Fin k ↦ (η j + (k - 1 - (j : ℕ))) +
              if eBool.symm T j = false then 1 else 0) =
            (fun j : Fin k ↦ (η j + (k - 1 - (j : ℕ))) + if j ∈ T then 1 else 0) := by
        intro T
        refine ⟨?_, funext fun j ↦ by simp [eBool]⟩
        have hcmp : (Finset.univ.filter fun i : Fin k ↦ eBool.symm T i = true) =
            Finset.univ \ T := by ext i; simp [eBool]
        rw [hcmp, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ,
          Fintype.card_fin]
      simp_rw [fun T ↦ (hrew T).1, fun T ↦ (hrew T).2]
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.range (k + 1)) (g := Finset.card)
        (fun T _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using T.card_le_univ)))]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      have hfilt : (Finset.univ : Finset (Finset (Fin k))).filter (fun T ↦ T.card = r) =
          Finset.powersetCard r Finset.univ := by ext T; simp
      rw [hfilt]
      refine Finset.sum_congr rfl fun T hT ↦ ?_
      rw [(Finset.mem_powersetCard.mp hT).2]
    have he_alt : ∀ r : ℕ,
        (∑ T ∈ Finset.powersetCard r (Finset.univ : Finset (Fin k)),
            MvPolynomial.rename (Sum.inl : Fin k → Fin k ⊕ Fin (ℓ' + 1))
              (TauCeti.alternant (Fin k) ℤ fun j ↦
                (η j + (k - 1 - (j : ℕ))) + if j ∈ T then 1 else 0)) =
          MvPolynomial.rename (Sum.inl : Fin k → Fin k ⊕ Fin (ℓ' + 1))
              (MvPolynomial.esymm (Fin k) ℤ r) *
            MvPolynomial.rename (Sum.inl : Fin k → Fin k ⊕ Fin (ℓ' + 1))
              (TauCeti.alternant (Fin k) ℤ fun j ↦ η j + (k - 1 - (j : ℕ))) := fun r ↦ by
      rw [← map_sum, ← map_mul, ← TauCeti.esymm_mul_alternant]
    rw [hsum_set]
    simp_rw [he_alt, ← mul_assoc, ← Finset.sum_mul, ← prod_X_inl_add_eq_sum_esymm z, ← mul_assoc]
    congr 1
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Fin.prod_univ_castSucc]

private lemma superHsymm_conv_esymm (k ℓ : ℕ) (R : Type*) [CommRing R] (N : ℤ) (b : ℕ)
    (hb : k ≤ b) :
    ∑ d ∈ Finset.range (b + 1),
        superHsymm k ℓ R (N - (d : ℕ)) *
          ((-1 : MvPolynomial (Fin k ⊕ Fin ℓ) R) ^ d *
            MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) R d)) =
      MvPolynomial.rename Sum.inr (TauCeti.esymmInt (Fin ℓ) R N) := by
  by_cases hN : 0 ≤ N
  · obtain ⟨M, hM⟩ := Int.eq_ofNat_of_zero_le hN
    subst hM
    let Hxy : PowerSeries (MvPolynomial (Fin k ⊕ Fin ℓ) R) :=
      PowerSeries.mk fun n ↦ superHsymm k ℓ R n
    let ExNeg : PowerSeries (MvPolynomial (Fin k ⊕ Fin ℓ) R) :=
      PowerSeries.mk fun n ↦
        (-1 : MvPolynomial (Fin k ⊕ Fin ℓ) R) ^ n *
          MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) R n)
    have hEy : Hxy * ExNeg = PowerSeries.mk fun n ↦
        MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin ℓ) R n) := by
      have hH : Hxy =
          PowerSeries.mk (fun n ↦ MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin k) R n)) *
            PowerSeries.mk (fun n ↦ MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin ℓ) R n))
              := by
        refine PowerSeries.ext fun n ↦ ?_
        rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, superHsymm_def,
          ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
        simp only [PowerSeries.coeff_mk]
      have hconv := congrArg (PowerSeries.map (MvPolynomial.rename (Sum.inl : Fin k →
        Fin k ⊕ Fin ℓ)).toRingHom)
        (TauCeti.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one (σ := Fin k) R)
      rw [map_mul, map_one] at hconv
      have h1 : PowerSeries.map (MvPolynomial.rename (Sum.inl : Fin k → Fin k ⊕ Fin ℓ)).toRingHom
          (PowerSeries.mk fun n ↦ MvPolynomial.hsymm (Fin k) R n) =
          PowerSeries.mk fun n ↦ MvPolynomial.rename Sum.inl (MvPolynomial.hsymm (Fin k) R n) :=
        PowerSeries.ext fun n ↦ by simp
      have h2 : PowerSeries.map (MvPolynomial.rename (Sum.inl : Fin k → Fin k ⊕ Fin ℓ)).toRingHom
          (PowerSeries.mk fun n ↦
            (-1 : MvPolynomial (Fin k) R) ^ n * MvPolynomial.esymm (Fin k) R n) =
          ExNeg := PowerSeries.ext fun n ↦ by simp [ExNeg]
      rw [h1, h2] at hconv
      rw [hH, mul_right_comm, hconv, one_mul]
    have hc := congrArg (PowerSeries.coeff M) hEy
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      PowerSeries.coeff_mk] at hc
    simp only [PowerSeries.coeff_mk, Hxy, ExNeg] at hc
    have hrefl :
        ∑ d ∈ Finset.range (M + 1),
            superHsymm k ℓ R ↑(M - d) *
              ((-1 : MvPolynomial (Fin k ⊕ Fin ℓ) R) ^ d *
                MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) R d)) =
          MvPolynomial.rename Sum.inr (MvPolynomial.esymm (Fin ℓ) R M) := by
      rw [← hc, ← Finset.sum_range_reflect _ (M + 1)]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxM : x ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hsub1 : M - (M + 1 - 1 - x) = x := by omega
      have hsub2 : M + 1 - 1 - x = M - x := by omega
      rw [hsub1, hsub2]
    rw [TauCeti.esymmInt_natCast, ← hrefl]
    have hsum1 :
        ∑ d ∈ Finset.range (b + 1),
            superHsymm k ℓ R ((M : ℤ) - (d : ℕ)) *
              ((-1 : MvPolynomial (Fin k ⊕ Fin ℓ) R) ^ d *
                MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) R d)) =
          ∑ d ∈ Finset.range (max b M + 1),
            superHsymm k ℓ R ((M : ℤ) - (d : ℕ)) *
              ((-1 : MvPolynomial (Fin k ⊕ Fin ℓ) R) ^ d *
                MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) R d)) := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left b M)))
        fun d hd hdb ↦ ?_
      have hdb' : b + 1 ≤ d := by
        simp only [Finset.mem_range] at hd hdb
        omega
      have hdk : k < d := lt_of_le_of_lt hb (Nat.lt_of_succ_le hdb')
      have hes : MvPolynomial.esymm (Fin k) R d = 0 := by
        rw [MvPolynomial.esymm, Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty]
      simp [hes]
    have hsum2 :
        ∑ d ∈ Finset.range (M + 1),
            superHsymm k ℓ R ↑(M - d) *
              ((-1 : MvPolynomial (Fin k ⊕ Fin ℓ) R) ^ d *
                MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) R d)) =
          ∑ d ∈ Finset.range (max b M + 1),
            superHsymm k ℓ R ((M : ℤ) - (d : ℕ)) *
              ((-1 : MvPolynomial (Fin k ⊕ Fin ℓ) R) ^ d *
                MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) R d)) := by
      have heq :
          ∑ d ∈ Finset.range (M + 1),
              superHsymm k ℓ R ↑(M - d) *
                ((-1 : MvPolynomial (Fin k ⊕ Fin ℓ) R) ^ d *
                  MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) R d)) =
            ∑ d ∈ Finset.range (M + 1),
              superHsymm k ℓ R ((M : ℤ) - (d : ℕ)) *
                ((-1 : MvPolynomial (Fin k ⊕ Fin ℓ) R) ^ d *
                  MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) R d)) := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))]
      rw [heq]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right b M)))
        fun d hd hdM ↦ ?_
      have hneg : (M : ℤ) - (d : ℕ) < 0 := by
        simp only [Finset.mem_range] at hd hdM
        omega
      rw [superHsymm_of_neg k ℓ R hneg, zero_mul]
    rw [hsum1, ← hsum2]
  · have hlt : N < 0 := not_le.mp hN
    rw [TauCeti.esymmInt_of_neg hlt, map_zero]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [superHsymm_of_neg k ℓ R (by omega), zero_mul]

/-- **Berele–Regev rectangle factorization (`SuperSchur.tex`, L298–300)**: for Young diagrams `α, β`
with `α.colLen 0 ≤ k` and `β.colLen 0 ≤ ℓ`,
`S_{hookGlue k ℓ α β}(x, y) = ∏_{i, j} (x_i + y_j) · s_α(x) · s_β(y)`. -/
theorem superSchurPoly_hookGlue_eq (k ℓ : ℕ) (R : Type*) [CommRing R]
    {α β : YoungDiagram} (hα : α.colLen 0 ≤ k) (hβ : β.colLen 0 ≤ ℓ) :
    superSchurPoly k ℓ R (hookGlue k ℓ α β) =
      (∏ i : Fin k, ∏ j : Fin ℓ, (X (Sum.inl i) + X (Sum.inr j))) *
        MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly k R α) *
          MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly ℓ R β) := by
  suffices hz :
      superSchurPoly k ℓ ℤ (hookGlue k ℓ α β) =
        (∏ i : Fin k, ∏ j : Fin ℓ, (X (Sum.inl i) + X (Sum.inr j))) *
          MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly k ℤ α) *
            MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly ℓ ℤ β) by
    have hmap := congrArg (MvPolynomial.map (Int.castRingHom R)) hz
    simpa [map_superSchurPoly, map_mul, map_prod, map_add, MvPolynomial.map_rename,
      TauCeti.map_diagramSchurPoly] using hmap
  let m : ℕ := β.rowLen 0
  let r : ℕ := k + m
  let lam := hookGlue k ℓ α β
  have hr : lam.colLen 0 ≤ r := colLen_hookGlue_le k ℓ α β
  rw [superSchurPoly_eq_det_superHsymm k ℓ ℤ lam hr]
  let M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin k ⊕ Fin ℓ) ℤ) :=
    Matrix.of fun i j ↦ superHsymm k ℓ ℤ ((lam.rowLen i.1 : ℤ) - (i.1 : ℕ) + (j.1 : ℕ))
  let U : Matrix (Fin r) (Fin r) (MvPolynomial (Fin k ⊕ Fin ℓ) ℤ) :=
    Matrix.of fun c j ↦
      if (j : ℕ) < k then (if c = j then 1 else 0)
      else if (c : ℕ) ≤ (j : ℕ) then
        (-1 : MvPolynomial (Fin k ⊕ Fin ℓ) ℤ) ^ ((j : ℕ) - (c : ℕ)) *
          MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) ℤ ((j : ℕ) - (c : ℕ)))
      else 0
  have hdetU : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := U)]
    · refine Finset.prod_eq_one fun j _ ↦ ?_
      dsimp only [U, Matrix.of_apply]
      by_cases hj : (j : ℕ) < k
      · simp [hj]
      · simp [hj]
    · intro c j hjc
      have hlt : (j : ℕ) < (c : ℕ) := hjc
      dsimp only [U, Matrix.of_apply]
      split_ifs with hj hc
      · exfalso; exact absurd (congrArg Fin.val hc) (by omega)
      · rfl
      · omega
      · rfl
  have hMU_lt : ∀ a b : Fin r, (b : ℕ) < k → (M * U) a b = M a b := by
    intro a b hb
    rw [Matrix.mul_apply, Finset.sum_eq_single b]
    · simp [U, hb]
    · intro c _ hc
      simp [U, hb, hc]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hMU_ge : ∀ a b : Fin r, k ≤ (b : ℕ) →
      (M * U) a b = MvPolynomial.rename Sum.inr
        (TauCeti.esymmInt (Fin ℓ) ℤ ((lam.rowLen a.1 : ℤ) - (a.1 : ℕ) + (b.1 : ℕ))) := by
    intro a b hb
    rw [Matrix.mul_apply, ← superHsymm_conv_esymm k ℓ ℤ
      ((lam.rowLen a.1 : ℤ) - (a.1 : ℕ) + (b.1 : ℕ)) b.1 hb]
    have hleft :
        ∑ c : Fin r, M a c * U c b =
          ∑ c ∈ Finset.univ.filter (fun c : Fin r ↦ c.1 ≤ b.1),
            superHsymm k ℓ ℤ ((lam.rowLen a.1 : ℤ) - (a.1 : ℕ) + (c.1 : ℕ)) *
              ((-1 : MvPolynomial (Fin k ⊕ Fin ℓ) ℤ) ^ (b.1 - c.1) *
                MvPolynomial.rename Sum.inl (MvPolynomial.esymm (Fin k) ℤ (b.1 - c.1))) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun c : Fin r ↦ c.1 ≤ b.1)]
      have hzero : ∑ c ∈ Finset.univ.filter (fun c : Fin r ↦ ¬ c.1 ≤ b.1), M a c * U c b = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          have hnot : ¬ (c : ℕ) ≤ (b : ℕ) := (Finset.mem_filter.mp hc).2
          dsimp only [U, Matrix.of_apply]
          rw [ite_eq_right (not_lt.mpr hb), ite_eq_right hnot, mul_zero]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hle : (c : ℕ) ≤ (b : ℕ) := (Finset.mem_filter.mp hc).2
      dsimp only [M, U, Matrix.of_apply]
      rw [ite_eq_right (not_lt.mpr hb), ite_eq_left hle]
    rw [hleft]
    refine Finset.sum_bij (fun c _ ↦ b.1 - c.1)
      (fun c hc ↦ Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hc).2; omega))
      (fun c₁ hc₁ c₂ hc₂ h ↦ Fin.ext (by
        have h1 := (Finset.mem_filter.mp hc₁).2
        have h2 := (Finset.mem_filter.mp hc₂).2
        omega))
      (fun d hd ↦ ⟨⟨b.1 - d, by have := Finset.mem_range.mp hd; have := b.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.sub_le _ _)⟩, by
        have := Finset.mem_range.mp hd; dsimp; omega⟩)
      (fun c hc ↦ ?_)
    have hle := (Finset.mem_filter.mp hc).2
    have hind : ((lam.rowLen a.1 : ℤ) - (a.1 : ℕ) + (c.1 : ℕ)) =
        ((lam.rowLen a.1 : ℤ) - (a.1 : ℕ) + (b.1 : ℕ)) - ((b.1 - c.1 : ℕ) : ℤ) := by omega
    rw [hind]
  let A : Matrix (Fin k) (Fin k) (MvPolynomial (Fin k ⊕ Fin ℓ) ℤ) :=
    Matrix.of fun i j ↦ superHsymm k ℓ ℤ ((ℓ : ℤ) + (α.rowLen i.1 : ℤ) - (i.1 : ℕ) + (j.1 : ℕ))
  let C : Matrix (Fin m) (Fin k) (MvPolynomial (Fin k ⊕ Fin ℓ) ℤ) :=
    Matrix.of fun i j ↦ (M * U) (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j))
  let D : Matrix (Fin m) (Fin m) (MvPolynomial (Fin k ⊕ Fin ℓ) ℤ) :=
    Matrix.of fun i j ↦ MvPolynomial.rename Sum.inr
      (TauCeti.esymmInt (Fin ℓ) ℤ ((β.colLen i.1 : ℤ) - (i.1 : ℕ) + (j.1 : ℕ)))
  have hblocks : (M * U).submatrix finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks A 0 C D := by
    ext (i | i) (j | j)
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.fromBlocks_apply₁₁,
        A, Matrix.of_apply]
      rw [hMU_lt _ _ j.isLt]
      simp only [M, Matrix.of_apply, Fin.val_castAdd, lam, rowLen_hookGlue_lt i.isLt]
      congr 1
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hMU_ge _ _ (by simp)]
      have hi' : (Fin.castAdd m i : Fin r).1 = i.1 := rfl
      have hj' : (Fin.natAdd k j : Fin r).1 = k + j.1 := rfl
      rw [hi', hj', rowLen_hookGlue_lt i.isLt]
      have hgt : (ℓ : ℤ) < ((ℓ + α.rowLen i.1 : ℕ) : ℤ) - (i.1 : ℕ) + ((k + j.1 : ℕ) : ℤ) := by
        have := i.isLt; omega
      rw [TauCeti.esymmInt_of_nonneg (by omega), MvPolynomial.esymm,
        Finset.powersetCard_eq_empty.mpr (by simp; omega), Finset.sum_empty, map_zero]
    · rfl
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_right, Matrix.fromBlocks_apply₂₂,
        D, Matrix.of_apply]
      rw [hMU_ge _ _ (by simp)]
      have harg : (lam.rowLen (Fin.natAdd k i : Fin r).1 : ℤ) -
            ((Fin.natAdd k i : Fin r).1 : ℕ) + ((Fin.natAdd k j : Fin r).1 : ℕ) =
          (β.colLen i.1 : ℤ) - (i.1 : ℕ) + (j.1 : ℕ) := by
        have hi' : (Fin.natAdd k i : Fin r).1 = k + i.1 := rfl
        have hj' : (Fin.natAdd k j : Fin r).1 = k + j.1 := rfl
        rw [hi', hj', rowLen_hookGlue_ge (Nat.le_add_right k i.1) hβ, Nat.add_sub_cancel_left,
          YoungDiagram.rowLen_transpose]
        omega
      rw [harg]
  have hM_det : M.det = A.det * D.det := by
    rw [← mul_one M.det, ← hdetU, ← Matrix.det_mul,
      ← Matrix.det_submatrix_equiv_self finSumFinEquiv (M * U), hblocks,
      Matrix.det_fromBlocks_zero₁₂]
  have hD_det : D.det = MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly ℓ ℤ β) := by
    rw [TauCeti.diagramSchurPoly_eq_det_esymmInt ℓ β (le_rfl : β.rowLen 0 ≤ m),
      AlgHom.map_det (MvPolynomial.rename (Sum.inr : Fin ℓ → Fin k ⊕ Fin ℓ) :
        MvPolynomial (Fin ℓ) ℤ →ₐ[ℤ] MvPolynomial (Fin k ⊕ Fin ℓ) ℤ)]
    rfl
  change M.det = _
  rw [hM_det, hD_det]
  let aδ := MvPolynomial.rename (Sum.inl : Fin k → Fin k ⊕ Fin ℓ)
    (TauCeti.alternant (Fin k) ℤ fun j ↦ k - 1 - (j : ℕ))
  have haδ_ne : aδ ≠ 0 := by
    intro hz
    exact TauCeti.alternant_ne_zero_of_injective (R := ℤ) (TauCeti.injective_staircase k)
      (MvPolynomial.rename_injective _ Sum.inl_injective (by simpa [aδ] using hz))
  refine mul_right_cancel₀ haδ_ne ?_
  have hleft_mul : A.det * aδ =
      (∏ i : Fin k, ∏ j : Fin ℓ, (X (Sum.inl i) + X (Sum.inr j))) *
        MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly k ℤ α) * aδ := by
    rw [det_superHsymm_topLeft k ℓ (fun i ↦ α.rowLen i.1), mul_assoc, ← map_mul,
      TauCeti.diagramSchurPoly_mul_alternant k α hα]
    congr 2
    refine congrArg (TauCeti.alternant (Fin k) ℤ) (funext fun j ↦ ?_)
    simp [YoungDiagram.betaNumber_def]
  calc A.det * MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly ℓ ℤ β) * aδ
      = (A.det * aδ) * MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly ℓ ℤ β) := by ring
    _ = ((∏ i : Fin k, ∏ j : Fin ℓ, (X (Sum.inl i) + X (Sum.inr j))) *
          MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly k ℤ α) * aδ) *
          MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly ℓ ℤ β) := by rw [hleft_mul]
    _ = (∏ i : Fin k, ∏ j : Fin ℓ, (X (Sum.inl i) + X (Sum.inr j))) *
          MvPolynomial.rename Sum.inl (TauCeti.diagramSchurPoly k ℤ α) *
          MvPolynomial.rename Sum.inr (TauCeti.diagramSchurPoly ℓ ℤ β) * aδ := by ring

end Papers.arxiv_2507_22528
