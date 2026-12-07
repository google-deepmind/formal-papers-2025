module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher D. Sinclair, Jonathan M. Wells,
   "Hyperpfaffian Correlations for Beta-Ensembles: Beta an Even Square Integer",
   arXiv:2509.05487 (v2), https://arxiv.org/abs/2509.05487. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05487.AppendixHyperpfaffianBridge
public import PaperLib.LinearAlgebra.ExteriorPower.Hyperpfaffian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.LinearAlgebra.ExteriorPower.HyperpfaffianEquivariance
import TauCeti.LinearAlgebra.ExteriorPower.WedgePairing

/-!
# Exact Appendix Hyperpfaffian Evaluations (`β = 16`, `M = 4, 5, 6`)

Proves the universal degree-`4` hyperpfaffian polynomial and Fourier-cosine identities for the
parameterized `4`-vectors `appendixGammaFourVec` at `β = 16` and `M ∈ {4, 5, 6}` (Appendix Cases
I–III, lines 1437–1564) of Christopher D. Sinclair and Jonathan M. Wells, *Hyperpfaffian
Correlations for Beta-Ensembles: Beta an Even Square Integer* (`arXiv:2509.05487v2`).

## Main declarations

* `Papers.«arxiv-2509.05487».two_factorial_mul_hyperpfaffian_appendixGamma_M4`,
  `Papers.«arxiv-2509.05487».two_factorial_mul_hyperpfaffian_appendixGamma_M4_two_cos`: exact
  degree-`32` hyperpfaffian evaluation `(M - 2)! \cdot \mathrm{PF}(\gamma(y)) = r(y)` and its
  `y = 2 \cos \theta` Fourier specialization for `M = 4`.
* `Papers.«arxiv-2509.05487».three_factorial_mul_hyperpfaffian_appendixGamma_M5`,
  `Papers.«arxiv-2509.05487».three_factorial_mul_hyperpfaffian_appendixGamma_M5_two_cos`: exact
  degree-`48` hyperpfaffian evaluation and Fourier specialization for `M = 5`.
* `Papers.«arxiv-2509.05487».four_factorial_mul_hyperpfaffian_appendixGamma_M6`,
  `Papers.«arxiv-2509.05487».four_factorial_mul_hyperpfaffian_appendixGamma_M6_two_cos`: exact
  degree-`64` hyperpfaffian evaluation and Fourier specialization for `M = 6`.

## Source correspondence & errata

* Appendix Cases I–III (`pfaffianext2_revised.tex`, lines 1437–1564) of `arXiv:2509.05487v2`.
  No source discrepancies for the polynomial and Fourier formulas formalized in this module.
-/

namespace Papers.arxiv_2509_05487

public section

private theorem eval_appendixGammaHyperpfaffianPoly_two :
    (appendixGammaHyperpfaffianPoly 2).eval (kroneckerY0 : ℤ) =
      2 * pairToInt (pf2Pair 14 0 1 2 3 4 5 6 7) := by
  rw [eval_appendixGammaHyperpfaffianPoly_kroneckerY0 (by decide : 1 ≤ 2),
    show ((2 : ℕ).factorial : ℤ) = 2 by decide, exteriorPower.hyperpfaffian_def]
  congr 1
  let refl8 : Fin 8 ↪o Fin 8 := (OrderIso.refl (Fin 8)).toOrderEmbedding
  have hrepr : (fun s : Set.powersetCard (Fin (4 * 2)) 4 ↦
      ((Pi.basisFun ℤ (Fin (4 * 2))).exteriorPower 4).repr (gammaPosFourVec 2) s) =
      fun u ↦
        let e := (Set.powersetCard.ofFinEmbEquiv.symm u).trans refl8
        (bladeMag 14 (e 0) (e 1) (e 2) (e 3) : ℤ) := funext fun u ↦ by
    simpa [refl8] using repr_gammaPosFourVec 2 u
  rw [hrepr]
  exact hyperpfaffianCoeff_four_two_eq_pf2Pair 14 refl8

private theorem eval_appendixGammaHyperpfaffianPoly_three :
    (appendixGammaHyperpfaffianPoly 3).eval (kroneckerY0 : ℤ) =
      6 * pairToInt (walkSubsets 11 3 false [] [] evalListsM5) := by
  rw [eval_appendixGammaHyperpfaffianPoly_kroneckerY0 (by decide : 1 ≤ 3),
    show ((3 : ℕ).factorial : ℤ) = 6 by decide]
  congr 1
  rw [walkSubsets_eq_sum_powersetCard, exteriorPower.hyperpfaffian_def,
    exteriorPower.hyperpfaffianCoeff_succ_of_pos (by decide : 0 < 4), ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let g := exteriorPower.complOrderEmb 4 2 s
  have hsub : (fun u : Set.powersetCard (Fin (4 * 2)) 4 ↦
      ((Pi.basisFun ℤ (Fin (4 * 3))).exteriorPower 4).repr (gammaPosFourVec 3)
        (exteriorPower.mapOrderEmb g u)) =
      fun u ↦
        let e := (Set.powersetCard.ofFinEmbEquiv.symm u).trans g
        (bladeMag 22 (e 0) (e 1) (e 2) (e 3) : ℤ) := funext fun u ↦ by
    rw [repr_gammaPosFourVec, exteriorPower.ofFinEmbEquiv_symm_mapOrderEmb]
  rw [repr_gammaPosFourVec, hsub, hyperpfaffianCoeff_four_two_eq_pf2Pair 22 g,
    sign_int_eq_par (by decide : Even (∑ a : Fin 4, (a : ℕ))) s, zsmul_eq_mul]
  let sc : Set.powersetCard (Fin 12) 8 := Set.powersetCard.compl (by decide) s
  have hg_eq : g = Set.powersetCard.ofFinEmbEquiv.symm sc := by
    rw [show g = exteriorPower.complOrderEmb 4 2 s from rfl, exteriorPower.complOrderEmb_def]
  have hs_list : finsetToNatList s.val =
      [(Set.powersetCard.ofFinEmbEquiv.symm s 0 : ℕ),
       (Set.powersetCard.ofFinEmbEquiv.symm s 1 : ℕ),
       (Set.powersetCard.ofFinEmbEquiv.symm s 2 : ℕ),
       (Set.powersetCard.ofFinEmbEquiv.symm s 3 : ℕ)] := by
    rw [finsetToNatList_eq_ofFn s]; rfl
  have hsc_list : finsetToNatList s.valᶜ =
      [(g 0 : ℕ), (g 1 : ℕ), (g 2 : ℕ), (g 3 : ℕ), (g 4 : ℕ), (g 5 : ℕ), (g 6 : ℕ), (g 7 : ℕ)] := by
    change finsetToNatList sc.val = _; rw [finsetToNatList_eq_ofFn sc, hg_eq]; rfl
  rw [hs_list, hsc_list, evalListsM5_cons]
  dsimp only
  rcases hpf : pf2Pair 22 (g 0) (g 1) (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) with ⟨pt, nt⟩
  cases Nat.beq ((∑ i ∈ s.val, (i : ℕ)) % 2) 1 <;>
    simp [pairToInt_def, Nat.mul_eq] <;> ring

private theorem eval_appendixGammaHyperpfaffianPoly_four :
    (appendixGammaHyperpfaffianPoly 4).eval (kroneckerY0 : ℤ) =
      8 * pairToInt (walkSubsets 15 7 false [] [] evalListsM6) := by
  rw [eval_appendixGammaHyperpfaffianPoly_kroneckerY0 (by decide : 1 ≤ 4)]
  let b := Pi.basisFun ℤ (Fin (4 * 4))
  let b₈ := Pi.basisFun ℤ (Fin (4 * 2))
  let γ := gammaPosFourVec 4
  let sc : Set.powersetCard (Fin (4 * 4)) 8 → Set.powersetCard (Fin (4 * 4)) 8 :=
    Set.powersetCard.compl (by decide : 8 + 8 = Fintype.card (Fin (4 * 4)))
  have hsc_inv : ∀ s, sc (sc s) = s := fun s ↦ Subtype.ext (compl_compl s.val)
  let pfSub : Set.powersetCard (Fin (4 * 4)) 8 → ℤ := fun s ↦
    exteriorPower.hyperpfaffian 4 2 b₈
      (exteriorPower.map 4 (LinearMap.funLeft ℤ ℤ (Set.powersetCard.ofFinEmbEquiv.symm s)) γ)
  have hpfSub_eq : ∀ s : Set.powersetCard (Fin (4 * 4)) 8,
      pfSub s =
        (let e := Set.powersetCard.ofFinEmbEquiv.symm s
         pairToInt (pf2Pair 30 (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7))) := fun s ↦ by
    dsimp only [pfSub]; rw [exteriorPower.hyperpfaffian_def]
    have hfun : (fun u : Set.powersetCard (Fin (4 * 2)) 4 ↦
        (b₈.exteriorPower 4).repr
          (exteriorPower.map 4
            (LinearMap.funLeft ℤ ℤ (Set.powersetCard.ofFinEmbEquiv.symm s)) γ) u) =
        fun u ↦
          let e := (Set.powersetCard.ofFinEmbEquiv.symm u).trans
            (Set.powersetCard.ofFinEmbEquiv.symm s)
          (bladeMag 30 (e 0) (e 1) (e 2) (e 3) : ℤ) := funext fun u ↦ by
      rw [repr_map_funLeft_orderEmb, show γ = gammaPosFourVec 4 from rfl, repr_gammaPosFourVec,
        exteriorPower.ofFinEmbEquiv_symm_mapOrderEmb]
    rw [hfun]
    exact hyperpfaffianCoeff_four_two_eq_pf2Pair 30 (Set.powersetCard.ofFinEmbEquiv.symm s)
  have hproj : ∀ s : Set.powersetCard (Fin (4 * 4)) 8,
      b.topIntegral (b.ExteriorAlgebra s.val * (γ : ExteriorAlgebra ℤ _) ^ 2) =
        (Set.powersetCard.sign s : ℤ) * (2 * pfSub (sc s)) := fun s ↦ by
    let e := Set.powersetCard.ofFinEmbEquiv.symm (sc s)
    let proj := LinearMap.funLeft ℤ ℤ e
    have he : ∀ i : Fin (4 * 4), i ∈ Set.range e ↔ i ∉ s := fun i ↦ by
      rw [Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem]; exact Set.powersetCard.mem_compl
    have hproj₀ : ∀ i ∈ s.val, proj (b i) = 0 := fun i his ↦ funext fun j ↦ by
      simp only [proj, LinearMap.funLeft_apply, b, Pi.basisFun_apply, Pi.zero_apply]
      exact Pi.single_eq_of_ne (fun h ↦ (he i).mp ⟨j, h⟩ his) 1
    have hproj₁ : ∀ j : Fin (4 * 2), proj (b (e j)) = b₈ j := fun j ↦ funext fun q ↦ by
      simp only [proj, LinearMap.funLeft_apply, b, b₈, Pi.basisFun_apply]
      by_cases hqj : q = j
      · subst hqj; simp
      · rw [Pi.single_eq_of_ne hqj, Pi.single_eq_of_ne (fun h ↦ hqj (e.injective h))]
    rw [exteriorPower.topIntegral_basis_mul_pow_of_compl (by decide : 8 + 8 = 4 * 4)
        (by decide : Even 4) b b₈ s e he proj hproj₀ hproj₁ γ,
      ← exteriorPower.factorial_mul_hyperpfaffian (by decide : Even 4) (by decide : 0 < 4) b₈,
      show ((2 : ℕ).factorial : ℤ) = 2 by decide]
    simp only [Int.cast_id, zsmul_eq_mul]; rfl
  let η : ⋀[ℤ]^8 (Fin (4 * 4) → ℤ) := exteriorPower.wedge ℤ (Fin (4 * 4) → ℤ) 4 4 γ γ
  have hη_coe : (η : ExteriorAlgebra ℤ (Fin (4 * 4) → ℤ)) =
      (γ : ExteriorAlgebra ℤ (Fin (4 * 4) → ℤ)) ^ 2 := by
    rw [exteriorPower.coe_wedge, sq]
  have hη_repr : ∀ s : Set.powersetCard (Fin (4 * 4)) 8,
      (b.exteriorPower 8).repr η s = 2 * pfSub s := fun s ↦ by
    have h1 : b.topIntegral (b.ExteriorAlgebra (sc s).val * (η : ExteriorAlgebra ℤ _)) =
        (Set.powersetCard.sign (sc s) : ℤ) * (2 * pfSub s) := by
      rw [hη_coe, hproj (sc s), hsc_inv]
    conv_lhs at h1 => rw [← (b.exteriorPower 8).sum_repr η]
    rw [Submodule.coe_sum, Finset.mul_sum, map_sum, Finset.sum_eq_single s] at h1
    · rw [SetLike.val_smul, mul_smul_comm, map_smul, ← ExteriorAlgebra.basis_eq_coe_basis b s] at h1
      have hdisj : Disjoint (sc s).val s.val := disjoint_compl_left
      have hdu : (Set.powersetCard.disjUnion hdisj).val = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [(Set.powersetCard.disjUnion hdisj).prop, Fintype.card_fin])
      have hsign : (Set.powersetCard.permOfDisjoint hdisj).sign = Set.powersetCard.sign (sc s) :=
        (Set.powersetCard.sign_eq_permOfDisjoint_sign (by decide) (sc s) s hdisj).symm
      rw [ExteriorAlgebra.basis_mul_of_disjoint b (sc s) s hdisj, Units.smul_def, map_zsmul,
        show b.topIntegral (b.ExteriorAlgebra (Set.powersetCard.disjUnion hdisj).val) = 1 by
          rw [hdu, b.topIntegral_basis_univ],
        hsign] at h1
      rcases Int.units_eq_one_or (Set.powersetCard.sign (sc s)) with hu | hu <;>
        rw [hu] at h1 <;> simp only [smul_eq_mul] at h1 <;> norm_num at h1 <;> linarith
    · intro t _ hts
      rw [SetLike.val_smul, mul_smul_comm, map_smul, ← ExteriorAlgebra.basis_eq_coe_basis b t]
      have hne : t.val ≠ ((sc s).val)ᶜ := by
        rw [show ((sc s).val)ᶜ = s.val from compl_compl s.val]
        exact fun h ↦ hts (Subtype.ext h)
      rw [b.topIntegral_basis_mul_eq_zero_of_ne_compl hne, smul_zero]
    · simp
  have hfac4 : ((4 : ℕ).factorial : ℤ) * exteriorPower.hyperpfaffian 4 4 b γ =
      4 * ∑ s : Set.powersetCard (Fin (4 * 4)) 8,
        (Set.powersetCard.sign s : ℤ) * (pfSub s * pfSub (sc s)) := by
    rw [exteriorPower.factorial_mul_hyperpfaffian (by decide : Even 4) (by decide : 0 < 4) b γ]
    have hpow4 : (γ : ExteriorAlgebra ℤ (Fin (4 * 4) → ℤ)) ^ 4 =
        (η : ExteriorAlgebra ℤ (Fin (4 * 4) → ℤ)) *
          (γ : ExteriorAlgebra ℤ (Fin (4 * 4) → ℤ)) ^ 2 := by
      rw [hη_coe, ← pow_add]
    rw [hpow4]
    conv_lhs => rw [← (b.exteriorPower 8).sum_repr η]
    rw [Submodule.coe_sum, Finset.sum_mul, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [SetLike.val_smul, smul_mul_assoc, map_smul, smul_eq_mul, hη_repr s,
      ← ExteriorAlgebra.basis_eq_coe_basis b s, hproj s]; ring
  rw [hfac4]
  let fTerm : Set.powersetCard (Fin (4 * 4)) 8 → ℤ := fun s ↦
    (Set.powersetCard.sign s : ℤ) * (pfSub s * pfSub (sc s))
  have hsplit0 : ∑ s : Set.powersetCard (Fin (4 * 4)) 8, fTerm s =
      (∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard (Fin (4 * 4)) 8 ↦ (0 : Fin 16) ∈ s.val),
        fTerm s) +
      ∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard (Fin (4 * 4)) 8 ↦ (0 : Fin 16) ∉ s.val),
        fTerm s :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun s : Set.powersetCard (Fin (4 * 4)) 8 ↦ (0 : Fin 16) ∈ s.val) fTerm).symm
  have hhalf_eq :
      (∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard (Fin (4 * 4)) 8 ↦ (0 : Fin 16) ∉ s.val),
        fTerm s) =
      ∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard (Fin (4 * 4)) 8 ↦ (0 : Fin 16) ∈ s.val),
        fTerm s := by
    refine Finset.sum_bij' (fun s _ ↦ sc s) (fun s _ ↦ sc s)
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        Set.powersetCard.mem_compl.mpr (Finset.mem_filter.mp hs).2⟩)
      (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h0 ↦
        (Set.powersetCard.mem_compl.mp h0) (Finset.mem_filter.mp hs).2⟩)
      (fun s _ ↦ hsc_inv s) (fun s _ ↦ hsc_inv s) (fun s _ ↦ ?_)
    have hsign_eq : Set.powersetCard.sign (sc s) = Set.powersetCard.sign s := by
      have hmul := Set.powersetCard.sign_mul_sign_compl
        (by decide : 8 + 8 = Fintype.card (Fin (4 * 4))) s
      change Set.powersetCard.sign s * Set.powersetCard.sign (sc s) = (-1 : ℤˣ) ^ (8 * 8) at hmul
      rw [(by decide : Even (8 * 8)).neg_one_pow] at hmul
      rcases Int.units_eq_one_or (Set.powersetCard.sign s) with hs1 | hs1 <;>
        rcases Int.units_eq_one_or (Set.powersetCard.sign (sc s)) with hsc1 | hsc1 <;>
        rw [hs1, hsc1] at hmul ⊢ <;>
        · exfalso; revert hmul; decide
    dsimp only [fTerm]; rw [hsign_eq, hsc_inv, mul_comm (pfSub (sc s))]
  change 4 * ∑ s : Set.powersetCard (Fin (4 * 4)) 8, fTerm s = _
  rw [hsplit0, hhalf_eq, show 4 * (∑ s ∈ _, fTerm s + ∑ s ∈ _, fTerm s) =
      8 * ∑ s ∈ Finset.univ.filter
        (fun s : Set.powersetCard (Fin (4 * 4)) 8 ↦ (0 : Fin 16) ∈ s.val), fTerm s by ring,
    walkSubsets_eq_sum_powersetCard]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  dsimp only [fTerm]
  rw [hpfSub_eq s, hpfSub_eq (sc s), sign_int_eq_par (by decide : Even (∑ a : Fin 8, (a : ℕ))) s]
  let es := Set.powersetCard.ofFinEmbEquiv.symm s
  let esc := Set.powersetCard.ofFinEmbEquiv.symm (sc s)
  have hs_list : finsetToNatList s.val =
      [(es 0 : ℕ), (es 1 : ℕ), (es 2 : ℕ), (es 3 : ℕ),
       (es 4 : ℕ), (es 5 : ℕ), (es 6 : ℕ), (es 7 : ℕ)] := by
    rw [finsetToNatList_eq_ofFn s]; rfl
  have hsc_list : finsetToNatList s.valᶜ =
      [(esc 0 : ℕ), (esc 1 : ℕ), (esc 2 : ℕ), (esc 3 : ℕ),
       (esc 4 : ℕ), (esc 5 : ℕ), (esc 6 : ℕ), (esc 7 : ℕ)] := by
    change finsetToNatList (sc s).val = _; rw [finsetToNatList_eq_ofFn (sc s)]; rfl
  rw [hs_list, hsc_list, evalListsM6_cons]
  dsimp only
  rcases hp1 : pf2Pair 30 (es 0) (es 1) (es 2) (es 3) (es 4) (es 5) (es 6) (es 7) with ⟨pa, na⟩
  rcases hp2 : pf2Pair 30 (esc 0) (esc 1) (esc 2) (esc 3) (esc 4) (esc 5) (esc 6) (esc 7) with
    ⟨pb, nb⟩
  cases Nat.beq ((∑ i ∈ s.val, (i : ℕ)) % 2) 1 <;>
    simp [pairToInt_def, Nat.add_eq, Nat.mul_eq] <;> ring

/-- **Universal degree-`4` hyperpfaffian polynomial identity for `\beta = 16, M = 4`
(Appendix Case I).** Over any commutative ring `R` and at any `y : R`,
`2 * \mathrm{PF}(\gamma(y)) = r(y)`. -/
theorem two_factorial_mul_hyperpfaffian_appendixGamma_M4 (R : Type*) [CommRing R] (y : R) :
    (2 : R) *
        exteriorPower.hyperpfaffian 4 2 (Pi.basisFun R (Fin (4 * 2)))
          (appendixGammaFourVec R 2 y) =
      (appendixPolyM4.map (Int.castRingHom R)).eval y := by
  have hpoly : appendixGammaHyperpfaffianPoly 2 = appendixPolyM4 :=
    appendixPolyM4_kronecker_eq eval_appendixGammaHyperpfaffianPoly_two
  have h := eval₂_appendixGammaHyperpfaffianPoly R 2 y
  rw [hpoly, show ((2 : ℕ).factorial : R) = (2 : R) by norm_num, ← Polynomial.eval_map] at h
  exact h.symm

/-- Trigonometric specialization of `two_factorial_mul_hyperpfaffian_appendixGamma_M4` at
`y = 2 \cos \theta` over `\mathbb{R}`. -/
theorem two_factorial_mul_hyperpfaffian_appendixGamma_M4_two_cos (θ : ℝ) :
    (2 : ℝ) *
        exteriorPower.hyperpfaffian 4 2 (Pi.basisFun ℝ (Fin (4 * 2)))
          (appendixGammaFourVec ℝ 2 (2 * Real.cos θ)) =
      appendixFourierM4 θ :=
  (two_factorial_mul_hyperpfaffian_appendixGamma_M4 ℝ (2 * Real.cos θ)).trans
    (appendixPolyM4_two_cos θ)

/-- **Universal degree-`4` hyperpfaffian polynomial identity for `\beta = 16, M = 5`
(Appendix Case II).** Over any commutative ring `R` and at any `y : R`,
`6 * \mathrm{PF}(\gamma(y)) = r(y)`. -/
theorem three_factorial_mul_hyperpfaffian_appendixGamma_M5 (R : Type*) [CommRing R] (y : R) :
    (6 : R) *
        exteriorPower.hyperpfaffian 4 3 (Pi.basisFun R (Fin (4 * 3)))
          (appendixGammaFourVec R 3 y) =
      (appendixPolyM5.map (Int.castRingHom R)).eval y := by
  have hpoly : appendixGammaHyperpfaffianPoly 3 = appendixPolyM5 :=
    appendixPolyM5_kronecker_eq eval_appendixGammaHyperpfaffianPoly_three
  have h := eval₂_appendixGammaHyperpfaffianPoly R 3 y
  rw [hpoly, show ((3 : ℕ).factorial : R) = (6 : R) by norm_num, ← Polynomial.eval_map] at h
  exact h.symm

/-- Trigonometric specialization of `three_factorial_mul_hyperpfaffian_appendixGamma_M5` at
`y = 2 \cos \theta` over `\mathbb{R}`. -/
theorem three_factorial_mul_hyperpfaffian_appendixGamma_M5_two_cos (θ : ℝ) :
    (6 : ℝ) *
        exteriorPower.hyperpfaffian 4 3 (Pi.basisFun ℝ (Fin (4 * 3)))
          (appendixGammaFourVec ℝ 3 (2 * Real.cos θ)) =
      appendixFourierM5 θ :=
  (three_factorial_mul_hyperpfaffian_appendixGamma_M5 ℝ (2 * Real.cos θ)).trans
    (appendixPolyM5_two_cos θ)

/-- **Universal degree-`4` hyperpfaffian polynomial identity for `\beta = 16, M = 6`
(Appendix Case III).** Over any commutative ring `R` and at any `y : R`,
`24 * \mathrm{PF}(\gamma(y)) = r(y)`. -/
theorem four_factorial_mul_hyperpfaffian_appendixGamma_M6 (R : Type*) [CommRing R] (y : R) :
    (24 : R) *
        exteriorPower.hyperpfaffian 4 4 (Pi.basisFun R (Fin (4 * 4)))
          (appendixGammaFourVec R 4 y) =
      (appendixPolyM6.map (Int.castRingHom R)).eval y := by
  have hpoly : appendixGammaHyperpfaffianPoly 4 = appendixPolyM6 :=
    appendixPolyM6_kronecker_eq eval_appendixGammaHyperpfaffianPoly_four
  have h := eval₂_appendixGammaHyperpfaffianPoly R 4 y
  rw [hpoly, show ((4 : ℕ).factorial : R) = (24 : R) by norm_num, ← Polynomial.eval_map] at h
  exact h.symm

/-- Trigonometric specialization of `four_factorial_mul_hyperpfaffian_appendixGamma_M6` at
`y = 2 \cos \theta` over `\mathbb{R}`. -/
theorem four_factorial_mul_hyperpfaffian_appendixGamma_M6_two_cos (θ : ℝ) :
    (24 : ℝ) *
        exteriorPower.hyperpfaffian 4 4 (Pi.basisFun ℝ (Fin (4 * 4)))
          (appendixGammaFourVec ℝ 4 (2 * Real.cos θ)) =
      appendixFourierM6 θ :=
  (four_factorial_mul_hyperpfaffian_appendixGamma_M6 ℝ (2 * Real.cos θ)).trans
    (appendixPolyM6_two_cos θ)

end

end Papers.arxiv_2509_05487
