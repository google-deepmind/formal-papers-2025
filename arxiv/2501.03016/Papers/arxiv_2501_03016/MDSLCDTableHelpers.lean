module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Indibar Debnath, Om Prakash,
   Patrick Solé, "Classification of LCD and self-dual codes over a finite non-unital local
   ring", arXiv:2501.03016 (v3), https://arxiv.org/abs/2501.03016. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03016.MDSLCDCodes

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Verification Helpers for MDS and AMDS $E_p$-LCD Tables

This module provides reusable verification, monomial-inequivalence, and canonical systematic
reduction lemmas for concrete generator matrix lifts `epSpanMatrix (liftMatrix p G)` used in
`MDSLCDTableE2` and `MDSLCDTableE3`.

## Main declarations

- `verify_free_epLCD_mds_or_amds`: certifies left $E_p$-LCD property, minimum Hamming distance, and
  MDS/AMDS status from finite matrix determinant and weight checks.
- `verify_free_epLCD_top`: certifies $r I_n$ generates an MDS left $E_p$-LCD code of distance $1$.
- `verify_free_epLCD_hyperplane_amds`: certifies $(n-1) \times n$ hyperplane codes via orthogonal
  complement vector $h$.
- `not_isEpMonomialEquivalent_of_dim_ne`, `not_isEpMonomialEquivalent_of_dist_ne`,
  `not_isEpMonomialEquivalent_of_dist_ne_codes`,
  `not_isEpMonomialEquivalent_of_isEpMDS_of_isEpAMDS`,
  `not_isEpMonomialEquivalent_of_weightCount_ne`,
  `not_isEpMonomialEquivalent_of_hyperplane_zeros_ne`,
  `pairwise_not_isEpMonomialEquivalent_of_tags`: inequivalence criteria.
- `epMonomialEquiv_of_resCode`, `isMonomialEquivalent_of_finrank_eq_n`,
  `isMonomialEquivalent_rep1_of_finrank_one`, `isMonomialEquivalent_dual_rep1_of_finrank_sub_one`,
  `exists_canonical_sysMatrix`: canonical reduction lemmas for exhaustiveness proofs.

## Source correspondence

- Subsection 3.1
  (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 511–871): helper criteria supporting Tables 5 and 6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_03016

open scoped Matrix

open TauCeti

namespace EpCode

section TableVerificationHelpers

/-- Verify that the free lift of a full-rank $\mathbb{F}_p$-LCD generator matrix $G$ of minimum
distance $d$ is a left $E_p$-LCD code of minimum distance $d$ and satisfies MDS/AMDS when
$k + d = n + 1$ or $k + d = n$. -/
theorem verify_free_epLCD_mds_or_amds
    {p k n d : ℕ} [Fact p.Prime] [NeZero k]
    (G : Matrix (Fin k) (Fin n) (ZMod p))
    (hdet : (G * Gᵀ).det ≠ 0)
    (hmin : ∀ a : Fin k → ZMod p, Matrix.vecMul a G ≠ 0 → d ≤ hammingNorm (Matrix.vecMul a G))
    (hex : ∃ a : Fin k → ZMod p, Matrix.vecMul a G ≠ 0 ∧ hammingNorm (Matrix.vecMul a G) = d) :
    IsLeftLCD (epSpanMatrix (liftMatrix p G)) ∧
    Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = d ∧
    (k + d = n + 1 → IsEpMDS (epSpanMatrix (liftMatrix p G))) ∧
    (k + d = n → IsEpAMDS (epSpanMatrix (liftMatrix p G))) := by
  classical
  have ⟨hlin, hres_lcd⟩ :=
    (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G).mp hdet
  have hfree : IsFreeEpCode (epSpanMatrix (liftMatrix p G)) :=
    isFreeEpCode_epSpanMatrix_liftMatrix G
  have hLCD : IsLeftLCD (epSpanMatrix (liftMatrix p G)) := by
    rw [isLeftLCD_iff_isFree_and_resCode_isLCD, resCode_epSpanMatrix_liftMatrix]
    exact ⟨hfree, hres_lcd⟩
  have hdim : Module.finrank (ZMod p) G.generatedBy = k := by
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hlin).symm
    rwa [Fintype.card_fin] at h
  have hne_bot : G.generatedBy ≠ ⊥ := by
    intro hbot
    have h1 : Module.finrank (ZMod p) (⊥ : LinearCode (ZMod p) (Fin n)) = k := hbot ▸ hdim
    simp only [finrank_bot] at h1
    exact NeZero.ne k h1.symm
  have hd_res : Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod p)) = d := by
    apply le_antisymm
    · rcases hex with ⟨a, ha0, hawt⟩
      exact (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem G.generatedBy)
        (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩) ha0).trans hawt.le
    · refine (Set.le_hammingMinDist_iff_hammingNorm (E := G.generatedBy.toAddSubgroup)
        (fun h ↦ hne_bot (Submodule.toAddSubgroup_injective h)) (d := d)).mpr ?_
      intro u hu hu0
      rcases Matrix.mem_generatedBy_iff.mp hu with ⟨a, rfl⟩
      exact hmin a hu0
  have hCne : epSpanMatrix (liftMatrix p G) ≠ ⊥ :=
    (resCode_ne_bot_iff_of_isFree hfree).mp
      (by rw [resCode_epSpanMatrix_liftMatrix]; exact hne_bot)
  have hd_C : Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = d := by
    rw [hfree.hammingMinDist_eq_resCode hCne, resCode_epSpanMatrix_liftMatrix, hd_res]
  refine ⟨hLCD, hd_C, ?_, ?_⟩
  · intro hmds_eq
    rw [hfree.isEpMDS_iff_resCode, resCode_epSpanMatrix_liftMatrix, TauCeti.isMDS_def]
    refine ⟨hne_bot, ?_⟩
    rw [hdim, hd_res, Fintype.card_fin]
    exact hmds_eq
  · intro hamds_eq
    rw [hfree.isEpAMDS_iff_resCode, resCode_epSpanMatrix_liftMatrix, TauCeti.isAMDS_def]
    refine ⟨hne_bot, ?_⟩
    rw [hdim, hd_res, Fintype.card_fin]
    exact hamds_eq

/-- Verify that the free lift of the $n \times n$ identity matrix ($r I_n$) over $E_p$ ($n \ge 1$)
is an MDS left $E_p$-LCD code of minimum distance $1$. -/
theorem verify_free_epLCD_top
    {p n : ℕ} [Fact p.Prime] [NeZero n] :
    let G : Matrix (Fin n) (Fin n) (ZMod p) := 1
    IsLeftLCD (epSpanMatrix (liftMatrix p G)) ∧
    Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = 1 ∧
    IsEpMDS (epSpanMatrix (liftMatrix p G)) := by
  classical
  intro G
  have hgen : G.generatedBy = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact Matrix.mem_generatedBy_iff.mpr ⟨x, by simp [G]⟩
  have hfree : IsFreeEpCode (epSpanMatrix (liftMatrix p G)) :=
    isFreeEpCode_epSpanMatrix_liftMatrix G
  have hLCD : IsLeftLCD (epSpanMatrix (liftMatrix p G)) := by
    rw [isLeftLCD_iff_isFree_and_resCode_isLCD, resCode_epSpanMatrix_liftMatrix, hgen]
    exact ⟨hfree, Submodule.isLCD_top⟩
  let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  let e0 : Fin n → ZMod p := Pi.single i0 1
  have he0_ne : e0 ≠ 0 := by
    intro h
    have := congrFun h i0
    simp [e0] at this
  have he0_norm : hammingNorm e0 = 1 := by
    have hflt : (Finset.univ.filter fun j : Fin n ↦ e0 j ≠ 0) = {i0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e0]
      by_cases hj : j = i0
      · subst hj; simp
      · simp [hj]
    rw [hammingNorm, hflt, Finset.card_singleton]
  have hd_top :
      Set.hammingMinDist ((⊤ : LinearCode (ZMod p) (Fin n)) : Set (Fin n → ZMod p)) = 1 := by
    apply le_antisymm
    · exact (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) trivial he0_ne).trans
        he0_norm.le
    · rw [Nat.succ_le_iff, Set.hammingMinDist_pos_iff]
      exact ⟨0, trivial, e0, trivial, he0_ne.symm⟩
  have htop_ne : (⊤ : LinearCode (ZMod p) (Fin n)) ≠ ⊥ := by
    intro hbot
    have : e0 ∈ (⊥ : LinearCode (ZMod p) (Fin n)) := hbot ▸ trivial
    rw [Submodule.mem_bot] at this
    exact he0_ne this
  have hCne : epSpanMatrix (liftMatrix p G) ≠ ⊥ :=
    (resCode_ne_bot_iff_of_isFree hfree).mp
      (by rw [resCode_epSpanMatrix_liftMatrix, hgen]; exact htop_ne)
  refine ⟨hLCD, ?_, ?_⟩
  · rw [hfree.hammingMinDist_eq_resCode hCne, resCode_epSpanMatrix_liftMatrix, hgen, hd_top]
  · rw [hfree.isEpMDS_iff_resCode, resCode_epSpanMatrix_liftMatrix, hgen]
    exact TauCeti.isMDS_top

/-- Verify that a $(n-1) \times n$ matrix $G$ orthogonal to a non-isotropic vector $h$ with at
least one zero entry generates an AMDS left $E_p$-LCD code of minimum distance $1$, and count
the weight-$1$ vectors in `G.generatedBy`. -/
theorem verify_free_epLCD_hyperplane_amds
    {p k n : ℕ} [Fact p.Prime]
    (G : Matrix (Fin k) (Fin n) (ZMod p))
    (h : Fin n → ZMod p)
    (hkn : k + 1 = n)
    (hdet : (G * Gᵀ).det ≠ 0)
    (horth : ∀ i : Fin k, ∑ j : Fin n, G i j * h j = 0)
    (hh : ∑ j : Fin n, h j * h j ≠ 0)
    (hzero : ∃ j : Fin n, h j = 0) :
    IsLeftLCD (epSpanMatrix (liftMatrix p G)) ∧
    Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = 1 ∧
    IsEpAMDS (epSpanMatrix (liftMatrix p G)) ∧
    (Finset.univ.filter fun a : Fin k → ZMod p ↦ hammingNorm (Matrix.vecMul a G) = 1).card =
      (Finset.univ.filter fun j : Fin n ↦ h j = 0).card * (p - 1) := by
  classical
  have ⟨hlin, hres_lcd⟩ :=
    (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G).mp hdet
  have hfree : IsFreeEpCode (epSpanMatrix (liftMatrix p G)) :=
    isFreeEpCode_epSpanMatrix_liftMatrix G
  have hLCD : IsLeftLCD (epSpanMatrix (liftMatrix p G)) := by
    rw [isLeftLCD_iff_isFree_and_resCode_isLCD, resCode_epSpanMatrix_liftMatrix]
    exact ⟨hfree, hres_lcd⟩
  have hdim : Module.finrank (ZMod p) G.generatedBy = k := by
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hlin).symm
    rwa [Fintype.card_fin] at h
  let φ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x ↦ ∑ j : Fin n, x j * h j
      map_add' := fun x y ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum] }
  have hle_ker : G.generatedBy ≤ LinearMap.ker φ := by
    intro x hx
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
    rw [LinearMap.mem_ker]
    change ∑ j : Fin n, (∑ i : Fin k, a i * G i j) * h j = 0
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, horth]
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker φ) = k := by
    have hsurj : Function.Surjective φ := by
      intro c
      refine ⟨(c * (φ h)⁻¹) • h, ?_⟩
      have hφh : φ h ≠ 0 := by simpa [φ] using hh
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφh, mul_one]
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at hrk
    omega
  have hgen_eq_ker : G.generatedBy = LinearMap.ker φ :=
    Submodule.eq_of_le_of_finrank_eq hle_ker (hdim.trans hker_dim.symm)
  rcases hzero with ⟨j0, hj0⟩
  let e0 : Fin n → ZMod p := Pi.single j0 (1 : ZMod p)
  have he0_mem : e0 ∈ G.generatedBy := by
    rw [hgen_eq_ker, LinearMap.mem_ker]
    change ∑ j : Fin n, (Pi.single j0 (1 : ZMod p) : Fin n → ZMod p) j * h j = 0
    rw [Finset.sum_eq_single j0]
    · simp [hj0]
    · intro j _ hne; simp [Pi.single_eq_of_ne hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ j0))
  have he0_ne : e0 ≠ 0 := by
    intro h0; have := congrFun h0 j0; simp [e0] at this
  have he0_norm : hammingNorm e0 = 1 := by
    have hflt : (Finset.univ.filter fun j : Fin n ↦ e0 j ≠ 0) = {j0} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, e0]
      by_cases hj : j = j0
      · subst hj; simp
      · simp [hj]
    rw [hammingNorm, hflt, Finset.card_singleton]
  have hne_bot : G.generatedBy ≠ ⊥ := by
    intro hbot; rw [hbot, Submodule.mem_bot] at he0_mem; exact he0_ne he0_mem
  have hd_res : Set.hammingMinDist (G.generatedBy : Set (Fin n → ZMod p)) = 1 := by
    apply le_antisymm
    · exact (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) he0_mem he0_ne).trans
        he0_norm.le
    · rw [Nat.succ_le_iff, Set.hammingMinDist_pos_iff]
      exact ⟨0, Submodule.zero_mem _, e0, he0_mem, he0_ne.symm⟩
  have hCne : epSpanMatrix (liftMatrix p G) ≠ ⊥ :=
    (resCode_ne_bot_iff_of_isFree hfree).mp
      (by rw [resCode_epSpanMatrix_liftMatrix]; exact hne_bot)
  have hd_C : Set.hammingMinDist (epSpanMatrix (liftMatrix p G) : Set (Fin n → Ep p)) = 1 := by
    rw [hfree.hammingMinDist_eq_resCode hCne, resCode_epSpanMatrix_liftMatrix, hd_res]
  have hamds : IsEpAMDS (epSpanMatrix (liftMatrix p G)) := by
    rw [hfree.isEpAMDS_iff_resCode, resCode_epSpanMatrix_liftMatrix, TauCeti.isAMDS_def]
    refine ⟨hne_bot, ?_⟩
    rw [hdim, hd_res, Fintype.card_fin]
    exact hkn
  have hinj : Function.Injective (fun a : Fin k → ZMod p ↦ Matrix.vecMul a G) := by
    intro a b hab
    funext i
    have hsum : ∑ j : Fin k, (a j - b j) • G.row j = 0 := by
      funext col
      have hcol := congrFun hab col
      simp only [Matrix.vecMul, dotProduct] at hcol
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hcol
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin (a - b) hsum i)
  let Z : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ h j = 0
  let NZ : Finset (ZMod p) := Finset.univ.filter fun c : ZMod p ↦ c ≠ 0
  have hnz_card : NZ.card = p - 1 := by
    have heq : NZ = Finset.univ.erase (0 : ZMod p) := by
      ext c; simp [NZ, Finset.mem_erase]
    rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
  have hex_single : ∀ p0 : Fin n × ZMod p, p0 ∈ Z ×ˢ NZ →
      ∃ a : Fin k → ZMod p, Matrix.vecMul a G = (Pi.single p0.1 p0.2 : Fin n → ZMod p) := by
    rintro ⟨j, c⟩ hjc
    simp only [Finset.mem_product, Z, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hjc
    have hmem : (Pi.single j c : Fin n → ZMod p) ∈ G.generatedBy := by
      rw [hgen_eq_ker, LinearMap.mem_ker]
      change ∑ col : Fin n, (Pi.single j c : Fin n → ZMod p) col * h col = 0
      rw [Finset.sum_eq_single j]
      · simp [hjc.1]
      · intro col _ hne; simp [Pi.single_eq_of_ne hne]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
    exact Matrix.mem_generatedBy_iff.mp hmem
  choose g hg using fun p0 : {p0 // p0 ∈ Z ×ˢ NZ} ↦ hex_single p0.1 p0.2
  have hg_inj : Function.Injective g := by
    rintro ⟨⟨j₁, c₁⟩, h1⟩ ⟨⟨j₂, c₂⟩, h2⟩ h12
    have heq1 : (Pi.single j₁ c₁ : Fin n → ZMod p) = Pi.single j₂ c₂ := by
      rw [← hg ⟨⟨j₁, c₁⟩, h1⟩, ← hg ⟨⟨j₂, c₂⟩, h2⟩, h12]
    simp only [Finset.mem_product, Z, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hj : j₁ = j₂ := by
      by_contra hne
      have := congrFun heq1 j₁
      simp [Pi.single_eq_of_ne hne, h1.2] at this
    subst hj
    have hc : c₁ = c₂ := by simpa using congrFun heq1 j₁
    subst hc
    rfl
  have hbij :
      (Finset.univ.filter fun a : Fin k → ZMod p ↦ hammingNorm (Matrix.vecMul a G) = 1).card =
      (Z ×ˢ NZ).card := by
    symm
    refine Finset.card_bij (fun p0 hp0 ↦ g ⟨p0, hp0⟩) ?_ ?_ ?_
    · intro p0 hp0
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hg ⟨p0, hp0⟩]
      simp only [Finset.mem_product, Z, NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hp0
      have hflt : (Finset.univ.filter fun col : Fin n ↦
          (Pi.single p0.1 p0.2 : Fin n → ZMod p) col ≠ 0) = {p0.1} := by
        ext col
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        by_cases hcol : col = p0.1
        · subst hcol; simp [hp0.2]
        · simp [hcol]
      rw [hammingNorm, hflt, Finset.card_singleton]
    · intro p₁ hp₁ p₂ hp₂ h12
      exact congrArg Subtype.val (hg_inj h12)
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp ha
      have hj_mem : j ∈ Finset.univ.filter fun col : Fin n ↦ Matrix.vecMul a G col ≠ 0 := by
        rw [hj]; exact Finset.mem_singleton_self j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj_mem
      have hsingle : Matrix.vecMul a G = (Pi.single j (Matrix.vecMul a G j) : Fin n → ZMod p) := by
        funext col
        by_cases hcol : col = j
        · subst hcol; simp
        · rw [Pi.single_eq_of_ne hcol]
          by_contra hnz
          have hmem' : col ∈ Finset.univ.filter fun col : Fin n ↦ Matrix.vecMul a G col ≠ 0 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
          rw [hj, Finset.mem_singleton] at hmem'
          exact hcol hmem'
      have hker_a : φ (Matrix.vecMul a G) = 0 := by
        rw [← LinearMap.mem_ker, ← hgen_eq_ker]
        exact Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩
      have hhj0 : h j = 0 := by
        have hsum0 : ∑ col : Fin n,
            (Pi.single j (Matrix.vecMul a G j) : Fin n → ZMod p) col * h col = 0 := by
          rw [← hsingle]; exact hker_a
        rw [Finset.sum_eq_single j] at hsum0
        · simp only [Pi.single_eq_same, mul_eq_zero] at hsum0
          exact hsum0.resolve_left hj_mem
        · intro col _ hne; simp [Pi.single_eq_of_ne hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ j))
      have hp0_mem : (j, Matrix.vecMul a G j) ∈ Z ×ˢ NZ := by
        simp [Z, NZ, hhj0, hj_mem]
      refine ⟨(j, Matrix.vecMul a G j), hp0_mem, hinj ?_⟩
      exact (hg ⟨(j, Matrix.vecMul a G j), hp0_mem⟩).trans hsingle.symm
  refine ⟨hLCD, hd_C, hamds, ?_⟩
  rw [hbij, Finset.card_product, hnz_card]

private lemma hammingNorm_monomialEquiv {F ι : Type*} [Field F] [Fintype ι]
    [DecidableEq F] (u : ι → Fˣ) (e : ι ≃ ι) (x : ι → F) :
    hammingNorm (TauCeti.monomialEquiv u e x) = hammingNorm x := by
  classical
  simp only [hammingNorm]
  refine Finset.card_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
      TauCeti.monomialEquiv_apply] at hj ⊢
    intro hx0
    exact hj (by simp [hx0])
  · intro j₁ _ j₂ _ h
    exact e.symm.injective h
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi ⊢
    refine ⟨e i, ?_, Equiv.symm_apply_apply e i⟩
    simp only [TauCeti.monomialEquiv_apply, Equiv.symm_apply_apply, mul_eq_zero,
      Units.ne_zero, false_or]
    exact hi

private lemma weightCount_le_of_isMonomialEquivalent
    {p k n w : ℕ} [Fact p.Prime]
    {G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod p)}
    (hdet₁ : (G₁ * G₁ᵀ).det ≠ 0) (hdet₂ : (G₂ * G₂ᵀ).det ≠ 0)
    (hmeq : TauCeti.IsMonomialEquivalent G₁.generatedBy G₂.generatedBy) :
    (Finset.univ.filter fun a : Fin k → ZMod p ↦
      hammingNorm (Matrix.vecMul a G₁) = w).card ≤
    (Finset.univ.filter fun b : Fin k → ZMod p ↦
      hammingNorm (Matrix.vecMul b G₂) = w).card := by
  classical
  have hlin₁ := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G₁).mp hdet₁ |>.1
  have hlin₂ := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G₂).mp hdet₂ |>.1
  have hinj₁ : Function.Injective (fun a : Fin k → ZMod p ↦ Matrix.vecMul a G₁) := by
    intro a b hab
    funext i
    have hsum : ∑ j : Fin k, (a j - b j) • G₁.row j = 0 := by
      funext col
      have hcol := congrFun hab col
      simp only [Matrix.vecMul, dotProduct] at hcol
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hcol
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin₁ (a - b) hsum i)
  have hinj₂ : Function.Injective (fun b : Fin k → ZMod p ↦ Matrix.vecMul b G₂) := by
    intro a b hab
    funext i
    have hsum : ∑ j : Fin k, (a j - b j) • G₂.row j = 0 := by
      funext col
      have hcol := congrFun hab col
      simp only [Matrix.vecMul, dotProduct] at hcol
      simp only [Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Pi.zero_apply, smul_eq_mul,
        sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
      exact hcol
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlin₂ (a - b) hsum i)
  rcases TauCeti.isMonomialEquivalent_iff.mp hmeq with ⟨u, e, hmap⟩
  have hex_b : ∀ a : Fin k → ZMod p,
      ∃ b : Fin k → ZMod p,
        Matrix.vecMul b G₂ = TauCeti.monomialEquiv u e (Matrix.vecMul a G₁) := by
    intro a
    have hmem : TauCeti.monomialEquiv u e (Matrix.vecMul a G₁) ∈ G₂.generatedBy := by
      rw [← hmap]
      exact Submodule.mem_map.mpr
        ⟨Matrix.vecMul a G₁, Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩, rfl⟩
    exact Matrix.mem_generatedBy_iff.mp hmem
  choose f hf using hex_b
  have hf_inj : Function.Injective f := by
    intro a₁ a₂ h12
    have heq1 : Matrix.vecMul (f a₁) G₂ = Matrix.vecMul (f a₂) G₂ :=
      congrArg (Matrix.vecMul · G₂) h12
    rw [hf a₁, hf a₂] at heq1
    exact hinj₁ ((TauCeti.monomialEquiv u e).injective heq1)
  have hf_img : Finset.image f
      (Finset.univ.filter fun a : Fin k → ZMod p ↦ hammingNorm (Matrix.vecMul a G₁) = w) ⊆
      Finset.univ.filter fun b : Fin k → ZMod p ↦ hammingNorm (Matrix.vecMul b G₂) = w := by
    intro b hb
    rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [hf a, hammingNorm_monomialEquiv, ha]
  calc (Finset.univ.filter fun a : Fin k → ZMod p ↦
        hammingNorm (Matrix.vecMul a G₁) = w).card
      = (Finset.image f
          (Finset.univ.filter fun a : Fin k → ZMod p ↦
            hammingNorm (Matrix.vecMul a G₁) = w)).card :=
        (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (Finset.univ.filter fun b : Fin k → ZMod p ↦
        hammingNorm (Matrix.vecMul b G₂) = w).card :=
        Finset.card_le_card hf_img

/-- Two full-rank generator matrices of different row counts generate monomial inequivalent free
$E_p$-codes. -/
theorem not_isEpMonomialEquivalent_of_dim_ne
    {p k₁ k₂ n : ℕ} [Fact p.Prime]
    (G₁ : Matrix (Fin k₁) (Fin n) (ZMod p)) (G₂ : Matrix (Fin k₂) (Fin n) (ZMod p))
    (hdet₁ : (G₁ * G₁ᵀ).det ≠ 0) (hdet₂ : (G₂ * G₂ᵀ).det ≠ 0) (hk : k₁ ≠ k₂) :
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix p G₁))
        (epSpanMatrix (liftMatrix p G₂)) := by
  intro heq
  have hmeq : TauCeti.IsMonomialEquivalent G₁.generatedBy G₂.generatedBy := by
    simpa [resCode_epSpanMatrix_liftMatrix] using
      (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        (isFreeEpCode_epSpanMatrix_liftMatrix G₁)
        (isFreeEpCode_epSpanMatrix_liftMatrix G₂)).mp heq
  have hlin₁ := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G₁).mp hdet₁ |>.1
  have hlin₂ := (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G₂).mp hdet₂ |>.1
  have hdim₁ : Module.finrank (ZMod p) G₁.generatedBy = k₁ := by
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G₁) hlin₁).symm
    rwa [Fintype.card_fin] at h
  have hdim₂ : Module.finrank (ZMod p) G₂.generatedBy = k₂ := by
    have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G₂) hlin₂).symm
    rwa [Fintype.card_fin] at h
  exact hk (hdim₁.symm.trans (hmeq.finrank_eq.trans hdim₂))

/-- Two codes of different Hamming minimum distances are not monomial equivalent over $E_p$. -/
theorem not_isEpMonomialEquivalent_of_dist_ne
    {p k₁ k₂ n d₁ d₂ : ℕ} [Fact p.Prime]
    (G₁ : Matrix (Fin k₁) (Fin n) (ZMod p)) (G₂ : Matrix (Fin k₂) (Fin n) (ZMod p))
    (hd₁ : Set.hammingMinDist (epSpanMatrix (liftMatrix p G₁) : Set (Fin n → Ep p)) = d₁)
    (hd₂ : Set.hammingMinDist (epSpanMatrix (liftMatrix p G₂) : Set (Fin n → Ep p)) = d₂)
    (hd : d₁ ≠ d₂) :
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix p G₁))
        (epSpanMatrix (liftMatrix p G₂)) := by
  intro heq
  exact hd (hd₁.symm.trans (heq.hammingMinDist_eq.trans hd₂))

/-- Two full-rank generator matrices whose residue codes have different numbers of vectors of
Hamming weight $w$ generate monomial inequivalent free $E_p$-codes. -/
theorem not_isEpMonomialEquivalent_of_weightCount_ne
    {p k n w : ℕ} [Fact p.Prime]
    (G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod p))
    (hdet₁ : (G₁ * G₁ᵀ).det ≠ 0) (hdet₂ : (G₂ * G₂ᵀ).det ≠ 0)
    (hcnt : (Finset.univ.filter fun a : Fin k → ZMod p ↦
        hammingNorm (Matrix.vecMul a G₁) = w).card ≠
      (Finset.univ.filter fun b : Fin k → ZMod p ↦
        hammingNorm (Matrix.vecMul b G₂) = w).card) :
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix p G₁))
        (epSpanMatrix (liftMatrix p G₂)) := by
  intro heq
  have hmeq : TauCeti.IsMonomialEquivalent G₁.generatedBy G₂.generatedBy := by
    simpa [resCode_epSpanMatrix_liftMatrix] using
      (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        (isFreeEpCode_epSpanMatrix_liftMatrix G₁)
        (isFreeEpCode_epSpanMatrix_liftMatrix G₂)).mp heq
  exact hcnt (le_antisymm
    (weightCount_le_of_isMonomialEquivalent hdet₁ hdet₂ hmeq)
    (weightCount_le_of_isMonomialEquivalent hdet₂ hdet₁ hmeq.symm))

/-- Two $(n-1) \times n$ hyperplane $\mathbb{F}_p$-LCD generator matrices orthogonal to
non-isotropic vectors $h_1, h_2$ with different numbers of zero coordinates generate monomial
inequivalent free $E_p$-codes. -/
theorem not_isEpMonomialEquivalent_of_hyperplane_zeros_ne
    {p k n : ℕ} [Fact p.Prime]
    (G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod p))
    (h₁ h₂ : Fin n → ZMod p)
    (hkn : k + 1 = n)
    (hdet₁ : (G₁ * G₁ᵀ).det ≠ 0) (hdet₂ : (G₂ * G₂ᵀ).det ≠ 0)
    (horth₁ : ∀ i : Fin k, ∑ j : Fin n, G₁ i j * h₁ j = 0)
    (horth₂ : ∀ i : Fin k, ∑ j : Fin n, G₂ i j * h₂ j = 0)
    (hh₁ : ∑ j : Fin n, h₁ j * h₁ j ≠ 0)
    (hh₂ : ∑ j : Fin n, h₂ j * h₂ j ≠ 0)
    (hzero₁ : ∃ j : Fin n, h₁ j = 0)
    (hzero₂ : ∃ j : Fin n, h₂ j = 0)
    (hcard : (Finset.univ.filter fun j : Fin n ↦ h₁ j = 0).card ≠
      (Finset.univ.filter fun j : Fin n ↦ h₂ j = 0).card) :
    ¬ IsEpMonomialEquivalent (epSpanMatrix (liftMatrix p G₁))
        (epSpanMatrix (liftMatrix p G₂)) := by
  have h1 := (verify_free_epLCD_hyperplane_amds G₁ h₁ hkn hdet₁ horth₁ hh₁ hzero₁).2.2.2
  have h2 := (verify_free_epLCD_hyperplane_amds G₂ h₂ hkn hdet₂ horth₂ hh₂ hzero₂).2.2.2
  have hp : 0 < p - 1 := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  refine not_isEpMonomialEquivalent_of_weightCount_ne G₁ G₂ hdet₁ hdet₂ (w := 1) ?_
  rw [h1, h2]
  intro heq
  exact hcard (Nat.eq_of_mul_eq_mul_right hp heq)

/-- Two $E_p$-linear codes of different minimum Hamming distances are not monomial equivalent
over $E_p$. -/
theorem not_isEpMonomialEquivalent_of_dist_ne_codes
    {p : ℕ} [Fact p.Prime] {ι κ : Type*} [Fintype ι] [Fintype κ]
    {C₁ : EpCode p ι} {C₂ : EpCode p κ} {d₁ d₂ : ℕ}
    (hd₁ : Set.hammingMinDist (C₁ : Set (ι → Ep p)) = d₁)
    (hd₂ : Set.hammingMinDist (C₂ : Set (κ → Ep p)) = d₂)
    (hd : d₁ ≠ d₂) :
    ¬ IsEpMonomialEquivalent C₁ C₂ := by
  intro heq
  exact hd (hd₁.symm.trans (heq.hammingMinDist_eq.trans hd₂))

/-- An MDS code and an AMDS code of the same length and minimum Hamming distance over $E_p$ are
not monomial equivalent over $E_p$. -/
theorem not_isEpMonomialEquivalent_of_isEpMDS_of_isEpAMDS
    {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {C₁ C₂ : EpCode p ι}
    (hd : Set.hammingMinDist (C₁ : Set (ι → Ep p)) =
      Set.hammingMinDist (C₂ : Set (ι → Ep p)))
    (hmds : IsEpMDS C₁) (hamds : IsEpAMDS C₂) :
    ¬ IsEpMonomialEquivalent C₁ C₂ := by
  intro heq
  have hcard : Fintype.card (Ep p) ^
      (Fintype.card ι - Set.hammingMinDist (C₁ : Set (ι → Ep p)) + 1) =
      Fintype.card (Ep p) ^
      (Fintype.card ι - Set.hammingMinDist (C₂ : Set (ι → Ep p))) :=
    ((isEpMDS_iff C₁).mp hmds).2.symm.trans (heq.card_eq.trans ((isEpAMDS_iff C₂).mp hamds).2)
  have hgt1 : 1 < Fintype.card (Ep p) := by
    rw [Ep.card_eq]
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    nlinarith
  have hexp := (Nat.pow_right_inj hgt1).mp hcard
  omega

/-- Certify pairwise monomial inequivalence across an indexed family of $E_p$-codes of length $n$
using their minimum-distance and MDS/AMDS tags, checking only the explicitly listed same-tag pairs
`(i, j)` with `i < j`. -/
theorem pairwise_not_isEpMonomialEquivalent_of_tags
    {p m n : ℕ} [Fact p.Prime]
    (codes : Fin m → EpCode p (Fin n))
    (dist : Fin m → ℕ)
    (isMDS : Fin m → Bool)
    (hdist : ∀ i : Fin m, Set.hammingMinDist (codes i : Set (Fin n → Ep p)) = dist i)
    (hclass : ∀ i : Fin m, if isMDS i then IsEpMDS (codes i) else IsEpAMDS (codes i))
    (sameTagPairs : List (Fin m × Fin m))
    (hcov : ∀ i j : Fin m, i.1 < j.1 → dist i = dist j → isMDS i = isMDS j →
      (i, j) ∈ sameTagPairs)
    (hsame : ∀ pq ∈ sameTagPairs, ¬ IsEpMonomialEquivalent (codes pq.1) (codes pq.2)) :
    ∀ i j : Fin m, i ≠ j → ¬ IsEpMonomialEquivalent (codes i) (codes j) := by
  intro i j hij
  by_cases hdeq : dist i = dist j
  · by_cases hmeq : isMDS i = isMDS j
    · rcases lt_trichotomy i.1 j.1 with hlt | heqv | hgt
      · exact hsame (i, j) (hcov i j hlt hdeq hmeq)
      · exact absurd (Fin.ext heqv) hij
      · have hne := hsame (j, i) (hcov j i hgt hdeq.symm hmeq.symm)
        exact fun heq ↦ hne heq.symm
    · cases h1 : isMDS i <;> cases h2 : isMDS j
      · exact absurd (h1.trans h2.symm) hmeq
      · have hA : IsEpAMDS (codes i) := by simpa [h1] using hclass i
        have hM : IsEpMDS (codes j) := by simpa [h2] using hclass j
        have hne := not_isEpMonomialEquivalent_of_isEpMDS_of_isEpAMDS
          ((hdist j).trans ((hdeq.symm).trans (hdist i).symm)) hM hA
        exact fun heq ↦ hne heq.symm
      · have hM : IsEpMDS (codes i) := by simpa [h1] using hclass i
        have hA : IsEpAMDS (codes j) := by simpa [h2] using hclass j
        exact not_isEpMonomialEquivalent_of_isEpMDS_of_isEpAMDS
          ((hdist i).trans (hdeq.trans (hdist j).symm)) hM hA
      · exact absurd (h1.trans h2.symm) hmeq
  · exact not_isEpMonomialEquivalent_of_dist_ne_codes (hdist i) (hdist j) hdeq

end TableVerificationHelpers

section ExhaustivenessHelpers

/-- Lift a monomial equivalence between `resCode C` and `G.generatedBy` to an $E_p$-monomial
equivalence between a left $E_p$-LCD code `C` and `epSpanMatrix (liftMatrix p G)`. -/
theorem epMonomialEquiv_of_resCode
    {p n k : ℕ} [Fact p.Prime] {C : EpCode p (Fin n)}
    (hLCD : IsLeftLCD C) (G : Matrix (Fin k) (Fin n) (ZMod p))
    (hres : TauCeti.IsMonomialEquivalent (resCode C) G.generatedBy) :
    IsEpMonomialEquivalent C (epSpanMatrix (liftMatrix p G)) := by
  rw [isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent hLCD.isFreeEpCode
    (isFreeEpCode_epSpanMatrix_liftMatrix G), resCode_epSpanMatrix_liftMatrix]
  exact hres

private def boolSign {p : ℕ} [Fact p.Prime] (b : Bool) : (ZMod p)ˣ :=
  if b then 1 else -1

private lemma boolSign_coe {p : ℕ} [Fact p.Prime] (b : Bool) :
    (boolSign (p := p) b : ZMod p) = if b then 1 else -1 := by
  cases b <;> simp [boolSign]

private lemma zmod_unit_eq_boolSign {p : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    (c : (ZMod p)ˣ) : ∃ b : Bool, boolSign b = c := by
  have h1 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
  have h2 : ∀ x : ZMod 3, x ≠ 0 → x = 1 ∨ x = -1 := by decide
  rcases hp23 with rfl | rfl
  · exact ⟨true, Units.ext (h1 _ c.ne_zero).symm⟩
  · rcases h2 _ c.ne_zero with h | h
    · exact ⟨true, Units.ext (by simp [boolSign, h])⟩
    · exact ⟨false, Units.ext (by simp [boolSign, h])⟩

private lemma dotProduct_monomialEquiv_zmod23 {p n : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    (u : Fin n → (ZMod p)ˣ) (e : Fin n ≃ Fin n) (x y : Fin n → ZMod p) :
    TauCeti.monomialEquiv u e x ⬝ᵥ TauCeti.monomialEquiv u e y = x ⬝ᵥ y := by
  have hex : ∀ i : Fin n, ∃ v : ℤˣ, (v : ZMod p) = (u i : ZMod p) := fun i ↦ by
    obtain ⟨b, hb⟩ := zmod_unit_eq_boolSign hp23 (u i)
    cases b
    · exact ⟨-1, by simpa [boolSign] using congrArg Units.val hb⟩
    · exact ⟨1, by simpa [boolSign] using congrArg Units.val hb⟩
  choose v hv using hex
  rw [TauCeti.monomialEquiv_eq_signedEquiv_of_intUnits u e v hv]
  exact TauCeti.dotProduct_signedEquiv v e x y

/-- Over $\mathbb{F}_2$ and $\mathbb{F}_3$, monomial equivalence preserves the LCD property. -/
theorem isLCD_iff_of_isMonomialEquivalent_zmod23
    {p n : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {D₁ D₂ : LinearCode (ZMod p) (Fin n)}
    (h : TauCeti.IsMonomialEquivalent D₁ D₂) :
    Submodule.IsLCD D₁ ↔ Submodule.IsLCD D₂ := by
  rcases TauCeti.isMonomialEquivalent_iff.mp h with ⟨u, e, rfl⟩
  let f : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p) := TauCeti.monomialEquiv u e
  have hdual : Submodule.euclideanDual (D₁.map f.toLinearMap) =
      (Submodule.euclideanDual D₁).map f.toLinearMap := by
    ext y
    simp only [Submodule.mem_euclideanDual, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hy
      refine ⟨f.symm y, fun x hx ↦ ?_, f.apply_symm_apply y⟩
      have hxy := hy (f x) ⟨x, hx, rfl⟩
      have hdot := dotProduct_monomialEquiv_zmod23 hp23 u e x (f.symm y)
      have hf : f (f.symm y) = y := f.apply_symm_apply y
      change (f x ⬝ᵥ f (f.symm y)) = (x ⬝ᵥ f.symm y) at hdot
      rw [hf] at hdot; exact hdot.symm.trans hxy
    · rintro ⟨z, hz, rfl⟩ w ⟨x, hx, rfl⟩
      rw [dotProduct_monomialEquiv_zmod23 hp23 u e x z]; exact hz x hx
  have hmap : D₁.map f.toLinearMap ⊓ (Submodule.euclideanDual D₁).map f.toLinearMap =
      (D₁ ⊓ Submodule.euclideanDual D₁).map f.toLinearMap := by
    ext y; simp only [Submodule.mem_inf, Submodule.mem_map, LinearEquiv.coe_coe]; constructor
    · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, hx₂eq⟩⟩
      obtain rfl : x₂ = x₁ := f.injective hx₂eq
      exact ⟨x₂, ⟨hx₁, hx₂⟩, rfl⟩
    · rintro ⟨x, ⟨hx₁, hx₂⟩, rfl⟩; exact ⟨⟨x, hx₁, rfl⟩, ⟨x, hx₂, rfl⟩⟩
  rw [Submodule.isLCD_iff_inf_eq_bot, Submodule.isLCD_iff_inf_eq_bot]
  change D₁ ⊓ Submodule.euclideanDual D₁ = ⊥ ↔
    D₁.map f.toLinearMap ⊓ Submodule.euclideanDual (D₁.map f.toLinearMap) = ⊥
  rw [hdual, hmap]
  refine ⟨fun hbot ↦ by rw [hbot, Submodule.map_bot], fun hbot ↦ eq_bot_iff.mpr fun x hx ↦ ?_⟩
  have hm : f x ∈ (⊥ : Submodule (ZMod p) (Fin n → ZMod p)) :=
    hbot ▸ Submodule.mem_map_of_mem hx
  exact f.injective (by simpa using hm)

/-- Certify monomial equivalence between two equal-rank generator matrices over $\mathbb{F}_p$
using an explicit coordinate scaling, permutation, and row-combination matrix `C_coeff`. -/
theorem isMonomialEquivalent_of_row_eq_vecMul
    {p k n : ℕ} [Fact p.Prime]
    (G₁ G₂ : Matrix (Fin k) (Fin n) (ZMod p))
    (hdim1 : Module.finrank (ZMod p) G₁.generatedBy = k)
    (hdim2 : Module.finrank (ZMod p) G₂.generatedBy = k)
    (u : Fin n → Bool) (perm inv : Fin n → Fin n)
    (hperm : ∀ j, perm (inv j) = j) (hinv : ∀ j, inv (perm j) = j)
    (C_coeff : Matrix (Fin k) (Fin k) (ZMod p))
    (hmatch : ∀ i j,
      (if u (inv j) then (1 : ZMod p) else -1) * G₁ i (inv j) = ∑ r, C_coeff i r * G₂ r j) :
    TauCeti.IsMonomialEquivalent G₁.generatedBy G₂.generatedBy := by
  let e : Fin n ≃ Fin n := ⟨perm, inv, hinv, hperm⟩
  rw [TauCeti.isMonomialEquivalent_iff]
  refine ⟨fun i ↦ boolSign (p := p) (u i), e, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · intro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
    refine Matrix.mem_generatedBy_iff.mpr ⟨Matrix.vecMul a C_coeff, ?_⟩
    funext j
    simp only [LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Matrix.vecMul, dotProduct,
      boolSign_coe]
    symm
    have hej : e.symm j = inv j := rfl
    rw [hej, Finset.mul_sum]
    calc
      ∑ i, (if u (inv j) then (1 : ZMod p) else -1) * (a i * G₁ i (inv j))
        = ∑ i, a i * ((if u (inv j) then (1 : ZMod p) else -1) * G₁ i (inv j)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i, a i * ∑ r, C_coeff i r * G₂ r j :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hmatch i j]
      _ = ∑ i, ∑ r, a i * C_coeff i r * G₂ r j := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ r, (∑ i, a i * C_coeff i r) * G₂ r j := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_mul]
  · rw [LinearEquiv.finrank_map_eq, hdim1, hdim2]

/-- A full-dimensional $\mathbb{F}_p$-linear code of length $n$ is monomial equivalent to the code
generated by the $n \times n$ identity matrix. -/
theorem isMonomialEquivalent_of_finrank_eq_n
    {p n : ℕ} [Fact p.Prime] {D : LinearCode (ZMod p) (Fin n)}
    (hdim : Module.finrank (ZMod p) D = n) :
    TauCeti.IsMonomialEquivalent D (1 : Matrix (Fin n) (Fin n) (ZMod p)).generatedBy := by
  have htop : D = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_pi] using hdim)
  have hgen : (1 : Matrix (Fin n) (Fin n) (ZMod p)).generatedBy = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ Matrix.mem_generatedBy_iff.mpr ⟨x, by simp⟩
  rw [htop, hgen]

/-- Canonical weight-$w$ vector `(1, ..., 1, 0, ..., 0)` of length `n`. -/
@[expose] def rep1 (p n w : ℕ) : Fin n → ZMod p :=
  fun j ↦ if j.1 < w then 1 else 0

private lemma rep1_ne_zero {p n w : ℕ} [Fact p.Prime] (hw1 : 1 ≤ w) (hwn : w ≤ n) :
    rep1 p n w ≠ 0 := fun h ↦ by
  have h0 := congrFun h ⟨0, lt_of_lt_of_le hw1 hwn⟩
  have h0lt : (0 : ℕ) < w := by omega
  simp [rep1, h0lt] at h0

private lemma exists_perm_scale_eq_rep1 {p m : ℕ} [Fact p.Prime] (v : Fin m → ZMod p) :
    ∃ (u : Fin m → (ZMod p)ˣ) (τ : Equiv.Perm (Fin m)),
      ∀ c, (u (τ c) : ZMod p) * v (τ c) = rep1 p m (hammingNorm v) c := by
  classical
  let s : Finset (Fin m) := Finset.univ.filter fun j ↦ v j ≠ 0
  let w : ℕ := s.card
  have hwn : w ≤ m := by simpa [Fintype.card_fin] using Finset.card_le_univ s
  have hsc : sᶜ.card = m - w := by rw [Finset.card_compl, Fintype.card_fin]
  let e₁ : Fin w ≃ s := (s.equivFin).symm
  let e₂ : Fin (m - w) ≃ ↥(sᶜ : Finset (Fin m)) := (sᶜ.equivFinOfCardEq hsc).symm
  let σ : Fin w ⊕ Fin (m - w) ≃ Fin m :=
    { toFun := Sum.elim (fun i ↦ (e₁ i).1) (fun j ↦ (e₂ j).1)
      invFun := fun k ↦ if hk : k ∈ s then Sum.inl (e₁.symm ⟨k, hk⟩)
                        else Sum.inr (e₂.symm ⟨k, Finset.mem_compl.mpr hk⟩)
      left_inv := fun x ↦ by
        rcases x with i | j
        · simp [(e₁ i).2]
        · simp [Finset.mem_compl.mp (e₂ j).2]
      right_inv := fun k ↦ by by_cases hk : k ∈ s <;> simp [hk] }
  let τ : Equiv.Perm (Fin m) :=
    (finCongr (by omega : m = w + (m - w))).trans (finSumFinEquiv.symm.trans σ)
  let u : Fin m → (ZMod p)ˣ := fun i ↦ if hi : v i ≠ 0 then (Units.mk0 (v i) hi)⁻¹ else 1
  refine ⟨u, τ, fun c ↦ ?_⟩
  by_cases hc : c.1 < w
  · have hfin : finSumFinEquiv.symm (finCongr (by omega : m = w + (m - w)) c) =
        Sum.inl ⟨c.1, hc⟩ := by
      apply finSumFinEquiv.injective; simp [Fin.ext_iff]
    have hτ_mem : τ c ∈ s := by
      simp only [τ, Equiv.trans_apply, hfin, σ, Equiv.coe_fn_mk, Sum.elim_inl]
      exact (e₁ ⟨c.1, hc⟩).2
    have hv_ne : v (τ c) ≠ 0 := (Finset.mem_filter.mp hτ_mem).2
    simp [u, hv_ne, rep1, hc, hammingNorm, w, s]
  · have hsub : c.1 - w < m - w := by omega
    have hfin : finSumFinEquiv.symm (finCongr (by omega : m = w + (m - w)) c) =
        Sum.inr ⟨c.1 - w, hsub⟩ := by
      apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
    have hτ_not : τ c ∉ s := by
      simp only [τ, Equiv.trans_apply, hfin, σ, Equiv.coe_fn_mk, Sum.elim_inr]
      exact Finset.mem_compl.mp (e₂ ⟨c.1 - w, hsub⟩).2
    have hv_eq : v (τ c) = 0 := by
      by_contra hne
      exact hτ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    simp [hv_eq, rep1, hc, hammingNorm, w, s]

/-- Every $1$-dimensional $\mathbb{F}_p$-linear code $D$ of length $n$ is monomial equivalent to
the span of `rep1 p n w`, where `w` is its minimum Hamming distance; if $p \in \{2, 3\}$ and $D$
is LCD, then `(w : ZMod p) ≠ 0`. -/
theorem isMonomialEquivalent_rep1_of_finrank_one
    {p n : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    {D : LinearCode (ZMod p) (Fin n)} (hdim : Module.finrank (ZMod p) D = 1) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ n ∧
      w = Set.hammingMinDist (D : Set (Fin n → ZMod p)) ∧
      (Submodule.IsLCD D → (w : ZMod p) ≠ 0) ∧
      TauCeti.IsMonomialEquivalent D (Matrix.of ![rep1 p n w]).generatedBy := by
  classical
  have hDne : D ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hdim
    omega
  have hex : ∃ v ∈ D, v ≠ 0 := by
    by_contra h
    push Not at h
    exact hDne (eq_bot_iff.mpr h)
  rcases hex with ⟨v, hvD, hv0⟩
  have hspan : Submodule.span (ZMod p) {v} = D := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvD)
    · rw [finrank_span_singleton hv0, hdim]
  let w : ℕ := hammingNorm v
  have hw1 : 1 ≤ w := by
    have hpos : 0 < w := Finset.card_pos.mpr (by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hv0; funext j; by_contra hj
      have hm : j ∈ Finset.univ.filter (fun k ↦ v k ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hemp] at hm; simp at hm)
    omega
  have hwn : w ≤ n := by
    exact (Finset.card_le_univ (Finset.univ.filter fun j : Fin n ↦ v j ≠ 0)).trans_eq
      (Fintype.card_fin n)
  rcases exists_perm_scale_eq_rep1 v with ⟨u, τ, hmap⟩
  have hmap_v : TauCeti.monomialEquiv u τ.symm v = rep1 p n w := by
    funext j
    simp only [TauCeti.monomialEquiv_apply, Equiv.symm_symm]
    exact hmap j
  have hmeq : TauCeti.IsMonomialEquivalent D (Matrix.of ![rep1 p n w]).generatedBy := by
    rw [TauCeti.isMonomialEquivalent_iff]
    refine ⟨u, τ.symm, ?_⟩
    rw [← hspan]
    have hgen : (Matrix.of ![rep1 p n w]).generatedBy = Submodule.span (ZMod p) {rep1 p n w} := by
      ext x; rw [Matrix.mem_generatedBy_iff, Submodule.mem_span_singleton]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a 0, by rw [← ha]; funext j; simp [Matrix.vecMul, dotProduct]⟩,
             fun ⟨c, hc⟩ ↦ ⟨![c], by rw [← hc]; funext j; simp [Matrix.vecMul, dotProduct]⟩⟩
    rw [hgen, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, hmap_v]
  have hd_eq : w = Set.hammingMinDist (D : Set (Fin n → ZMod p)) := by
    apply le_antisymm
    · refine (Set.le_hammingMinDist_iff_hammingNorm (E := D.toAddSubgroup)
        (fun h ↦ hDne (Submodule.toAddSubgroup_injective h)) (d := w)).mpr ?_
      intro y hy hy0
      change y ∈ D at hy
      rw [← hspan, Submodule.mem_span_singleton] at hy
      rcases hy with ⟨c, rfl⟩
      have hc0 : c ≠ 0 := by rintro rfl; exact hy0 (zero_smul _ _)
      have hsupp : Finset.univ.filter (fun j : Fin n ↦ (c • v) j ≠ 0) =
          Finset.univ.filter (fun j : Fin n ↦ v j ≠ 0) := by
        ext j; simp [hc0]
      change w ≤ hammingNorm (c • v)
      rw [hammingNorm, hsupp]
      rfl
    · exact Set.hammingMinDist_le_hammingNorm D.zero_mem hvD hv0
  refine ⟨w, hw1, hwn, hd_eq, ?_, hmeq⟩
  intro hLCD
  have hLCD_rep : Submodule.IsLCD (Matrix.of ![rep1 p n w]).generatedBy :=
    (isLCD_iff_of_isMonomialEquivalent_zmod23 hp23 hmeq).mp hLCD
  have hli : LinearIndependent (ZMod p) (Matrix.of ![rep1 p n w]).row := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    have h0 : c 0 • rep1 p n w = 0 := by simpa using hc
    rcases smul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h (rep1_ne_zero hw1 hwn)
  have hdet : ((Matrix.of ![rep1 p n w]) * (Matrix.of ![rep1 p n w])ᵀ).det ≠ 0 :=
    (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD _).mpr ⟨hli, hLCD_rep⟩
  have hsum : (∑ j : Fin n, rep1 p n w j * rep1 p n w j) = (w : ZMod p) := by
    have : ∀ j : Fin n, rep1 p n w j * rep1 p n w j = if j.1 < w then (1 : ZMod p) else 0 := by
      intro j; by_cases h : j.1 < w <;> simp [rep1, h]
    trans ∑ j : Fin n, if j.1 < w then (1 : ZMod p) else 0
    · exact Finset.sum_congr rfl fun j _ ↦ this j
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
    have hcard : (Finset.univ.filter fun j : Fin n ↦ j.1 < w).card = w := by
      refine Finset.card_eq_of_bijective (fun i hi ↦ ⟨i, lt_of_lt_of_le hi hwn⟩) ?_ ?_ ?_
      · intro a ha; exact ⟨a.1, (Finset.mem_filter.mp ha).2, rfl⟩
      · intro i hi; simp [hi]
      · intro _ _ _ _ h; exact Fin.mk.inj h
    simp [hcard]
  intro hw0
  apply hdet
  rw [Matrix.det_fin_one]
  simpa [Matrix.mul_apply, hsum] using hw0

/-- Every $(n-1)$-dimensional $\mathbb{F}_p$-LCD code ($n \ge 2$, $p \in \{2, 3\}$) is monomial
equivalent to `(Matrix.of ![rep1 p n w]).generatedBy.euclideanDual` for some $1 \le w \le n$ with
`(w : ZMod p) ≠ 0`. -/
theorem isMonomialEquivalent_dual_rep1_of_finrank_sub_one
    {p n : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3) (hn : 2 ≤ n)
    {D : LinearCode (ZMod p) (Fin n)} (hdim : Module.finrank (ZMod p) D = n - 1)
    (hLCD : Submodule.IsLCD D) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ n ∧ (w : ZMod p) ≠ 0 ∧
      TauCeti.IsMonomialEquivalent D
        (Submodule.euclideanDual (Matrix.of ![rep1 p n w]).generatedBy) := by
  have hdim_dual : Module.finrank (ZMod p) (Submodule.euclideanDual D) = 1 := by
    have hadd := Submodule.finrank_add_finrank_euclideanDual D
    rw [hdim, Fintype.card_fin] at hadd
    omega
  have hLCD_dual : Submodule.IsLCD (Submodule.euclideanDual D) := by
    rw [Submodule.isLCD_iff_inf_eq_bot] at hLCD ⊢
    rw [Submodule.euclideanDual_euclideanDual, inf_comm]
    exact hLCD
  rcases isMonomialEquivalent_rep1_of_finrank_one hp23 hdim_dual with
    ⟨w, hw1, hwn, _, hw0, hmeq⟩
  refine ⟨w, hw1, hwn, hw0 hLCD_dual, ?_⟩
  have hdual := hmeq.euclideanDual
  rwa [Submodule.euclideanDual_euclideanDual] at hdual

/-- Certify monomial equivalence between `(Matrix.of ![rep1 p n w]).generatedBy.euclideanDual` and
a listed $(n-1) \times n$ full-rank matrix `G` by exhibiting an orthogonal image of `rep1 p n w`. -/
theorem isMonomialEquivalent_euclideanDual_rep1_of_orth
    {p n w : ℕ} [Fact p.Prime] (hw1 : 1 ≤ w) (hwn : w ≤ n)
    (G : Matrix (Fin (n - 1)) (Fin n) (ZMod p))
    (hdet : (G * Gᵀ).det ≠ 0)
    (u : Fin n → Bool) (perm inv : Fin n → Fin n)
    (hperm : ∀ j, perm (inv j) = j) (hinv : ∀ j, inv (perm j) = j)
    (horth : ∀ i : Fin (n - 1),
      (∑ j : Fin n, G i j * ((if u (inv j) then (1 : ZMod p) else -1) * rep1 p n w (inv j)))
        = 0) :
    TauCeti.IsMonomialEquivalent
      (Submodule.euclideanDual (Matrix.of ![rep1 p n w]).generatedBy) G.generatedBy := by
  let e : Fin n ≃ Fin n := ⟨perm, inv, hinv, hperm⟩
  let h : Fin n → ZMod p :=
    TauCeti.monomialEquiv (R := ZMod p) (fun i ↦ boolSign (p := p) (u i)) e (rep1 p n w)
  have h1 : (Matrix.of ![rep1 p n w]).generatedBy = Submodule.span (ZMod p) {rep1 p n w} := by
    ext x; rw [Matrix.mem_generatedBy_iff, Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a 0, by rw [← ha]; funext j; simp [Matrix.vecMul, dotProduct]⟩,
           fun ⟨c, hc⟩ ↦ ⟨![c], by rw [← hc]; funext j; simp [Matrix.vecMul, dotProduct]⟩⟩
  have h2 : (Matrix.of ![h]).generatedBy = Submodule.span (ZMod p) {h} := by
    ext x; rw [Matrix.mem_generatedBy_iff, Submodule.mem_span_singleton]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a 0, by rw [← ha]; funext j; simp [Matrix.vecMul, dotProduct]⟩,
           fun ⟨c, hc⟩ ↦ ⟨![c], by rw [← hc]; funext j; simp [Matrix.vecMul, dotProduct]⟩⟩
  have hmeq_sing :
      TauCeti.IsMonomialEquivalent (Matrix.of ![rep1 p n w]).generatedBy
        (Matrix.of ![h]).generatedBy := by
    rw [TauCeti.isMonomialEquivalent_iff]
    refine ⟨fun i ↦ boolSign (p := p) (u i), e, ?_⟩
    rw [h1, h2, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]
  have hdual_eq : Submodule.euclideanDual (Matrix.of ![h]).generatedBy = G.generatedBy := by
    have hne : h ≠ 0 := fun hh ↦ rep1_ne_zero hw1 hwn
      ((TauCeti.monomialEquiv (R := ZMod p) (fun i ↦ boolSign (p := p) (u i)) e).injective
        (by simpa [h] using hh))
    have hdim_sing : Module.finrank (ZMod p) (Matrix.of ![h]).generatedBy = 1 := by
      rw [h2, finrank_span_singleton hne]
    have hdim_dual :
        Module.finrank (ZMod p) (Submodule.euclideanDual (Matrix.of ![h]).generatedBy) = n - 1 := by
      have hadd := Submodule.finrank_add_finrank_euclideanDual (Matrix.of ![h]).generatedBy
      rw [hdim_sing, Fintype.card_fin] at hadd
      omega
    have hlin := ((Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD G).mp hdet).1
    have hdim_G : Module.finrank (ZMod p) G.generatedBy = n - 1 := by
      have hcard := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy G) hlin).symm
      simpa [Fintype.card_fin] using hcard
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro x hx
      rw [Submodule.mem_euclideanDual]
      intro y hy
      rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
      rcases Matrix.mem_generatedBy_iff.mp hy with ⟨b, rfl⟩
      have hby : Matrix.vecMul b (Matrix.of ![h]) = b 0 • h := by
        funext j; simp [Matrix.vecMul, dotProduct]
      have hdot : (Matrix.vecMul a G) ⬝ᵥ h = 0 := by
        simp only [Matrix.vecMul, dotProduct]
        calc
          ∑ j, (∑ i, a i * G i j) * h j = ∑ i, a i * ∑ j, G i j * h j := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            rw [Finset.sum_comm]
          _ = 0 := Finset.sum_eq_zero fun i _ ↦ by
            have hi : ∑ j : Fin n, G i j * h j = 0 := by
              simpa [h, TauCeti.monomialEquiv_apply, boolSign_coe, e] using horth i
            rw [hi, mul_zero]
      rw [hby, smul_dotProduct, dotProduct_comm, hdot, smul_zero]
    · rw [hdim_G, hdim_dual]
  rw [← hdual_eq]
  exact hmeq_sing.euclideanDual

/-- Systematic generator matrix `[I_k | A]` of size `k × n`. -/
@[expose] def sysMatrix {p k n : ℕ} (A : Matrix (Fin k) (Fin (n - k)) (ZMod p)) :
    Matrix (Fin k) (Fin n) (ZMod p) :=
  fun i j ↦ if hj : j.1 < k then (if i.1 = j.1 then 1 else 0)
            else A i ⟨j.1 - k, by omega⟩

theorem linearIndependent_sysMatrix {p k n : ℕ} [Fact p.Prime] (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod p)) :
    LinearIndependent (ZMod p) (sysMatrix A).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  have hval := congrFun hc ⟨i₀.1, lt_of_lt_of_le i₀.2 hkn⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, sysMatrix, i₀.2,
    ↓reduceDIte] at hval
  have hsum : (∑ x : Fin k, c x * (if x.1 = i₀.1 then (1 : ZMod p) else 0)) = c i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp
    · intro x _ hx; simp [Fin.val_ne_of_ne hx]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  exact hsum.symm.trans hval

theorem finrank_sysMatrix_generatedBy {p k n : ℕ} [Fact p.Prime] (hkn : k ≤ n)
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod p)) :
    Module.finrank (ZMod p) (sysMatrix A).generatedBy = k := by
  have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
    (Matrix.isGeneratorMatrix_generatedBy (sysMatrix A)) (linearIndependent_sysMatrix hkn A)).symm
  simpa [Fintype.card_fin] using h

/-- All length-`m` vectors over `ZMod p`. -/
@[expose] def allVecs (p : ℕ) : (m : ℕ) → List (Fin m → ZMod p)
  | 0 => [fun i ↦ i.elim0]
  | m + 1 =>
    (List.finRange p).flatMap fun c ↦
      (allVecs p m).map fun v ↦ Fin.cons (c.1 : ZMod p) v

lemma mem_allVecs {p m : ℕ} [NeZero p] (v : Fin m → ZMod p) : v ∈ allVecs p m := by
  induction m with
  | zero => simp only [allVecs, List.mem_singleton]; funext i; exact i.elim0
  | succ m ih =>
    simp only [allVecs, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
    refine ⟨⟨(v 0).val, ZMod.val_lt _⟩, fun i ↦ v i.succ, ih _, ?_⟩
    rw [ZMod.natCast_zmod_val (v 0)]; exact Fin.cons_self_tail v

/-- True iff the first nonzero entry of `v` (if any) equals `1`. -/
@[expose] def isFirstNonzeroOne {p m : ℕ} (v : Fin m → ZMod p) : Bool :=
  decide (∀ j : Fin m, v j ≠ 0 → (∃ i : Fin m, i < j ∧ v i ≠ 0) ∨ v j = 1)

/-- Canonical candidate rows of length `m` over `ZMod p` with Hamming weight `≥ w` and first
nonzero entry `1`. -/
@[expose] def canonRows (p m w : ℕ) : List (Fin m → ZMod p) :=
  (allVecs p m).filter fun v ↦ decide (w ≤ hammingNorm v) && isFirstNonzeroOne v

/-- Assemble a `k × m` matrix from canonical row indices `idx : Fin (k - 1) → Fin L`, placing
`rep1 p m w` in row `0`. -/
@[expose] def mkCanonMat (p k m w : ℕ)
    (idx : Fin (k - 1) → Fin (canonRows p m w).length) : Matrix (Fin k) (Fin m) (ZMod p) :=
  fun i ↦ if hi : i.1 = 0 then rep1 p m w
          else (canonRows p m w)[idx ⟨i.1 - 1, by omega⟩]

private lemma isMonomialEquivalent_sysMatrix_permRowsCols
    {p k n : ℕ} [Fact p.Prime] (hkn : k ≤ n) (σ : Equiv.Perm (Fin k))
    (A : Matrix (Fin k) (Fin (n - k)) (ZMod p)) :
    TauCeti.IsMonomialEquivalent (sysMatrix A).generatedBy
      (sysMatrix (fun i c ↦ A (σ i) c : Matrix (Fin k) (Fin (n - k)) (ZMod p))).generatedBy := by
  let permL : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ if hj : j.1 < k then ⟨(σ ⟨j.1, hj⟩).1, lt_of_lt_of_le (σ ⟨j.1, hj⟩).2 hkn⟩
                        else j
      invFun := fun j ↦ if hj : j.1 < k then
                          ⟨(σ.symm ⟨j.1, hj⟩).1, lt_of_lt_of_le (σ.symm ⟨j.1, hj⟩).2 hkn⟩
                        else j
      left_inv := fun j ↦ by by_cases hj : j.1 < k <;> simp [hj, (σ ⟨j.1, _⟩).2]
      right_inv := fun j ↦ by by_cases hj : j.1 < k <;> simp [hj, (σ.symm ⟨j.1, _⟩).2] }
  let A' : Matrix (Fin k) (Fin (n - k)) (ZMod p) := fun i c ↦ A (σ i) c
  rw [TauCeti.isMonomialEquivalent_iff]
  refine ⟨1, permL.symm, ?_⟩
  apply Submodule.eq_of_le_of_finrank_eq
  · intro y hy
    rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
    rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
    refine Matrix.mem_generatedBy_iff.mpr ⟨fun i ↦ a (σ i), ?_⟩
    funext j
    simp only [LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Pi.one_apply, Units.val_one,
      one_mul, Equiv.symm_symm, Matrix.vecMul, dotProduct]
    by_cases hj : j.1 < k
    · have hperm : permL j = ⟨(σ ⟨j.1, hj⟩).1, lt_of_lt_of_le (σ ⟨j.1, hj⟩).2 hkn⟩ := by
        simp [permL, hj]
      rw [hperm]
      simp only [sysMatrix, (σ ⟨j.1, hj⟩).2, ↓reduceDIte, hj]
      have h1 : (fun i : Fin k ↦ a i * if i.1 = (σ ⟨j.1, hj⟩).1 then (1 : ZMod p) else 0) =
          fun i ↦ if i = σ ⟨j.1, hj⟩ then a i else 0 := by
        funext i; by_cases h : i = σ ⟨j.1, hj⟩
        · simp [h]
        · have hne : i.1 ≠ (σ ⟨j.1, hj⟩).1 := fun heq ↦ h (Fin.ext heq)
          simp [h, hne]
      have h2 : (fun i : Fin k ↦ a (σ i) * if i.1 = j.1 then (1 : ZMod p) else 0) =
          fun i ↦ if i = ⟨j.1, hj⟩ then a (σ i) else 0 := by
        funext i; by_cases h : i = ⟨j.1, hj⟩
        · simp [h]
        · have hne : i.1 ≠ j.1 := fun heq ↦ h (Fin.ext heq)
          simp [h, hne]
      rw [h1, h2, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    · have hperm : permL j = j := by simp [permL, hj]
      rw [hperm]
      simp only [sysMatrix, hj, ↓reduceDIte]
      exact Equiv.sum_comp σ (fun i ↦ a i * A i ⟨j.1 - k, by omega⟩)
  · rw [LinearEquiv.finrank_map_eq, finrank_sysMatrix_generatedBy hkn A,
      finrank_sysMatrix_generatedBy hkn A']

/-- Every $k$-dimensional $\mathbb{F}_p$-LCD code ($1 \le k \le n$, $p \in \{2, 3\}$) with minimum
distance at least `dmin` is monomial equivalent to
`(sysMatrix (mkCanonMat p k (n - k) w idx)).generatedBy` for some `w` (`dmin - 1 ≤ w ≤ n - k`) and
monotone `idx`, which also satisfies the LCD determinant condition and minimum distance
`≥ dmin`. -/
theorem exists_canonical_sysMatrix
    {p k n dmin : ℕ} [Fact p.Prime] (hp23 : p = 2 ∨ p = 3)
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (D : LinearCode (ZMod p) (Fin n))
    (hdim : Module.finrank (ZMod p) D = k) (hLCD : Submodule.IsLCD D)
    (hd : dmin ≤ Set.hammingMinDist (D : Set (Fin n → ZMod p))) :
    ∃ (w : ℕ) (_ : dmin - 1 ≤ w ∧ w ≤ n - k)
      (idx : Fin (k - 1) → Fin (canonRows p (n - k) w).length),
      Monotone idx ∧
      let G := sysMatrix (mkCanonMat p k (n - k) w idx)
      TauCeti.IsMonomialEquivalent D G.generatedBy ∧
      (G * Gᵀ).det ≠ 0 ∧
      ∀ a : Fin k → ZMod p, a ≠ 0 → dmin ≤ hammingNorm (Matrix.vecMul a G) := by
  classical
  -- Step 1: Information set -> systematic form sysMatrix A₁
  rcases TauCeti.exists_isInformationSet D with ⟨s, hsfin, hinfo⟩
  have := hsfin.fintype
  have hcard_s : Fintype.card s = k := by
    rw [← hsfin.card_toFinset, ← Set.ncard_eq_toFinset_card s hsfin, hinfo.ncard_eq_finrank, hdim]
  have hcard_sc : Fintype.card ↥(sᶜ) = n - k := by
    have hsum : Fintype.card s + Fintype.card ↥(sᶜ) = n := by
      simpa [Fintype.card_fin] using (Fintype.card_sum (α := s) (β := ↥(sᶜ))).symm.trans
        (Fintype.card_congr (Equiv.Set.sumCompl s))
    omega
  let e₁ : Fin k ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
  let e₂ : Fin (n - k) ≃ ↥(sᶜ) := (Fintype.equivFinOfCardEq hcard_sc).symm
  let σ₀ : Fin k ⊕ Fin (n - k) ≃ Fin n := (Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl s)
  let τ : Equiv.Perm (Fin n) :=
    (finCongr (by omega : n = k + (n - k))).trans (finSumFinEquiv.symm.trans σ₀)
  let A₁ : Matrix (Fin k) (Fin (n - k)) (ZMod p) :=
    fun r c ↦ (hinfo.equiv.symm (Pi.single (e₁ r) 1) : Fin n → ZMod p) (e₂ c).1
  have hmeq₁ : TauCeti.IsMonomialEquivalent D (sysMatrix A₁).generatedBy := by
    rw [TauCeti.isMonomialEquivalent_iff]
    refine ⟨1, τ.symm, ?_⟩
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · intro y hy
      rcases Matrix.mem_generatedBy_iff.mp hy with ⟨a, rfl⟩
      refine Submodule.mem_map.mpr
        ⟨∑ r : Fin k, a r • (hinfo.equiv.symm (Pi.single (e₁ r) 1) : Fin n → ZMod p),
          D.sum_mem (fun r _ ↦ D.smul_mem (a r) (Submodule.coe_mem _)), ?_⟩
      funext j
      simp only [LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Pi.one_apply, Units.val_one,
        one_mul, Equiv.symm_symm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1
      by_cases hj : j.1 < k
      · have hfin : finSumFinEquiv.symm (finCongr (by omega : n = k + (n - k)) j) =
            Sum.inl ⟨j.1, hj⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]
        have hτ : τ j = (e₁ ⟨j.1, hj⟩).1 := by
          dsimp only [τ]; rw [Equiv.trans_apply, Equiv.trans_apply, hfin]; rfl
        rw [hτ, hinfo.equiv_symm_apply (Pi.single (e₁ r) (1 : ZMod p)) (e₁ ⟨j.1, hj⟩)]
        simp only [sysMatrix, hj, ↓reduceDIte, Pi.single_apply, e₁.injective.eq_iff, Fin.ext_iff]
        by_cases hr : r.1 = j.1
        · simp [hr]
        · simp [hr, Ne.symm hr]
      · have hj' : j.1 - k < n - k := by omega
        have hfin : finSumFinEquiv.symm (finCongr (by omega : n = k + (n - k)) j) =
            Sum.inr ⟨j.1 - k, hj'⟩ := by
          apply finSumFinEquiv.injective; simp [Fin.ext_iff]; omega
        have hτ : τ j = (e₂ ⟨j.1 - k, hj'⟩).1 := by
          dsimp only [τ]; rw [Equiv.trans_apply, Equiv.trans_apply, hfin]; rfl
        rw [hτ]
        simp [sysMatrix, hj, A₁]
    · rw [finrank_sysMatrix_generatedBy hkn A₁, LinearEquiv.finrank_map_eq, hdim]
  -- Step 2: Move minimum-weight row of A₁ to row 0
  have : NeZero k := ⟨by omega⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin k ↦ hammingNorm (A₁.row i)) ⟨0, Finset.mem_univ _⟩
  let w : ℕ := hammingNorm (A₁.row i₀)
  let σ₁ : Equiv.Perm (Fin k) := Equiv.swap 0 i₀
  let A₂ : Matrix (Fin k) (Fin (n - k)) (ZMod p) := fun i c ↦ A₁ (σ₁ i) c
  have hmeq₁₂ := isMonomialEquivalent_sysMatrix_permRowsCols hkn σ₁ A₁
  have hw_row0 : hammingNorm (A₂.row 0) = w := by
    have : A₂.row 0 = A₁.row i₀ := by
      funext c; change A₁ (σ₁ 0) c = A₁ i₀ c; simp [σ₁]
    rw [this]
  have hw_le₂ : ∀ i : Fin k, w ≤ hammingNorm (A₂.row i) := fun i ↦ hi₀ (σ₁ i) (Finset.mem_univ _)
  have hwnk : w ≤ n - k :=
    (Finset.card_le_univ (Finset.univ.filter fun c : Fin (n - k) ↦ A₁.row i₀ c ≠ 0)).trans_eq
      (Fintype.card_fin (n - k))
  -- Step 3: Normalize right columns so row 0 of A₂ becomes rep1 p (n - k) w
  rcases exists_perm_scale_eq_rep1 (A₂.row 0) with ⟨u_R, τ_R, hmap_R⟩
  let τ_R_ext : Equiv.Perm (Fin n) :=
    { toFun := fun j ↦ if hj : j.1 < k then j
                        else ⟨k + (τ_R ⟨j.1 - k, by omega⟩).1, by omega⟩
      invFun := fun j ↦ if hj : j.1 < k then j
                        else ⟨k + (τ_R.symm ⟨j.1 - k, by omega⟩).1, by omega⟩
      left_inv := fun j ↦ by
        by_cases hj : j.1 < k
        · simp [hj]
        · have hnk : ¬ k + (τ_R ⟨j.1 - k, by omega⟩).1 < k := by omega
          simp [hj, hnk, Fin.ext_iff]; omega
      right_inv := fun j ↦ by
        by_cases hj : j.1 < k
        · simp [hj]
        · have hnk : ¬ k + (τ_R.symm ⟨j.1 - k, by omega⟩).1 < k := by omega
          simp [hj, hnk, Fin.ext_iff]; omega }
  let u_R_ext : Fin n → (ZMod p)ˣ :=
    fun j ↦ if hj : j.1 < k then 1 else u_R ⟨j.1 - k, by omega⟩
  let A₃ : Matrix (Fin k) (Fin (n - k)) (ZMod p) :=
    fun i c ↦ (u_R (τ_R c) : ZMod p) * A₂ i (τ_R c)
  have hmeq₂₃ : TauCeti.IsMonomialEquivalent (sysMatrix A₂).generatedBy
      (sysMatrix A₃).generatedBy := by
    rw [TauCeti.isMonomialEquivalent_iff]
    refine ⟨u_R_ext, τ_R_ext.symm, ?_⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · intro y hy
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
      refine Matrix.mem_generatedBy_iff.mpr ⟨a, ?_⟩
      funext j
      simp only [LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Equiv.symm_symm,
        Matrix.vecMul, dotProduct]
      by_cases hj : j.1 < k
      · have hτ : τ_R_ext j = j := by simp [τ_R_ext, hj]
        have hu : u_R_ext j = 1 := by simp [u_R_ext, hj]
        simp [hτ, hu, sysMatrix, hj]
      · have hj' : j.1 - k < n - k := by omega
        have hτ : τ_R_ext j = ⟨k + (τ_R ⟨j.1 - k, hj'⟩).1, by omega⟩ := by simp [τ_R_ext, hj]
        have hu : (u_R_ext ⟨k + (τ_R ⟨j.1 - k, hj'⟩).1, by omega⟩ : ZMod p) =
            (u_R (τ_R ⟨j.1 - k, hj'⟩) : ZMod p) := by
          have hnk : ¬ k + (τ_R ⟨j.1 - k, hj'⟩).1 < k := by omega
          simp [u_R_ext, hnk]
        rw [hτ, hu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnk : ¬ k + (τ_R ⟨j.1 - k, hj'⟩).1 < k := by omega
        simp only [sysMatrix, hj, hnk, ↓reduceDIte, A₃, show k + (τ_R ⟨j.1 - k, hj'⟩).1 - k =
          (τ_R ⟨j.1 - k, hj'⟩).1 by omega]
        ring
    · rw [LinearEquiv.finrank_map_eq, finrank_sysMatrix_generatedBy hkn A₂,
        finrank_sysMatrix_generatedBy hkn A₃]
  have hA₃_row0 : A₃.row 0 = rep1 p (n - k) w := by
    funext c
    change (u_R (τ_R c) : ZMod p) * A₂ 0 (τ_R c) = rep1 p (n - k) w c
    rw [← hw_row0]
    exact hmap_R c
  have hw_le₃ : ∀ i : Fin k, w ≤ hammingNorm (A₃.row i) := fun i ↦ by
    have hfilt : Finset.univ.filter (fun c : Fin (n - k) ↦ A₃ i c ≠ 0) =
        (Finset.univ.filter fun c : Fin (n - k) ↦ A₂ i c ≠ 0).image τ_R.symm := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, A₃]
      constructor
      · intro hc
        refine ⟨τ_R c, fun h0 ↦ hc (by rw [h0, mul_zero]), Equiv.symm_apply_apply _ _⟩
      · rintro ⟨d, hd, rfl⟩
        rw [Equiv.apply_symm_apply]
        exact mul_ne_zero (Units.ne_zero _) hd
    have hnorm : hammingNorm (A₃.row i) = hammingNorm (A₂.row i) := by
      change (Finset.univ.filter fun c ↦ A₃ i c ≠ 0).card =
        (Finset.univ.filter fun c ↦ A₂ i c ≠ 0).card
      rw [hfilt, Finset.card_image_of_injective _ τ_R.symm.injective]
    rw [hnorm]; exact hw_le₂ i
  -- Step 4: Scale rows and left columns so first nonzero entry of every row is 1
  let supp : Fin k → Finset (Fin (n - k)) := fun i ↦ Finset.univ.filter fun j ↦ A₃ i j ≠ 0
  let firstNZ : Fin k → (ZMod p)ˣ := fun i ↦
    if hs : (supp i).Nonempty then
      Units.mk0 (A₃ i ((supp i).min' hs)) (Finset.mem_filter.mp ((supp i).min'_mem hs)).2
    else 1
  let A₄ : Matrix (Fin k) (Fin (n - k)) (ZMod p) :=
    fun i c ↦ ((firstNZ i)⁻¹ : ZMod p) * A₃ i c
  have hmeq₃₄ : TauCeti.IsMonomialEquivalent (sysMatrix A₃).generatedBy
      (sysMatrix A₄).generatedBy := by
    let u_L : Fin n → (ZMod p)ˣ := fun j ↦ if hj : j.1 < k then firstNZ ⟨j.1, hj⟩ else 1
    rw [TauCeti.isMonomialEquivalent_iff]
    refine ⟨u_L, Equiv.refl (Fin n), ?_⟩
    apply Submodule.eq_of_le_of_finrank_eq
    · intro y hy
      rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
      rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
      refine Matrix.mem_generatedBy_iff.mpr ⟨fun i ↦ a i * (firstNZ i : ZMod p), ?_⟩
      funext j
      simp only [LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Equiv.refl_symm,
        Equiv.refl_apply, Matrix.vecMul, dotProduct]
      by_cases hj : j.1 < k
      · have hu : (u_L j : ZMod p) = (firstNZ ⟨j.1, hj⟩ : ZMod p) := by simp [u_L, hj]
        rw [hu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [sysMatrix, hj, ↓reduceDIte]
        by_cases hij : i.1 = j.1
        · have hij' : i = ⟨j.1, hj⟩ := Fin.ext hij
          subst hij'; simp [mul_comm]
        · simp [hij]
      · have hu : (u_L j : ZMod p) = 1 := by simp [u_L, hj]
        rw [hu, one_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [sysMatrix, hj, ↓reduceDIte]
        dsimp only [A₄]
        rw [mul_assoc, ← mul_assoc (firstNZ i : ZMod p), mul_inv_cancel₀ (Units.ne_zero _),
          one_mul]
    · rw [LinearEquiv.finrank_map_eq, finrank_sysMatrix_generatedBy hkn A₃,
        finrank_sysMatrix_generatedBy hkn A₄]
  have hA₃_0c : ∀ c, A₃ 0 c = rep1 p (n - k) w c := fun c ↦ congrFun hA₃_row0 c
  have hfirstNZ0 : firstNZ 0 = 1 := by
    simp only [firstNZ]
    split_ifs with hs
    · have hm : A₃ 0 ((supp 0).min' hs) ≠ 0 := (Finset.mem_filter.mp ((supp 0).min'_mem hs)).2
      rw [hA₃_0c] at hm
      have hlt : ((supp 0).min' hs).1 < w := by
        by_contra hge
        exact hm (by simp [rep1, hge])
      have hA1 : A₃ 0 ((supp 0).min' hs) = 1 := by rw [hA₃_0c]; simp [rep1, hlt]
      ext; simp [hA1]
    · rfl
  have hA₄_row0 : A₄.row 0 = rep1 p (n - k) w := by
    funext c
    change ((firstNZ 0)⁻¹ : ZMod p) * A₃ 0 c = rep1 p (n - k) w c
    rw [hfirstNZ0]
    simp [hA₃_0c]
  have hw_le₄ : ∀ i : Fin k, w ≤ hammingNorm (A₄.row i) := fun i ↦ by
    have hfilt : Finset.univ.filter (fun c : Fin (n - k) ↦ A₄ i c ≠ 0) =
        Finset.univ.filter (fun c : Fin (n - k) ↦ A₃ i c ≠ 0) := by
      ext c
      rw [Finset.mem_filter, Finset.mem_filter]
      exact and_congr_right fun _ ↦
        ⟨fun h h0 ↦ h (by change ((firstNZ i)⁻¹ : ZMod p) * A₃ i c = 0; rw [h0, mul_zero]),
         fun h ↦ by
           change ((firstNZ i)⁻¹ : ZMod p) * A₃ i c ≠ 0
           exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) h⟩
    have hnorm : hammingNorm (A₄.row i) = hammingNorm (A₃.row i) := by
      change (Finset.univ.filter fun c ↦ A₄ i c ≠ 0).card =
        (Finset.univ.filter fun c ↦ A₃ i c ≠ 0).card
      rw [hfilt]
    rw [hnorm]; exact hw_le₃ i
  have hfnz₄ : ∀ i : Fin k, isFirstNonzeroOne (A₄.row i) = true := fun i ↦ by
    rw [isFirstNonzeroOne, decide_eq_true_eq]
    intro j hj
    have hj3 : A₃ i j ≠ 0 := fun h0 ↦
      hj (by change ((firstNZ i)⁻¹ : ZMod p) * A₃ i j = 0; rw [h0, mul_zero])
    have hj_mem : j ∈ supp i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj3⟩
    have hs : (supp i).Nonempty := ⟨j, hj_mem⟩
    have hle : (supp i).min' hs ≤ j := (supp i).min'_le j hj_mem
    rcases lt_or_eq_of_le hle with hlt | heq
    · left
      have hj₀ : A₃ i ((supp i).min' hs) ≠ 0 := (Finset.mem_filter.mp ((supp i).min'_mem hs)).2
      refine ⟨(supp i).min' hs, hlt, ?_⟩
      change ((firstNZ i)⁻¹ : ZMod p) * A₃ i ((supp i).min' hs) ≠ 0
      exact mul_ne_zero (inv_ne_zero (Units.ne_zero _)) hj₀
    · right
      have hfnz : firstNZ i = Units.mk0 (A₃ i ((supp i).min' hs))
          (Finset.mem_filter.mp ((supp i).min'_mem hs)).2 := by
        dsimp only [firstNZ]
        split_ifs
        rfl
      change ((firstNZ i)⁻¹ : ZMod p) * A₃ i j = 1
      rw [hfnz, Units.val_mk0, heq, inv_mul_cancel₀ hj3]
  -- Step 5: Index rows 1..k-1 into canonRows and sort with Tuple.sort
  have hmem_canon : ∀ r : Fin (k - 1),
      A₄.row ⟨r.1 + 1, by omega⟩ ∈ canonRows p (n - k) w := fun r ↦ by
    refine List.mem_filter.mpr ⟨mem_allVecs _, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hw_le₄ ⟨r.1 + 1, by omega⟩, hfnz₄ ⟨r.1 + 1, by omega⟩⟩
  let idx₀ : Fin (k - 1) → Fin (canonRows p (n - k) w).length := fun r ↦
    ⟨(List.mem_iff_getElem.mp (hmem_canon r)).choose,
      (List.mem_iff_getElem.mp (hmem_canon r)).choose_spec.choose⟩
  let π := Tuple.sort idx₀
  let idx : Fin (k - 1) → Fin (canonRows p (n - k) w).length := idx₀ ∘ π
  have hmono : Monotone idx := Tuple.monotone_sort idx₀
  let σ_k : Equiv.Perm (Fin k) :=
    { toFun := fun i ↦ if hi : i.1 = 0 then 0 else ⟨(π ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩
      invFun := fun i ↦ if hi : i.1 = 0 then 0 else ⟨(π.symm ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩
      left_inv := fun i ↦ by
        by_cases hi : i.1 = 0
        · simp [hi, Fin.ext_iff]
        · simp [hi, Fin.ext_iff]; omega
      right_inv := fun i ↦ by
        by_cases hi : i.1 = 0
        · simp [hi, Fin.ext_iff]
        · simp [hi, Fin.ext_iff]; omega }
  have hmeq₄₅ := isMonomialEquivalent_sysMatrix_permRowsCols hkn σ_k A₄
  have hA₅_eq : (fun i c ↦ A₄ (σ_k i) c : Matrix (Fin k) (Fin (n - k)) (ZMod p)) =
      mkCanonMat p k (n - k) w idx := by
    ext i c
    by_cases hi : i.1 = 0
    · have hσ : σ_k i = 0 := by
        dsimp only [σ_k, Equiv.coe_fn_mk]
        split_ifs
        rfl
      simp only [mkCanonMat, hi, ↓reduceDIte, hσ]
      exact congrFun hA₄_row0 c
    · have hσ : σ_k i = ⟨(π ⟨i.1 - 1, by omega⟩).1 + 1, by omega⟩ := by
        dsimp only [σ_k, Equiv.coe_fn_mk]
        split_ifs
        rfl
      simp only [mkCanonMat, hi, ↓reduceDIte, hσ]
      have hget := (List.mem_iff_getElem.mp
        (hmem_canon (π ⟨i.1 - 1, by omega⟩))).choose_spec.choose_spec
      exact congrFun hget.symm c
  have hmeq_all : TauCeti.IsMonomialEquivalent D
      (sysMatrix (mkCanonMat p k (n - k) w idx)).generatedBy := by
    rw [← hA₅_eq]
    exact hmeq₁.trans (hmeq₁₂.trans (hmeq₂₃.trans (hmeq₃₄.trans hmeq₄₅)))
  have hmin₂ : dmin ≤ Set.hammingMinDist ((sysMatrix A₂).generatedBy : Set (Fin n → ZMod p)) := by
    rw [← (hmeq₁.trans hmeq₁₂).hammingMinDist_eq]; exact hd
  have h0n : 0 < n := Nat.lt_of_lt_of_le hk1 hkn
  have hk0 : 0 < k := hk1
  have hrow0_ne : (sysMatrix A₂).row 0 ≠ 0 := by
    intro h0; have h00 := congrFun h0 ⟨0, h0n⟩; simp [sysMatrix, hk0] at h00
  have hrow0_norm : hammingNorm ((sysMatrix A₂).row 0) = 1 + w := by
    let emb : Fin (n - k) ↪ Fin n :=
      ⟨fun c ↦ ⟨k + c.1, by omega⟩,
        fun c₁ c₂ h ↦ Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩
    have hfilt : Finset.univ.filter (fun j : Fin n ↦ (sysMatrix A₂).row 0 j ≠ 0) =
        insert ⟨0, h0n⟩ ((Finset.univ.filter fun c : Fin (n - k) ↦ A₂ 0 c ≠ 0).map emb) := by
      ext j
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_map]
      simp only [Finset.mem_univ, true_and, Matrix.row_apply]
      by_cases hj : j.1 < k
      · constructor
        · intro hj0
          have hj_eq : j.1 = 0 := by
            by_contra hne
            apply hj0
            simp [sysMatrix, hj, Ne.symm hne]
          exact Or.inl (Fin.ext hj_eq)
        · rintro (rfl | ⟨c, _, hc⟩)
          · simp [sysMatrix, hk0]
          · have h1 : (emb c).1 = j.1 := congrArg Fin.val hc
            change k + c.1 = j.1 at h1
            omega
      · constructor
        · intro hj0
          refine Or.inr ⟨⟨j.1 - k, by omega⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simpa [sysMatrix, hj] using hj0
          · apply Fin.ext
            change k + (j.1 - k) = j.1
            omega
        · rintro (rfl | ⟨c, hc, hc_eq⟩)
          · change ¬ (0 : ℕ) < k at hj
            omega
          · rw [Finset.mem_filter] at hc
            rw [← hc_eq]
            have h1 : (emb c).1 = k + c.1 := rfl
            have hnk : ¬ (emb c).1 < k := by rw [h1]; omega
            have hcsub : (⟨(emb c).1 - k, by omega⟩ : Fin (n - k)) = c := by
              apply Fin.ext; change (emb c).1 - k = c.1; rw [h1]; omega
            simp only [sysMatrix, hnk, ↓reduceDIte]
            rw [hcsub]
            exact hc.2
    have hnotmem : ⟨0, h0n⟩ ∉ (Finset.univ.filter fun c : Fin (n - k) ↦ A₂ 0 c ≠ 0).map emb := by
      rw [Finset.mem_map]
      rintro ⟨c, _, hc⟩
      have h1 : (emb c).1 = (⟨0, h0n⟩ : Fin n).1 := congrArg Fin.val hc
      change k + c.1 = 0 at h1
      omega
    rw [hammingNorm, hfilt, Finset.card_insert_of_notMem hnotmem, Finset.card_map, add_comm]
    exact congrArg (1 + ·) hw_row0
  have hdmin_row0 : dmin ≤ 1 + w := by
    rw [← hrow0_norm]
    exact hmin₂.trans (Set.hammingMinDist_le_hammingNorm
      (Submodule.zero_mem _) (Matrix.mem_generatedBy_iff.mpr ⟨Pi.single 0 1, by
        funext j
        simp only [Matrix.vecMul, dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
          Matrix.row_apply]
        rw [Finset.sum_ite_eq']
        simp⟩)
      hrow0_ne)
  have hLCD_G : Submodule.IsLCD (sysMatrix (mkCanonMat p k (n - k) w idx)).generatedBy :=
    (isLCD_iff_of_isMonomialEquivalent_zmod23 hp23 hmeq_all).mp hLCD
  have hdet_G : (sysMatrix (mkCanonMat p k (n - k) w idx) *
      (sysMatrix (mkCanonMat p k (n - k) w idx))ᵀ).det ≠ 0 :=
    (Matrix.det_mul_transpose_ne_zero_iff_linearIndependent_and_isLCD _).mpr
      ⟨linearIndependent_sysMatrix hkn _, hLCD_G⟩
  have hmin_G : ∀ a : Fin k → ZMod p, a ≠ 0 →
      dmin ≤ hammingNorm (Matrix.vecMul a (sysMatrix (mkCanonMat p k (n - k) w idx))) := by
    intro a ha0
    have hdist_eq : Set.hammingMinDist
        ((sysMatrix (mkCanonMat p k (n - k) w idx)).generatedBy : Set (Fin n → ZMod p)) =
        Set.hammingMinDist (D : Set (Fin n → ZMod p)) := hmeq_all.hammingMinDist_eq.symm
    have hveq : Matrix.vecMul a (sysMatrix (mkCanonMat p k (n - k) w idx)) ≠ 0 := by
      intro hz
      have hlin := linearIndependent_sysMatrix hkn (mkCanonMat p k (n - k) w idx)
      rw [Fintype.linearIndependent_iff] at hlin
      rw [Matrix.vecMul_eq_sum] at hz
      exact ha0 (funext (hlin a hz))
    exact (hd.trans hdist_eq.symm.le).trans
      (Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _)
        (Matrix.mem_generatedBy_iff.mpr ⟨a, rfl⟩) hveq)
  exact ⟨w, ⟨by omega, hwnk⟩, idx, hmono, hmeq_all, hdet_G, hmin_G⟩

end ExhaustivenessHelpers

end EpCode

end Papers.arxiv_2501_03016
