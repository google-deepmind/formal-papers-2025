module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24196.StaircaseTransfer
public import Papers.arxiv_2512_24196.MacMahonRatios
import Papers.arxiv_2512_24196.DiagEvenProducts
import Papers.arxiv_2512_24196.DiagInfiniteOps
import Papers.arxiv_2512_24196.DiagExchange

/-!
# 1-Leg $\mathbb{Z}_4$-Vertex and Diagonal Restricted Pyramid Configurations

Formalization of Lemma 4.30 (`\label{Z4-RPC-}`, lines 2662–2728) of Yijie Lin, *"On the 1-leg
Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under
standard Lean axioms for all $m \in \mathbb{N}$ (including $m = 0$ and all four residue classes
$m \bmod 4 \in \{0, 1, 2, 3\}$):

- `lemma4_30_mod4_0`, `lemma4_30_mod4_1`, `lemma4_30_mod4_2`, `lemma4_30_mod4_3`: per-residue
  identities expressing `rpcGenFunMinus (YoungDiagram.staircase m)` in terms of
  `z4InZ2Z2 (YoungDiagram.staircase m)` and the signed MacMahon ratios $\widehat{\mathbf{M}}$ and
  $\widehat{\mathbf{M}}_0, \widehat{\mathbf{M}}_1$.
- `lemma4_30_rpcMinus_eq_z4`: unified statement of Lemma 4.30 covering both residue-class pairs
  `(m % 4 = 0 ∨ m % 4 = 3)` and `(m % 4 = 1 ∨ m % 4 = 2)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry
open scoped BigOperators

/-! ### 1. Constant-term nonvanishing and simultaneous color-swap symmetry -/

section DiagSymmetry

private lemma z2z2CheckerWeight_eq {σ : Type*} (q : Z2Z2 → MvPowerSeries σ ℚ) (g h : Z2Z2) :
    z2z2CheckerWeight q g h = compCheckerWeightOp (q g) (q h) := rfl

private lemma algebraMap_ne_zero_of_constantCoeff_eq_one {c : MvPowerSeries Z2Z2 ℚ}
    (hc : constantCoeff c = 1) :
    algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) c ≠ 0 := by
  intro h0
  rw [← map_zero (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2))] at h0
  have hc0 : c = 0 := MvPowerSeries.algebraMap_injective_formalSeriesField Z2Z2 h0
  have := congrArg constantCoeff hc0
  rw [hc, map_zero] at this
  exact one_ne_zero this

private lemma cc_mul_one {a b : MvPowerSeries Z2Z2 ℚ}
    (ha : constantCoeff a = 1) (hb : constantCoeff b = 1) :
    constantCoeff (a * b) = 1 := by
  rw [map_mul, ha, hb, mul_one]

private lemma cc_prod_evenQPoch {n : ℕ} {a : ℕ → MvPowerSeries Z2Z2 ℚ}
    (ha : ∀ j, constantCoeff (a j) = 0) :
    constantCoeff (∏ j ∈ Finset.range n, evenQPochPS (a j) qProdPS) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun j _ ↦ constantCoeff_evenQPochPS (ha j) constantCoeff_qProdPS

private lemma cc_prod_evenQPoch_inv {n : ℕ} {a : ℕ → MvPowerSeries Z2Z2 ℚ}
    (ha : ∀ j, constantCoeff (a j) = 0) :
    constantCoeff (∏ j ∈ Finset.range n, (evenQPochPS (a j) qProdPS)⁻¹) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun j _ ↦
    constantCoeff_inv_of_eq_one (constantCoeff_evenQPochPS (ha j) constantCoeff_qProdPS)

private lemma cc_dbl {a : MvPowerSeries Z2Z2 ℚ} (ha : constantCoeff a = 0) :
    constantCoeff (doubleEvenQPochPS a qProdPS) = 1 :=
  constantCoeff_doubleEvenQPochPS ha constantCoeff_qProdPS

private lemma cc_dbl_inv {a : MvPowerSeries Z2Z2 ℚ} (ha : constantCoeff a = 0) :
    constantCoeff (doubleEvenQPochPS a qProdPS)⁻¹ = 1 :=
  constantCoeff_inv_of_eq_one (cc_dbl ha)

private lemma perm_0ACB : ({color0, colorA, colorC, colorB} : Finset Z2Z2) = Finset.univ := by
  decide

private lemma perm_B0AC : ({colorB, color0, colorA, colorC} : Finset Z2Z2) = Finset.univ := by
  decide

private lemma perm_ACB0 : ({colorA, colorC, colorB, color0} : Finset Z2Z2) = Finset.univ := by
  decide

/-- Involution on `Z2Z2` simultaneously exchanging `color0 ↔ colorC` and `colorA ↔ colorB`. -/
private def swap0CABEquiv : Z2Z2 ≃ Z2Z2 := swap0CEquiv.trans swapABEquiv.toEquiv

private lemma swap0CABEquiv_color0 : swap0CABEquiv color0 = colorC := by
  simp [swap0CABEquiv]

private lemma swap0CABEquiv_colorA : swap0CABEquiv colorA = colorB := by
  simp [swap0CABEquiv]

private lemma swap0CABEquiv_colorB : swap0CABEquiv colorB = colorA := by
  simp [swap0CABEquiv]

private lemma swap0CABEquiv_colorC : swap0CABEquiv colorC = color0 := by
  simp [swap0CABEquiv]

private lemma swap0CABEquiv_apply_apply (g : Z2Z2) : swap0CABEquiv (swap0CABEquiv g) = g := by
  rcases z2z2_cases g with rfl | rfl | rfl | rfl <;>
    simp [swap0CABEquiv_color0, swap0CABEquiv_colorA, swap0CABEquiv_colorB, swap0CABEquiv_colorC]

private lemma rename_swap0CAB_q0 :
    renameFormalSeriesFieldEquiv swap0CABEquiv q0 = qc := by
  rw [q0_def, qc_def, renameFormalSeriesFieldEquiv_qVar, swap0CABEquiv_color0]

private lemma rename_swap0CAB_qa :
    renameFormalSeriesFieldEquiv swap0CABEquiv qa = qb := by
  rw [qa_def, qb_def, renameFormalSeriesFieldEquiv_qVar, swap0CABEquiv_colorA]

private lemma rename_swap0CAB_qb :
    renameFormalSeriesFieldEquiv swap0CABEquiv qb = qa := by
  rw [qb_def, qa_def, renameFormalSeriesFieldEquiv_qVar, swap0CABEquiv_colorB]

private lemma rename_swap0CAB_qc :
    renameFormalSeriesFieldEquiv swap0CABEquiv qc = q0 := by
  rw [qc_def, q0_def, renameFormalSeriesFieldEquiv_qVar, swap0CABEquiv_colorC]

private lemma rename_swap0CAB_qProd :
    renameFormalSeriesFieldEquiv swap0CABEquiv qProd = qProd := by
  simp only [qProd_def, map_mul, rename_swap0CAB_qa, rename_swap0CAB_qb, rename_swap0CAB_qc,
    rename_swap0CAB_q0]
  ring

private lemma rename_swap0CAB_invol (x : FormalSeriesField Z2Z2) :
    renameFormalSeriesFieldEquiv swap0CABEquiv (renameFormalSeriesFieldEquiv swap0CABEquiv x) =
      x := by
  let f : FormalSeriesField Z2Z2 →+* FormalSeriesField Z2Z2 :=
    (renameFormalSeriesFieldEquiv swap0CABEquiv).toRingHom.comp
      (renameFormalSeriesFieldEquiv swap0CABEquiv).toRingHom
  have hf : f = RingHom.id (FormalSeriesField Z2Z2) :=
    IsLocalization.ringHom_ext (nonZeroDivisors (MvPowerSeries Z2Z2 ℚ)) <|
      RingHom.ext fun p ↦ by
        simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingHom.id_apply, renameFormalSeriesFieldEquiv_algebraMap]
        refine congrArg (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)) ?_
        rw [MvPowerSeries.rename_rename]
        have hren : MvPowerSeries.rename (R := ℚ) (⇑swap0CABEquiv ∘ ⇑swap0CABEquiv) =
            AlgHom.id ℚ (MvPowerSeries Z2Z2 ℚ) := by
          convert MvPowerSeries.rename_id (R := ℚ) (σ := Z2Z2)
          exact funext swap0CABEquiv_apply_apply
        exact AlgHom.congr_fun hren p
  exact RingHom.congr_fun hf x

private lemma singleStep_comp_swap0CAB (z : Z2Z2) (p : Bool) (s : ℤ) :
    singleStep (fun g ↦ (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ) (swap0CABEquiv g))
      z p s = singleStep MvPowerSeries.X (swap0CABEquiv z) p s := by
  funext Ψ
  rw [singleStep_def, singleStep_def, z2z2SingleWeight_eq_checker,
    z2z2SingleWeight_eq_checker, z2z2CheckerWeight_eq, z2z2CheckerWeight_eq]

private lemma rename_swap0CAB_biInf_hatQOp (altPrime : Bool) (m : ℕ) :
    let ν := YoungDiagram.staircase m
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let q' : Z2Z2 → MvPowerSeries Z2Z2 ℚ := fun g ↦ MvPowerSeries.X (swap0CABEquiv g)
    renameFormalSeriesFieldEquiv swap0CABEquiv
      (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (biInfTransferExpect (fun s ↦ transferStep (hatQOp q (-s))
          (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν))) =
      algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (biInfTransferExpect (fun s ↦ transferStep (hatQOp q' (-s))
          (altPrime && decide (s % 2 = 0)) (ν.transpose.edgeSeq s)) (transferCutoff ν)) := by
  intro ν q q'
  rw [renameFormalSeriesFieldEquiv_apply_eq_rename, renameFormalSeriesField_algebraMap]
  refine congrArg (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)) ?_
  have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  simp_rw [hatQOp_def, z2z2SingleWeight_eq_checker, z2z2CheckerWeight_eq]
  have hmap := map_biInfTransferExpect_checker
    (isOrderPreservingSeriesHom_rename swap0CABEquiv.toEmbedding) ν
    (fun s ↦ altPrime && decide (s % 2 = 0))
    (fun s ↦ q (diagSliceColor (-s))) (fun s ↦ q (diagSliceColor (-s)))
    (fun _ ↦ hq _) (fun _ ↦ hq _)
  simpa only [q, q', AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPowerSeries.rename_X,
    Equiv.coe_toEmbedding] using hmap

private lemma rename_swap0CAB_mod4_2 {m : ℕ} (hm : m % 4 = 2) :
    renameFormalSeriesFieldEquiv swap0CABEquiv (rpcGenFunMinus (YoungDiagram.staircase m)) =
      algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (diagStaircaseEvenExpect MvPowerSeries.X color0 colorA colorC colorB true (m / 2)) ∧
    renameFormalSeriesFieldEquiv swap0CABEquiv (z4InZ2Z2 (YoungDiagram.staircase m)) =
      algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (diagStaircaseEvenExpect MvPowerSeries.X color0 colorA colorC colorB false (m / 2)) := by
  have hq' : ∀ g, constantCoeff ((MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
      (swap0CABEquiv g)) = 0 := fun g ↦ MvPowerSeries.constantCoeff_X _
  have hEq (altPrime : Bool) :
      diagStaircaseEvenExpect (fun g ↦ (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
          (swap0CABEquiv g)) colorC colorB color0 colorA altPrime (m / 2) =
        diagStaircaseEvenExpect MvPowerSeries.X color0 colorA colorC colorB altPrime (m / 2) := by
    rw [diagStaircaseEvenExpect_def, diagStaircaseEvenExpect_def]
    simp only [singleStep_comp_swap0CAB, swap0CABEquiv_colorC, swap0CABEquiv_colorB,
      swap0CABEquiv_color0, swap0CABEquiv_colorA]
  refine ⟨?_, ?_⟩
  · rw [(lemma4_4_rpcGenFunMinus_operator_prod _).1]
    have h := rename_swap0CAB_biInf_hatQOp true m
    have hs := (biInfTransferExpect_hatQOp_staircase hq' true m).2.2.1 hm
    simp only [Bool.true_and] at h hs
    rw [h, hs, hEq true]
  · rw [z4InZ2Z2_eq_algebraMap, z4InZ2Z2Series_eq_biInfTransferExpect]
    have h := rename_swap0CAB_biInf_hatQOp false m
    have hs := (biInfTransferExpect_hatQOp_staircase hq' false m).2.2.1 hm
    simp only [Bool.false_and] at h hs
    rw [h, hs, hEq false]

private lemma rename_swap0CAB_mod4_3 {m : ℕ} (hm : m % 4 = 3) :
    renameFormalSeriesFieldEquiv swap0CABEquiv (rpcGenFunMinus (YoungDiagram.staircase m)) =
      algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (diagStaircaseOddExpect MvPowerSeries.X colorB color0 colorA colorC true ((m - 1) / 2)) ∧
    renameFormalSeriesFieldEquiv swap0CABEquiv (z4InZ2Z2 (YoungDiagram.staircase m)) =
      algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (diagStaircaseOddExpect MvPowerSeries.X colorB color0 colorA colorC false
          ((m - 1) / 2)) := by
  have hq' : ∀ g, constantCoeff ((MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
      (swap0CABEquiv g)) = 0 := fun g ↦ MvPowerSeries.constantCoeff_X _
  have hEq (altPrime : Bool) :
      diagStaircaseOddExpect (fun g ↦ (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
          (swap0CABEquiv g)) colorA colorC colorB color0 altPrime ((m - 1) / 2) =
        diagStaircaseOddExpect MvPowerSeries.X colorB color0 colorA colorC altPrime
          ((m - 1) / 2) := by
    rw [diagStaircaseOddExpect_def, diagStaircaseOddExpect_def]
    simp only [singleStep_comp_swap0CAB, swap0CABEquiv_colorA, swap0CABEquiv_colorC,
      swap0CABEquiv_colorB, swap0CABEquiv_color0]
  refine ⟨?_, ?_⟩
  · rw [(lemma4_4_rpcGenFunMinus_operator_prod _).1]
    have h := rename_swap0CAB_biInf_hatQOp true m
    have hs := (biInfTransferExpect_hatQOp_staircase hq' true m).2.2.2 hm
    simp only [Bool.true_and] at h hs
    rw [h, hs, hEq true]
  · rw [z4InZ2Z2_eq_algebraMap, z4InZ2Z2Series_eq_biInfTransferExpect]
    have h := rename_swap0CAB_biInf_hatQOp false m
    have hs := (biInfTransferExpect_hatQOp_staircase hq' false m).2.2.2 hm
    simp only [Bool.false_and] at h hs
    rw [h, hs, hEq false]

private lemma z2z2_mon_inv_eq (e1 e2 e3 e4 : ℤ) :
    (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4)⁻¹ =
      qa ^ (-e1) * qb ^ (-e2) * qc ^ (-e3) * q0 ^ (-e4) := by
  simp only [mul_inv_rev, zpow_neg]; ring

private lemma z2z2_mon_mul_qProd (e1 e2 e3 e4 n : ℤ) :
    (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) * qProd ^ n =
      qa ^ (e1 + n) * qb ^ (e2 + n) * qc ^ (e3 + n) * q0 ^ (e4 + n) := by
  rw [qProd_def, mul_zpow, mul_zpow, mul_zpow, zpow_add₀ qa_ne_zero, zpow_add₀ qb_ne_zero,
    zpow_add₀ qc_ne_zero, zpow_add₀ q0_ne_zero]; ring

private lemma rename_swap0CAB_macMahonHat_and_subs (e1 e2 e3 e4 : ℤ)
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) (l : ℤ) :
    let x := qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4
    let f := renameFormalSeriesFieldEquiv swap0CABEquiv
    f (macMahonHat x qProd) = macMahonHat (f x) qProd ∧
    f (macMahonHatSub0 x qProd l) = macMahonHatSub0 (f x) qProd l ∧
    f (macMahonHatSub1 x qProd l) = macMahonHatSub1 (f x) qProd l := by
  intro x f
  have hf := isMacMahonHom_renameFormalSeriesFieldEquiv swap0CABEquiv
  have hx : IsFormalQPair x qProd := isFormalQPair_z2z2_monomial e1 e2 e3 e4
  have hxinv : IsFormalQPair x⁻¹ qProd := by
    rw [z2z2_mon_inv_eq]; exact isFormalQPair_z2z2_monomial (-e1) (-e2) (-e3) (-e4)
  have hnp : ∀ (a1 a2 a3 a4 : ℤ), ¬ (a1 = a2 ∧ a2 = a3 ∧ a3 = a4) →
      NonPole (qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4) qProd := fun a1 a2 a3 a4 ha k _ ↦ by
    simpa [zpow_natCast] using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq ha (k : ℤ)
  have hnp_neg : ∀ (a1 a2 a3 a4 : ℤ),
      NonPole (-(qa ^ a1 * qb ^ a2 * qc ^ a3 * q0 ^ a4)) qProd := fun a1 a2 a3 a4 k _ ↦ by
    simpa [zpow_natCast] using neg_z2z2_monomial_mul_qProd_zpow_ne_one a1 a2 a3 a4 (k : ℤ)
  have h1 : NonPole x qProd := hnp e1 e2 e3 e4 h
  have h2 : NonPole x⁻¹ qProd := by
    rw [z2z2_mon_inv_eq]; exact hnp (-e1) (-e2) (-e3) (-e4) (by omega)
  have h3 : NonPole (-x) qProd := hnp_neg e1 e2 e3 e4
  have h4 : NonPole (-x)⁻¹ qProd := by
    rw [inv_neg, z2z2_mon_inv_eq]; exact hnp_neg (-e1) (-e2) (-e3) (-e4)
  have h5 : NonPole (x * qProd ^ l) qProd := by
    rw [z2z2_mon_mul_qProd]; exact hnp (e1 + l) (e2 + l) (e3 + l) (e4 + l) (by omega)
  have h6 : NonPole ((-x) * qProd ^ l) qProd := by
    rw [neg_mul, z2z2_mon_mul_qProd]; exact hnp_neg (e1 + l) (e2 + l) (e3 + l) (e4 + l)
  have h7 : NonPole (x⁻¹ * qProd ^ l) qProd := by
    rw [z2z2_mon_inv_eq, z2z2_mon_mul_qProd]
    exact hnp (-e1 + l) (-e2 + l) (-e3 + l) (-e4 + l) (by omega)
  have h8 : NonPole ((-x)⁻¹ * qProd ^ l) qProd := by
    rw [inv_neg, neg_mul, z2z2_mon_inv_eq, z2z2_mon_mul_qProd]
    exact hnp_neg (-e1 + l) (-e2 + l) (-e3 + l) (-e4 + l)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, rename_swap0CAB_qProd] using
      hf.map_macMahonHat hx hxinv h1 h2 h3 h4
  · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, rename_swap0CAB_qProd] using
      hf.map_macMahonHatSub0 l hx hxinv h1 h5 h3 h6
  · simpa only [f, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, rename_swap0CAB_qProd] using
      hf.map_macMahonHatSub1 l hx hxinv h2 h7 h4 h8

end DiagSymmetry

/-! ### 2. Even- and odd-length diagonal staircase ratios -/

section DiagStaircaseRatios

private lemma mul_reassoc4 {R : Type*} [CommSemiring R] (a b c d x : R) :
    (a * b) * (c * (d * x)) = ((a * b) * (c * d)) * x := by ring

private lemma mul_reassoc5 {R : Type*} [CommSemiring R] (a b c d e x : R) :
    a * ((b * c) * (d * (e * x))) = (a * (b * c) * (d * e)) * x := by ring

private lemma diagStaircaseEvenExpect_eq_midChain (q : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    (z₁ z₂ z₃ z₄ : Z2Z2) (altPrime : Bool) (l : ℕ) :
    diagStaircaseEvenExpect q z₁ z₂ z₃ z₄ altPrime l =
      infLeftTailBra
        (fun _ ↦ singleStep q z₁ altPrime 1 ∘ singleStep q z₂ false 1 ∘
          singleStep q z₃ altPrime 1 ∘ singleStep q z₄ false 1)
        (diagMidChain q z₁ z₂ z₃ z₄ altPrime false l 0
          (infRightTailKet (fun _ ↦ singleStep q z₁ altPrime (-1) ∘
            singleStep q z₂ false (-1) ∘ singleStep q z₃ altPrime (-1) ∘
              singleStep q z₄ false (-1)))) := by
  have hblk : diagMidBlock4 q z₁ z₂ z₃ z₄ altPrime false =
      singleStep q z₁ altPrime (-1) ∘ singleStep q z₂ false 1 ∘
        singleStep q z₃ altPrime (-1) ∘ singleStep q z₄ false 1 := by
    funext Ψ; simp only [diagMidBlock4_def, diagMidStep2_def, Function.comp_apply]
  rw [diagMidChain_def]; simp only [↓reduceIte, hblk]

private lemma diagStaircaseOddExpect_eq_midChain (q : Z2Z2 → MvPowerSeries Z2Z2 ℚ)
    (z₁ z₂ z₃ z₄ : Z2Z2) (altPrime : Bool) (l : ℕ) :
    diagStaircaseOddExpect q z₁ z₂ z₃ z₄ altPrime l =
      infLeftTailBra
        (fun _ ↦ singleStep q z₁ false 1 ∘ singleStep q z₂ altPrime 1 ∘
          singleStep q z₃ false 1 ∘ singleStep q z₄ altPrime 1)
        (diagMidChain q z₁ z₂ z₃ z₄ false altPrime l 1
          (infRightTailKet (fun _ ↦ singleStep q z₃ false (-1) ∘
            singleStep q z₄ altPrime (-1) ∘ singleStep q z₁ false (-1) ∘
              singleStep q z₂ altPrime (-1)))) := by
  have hblk : diagMidBlock4 q z₁ z₂ z₃ z₄ false altPrime =
      singleStep q z₁ false (-1) ∘ singleStep q z₂ altPrime 1 ∘
        singleStep q z₃ false (-1) ∘ singleStep q z₄ altPrime 1 := by
    funext Ψ; simp only [diagMidBlock4_def, diagMidStep2_def, Function.comp_apply]
  have hstep : ∀ Ψ, diagMidStep2 q z₁ z₂ false altPrime Ψ =
      singleStep q z₁ false (-1) (singleStep q z₂ altPrime 1 Ψ) := fun _ ↦ by
    simp only [diagMidStep2_def, Function.comp_apply]
  rw [diagMidChain_def]; simp only [one_ne_zero, ↓reduceIte, hblk, hstep]

private lemma diagStaircaseEvenExpect_0acb_ePlus (l : ℕ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let L_t := singleStep q color0 true 1 ∘ singleStep q colorA false 1 ∘
      singleStep q colorC true 1 ∘ singleStep q colorB false 1
    let R_f := singleStep q color0 false (-1) ∘ singleStep q colorA false (-1) ∘
      singleStep q colorC false (-1) ∘ singleStep q colorB false (-1)
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    ∃ c5 : MvPowerSeries Z2Z2 ℚ,
      diagStaircaseEvenExpect q color0 colorA colorC colorB false l =
        c5 * infLeftTailBra (fun _ ↦ L_t)
          (diagMidChain q color0 colorA colorC colorB false false l 0
            (infRightTailKet (fun _ ↦ R_f))) ∧
      constantCoeff c5 = 1 ∧
      ι c5 = lemma430FactorC5 (l : ℤ) := by
  intro q L_t R_f ι
  have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hwgRf : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_f)) :=
    isWeightGradedKet_infRightTailKet (fun _ ↦ isRaisingBlock_singleStep4 hq ..)
  have hwgMff : IsWeightGradedKet
      (diagMidChain q color0 colorA colorC colorB false false l 0
        (infRightTailKet (fun _ ↦ R_f))) :=
    diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _ hwgRf
  have h1 := (lemma4_24_diag_E_move_1 perm_0ACB).1 _ hwgMff
  obtain ⟨h2eq, h2map⟩ := lemma4_25_diag_E_move_2_part1 perm_0ACB l 0 (.inl rfl)
    (q colorA * q colorC * q colorB) hwgRf
  obtain ⟨h3eq, h3map⟩ := lemma4_25_diag_E_move_2_part1 perm_0ACB l 0 (.inl rfl)
    (q colorB) (isWeightGradedKet_diagInfOpEPlus hwgRf)
  obtain ⟨h4eq, h4map⟩ := lemma4_26_diag_E_move_3 perm_0ACB
    (q colorA * q colorC * q colorB * qProdPS ^ l * q color0 ^ 0 * q colorA ^ 0)
  obtain ⟨h5eq, h5map⟩ := lemma4_26_diag_E_move_3 perm_0ACB
    (q colorB * qProdPS ^ l * q color0 ^ 0 * q colorA ^ 0)
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [diagStaircaseEvenExpect_eq_midChain]
    rw [h1, h2eq, diagInfOpEPlus_smul constantCoeff_qProdPS _
        (diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _
          (isWeightGradedKet_diagInfOpEPlus hwgRf)),
      h3eq, smul_smul, h4eq, diagInfOpEPlus_smul constantCoeff_qProdPS _ hwgRf, h5eq, smul_smul,
      diagMidChain_smul hq color0 colorA colorC colorB false false l 0 _ hwgRf, smul_smul,
      infLeftTailBra_smul (fun _ ↦ isLoweringBlock_singleStep4 hq ..) _ hwgMff
        (fun _ _ hΨ ↦ singleStep4_pos_smul hq color0 colorA colorC colorB true false true false
          _ hΨ)]
  · refine cc_mul_one (cc_mul_one ?_ ?_) (cc_mul_one ?_ ?_)
    · exact cc_mul_one (cc_prod_evenQPoch_inv fun _ ↦ by simp [q])
        (cc_prod_evenQPoch_inv fun _ ↦ by simp [q])
    · exact cc_mul_one (cc_prod_evenQPoch_inv fun _ ↦ by simp [q])
        (cc_prod_evenQPoch_inv fun _ ↦ by simp [q])
    · exact cc_mul_one (cc_mul_one (cc_mul_one
        (cc_dbl_inv (by simp [q, constantCoeff_qProdPS])) (cc_dbl_inv (by simp [q])))
        (cc_dbl_inv (by simp [q]))) (cc_dbl_inv (by simp [q]))
    · exact cc_mul_one (cc_mul_one (cc_mul_one
        (cc_dbl_inv (by simp [q, constantCoeff_qProdPS])) (cc_dbl_inv (by simp [q])))
        (cc_dbl_inv (by simp [q]))) (cc_dbl_inv (by simp [q]))
  · have hqX : ∀ g : Z2Z2,
        algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (q g) = qVar g := fun _ ↦ rfl
    rw [map_mul]
    conv_lhs => arg 1; rw [map_mul, h2map, h3map]
    conv_lhs => arg 2; rw [map_mul, h4map, h5map]
    simp only [map_mul, hqX, algebraMap_qProdPS, map_pow, pow_zero, mul_one, Nat.add_zero,
      ← q0_def, ← qa_def, ← qb_def, ← qc_def]
    have h1 : qa * qc * qb * qProd⁻¹ * q0 = 1 := by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero]
    have h2 : qa * qc * qb * qb⁻¹ = qa * qc := by field_simp [qb_ne_zero]
    have h3 : qb * qProd⁻¹ * q0 = (qa * qc)⁻¹ := by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero]
    have h4 : qb * qb⁻¹ = 1 := mul_inv_cancel₀ qb_ne_zero
    have h5 : qa * qc * qb * qProd ^ l = qProd ^ l * qa * qb * qc := by ring
    have h6 : qa * qc * qb * qProd ^ l * qb⁻¹ = qProd ^ l * qa * qc := by
      field_simp [qb_ne_zero]
    have h7 : qa * qc * qb * qProd ^ l * (qc * qb)⁻¹ = qProd ^ l * qa := by
      field_simp [qb_ne_zero, qc_ne_zero]
    have h8 : qa * qc * qb * qProd ^ l * qProd⁻¹ * q0 = qProd ^ l := by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero]
    have h9 : qb * qProd ^ l = qProd ^ l * qb := by ring
    have h10 : qb * qProd ^ l * qb⁻¹ = qProd ^ l := by field_simp [qb_ne_zero]
    have h11 : qb * qProd ^ l * (qc * qb)⁻¹ = qProd ^ l * qc⁻¹ := by
      field_simp [qb_ne_zero, qc_ne_zero]
    have h12 : qb * qProd ^ l * qProd⁻¹ * q0 = qProd ^ l * (qa * qc)⁻¹ := by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero]
    rw [h1, h2, h3, h4, h8, h7, h6, h5, h12, h11, h10, h9, lemma430FactorC5_def]
    simp only [zpow_natCast]; ring

private lemma diagStaircaseEvenExpect_0acb_eMinus (l : ℕ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let L_t := singleStep q color0 true 1 ∘ singleStep q colorA false 1 ∘
      singleStep q colorC true 1 ∘ singleStep q colorB false 1
    let R_f := singleStep q color0 false (-1) ∘ singleStep q colorA false (-1) ∘
      singleStep q colorC false (-1) ∘ singleStep q colorB false (-1)
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    ∃ c6 : MvPowerSeries Z2Z2 ℚ,
      infLeftTailBra (fun _ ↦ L_t)
        (diagMidChain q color0 colorA colorC colorB false false l 0
          (infRightTailKet (fun _ ↦ R_f))) =
        c6 * diagStaircaseEvenExpect q color0 colorA colorC colorB true l ∧
      constantCoeff c6 = 1 ∧
      ι c6 = lemma430FactorC6 (l : ℤ) := by
  intro q L_t R_f ι
  have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  set R_t := singleStep q color0 true (-1) ∘ singleStep q colorA false (-1) ∘
    singleStep q colorC true (-1) ∘ singleStep q colorB false (-1)
  have hwgRf : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_f)) :=
    isWeightGradedKet_infRightTailKet (fun _ ↦ isRaisingBlock_singleStep4 hq ..)
  have hwgRt : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_t)) :=
    isWeightGradedKet_infRightTailKet (fun _ ↦ isRaisingBlock_singleStep4 hq ..)
  have hwgMtf : IsWeightGradedKet
      (diagMidChain q color0 colorA colorC colorB true false l 0
        (infRightTailKet (fun _ ↦ R_t))) :=
    diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _ hwgRt
  have hLsmul : ∀ (c : MvPowerSeries Z2Z2 ℚ) (Φ : CompPartFock (MvPowerSeries Z2Z2 ℚ)),
      IsWeightGradedKet Φ →
      infLeftTailBra (fun _ ↦ L_t) (c • Φ) = c * infLeftTailBra (fun _ ↦ L_t) Φ := fun c Φ hΦ ↦
    infLeftTailBra_smul (fun _ ↦ isLoweringBlock_singleStep4 hq ..) c hΦ
      (fun _ _ hΨ ↦ singleStep4_pos_smul hq color0 colorA colorC colorB true false true false _ hΨ)
  obtain ⟨h6eq, h6map⟩ := lemma4_27_diag_E_move_4 perm_0ACB l hwgRf
  have h7 := (lemma4_24_diag_E_move_1 perm_0ACB).2.2.1
  obtain ⟨h8eq, h8map⟩ := lemma4_28_diag_E_move_5_part1 perm_0ACB l (x := q color0) (hq color0)
    (isWeightGradedKet_diagInfOpEMinus (x := q color0 * q colorA * q colorC) (q₀ := qProdPS)
      (by simp [q]) hwgRt)
  obtain ⟨h9eq, h9map⟩ := lemma4_28_diag_E_move_5_part1 perm_0ACB l
    (x := q color0 * q colorA * q colorC) (by simp [q]) hwgRt
  obtain ⟨⟨h10eq, h10map⟩, -⟩ := lemma4_29_diag_E_move_6 perm_0ACB (x := q color0) (hq color0)
    (isWeightGradedKet_diagInfOpEMinus (x := q color0 * q colorA * q colorC) (q₀ := qProdPS)
      (by simp [q]) hwgMtf)
  obtain ⟨⟨h11eq, h11map⟩, -⟩ := lemma4_29_diag_E_move_6 perm_0ACB
    (x := q color0 * q colorA * q colorC) (by simp [q]) hwgMtf
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [diagStaircaseEvenExpect_eq_midChain]
    rw [h6eq, hLsmul _ _ (isWeightGradedKet_diagEMinusProd (hq color0) l
        (isWeightGradedKet_diagEMinusProd (by simp) l
          (diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _ hwgRf))),
      h7, h8eq, h9eq,
      diagInfOpEMinus_smul constantCoeff_qProdPS _ (diagInfOpEMinus _ qProdPS _),
      map_smul, map_smul, map_smul, map_smul, smul_smul,
      hLsmul _ _ (isWeightGradedKet_diagEMinusProd (hq color0) l
        (isWeightGradedKet_diagEMinusProd (by simp) l
          (isWeightGradedKet_diagInfOpEMinus (by simp [q])
            (isWeightGradedKet_diagInfOpEMinus (by simp [q]) hwgMtf)))),
      diagInfOpEMinus_comm constantCoeff_qProdPS
        (diagMidChain q color0 colorA colorC colorB true false l 0
          (infRightTailKet (fun _ ↦ R_t))),
      ← diagInfOpEMinus_split constantCoeff_qProdPS l,
      diagInfOpEMinus_comm constantCoeff_qProdPS
        (diagMidChain q color0 colorA colorC colorB true false l 0
          (infRightTailKet (fun _ ↦ R_t))),
      ← diagInfOpEMinus_split constantCoeff_qProdPS l,
      h10eq, h11eq]
    rw [mul_reassoc5]
  · refine cc_mul_one (cc_mul_one ?_ (cc_mul_one ?_ ?_)) (cc_mul_one ?_ ?_)
    · exact cc_mul_one (cc_mul_one (cc_mul_one
        (constantCoeff_evenMacMahonAux2PS (hq color0) _)
        (constantCoeff_evenMacMahonAux2PS (by simp) _))
        (constantCoeff_evenMacMahonAux2PS (by simp) _))
        (constantCoeff_evenMacMahonAux2PS (hq colorC) _)
    · exact cc_mul_one (cc_prod_evenQPoch_inv fun _ ↦ by simp [q])
        (cc_prod_evenQPoch_inv fun _ ↦ by simp [q])
    · exact cc_mul_one (cc_prod_evenQPoch_inv fun _ ↦ by simp [q])
        (cc_prod_evenQPoch_inv fun _ ↦ by simp [q])
    · exact cc_mul_one (cc_mul_one (cc_mul_one
        (cc_dbl_inv (hq color0)) (cc_dbl (by simp [q])))
        (cc_dbl_inv (by simp [q]))) (cc_dbl (by simp [q]))
    · exact cc_mul_one (cc_mul_one (cc_mul_one
        (cc_dbl_inv (by simp [q])) (cc_dbl (by simp [q])))
        (cc_dbl_inv (by simp [q]))) (cc_dbl (by simp [q]))
  · have hqX : ∀ g : Z2Z2,
        algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (q g) = qVar g := fun _ ↦ rfl
    rw [map_mul]
    conv_lhs => arg 1; rw [map_mul, h6map, map_mul, h8map, h9map]
    conv_lhs => arg 2; rw [map_mul, h10map, h11map]
    simp only [map_mul, hqX, ← q0_def, ← qa_def, ← qb_def, ← qc_def]
    have h1 : q0 * (q0 * qa)⁻¹ = qa⁻¹ := by field_simp [q0_ne_zero, qa_ne_zero]
    have h2 : q0 * qa * qc * qProd⁻¹ = qb⁻¹ := by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero]
    have h3 : q0 * qa * qc * (q0 * qa)⁻¹ = qc := by field_simp [q0_ne_zero, qa_ne_zero]
    rw [h1, h2, h3, lemma430FactorC6_def]; simp only [zpow_natCast]; ring

private lemma diagStaircaseEvenExpect_0acb_rpcMinus_eq (l : ℕ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    ι (diagStaircaseEvenExpect q color0 colorA colorC colorB true l) =
      (ι (diagStaircaseEvenExpect q color0 colorA colorC colorB false l) *
          macMahonHat qa qProd * macMahonHat qb qProd * macMahonHat qc qProd *
          macMahonHat (qa * qb * qc) qProd) /
        (macMahonHatSub0 qa qProd l * macMahonHatSub0 qb qProd l *
          macMahonHatSub1 qc qProd l * macMahonHatSub0 (qa * qb * qc) qProd l) := by
  intro q ι
  obtain ⟨c5, h5eq, h5cc, h5map⟩ := diagStaircaseEvenExpect_0acb_ePlus l
  obtain ⟨c6, h6eq, h6cc, h6map⟩ := diagStaircaseEvenExpect_0acb_eMinus l
  have hprod : ι (c5 * c6) = lemma430FactorC5 (l : ℤ) * lemma430FactorC6 (l : ℤ) := by
    rw [map_mul, h5map, h6map]
  have hne : lemma430FactorC5 (l : ℤ) * lemma430FactorC6 (l : ℤ) ≠ 0 := by
    rw [← hprod]
    exact algebraMap_ne_zero_of_constantCoeff_eq_one (cc_mul_one h5cc h6cc)
  have heq : ι (diagStaircaseEvenExpect q color0 colorA colorC colorB false l) =
      (lemma430FactorC5 (l : ℤ) * lemma430FactorC6 (l : ℤ)) *
        ι (diagStaircaseEvenExpect q color0 colorA colorC colorB true l) := by
    rw [h5eq, h6eq, ← mul_assoc, map_mul, hprod]
  have hinv : ι (diagStaircaseEvenExpect q color0 colorA colorC colorB true l) =
      ι (diagStaircaseEvenExpect q color0 colorA colorC colorB false l) *
        (lemma430FactorC5 (l : ℤ) * lemma430FactorC6 (l : ℤ))⁻¹ := by
    rw [heq, mul_comm (lemma430FactorC5 (l : ℤ) * _), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [hinv, lemma430FactorC5_mul_C6_inv l]; ring

private lemma diagStaircaseOddExpect_b0ac_ePlus (l : ℕ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let L_t := singleStep q colorB false 1 ∘ singleStep q color0 true 1 ∘
      singleStep q colorA false 1 ∘ singleStep q colorC true 1
    let R_f := singleStep q colorA false (-1) ∘ singleStep q colorC false (-1) ∘
      singleStep q colorB false (-1) ∘ singleStep q color0 false (-1)
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    ∃ c7 : MvPowerSeries Z2Z2 ℚ,
      diagStaircaseOddExpect q colorB color0 colorA colorC false l =
        c7 * infLeftTailBra (fun _ ↦ L_t)
          (diagMidChain q colorB color0 colorA colorC false true l 1
            (infRightTailKet (fun _ ↦ R_f))) ∧
      constantCoeff c7 = 1 ∧
      ι c7 = lemma430FactorC7 (l : ℤ) := by
  intro q L_t R_f ι
  have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  have hwgRf : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_f)) :=
    isWeightGradedKet_infRightTailKet (fun _ ↦ isRaisingBlock_singleStep4 hq ..)
  have hwgMff : IsWeightGradedKet
      (diagMidChain q colorB color0 colorA colorC false false l 1
        (infRightTailKet (fun _ ↦ R_f))) :=
    diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _ hwgRf
  have h1 := (lemma4_24_diag_E_move_1 perm_B0AC).2.1 _ hwgMff
  obtain ⟨h2eq, h2map⟩ := lemma4_25_diag_E_move_2_part1 perm_B0AC l 1 (.inr rfl)
    (q colorA * q colorC) hwgRf
  obtain ⟨h3eq, h3map⟩ := lemma4_25_diag_E_move_2_part1 perm_B0AC l 1 (.inr rfl)
    (1 : MvPowerSeries Z2Z2 ℚ) (isWeightGradedKet_diagInfOpEPlus hwgRf)
  obtain ⟨h4eq, h4map⟩ := lemma4_25_diag_E_move_2_part2 perm_B0AC l
    (isWeightGradedKet_diagInfOpEPlus (isWeightGradedKet_diagInfOpEPlus hwgRf))
  obtain ⟨h5eq, h5map⟩ := lemma4_26_diag_E_move_3 perm_ACB0 (1 : MvPowerSeries Z2Z2 ℚ)
  obtain ⟨h6eq, h6map⟩ := lemma4_26_diag_E_move_3 perm_ACB0 (q colorB * q color0)
  have hqp : q colorA * q colorC * q colorB * q color0 = qProdPS := X_perm_mul_eq_qProdPS perm_ACB0
  have harg1 : (1 : MvPowerSeries Z2Z2 ℚ) * qProdPS ^ l * q colorB ^ 1 * q color0 ^ 1 =
      (q colorB * q color0) * qProdPS ^ l := by dsimp only [q]; ring
  have harg2 : q colorA * q colorC * qProdPS ^ l * q colorB ^ 1 * q color0 ^ 1 =
      (1 : MvPowerSeries Z2Z2 ℚ) * qProdPS ^ (l + 1) := by
    rw [pow_succ', ← hqp]; dsimp only [q]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [diagStaircaseOddExpect_eq_midChain]
    rw [h1, h2eq, diagInfOpEPlus_smul constantCoeff_qProdPS _
        (diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _
          (isWeightGradedKet_diagInfOpEPlus hwgRf)),
      h3eq, smul_smul, h4eq, smul_smul, harg1, harg2,
      diagInfOpEPlus_comm constantCoeff_qProdPS hwgRf,
      ← diagInfOpEPlus_split constantCoeff_qProdPS (l + 1)
        (isWeightGradedKet_diagInfOpEPlus hwgRf),
      diagInfOpEPlus_comm constantCoeff_qProdPS hwgRf,
      ← diagInfOpEPlus_split constantCoeff_qProdPS l
        (isWeightGradedKet_diagInfOpEPlus hwgRf),
      h5eq, diagInfOpEPlus_smul constantCoeff_qProdPS _ hwgRf, h6eq, smul_smul,
      diagMidChain_smul hq colorB color0 colorA colorC false true l 1 _ hwgRf, smul_smul,
      infLeftTailBra_smul (fun _ ↦ isLoweringBlock_singleStep4 hq ..) _
        (diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _ hwgRf)
        (fun _ _ hΨ ↦ singleStep4_pos_smul hq colorB color0 colorA colorC false true false true
          _ hΨ)]
  · refine cc_mul_one (cc_mul_one (cc_mul_one ?_ ?_) ?_) (cc_mul_one ?_ ?_)
    · exact cc_mul_one (cc_prod_evenQPoch_inv fun _ ↦ by simp [q])
        (cc_prod_evenQPoch_inv fun _ ↦ by simp [q])
    · exact cc_mul_one (cc_prod_evenQPoch_inv fun _ ↦ by simp)
        (cc_prod_evenQPoch_inv fun _ ↦ by simp)
    · exact cc_mul_one (cc_mul_one (cc_mul_one
        (constantCoeff_evenMacMahonAux2PS (hq colorB) _)
        (constantCoeff_evenMacMahonAux2PS (by simp) _))
        (constantCoeff_evenMacMahonAux2PS (by simp) _))
        (constantCoeff_evenMacMahonAux2PS (hq colorA) _)
    · exact cc_mul_one (cc_mul_one (cc_mul_one
        (cc_dbl_inv (by simp [constantCoeff_qProdPS])) (cc_dbl_inv (by simp)))
        (cc_dbl_inv (by simp))) (cc_dbl_inv (by simp))
    · exact cc_mul_one (cc_mul_one (cc_mul_one
        (cc_dbl_inv (by simp [q, constantCoeff_qProdPS])) (cc_dbl_inv (by simp [q])))
        (cc_dbl_inv (by simp [q]))) (cc_dbl_inv (by simp [q]))
  · have hqX : ∀ g : Z2Z2,
        algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (q g) = qVar g := fun _ ↦ rfl
    rw [map_mul]
    conv_lhs => arg 1; rw [map_mul, map_mul, h2map, h3map, h4map]
    conv_lhs => arg 2; rw [map_mul, h5map, h6map]
    simp only [map_mul, map_one, one_mul, hqX, ← q0_def, ← qa_def, ← qb_def, ← qc_def]
    have h1 : qa * qc * qProd⁻¹ * qb = q0⁻¹ := by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero]
    have h2 : qa * qc * qc⁻¹ = qa := by field_simp [qc_ne_zero]
    have h3 : qProd⁻¹ * qb = qb * qProd⁻¹ := mul_comm _ _
    have h4 : qb * q0 = q0 * qb := mul_comm _ _
    have h5 : qb * q0 * q0⁻¹ = qb := by field_simp [q0_ne_zero]
    have h6 : qb * q0 * (qb * q0)⁻¹ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero qb_ne_zero q0_ne_zero)
    have h7 : qb * q0 * qProd⁻¹ * qa = qc⁻¹ := by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero]
    rw [h1, h2, h3, h5, h6, h7, h4, lemma430FactorC7_def]
    simp only [← Nat.cast_add_one, zpow_natCast]; ring

private lemma diagStaircaseOddExpect_b0ac_eMinus (l : ℕ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let L_t := singleStep q colorB false 1 ∘ singleStep q color0 true 1 ∘
      singleStep q colorA false 1 ∘ singleStep q colorC true 1
    let R_f := singleStep q colorA false (-1) ∘ singleStep q colorC false (-1) ∘
      singleStep q colorB false (-1) ∘ singleStep q color0 false (-1)
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    ∃ c8 : MvPowerSeries Z2Z2 ℚ,
      infLeftTailBra (fun _ ↦ L_t)
        (diagMidChain q colorB color0 colorA colorC false true l 1
          (infRightTailKet (fun _ ↦ R_f))) =
        c8 * diagStaircaseOddExpect q colorB color0 colorA colorC true l ∧
      constantCoeff c8 = 1 ∧
      ι c8 = lemma430FactorC8 (l : ℤ) := by
  intro q L_t R_f ι
  have hq : ∀ g, constantCoeff (q g) = 0 := MvPowerSeries.constantCoeff_X
  set R_t := singleStep q colorA false (-1) ∘ singleStep q colorC true (-1) ∘
    singleStep q colorB false (-1) ∘ singleStep q color0 true (-1)
  have hwgRt : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_t)) :=
    isWeightGradedKet_infRightTailKet (fun _ ↦ isRaisingBlock_singleStep4 hq ..)
  have hwgMft : IsWeightGradedKet
      (diagMidChain q colorB color0 colorA colorC false true l 1
        (infRightTailKet (fun _ ↦ R_t))) :=
    diagMidChain_isWeightGradedKet hq _ _ _ _ _ _ _ _ hwgRt
  have h7 := (lemma4_24_diag_E_move_1 perm_ACB0).2.2.2
  obtain ⟨h8eq, h8map⟩ := lemma4_28_diag_E_move_5_part2 perm_B0AC l
    (x := q colorA * q colorC) (by simp [q])
    (isWeightGradedKet_diagInfOpEMinus (q₀ := qProdPS) constantCoeff_qProdPS hwgRt)
  obtain ⟨h9eq, h9map⟩ := lemma4_28_diag_E_move_5_part2 perm_B0AC l
    (x := qProdPS) constantCoeff_qProdPS hwgRt
  obtain ⟨-, ⟨h10eq, h10map⟩⟩ := lemma4_29_diag_E_move_6 perm_B0AC
    (x := q colorA * q colorC * qProdPS ^ l * (q colorB * q color0)) (by simp [q])
    (isWeightGradedKet_diagInfOpEMinus
      (x := qProdPS * qProdPS ^ l * (q colorB * q color0)) (q₀ := qProdPS)
      (by simp [constantCoeff_qProdPS]) hwgMft)
  obtain ⟨-, ⟨h11eq, h11map⟩⟩ := lemma4_29_diag_E_move_6 perm_B0AC
    (x := qProdPS * qProdPS ^ l * (q colorB * q color0)) (by simp [constantCoeff_qProdPS]) hwgMft
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · rw [diagStaircaseOddExpect_eq_midChain]
    rw [h7, h8eq, h9eq,
      diagInfOpEMinus_smul constantCoeff_qProdPS _ (diagInfOpEMinus _ qProdPS _), smul_smul,
      infLeftTailBra_smul (fun _ ↦ isLoweringBlock_singleStep4 hq ..) _
        (isWeightGradedKet_diagInfOpEMinus (by simp [q])
          (isWeightGradedKet_diagInfOpEMinus (by simp [constantCoeff_qProdPS]) hwgMft))
        (fun _ _ hΨ ↦ singleStep4_pos_smul hq colorB color0 colorA colorC false true false true
          _ hΨ),
      h10eq, h11eq]
    rw [mul_reassoc4]
  · refine cc_mul_one (cc_mul_one ?_ ?_) (cc_mul_one ?_ ?_)
    · exact cc_mul_one (cc_prod_evenQPoch fun _ ↦ by simp [q])
        (cc_prod_evenQPoch fun _ ↦ by simp [q])
    · exact cc_mul_one (cc_prod_evenQPoch fun _ ↦ by simp [constantCoeff_qProdPS])
        (cc_prod_evenQPoch fun _ ↦ by simp [constantCoeff_qProdPS])
    · exact cc_mul_one (cc_mul_one (cc_mul_one
        (cc_dbl (by simp [q])) (cc_dbl_inv (by simp [q])))
        (cc_dbl (by simp [q]))) (cc_dbl_inv (by simp [q]))
    · exact cc_mul_one (cc_mul_one (cc_mul_one
        (cc_dbl (by simp [constantCoeff_qProdPS])) (cc_dbl_inv (by simp [constantCoeff_qProdPS])))
        (cc_dbl (by simp [constantCoeff_qProdPS]))) (cc_dbl_inv (by simp [constantCoeff_qProdPS]))
  · have hqX : ∀ g : Z2Z2,
        algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2) (q g) = qVar g := fun _ ↦ rfl
    rw [map_mul]
    conv_lhs => arg 1; rw [map_mul, h8map, h9map]
    conv_lhs => arg 2; rw [map_mul, h10map, h11map]
    simp only [map_mul, map_pow, hqX, algebraMap_qProdPS, ← q0_def, ← qa_def, ← qb_def, ← qc_def]
    have h1 : qa * qc * qProd⁻¹ = (q0 * qb)⁻¹ := by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero]
    have h2 : qa * qc * (qa * qc)⁻¹ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero qa_ne_zero qc_ne_zero)
    have h3 : qProd * qProd⁻¹ = 1 := mul_inv_cancel₀ qProd_ne_zero
    have h4 : qProd * (qa * qc)⁻¹ = q0 * qb := by
      rw [qProd_def]; field_simp [qa_ne_zero, qc_ne_zero]
    have h5 : qa * qc * qProd ^ l * (qb * q0) * qProd⁻¹ = qProd ^ l := by
      rw [qProd_def]; field_simp [qa_ne_zero, qb_ne_zero, qc_ne_zero, q0_ne_zero]
    have h6 : qa * qc * qProd ^ l * (qb * q0) * (qb * q0)⁻¹ = qProd ^ l * qa * qc := by
      field_simp [qb_ne_zero, q0_ne_zero]
    have h7 : qProd * qProd ^ l * (qb * q0) * qProd⁻¹ = qProd ^ l * q0 * qb := by
      field_simp [qProd_ne_zero]
    have h8 : qProd * qProd ^ l * (qb * q0) * (qb * q0)⁻¹ = qProd ^ (l + 1) := by
      rw [pow_succ']; field_simp [qb_ne_zero, q0_ne_zero]
    rw [h1, h2, h3, h4, h5, h6, h7, h8, lemma430FactorC8_def]
    simp only [← Nat.cast_add_one, zpow_natCast, mul_inv_rev]; ring

private lemma diagStaircaseOddExpect_b0ac_rpcMinus_eq (l : ℕ) :
    let q : Z2Z2 → MvPowerSeries Z2Z2 ℚ := MvPowerSeries.X
    let ι := algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
    ι (diagStaircaseOddExpect q colorB color0 colorA colorC true l) =
      (ι (diagStaircaseOddExpect q colorB color0 colorA colorC false l) *
          macMahonHat qa qProd * macMahonHat qb qProd * macMahonHat q0 qProd *
          macMahonHat (qa * qb * q0) qProd) /
        (macMahonHatSub1 qa qProd (l + 1 : ℤ) * macMahonHatSub1 qb qProd (l + 1 : ℤ) *
          macMahonHatSub0 q0 qProd (l + 1 : ℤ) *
          macMahonHatSub1 (qa * qb * q0) qProd (l + 1 : ℤ)) := by
  intro q ι
  obtain ⟨c7, h7eq, h7cc, h7map⟩ := diagStaircaseOddExpect_b0ac_ePlus l
  obtain ⟨c8, h8eq, h8cc, h8map⟩ := diagStaircaseOddExpect_b0ac_eMinus l
  have hprod : ι (c7 * c8) = lemma430FactorC7 (l : ℤ) * lemma430FactorC8 (l : ℤ) := by
    rw [map_mul, h7map, h8map]
  have hne : lemma430FactorC7 (l : ℤ) * lemma430FactorC8 (l : ℤ) ≠ 0 := by
    rw [← hprod]
    exact algebraMap_ne_zero_of_constantCoeff_eq_one (cc_mul_one h7cc h8cc)
  have heq : ι (diagStaircaseOddExpect q colorB color0 colorA colorC false l) =
      (lemma430FactorC7 (l : ℤ) * lemma430FactorC8 (l : ℤ)) *
        ι (diagStaircaseOddExpect q colorB color0 colorA colorC true l) := by
    rw [h7eq, h8eq, ← mul_assoc, map_mul, hprod]
  have hinv : ι (diagStaircaseOddExpect q colorB color0 colorA colorC true l) =
      ι (diagStaircaseOddExpect q colorB color0 colorA colorC false l) *
        (lemma430FactorC7 (l : ℤ) * lemma430FactorC8 (l : ℤ))⁻¹ := by
    rw [heq, mul_comm (lemma430FactorC7 (l : ℤ) * _), mul_assoc, mul_inv_cancel₀ hne, mul_one]
  rw [hinv, lemma430FactorC7_mul_C8_inv l]; ring

end DiagStaircaseRatios

/-! ### 3. Lemma 4.30 (`\label{Z4-RPC-}`, lines 2662–2728) -/

section Lemma430

/-- **Lemma 4.30, case $m \equiv 0 \pmod 4$**: relation between
$Z_{\mathfrak{RP}_-(\nu)}$ and $V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}(q_0, q_b, q_c, q_a)$ on
staircases $\nu = (m, m - 1, \dots, 1)$, including $m = 0$. -/
theorem lemma4_30_mod4_0 {m : ℕ} (hm : m % 4 = 0) :
    let l : ℤ := ((m + 1) / 2 : ℕ)
    rpcGenFunMinus (YoungDiagram.staircase m) =
      (z4InZ2Z2 (YoungDiagram.staircase m) * macMahonHat qa qProd * macMahonHat qb qProd *
          macMahonHat qc qProd * macMahonHat (qa * qb * qc) qProd) /
        (macMahonHatSub m qa qProd l * macMahonHatSub m qb qProd l *
          macMahonHatSub (m + 1) qc qProd l * macMahonHatSub m (qa * qb * qc) qProd l) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 2 * r := ⟨m / 2, by omega⟩
  dsimp only
  rw [lemma4_15_rpcMinus_mod4_0 hm, lemma4_15_z4_mod4_0 hm, show 2 * r / 2 = r by omega,
    show (2 * r + 1) / 2 = r by omega]
  simp only [macMahonHatSub_two_mul, macMahonHatSub_two_mul_add_one]
  exact diagStaircaseEvenExpect_0acb_rpcMinus_eq r

/-- **Lemma 4.30, case $m \equiv 1 \pmod 4$**: relation between
$Z_{\mathfrak{RP}_-(\nu)}$ and $V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}(q_0, q_b, q_c, q_a)$ on
staircases $\nu = (m, m - 1, \dots, 1)$. -/
theorem lemma4_30_mod4_1 {m : ℕ} (hm : m % 4 = 1) :
    let l : ℤ := ((m + 1) / 2 : ℕ)
    rpcGenFunMinus (YoungDiagram.staircase m) =
      (z4InZ2Z2 (YoungDiagram.staircase m) * macMahonHat qa qProd * macMahonHat qb qProd *
          macMahonHat q0 qProd * macMahonHat (qa * qb * q0) qProd) /
        (macMahonHatSub m qa qProd l * macMahonHatSub m qb qProd l *
          macMahonHatSub (m + 1) q0 qProd l * macMahonHatSub m (qa * qb * q0) qProd l) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 2 * r + 1 := ⟨(m - 1) / 2, by omega⟩
  dsimp only
  rw [lemma4_15_rpcMinus_mod4_1 hm, lemma4_15_z4_mod4_1 hm, show (2 * r + 1 - 1) / 2 = r by omega,
    show (2 * r + 1 + 1) / 2 = r + 1 by omega]
  simp only [macMahonHatSub_two_mul_add_one, show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
    macMahonHatSub_two_mul, Nat.cast_add_one]
  exact diagStaircaseOddExpect_b0ac_rpcMinus_eq r

/-- **Lemma 4.30, case $m \equiv 2 \pmod 4$**: relation between
$Z_{\mathfrak{RP}_-(\nu)}$ and $V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}(q_0, q_b, q_c, q_a)$ on
staircases $\nu = (m, m - 1, \dots, 1)$. -/
theorem lemma4_30_mod4_2 {m : ℕ} (hm : m % 4 = 2) :
    let l : ℤ := ((m + 1) / 2 : ℕ)
    rpcGenFunMinus (YoungDiagram.staircase m) =
      (z4InZ2Z2 (YoungDiagram.staircase m) * macMahonHat qa qProd * macMahonHat qb qProd *
          macMahonHat q0 qProd * macMahonHat (qa * qb * q0) qProd) /
        (macMahonHatSub m qa qProd l * macMahonHatSub m qb qProd l *
          macMahonHatSub (m + 1) q0 qProd l * macMahonHatSub m (qa * qb * q0) qProd l) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 2 * r := ⟨m / 2, by omega⟩
  dsimp only
  obtain ⟨hR, hZ⟩ := rename_swap0CAB_mod4_2 hm
  rw [show 2 * r / 2 = r by omega] at hR hZ
  have hbase := congrArg (renameFormalSeriesFieldEquiv swap0CABEquiv)
    (diagStaircaseEvenExpect_0acb_rpcMinus_eq r)
  rw [← hR, ← hZ, rename_swap0CAB_invol, map_div₀, map_mul, map_mul, map_mul, map_mul,
    map_mul, map_mul, map_mul, rename_swap0CAB_invol] at hbase
  have ha := rename_swap0CAB_macMahonHat_and_subs 1 0 0 0 (by omega) r
  have hb := rename_swap0CAB_macMahonHat_and_subs 0 1 0 0 (by omega) r
  have hc := rename_swap0CAB_macMahonHat_and_subs 0 0 1 0 (by omega) r
  have habc := rename_swap0CAB_macMahonHat_and_subs 1 1 1 0 (by omega) r
  simp only [zpow_one, zpow_zero, mul_one, one_mul, map_mul, rename_swap0CAB_qa,
    rename_swap0CAB_qb, rename_swap0CAB_qc] at ha hb hc habc
  rw [ha.1, hb.1, hc.1, habc.1, ha.2.1, hb.2.1, hc.2.2, habc.2.1,
    show qb * qa * q0 = qa * qb * q0 by ring] at hbase
  rw [show (2 * r + 1) / 2 = r by omega, hbase]
  simp only [macMahonHatSub_two_mul, macMahonHatSub_two_mul_add_one]
  ring

/-- **Lemma 4.30, case $m \equiv 3 \pmod 4$**: relation between
$Z_{\mathfrak{RP}_-(\nu)}$ and $V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}(q_0, q_b, q_c, q_a)$ on
staircases $\nu = (m, m - 1, \dots, 1)$. -/
theorem lemma4_30_mod4_3 {m : ℕ} (hm : m % 4 = 3) :
    let l : ℤ := ((m + 1) / 2 : ℕ)
    rpcGenFunMinus (YoungDiagram.staircase m) =
      (z4InZ2Z2 (YoungDiagram.staircase m) * macMahonHat qa qProd * macMahonHat qb qProd *
          macMahonHat qc qProd * macMahonHat (qa * qb * qc) qProd) /
        (macMahonHatSub m qa qProd l * macMahonHatSub m qb qProd l *
          macMahonHatSub (m + 1) qc qProd l * macMahonHatSub m (qa * qb * qc) qProd l) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 2 * r + 1 := ⟨(m - 1) / 2, by omega⟩
  dsimp only
  obtain ⟨hR, hZ⟩ := rename_swap0CAB_mod4_3 hm
  rw [show (2 * r + 1 - 1) / 2 = r by omega] at hR hZ
  have hbase := congrArg (renameFormalSeriesFieldEquiv swap0CABEquiv)
    (diagStaircaseOddExpect_b0ac_rpcMinus_eq r)
  rw [← hR, ← hZ, rename_swap0CAB_invol, map_div₀, map_mul, map_mul, map_mul, map_mul,
    map_mul, map_mul, map_mul, rename_swap0CAB_invol] at hbase
  have ha := rename_swap0CAB_macMahonHat_and_subs 1 0 0 0 (by omega) (r + 1 : ℤ)
  have hb := rename_swap0CAB_macMahonHat_and_subs 0 1 0 0 (by omega) (r + 1 : ℤ)
  have h0 := rename_swap0CAB_macMahonHat_and_subs 0 0 0 1 (by omega) (r + 1 : ℤ)
  have hab0 := rename_swap0CAB_macMahonHat_and_subs 1 1 0 1 (by omega) (r + 1 : ℤ)
  simp only [zpow_one, zpow_zero, mul_one, one_mul, map_mul, rename_swap0CAB_qa,
    rename_swap0CAB_qb, rename_swap0CAB_q0] at ha hb h0 hab0
  rw [ha.1, hb.1, h0.1, hab0.1, ha.2.2, hb.2.2, h0.2.1, hab0.2.2,
    show qb * qa * qc = qa * qb * qc by ring] at hbase
  rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, hbase]
  simp only [macMahonHatSub_two_mul_add_one, show 2 * r + 1 + 1 = 2 * (r + 1) by omega,
    macMahonHatSub_two_mul, Nat.cast_add_one]
  ring

/-- **Lemma 4.30 (`\label{Z4-RPC-}`, lines 2662–2728)**: for every staircase partition
$\nu = (m, m - 1, \dots, 1)$ ($m \in \mathbb{N}$, including $m = 0$), with
$l = \lfloor (m + 1) / 2 \rfloor$:
- if $m \equiv 0 \text{ or } 3 \pmod 4$,
  $Z_{\mathfrak{RP}_-(\nu)} = V^{\mathbb{Z}_4}_{\emptyset\emptyset\nu}(q_0, q_b, q_c, q_a) \cdot
  \frac{\widehat{\mathbf{M}}(q_a, q)\widehat{\mathbf{M}}(q_b, q)\widehat{\mathbf{M}}(q_c, q)
  \widehat{\mathbf{M}}(q_a q_b q_c, q)}{\widehat{\mathbf{M}}_{2\{m/2\}}(q_a, q; l)
  \widehat{\mathbf{M}}_{2\{m/2\}}(q_b, q; l)\widehat{\mathbf{M}}_{1-2\{m/2\}}(q_c, q; l)
  \widehat{\mathbf{M}}_{2\{m/2\}}(q_a q_b q_c, q; l)}$;
- if $m \equiv 1 \text{ or } 2 \pmod 4$, the same identity holds with $q_c$ replaced by $q_0$. -/
theorem lemma4_30_rpcMinus_eq_z4 (m : ℕ) :
    let l : ℤ := ((m + 1) / 2 : ℕ)
    ((m % 4 = 0 ∨ m % 4 = 3) →
      rpcGenFunMinus (YoungDiagram.staircase m) =
        (z4InZ2Z2 (YoungDiagram.staircase m) * macMahonHat qa qProd * macMahonHat qb qProd *
            macMahonHat qc qProd * macMahonHat (qa * qb * qc) qProd) /
          (macMahonHatSub m qa qProd l * macMahonHatSub m qb qProd l *
            macMahonHatSub (m + 1) qc qProd l * macMahonHatSub m (qa * qb * qc) qProd l)) ∧
    ((m % 4 = 1 ∨ m % 4 = 2) →
      rpcGenFunMinus (YoungDiagram.staircase m) =
        (z4InZ2Z2 (YoungDiagram.staircase m) * macMahonHat qa qProd * macMahonHat qb qProd *
            macMahonHat q0 qProd * macMahonHat (qa * qb * q0) qProd) /
          (macMahonHatSub m qa qProd l * macMahonHatSub m qb qProd l *
            macMahonHatSub (m + 1) q0 qProd l * macMahonHatSub m (qa * qb * q0) qProd l)) :=
  ⟨fun h ↦ h.elim lemma4_30_mod4_0 lemma4_30_mod4_3,
   fun h ↦ h.elim lemma4_30_mod4_1 lemma4_30_mod4_2⟩

end Lemma430

end Papers.arxiv_2512_24196
