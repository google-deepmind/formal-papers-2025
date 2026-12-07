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
import Papers.arxiv_2512_24196.AntidiagInfiniteOps
import Papers.arxiv_2512_24196.AntidiagExchange
import Papers.arxiv_2512_24196.AntidiagEMoves

/-!
# 1-Leg DT $\mathbb{Z}_2 \times \mathbb{Z}_2$-Vertex and Restricted Pyramid Configurations

Formalization of Lemma 4.23 (`\label{Z2Z2-RPC+}`, lines 2437–2499) of Yijie Lin, *"On the 1-leg
Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex"* (`arXiv:2512.24196v2`), proved under
standard Lean axioms for all $m \in \mathbb{N}$ (including $m = 0$ and all four residue classes
$m \bmod 4 \in \{0, 1, 2, 3\}$):

- `lemma4_23_mod4_0`, `lemma4_23_mod4_1`, `lemma4_23_mod4_2`, `lemma4_23_mod4_3`: per-residue
  identities relating `dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m)` to
  `rpcGenFunPlus (YoungDiagram.staircase m)` under `swapABEquiv` or `swap0CEquiv`.
- `lemma4_23_dtZ2Z2_eq_rpcPlus`: unified statement of Lemma 4.23 covering both pairs of residue
  classes `(m % 4 = 0 ∨ m % 4 = 3)` and `(m % 4 = 1 ∨ m % 4 = 2)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_24196

open MvPowerSeries AlgebraicGeometry

/-! ### 1. Series covariance and `doubleExpFieldHom` MacMahon bridges -/

section SeriesBridges

private lemma z2z2CheckerWeight_eq {σ : Type*} (q : Z2Z2 → MvPowerSeries σ ℚ) (g h : Z2Z2) :
    z2z2CheckerWeight q g h = compCheckerWeightOp (q g) (q h) := rfl

private lemma map_checkerStaircaseEvenExpect {σ τ : Type*}
    {φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ} (hφ : IsOrderPreservingSeriesHom φ)
    {q : Z2Z2 → MvPowerSeries σ ℚ} (hq : ∀ g, constantCoeff (q g) = 0)
    (altPrime : Bool) (r : ℕ) :
    φ (checkerStaircaseEvenExpect q altPrime r) =
      checkerStaircaseEvenExpect (fun g ↦ φ (q g)) altPrime r := by
  have hq' : ∀ g, constantCoeff (φ (q g)) = 0 := fun g ↦ (hφ.map_constantCoeff _).trans (hq g)
  rw [← biInfTransferExpect_tildeQOp_even hq altPrime r,
    ← biInfTransferExpect_tildeQOp_even hq' altPrime r]
  simp_rw [tildeQOp_def, z2z2CheckerWeight_eq]
  exact map_biInfTransferExpect_checker hφ _ _ _ _ (fun _ ↦ hq _) (fun _ ↦ hq _)

private lemma map_checkerStaircaseOddExpect {σ τ : Type*}
    {φ : MvPowerSeries σ ℚ →+* MvPowerSeries τ ℚ} (hφ : IsOrderPreservingSeriesHom φ)
    {q : Z2Z2 → MvPowerSeries σ ℚ} (hq : ∀ g, constantCoeff (q g) = 0)
    (altPrime : Bool) (r : ℕ) :
    φ (checkerStaircaseOddExpect q altPrime r) =
      checkerStaircaseOddExpect (fun g ↦ φ (q g)) altPrime r := by
  have hq' : ∀ g, constantCoeff (φ (q g)) = 0 := fun g ↦ (hφ.map_constantCoeff _).trans (hq g)
  rw [← biInfTransferExpect_tildeQOp_odd hq altPrime r,
    ← biInfTransferExpect_tildeQOp_odd hq' altPrime r]
  simp_rw [tildeQOp_def, z2z2CheckerWeight_eq]
  exact map_biInfTransferExpect_checker hφ _ _ _ _ (fun _ ↦ hq _) (fun _ ↦ hq _)

private lemma doubleExp_checkerEvenExpect (altPrime : Bool) (r : ℕ) :
    doubleExpFieldHom Z2Z2 (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (checkerStaircaseEvenExpect MvPowerSeries.X altPrime r)) =
      algebraMap PSHalf FSHalf (checkerStaircaseEvenExpect qHalf altPrime r) := by
  rw [doubleExpFieldHom_algebraMap]
  refine congrArg (algebraMap PSHalf FSHalf) ?_
  have hfun : (fun g ↦ (doubleExpRingHom Z2Z2).toRingHom (MvPowerSeries.X g)) = qHalf := by
    funext g; exact (qHalf_def g).symm
  have h := map_checkerStaircaseEvenExpect
    (isOrderPreservingSeriesHom_doubleExpRingHom Z2Z2) MvPowerSeries.constantCoeff_X altPrime r
  rw [hfun] at h; exact h

private lemma doubleExp_checkerOddExpect (altPrime : Bool) (r : ℕ) :
    doubleExpFieldHom Z2Z2 (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (checkerStaircaseOddExpect MvPowerSeries.X altPrime r)) =
      algebraMap PSHalf FSHalf (checkerStaircaseOddExpect qHalf altPrime r) := by
  rw [doubleExpFieldHom_algebraMap]
  refine congrArg (algebraMap PSHalf FSHalf) ?_
  have hfun : (fun g ↦ (doubleExpRingHom Z2Z2).toRingHom (MvPowerSeries.X g)) = qHalf := by
    funext g; exact (qHalf_def g).symm
  have h := map_checkerStaircaseOddExpect
    (isOrderPreservingSeriesHom_doubleExpRingHom Z2Z2) MvPowerSeries.constantCoeff_X altPrime r
  rw [hfun] at h; exact h

private lemma rename_checkerEvenExpect_invol (e : Z2Z2 ≃ Z2Z2) (he : ∀ g, e (e g) = g)
    (q : Z2Z2 → MvPowerSeries Z2Z2 ℚ) (hq : ∀ g, q g = MvPowerSeries.X (e g))
    (altPrime : Bool) (r : ℕ) :
    renameFormalSeriesFieldEquiv e (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (checkerStaircaseEvenExpect q altPrime r)) =
      algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (checkerStaircaseEvenExpect MvPowerSeries.X altPrime r) := by
  rw [renameFormalSeriesFieldEquiv_apply_eq_rename, renameFormalSeriesField_algebraMap]
  refine congrArg (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)) ?_
  have hmap := map_checkerStaircaseEvenExpect (isOrderPreservingSeriesHom_rename e.toEmbedding)
    (q := q) (fun g ↦ by rw [hq g]; exact MvPowerSeries.constantCoeff_X (e g)) altPrime r
  have hfun : (fun g ↦ (MvPowerSeries.rename (R := ℚ) e.toEmbedding).toRingHom (q g)) =
      (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ) := by
    funext g; rw [hq g]; simp [MvPowerSeries.rename_X, he g]
  rw [hfun] at hmap; exact hmap

private lemma rename_checkerOddExpect_invol (e : Z2Z2 ≃ Z2Z2) (he : ∀ g, e (e g) = g)
    (q : Z2Z2 → MvPowerSeries Z2Z2 ℚ) (hq : ∀ g, q g = MvPowerSeries.X (e g))
    (altPrime : Bool) (r : ℕ) :
    renameFormalSeriesFieldEquiv e (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (checkerStaircaseOddExpect q altPrime r)) =
      algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)
        (checkerStaircaseOddExpect MvPowerSeries.X altPrime r) := by
  rw [renameFormalSeriesFieldEquiv_apply_eq_rename, renameFormalSeriesField_algebraMap]
  refine congrArg (algebraMap (MvPowerSeries Z2Z2 ℚ) (FormalSeriesField Z2Z2)) ?_
  have hmap := map_checkerStaircaseOddExpect (isOrderPreservingSeriesHom_rename e.toEmbedding)
    (q := q) (fun g ↦ by rw [hq g]; exact MvPowerSeries.constantCoeff_X (e g)) altPrime r
  have hfun : (fun g ↦ (MvPowerSeries.rename (R := ℚ) e.toEmbedding).toRingHom (q g)) =
      (MvPowerSeries.X : Z2Z2 → MvPowerSeries Z2Z2 ℚ) := by
    funext g; rw [hq g]; simp [MvPowerSeries.rename_X, he g]
  rw [hfun] at hmap; exact hmap

private lemma doubleExp_q0 : doubleExpFieldHom Z2Z2 q0 = qF color0 := by
  rw [q0_def, qF_eq_doubleExp]
private lemma doubleExp_qa : doubleExpFieldHom Z2Z2 qa = qF colorA := by
  rw [qa_def, qF_eq_doubleExp]
private lemma doubleExp_qb : doubleExpFieldHom Z2Z2 qb = qF colorB := by
  rw [qb_def, qF_eq_doubleExp]
private lemma doubleExp_qc : doubleExpFieldHom Z2Z2 qc = qF colorC := by
  rw [qc_def, qF_eq_doubleExp]

private lemma doubleExp_macMahon_qProd_pow (n : ℕ) :
    doubleExpFieldHom Z2Z2 (macMahon (qProd ^ (n : ℤ)) qProd) =
      macMahon (qProdF ^ n) qProdF := by
  have hpair : IsFormalQPair (qProd ^ (n : ℤ)) qProd := by
    have h := isFormalQPair_z2z2_monomial n n n n
    have heq : qa ^ (n : ℤ) * qb ^ (n : ℤ) * qc ^ (n : ℤ) * q0 ^ (n : ℤ) = qProd ^ (n : ℤ) := by
      rw [qProd_def, mul_zpow, mul_zpow, mul_zpow]
    rwa [heq] at h
  have hnp : NonPole (qProd ^ (n : ℤ)) qProd := fun k hk ↦ by
    rw [← zpow_natCast, ← zpow_add₀ qProd_ne_zero]
    exact qProd_zpow_ne_one (by omega)
  rw [(isMacMahonHom_doubleExpFieldHom Z2Z2).map_macMahon hpair hnp, map_zpow₀,
    ← qProdF_eq_doubleExp, zpow_natCast]

private lemma doubleExp_macMahon_mon {e1 e2 e3 e4 : ℤ} (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4)) :
    doubleExpFieldHom Z2Z2 (macMahon (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) qProd) =
      macMahon (qF colorA ^ e1 * qF colorB ^ e2 * qF colorC ^ e3 * qF color0 ^ e4) qProdF := by
  have hnp : NonPole (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) qProd := fun k _ ↦ by
    rw [← zpow_natCast]
    exact z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq h k
  rw [(isMacMahonHom_doubleExpFieldHom Z2Z2).map_macMahon
      (isFormalQPair_z2z2_monomial e1 e2 e3 e4) hnp]
  simp only [map_mul, map_zpow₀, doubleExp_qa, doubleExp_qb, doubleExp_qc, doubleExp_q0,
    ← qProdF_eq_doubleExp]

private lemma doubleExp_qPoch_mon (e1 e2 e3 e4 : ℤ) :
    doubleExpFieldHom Z2Z2 (qPochhammerInf (qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) qProd) =
      qPochhammerInf
        (qF colorA ^ e1 * qF colorB ^ e2 * qF colorC ^ e3 * qF color0 ^ e4) qProdF := by
  rw [(isMacMahonHom_doubleExpFieldHom Z2Z2).map_qPochhammerInf
      (isFormalQPair_z2z2_monomial e1 e2 e3 e4)]
  simp only [map_mul, map_zpow₀, doubleExp_qa, doubleExp_qb, doubleExp_qc, doubleExp_q0,
    ← qProdF_eq_doubleExp]

private lemma doubleExp_macMahon_eq {x : FormalSeriesField Z2Z2} {e1 e2 e3 e4 : ℤ}
    (h : ¬ (e1 = e2 ∧ e2 = e3 ∧ e3 = e4))
    (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) :
    doubleExpFieldHom Z2Z2 (macMahon x qProd) =
      macMahon (doubleExpFieldHom Z2Z2 x) qProdF := by
  subst hx
  simpa only [map_mul, map_zpow₀, doubleExp_qa, doubleExp_qb, doubleExp_qc, doubleExp_q0] using
    doubleExp_macMahon_mon h

private lemma doubleExp_qPoch_eq {x : FormalSeriesField Z2Z2} {e1 e2 e3 e4 : ℤ}
    (hx : x = qa ^ e1 * qb ^ e2 * qc ^ e3 * q0 ^ e4) :
    doubleExpFieldHom Z2Z2 (qPochhammerInf x qProd) =
      qPochhammerInf (doubleExpFieldHom Z2Z2 x) qProdF := by
  subst hx
  simpa only [map_mul, map_zpow₀, doubleExp_qa, doubleExp_qb, doubleExp_qc, doubleExp_q0] using
    doubleExp_qPoch_mon e1 e2 e3 e4

private lemma lemma423FactorC1_eq (m : ℤ) :
    lemma423FactorC1 m =
      macMahonAux1 1 (qProd ^ m) qProd * macMahon (qProd ^ m) qProd *
        macMahon (qProd ^ m * qa * qb) qProd := rfl

private lemma lemma423FactorC2_eq (m : ℤ) :
    lemma423FactorC2 m =
      macMahonAux2 (q0 * qc) qProd (m - 1) * macMahonAux1 (qa * qb)⁻¹ (qProd ^ m) qProd *
        macMahonAux1 (qa * qb)⁻¹ (qa * qb) qProd := rfl

private lemma lemma423FactorC3_eq (m : ℤ) :
    lemma423FactorC3 m =
      macMahonAux1 (qProd⁻¹ * (qa * qb)) (qProd ^ m) qProd *
        macMahonAux2 (qa * qb) qProd (m - 1) *
        macMahon (qProd⁻¹ * (qa * qb)) qProd * macMahon 1 qProd := rfl

private lemma lemma423FactorC4_eq (m : ℤ) :
    lemma423FactorC4 m =
      (macMahonAux1 1 (qProd ^ m) qProd * macMahonAux1 (qProd ^ m) (q0 * qc) qProd)⁻¹ := rfl

private lemma doubleExp_lemma423FactorC1 (l : ℕ) :
    doubleExpFieldHom Z2Z2 (lemma423FactorC1 (2 * l : ℤ)) =
      macMahonAux1 1 (qProdF ^ (2 * l : ℕ)) qProdF * macMahon (qProdF ^ (2 * l : ℕ)) qProdF *
        macMahon (qProdF ^ (2 * l : ℕ) * qF colorA * qF colorB) qProdF := by
  simp only [lemma423FactorC1_eq, macMahonAux1_def, one_mul, map_mul, map_div₀]
  have h1 : doubleExpFieldHom Z2Z2 (macMahon 1 qProd) = macMahon 1 qProdF := by
    simpa using doubleExp_macMahon_qProd_pow 0
  have h2 : doubleExpFieldHom Z2Z2 (macMahon (qProd ^ (2 * l : ℤ)) qProd) =
      macMahon (qProdF ^ (2 * l : ℕ)) qProdF := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using doubleExp_macMahon_qProd_pow (2 * l)
  have h3eq : qProd ^ (2 * l : ℤ) * qa * qb =
      qa ^ (2 * (l : ℤ) + 1) * qb ^ (2 * (l : ℤ) + 1) *
        qc ^ (2 * (l : ℤ)) * q0 ^ (2 * (l : ℤ)) := by
    rw [qProd_def, mul_zpow, mul_zpow, mul_zpow, zpow_add₀ qa_ne_zero, zpow_add₀ qb_ne_zero]
    simp only [zpow_one]; ring
  have h3 := doubleExp_macMahon_eq (e1 := 2 * (l : ℤ) + 1) (e2 := 2 * (l : ℤ) + 1)
    (e3 := 2 * (l : ℤ)) (e4 := 2 * (l : ℤ)) (by omega) h3eq
  simp only [map_mul, map_zpow₀, doubleExp_qa, doubleExp_qb, ← qProdF_eq_doubleExp,
    show qProdF ^ (2 * l : ℤ) = qProdF ^ (2 * l : ℕ) by norm_cast] at h3
  rw [h1, h2, h3]

private lemma doubleExp_lemma423FactorC2 (l : ℕ) (hl : 1 ≤ l) :
    doubleExpFieldHom Z2Z2 (lemma423FactorC2 (2 * l : ℤ)) =
      macMahonAux2 (qF color0 * qF colorC) qProdF ((2 * l - 1 : ℕ) : ℤ) *
        macMahonAux1 (qF colorA * qF colorB)⁻¹ (qProdF ^ (2 * l : ℕ)) qProdF *
        macMahonAux1 (qF colorA * qF colorB)⁻¹ (qF colorA * qF colorB) qProdF := by
  simp only [lemma423FactorC2_eq, macMahonAux2_def, macMahonAux1_def,
    inv_mul_cancel₀ (mul_ne_zero qa_ne_zero qb_ne_zero),
    inv_mul_cancel₀ (mul_ne_zero (qF_ne_zero colorA) (qF_ne_zero colorB)),
    map_mul, map_div₀, map_zpow₀]
  have h1 : doubleExpFieldHom Z2Z2 (macMahon 1 qProd) = macMahon 1 qProdF := by
    simpa using doubleExp_macMahon_qProd_pow 0
  have hq0c : q0 * qc = qa ^ (0 : ℤ) * qb ^ (0 : ℤ) * qc ^ (1 : ℤ) * q0 ^ (1 : ℤ) := by
    simp [mul_comm]
  have hq0c_sh : q0 * qc * qProd ^ ((2 * (l : ℤ)) - 1) =
      qa ^ (2 * (l : ℤ) - 1) * qb ^ (2 * (l : ℤ) - 1) *
        qc ^ (2 * (l : ℤ)) * q0 ^ (2 * (l : ℤ)) := by
    rw [qProd_def, mul_zpow, mul_zpow, mul_zpow,
      show (2 * (l : ℤ)) = (2 * (l : ℤ) - 1) + 1 by ring,
      zpow_add₀ qc_ne_zero, zpow_add₀ q0_ne_zero]
    simp only [zpow_one]; ring
  have hqab_inv : (qa * qb)⁻¹ = qa ^ (-1 : ℤ) * qb ^ (-1 : ℤ) * qc ^ (0 : ℤ) * q0 ^ (0 : ℤ) := by
    simp [mul_inv_rev, mul_comm]
  have hqab_sh : (qa * qb)⁻¹ * qProd ^ (2 * (l : ℤ)) =
      qa ^ (2 * (l : ℤ) - 1) * qb ^ (2 * (l : ℤ) - 1) *
        qc ^ (2 * (l : ℤ)) * q0 ^ (2 * (l : ℤ)) := by
    rw [qProd_def, mul_zpow, mul_zpow, mul_zpow, mul_inv_rev,
      show (2 * (l : ℤ) - 1) = (-1 : ℤ) + 2 * (l : ℤ) by ring,
      zpow_add₀ qa_ne_zero, zpow_add₀ qb_ne_zero]
    simp only [zpow_neg_one]; ring
  have hm1 := doubleExp_macMahon_eq (by omega) hq0c
  have hm2 := doubleExp_macMahon_eq (by omega) hq0c_sh
  have hm3 := doubleExp_macMahon_eq (by omega) hqab_inv
  have hm4 := doubleExp_macMahon_eq (by omega) hqab_sh
  have hp1 := doubleExp_qPoch_eq hq0c
  simp only [map_mul, map_inv₀, map_zpow₀, doubleExp_q0, doubleExp_qa, doubleExp_qb, doubleExp_qc,
    ← qProdF_eq_doubleExp] at hm1 hm2 hm3 hm4 hp1
  rw [h1, hm1, hm2, hm3, hm4, hp1,
    show ((2 * l - 1 : ℕ) : ℤ) = 2 * (l : ℤ) - 1 by omega,
    show qProdF ^ (2 * (l : ℤ)) = qProdF ^ (2 * l : ℕ) by norm_cast]

private lemma doubleExp_lemma423FactorC3 (l : ℕ) :
    doubleExpFieldHom Z2Z2 (lemma423FactorC3 (2 * l + 1 : ℤ)) =
      macMahonAux1 (qProdF⁻¹ * (qF colorA * qF colorB)) (qProdF ^ (2 * l + 1 : ℕ)) qProdF *
        macMahonAux2 (qF colorA * qF colorB) qProdF (2 * l : ℤ) *
        macMahon (qProdF⁻¹ * (qF colorA * qF colorB)) qProdF * macMahon 1 qProdF := by
  simp only [lemma423FactorC3_eq, macMahonAux1_def, macMahonAux2_def, map_mul, map_div₀, map_zpow₀]
  have h1 : doubleExpFieldHom Z2Z2 (macMahon 1 qProd) = macMahon 1 qProdF := by
    simpa using doubleExp_macMahon_qProd_pow 0
  have hinv_ab : qProd⁻¹ * (qa * qb) =
      qa ^ (0 : ℤ) * qb ^ (0 : ℤ) * qc ^ (-1 : ℤ) * q0 ^ (-1 : ℤ) := by
    rw [qProd_def]; field_simp [q0_ne_zero, qa_ne_zero, qb_ne_zero, qc_ne_zero]
  have hinv_ab_sh : qProd⁻¹ * (qa * qb) * qProd ^ (2 * (l : ℤ) + 1) =
      qa ^ (2 * (l : ℤ) + 1) * qb ^ (2 * (l : ℤ) + 1) *
        qc ^ (2 * (l : ℤ)) * q0 ^ (2 * (l : ℤ)) := by
    rw [show qProd⁻¹ * (qa * qb) * qProd ^ (2 * (l : ℤ) + 1) =
          qa * qb * (qProd ^ (-1 : ℤ) * qProd ^ (2 * (l : ℤ) + 1)) by rw [zpow_neg_one]; ring,
      ← zpow_add₀ qProd_ne_zero, show (-1 : ℤ) + (2 * (l : ℤ) + 1) = 2 * (l : ℤ) by ring,
      qProd_def, mul_zpow, mul_zpow, mul_zpow, zpow_add₀ qa_ne_zero, zpow_add₀ qb_ne_zero]
    simp only [zpow_one]; ring
  have hab : qa * qb = qa ^ (1 : ℤ) * qb ^ (1 : ℤ) * qc ^ (0 : ℤ) * q0 ^ (0 : ℤ) := by simp
  have hab_sh : qa * qb * qProd ^ ((2 * (l : ℤ) + 1) - 1) =
      qa ^ (2 * (l : ℤ) + 1) * qb ^ (2 * (l : ℤ) + 1) *
        qc ^ (2 * (l : ℤ)) * q0 ^ (2 * (l : ℤ)) := by
    rw [show (2 * (l : ℤ) + 1) - 1 = 2 * (l : ℤ) by ring, qProd_def, mul_zpow, mul_zpow,
      mul_zpow, zpow_add₀ qa_ne_zero, zpow_add₀ qb_ne_zero]
    simp only [zpow_one]; ring
  have hm1 := doubleExp_macMahon_eq (by omega) hinv_ab
  have hm2 := doubleExp_macMahon_eq (by omega) hinv_ab_sh
  have hm3 := doubleExp_macMahon_eq (by omega) hab
  have hm4 := doubleExp_macMahon_eq (by omega) hab_sh
  have hp1 := doubleExp_qPoch_eq hab
  simp only [map_mul, map_inv₀, map_zpow₀, doubleExp_qa, doubleExp_qb,
    ← qProdF_eq_doubleExp] at hm1 hm2 hm3 hm4 hp1
  rw [h1, hm1, hm2, hm3, hm4, hp1,
    show (2 * (l : ℤ) + 1) - 1 = 2 * (l : ℤ) by ring,
    show qProdF ^ (2 * (l : ℤ) + 1) = qProdF ^ (2 * l + 1 : ℕ) by norm_cast]

private lemma doubleExp_lemma423FactorC4 (l : ℕ) :
    doubleExpFieldHom Z2Z2 (lemma423FactorC4 (2 * l + 1 : ℤ)) =
      (macMahonAux1 1 (qProdF ^ (2 * l + 1 : ℕ)) qProdF *
        macMahonAux1 (qProdF ^ (2 * l + 1 : ℕ)) (qF color0 * qF colorC) qProdF)⁻¹ := by
  simp only [lemma423FactorC4_eq, macMahonAux1_def, one_mul, map_inv₀, map_mul, map_div₀]
  have h1 : doubleExpFieldHom Z2Z2 (macMahon 1 qProd) = macMahon 1 qProdF := by
    simpa using doubleExp_macMahon_qProd_pow 0
  have h2 : doubleExpFieldHom Z2Z2 (macMahon (qProd ^ (2 * (l : ℤ) + 1)) qProd) =
      macMahon (qProdF ^ (2 * l + 1 : ℕ)) qProdF := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      doubleExp_macMahon_qProd_pow (2 * l + 1)
  have h3eq : qProd ^ (2 * (l : ℤ) + 1) * (q0 * qc) =
      qa ^ (2 * (l : ℤ) + 1) * qb ^ (2 * (l : ℤ) + 1) *
        qc ^ (2 * (l : ℤ) + 2) * q0 ^ (2 * (l : ℤ) + 2) := by
    have hqc : qc ^ (2 * (l : ℤ) + 2) = qc ^ (2 * (l : ℤ) + 1) * qc := by
      rw [show (2 * (l : ℤ) + 2) = (2 * (l : ℤ) + 1) + 1 by ring, zpow_add₀ qc_ne_zero, zpow_one]
    have hq0 : q0 ^ (2 * (l : ℤ) + 2) = q0 ^ (2 * (l : ℤ) + 1) * q0 := by
      rw [show (2 * (l : ℤ) + 2) = (2 * (l : ℤ) + 1) + 1 by ring, zpow_add₀ q0_ne_zero, zpow_one]
    rw [qProd_def, mul_zpow, mul_zpow, mul_zpow, hqc, hq0]; ring
  have h3 := doubleExp_macMahon_eq (by omega) h3eq
  simp only [map_mul, map_zpow₀, doubleExp_q0, doubleExp_qc, ← qProdF_eq_doubleExp,
    show qProdF ^ (2 * (l : ℤ) + 1) = qProdF ^ (2 * l + 1 : ℕ) by norm_cast] at h3
  rw [h1, h2, h3]

end SeriesBridges

/-! ### 2. Half-variable staircase commutation ratios (even and odd) -/

section HalfVariableRatios

private lemma perm_0CAB : ({color0, colorC, colorA, colorB} : Finset Z2Z2) = Finset.univ := by
  decide
private lemma perm_0CBA : ({color0, colorC, colorB, colorA} : Finset Z2Z2) = Finset.univ := by
  decide
private lemma perm_AB0C : ({colorA, colorB, color0, colorC} : Finset Z2Z2) = Finset.univ := by
  decide
private lemma perm_ABC0 : ({colorA, colorB, colorC, color0} : Finset Z2Z2) = Finset.univ := by
  decide
private lemma perm_BA0C : ({colorB, colorA, color0, colorC} : Finset Z2Z2) = Finset.univ := by
  decide

private lemma checkerLeft2_smul (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) (c : PSHalf)
    (Φ : CompPartFock PSHalf) (hΦ : IsWeightGradedKet Φ) :
    (checkerStep qHalf z₁ z₂ p₁ 1 ∘ checkerStep qHalf z₃ z₄ p₂ 1) (c • Φ) =
      c • (checkerStep qHalf z₁ z₂ p₁ 1 ∘ checkerStep qHalf z₃ z₄ p₂ 1) Φ := by
  simp only [Function.comp_apply, checkerStep_qHalf_smul z₃ z₄ p₂ 1 c hΦ,
    checkerStep_qHalf_smul z₁ z₂ p₁ 1 c (isWeightGradedKet_checkerStep_qHalf _ _ _ _ _)]

private lemma isWeightGradedKet_infRightTailKet_checker2 (z₁ z₂ z₃ z₄ : Z2Z2) (p₁ p₂ : Bool) :
    IsWeightGradedKet (infRightTailKet (fun _ ↦
      checkerStep qHalf z₁ z₂ p₁ (-1) ∘ checkerStep qHalf z₃ z₄ p₂ (-1))) :=
  isWeightGradedKet_infRightTailKet (fun _ ↦ isRaisingBlock_checker2 ..)

private lemma checkerStaircaseEvenExpect_eq_midChain (altPrime : Bool) (l : ℕ) :
    checkerStaircaseEvenExpect qHalf altPrime l =
      infLeftTailBra
        (fun _ ↦ checkerStep qHalf color0 colorC altPrime 1 ∘
          checkerStep qHalf colorA colorB false 1)
        (midChain qHalf color0 colorC colorB colorA altPrime false l 0
          (infRightTailKet (fun _ ↦ checkerStep qHalf color0 colorC altPrime (-1) ∘
            checkerStep qHalf colorB colorA false (-1)))) := by
  have hblk : midBlock4 qHalf color0 colorC colorB colorA altPrime false =
      checkerStep qHalf color0 colorC altPrime (-1) ∘ checkerStep qHalf colorB colorA false 1 ∘
        checkerStep qHalf colorC color0 altPrime (-1) ∘
          checkerStep qHalf colorA colorB false 1 := by
    funext Ψ; simp only [midBlock4_def, midStep2_def, Function.comp_apply]
  rw [midChain_def]; simp only [↓reduceIte, hblk]

private lemma checkerStaircaseOddExpect_eq_midChain (altPrime : Bool) (l : ℕ) :
    checkerStaircaseOddExpect qHalf altPrime l =
      infLeftTailBra
        (fun _ ↦ checkerStep qHalf colorA colorB false 1 ∘
          checkerStep qHalf color0 colorC altPrime 1)
        (midChain qHalf colorA colorB colorC color0 false altPrime l 1
          (infRightTailKet (fun _ ↦ checkerStep qHalf colorB colorA false (-1) ∘
            checkerStep qHalf color0 colorC altPrime (-1)))) := by
  have hblk : midBlock4 qHalf colorA colorB colorC color0 false altPrime =
      checkerStep qHalf colorA colorB false (-1) ∘ checkerStep qHalf colorC color0 altPrime 1 ∘
        checkerStep qHalf colorB colorA false (-1) ∘
          checkerStep qHalf color0 colorC altPrime 1 := by
    funext Ψ; simp only [midBlock4_def, midStep2_def, Function.comp_apply]
  have hstep : ∀ Ψ, midStep2 qHalf colorA colorB colorC color0 false altPrime Ψ =
      checkerStep qHalf colorA colorB false (-1)
        (checkerStep qHalf colorC color0 altPrime 1 Ψ) := fun _ ↦ by
    simp only [midStep2_def, Function.comp_apply]
  rw [midChain_def]; simp only [one_ne_zero, ↓reduceIte, hblk, hstep]

/-- Even-staircase commutation ratio for $m = 0$ ($l = 0$): no middle chain, so $E_+$ and $E_-$
interact directly with the two infinite tails and produce $\widetilde{\mathbf{M}}(q_a q_b, q)$. -/
private lemma checkerStaircaseEvenExpect_eq_zero :
    algebraMap PSHalf FSHalf (checkerStaircaseEvenExpect qHalf false 0) =
      doubleExpFieldHom Z2Z2 (macMahonTilde (qa * qb) qProd *
          macMahonTildeSub0 (qa * qb) qProd 0) *
        algebraMap PSHalf FSHalf (checkerStaircaseEvenExpect qHalf true 0) := by
  set R_f := checkerStep qHalf color0 colorC false (-1) ∘
    checkerStep qHalf colorB colorA false (-1)
  set R_t := checkerStep qHalf color0 colorC true (-1) ∘
    checkerStep qHalf colorB colorA false (-1)
  have hwgRf : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_f)) :=
    isWeightGradedKet_infRightTailKet_checker2 color0 colorC colorB colorA false false
  have hwgRt : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_t)) :=
    isWeightGradedKet_infRightTailKet_checker2 color0 colorC colorB colorA true false
  have h1 := (lemma4_17_antidiag_E_move_1 perm_0CAB).1 (infRightTailKet (fun _ ↦ R_f)) hwgRf
  obtain ⟨h2eq, h2map⟩ := lemma4_19_antidiag_E_move_3 perm_0CBA (sHalf colorA * sHalf colorB)
  have h3 := (lemma4_17_antidiag_E_move_1 perm_0CBA).2.2.1
  obtain ⟨h4eq, h4map⟩ := lemma4_22_antidiag_E_move_6_part1 perm_0CAB
    (x := sHalf color0 * sHalf colorC) (by simp) hwgRt
  have hps : checkerStaircaseEvenExpect qHalf false 0 =
      ((macMahonDenom0 ((sHalf colorA * sHalf colorB) ^ 2 * (qHalf color0 * qHalf colorC))
          qProdHalf)⁻¹ *
        (macMahonDenom0 ((sHalf colorA * sHalf colorB) ^ 2 * qProdHalf) qProdHalf)⁻¹) *
      ((macMahonDenom0 ((sHalf color0 * sHalf colorC) ^ 2) qProdHalf)⁻¹ *
        macMahonDenom0 ((sHalf color0 * sHalf colorC) ^ 2 * (qHalf colorA * qHalf colorB))
          qProdHalf) *
      checkerStaircaseEvenExpect qHalf true 0 := by
    rw [checkerStaircaseEvenExpect_eq_midChain, checkerStaircaseEvenExpect_eq_midChain]
    simp only [midChain_def, Function.iterate_zero_apply, ↓reduceIte]
    rw [h1, h2eq, infLeftTailBra_smul (fun _ ↦ isLoweringBlock_checker2 ..) _ hwgRf
      (fun _ Φ hΦ ↦ checkerLeft2_smul color0 colorC colorA colorB true false _ Φ hΦ),
      h3, h4eq]; ring
  rw [hps, map_mul, map_mul, h2map, h4map]
  refine congrArg (· * _) ?_
  have hsAB : (algebraMap PSHalf FSHalf (sHalf colorA * sHalf colorB)) ^ 2 =
      qF colorA * qF colorB := by
    simp only [map_mul, ← sF_def, mul_pow, ← qF_eq_sF_sq]
  have hs0C : (algebraMap PSHalf FSHalf (sHalf color0 * sHalf colorC)) ^ 2 =
      qF color0 * qF colorC := by
    simp only [map_mul, ← sF_def, mul_pow, ← qF_eq_sF_sq]
  have hinv_ab : qF color0 * qF colorC * qProdF⁻¹ = (qF colorA * qF colorB)⁻¹ := by
    rw [qF_pair_eq_qProdF_mul_inv perm_0CBA, mul_comm (qF colorB)]
    field_simp [qProdF_ne_zero, qF_ne_zero colorA, qF_ne_zero colorB]
  have hprod1 : qF colorA * qF colorB * (qF colorB * qF colorA)⁻¹ = 1 := by
    rw [mul_comm (qF colorB)]; exact mul_inv_cancel₀ (mul_ne_zero (qF_ne_zero _) (qF_ne_zero _))
  have hm1_ne : macMahon 1 qProdF ≠ 0 := by
    have h0 : macMahon (1 : FormalSeriesField Z2Z2) qProd ≠ 0 := by
      have hpair : IsFormalQPair (1 : FormalSeriesField Z2Z2) qProd := by
        simpa using isFormalQPair_z2z2_monomial 0 0 0 0
      exact macMahon_ne_zero hpair (fun k hk ↦ by
        rw [one_mul, ← zpow_natCast]; exact qProd_zpow_ne_one (by omega))
    have hm1 : doubleExpFieldHom Z2Z2 (macMahon 1 qProd) = macMahon 1 qProdF := by
      simpa using doubleExp_macMahon_qProd_pow 0
    rw [← hm1]; exact map_ne_zero_of_mem_nonZeroDivisors _ (doubleExpFieldHom_injective Z2Z2)
      (mem_nonZeroDivisors_of_ne_zero h0)
  have hsub0 : macMahonTildeSub0 (qa * qb) qProd 0 = 1 := by
    rw [macMahonTildeSub0_def, zpow_zero, zpow_zero, mul_one, mul_one]
    have hne : macMahon (qa * qb) qProd ≠ 0 := macMahon_ne_zero
      (by simpa using isFormalQPair_z2z2_monomial 1 1 0 0)
      (fun k _ ↦ by
        rw [← zpow_natCast]
        simpa using z2z2_monomial_mul_qProd_zpow_ne_one_of_not_all_eq
          (e1 := 1) (e2 := 1) (e3 := 0) (e4 := 0) (by omega) k)
    exact div_self hne
  have htilde : doubleExpFieldHom Z2Z2 (macMahonTilde (qa * qb) qProd *
      macMahonTildeSub0 (qa * qb) qProd 0) =
      macMahon (qF colorA * qF colorB) qProdF * macMahon (qF colorA * qF colorB)⁻¹ qProdF := by
    rw [hsub0, mul_one, macMahonTilde_def, map_mul]
    have hpos := doubleExp_macMahon_eq (e1 := 1) (e2 := 1) (e3 := 0) (e4 := 0) (by omega)
      (show qa * qb = qa ^ (1 : ℤ) * qb ^ (1 : ℤ) * qc ^ (0 : ℤ) * q0 ^ (0 : ℤ) by simp)
    have hneg := doubleExp_macMahon_eq (e1 := -1) (e2 := -1) (e3 := 0) (e4 := 0) (by omega)
      (show (qa * qb)⁻¹ = qa ^ (-1 : ℤ) * qb ^ (-1 : ℤ) * qc ^ (0 : ℤ) * q0 ^ (0 : ℤ) by
        simp [mul_inv_rev, mul_comm])
    simp only [map_mul, map_inv₀, doubleExp_qa, doubleExp_qb] at hpos hneg
    rw [hpos, hneg]
  rw [hsAB, hs0C, hprod1, hinv_ab, macMahonAux1_def,
    inv_mul_cancel₀ (mul_ne_zero (qF_ne_zero colorA) (qF_ne_zero colorB)), htilde]
  field_simp [hm1_ne]

/-- Even-staircase commutation ratio for $m = 2 l$ with $l \ge 1$ via Lemmas 4.17–4.22 and
`lemma423FactorC1_mul_C2`. -/
private lemma checkerStaircaseEvenExpect_eq_of_pos (l : ℕ) (hl : 1 ≤ l) :
    algebraMap PSHalf FSHalf (checkerStaircaseEvenExpect qHalf false l) =
      doubleExpFieldHom Z2Z2 (macMahonTilde (qa * qb) qProd *
          macMahonTildeSub0 (qa * qb) qProd (2 * l : ℤ)) *
        algebraMap PSHalf FSHalf (checkerStaircaseEvenExpect qHalf true l) := by
  set R_f := checkerStep qHalf color0 colorC false (-1) ∘
    checkerStep qHalf colorB colorA false (-1)
  set R_t := checkerStep qHalf color0 colorC true (-1) ∘
    checkerStep qHalf colorB colorA false (-1)
  have hwgRf : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_f)) :=
    isWeightGradedKet_infRightTailKet_checker2 color0 colorC colorB colorA false false
  have hwgRt : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_t)) :=
    isWeightGradedKet_infRightTailKet_checker2 color0 colorC colorB colorA true false
  have hwgMid_ff : IsWeightGradedKet
      (midChain qHalf color0 colorC colorB colorA false false l 0
        (infRightTailKet (fun _ ↦ R_f))) :=
    isWeightGradedKet_midChain _ _ _ _ _ _ _ _ hwgRf
  have hwgMid_tf : IsWeightGradedKet
      (midChain qHalf color0 colorC colorB colorA true false l 0
        (infRightTailKet (fun _ ↦ R_t))) :=
    isWeightGradedKet_midChain _ _ _ _ _ _ _ _ hwgRt
  have h1 := (lemma4_17_antidiag_E_move_1 perm_0CAB).1 _ hwgMid_ff
  obtain ⟨h2eq, h2map⟩ := lemma4_18_antidiag_E_move_2_part1 perm_0CBA l 0 (Or.inl rfl)
    (sHalf colorA * sHalf colorB) hwgRf
  obtain ⟨h3eq, h3map⟩ := lemma4_19_antidiag_E_move_3 perm_0CBA
    ((sHalf colorA * sHalf colorB) * sqrtQProd ^ (2 * l + 0))
  obtain ⟨h4eq, h4map⟩ := lemma4_20_antidiag_E_move_4 perm_0CBA hl hwgRf
  have h5 := (lemma4_17_antidiag_E_move_1 perm_0CBA).2.2.1
  obtain ⟨h6eq, h6map⟩ := lemma4_21_antidiag_E_move_5_part1 perm_0CBA l
    (x := sHalf color0 * sHalf colorC) (by simp) hwgRt
  obtain ⟨h7eq, h7map⟩ := lemma4_22_antidiag_E_move_6_part1 perm_0CAB
    (x := sHalf color0 * sHalf colorC) (by simp) hwgMid_tf
  have hLsmul : ∀ (c : PSHalf) (Φ : CompPartFock PSHalf), IsWeightGradedKet Φ →
      infLeftTailBra (fun _ ↦ checkerStep qHalf color0 colorC true 1 ∘
          checkerStep qHalf colorA colorB false 1) (c • Φ) =
        c * infLeftTailBra (fun _ ↦ checkerStep qHalf color0 colorC true 1 ∘
          checkerStep qHalf colorA colorB false 1) Φ := fun c Φ hΦ ↦
    infLeftTailBra_smul (fun _ ↦ isLoweringBlock_checker2 ..) c hΦ
      (fun _ Ψ hΨ ↦ checkerLeft2_smul color0 colorC colorA colorB true false c Ψ hΨ)
  have hps : ∃ c₁₁ c₁₂ c₂₁ c₂₂ c₂₃ : PSHalf,
      checkerStaircaseEvenExpect qHalf false l =
        ((c₁₁ * c₁₂) * (c₂₁ * c₂₂ * c₂₃)) * checkerStaircaseEvenExpect qHalf true l ∧
      algebraMap PSHalf FSHalf c₁₁ =
        macMahonAux1 ((algebraMap PSHalf FSHalf (sHalf colorA * sHalf colorB)) ^ 2 *
          (qF colorB * qF colorA)⁻¹) (qProdF ^ (2 * l + 0)) qProdF ∧
      algebraMap PSHalf FSHalf c₁₂ =
        macMahon ((algebraMap PSHalf FSHalf
            ((sHalf colorA * sHalf colorB) * sqrtQProd ^ (2 * l + 0))) ^ 2 *
          (qF colorB * qF colorA)⁻¹) qProdF *
        macMahon ((algebraMap PSHalf FSHalf
            ((sHalf colorA * sHalf colorB) * sqrtQProd ^ (2 * l + 0))) ^ 2) qProdF ∧
      algebraMap PSHalf FSHalf c₂₁ =
        macMahonAux2 (qF color0 * qF colorC) qProdF (2 * l - 1 : ℕ) ∧
      algebraMap PSHalf FSHalf c₂₂ =
        macMahonAux1 ((algebraMap PSHalf FSHalf (sHalf color0 * sHalf colorC)) ^ 2 * qProdF⁻¹)
          (qProdF ^ (2 * l)) qProdF ∧
      algebraMap PSHalf FSHalf c₂₃ =
        macMahonAux1 ((algebraMap PSHalf FSHalf (sHalf color0 * sHalf colorC)) ^ 2 * qProdF⁻¹)
          (qF colorA * qF colorB) qProdF := by
    refine ⟨_, _, _, _, _, ?_, h2map, h3map, h4map, h6map, h7map⟩
    rw [checkerStaircaseEvenExpect_eq_midChain, checkerStaircaseEvenExpect_eq_midChain]
    rw [h1, h2eq, h3eq, midChain_smul color0 colorC colorB colorA false false l 0 _ hwgRf,
      smul_smul, hLsmul _ _ hwgMid_ff]
    rw [h4eq, h5, h6eq, opEMinusTailPartial_smul,
      ← infOpEMinus_split constantCoeff_sqrtQProd _ (2 * l), smul_smul,
      hLsmul _ _ (isWeightGradedKet_infOpEMinus (by simp) constantCoeff_sqrtQProd hwgMid_tf),
      h7eq]
    ring
  rcases hps with ⟨c₁₁, c₁₂, c₂₁, c₂₂, c₂₃, hps, hm11, hm12, hm21, hm22, hm23⟩
  rw [hps, map_mul, map_mul, map_mul, map_mul, map_mul, hm11, hm12, hm21, hm22, hm23]
  refine congrArg (· * _) ?_
  rw [← lemma423FactorC1_mul_C2 l, map_mul (doubleExpFieldHom Z2Z2),
    doubleExp_lemma423FactorC1 l, doubleExp_lemma423FactorC2 l hl]
  have hsAB : (algebraMap PSHalf FSHalf (sHalf colorA * sHalf colorB)) ^ 2 =
      qF colorA * qF colorB := by
    simp only [map_mul, ← sF_def, mul_pow, ← qF_eq_sF_sq]
  have hsABs : (algebraMap PSHalf FSHalf
      ((sHalf colorA * sHalf colorB) * sqrtQProd ^ (2 * l + 0))) ^ 2 =
      qProdF ^ (2 * l : ℕ) * qF colorA * qF colorB := by
    simp only [Nat.add_zero, map_mul, map_pow, ← sF_def, ← sqrtQF_def, mul_pow,
      ← qF_eq_sF_sq, pow_right_comm, sqrtQF_sq]; ring
  have hs0C : (algebraMap PSHalf FSHalf (sHalf color0 * sHalf colorC)) ^ 2 =
      qF color0 * qF colorC := by
    simp only [map_mul, ← sF_def, mul_pow, ← qF_eq_sF_sq]
  have h1 : qF colorA * qF colorB * (qF colorB * qF colorA)⁻¹ = 1 := by
    rw [mul_comm (qF colorB)]; exact mul_inv_cancel₀ (mul_ne_zero (qF_ne_zero _) (qF_ne_zero _))
  have h2 : qProdF ^ (2 * l : ℕ) * qF colorA * qF colorB * (qF colorB * qF colorA)⁻¹ =
      qProdF ^ (2 * l : ℕ) := by
    rw [mul_assoc (qProdF ^ (2 * l : ℕ)), mul_assoc (qProdF ^ (2 * l : ℕ)), h1, mul_one]
  have h3 : qF color0 * qF colorC * qProdF⁻¹ = (qF colorA * qF colorB)⁻¹ := by
    rw [qF_pair_eq_qProdF_mul_inv perm_0CBA, mul_comm (qF colorB)]
    field_simp [qProdF_ne_zero, qF_ne_zero colorA, qF_ne_zero colorB]
  rw [hsAB, hsABs, hs0C, h1, h2, h3, Nat.add_zero]
  ring

private lemma checkerStaircaseEvenExpect_eq (l : ℕ) :
    algebraMap PSHalf FSHalf (checkerStaircaseEvenExpect qHalf false l) =
      doubleExpFieldHom Z2Z2 (macMahonTilde (qa * qb) qProd *
          macMahonTildeSub0 (qa * qb) qProd (2 * l : ℤ)) *
        algebraMap PSHalf FSHalf (checkerStaircaseEvenExpect qHalf true l) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simpa using checkerStaircaseEvenExpect_eq_zero
  · exact checkerStaircaseEvenExpect_eq_of_pos l hl

/-- Odd-staircase commutation ratio for all $m = 2 l + 1$ ($l \in \mathbb{N}$) via Lemmas
4.17–4.22 and `lemma423FactorC3_mul_C4`. -/
private lemma checkerStaircaseOddExpect_eq (l : ℕ) :
    algebraMap PSHalf FSHalf (checkerStaircaseOddExpect qHalf false l) =
      doubleExpFieldHom Z2Z2 (macMahonTilde (qa * qb) qProd *
          macMahonTildeSub1 (qa * qb) qProd (2 * l + 2 : ℤ)) *
        algebraMap PSHalf FSHalf (checkerStaircaseOddExpect qHalf true l) := by
  set R_f := checkerStep qHalf colorB colorA false (-1) ∘
    checkerStep qHalf color0 colorC false (-1)
  set R_t := checkerStep qHalf colorB colorA false (-1) ∘
    checkerStep qHalf color0 colorC true (-1)
  have hwgRf : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_f)) :=
    isWeightGradedKet_infRightTailKet_checker2 colorB colorA color0 colorC false false
  have hwgRt : IsWeightGradedKet (infRightTailKet (fun _ ↦ R_t)) :=
    isWeightGradedKet_infRightTailKet_checker2 colorB colorA color0 colorC false true
  have hwgMid_ff : IsWeightGradedKet
      (midChain qHalf colorA colorB colorC color0 false false l 1
        (infRightTailKet (fun _ ↦ R_f))) :=
    isWeightGradedKet_midChain _ _ _ _ _ _ _ _ hwgRf
  have hwgMid_ft : IsWeightGradedKet
      (midChain qHalf colorA colorB colorC color0 false true l 1
        (infRightTailKet (fun _ ↦ R_t))) :=
    isWeightGradedKet_midChain _ _ _ _ _ _ _ _ hwgRt
  have h1 := (lemma4_17_antidiag_E_move_1 perm_AB0C).2.1 _ hwgMid_ff
  obtain ⟨h2eq, h2map⟩ := lemma4_18_antidiag_E_move_2_part1 perm_ABC0 l 1 (Or.inr rfl) 1 hwgRf
  obtain ⟨h3eq, h3map⟩ := lemma4_18_antidiag_E_move_2_part2 perm_ABC0 l
    (isWeightGradedKet_infOpEPlus constantCoeff_sqrtQProd hwgRf)
  obtain ⟨h4eq, h4map⟩ := lemma4_19_antidiag_E_move_3 perm_BA0C 1
  have h5 := (lemma4_17_antidiag_E_move_1 perm_BA0C).2.2.2
  obtain ⟨h6eq, h6map⟩ := lemma4_21_antidiag_E_move_5_part2 perm_ABC0 l
    (x := sqrtQProd) constantCoeff_sqrtQProd hwgRt
  obtain ⟨h7eq, h7map⟩ := lemma4_22_antidiag_E_move_6_part2 perm_AB0C
    (x := sqrtQProd * sqrtQProd ^ (2 * l + 1)) (by simp) hwgMid_ft
  have hLsmul : ∀ (c : PSHalf) (Φ : CompPartFock PSHalf), IsWeightGradedKet Φ →
      infLeftTailBra (fun _ ↦ checkerStep qHalf colorA colorB false 1 ∘
          checkerStep qHalf color0 colorC true 1) (c • Φ) =
        c * infLeftTailBra (fun _ ↦ checkerStep qHalf colorA colorB false 1 ∘
          checkerStep qHalf color0 colorC true 1) Φ := fun c Φ hΦ ↦
    infLeftTailBra_smul (fun _ ↦ isLoweringBlock_checker2 ..) c hΦ
      (fun _ Ψ hΨ ↦ checkerLeft2_smul colorA colorB color0 colorC false true c Ψ hΨ)
  have hps : ∃ c₃₁ c₃₂ c₃₃ c₄₁ c₄₂ : PSHalf,
      checkerStaircaseOddExpect qHalf false l =
        ((c₃₁ * c₃₂ * c₃₃) * (c₄₁ * c₄₂)) * checkerStaircaseOddExpect qHalf true l ∧
      algebraMap PSHalf FSHalf c₃₁ =
        macMahonAux1 ((algebraMap PSHalf FSHalf 1) ^ 2 * (qF colorC * qF color0)⁻¹)
          (qProdF ^ (2 * l + 1)) qProdF ∧
      algebraMap PSHalf FSHalf c₃₂ = macMahonAux2 (qF colorA * qF colorB) qProdF (2 * l : ℤ) ∧
      algebraMap PSHalf FSHalf c₃₃ =
        macMahon ((algebraMap PSHalf FSHalf 1) ^ 2 * (qF color0 * qF colorC)⁻¹) qProdF *
          macMahon ((algebraMap PSHalf FSHalf 1) ^ 2) qProdF ∧
      algebraMap PSHalf FSHalf c₄₁ =
        (macMahonAux1 ((algebraMap PSHalf FSHalf sqrtQProd) ^ 2 * qProdF⁻¹)
          (qProdF ^ (2 * l + 1)) qProdF)⁻¹ ∧
      algebraMap PSHalf FSHalf c₄₂ =
        (macMahonAux1 ((algebraMap PSHalf FSHalf (sqrtQProd * sqrtQProd ^ (2 * l + 1))) ^ 2 *
          qProdF⁻¹) (qF color0 * qF colorC) qProdF)⁻¹ := by
    refine ⟨_, _, _, _, _, ?_, h2map, h3map, h4map, h6map, h7map⟩
    rw [checkerStaircaseOddExpect_eq_midChain, checkerStaircaseOddExpect_eq_midChain]
    rw [h1, h2eq, h3eq, ← infOpEPlus_split constantCoeff_sqrtQProd hwgRf (2 * l + 1), h4eq,
      midChain_smul colorA colorB colorC color0 false true l 1 _ hwgRf, smul_smul, smul_smul,
      hLsmul _ _ (isWeightGradedKet_midChain _ _ _ _ _ _ _ _ hwgRf)]
    rw [h5, h6eq,
      hLsmul _ _ (isWeightGradedKet_infOpEMinus (by simp) constantCoeff_sqrtQProd hwgMid_ft),
      h7eq]
    ring
  rcases hps with ⟨c₃₁, c₃₂, c₃₃, c₄₁, c₄₂, hps, hm31, hm32, hm33, hm41, hm42⟩
  rw [hps, map_mul, map_mul, map_mul, map_mul, map_mul, hm31, hm32, hm33, hm41, hm42]
  refine congrArg (· * _) ?_
  rw [← lemma423FactorC3_mul_C4 l, map_mul (doubleExpFieldHom Z2Z2),
    doubleExp_lemma423FactorC3 l, doubleExp_lemma423FactorC4 l]
  have hinv_0c : (qF color0 * qF colorC)⁻¹ = qProdF⁻¹ * (qF colorA * qF colorB) := by
    rw [qF_pair_eq_qProdF_mul_inv perm_0CAB]
    field_simp [qProdF_ne_zero, qF_ne_zero colorA, qF_ne_zero colorB]
  have hinv_c0 : (qF colorC * qF color0)⁻¹ = qProdF⁻¹ * (qF colorA * qF colorB) := by
    rw [mul_comm (qF colorC), hinv_0c]
  have hsq : (algebraMap PSHalf FSHalf sqrtQProd) ^ 2 * qProdF⁻¹ = 1 := by
    rw [← sqrtQF_def, sqrtQF_sq, mul_inv_cancel₀ qProdF_ne_zero]
  have hsq_pow : (algebraMap PSHalf FSHalf (sqrtQProd * sqrtQProd ^ (2 * l + 1))) ^ 2 * qProdF⁻¹ =
      qProdF ^ (2 * l + 1 : ℕ) := by
    simp only [map_mul, map_pow, ← sqrtQF_def, mul_pow, pow_right_comm, sqrtQF_sq]
    rw [mul_comm qProdF, mul_assoc, mul_inv_cancel₀ qProdF_ne_zero, mul_one]
  simp only [map_one, one_pow, one_mul, hinv_c0, hinv_0c, hsq, hsq_pow, mul_inv_rev]
  ring

end HalfVariableRatios

/-! ### 3. Lemma 4.23 (`\label{Z2Z2-RPC+}`, lines 2437–2499) -/

section Lemma423

/-- **Lemma 4.23, case $m \equiv 0 \pmod 4$**: relation between the $1$-leg
DT $\mathbb{Z}_2 \times \mathbb{Z}_2$-vertex and $q_a \leftrightarrow q_b$ swapped
$Z_{\mathfrak{RP}_+(\nu)}$ on staircases $\nu = (m, m-1, \dots, 1)$, including $m = 0$. -/
theorem lemma4_23_mod4_0 {m : ℕ} (hm : m % 4 = 0) :
    dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) =
      macMahonTilde (qa * qb) qProd *
        macMahonTildeSub m (qa * qb) qProd (2 * ((m + 1) / 2 : ℕ) : ℤ) *
        renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2)
          (rpcGenFunPlus (YoungDiagram.staircase m)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 2 * r := ⟨m / 2, by omega⟩
  apply doubleExpFieldHom_injective Z2Z2
  rw [lemma4_13_dtZ2Z2_even (by omega), lemma4_14_rpcPlus_mod4_0 hm,
    show 2 * r / 2 = r by omega,
    rename_checkerEvenExpect_invol (swapABEquiv : Z2Z2 ≃ Z2Z2) swapABEquiv_apply_apply
      (MvPowerSeries.X ∘ swapABEquiv) (fun _ ↦ rfl) true r,
    map_mul, doubleExp_checkerEvenExpect false r, doubleExp_checkerEvenExpect true r,
    show (2 * r + 1) / 2 = r by omega, macMahonTildeSub_two_mul]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using checkerStaircaseEvenExpect_eq r

/-- **Lemma 4.23, case $m \equiv 1 \pmod 4$**: relation between the $1$-leg
DT $\mathbb{Z}_2 \times \mathbb{Z}_2$-vertex and $q_0 \leftrightarrow q_c$ swapped
$Z_{\mathfrak{RP}_+(\nu)}$ on staircases $\nu = (m, m-1, \dots, 1)$. -/
theorem lemma4_23_mod4_1 {m : ℕ} (hm : m % 4 = 1) :
    dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) =
      macMahonTilde (qa * qb) qProd *
        macMahonTildeSub m (qa * qb) qProd (2 * ((m + 1) / 2 : ℕ) : ℤ) *
        renameFormalSeriesFieldEquiv swap0CEquiv
          (rpcGenFunPlus (YoungDiagram.staircase m)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 2 * r + 1 := ⟨(m - 1) / 2, by omega⟩
  apply doubleExpFieldHom_injective Z2Z2
  rw [lemma4_13_dtZ2Z2_odd (by omega), lemma4_14_rpcPlus_mod4_1 hm,
    show (2 * r + 1 - 1) / 2 = r by omega,
    rename_checkerOddExpect_invol swap0CEquiv swap0CEquiv_apply_apply
      (MvPowerSeries.X ∘ swap0CEquiv) (fun _ ↦ rfl) true r,
    map_mul, doubleExp_checkerOddExpect false r, doubleExp_checkerOddExpect true r,
    show (2 * r + 1 + 1) / 2 = r + 1 by omega, macMahonTildeSub_two_mul_add_one]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_add, mul_one] using
    checkerStaircaseOddExpect_eq r

/-- **Lemma 4.23, case $m \equiv 2 \pmod 4$**: relation between the $1$-leg
DT $\mathbb{Z}_2 \times \mathbb{Z}_2$-vertex and $q_0 \leftrightarrow q_c$ swapped
$Z_{\mathfrak{RP}_+(\nu)}$ on staircases $\nu = (m, m-1, \dots, 1)$. -/
theorem lemma4_23_mod4_2 {m : ℕ} (hm : m % 4 = 2) :
    dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) =
      macMahonTilde (qa * qb) qProd *
        macMahonTildeSub m (qa * qb) qProd (2 * ((m + 1) / 2 : ℕ) : ℤ) *
        renameFormalSeriesFieldEquiv swap0CEquiv
          (rpcGenFunPlus (YoungDiagram.staircase m)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 2 * r := ⟨m / 2, by omega⟩
  apply doubleExpFieldHom_injective Z2Z2
  rw [lemma4_13_dtZ2Z2_even (by omega), lemma4_14_rpcPlus_mod4_2 hm,
    show 2 * r / 2 = r by omega,
    rename_checkerEvenExpect_invol swap0CEquiv swap0CEquiv_apply_apply
      (MvPowerSeries.X ∘ swap0CEquiv) (fun _ ↦ rfl) true r,
    map_mul, doubleExp_checkerEvenExpect false r, doubleExp_checkerEvenExpect true r,
    show (2 * r + 1) / 2 = r by omega, macMahonTildeSub_two_mul]
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using checkerStaircaseEvenExpect_eq r

/-- **Lemma 4.23, case $m \equiv 3 \pmod 4$**: relation between the $1$-leg
DT $\mathbb{Z}_2 \times \mathbb{Z}_2$-vertex and $q_a \leftrightarrow q_b$ swapped
$Z_{\mathfrak{RP}_+(\nu)}$ on staircases $\nu = (m, m-1, \dots, 1)$. -/
theorem lemma4_23_mod4_3 {m : ℕ} (hm : m % 4 = 3) :
    dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) =
      macMahonTilde (qa * qb) qProd *
        macMahonTildeSub m (qa * qb) qProd (2 * ((m + 1) / 2 : ℕ) : ℤ) *
        renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2)
          (rpcGenFunPlus (YoungDiagram.staircase m)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, m = 2 * r + 1 := ⟨(m - 1) / 2, by omega⟩
  apply doubleExpFieldHom_injective Z2Z2
  rw [lemma4_13_dtZ2Z2_odd (by omega), lemma4_14_rpcPlus_mod4_3 hm,
    show (2 * r + 1 - 1) / 2 = r by omega,
    rename_checkerOddExpect_invol (swapABEquiv : Z2Z2 ≃ Z2Z2) swapABEquiv_apply_apply
      (MvPowerSeries.X ∘ swapABEquiv) (fun _ ↦ rfl) true r,
    map_mul, doubleExp_checkerOddExpect false r, doubleExp_checkerOddExpect true r,
    show (2 * r + 1 + 1) / 2 = r + 1 by omega, macMahonTildeSub_two_mul_add_one]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, mul_add, mul_one] using
    checkerStaircaseOddExpect_eq r

/-- **Lemma 4.23 (`\label{Z2Z2-RPC+}`, lines 2437–2499)**: for every staircase partition
$\nu = (m, m - 1, \dots, 1)$ ($m \in \mathbb{N}$, including $m = 0$),
- if $m \equiv 0 \text{ or } 3 \pmod 4$,
  $V_{\emptyset\emptyset\nu}^{\mathbb{Z}_2 \times \mathbb{Z}_2} =
  \widetilde{\mathbf{M}}(q_a q_b, q) \cdot
  \widetilde{\mathbf{M}}_{2\{m/2\}}(q_a q_b, q; 2\lfloor(m+1)/2\rfloor) \cdot
  (Z_{\mathfrak{RP}_+(\nu)}|_{q_a \leftrightarrow q_b})$;
- if $m \equiv 1 \text{ or } 2 \pmod 4$,
  $V_{\emptyset\emptyset\nu}^{\mathbb{Z}_2 \times \mathbb{Z}_2} =
  \widetilde{\mathbf{M}}(q_a q_b, q) \cdot
  \widetilde{\mathbf{M}}_{2\{m/2\}}(q_a q_b, q; 2\lfloor(m+1)/2\rfloor) \cdot
  (Z_{\mathfrak{RP}_+(\nu)}|_{q_0 \leftrightarrow q_c})$. -/
theorem lemma4_23_dtZ2Z2_eq_rpcPlus (m : ℕ) :
    ((m % 4 = 0 ∨ m % 4 = 3) →
      dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) =
        macMahonTilde (qa * qb) qProd *
          macMahonTildeSub m (qa * qb) qProd (2 * ((m + 1) / 2 : ℕ) : ℤ) *
          renameFormalSeriesFieldEquiv (swapABEquiv : Z2Z2 ≃ Z2Z2)
            (rpcGenFunPlus (YoungDiagram.staircase m))) ∧
    ((m % 4 = 1 ∨ m % 4 = 2) →
      dtZ2Z2Vertex ⊥ ⊥ (YoungDiagram.staircase m) =
        macMahonTilde (qa * qb) qProd *
          macMahonTildeSub m (qa * qb) qProd (2 * ((m + 1) / 2 : ℕ) : ℤ) *
          renameFormalSeriesFieldEquiv swap0CEquiv
            (rpcGenFunPlus (YoungDiagram.staircase m))) :=
  ⟨fun h ↦ h.elim lemma4_23_mod4_0 lemma4_23_mod4_3,
   fun h ↦ h.elim lemma4_23_mod4_1 lemma4_23_mod4_2⟩

end Lemma423

end Papers.arxiv_2512_24196
