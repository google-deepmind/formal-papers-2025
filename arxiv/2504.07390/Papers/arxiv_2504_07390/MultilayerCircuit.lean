module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yada, Ryotaro Suzuki, Yosuke
   Mitsuhashi, Nobuyuki Yoshioka, "Non-Haar random circuits form unitary designs as fast as Haar
   random circuits", arXiv:2504.07390, https://arxiv.org/abs/2504.07390, DOI:
   https://doi.org/10.1103/q172-8cmt. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07390.SingleLayerCircuit
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.NoncommRing

/-!
# Multilayer-Connected Random Circuits (Proposition 2, Appendix B, and Theorem 2)

This file formalizes the multilayer-connected random circuit results of Yada, Suzuki, Mitsuhashi,
and Yoshioka (`arXiv:2504.07390`, `main.tex` lines 231–268 and
Appendix B `app:1D_bw`, lines 384–482):

* `twoLayer_spectralGap_ge`: general two-layer quadratic spectral-gap comparison following the
  exact orthogonal three-part decomposition and Loewner derivation of Appendix B (Eqs. 14–20,
  `eq:R_odd_layer_ineq`–`eq:prop_bw_prf4`, `main.tex` L415–482).
* `brickworkOddLayer`, `brickworkEvenLayer`, `brickworkEnsemble`, `brickworkHaarEnsemble`, and
  **Proposition 2** (`brickwork_spectralGap_ge`, `prop:brickwork_gap`, Eq. 13 `eq:prop_bw_LB` /
  Eq. 6 `eq:spectral_gap_1Dbw`, L238–241 and L407–413):
  `\Delta_{\nu_{\mathrm{bw}}}^{(t)} \ge`
  `(\Delta_{\mathrm{loc},\nu_{\mathrm{bw}}}^{(t)})^2`
  `\cdot \Delta_{\nu_{\mathrm{bw}}^{\mathrm{H}}}^{(t)}`.
* `architectureBlockEnsemble`, `architectureHaarBlockEnsemble`, and
  `multilayer_spectralGap_ge_haar`: direct unconditional `l`-layer spectral-gap comparison
  `\Delta_{\nu_A}^{(t)} \ge (\Delta_{\mathrm{loc},\nu_A}^{(t)})^l \Delta_{\nu_A^{\mathrm{H}}}^{(t)}`
  proved by convex contraction peeling of each parallel layer.
* `multilayer_spectralGap_ge` (Eq. 7, `eq:spectral_gap_multi`, L246–249), `multilayerHaarDepth`
  (Eq. 8, `eq:depth_multi_layer_connected_Haar`, L252–255), and **Theorem 2**
  (`multilayer_connected_depth`, `thm:multilayer_connected_depth`, L260–266).
* `timeVaryingArchitectureAvgGap`, `timeVarying_multilayer_connected_depth`, and
  `timeVarying_brickwork_depth`: time-varying-block generalizations of Theorem 2 via Jensen's
  inequality and the averaged local spectral gap across blocks.
-/

public section

open Matrix MeasureTheory
open scoped MeasureTheory

namespace Papers.arxiv_2504_07390

section TwoLayerAppendixB

/-- Helper: `M_{\mathrm{layer}} M_{\mathrm{layer}}^\dagger \le 1` for any pairwise-disjoint
probabilistic parallel layer. -/
private lemma momentOp_layerMeasure_mul_conjTranspose_le_one {S : Type*} [Fintype S] [DecidableEq S]
    {d k : ℕ} (layer : List (PlacedEnsemble S d k)) (hpw : PairwiseDisjointLayer layer)
    (hprob : IsProbLayer layer) (t : ℕ) :
    open scoped MatrixOrder in
    momentOp (layerMeasure layer) t * (momentOp (layerMeasure layer) t)ᴴ ≤ 1 := by
  open scoped MatrixOrder in
  have h := momentOp_layerMeasure_mul_conjTranspose_le layer hpw hprob t
    (g_val := 1) zero_le_one le_rfl (fun gate hgate ↦ by
      have : IsProbabilityMeasure gate.dist := (isProbLayer_iff _).mp hprob gate hgate
      have := spectralGap_nonneg gate.dist t
      linarith)
  simpa using h

/-- Abstract matrix core of Appendix B (`eq:prop_bw_prf1`–`eq:prop_bw_prf4`, `main.tex` L441–482).
Separating the operator-theoretic calculation from concrete layer measures avoids repeated term
unfolding during elaboration. -/
private lemma twoLayer_matrix_gap_bound {n : Type*} [Fintype n] [DecidableEq n]
    {M_o M_e P_o P_e P_all : Matrix n n ℂ} {Δloc : ℝ}
    (hΔloc0 : 0 ≤ Δloc) (hΔloc1 : Δloc ≤ 1)
    (hPo_proj : IsStarProjection P_o) (hPe_proj : IsStarProjection P_e)
    (hPall_proj : IsStarProjection P_all)
    (hPo_Pall : P_o * P_all = P_all) (hPall_Po : P_all * P_o = P_all)
    (hPe_Pall : P_e * P_all = P_all) (hPall_Pe : P_all * P_e = P_all)
    (hMo_Pall : M_o * P_all = P_all) (hPall_Mo : P_all * M_o = P_all)
    (hMe_Pall : M_e * P_all = P_all) (hPall_Me : P_all * M_e = P_all)
    (hPe_Me : P_e * M_e = P_e)
    (hMe_le : open scoped MatrixOrder in M_e * M_eᴴ ≤ 1)
    (hMo_le : open scoped MatrixOrder in
      M_o * M_oᴴ ≤ P_o + (((1 - Δloc) ^ 2 : ℝ) : ℂ) • (1 - P_o))
    (hRe_le : open scoped MatrixOrder in
      (M_e - P_e)ᴴ * (M_e - P_e) ≤ (((1 - Δloc) ^ 2 : ℝ) : ℂ) • (1 - P_e))
    (hbwH_le1 : opNormMat (P_e * P_o - P_all) ≤ 1) :
    Δloc ^ 2 * (1 - opNormMat (P_e * P_o - P_all)) ≤
      1 - opNormMat (M_e * M_o - P_all) := by
  open scoped MatrixOrder ComplexOrder in
  set g := 1 - Δloc
  set α := 1 - g ^ 2
  have hg0 : 0 ≤ g := by dsimp only [g]; linarith
  have hg1 : g ≤ 1 := by dsimp only [g]; linarith
  have hα0 : 0 ≤ α := by dsimp only [α]; nlinarith
  have hα1 : α ≤ 1 := by dsimp only [α]; nlinarith [sq_nonneg g]
  have h1mα : 1 - α = g ^ 2 := by dsimp only [α]; ring
  set Q_o := P_o - P_all
  set Q_e := P_e - P_all
  set R_e := M_e - P_e
  have hPo_sa : P_oᴴ = P_o := hPo_proj.isSelfAdjoint.star_eq
  have hPe_sa : P_eᴴ = P_e := hPe_proj.isSelfAdjoint.star_eq
  have hPall_sa : P_allᴴ = P_all := hPall_proj.isSelfAdjoint.star_eq
  have hPo_sq : P_o * P_o = P_o := hPo_proj.isIdempotentElem.eq
  have hPe_sq : P_e * P_e = P_e := hPe_proj.isIdempotentElem.eq
  have hPall_sq : P_all * P_all = P_all := hPall_proj.isIdempotentElem.eq
  have hQo_sa : Q_oᴴ = Q_o := by simp [Q_o, Matrix.conjTranspose_sub, hPo_sa, hPall_sa]
  have hQe_sa : Q_eᴴ = Q_e := by simp [Q_e, Matrix.conjTranspose_sub, hPe_sa, hPall_sa]
  have hQo_sq : Q_o * Q_o = Q_o := by
    dsimp only [Q_o]
    rw [sub_mul, mul_sub, mul_sub, hPo_sq, hPo_Pall, hPall_Po, hPall_sq]
    abel
  have hQe_sq : Q_e * Q_e = Q_e := by
    dsimp only [Q_e]
    rw [sub_mul, mul_sub, mul_sub, hPe_sq, hPe_Pall, hPall_Pe, hPall_sq]
    abel
  have hQo_Pall : Q_o * P_all = 0 := by
    dsimp only [Q_o]; rw [sub_mul, hPo_Pall, hPall_sq, sub_self]
  have hPall_Qo : P_all * Q_o = 0 := by
    dsimp only [Q_o]; rw [mul_sub, hPall_Po, hPall_sq, sub_self]
  have hQe_Pall : Q_e * P_all = 0 := by
    dsimp only [Q_e]; rw [sub_mul, hPe_Pall, hPall_sq, sub_self]
  have hRe_Pall : R_e * P_all = 0 := by
    dsimp only [R_e]; rw [sub_mul, hMe_Pall, hPe_Pall, sub_self]
  have hQe_Re : Q_e * R_e = 0 := by
    dsimp only [Q_e, R_e]
    rw [sub_mul, mul_sub, mul_sub, hPe_Me, hPe_sq, hPall_Me, hPall_Pe, sub_self, sub_self, sub_zero]
  have hReh_Qe : R_eᴴ * Q_e = 0 := by
    have h := congrArg Matrix.conjTranspose hQe_Re
    simpa [Matrix.conjTranspose_mul, hQe_sa] using h
  have hMo_le' : M_o * M_oᴴ ≤ ((1 - α : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (α : ℂ) • P_o := by
    have hrhs : P_o + ((g ^ 2 : ℝ) : ℂ) • (1 - P_o) =
        ((1 - α : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (α : ℂ) • P_o := by
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, h1mα]
      dsimp only [α]
      push_cast
      ring
    rwa [hrhs] at hMo_le
  have hMePo_id : M_e * P_o * M_eᴴ - P_all = ((Q_e + R_e) * Q_o) * ((Q_e + R_e) * Q_o)ᴴ := by
    have hMePo : M_e * P_o = P_all + (Q_e + R_e) * Q_o := by
      have hMe_dec : M_e = P_all + (Q_e + R_e) := by dsimp only [Q_e, R_e]; abel
      have hPo_dec : P_o = P_all + Q_o := by dsimp only [Q_o]; abel
      rw [hMe_dec, hPo_dec, add_mul, mul_add, mul_add, hPall_sq, hPall_Qo, add_zero]
      have hQR_Pall : (Q_e + R_e) * P_all = 0 := by rw [add_mul, hQe_Pall, hRe_Pall, add_zero]
      rw [hQR_Pall, zero_add]
    have hMePo_sq : M_e * P_o * M_eᴴ = (M_e * P_o) * (M_e * P_o)ᴴ := by
      calc
        M_e * P_o * M_eᴴ = M_e * (P_o * P_oᴴ) * M_eᴴ := by rw [hPo_sa, hPo_sq]
        _ = (M_e * P_o) * (M_e * P_o)ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hMePo_sq, hMePo, Matrix.conjTranspose_add, hPall_sa, add_mul, mul_add, mul_add, hPall_sq]
    have h1 : P_all * ((Q_e + R_e) * Q_o)ᴴ = 0 := by
      rw [Matrix.conjTranspose_mul, hQo_sa, ← Matrix.mul_assoc, hPall_Qo, zero_mul]
    have h2 : (Q_e + R_e) * Q_o * P_all = 0 := by
      rw [Matrix.mul_assoc, hQo_Pall, mul_zero]
    rw [h1, h2, add_zero, zero_add]
    abel
  have hRes_sq : (M_e * M_o - P_all) * (M_e * M_o - P_all)ᴴ =
      M_e * (M_o * M_oᴴ) * M_eᴴ - P_all := by
    have hMeMo_Pall : M_e * M_o * P_all = P_all := by rw [Matrix.mul_assoc, hMo_Pall, hMe_Pall]
    have hPall_MeMo : P_all * (M_e * M_o) = P_all := by rw [← Matrix.mul_assoc, hPall_Me, hPall_Mo]
    have hPall_MeMoh : P_all * (M_e * M_o)ᴴ = P_all := by
      have := congrArg Matrix.conjTranspose hMeMo_Pall
      simpa [Matrix.conjTranspose_mul, hPall_sa] using this
    rw [Matrix.conjTranspose_sub, hPall_sa, sub_mul, mul_sub, mul_sub, hMeMo_Pall, hPall_MeMoh,
      hPall_sq, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    abel
  set X := (Q_e + R_e) * Q_o
  have hprf1 :
      (M_e * M_o - P_all) * (M_e * M_o - P_all)ᴴ ≤
        ((1 - α : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (α : ℂ) • (X * Xᴴ) := by
    rw [hRes_sq]
    have hconj := conjugate_le_of_le M_e hMo_le'
    have hlin : M_e * (((1 - α : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (α : ℂ) • P_o) * M_eᴴ =
        ((1 - α : ℝ) : ℂ) • (M_e * M_eᴴ) + (α : ℂ) • (M_e * P_o * M_eᴴ) := by
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, mul_smul_comm, smul_mul_assoc]
    rw [hlin] at hconj
    have hterm1 : ((1 - α : ℝ) : ℂ) • (M_e * M_eᴴ) ≤ ((1 - α : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
      rw [Matrix.le_iff] at hMe_le ⊢
      rw [← smul_sub]
      exact hMe_le.smul (by exact_mod_cast sub_nonneg.mpr hα1)
    have hPall_nonneg : (0 : Matrix n n ℂ) ≤ P_all := by
      have : P_allᴴ * P_all = P_all := by rw [hPall_sa, hPall_sq]
      rw [← this]
      exact (Matrix.posSemidef_conjTranspose_mul_self P_all).nonneg
    have hPall_le : (α : ℂ) • P_all ≤ P_all := by
      rw [Matrix.le_iff]
      have : P_all - (α : ℂ) • P_all = ((1 - α : ℝ) : ℂ) • P_all := by
        ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; push_cast; ring
      rw [this]
      exact hPall_nonneg.posSemidef.smul (by exact_mod_cast sub_nonneg.mpr hα1)
    have hcomb := add_le_add hterm1 (le_refl ((α : ℂ) • (M_e * P_o * M_eᴴ)))
    have hstep2 :
        M_e * (M_o * M_oᴴ) * M_eᴴ - P_all ≤
          ((1 - α : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (α : ℂ) • (M_e * P_o * M_eᴴ) -
            (α : ℂ) • P_all :=
      sub_le_sub (le_trans hconj hcomb) hPall_le
    refine le_trans hstep2 ?_
    rw [← hMePo_id, smul_sub, add_sub_assoc]
  have hXhX : Xᴴ * X = Q_o * (Q_e + R_eᴴ * R_e) * Q_o := by
    dsimp only [X]
    rw [Matrix.conjTranspose_mul, hQo_sa, Matrix.conjTranspose_add, hQe_sa]
    calc
      Q_o * (Q_e + R_eᴴ) * ((Q_e + R_e) * Q_o)
        = Q_o * ((Q_e + R_eᴴ) * (Q_e + R_e)) * Q_o := by simp [Matrix.mul_assoc]
      _ = Q_o * (Q_e * Q_e + Q_e * R_e + R_eᴴ * Q_e + R_eᴴ * R_e) * Q_o := by
          congr 2; noncomm_ring
      _ = Q_o * (Q_e + R_eᴴ * R_e) * Q_o := by rw [hQe_sq, hQe_Re, hReh_Qe, add_zero, add_zero]
  have hprf2 :
      opNormMat (M_e * M_o - P_all) ^ 2 ≤
        (1 - α) + α * opNormMat (Q_o * (Q_e + R_eᴴ * R_e) * Q_o) := by
    have hnorm := opNormMat_le_of_nonneg_of_le
      (Matrix.posSemidef_self_mul_conjTranspose _).nonneg hprf1
    rw [opNormMat_mul_conjTranspose_self] at hnorm
    have hXXh : opNormMat (X * Xᴴ) = opNormMat (Q_o * (Q_e + R_eᴴ * R_e) * Q_o) := by
      rw [← hXhX, opNormMat_mul_conjTranspose_self, opNormMat_conjTranspose_mul_self]
    calc
      opNormMat (M_e * M_o - P_all) ^ 2
        ≤ opNormMat (((1 - α : ℝ) : ℂ) • (1 : Matrix n n ℂ) + (α : ℂ) • (X * Xᴴ)) := hnorm
      _ ≤ opNormMat (((1 - α : ℝ) : ℂ) • (1 : Matrix n n ℂ)) +
            opNormMat ((α : ℂ) • (X * Xᴴ)) := opNormMat_add_le _ _
      _ = |1 - α| * opNormMat (1 : Matrix n n ℂ) + |α| * opNormMat (X * Xᴴ) := by
          rw [opNormMat_real_smul, opNormMat_real_smul]
      _ = (1 - α) * opNormMat (1 : Matrix n n ℂ) + α * opNormMat (X * Xᴴ) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0]
      _ ≤ (1 - α) * 1 + α * opNormMat (X * Xᴴ) := by
          gcongr
          exact opNormMat_one_le
      _ = (1 - α) + α * opNormMat (Q_o * (Q_e + R_eᴴ * R_e) * Q_o) := by
          rw [mul_one, hXXh]
  have hprf3 :
      opNormMat (Q_o * (Q_e + R_eᴴ * R_e) * Q_o) ≤
        (1 - α) + α * opNormMat (P_e * P_o - P_all) ^ 2 := by
    have hRe_le' : R_eᴴ * R_e ≤ ((1 - α : ℝ) : ℂ) • (1 - P_all - Q_e) := by
      have hsub : 1 - P_all - Q_e = 1 - P_e := by dsimp only [Q_e]; abel
      rwa [hsub, h1mα]
    have hmid : Q_o * (Q_e + R_eᴴ * R_e) * Q_o ≤
        ((1 - α : ℝ) : ℂ) • Q_o + (α : ℂ) • (Q_o * Q_e * Q_o) := by
      have h1 := conjugate_le_of_le Q_o (add_le_add (le_refl Q_e) hRe_le')
      rw [hQo_sa] at h1
      have heq : Q_o * (Q_e + ((1 - α : ℝ) : ℂ) • (1 - P_all - Q_e)) * Q_o =
          ((1 - α : ℝ) : ℂ) • Q_o + (α : ℂ) • (Q_o * Q_e * Q_o) := by
        have hinner : Q_e + ((1 - α : ℝ) : ℂ) • (1 - P_all - Q_e) =
            ((1 - α : ℝ) : ℂ) • (1 - P_all) + (α : ℂ) • Q_e := by
          ext p q
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          push_cast
          ring
        have hQo1 : Q_o * (1 - P_all) * Q_o = Q_o := by
          have h : Q_o * (1 - P_all) = Q_o := by rw [mul_sub, mul_one, hQo_Pall, sub_zero]
          rw [h, hQo_sq]
        rw [hinner, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          hQo1]
      rwa [heq] at h1
    have hnonneg : (0 : Matrix n n ℂ) ≤ Q_o * (Q_e + R_eᴴ * R_e) * Q_o := by
      rw [← hXhX]
      exact (Matrix.posSemidef_conjTranspose_mul_self X).nonneg
    have hnorm_mid := opNormMat_le_of_nonneg_of_le hnonneg hmid
    have hQo_norm : opNormMat Q_o ≤ 1 := opNormMat_starProjection_le_one ⟨hQo_sq, hQo_sa⟩
    have hQoQeQo : Q_o * Q_e * Q_o = (Q_o * Q_e) * (Q_o * Q_e)ᴴ := by
      calc
        Q_o * Q_e * Q_o = Q_o * (Q_e * Q_eᴴ) * Q_oᴴ := by rw [hQe_sa, hQe_sq, hQo_sa]
        _ = (Q_o * Q_e) * (Q_o * Q_e)ᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hQoQe_eq : Q_o * Q_e = (P_e * P_o - P_all)ᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hPo_sa, hPe_sa, hPall_sa]
      dsimp only [Q_o, Q_e]
      rw [sub_mul, mul_sub, mul_sub, hPo_Pall, hPall_Pe, hPall_sq]
      abel
    have hQoQe_norm : opNormMat (Q_o * Q_e * Q_o) = opNormMat (P_e * P_o - P_all) ^ 2 := by
      rw [hQoQeQo, opNormMat_mul_conjTranspose_self, hQoQe_eq, opNormMat_conjTranspose]
    calc
      opNormMat (Q_o * (Q_e + R_eᴴ * R_e) * Q_o)
        ≤ opNormMat (((1 - α : ℝ) : ℂ) • Q_o + (α : ℂ) • (Q_o * Q_e * Q_o)) := hnorm_mid
      _ ≤ opNormMat (((1 - α : ℝ) : ℂ) • Q_o) + opNormMat ((α : ℂ) • (Q_o * Q_e * Q_o)) :=
          opNormMat_add_le _ _
      _ = |1 - α| * opNormMat Q_o + |α| * opNormMat (Q_o * Q_e * Q_o) := by
          rw [opNormMat_real_smul, opNormMat_real_smul]
      _ = (1 - α) * opNormMat Q_o + α * opNormMat (P_e * P_o - P_all) ^ 2 := by
          rw [abs_of_nonneg (sub_nonneg.mpr hα1), abs_of_nonneg hα0, hQoQe_norm]
      _ ≤ (1 - α) * 1 + α * opNormMat (P_e * P_o - P_all) ^ 2 := by gcongr
      _ = (1 - α) + α * opNormMat (P_e * P_o - P_all) ^ 2 := by ring
  set h := opNormMat (P_e * P_o - P_all)
  set r := opNormMat (M_e * M_o - P_all)
  have hh0 : 0 ≤ h := opNormMat_nonneg _
  have hr0 : 0 ≤ r := opNormMat_nonneg _
  have hcomb : r ^ 2 ≤ 1 - α ^ 2 * (1 - h ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hprf3 hα0
    linarith [show (1 - α) + α * ((1 - α) + α * h ^ 2) = 1 - α ^ 2 * (1 - h ^ 2) by ring]
  have halg : 1 - α ^ 2 * (1 - h ^ 2) ≤ (1 - (1 - g) ^ 2 * (1 - h)) ^ 2 := by
    have hpos_factor : 0 ≤ (1 - g) ^ 2 * (1 - h) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hbwH_le1)
    have hdiff_factor : 2 - (1 - g) ^ 2 * (1 - h) ≤ (1 + g) ^ 2 * (1 + h) := by
      have : (1 + g) ^ 2 * (1 + h) - (2 - (1 - g) ^ 2 * (1 - h)) = 2 * g ^ 2 + 4 * g * h := by
        ring
      nlinarith [sq_nonneg g, mul_nonneg hg0 hh0]
    have hmul := mul_le_mul_of_nonneg_left hdiff_factor hpos_factor
    have hα_eq : α ^ 2 * (1 - h ^ 2) = (1 - g) ^ 2 * (1 - h) * ((1 + g) ^ 2 * (1 + h)) := by
      dsimp only [α]; ring
    have hsq_eq : (1 - (1 - g) ^ 2 * (1 - h)) ^ 2 =
        1 - (1 - g) ^ 2 * (1 - h) * (2 - (1 - g) ^ 2 * (1 - h)) := by ring
    linarith
  have hfinal_sq : r ^ 2 ≤ (1 - Δloc ^ 2 * (1 - h)) ^ 2 := by
    have hg_eq : 1 - g = Δloc := by dsimp only [g]; ring
    rw [hg_eq] at halg
    exact le_trans hcomb halg
  have h1m_nonneg : 0 ≤ 1 - Δloc ^ 2 * (1 - h) := by
    have : Δloc ^ 2 ≤ 1 := by nlinarith
    have : 0 ≤ 1 - h := sub_nonneg.mpr hbwH_le1
    have : 1 - h ≤ 1 := by linarith
    nlinarith
  nlinarith

/-- General two-layer spectral-gap lower bound following the exact Appendix B derivation
(Eqs. `eq:prop_bw_prf1`–`eq:prop_bw_prf4`, `main.tex` L441–482): for any two pairwise-disjoint
probabilistic parallel layers `layerO` (applied first) and `layerE` (applied second),
`\Delta_{\nu_E * \nu_O}^{(t)} \ge`
`(\min(\Delta_{\mathrm{loc},O}^{(t)}, \Delta_{\mathrm{loc},E}^{(t)}))^2`
`\cdot \Delta_{\nu_E^{\mathrm{H}} * \nu_O^{\mathrm{H}}}^{(t)}`. -/
theorem twoLayer_spectralGap_ge {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layerO layerE : List (PlacedEnsemble S d k))
    (hpwO : PairwiseDisjointLayer layerO) (hpwE : PairwiseDisjointLayer layerE)
    (hprobO : IsProbLayer layerO) (hprobE : IsProbLayer layerE) (t : ℕ) :
    (min (layerMinLocalGap layerO t) (layerMinLocalGap layerE t)) ^ 2 *
        spectralGap (layerHaarMeasure layerE ∗ₘ layerHaarMeasure layerO) t ≤
      spectralGap (layerMeasure layerE ∗ₘ layerMeasure layerO) t := by
  have hprob_mO : IsProbabilityMeasure (layerMeasure layerO) :=
    isProbabilityMeasure_layerMeasure hprobO
  have hprob_mE : IsProbabilityMeasure (layerMeasure layerE) :=
    isProbabilityMeasure_layerMeasure hprobE
  have hprob_hO : IsProbabilityMeasure (layerHaarMeasure layerO) :=
    isProbabilityMeasure_layerHaarMeasure layerO
  have hprob_hE : IsProbabilityMeasure (layerHaarMeasure layerE) :=
    isProbabilityMeasure_layerHaarMeasure layerE
  set Δloc := min (layerMinLocalGap layerO t) (layerMinLocalGap layerE t)
  have hΔloc0 : 0 ≤ Δloc := le_min (layerMinLocalGap_nonneg hprobO t)
    (layerMinLocalGap_nonneg hprobE t)
  have hΔloc1 : Δloc ≤ 1 := min_le_of_left_le (layerMinLocalGap_le_one layerO t)
  have hg0 : 0 ≤ 1 - Δloc := sub_nonneg.mpr hΔloc1
  have hg1 : 1 - Δloc ≤ 1 := sub_le_self 1 hΔloc0
  have hcore := twoLayer_matrix_gap_bound hΔloc0 hΔloc1
    (momentOp_layerHaarMeasure_isStarProjection layerO hpwO t)
    (momentOp_layerHaarMeasure_isStarProjection layerE hpwE t)
    (haarMomentOp_isStarProjection t)
    (momentOp_mul_haarMomentOp (layerHaarMeasure layerO) t)
    (haarMomentOp_mul_momentOp (layerHaarMeasure layerO) t)
    (momentOp_mul_haarMomentOp (layerHaarMeasure layerE) t)
    (haarMomentOp_mul_momentOp (layerHaarMeasure layerE) t)
    (momentOp_mul_haarMomentOp (layerMeasure layerO) t)
    (haarMomentOp_mul_momentOp (layerMeasure layerO) t)
    (momentOp_mul_haarMomentOp (layerMeasure layerE) t)
    (haarMomentOp_mul_momentOp (layerMeasure layerE) t)
    (momentOp_layerHaar_mul_layer layerE hpwE hprobE t)
    (momentOp_layerMeasure_mul_conjTranspose_le_one layerE hpwE hprobE t)
    (momentOp_layerMeasure_mul_conjTranspose_le layerO hpwO hprobO t hg0 hg1
      (fun gate hgate ↦ by
        have hmin : Δloc ≤ spectralGap gate.dist t :=
          le_trans (min_le_left (layerMinLocalGap layerO t) (layerMinLocalGap layerE t))
            (layerMinLocalGap_le_of_mem hgate t)
        linarith))
    (layerResidual_conjTranspose_mul_le layerE hpwE hprobE t hg0 hg1
      (fun gate hgate ↦ by
        have hmin : Δloc ≤ spectralGap gate.dist t :=
          le_trans (min_le_right (layerMinLocalGap layerO t) (layerMinLocalGap layerE t))
            (layerMinLocalGap_le_of_mem hgate t)
        linarith))
    (by
      rw [← momentOp_mconv, ← residualOp_eq]
      exact opNormMat_residualOp_le_one _ t)
  rw [spectralGap_eq, spectralGap_eq, residualOp_eq, residualOp_eq, momentOp_mconv, momentOp_mconv]
  exact hcore

end TwoLayerAppendixB

section Brickwork1D

/-- Odd-layer two-site embedding `(2j, 2j+1)` inside `Fin (2 * k)` for `j : Fin k`. -/
def oddPairEmb {k : ℕ} (j : Fin k) : Fin 2 ↪ Fin (2 * k) where
  toFun a := if a.1 = 0 then ⟨2 * j.1, by omega⟩ else ⟨2 * j.1 + 1, by omega⟩
  inj' a b h := by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]

lemma oddPairEmb_zero {k : ℕ} (j : Fin k) :
    (oddPairEmb j 0 : Fin (2 * k)) = ⟨2 * j.1, by omega⟩ := by
  rfl

lemma oddPairEmb_one {k : ℕ} (j : Fin k) :
    (oddPairEmb j 1 : Fin (2 * k)) = ⟨2 * j.1 + 1, by omega⟩ := by
  rfl

/-- Even-layer two-site embedding `(2j+1, 2j+2)` inside `Fin (2 * k)` for `j : Fin (k - 1)`. -/
def evenPairEmb {k : ℕ} (j : Fin (k - 1)) : Fin 2 ↪ Fin (2 * k) where
  toFun a := if a.1 = 0 then ⟨2 * j.1 + 1, by omega⟩ else ⟨2 * j.1 + 2, by omega⟩
  inj' a b h := by
    fin_cases a <;> fin_cases b <;> simp_all [Fin.ext_iff]

lemma evenPairEmb_zero {k : ℕ} (j : Fin (k - 1)) :
    (evenPairEmb j 0 : Fin (2 * k)) = ⟨2 * j.1 + 1, by omega⟩ := by
  rfl

lemma evenPairEmb_one {k : ℕ} (j : Fin (k - 1)) :
    (evenPairEmb j 1 : Fin (2 * k)) = ⟨2 * j.1 + 2, by omega⟩ := by
  rfl

/-- Odd parallel layer of a 1D brickwork circuit on `2 * k` qudits: pairs `(2j, 2j+1)` for
`j = 0, …, k - 1` (Appendix B `app:1D_bw`, `main.tex` L392). -/
def brickworkOddLayer {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    List (PlacedEnsemble (Fin (2 * k)) d 2) :=
  (List.finRange k).map fun j ↦ ⟨oddPairEmb j, ν_loc ⟨2 * j.1, by omega⟩⟩

/-- Even parallel layer of a 1D brickwork circuit on `2 * k` qudits: pairs `(2j+1, 2j+2)` for
`j = 0, …, k - 2` (Appendix B `app:1D_bw`, `main.tex` L393). -/
def brickworkEvenLayer {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    List (PlacedEnsemble (Fin (2 * k)) d 2) :=
  (List.finRange (k - 1)).map fun j ↦ ⟨evenPairEmb j, ν_loc ⟨2 * j.1 + 1, by omega⟩⟩

lemma brickworkOddLayer_pairwiseDisjoint {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    PairwiseDisjointLayer (brickworkOddLayer ν_loc) := by
  rw [brickworkOddLayer, pairwiseDisjointLayer_iff, List.pairwise_map]
  refine (List.nodup_finRange k).imp ?_
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨a, ha⟩ ⟨b, hb⟩
  have hEq : (oddPairEmb j₁ a).1 = (oddPairEmb j₂ b).1 := congrArg Fin.val (ha.trans hb.symm)
  fin_cases a <;> fin_cases b
  · change 2 * j₁.1 = 2 * j₂.1 at hEq; exact hne (Fin.ext (by omega))
  · change 2 * j₁.1 = 2 * j₂.1 + 1 at hEq; exact hne (Fin.ext (by omega))
  · change 2 * j₁.1 + 1 = 2 * j₂.1 at hEq; exact hne (Fin.ext (by omega))
  · change 2 * j₁.1 + 1 = 2 * j₂.1 + 1 at hEq; exact hne (Fin.ext (by omega))

lemma brickworkEvenLayer_pairwiseDisjoint {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    PairwiseDisjointLayer (brickworkEvenLayer ν_loc) := by
  rw [brickworkEvenLayer, pairwiseDisjointLayer_iff, List.pairwise_map]
  refine (List.nodup_finRange (k - 1)).imp ?_
  intro j₁ j₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨a, ha⟩ ⟨b, hb⟩
  have hEq : (evenPairEmb j₁ a).1 = (evenPairEmb j₂ b).1 := congrArg Fin.val (ha.trans hb.symm)
  fin_cases a <;> fin_cases b
  · change 2 * j₁.1 + 1 = 2 * j₂.1 + 1 at hEq; exact hne (Fin.ext (by omega))
  · change 2 * j₁.1 + 1 = 2 * j₂.1 + 2 at hEq; exact hne (Fin.ext (by omega))
  · change 2 * j₁.1 + 2 = 2 * j₂.1 + 1 at hEq; exact hne (Fin.ext (by omega))
  · change 2 * j₁.1 + 2 = 2 * j₂.1 + 2 at hEq; exact hne (Fin.ext (by omega))

lemma brickworkOddLayer_isProb {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (ν_loc i)) :
    IsProbLayer (brickworkOddLayer ν_loc) := by
  rw [isProbLayer_iff]
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  exact hprob _

lemma brickworkEvenLayer_isProb {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (ν_loc i)) :
    IsProbLayer (brickworkEvenLayer ν_loc) := by
  rw [isProbLayer_iff]
  intro g hg
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
  exact hprob _

/-- Two-layer block ensemble `\nu_{\mathrm{bw}} = \nu_{\mathrm{e}} * \nu_{\mathrm{o}}` of a
1D brickwork random circuit on `2 * k` qudits (`main.tex` L389). -/
noncomputable def brickworkEnsemble {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    Measure (Matrix.unitaryGroup (Fin (2 * k) → Fin d) ℂ) :=
  layerMeasure (brickworkEvenLayer ν_loc) ∗ₘ layerMeasure (brickworkOddLayer ν_loc)

lemma brickworkEnsemble_eq {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    brickworkEnsemble ν_loc =
      layerMeasure (brickworkEvenLayer ν_loc) ∗ₘ layerMeasure (brickworkOddLayer ν_loc) := by
  rfl

lemma isProbabilityMeasure_brickworkEnsemble {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (ν_loc i)) :
    IsProbabilityMeasure (brickworkEnsemble ν_loc) := by
  have : IsProbabilityMeasure (layerMeasure (brickworkOddLayer ν_loc)) :=
    isProbabilityMeasure_layerMeasure (brickworkOddLayer_isProb ν_loc hprob)
  have : IsProbabilityMeasure (layerMeasure (brickworkEvenLayer ν_loc)) :=
    isProbabilityMeasure_layerMeasure (brickworkEvenLayer_isProb ν_loc hprob)
  rw [brickworkEnsemble_eq]
  infer_instance

/-- Corresponding Haar two-layer block ensemble `\nu_{\mathrm{bw}}^{\mathrm{H}}` of a 1D
brickwork random circuit on `2 * k` qudits (`main.tex` L398). -/
noncomputable def brickworkHaarEnsemble (k d : ℕ) :
    Measure (Matrix.unitaryGroup (Fin (2 * k) → Fin d) ℂ) :=
  layerHaarMeasure (brickworkEvenLayer
      (fun _ : Fin (2 * k - 1) ↦ haarProbUnitary (Fin 2 → Fin d))) ∗ₘ
    layerHaarMeasure (brickworkOddLayer
      (fun _ : Fin (2 * k - 1) ↦ haarProbUnitary (Fin 2 → Fin d)))

lemma brickworkOddLayer_eq {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    brickworkOddLayer ν_loc =
      (List.finRange k).map fun j ↦ ⟨oddPairEmb j, ν_loc ⟨2 * j.1, by omega⟩⟩ := by
  rfl

lemma brickworkEvenLayer_eq {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    brickworkEvenLayer ν_loc =
      (List.finRange (k - 1)).map fun j ↦ ⟨evenPairEmb j, ν_loc ⟨2 * j.1 + 1, by omega⟩⟩ := by
  rfl

lemma brickworkHaarEnsemble_eq {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) :
    layerHaarMeasure (brickworkEvenLayer ν_loc) ∗ₘ layerHaarMeasure (brickworkOddLayer ν_loc) =
      brickworkHaarEnsemble k d := by
  rw [brickworkHaarEnsemble]
  congr 1
  · exact layerHaarMeasure_congr_emb (by simp [brickworkEvenLayer, List.map_map, Function.comp_def])
  · exact layerHaarMeasure_congr_emb (by simp [brickworkOddLayer, List.map_map, Function.comp_def])

/-- Minimum local spectral gap `\Delta_{\mathrm{loc},\nu_{\mathrm{bw}}}^{(t)}`
(`= \min_{1 \le i < 2k} \Delta_{i, i+1}^{(t)}`) for a 1D brickwork random circuit on `2 * k`
qudits (`main.tex` L397). -/
noncomputable def brickworkMinLocalGap {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) (t : ℕ) : ℝ :=
  min (layerMinLocalGap (brickworkOddLayer ν_loc) t)
    (layerMinLocalGap (brickworkEvenLayer ν_loc) t)

lemma brickworkMinLocalGap_eq_inf' {k d : ℕ} (hk : 1 ≤ k)
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ)) (t : ℕ) :
    brickworkMinLocalGap ν_loc t =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun i ↦ spectralGap (ν_loc i) t) := by
  have hne : (Finset.univ : Finset (Fin (2 * k - 1))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i _
    rcases Nat.even_or_odd' i.1 with ⟨j, hj | hj⟩
    · have hjlt : j < k := by omega
      have hmem : ⟨oddPairEmb ⟨j, hjlt⟩, ν_loc ⟨2 * j, by omega⟩⟩ ∈ brickworkOddLayer ν_loc :=
        List.mem_map.mpr ⟨⟨j, hjlt⟩, List.mem_finRange _, rfl⟩
      have hi : (⟨2 * j, by omega⟩ : Fin (2 * k - 1)) = i := Fin.ext hj.symm
      rw [← hi]
      exact le_trans (min_le_left _ _) (layerMinLocalGap_le_of_mem hmem t)
    · have hjlt : j < k - 1 := by omega
      have hmem : ⟨evenPairEmb ⟨j, hjlt⟩, ν_loc ⟨2 * j + 1, by omega⟩⟩ ∈
          brickworkEvenLayer ν_loc :=
        List.mem_map.mpr ⟨⟨j, hjlt⟩, List.mem_finRange _, rfl⟩
      have hi : (⟨2 * j + 1, by omega⟩ : Fin (2 * k - 1)) = i := Fin.ext hj.symm
      rw [← hi]
      exact le_trans (min_le_right _ _) (layerMinLocalGap_le_of_mem hmem t)
  · have hle_layer : ∀ {layer : List (PlacedEnsemble (Fin (2 * k)) d 2)},
        (∀ g ∈ layer, ∃ i, g.dist = ν_loc i) →
        Finset.univ.inf' hne (fun i ↦ spectralGap (ν_loc i) t) ≤ layerMinLocalGap layer t := by
      intro layer hsub
      induction layer with
      | nil =>
        rw [layerMinLocalGap_nil]
        exact le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, by omega⟩)) (spectralGap_le_one _ t)
      | cons g rest ih =>
        rw [layerMinLocalGap_cons]
        obtain ⟨i, hi⟩ := hsub g List.mem_cons_self
        refine le_min ?_ (ih fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx))
        rw [hi]
        exact Finset.inf'_le _ (Finset.mem_univ i)
    refine le_min (hle_layer ?_) (hle_layer ?_)
    · intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      exact ⟨⟨2 * j.1, by omega⟩, rfl⟩
    · intro g hg
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hg
      exact ⟨⟨2 * j.1 + 1, by omega⟩, rfl⟩

/-- **Proposition 2** (`prop:brickwork_gap`, Eq. `eq:prop_bw_LB` and Eq. `eq:spectral_gap_1Dbw`,
`main.tex` L238–241 and L407–482):
For a 1D brickwork random circuit on `2 * k` qudits,
`\Delta_{\nu_{\mathrm{bw}}}^{(t)} \ge`
`(\Delta_{\mathrm{loc},\nu_{\mathrm{bw}}}^{(t)})^2`
`\cdot \Delta_{\nu_{\mathrm{bw}}^{\mathrm{H}}}^{(t)}`. -/
theorem brickwork_spectralGap_ge {k d : ℕ}
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (ν_loc i)) (t : ℕ) :
    (brickworkMinLocalGap ν_loc t) ^ 2 * spectralGap (brickworkHaarEnsemble k d) t ≤
      spectralGap (brickworkEnsemble ν_loc) t := by
  rw [brickworkEnsemble, brickworkMinLocalGap, ← brickworkHaarEnsemble_eq ν_loc]
  exact twoLayer_spectralGap_ge (brickworkOddLayer ν_loc) (brickworkEvenLayer ν_loc)
    (brickworkOddLayer_pairwiseDisjoint ν_loc) (brickworkEvenLayer_pairwiseDisjoint ν_loc)
    (brickworkOddLayer_isProb ν_loc hprob) (brickworkEvenLayer_isProb ν_loc hprob) t

end Brickwork1D

section GenericMultilayer

/-- Convex contraction peel for a single pairwise-disjoint parallel layer: if every gate in
`layer` has spectral gap at least `\Delta \in [0, 1]`, then
`M_{\mathrm{layer}} = \Delta P_{\mathrm{layer}} + (1 - \Delta) X` for a contraction `X`
(`\|X\| \le 1`) preserving the global invariant subspace (`X P_{\mathrm{all}} = P_{\mathrm{all}}`).
-/
lemma layerMeasure_convex_peel {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layer : List (PlacedEnsemble S d k)) (hpw : PairwiseDisjointLayer layer)
    (hprob : IsProbLayer layer) (t : ℕ) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : ∀ gate ∈ layer, Δ ≤ spectralGap gate.dist t) :
    ∃ X : Matrix ((Fin t → S → Fin d) × (Fin t → S → Fin d))
        ((Fin t → S → Fin d) × (Fin t → S → Fin d)) ℂ,
      momentOp (layerMeasure layer) t =
        (Δ : ℂ) • momentOp (layerHaarMeasure layer) t + ((1 - Δ : ℝ) : ℂ) • X ∧
      opNormMat X ≤ 1 ∧
      X * haarMomentOp (S → Fin d) t = haarMomentOp (S → Fin d) t ∧
      haarMomentOp (S → Fin d) t * X = haarMomentOp (S → Fin d) t := by
  open scoped MatrixOrder ComplexOrder in
  set M := momentOp (layerMeasure layer) t
  set P := momentOp (layerHaarMeasure layer) t
  set P_all := haarMomentOp (S → Fin d) t
  have hprobM : IsProbabilityMeasure (layerMeasure layer) :=
    isProbabilityMeasure_layerMeasure hprob
  have hprobP : IsProbabilityMeasure (layerHaarMeasure layer) :=
    isProbabilityMeasure_layerHaarMeasure layer
  have hP_proj : IsStarProjection P := momentOp_layerHaarMeasure_isStarProjection layer hpw t
  have hP_sa : Pᴴ = P := hP_proj.isSelfAdjoint.star_eq
  have hP_sq : P * P = P := hP_proj.isIdempotentElem.eq
  have hPM : P * M = P := momentOp_layerHaar_mul_layer layer hpw hprob t
  have hMP : M * P = P := momentOp_layer_mul_layerHaar layer hpw hprob t
  have hP_Pall : P * P_all = P_all := momentOp_mul_haarMomentOp (layerHaarMeasure layer) t
  have hPall_P : P_all * P = P_all := haarMomentOp_mul_momentOp (layerHaarMeasure layer) t
  have hM_Pall : M * P_all = P_all := momentOp_mul_haarMomentOp (layerMeasure layer) t
  have hPall_M : P_all * M = P_all := haarMomentOp_mul_momentOp (layerMeasure layer) t
  by_cases hΔeq : Δ = 1
  · subst hΔeq
    have hRle := layerResidual_mul_conjTranspose_le layer hpw hprob t (g_val := 0) le_rfl
      zero_le_one (fun gate hgate ↦ by linarith [hgap gate hgate])
    have hR0 : opNormMat (M - P) = 0 := by
      have hsq : opNormMat (M - P) ^ 2 ≤ 0 := by
        rw [← opNormMat_mul_conjTranspose_self]
        have hle := opNormMat_le_of_nonneg_of_le
          (Matrix.posSemidef_self_mul_conjTranspose (M - P)).nonneg hRle
        simpa [opNormMat_zero] using hle
      nlinarith [opNormMat_nonneg (M - P)]
    have hMP_eq : M = P := sub_eq_zero.mp ((opNormMat_eq_zero_iff (M - P)).mp hR0)
    refine ⟨P, ?_, opNormMat_starProjection_le_one hP_proj, hP_Pall, hPall_P⟩
    simp [hMP_eq]
  · set g := 1 - Δ
    have hgpos : 0 < g := by dsimp only [g]; exact sub_pos.mpr (lt_of_le_of_ne hΔ1 hΔeq)
    have hg1 : g ≤ 1 := by dsimp only [g]; linarith
    set R := M - P
    set X := P + ((g⁻¹ : ℝ) : ℂ) • R
    have hPR : P * R = 0 := by dsimp only [R]; rw [mul_sub, hPM, hP_sq, sub_self]
    have hRP : R * P = 0 := by dsimp only [R]; rw [sub_mul, hMP, hP_sq, sub_self]
    have hPRh : P * Rᴴ = 0 := by
      have := congrArg Matrix.conjTranspose hRP
      simpa [Matrix.conjTranspose_mul, hP_sa] using this
    have hdec : M = (Δ : ℂ) • P + ((1 - Δ : ℝ) : ℂ) • X := by
      have hg_mul : ((1 - Δ : ℝ) : ℂ) * ((g⁻¹ : ℝ) : ℂ) = 1 := by
        have h : (1 - Δ) * g⁻¹ = 1 := mul_inv_cancel₀ hgpos.ne'
        exact_mod_cast h
      ext p q
      simp only [X, R, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      calc
        M p q = (Δ : ℂ) * P p q + ((1 - Δ : ℝ) : ℂ) * P p q +
            ((1 - Δ : ℝ) : ℂ) * ((g⁻¹ : ℝ) : ℂ) * (M p q - P p q) := by
          rw [hg_mul]; push_cast; ring
        _ = (Δ : ℂ) * P p q +
            ((1 - Δ : ℝ) : ℂ) * (P p q + ((g⁻¹ : ℝ) : ℂ) * (M p q - P p q)) := by ring
    have hXXh_eq : X * Xᴴ = P + (((g ^ 2)⁻¹ : ℝ) : ℂ) • (R * Rᴴ) := by
      dsimp only [X]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hP_sa,
        Complex.star_def, Complex.conj_ofReal]
      rw [add_mul, mul_add, mul_add, hP_sq, mul_smul_comm, hPRh, smul_zero, add_zero,
        smul_mul_assoc, hRP, smul_zero, zero_add, smul_mul_assoc, mul_smul_comm, smul_smul]
      congr 2
      have hsq : g⁻¹ * g⁻¹ = (g ^ 2)⁻¹ := by rw [sq, mul_inv]
      exact_mod_cast hsq
    have hRR_le := layerResidual_mul_conjTranspose_le layer hpw hprob t hgpos.le hg1
      (fun gate hgate ↦ by dsimp only [g]; linarith [hgap gate hgate])
    have hXXh_le : X * Xᴴ ≤ 1 := by
      rw [hXXh_eq]
      have hscaled : (((g ^ 2)⁻¹ : ℝ) : ℂ) • (R * Rᴴ) ≤ 1 - P := by
        rw [Matrix.le_iff] at hRR_le ⊢
        have hpos_inv : (0 : ℝ) ≤ (g ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg g)
        have hsmul := hRR_le.smul (by exact_mod_cast hpos_inv : (0 : ℂ) ≤ ((g ^ 2)⁻¹ : ℝ))
        have hsimp : (((g ^ 2)⁻¹ : ℝ) : ℂ) • (((g ^ 2 : ℝ) : ℂ) • (1 - P) - R * Rᴴ) =
            (1 - P) - (((g ^ 2)⁻¹ : ℝ) : ℂ) • (R * Rᴴ) := by
          rw [smul_sub, smul_smul]
          have hcancel : (((g ^ 2)⁻¹ : ℝ) : ℂ) * ((g ^ 2 : ℝ) : ℂ) = 1 := by
            exact_mod_cast inv_mul_cancel₀ (pow_ne_zero 2 hgpos.ne')
          rw [hcancel, one_smul]
        rwa [hsimp] at hsmul
      have hadd := add_le_add (le_refl P) hscaled
      simpa using hadd
    have hX_norm : opNormMat X ≤ 1 := by
      have hsq : opNormMat X ^ 2 ≤ 1 := by
        rw [← opNormMat_mul_conjTranspose_self]
        exact le_trans (opNormMat_le_of_nonneg_of_le
          (Matrix.posSemidef_self_mul_conjTranspose X).nonneg hXXh_le) opNormMat_one_le
      nlinarith [opNormMat_nonneg X]
    have hXPall : X * P_all = P_all := by
      dsimp only [X, R]
      rw [add_mul, smul_mul_assoc, sub_mul, hM_Pall, hP_Pall, sub_self, smul_zero, add_zero]
    have hPallX : P_all * X = P_all := by
      dsimp only [X, R]
      rw [mul_add, mul_smul_comm, mul_sub, hPall_M, hPall_P, sub_self, smul_zero, add_zero]
    exact ⟨X, hdec, hX_norm, hXPall, hPallX⟩

/-- Inductive convex contraction peel for a sequence of `l` pairwise-disjoint parallel layers:
`M_l \cdots M_1 - P_{\mathrm{all}} = \Delta^l (P_l \cdots P_1 - P_{\mathrm{all}}) + Z` with
`\|Z\| \le 1 - \Delta^l`. -/
lemma listMconv_layerMeasure_convex_peel {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layers : List (List (PlacedEnsemble S d k)))
    (hpw : ∀ layer ∈ layers, PairwiseDisjointLayer layer)
    (hprob : ∀ layer ∈ layers, IsProbLayer layer)
    (t : ℕ) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ1 : Δ ≤ 1)
    (hgap : ∀ layer ∈ layers, ∀ gate ∈ layer, Δ ≤ spectralGap gate.dist t) :
    ∃ Z : Matrix ((Fin t → S → Fin d) × (Fin t → S → Fin d))
        ((Fin t → S → Fin d) × (Fin t → S → Fin d)) ℂ,
      residualOp (listMconv (layers.map layerMeasure)) t =
        ((Δ ^ layers.length : ℝ) : ℂ) •
          residualOp (listMconv (layers.map layerHaarMeasure)) t + Z ∧
      opNormMat Z ≤ 1 - Δ ^ layers.length := by
  induction layers with
  | nil =>
    refine ⟨0, ?_, by simp [opNormMat_zero]⟩
    simp [listMconv_nil]
  | cons layer rest ih =>
    have hpw1 : PairwiseDisjointLayer layer := hpw layer List.mem_cons_self
    have hprob1 : IsProbLayer layer := hprob layer List.mem_cons_self
    have hgap1 : ∀ gate ∈ layer, Δ ≤ spectralGap gate.dist t :=
      hgap layer List.mem_cons_self
    obtain ⟨X, hM1_eq, hX_norm, _, _⟩ :=
      layerMeasure_convex_peel layer hpw1 hprob1 t hΔ0 hΔ1 hgap1
    obtain ⟨Zr, hZr_eq, hZr_norm⟩ := ih
      (fun l hl ↦ hpw l (List.mem_cons_of_mem _ hl))
      (fun l hl ↦ hprob l (List.mem_cons_of_mem _ hl))
      (fun l hl ↦ hgap l (List.mem_cons_of_mem _ hl))
    have hprob_m1 : IsProbabilityMeasure (layerMeasure layer) :=
      isProbabilityMeasure_layerMeasure hprob1
    have hprob_h1 : IsProbabilityMeasure (layerHaarMeasure layer) :=
      isProbabilityMeasure_layerHaarMeasure layer
    have hprob_mR : IsProbabilityMeasure (listMconv (rest.map layerMeasure)) := by
      refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hμ
      exact isProbabilityMeasure_layerMeasure (hprob l (List.mem_cons_of_mem _ hl))
    have hprob_hR : IsProbabilityMeasure (listMconv (rest.map layerHaarMeasure)) := by
      refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
      obtain ⟨l, _, rfl⟩ := List.mem_map.mp hμ
      exact isProbabilityMeasure_layerHaarMeasure l
    set P₁ := momentOp (layerHaarMeasure layer) t
    set R_r := residualOp (listMconv (rest.map layerMeasure)) t
    set Z := (Δ : ℂ) • (P₁ * Zr) + ((1 - Δ : ℝ) : ℂ) • (X * R_r)
    refine ⟨Z, ?_, ?_⟩
    · have hconsM : residualOp (listMconv ((layer :: rest).map layerMeasure)) t =
          momentOp (layerMeasure layer) t * R_r := by
        dsimp only [R_r]
        rw [List.map_cons, listMconv_cons, residualOp_eq, momentOp_mconv, residualOp_eq,
          mul_sub, momentOp_mul_haarMomentOp]
      have hconsH : residualOp (listMconv ((layer :: rest).map layerHaarMeasure)) t =
          P₁ * residualOp (listMconv (rest.map layerHaarMeasure)) t := by
        rw [List.map_cons, listMconv_cons, residualOp_eq, momentOp_mconv, residualOp_eq, mul_sub,
          momentOp_mul_haarMomentOp]
      rw [hconsM, hconsH, hM1_eq, add_mul, smul_mul_assoc, smul_mul_assoc, List.length_cons,
        pow_succ']
      conv_lhs =>
        arg 1
        rw [hZr_eq, mul_add, mul_smul_comm, smul_add, smul_smul]
      have hmul_cast : (Δ : ℂ) * ((Δ ^ rest.length : ℝ) : ℂ) = ((Δ * Δ ^ rest.length : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hmul_cast, add_assoc]
    · have hP1_norm : opNormMat P₁ ≤ 1 :=
        opNormMat_starProjection_le_one (momentOp_layerHaarMeasure_isStarProjection layer hpw1 t)
      have hMr_norm : opNormMat R_r ≤ 1 :=
        opNormMat_residualOp_le_one (listMconv (rest.map layerMeasure)) t
      have h1 : opNormMat (P₁ * Zr) ≤ 1 - Δ ^ rest.length := by
        calc
          opNormMat (P₁ * Zr) ≤ opNormMat P₁ * opNormMat Zr := opNormMat_mul_le _ _
          _ ≤ 1 * (1 - Δ ^ rest.length) :=
              mul_le_mul hP1_norm hZr_norm (opNormMat_nonneg _) zero_le_one
          _ = 1 - Δ ^ rest.length := one_mul _
      have h2 : opNormMat (X * R_r) ≤ 1 := by
        calc
          opNormMat (X * R_r) ≤ opNormMat X * opNormMat R_r := opNormMat_mul_le _ _
          _ ≤ 1 * 1 := mul_le_mul hX_norm hMr_norm (opNormMat_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc
        opNormMat Z
          ≤ opNormMat ((Δ : ℂ) • (P₁ * Zr)) +
              opNormMat (((1 - Δ : ℝ) : ℂ) • (X * R_r)) := opNormMat_add_le _ _
        _ = |Δ| * opNormMat (P₁ * Zr) + |1 - Δ| * opNormMat (X * R_r) := by
            rw [opNormMat_real_smul, opNormMat_real_smul]
        _ = Δ * opNormMat (P₁ * Zr) + (1 - Δ) * opNormMat (X * R_r) := by
            rw [abs_of_nonneg hΔ0, abs_of_nonneg (sub_nonneg.mpr hΔ1)]
        _ ≤ Δ * (1 - Δ ^ rest.length) + (1 - Δ) * 1 := by
            gcongr
        _ = 1 - Δ ^ (layer :: rest).length := by
            rw [List.length_cons, pow_succ']; ring

/-- Unitary ensemble `\nu_A` of an `l`-layer connected block for a fixed circuit architecture
`A` consisting of `l` predetermined parallel layers `layers : Fin l → List (PlacedEnsemble S d k)`
(`main.tex` L244–250). -/
noncomputable def architectureBlockEnsemble {S : Type*} [Fintype S] [DecidableEq S] {d k l : ℕ}
    (layers : Fin l → List (PlacedEnsemble S d k)) :
    Measure (Matrix.unitaryGroup (S → Fin d) ℂ) :=
  listMconv ((List.ofFn layers).map layerMeasure)

/-- Corresponding Haar `l`-layer block ensemble `\nu_A^{\mathrm{H}}` (`main.tex` L251). -/
noncomputable def architectureHaarBlockEnsemble {S : Type*} [Fintype S] [DecidableEq S] {d k l : ℕ}
    (layers : Fin l → List (PlacedEnsemble S d k)) :
    Measure (Matrix.unitaryGroup (S → Fin d) ℂ) :=
  listMconv ((List.ofFn layers).map layerHaarMeasure)

/-- Minimum local spectral gap `\Delta_{\mathrm{loc},\nu_A}^{(t)}` across all gates in an
`l`-layer block (`main.tex` L250). -/
noncomputable def architectureMinLocalGap {S : Type*} {d k l : ℕ}
    (layers : Fin l → List (PlacedEnsemble S d k)) (t : ℕ) : ℝ :=
  singleLayerMinLocalGap Finset.univ layers t

lemma isProbabilityMeasure_architectureBlockEnsemble {S : Type*} [Fintype S] [DecidableEq S]
    {d k l : ℕ} (layers : Fin l → List (PlacedEnsemble S d k))
    (hprob : ∀ j, IsProbLayer (layers j)) :
    IsProbabilityMeasure (architectureBlockEnsemble layers) := by
  refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
  obtain ⟨layer, hlayer, rfl⟩ := List.mem_map.mp hμ
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hlayer
  exact isProbabilityMeasure_layerMeasure (hprob j)

lemma isProbabilityMeasure_architectureHaarBlockEnsemble {S : Type*} [Fintype S] [DecidableEq S]
    {d k l : ℕ} (layers : Fin l → List (PlacedEnsemble S d k)) :
    IsProbabilityMeasure (architectureHaarBlockEnsemble layers) := by
  refine isProbabilityMeasure_listMconv fun μ hμ ↦ ?_
  obtain ⟨layer, _, rfl⟩ := List.mem_map.mp hμ
  exact isProbabilityMeasure_layerHaarMeasure layer

/-- Direct unconditional `l`-layer spectral-gap comparison for any fixed architecture `A` of `l`
pairwise-disjoint parallel layers:
`\Delta_{\nu_A}^{(t)} \ge`
`(\Delta_{\mathrm{loc},\nu_A}^{(t)})^l \cdot \Delta_{\nu_A^{\mathrm{H}}}^{(t)}`. -/
theorem multilayer_spectralGap_ge_haar {S : Type*} [Fintype S] [DecidableEq S] {d k l : ℕ}
    (layers : Fin l → List (PlacedEnsemble S d k))
    (hpw : ∀ j, PairwiseDisjointLayer (layers j))
    (hprob : ∀ j, IsProbLayer (layers j)) (t : ℕ) :
    (architectureMinLocalGap layers t) ^ l *
        spectralGap (architectureHaarBlockEnsemble layers) t ≤
      spectralGap (architectureBlockEnsemble layers) t := by
  set Δ := architectureMinLocalGap layers t
  have hΔ0 : 0 ≤ Δ :=
    singleLayerMinLocalGap_nonneg Finset.univ layers (fun j _ ↦ hprob j) t
  have hΔ1 : Δ ≤ 1 := singleLayerMinLocalGap_le_one Finset.univ layers t
  obtain ⟨Z, hZ_eq, hZ_norm⟩ := listMconv_layerMeasure_convex_peel (List.ofFn layers)
    (fun layer hl ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl; exact hpw j)
    (fun layer hl ↦ by obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl; exact hprob j)
    t hΔ0 hΔ1
    (fun layer hl gate hgate ↦ by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      exact singleLayerMinLocalGap_le_of_mem Finset.univ layers t (Finset.mem_univ j) hgate)
  rw [List.length_ofFn] at hZ_eq hZ_norm
  have hnorm : opNormMat (residualOp (architectureBlockEnsemble layers) t) ≤
      1 - Δ ^ l * spectralGap (architectureHaarBlockEnsemble layers) t := by
    calc
      opNormMat (residualOp (architectureBlockEnsemble layers) t)
        = opNormMat (((Δ ^ l : ℝ) : ℂ) •
            residualOp (architectureHaarBlockEnsemble layers) t + Z) := by
          rw [architectureBlockEnsemble, architectureHaarBlockEnsemble, hZ_eq]
      _ ≤ opNormMat (((Δ ^ l : ℝ) : ℂ) •
            residualOp (architectureHaarBlockEnsemble layers) t) + opNormMat Z :=
          opNormMat_add_le _ _
      _ = |Δ ^ l| * opNormMat (residualOp (architectureHaarBlockEnsemble layers) t) +
            opNormMat Z := by rw [opNormMat_real_smul]
      _ = Δ ^ l * (1 - spectralGap (architectureHaarBlockEnsemble layers) t) + opNormMat Z := by
          rw [abs_of_nonneg (pow_nonneg hΔ0 l), ← one_sub_spectralGap]
      _ ≤ Δ ^ l * (1 - spectralGap (architectureHaarBlockEnsemble layers) t) + (1 - Δ ^ l) := by
          linarith
      _ = 1 - Δ ^ l * spectralGap (architectureHaarBlockEnsemble layers) t := by ring
  have hsg := one_sub_spectralGap (architectureBlockEnsemble layers) t
  linarith

/-- **Eq. (7)** (`eq:spectral_gap_multi`, `main.tex` L246–249):
For any fixed architecture `A` of `l` parallel layers and any lower bound `LB` on the Haar block
spectral gap (`LB \le \Delta_{\nu_A^{\mathrm{H}}}^{(t)}`, such as Belkin et al.'s `LB_A^{(t)}`),
`\Delta_{\nu_A}^{(t)} \ge (\Delta_{\mathrm{loc},\nu_A}^{(t)})^l \cdot LB`. -/
theorem multilayer_spectralGap_ge {S : Type*} [Fintype S] [DecidableEq S] {d k l : ℕ}
    (layers : Fin l → List (PlacedEnsemble S d k))
    (hpw : ∀ j, PairwiseDisjointLayer (layers j))
    (hprob : ∀ j, IsProbLayer (layers j)) (t : ℕ) {LB : ℝ}
    (hLB : LB ≤ spectralGap (architectureHaarBlockEnsemble layers) t) :
    (architectureMinLocalGap layers t) ^ l * LB ≤
      spectralGap (architectureBlockEnsemble layers) t := by
  have hΔ0 : 0 ≤ architectureMinLocalGap layers t :=
    singleLayerMinLocalGap_nonneg Finset.univ layers (fun j _ ↦ hprob j) t
  exact le_trans (mul_le_mul_of_nonneg_left hLB (pow_nonneg hΔ0 l))
    (multilayer_spectralGap_ge_haar layers hpw hprob t)

lemma architectureHaarBlockEnsemble_two {S : Type*} [Fintype S] [DecidableEq S] {d k : ℕ}
    (layers : Fin 2 → List (PlacedEnsemble S d k)) :
    architectureHaarBlockEnsemble layers =
      layerHaarMeasure (layers 0) ∗ₘ layerHaarMeasure (layers 1) := by
  have : SecondCountableTopology (Matrix (S → Fin d) (S → Fin d) ℂ) :=
    inferInstanceAs (SecondCountableTopology ((S → Fin d) → (S → Fin d) → ℂ))
  have : SecondCountableTopology (Matrix.unitaryGroup (S → Fin d) ℂ) :=
    Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal
  have : BorelSpace (Matrix.unitaryGroup (S → Fin d) ℂ × Matrix.unitaryGroup (S → Fin d) ℂ) :=
    Prod.borelSpace
  have : MeasurableMul₂ (Matrix.unitaryGroup (S → Fin d) ℂ) := ⟨continuous_mul.measurable⟩
  have : IsProbabilityMeasure (layerHaarMeasure (layers (Fin.succ 0))) :=
    isProbabilityMeasure_layerHaarMeasure _
  rw [architectureHaarBlockEnsemble, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero,
    List.map_cons, List.map_cons, List.map_nil, listMconv_cons, listMconv_cons, listMconv_nil,
    Measure.mconv_dirac_one]
  rfl

lemma architectureMinLocalGap_eq_inf' {S : Type*} {d k l : ℕ} (hl : 1 ≤ l)
    (layers : Fin l → List (PlacedEnsemble S d k)) (t : ℕ) :
    architectureMinLocalGap layers t =
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩)
        (fun j ↦ layerMinLocalGap (layers j) t) :=
  singleLayerMinLocalGap_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) layers t

/-- **Eq. (8)** (`eq:depth_multi_layer_connected_Haar`, `main.tex` L252–255):
Circuit depth `L_A^{\mathrm{H}} = LB^{-1} \cdot l (2 N t \log d - \log \varepsilon)` for a Haar
random circuit with fixed `l`-layer-connected architecture `A`. -/
noncomputable def multilayerHaarDepth (N d l t : ℕ) (LB ε : ℝ) : ℝ :=
  LB⁻¹ * (l : ℝ) * (2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε)

lemma multilayerHaarDepth_eq_div (N d l t : ℕ) (LB ε : ℝ) :
    multilayerHaarDepth N d l t LB ε =
      (l : ℝ) * (2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε) / LB := by
  rw [multilayerHaarDepth, div_eq_inv_mul, mul_assoc]

/-- **Theorem 2** (`thm:multilayer_connected_depth`, `main.tex` L260–266):
A multilayer-connected random circuit of two-qudit gates on an `N`-qudit system (`d \ge 1`) with
fixed `l`-layer-connected architecture (`l \ge 1`) and Haar-block spectral gap lower bound
`0 < LB \le \Delta_{\nu_A^{\mathrm{H}}}^{(t)}` forms an `\varepsilon`-approximate unitary
`t`-design after `K` blocks (total circuit depth `K \cdot l`) whenever
`K \cdot l \ge (\Delta_{\mathrm{loc},\nu_A}^{(t)})^{-l} L_A^{\mathrm{H}}`. -/
theorem multilayer_connected_depth {N d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (layers : Fin l → List (PlacedEnsemble (Fin N) d 2))
    (hpw : ∀ j, PairwiseDisjointLayer (layers j))
    (hprob : ∀ j, IsProbLayer (layers j))
    (K t : ℕ) {LB ε : ℝ} (hε : 0 < ε) (hLB_pos : 0 < LB)
    (hLB : LB ≤ spectralGap (architectureHaarBlockEnsemble layers) t)
    (hΔloc : 0 < architectureMinLocalGap layers t)
    (hK : ((architectureMinLocalGap layers t) ^ l)⁻¹ * multilayerHaarDepth N d l t LB ε ≤
      ((K * l : ℕ) : ℝ)) :
    IsApproxUnitaryDesign (powMconv (architectureBlockEnsemble layers) K) t ε := by
  have : IsProbabilityMeasure (architectureBlockEnsemble layers) :=
    isProbabilityMeasure_architectureBlockEnsemble layers hprob
  have : Nonempty (Fin N → Fin d) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  set Δloc := architectureMinLocalGap layers t
  set γ := Δloc ^ l * LB
  have hγ : 0 < γ := mul_pos (pow_pos hΔloc l) hLB_pos
  have hgap : γ ≤ spectralGap (architectureBlockEnsemble layers) t :=
    multilayer_spectralGap_ge layers hpw hprob t hLB
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  have hcard : (Fintype.card (Fin N → Fin d) : ℝ) = (d : ℝ) ^ N := by
    simp [Fintype.card_fin]
  have hlog : 2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) =
      2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) := by
    rw [hcard, Real.log_pow]
    ring
  have hK' : γ⁻¹ * (2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) - Real.log ε) ≤
      (K : ℝ) := by
    rw [hlog]
    have hmul_l :
        γ⁻¹ * (2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε) * (l : ℝ) =
        (Δloc ^ l)⁻¹ * multilayerHaarDepth N d l t LB ε := by
      dsimp only [γ, multilayerHaarDepth]
      rw [mul_inv]
      ring
    have hKl : γ⁻¹ * (2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε) * (l : ℝ) ≤
        (K : ℝ) * (l : ℝ) := by
      rw [hmul_l]
      simpa [Nat.cast_mul] using hK
    exact le_of_mul_le_mul_right hKl hl_pos
  exact isApproxUnitaryDesign_powMconv_of_gap_le (architectureBlockEnsemble layers) K t hε hγ hgap
    hK'

/-- Direct Haar-gap specialization of Theorem 2 (`LB = \Delta_{\nu_A^{\mathrm{H}}}^{(t)}`). -/
theorem multilayer_connected_depth_haar {N d l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (layers : Fin l → List (PlacedEnsemble (Fin N) d 2))
    (hpw : ∀ j, PairwiseDisjointLayer (layers j))
    (hprob : ∀ j, IsProbLayer (layers j))
    (K t : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hΔH : 0 < spectralGap (architectureHaarBlockEnsemble layers) t)
    (hΔloc : 0 < architectureMinLocalGap layers t)
    (hK : ((architectureMinLocalGap layers t) ^ l)⁻¹ *
        multilayerHaarDepth N d l t (spectralGap (architectureHaarBlockEnsemble layers) t) ε ≤
      ((K * l : ℕ) : ℝ)) :
    IsApproxUnitaryDesign (powMconv (architectureBlockEnsemble layers) K) t ε :=
  multilayer_connected_depth hd hl layers hpw hprob K t hε hΔH le_rfl hΔloc hK

/-- Specialization of Proposition 2 + Lemma 1 to the 1D brickwork circuit on `2 * k` qudits:
`K` two-layer brickwork blocks (total depth `2 * K`) form an `\varepsilon`-approximate unitary
`t`-design whenever
`2 K \ge (\Delta_{\mathrm{loc},\nu_{\mathrm{bw}}}^{(t)})^{-2} L_{\mathrm{bw}}^{\mathrm{H}}`. -/
theorem brickwork_depth {k d : ℕ} (hd : 1 ≤ d)
    (ν_loc : Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ i, IsProbabilityMeasure (ν_loc i))
    (K t : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hΔloc : 0 < brickworkMinLocalGap ν_loc t)
    (hΔH : 0 < spectralGap (brickworkHaarEnsemble k d) t)
    (hK : ((brickworkMinLocalGap ν_loc t) ^ 2)⁻¹ *
        multilayerHaarDepth (2 * k) d 2 t (spectralGap (brickworkHaarEnsemble k d) t) ε ≤
      ((K * 2 : ℕ) : ℝ)) :
    IsApproxUnitaryDesign (powMconv (brickworkEnsemble ν_loc) K) t ε := by
  have : IsProbabilityMeasure (layerMeasure (brickworkOddLayer ν_loc)) :=
    isProbabilityMeasure_layerMeasure (brickworkOddLayer_isProb ν_loc hprob)
  have : IsProbabilityMeasure (layerMeasure (brickworkEvenLayer ν_loc)) :=
    isProbabilityMeasure_layerMeasure (brickworkEvenLayer_isProb ν_loc hprob)
  have : IsProbabilityMeasure (brickworkEnsemble ν_loc) := by
    rw [brickworkEnsemble]; infer_instance
  have : Nonempty (Fin (2 * k) → Fin d) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  set Δloc := brickworkMinLocalGap ν_loc t
  set ΔH := spectralGap (brickworkHaarEnsemble k d) t
  set γ := Δloc ^ 2 * ΔH
  have hγ : 0 < γ := mul_pos (pow_pos hΔloc 2) hΔH
  have hgap : γ ≤ spectralGap (brickworkEnsemble ν_loc) t :=
    brickwork_spectralGap_ge ν_loc hprob t
  have hcard : (Fintype.card (Fin (2 * k) → Fin d) : ℝ) = (d : ℝ) ^ (2 * k) := by
    simp [Fintype.card_fin]
  have hlog : 2 * (t : ℝ) * Real.log (Fintype.card (Fin (2 * k) → Fin d) : ℝ) =
      2 * ((2 * k : ℕ) : ℝ) * (t : ℝ) * Real.log (d : ℝ) := by
    rw [hcard, Real.log_pow]
    ring
  have hK' : γ⁻¹ * (2 * (t : ℝ) * Real.log (Fintype.card (Fin (2 * k) → Fin d) : ℝ) - Real.log ε) ≤
      (K : ℝ) := by
    rw [hlog]
    have hmul2 :
        γ⁻¹ * (2 * ((2 * k : ℕ) : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε) * 2 =
        (Δloc ^ 2)⁻¹ * multilayerHaarDepth (2 * k) d 2 t ΔH ε := by
      dsimp only [γ, multilayerHaarDepth]
      rw [mul_inv]
      push_cast
      ring
    have hK2 :
        γ⁻¹ * (2 * ((2 * k : ℕ) : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε) * 2 ≤
        (K : ℝ) * 2 := by
      rw [hmul2]
      simpa [Nat.cast_mul] using hK
    linarith
  exact isApproxUnitaryDesign_powMconv_of_gap_le (brickworkEnsemble ν_loc) K t hε hγ hgap hK'

/-- Time-averaged block local spectral gap
`\overline{\Delta}_{\mathrm{loc}}^{(t)} = \frac{1}{K} \sum_{b=1}^K \Delta_{\mathrm{loc}, b}^{(t)}`
across `K` time-varying `l`-layer circuit blocks. -/
noncomputable def timeVaryingArchitectureAvgGap {S : Type*} {d k K l : ℕ}
    (layers : Fin K → Fin l → List (PlacedEnsemble S d k)) (t : ℕ) : ℝ :=
  (∑ b : Fin K, architectureMinLocalGap (layers b) t) / (K : ℝ)

/-- Time-averaged `l`-th power local spectral gap
`\frac{1}{K} \sum_{b=1}^K (\Delta_{\mathrm{loc}, b}^{(t)})^l` across `K` time-varying `l`-layer
circuit blocks. -/
noncomputable def timeVaryingArchitectureAvgPowGap {S : Type*} {d k K l : ℕ}
    (layers : Fin K → Fin l → List (PlacedEnsemble S d k)) (t : ℕ) : ℝ :=
  (∑ b : Fin K, (architectureMinLocalGap (layers b) t) ^ l) / (K : ℝ)

lemma timeVaryingArchitectureAvgGap_nonneg {S : Type*} {d k K l : ℕ}
    (layers : Fin K → Fin l → List (PlacedEnsemble S d k))
    (hprob : ∀ b j, IsProbLayer (layers b j)) (t : ℕ) :
    0 ≤ timeVaryingArchitectureAvgGap layers t :=
  div_nonneg (Finset.sum_nonneg fun b _ ↦
    singleLayerMinLocalGap_nonneg Finset.univ (layers b) (fun j _ ↦ hprob b j) t)
    (Nat.cast_nonneg K)

lemma pow_timeVaryingArchitectureAvgGap_le_avgPowGap {S : Type*} {d k K l : ℕ}
    (hK : 1 ≤ K) (layers : Fin K → Fin l → List (PlacedEnsemble S d k))
    (hprob : ∀ b j, IsProbLayer (layers b j)) (t : ℕ) :
    (timeVaryingArchitectureAvgGap layers t) ^ l ≤ timeVaryingArchitectureAvgPowGap layers t := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (Fin K))
    (fun _ ↦ (K : ℝ)⁻¹) (fun b ↦ architectureMinLocalGap (layers b) t)
    (fun _ _ ↦ inv_nonneg.mpr hK_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, hK_pos.ne'])
    (fun b _ ↦ singleLayerMinLocalGap_nonneg Finset.univ (layers b) (fun j _ ↦ hprob b j) t) l
  have hlhs : (∑ b : Fin K, (K : ℝ)⁻¹ * architectureMinLocalGap (layers b) t) =
      timeVaryingArchitectureAvgGap layers t := by
    rw [← Finset.mul_sum, timeVaryingArchitectureAvgGap, div_eq_inv_mul]
  have hrhs : (∑ b : Fin K, (K : ℝ)⁻¹ * (architectureMinLocalGap (layers b) t) ^ l) =
      timeVaryingArchitectureAvgPowGap layers t := by
    rw [← Finset.mul_sum, timeVaryingArchitectureAvgPowGap, div_eq_inv_mul]
  simpa [hlhs, hrhs] using hjensen

/-- Sharp time-varying generalization of Theorem 2 using the averaged `l`-th power local spectral
gap `\frac{1}{K} \sum_{b=1}^K (\Delta_{\mathrm{loc}, b}^{(t)})^l`. -/
theorem timeVarying_multilayer_connected_depth_avgPow {N d K l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (layers : Fin K → Fin l → List (PlacedEnsemble (Fin N) d 2))
    (hpw : ∀ b j, PairwiseDisjointLayer (layers b j))
    (hprob : ∀ b j, IsProbLayer (layers b j))
    (t : ℕ) {LB ε : ℝ} (hε : 0 < ε) (hLB_pos : 0 < LB)
    (hLB : ∀ b, LB ≤ spectralGap (architectureHaarBlockEnsemble (layers b)) t)
    (hAvgPow : 0 < timeVaryingArchitectureAvgPowGap layers t)
    (hK : (timeVaryingArchitectureAvgPowGap layers t)⁻¹ * multilayerHaarDepth N d l t LB ε ≤
      ((K * l : ℕ) : ℝ)) :
    IsApproxUnitaryDesign
      (listMconv (List.ofFn fun b : Fin K ↦ architectureBlockEnsemble (layers b))) t ε := by
  have hprob_blk : ∀ b : Fin K, IsProbabilityMeasure (architectureBlockEnsemble (layers b)) :=
    fun b ↦ isProbabilityMeasure_architectureBlockEnsemble (layers b) (hprob b)
  have : Nonempty (Fin N → Fin d) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hK_ne : (K : ℝ) ≠ 0 := by
    intro h0
    simp [timeVaryingArchitectureAvgPowGap, h0] at hAvgPow
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl
  set μpow := timeVaryingArchitectureAvgPowGap layers t
  have hsum_pow : ∑ b : Fin K, (architectureMinLocalGap (layers b) t) ^ l = (K : ℝ) * μpow := by
    dsimp [μpow, timeVaryingArchitectureAvgPowGap]
    field_simp [hK_ne]
  have hgap_sum :
      (K : ℝ) * μpow * LB ≤
        ∑ b : Fin K, spectralGap (architectureBlockEnsemble (layers b)) t := by
    calc
      (K : ℝ) * μpow * LB
        = (∑ b : Fin K, (architectureMinLocalGap (layers b) t) ^ l) * LB := by rw [hsum_pow]
      _ = ∑ b : Fin K, (architectureMinLocalGap (layers b) t) ^ l * LB := Finset.sum_mul _ _ _
      _ ≤ ∑ b : Fin K, spectralGap (architectureBlockEnsemble (layers b)) t :=
          Finset.sum_le_sum fun b _ ↦
            multilayer_spectralGap_ge (layers b) (hpw b) (hprob b) t (hLB b)
  have hcard : (Fintype.card (Fin N → Fin d) : ℝ) = (d : ℝ) ^ N := by
    simp [Fintype.card_fin]
  have hlog : 2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) =
      2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) := by
    rw [hcard, Real.log_pow]
    ring
  have htarget :
      2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) - Real.log ε ≤
        ∑ b : Fin K, spectralGap (architectureBlockEnsemble (layers b)) t := by
    have hmul := mul_le_mul_of_nonneg_right hK (mul_nonneg hAvgPow.le hLB_pos.le)
    have hKl : μpow⁻¹ * multilayerHaarDepth N d l t LB ε * (μpow * LB) =
        (l : ℝ) * (2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε) := by
      dsimp [multilayerHaarDepth]
      field_simp [hAvgPow.ne', hLB_pos.ne']
    have hKl' : (l : ℝ) * (2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε) ≤
        (l : ℝ) * ((K : ℝ) * μpow * LB) := by
      calc
        (l : ℝ) * (2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε)
          = μpow⁻¹ * multilayerHaarDepth N d l t LB ε * (μpow * LB) := hKl.symm
        _ ≤ ((K * l : ℕ) : ℝ) * (μpow * LB) := hmul
        _ = (l : ℝ) * ((K : ℝ) * μpow * LB) := by push_cast; ring
    have hdiv : 2 * (N : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε ≤
        (K : ℝ) * μpow * LB :=
      le_of_mul_le_mul_left hKl' hl_pos
    rw [hlog]
    exact le_trans hdiv hgap_sum
  rw [isApproxUnitaryDesign_iff, residualOp_eq]
  refine ⟨hε.le, ?_⟩
  have hnorm := momentOp_listMconv_sub_haar_norm_le
    (fun b : Fin K ↦ architectureBlockEnsemble (layers b)) hprob_blk t
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin N → Fin d) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin N → Fin d)
  calc
    opNormMat (momentOp (listMconv
        (List.ofFn fun b : Fin K ↦ architectureBlockEnsemble (layers b))) t -
        haarMomentOp (Fin N → Fin d) t)
      ≤ Real.exp (-∑ b : Fin K, spectralGap (architectureBlockEnsemble (layers b)) t) := hnorm
    _ ≤ Real.exp (Real.log ε -
          2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = ε / (Fintype.card (Fin N → Fin d) : ℝ) ^ (2 * t) := by
        rw [Real.exp_sub, Real.exp_log hε]
        have hpow : Real.exp (2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ)) =
            (Fintype.card (Fin N → Fin d) : ℝ) ^ (2 * t) := by
          have h1 : 2 * (t : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) =
              ((2 * t : ℕ) : ℝ) * Real.log (Fintype.card (Fin N → Fin d) : ℝ) := by
            push_cast; ring
          rw [h1, mul_comm, Real.exp_mul, Real.exp_log hcard_pos, Real.rpow_natCast]
        rw [hpow]

/-- **Time-varying generalization of Theorem 2** (averaged local spectral gap):
`K` time-varying `l`-layer circuit blocks (`l \ge 1`) on `N` qudits (`d \ge 1`) with blockwise
Haar gap `\Delta_{\nu_{A, b}^{\mathrm{H}}}^{(t)} \ge LB > 0` and averaged local spectral gap
`\overline{\Delta}_{\mathrm{loc}}^{(t)} > 0` form an `\varepsilon`-approximate unitary `t`-design
whenever `K \cdot l \ge (\overline{\Delta}_{\mathrm{loc}}^{(t)})^{-l} L_A^{\mathrm{H}}`. -/
theorem timeVarying_multilayer_connected_depth {N d K l : ℕ} (hd : 1 ≤ d) (hl : 1 ≤ l)
    (layers : Fin K → Fin l → List (PlacedEnsemble (Fin N) d 2))
    (hpw : ∀ b j, PairwiseDisjointLayer (layers b j))
    (hprob : ∀ b j, IsProbLayer (layers b j))
    (t : ℕ) {LB ε : ℝ} (hε : 0 < ε) (hLB_pos : 0 < LB)
    (hLB : ∀ b, LB ≤ spectralGap (architectureHaarBlockEnsemble (layers b)) t)
    (hΔavg : 0 < timeVaryingArchitectureAvgGap layers t)
    (hK : ((timeVaryingArchitectureAvgGap layers t) ^ l)⁻¹ * multilayerHaarDepth N d l t LB ε ≤
      ((K * l : ℕ) : ℝ)) :
    IsApproxUnitaryDesign
      (listMconv (List.ofFn fun b : Fin K ↦ architectureBlockEnsemble (layers b))) t ε := by
  have hK1 : 1 ≤ K := by
    by_contra hlt
    have hK0 : K = 0 := by omega
    simp [timeVaryingArchitectureAvgGap, hK0] at hΔavg
  have hjensen := pow_timeVaryingArchitectureAvgGap_le_avgPowGap hK1 layers hprob t
  have hAvgPow_pos : 0 < timeVaryingArchitectureAvgPowGap layers t :=
    lt_of_lt_of_le (pow_pos hΔavg l) hjensen
  have hK' : (timeVaryingArchitectureAvgPowGap layers t)⁻¹ * multilayerHaarDepth N d l t LB ε ≤
      ((K * l : ℕ) : ℝ) := by
    by_cases hMHD : 0 ≤ multilayerHaarDepth N d l t LB ε
    · have hinv_le : (timeVaryingArchitectureAvgPowGap layers t)⁻¹ ≤
          ((timeVaryingArchitectureAvgGap layers t) ^ l)⁻¹ :=
        inv_anti₀ (pow_pos hΔavg l) hjensen
      exact le_trans (mul_le_mul_of_nonneg_right hinv_le hMHD) hK
    · have hlt : multilayerHaarDepth N d l t LB ε < 0 := lt_of_not_ge hMHD
      have hneg : (timeVaryingArchitectureAvgPowGap layers t)⁻¹ *
          multilayerHaarDepth N d l t LB ε < 0 :=
        mul_neg_of_pos_of_neg (inv_pos.mpr hAvgPow_pos) hlt
      exact le_trans hneg.le (Nat.cast_nonneg _)
  exact timeVarying_multilayer_connected_depth_avgPow hd hl layers hpw hprob t hε hLB_pos hLB
    hAvgPow_pos hK'

/-- Time-averaged local spectral gap across `K` time-varying 1D brickwork blocks on `2 * k`
qudits. -/
noncomputable def timeVaryingBrickworkAvgGap {k d K : ℕ}
    (ν_loc : Fin K → Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (t : ℕ) : ℝ :=
  (∑ b : Fin K, brickworkMinLocalGap (ν_loc b) t) / (K : ℝ)

lemma timeVaryingBrickworkAvgGap_eq_div {k d K : ℕ}
    (ν_loc : Fin K → Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (t : ℕ) :
    timeVaryingBrickworkAvgGap ν_loc t =
      (∑ b : Fin K, brickworkMinLocalGap (ν_loc b) t) / (K : ℝ) := by
  rw [timeVaryingBrickworkAvgGap]

/-- Time-varying generalization of Proposition 2 + Theorem 2 for 1D brickwork circuits with
time-dependent local two-qubit ensembles `ν_loc b` across `K` two-layer blocks. -/
theorem timeVarying_brickwork_depth {k d K : ℕ} (hd : 1 ≤ d)
    (ν_loc : Fin K → Fin (2 * k - 1) → Measure (Matrix.unitaryGroup (Fin 2 → Fin d) ℂ))
    (hprob : ∀ b i, IsProbabilityMeasure (ν_loc b i))
    (t : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hΔavg : 0 < timeVaryingBrickworkAvgGap ν_loc t)
    (hΔH : 0 < spectralGap (brickworkHaarEnsemble k d) t)
    (hK : ((timeVaryingBrickworkAvgGap ν_loc t) ^ 2)⁻¹ *
        multilayerHaarDepth (2 * k) d 2 t (spectralGap (brickworkHaarEnsemble k d) t) ε ≤
      ((K * 2 : ℕ) : ℝ)) :
    IsApproxUnitaryDesign
      (listMconv (List.ofFn fun b : Fin K ↦ brickworkEnsemble (ν_loc b))) t ε := by
  have hprob_blk : ∀ b : Fin K, IsProbabilityMeasure (brickworkEnsemble (ν_loc b)) := by
    intro b
    have : IsProbabilityMeasure (layerMeasure (brickworkOddLayer (ν_loc b))) :=
      isProbabilityMeasure_layerMeasure (brickworkOddLayer_isProb (ν_loc b) (hprob b))
    have : IsProbabilityMeasure (layerMeasure (brickworkEvenLayer (ν_loc b))) :=
      isProbabilityMeasure_layerMeasure (brickworkEvenLayer_isProb (ν_loc b) (hprob b))
    rw [brickworkEnsemble]; infer_instance
  have : Nonempty (Fin (2 * k) → Fin d) := ⟨fun _ ↦ ⟨0, by omega⟩⟩
  have hK1 : 1 ≤ K := by
    by_contra hlt
    have hK0 : K = 0 := by omega
    simp [timeVaryingBrickworkAvgGap, hK0] at hΔavg
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have hjensen := Real.pow_arith_mean_le_arith_mean_pow (Finset.univ : Finset (Fin K))
    (fun _ ↦ (K : ℝ)⁻¹) (fun b ↦ brickworkMinLocalGap (ν_loc b) t)
    (fun _ _ ↦ inv_nonneg.mpr hK_pos.le)
    (by simp [Finset.sum_const, nsmul_eq_mul, hK_pos.ne'])
    (fun b _ ↦ le_min
      (layerMinLocalGap_nonneg (brickworkOddLayer_isProb (ν_loc b) (hprob b)) t)
      (layerMinLocalGap_nonneg (brickworkEvenLayer_isProb (ν_loc b) (hprob b)) t)) 2
  have hlhs : (∑ b : Fin K, (K : ℝ)⁻¹ * brickworkMinLocalGap (ν_loc b) t) =
      timeVaryingBrickworkAvgGap ν_loc t := by
    rw [← Finset.mul_sum, timeVaryingBrickworkAvgGap, div_eq_inv_mul]
  rw [hlhs] at hjensen
  have hsum_sq : (K : ℝ) * (timeVaryingBrickworkAvgGap ν_loc t) ^ 2 ≤
      ∑ b : Fin K, (brickworkMinLocalGap (ν_loc b) t) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hjensen hK_pos.le
    rw [Finset.mul_sum] at hmul
    have hrhs : ∑ b : Fin K, (K : ℝ) * ((K : ℝ)⁻¹ * (brickworkMinLocalGap (ν_loc b) t) ^ 2) =
        ∑ b : Fin K, (brickworkMinLocalGap (ν_loc b) t) ^ 2 := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      field_simp [hK_pos.ne']
    rwa [hrhs] at hmul
  set Δavg := timeVaryingBrickworkAvgGap ν_loc t
  set ΔH := spectralGap (brickworkHaarEnsemble k d) t
  have hgap_sum :
      (K : ℝ) * (Δavg ^ 2) * ΔH ≤
        ∑ b : Fin K, spectralGap (brickworkEnsemble (ν_loc b)) t := by
    calc
      (K : ℝ) * (Δavg ^ 2) * ΔH
        ≤ (∑ b : Fin K, (brickworkMinLocalGap (ν_loc b) t) ^ 2) * ΔH :=
          mul_le_mul_of_nonneg_right hsum_sq hΔH.le
      _ = ∑ b : Fin K, (brickworkMinLocalGap (ν_loc b) t) ^ 2 * ΔH :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ b : Fin K, spectralGap (brickworkEnsemble (ν_loc b)) t :=
          Finset.sum_le_sum fun b _ ↦ brickwork_spectralGap_ge (ν_loc b) (hprob b) t
  have hcard : (Fintype.card (Fin (2 * k) → Fin d) : ℝ) = (d : ℝ) ^ (2 * k) := by
    simp [Fintype.card_fin]
  have hlog : 2 * (t : ℝ) * Real.log (Fintype.card (Fin (2 * k) → Fin d) : ℝ) =
      2 * ((2 * k : ℕ) : ℝ) * (t : ℝ) * Real.log (d : ℝ) := by
    rw [hcard, Real.log_pow]
    ring
  have htarget :
      2 * (t : ℝ) * Real.log (Fintype.card (Fin (2 * k) → Fin d) : ℝ) - Real.log ε ≤
        ∑ b : Fin K, spectralGap (brickworkEnsemble (ν_loc b)) t := by
    have hmul := mul_le_mul_of_nonneg_right hK (mul_nonneg (pow_pos hΔavg 2).le hΔH.le)
    have hlhs2 : (Δavg ^ 2)⁻¹ * multilayerHaarDepth (2 * k) d 2 t ΔH ε * (Δavg ^ 2 * ΔH) =
        2 * (2 * ((2 * k : ℕ) : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε) := by
      dsimp [multilayerHaarDepth]
      field_simp [hΔavg.ne', hΔH.ne']
    have hK2 : 2 * (2 * ((2 * k : ℕ) : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε) ≤
        2 * ((K : ℝ) * Δavg ^ 2 * ΔH) := by
      calc
        2 * (2 * ((2 * k : ℕ) : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε)
          = (Δavg ^ 2)⁻¹ * multilayerHaarDepth (2 * k) d 2 t ΔH ε * (Δavg ^ 2 * ΔH) :=
            hlhs2.symm
        _ ≤ ((K * 2 : ℕ) : ℝ) * (Δavg ^ 2 * ΔH) := hmul
        _ = 2 * ((K : ℝ) * Δavg ^ 2 * ΔH) := by push_cast; ring
    have hdiv : 2 * ((2 * k : ℕ) : ℝ) * (t : ℝ) * Real.log (d : ℝ) - Real.log ε ≤
        (K : ℝ) * Δavg ^ 2 * ΔH := by linarith
    rw [hlog]
    exact le_trans hdiv hgap_sum
  rw [isApproxUnitaryDesign_iff, residualOp_eq]
  refine ⟨hε.le, ?_⟩
  have hnorm := momentOp_listMconv_sub_haar_norm_le
    (fun b : Fin K ↦ brickworkEnsemble (ν_loc b)) hprob_blk t
  have hcard_pos : (0 : ℝ) < (Fintype.card (Fin (2 * k) → Fin d) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin (2 * k) → Fin d)
  calc
    opNormMat (momentOp (listMconv
        (List.ofFn fun b : Fin K ↦ brickworkEnsemble (ν_loc b))) t -
        haarMomentOp (Fin (2 * k) → Fin d) t)
      ≤ Real.exp (-∑ b : Fin K, spectralGap (brickworkEnsemble (ν_loc b)) t) := hnorm
    _ ≤ Real.exp (Real.log ε -
          2 * (t : ℝ) * Real.log (Fintype.card (Fin (2 * k) → Fin d) : ℝ)) := by
        apply Real.exp_le_exp.mpr
        linarith
    _ = ε / (Fintype.card (Fin (2 * k) → Fin d) : ℝ) ^ (2 * t) := by
        rw [Real.exp_sub, Real.exp_log hε]
        have hpow : Real.exp (2 * (t : ℝ) * Real.log (Fintype.card (Fin (2 * k) → Fin d) : ℝ)) =
            (Fintype.card (Fin (2 * k) → Fin d) : ℝ) ^ (2 * t) := by
          have h1 : 2 * (t : ℝ) * Real.log (Fintype.card (Fin (2 * k) → Fin d) : ℝ) =
              ((2 * t : ℕ) : ℝ) * Real.log (Fintype.card (Fin (2 * k) → Fin d) : ℝ) := by
            push_cast; ring
          rw [h1, mul_comm, Real.exp_mul, Real.exp_log hcard_pos, Real.rpow_natCast]
        rw [hpow]

end GenericMultilayer

end Papers.arxiv_2504_07390
