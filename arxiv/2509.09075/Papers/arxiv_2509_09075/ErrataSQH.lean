module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chloe Ngo, Christian Parkinson, Weinan
   Wang, "Optimal Control of an SIR Model with Noncompliance as a Social Contagion",
   arXiv:2509.09075 (v3), https://arxiv.org/abs/2509.09075. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_09075.OptimalControl
public import Papers.arxiv_2509_09075.CostateEstimate
import PaperLib.Analysis.BoundedVariation.EssentialVariation.Distributional

/-!
# Source Discrepancy Counterexample: Unrepaired SQH BV Lower Bound (Theorem 4.3(a))

Genuine-carrier counterexample under all standing assumptions of Ngo, Parkinson, and Wang
(`arXiv:2509.09075v3`) witnessing the third statement discrepancy in
`Revised_Manuscript1_clean.tex` (`\label{thm:themremSQH2}`,
line 468): for every `0 ≤ M < 1` (including `M = 1 / 2 > 0`, where `admissibleControls`
genuinely contains non-constant discontinuous controls), unconstrained Algorithm 1 updates
starting at an optimal `u^* ∈ \mathscr{U}_{\mathrm{ad}}` leave `\mathscr{U}_{\mathrm{ad}}` and
strictly decrease cost below `\min_{\mathscr{U}_{\mathrm{ad}}} J` (see
`README.md#formalization-notes`).
-/

public section

open Filter Function intervalIntegral Matrix MeasureTheory Metric Polynomial Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_09075

private noncomputable abbrev errX0 : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 1, 0, 0, 0, 0]
private noncomputable abbrev errR (x : EuclideanSpace ℝ (Fin 6)) : ℝ := 8000 * (x 1 + x 4)
private noncomputable abbrev errGradR (_ : EuclideanSpace ℝ (Fin 6)) :
    EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 8000, 0, 0, 8000, 0]
private noncomputable abbrev errL (u : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (∑ i : Fin 4, |u i|) + (1 / 2) * ∑ i : Fin 4, (u i) ^ 2
private noncomputable abbrev errBox := admissibleControlBox (1 / 2) 1 (1 / 2) 1
private noncomputable abbrev errUad (M : ℝ) := admissibleControls (1 / 2) 1 (1 / 2) 1 M (1 / 1000)
private noncomputable abbrev errMeas := IsMeasurableAdmissibleControl (1 / 2) 1 (1 / 2) 1 (1 / 1000)
private noncomputable abbrev errState := controlToState 1 1 1 1 0 1 (1 / 1000) errX0
private noncomputable abbrev errCostate (u : ℝ → EuclideanSpace ℝ (Fin 4)) :=
  costateSol 1 1 1 1 0 1 (1 / 1000) errGradR (errState u) u
private noncomputable abbrev errJ := reducedCost 1 1 1 1 0 1 errR errL (1 / 1000) errX0

private lemma convexOn_errR : ConvexOn ℝ (ODE.nonnegOrthant (Fin 6)) errR :=
  ⟨ODE.convex_nonnegOrthant (Fin 6), fun _ _ _ _ _ _ _ _ _ ↦ by
    dsimp only [errR]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
private lemma hasGradientAt_errR (z : EuclideanSpace ℝ (Fin 6)) :
    HasGradientAt errR (errGradR z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have heq : (⇑(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) (errGradR z))) = errR := by
    ext y; simp [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_six]; ring
  exact heq ▸ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 6)) (errGradR z)).hasFDerivAt
private lemma convexOn_errL : ConvexOn ℝ errBox errL := by
  refine ⟨convex_admissibleControlBox _ _ _ _, fun u _ v _ a b ha hb _ ↦ ?_⟩
  dsimp only [errL]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 (i : Fin 4) : |a * u i + b * v i| ≤ a * |u i| + b * |v i| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
  have h2 (i : Fin 4) : (1 / 2 : ℝ) * (a * u i + b * v i) ^ 2 ≤
      a * ((1 / 2) * u i ^ 2) + b * ((1 / 2) * v i ^ 2) := by
    nlinarith [sq_nonneg (u i - v i), mul_nonneg ha hb]
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ add_le_add (h1 i) (h2 i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs; linarith
private lemma errSol {u : ℝ → EuclideanSpace ℝ (Fin 4)} (hu : errMeas u) :
    IsBehavioralCaratheodorySol 1 1 1 1 0 1 (1 / 1000) errX0 u (errState u) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 1000), errState u t ∈ ODE.nonnegOrthant (Fin 6)) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 1000), totalPop (errState u t) =
        1 / 1 + (totalPop errX0 - 1 / 1) * rexp (-1 * t)) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 1000), totalPop (errState u t) ≤ max (totalPop errX0) (1 / 1)) :=
  isBehavioralCaratheodorySol_controlToState one_pos one_pos one_pos one_pos ⟨le_rfl, zero_le_one⟩
    (by norm_num) (by norm_num) zero_le_one (by norm_num) (by norm_num) zero_le_one
    (by norm_num) (fun i ↦ by fin_cases i <;> norm_num) hu

private lemma norm_stateFDeriv_le_40 {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ ODE.boxCube (Fin 6) (-1) 1) {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ errBox) :
    ‖behavioralSIRStateFDeriv 1 1 1 1 0 1 x v‖ ≤ 40 := by
  have hvb := mem_admissibleControlBox_iff.mp hv
  have hv0 : |1 - v 0| ≤ 1 := abs_le.mpr ⟨by linarith [hvb.1.2], by linarith [hvb.1.1]⟩
  have hv1a : |1 + v 1| ≤ 2 := abs_le.mpr ⟨by linarith [hvb.2.1.1], by linarith [hvb.2.1.2]⟩
  have hv1b : |2 + v 1| ≤ 3 := abs_le.mpr ⟨by linarith [hvb.2.1.1], by linarith [hvb.2.1.2]⟩
  have hv2 : |1 - v 2| ≤ 1 := abs_le.mpr ⟨by linarith [hvb.2.2.1.2], by linarith [hvb.2.2.1.1]⟩
  have hv3a : |v 3| ≤ 1 := abs_le.mpr ⟨by linarith [hvb.2.2.2.1], hvb.2.2.2.2⟩
  have hv3b : |1 + v 3| ≤ 2 := abs_le.mpr ⟨by linarith [hvb.2.2.2.1], by linarith [hvb.2.2.2.2]⟩
  have hv3c : |2 + v 3| ≤ 3 := abs_le.mpr ⟨by linarith [hvb.2.2.2.1], by linarith [hvb.2.2.2.2]⟩
  have hlip : ∀ y : EuclideanSpace ℝ (Fin 6), ‖y - x‖ ≤ 1 / 10 →
      ‖behavioralSIRDrift 1 1 1 1 0 1 y v - behavioralSIRDrift 1 1 1 1 0 1 x v‖ ≤
        40 * ‖y - x‖ := fun y hy ↦ by
    have hx_le (i : Fin 6) : |x i| ≤ 1 := abs_le.mpr (hx i)
    have hd_le (i : Fin 6) : |y i - x i| ≤ ‖y - x‖ := PiLp.norm_apply_le (y - x) i
    have hy_le (i : Fin 6) : |y i| ≤ 11 / 10 := (show y i = (y i - x i) + x i by ring) ▸
      (abs_add_le _ _).trans (by linarith [hd_le i, hx_le i])
    have hmul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hA : 0 ≤ A) : |a * b| ≤ A * B :=
      (abs_mul a b).symm ▸ mul_le_mul ha hb (abs_nonneg _) hA
    let P (j : Fin 6) := y j * ((1 - v 0) * y 1 + y 4) - x j * ((1 - v 0) * x 1 + x 4)
    let Q (j : Fin 6) := y j * noncompliantPop y - x j * noncompliantPop x
    let D (k : Fin 6) :=
      behavioralSIRDrift 1 1 1 1 0 1 y v k - behavioralSIRDrift 1 1 1 1 0 1 x v k
    have hP (j : Fin 6) : |P j| ≤ 5 * ‖y - x‖ := by
      rw [show P j = (y j - x j) * ((1 - v 0) * y 1 + y 4) +
        x j * ((1 - v 0) * (y 1 - x 1) + (y 4 - x 4)) by dsimp [P]; ring]
      have hyI : |(1 - v 0) * y 1 + y 4| ≤ 22 / 10 := ((abs_add_le _ _).trans (add_le_add
        ((hmul hv0 (hy_le 1) zero_le_one).trans_eq (one_mul _)) (hy_le 4))).trans (by norm_num)
      have hdI : |(1 - v 0) * (y 1 - x 1) + (y 4 - x 4)| ≤ 2 * ‖y - x‖ :=
        ((abs_add_le _ _).trans (add_le_add ((hmul hv0 (hd_le 1) zero_le_one).trans_eq
          (one_mul _)) (hd_le 4))).trans (by linarith)
      linarith [(abs_add_le _ _).trans (add_le_add (hmul (hd_le j) hyI (norm_nonneg _))
        (hmul (hx_le j) hdI zero_le_one)), norm_nonneg (y - x)]
    have hPv : |(1 - v 0) * P 0| ≤ 5 * ‖y - x‖ :=
      (hmul hv0 (hP 0) zero_le_one).trans_eq (one_mul _)
    have hQ (j : Fin 6) : |Q j| ≤ 7 * ‖y - x‖ := by
      rw [show Q j = (y j - x j) * noncompliantPop y + x j * ((y 3 - x 3) + (y 4 - x 4) +
        (y 5 - x 5)) by dsimp [Q]; simp only [noncompliantPop_def]; ring]
      have hyN : |noncompliantPop y| ≤ 33 / 10 := by
        rw [noncompliantPop_def]; exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
          le_rfl)).trans (by linarith [hy_le 3, hy_le 4, hy_le 5])
      have hdN : |(y 3 - x 3) + (y 4 - x 4) + (y 5 - x 5)| ≤ 3 * ‖y - x‖ := ((abs_add_le _ _).trans
        (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith [hd_le 3, hd_le 4, hd_le 5])
      linarith [(abs_add_le _ _).trans (add_le_add (hmul (hd_le j) hyN (norm_nonneg _))
        (hmul (hx_le j) hdN zero_le_one)), norm_nonneg (y - x)]
    have hQv (j : Fin 6) : |(1 - v 2) * Q j| ≤ 7 * ‖y - x‖ :=
      (hmul hv2 (hQ j) zero_le_one).trans_eq (one_mul _)
    have htri {a b c : ℝ} (ha : |a| ≤ 5 * ‖y - x‖) (hb : |b| ≤ 7 * ‖y - x‖)
        (hc : |c| ≤ 4 * ‖y - x‖) : |a + b + c| ≤ 16 * ‖y - x‖ :=
      ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
    have hnn : 0 ≤ ‖y - x‖ := norm_nonneg (y - x)
    have hcoord : ∀ k : Fin 6, |D k| ≤ 16 * ‖y - x‖
      | 0 => (show D 0 = -((1 - v 0) * P 0) + -((1 - v 2) * Q 0) +
          (v 3 * (y 3 - x 3) - (y 0 - x 0)) by dsimp [D, P, Q]; simp; ring) ▸ htri
          (by simpa using hPv) (by simpa using hQv 0)
          ((abs_sub _ _).trans (by linarith [hmul hv3a (hd_le 3) zero_le_one, hd_le 0, hnn]))
      | 1 => (show D 1 = (1 - v 0) * P 0 + -((1 - v 2) * Q 1) +
          (v 3 * (y 4 - x 4) - (2 + v 1) * (y 1 - x 1)) by dsimp [D, P, Q]; simp; ring) ▸ htri
          hPv (by simpa using hQv 1) ((abs_sub _ _).trans (by
            linarith [hmul hv3a (hd_le 4) zero_le_one, hmul hv1b (hd_le 1) (by norm_num)]))
      | 2 => (show D 2 = (1 + v 1) * (y 1 - x 1) + -((1 - v 2) * Q 2) +
          (v 3 * (y 5 - x 5) - (y 2 - x 2)) by dsimp [D, Q]; simp; ring) ▸ htri
          ((hmul hv1a (hd_le 1) (by norm_num)).trans (by linarith [hnn]))
          (by simpa using hQv 2)
          ((abs_sub _ _).trans (by linarith [hmul hv3a (hd_le 5) zero_le_one, hd_le 2, hnn]))
      | 3 => (show D 3 = -(P 3) + (1 - v 2) * Q 0 + -((1 + v 3) * (y 3 - x 3)) by
          dsimp [D, P, Q]; simp; ring) ▸ htri (by simpa using hP 3) (hQv 0)
          (by rw [abs_neg]; exact (hmul hv3b (hd_le 3) (by norm_num)).trans (by linarith [hnn]))
      | 4 => (show D 4 = P 3 + (1 - v 2) * Q 1 + -((2 + v 3) * (y 4 - x 4)) by
          dsimp [D, P, Q]; simp; ring) ▸ htri (hP 3) (hQv 1)
          (by rw [abs_neg]; exact (hmul hv3c (hd_le 4) (by norm_num)).trans (by linarith [hnn]))
      | 5 => (show D 5 = (y 4 - x 4) + (1 - v 2) * Q 2 + -((1 + v 3) * (y 5 - x 5)) by
          dsimp [D, Q]; simp; ring) ▸ htri (by linarith [hd_le 4, hnn]) (hQv 2)
          (by rw [abs_neg]; exact (hmul hv3b (hd_le 5) (by norm_num)).trans (by linarith [hnn]))
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ ↦
      (sq_abs (D k)).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2)
    simp only [D, ← PiLp.sub_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum; norm_cast at hsum; nlinarith [sq_nonneg ‖y - x‖]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
  by_cases hh : h = 0; · subst hh; simp
  · have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
    have hs : HasDerivAt (fun t : ℝ ↦ x + t • h) h 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
    have hf : HasFDerivAt (fun z ↦ behavioralSIRDrift 1 1 1 1 0 1 z v)
        (behavioralSIRStateFDeriv 1 1 1 1 0 1 x v) ((fun t : ℝ ↦ x + t • h) 0) := by
      simpa using hasFDerivAt_behavioralSIRDrift_state 1 1 1 1 0 1 x v
    refine le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp (hf.comp_hasDerivAt 0 hs)).norm.mono_left
      (nhdsWithin_mono 0 fun _ (ht : _ ∈ Ioi 0) ↦ ht.ne')) (mem_of_superset (Ioo_mem_nhdsGT
      (by positivity : (0 : ℝ) < 1 / (10 * ‖h‖))) fun t ht ↦ ?_)
    have hbd : ‖(x + t • h) - x‖ ≤ 1 / 10 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      exact (mul_le_mul_of_nonneg_right ht.2.le hpos.le).trans (le_of_eq (by field_simp))
    change ‖slope (fun s ↦ behavioralSIRDrift 1 1 1 1 0 1 (x + s • h) v) 0 t‖ ≤ 40 * ‖h‖
    rw [slope_def_module, sub_zero, zero_smul, add_zero, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr ht.1.le)]
    refine (mul_le_mul_of_nonneg_left (hlip _ hbd) (inv_nonneg.mpr ht.1.le)).trans_eq ?_
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]; field_simp [ht.1.ne']

private lemma errata_quad_min {a b M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    let w := (Set.projIcc 0 M hM (-b / (2 * a)) : ℝ)
    w ∈ Icc 0 M ∧ ∀ z ∈ Icc 0 M, a * w ^ 2 + b * w ≤ a * z ^ 2 + b * z := by
  intro w; refine ⟨(Set.projIcc 0 M hM (-b / (2 * a))).2, fun z hz ↦ ?_⟩
  let m : ℝ := -b / (2 * a); have hb : b = -2 * a * m := by dsimp [m]; field_simp [ha.ne']
  rcases le_or_gt m 0 with hm0 | hm0
  · rw [show w = 0 from congrArg Subtype.val (Set.projIcc_of_le_left hM hm0), hb]
    nlinarith [hz.1, mul_nonneg (mul_nonneg ha.le (neg_nonneg.mpr hm0)) hz.1]
  · rcases le_or_gt m M with hmM | hmM
    · rw [show w = m from congrArg Subtype.val (Set.projIcc_of_mem hM ⟨hm0.le, hmM⟩), hb]
      nlinarith [sq_nonneg (z - m), ha.le]
    · rw [show w = M from congrArg Subtype.val (Set.projIcc_of_right_le hM hmM.le), hb]
      nlinarith [mul_nonneg ha.le (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hz.2)
        (by linarith [hz.2, hmM] : z + M - 2 * m ≤ 0))]

private noncomputable def errataMax (i : Fin 4) : ℝ := if i = 0 ∨ i = 2 then 1 / 2 else 1
private lemma errataMax_nonneg (i : Fin 4) : 0 ≤ errataMax i := by fin_cases i <;> simp [errataMax]
private noncomputable def errataAuxA (ε : ℝ) (x p : EuclideanSpace ℝ (Fin 6)) (i : Fin 4) : ℝ :=
  if i = 0 then x 0 * x 1 * (p 1 - p 0) + 1 / 2 + ε else 1 / 2 + ε
private noncomputable def errataAuxB0 (x p : EuclideanSpace ℝ (Fin 6)) : Fin 4 → ℝ
  | 0 => x 0 * (2 * x 1 + x 4) * (p 0 - p 1) + x 3 * x 1 * (p 3 - p 4) + 1
  | 1 => (p 2 - p 1) * x 1 + 1
  | 2 => noncompliantPop x * (x 0 * (p 0 - p 3) + x 1 * (p 1 - p 4) + x 2 * (p 2 - p 5)) + 1
  | 3 => x 3 * (p 0 - p 3) + x 4 * (p 1 - p 4) + x 5 * (p 2 - p 5) + 1
private noncomputable def errataAuxB (ε : ℝ) (x p : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) (i : Fin 4) : ℝ := errataAuxB0 x p i - 2 * ε * u i
private noncomputable def errataSQHUpdate (ε : ℝ) (x p : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 fun i ↦ (Set.projIcc 0 (errataMax i) (errataMax_nonneg i)
    (-errataAuxB ε x p u i / (2 * errataAuxA ε x p i)) : ℝ)

private lemma errataSQHUpdate_mem (ε : ℝ) (x p : EuclideanSpace ℝ (Fin 6))
    (u : EuclideanSpace ℝ (Fin 4)) : errataSQHUpdate ε x p u ∈ errBox :=
  mem_admissibleControlBox_iff.mpr ⟨(Set.projIcc 0 (errataMax 0) (errataMax_nonneg 0) _).2,
    (Set.projIcc 0 (errataMax 1) (errataMax_nonneg 1) _).2,
    (Set.projIcc 0 (errataMax 2) (errataMax_nonneg 2) _).2,
    (Set.projIcc 0 (errataMax 3) (errataMax_nonneg 3) _).2⟩

private lemma errata_aux_cont {T : ℝ} (ε : ℝ) {x p : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hx : ContinuousOn x (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T)) (i : Fin 4) :
    ContinuousOn (fun t ↦ errataAuxA ε (x t) (p t) i) (Icc 0 T) ∧
      ContinuousOn (fun t ↦ errataAuxB0 (x t) (p t) i) (Icc 0 T) := by
  have hcA : Continuous (fun q : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6) ↦
      errataAuxA ε q.1 q.2 i) := by dsimp only [errataAuxA]; split_ifs <;> fun_prop
  have hcB : Continuous (fun q : EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 6) ↦
      errataAuxB0 q.1 q.2 i) := by
    fin_cases i <;> simp only [errataAuxB0, noncompliantPop_def] <;> fun_prop
  exact ⟨hcA.comp_continuousOn (hx.prodMk hp), hcB.comp_continuousOn (hx.prodMk hp)⟩

private lemma errata_auxA_pos {ε : ℝ} (hε : 0 < ε) {x p : EuclideanSpace ℝ (Fin 6)}
    (hA0 : 0 < errataAuxA ε x p 0) (i : Fin 4) : 0 < errataAuxA ε x p i :=
  if hi : i = 0 then hi ▸ hA0 else by simp [errataAuxA, hi]; linarith

private lemma aestronglyMeasurable_errataSQHUpdate {T : ℝ} (ε : ℝ)
    {x p : ℝ → EuclideanSpace ℝ (Fin 6)} (hx : ContinuousOn x (Icc 0 T))
    (hp : ContinuousOn p (Icc 0 T)) {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    AEStronglyMeasurable (fun t ↦ errataSQHUpdate ε (x t) (p t) (u t))
      (volume.restrict (Icc 0 T)) := by
  rw [show (fun t ↦ errataSQHUpdate ε (x t) (p t) (u t)) = fun t ↦
      ∑ i : Fin 4, (errataSQHUpdate ε (x t) (p t) (u t) i) • EuclideanSpace.single i (1 : ℝ) by
    ext t j; simp [EuclideanSpace.single, Pi.single_apply]]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦
    AEStronglyMeasurable.smul_const ?_ _
  obtain ⟨hA, hB0⟩ := errata_aux_cont ε hx hp i
  have hB : AEMeasurable (fun t ↦ -errataAuxB ε (x t) (p t) (u t) i)
      (volume.restrict (Icc 0 T)) := (((hB0.aestronglyMeasurable measurableSet_Icc).sub
    (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hu).const_mul
      (2 * ε))).neg).aemeasurable
  have hA_meas : AEMeasurable (fun t ↦ 2 * errataAuxA ε (x t) (p t) i)
      (volume.restrict (Icc 0 T)) :=
    ((continuousOn_const.mul hA).aestronglyMeasurable measurableSet_Icc).aemeasurable
  exact ((continuous_subtype_val.comp
    (continuous_projIcc (h := errataMax_nonneg i))).measurable.comp_aemeasurable
    (hB.div hA_meas)).aestronglyMeasurable

private lemma errataAuxH_eq {ε : ℝ} {x p : EuclideanSpace ℝ (Fin 6)}
    {u w : EuclideanSpace ℝ (Fin 4)} (hw : w ∈ errBox) :
    auxHamiltonian 1 1 1 1 0 1 errR errL ε x p u w =
      auxHamiltonian 1 1 1 1 0 1 errR errL ε x p u 0 +
        ∑ i : Fin 4, (errataAuxA ε x p i * (w i) ^ 2 + errataAuxB ε x p u i * (w i)) := by
  have hw_nn := mem_admissibleControlBox_iff.mp hw
  simp only [auxHamiltonian_apply, PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_six, errataAuxA, errataAuxB, errataAuxB0, behavioralSIRDrift_apply_0,
    behavioralSIRDrift_apply_1, behavioralSIRDrift_apply_2, behavioralSIRDrift_apply_3,
    behavioralSIRDrift_apply_4, behavioralSIRDrift_apply_5, PiLp.sub_apply, PiLp.zero_apply]
  dsimp only [errL, errR]; simp_rw [Fin.sum_univ_four]
  norm_num [abs_of_nonneg hw_nn.1.1, abs_of_nonneg hw_nn.2.1.1,
    abs_of_nonneg hw_nn.2.2.1.1, abs_of_nonneg hw_nn.2.2.2.1]; ring

private lemma errataSQHUpdate_isMinOn {ε : ℝ} (hε : 0 < ε) {x p : EuclideanSpace ℝ (Fin 6)}
    (hA0 : 0 < errataAuxA ε x p 0) (u : EuclideanSpace ℝ (Fin 4)) :
    IsMinOn (auxHamiltonian 1 1 1 1 0 1 errR errL ε x p u)
      errBox (errataSQHUpdate ε x p u) := fun w hw ↦ by
  change auxHamiltonian 1 1 1 1 0 1 errR errL ε x p u (errataSQHUpdate ε x p u) ≤
    auxHamiltonian 1 1 1 1 0 1 errR errL ε x p u w
  rw [errataAuxH_eq (errataSQHUpdate_mem ε x p u), errataAuxH_eq hw]
  refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) _
  have hmem := mem_admissibleControlBox_iff.mp hw
  refine (errata_quad_min (errata_auxA_pos hε hA0 i) (errataMax_nonneg i)).2 (w i) ?_
  match i with
  | 0 => simpa [errataMax] using hmem.1 | 1 => simpa [errataMax] using hmem.2.1
  | 2 => simpa [errataMax] using hmem.2.2.1 | 3 => simpa [errataMax] using hmem.2.2.2

private lemma err_state_coord1_ge {u : ℝ → EuclideanSpace ℝ (Fin 4)} (hu : errMeas u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 1000)) : 9 / 10 ≤ errState u t 1 := by
  obtain ⟨hx_sol, hx_nn, _, hx_tot⟩ := errSol hu
  have hiv_int : IntegrableOn (fun s ↦ behavioralSIRDrift 1 1 1 1 0 1 (errState u s) (u s))
      (Icc 0 t) := (hx_sol.integrableOn_drift hu).mono_set (Icc_subset_Icc_right ht.2)
  have hiv : IntervalIntegrable (fun s ↦ behavioralSIRDrift 1 1 1 1 0 1 (errState u s) (u s))
      volume 0 t := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hiv_int
  let e1 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hcomm := e1.intervalIntegral_comp_comm hiv
  have h1 : errState u t 1 =
      1 + ∫ s in (0 : ℝ)..t, behavioralSIRDrift 1 1 1 1 0 1 (errState u s) (u s) 1 := by
    have hmap := congrArg e1 (hx_sol.eq_add_intervalIntegral hu t ht)
    rw [map_add, ← hcomm] at hmap
    simpa [e1, errX0] using hmap
  have hae : (fun _ : ℝ ↦ (-4 : ℝ)) ≤ᵐ[volume.restrict (Icc 0 t)]
      fun s ↦ behavioralSIRDrift 1 1 1 1 0 1 (errState u s) (u s) 1 := by
    have hsub : volume.restrict (Icc (0 : ℝ) t) ≤ volume.restrict (Icc 0 (1 / 1000)) :=
      Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl
    filter_upwards [ae_mono hsub (ae_restrict_mem measurableSet_Icc), ae_mono hsub hu.ae_mem]
      with s hs hus
    have hx_le (j : Fin 6) : errState u s j ≤ 1 := (coord_le_totalPop (hx_nn s hs) j).trans
      ((hx_tot s hs).trans (by simp [totalPop_eq_sum_coords]))
    have hx_0 (j : Fin 6) : 0 ≤ errState u s j := hx_nn s hs j
    have hn_le : noncompliantPop (errState u s) ≤ 1 := by
      have htot := hx_tot s hs
      rw [totalPop_eq_sum_coords, totalPop_eq_sum_coords] at htot
      rw [noncompliantPop_def]
      norm_num [errX0] at htot
      linarith [hx_0 0, hx_0 1, hx_0 2]
    have hvb := mem_admissibleControlBox_iff.mp hus
    rw [behavioralSIRDrift_apply_1]
    have ht1 : 0 ≤ 1 * (1 - u s 0) * errState u s 0 *
        ((1 - u s 0) * errState u s 1 + errState u s 4) :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_one (sub_nonneg.mpr (by linarith [hvb.1.2])))
        (hx_0 0)) (add_nonneg (mul_nonneg (sub_nonneg.mpr (by linarith [hvb.1.2])) (hx_0 1))
          (hx_0 4))
    have ht2 : (1 + u s 1) * errState u s 1 ≤ 2 := by
      nlinarith [hvb.2.1.1, hvb.2.1.2, hx_0 1, hx_le 1]
    have ht3 : (1 - u s 2) * errState u s 1 * noncompliantPop (errState u s) ≤ 1 := by
      have h12 : 0 ≤ (1 - u s 2) * errState u s 1 :=
        mul_nonneg (sub_nonneg.mpr (by linarith [hvb.2.2.1.2])) (hx_0 1)
      have h12' : (1 - u s 2) * errState u s 1 ≤ 1 := by
        nlinarith [hvb.2.2.1.1, hvb.2.2.1.2, hx_0 1, hx_le 1]
      nlinarith [noncompliantPop_nonneg (hx_nn s hs)]
    have ht4 : 0 ≤ u s 3 * errState u s 4 := mul_nonneg hvb.2.2.2.1 (hx_0 4)
    linarith [hx_le 1]
  have he1_iv : IntervalIntegrable
      (fun s ↦ behavioralSIRDrift 1 1 1 1 0 1 (errState u s) (u s) 1) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (e1.integrable_comp hiv_int)
  have hint_le := intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const
    he1_iv hae
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  linarith [ht.2]

private lemma err_costate_bounds {u : ℝ → EuclideanSpace ℝ (Fin 4)} (hu : errMeas u) :
    (∀ s ∈ Icc (0 : ℝ) (1 / 1000), ‖errCostate u s‖ ≤ 13) ∧
    (∀ t ∈ Icc (0 : ℝ) (1 / 4000), 4 ≤ errCostate u t 1 - errCostate u t 2) ∧
    (∀ t ∈ Icc (9 / 10000) (1 / 1000), errCostate u t 1 - errCostate u t 2 ≤ 91 / 100) := by
  let x := errState u; let p := errCostate u
  obtain ⟨hx_sol, hx_nn, _, hx_tot⟩ := errSol hu
  have hx_box (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 1000)) : x s ∈ ODE.boxCube (Fin 6) (-1) 1 :=
    fun i ↦ ⟨by linarith [hx_nn s hs i], (coord_le_totalPop (hx_nn s hs) i).trans
      ((hx_tot s hs).trans (by simp [totalPop_eq_sum_coords]))⟩
  have hgrad : Continuous errGradR := continuous_const
  have hp_sol := isBehavioralCostateSol_costateSol 1 1 1 1 0 1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    hgrad hx_sol.continuousOn hu
  let adj : ℝ → EuclideanSpace ℝ (Fin 6) :=
    fun s ↦ (behavioralSIRStateFDeriv 1 1 1 1 0 1 (x s) (u s)).adjoint (p s)
  have hadj_int : IntegrableOn adj (Icc 0 (1 / 1000)) := by
    have hf := ODE.isCaratheodoryLipschitzOn_neg_adjoint (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      (aestronglyMeasurable_behavioralSIRStateFDeriv 1 1 1 1 0 1
        (hx_sol.continuousOn.aestronglyMeasurable measurableSet_Icc) hu.aestronglyMeasurable)
      (integrableOn_norm_stateFDeriv hx_sol.continuousOn hu)
      (integrableOn_zero : IntegrableOn (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 6)))
        (Icc 0 (1 / 1000)))
    exact (hf.integrableOn_comp hp_sol.continuousOn).neg.congr_fun
      (fun _ _ ↦ by dsimp only [adj, x, p, errCostate, Pi.neg_apply]; rw [sub_zero, neg_neg])
      measurableSet_Icc
  have hp_gron (r : ℝ) (hr : r ∈ Icc (0 : ℝ) (1 / 1000)) :
      ‖p r‖ ≤ 12 + ∫ s in r..(1 / 1000), 40 * ‖p s‖ := by
    rw [show p r = ∫ s in r..(1 / 1000), (adj s + errGradR (x s)) from
      hp_sol.eq_intervalIntegral hx_sol.continuousOn hu hgrad r hr]
    have hp_iv : IntervalIntegrable (fun s ↦ 40 * ‖p s‖) volume r (1 / 1000) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hr.2).mpr
        ((hp_sol.continuousOn.norm.const_mul 40).integrableOn_Icc.mono_set
          (Icc_subset_Icc_left hr.1))
    have hgrad_norm (y : EuclideanSpace ℝ (Fin 6)) : ‖errGradR y‖ ≤ 12000 := by
      rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_six]
      norm_num
    have hpt : ∀ᵐ s ∂volume, s ∈ Ioc r (1 / 1000) →
        ‖adj s + errGradR (x s)‖ ≤ 40 * ‖p s‖ + 12000 := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.ae_mem] with s hus hs
      have hsT : s ∈ Icc (0 : ℝ) (1 / 1000) := ⟨hr.1.trans hs.1.le, hs.2⟩
      refine (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
        (hgrad_norm (x s)))
      rw [LinearIsometryEquiv.norm_map]
      exact mul_le_mul_of_nonneg_right (norm_stateFDeriv_le_40 (hx_box s hsT) (hus hsT))
        (norm_nonneg _)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le hr.2 hpt
      (hp_iv.add intervalIntegrable_const)
    rw [intervalIntegral.integral_add hp_iv intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at h1; nlinarith [hr.1]
  have hp_bound (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (1 / 1000)) : ‖p s‖ ≤ 13 := by
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1_right
      hp_sol.continuousOn.norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ by norm_num) hp_gron s hs
    rw [intervalIntegral.integral_const, smul_eq_mul] at hgr
    have hmul := mul_le_mul_of_nonneg_left (Real.exp_neg _ ▸ Real.add_one_le_exp
      (-((1 / 1000 - s) * 40))) (Real.exp_pos ((1 / 1000 - s) * 40)).le
    rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at hmul
    nlinarith [hs.1, hs.2, Real.exp_pos ((1 / 1000 - s) * 40)]
  have hnorm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) (1 / 1000)) :
      ‖p t - (1 / 1000 - t) • errGradR errX0‖ ≤ 520 * (1 / 1000 - t) := by
    have hpt : p t = ∫ s in t..(1 / 1000), (adj s + errGradR errX0) :=
      hp_sol.eq_intervalIntegral hx_sol.continuousOn hu hgrad t ht
    have hadj_iv : IntervalIntegrable adj volume t (1 / 1000) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
        (hadj_int.mono_set (Icc_subset_Icc_left ht.1))
    rw [intervalIntegral.integral_add hadj_iv intervalIntegrable_const,
      intervalIntegral.integral_const] at hpt
    have hsub : p t - (1 / 1000 - t) • errGradR errX0 = ∫ s in t..(1 / 1000), adj s := by
      rw [hpt, add_sub_cancel_right]
    rw [hsub]
    have hae520 : ∀ᵐ s ∂volume, s ∈ Ioc t (1 / 1000) → ‖adj s‖ ≤ 520 := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu.ae_mem] with s hus hs
      have hsT : s ∈ Icc (0 : ℝ) (1 / 1000) := ⟨ht.1.trans hs.1.le, hs.2⟩
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      exact (mul_le_mul (norm_stateFDeriv_le_40 (hx_box s hsT) (hus hsT))
        (hp_bound s hsT) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have hle := intervalIntegral.norm_integral_le_of_norm_le ht.2 hae520 intervalIntegrable_const
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith [ht.2]
  refine ⟨hp_bound, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have htT : t ∈ Icc (0 : ℝ) (1 / 1000) := ⟨ht.1, ht.2.trans (by norm_num)⟩
    have h1 := (abs_le.mp ((PiLp.norm_apply_le (p t - (1 / 1000 - t) • errGradR errX0) 1).trans
      (hnorm t htT))).1
    have h2 := (abs_le.mp ((PiLp.norm_apply_le (p t - (1 / 1000 - t) • errGradR errX0) 2).trans
      (hnorm t htT))).2
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2
    norm_num [errGradR] at h1 h2
    change 4 ≤ p t 1 - p t 2; linarith [ht.2]
  · have htT : t ∈ Icc (0 : ℝ) (1 / 1000) := ⟨(by norm_num : (0 : ℝ) ≤ 9 / 10000).trans ht.1, ht.2⟩
    have h1 := (abs_le.mp ((PiLp.norm_apply_le (p t - (1 / 1000 - t) • errGradR errX0) 1).trans
      (hnorm t htT))).2
    have h2 := (abs_le.mp ((PiLp.norm_apply_le (p t - (1 / 1000 - t) • errGradR errX0) 2).trans
      (hnorm t htT))).1
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2
    norm_num [errGradR] at h1 h2
    change p t 1 - p t 2 ≤ 91 / 100; linarith [ht.1]

private noncomputable abbrev errSQHStep (ε : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin 4)) :
    ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ errataSQHUpdate ε (errState u t) (errCostate u t) (u t)

private abbrev errStepIsMin (ε : ℝ) (u w : ℝ → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∀ t ∈ Icc 0 (1 / 1000), IsMinOn (auxHamiltonian 1 1 1 1 0 1 errR errL ε
    (errState u t) (errCostate u t) (u t)) errBox (w t)

private abbrev errCostDiffBd (c_JH : ℝ) : Prop :=
  ∀ {u v : ℝ → EuclideanSpace ℝ (Fin 4)}, errMeas u → errMeas v →
    IntegrableOn (fun t ↦ errL (u t)) (Icc 0 (1 / 1000)) →
    IntegrableOn (fun t ↦ errL (v t)) (Icc 0 (1 / 1000)) →
    costFunctional errR errL (1 / 1000) (errState v) v -
      costFunctional errR errL (1 / 1000) (errState u) u ≤
      (∫ t in (0 : ℝ)..(1 / 1000),
        (behavioralHamiltonian 1 1 1 1 0 1 errR errL (errState u t) (errCostate u t) (v t) -
        behavioralHamiltonian 1 1 1 1 0 1 errR errL (errState u t) (errCostate u t) (u t))) +
      c_JH * ∫ t in (0 : ℝ)..(1 / 1000), ‖u t - v t‖ ^ 2

private lemma err_sqh_step_L2_pos {M ε : ℝ} (hM1 : M < 1) (hε : 0 < ε)
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} (hu : u ∈ errUad M) :
    0 < ∫ t in (0 : ℝ)..(1 / 1000), ‖errSQHStep ε u t - u t‖ ^ 2 := by
  have hu_meas : errMeas u := (mem_admissibleControls_iff.mp hu).2.1
  obtain ⟨hx_sol, hx_nn, _, hx_tot⟩ := errSol hu_meas
  have hp_sol := isBehavioralCostateSol_costateSol 1 1 1 1 0 1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    (continuous_const : Continuous errGradR) hx_sol.continuousOn hu_meas
  have hu_step : errMeas (errSQHStep ε u) := isMeasurableAdmissibleControl_iff.mpr
    ⟨aestronglyMeasurable_errataSQHUpdate ε hx_sol.continuousOn hp_sol.continuousOn
      hu_meas.aestronglyMeasurable, Eventually.of_forall fun _ ↦ errataSQHUpdate_mem _ _ _ _⟩
  by_contra hnot
  have hint0 : ∫ t in (0 : ℝ)..(1 / 1000), ‖errSQHStep ε u t - u t‖ ^ 2 = 0 :=
    le_antisymm (not_lt.mp hnot)
      (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
  have hiv : IntervalIntegrable (fun t ↦ ‖errSQHStep ε u t - u t‖ ^ 2) volume 0 (1 / 1000) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mpr
      (((hu_step.memLp 2).sub (hu_meas.memLp 2)).integrable_norm_pow two_ne_zero)
  have hzero_ae :
      (fun t ↦ ‖errSQHStep ε u t - u t‖ ^ 2) =ᵐ[volume.restrict (Icc 0 (1 / 1000))] 0 := by
    have hiff := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ sq_nonneg _) hiv).mp hint0
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact ae_mono (Measure.restrict_mono subset_union_left le_rfl) hiff
  have hae_step : errSQHStep ε u =ᵐ[volume.restrict (Icc 0 (1 / 1000))] u := by
    filter_upwards [hzero_ae] with t ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ht))
  obtain ⟨uRep, huRep_ae, -, huRep_var⟩ :=
    exists_bv_rep_of_mem_admissibleControls (by norm_num : (0 : ℝ) < 1 / 1000) hu
  have hgood : ∀ᵐ t ∂volume.restrict (Icc 0 (1 / 1000)),
      errSQHStep ε u t = u t ∧ u t = uRep t ∧ u t ∈ errBox :=
    hae_step.and (huRep_ae.symm.and hu_meas.ae_mem)
  have hne_Ioo {a b : ℝ} (hab : a < b) : (ae (volume.restrict (Ioo a b))).NeBot :=
    ae_neBot.mpr fun hz ↦ by
      have hvol : volume (Ioo a b) = 0 := by
        simpa [Measure.restrict_apply_univ] using congrArg (fun m ↦ m univ) hz
      rw [Real.volume_Ioo] at hvol
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol
  have hsub1 : volume.restrict (Ioo (0 : ℝ) (1 / 4000)) ≤ volume.restrict (Icc 0 (1 / 1000)) :=
    Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))) le_rfl
  have hne1 := hne_Ioo (by norm_num : (0 : ℝ) < 1 / 4000)
  obtain ⟨t₁, ht₁_Ioo, h1_step, h1_rep, h1_box⟩ := @Filter.Eventually.exists _ _ _ hne1
    ((ae_restrict_mem measurableSet_Ioo).and (ae_mono hsub1 hgood))
  have hsub2 :
      volume.restrict (Ioo (9 / 10000 : ℝ) (1 / 1000)) ≤ volume.restrict (Icc 0 (1 / 1000)) :=
    Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))) le_rfl
  have hne2 := hne_Ioo (by norm_num : (9 / 10000 : ℝ) < 1 / 1000)
  obtain ⟨t₂, ht₂_Ioo, h2_step, h2_rep, h2_box⟩ := @Filter.Eventually.exists _ _ _ hne2
    ((ae_restrict_mem measurableSet_Ioo).and (ae_mono hsub2 hgood))
  obtain ⟨_, hp_lo, hp_hi⟩ := err_costate_bounds hu_meas
  have ht₁_Icc : t₁ ∈ Icc (0 : ℝ) (1 / 1000) := ⟨ht₁_Ioo.1.le, ht₁_Ioo.2.le.trans (by norm_num)⟩
  have ht₂_Icc : t₂ ∈ Icc (0 : ℝ) (1 / 1000) :=
    ⟨(by norm_num : (0 : ℝ) ≤ 9 / 10000).trans ht₂_Ioo.1.le, ht₂_Ioo.2.le⟩
  have hm1 : errataMax 1 = 1 := by simp [errataMax]
  have huRep1 : uRep t₁ 1 = 1 := by
    have hx1 := err_state_coord1_ge hu_meas ht₁_Icc
    have hp12 := hp_lo t₁ ⟨ht₁_Ioo.1.le, ht₁_Ioo.2.le⟩
    have hu1_box := (mem_admissibleControlBox_iff.mp h1_box).2.1
    let m₁ := -errataAuxB ε (errState u t₁) (errCostate u t₁) (u t₁) 1 /
      (2 * errataAuxA ε (errState u t₁) (errCostate u t₁) 1)
    have hA1 : errataAuxA ε (errState u t₁) (errCostate u t₁) 1 = 1 / 2 + ε := by simp [errataAuxA]
    have hB1 : errataAuxB ε (errState u t₁) (errCostate u t₁) (u t₁) 1 =
        (errCostate u t₁ 2 - errCostate u t₁ 1) * errState u t₁ 1 + 1 - 2 * ε * u t₁ 1 := by
      simp [errataAuxB, errataAuxB0]
    have hm_gt : u t₁ 1 < m₁ := by
      have hden : 0 < 1 + 2 * ε := by linarith
      have hnum : (1 + 2 * ε) * u t₁ 1 < (1 + 2 * ε) * m₁ := by
        have hm_eq : (1 + 2 * ε) * m₁ =
            (errCostate u t₁ 1 - errCostate u t₁ 2) * errState u t₁ 1 - 1 + 2 * ε * u t₁ 1 := by
          dsimp only [m₁]; rw [hA1, hB1]; field_simp [hden.ne']; ring
        rw [hm_eq]; nlinarith [hu1_box.2]
      by_contra hle
      have := mul_le_mul_of_nonneg_left (not_lt.mp hle) hden.le; linarith
    have hproj := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) h1_step
    change (Set.projIcc 0 (errataMax 1) (errataMax_nonneg 1) m₁ : ℝ) = u t₁ 1 at hproj
    have hu_eq : u t₁ 1 = 1 := by
      rcases le_or_gt m₁ 1 with hm_le | hm_gt1
      · have hproj' : (Set.projIcc 0 (errataMax 1) (errataMax_nonneg 1) m₁ : ℝ) = m₁ :=
          congrArg Subtype.val (Set.projIcc_of_mem (errataMax_nonneg 1)
            ⟨hu1_box.1.trans hm_gt.le, hm_le.trans_eq hm1.symm⟩)
        rw [hproj'] at hproj; linarith
      · have hproj' : (Set.projIcc 0 (errataMax 1) (errataMax_nonneg 1) m₁ : ℝ) = errataMax 1 :=
          congrArg Subtype.val
            (Set.projIcc_of_right_le (errataMax_nonneg 1) (hm1.trans_le hm_gt1.le))
        rw [hproj', hm1] at hproj; exact hproj.symm
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) h1_rep).symm.trans hu_eq
  have huRep2 : uRep t₂ 1 = 0 := by
    have hx_0 : 0 ≤ errState u t₂ 1 := hx_nn t₂ ht₂_Icc 1
    have hx_1 : errState u t₂ 1 ≤ 1 := (coord_le_totalPop (hx_nn t₂ ht₂_Icc) 1).trans
      ((hx_tot t₂ ht₂_Icc).trans (by simp [totalPop_eq_sum_coords]))
    have hp12 := hp_hi t₂ ⟨ht₂_Ioo.1.le, ht₂_Ioo.2.le⟩
    have hu2_box := (mem_admissibleControlBox_iff.mp h2_box).2.1
    let m₂ := -errataAuxB ε (errState u t₂) (errCostate u t₂) (u t₂) 1 /
      (2 * errataAuxA ε (errState u t₂) (errCostate u t₂) 1)
    have hA2 : errataAuxA ε (errState u t₂) (errCostate u t₂) 1 = 1 / 2 + ε := by simp [errataAuxA]
    have hB2 : errataAuxB ε (errState u t₂) (errCostate u t₂) (u t₂) 1 =
        (errCostate u t₂ 2 - errCostate u t₂ 1) * errState u t₂ 1 + 1 - 2 * ε * u t₂ 1 := by
      simp [errataAuxB, errataAuxB0]
    have hm_lt : m₂ < u t₂ 1 := by
      have hden : 0 < 1 + 2 * ε := by linarith
      have hnum : (1 + 2 * ε) * m₂ < (1 + 2 * ε) * u t₂ 1 := by
        have hm_eq : (1 + 2 * ε) * m₂ =
            (errCostate u t₂ 1 - errCostate u t₂ 2) * errState u t₂ 1 - 1 + 2 * ε * u t₂ 1 := by
          dsimp only [m₂]; rw [hA2, hB2]; field_simp [hden.ne']; ring
        have hprod : (errCostate u t₂ 1 - errCostate u t₂ 2) * errState u t₂ 1 ≤ 91 / 100 :=
          (mul_le_mul_of_nonneg_right hp12 hx_0).trans (by nlinarith)
        rw [hm_eq]; linarith [hu2_box.1]
      by_contra hle
      have := mul_le_mul_of_nonneg_left (not_lt.mp hle) hden.le; linarith
    have hproj := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) h2_step
    change (Set.projIcc 0 (errataMax 1) (errataMax_nonneg 1) m₂ : ℝ) = u t₂ 1 at hproj
    have hu_eq : u t₂ 1 = 0 := by
      rcases le_or_gt m₂ 0 with hm_le0 | hm_pos
      · have hproj' : (Set.projIcc 0 (errataMax 1) (errataMax_nonneg 1) m₂ : ℝ) = 0 :=
          congrArg Subtype.val (Set.projIcc_of_le_left (errataMax_nonneg 1) hm_le0)
        rw [hproj'] at hproj; exact hproj.symm
      · have hproj' : (Set.projIcc 0 (errataMax 1) (errataMax_nonneg 1) m₂ : ℝ) = m₂ :=
          congrArg Subtype.val (Set.projIcc_of_mem (errataMax_nonneg 1)
            ⟨hm_pos.le, hm_lt.le.trans (hu2_box.2.trans_eq hm1.symm)⟩)
        rw [hproj'] at hproj; linarith
    exact (congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) h2_rep).symm.trans hu_eq
  have hed : (1 : ℝ≥0∞) ≤ ENNReal.ofReal M := by
    calc (1 : ℝ≥0∞) = edist (1 : ℝ) 0 := by rw [edist_dist, Real.dist_eq]; norm_num
      _ = edist (uRep t₁ 1) (uRep t₂ 1) := by rw [huRep1, huRep2]
      _ ≤ eVariationOn (fun t ↦ uRep t 1) (Icc 0 (1 / 1000)) :=
          eVariationOn.edist_le (fun t ↦ uRep t 1) ht₁_Icc ht₂_Icc
      _ ≤ ENNReal.ofReal M := huRep_var 1
  have h1M : (1 : ℝ) ≤ M :=
    (ENNReal.ofReal_le_ofReal_iff (mem_admissibleControls_iff.mp hu).1).mp (by simpa using hed)
  linarith

private lemma err_step_A_pos {P_max : ℝ≥0}
    (hP_max : ∀ {u}, errMeas u → ∀ t ∈ Icc (0 : ℝ) (1 / 1000), ‖errCostate u t‖ ≤ P_max)
    {ε : ℝ} (hε : 2 * (P_max : ℝ) < ε) {u : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hu : errMeas u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 1000)) :
    0 < errataAuxA ε (errState u t) (errCostate u t) 0 := by
  have hx := errSol hu
  have hle (i : Fin 6) : |errState u t i| ≤ 1 := (abs_of_nonneg (hx.2.1 t ht i)).symm ▸
    (coord_le_totalPop (hx.2.1 t ht) i).trans
      ((hx.2.2.2 t ht).trans (by simp [totalPop_eq_sum_coords]))
  have hp (i : Fin 6) : |errCostate u t i| ≤ P_max :=
    (PiLp.norm_apply_le (errCostate u t) i).trans (hP_max hu t ht)
  have h01 : |errState u t 0 * errState u t 1 * (errCostate u t 1 - errCostate u t 0)| ≤
      2 * (P_max : ℝ) := by
    rw [abs_mul, abs_mul]
    linarith [mul_le_mul (mul_le_mul (hle 0) (hle 1) (abs_nonneg _) zero_le_one)
      ((abs_sub _ _).trans (add_le_add (hp 1) (hp 0))) (abs_nonneg _) (by norm_num)]
  simp only [errataAuxA, ite_true]; linarith [(abs_le.mp h01).1]

private lemma err_step_cost_diff {P_max : ℝ≥0} {c_JH ε : ℝ} (hε_pos : 0 < ε)
    (hP_max : ∀ {u}, errMeas u → ∀ t ∈ Icc (0 : ℝ) (1 / 1000), ‖errCostate u t‖ ≤ P_max)
    (hε_P : 2 * (P_max : ℝ) < ε) (hlem41 : errCostDiffBd c_JH)
    (hint_all : ∀ u, errMeas u → IntegrableOn (fun t ↦ errL (u t)) (Icc 0 (1 / 1000)))
    {u : ℝ → EuclideanSpace ℝ (Fin 4)} (hu : errMeas u) :
    errMeas (errSQHStep ε u) ∧ errStepIsMin ε u (errSQHStep ε u) ∧
      errJ (errSQHStep ε u) - errJ u ≤
        (c_JH - ε) * ∫ t in (0 : ℝ)..(1 / 1000), ‖errSQHStep ε u t - u t‖ ^ 2 := by
  have hT : (0 : ℝ) ≤ 1 / 1000 := by norm_num
  have hx := errSol hu; have hgrad : Continuous errGradR := continuous_const
  have hp := isBehavioralCostateSol_costateSol 1 1 1 1 0 1 hT hgrad hx.1.continuousOn hu
  have hu1 : errMeas (errSQHStep ε u) := isMeasurableAdmissibleControl_iff.mpr
    ⟨aestronglyMeasurable_errataSQHUpdate ε hx.1.continuousOn hp.continuousOn
      hu.aestronglyMeasurable, Eventually.of_forall fun _ ↦ errataSQHUpdate_mem _ _ _ _⟩
  have hmin1 : errStepIsMin ε u (errSQHStep ε u) := fun t ht ↦
    errataSQHUpdate_isMinOn hε_pos (err_step_A_pos hP_max hε_P hu ht) (u t)
  refine ⟨hu1, hmin1, ?_⟩
  have h41 := hlem41 hu hu1 (hint_all u hu) (hint_all _ hu1)
  have hae_box : ∀ᵐ t ∂volume.restrict (Icc 0 (1 / 1000)),
      behavioralHamiltonian 1 1 1 1 0 1 errR errL (errState u t) (errCostate u t)
          (errSQHStep ε u t) -
        behavioralHamiltonian 1 1 1 1 0 1 errR errL (errState u t) (errCostate u t) (u t) ≤
      -ε * ‖errSQHStep ε u t - u t‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu.ae_mem] with t ht hut
    exact behavioralHamiltonian_sub_le_of_auxHamiltonian_le (hmin1 t ht hut)
  have hHb {v : ℝ → EuclideanSpace ℝ (Fin 4)} (hv : errMeas v) :
      IntegrableOn (fun t ↦ behavioralHamiltonian 1 1 1 1 0 1 errR errL
        (errState u t) (errCostate u t) (v t)) (Icc 0 (1 / 1000)) := by
    obtain ⟨R₀, hR₀⟩ := isCompact_Icc.bddAbove_image hx.1.continuousOn.norm
    obtain ⟨_, Mf, hMf, _⟩ := exists_lipschitz_bound_behavioralSIRDrift 1 1 1 1 0 1
      (1 / 2) 1 (1 / 2) 1 (max 0 R₀)
    obtain ⟨Mp, hMp⟩ := isCompact_Icc.bddAbove_image hp.continuousOn.norm
    have hfx : IntegrableOn (fun t ↦ inner ℝ (errCostate u t)
        (behavioralSIRDrift 1 1 1 1 0 1 (errState u t) (v t))) (Icc 0 (1 / 1000)) := by
      refine (integrableOn_const (C := (max 0 Mp) * (Mf : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        ((hp.continuousOn.aestronglyMeasurable measurableSet_Icc).inner
          (aestronglyMeasurable_behavioralSIRDrift 1 1 1 1 0 1
            (hx.1.continuousOn.aestronglyMeasurable measurableSet_Icc)
            hv.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hv.ae_mem] with t ht hvt
      exact (norm_inner_le_norm _ _).trans (mul_le_mul ((hMp ⟨t, ht, rfl⟩).trans
        (le_max_right 0 Mp)) (hMf _ (fun i ↦ abs_le.mp ((PiLp.norm_apply_le _ i).trans
        ((hR₀ ⟨t, ht, rfl⟩).trans (le_max_right 0 R₀)))) _ hvt) (norm_nonneg _) (le_max_left 0 Mp))
    simp_rw [behavioralHamiltonian_apply]
    exact (hfx.add ((by fun_prop : Continuous errR).comp_continuousOn
      hx.1.continuousOn).integrableOn_Icc).add (hint_all _ hv)
  have hH_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr ((hHb hu1).sub (hHb hu))
  have hnorm_iv := (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
    (((hu1.memLp 2).sub (hu.memLp 2)).integrable_norm_pow two_ne_zero |>.const_mul (-ε))
  have hint_H := (intervalIntegral.integral_mono_ae_restrict hT hH_iv hnorm_iv hae_box).trans_eq
    (intervalIntegral.integral_const_mul (-ε) _)
  simp only [Pi.sub_apply] at hint_H
  have hsym : (∫ t in (0 : ℝ)..(1 / 1000), ‖u t - errSQHStep ε u t‖ ^ 2) =
      ∫ t in (0 : ℝ)..(1 / 1000), ‖errSQHStep ε u t - u t‖ ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ by rw [norm_sub_rev]
  rw [hsym] at h41
  dsimp only [errState] at *; rw [costFunctional_def, costFunctional_def] at h41
  simp only [reducedCost_apply]; rw [sub_mul]; linarith

private lemma err_sqh_core {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) :
    (∃ uStar ∈ errUad M, IsMinOn errJ (errUad M) uStar ∧
      errJ uStar = sInf (errJ '' errUad M) ∧
      ∃ ε₀ > 0, ∀ ε ≥ ε₀, ∃ u₁ : ℝ → EuclideanSpace ℝ (Fin 4),
        errMeas u₁ ∧ errStepIsMin ε uStar u₁ ∧
        errJ u₁ < errJ uStar ∧ errJ u₁ < sInf (errJ '' errUad M) ∧ u₁ ∉ errUad M) ∧
    (∃ (ε : ℝ) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4)) (JStar : ℝ),
      0 < ε ∧ u_seq 0 ∈ errUad M ∧ IsMinOn errJ (errUad M) (u_seq 0) ∧
      (∀ k, errMeas (u_seq k)) ∧ (∀ k, errStepIsMin ε (u_seq k) (u_seq (k + 1))) ∧
      Antitone (fun k ↦ errJ (u_seq k)) ∧ Tendsto (fun k ↦ errJ (u_seq k)) atTop (𝓝 JStar) ∧
      JStar < sInf (errJ '' errUad M) ∧ ¬ sInf (errJ '' errUad M) ≤ JStar) := by
  have hT_pos : (0 : ℝ) < 1 / 1000 := by norm_num
  have hT_nn := hT_pos.le
  have hx₀_nn : errX0 ∈ ODE.nonnegOrthant (Fin 6) := fun i ↦ by fin_cases i <;> norm_num
  have hh0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hh1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hξ0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hRc : Continuous errR := by fun_prop
  have hLc : Continuous errL := by fun_prop
  let P_max : ℝ≥0 := 13
  have hP_max : ∀ {u}, errMeas u → ∀ t ∈ Icc (0 : ℝ) (1 / 1000), ‖errCostate u t‖ ≤ P_max :=
    fun hu t ht ↦ (err_costate_bounds hu).1 t ht
  obtain ⟨c_JH, _, hlem41⟩ := exists_costFunctional_sub_rev_le_hamiltonian_add_sq
    one_pos one_pos one_pos one_pos hξ0 hh0 hh1 zero_le_one hh0 hh1 zero_le_one hT_nn hx₀_nn
    hasGradientAt_errR (LipschitzWith.const _)
  obtain ⟨hint_all, hbdd_meas⟩ := integrable_and_bdd_reducedCost_measurableAdmissible
    one_pos one_pos one_pos one_pos hξ0 hh0 hh1 zero_le_one hh0 hh1 zero_le_one hT_nn hx₀_nn
    convexOn_errR hRc.continuousOn.lowerSemicontinuousOn convexOn_errL
    hLc.continuousOn.lowerSemicontinuousOn
  obtain ⟨uStar, huStar, hmin⟩ := exists_optimalControl one_pos one_pos one_pos one_pos hξ0
    hh0 hh1 zero_le_one hh0 hh1 zero_le_one hM0 hT_nn hx₀_nn convexOn_errR
    hRc.continuousOn.lowerSemicontinuousOn convexOn_errL hLc.continuousOn.lowerSemicontinuousOn
  have hbdd_uad : BddBelow (errJ '' errUad M) :=
    hbdd_meas.mono (Set.image_mono fun _ hu ↦ (mem_admissibleControls_iff.mp hu).2.1)
  have hJ_sInf : errJ uStar = sInf (errJ '' errUad M) :=
    le_antisymm (le_csInf ⟨errJ uStar, uStar, huStar, rfl⟩ fun _ ⟨v, hv, hveq⟩ ↦ hveq ▸ hmin hv)
      (csInf_le hbdd_uad ⟨uStar, huStar, rfl⟩)
  have huStar_meas := (mem_admissibleControls_iff.mp huStar).2.1
  have hlem' : errCostDiffBd c_JH := fun hu hv hlu hlv ↦ hlem41 errL hu hv hlu hlv
  have hint' : ∀ u, errMeas u → IntegrableOn (fun t ↦ errL (u t)) (Icc 0 (1 / 1000)) :=
    fun u hu ↦ (hint_all u hu).2
  have hstep : ∀ ε ≥ max c_JH (2 * (P_max : ℝ)) + 1,
      errMeas (errSQHStep ε uStar) ∧ errStepIsMin ε uStar (errSQHStep ε uStar) ∧
      errJ (errSQHStep ε uStar) < errJ uStar ∧
      errJ (errSQHStep ε uStar) < sInf (errJ '' errUad M) ∧
      errSQHStep ε uStar ∉ errUad M := fun ε hε ↦ by
    have hε_JH : c_JH < ε := by linarith [le_max_left c_JH (2 * (P_max : ℝ))]
    have hε_P : 2 * (P_max : ℝ) < ε := by linarith [le_max_right c_JH (2 * (P_max : ℝ))]
    have hε_pos : 0 < ε := lt_of_le_of_lt (by positivity) hε_P
    have hstepStar := err_step_cost_diff hε_pos hP_max hε_P hlem' hint' huStar_meas
    have htau_pos := err_sqh_step_L2_pos hM1 hε_pos huStar
    have hlt : errJ (errSQHStep ε uStar) < errJ uStar := by
      nlinarith [hstepStar.2.2, mul_neg_of_neg_of_pos (sub_neg.mpr hε_JH) htau_pos]
    exact ⟨hstepStar.1, hstepStar.2.1, hlt, hJ_sInf ▸ hlt, fun hm ↦ not_lt_of_ge (hmin hm) hlt⟩
  let ε : ℝ := max c_JH (2 * (P_max : ℝ)) + 1
  have hε_pos : 0 < ε := by positivity
  have hε_JH : c_JH ≤ ε := by linarith [le_max_left c_JH (2 * (P_max : ℝ))]
  have hε_P : 2 * (P_max : ℝ) < ε := by linarith [le_max_right c_JH (2 * (P_max : ℝ))]
  let u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4) :=
    Nat.rec (motive := fun _ ↦ ℝ → EuclideanSpace ℝ (Fin 4)) uStar fun _ ↦ errSQHStep ε
  have hu_step {u} (hu : errMeas u) := err_step_cost_diff hε_pos hP_max hε_P hlem' hint' hu
  have hu_seq_meas : ∀ k, errMeas (u_seq k) := fun k ↦ by
    induction k with | zero => exact huStar_meas | succ k ih => exact (hu_step ih).1
  have hstep_dec : ∀ k, errJ (u_seq (k + 1)) ≤ errJ (u_seq k) := fun k ↦ by
    have hdiff := (hu_step (hu_seq_meas k)).2.2
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..(1 / 1000), ‖u_seq (k + 1) t - u_seq k t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT_nn fun _ _ ↦ sq_nonneg _
    change errJ (u_seq (k + 1)) - errJ (u_seq k) ≤ _ at hdiff
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hε_JH) hnn]
  have hanti : Antitone (fun k ↦ errJ (u_seq k)) := antitone_nat_of_succ_le hstep_dec
  have hbdd : BddBelow (range (fun k ↦ errJ (u_seq k))) :=
    hbdd_meas.mono (by rintro _ ⟨k, rfl⟩; exact ⟨u_seq k, hu_seq_meas k, rfl⟩)
  have hJ1_inf : errJ (u_seq 1) < sInf (errJ '' errUad M) := (hstep ε le_rfl).2.2.2.1
  exact ⟨⟨uStar, huStar, hmin, hJ_sInf, ε, hε_pos,
      fun ε' hε' ↦ ⟨errSQHStep ε' uStar, hstep ε' hε'⟩⟩,
    ⟨ε, u_seq, ⨅ k, errJ (u_seq k), hε_pos, huStar, hmin, hu_seq_meas,
      fun k ↦ (hu_step (hu_seq_meas k)).2.1,
      hanti, tendsto_atTop_ciInf hanti hbdd, (ciInf_le hbdd 1).trans_lt hJ1_inf,
      not_le_of_gt ((ciInf_le hbdd 1).trans_lt hJ1_inf)⟩⟩

/-- Unrepaired Theorem 4.3(a) counterexample (`0 ≤ M < 1`, single step): starting at an optimal
control `u^* \in \mathscr{U}_{\mathrm{ad}}`, any single pointwise `auxHamiltonian` step with
sufficiently large `\varepsilon > 0` leaves `\mathscr{U}_{\mathrm{ad}}` and strictly lowers `J`
below `\min_{u \in \mathscr{U}_{\mathrm{ad}}} J(\mathcal{S}(u), u)`. -/
theorem sqh_unconstrained_step_below_bv_min {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) :
    let b : ℝ := 1; let δ : ℝ := 1; let β : ℝ := 1; let γ : ℝ := 1; let ξ : ℝ := 0
    let μStar : ℝ := 1; let αMax : ℝ := 1 / 2; let ηMax : ℝ := 1; let μMax : ℝ := 1 / 2
    let νMax : ℝ := 1; let T : ℝ := 1 / 1000
    let x₀ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 1, 0, 0, 0, 0]
    let r : EuclideanSpace ℝ (Fin 6) → ℝ := fun x ↦ 8000 * (x 1 + x 4)
    let gradR : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
      fun _ ↦ WithLp.toLp 2 ![0, 8000, 0, 0, 8000, 0]
    let ℓ : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun u ↦ (∑ i : Fin 4, |u i|) + (1 / 2) * ∑ i : Fin 4, (u i) ^ 2
    let J := reducedCost b δ β γ ξ μStar r ℓ T x₀
    let Uad := admissibleControls αMax ηMax μMax νMax M T
    x₀ ∈ ODE.nonnegOrthant (Fin 6) ∧ ConvexOn ℝ (ODE.nonnegOrthant (Fin 6)) r ∧
      ConvexOn ℝ (admissibleControlBox αMax ηMax μMax νMax) ℓ ∧
      ∃ uStar ∈ Uad, IsMinOn J Uad uStar ∧ J uStar = sInf (J '' Uad) ∧
        ∃ ε₀ > 0, ∀ ε ≥ ε₀, ∃ u₁ : ℝ → EuclideanSpace ℝ (Fin 4),
          IsMeasurableAdmissibleControl αMax ηMax μMax νMax T u₁ ∧
          (∀ t ∈ Icc 0 T, IsMinOn (auxHamiltonian b δ β γ ξ μStar r ℓ ε
            (controlToState b δ β γ ξ μStar T x₀ uStar t) (costateSol b δ β γ ξ μStar T gradR
              (controlToState b δ β γ ξ μStar T x₀ uStar) uStar t) (uStar t))
            (admissibleControlBox αMax ηMax μMax νMax) (u₁ t)) ∧
          J u₁ < J uStar ∧ J u₁ < sInf (J '' Uad) ∧ u₁ ∉ Uad := by
  intro b δ β γ ξ μStar αMax ηMax μMax νMax T x₀ r gradR ℓ J Uad
  exact ⟨fun i ↦ by fin_cases i <;> norm_num [x₀], convexOn_errR, convexOn_errL,
    (err_sqh_core hM0 hM1).1⟩

/-- Unrepaired Theorem 4.3(a) counterexample (`0 ≤ M < 1`, full SQH sequence): initializing at
`u^*` produces a monotone-decreasing cost sequence whose limit satisfies
`J^* < \min_{u \in \mathscr{U}_{\mathrm{ad}}} J(\mathcal{S}(u), u)`. -/
theorem sqh_unconstrained_seq_limit_below_bv_min {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M < 1) :
    let b : ℝ := 1; let δ : ℝ := 1; let β : ℝ := 1; let γ : ℝ := 1; let ξ : ℝ := 0
    let μStar : ℝ := 1; let αMax : ℝ := 1 / 2; let ηMax : ℝ := 1; let μMax : ℝ := 1 / 2
    let νMax : ℝ := 1; let T : ℝ := 1 / 1000
    let x₀ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![0, 1, 0, 0, 0, 0]
    let r : EuclideanSpace ℝ (Fin 6) → ℝ := fun x ↦ 8000 * (x 1 + x 4)
    let gradR : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
      fun _ ↦ WithLp.toLp 2 ![0, 8000, 0, 0, 8000, 0]
    let ℓ : EuclideanSpace ℝ (Fin 4) → ℝ :=
      fun u ↦ (∑ i : Fin 4, |u i|) + (1 / 2) * ∑ i : Fin 4, (u i) ^ 2
    let J := reducedCost b δ β γ ξ μStar r ℓ T x₀
    let Uad := admissibleControls αMax ηMax μMax νMax M T
    ∃ (ε : ℝ) (u_seq : ℕ → ℝ → EuclideanSpace ℝ (Fin 4)) (JStar : ℝ),
      0 < ε ∧ u_seq 0 ∈ Uad ∧ IsMinOn J Uad (u_seq 0) ∧
      (∀ k, IsMeasurableAdmissibleControl αMax ηMax μMax νMax T (u_seq k)) ∧
      (∀ k, ∀ t ∈ Icc 0 T, IsMinOn (auxHamiltonian b δ β γ ξ μStar r ℓ ε
        (controlToState b δ β γ ξ μStar T x₀ (u_seq k) t) (costateSol b δ β γ ξ μStar T gradR
          (controlToState b δ β γ ξ μStar T x₀ (u_seq k)) (u_seq k) t) (u_seq k t))
        (admissibleControlBox αMax ηMax μMax νMax) (u_seq (k + 1) t)) ∧
      Antitone (fun k ↦ J (u_seq k)) ∧ Tendsto (fun k ↦ J (u_seq k)) atTop (𝓝 JStar) ∧
      JStar < sInf (J '' Uad) ∧ ¬ sInf (J '' Uad) ≤ JStar := (err_sqh_core hM0 hM1).2

/-- For `M = 1 / 2` on `[0, 1 / 1000]`, `admissibleControls` genuinely contains discontinuous
non-a.e.-constant controls, showing the `0 ≤ M < 1` counterexamples apply strictly outside the
`M = 0` constant-control regime. -/
theorem discontinuous_control_mem_admissibleControls_half :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin 4),
      u ∈ admissibleControls (1 / 2) 1 (1 / 2) 1 (1 / 2) (1 / 1000) ∧
      ¬ ∃ c : EuclideanSpace ℝ (Fin 4),
        u =ᵐ[volume.restrict (Icc 0 (1 / 1000))] fun _ ↦ c := by
  let u : ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun t ↦ if t < 1 / 2000 then 0 else WithLp.toLp 2 ![0, 1 / 2, 0, 0]
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 (1 / 1000))) :=
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      measurable_const).aestronglyMeasurable
  have hu_box (t : ℝ) : u t ∈ errBox := by
    dsimp only [u]; split_ifs
    · exact zero_mem_admissibleControlBox (by norm_num) zero_le_one (by norm_num) zero_le_one
    · rw [mem_admissibleControlBox_iff]; norm_num
  have hu_tv (i : Fin 4) : TauCeti.totalVariationOn volume ⟨Ioo 0 (1 / 1000), isOpen_Ioo⟩
      (fun t ↦ u t i) ≤ ENNReal.ofReal (1 / 2) := by
    have hzero (j : Fin 4) (hj : j ≠ 1) :
        TauCeti.totalVariationOn volume ⟨Ioo 0 (1 / 1000), isOpen_Ioo⟩ (fun t ↦ u t j) ≤
          ENNReal.ofReal (1 / 2) := by
      have hz : (fun t ↦ u t j) = fun _ ↦ (0 : ℝ) := funext fun t ↦ by
        dsimp [u]; split_ifs <;> fin_cases j <;> simp_all
      rw [hz, TauCeti.totalVariationOn_const]; exact bot_le
    fin_cases i
    · exact hzero _ (by decide)
    · let g : ℝ → ℝ := fun t ↦ u t 1
      have hgm : Measurable g := (EuclideanSpace.proj 1).continuous.measurable.comp
        (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
          measurable_const)
      have hint : IntegrableOn g (Ioo 0 (1 / 1000)) volume :=
        (integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mono'
          hgm.aestronglyMeasurable (Eventually.of_forall fun t ↦ by
            dsimp only [g, u]; split_ifs <;> norm_num)
      have hloc : LocallyIntegrableOn g (Ioo 0 (1 / 1000)) volume := hint.locallyIntegrableOn
      have hmono : MonotoneOn g (Icc 0 (1 / 1000)) := fun x _ y _ hxy ↦ by
        dsimp only [g, u]; split_ifs <;> norm_num; linarith
      calc TauCeti.totalVariationOn volume ⟨Ioo 0 (1 / 1000), isOpen_Ioo⟩ g
          = eEssVariationOn g (Ioo 0 (1 / 1000)) :=
              TauCeti.totalVariationOn_Ioo_eq_eEssVariationOn hloc
        _ ≤ eVariationOn g (Ioo 0 (1 / 1000)) := eEssVariationOn_le_eVariationOn g _
        _ ≤ eVariationOn g (Icc 0 (1 / 1000)) := eVariationOn.mono g Ioo_subset_Icc_self
        _ = ENNReal.ofReal (g (1 / 1000) - g 0) := by
              have hmv := hmono.eVariationOn_eq (a := 0) (b := 1 / 1000) ⟨le_rfl, by norm_num⟩
                ⟨by norm_num, le_rfl⟩
              simpa only [inter_self] using hmv
        _ = ENNReal.ofReal (1 / 2) := by
              congr 1; dsimp only [g, u]
              simp only [show ¬ (1 / 1000 : ℝ) < 1 / 2000 by norm_num,
                show (0 : ℝ) < 1 / 2000 by norm_num, ↓reduceIte]
              norm_num
    · exact hzero _ (by decide)
    · exact hzero _ (by decide)
  refine ⟨u, mem_admissibleControls_iff.mpr ⟨by norm_num, isMeasurableAdmissibleControl_iff.mpr
    ⟨hu_meas, Eventually.of_forall hu_box⟩, hu_tv⟩, ?_⟩
  rintro ⟨c, huc⟩
  have hne_Ioo {a b : ℝ} (hab : a < b) : (ae (volume.restrict (Ioo a b))).NeBot :=
    ae_neBot.mpr fun hz ↦ by
      have hvol : volume (Ioo a b) = 0 := by
        simpa [Measure.restrict_apply_univ] using congrArg (fun m ↦ m univ) hz
      rw [Real.volume_Ioo] at hvol; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hvol
  have hsub1 : volume.restrict (Ioo (0 : ℝ) (1 / 2000)) ≤ volume.restrict (Icc 0 (1 / 1000)) :=
    Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))) le_rfl
  obtain ⟨t₁, ht₁, ht₁_eq⟩ := @Filter.Eventually.exists _ _ _
    (hne_Ioo (by norm_num : (0 : ℝ) < 1 / 2000))
    ((ae_restrict_mem measurableSet_Ioo).and (ae_mono hsub1 huc))
  have hsub2 :
      volume.restrict (Ioo (1 / 2000 : ℝ) (1 / 1000)) ≤ volume.restrict (Icc 0 (1 / 1000)) :=
    Measure.restrict_mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))) le_rfl
  obtain ⟨t₂, ht₂, ht₂_eq⟩ := @Filter.Eventually.exists _ _ _
    (hne_Ioo (by norm_num : (1 / 2000 : ℝ) < 1 / 1000))
    ((ae_restrict_mem measurableSet_Ioo).and (ae_mono hsub2 huc))
  have hc1 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) ht₁_eq
  have hc2 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 1) ht₂_eq
  dsimp only [u] at hc1 hc2
  simp only [ht₁.2, not_lt.mpr ht₂.1.le, ↓reduceIte] at hc1 hc2
  norm_num at hc1 hc2; linarith

end Papers.arxiv_2509_09075
