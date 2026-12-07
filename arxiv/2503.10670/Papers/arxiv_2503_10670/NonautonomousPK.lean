module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis A. Fernández, Isabel Lasheras, Cecilia
   Pola, "A mathematical perspective on the paradox that chemotherapy sometimes works
   backwards", arXiv:2503.10670 (v1), https://arxiv.org/abs/2503.10670v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10670.Model
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.NonautonomousFlow
import PaperLib.Analysis.ODE.PiecewiseGluing
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Non-Autonomous Treated System and Linear Pharmacokinetics

Well-posedness of the treated tumor-vasculature ODE system Eq. (10) (`arxiv.tex:130-137`)
for piecewise continuous drug effects, linear bolus PK concentration `c(t)` Eq. (13)
(`arxiv.tex:392-403`), Area Under the Curve Eq. (14) (`arxiv.tex:404-406`), and exact average
drug-effect identities Eq. (15) (`arxiv.tex:418-421`), Eq. (19) (`arxiv.tex:444-447`), and
single-dose Emax integral (used in `AverageEffects.lean` for Eq. (16)–Eq. (18)).

## Main declarations

- `Papers.arxiv_2503_10670.piecewiseTreatedSol_unique`: uniqueness in `(W^{1,∞}[0, T])²`.
- `Papers.arxiv_2503_10670.theorem3_piecewise_continuous_wellposed`: Theorem 3.
- `Papers.arxiv_2503_10670.discretePKConcentration`, `_def`, `_apply`, `_eq_zero_of_lt`,
  `_eq_sum_lt`, `_eq_sum_ge_last`, `_hasDerivAt`, `_jump`, `_weak_form`, `_integral_eq`,
  `Papers.arxiv_2503_10670.proposition1_discrete_pk_and_auc`: linear bolus PK Cauchy problem
  Eq. (11) and Proposition 1 (Eq. (13), Eq. (14)).
- `Papers.arxiv_2503_10670.averageAntiangiogenicEffect_eq`,
  `Papers.arxiv_2503_10670.emaxCytotoxicEffect_rescale`,
  `Papers.arxiv_2503_10670.single_dose_emax_integral`: average drug-effect identities Eq. (15),
  Eq. (19), and single-interval Emax integral.

## Source correspondence

* `arxiv.tex`: Theorem 3 (lines 347–351), linear PK Cauchy problem Eq. (11) (lines 373–380),
  Proposition 1 (lines 390–407), and average effects Eq. (15) and Eq. (19) (lines 417–448);
  see `AverageEffects.lean` for Eq. (16)–Eq. (18).

## Formalization Notes

Eq. (17) (`arxiv.tex:428-431`) is an asymptotic approximation rather than an exact identity
under Eq. (18) (`arxiv.tex:433-436`). `single_dose_emax_integral` gives the exact single-dose
integral over `[0, Δ]`, while `AverageEffects.lean` and `README.md#formalization-notes` establish
the multi-dose upper bound, strict inequality, and two-sided error bound for Eq. (16)–Eq. (18).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped NNReal

namespace Papers.arxiv_2503_10670

/-! ### 1. Partition, Clamp, and Compact Box Flow -/

private lemma continuousOn_glueTwoPiece_Icc {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    {f₁ f₂ : ℝ → ℝ} (h₁ : ContinuousOn f₁ (Icc a m)) (h₂ : ContinuousOn f₂ (Icc m b))
    (hm : f₁ m = f₂ m) : ContinuousOn (ODE.glueTwoPiece m f₁ f₂) (Icc a b) := by
  rw [← Icc_union_Icc_eq_Icc ham hmb]
  exact (h₁.congr fun _ ht ↦ ODE.glueTwoPiece_of_le hm ht.2).union_of_isClosed
    (h₂.congr fun _ ht ↦ ODE.glueTwoPiece_of_ge ht.1 _ _) isClosed_Icc isClosed_Icc

private lemma nonneg_on_Icc_of_nonneg_on_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf_c : ContinuousOn f (Icc a b)) (hf_nn : ∀ t ∈ Ioo a b, 0 ≤ f t) :
    ∀ t ∈ Icc a b, 0 ≤ f t := fun t ht ↦ by
  have hne : NeBot (𝓝[Ioo a b] t) :=
    mem_closure_iff_nhdsWithin_neBot.mp ((closure_Ioo hab.ne).symm ▸ ht)
  exact ge_of_tendsto ((hf_c t ht).mono_left (nhdsWithin_mono t Ioo_subset_Icc_self))
    (Filter.eventually_of_mem self_mem_nhdsWithin hf_nn)

private lemma exists_subinterval_of_not_mem_image {m : ℕ} {T : ℝ} {s : Fin (m + 1) → ℝ}
    (hs0 : s 0 = 0) (hsT : s (Fin.last m) = T)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (htD : t ∉ Finset.univ.image s) :
    ∃ i : Fin m, t ∈ Ioo (s i.castSucc) (s i.succ) := by
  let S := Finset.univ.filter (fun j : Fin (m + 1) ↦ s j < t)
  have h0 : (0 : Fin (m + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith [hs0, ht.1]⟩
  let jmax := S.max' ⟨0, h0⟩
  have hlt : s jmax < t := (Finset.mem_filter.mp (S.max'_mem ⟨0, h0⟩)).2
  have hne : jmax ≠ Fin.last m := fun h ↦ by rw [h, hsT] at hlt; linarith [ht.2]
  let i : Fin m := ⟨jmax.val, lt_of_le_of_ne (Fin.is_le jmax) (Fin.val_ne_of_ne hne)⟩
  refine ⟨i, hlt, ?_⟩; by_contra! hge
  have hsne : s i.succ ≠ t := fun h ↦ htD (h ▸ Finset.mem_image_of_mem s (Finset.mem_univ _))
  exact not_lt.mpr (S.le_max' i.succ
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_ne hge hsne⟩))
    (Fin.castSucc_lt_succ : i.castSucc < i.succ)

private def clampIcc (l u x : ℝ) : ℝ := max l (min u x)

private lemma clampIcc_mem {l u : ℝ} (hlu : l ≤ u) (x : ℝ) : clampIcc l u x ∈ Icc l u :=
  ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩

private lemma clampIcc_eq_self {l u x : ℝ} (hx : x ∈ Icc l u) : clampIcc l u x = x := by
  rw [clampIcc, min_eq_right hx.2, max_eq_right hx.1]

private lemma abs_clampIcc_sub_le (l u x y : ℝ) : |clampIcc l u x - clampIcc l u y| ≤ |x - y| :=
  (abs_max_sub_max_le_max l (min u x) l (min u y)).trans <| by
    rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
    exact (abs_min_sub_min_le_max u x u y).trans <| by
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]

private lemma abs_log_sub_le_of_mem_Icc {a b x y : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) : |Real.log y - Real.log x| ≤ a⁻¹ * |y - x| := by
  simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.log) (f' := fun z ↦ z⁻¹)
    (fun z hz ↦ (Real.hasDerivAt_log (ha.trans_le (Set.mem_Icc.mp hz).1).ne').hasDerivWithinAt)
    (fun z hz ↦ by
      have hz1 := (Set.mem_Icc.mp hz).1
      rw [Real.norm_eq_abs, abs_inv, abs_of_pos (ha.trans_le hz1)]
      exact inv_anti₀ ha hz1) hx hy

private lemma abs_rpow_two_thirds_sub_le_of_mem_Icc {a b x y : ℝ} (ha : 0 < a) (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a b) :
    |y ^ ((2 : ℝ) / 3) - x ^ ((2 : ℝ) / 3)| ≤ (2 / 3 * a ^ (-(1 : ℝ) / 3)) * |y - x| := by
  simpa only [Real.norm_eq_abs] using (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ ↦ z ^ ((2 : ℝ) / 3)) (f' := fun z ↦ ((2 : ℝ) / 3) * z ^ ((2 : ℝ) / 3 - 1))
    (fun z hz ↦ (Real.hasDerivAt_rpow_const
      (Or.inl (ha.trans_le (Set.mem_Icc.mp hz).1).ne')).hasDerivWithinAt)
    (fun z hz ↦ by
      have hz1 := (Set.mem_Icc.mp hz).1
      rw [show (2 : ℝ) / 3 - 1 = -(1 : ℝ) / 3 by norm_num, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num), abs_of_pos (Real.rpow_pos_of_pos (ha.trans_le hz1) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hz1 (by norm_num))
        (by norm_num)) hx hy

private lemma lipschitzOnWith_treatedField_box (lam1 lam2 b d Mc V1 V2 K1 K2 : ℝ)
    (hV1 : 0 < V1) (hK1 : 0 < K1) (hMc : 0 ≤ Mc) :
    ∃ L : ℝ≥0, ∀ Ec0 Ea0 : ℝ, 0 ≤ Ea0 → |Ec0| ≤ Mc →
      LipschitzOnWith L (treatedField lam1 lam2 b d (fun _ ↦ Ec0) (fun _ ↦ Ea0) 0)
        (Icc V1 V2 ×ˢ Icc K1 K2) := by
  let C1 := max |Real.log V1| |Real.log V2| + max |Real.log K1| |Real.log K2| +
    max V2 0 * (V1⁻¹ + K1⁻¹)
  let C2 := max V2 0 ^ ((2 : ℝ) / 3) + max K2 0 * (2 / 3 * V1 ^ (-(1 : ℝ) / 3))
  let Lr := |lam1| * (1 + Mc) * C1 + (|lam2| + |b| + |d| * C2)
  have hC1 : 0 ≤ C1 := by dsimp [C1]; positivity
  have hC2 : 0 ≤ C2 := by dsimp [C2]; positivity
  refine ⟨⟨Lr, by positivity⟩, fun Ec0 Ea0 hEa hEc ↦
    LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ ?_⟩
  have hp1 := hV1.trans_le hp.1.1; have hp2 := hK1.trans_le hp.2.1
  have hq1 := hV1.trans_le hq.1.1; have hq2 := hK1.trans_le hq.2.1
  have hd1 : |p.1 - q.1| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hd2 : |p.2 - q.2| ≤ dist p q := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have hlog_mem : ∀ {lo hi x : ℝ}, 0 < lo → x ∈ Icc lo hi →
      |Real.log x| ≤ max |Real.log lo| |Real.log hi| := fun {lo hi x} hlo hx ↦ abs_le.mpr
    ⟨by linarith [Real.log_le_log hlo hx.1, neg_abs_le (Real.log lo),
        le_max_left |Real.log lo| |Real.log hi|],
     by linarith [Real.log_le_log (hlo.trans_le hx.1) hx.2, le_abs_self (Real.log hi),
        le_max_right |Real.log lo| |Real.log hi|]⟩
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff]; constructor
  · have h_eq : (treatedField lam1 lam2 b d (fun _ ↦ Ec0) (fun _ ↦ Ea0) 0 p).1 -
        (treatedField lam1 lam2 b d (fun _ ↦ Ec0) (fun _ ↦ Ea0) 0 q).1 =
        (-lam1 * (1 - Ec0)) * ((p.1 - q.1) * (Real.log p.1 - Real.log p.2) +
          q.1 * ((Real.log p.1 - Real.log q.1) - (Real.log p.2 - Real.log q.2))) := by
      rw [treatedField_fst, treatedField_fst, treatedTumorRHS_def, treatedTumorRHS_def,
        Real.log_div hp1.ne' hp2.ne', Real.log_div hq1.ne' hq2.ne']; ring
    have hc1 : |-lam1 * (1 - Ec0)| ≤ |lam1| * (1 + Mc) := by
      rw [abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (by rw [abs_one]; linarith)) (abs_nonneg _)
    have ht1 : |(p.1 - q.1) * (Real.log p.1 - Real.log p.2)| ≤
        (max |Real.log V1| |Real.log V2| + max |Real.log K1| |Real.log K2|) * dist p q := by
      rw [abs_mul, mul_comm _ (dist p q)]
      exact mul_le_mul hd1 ((abs_sub _ _).trans
        (add_le_add (hlog_mem hV1 hp.1) (hlog_mem hK1 hp.2))) (abs_nonneg _) (by positivity)
    have ht2 : |q.1 * ((Real.log p.1 - Real.log q.1) - (Real.log p.2 - Real.log q.2))| ≤
        max V2 0 * (V1⁻¹ + K1⁻¹) * dist p q := by
      rw [abs_mul, abs_of_pos hq1, mul_assoc]
      refine mul_le_mul (hq.1.2.trans (le_max_left _ _)) ((abs_sub _ _).trans ?_)
        (abs_nonneg _) (le_max_right _ _)
      have h1 := add_le_add (abs_log_sub_le_of_mem_Icc hV1 hq.1 hp.1)
        (abs_log_sub_le_of_mem_Icc hK1 hq.2 hp.2)
      nlinarith [inv_nonneg.mpr hV1.le, inv_nonneg.mpr hK1.le]
    rw [h_eq, abs_mul]
    have hcore := (abs_add_le _ _).trans (add_le_add ht1 ht2)
    have hmul := mul_le_mul hc1 hcore (abs_nonneg _) (by positivity)
    have h_alg : |lam1| * (1 + Mc) *
        ((max |Real.log V1| |Real.log V2| + max |Real.log K1| |Real.log K2|) * dist p q +
          max V2 0 * (V1⁻¹ + K1⁻¹) * dist p q) = |lam1| * (1 + Mc) * C1 * dist p q := by
      dsimp [C1]; ring
    change _ ≤ Lr * dist p q; dsimp [Lr]
    have h_nn : 0 ≤ (|lam2| + |b| + |d| * C2) * dist p q := by positivity
    linarith
  · have h_eq : (treatedField lam1 lam2 b d (fun _ ↦ Ec0) (fun _ ↦ Ea0) 0 p).2 -
        (treatedField lam1 lam2 b d (fun _ ↦ Ec0) (fun _ ↦ Ea0) 0 q).2 =
        (-lam2 * (p.2 - q.2) + (b / (1 + Ea0)) * (p.1 - q.1)) -
          d * ((p.2 - q.2) * p.1 ^ ((2 : ℝ) / 3) +
            q.2 * (p.1 ^ ((2 : ℝ) / 3) - q.1 ^ ((2 : ℝ) / 3))) := by
      rw [treatedField_snd, treatedField_snd, treatedVasculatureRHS_def, treatedVasculatureRHS_def]
      ring
    have hb_div : |b / (1 + Ea0)| ≤ |b| := by
      rw [abs_div, abs_of_pos (show 0 < 1 + Ea0 by linarith)]
      exact div_le_self (abs_nonneg b) (by linarith)
    have h1 : |-lam2 * (p.2 - q.2)| ≤ |lam2| * dist p q := by
      rw [abs_mul, abs_neg]; exact mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)
    have h2 : |(b / (1 + Ea0)) * (p.1 - q.1)| ≤ |b| * dist p q := by
      rw [abs_mul]; exact mul_le_mul hb_div hd1 (abs_nonneg _) (abs_nonneg _)
    have h3a : |(p.2 - q.2) * p.1 ^ ((2 : ℝ) / 3)| ≤ max V2 0 ^ ((2 : ℝ) / 3) * dist p q := by
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hp1.le _), mul_comm _ (dist p q)]
      exact mul_le_mul hd2 (Real.rpow_le_rpow hp1.le (hp.1.2.trans (le_max_left _ _))
        (by norm_num)) (Real.rpow_nonneg hp1.le _) dist_nonneg
    have h3b : |q.2 * (p.1 ^ ((2 : ℝ) / 3) - q.1 ^ ((2 : ℝ) / 3))| ≤
        max K2 0 * (2 / 3 * V1 ^ (-(1 : ℝ) / 3)) * dist p q := by
      rw [abs_mul, abs_of_pos hq2, mul_assoc]
      exact mul_le_mul (hq.2.2.trans (le_max_left _ _))
        ((abs_rpow_two_thirds_sub_le_of_mem_Icc hV1 hq.1 hp.1).trans
          (mul_le_mul_of_nonneg_left hd1 (by positivity))) (abs_nonneg _) (le_max_right _ _)
    rw [h_eq]
    have h3 := (abs_mul d _).le.trans (mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add h3a h3b)) (abs_nonneg d))
    have htri := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
    have h_alg : |lam2| * dist p q + |b| * dist p q +
        |d| * (max V2 0 ^ ((2 : ℝ) / 3) * dist p q +
          max K2 0 * (2 / 3 * V1 ^ (-(1 : ℝ) / 3)) * dist p q) =
        (|lam2| + |b| + |d| * C2) * dist p q := by
      dsimp [C2]; ring
    change _ ≤ Lr * dist p q; dsimp [Lr]
    have h_nn : 0 ≤ |lam1| * (1 + Mc) * C1 * dist p q := by positivity
    linarith

private lemma continuousOn_treatedField_box {lam1 lam2 b d a bi V1 V2 K1 K2 : ℝ}
    (hV1 : 0 < V1) (hK1 : 0 < K1) {Ec Ea : ℝ → ℝ}
    (hEc : ContinuousOn Ec (Icc a bi)) (hEa : ContinuousOn Ea (Icc a bi))
    (hEa_nn : ∀ t ∈ Icc a bi, 0 ≤ Ea t) :
    ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ treatedField lam1 lam2 b d Ec Ea q.1 q.2)
      (Icc a bi ×ˢ (Icc V1 V2 ×ˢ Icc K1 K2)) := by
  let S := Icc a bi ×ˢ (Icc V1 V2 ×ˢ Icc K1 K2)
  have hpos : ∀ q ∈ S, 0 < q.2.1 ∧ 0 < q.2.2 ∧ 0 < 1 + Ea q.1 := fun q hq ↦
    ⟨hV1.trans_le hq.2.1.1, hK1.trans_le hq.2.2.1, by linarith [hEa_nn q.1 hq.1]⟩
  have hV : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.1) S :=
    (continuous_fst.comp continuous_snd).continuousOn
  have hK : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ q.2.2) S :=
    (continuous_snd.comp continuous_snd).continuousOn
  refine ContinuousOn.prodMk ?_ ?_
  · exact ((continuousOn_const.mul hV).mul ((hV.div hK fun q hq ↦ (hpos q hq).2.1.ne').log
      fun q hq ↦ (div_pos (hpos q hq).1 (hpos q hq).2.1).ne')).mul
      (continuousOn_const.sub (hEc.comp continuous_fst.continuousOn fun _ hq ↦ hq.1))
  · exact ((continuousOn_const.mul hK).add
      ((continuousOn_const.mul hV).div
        (continuousOn_const.add (hEa.comp continuous_fst.continuousOn fun _ hq ↦ hq.1))
        fun q hq ↦ (hpos q hq).2.2.ne')).sub
      ((continuousOn_const.mul hK).mul
        (hV.rpow_const fun q hq ↦ Or.inl (hpos q hq).1.ne'))

private lemma exists_clamped_flow {lam1 lam2 b d a bi Mc V1 V2 K1 K2 : ℝ}
    (habi : a ≤ bi) (hV1 : 0 < V1) (hK1 : 0 < K1) (hV12 : V1 ≤ V2) (hK12 : K1 ≤ K2) (hMc : 0 ≤ Mc)
    {Ec Ea : ℝ → ℝ} (hEc : ContinuousOn Ec (Icc a bi)) (hEa : ContinuousOn Ea (Icc a bi))
    (hbnd : ∀ t ∈ Icc a bi, 0 ≤ Ec t ∧ Ec t ≤ Mc ∧ 0 ≤ Ea t) (p0 : ℝ × ℝ) :
    ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc a bi) ∧ γ a = p0 ∧
      (∀ t ∈ Ioo a bi, (γ t).1 ∈ Icc V1 V2 → (γ t).2 ∈ Icc K1 K2 →
        HasDerivAt γ (treatedField lam1 lam2 b d Ec Ea t (γ t)) t) ∧
      (∀ {η : ℝ → ℝ × ℝ}, ContinuousOn η (Icc a bi) → η a = p0 →
        (∀ t ∈ Icc a bi, (η t).1 ∈ Icc V1 V2 ∧ (η t).2 ∈ Icc K1 K2) →
        (∀ t ∈ Ioo a bi, HasDerivAt η (treatedField lam1 lam2 b d Ec Ea t (η t)) t) →
        EqOn η γ (Icc a bi)) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_treatedField_box lam1 lam2 b d Mc V1 V2 K1 K2 hV1 hK1 hMc
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun t p ↦
    treatedField lam1 lam2 b d Ec Ea t (clampIcc V1 V2 p.1, clampIcc K1 K2 p.2)
  have hclamp_c : Continuous (fun p : ℝ × ℝ ↦ (clampIcc V1 V2 p.1, clampIcc K1 K2 p.2)) :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk
      (continuous_const.max (continuous_const.min continuous_snd))
  have hF_c : ContinuousOn (Function.uncurry F) (Icc a bi ×ˢ univ) :=
    (continuousOn_treatedField_box hV1 hK1 hEc hEa fun t ht ↦ (hbnd t ht).2.2).comp
      (continuousOn_fst.prodMk (hclamp_c.comp continuous_snd).continuousOn)
      fun q hq ↦ ⟨hq.1, clampIcc_mem hV12 q.2.1, clampIcc_mem hK12 q.2.2⟩
  have hF_lip : ∀ t ∈ Icc a bi, ∀ p q : ℝ × ℝ, ‖F t p - F t q‖ ≤ (L : ℝ) * ‖p - q‖ := by
    intro t ht p q
    have h1 := (hL (Ec t) (Ea t) (hbnd t ht).2.2
      (by rw [abs_of_nonneg (hbnd t ht).1]; exact (hbnd t ht).2.1)).dist_le_mul
      (clampIcc V1 V2 p.1, clampIcc K1 K2 p.2) ⟨clampIcc_mem hV12 p.1, clampIcc_mem hK12 p.2⟩
      (clampIcc V1 V2 q.1, clampIcc K1 K2 q.2) ⟨clampIcc_mem hV12 q.1, clampIcc_mem hK12 q.2⟩
    have h2 : dist (clampIcc V1 V2 p.1, clampIcc K1 K2 p.2)
        (clampIcc V1 V2 q.1, clampIcc K1 K2 q.2) ≤ dist p q := by
      rw [Prod.dist_eq, Prod.dist_eq, max_le_iff]
      exact ⟨(abs_clampIcc_sub_le V1 V2 p.1 q.1).trans (le_max_left _ _),
        (abs_clampIcc_sub_le K1 K2 p.2 q.2).trans (le_max_right _ _)⟩
    rw [dist_eq_norm, dist_eq_norm] at h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 L.coe_nonneg)
  refine ⟨ODE.nonautFlow F a bi a p0,
    ODE.continuousOn_nonautFlow (left_mem_Icc.mpr habi) hF_c hF_lip p0,
    ODE.nonautFlow_init F (left_mem_Icc.mpr habi) p0,
    fun t ht h1 h2 ↦ ?_, fun {η} hη_c hη0 hη_box hη_ode ↦ ?_⟩
  · have hd := ODE.hasDerivAt_nonautFlow (left_mem_Icc.mpr habi) hF_c hF_lip p0 ht
    have hFeq : F t (ODE.nonautFlow F a bi a p0 t) =
        treatedField lam1 lam2 b d Ec Ea t (ODE.nonautFlow F a bi a p0 t) := by
      dsimp [F]; rw [clampIcc_eq_self h1, clampIcc_eq_self h2]
    rwa [hFeq] at hd
  · exact ODE.eq_nonautFlow_of_hasDerivAt (left_mem_Icc.mpr habi) hF_c hF_lip hη_c hη0 fun t ht ↦ by
      have ht_cc := Ioo_subset_Icc_self ht
      have hFeq : F t (η t) = treatedField lam1 lam2 b d Ec Ea t (η t) := by
        dsimp [F]; rw [clampIcc_eq_self (hη_box t ht_cc).1, clampIcc_eq_self (hη_box t ht_cc).2]
      rw [hFeq]; exact hη_ode t ht

/-! ### 2. A Priori Compact Box Bounds & Subinterval Existence -/

private lemma exp_lower_of_deriv_ge_neg_mul {a b c : ℝ} {f f' : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hge : ∀ s ∈ Ioo a b, -c * f s ≤ f' s) :
    f a * Real.exp (-c * (b - a)) ≤ f b := by
  have h := TauCeti.mul_exp_neg_integral_le_of_deriv_add_mul_nonneg (q := fun _ ↦ c) hab hf
    continuousOn_const intervalIntegrable_const hfd fun s hs ↦ by linarith [hge s hs]
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a), ← neg_mul] at h

private lemma exp_upper_of_deriv_le_mul {a b c : ℝ} {f f' : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hle : ∀ s ∈ Ioo a b, f' s ≤ c * f s) :
    f b ≤ f a * Real.exp (c * (b - a)) := by
  have h := TauCeti.le_mul_exp_integral_of_deriv_le_mul (q := fun _ ↦ c) hab hf
    continuousOn_const intervalIntegrable_const hfd hle
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] at h

private lemma upper_of_deriv_le_const {a b C : ℝ} {f f' : ℝ → ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hle : ∀ s ∈ Ioo a b, f' s ≤ C) :
    f b ≤ f a + C * (b - a) := by
  have h := TauCeti.le_mul_exp_integral_of_deriv_le_mul
    (f := fun s ↦ f s - C * s) (f' := fun s ↦ f' s - C) (q := fun _ ↦ 0) hab
    (hf.sub (continuous_const.mul continuous_id).continuousOn) continuousOn_const
    intervalIntegrable_const (fun s hs ↦ (hfd s hs).sub
      (((hasDerivAt_id' s).const_mul C).congr_deriv (by simp only [mul_one])))
    (fun s hs ↦ by simp; linarith [hle s hs])
  simp only [intervalIntegral.integral_zero, Real.exp_zero, mul_one] at h; linarith

private lemma apriori_Klow_bound {lam1 lam2 b d a bi Ma Ka h : ℝ}
    (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hhb : h ≤ bi) (hMa : 0 ≤ Ma) (hKa : 0 < Ka)
    {Ec Ea V K : ℝ → ℝ} (hEa : ∀ t ∈ Icc a bi, 0 ≤ Ea t ∧ Ea t ≤ Ma)
    (hK_c : ContinuousOn K (Icc a h)) (hpos : ∀ t ∈ Icc a h, 0 < V t ∧ 0 < K t)
    (hode : ∀ t ∈ Ioo a h,
      HasDerivAt V (treatedTumorRHS lam1 (Ec t) (V t) (K t)) t ∧
      HasDerivAt K (treatedVasculatureRHS lam2 b d (Ea t) (V t) (K t)) t)
    (hinitK : K a = Ka) :
    let Klow := min Ka (b / (2 * d * (1 + Ma))) * Real.exp (-(lam2 + d) * (bi - a))
    ∀ t ∈ Icc a h, Klow ≤ K t := by
  set c0 := b / (2 * d * (1 + Ma))
  intro Klow t ht
  have hc0 : 0 < c0 := by positivity
  by_contra! hlt
  have hE_comp : IsCompact {s ∈ Icc a t | min Ka c0 ≤ K s} :=
    isCompact_Icc.of_isClosed_subset
      ((hK_c.mono (Icc_subset_Icc_right ht.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici)
      fun _ h ↦ h.1
  obtain ⟨t0, ht0E, ht0_max⟩ := hE_comp.exists_isMaxOn
    ⟨a, ⟨le_rfl, ht.1⟩, by rw [hinitK]; exact min_le_left _ _⟩ continuousOn_id
  have ht0_lt : t0 < t := lt_of_le_of_ne ht0E.1.2 fun h_eq ↦ by
    have hKlow_le : Klow ≤ min Ka c0 := mul_le_of_le_one_right (lt_min hKa hc0).le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (sub_nonneg.mpr (ht.1.trans (ht.2.trans hhb)))))
    subst h_eq; linarith [ht0E.2]
  have hK_lt_on : ∀ s ∈ Ioo t0 t, K s < min Ka c0 := fun s hs ↦ by
    by_contra! hge
    have := ht0_max ⟨⟨ht0E.1.1.trans hs.1.le, hs.2.le⟩, hge⟩
    dsimp at this; linarith [hs.1]
  have hlow := exp_lower_of_deriv_ge_neg_mul (c := lam2 + d) ht0_lt.le
    (hK_c.mono (Icc_subset_Icc ht0E.1.1 ht.2))
    (fun s hs ↦ (hode s ⟨ht0E.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩).2) fun s hs ↦ by
      have hs_ah : s ∈ Ioo a h := ⟨ht0E.1.1.trans_lt hs.1, hs.2.trans_le ht.2⟩
      have hs_abi : s ∈ Icc a bi := ⟨hs_ah.1.le, hs_ah.2.le.trans hhb⟩
      have hVs := (hpos s (Ioo_subset_Icc_self hs_ah)).1
      have hKs := (hpos s (Ioo_subset_Icc_self hs_ah)).2
      rw [treatedVasculatureRHS_def]
      rcases le_or_gt (V s) 1 with hVle | hVgt
      · have hp := Real.rpow_le_one hVs.le hVle (by norm_num : (0 : ℝ) ≤ 2 / 3)
        have ht1 : 0 ≤ b * V s / (1 + Ea s) :=
          div_nonneg (mul_nonneg hb.le hVs.le) (by linarith [(hEa s hs_abi).1])
        nlinarith [mul_nonneg hd.le hKs.le]
      · have hp1 : V s ^ ((2 : ℝ) / 3) ≤ V s := by
          conv_rhs => rw [← Real.rpow_one (V s)]
          exact Real.rpow_le_rpow_of_exponent_le hVgt.le (by norm_num)
        have hdiv : b / (1 + Ma) ≤ b / (1 + Ea s) :=
          div_le_div_of_nonneg_left hb.le (by linarith [(hEa s hs_abi).1])
            (by linarith [(hEa s hs_abi).2])
        have hdc0 : d * K s ≤ b / (1 + Ma) := by
          have h1 := mul_le_mul_of_nonneg_left ((hK_lt_on s hs).le.trans (min_le_right _ _)) hd.le
          have h2 : d * c0 = b / (2 * (1 + Ma)) := by dsimp [c0]; field_simp [hd.ne']
          linarith [div_le_div_of_nonneg_left hb.le (by linarith : 0 < 1 + Ma)
            (by linarith : 1 + Ma ≤ 2 * (1 + Ma))]
        have hstep1 : (b / (1 + Ea s)) * V s ^ ((2 : ℝ) / 3) ≤ b * V s / (1 + Ea s) := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp1 hb.le)
            (by linarith [(hEa s hs_abi).1])
        nlinarith [mul_nonneg hd.le hKs.le, Real.rpow_nonneg hVs.le ((2 : ℝ) / 3)]
  have hexp : Real.exp (-(lam2 + d) * (bi - a)) ≤ Real.exp (-(lam2 + d) * (t - t0)) :=
    Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by linarith [ht0E.1.1, ht.2, hhb]) (by linarith))
  have h1 := mul_le_mul_of_nonneg_left hexp (lt_min hKa hc0).le
  have h2 := mul_le_mul_of_nonneg_right ht0E.2 (Real.exp_pos (-(lam2 + d) * (t - t0))).le
  linarith

private lemma apriori_box_bounds {lam1 lam2 b d a bi Mc Ma Va Ka : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (habi : a ≤ bi)
    (hMc : 0 ≤ Mc) (hMa : 0 ≤ Ma) (hVa : 0 < Va) (hKa : 0 < Ka) :
    ∃ Vmin Vmax Kmin : ℝ, 0 < Vmin ∧ Vmin ≤ Va ∧ Va ≤ Vmax ∧ 0 < Kmin ∧ Kmin ≤ Ka ∧ Ka ≤ Vmax ∧
      ∀ {h : ℝ} {Ec Ea V K : ℝ → ℝ}, a ≤ h → h ≤ bi →
        (∀ t ∈ Icc a bi, 0 ≤ Ec t ∧ Ec t ≤ Mc) → (∀ t ∈ Icc a bi, 0 ≤ Ea t ∧ Ea t ≤ Ma) →
        ContinuousOn V (Icc a h) → ContinuousOn K (Icc a h) →
        (∀ t ∈ Icc a h, 0 < V t ∧ 0 < K t) →
        (∀ t ∈ Ioo a h, HasDerivAt V (treatedTumorRHS lam1 (Ec t) (V t) (K t)) t ∧
          HasDerivAt K (treatedVasculatureRHS lam2 b d (Ea t) (V t) (K t)) t) →
        V a = Va → K a = Ka →
        ∀ t ∈ Icc a h, Vmin ≤ V t ∧ V t ≤ Vmax ∧ Kmin ≤ K t ∧ K t ≤ Vmax := by
  let Klow := min Ka (b / (2 * d * (1 + Ma))) * Real.exp (-(lam2 + d) * (bi - a))
  let B0 := max (Real.exp 2) (1 / Klow)
  let CS := 2 * lam1 * (1 + Mc) + b
  let Vmax := Real.exp (Real.exp (Real.log (Real.log (Va + Ka + B0)) + CS * (bi - a)))
  let Kmin := Ka * Real.exp (-(lam2 + d * Vmax ^ ((2 : ℝ) / 3)) * (bi - a))
  let LK := max |Real.log Kmin| |Real.log Vmax|
  let Lp := 2 * max 0 (Real.log Vmax) + LK
  let cL := 2 * lam1 * (1 + Mc)
  let Vmin := Real.exp (-((-Real.log Va + Lp) * Real.exp (cL * (bi - a))))
  have hKlow : 0 < Klow := mul_pos (lt_min hKa (by positivity)) (Real.exp_pos _)
  have hB0_exp : Real.exp 2 ≤ B0 := le_max_left _ _
  have hCS : 0 < CS := by positivity
  have hW0 : Real.exp 2 < Va + Ka + B0 := by linarith [Real.exp_pos 2]
  have hW_le_Vmax0 : Va + Ka + B0 ≤ Vmax := by
    have hlogW0 : 2 < Real.log (Va + Ka + B0) := by
      have h1 := Real.log_lt_log (Real.exp_pos 2) hW0; rwa [Real.log_exp] at h1
    have h1 : Real.log (Real.log (Va + Ka + B0)) ≤
        Real.log (Real.log (Va + Ka + B0)) + CS * (bi - a) :=
      le_add_of_nonneg_right (mul_nonneg hCS.le (sub_nonneg.mpr habi))
    have h2 : Real.log (Va + Ka + B0) ≤
        Real.exp (Real.log (Real.log (Va + Ka + B0)) + CS * (bi - a)) := by
      simpa only [Real.exp_log (show 0 < Real.log (Va + Ka + B0) by linarith)] using
        Real.exp_le_exp.mpr h1
    simpa only [Real.exp_log (lt_trans (Real.exp_pos 2) hW0)] using Real.exp_le_exp.mpr h2
  have hVaK_le : Va + Ka ≤ Vmax := by linarith [Real.exp_pos 2]
  have h1_le_Vmax : 1 ≤ Vmax := by linarith [Real.add_one_le_exp 2, Real.exp_pos 2]
  have hKmin_le_Ka : Kmin ≤ Ka := mul_le_of_le_one_right hKa.le
    (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr habi)))
  have hVmin_le_Va : Vmin ≤ Va := by
    have hLK0 : 0 ≤ LK := le_trans (abs_nonneg _) (le_max_left _ _)
    have hLp0 : 0 ≤ Lp := by dsimp [Lp]; linarith [le_max_left (0 : ℝ) (Real.log Vmax)]
    have hlogVa_le : Real.log Va ≤ Lp := by
      have h1 := Real.log_le_log hVa (by linarith : Va ≤ Vmax)
      have hmax0 : Real.log Vmax ≤ max 0 (Real.log Vmax) := le_max_right _ _
      dsimp [Lp]; linarith [le_max_left (0 : ℝ) (Real.log Vmax)]
    have hmul : -Real.log Va + Lp ≤ (-Real.log Va + Lp) * Real.exp (cL * (bi - a)) :=
      le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
    have hneg_le : -((-Real.log Va + Lp) * Real.exp (cL * (bi - a))) ≤ Real.log Va := by
      linarith [neg_le_neg hmul]
    calc Vmin ≤ Real.exp (Real.log Va) := Real.exp_le_exp.mpr hneg_le
      _ = Va := Real.exp_log hVa
  refine ⟨Vmin, Vmax, Kmin, Real.exp_pos _, hVmin_le_Va, by linarith, mul_pos hKa (Real.exp_pos _),
    hKmin_le_Ka, by linarith, ?_⟩
  intro h Ec Ea V K hah hhbi hEc hEa hV_c hK_c hpos hode hinitV hinitK
  have hKlow_on := apriori_Klow_bound hlam2 hb hd hhbi hMa hKa hEa hK_c hpos hode hinitK
  let W : ℝ → ℝ := fun s ↦ V s + K s + B0
  have hW_gt_exp2 : ∀ s ∈ Icc a h, Real.exp 2 < W s := fun s hs ↦ by
    dsimp [W]; linarith [hB0_exp, (hpos s hs).1, (hpos s hs).2]
  have hlogW_gt2 : ∀ s ∈ Icc a h, 2 < Real.log (W s) := fun s hs ↦ by
    have h1 := Real.log_lt_log (Real.exp_pos 2) (hW_gt_exp2 s hs); rwa [Real.log_exp] at h1
  have hW_le_Vmax : ∀ s ∈ Icc a h, W s ≤ Vmax := fun s hs ↦ by
    have hlogW_pos : ∀ r ∈ Icc a s, 0 < Real.log (W r) := fun r hr ↦
      by linarith [hlogW_gt2 r ⟨hr.1, hr.2.trans hs.2⟩]
    have hg_upper := upper_of_deriv_le_const (C := CS) hs.1
      ((hV_c.add hK_c |>.add continuousOn_const).mono (Icc_subset_Icc_right hs.2)
        |>.log (fun r hr ↦ (lt_trans (Real.exp_pos 2) (hW_gt_exp2 r ⟨hr.1, hr.2.trans hs.2⟩)).ne')
        |>.log (fun r hr ↦ (hlogW_pos r hr).ne'))
      (fun r hr ↦ by
        have hr_ah : r ∈ Ioo a h := ⟨hr.1, hr.2.trans_le hs.2⟩
        have hW_pos := lt_trans (Real.exp_pos 2) (hW_gt_exp2 r (Ioo_subset_Icc_self hr_ah))
        exact ((((hode r hr_ah).1.add (hode r hr_ah).2).add_const B0).log hW_pos.ne'
          |>.log (hlogW_pos r (Ioo_subset_Icc_self hr)).ne').congr_deriv (by rw [div_div]))
      (fun r hr ↦ by
        have hr_ah : r ∈ Ioo a h := ⟨hr.1, hr.2.trans_le hs.2⟩
        have hr_cc := Ioo_subset_Icc_self hr_ah
        have hr_abi : r ∈ Icc a bi := ⟨hr_cc.1, hr_cc.2.trans hhbi⟩
        have hVr := (hpos r hr_cc).1; have hKr := (hpos r hr_cc).2
        have hWr : B0 ≤ W r := by dsimp [W]; linarith
        have hW_pos : 0 < W r := lt_of_lt_of_le (by positivity) hWr
        have hlog2 := hlogW_gt2 r hr_cc
        have hV_leW : V r ≤ W r := by dsimp [W]; linarith [hB0_exp, Real.exp_pos 2]
        have hK_leW : K r ≤ W r := by dsimp [W]; linarith [hB0_exp, Real.exp_pos 2]
        have hlog_abs : |V r * Real.log (V r / K r)| ≤ 2 * W r * Real.log (W r) := by
          rcases le_or_gt (K r) (V r) with hKV | hVK
          · have h1le : 1 ≤ V r / K r := (one_le_div hKr).mpr hKV
            have hdiv_le : V r / K r ≤ W r ^ 2 := by
              have hKinv : 1 / K r ≤ W r :=
                ((one_div_le_one_div hKr hKlow).mpr (hKlow_on r hr_cc)).trans
                  ((le_max_right (Real.exp 2) (1 / Klow)).trans hWr)
              calc V r / K r = V r * (1 / K r) := div_eq_mul_one_div _ _
                _ ≤ W r * W r := mul_le_mul hV_leW hKinv (by positivity) hW_pos.le
                _ = W r ^ 2 := (sq (W r)).symm
            have hl := Real.log_le_log (div_pos hVr hKr) hdiv_le
            rw [Real.log_pow, Nat.cast_ofNat] at hl
            rw [abs_of_nonneg (mul_nonneg hVr.le (Real.log_nonneg h1le))]
            nlinarith [Real.log_nonneg h1le]
          · have hneg : Real.log (V r / K r) ≤ 0 :=
              Real.log_nonpos (div_nonneg hVr.le hKr.le) ((div_lt_one hKr).mpr hVK).le
            rw [abs_mul, abs_of_pos hVr, abs_of_nonpos hneg, ← Real.log_inv, inv_div]
            have hl : V r * Real.log (K r / V r) ≤ K r := by
              have h2 := mul_le_mul_of_nonneg_left
                (Real.log_le_self (div_nonneg hKr.le hVr.le)) hVr.le
              rwa [mul_div_cancel₀ _ hVr.ne'] at h2
            nlinarith
        have h1Ec : |-lam1 * (1 - Ec r)| ≤ lam1 * (1 + Mc) := by
          rw [abs_mul, abs_neg, abs_of_pos hlam1]
          exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (by
              rw [abs_one, abs_of_nonneg (hEc r hr_abi).1]; linarith [(hEc r hr_abi).2]))
            hlam1.le
        have ht1 : treatedTumorRHS lam1 (Ec r) (V r) (K r) ≤
            2 * lam1 * (1 + Mc) * W r * Real.log (W r) := by
          rw [treatedTumorRHS_def, show -lam1 * V r * Real.log (V r / K r) * (1 - Ec r) =
            (-lam1 * (1 - Ec r)) * (V r * Real.log (V r / K r)) by ring]
          exact (le_abs_self _).trans ((abs_mul _ _).le.trans
            ((mul_le_mul h1Ec hlog_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)))
        have ht2 : treatedVasculatureRHS lam2 b d (Ea r) (V r) (K r) ≤
            b * W r * Real.log (W r) := by
          rw [treatedVasculatureRHS_def]
          have hdiv : b * V r / (1 + Ea r) ≤ b * V r :=
            div_le_self (mul_nonneg hb.le hVr.le) (by linarith [(hEa r hr_abi).1])
          have hbv : b * V r ≤ b * W r * Real.log (W r) := by
            nlinarith [mul_nonneg hb.le hVr.le, mul_nonneg hb.le hW_pos.le]
          linarith [mul_nonneg hlam2 hKr.le,
            mul_nonneg (mul_nonneg hd.le hKr.le) (Real.rpow_nonneg hVr.le ((2 : ℝ) / 3))]
        change (treatedTumorRHS lam1 (Ec r) (V r) (K r) +
          treatedVasculatureRHS lam2 b d (Ea r) (V r) (K r)) / (W r * Real.log (W r)) ≤ CS
        rw [div_le_iff₀ (mul_pos hW_pos (hlogW_pos r (Ioo_subset_Icc_self hr)))]
        dsimp [CS]; nlinarith)
    have hWa : V a + K a + max (Real.exp 2) (1 / Klow) = Va + Ka + B0 := by
      simp [B0, hinitV, hinitK]
    change Real.log (Real.log (V s + K s + max (Real.exp 2) (1 / Klow))) ≤
      Real.log (Real.log (V a + K a + max (Real.exp 2) (1 / Klow))) + CS * (s - a) at hg_upper
    rw [hWa] at hg_upper
    have hexp1 := Real.exp_le_exp.mpr (hg_upper.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (show s - a ≤ bi - a by linarith [hs.2, hhbi])
        hCS.le) (Real.log (Real.log (Va + Ka + B0)))))
    rw [Real.exp_log (hlogW_pos s ⟨hs.1, le_rfl⟩)] at hexp1
    have hexp2 := Real.exp_le_exp.mpr hexp1
    rwa [Real.exp_log (lt_trans (Real.exp_pos 2) (hW_gt_exp2 s hs))] at hexp2
  have hV_le : ∀ s ∈ Icc a h, V s ≤ Vmax := fun s hs ↦ by
    have := hW_le_Vmax s hs; dsimp [W] at this; linarith [(hpos s hs).2, hB0_exp, Real.exp_pos 2]
  have hK_le : ∀ s ∈ Icc a h, K s ≤ Vmax := fun s hs ↦ by
    have := hW_le_Vmax s hs; dsimp [W] at this; linarith [(hpos s hs).1, hB0_exp, Real.exp_pos 2]
  have hK_ge : ∀ s ∈ Icc a h, Kmin ≤ K s := fun s hs ↦ by
    have hlow := exp_lower_of_deriv_ge_neg_mul (c := lam2 + d * Vmax ^ ((2 : ℝ) / 3)) hs.1
      (hK_c.mono (Icc_subset_Icc_right hs.2))
      (fun r hr ↦ (hode r ⟨hr.1, hr.2.trans_le hs.2⟩).2) fun r hr ↦ by
        have hr_cc := Ioo_subset_Icc_self (⟨hr.1, hr.2.trans_le hs.2⟩ : r ∈ Ioo a h)
        rw [treatedVasculatureRHS_def]
        have h1 : 0 ≤ b * V r / (1 + Ea r) :=
          div_nonneg (mul_nonneg hb.le (hpos r hr_cc).1.le)
            (by linarith [(hEa r ⟨hr_cc.1, hr_cc.2.trans hhbi⟩).1])
        have h2 : V r ^ ((2 : ℝ) / 3) ≤ Vmax ^ ((2 : ℝ) / 3) :=
          Real.rpow_le_rpow (hpos r hr_cc).1.le (hV_le r hr_cc) (by norm_num)
        nlinarith [mul_nonneg hd.le (hpos r hr_cc).2.le]
    rw [hinitK] at hlow
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (by linarith [hs.2, hhbi]) (neg_nonpos.mpr (by positivity))))
      hKa.le).trans hlow
  refine fun t ht ↦ ⟨?_, hV_le t ht, hK_ge t ht, hK_le t ht⟩
  let U : ℝ → ℝ := fun s ↦ -Real.log (V s) + Lp
  have hU_ge : ∀ s ∈ Icc a h, max 0 (Real.log Vmax) + LK ≤ U s := fun s hs ↦ by
    have hl := Real.log_le_log (hpos s hs).1 (hV_le s hs)
    dsimp [U, Lp]; linarith [le_max_right (0 : ℝ) (Real.log Vmax)]
  have hU_upper := exp_upper_of_deriv_le_mul (f := U)
    (f' := fun r ↦ lam1 * Real.log (V r / K r) * (1 - Ec r)) (c := cL) ht.1
    (((hV_c.log fun r hr ↦ (hpos r hr).1.ne').neg.add continuousOn_const).mono
      (Icc_subset_Icc_right ht.2))
    (fun r hr ↦ by
      have hr_ah : r ∈ Ioo a h := ⟨hr.1, hr.2.trans_le ht.2⟩
      have hVr := (hpos r (Ioo_subset_Icc_self hr_ah)).1
      exact (((hode r hr_ah).1.log hVr.ne').neg.add_const Lp).congr_deriv (by
        rw [treatedTumorRHS_def]; field_simp [hVr.ne']))
    (fun r hr ↦ by
      have hr_ah : r ∈ Ioo a h := ⟨hr.1, hr.2.trans_le ht.2⟩
      have hr_cc := Ioo_subset_Icc_self hr_ah
      have hr_abi : r ∈ Icc a bi := ⟨hr_cc.1, hr_cc.2.trans hhbi⟩
      have hVr := (hpos r hr_cc).1; have hKr := (hpos r hr_cc).2
      have hUr := hU_ge r hr_cc
      have hLK_nn : 0 ≤ LK := le_trans (abs_nonneg _) (le_max_left _ _)
      have habsV : |Real.log (V r)| ≤ U r := abs_le.mpr
        ⟨by dsimp [U] at hUr ⊢; linarith [le_max_left (0 : ℝ) (Real.log Vmax)],
         (Real.log_le_log hVr (hV_le r hr_cc)).trans
           ((le_max_right (0 : ℝ) (Real.log Vmax)).trans (by linarith))⟩
      have habsK : |Real.log (K r)| ≤ U r := abs_le.mpr
        ⟨by linarith [Real.log_le_log (mul_pos hKa (Real.exp_pos _)) (hK_ge r hr_cc),
            neg_abs_le (Real.log Kmin), le_max_left |Real.log Kmin| |Real.log Vmax|,
            le_max_left (0 : ℝ) (Real.log Vmax)],
         by linarith [Real.log_le_log hKr (hK_le r hr_cc), le_abs_self (Real.log Vmax),
            le_max_right |Real.log Kmin| |Real.log Vmax|, le_max_left (0 : ℝ) (Real.log Vmax)]⟩
      have h1Ec : |1 - Ec r| ≤ 1 + Mc :=
        (abs_sub _ _).trans (by
          rw [abs_one, abs_of_nonneg (hEc r hr_abi).1]; linarith [(hEc r hr_abi).2])
      rw [Real.log_div hVr.ne' hKr.ne']; refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hlam1]
      have hdiff : |Real.log (V r) - Real.log (K r)| ≤ 2 * U r := (abs_sub _ _).trans (by linarith)
      have hmul_ec : |Real.log (V r) - Real.log (K r)| * |1 - Ec r| ≤ 2 * U r * (1 + Mc) :=
        mul_le_mul hdiff h1Ec (abs_nonneg _)
          (by linarith [le_max_left (0 : ℝ) (Real.log Vmax)])
      dsimp [cL]; nlinarith [hmul_ec, hlam1])
  have hUa_nn : 0 ≤ U a := by
    linarith [hU_ge a ⟨le_rfl, hah⟩, le_max_left (0 : ℝ) (Real.log Vmax),
      abs_nonneg (Real.log Kmin), le_max_left |Real.log Kmin| |Real.log Vmax|]
  have hUt : U t ≤ (-Real.log Va + Lp) * Real.exp (cL * (bi - a)) := by
    have h1 := hU_upper.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (show t - a ≤ bi - a by linarith [ht.2, hhbi]) (by positivity)))
      hUa_nn)
    dsimp [U] at h1; rwa [hinitV] at h1
  have hLp_nn : 0 ≤ Lp := by
    have hLK_nn : 0 ≤ LK := le_trans (abs_nonneg _) (le_max_left _ _)
    dsimp [Lp]; linarith [le_max_left (0 : ℝ) (Real.log Vmax)]
  have hlog_ge : -((-Real.log Va + Lp) * Real.exp (cL * (bi - a))) ≤ Real.log (V t) := by
    dsimp [U] at hUt; linarith
  calc Vmin = Real.exp (-((-Real.log Va + Lp) * Real.exp (cL * (bi - a)))) := rfl
    _ ≤ Real.exp (Real.log (V t)) := Real.exp_le_exp.mpr hlog_ge
    _ = V t := Real.exp_log (hpos t ht).1

private lemma exists_subinterval_sol {lam1 lam2 b d a bi Va Ka : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (habi : a ≤ bi)
    (hVa : 0 < Va) (hKa : 0 < Ka) {Ec Ea : ℝ → ℝ}
    (hEc : ContinuousOn Ec (Icc a bi)) (hEa : ContinuousOn Ea (Icc a bi))
    (hnn : ∀ t ∈ Icc a bi, 0 ≤ Ec t ∧ 0 ≤ Ea t) :
    ∃ V K : ℝ → ℝ, V a = Va ∧ K a = Ka ∧
      ContinuousOn V (Icc a bi) ∧ ContinuousOn K (Icc a bi) ∧
      (∀ t ∈ Icc a bi, 0 < V t ∧ 0 < K t) ∧
      ∀ t ∈ Ioo a bi,
        HasDerivAt V (treatedTumorRHS lam1 (Ec t) (V t) (K t)) t ∧
        HasDerivAt K (treatedVasculatureRHS lam2 b d (Ea t) (V t) (K t)) t := by
  obtain ⟨Mc, hMc_ub⟩ := (isCompact_Icc.image_of_continuousOn hEc).bddAbove
  obtain ⟨Ma, hMa_ub⟩ := (isCompact_Icc.image_of_continuousOn hEa).bddAbove
  have hMc : 0 ≤ Mc := (hnn a (left_mem_Icc.mpr habi)).1.trans
    (hMc_ub (mem_image_of_mem _ (left_mem_Icc.mpr habi)))
  have hMa : 0 ≤ Ma := (hnn a (left_mem_Icc.mpr habi)).2.trans
    (hMa_ub (mem_image_of_mem _ (left_mem_Icc.mpr habi)))
  obtain ⟨Vmin, Vmax, Kmin, hVmin, hVmin_Va, hVa_Vmax, hKmin, hKmin_Ka, hKa_Vmax, hbox⟩ :=
    apriori_box_bounds hlam1 hlam2 hb hd habi hMc hMa hVa hKa
  let V1 := Vmin / 2; let V2 := 2 * Vmax; let K1 := Kmin / 2
  have hVmax : 0 < Vmax := hVmin.trans_le (hVmin_Va.trans hVa_Vmax)
  have hV1 : 0 < V1 := half_pos hVmin; have hK1 : 0 < K1 := half_pos hKmin
  obtain ⟨γ, hγ_c, hγ0, hγ_ode, _⟩ := exists_clamped_flow (lam1 := lam1) (lam2 := lam2)
    (b := b) (d := d) (V1 := V1) (V2 := V2) (K1 := K1) (K2 := V2) habi hV1 hK1
    (by dsimp [V1, V2]; linarith) (by dsimp [K1, V2]; linarith [hKmin_Ka, hKa_Vmax])
    hMc hEc hEa (fun t ht ↦ ⟨(hnn t ht).1, hMc_ub (mem_image_of_mem _ ht), (hnn t ht).2⟩) (Va, Ka)
  let V : ℝ → ℝ := fun t ↦ (γ t).1; let K : ℝ → ℝ := fun t ↦ (γ t).2
  have hV_c : ContinuousOn V (Icc a bi) := continuous_fst.comp_continuousOn hγ_c
  have hK_c : ContinuousOn K (Icc a bi) := continuous_snd.comp_continuousOn hγ_c
  have hVa0 : V a = Va := congrArg Prod.fst hγ0; have hKa0 : K a = Ka := congrArg Prod.snd hγ0
  let S : Set ℝ :=
    {h ∈ Icc a bi | ∀ t ∈ Icc a h, Vmin ≤ V t ∧ V t ≤ Vmax ∧ Kmin ≤ K t ∧ K t ≤ Vmax}
  have hS_closed : IsClosed S := IsSeqClosed.isClosed fun u x hu hx ↦ by
    refine ⟨isClosed_Icc.mem_of_tendsto hx (Filter.Eventually.of_forall fun n ↦ (hu n).1),
      fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · exact ⟨ge_of_tendsto' (hV_c.continuousWithinAt (isClosed_Icc.mem_of_tendsto hx
        (Filter.Eventually.of_forall fun n ↦ (hu n).1)) |>.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
          (Filter.Eventually.of_forall fun n ↦ (hu n).1))) fun n ↦ ((hu n).2 (u n)
          ⟨(hu n).1.1, le_rfl⟩).1,
       le_of_tendsto' (hV_c.continuousWithinAt (isClosed_Icc.mem_of_tendsto hx
        (Filter.Eventually.of_forall fun n ↦ (hu n).1)) |>.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
          (Filter.Eventually.of_forall fun n ↦ (hu n).1))) fun n ↦ ((hu n).2 (u n)
          ⟨(hu n).1.1, le_rfl⟩).2.1,
       ge_of_tendsto' (hK_c.continuousWithinAt (isClosed_Icc.mem_of_tendsto hx
        (Filter.Eventually.of_forall fun n ↦ (hu n).1)) |>.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
          (Filter.Eventually.of_forall fun n ↦ (hu n).1))) fun n ↦ ((hu n).2 (u n)
          ⟨(hu n).1.1, le_rfl⟩).2.2.1,
       le_of_tendsto' (hK_c.continuousWithinAt (isClosed_Icc.mem_of_tendsto hx
        (Filter.Eventually.of_forall fun n ↦ (hu n).1)) |>.tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx
          (Filter.Eventually.of_forall fun n ↦ (hu n).1))) fun n ↦ ((hu n).2 (u n)
          ⟨(hu n).1.1, le_rfl⟩).2.2.2⟩
    · obtain ⟨n, hn⟩ := ((tendsto_order.mp hx).1 t hlt).exists
      exact (hu n).2 t ⟨ht.1, hn.le⟩
  obtain ⟨hmax, hhmax, hhmax_le⟩ :=
    (isCompact_Icc.of_isClosed_subset hS_closed fun _ h ↦ h.1).exists_isMaxOn
      ⟨a, left_mem_Icc.mpr habi, fun t ht ↦ by
        obtain rfl : t = a := le_antisymm ht.2 ht.1
        rw [hVa0, hKa0]; exact ⟨hVmin_Va, hVa_Vmax, hKmin_Ka, hKa_Vmax⟩⟩ continuousOn_id
  have hhmax_eq : hmax = bi := by
    by_contra hne
    have hlt : hmax < bi := lt_of_le_of_ne hhmax.1.2 hne
    have hb_at := hhmax.2 hmax ⟨hhmax.1.1, le_rfl⟩
    have hopen : ∀ᶠ s in 𝓝[Icc a bi] hmax, V1 < V s ∧ V s < V2 ∧ K1 < K s ∧ K s < V2 :=
      (((hV_c hmax hhmax.1).eventually
        (Ioo_mem_nhds (show V1 < V hmax by dsimp [V1]; linarith [hb_at.1])
          (show V hmax < V2 by dsimp [V2]; linarith [hb_at.2.1]))).and
        ((hK_c hmax hhmax.1).eventually
          (Ioo_mem_nhds (show K1 < K hmax by dsimp [K1]; linarith [hb_at.2.2.1])
            (show K hmax < V2 by dsimp [V2]; linarith [hb_at.2.2.2])))).mono
        fun _ h ↦ ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
    obtain ⟨δ, hδ, hs⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hopen)
    have hδ_ball : ∀ ⦃y : ℝ⦄, y ∈ Icc a bi → dist y hmax < δ →
        V1 < V y ∧ V y < V2 ∧ K1 < K y ∧ K y < V2 := fun _ hy hdy ↦ hs hdy hy
    let h1 := min bi (hmax + δ / 2)
    have hh1_gt : hmax < h1 := lt_min hlt (by linarith)
    have hh1_le : h1 ≤ bi := min_le_left _ _
    have h_in_open : ∀ s ∈ Icc a h1, V s ∈ Icc V1 V2 ∧ K s ∈ Icc K1 V2 := fun s hs ↦ by
      rcases le_or_gt s hmax with hle | hgt
      · have hb := hhmax.2 s ⟨hs.1, hle⟩
        exact ⟨⟨by dsimp [V1]; linarith, by dsimp [V2]; linarith⟩,
          ⟨by dsimp [K1]; linarith, by dsimp [V2]; linarith⟩⟩
      · have hdist : dist s hmax < δ := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
          have hs_le : s ≤ hmax + δ / 2 := hs.2.trans (min_le_right _ _)
          linarith
        have hsp := hδ_ball ⟨hs.1, hs.2.trans hh1_le⟩ hdist
        exact ⟨⟨hsp.1.le, hsp.2.1.le⟩, ⟨hsp.2.2.1.le, hsp.2.2.2.le⟩⟩
    have hbox1 := hbox (hhmax.1.1.trans hh1_gt.le) hh1_le
      (fun t ht ↦ ⟨(hnn t ht).1, hMc_ub (mem_image_of_mem _ ht)⟩)
      (fun t ht ↦ ⟨(hnn t ht).2, hMa_ub (mem_image_of_mem _ ht)⟩)
      (hV_c.mono (Icc_subset_Icc_right hh1_le)) (hK_c.mono (Icc_subset_Icc_right hh1_le))
      (fun s hs ↦ ⟨hV1.trans_le (h_in_open s hs).1.1, hK1.trans_le (h_in_open s hs).2.1⟩)
      (fun s hs ↦ by
        have hd := hγ_ode s ⟨hs.1, hs.2.trans_le hh1_le⟩
          (h_in_open s (Ioo_subset_Icc_self hs)).1 (h_in_open s (Ioo_subset_Icc_self hs)).2
        exact ⟨hd.fst, hd.snd⟩) hVa0 hKa0
    have := hhmax_le ⟨⟨hhmax.1.1.trans hh1_gt.le, hh1_le⟩, hbox1⟩; dsimp at this; linarith
  subst hhmax_eq
  refine ⟨V, K, hVa0, hKa0, hV_c, hK_c,
    fun t ht ↦ ⟨hVmin.trans_le (hhmax.2 t ht).1, hKmin.trans_le (hhmax.2 t ht).2.2.1⟩,
    fun t ht ↦ ?_⟩
  have ht_cc := Ioo_subset_Icc_self ht
  have hd := hγ_ode t ht
    ⟨by dsimp [V1]; linarith [(hhmax.2 t ht_cc).1], by dsimp [V2]; linarith [(hhmax.2 t ht_cc).2.1]⟩
    ⟨by dsimp [K1]; linarith [(hhmax.2 t ht_cc).2.2.1],
     by dsimp [V2]; linarith [(hhmax.2 t ht_cc).2.2.2]⟩
  exact ⟨hd.fst, hd.snd⟩

/-! ### 3. Uniqueness and Theorem 3 -/

private lemma eqOn_subinterval_of_piecewise_sol {lam1 lam2 b d a bi : ℝ} (habi : a ≤ bi)
    {Ec Ea V₁ K₁ V₂ K₂ : ℝ → ℝ}
    (hEc : ContinuousOn Ec (Icc a bi)) (hEa : ContinuousOn Ea (Icc a bi))
    (hnn : ∀ t ∈ Icc a bi, 0 ≤ Ec t ∧ 0 ≤ Ea t)
    (hV₁_c : ContinuousOn V₁ (Icc a bi)) (hK₁_c : ContinuousOn K₁ (Icc a bi))
    (hV₂_c : ContinuousOn V₂ (Icc a bi)) (hK₂_c : ContinuousOn K₂ (Icc a bi))
    (hpos₁ : ∀ t ∈ Icc a bi, 0 < V₁ t ∧ 0 < K₁ t) (hpos₂ : ∀ t ∈ Icc a bi, 0 < V₂ t ∧ 0 < K₂ t)
    (hode₁ : ∀ t ∈ Ioo a bi, HasDerivAt V₁ (treatedTumorRHS lam1 (Ec t) (V₁ t) (K₁ t)) t ∧
      HasDerivAt K₁ (treatedVasculatureRHS lam2 b d (Ea t) (V₁ t) (K₁ t)) t)
    (hode₂ : ∀ t ∈ Ioo a bi, HasDerivAt V₂ (treatedTumorRHS lam1 (Ec t) (V₂ t) (K₂ t)) t ∧
      HasDerivAt K₂ (treatedVasculatureRHS lam2 b d (Ea t) (V₂ t) (K₂ t)) t)
    (hinitV : V₁ a = V₂ a) (hinitK : K₁ a = K₂ a) :
    EqOn V₁ V₂ (Icc a bi) ∧ EqOn K₁ K₂ (Icc a bi) := by
  have hne : (Icc a bi).Nonempty := ⟨a, left_mem_Icc.mpr habi⟩
  obtain ⟨Mc, hMc_ub⟩ := (isCompact_Icc.image_of_continuousOn hEc).bddAbove
  have hMc : 0 ≤ Mc := (hnn a (left_mem_Icc.mpr habi)).1.trans
    (hMc_ub (mem_image_of_mem _ (left_mem_Icc.mpr habi)))
  obtain ⟨t1, ht1, hmV₁⟩ := isCompact_Icc.exists_isMinOn hne hV₁_c
  obtain ⟨t2, ht2, hmV₂⟩ := isCompact_Icc.exists_isMinOn hne hV₂_c
  obtain ⟨t3, ht3, hmK₁⟩ := isCompact_Icc.exists_isMinOn hne hK₁_c
  obtain ⟨t4, ht4, hmK₂⟩ := isCompact_Icc.exists_isMinOn hne hK₂_c
  obtain ⟨u1, hu1, hMV₁⟩ := isCompact_Icc.exists_isMaxOn hne hV₁_c
  obtain ⟨u2, hu2, hMV₂⟩ := isCompact_Icc.exists_isMaxOn hne hV₂_c
  obtain ⟨u3, hu3, hMK₁⟩ := isCompact_Icc.exists_isMaxOn hne hK₁_c
  obtain ⟨u4, hu4, hMK₂⟩ := isCompact_Icc.exists_isMaxOn hne hK₂_c
  let V1 := min (V₁ t1) (V₂ t2); let V2 := max (V₁ u1) (V₂ u2)
  let K1 := min (K₁ t3) (K₂ t4); let K2 := max (K₁ u3) (K₂ u4)
  have hb1 : ∀ t ∈ Icc a bi, V₁ t ∈ Icc V1 V2 ∧ K₁ t ∈ Icc K1 K2 := fun t ht ↦
    ⟨⟨(min_le_left _ _).trans (hmV₁ ht), (hMV₁ ht).trans (le_max_left _ _)⟩,
     ⟨(min_le_left _ _).trans (hmK₁ ht), (hMK₁ ht).trans (le_max_left _ _)⟩⟩
  have hb2 : ∀ t ∈ Icc a bi, V₂ t ∈ Icc V1 V2 ∧ K₂ t ∈ Icc K1 K2 := fun t ht ↦
    ⟨⟨(min_le_right _ _).trans (hmV₂ ht), (hMV₂ ht).trans (le_max_right _ _)⟩,
     ⟨(min_le_right _ _).trans (hmK₂ ht), (hMK₂ ht).trans (le_max_right _ _)⟩⟩
  obtain ⟨γ, _, _, _, huniq⟩ := exists_clamped_flow (lam1 := lam1) (lam2 := lam2) (b := b) (d := d)
    habi (lt_min (hpos₁ t1 ht1).1 (hpos₂ t2 ht2).1) (lt_min (hpos₁ t3 ht3).2 (hpos₂ t4 ht4).2)
    ((hb1 a (left_mem_Icc.mpr habi)).1.1.trans (hb1 a (left_mem_Icc.mpr habi)).1.2)
    ((hb1 a (left_mem_Icc.mpr habi)).2.1.trans (hb1 a (left_mem_Icc.mpr habi)).2.2)
    hMc hEc hEa (fun t ht ↦ ⟨(hnn t ht).1, hMc_ub (mem_image_of_mem _ ht), (hnn t ht).2⟩)
    (V₁ a, K₁ a)
  have heq1 := huniq (hV₁_c.prodMk hK₁_c) rfl hb1 fun t ht ↦ (hode₁ t ht).1.prodMk (hode₁ t ht).2
  have heq2 := huniq (hV₂_c.prodMk hK₂_c) (Prod.ext hinitV.symm hinitK.symm) hb2
    fun t ht ↦ (hode₂ t ht).1.prodMk (hode₂ t ht).2
  exact ⟨fun t ht ↦ congrArg Prod.fst ((heq1 ht).trans (heq2 ht).symm),
    fun t ht ↦ congrArg Prod.snd ((heq1 ht).trans (heq2 ht).symm)⟩

private lemma piecewise_unique_aux {lam1 lam2 b d : ℝ} :
    ∀ {m : ℕ} {a T : ℝ} {s : Fin (m + 1) → ℝ}, a < T → s 0 = a → s (Fin.last m) = T →
      StrictMono s → ∀ {Ec Ea V₁ K₁ V₂ K₂ : ℝ → ℝ},
      (∀ t ∈ Icc a T, 0 ≤ Ec t ∧ 0 ≤ Ea t) →
      (∀ i : Fin m, ∃ Ec_i Ea_i : ℝ → ℝ,
        ContinuousOn Ec_i (Icc (s i.castSucc) (s i.succ)) ∧
        ContinuousOn Ea_i (Icc (s i.castSucc) (s i.succ)) ∧
        EqOn Ec Ec_i (Ioo (s i.castSucc) (s i.succ)) ∧
        EqOn Ea Ea_i (Ioo (s i.castSucc) (s i.succ))) →
      ContinuousOn V₁ (Icc a T) → ContinuousOn K₁ (Icc a T) →
      ContinuousOn V₂ (Icc a T) → ContinuousOn K₂ (Icc a T) →
      (∀ t ∈ Icc a T, 0 < V₁ t ∧ 0 < K₁ t) → (∀ t ∈ Icc a T, 0 < V₂ t ∧ 0 < K₂ t) →
      (∀ t ∈ Ioo a T, t ∉ Finset.univ.image s →
        HasDerivAt V₁ (treatedTumorRHS lam1 (Ec t) (V₁ t) (K₁ t)) t ∧
        HasDerivAt K₁ (treatedVasculatureRHS lam2 b d (Ea t) (V₁ t) (K₁ t)) t) →
      (∀ t ∈ Ioo a T, t ∉ Finset.univ.image s →
        HasDerivAt V₂ (treatedTumorRHS lam1 (Ec t) (V₂ t) (K₂ t)) t ∧
        HasDerivAt K₂ (treatedVasculatureRHS lam2 b d (Ea t) (V₂ t) (K₂ t)) t) →
      V₁ a = V₂ a → K₁ a = K₂ a → EqOn V₁ V₂ (Icc a T) ∧ EqOn K₁ K₂ (Icc a T)
  | 0, a, T, s, haT, hs0, hsT, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl; rw [← h0] at hsT; linarith [hs0, hsT]
  | m + 1, a, T, s, haT, hs0, hsT, hs_mono, Ec, Ea, V₁, K₁, V₂, K₂, hnn, hpiece,
      hV₁_c, hK₁_c, hV₂_c, hK₂_c, hpos₁, hpos₂, hode₁, hode₂, hinitV, hinitK => by
    have hs01 : a < s 1 := by rw [← hs0]; exact hs_mono (by simp)
    have hs1T : s 1 ≤ T := by rw [← hsT]; exact hs_mono.monotone (Fin.le_last 1)
    have hsub0 : Icc a (s 1) ⊆ Icc a T := Icc_subset_Icc_right hs1T
    obtain ⟨Ec0, Ea0, hEc0_c, hEa0_c, hEc0_eq, hEa0_eq⟩ := hpiece 0
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hs0] at hEc0_c hEa0_c hEc0_eq hEa0_eq
    have hnn0 : ∀ t ∈ Icc a (s 1), 0 ≤ Ec0 t ∧ 0 ≤ Ea0 t := fun t ht ↦
      ⟨nonneg_on_Icc_of_nonneg_on_Ioo hs01 hEc0_c (fun r hr ↦ by
        rw [← hEc0_eq hr]; exact (hnn r ⟨hr.1.le, hr.2.le.trans hs1T⟩).1) t ht,
       nonneg_on_Icc_of_nonneg_on_Ioo hs01 hEa0_c (fun r hr ↦ by
        rw [← hEa0_eq hr]; exact (hnn r ⟨hr.1.le, hr.2.le.trans hs1T⟩).2) t ht⟩
    have hnotD0 : ∀ t ∈ Ioo a (s 1), t ∉ Finset.univ.image s := fun t ht hmem ↦ by
      obtain ⟨j, _, hjt⟩ := Finset.mem_image.mp hmem
      have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp (Fin.lt_def.mp
        (hs_mono.lt_iff_lt.mp (hjt.symm ▸ ht.2))))
      rw [hj0, hs0] at hjt; linarith [ht.1]
    have h0_eq := eqOn_subinterval_of_piecewise_sol hs01.le hEc0_c hEa0_c hnn0
      (hV₁_c.mono hsub0) (hK₁_c.mono hsub0) (hV₂_c.mono hsub0) (hK₂_c.mono hsub0)
      (fun t ht ↦ hpos₁ t (hsub0 ht)) (fun t ht ↦ hpos₂ t (hsub0 ht))
      (fun t ht ↦ by
        rw [← hEc0_eq ht, ← hEa0_eq ht]; exact hode₁ t ⟨ht.1, ht.2.trans_le hs1T⟩ (hnotD0 t ht))
      (fun t ht ↦ by
        rw [← hEc0_eq ht, ← hEa0_eq ht]; exact hode₂ t ⟨ht.1, ht.2.trans_le hs1T⟩ (hnotD0 t ht))
      hinitV hinitK
    rcases eq_or_lt_of_le hs1T with hs1_eq | hs1_lt
    · subst hs1_eq; exact h0_eq
    · let s' : Fin (m + 1) → ℝ := fun j ↦ s j.succ
      have hsub1 : Icc (s 1) T ⊆ Icc a T := Icc_subset_Icc_left hs01.le
      have h1_eq := piecewise_unique_aux (s := s') hs1_lt rfl hsT (hs_mono.comp Fin.strictMono_succ)
        (fun t ht ↦ hnn t (hsub1 ht)) (fun i ↦ hpiece i.succ)
        (hV₁_c.mono hsub1) (hK₁_c.mono hsub1) (hV₂_c.mono hsub1) (hK₂_c.mono hsub1)
        (fun t ht ↦ hpos₁ t (hsub1 ht)) (fun t ht ↦ hpos₂ t (hsub1 ht))
        (fun t ht htD ↦ hode₁ t ⟨hs01.trans ht.1, ht.2⟩ fun hm ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
          · rw [hs0] at ht; linarith [hs01, ht.1]
          · exact htD (Finset.mem_image_of_mem s' (Finset.mem_univ k)))
        (fun t ht htD ↦ hode₂ t ⟨hs01.trans ht.1, ht.2⟩ fun hm ↦ by
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hm
          rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
          · rw [hs0] at ht; linarith [hs01, ht.1]
          · exact htD (Finset.mem_image_of_mem s' (Finset.mem_univ k)))
        (h0_eq.1 ⟨hs01.le, le_rfl⟩) (h0_eq.2 ⟨hs01.le, le_rfl⟩)
      rw [← Icc_union_Icc_eq_Icc hs01.le hs1_lt.le]
      exact ⟨fun t ht ↦ ht.elim (fun h ↦ h0_eq.1 h) (fun h ↦ h1_eq.1 h),
        fun t ht ↦ ht.elim (fun h ↦ h0_eq.2 h) (fun h ↦ h1_eq.2 h)⟩

/-- Uniqueness of `(W^{1,∞}[0, T])²` piecewise-continuous solutions to Eq. (10). -/
theorem piecewiseTreatedSol_unique {lam1 lam2 b d T : ℝ} {m : ℕ}
    (hT : 0 < T) {Ec Ea : ℝ → ℝ} (hnn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Ec t ∧ 0 ≤ Ea t)
    {s : Fin (m + 1) → ℝ} (hs0 : s 0 = 0) (hsT : s (Fin.last m) = T) (hs_mono : StrictMono s)
    (hpiece : ∀ i : Fin m, ∃ Ec_i Ea_i : ℝ → ℝ,
      ContinuousOn Ec_i (Icc (s i.castSucc) (s i.succ)) ∧
      ContinuousOn Ea_i (Icc (s i.castSucc) (s i.succ)) ∧
      EqOn Ec Ec_i (Ioo (s i.castSucc) (s i.succ)) ∧
      EqOn Ea Ea_i (Ioo (s i.castSucc) (s i.succ)))
    {V0 K0 : ℝ} {V₁ K₁ V₂ K₂ : ℝ → ℝ}
    (hsol₁ : IsPiecewiseTreatedSol lam1 lam2 b d Ec Ea T (Finset.univ.image s) V₁ K₁)
    (hsol₂ : IsPiecewiseTreatedSol lam1 lam2 b d Ec Ea T (Finset.univ.image s) V₂ K₂)
    (hinit₁ : V₁ 0 = V0 ∧ K₁ 0 = K0) (hinit₂ : V₂ 0 = V0 ∧ K₂ 0 = K0) :
    EqOn V₁ V₂ (Icc (0 : ℝ) T) ∧ EqOn K₁ K₂ (Icc (0 : ℝ) T) :=
  piecewise_unique_aux hT hs0 hsT hs_mono hnn hpiece
    hsol₁.1 hsol₁.2.1 hsol₂.1 hsol₂.2.1 hsol₁.2.2.2.1 hsol₂.2.2.2.1
    hsol₁.2.2.2.2 hsol₂.2.2.2.2 (hinit₁.1.trans hinit₂.1.symm) (hinit₁.2.trans hinit₂.2.symm)

private lemma piecewise_exist_aux {lam1 lam2 b d : ℝ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) :
    ∀ {m : ℕ} {a T Va Ka : ℝ} {s : Fin (m + 1) → ℝ}, a < T → s 0 = a → s (Fin.last m) = T →
      StrictMono s → 0 < Va → 0 < Ka → ∀ {Ec Ea : ℝ → ℝ},
      (∀ t ∈ Icc a T, 0 ≤ Ec t ∧ 0 ≤ Ea t) →
      (∀ i : Fin m, ∃ Ec_i Ea_i : ℝ → ℝ,
        ContinuousOn Ec_i (Icc (s i.castSucc) (s i.succ)) ∧
        ContinuousOn Ea_i (Icc (s i.castSucc) (s i.succ)) ∧
        EqOn Ec Ec_i (Ioo (s i.castSucc) (s i.succ)) ∧
        EqOn Ea Ea_i (Ioo (s i.castSucc) (s i.succ))) →
      ∃ V K : ℝ → ℝ, V a = Va ∧ K a = Ka ∧
        ContinuousOn V (Icc a T) ∧ ContinuousOn K (Icc a T) ∧
        (∀ t ∈ Icc a T, 0 < V t ∧ 0 < K t) ∧
        ∀ t ∈ Ioo a T, t ∉ Finset.univ.image s →
          HasDerivAt V (treatedTumorRHS lam1 (Ec t) (V t) (K t)) t ∧
          HasDerivAt K (treatedVasculatureRHS lam2 b d (Ea t) (V t) (K t)) t
  | 0, a, T, _, _, s, haT, hs0, hsT, _, _, _, _, _, _, _ => by
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl; rw [← h0] at hsT; linarith [hs0, hsT]
  | m + 1, a, T, Va, Ka, s, haT, hs0, hsT, hs_mono, hVa, hKa, Ec, Ea, hnn, hpiece => by
    have hs01 : a < s 1 := by rw [← hs0]; exact hs_mono (by simp)
    have hs1T : s 1 ≤ T := by rw [← hsT]; exact hs_mono.monotone (Fin.le_last 1)
    obtain ⟨Ec0, Ea0, hEc0_c, hEa0_c, hEc0_eq, hEa0_eq⟩ := hpiece 0
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hs0] at hEc0_c hEa0_c hEc0_eq hEa0_eq
    have hnn0 : ∀ t ∈ Icc a (s 1), 0 ≤ Ec0 t ∧ 0 ≤ Ea0 t := fun t ht ↦
      ⟨nonneg_on_Icc_of_nonneg_on_Ioo hs01 hEc0_c (fun r hr ↦ by
        rw [← hEc0_eq hr]; exact (hnn r ⟨hr.1.le, hr.2.le.trans hs1T⟩).1) t ht,
       nonneg_on_Icc_of_nonneg_on_Ioo hs01 hEa0_c (fun r hr ↦ by
        rw [← hEa0_eq hr]; exact (hnn r ⟨hr.1.le, hr.2.le.trans hs1T⟩).2) t ht⟩
    obtain ⟨V0, K0, hV0a, hK0a, hV0_c, hK0_c, hV0_pos, hV0_ode⟩ :=
      exists_subinterval_sol hlam1 hlam2 hb hd hs01.le hVa hKa hEc0_c hEa0_c hnn0
    rcases eq_or_lt_of_le hs1T with hs1_eq | hs1_lt
    · subst hs1_eq
      refine ⟨V0, K0, hV0a, hK0a, hV0_c, hK0_c, hV0_pos, fun t ht _ ↦ ?_⟩
      rw [hEc0_eq ht, hEa0_eq ht]; exact hV0_ode t ht
    · let s' : Fin (m + 1) → ℝ := fun j ↦ s j.succ
      have hsub1 : Icc (s 1) T ⊆ Icc a T := Icc_subset_Icc_left hs01.le
      obtain ⟨V1, K1, hV1_init, hK1_init, hV1_c, hK1_c, hV1_pos, hV1_ode⟩ :=
        piecewise_exist_aux hlam1 hlam2 hb hd (s := s') hs1_lt rfl hsT
          (hs_mono.comp Fin.strictMono_succ)
          (hV0_pos (s 1) ⟨hs01.le, le_rfl⟩).1 (hV0_pos (s 1) ⟨hs01.le, le_rfl⟩).2
          (fun t ht ↦ hnn t (hsub1 ht)) (fun i ↦ hpiece i.succ)
      let V := ODE.glueTwoPiece (s 1) V0 V1; let K := ODE.glueTwoPiece (s 1) K0 K1
      refine ⟨V, K,
        by dsimp [V]; rw [ODE.glueTwoPiece_of_lt hs01, hV0a],
        by dsimp [K]; rw [ODE.glueTwoPiece_of_lt hs01, hK0a],
        continuousOn_glueTwoPiece_Icc hs01.le hs1_lt.le hV0_c hV1_c hV1_init.symm,
        continuousOn_glueTwoPiece_Icc hs01.le hs1_lt.le hK0_c hK1_c hK1_init.symm,
        fun t ht ↦ ?_, fun t ht htD ↦ ?_⟩
      · dsimp [V, K]
        rcases lt_or_ge t (s 1) with hlt | hge
        · rw [ODE.glueTwoPiece_of_lt hlt, ODE.glueTwoPiece_of_lt hlt]
          exact hV0_pos t ⟨ht.1, hlt.le⟩
        · rw [ODE.glueTwoPiece_of_ge hge, ODE.glueTwoPiece_of_ge hge]
          exact hV1_pos t ⟨hge, ht.2⟩
      · have hne1 : t ≠ s 1 := fun h ↦ htD (h ▸ Finset.mem_image_of_mem s (Finset.mem_univ 1))
        dsimp [V, K]
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · have hd0 := hV0_ode t ⟨ht.1, hlt⟩
          rw [← hEc0_eq ⟨ht.1, hlt⟩, ← hEa0_eq ⟨ht.1, hlt⟩] at hd0
          rw [ODE.glueTwoPiece_of_lt hlt, ODE.glueTwoPiece_of_lt hlt]
          exact ⟨hd0.1.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦
              ODE.glueTwoPiece_of_lt hx _ _),
            hd0.2.congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hlt) fun _ hx ↦
              ODE.glueTwoPiece_of_lt hx _ _)⟩
        · have htD' : t ∉ Finset.univ.image s' := fun hm ↦ by
            obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
            exact htD (Finset.mem_image_of_mem s (Finset.mem_univ k.succ))
          have hd1 := hV1_ode t ⟨hgt, ht.2⟩ htD'
          rw [ODE.glueTwoPiece_of_ge hgt.le, ODE.glueTwoPiece_of_ge hgt.le]
          exact ⟨hd1.1.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hgt) fun _ hx ↦
              ODE.glueTwoPiece_of_ge hx.le _ _),
            hd1.2.congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hgt) fun _ hx ↦
              ODE.glueTwoPiece_of_ge hx.le _ _)⟩

/-- **Theorem 3** (`arxiv.tex:347-351`): Global existence, `(W^{1,∞}[0, T])²` Lipschitz
regularity, positivity, and uniqueness on `[0, T]` for the treated tumor-vasculature ODE system
Eq. (10) with piecewise continuous drug effects. -/
theorem theorem3_piecewise_continuous_wellposed {lam1 lam2 b d T : ℝ} {m : ℕ}
    (hlam1 : 0 < lam1) (hlam2 : 0 ≤ lam2) (hb : 0 < b) (hd : 0 < d) (hT : 0 < T)
    {Ec Ea : ℝ → ℝ} (hnn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ Ec t ∧ 0 ≤ Ea t)
    {s : Fin (m + 1) → ℝ} (hs0 : s 0 = 0) (hsT : s (Fin.last m) = T) (hs_mono : StrictMono s)
    (hpiece : ∀ i : Fin m, ∃ Ec_i Ea_i : ℝ → ℝ,
      ContinuousOn Ec_i (Icc (s i.castSucc) (s i.succ)) ∧
      ContinuousOn Ea_i (Icc (s i.castSucc) (s i.succ)) ∧
      EqOn Ec Ec_i (Ioo (s i.castSucc) (s i.succ)) ∧
      EqOn Ea Ea_i (Ioo (s i.castSucc) (s i.succ)))
    {V0 K0 : ℝ} (hV0 : 0 < V0) (hK0 : 0 < K0) :
    ∃ V K : ℝ → ℝ, V 0 = V0 ∧ K 0 = K0 ∧
      IsPiecewiseTreatedSol lam1 lam2 b d Ec Ea T (Finset.univ.image s) V K ∧
      ∀ V₂ K₂ : ℝ → ℝ, V₂ 0 = V0 → K₂ 0 = K0 →
        IsPiecewiseTreatedSol lam1 lam2 b d Ec Ea T (Finset.univ.image s) V₂ K₂ →
        EqOn V₂ V (Icc (0 : ℝ) T) ∧ EqOn K₂ K (Icc (0 : ℝ) T) := by
  obtain ⟨V, K, hVa, hKa, hV_c, hK_c, hpos, hode⟩ :=
    piecewise_exist_aux hlam1 hlam2 hb hd hT hs0 hsT hs_mono hV0 hK0 hnn hpiece
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr hT.le⟩
  obtain ⟨t1, ht1, hmV⟩ := isCompact_Icc.exists_isMinOn hne hV_c
  obtain ⟨t2, ht2, hMV⟩ := isCompact_Icc.exists_isMaxOn hne hV_c
  obtain ⟨t3, ht3, hmK⟩ := isCompact_Icc.exists_isMinOn hne hK_c
  obtain ⟨t4, ht4, hMK⟩ := isCompact_Icc.exists_isMaxOn hne hK_c
  have hm_pos : 0 < m := by
    by_contra! hm0; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm0
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl; rw [← h0] at hsT; linarith [hs0, hsT]
  let i0 : Fin m := ⟨0, hm_pos⟩
  let B : Finset ℝ := Finset.univ.image fun i : Fin m ↦
    sSup (Classical.choose (hpiece i) '' Icc (s i.castSucc) (s i.succ))
  let Mc := max 0 (B.sup' ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i0)⟩ id)
  let Mlog := max |Real.log (V t1)| |Real.log (V t2)| + max |Real.log (K t3)| |Real.log (K t4)|
  let Lr := lam1 * (1 + Mc) * V t2 * Mlog +
    (lam2 * K t4 + b * V t2 + d * K t4 * V t2 ^ ((2 : ℝ) / 3))
  have hVt2 : 0 ≤ V t2 := (hpos t2 ht2).1.le
  have hKt4 : 0 ≤ K t4 := (hpos t4 ht4).2.le
  have hMlog : 0 ≤ Mlog := by dsimp [Mlog]; positivity
  have hMc0 : 0 ≤ Mc := le_max_left 0 _
  let L : ℝ≥0 := ⟨Lr, by dsimp [Lr]; positivity⟩
  have hder_bnd : ∀ t ∈ Ioo (0 : ℝ) T, t ∉ Finset.univ.image s →
      |treatedTumorRHS lam1 (Ec t) (V t) (K t)| ≤ Lr ∧
      |treatedVasculatureRHS lam2 b d (Ea t) (V t) (K t)| ≤ Lr := by
    intro t ht htD
    have ht_cc := Ioo_subset_Icc_self ht
    obtain ⟨i, hti⟩ := exists_subinterval_of_not_mem_image hs0 hsT ht htD
    have hspec := Classical.choose_spec (Classical.choose_spec (hpiece i))
    have hEc_ic := hspec.1
    have hEc_ieq := hspec.2.2.1
    have hEct : Ec t ≤ Mc := by
      rw [hEc_ieq hti]
      let fn : Fin m → ℝ :=
        fun j ↦ sSup (Classical.choose (hpiece j) '' Icc (s j.castSucc) (s j.succ))
      exact (le_csSup (isCompact_Icc.image_of_continuousOn hEc_ic).bddAbove
        (mem_image_of_mem _ (Ioo_subset_Icc_self hti))).trans
        ((Finset.le_sup' id (Finset.mem_image_of_mem fn (Finset.mem_univ i))).trans
          (le_max_right _ _))
    have hVt := (hpos t ht_cc).1; have hKt := (hpos t ht_cc).2
    have hlogV : |Real.log (V t)| ≤ max |Real.log (V t1)| |Real.log (V t2)| := abs_le.mpr
      ⟨by linarith [Real.log_le_log (hpos t1 ht1).1 (hmV ht_cc), neg_abs_le (Real.log (V t1)),
          le_max_left |Real.log (V t1)| |Real.log (V t2)|],
       by linarith [Real.log_le_log hVt (hMV ht_cc), le_abs_self (Real.log (V t2)),
          le_max_right |Real.log (V t1)| |Real.log (V t2)|]⟩
    have hlogK : |Real.log (K t)| ≤ max |Real.log (K t3)| |Real.log (K t4)| := abs_le.mpr
      ⟨by linarith [Real.log_le_log (hpos t3 ht3).2 (hmK ht_cc), neg_abs_le (Real.log (K t3)),
          le_max_left |Real.log (K t3)| |Real.log (K t4)|],
       by linarith [Real.log_le_log hKt (hMK ht_cc), le_abs_self (Real.log (K t4)),
          le_max_right |Real.log (K t3)| |Real.log (K t4)|]⟩
    constructor
    · rw [treatedTumorRHS_def, Real.log_div hVt.ne' hKt.ne', abs_mul, abs_mul, abs_mul, abs_neg,
        abs_of_pos hlam1, abs_of_pos hVt]
      have h1Ec : |1 - Ec t| ≤ 1 + Mc :=
        (abs_sub _ _).trans (by rw [abs_one, abs_of_nonneg (hnn t ht_cc).1]; linarith)
      have hlog : |Real.log (V t) - Real.log (K t)| ≤ Mlog :=
        (abs_sub _ _).trans (by dsimp [Mlog]; linarith)
      have hm1 := mul_le_mul_of_nonneg_left (hMV ht_cc) hlam1.le
      have hm2 := mul_le_mul hm1 hlog (abs_nonneg _) (by positivity)
      have hm3 := mul_le_mul hm2 h1Ec (abs_nonneg _) (by positivity)
      dsimp [Lr]; nlinarith [mul_nonneg hlam1.le (mul_nonneg (hpos t2 ht2).1.le hMlog),
        mul_nonneg hlam2 (hpos t4 ht4).2.le, mul_nonneg hb.le (hpos t2 ht2).1.le,
        mul_nonneg (mul_nonneg hd.le (hpos t4 ht4).2.le)
          (Real.rpow_nonneg (hpos t2 ht2).1.le ((2 : ℝ) / 3))]
    · rw [treatedVasculatureRHS_def]
      have h1 : |-lam2 * K t| ≤ lam2 * K t4 := by
        rw [abs_mul, abs_neg, abs_of_nonneg hlam2, abs_of_pos hKt]
        exact mul_le_mul_of_nonneg_left (hMK ht_cc) hlam2
      have h2 : |b * V t / (1 + Ea t)| ≤ b * V t2 := by
        rw [abs_of_nonneg (div_nonneg (mul_nonneg hb.le hVt.le) (by linarith [(hnn t ht_cc).2]))]
        exact (div_le_self (mul_nonneg hb.le hVt.le) (by linarith [(hnn t ht_cc).2])).trans
          (mul_le_mul_of_nonneg_left (hMV ht_cc) hb.le)
      have h3 : |d * K t * V t ^ ((2 : ℝ) / 3)| ≤ d * K t4 * V t2 ^ ((2 : ℝ) / 3) := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg hd.le hKt.le) (Real.rpow_nonneg hVt.le _))]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hMK ht_cc) hd.le)
          (Real.rpow_le_rpow hVt.le (hMV ht_cc) (by norm_num)) (Real.rpow_nonneg hVt.le _)
          (by positivity)
      have htri := (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)
      dsimp [Lr]; nlinarith [mul_nonneg hlam1.le (mul_nonneg (by linarith : 0 ≤ 1 + Mc)
        (mul_nonneg (hpos t2 ht2).1.le hMlog))]
  refine ⟨V, K, hVa, hKa, ⟨hV_c, hK_c, ⟨L,
    ODE.lipschitzOnWith_Icc_of_piecewise_hasDerivAt_bound (Finset.univ.image s) hV_c
      fun t ht htD ↦ ⟨_, (hode t ht htD).1, (hder_bnd t ht htD).1⟩,
    ODE.lipschitzOnWith_Icc_of_piecewise_hasDerivAt_bound (Finset.univ.image s) hK_c
      fun t ht htD ↦ ⟨_, (hode t ht htD).2, (hder_bnd t ht htD).2⟩⟩,
    hpos, hode⟩, fun V₂ K₂ hV₂0 hK₂0 hsol₂ ↦
    piecewiseTreatedSol_unique hT hnn hs0 hsT hs_mono hpiece hsol₂
      ⟨hV_c, hK_c, ⟨L,
        ODE.lipschitzOnWith_Icc_of_piecewise_hasDerivAt_bound (Finset.univ.image s) hV_c
          fun t ht htD ↦ ⟨_, (hode t ht htD).1, (hder_bnd t ht htD).1⟩,
        ODE.lipschitzOnWith_Icc_of_piecewise_hasDerivAt_bound (Finset.univ.image s) hK_c
          fun t ht htD ↦ ⟨_, (hode t ht htD).2, (hder_bnd t ht htD).2⟩⟩,
        hpos, hode⟩ ⟨hV₂0, hK₂0⟩ ⟨hVa, hKa⟩⟩

/-! ### 4. Linear Bolus PK Concentration -/

/-- Linear multi-bolus pharmacokinetic plasma concentration Eq. (13). -/
@[expose] def discretePKConcentration (lam sigma : ℝ) {N : ℕ}
    (tDose dose : Fin N → ℝ) (t : ℝ) : ℝ :=
  sigma * Real.exp (-lam * t) *
    ∑ i : Fin N, if tDose i ≤ t then Real.exp (lam * tDose i) * dose i else 0

theorem discretePKConcentration_def (lam sigma : ℝ) {N : ℕ} (tDose dose : Fin N → ℝ) (t : ℝ) :
    discretePKConcentration lam sigma tDose dose t =
      sigma * Real.exp (-lam * t) *
        ∑ i : Fin N, if tDose i ≤ t then Real.exp (lam * tDose i) * dose i else 0 := rfl

theorem discretePKConcentration_apply (lam sigma : ℝ) {N : ℕ} (tDose dose : Fin N → ℝ) (t : ℝ) :
    discretePKConcentration lam sigma tDose dose t =
      sigma * Real.exp (-lam * t) *
        ∑ i : Fin N, if tDose i ≤ t then Real.exp (lam * tDose i) * dose i else 0 := rfl

/-- Before the first dose (`t < tDose i` for all `i`), `c(t) = 0`. -/
theorem discretePKConcentration_eq_zero_of_lt (lam sigma : ℝ) {N : ℕ}
    (tDose dose : Fin N → ℝ) {t : ℝ} (ht : ∀ i : Fin N, t < tDose i) :
    discretePKConcentration lam sigma tDose dose t = 0 := by
  simp only [discretePKConcentration_apply]
  rw [Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (ht i)),
    mul_zero]

/-- On `[t_k, t_{k+1})`, `c(t)` equals the exponential decay of the first `k + 1` boluses. -/
theorem discretePKConcentration_eq_sum_lt (lam sigma : ℝ) {N : ℕ}
    {tDose : Fin N → ℝ} (dose : Fin N → ℝ) (hs : StrictMono tDose)
    (k : Fin N) (hk : k.val + 1 < N) {t : ℝ} (ht : t ∈ Ico (tDose k) (tDose ⟨k.val + 1, hk⟩)) :
    discretePKConcentration lam sigma tDose dose t =
      sigma * Real.exp (-lam * t) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ≤ k), Real.exp (lam * tDose i) * dose i := by
  rw [discretePKConcentration_apply, ← Finset.sum_filter]
  congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hi ↦ by
      by_contra! hgt
      have hsucc : (⟨k.val + 1, hk⟩ : Fin N) ≤ i := Fin.mk_le_of_le_val (Nat.succ_le_of_lt hgt)
      linarith [hs.monotone hsucc, ht.2],
    fun hi ↦ (hs.monotone hi).trans ht.1⟩

/-- After the final bolus (`t ≥ t_{N-1}`), `c(t)` sums all `N` boluses. -/
theorem discretePKConcentration_eq_sum_ge_last (lam sigma : ℝ) {N : ℕ}
    {tDose : Fin N → ℝ} (dose : Fin N → ℝ) (hs : StrictMono tDose)
    (hN : 0 < N) {t : ℝ} (ht : tDose ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤ t) :
    discretePKConcentration lam sigma tDose dose t =
      sigma * Real.exp (-lam * t) * ∑ i : Fin N, Real.exp (lam * tDose i) * dose i := by
  rw [discretePKConcentration_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hle : tDose i ≤ t :=
    (hs.monotone (Fin.mk_le_of_le_val (Nat.le_sub_one_of_lt i.2))).trans ht
  simp only [hle, ↓reduceIte]

/-- Away from bolus times `t ∉ {t_i}`, `c'(t) = -λ c(t)` (Eq. (11)). -/
theorem discretePKConcentration_hasDerivAt (lam sigma : ℝ) {N : ℕ}
    (tDose dose : Fin N → ℝ) {t : ℝ} (ht : t ∉ Finset.univ.image tDose) :
    HasDerivAt (discretePKConcentration lam sigma tDose dose)
      (-lam * discretePKConcentration lam sigma tDose dose t) t := by
  let S0 : ℝ := ∑ i : Fin N, if tDose i ≤ t then Real.exp (lam * tDose i) * dose i else 0
  have hev : discretePKConcentration lam sigma tDose dose =ᶠ[𝓝 t]
      fun r ↦ sigma * Real.exp (-lam * r) * S0 := by
    have hmem_all : ∀ᶠ r in 𝓝 t, ∀ i : Fin N, (tDose i ≤ r ↔ tDose i ≤ t) :=
      eventually_all.mpr fun i ↦ by
        by_cases hi : tDose i ≤ t
        · have hlt : tDose i < t :=
            lt_of_le_of_ne hi fun h ↦ ht (h ▸ Finset.mem_image_of_mem tDose (Finset.mem_univ i))
          filter_upwards [Ioi_mem_nhds (show (tDose i + t) / 2 < t by linarith)] with r hr
          simp only [hi, iff_true]; linarith [hr.out]
        · filter_upwards [Iio_mem_nhds (lt_of_not_ge hi)] with r hr
          simp only [hi, iff_false, not_le]; exact hr
    filter_upwards [hmem_all] with r hr
    simp only [discretePKConcentration_apply, S0, hr]
  have hd : HasDerivAt (fun r ↦ sigma * Real.exp (-lam * r) * S0)
      (-lam * (sigma * Real.exp (-lam * t) * S0)) t := by
    have h1 := (((hasDerivAt_id' t).const_mul (-lam)).exp.const_mul sigma).mul_const S0
    exact h1.congr_deriv (by simp only [mul_one]; ring)
  exact hd.congr_of_eventuallyEq hev

/-- Jump condition `c(t_k⁺) - c(t_k⁻) = σ d_k` at each bolus time `t_k` (Eq. (11)). -/
theorem discretePKConcentration_jump (lam sigma : ℝ) {N : ℕ}
    {tDose : Fin N → ℝ} (dose : Fin N → ℝ) (hs : StrictMono tDose) (k : Fin N) :
    Tendsto (discretePKConcentration lam sigma tDose dose) (𝓝[<] tDose k)
      (𝓝 (discretePKConcentration lam sigma tDose dose (tDose k) - sigma * dose k)) := by
  let S_lt : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i < k), Real.exp (lam * tDose i) * dose i
  have hev : ∀ᶠ t in 𝓝[<] tDose k,
      discretePKConcentration lam sigma tDose dose t = sigma * Real.exp (-lam * t) * S_lt := by
    have hmem : ∀ᶠ t in 𝓝[<] tDose k, ∀ i : Fin N, tDose i ≤ t ↔ i < k :=
      eventually_all.mpr fun i ↦ by
        rcases lt_or_ge i k with hik | hki
        · filter_upwards [Ioo_mem_nhdsLT (hs hik)] with t ht
          exact ⟨fun _ ↦ hik, fun _ ↦ ht.1.le⟩
        · filter_upwards [self_mem_nhdsWithin] with t ht
          exact ⟨fun h ↦ absurd (h.trans_lt ht) (not_lt.mpr (hs.monotone hki)),
            fun h ↦ absurd h (not_lt.mpr hki)⟩
    filter_upwards [hmem] with t ht
    simp only [discretePKConcentration_apply, S_lt, ← Finset.sum_filter]
    congr 2; ext i; simp [ht i]
  have hlim : Tendsto (fun t ↦ sigma * Real.exp (-lam * t) * S_lt) (𝓝[<] tDose k)
      (𝓝 (sigma * Real.exp (-lam * tDose k) * S_lt)) :=
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hval : discretePKConcentration lam sigma tDose dose (tDose k) - sigma * dose k =
      sigma * Real.exp (-lam * tDose k) * S_lt := by
    rw [discretePKConcentration_apply, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun i : Fin N ↦ tDose i ≤ tDose k) =
        insert k (Finset.univ.filter (fun i : Fin N ↦ i < k)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hs.le_iff_le]
      exact le_iff_eq_or_lt
    rw [hfilt, Finset.sum_insert (by simp)]
    have hexp : Real.exp (-lam * tDose k) * Real.exp (lam * tDose k) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    dsimp [S_lt]
    calc sigma * Real.exp (-lam * tDose k) *
          (Real.exp (lam * tDose k) * dose k +
            ∑ x ∈ Finset.univ.filter (· < k), Real.exp (lam * tDose x) * dose x) -
          sigma * dose k
        = sigma * (Real.exp (-lam * tDose k) * Real.exp (lam * tDose k)) * dose k +
            sigma * Real.exp (-lam * tDose k) *
              ∑ x ∈ Finset.univ.filter (· < k), Real.exp (lam * tDose x) * dose x -
            sigma * dose k := by ring
      _ = sigma * Real.exp (-lam * tDose k) * _ := by rw [hexp]; ring
  rw [hval]; exact Tendsto.congr' (hev.mono fun _ h ↦ h.symm) hlim

private lemma intervalIntegral_discretePK_mul (lam sigma T : ℝ) {N : ℕ}
    {tDose dose : Fin N → ℝ} (htDose : ∀ i : Fin N, tDose i ∈ Icc (0 : ℝ) T)
    {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ t in (0 : ℝ)..T, discretePKConcentration lam sigma tDose dose t * g t =
      ∑ i : Fin N, sigma * dose i *
        ∫ t in (tDose i)..T, Real.exp (-lam * (t - tDose i)) * g t := by
  by_cases hN : IsEmpty (Fin N)
  · simp [discretePKConcentration]
  · rw [not_isEmpty_iff] at hN; obtain ⟨i0⟩ := hN
    have hT0 : 0 ≤ T := (htDose i0).1.trans (htDose i0).2
    let F : Fin N → ℝ → ℝ := fun i r ↦
      (Ici (tDose i)).indicator (fun s ↦ sigma * dose i * (Real.exp (-lam * (s - tDose i)) * g s)) r
    have hF_int : ∀ i : Fin N, IntegrableOn (F i) (Ioc (0 : ℝ) T) := fun i ↦
      (((by fun_prop : Continuous fun s ↦
        sigma * dose i * (Real.exp (-lam * (s - tDose i)) * g s)).integrableOn_Ioc).indicator
        measurableSet_Ici)
    have heq : (fun t ↦ discretePKConcentration lam sigma tDose dose t * g t) =
        fun t ↦ ∑ i : Fin N, F i t := by
      ext t
      simp only [discretePKConcentration_apply, F, Finset.mul_sum, Finset.sum_mul,
        Set.indicator_apply, Set.mem_Ici]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · have hexp : Real.exp (-lam * t) * Real.exp (lam * tDose i) =
            Real.exp (-lam * (t - tDose i)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc sigma * Real.exp (-lam * t) * (Real.exp (lam * tDose i) * dose i) * g t
            = sigma * dose i * ((Real.exp (-lam * t) * Real.exp (lam * tDose i)) * g t) := by ring
          _ = sigma * dose i * (Real.exp (-lam * (t - tDose i)) * g t) := by rw [hexp]
      · ring
    have hsum_int : ∀ s : Finset (Fin N),
        IntegrableOn (fun t ↦ ∑ i ∈ s, F i t) (Ioc (0 : ℝ) T) ∧
          ∫ t in Ioc (0 : ℝ) T, ∑ i ∈ s, F i t = ∑ i ∈ s, ∫ t in Ioc (0 : ℝ) T, F i t := by
      intro s
      refine Finset.induction_on s ⟨by simp, by simp⟩ fun a s' ha ih ↦ ?_
      have h1 : (fun t ↦ ∑ i ∈ insert a s', F i t) = fun t ↦ F a t + ∑ i ∈ s', F i t := by
        ext t; exact Finset.sum_insert ha
      rw [h1]
      refine ⟨(hF_int a).add ih.1, ?_⟩
      rw [MeasureTheory.integral_add (hF_int a) ih.1, ih.2, Finset.sum_insert ha]
    rw [heq, intervalIntegral.integral_of_le hT0, (hsum_int Finset.univ).2]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let f : ℝ → ℝ := fun r ↦ sigma * dose i * (Real.exp (-lam * (r - tDose i)) * g r)
    have hf_c : Continuous f := by dsimp [f]; fun_prop
    have h0i := (htDose i).1; have hiT := (htDose i).2
    have hint1 : IntervalIntegrable ((Ici (tDose i)).indicator f) MeasureTheory.volume
        0 (tDose i) :=
      ⟨(hf_c.integrableOn_Ioc).indicator measurableSet_Ici,
       (hf_c.integrableOn_Ioc).indicator measurableSet_Ici⟩
    have hint2 : IntervalIntegrable ((Ici (tDose i)).indicator f) MeasureTheory.volume
        (tDose i) T :=
      ⟨(hf_c.integrableOn_Ioc).indicator measurableSet_Ici,
       (hf_c.integrableOn_Ioc).indicator measurableSet_Ici⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hint1 hint2
    have hleft : ∫ t in (0 : ℝ)..(tDose i), (Ici (tDose i)).indicator f t = 0 := by
      rw [intervalIntegral.integral_of_le h0i, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
        Set.indicator_of_notMem (not_le.mpr ht.2) _
    have hright : ∫ t in (tDose i)..T, (Ici (tDose i)).indicator f t =
        ∫ t in (tDose i)..T, f t := by
      rw [intervalIntegral.integral_of_le hiT, intervalIntegral.integral_of_le hiT]
      exact setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ Set.indicator_of_mem ht.1.le _
    change ∫ t in Ioc (0 : ℝ) T, (Ici (tDose i)).indicator f t = _
    rw [← intervalIntegral.integral_of_le hT0, ← hsplit, hleft, zero_add, hright,
      intervalIntegral.integral_const_mul]

/-- Weak / distributional formulation of the linear bolus PK Cauchy problem Eq. (11). -/
theorem discretePKConcentration_weak_form (lam sigma T : ℝ) {N : ℕ}
    {tDose dose : Fin N → ℝ} (htDose : ∀ i : Fin N, tDose i ∈ Icc (0 : ℝ) T)
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ (Icc (0 : ℝ) T)) (hφT : φ T = 0) :
    ∫ t in (0 : ℝ)..T,
        discretePKConcentration lam sigma tDose dose t * (-deriv φ t + lam * φ t) =
      ∑ i : Fin N, sigma * dose i * φ (tDose i) := by
  by_cases hN : IsEmpty (Fin N)
  · simp [discretePKConcentration]
  · rw [not_isEmpty_iff] at hN; obtain ⟨i0⟩ := hN
    have hT0 : 0 ≤ T := (htDose i0).1.trans (htDose i0).2
    rcases eq_or_lt_of_le hT0 with rfl | hT_pos
    · have ht0 : ∀ i : Fin N, tDose i = 0 := fun i ↦ le_antisymm (htDose i).2 (htDose i).1
      simp [ht0, hφT]
    · have hdφ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hT_pos)).mp hφ
      have hφ_c : ContinuousOn φ (Icc (0 : ℝ) T) := hφ.continuousOn
      let ψ : ℝ → ℝ := fun t ↦ φ (projIcc (0 : ℝ) T hT0 t)
      let dψ : ℝ → ℝ := fun t ↦ derivWithin φ (Icc (0 : ℝ) T) (projIcc (0 : ℝ) T hT0 t)
      have hψ_c : Continuous ψ :=
        hφ_c.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT0)))
          fun t ↦ (projIcc (0 : ℝ) T hT0 t).2
      have hdψ_c : Continuous dψ :=
        hdφ.2.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hT0)))
          fun t ↦ (projIcc (0 : ℝ) T hT0 t).2
      have hcongr_main : ∫ t in (0 : ℝ)..T,
          discretePKConcentration lam sigma tDose dose t * (-deriv φ t + lam * φ t) =
          ∫ t in (0 : ℝ)..T, discretePKConcentration lam sigma tDose dose t *
            (-dψ t + lam * ψ t) := by
        rw [intervalIntegral.integral_of_le hT0, intervalIntegral.integral_of_le hT0,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        have ht_cc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
        have hψt : ψ t = φ t := by simp [ψ, projIcc_of_mem hT0 ht_cc]
        have hdψt : dψ t = deriv φ t := by
          simp only [dψ, projIcc_of_mem hT0 ht_cc]
          exact ((hdφ.1 t ht_cc).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv.symm
        rw [hψt, hdψt]
      have hcongr_rhs : ∫ t in (0 : ℝ)..T,
          discretePKConcentration lam sigma tDose dose t * (-dψ t + lam * ψ t) =
          ∫ t in (0 : ℝ)..T,
            discretePKConcentration lam sigma tDose dose t * ((-dψ + (fun _ : ℝ ↦ lam) * ψ) t) :=
        rfl
      rw [hcongr_main, hcongr_rhs, intervalIntegral_discretePK_mul lam sigma T (dose := dose) htDose
        (hdψ_c.neg.add (continuous_const.mul hψ_c))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hiT := (htDose i).2
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hiT
        (f := fun t ↦ -Real.exp (-lam * (t - tDose i)) * φ t)
        (f' := fun t ↦ Real.exp (-lam * (t - tDose i)) * (-dψ t + lam * ψ t))
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).neg.continuousOn.mul
          (hφ_c.mono (Icc_subset_Icc_left (htDose i).1)))
        (fun t ht ↦ by
          have ht_cc : t ∈ Icc (0 : ℝ) T := ⟨(htDose i).1.trans ht.1.le, ht.2.le⟩
          have hdt : HasDerivAt φ (dψ t) t := by
            simpa only [dψ, projIcc_of_mem hT0 ht_cc] using
              (hdφ.1 t ht_cc).hasDerivWithinAt.hasDerivAt
                (Icc_mem_nhds ((htDose i).1.trans_lt ht.1) ht.2)
          have hψt : ψ t = φ t := by simp [ψ, projIcc_of_mem hT0 ht_cc]
          have hexp : HasDerivAt (fun r ↦ -Real.exp (-lam * (r - tDose i)))
              (lam * Real.exp (-lam * (t - tDose i))) t := by
            have h1 := (((hasDerivAt_id' t).sub_const (tDose i)).const_mul (-lam)).exp.neg
            exact h1.congr_deriv (by simp only [mul_one]; ring)
          rw [hψt]
          exact (hexp.mul hdt).congr_deriv (by ring))
        ((by fun_prop : Continuous fun t ↦
            Real.exp (-lam * (t - tDose i)) * (-dψ t + lam * ψ t)).intervalIntegrable
          (tDose i) T)
      simp only [Pi.add_apply, Pi.neg_apply, Pi.mul_apply]
      rw [hftc, hφT, mul_zero, sub_self, mul_zero, Real.exp_zero]; ring

/-- Closed-form Area Under the Curve Eq. (14). -/
theorem discretePKConcentration_integral_eq (lam sigma T : ℝ) {N : ℕ}
    {tDose dose : Fin N → ℝ} (hlam : lam ≠ 0) (htDose : ∀ i : Fin N, tDose i ∈ Icc (0 : ℝ) T) :
    ∫ t in (0 : ℝ)..T, discretePKConcentration lam sigma tDose dose t =
      (1 / lam) * ∑ i : Fin N, sigma * dose i * (1 - Real.exp (lam * (tDose i - T))) := by
  have h1 := intervalIntegral_discretePK_mul lam sigma T (dose := dose) htDose
    (continuous_const : Continuous fun _ : ℝ ↦ (1 : ℝ))
  simp only [mul_one] at h1
  rw [h1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ -(1 / lam) * Real.exp (-lam * (t - tDose i)))
    (f' := fun t ↦ Real.exp (-lam * (t - tDose i)))
    (fun t _ ↦ by
      have h2 :=
        (((hasDerivAt_id' t).sub_const (tDose i)).const_mul (-lam)).exp.const_mul (-(1 / lam))
      exact h2.congr_deriv (by simp only [mul_one]; field_simp [hlam]))
    ((by fun_prop : Continuous fun t ↦ Real.exp (-lam * (t - tDose i))).intervalIntegrable
      (tDose i) T) (a := tDose i) (b := T)
  rw [hftc, sub_self, mul_zero, Real.exp_zero]
  have hexp : -lam * (T - tDose i) = lam * (tDose i - T) := by ring
  rw [hexp]; ring

/-- **Proposition 1**: Explicit piecewise formula, differential equation
away from bolus times, jump conditions at bolus times, and AUC on `[0, T]`. -/
theorem proposition1_discrete_pk_and_auc (lam sigma T : ℝ) {N : ℕ}
    {tDose : Fin N → ℝ} (dose : Fin N → ℝ) (hlam : lam ≠ 0) (hs : StrictMono tDose)
    (htDose : ∀ i : Fin N, tDose i ∈ Icc (0 : ℝ) T) :
    (∀ t : ℝ, (∀ i : Fin N, t < tDose i) → discretePKConcentration lam sigma tDose dose t = 0) ∧
    (∀ (k : Fin N) (hk : k.val + 1 < N) {t : ℝ}, t ∈ Ico (tDose k) (tDose ⟨k.val + 1, hk⟩) →
      discretePKConcentration lam sigma tDose dose t =
        sigma * Real.exp (-lam * t) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i ≤ k), Real.exp (lam * tDose i) * dose i) ∧
    (∀ (hN : 0 < N) {t : ℝ}, tDose ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ ≤ t →
      discretePKConcentration lam sigma tDose dose t =
        sigma * Real.exp (-lam * t) * ∑ i : Fin N, Real.exp (lam * tDose i) * dose i) ∧
    (∀ {t : ℝ}, t ∉ Finset.univ.image tDose →
      HasDerivAt (discretePKConcentration lam sigma tDose dose)
        (-lam * discretePKConcentration lam sigma tDose dose t) t) ∧
    (∀ k : Fin N, Tendsto (discretePKConcentration lam sigma tDose dose) (𝓝[<] tDose k)
      (𝓝 (discretePKConcentration lam sigma tDose dose (tDose k) - sigma * dose k))) ∧
    (∫ t in (0 : ℝ)..T, discretePKConcentration lam sigma tDose dose t =
      (1 / lam) * ∑ i : Fin N, sigma * dose i * (1 - Real.exp (lam * (tDose i - T)))) :=
  ⟨fun _ ht ↦ discretePKConcentration_eq_zero_of_lt lam sigma tDose dose ht,
   fun k hk _ ht ↦ discretePKConcentration_eq_sum_lt lam sigma dose hs k hk ht,
   fun hN _ ht ↦ discretePKConcentration_eq_sum_ge_last lam sigma dose hs hN ht,
   fun ht ↦ discretePKConcentration_hasDerivAt lam sigma tDose dose ht,
   fun k ↦ discretePKConcentration_jump lam sigma dose hs k,
   discretePKConcentration_integral_eq lam sigma T hlam htDose⟩

/-! ### 5. Average Drug Effects (Eq. (15), Eq. (19), single-interval Emax integral) -/

/-- Time-averaged antiangiogenic drug effect for equal bolus doses `d̄` (Eq. (15)). -/
theorem averageAntiangiogenicEffect_eq (lam_a sigma_a ea dBar T : ℝ) {N : ℕ}
    {tDose : Fin N → ℝ} (hlam : lam_a ≠ 0) (hT : T ≠ 0)
    (htDose : ∀ i : Fin N, tDose i ∈ Icc (0 : ℝ) T) :
    (ea / T) * ∫ t in (0 : ℝ)..T, discretePKConcentration lam_a sigma_a tDose (fun _ ↦ dBar) t =
      (sigma_a * ea * dBar / (T * lam_a)) *
        ((N : ℝ) - ∑ i : Fin N, Real.exp (lam_a * (tDose i - T))) := by
  rw [discretePKConcentration_integral_eq lam_a sigma_a T hlam htDose]
  have hsum : ∑ i : Fin N, sigma_a * dBar * (1 - Real.exp (lam_a * (tDose i - T))) =
      sigma_a * dBar * ((N : ℝ) - ∑ i : Fin N, Real.exp (lam_a * (tDose i - T))) := by
    simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hsum]; field_simp [hlam, hT]

/-- Bioavailability rescaling identity `E_c(σ_c c̃) = k₁ c̃ / (k₂ / σ_c + c̃)`
(Eq. (19)). -/
theorem emaxCytotoxicEffect_rescale {k1 k2 sigma_c cTilde : ℝ}
    (hsigma : sigma_c ≠ 0) (hden : k2 + sigma_c * cTilde ≠ 0) :
    emaxCytotoxicEffect k1 k2 (sigma_c * cTilde) =
      emaxCytotoxicEffect k1 (k2 / sigma_c) cTilde := by
  rw [emaxCytotoxicEffect_def, emaxCytotoxicEffect_def]
  have hden' : k2 / sigma_c + cTilde ≠ 0 := by
    intro h0; apply hden; have := congrArg (· * sigma_c) h0; field_simp [hsigma] at this; linarith
  field_simp [hsigma, hden, hden']

/-- Exact single-interval integral of the Emax cytotoxic effect over `[0, Δ]` under exponential
PK decay (used in `AverageEffects.lean` to analyze Eq. (16)–Eq. (18)). -/
theorem single_dose_emax_integral {lam_c k1 k2 sigma_c dBar : ℝ} (Δ : ℝ)
    (hlam : 0 < lam_c) (hk2 : 0 < k2) (hsd : 0 ≤ sigma_c * dBar) :
    ∫ t in (0 : ℝ)..Δ,
        emaxCytotoxicEffect k1 k2 (sigma_c * dBar * Real.exp (-lam_c * t)) =
      (k1 / lam_c) *
        Real.log ((k2 + sigma_c * dBar) / (k2 + sigma_c * dBar * Real.exp (-lam_c * Δ))) := by
  have hpos : ∀ t : ℝ, 0 < k2 + sigma_c * dBar * Real.exp (-lam_c * t) := fun t ↦
    add_pos_of_pos_of_nonneg hk2 (mul_nonneg hsd (Real.exp_pos _).le)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ -(k1 / lam_c) * Real.log (k2 + sigma_c * dBar * Real.exp (-lam_c * t)))
    (f' := fun t ↦ emaxCytotoxicEffect k1 k2 (sigma_c * dBar * Real.exp (-lam_c * t)))
    (fun t _ ↦ by
      have hd_inner : HasDerivAt (fun r ↦ k2 + sigma_c * dBar * Real.exp (-lam_c * r))
          (sigma_c * dBar * (-lam_c * Real.exp (-lam_c * t))) t := by
        have h1 :=
          (((hasDerivAt_id' t).const_mul (-lam_c)).exp.const_mul (sigma_c * dBar)).const_add k2
        exact h1.congr_deriv (by simp only [mul_one]; ring)
      have hd := (hd_inner.log (hpos t).ne').const_mul (-(k1 / lam_c))
      refine hd.congr_deriv ?_
      rw [emaxCytotoxicEffect_def]; field_simp [hlam.ne', (hpos t).ne'])
    ((Continuous.intervalIntegrable (by
      simp only [emaxCytotoxicEffect_def]
      exact (continuous_const.mul (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).div
        (continuous_const.add (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))))
        fun t ↦ (hpos t).ne') 0 Δ))
  rw [hftc, mul_zero, Real.exp_zero, mul_one,
    Real.log_div (hpos 0 |> fun h ↦ by simpa using h.ne') (hpos Δ).ne']
  ring

end Papers.arxiv_2503_10670

end
