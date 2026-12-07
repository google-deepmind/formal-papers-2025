module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Kyeongsik Nam, Jinwon Sohn,
   "Monotone Curve Estimation via Convex Duality", arXiv:2501.06975 (v2),
   https://arxiv.org/abs/2501.06975v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2501_06975.Defs

import PaperLib.Analysis.Variational.YosidaDomination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.EReal.BigOperators
import Papers.arxiv_2501_06975.MultiMarginalDuality
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Multi-Marginal $c$-Conjugacy Characterization and Counterexample

Formalization of the Bartz–Bauschke–Phan–Wang (2021) Theorem 4.1 characterization,
Proposition `multiconvex` (TFAE characterizations of $c$-conjugacy), and the Case-1
counterexample for $k \ge 2$ without $c$-conjugacy (`MonotoneCurve.tex:562-569`,
`supp_monotone.tex:86-89`) from *Monotone Curve Estimation via Convex Duality*
(`arXiv:2501.06975v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_06975.sum_fenchelConjugate_quadLift_eq_of_isCConjugate`,
  `diagSum_curveFromTuple_eq_of_isCConjugate`,
  `curveFromTuple_mem_zeroSetGamma_of_isCConjugate`,
  `lossH_eq_zero_iff_mem_subdifferential_quadLift_of_isCConjugate`,
  `lossH_eq_zero_iff_eq_curveFromTuple_of_isCConjugate`,
  `bijOn_curveFromTuple_zeroSetGamma_of_isCConjugate`,
  `isCConjugate_of_sum_fenchelConjugate_quadLift_eq`,
  `isCConjugate_of_diagSum_curveFromTuple_and_nonempty`,
  `multiconvex_tfae`
- `Papers.arxiv_2501_06975.exists_isInDuality_proximal_sum_id_empty_zeroSetGamma`
-/

public section

noncomputable section

namespace Papers.arxiv_2501_06975

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace

/-! ### Part 1: Bartz–Bauschke–Phan–Wang Theorem 4.1 & Proposition `multiconvex` -/

section MulticonvexCharacterization

private lemma quadLift_eq_fun_add {k : ℕ} (f : Fin k → ℝ → EReal) (i : Fin k) :
    quadLift f i = fun t ↦ f i t + (quadHalf t : EReal) :=
  funext (quadLift_apply f i)

private lemma isProperLscConvex_fenchelConjugate_real {φ : ℝ → EReal}
    (hφ : IsProperLscConvex φ) :
    IsProperLscConvex (TauCeti.fenchelConjugate (innerₗ ℝ) φ) :=
  isProperLscConvex_iff.mpr
    ⟨TauCeti.isProper_fenchelConjugate_innerₗ hφ.isProper hφ.convex_epigraph
        hφ.lowerSemicontinuous,
      TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ,
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) φ⟩

private lemma fenchelConjugate_add_quadHalf_eq_moreau {φ : ℝ → EReal}
    (hφ : IsProperLscConvex φ) (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ φ t + (quadHalf t : EReal)) s =
      ((TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) φ) 1 s : ℝ) : EReal) := by
  have hmy : ((TauCeti.moreauEnvelope φ 1 s : ℝ) : EReal) =
      ⨅ t : ℝ, (φ t + ((edist s t ^ 2 / (2 * ((1 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) : EReal)) := by
    rw [TauCeti.coe_moreauEnvelope_eq_moreauYosida hφ.isProper hφ.convex_epigraph
      hφ.lowerSemicontinuous (zero_lt_one' ℝ≥0) s, TauCeti.moreauYosida_eq_iInf]
  have hterm : ∀ t : ℝ, (innerₗ ℝ t s : EReal) - (φ t + (quadHalf t : EReal)) =
      (quadHalf s : EReal) -
        (φ t + ((edist s t ^ 2 / (2 * ((1 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) : EReal)) := fun t ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (zero_lt_one' ℝ≥0) s t]
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    cases hφt : φ t using EReal.rec with
    | bot => exact absurd hφt (hφ.ne_bot t)
    | top => simp [EReal.sub_top]
    | coe v =>
        simp only [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff,
          quadHalf_def, Real.dist_eq, sq_abs]
        norm_num; ring
  have hconj : TauCeti.fenchelConjugate (innerₗ ℝ) (fun t ↦ φ t + (quadHalf t : EReal)) s =
      ((quadHalf s - TauCeti.moreauEnvelope φ 1 s : ℝ) : EReal) := by
    rw [TauCeti.fenchelConjugate_apply]; simp_rw [hterm]
    rw [EReal.coe_sub]
    refine le_antisymm (iSup_le fun t ↦ EReal.sub_le_sub le_rfl (hmy ▸ iInf_le _ t)) ?_
    rw [EReal.coe_sub_le_comm, hmy]
    exact le_iInf fun t ↦ EReal.coe_sub_le_comm.mp
      (le_iSup (fun u ↦ (quadHalf s : EReal) -
        (φ u + ((edist s u ^ 2 / (2 * ((1 : ℝ≥0) : ℝ≥0∞)) : ℝ≥0∞) : EReal))) t)
  rw [hconj, EReal.coe_eq_coe_iff]
  have hdec := TauCeti.moreauEnvelope_add_moreauEnvelope_fenchelConjugate_one
    hφ.isProper hφ.convex_epigraph hφ.lowerSemicontinuous s
  have hnorm : ‖s‖ ^ 2 / 2 = quadHalf s := by rw [quadHalf_def, Real.norm_eq_abs, sq_abs]
  linarith

private lemma fenchelConjugate_quadLift_eq_coe_toReal {k : ℕ} {f : Fin k → ℝ → EReal}
    (hf : ∀ i : Fin k, IsProperLscConvex (f i)) (i : Fin k) (s : ℝ) :
    TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s =
      (((TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal : ℝ) : EReal) := by
  rw [quadLift_eq_fun_add, fenchelConjugate_add_quadHalf_eq_moreau (hf i) s, EReal.toReal_coe]

private lemma quadLift_conj_props {k : ℕ} {f : Fin k → ℝ → EReal}
    (hf : ∀ i : Fin k, IsProperLscConvex (f i)) (i : Fin k) :
    let G : ℝ → ℝ := fun s ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal
    ConvexOn ℝ Set.univ G ∧ Differentiable ℝ G ∧
      (∀ s : ℝ, HasDerivAt G (TauCeti.proximalMap (f i) 1 s) s) ∧
      deriv G = TauCeti.proximalMap (f i) 1 := by
  intro G
  have hfc := isProperLscConvex_fenchelConjugate_real (hf i)
  have hG_eq : G = TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) (f i)) 1 := by
    funext s; dsimp [G]
    rw [quadLift_eq_fun_add, fenchelConjugate_add_quadHalf_eq_moreau (hf i) s, EReal.toReal_coe]
  rw [hG_eq]
  have hconv := TauCeti.convexOn_moreauEnvelope hfc.isProper hfc.convex_epigraph
    hfc.lowerSemicontinuous (zero_lt_one' ℝ≥0)
  have hhas : ∀ s : ℝ,
      HasDerivAt (TauCeti.moreauEnvelope (TauCeti.fenchelConjugate (innerₗ ℝ) (f i)) 1)
        (TauCeti.proximalMap (f i) 1 s) s := fun s ↦ by
    have hd := TauCeti.hasDerivAt_moreauEnvelope_real hfc.isProper hfc.convex_epigraph
      hfc.lowerSemicontinuous (zero_lt_one' ℝ≥0) s
    have hprox := TauCeti.proximalMap_add_proximalMap_fenchelConjugate_one
      (hf i).isProper (hf i).convex_epigraph (hf i).lowerSemicontinuous s
    have hyos : TauCeti.yosidaApprox (TauCeti.fenchelConjugate (innerₗ ℝ) (f i)) 1 s =
        TauCeti.proximalMap (f i) 1 s := by
      rw [TauCeti.yosidaApprox_apply]; simp only [NNReal.coe_one, inv_one, one_smul]; linarith
    rwa [hyos] at hd
  exact ⟨hconv, fun s ↦ (hhas s).differentiableAt, hhas, funext fun s ↦ (hhas s).deriv⟩

private lemma hasDerivAt_quadHalf (s : ℝ) : HasDerivAt quadHalf s s := by
  have h : quadHalf = fun t : ℝ ↦ t ^ 2 / 2 := funext quadHalf_def
  rw [h]
  convert ((hasDerivAt_pow 2 s).div_const 2) using 1
  ring

private lemma dom_of_isCConjugate {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℝ → EReal}
    (hf : IsCConjugate f) (i : Fin k) {ψ : ℝ → ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_cont : Continuous ψ)
    (hle : ∀ s : ℝ, ψ s ≤
      quadHalf s - ∑ j ∈ Finset.univ.erase i,
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal) :
    ∀ s : ℝ, ψ s ≤ (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal := by
  have hf' := (isCConjugate_def f).mp hf
  let R : ℝ → ℝ := fun s ↦
    quadHalf s - ∑ j ∈ Finset.univ.erase i,
      (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal
  have hql : quadLift f i = TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (R s : EReal)) := by
    funext t
    rw [quadLift_apply, hf'.2 i t]
    exact cTransformTuple_add_quadHalf_eq_fenchelConjugate hk hf'.1 i t
  have hle_conj : quadLift f i ≤ TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (ψ s : EReal)) := by
    rw [hql]
    exact TauCeti.fenchelConjugate_antitone (innerₗ ℝ) fun s ↦ EReal.coe_le_coe_iff.mpr (hle s)
  have hle_biconj := TauCeti.fenchelConjugate_antitone (innerₗ ℝ) hle_conj
  have hψ_plc := isProperLscConvex_coe hψ_conv hψ_cont
  have hfm := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hψ_plc.convex_epigraph hψ_plc.lowerSemicontinuous hψ_plc.ne_bot
  intro s
  have hs := hle_biconj s
  rw [congrFun hfm s, fenchelConjugate_quadLift_eq_coe_toReal hf'.1 i s,
    EReal.coe_le_coe_iff] at hs
  exact hs

private lemma secant_le_of_convexOn_outside {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {a b : ℝ} (hab : a < b) {s : ℝ} (hs : s ∉ Set.Icc a b) :
    g a + ((g b - g a) / (b - a)) * (s - a) ≤ g s := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rcases lt_or_gt_of_ne (show s ≠ a by intro h; exact hs ⟨h.ge, h.le.trans hab.le⟩) with hsa | has
  · set t : ℝ := (a - s) / (b - s)
    have hbs : 0 < b - s := by linarith
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hbs.le
    have ht1 : t ≤ 1 := (div_le_one hbs).mpr (by linarith)
    have hcomb : (1 - t) * s + t * b = a := by
      dsimp [t]; field_simp [hbs.ne']; ring
    have hconv := hg.2 (Set.mem_univ s) (Set.mem_univ b) (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, hcomb] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hbs.le
    have hlhs : (b - s) * g a = (b - a) * g a + (a - s) * g a := by ring
    have hrhs : (b - s) * ((1 - t) * g s + t * g b) = (b - a) * g s + (a - s) * g b := by
      dsimp [t]; field_simp [hbs.ne']; ring
    rw [hlhs, hrhs] at hmul
    have hdiv : ((g b - g a) / (b - a)) * (s - a) ≤ g s - g a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hba]
      linarith
    linarith
  · have hbs : b < s := by
      by_contra hle; exact hs ⟨has.le, not_lt.mp hle⟩
    set t : ℝ := (b - a) / (s - a)
    have hsa_pos : 0 < s - a := by linarith
    have ht0 : 0 ≤ t := div_nonneg hba.le hsa_pos.le
    have ht1 : t ≤ 1 := (div_le_one hsa_pos).mpr (by linarith)
    have hcomb : (1 - t) * a + t * s = b := by
      dsimp [t]; field_simp [hsa_pos.ne']; ring
    have hconv := hg.2 (Set.mem_univ a) (Set.mem_univ s) (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, hcomb] at hconv
    have hmul := mul_le_mul_of_nonneg_left hconv hsa_pos.le
    have hlhs : (s - a) * g b = (s - b) * g b + (b - a) * g b := by ring
    have hrhs : (s - a) * ((1 - t) * g a + t * g s) = (s - b) * g a + (b - a) * g s := by
      dsimp [t]; field_simp [hsa_pos.ne']; ring
    rw [hlhs, hrhs] at hmul
    have hdiv : ((g b - g a) / (b - a)) * (s - a) ≤ g s - g a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hba]
      linarith
    linarith

private lemma le_secant_of_convexOn_mem_Icc {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {a b : ℝ} (hab : a < b) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    g s ≤ g a + ((g b - g a) / (b - a)) * (s - a) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  set t : ℝ := (s - a) / (b - a)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs.1) hba.le
  have ht1 : t ≤ 1 := (div_le_one hba).mpr (sub_le_sub_right hs.2 a)
  have hcomb : (1 - t) * a + t * b = s := by
    dsimp [t]; field_simp [hba.ne']; ring
  have hconv := hg.2 (Set.mem_univ a) (Set.mem_univ b) (sub_nonneg.mpr ht1) ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hconv
  have hrhs : (1 - t) * g a + t * g b = g a + ((g b - g a) / (b - a)) * (s - a) := by
    dsimp [t]; field_simp [hba.ne']; ring
  linarith

private lemma convexOn_affine (c m a : ℝ) :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦ c + m * (s - a)) := by
  refine ⟨convex_univ, fun x _ y _ α β _ _ hαβ ↦ le_of_eq ?_⟩
  simp only [smul_eq_mul]
  have ha : α * a + β * a = a := by rw [← add_mul, hαβ, one_mul]
  have hc : α * c + β * c = c := by rw [← add_mul, hαβ, one_mul]
  calc c + m * (α * x + β * y - a)
      = (α * c + β * c) + m * (α * x + β * y - (α * a + β * a)) := by rw [ha, hc]
    _ = α * (c + m * (x - a)) + β * (c + m * (y - a)) := by ring

private lemma eq_secant_on_Icc_of_pos_gap {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℝ → EReal}
    (hf : IsCConjugate f) (i : Fin k) {a b : ℝ} (hab : a < b)
    (hpos : ∀ u ∈ Set.Icc a b,
      0 < quadHalf u - ∑ j : Fin k,
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) u).toReal) :
    let G := fun s ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal
    ∀ s ∈ Set.Icc a b, G s = G a + ((G b - G a) / (b - a)) * (s - a) := by
  intro G
  have hf' := (isCConjugate_def f).mp hf
  have hGi := quadLift_conj_props hf'.1 i
  let h : ℝ → ℝ := fun s ↦
    quadHalf s - ∑ j : Fin k, (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal
  have hh_nonneg : ∀ s : ℝ, 0 ≤ h s := fun s ↦
    sub_nonneg.mpr (fenchelConjugate_quadLift_sum_le_real hf.isInDuality s)
  have hh_cont : Continuous h := by
    have hq : Continuous quadHalf := by
      rw [show quadHalf = fun t : ℝ ↦ t ^ 2 / 2 from funext quadHalf_def]
      exact (continuous_id.pow 2).div_const 2
    exact hq.sub (continuous_finsetSum _ fun j _ ↦ (quadLift_conj_props hf'.1 j).2.1.continuous)
  have hne : (Set.Icc a b).Nonempty := ⟨a, left_mem_Icc.mpr hab.le⟩
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hh_cont.continuousOn
  set δ : ℝ := h u₀
  have hδ_pos : 0 < δ := hpos u₀ hu₀
  let L : ℝ → ℝ := fun s ↦ G a + ((G b - G a) / (b - a)) * (s - a)
  have hL_cont : Continuous L :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  have hL_conv : ConvexOn ℝ Set.univ L := convexOn_affine (G a) ((G b - G a) / (b - a)) a
  intro s hs
  apply le_antisymm (le_secant_of_convexOn_mem_Icc hGi.1 hab hs)
  by_contra hlt
  push Not at hlt
  have hdiff_cont : Continuous (fun u ↦ L u - G u) := hL_cont.sub hGi.2.1.continuous
  obtain ⟨c₀, hc₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hdiff_cont.continuousOn
  set M : ℝ := L c₀ - G c₀
  have hM_pos : 0 < M := lt_of_lt_of_le (sub_pos.mpr hlt) (hmax hs)
  set η : ℝ := max 0 (M - δ / 2)
  have hη_lt_M : η < M := max_lt hM_pos (by linarith)
  have hM_sub_η : M - η ≤ δ := by
    have : M - δ / 2 ≤ η := le_max_right _ _
    linarith
  let ψ : ℝ → ℝ := fun u ↦ max (G u) (L u - η)
  have hψ_conv : ConvexOn ℝ Set.univ ψ := hGi.1.sup (hL_conv.add_const (-η))
  have hψ_cont : Continuous ψ := hGi.2.1.continuous.max (hL_cont.sub continuous_const)
  have hψ_le : ∀ u : ℝ, ψ u ≤
      quadHalf u - ∑ j ∈ Finset.univ.erase i,
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) u).toReal := by
    intro u
    have hrhs : quadHalf u - ∑ j ∈ Finset.univ.erase i,
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) u).toReal = G u + h u := by
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) u).toReal)
        (Finset.mem_univ i)
      dsimp only [G, h]
      linarith
    rw [hrhs]
    refine max_le (by linarith [hh_nonneg u]) ?_
    by_cases hu : u ∈ Set.Icc a b
    · have hLu : L u - G u ≤ M := hmax hu
      have hhu : δ ≤ h u := hmin hu
      linarith
    · have hLu : L u ≤ G u := secant_le_of_convexOn_outside hGi.1 hab hu
      have hη0 : 0 ≤ η := le_max_left 0 (M - δ / 2)
      linarith [hh_nonneg u, hη0]
  have hdom := dom_of_isCConjugate hk hf i hψ_conv hψ_cont hψ_le c₀
  have hψc : L c₀ - η ≤ ψ c₀ := le_max_right _ _
  dsimp only [ψ] at hdom
  linarith [hdom, hψc]

private lemma deriv_const_on_open_interval {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℝ → EReal}
    (hf : IsCConjugate f) (i : Fin k) {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    (hI_pos : ∀ u ∈ I,
      0 < quadHalf u - ∑ j : Fin k,
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) u).toReal)
    {s₀ u : ℝ} (hs₀ : s₀ ∈ I) (hu : u ∈ I) :
    deriv (fun s ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal) u =
      deriv (fun s ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal) s₀ := by
  let G := fun s ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal
  set m := min u s₀
  set M := max u s₀
  have hm_mem : m ∈ I := by
    rcases le_total u s₀ with h | h <;> simp [m, h, hu, hs₀]
  have hM_mem : M ∈ I := by
    rcases le_total u s₀ with h | h <;> simp [M, h, hu, hs₀]
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hI_open m hm_mem
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hI_open M hM_mem
  set a := m - ε₁ / 2
  set b := M + ε₂ / 2
  have ha_mem : a ∈ I := hball₁ (by
    rw [Metric.mem_ball, Real.dist_eq, show a - m = -(ε₁ / 2) by dsimp [a]; ring, abs_neg,
      abs_of_pos (half_pos hε₁)]
    linarith)
  have hb_mem : b ∈ I := hball₂ (by
    rw [Metric.mem_ball, Real.dist_eq, show b - M = ε₂ / 2 by dsimp [b]; ring,
      abs_of_pos (half_pos hε₂)]
    linarith)
  have hab : a < b := by
    have : m ≤ M := min_le_max
    dsimp [a, b]; linarith
  have hIcc_sub : Set.Icc a b ⊆ I := hI_conv.ordConnected.out ha_mem hb_mem
  have hsec := eq_secant_on_Icc_of_pos_gap hk hf i hab fun t ht ↦ hI_pos t (hIcc_sub ht)
  have hderiv_at : ∀ z ∈ Set.Ioo a b, deriv G z = (G b - G a) / (b - a) := fun z hz ↦ by
    have hL : HasDerivAt (fun s ↦ G a + ((G b - G a) / (b - a)) * (s - a))
        ((G b - G a) / (b - a)) z := by
      simpa using ((hasDerivAt_id z).sub_const a).const_mul ((G b - G a) / (b - a)) |>.const_add
        (G a)
    have hev : G =ᶠ[𝓝 z] fun s ↦ G a + ((G b - G a) / (b - a)) * (s - a) :=
      Filter.mem_of_superset (Ioo_mem_nhds hz.1 hz.2) fun t ht ↦ hsec t ⟨ht.1.le, ht.2.le⟩
    exact (hL.congr_of_eventuallyEq hev).deriv
  have hu_oo : u ∈ Set.Ioo a b :=
    ⟨by dsimp [a, m]; linarith [min_le_left u s₀], by dsimp [b, M]; linarith [le_max_left u s₀]⟩
  have hs₀_oo : s₀ ∈ Set.Ioo a b :=
    ⟨by dsimp [a, m]; linarith [min_le_right u s₀], by dsimp [b, M]; linarith [le_max_right u s₀]⟩
  rw [hderiv_at u hu_oo, hderiv_at s₀ hs₀_oo]

private lemma convexOn_half_max_sub_sq (a : ℝ) :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦ (max (s - a) 0) ^ 2 / 2) := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ (max (t - a) 0) ^ 2 / 2) (max (s - a) 0) s := by
    intro s
    rcases lt_trichotomy s a with hlt | rfl | hgt
    · have hev : (fun t : ℝ ↦ (max (t - a) 0) ^ 2 / 2) =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) :=
        Filter.mem_of_superset (Iio_mem_nhds hlt) fun t ht ↦ by
          have hle : t - a ≤ 0 := by linarith [Set.mem_Iio.mp ht]
          simp only [Set.mem_ofPred_eq, max_eq_right hle]; norm_num
      have h0 : max (s - a) 0 = 0 := max_eq_right (by linarith)
      rw [h0]
      exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
    · rw [sub_self, max_self, hasDerivAt_iff_tendsto_slope_zero]
      have hbound : ∀ t : ℝ, t ≠ 0 → ‖t⁻¹ • ((max (s + t - s) 0) ^ 2 / 2 -
          (max (s - s) 0) ^ 2 / 2)‖ ≤ |t| / 2 := fun t ht ↦ by
        simp only [add_sub_cancel_left, sub_self, max_self, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div, sub_zero, smul_eq_mul, Real.norm_eq_abs,
          abs_mul, abs_inv, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        by_cases ht0 : 0 ≤ t
        · rw [max_eq_left ht0, abs_of_nonneg (sq_nonneg t), abs_of_nonneg ht0]
          have hdiv : t⁻¹ * (t ^ 2 / 2) = t / 2 := by field_simp [ht]
          linarith
        · rw [max_eq_right (le_of_not_ge ht0)]; norm_num; positivity
      have htend : Tendsto (fun t : ℝ ↦ |t| / 2) (𝓝[≠] 0) (𝓝 0) := by
        simpa using ((continuous_abs.div_const 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' (Filter.Eventually.of_forall fun t ↦ ?_) htend
      · by_cases ht : t = 0
        · subst ht; simp
        · exact hbound t ht
    · have hev : (fun t : ℝ ↦ (max (t - a) 0) ^ 2 / 2) =ᶠ[𝓝 s] fun t ↦ (t - a) ^ 2 / 2 :=
        Filter.mem_of_superset (Ioi_mem_nhds hgt) fun t ht ↦ by
          have : 0 ≤ t - a := by linarith [Set.mem_Ioi.mp ht]
          simp [max_eq_left this]
      have hpos : max (s - a) 0 = s - a := max_eq_left (by linarith)
      rw [hpos]
      have hd : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 / 2) (s - a) s := by
        have hd' : HasDerivAt (fun t : ℝ ↦ (t - a) ^ 2 / 2)
            ((2 : ℕ) * (s - a) ^ (2 - 1) * 1 / 2) s :=
          (((hasDerivAt_id s).sub_const a).pow 2).div_const 2
        convert hd' using 1; ring
      exact hd.congr_of_eventuallyEq hev
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ (max (t - a) 0) ^ 2 / 2) :=
    fun s ↦ (hderiv s).differentiableAt
  refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
    hdiff.differentiableOn ?_
  have hd_eq : deriv (fun t : ℝ ↦ (max (t - a) 0) ^ 2 / 2) = fun s ↦ max (s - a) 0 :=
    funext fun s ↦ (hderiv s).deriv
  rw [hd_eq]
  intro x _ y _ hxy
  exact max_le_max (sub_le_sub_right hxy a) le_rfl

private lemma convexOn_half_max_sub_left_sq (b : ℝ) :
    ConvexOn ℝ Set.univ (fun s : ℝ ↦ (max (b - s) 0) ^ 2 / 2) := by
  have hcomp : (fun s : ℝ ↦ (max (b - s) 0) ^ 2 / 2) =
      (fun u : ℝ ↦ (max (u - (-b)) 0) ^ 2 / 2) ∘ fun s : ℝ ↦ -s := by
    ext s; simp [sub_eq_add_neg, add_comm]
  rw [hcomp]
  have hneg : ConvexOn ℝ Set.univ (fun u : ℝ ↦ (max (u - (-b)) 0) ^ 2 / 2) :=
    convexOn_half_max_sub_sq (-b)
  refine ⟨convex_univ, fun x _ y _ α β hα hβ hαβ ↦ ?_⟩
  have h2 := hneg.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) hα hβ hαβ
  simp only [Function.comp_def, smul_eq_mul] at h2 ⊢
  rwa [show α * -x + β * -y = -(α * x + β * y) by ring] at h2

/-- **Bartz–Bauschke–Phan–Wang (2021) Theorem 4.1 (conjugate sum identity)**: for any $k \ge 1$
and any $c$-conjugate tuple $\mathbf{f} \in \mathcal{A}(\mathbb{R})^k$, the conjugates of the
quadratic lifts $g_i = f_i + q$ satisfy $\sum_{i=1}^k g_i^*(s) = s^2 / 2$ for all $s \in
\mathbb{R}$.
-/
theorem sum_fenchelConjugate_quadLift_eq_of_isCConjugate {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → ℝ → EReal} (hf : IsCConjugate f) (s : ℝ) :
    ∑ i : Fin k, (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal = quadHalf s := by
  have hf' := (isCConjugate_def f).mp hf
  let G : Fin k → ℝ → ℝ := fun j u ↦
    (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) u).toReal
  let h : ℝ → ℝ := fun u ↦ quadHalf u - ∑ j : Fin k, G j u
  have hh_nonneg : ∀ u : ℝ, 0 ≤ h u := fun u ↦
    sub_nonneg.mpr (fenchelConjugate_quadLift_sum_le_real hf.isInDuality u)
  have hh_hasDeriv : ∀ u : ℝ, HasDerivAt h (u - ∑ j : Fin k, deriv (G j) u) u := fun u ↦ by
    have hsum : HasDerivAt (fun t ↦ ∑ j : Fin k, G j t) (∑ j : Fin k, deriv (G j) u) u := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hj := quadLift_conj_props hf'.1 j
      rw [hj.2.2.2]; exact hj.2.2.1 u
    exact (hasDerivAt_quadHalf u).sub hsum
  have hh_cont : Continuous h :=
    continuous_iff_continuousAt.mpr fun u ↦ (hh_hasDeriv u).continuousAt
  by_contra hne
  have hpos_s : 0 < h s :=
    lt_of_le_of_ne (hh_nonneg s) (fun h0 ↦ hne (by dsimp [h] at h0; linarith))
  set s₀ : ℝ := s
  let S_left : Set ℝ := {t : ℝ | t ≤ s₀ ∧ ∀ u ∈ Set.Icc t s₀, 0 < h u}
  let S_right : Set ℝ := {t : ℝ | s₀ ≤ t ∧ ∀ u ∈ Set.Icc s₀ t, 0 < h u}
  have hopen_pos : IsOpen {u : ℝ | 0 < h u} := isOpen_lt continuous_const hh_cont
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hopen_pos s₀ hpos_s
  have hleft_mem : s₀ - ε₀ / 2 ∈ S_left := by
    refine ⟨by linarith, fun u hu ↦ hball₀ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hright_mem : s₀ + ε₀ / 2 ∈ S_right := by
    refine ⟨by linarith, fun u hu ↦ hball₀ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hS_left_ne : S_left.Nonempty := ⟨s₀ - ε₀ / 2, hleft_mem⟩
  have hS_right_ne : S_right.Nonempty := ⟨s₀ + ε₀ / 2, hright_mem⟩
  have hquad_eq : ∀ {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
      (hI_pos : ∀ u ∈ I, 0 < h u) (hs₀I : s₀ ∈ I),
      let A : ℝ := ∑ j : Fin k, deriv (G j) s₀
      ∀ {x y : ℝ}, x < y → Set.Ioo x y ⊆ I →
        h y - (y ^ 2 / 2 - A * y) = h x - (x ^ 2 / 2 - A * x) := by
    intro I hI_open hI_conv hI_pos hs₀I A x y hlt hsub
    let φ : ℝ → ℝ := fun u ↦ h u - (u ^ 2 / 2 - A * u)
    have hφ_cont : Continuous φ :=
      hh_cont.sub (((continuous_id.pow 2).div_const 2).sub (continuous_const.mul continuous_id))
    have hφ_deriv : ∀ u ∈ Set.Ioo x y, HasDerivAt φ 0 u := fun u hu ↦ by
      have hIu : u ∈ I := hsub hu
      have hsum_eq : ∑ j : Fin k, deriv (G j) u = A := Finset.sum_congr rfl fun j _ ↦
        deriv_const_on_open_interval hk hf j hI_open hI_conv hI_pos hs₀I hIu
      have h1 : HasDerivAt h (u - A) u := by simpa only [hsum_eq] using hh_hasDeriv u
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - A * t) (u - A) u := by
        have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
          convert (hasDerivAt_pow 2 u).div_const 2 using 1; ring
        have hm : HasDerivAt (fun t : ℝ ↦ A * t) A u := by
          simpa using (hasDerivAt_id u).const_mul A
        exact hp.sub hm
      exact (h1.sub h2).congr_deriv (sub_self _)
    obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun _ ↦ 0) hlt
      hφ_cont.continuousOn hφ_deriv
    have hne_yx : y - x ≠ 0 := (sub_pos.mpr hlt).ne'
    have h0 : (φ y - φ x) / (y - x) = 0 := hslope.symm
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact sub_eq_zero.mp h0
    · exact absurd h0 hne_yx
  let i₀ : Fin k := ⟨0, hk⟩
  have hGi₀ := quadLift_conj_props hf'.1 i₀
  have hS_left_props : ∀ hL : BddBelow S_left,
      let a := sInf S_left
      a < s₀ ∧ (∀ u ∈ Set.Ioc a s₀, 0 < h u) ∧ h a = 0 := fun hL ↦ by
    intro a
    have ha_lt : a < s₀ := lt_of_le_of_lt (csInf_le hL hleft_mem) (by linarith)
    have hIoc : ∀ u ∈ Set.Ioc a s₀, 0 < h u := fun u hu ↦ by
      obtain ⟨t, ht, htu⟩ := (csInf_lt_iff hL hS_left_ne).mp hu.1
      exact ht.2 u ⟨htu.le, hu.2⟩
    refine ⟨ha_lt, hIoc, le_antisymm ?_ (hh_nonneg a)⟩
    by_contra hpos_a
    push Not at hpos_a
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_pos a hpos_a
    have hmem : a - δ / 2 ∈ S_left := by
      refine ⟨by linarith, fun u hu ↦ ?_⟩
      by_cases hua : u ≤ a + δ / 2
      · refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.1]
      · exact hIoc u ⟨by linarith, hu.2⟩
    have hle := csInf_le hL hmem
    linarith
  have hS_right_props : ∀ hR : BddAbove S_right,
      let b := sSup S_right
      s₀ < b ∧ (∀ u ∈ Set.Ico s₀ b, 0 < h u) ∧ h b = 0 := fun hR ↦ by
    intro b
    have hs₀_lt : s₀ < b := lt_of_lt_of_le (by linarith) (le_csSup hR hright_mem)
    have hIco : ∀ u ∈ Set.Ico s₀ b, 0 < h u := fun u hu ↦ by
      obtain ⟨t, ht, hut⟩ := (lt_csSup_iff hR hS_right_ne).mp hu.2
      exact ht.2 u ⟨hu.1, hut.le⟩
    refine ⟨hs₀_lt, hIco, le_antisymm ?_ (hh_nonneg b)⟩
    by_contra hpos_b
    push Not at hpos_b
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen_pos b hpos_b
    have hmem : b + δ / 2 ∈ S_right := by
      refine ⟨by linarith, fun u hu ↦ ?_⟩
      by_cases hub : b - δ / 2 ≤ u
      · refine hball ?_
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> linarith [hu.2]
      · exact hIco u ⟨hu.1, by linarith⟩
    have hle := le_csSup hR hmem
    linarith
  have hno_left : ¬ BddBelow S_left → ∀ u ≤ s₀, 0 < h u := fun hnb u hu ↦ by
    have hnot : ¬ ∀ t ∈ S_left, u ≤ t := fun h ↦ hnb ⟨u, h⟩
    push Not at hnot
    obtain ⟨t, ht, htu⟩ := hnot
    exact ht.2 u ⟨htu.le, hu⟩
  have hno_right : ¬ BddAbove S_right → ∀ u ≥ s₀, 0 < h u := fun hnb u hu ↦ by
    have hnot : ¬ ∀ t ∈ S_right, t ≤ u := fun h ↦ hnb ⟨u, h⟩
    push Not at hnot
    obtain ⟨t, ht, hut⟩ := hnot
    exact ht.2 u ⟨hu, hut.le⟩
  set A : ℝ := ∑ j : Fin k, deriv (G j) s₀
  by_cases hL : BddBelow S_left <;> by_cases hR : BddAbove S_right
  · -- Case 1: bounded open interval `(a, b)`
    obtain ⟨ha_lt, hIoc, hha⟩ := hS_left_props hL
    obtain ⟨hb_gt, hIco, hhb⟩ := hS_right_props hR
    set a := sInf S_left; set b := sSup S_right
    have hpos_ab : ∀ u ∈ Set.Ioo a b, 0 < h u := fun u hu ↦ by
      rcases le_total u s₀ with hle | hge
      · exact hIoc u ⟨hu.1, hle⟩
      · exact hIco u ⟨hge, hu.2⟩
    have heq_as := hquad_eq isOpen_Ioo (convex_Ioo a b) hpos_ab ⟨ha_lt, hb_gt⟩ ha_lt
      (fun u hu ↦ ⟨hu.1, hu.2.trans hb_gt⟩)
    have heq_sb := hquad_eq isOpen_Ioo (convex_Ioo a b) hpos_ab ⟨ha_lt, hb_gt⟩ hb_gt
      (fun u hu ↦ ⟨ha_lt.trans hu.1, hu.2⟩)
    rw [hha] at heq_as
    rw [hhb] at heq_sb
    have hA_eq : A = (a + b) / 2 := by
      have hba : b - a ≠ 0 := by linarith
      have hdiff : (b - a) * ((a + b) / 2 - A) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · exact absurd h1 hba
      · linarith
    have hs₀_neg : h s₀ = (s₀ - a) * (s₀ - b) / 2 := by rw [hA_eq] at heq_as; linarith
    have hlt0 : (s₀ - a) * (s₀ - b) / 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) two_pos
    linarith
  · -- Case 2: half-line `(a, ∞)`
    obtain ⟨ha_lt, hIoc, hha⟩ := hS_left_props hL
    have hge_pos := hno_right hR
    set a := sInf S_left
    have hpos_Ioi : ∀ u ∈ Set.Ioi a, 0 < h u := fun u hu ↦ by
      rcases le_total u s₀ with hle | hge
      · exact hIoc u ⟨hu, hle⟩
      · exact hge_pos u hge
    have hform : ∀ u : ℝ, a < u → h u = (u - a) ^ 2 / 2 + (a - A) * (u - a) := fun u hu ↦ by
      have heq := hquad_eq isOpen_Ioi (convex_Ioi a) hpos_Ioi ha_lt hu
        (fun t ht ↦ ht.1)
      rw [hha] at heq
      linarith
    have hA_le_a : A ≤ a := by
      by_contra hgt; push Not at hgt
      set u := (a + A) / 2
      have hu_gt : a < u := by dsimp [u]; linarith
      have hhu_pos : 0 < h u := hpos_Ioi u hu_gt
      have hhu_eq := hform u hu_gt
      have hneg : (u - a) ^ 2 / 2 + (a - A) * (u - a) < 0 := by
        dsimp [u]; nlinarith
      linarith
    let ψ : ℝ → ℝ := fun u ↦ G i₀ u + (max (u - a) 0) ^ 2 / 2
    have hψ_conv : ConvexOn ℝ Set.univ ψ := hGi₀.1.add (convexOn_half_max_sub_sq a)
    have hψ_cont : Continuous ψ :=
      hGi₀.2.1.continuous.add ((((continuous_id.sub continuous_const).max continuous_const).pow
        2).div_const 2)
    have hψ_le : ∀ u : ℝ, ψ u ≤
        quadHalf u - ∑ j ∈ Finset.univ.erase i₀, G j u := fun u ↦ by
      have hrhs : quadHalf u - ∑ j ∈ Finset.univ.erase i₀, G j u = G i₀ u + h u := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ G j u) (Finset.mem_univ i₀)
        dsimp only [h]; linarith
      rw [hrhs]; dsimp only [ψ]
      by_cases hu : a < u
      · rw [max_eq_left (by linarith : 0 ≤ u - a), hform u hu]
        nlinarith
      · rw [max_eq_right (by linarith : u - a ≤ 0)]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
        linarith [hh_nonneg u]
    have hdom := dom_of_isCConjugate hk hf i₀ hψ_conv hψ_cont hψ_le s₀
    dsimp only [ψ] at hdom
    rw [max_eq_left (by linarith : 0 ≤ s₀ - a)] at hdom
    nlinarith [sq_pos_of_pos (sub_pos.mpr ha_lt)]
  · -- Case 3: half-line `(-∞, b)`
    have hle_pos := hno_left hL
    obtain ⟨hb_gt, hIco, hhb⟩ := hS_right_props hR
    set b := sSup S_right
    have hpos_Iio : ∀ u ∈ Set.Iio b, 0 < h u := fun u hu ↦ by
      rcases le_total u s₀ with hle | hge
      · exact hle_pos u hle
      · exact hIco u ⟨hge, hu⟩
    have hform : ∀ u : ℝ, u < b → h u = (b - u) ^ 2 / 2 + (A - b) * (b - u) := fun u hu ↦ by
      have heq := hquad_eq isOpen_Iio (convex_Iio b) hpos_Iio hb_gt hu
        (fun t ht ↦ ht.2)
      rw [hhb] at heq
      linarith
    have hb_le_A : b ≤ A := by
      by_contra hlt; push Not at hlt
      set u := (A + b) / 2
      have hu_lt : u < b := by dsimp [u]; linarith
      have hhu_pos : 0 < h u := hpos_Iio u hu_lt
      have hhu_eq := hform u hu_lt
      have hneg : (b - u) ^ 2 / 2 + (A - b) * (b - u) < 0 := by
        dsimp [u]; nlinarith
      linarith
    let ψ : ℝ → ℝ := fun u ↦ G i₀ u + (max (b - u) 0) ^ 2 / 2
    have hψ_conv : ConvexOn ℝ Set.univ ψ := hGi₀.1.add (convexOn_half_max_sub_left_sq b)
    have hψ_cont : Continuous ψ :=
      hGi₀.2.1.continuous.add ((((continuous_const.sub continuous_id).max continuous_const).pow
        2).div_const 2)
    have hψ_le : ∀ u : ℝ, ψ u ≤
        quadHalf u - ∑ j ∈ Finset.univ.erase i₀, G j u := fun u ↦ by
      have hrhs : quadHalf u - ∑ j ∈ Finset.univ.erase i₀, G j u = G i₀ u + h u := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ G j u) (Finset.mem_univ i₀)
        dsimp only [h]; linarith
      rw [hrhs]; dsimp only [ψ]
      by_cases hu : u < b
      · rw [max_eq_left (by linarith : 0 ≤ b - u), hform u hu]
        nlinarith
      · rw [max_eq_right (by linarith : b - u ≤ 0)]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
        linarith [hh_nonneg u]
    have hdom := dom_of_isCConjugate hk hf i₀ hψ_conv hψ_cont hψ_le s₀
    dsimp only [ψ] at hdom
    rw [max_eq_left (by linarith : 0 ≤ b - s₀)] at hdom
    nlinarith [sq_pos_of_pos (sub_pos.mpr hb_gt)]
  · -- Case 4: whole line `ℝ`
    have hpos_univ : ∀ u ∈ (Set.univ : Set ℝ), 0 < h u := fun u _ ↦ by
      rcases le_total u s₀ with hle | hge
      · exact hno_left hL u hle
      · exact hno_right hR u hge
    have hform : ∀ u : ℝ, h u = (u - A) ^ 2 / 2 + h A := fun u ↦ by
      rcases lt_trichotomy u A with hlt | rfl | hgt
      · have heq := hquad_eq isOpen_univ convex_univ hpos_univ (Set.mem_univ s₀) hlt
          (fun _ _ ↦ Set.mem_univ _)
        linarith
      · ring
      · have heq := hquad_eq isOpen_univ convex_univ hpos_univ (Set.mem_univ s₀) hgt
          (fun _ _ ↦ Set.mem_univ _)
        linarith
    have hA_pos : 0 < h A := hpos_univ A (Set.mem_univ _)
    let ψ : ℝ → ℝ := fun u ↦ G i₀ u + h A
    have hψ_conv : ConvexOn ℝ Set.univ ψ := hGi₀.1.add_const (h A)
    have hψ_cont : Continuous ψ := hGi₀.2.1.continuous.add continuous_const
    have hψ_le : ∀ u : ℝ, ψ u ≤
        quadHalf u - ∑ j ∈ Finset.univ.erase i₀, G j u := fun u ↦ by
      have hrhs : quadHalf u - ∑ j ∈ Finset.univ.erase i₀, G j u = G i₀ u + h u := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ G j u) (Finset.mem_univ i₀)
        dsimp only [h]; linarith
      rw [hrhs]; dsimp only [ψ]
      rw [hform u]
      nlinarith [sq_nonneg (u - A)]
    have hdom := dom_of_isCConjugate hk hf i₀ hψ_conv hψ_cont hψ_le A
    dsimp only [ψ] at hdom
    linarith

/-- Proximal sum identity `\eqref{identity}`: for any $k \ge 1$ and $c$-conjugate tuple
$\mathbf{f}$, $\sum_{i=1}^k \mathrm{prox}_{f_i}(s) = s$ for all $s \in \mathbb{R}$. -/
theorem diagSum_curveFromTuple_eq_of_isCConjugate {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → ℝ → EReal} (hf : IsCConjugate f) (s : ℝ) :
    diagSum (curveFromTuple f s) = s := by
  have hf' := (isCConjugate_def f).mp hf
  have hsum_eq : (fun u ↦ ∑ i : Fin k,
      (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) u).toReal) = quadHalf :=
    funext (sum_fenchelConjugate_quadLift_eq_of_isCConjugate hk hf)
  have h1 : HasDerivAt (fun u ↦ ∑ i : Fin k,
      (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) u).toReal)
      (diagSum (curveFromTuple f s)) s := by
    rw [diagSum_def]
    simp only [curveFromTuple_apply_ofLp]
    exact HasDerivAt.fun_sum fun i _ ↦ (quadLift_conj_props hf'.1 i).2.2.1 s
  rw [hsum_eq] at h1
  exact h1.unique (hasDerivAt_quadHalf s)

/-- Under $c$-conjugacy ($k \ge 1$), $\gamma_{\mathbf{f}}(s) \in \Gamma_{\mathbf{f}}$ for every
$s \in \mathbb{R}$. -/
theorem curveFromTuple_mem_zeroSetGamma_of_isCConjugate {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → ℝ → EReal} (hf : IsCConjugate f) (s : ℝ) :
    curveFromTuple f s ∈ zeroSetGamma f := by
  have hf' := (isCConjugate_def f).mp hf
  set x := curveFromTuple f s
  have hsx : diagSum x = s := diagSum_curveFromTuple_eq_of_isCConjugate hk hf s
  have hsub : ∀ i : Fin k,
      s ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f i) (x.ofLp i) := fun i ↦
    (mem_subdifferential_quadLift_tuple_iff hf'.1 i s (x.ofLp i)).mpr
      (curveFromTuple_apply_ofLp f s i)
  have hfy : ∀ i : Fin k,
      quadLift f i (x.ofLp i) +
        TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s = ((x.ofLp i * s : ℝ) : EReal) := by
    intro i
    have h := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ ℝ)).mp (hsub i)
    simpa only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm s] using h
  have hql_coe : ∀ i : Fin k,
      quadLift f i (x.ofLp i) =
        ((x.ofLp i * s - (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal : ℝ) :
          EReal) := fun i ↦ by
    have h := hfy i
    rw [fenchelConjugate_quadLift_eq_coe_toReal hf'.1 i s] at h
    have h' := congrArg (· +
      ((-(TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal : ℝ) : EReal)) h
    dsimp only at h'
    rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
      ← EReal.coe_add] at h'
    simpa only [sub_eq_add_neg] using h'
  rw [mem_zeroSetGamma_iff, lossH_eq_tildeLossH_quadLift, tildeLossH_def]
  have hsum : ∑ i : Fin k, quadLift f i (x.ofLp i) =
      ((∑ i : Fin k,
        (x.ofLp i * s - (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal) : ℝ) :
        EReal) := by
    rw [EReal.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ ↦ hql_coe i
  rw [hsum, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← diagSum_def, hsx,
    sum_fenchelConjugate_quadLift_eq_of_isCConjugate hk hf s, tildeCost_def, hsx, quadHalf_def]
  ring

/-- Sharp characterization of $H(\mathbf{x}; \mathbf{f}) = 0$ via subdifferentials of the
quadratic lifts under $c$-conjugacy (`MonotoneCurve.tex:569`). -/
theorem lossH_eq_zero_iff_mem_subdifferential_quadLift_of_isCConjugate {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → ℝ → EReal} (hf : IsCConjugate f) (x : EuclideanSpace ℝ (Fin k)) :
    lossH f x = 0 ↔
      ∀ i : Fin k, diagSum x ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f i) (x.ofLp i) := by
  have hf' := (isCConjugate_def f).mp hf
  refine ⟨mem_subdifferential_quadLift_of_lossH_eq_zero hf.isInDuality, fun hsub ↦ ?_⟩
  have hx_eq : x = curveFromTuple f (diagSum x) := by
    ext i
    rw [curveFromTuple_apply_ofLp]
    exact (mem_subdifferential_quadLift_tuple_iff hf'.1 i (diagSum x) (x.ofLp i)).mp (hsub i)
  rw [hx_eq]
  exact mem_zeroSetGamma_iff.mp (curveFromTuple_mem_zeroSetGamma_of_isCConjugate hk hf (diagSum x))

/-- Sharp characterization of $H(\mathbf{x}; \mathbf{f}) = 0$ via the diagonal curve
$\gamma_{\mathbf{f}}$ under $c$-conjugacy (`MonotoneCurve.tex:569`). -/
theorem lossH_eq_zero_iff_eq_curveFromTuple_of_isCConjugate {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → ℝ → EReal} (hf : IsCConjugate f) (x : EuclideanSpace ℝ (Fin k)) :
    lossH f x = 0 ↔ x = curveFromTuple f (diagSum x) := by
  have hf' := (isCConjugate_def f).mp hf
  rw [lossH_eq_zero_iff_mem_subdifferential_quadLift_of_isCConjugate hk hf x, PiLp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [curveFromTuple_apply_ofLp]
  exact mem_subdifferential_quadLift_tuple_iff hf'.1 i (diagSum x) (x.ofLp i)

/-- Under $c$-conjugacy ($k \ge 1$), $\gamma_{\mathbf{f}} : \mathbb{R} \to \Gamma_{\mathbf{f}}$
and $s : \Gamma_{\mathbf{f}} \to \mathbb{R}$ are mutually inverse bijections. -/
theorem bijOn_curveFromTuple_zeroSetGamma_of_isCConjugate {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → ℝ → EReal} (hf : IsCConjugate f) :
    Set.BijOn (curveFromTuple f) Set.univ (zeroSetGamma f) ∧
      Set.BijOn diagSum (zeroSetGamma f) Set.univ := by
  have hright := diagSum_curveFromTuple_eq_of_isCConjugate hk hf
  have hmem := curveFromTuple_mem_zeroSetGamma_of_isCConjugate hk hf
  have hleft : ∀ x ∈ zeroSetGamma f, curveFromTuple f (diagSum x) = x := fun x hx ↦
    ((lossH_eq_zero_iff_eq_curveFromTuple_of_isCConjugate hk hf x).mp
      (mem_zeroSetGamma_iff.mp hx)).symm
  refine ⟨⟨fun s _ ↦ hmem s, fun s₁ _ s₂ _ hs ↦ ?_,
      fun x hx ↦ ⟨diagSum x, Set.mem_univ _, hleft x hx⟩⟩,
    ⟨fun _ _ ↦ Set.mem_univ _, fun x₁ hx₁ x₂ hx₂ hs ↦ ?_,
      fun s _ ↦ ⟨curveFromTuple f s, hmem s, hright s⟩⟩⟩
  · have := congrArg diagSum hs; rwa [hright s₁, hright s₂] at this
  · rw [← hleft x₁ hx₁, ← hleft x₂ hx₂, hs]

/-- Converse of the conjugate sum identity: if $\mathbf{f}$ is in duality and
$\sum_{i=1}^k g_i^*(s) = s^2 / 2$ for all $s \in \mathbb{R}$, then $\mathbf{f}$ is $c$-conjugate.
-/
theorem isCConjugate_of_sum_fenchelConjugate_quadLift_eq {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → ℝ → EReal} (hf : IsInDuality f)
    (hsum : ∀ s : ℝ,
      ∑ i : Fin k, (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal = quadHalf s) :
    IsCConjugate f := by
  have hf' := (isInDuality_def f).mp hf
  rw [isCConjugate_def]
  refine ⟨hf'.1, fun i t ↦ ?_⟩
  have hct := cTransformTuple_add_quadHalf_eq_fenchelConjugate hk hf'.1 i t
  have hres : (fun s : ℝ ↦ ((quadHalf s - ∑ j ∈ Finset.univ.erase i,
      (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal : ℝ) : EReal)) =
      TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) := by
    funext s
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j ↦ (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal) (Finset.mem_univ i)
    have hsub : quadHalf s - ∑ j ∈ Finset.univ.erase i,
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) s).toReal =
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal := by
      linarith [hsum s]
    rw [hsub, ← fenchelConjugate_quadLift_eq_coe_toReal hf'.1 i s]
  rw [hres] at hct
  have hql := isProperLscConvex_quadLift hf'.1 i
  have hfm := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hql.convex_epigraph hql.lowerSemicontinuous hql.ne_bot
  rw [congrFun hfm t, quadLift_apply] at hct
  have hsub := congrArg (· - (quadHalf t : EReal)) hct
  rw [EReal.add_sub_cancel_right, EReal.add_sub_cancel_right] at hsub
  exact hsub.symm

/-- Converse of `\eqref{identity}`: if $\mathbf{f}$ is in duality,
$\sum_{i=1}^k \mathrm{prox}_{f_i}(s) = s$ for all $s \in \mathbb{R}$, and $\Gamma_{\mathbf{f}}$
is nonempty, then $\mathbf{f}$ is $c$-conjugate. -/
theorem isCConjugate_of_diagSum_curveFromTuple_and_nonempty {k : ℕ} (hk : 1 ≤ k)
    {f : Fin k → ℝ → EReal} (hf : IsInDuality f)
    (hid : ∀ s : ℝ, diagSum (curveFromTuple f s) = s) (hne : (zeroSetGamma f).Nonempty) :
    IsCConjugate f := by
  have hf' := (isInDuality_def f).mp hf
  let G : Fin k → ℝ → ℝ := fun j u ↦
    (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f j) u).toReal
  let h : ℝ → ℝ := fun u ↦ quadHalf u - ∑ j : Fin k, G j u
  have hh_deriv : ∀ u : ℝ, HasDerivAt h 0 u := fun u ↦ by
    have hsum : HasDerivAt (fun t ↦ ∑ j : Fin k, G j t) (diagSum (curveFromTuple f u)) u := by
      rw [diagSum_def]; simp only [curveFromTuple_apply_ofLp]
      exact HasDerivAt.fun_sum fun j _ ↦ (quadLift_conj_props hf'.1 j).2.2.1 u
    rw [hid u] at hsum
    exact ((hasDerivAt_quadHalf u).sub hsum).congr_deriv (sub_self _)
  obtain ⟨x₀, hx₀⟩ := hne
  set s₀ := diagSum x₀
  have hh_s₀ : h s₀ = 0 := by
    have hsub := mem_subdifferential_quadLift_of_lossH_eq_zero hf (mem_zeroSetGamma_iff.mp hx₀)
    have hfy : ∀ j : Fin k,
        quadLift f j (x₀.ofLp j) + (G j s₀ : EReal) = ((x₀.ofLp j * s₀ : ℝ) : EReal) := fun j ↦ by
      have h1 := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ ℝ)).mp (hsub j)
      rw [fenchelConjugate_quadLift_eq_coe_toReal hf'.1 j s₀] at h1
      simpa only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, s₀, G, mul_comm] using h1
    have hql_coe : ∀ j : Fin k,
        quadLift f j (x₀.ofLp j) = ((x₀.ofLp j * s₀ - G j s₀ : ℝ) : EReal) := fun j ↦ by
      have h1 := congrArg (· + ((-G j s₀ : ℝ) : EReal)) (hfy j)
      dsimp only at h1
      rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
        ← EReal.coe_add] at h1
      simpa only [sub_eq_add_neg] using h1
    have hx₀_tilde := mem_zeroSetGamma_iff.mp hx₀
    rw [lossH_eq_tildeLossH_quadLift, tildeLossH_def] at hx₀_tilde
    have hsum_ql : ∑ j : Fin k, quadLift f j (x₀.ofLp j) =
        ((∑ j : Fin k, (x₀.ofLp j * s₀ - G j s₀) : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ hql_coe j
    rw [hsum_ql, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
      Finset.sum_sub_distrib, ← Finset.sum_mul, ← diagSum_def, tildeCost_def] at hx₀_tilde
    change s₀ * s₀ - ∑ j : Fin k, G j s₀ + -(s₀ ^ 2 / 2) = 0 at hx₀_tilde
    dsimp only [h]; rw [quadHalf_def]
    linarith
  refine isCConjugate_of_sum_fenchelConjugate_quadLift_eq hk hf fun s ↦ ?_
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hh_deriv u).differentiableAt)
    (fun u ↦ (hh_deriv u).deriv) s s₀
  rw [hh_s₀] at hconst
  dsimp only [h] at hconst
  linarith

/-- **Proposition `multiconvex`** (`MonotoneCurve.tex:562-565`) combined with Bartz–Bauschke–
Phan–Wang (2021) Theorem 4.1: for $k \ge 1$ and $\mathbf{f} \in \mathcal{A}(\mathbb{R})^k$ in
duality, the five characterizations of $c$-conjugacy are equivalent. -/
theorem multiconvex_tfae {k : ℕ} (hk : 1 ≤ k) {f : Fin k → ℝ → EReal} (hf : IsInDuality f) :
    List.TFAE [
      IsCConjugate f,
      IsMaxCoordMonotone (zeroSetGamma f),
      diagImage (zeroSetGamma f) = Set.univ,
      (∀ s : ℝ, diagSum (curveFromTuple f s) = s) ∧ (zeroSetGamma f).Nonempty,
      ∀ s : ℝ, ∑ i : Fin k,
        (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal = quadHalf s] := by
  have h15 : IsCConjugate f → ∀ s : ℝ, ∑ i : Fin k,
      (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal = quadHalf s :=
    sum_fenchelConjugate_quadLift_eq_of_isCConjugate hk
  have h51 : (∀ s : ℝ, ∑ i : Fin k,
      (TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s).toReal = quadHalf s) →
      IsCConjugate f :=
    isCConjugate_of_sum_fenchelConjugate_quadLift_eq hk hf
  have h13 : IsCConjugate f → diagImage (zeroSetGamma f) = Set.univ := fun hcc ↦
    Set.eq_univ_iff_forall.mpr fun s ↦ by
      rw [mem_diagImage_iff]
      exact ⟨curveFromTuple f s, curveFromTuple_mem_zeroSetGamma_of_isCConjugate hk hcc s,
        diagSum_curveFromTuple_eq_of_isCConjugate hk hcc s⟩
  have h23 : IsMaxCoordMonotone (zeroSetGamma f) ↔ diagImage (zeroSetGamma f) = Set.univ := by
    rw [isMaxCoordMonotone_iff_diagImage_eq_univ hk (zeroSetGamma f)]
    exact and_iff_right (isCoordMonotone_zeroSetGamma hf)
  have h34 : diagImage (zeroSetGamma f) = Set.univ →
      (∀ s : ℝ, diagSum (curveFromTuple f s) = s) ∧ (zeroSetGamma f).Nonempty := fun hdiag ↦ by
    have hex : ∀ s : ℝ, ∃ x ∈ zeroSetGamma f, diagSum x = s := fun s ↦ by
      have hs : s ∈ diagImage (zeroSetGamma f) := by rw [hdiag]; trivial
      rwa [mem_diagImage_iff] at hs
    refine ⟨fun s ↦ ?_, ?_⟩
    · obtain ⟨x, hx, hxs⟩ := hex s
      have heq := curveFromTuple_diagSum_of_mem_zeroSetGamma hf hx
      rw [hxs] at heq
      rw [← heq, hxs]
    · obtain ⟨x, hx, _⟩ := hex 0
      exact ⟨x, hx⟩
  have h41 : ((∀ s : ℝ, diagSum (curveFromTuple f s) = s) ∧ (zeroSetGamma f).Nonempty) →
      IsCConjugate f := fun ⟨hid, hne⟩ ↦
    isCConjugate_of_diagSum_curveFromTuple_and_nonempty hk hf hid hne
  refine List.tfae_of_forall (b := IsCConjugate f) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact ⟨fun h ↦ h41 (h34 (h23.mp h)), fun h ↦ h23.mpr (h13 h)⟩
  · exact ⟨fun h ↦ h41 (h34 h), h13⟩
  · exact ⟨h41, fun h ↦ h34 (h13 h)⟩
  · exact ⟨h51, h15⟩

end MulticonvexCharacterization

/-! ### Part 2: Case-1 Formalization Note Counterexample for `k ≥ 2` -/

section Counterexample

private lemma sq_sum_le_card_mul_sum_sq {k : ℕ} (x : Fin k → ℝ) :
    (∑ i : Fin k, x i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, (x i) ^ 2 := by
  have h0 : (0 : ℝ) ≤ ∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have hexp : ∑ i : Fin k, ∑ j : Fin k, (x i - x j) ^ 2 =
      2 * ((k : ℝ) * ∑ i : Fin k, (x i) ^ 2) - 2 * (∑ i : Fin k, x i) ^ 2 := by
    have h1 : ∀ i j : Fin k, (x i - x j) ^ 2 = (x i) ^ 2 - 2 * (x i * x j) + (x j) ^ 2 :=
      fun i j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    ring
  linarith

/-- **Case-1 Formalization Note for $k \ge 2$** (`MonotoneCurve.tex:569`,
`supp_monotone.tex:86-89`): for every $k \ge 2$, the shifted quadratic tuple
$f_i(t) = \frac{k-1}{2} t^2 + 1$ lies in duality position, satisfies
$\sum_{i=1}^k \mathrm{prox}_{f_i}(s) = s$ for all $s \in \mathbb{R}$, and satisfies
$s(\mathbf{0}) \in \partial g_i(0)$ for all $i$, yet $\Gamma_{\mathbf{f}} = \emptyset$
(so $H(\mathbf{0}; \mathbf{f}) \ne 0$, $S(\Gamma_{\mathbf{f}}) \ne \mathbb{R}$, and $\mathbf{f}$
is not $c$-conjugate). -/
theorem exists_isInDuality_proximal_sum_id_empty_zeroSetGamma {k : ℕ} (hk : 2 ≤ k) :
    ∃ f : Fin k → ℝ → EReal,
      IsInDuality f ∧
      (∀ s : ℝ, diagSum (curveFromTuple f s) = s) ∧
      (∀ i : Fin k, diagSum (0 : EuclideanSpace ℝ (Fin k)) ∈
        TauCeti.subdifferential (innerₗ ℝ) (quadLift f i)
          ((0 : EuclideanSpace ℝ (Fin k)).ofLp i)) ∧
      zeroSetGamma f = ∅ ∧
      lossH f 0 ≠ 0 ∧
      diagImage (zeroSetGamma f) ≠ Set.univ ∧
      ¬ IsCConjugate f := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    linarith
  let fReal : ℝ → ℝ := fun t ↦ ((k : ℝ) - 1) / 2 * t ^ 2 + 1
  let f : Fin k → ℝ → EReal := fun _ t ↦ (fReal t : EReal)
  have hf_plc : ∀ i : Fin k, IsProperLscConvex (f i) := fun _ ↦ by
    have hconv : ConvexOn ℝ Set.univ fReal := by
      have heq : fReal = fun t ↦ ((k : ℝ) - 1) * quadHalf t + 1 := by
        ext t; simp [fReal]; ring
      rw [heq]
      exact (quadHalf_convexOn.smul hk1_nonneg).add_const 1
    have hcont : Continuous fReal :=
      (continuous_const.mul (continuous_id.pow 2)).add continuous_const
    exact isProperLscConvex_coe hconv hcont
  have hloss_ge : ∀ x : EuclideanSpace ℝ (Fin k), ((k : ℝ) : EReal) ≤ lossH f x := fun x ↦ by
    rw [lossH_def]
    have hsum : ∑ i : Fin k, f i (x.ofLp i) = ((∑ i : Fin k, fReal (x.ofLp i) : ℝ) : EReal) := by
      rw [EReal.coe_finsetSum]
    rw [hsum, ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hcs := sq_sum_le_card_mul_sum_sq x.ofLp
    have h2c := two_mul_multiCost_eq x
    have hsum_val : ∑ i : Fin k, fReal (x.ofLp i) =
        ((k : ℝ) - 1) / 2 * (∑ i : Fin k, (x.ofLp i) ^ 2) + (k : ℝ) := by
      simp only [fReal, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hsum_val]
    rw [diagSum_def] at h2c
    linarith
  have hdual : IsInDuality f := by
    rw [isInDuality_def]
    refine ⟨hf_plc, fun x ↦ le_trans (EReal.coe_le_coe_iff.mpr hk_pos.le) (hloss_ge x)⟩
  have hql_sub : ∀ (i : Fin k) (s t : ℝ),
      s ∈ TauCeti.subdifferential (innerₗ ℝ) (quadLift f i) t ↔ s = (k : ℝ) * t := fun i s t ↦ by
    have hql_eq : quadLift f i = fun u ↦ (((k : ℝ) / 2 * u ^ 2 + 1 : ℝ) : EReal) := by
      funext u; rw [quadLift_apply, ← EReal.coe_add]; congr 1
      dsimp only [fReal]; rw [quadHalf_def]; ring
    rw [hql_eq, TauCeti.mem_subdifferential_coe_iff]
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    constructor
    · intro hle
      have hmin : IsLocalMin (fun u : ℝ ↦ ((k : ℝ) / 2 * u ^ 2 + 1) - s * u) t :=
        Filter.Eventually.of_forall fun u ↦ by dsimp only; linarith [hle u]
      have hd : HasDerivAt (fun u : ℝ ↦ ((k : ℝ) / 2 * u ^ 2 + 1) - s * u) ((k : ℝ) * t - s) t := by
        have h1 : HasDerivAt (fun u : ℝ ↦ (k : ℝ) / 2 * u ^ 2 + 1) ((k : ℝ) * t) t := by
          convert (((hasDerivAt_pow 2 t).const_mul ((k : ℝ) / 2)).add_const 1) using 1; ring
        have h2 : HasDerivAt (fun u : ℝ ↦ s * u) s t := by
          simpa using (hasDerivAt_id t).const_mul s
        exact h1.sub h2
      linarith [hmin.hasDerivAt_eq_zero hd]
    · rintro rfl u
      nlinarith [sq_nonneg (u - t)]
  have hprox : ∀ (i : Fin k) (s : ℝ), TauCeti.proximalMap (f i) 1 s = s / (k : ℝ) := fun i s ↦ by
    symm
    rw [← mem_subdifferential_quadLift_tuple_iff hf_plc i s (s / (k : ℝ)), hql_sub]
    field_simp [hk_pos.ne']
  have hzero_empty : zeroSetGamma f = ∅ := by
    ext x
    simp only [mem_zeroSetGamma_iff, Set.mem_empty_iff_false, iff_false]
    intro h0
    have hge := hloss_ge x
    rw [h0, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hge
    linarith
  have hdiag_ne : diagImage (zeroSetGamma f) ≠ Set.univ := by
    rw [hzero_empty, diagImage_def, Set.image_empty]
    exact Set.empty_ne_univ
  refine ⟨f, hdual, fun s ↦ ?_, fun i ↦ ?_, hzero_empty, ?_, hdiag_ne, ?_⟩
  · rw [diagSum_def]
    simp only [curveFromTuple_apply_ofLp, hprox, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel₀ s hk_pos.ne'
  · rw [diagSum_zero, hql_sub]; simp
  · intro h0
    have hmem : (0 : EuclideanSpace ℝ (Fin k)) ∈ zeroSetGamma f := mem_zeroSetGamma_iff.mpr h0
    rw [hzero_empty] at hmem; exact hmem
  · intro hcc
    have hdiag := (multiconvex_tfae (by omega : 1 ≤ k) hdual).out 1 3 |>.mp hcc
    exact hdiag_ne hdiag

end Counterexample

end Papers.arxiv_2501_06975
