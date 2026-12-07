module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulan Zhang, Kamil A. Khan, "New
   complementarity formulations for root-finding and optimization of piecewise-affine functions
   in abs-normal form", arXiv:2501.18503, https://arxiv.org/abs/2501.18503v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2501_18503.RootFinding
public import TauCeti.Analysis.Convex.Recession.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.Caratheodory
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Slice

/-!
# Horizon Functions and Existence of Global Minima in Abs-Normal Form

This module formalizes the Rockafellar–Wets horizon function `horizonFun f : (Fin n → ℝ) → EReal`
and the MLCP characterization of global-minimum existence for scalar-valued piecewise-affine
functions in abs-normal form:

1. **Horizon function definition and homogeneity**: `horizonFun`, `tendsto_horizonFun`, positive
   homogeneity `horizonFun_smul_pos`, global Lipschitzness of piecewise-affine functions
   `isPiecewiseAffineOn_lipschitzWith`, and `horizonFun_zero_and_ne_bot_of_lipschitzWith`.
2. **Minkowski–Weyl polyhedral decomposition and attainment criterion**:
   `exists_compact_add_recessionCone_of_isConvexPolyhedron` (decomposing any nonempty convex
   polyhedron in `Fin n → ℝ` into a nonempty compact set plus its recession cone),
   `exists_isMinOn_iff_sInf_horizonFun_eq_zero` (`f` attains a global minimum if and only if
   `sInf (horizonFun f '' X) = 0` for any neighborhood `X` of `0`), and
   `exists_isMinOn_iff_not_exists_horizonFun_add_one_eq_zero` (`f` attains a global minimum if
   and only if `horizonFun f ξ + 1 = 0` has no solution `ξ`).
3. **Abs-normal form of the horizon function and auxiliary MLCP**:
   `AbsNormalForm.horizonANF` (the homogeneous abs-normal form `(0, 0, Z, L, J, Y)`),
   `AbsNormalForm.horizonFun_eq_horizonANF` (`horizonFun f ξ = (A.horizonANF.f ξ 0 : EReal)`),
   and `AbsNormalForm.exists_isMinOn_iff_not_exists_auxMLCP` (`f` has a global minimum if and only
   if `0 = 1 + J̃ ξ + Ỹ ω`, `0 ≤ ω ⊥ Z̃ ξ + L̃ ω ≥ 0` has no solution).

## Main declarations

- `Papers.arxiv_2501_18503.IsPiecewiseLinear`, `Papers.arxiv_2501_18503.horizonFun`,
  `Papers.arxiv_2501_18503.tendsto_horizonFun`, `Papers.arxiv_2501_18503.horizonFun_smul_pos`.
- `Papers.arxiv_2501_18503.exists_isMinOn_iff_sInf_horizonFun_eq_zero`,
  `Papers.arxiv_2501_18503.exists_isMinOn_iff_not_exists_horizonFun_add_one_eq_zero`.
- `Papers.arxiv_2501_18503.AbsNormalForm.horizonANF`,
  `Papers.arxiv_2501_18503.AbsNormalForm.horizonFun_eq_horizonANF`,
  `Papers.arxiv_2501_18503.AbsNormalForm.isPiecewiseLinear_horizonANF`,
  `Papers.arxiv_2501_18503.AbsNormalForm.isPiecewiseLinear_horizonFun`,
  `Papers.arxiv_2501_18503.AbsNormalForm.exists_isMinOn_iff_not_exists_auxMLCP`.

## Source correspondence

- `main.tex` (`arXiv:2501.18503v1`), Section 2.1 & Section 4.2:
  - Section 2.1 (lines 151–152): `IsPiecewiseLinear`, `IsPiecewiseLinear.isPiecewiseAffineOn`.
  - Definition 4.1 (`main.tex:680-689`): `horizonFun`, `tendsto_horizonFun`, `horizonFun_smul_pos`.
  - Lemma 4.1 (`main.tex:707-713`): `exists_isMinOn_iff_sInf_horizonFun_eq_zero`.
  - Lemma 4.2 (`main.tex:775-778`): `exists_isMinOn_iff_not_exists_horizonFun_add_one_eq_zero`.
  - Lemma 4.3 (`main.tex:783-799`): `AbsNormalForm.horizonANF`,
    `AbsNormalForm.horizonFun_eq_horizonANF`, `AbsNormalForm.isPiecewiseLinear_horizonANF`,
    `AbsNormalForm.isPiecewiseLinear_horizonFun`.
  - Corollary 4.2, Equation (11) (`main.tex:826-846`):
    `AbsNormalForm.exists_isMinOn_iff_not_exists_auxMLCP`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Set Topology
open scoped Pointwise

namespace Papers.arxiv_2501_18503

/-! ### Horizon function definition, limit characterization, and homogeneity -/

section HorizonFunction

/-- At scale `δ > 0`, the infimum `inf {λ f(λ⁻¹ • x) : 0 < λ < δ, dist x ξ < δ}` in `EReal`.
-/
noncomputable def horizonInfApprox {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (ξ : Fin n → ℝ) (δ : ℝ) : EReal :=
  sInf {q : EReal | ∃ (lam : ℝ) (x : Fin n → ℝ),
    0 < lam ∧ lam < δ ∧ dist x ξ < δ ∧
    q = ((lam * f (lam⁻¹ • x) : ℝ) : EReal)}

theorem horizonInfApprox_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ)
    (δ : ℝ) :
    horizonInfApprox f ξ δ =
      sInf {q : EReal | ∃ (lam : ℝ) (x : Fin n → ℝ),
        0 < lam ∧ lam < δ ∧ dist x ξ < δ ∧
        q = ((lam * f (lam⁻¹ • x) : ℝ) : EReal)} := by
  rfl

/-- The **horizon function** `f^∞ : (Fin n → ℝ) → EReal` of `f : (Fin n → ℝ) → ℝ`,
defined as `lim_{δ → 0⁺} inf {λ f(λ⁻¹ • x) : 0 < λ < δ, dist x ξ < δ}`. -/
noncomputable def horizonFun {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) : EReal :=
  ⨆ (δ : ℝ) (_ : 0 < δ), horizonInfApprox f ξ δ

theorem horizonFun_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    horizonFun f ξ = ⨆ (δ : ℝ) (_ : 0 < δ), horizonInfApprox f ξ δ := by
  rfl

/-- `horizonInfApprox f ξ` is antitone on `(0, ∞)`. -/
theorem horizonInfApprox_antitone {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    AntitoneOn (horizonInfApprox f ξ) (Set.Ioi 0) := by
  intro δ₁ _ δ₂ _ hle
  refine sInf_le_sInf ?_
  rintro q ⟨lam, x, hlam0, hlam1, hx1, rfl⟩
  exact ⟨lam, x, hlam0, hlam1.trans_le hle, hx1.trans_le hle, rfl⟩

/-- `horizonInfApprox f ξ δ` converges to `horizonFun f ξ` as `δ → 0⁺`. -/
theorem tendsto_horizonFun {n : ℕ} (f : (Fin n → ℝ) → ℝ) (ξ : Fin n → ℝ) :
    Tendsto (horizonInfApprox f ξ) (𝓝[>] 0) (𝓝 (horizonFun f ξ)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simp only [horizonFun, lt_iSup_iff] at ha
    obtain ⟨δ₀, hδ₀, ha₀⟩ := ha
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    exact ha₀.trans_le (horizonInfApprox_antitone f ξ hδ.1 hδ₀ hδ.2.le)
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hle : horizonInfApprox f ξ δ ≤ horizonFun f ξ :=
      le_iSup₂ (f := fun d (_ : 0 < d) ↦ horizonInfApprox f ξ d) δ hδ
    exact hle.trans_lt hb

/-- Positive homogeneity of `horizonFun f`: for all `t > 0` and `ξ`,
`horizonFun f (t • ξ) = (t : EReal) * horizonFun f ξ`. -/
theorem horizonFun_smul_pos {n : ℕ} (f : (Fin n → ℝ) → ℝ) {t : ℝ} (ht : 0 < t)
    (ξ : Fin n → ℝ) :
    horizonFun f (t • ξ) = (t : EReal) * horizonFun f ξ := by
  have ereal_mul_le_left {c : ℝ} (hc : 0 ≤ c) {x y : EReal} (hxy : x ≤ y) :
      (c : EReal) * x ≤ (c : EReal) * y :=
    mul_le_mul_of_nonneg_left hxy (EReal.coe_nonneg.mpr hc)
  have hmul_le_sInf {c : ℝ} (hc : 0 ≤ c) (T : Set EReal) :
      (c : EReal) * sInf T ≤ sInf ((fun q : EReal ↦ (c : EReal) * q) '' T) := by
    refine le_sInf (α := EReal) fun z hz ↦ ?_
    rcases hz with ⟨q, hqT, rfl⟩
    exact ereal_mul_le_left hc (sInf_le hqT)
  have hmul_sInf (S : Set EReal) :
      sInf ((fun q : EReal ↦ (t : EReal) * q) '' S) = (t : EReal) * sInf S := by
    refine le_antisymm ?_ (hmul_le_sInf ht.le S)
    have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
    have hinv_coe : (t : EReal) * ((t⁻¹ : ℝ) : EReal) = 1 := by
      rw [← EReal.coe_mul, mul_inv_cancel₀ ht.ne', EReal.coe_one]
    have hinv_coe' : ((t⁻¹ : ℝ) : EReal) * (t : EReal) = 1 := by
      rw [← EReal.coe_mul, inv_mul_cancel₀ ht.ne', EReal.coe_one]
    have himg : ((fun q' : EReal ↦ ((t⁻¹ : ℝ) : EReal) * q') ''
        ((fun q : EReal ↦ (t : EReal) * q) '' S)) = S := by
      ext q
      simp only [Set.mem_image]
      constructor
      · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, rfl⟩
        rwa [← mul_assoc, hinv_coe', one_mul]
      · intro hq
        refine ⟨(t : EReal) * q, ⟨q, hq, rfl⟩, ?_⟩
        rw [← mul_assoc, hinv_coe', one_mul]
    have hle' : ((t⁻¹ : ℝ) : EReal) * sInf ((fun q : EReal ↦ (t : EReal) * q) '' S) ≤ sInf S := by
      have h1 := hmul_le_sInf htinv_pos.le ((fun q : EReal ↦ (t : EReal) * q) '' S)
      rwa [himg] at h1
    calc sInf ((fun q : EReal ↦ (t : EReal) * q) '' S)
        = (t : EReal) * (((t⁻¹ : ℝ) : EReal) * sInf ((fun q : EReal ↦ (t : EReal) * q) '' S)) := by
            rw [← mul_assoc, hinv_coe, one_mul]
      _ ≤ (t : EReal) * sInf S := ereal_mul_le_left ht.le hle'
  have happrox (δ : ℝ) (hδ : 0 < δ) :
      horizonInfApprox f (t • ξ) δ = (t : EReal) * horizonInfApprox f ξ (t⁻¹ * δ) := by
    have hset :
        {q : EReal | ∃ (lam : ℝ) (x : Fin n → ℝ),
          0 < lam ∧ lam < δ ∧ dist x (t • ξ) < δ ∧
          q = ((lam * f (lam⁻¹ • x) : ℝ) : EReal)} =
        (fun q : EReal ↦ (t : EReal) * q) ''
          {q : EReal | ∃ (lam' : ℝ) (x' : Fin n → ℝ),
            0 < lam' ∧ lam' < t⁻¹ * δ ∧ dist x' ξ < t⁻¹ * δ ∧
            q = ((lam' * f (lam'⁻¹ • x') : ℝ) : EReal)} := by
      ext q
      simp only [mem_ofPred_eq, mem_image]
      constructor
      · rintro ⟨lam, x, hlam0, hlamδ, hxδ, rfl⟩
        refine ⟨((t⁻¹ * lam * f ((t⁻¹ * lam)⁻¹ • (t⁻¹ • x)) : ℝ) : EReal),
          ⟨t⁻¹ * lam, t⁻¹ • x, mul_pos (inv_pos.mpr ht) hlam0, ?_, ?_, rfl⟩, ?_⟩
        · exact mul_lt_mul_of_pos_left hlamδ (inv_pos.mpr ht)
        · have hdist : dist (t⁻¹ • x) ξ = t⁻¹ * dist x (t • ξ) := by
            rw [dist_eq_norm, dist_eq_norm]
            have hsub : t⁻¹ • x - ξ = t⁻¹ • (x - t • ξ) := by
              rw [smul_sub, inv_smul_smul₀ ht.ne']
            rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
          rw [hdist]
          exact mul_lt_mul_of_pos_left hxδ (inv_pos.mpr ht)
        · rw [← EReal.coe_mul]
          congr 1
          have hinv_eq : (t⁻¹ * lam)⁻¹ • (t⁻¹ • x) = lam⁻¹ • x := by
            rw [mul_inv, inv_inv, smul_smul]
            congr 1
            rw [mul_right_comm, mul_inv_cancel₀ ht.ne', one_mul]
          rw [hinv_eq]
          ring_nf
          rw [mul_inv_cancel₀ ht.ne', one_mul]
      · rintro ⟨_, ⟨lam', x', hlam'0, hlam'δ, hx'δ, rfl⟩, rfl⟩
        refine ⟨t * lam', t • x', mul_pos ht hlam'0, ?_, ?_, ?_⟩
        · rw [lt_inv_mul_iff₀ ht] at hlam'δ; exact hlam'δ
        · rw [dist_smul₀, Real.norm_of_nonneg ht.le, ← lt_inv_mul_iff₀ ht]
          exact hx'δ
        · rw [← EReal.coe_mul]
          congr 1
          have hinv_eq : (t * lam')⁻¹ • (t • x') = lam'⁻¹ • x' := by
            rw [mul_inv, mul_comm t⁻¹ lam'⁻¹, smul_smul, mul_assoc, inv_mul_cancel₀ ht.ne',
              mul_one]
          rw [hinv_eq]
          ring
    rw [horizonInfApprox, hset, hmul_sInf, horizonInfApprox]
  have hbij : (⨆ (δ : ℝ) (_ : 0 < δ), horizonInfApprox f (t • ξ) δ) =
      ⨆ (δ' : ℝ) (_ : 0 < δ'), (t : EReal) * horizonInfApprox f ξ δ' := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun δ hδ ↦ ?_
      rw [happrox δ hδ]
      exact le_iSup₂ (f := fun d (_ : 0 < d) ↦ (t : EReal) * horizonInfApprox f ξ d)
        (t⁻¹ * δ) (mul_pos (inv_pos.mpr ht) hδ)
    · refine iSup₂_le fun δ' hδ' ↦ ?_
      have hδ : 0 < t * δ' := mul_pos ht hδ'
      have hinv : t⁻¹ * (t * δ') = δ' := inv_mul_cancel_left₀ ht.ne' δ'
      calc (t : EReal) * horizonInfApprox f ξ δ'
          = (t : EReal) * horizonInfApprox f ξ (t⁻¹ * (t * δ')) := by rw [hinv]
        _ = horizonInfApprox f (t • ξ) (t * δ') := (happrox (t * δ') hδ).symm
        _ ≤ ⨆ (δ : ℝ) (_ : 0 < δ), horizonInfApprox f (t • ξ) δ :=
            le_iSup₂ (f := fun d (_ : 0 < d) ↦ horizonInfApprox f (t • ξ) d) (t * δ') hδ
  rw [horizonFun, hbij]
  have hinv_coe : (t : EReal) * ((t⁻¹ : ℝ) : EReal) = 1 := by
    rw [← EReal.coe_mul, mul_inv_cancel₀ ht.ne', EReal.coe_one]
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun δ' hδ' ↦ ?_
    exact ereal_mul_le_left ht.le
      (le_iSup₂ (f := fun d (_ : 0 < d) ↦ horizonInfApprox f ξ d) δ' hδ')
  · have htinv_pos : 0 < t⁻¹ := inv_pos.mpr ht
    have hle' : ((t⁻¹ : ℝ) : EReal) *
        (⨆ (δ' : ℝ) (_ : 0 < δ'), (t : EReal) * horizonInfApprox f ξ δ') ≥ horizonFun f ξ := by
      refine iSup₂_le fun δ' hδ' ↦ ?_
      have h1 : (t : EReal) * horizonInfApprox f ξ δ' ≤
          ⨆ (d : ℝ) (_ : 0 < d), (t : EReal) * horizonInfApprox f ξ d :=
        le_iSup₂ (f := fun d (_ : 0 < d) ↦ (t : EReal) * horizonInfApprox f ξ d) δ' hδ'
      have h2 := ereal_mul_le_left htinv_pos.le h1
      have hinv_coe' : ((t⁻¹ : ℝ) : EReal) * (t : EReal) = 1 := by
        rw [← EReal.coe_mul, inv_mul_cancel₀ ht.ne', EReal.coe_one]
      rwa [← mul_assoc, hinv_coe', one_mul] at h2
    calc (t : EReal) * horizonFun f ξ
        ≤ (t : EReal) * (((t⁻¹ : ℝ) : EReal) *
            (⨆ (δ' : ℝ) (_ : 0 < δ'), (t : EReal) * horizonInfApprox f ξ δ')) :=
          ereal_mul_le_left ht.le hle'
      _ = ⨆ (δ' : ℝ) (_ : 0 < δ'), (t : EReal) * horizonInfApprox f ξ δ' := by
          rw [← mul_assoc, hinv_coe, one_mul]

/-- Every continuous piecewise-affine function on `Fin n → ℝ` is globally Lipschitz. -/
theorem isPiecewiseAffineOn_lipschitzWith {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hpa : TauCeti.IsPiecewiseAffineOn f Set.univ) :
    ∃ K : NNReal, LipschitzWith K f := by
  classical
  obtain ⟨m, C, A, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.mp hpa
  let K : NNReal := ∑ i : Fin m, ‖(A i).contLinear‖₊
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq]
  have hpiece_lip (i : Fin m) (u v : Fin n → ℝ) (hu : u ∈ C i) (hv : v ∈ C i) :
      |f u - f v| ≤ (K : ℝ) * dist u v := by
    have hfu : f u = A i u := heq i ⟨mem_univ u, hu⟩
    have hfv : f v = A i v := heq i ⟨mem_univ v, hv⟩
    rw [hfu, hfv, ← Real.dist_eq]
    have hAi : dist (A i u) (A i v) ≤ ‖(A i).contLinear‖ * dist u v := by
      rw [dist_eq_norm, dist_eq_norm]
      have hu' : A i u = (A i).contLinear u + A i 0 := congrFun (A i).decomp u
      have hv' : A i v = (A i).contLinear v + A i 0 := congrFun (A i).decomp v
      rw [hu', hv', add_sub_add_right_eq_sub, ← map_sub]
      exact (A i).contLinear.le_opNorm (u - v)
    have hKi : ‖(A i).contLinear‖ ≤ (K : ℝ) := by
      have hle : ‖(A i).contLinear‖₊ ≤ K :=
        Finset.single_le_sum (f := fun j : Fin m ↦ ‖(A j).contLinear‖₊)
          (fun _ _ ↦ bot_le) (Finset.mem_univ i)
      exact_mod_cast hle
    exact hAi.trans (mul_le_mul_of_nonneg_right hKi dist_nonneg)
  let γ (t : ℝ) : Fin n → ℝ := (1 - t) • x + t • y
  have hγ_cont : Continuous γ := by fun_prop
  have hγ_dist (s t : ℝ) : dist (γ s) (γ t) = |s - t| * dist x y := by
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : γ s - γ t = (s - t) • (y - x) := by
      simp only [γ]
      module
    rw [hdiff, norm_smul, Real.norm_eq_abs, norm_sub_rev]
  let S : Set ℝ :=
    {t ∈ Icc (0 : ℝ) 1 | ∀ u ∈ Icc (0 : ℝ) t, |f (γ u) - f x| ≤ (K : ℝ) * u * dist x y}
  have h0S : (0 : ℝ) ∈ S := by
    refine ⟨left_mem_Icc.mpr zero_le_one, fun u hu ↦ ?_⟩
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    simp [hu0, γ]
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  set s₀ := sSup S
  have hs₀_ge0 : 0 ≤ s₀ := le_csSup hS_bdd h0S
  have hs₀_le1 : s₀ ≤ 1 := csSup_le hS_ne fun _ ht ↦ ht.1.2
  have hf_cont : Continuous f := continuousOn_univ.mp hpa.continuousOn
  have hs₀_mem : s₀ ∈ S := by
    refine ⟨⟨hs₀_ge0, hs₀_le1⟩, fun u hu ↦ ?_⟩
    rcases hu.2.eq_or_lt with rfl | hult
    · have hcl : IsClosed {t : ℝ | |f (γ t) - f x| ≤ (K : ℝ) * t * dist x y} :=
        isClosed_le ((hf_cont.comp hγ_cont).sub continuous_const).abs (by fun_prop)
      have hs₀_cl : s₀ ∈ closure S := csSup_mem_closure hS_ne hS_bdd
      refine hcl.closure_subset (closure_mono (fun t ht ↦ ?_) hs₀_cl)
      have ht' : t ∈ Icc (0 : ℝ) 1 ∧
          ∀ v ∈ Icc (0 : ℝ) t, |f (γ v) - f x| ≤ (K : ℝ) * v * dist x y := ht
      exact ht'.2 t ⟨ht'.1.1, le_rfl⟩
    · obtain ⟨t, htS, hut⟩ := exists_lt_of_lt_csSup hS_ne hult
      exact htS.2 u ⟨hu.1, hut.le⟩
  have hs₀_eq1 : s₀ = 1 := by
    by_contra hne1
    have hs₀_lt1 : s₀ < 1 := lt_of_le_of_ne hs₀_le1 hne1
    let inactiveClosed : Set ℝ := ⋃ i ∈ Finset.univ.filter (fun i ↦ γ s₀ ∉ C i), γ ⁻¹' C i
    have hinact_closed : IsClosed inactiveClosed :=
      isClosed_biUnion_finset fun i _ ↦ (hC i).isClosed.preimage hγ_cont
    have hs₀_not_inact : s₀ ∉ inactiveClosed := by
      simp only [inactiveClosed, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_preimage]
      rintro ⟨i, hi, hmem⟩
      exact hi hmem
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      Metric.isOpen_iff.mp hinact_closed.isOpen_compl s₀ hs₀_not_inact
    let δ : ℝ := min (1 - s₀) (r / 2)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hs₀_lt1) (half_pos hr_pos)
    have hs₀δ_mem : s₀ + δ ∈ S := by
      refine ⟨⟨by linarith, by have := min_le_left (1 - s₀) (r / 2); linarith⟩, fun u hu ↦ ?_⟩
      by_cases hus₀ : u ≤ s₀
      · exact hs₀_mem.2 u ⟨hu.1, hus₀⟩
      · push Not at hus₀
        have hu_dist : dist u s₀ < r := by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hus₀)]
          have h1 : u - s₀ ≤ δ := sub_le_iff_le_add'.mpr hu.2
          have h2 : δ ≤ r / 2 := min_le_right _ _
          linarith
        have hu_not_inact : u ∉ inactiveClosed := hr_ball hu_dist
        obtain ⟨i, hiC⟩ := mem_iUnion.mp (hcov (mem_univ (γ u)))
        have hs₀_in_Ci : γ s₀ ∈ C i := by
          by_contra hnot
          apply hu_not_inact
          simp only [inactiveClosed, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_preimage]
          exact ⟨i, hnot, hiC⟩
        have hstep := hpiece_lip i (γ u) (γ s₀) hiC hs₀_in_Ci
        rw [hγ_dist, abs_of_pos (sub_pos.mpr hus₀), ← mul_assoc] at hstep
        have hprev := hs₀_mem.2 s₀ ⟨hs₀_ge0, le_rfl⟩
        calc |f (γ u) - f x|
            ≤ |f (γ u) - f (γ s₀)| + |f (γ s₀) - f x| := abs_sub_le _ _ _
          _ ≤ (K : ℝ) * (u - s₀) * dist x y + (K : ℝ) * s₀ * dist x y :=
              add_le_add hstep hprev
          _ = (K : ℝ) * u * dist x y := by ring
    have hle_sup : s₀ + δ ≤ s₀ := le_csSup hS_bdd hs₀δ_mem
    linarith
  have h1 := hs₀_mem.2 1 ⟨zero_le_one, hs₀_eq1.ge⟩
  have hγ1 : γ 1 = y := by simp [γ]
  rw [hγ1, mul_one, abs_sub_comm] at h1
  exact h1

/-- If `f : (Fin n → ℝ) → ℝ` is globally Lipschitz, then `horizonFun f 0 = 0` and
`horizonFun f ξ` is finite (`≠ ⊥` and `≠ ⊤`) for every `ξ : Fin n → ℝ`. -/
theorem horizonFun_zero_and_ne_bot_of_lipschitzWith {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {K : NNReal} (hf : LipschitzWith K f) :
    horizonFun f 0 = 0 ∧ ∀ ξ : Fin n → ℝ, horizonFun f ξ ≠ ⊥ ∧ horizonFun f ξ ≠ ⊤ := by
  have hbound (ξ : Fin n → ℝ) (δ : ℝ) (hδ : 0 < δ) :
      ((-((|f 0| + (K : ℝ)) * δ + (K : ℝ) * dist ξ 0) : ℝ) : EReal) ≤
        horizonInfApprox f ξ δ ∧
      horizonInfApprox f ξ δ ≤
        ((((|f 0| + (K : ℝ)) * δ + (K : ℝ) * dist ξ 0) : ℝ) : EReal) := by
    refine ⟨le_sInf ?_, ?_⟩
    · rintro q ⟨lam, x, hlam0, hlamδ, hxδ, rfl⟩
      rw [EReal.coe_le_coe_iff]
      have hlip : |f (lam⁻¹ • x) - f 0| ≤ (K : ℝ) * dist (lam⁻¹ • x) 0 := by
        rw [← Real.dist_eq]
        exact hf.dist_le_mul _ _
      have hdist : dist (lam⁻¹ • x) 0 = lam⁻¹ * dist x 0 := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam0.le),
          dist_zero_right]
      have htri : dist x 0 ≤ dist ξ 0 + δ := by
        have h1 : dist x 0 ≤ dist x ξ + dist ξ 0 := dist_triangle x ξ 0
        linarith
      have hmul : lam * |f (lam⁻¹ • x) - f 0| ≤ (K : ℝ) * (dist ξ 0 + δ) := by
        have hinv : lam * lam⁻¹ = 1 := mul_inv_cancel₀ hlam0.ne'
        calc lam * |f (lam⁻¹ • x) - f 0|
            ≤ lam * ((K : ℝ) * (lam⁻¹ * dist x 0)) :=
              mul_le_mul_of_nonneg_left (hdist ▸ hlip) hlam0.le
          _ = (lam * lam⁻¹) * ((K : ℝ) * dist x 0) := by ring
          _ = (K : ℝ) * dist x 0 := by rw [hinv, one_mul]
          _ ≤ (K : ℝ) * (dist ξ 0 + δ) :=
              mul_le_mul_of_nonneg_left htri K.2
      have htabs : |lam * f (lam⁻¹ • x)| ≤ (|f 0| + (K : ℝ)) * δ + (K : ℝ) * dist ξ 0 := by
        have h1 : |lam * f (lam⁻¹ • x)| ≤ lam * |f 0| + lam * |f (lam⁻¹ • x) - f 0| := by
          calc |lam * f (lam⁻¹ • x)|
              = lam * |f 0 + (f (lam⁻¹ • x) - f 0)| := by
                rw [abs_mul, abs_of_pos hlam0]; ring_nf
            _ ≤ lam * (|f 0| + |f (lam⁻¹ • x) - f 0|) :=
                mul_le_mul_of_nonneg_left (abs_add_le _ _) hlam0.le
            _ = lam * |f 0| + lam * |f (lam⁻¹ • x) - f 0| := mul_add _ _ _
        have h2 : lam * |f 0| ≤ δ * |f 0| := mul_le_mul_of_nonneg_right hlamδ.le (abs_nonneg _)
        linarith
      linarith [neg_abs_le (lam * f (lam⁻¹ • x))]
    · have hmem :
          (((δ / 2) * f ((δ / 2)⁻¹ • ξ) : ℝ) : EReal) ∈
            {q : EReal | ∃ (lam : ℝ) (x : Fin n → ℝ),
              0 < lam ∧ lam < δ ∧ dist x ξ < δ ∧
              q = ((lam * f (lam⁻¹ • x) : ℝ) : EReal)} :=
        ⟨δ / 2, ξ, half_pos hδ, half_lt_self hδ, by simp [hδ], rfl⟩
      refine (sInf_le hmem).trans (EReal.coe_le_coe_iff.mpr ?_)
      have hlip : |f ((δ / 2)⁻¹ • ξ) - f 0| ≤ (K : ℝ) * ((δ / 2)⁻¹ * dist ξ 0) := by
        rw [← Real.dist_eq]
        refine (hf.dist_le_mul _ _).trans_eq ?_
        rw [dist_zero_right, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (half_pos hδ).le), dist_zero_right]
      have htabs :
          |(δ / 2) * f ((δ / 2)⁻¹ • ξ)| ≤ (|f 0| + (K : ℝ)) * δ + (K : ℝ) * dist ξ 0 := by
        have h1 : |(δ / 2) * f ((δ / 2)⁻¹ • ξ)| ≤
            (δ / 2) * |f 0| + (δ / 2) * |f ((δ / 2)⁻¹ • ξ) - f 0| := by
          calc |(δ / 2) * f ((δ / 2)⁻¹ • ξ)|
              = (δ / 2) * |f 0 + (f ((δ / 2)⁻¹ • ξ) - f 0)| := by
                rw [abs_mul, abs_of_pos (half_pos hδ)]; ring_nf
            _ ≤ (δ / 2) * (|f 0| + |f ((δ / 2)⁻¹ • ξ) - f 0|) :=
                mul_le_mul_of_nonneg_left (abs_add_le _ _) (half_pos hδ).le
            _ = (δ / 2) * |f 0| + (δ / 2) * |f ((δ / 2)⁻¹ • ξ) - f 0| := mul_add _ _ _
        have h2 : (δ / 2) * |f ((δ / 2)⁻¹ • ξ) - f 0| ≤ (K : ℝ) * dist ξ 0 := by
          have hinv : (δ / 2) * (δ / 2)⁻¹ = 1 := mul_inv_cancel₀ (half_pos hδ).ne'
          calc (δ / 2) * |f ((δ / 2)⁻¹ • ξ) - f 0|
              ≤ (δ / 2) * ((K : ℝ) * ((δ / 2)⁻¹ * dist ξ 0)) :=
                mul_le_mul_of_nonneg_left hlip (half_pos hδ).le
            _ = ((δ / 2) * (δ / 2)⁻¹) * ((K : ℝ) * dist ξ 0) := by ring
            _ = (K : ℝ) * dist ξ 0 := by rw [hinv, one_mul]
        have h3 : (δ / 2) * |f 0| ≤ δ * |f 0| :=
          mul_le_mul_of_nonneg_right (half_lt_self hδ).le (abs_nonneg _)
        have h4 : 0 ≤ (K : ℝ) * δ := mul_nonneg K.2 hδ.le
        linarith
      exact (le_abs_self _).trans htabs
  refine ⟨?_, fun ξ ↦ ?_⟩
  · refine le_antisymm ?_ ?_
    · have hle_all : ∀ δ : ℝ, 0 < δ → horizonFun f 0 ≤ (((|f 0| + (K : ℝ)) * δ : ℝ) : EReal) := by
        intro δ hδ
        refine iSup₂_le fun d hd ↦ ?_
        by_cases hdδ : d ≤ δ
        · refine (hbound 0 d hd).2.trans (EReal.coe_le_coe_iff.mpr ?_)
          simp only [dist_self, mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_left hdδ (by positivity)
        · push Not at hdδ
          refine (horizonInfApprox_antitone f 0 hδ hd hdδ.le).trans
            ((hbound 0 δ hδ).2.trans (EReal.coe_le_coe_iff.mpr ?_))
          simp only [dist_self, mul_zero, add_zero, le_rfl]
      by_contra hgt
      push Not at hgt
      obtain ⟨r, hr0, hr_lt⟩ := EReal.exists_between_coe_real hgt
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hr0
      let δ : ℝ := r / (2 * (|f 0| + (K : ℝ) + 1))
      have hδ : 0 < δ := div_pos hr0 (by positivity)
      have hmul : (|f 0| + (K : ℝ)) * δ < r := by
        have h1 : (|f 0| + (K : ℝ)) * δ ≤ r / 2 := by
          dsimp only [δ]
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
          nlinarith [abs_nonneg (f 0), K.2]
        linarith
      have hle1 : horizonFun f 0 ≤ (r : EReal) :=
        (hle_all δ hδ).trans (EReal.coe_le_coe_iff.mpr hmul.le)
      exact not_lt_of_ge hle1 hr_lt
    · by_contra hlt
      push Not at hlt
      obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hr_lt
      let δ : ℝ := (-r) / (|f 0| + (K : ℝ) + 1)
      have hδ : 0 < δ := div_pos (neg_pos.mpr hr_lt) (by positivity)
      have hle1 : (r : EReal) ≤ ((-((|f 0| + (K : ℝ)) * δ) : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]
        have hmul : (|f 0| + (K : ℝ)) * δ ≤ -r := by
          dsimp only [δ]
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg (f 0), K.2, neg_pos.mpr hr_lt]
        linarith
      have hle2 : ((-((|f 0| + (K : ℝ)) * δ) : ℝ) : EReal) ≤ horizonInfApprox f 0 δ := by
        simpa using (hbound 0 δ hδ).1
      have hle_fun : (r : EReal) ≤ horizonFun f 0 :=
        hle1.trans (hle2.trans
          (le_iSup₂ (f := fun d (_ : 0 < d) ↦ horizonInfApprox f 0 d) δ hδ))
      exact not_lt_of_ge hle_fun hr_gt
  · constructor
    · have h1 := (hbound ξ 1 zero_lt_one).1
      have h2 : horizonInfApprox f ξ 1 ≤ horizonFun f ξ :=
        le_iSup₂ (f := fun d (_ : 0 < d) ↦ horizonInfApprox f ξ d) 1 zero_lt_one
      exact ne_of_gt ((EReal.bot_lt_coe _).trans_le (h1.trans h2))
    · refine ne_of_lt ((iSup₂_le (a := (((|f 0| + (K : ℝ)) * 1 + (K : ℝ) * dist ξ 0 : ℝ) : EReal))
        fun δ hδ ↦ ?_).trans_lt (EReal.coe_lt_top _))
      have hant := horizonInfApprox_antitone f ξ
      by_cases hδ1 : δ ≤ 1
      · refine (hbound ξ δ hδ).2.trans (EReal.coe_le_coe_iff.mpr ?_)
        have hmul : (|f 0| + (K : ℝ)) * δ ≤ (|f 0| + (K : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hδ1 (by positivity)
        linarith
      · push Not at hδ1
        exact (hant zero_lt_one hδ hδ1.le).trans (hbound ξ 1 zero_lt_one).2

end HorizonFunction

/-! ### Minkowski–Weyl decomposition of convex polyhedra and existence of global minima -/

section MinExistence

/-- **Minkowski–Weyl decomposition for convex polyhedra in `Fin n → ℝ`.** Every nonempty convex
polyhedron `P` in `Fin n → ℝ` decomposes as `P = C + R` where `C` is nonempty and compact and
`R = (Set.recessionCone ℝ P : Set (Fin n → ℝ))` is its recession cone. -/
theorem exists_compact_add_recessionCone_of_isConvexPolyhedron {n : ℕ} {P : Set (Fin n → ℝ)}
    (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) :
    ∃ C : Set (Fin n → ℝ),
      C.Nonempty ∧ IsCompact C ∧
      P = C + (Set.recessionCone ℝ P : Set (Fin n → ℝ)) := by
  classical
  obtain ⟨k, g, rfl⟩ := TauCeti.isConvexPolyhedron_iff.mp hP
  let V := (Fin n → ℝ) × ℝ
  let Φ (i : Fin k) : Module.Dual ℝ V :=
    { toFun := fun p ↦ (g i).linear p.1 + g i 0 * p.2
      map_add' := fun p q ↦ by
        change (g i).linear (p.1 + q.1) + g i 0 * (p.2 + q.2) =
          ((g i).linear p.1 + g i 0 * p.2) + ((g i).linear q.1 + g i 0 * q.2)
        rw [map_add]
        ring
      map_smul' := fun r p ↦ by
        change (g i).linear (r • p.1) + g i 0 * (r • p.2) =
          r • ((g i).linear p.1 + g i 0 * p.2)
        rw [map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring }
  let Φ₀ : Module.Dual ℝ V :=
    { toFun := fun p ↦ -p.2
      map_add' := fun p q ↦ by
        change -(p.2 + q.2) = (-p.2) + (-q.2)
        ring
      map_smul' := fun r p ↦ by
        change -(r • p.2) = r • (-p.2)
        rw [smul_eq_mul, smul_eq_mul]
        ring }
  let K : PointedCone ℝ V :=
    { carrier := {p : V | (∀ i : Fin k, Φ i p ≤ 0) ∧ Φ₀ p ≤ 0}
      zero_mem' := ⟨fun _ ↦ by simp [Φ], by simp [Φ₀]⟩
      add_mem' := fun {p q} hp hq ↦
        ⟨fun i ↦ by rw [map_add]; exact add_nonpos (hp.1 i) (hq.1 i),
         by rw [map_add]; exact add_nonpos hp.2 hq.2⟩
      smul_mem' := fun c {p} hp ↦
        ⟨fun i ↦ by
           have hsmul : Φ i (c • p) = (c : ℝ) * Φ i p := by
             simpa [smul_eq_mul] using (Φ i).map_smul (c : ℝ) p
           rw [hsmul]
           exact mul_nonpos_of_nonneg_of_nonpos c.2 (hp.1 i),
         by
           have hsmul : Φ₀ (c • p) = (c : ℝ) * Φ₀ p := by
             simpa [smul_eq_mul] using Φ₀.map_smul (c : ℝ) p
           rw [hsmul]
           exact mul_nonpos_of_nonneg_of_nonpos c.2 hp.2⟩ }
  have hK_dual : K.DualFG (LinearMap.id : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V) := by
    refine ⟨insert (-Φ₀) (Finset.univ.image fun i ↦ -Φ i), ?_⟩
    ext p
    simp only [PointedCone.mem_dual, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
      Set.image_univ, mem_insert_iff, mem_range, forall_eq_or_imp, forall_exists_index,
      forall_apply_eq_imp_iff, LinearMap.id_apply, LinearMap.neg_apply, neg_nonneg]
    change (Φ₀ p ≤ 0 ∧ ∀ i : Fin k, Φ i p ≤ 0) ↔ (∀ i : Fin k, Φ i p ≤ 0) ∧ Φ₀ p ≤ 0
    exact and_comm
  have hK_fg : K.FG := PointedCone.fg_iff_dualFG.mpr hK_dual
  obtain ⟨s, hs⟩ := hK_fg
  have hs_nonneg : ∀ z ∈ s, 0 ≤ z.2 := fun z hz ↦ by
    have hzK : z ∈ K := hs ▸ Submodule.subset_span hz
    have hneg : -z.2 ≤ 0 := hzK.2
    linarith
  have hg_eval (i : Fin k) (x : Fin n → ℝ) : g i x = (g i).linear x + g i 0 := by
    have h := congrFun (g i).decomp x
    simpa [add_comm] using h
  have hslice1 : {x : Fin n → ℝ | ∀ i : Fin k, g i x ≤ 0} =
      {x : Fin n → ℝ | (x, (1 : ℝ)) ∈ PointedCone.hull ℝ (s : Set V)} := by
    ext x
    change (∀ i : Fin k, g i x ≤ 0) ↔ (x, (1 : ℝ)) ∈ Submodule.span (Nonneg ℝ) (s : Set V)
    rw [hs]
    change (∀ i : Fin k, g i x ≤ 0) ↔ (∀ i : Fin k, Φ i (x, 1) ≤ 0) ∧ Φ₀ (x, 1) ≤ 0
    simp only [Φ, Φ₀, LinearMap.coe_mk, AddHom.coe_mk, mul_one]
    simp_rw [← hg_eval]
    constructor
    · intro hx; exact ⟨hx, by norm_num⟩
    · rintro ⟨hx, -⟩; exact hx
  have hslice0 : {v : Fin n → ℝ | ∀ i : Fin k, (g i).linear v ≤ 0} =
      (PointedCone.hull ℝ (s : Set V)).comap (LinearMap.inl ℝ (Fin n → ℝ) ℝ) := by
    ext v
    change (∀ i : Fin k, (g i).linear v ≤ 0) ↔
      (v, (0 : ℝ)) ∈ Submodule.span (Nonneg ℝ) (s : Set V)
    rw [hs]
    change (∀ i : Fin k, (g i).linear v ≤ 0) ↔ (∀ i : Fin k, Φ i (v, 0) ≤ 0) ∧ Φ₀ (v, 0) ≤ 0
    simp only [Φ, Φ₀, LinearMap.coe_mk, AddHom.coe_mk, mul_zero, add_zero, neg_zero, le_refl,
      and_true]
  let C : Set (Fin n → ℝ) := convexHull ℝ (s.positiveSliceGenerators : Set (Fin n → ℝ))
  have hP_eq : {x : Fin n → ℝ | ∀ i : Fin k, g i x ≤ 0} =
      C + (Set.recessionCone ℝ {x : Fin n → ℝ | ∀ i : Fin k, g i x ≤ 0} : Set (Fin n → ℝ)) := by
    conv_lhs => rw [hslice1]
    rw [Finset.setOf_prod_one_mem_hull_eq_convexHull_add s hs_nonneg]
    have hrec : (Set.recessionCone ℝ {x : Fin n → ℝ | ∀ i : Fin k, g i x ≤ 0} : Set (Fin n → ℝ)) =
        ↑(PointedCone.hull ℝ (s.zeroSliceGenerators : Set (Fin n → ℝ))) := by
      have hg_set : {x : Fin n → ℝ | ∀ i : Fin k, g i x ≤ 0} =
          {x : Fin n → ℝ | ∀ i : Fin k, (g i : (Fin n → ℝ) →ᵃ[ℝ] ℝ) x ≤ 0} := rfl
      rw [hg_set, Set.recessionCone_setOf_forall_eq (fun i ↦ (g i : (Fin n → ℝ) →ᵃ[ℝ] ℝ)) hne,
        hslice0, Finset.comap_inl_hull_eq_hull_zeroSliceGenerators s hs_nonneg]
    rw [hrec]
  have hC_ne : C.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    rw [hP_eq] at hx₀
    obtain ⟨c₀, hc₀, _, _, _⟩ := mem_add.mp hx₀
    exact ⟨c₀, hc₀⟩
  have hC_comp : IsCompact C :=
    IsCompact.convexHull (Finset.finite_toSet _).isCompact
  exact ⟨C, hC_ne, hC_comp, hP_eq⟩

/-- **Horizon characterization of global-minimum existence.** A continuous piecewise-affine
function `f : (Fin n → ℝ) → ℝ` attains a global minimum on `Fin n → ℝ` if and only if
`sInf (horizonFun f '' X) = 0` for any set `X` with `0 ∈ interior X`. -/
theorem exists_isMinOn_iff_sInf_horizonFun_eq_zero {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hpa : TauCeti.IsPiecewiseAffineOn f Set.univ) {X : Set (Fin n → ℝ)}
    (h0X : (0 : Fin n → ℝ) ∈ interior X) :
    (∃ xStar : Fin n → ℝ, IsMinOn f Set.univ xStar) ↔ sInf (horizonFun f '' X) = 0 := by
  classical
  obtain ⟨K, hlip⟩ := isPiecewiseAffineOn_lipschitzWith hpa
  obtain ⟨hf0, hfin⟩ := horizonFun_zero_and_ne_bot_of_lipschitzWith hlip
  have hf_cont : Continuous f := continuousOn_univ.mp hpa.continuousOn
  constructor
  · rintro ⟨xStar, hmin⟩
    rw [isMinOn_univ_iff] at hmin
    have hnonneg : ∀ ξ ∈ X, (0 : EReal) ≤ horizonFun f ξ := fun ξ _ ↦ by
      by_contra hlt
      push Not at hlt
      obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
      rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hr_lt
      let δ : ℝ := (-r) / (|f xStar| + 1)
      have hδ : 0 < δ := div_pos (neg_pos.mpr hr_lt) (by positivity)
      have hle_approx : (r : EReal) ≤ horizonInfApprox f ξ δ := by
        refine le_sInf ?_
        rintro q ⟨lam, x, hlam0, hlamδ, _, rfl⟩
        rw [EReal.coe_le_coe_iff]
        have h1 : f xStar ≤ f (lam⁻¹ • x) := hmin _
        have h2 : lam * f xStar ≤ lam * f (lam⁻¹ • x) :=
          mul_le_mul_of_nonneg_left h1 hlam0.le
        have h3 : -δ * |f xStar| ≤ lam * f xStar := by
          nlinarith [neg_abs_le (f xStar), abs_nonneg (f xStar)]
        have h4 : δ * |f xStar| ≤ -r := by
          dsimp only [δ]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [abs_nonneg (f xStar), neg_pos.mpr hr_lt]
        linarith
      have hle_fun : (r : EReal) ≤ horizonFun f ξ :=
        hle_approx.trans
          (le_iSup₂ (f := fun d (_ : 0 < d) ↦ horizonInfApprox f ξ d) δ hδ)
      exact not_lt_of_ge hle_fun hr_gt
    refine le_antisymm ?_ (le_sInf ?_)
    · exact sInf_le ⟨0, interior_subset h0X, hf0⟩
    · rintro _ ⟨ξ, hξ, rfl⟩
      exact hnonneg ξ hξ
  · intro hsInf
    have hnonnegX : ∀ ξ ∈ X, (0 : EReal) ≤ horizonFun f ξ := fun ξ hξ ↦
      hsInf ▸ sInf_le ⟨ξ, hξ, rfl⟩
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0X
    have hnonnegAll : ∀ ξ : Fin n → ℝ, (0 : EReal) ≤ horizonFun f ξ := fun ξ ↦ by
      by_cases hξ0 : ξ = 0
      · rw [hξ0, hf0]
      · let t : ℝ := r₀ / (2 * ‖ξ‖)
        have ht_pos : 0 < t := div_pos hr₀_pos (mul_pos zero_lt_two (norm_pos_iff.mpr hξ0))
        have htξ_mem : t • ξ ∈ X := by
          refine interior_subset (hr₀_ball ?_)
          rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
          dsimp only [t]
          rw [div_mul_eq_mul_div, div_lt_iff₀ (mul_pos zero_lt_two (norm_pos_iff.mpr hξ0))]
          nlinarith [norm_pos_iff.mpr hξ0]
        have hpos := hnonnegX (t • ξ) htξ_mem
        rw [horizonFun_smul_pos f ht_pos ξ] at hpos
        obtain ⟨hbot, htop⟩ := hfin ξ
        lift horizonFun f ξ to ℝ using ⟨htop, hbot⟩ with r hr
        rw [← EReal.coe_mul, EReal.coe_nonneg] at hpos
        rw [EReal.coe_nonneg]
        exact nonneg_of_mul_nonneg_right hpos ht_pos
    obtain ⟨m, P, A, hP_poly, hP_cov, hP_eq⟩ := TauCeti.isPiecewiseAffineOn_iff.mp hpa
    have hcell_min : ∀ i : Fin m, (P i).Nonempty →
        ∃ γ ∈ P i, ∀ x ∈ P i, f γ ≤ f x := fun i hPi_ne ↦ by
      obtain ⟨C, hC_ne, hC_comp, hPi_decomp⟩ :=
        exists_compact_add_recessionCone_of_isConvexPolyhedron (hP_poly i) hPi_ne
      have hC_sub : C ⊆ P i := fun c hc ↦ by
        rw [hPi_decomp]
        exact ⟨c, hc, 0, Submodule.zero_mem _, add_zero c⟩
      have hrec_nonneg : ∀ r ∈ Set.recessionCone ℝ (P i), 0 ≤ (A i).linear r := fun r hr ↦ by
        obtain ⟨c₀, hc₀⟩ := hC_ne
        have hc₀_Pi : c₀ ∈ P i := hC_sub hc₀
        have hle_approx : ∀ δ : ℝ, 0 < δ →
            ∃ lam : ℝ, 0 < lam ∧ lam ≤ δ / 2 ∧
              horizonInfApprox f r δ ≤ ((lam * A i c₀ + (A i).linear r : ℝ) : EReal) := by
          intro δ hδ0
          let lam : ℝ := δ / (2 * (‖c₀‖ + 1))
          have hlam0 : 0 < lam := div_pos hδ0 (by positivity)
          have hlam_half : lam ≤ δ / 2 := by
            dsimp only [lam]
            rw [div_le_div_iff₀ (by positivity) zero_lt_two]
            nlinarith [norm_nonneg c₀]
          have hlamδ : lam < δ := hlam_half.trans_lt (half_lt_self hδ0)
          let x : Fin n → ℝ := r + lam • c₀
          have hx_dist : dist x r < δ := by
            rw [dist_eq_norm]
            have hdiff : x - r = lam • c₀ := add_sub_cancel_left r _
            rw [hdiff, norm_smul, Real.norm_of_nonneg hlam0.le]
            have hmul : lam * ‖c₀‖ < δ := by
              dsimp only [lam]
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
              nlinarith [norm_nonneg c₀]
            exact hmul
          have hinvx_mem : lam⁻¹ • x ∈ P i := by
            have hinv_eq : lam⁻¹ • x = c₀ + lam⁻¹ • r := by
              simp only [x, smul_add, smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul, add_comm]
            rw [hinv_eq]
            exact Set.mem_recessionCone.mp hr c₀ hc₀_Pi lam⁻¹ (inv_nonneg.mpr hlam0.le)
          have hfx_eq : lam * f (lam⁻¹ • x) = lam * A i c₀ + (A i).linear r := by
            rw [hP_eq i ⟨mem_univ _, hinvx_mem⟩]
            have hinv_eq : lam⁻¹ • x = c₀ + lam⁻¹ • r := by
              simp only [x, smul_add, smul_smul, inv_mul_cancel₀ hlam0.ne', one_smul, add_comm]
            rw [hinv_eq]
            have haff : A i (c₀ + lam⁻¹ • r) = A i c₀ + lam⁻¹ * (A i).linear r := by
              have h1 := congrFun (A i).decomp (c₀ + lam⁻¹ • r)
              have h2 := congrFun (A i).decomp c₀
              simp only [Pi.add_apply, Function.const_apply, map_add, map_smul,
                smul_eq_mul] at h1 h2
              change A i (c₀ + lam⁻¹ • r) = A i c₀ + lam⁻¹ * (A i).contLinear r
              linarith
            rw [haff, mul_add, ← mul_assoc, mul_inv_cancel₀ hlam0.ne', one_mul]
          refine ⟨lam, hlam0, hlam_half, sInf_le ⟨lam, x, hlam0, hlamδ, hx_dist, ?_⟩⟩
          rw [hfx_eq]
        have hle_hor : horizonFun f r ≤ (((A i).linear r : ℝ) : EReal) := by
          refine EReal.le_of_forall_lt_iff_le.mp fun y ha ↦ ?_
          rw [EReal.coe_lt_coe_iff] at ha
          let ε : ℝ := y - (A i).linear r
          have hε : 0 < ε := sub_pos.mpr ha
          refine iSup₂_le fun d hd ↦ ?_
          let δ : ℝ := min (d / 2) (ε / (|A i c₀| + 1))
          have hδ0 : 0 < δ := lt_min (half_pos hd) (by positivity)
          have hδ_le_d : δ ≤ d := (min_le_left _ _).trans (half_lt_self hd).le
          obtain ⟨lam, hlam0, hlam_half, happrox_lam⟩ := hle_approx δ hδ0
          have hbound_ε : lam * |A i c₀| ≤ ε := by
            have h1 : δ ≤ ε / (|A i c₀| + 1) := min_le_right _ _
            have h2 : δ * (|A i c₀| + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
            nlinarith [abs_nonneg (A i c₀)]
          have hle_y : ((lam * A i c₀ + (A i).linear r : ℝ) : EReal) ≤ (y : EReal) := by
            rw [EReal.coe_le_coe_iff]
            have hpos : lam * A i c₀ ≤ lam * |A i c₀| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hlam0.le
            dsimp only [ε] at hbound_ε
            linarith
          exact (horizonInfApprox_antitone f r hδ0 hd hδ_le_d).trans (happrox_lam.trans hle_y)
        have h0_le : (0 : EReal) ≤ (((A i).linear r : ℝ) : EReal) :=
          (hnonnegAll r).trans hle_hor
        exact EReal.coe_nonneg.mp h0_le
      obtain ⟨γ, hγC, hγ_min⟩ := hC_comp.exists_isMinOn hC_ne hf_cont.continuousOn
      refine ⟨γ, hC_sub hγC, fun x hxPi ↦ ?_⟩
      rw [hPi_decomp] at hxPi
      obtain ⟨c, hcC, r, hrR, rfl⟩ := mem_add.mp hxPi
      have hcPi : c ∈ P i := hC_sub hcC
      have hxPi' : c + r ∈ P i := by
        rw [hPi_decomp]
        exact add_mem_add hcC hrR
      have hfc : f c = A i c := hP_eq i ⟨mem_univ _, hcPi⟩
      have hfx : f (c + r) = A i (c + r) := hP_eq i ⟨mem_univ _, hxPi'⟩
      have haff : A i (c + r) = A i c + (A i).linear r := by
        have h1 := congrFun (A i).decomp (c + r)
        have h2 := congrFun (A i).decomp c
        simp only [Pi.add_apply, Function.const_apply, map_add] at h1 h2
        change A i (c + r) = A i c + (A i).contLinear r
        linarith
      have hr0 : 0 ≤ (A i).linear r := hrec_nonneg r hrR
      have hγc : f γ ≤ f c := hγ_min hcC
      linarith
    let activeIdx : Finset (Fin m) := Finset.univ.filter fun i ↦ (P i).Nonempty
    have hact_ne : activeIdx.Nonempty := by
      obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hP_cov (mem_univ (0 : Fin n → ℝ)))
      exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ⟨0, hi₀⟩⟩⟩
    choose γ hγP hγMin using fun i : Fin m ↦ fun (hi : (P i).Nonempty) ↦ hcell_min i hi
    let val (i : Fin m) : ℝ := if hi : (P i).Nonempty then f (γ i hi) else 0
    obtain ⟨iStar, hiStar_mem, hiStar_min⟩ := Finset.exists_min_image activeIdx val hact_ne
    have hiStar_ne : (P iStar).Nonempty := (Finset.mem_filter.mp hiStar_mem).2
    refine ⟨γ iStar hiStar_ne, isMinOn_univ_iff.mpr fun x ↦ ?_⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp (hP_cov (mem_univ x))
    have hi_ne : (P i).Nonempty := ⟨x, hxi⟩
    have hi_mem : i ∈ activeIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ne⟩
    have h1 : val iStar ≤ val i := hiStar_min i hi_mem
    simp only [val, dite_eq_left hiStar_ne, dite_eq_left hi_ne] at h1
    exact h1.trans (hγMin i hi_ne x hxi)

/-- **Equation criterion for global-minimum existence.** A continuous piecewise-affine function
`f : (Fin n → ℝ) → ℝ` attains a global minimum on `Fin n → ℝ` if and only if
`horizonFun f ξ + 1 = 0` has no solution `ξ : Fin n → ℝ`. -/
theorem exists_isMinOn_iff_not_exists_horizonFun_add_one_eq_zero {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hpa : TauCeti.IsPiecewiseAffineOn f Set.univ) :
    (∃ xStar : Fin n → ℝ, IsMinOn f Set.univ xStar) ↔
      ¬ ∃ ξ : Fin n → ℝ, horizonFun f ξ + 1 = 0 := by
  obtain ⟨K, hlip⟩ := isPiecewiseAffineOn_lipschitzWith hpa
  obtain ⟨hf0, hfin⟩ := horizonFun_zero_and_ne_bot_of_lipschitzWith hlip
  rw [exists_isMinOn_iff_sInf_horizonFun_eq_zero hpa (X := Set.univ) (by simp)]
  constructor
  · rintro hsInf ⟨ξ, hξ⟩
    have hnonneg : (0 : EReal) ≤ horizonFun f ξ := hsInf ▸ sInf_le ⟨ξ, mem_univ ξ, rfl⟩
    obtain ⟨hbot, htop⟩ := hfin ξ
    lift horizonFun f ξ to ℝ using ⟨htop, hbot⟩ with r hr
    rw [EReal.coe_nonneg] at hnonneg
    have hsum : ((r + 1 : ℝ) : EReal) = 0 := by
      simpa [← EReal.coe_one, ← EReal.coe_add] using hξ
    rw [← EReal.coe_zero, EReal.coe_eq_coe_iff] at hsum
    linarith
  · intro hno
    refine le_antisymm (sInf_le ⟨0, mem_univ 0, hf0⟩) (le_sInf ?_)
    rintro _ ⟨x, -, rfl⟩
    by_contra hlt
    push Not at hlt
    obtain ⟨hbot, htop⟩ := hfin x
    lift horizonFun f x to ℝ using ⟨htop, hbot⟩ with r hr
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt
    let t : ℝ := (-r)⁻¹
    have ht : 0 < t := inv_pos.mpr (neg_pos.mpr hlt)
    apply hno
    refine ⟨t • x, ?_⟩
    rw [horizonFun_smul_pos f ht x, ← hr, ← EReal.coe_mul, ← EReal.coe_one, ← EReal.coe_add,
      ← EReal.coe_zero, EReal.coe_eq_coe_iff]
    have htr : t * r = -1 := by
      dsimp only [t]
      calc (-r)⁻¹ * r = -((-r)⁻¹ * (-r)) := by ring
        _ = -1 := by rw [inv_mul_cancel₀ (neg_pos.mpr hlt).ne']
    linarith

end MinExistence

/-! ### Piecewise linearity (`PL`) and abs-normal form of the horizon function -/

section PiecewiseLinear

/-- A mapping `f : (Fin n → ℝ) → F` is **piecewise linear** (`PL`) on `ℝ^n` if it is
continuous and there exist finitely many convex polyhedra covering `ℝ^n` on each of which `f`
agrees with a continuous linear map (Section 2.1, `main.tex:151-152`). -/
def IsPiecewiseLinear {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin n → ℝ) → F) : Prop :=
  Continuous f ∧
  ∃ (k : ℕ) (C : Fin k → Set (Fin n → ℝ)) (L : Fin k → (Fin n → ℝ) →L[ℝ] F),
    (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧
    (Set.univ ⊆ ⋃ i, C i) ∧
    (∀ i, Set.EqOn f (L i) (C i))

theorem isPiecewiseLinear_def {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : (Fin n → ℝ) → F) :
    IsPiecewiseLinear f ↔
      Continuous f ∧
      ∃ (k : ℕ) (C : Fin k → Set (Fin n → ℝ)) (L : Fin k → (Fin n → ℝ) →L[ℝ] F),
        (∀ i, TauCeti.IsConvexPolyhedron (C i)) ∧
        (Set.univ ⊆ ⋃ i, C i) ∧
        (∀ i, Set.EqOn f (L i) (C i)) := by
  exact Iff.rfl

/-- Every piecewise-linear mapping is piecewise affine on `Set.univ`. -/
theorem IsPiecewiseLinear.isPiecewiseAffineOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : (Fin n → ℝ) → F}
    (hpl : IsPiecewiseLinear f) :
    TauCeti.IsPiecewiseAffineOn f Set.univ := by
  obtain ⟨_, k, C, L, hC, hcov, heq⟩ := hpl
  exact TauCeti.isPiecewiseAffineOn_iff.mpr
    ⟨k, C, fun i ↦ (L i).toContinuousAffineMap, hC, hcov, fun i x hx ↦ heq i hx.2⟩

end PiecewiseLinear

section AbsNormalFormHorizon

namespace AbsNormalForm

/-- Auxiliary strong recursion bounding `|λ z(λ⁻¹ • x) - ζ(x)|`. -/
def horizonSwitchBoundAux {s : ℕ} (c : Fin s → ℝ)
    (L : Matrix (Fin s) (Fin s) ℝ) : ℕ → ℝ
  | k =>
    if hk : k < s then
      |c ⟨k, hk⟩| +
        ∑ j : Fin s, if j.1 < k then |L ⟨k, hk⟩ j| * horizonSwitchBoundAux c L j.1 else 0
    else 0

theorem horizonSwitchBoundAux_of_lt {s : ℕ} (c : Fin s → ℝ) (L : Matrix (Fin s) (Fin s) ℝ)
    {k : ℕ} (hk : k < s) :
    horizonSwitchBoundAux c L k =
      |c ⟨k, hk⟩| +
        ∑ j : Fin s,
          if j.1 < k then |L ⟨k, hk⟩ j| * horizonSwitchBoundAux c L j.1 else 0 := by
  rw [horizonSwitchBoundAux, dite_eq_left]

/-- Homogeneous abs-normal form `(0, 0, Z, L, J, Y)` representing the horizon function `f^∞`. -/
def horizonANF {n m s : ℕ} (A : AbsNormalForm n m s) : AbsNormalForm n m s :=
  AbsNormalForm.ofMatrices 0 0 A.Z A.L A.J A.Y A.strictLower_L

theorem horizonANF_def {n m s : ℕ} (A : AbsNormalForm n m s) :
    A.horizonANF = AbsNormalForm.ofMatrices 0 0 A.Z A.L A.J A.Y A.strictLower_L := by
  rfl

@[simp] theorem horizonANF_c {n m s : ℕ} (A : AbsNormalForm n m s) : A.horizonANF.c = 0 := by rfl

@[simp] theorem horizonANF_b {n m s : ℕ} (A : AbsNormalForm n m s) : A.horizonANF.b = 0 := by rfl

@[simp] theorem horizonANF_Z {n m s : ℕ} (A : AbsNormalForm n m s) :
    A.horizonANF.Z = A.Z := by rfl

@[simp] theorem horizonANF_L {n m s : ℕ} (A : AbsNormalForm n m s) :
    A.horizonANF.L = A.L := by rfl

@[simp] theorem horizonANF_J {n m s : ℕ} (A : AbsNormalForm n m s) :
    A.horizonANF.J = A.J := by rfl

@[simp] theorem horizonANF_Y {n m s : ℕ} (A : AbsNormalForm n m s) :
    A.horizonANF.Y = A.Y := by rfl

/-- **Abs-normal form representation of the horizon function.** For `A : AbsNormalForm n 1 s`,
the horizon function `horizonFun (fun x ↦ A.f x 0)` takes finite values equal to
`A.horizonANF.f ξ 0` everywhere. -/
theorem horizonFun_eq_horizonANF {n s : ℕ} (A : AbsNormalForm n 1 s) (ξ : Fin n → ℝ) :
    horizonFun (fun x ↦ A.f x 0) ξ = (A.horizonANF.f ξ 0 : EReal) := by
  have hz_bound : ∀ (k : ℕ) (hk : k < s) (lam : ℝ) (x : Fin n → ℝ), 0 < lam →
      |lam * A.z (lam⁻¹ • x) ⟨k, hk⟩ - A.horizonANF.z x ⟨k, hk⟩| ≤
        lam * horizonSwitchBoundAux A.c A.L k := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk lam x hlam
      let i : Fin s := ⟨k, hk⟩
      have hzi : lam * A.z (lam⁻¹ • x) i =
          lam * A.c i + (A.Z *ᵥ x) i +
            ∑ j : Fin s, if j.1 < k then A.L i j * (lam * |A.z (lam⁻¹ • x) j|) else 0 := by
        have h1 := congrFun (A.z_eq (lam⁻¹ • x)) i
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at h1
        have hZx :
            (∑ j : Fin n, A.Z i j * (lam⁻¹ • x) j) = lam⁻¹ * (∑ j : Fin n, A.Z i j * x j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]
          ring
        rw [h1, hZx, mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjk : j.1 < k
        · rw [ite_eq_left hjk]
          ring
        · rw [ite_eq_right hjk]
          have hle : i ≤ j := Fin.not_lt.mp hjk
          rw [A.strictLower_L i j hle]
          ring
      have hζi : A.horizonANF.z x i =
          (A.Z *ᵥ x) i +
            ∑ j : Fin s, if j.1 < k then A.L i j * |A.horizonANF.z x j| else 0 := by
        have h1 := congrFun (A.horizonANF.z_eq x) i
        simp only [horizonANF_c, horizonANF_Z, horizonANF_L, zero_add,
          Pi.add_apply, Matrix.mulVec, dotProduct] at h1 ⊢
        rw [h1]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjk : j.1 < k
        · rw [ite_eq_left hjk]
        · rw [ite_eq_right hjk]
          have hle : i ≤ j := Fin.not_lt.mp hjk
          rw [A.strictLower_L i j hle]
          ring
      have hdiff : lam * A.z (lam⁻¹ • x) i - A.horizonANF.z x i =
          lam * A.c i +
            ∑ j : Fin s, if j.1 < k then
              A.L i j * (lam * |A.z (lam⁻¹ • x) j| - |A.horizonANF.z x j|)
            else 0 := by
        rw [hzi, hζi]
        have hsum_eq :
            (∑ j : Fin s, if j.1 < k then A.L i j * (lam * |A.z (lam⁻¹ • x) j|) else 0) -
              (∑ j : Fin s, if j.1 < k then A.L i j * |A.horizonANF.z x j| else 0) =
            ∑ j : Fin s, if j.1 < k then
              A.L i j * (lam * |A.z (lam⁻¹ • x) j| - |A.horizonANF.z x j|)
            else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          split_ifs <;> ring
        linarith
      rw [hdiff, horizonSwitchBoundAux_of_lt A.c A.L hk, mul_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hlam]
      · rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        by_cases hjk : j.1 < k
        · rw [ite_eq_left hjk, ite_eq_left hjk, abs_mul]
          have habs_diff : |lam * |A.z (lam⁻¹ • x) j| - (|A.horizonANF.z x j|)| ≤
              |lam * A.z (lam⁻¹ • x) j - A.horizonANF.z x j| := by
            have hpos : lam * |A.z (lam⁻¹ • x) j| = |lam * A.z (lam⁻¹ • x) j| := by
              rw [abs_mul, abs_of_pos hlam]
            rw [hpos]
            refine abs_le.mpr ⟨?_, abs_sub_abs_le_abs_sub _ _⟩
            have hrev := abs_sub_abs_le_abs_sub (A.horizonANF.z x j) (lam * A.z (lam⁻¹ • x) j)
            rw [abs_sub_comm] at hrev
            linarith
          have hih := ih j.1 hjk j.2 lam x hlam
          calc |A.L i j| * |lam * |A.z (lam⁻¹ • x) j| - (|A.horizonANF.z x j|)|
              ≤ |A.L i j| * (lam * horizonSwitchBoundAux A.c A.L j.1) :=
                mul_le_mul_of_nonneg_left (habs_diff.trans hih) (abs_nonneg _)
            _ = lam * (|A.L ⟨k, hk⟩ j| * horizonSwitchBoundAux A.c A.L j.1) := by
                dsimp only [i]; ring
        · rw [ite_eq_right hjk, ite_eq_right hjk, abs_zero, mul_zero]
  let Bf : ℝ := |A.b 0| + ∑ j : Fin s, |A.Y 0 j| * horizonSwitchBoundAux A.c A.L j.1
  have hBf_nonneg : 0 ≤ Bf := by
    dsimp only [Bf]
    have hnonneg : ∀ k : ℕ, 0 ≤ horizonSwitchBoundAux A.c A.L k := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rw [horizonSwitchBoundAux]
        split_ifs with hk
        · refine add_nonneg (abs_nonneg _) (Finset.sum_nonneg fun j _ ↦ ?_)
          split_ifs with hjk
          · exact mul_nonneg (abs_nonneg _) (ih j.1 hjk)
          · exact le_rfl
        · exact le_rfl
    exact add_nonneg (abs_nonneg _)
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hnonneg j.1))
  have hf_bound : ∀ (lam : ℝ) (x : Fin n → ℝ), 0 < lam →
      |lam * A.f (lam⁻¹ • x) 0 - A.horizonANF.f x 0| ≤ lam * Bf := by
    intro lam x hlam
    have h1 : lam * A.f (lam⁻¹ • x) 0 =
        lam * A.b 0 + (A.J *ᵥ x) 0 + ∑ j : Fin s, A.Y 0 j * (lam * |A.z (lam⁻¹ • x) j|) := by
      have hfeq := congrFun (A.f_eq (lam⁻¹ • x)) 0
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct] at hfeq
      have hJx :
          (∑ j : Fin n, A.J 0 j * (lam⁻¹ • x) j) = lam⁻¹ * (∑ j : Fin n, A.J 0 j * x j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      rw [hfeq, hJx, mul_add, mul_add, ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h2 : A.horizonANF.f x 0 =
        (A.J *ᵥ x) 0 + ∑ j : Fin s, A.Y 0 j * |A.horizonANF.z x j| := by
      have hfeq := congrFun (A.horizonANF.f_eq x) 0
      simp only [horizonANF_b, horizonANF_J, horizonANF_Y, zero_add,
        Pi.add_apply, Matrix.mulVec, dotProduct] at hfeq ⊢
      exact hfeq
    have hdiff : lam * A.f (lam⁻¹ • x) 0 - A.horizonANF.f x 0 =
        lam * A.b 0 +
          ∑ j : Fin s, A.Y 0 j * (lam * |A.z (lam⁻¹ • x) j| - |A.horizonANF.z x j|) := by
      rw [h1, h2]
      have hsum_eq :
          (∑ j : Fin s, A.Y 0 j * (lam * |A.z (lam⁻¹ • x) j|)) -
            (∑ j : Fin s, A.Y 0 j * |A.horizonANF.z x j|) =
          ∑ j : Fin s, A.Y 0 j * (lam * |A.z (lam⁻¹ • x) j| - |A.horizonANF.z x j|) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    rw [hdiff]
    dsimp only [Bf]
    rw [mul_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_pos hlam]
    · rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      have habs_diff : |lam * |A.z (lam⁻¹ • x) j| - (|A.horizonANF.z x j|)| ≤
          |lam * A.z (lam⁻¹ • x) j - A.horizonANF.z x j| := by
        have hpos : lam * |A.z (lam⁻¹ • x) j| = |lam * A.z (lam⁻¹ • x) j| := by
          rw [abs_mul, abs_of_pos hlam]
        rw [hpos]
        refine abs_le.mpr ⟨?_, abs_sub_abs_le_abs_sub _ _⟩
        have hrev := abs_sub_abs_le_abs_sub (A.horizonANF.z x j) (lam * A.z (lam⁻¹ • x) j)
        rw [abs_sub_comm] at hrev
        linarith
      have hj := hz_bound j.1 j.2 lam x hlam
      calc |A.Y 0 j| * |lam * |A.z (lam⁻¹ • x) j| - (|A.horizonANF.z x j|)|
          ≤ |A.Y 0 j| * (lam * horizonSwitchBoundAux A.c A.L j.1) :=
            mul_le_mul_of_nonneg_left (habs_diff.trans hj) (abs_nonneg _)
        _ = lam * (|A.Y 0 j| * horizonSwitchBoundAux A.c A.L j.1) := by ring
  have hg_cont : Continuous (fun x : Fin n → ℝ ↦ A.horizonANF.f x 0) :=
    (continuous_apply 0).comp (continuousOn_univ.mp A.horizonANF.isPiecewiseAffine.continuousOn)
  refine le_antisymm ?_ ?_
  · refine EReal.le_of_forall_lt_iff_le.mp fun r ha ↦ ?_
    rw [EReal.coe_lt_coe_iff] at ha
    let ε : ℝ := (r - A.horizonANF.f ξ 0) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr ha)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := ξ)) ε hε
    refine iSup₂_le fun δ hδ ↦ ?_
    let δ' : ℝ := min δ (min δ₁ (ε / (Bf + 1)))
    have hδ'0 : 0 < δ' := lt_min hδ (lt_min hδ₁_pos (by positivity))
    have hδ'le : δ' ≤ δ := min_le_left _ _
    let lam : ℝ := δ' / 2
    have hlam0 : 0 < lam := half_pos hδ'0
    have hlamδ' : lam < δ' := half_lt_self hδ'0
    have hmem : ((lam * A.f (lam⁻¹ • ξ) 0 : ℝ) : EReal) ∈
        {q : EReal | ∃ (l : ℝ) (x : Fin n → ℝ),
          0 < l ∧ l < δ' ∧ dist x ξ < δ' ∧
          q = ((l * A.f (l⁻¹ • x) 0 : ℝ) : EReal)} :=
      ⟨lam, ξ, hlam0, hlamδ', by simp [hδ'0], rfl⟩
    have hlamBf : lam * Bf ≤ ε := by
      have h1 : δ' ≤ ε / (Bf + 1) := (min_le_right _ _).trans (min_le_right _ _)
      have h2 : δ' * (Bf + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
      nlinarith [hBf_nonneg]
    have hfx := hf_bound lam ξ hlam0
    have happrox_le : horizonInfApprox (fun x ↦ A.f x 0) ξ δ' ≤ (r : EReal) := by
      refine (sInf_le hmem).trans (EReal.coe_le_coe_iff.mpr ?_)
      dsimp only [ε] at hlamBf
      linarith [le_abs_self (lam * A.f (lam⁻¹ • ξ) 0 - A.horizonANF.f ξ 0)]
    exact (horizonInfApprox_antitone (fun x ↦ A.f x 0) ξ hδ'0 hδ hδ'le).trans happrox_le
  · by_contra hlt
    push Not at hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
    rw [EReal.coe_lt_coe_iff] at hr_lt
    let ε : ℝ := (A.horizonANF.f ξ 0 - r) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hr_lt)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := ξ)) ε hε
    let δ : ℝ := min δ₁ (ε / (Bf + 1))
    have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
    have hle_approx : (r : EReal) ≤ horizonInfApprox (fun x ↦ A.f x 0) ξ δ := by
      refine le_sInf ?_
      rintro q ⟨lam, x, hlam0, hlamδ, hxδ, rfl⟩
      rw [EReal.coe_le_coe_iff]
      have hx1 : dist x ξ < δ₁ := hxδ.trans_le (min_le_left _ _)
      have hgx : |A.horizonANF.f x 0 - A.horizonANF.f ξ 0| < ε := by
        rw [← Real.dist_eq]; exact hδ₁ hx1
      have hlamBf : lam * Bf ≤ ε := by
        have h1 : δ ≤ ε / (Bf + 1) := min_le_right _ _
        have h2 : δ * (Bf + 1) ≤ ε := (le_div_iff₀ (by positivity)).mp h1
        nlinarith [hBf_nonneg]
      have hfx := hf_bound lam x hlam0
      dsimp only [ε] at hlamBf hgx
      dsimp only
      linarith [neg_abs_le (lam * A.f (lam⁻¹ • x) 0 - A.horizonANF.f x 0),
        neg_abs_le (A.horizonANF.f x 0 - A.horizonANF.f ξ 0)]
    have hle_fun : (r : EReal) ≤ horizonFun (fun x ↦ A.f x 0) ξ :=
      hle_approx.trans
        (le_iSup₂ (f := fun d (_ : 0 < d) ↦ horizonInfApprox (fun x ↦ A.f x 0) ξ d) δ hδ_pos)
    exact not_lt_of_ge hle_fun hr_gt

/-- Any homogeneous abs-normal form (`c = 0`, `b = 0`) defines a piecewise-linear mapping. -/
theorem isPiecewiseLinear_of_zero {n m s : ℕ} (A : AbsNormalForm n m s)
    (hc : A.c = 0) (hb : A.b = 0) :
    IsPiecewiseLinear A.f := by
  classical
  let D (σ : Fin s → Bool) : Matrix (Fin s) (Fin s) ℝ := diagonal (signVec σ)
  let invA (σ : Fin s → Bool) : Matrix (Fin s) (Fin s) ℝ := (1 - A.L * D σ)⁻¹
  let M (σ : Fin s → Bool) : Matrix (Fin s) (Fin n) ℝ := invA σ * A.Z
  have hunit (σ : Fin s → Bool) : IsUnit (1 - A.L * D σ) :=
    A.strictLower_L.isUnit_one_sub_mul_diagonal (signVec σ)
  have hmul_inv (σ : Fin s → Bool) : (1 - A.L * D σ) * invA σ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit σ))
  have hinv_mul (σ : Fin s → Bool) : invA σ * (1 - A.L * D σ) = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hunit σ))
  let cell (σ : Fin s → Bool) : Set (Fin n → ℝ) :=
    {x | ∀ i : Fin s, 0 ≤ signVec σ i * (M σ *ᵥ x) i}
  let piece (σ : Fin s → Bool) : (Fin n → ℝ) →L[ℝ] (Fin m → ℝ) :=
    (Matrix.mulVecLin (A.J + A.Y * D σ * M σ)).toContinuousLinearMap
  let e : (Fin s → Bool) ≃ Fin (Fintype.card (Fin s → Bool)) :=
    Fintype.equivFin (Fin s → Bool)
  refine ⟨continuousOn_univ.mp A.isPiecewiseAffine.continuousOn,
    Fintype.card (Fin s → Bool), fun i ↦ cell (e.symm i), fun i ↦ piece (e.symm i),
    fun i ↦ ?_, fun x _ ↦ ?_, fun i x hx ↦ ?_⟩
  · let σ := e.symm i
    let g (j : Fin s) : (Fin n → ℝ) →ᴬ[ℝ] ℝ :=
      ((LinearMap.proj j).comp
        (-(signVec σ j • Matrix.mulVecLin (M σ)))).toContinuousLinearMap.toContinuousAffineMap
    have hgeval (j : Fin s) (x : Fin n → ℝ) :
        g j x = -(signVec σ j * (M σ *ᵥ x) j) := by
      simp [g]
    have hcell_eq : cell σ = {x | ∀ j : Fin s, g j x ≤ 0} := by
      ext x
      simp only [cell, mem_ofPred_eq, hgeval]
      refine forall_congr' fun j ↦ ?_
      constructor <;> intro h <;> linarith
    change TauCeti.IsConvexPolyhedron (cell σ)
    rw [hcell_eq]
    exact TauCeti.isConvexPolyhedron_setOf_forall g
  · let σ : Fin s → Bool := fun j ↦ decide (0 ≤ A.z x j)
    refine mem_iUnion.mpr ⟨e σ, ?_⟩
    rw [e.symm_apply_apply]
    intro j
    have hsign : ∀ k : Fin s, 0 ≤ signVec σ k * A.z x k := fun k ↦ by
      by_cases hk : 0 ≤ A.z x k
      · have hσk : σ k = true := decide_eq_true hk
        simpa [signVec_true hσk] using hk
      · have hσk : σ k = false := decide_eq_false hk
        push Not at hk
        simp only [signVec_false hσk, neg_one_mul, Left.nonneg_neg_iff]
        exact hk.le
    have habs : (fun k ↦ |A.z x k|) = D σ *ᵥ A.z x := by
      ext k
      rw [Matrix.mulVec_diagonal]
      exact abs_eq_signVec_mul (hsign k)
    have hz_lin : (1 - A.L * D σ) *ᵥ A.z x = A.Z *ᵥ x := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, ← habs]
      have heq := A.z_eq x
      rw [hc, zero_add] at heq
      calc A.z x - A.L *ᵥ (fun k ↦ |A.z x k|)
          = (A.Z *ᵥ x + A.L *ᵥ (fun k ↦ |A.z x k|)) -
              A.L *ᵥ (fun k ↦ |A.z x k|) := by rw [← heq]
        _ = A.Z *ᵥ x := add_sub_cancel_right _ _
    have hz_eq : A.z x = M σ *ᵥ x := by
      calc A.z x
          = (invA σ * (1 - A.L * D σ)) *ᵥ A.z x := by rw [hinv_mul, Matrix.one_mulVec]
        _ = invA σ *ᵥ ((1 - A.L * D σ) *ᵥ A.z x) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = invA σ *ᵥ (A.Z *ᵥ x) := by rw [hz_lin]
        _ = M σ *ᵥ x := Matrix.mulVec_mulVec _ _ _
    rw [← hz_eq]
    exact hsign j
  · let σ := e.symm i
    change x ∈ cell σ at hx
    let zCand : Fin s → ℝ := M σ *ᵥ x
    have habsCand : (fun k ↦ |zCand k|) = D σ *ᵥ zCand := by
      ext k
      rw [Matrix.mulVec_diagonal]
      exact abs_eq_signVec_mul (hx k)
    have hlinCand : (1 - A.L * D σ) *ᵥ zCand = A.Z *ᵥ x := by
      calc (1 - A.L * D σ) *ᵥ (M σ *ᵥ x)
          = ((1 - A.L * D σ) * (invA σ * A.Z)) *ᵥ x := Matrix.mulVec_mulVec _ _ _
        _ = (((1 - A.L * D σ) * invA σ) * A.Z) *ᵥ x := by rw [Matrix.mul_assoc]
        _ = A.Z *ᵥ x := by rw [hmul_inv, Matrix.one_mul]
    have hzFixed : zCand = A.c + A.Z *ᵥ x + A.L *ᵥ (fun k ↦ |zCand k|) := by
      have hsub : zCand - A.L *ᵥ (D σ *ᵥ zCand) = A.Z *ᵥ x := by
        simpa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec] using hlinCand
      rw [hc, zero_add, habsCand]
      exact eq_add_of_sub_eq hsub
    have hzEq : A.z x = zCand := (A.z_unique hzFixed).symm
    change A.f x = piece σ x
    rw [A.f_eq x, hb, zero_add, hzEq, habsCand]
    simp only [piece, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, zCand]

/-- The homogeneous abs-normal form `A.horizonANF` is piecewise linear (`PL`). -/
theorem isPiecewiseLinear_horizonANF {n m s : ℕ} (A : AbsNormalForm n m s) :
    IsPiecewiseLinear A.horizonANF.f :=
  A.horizonANF.isPiecewiseLinear_of_zero A.horizonANF_c A.horizonANF_b

/-- **Piecewise linearity of the horizon function (Lemma 4.3).** For `A : AbsNormalForm n 1 s`,
the real-valued horizon function `ξ ↦ (horizonFun (fun x ↦ A.f x 0) ξ).toReal` is piecewise
linear (`IsPiecewiseLinear`) and recovers `horizonFun` via real coercion everywhere. -/
theorem isPiecewiseLinear_horizonFun {n s : ℕ} (A : AbsNormalForm n 1 s) :
    IsPiecewiseLinear (fun ξ ↦ (horizonFun (fun x ↦ A.f x 0) ξ).toReal) ∧
      ∀ ξ : Fin n → ℝ,
        horizonFun (fun x ↦ A.f x 0) ξ =
          ((horizonFun (fun x ↦ A.f x 0) ξ).toReal : EReal) := by
  have hreal : (fun ξ ↦ (horizonFun (fun x ↦ A.f x 0) ξ).toReal) =
      fun ξ ↦ A.horizonANF.f ξ 0 := by
    ext ξ
    rw [A.horizonFun_eq_horizonANF ξ, EReal.toReal_coe]
  obtain ⟨hcont, k, C, L, hC, hcov, heq⟩ := A.isPiecewiseLinear_horizonANF
  refine ⟨?_, fun ξ ↦ ?_⟩
  · rw [hreal]
    refine ⟨(continuous_apply 0).comp hcont, k, C,
      fun i ↦ (ContinuousLinearMap.proj (0 : Fin 1)).comp (L i), hC, hcov, fun i x hx ↦ ?_⟩
    simp [heq i hx]
  · rw [A.horizonFun_eq_horizonANF ξ, EReal.toReal_coe]

/-- **Auxiliary MLCP criterion for global-minimum existence.** A scalar piecewise-affine
function `x ↦ A.f x 0` (`m = 1`) has a global minimum on `Fin n → ℝ` if and only if there is no
solution `(ξ, ω) : (Fin n → ℝ) × (Fin s → ℝ)` to the MLCP `0 = 1 + (J̃ ξ + Ỹ ω) 0`,
`0 ≤ ω ⊥ Z̃ ξ + L̃ ω ≥ 0`. -/
theorem exists_isMinOn_iff_not_exists_auxMLCP {n s : ℕ} (A : AbsNormalForm n 1 s) :
    (∃ xStar : Fin n → ℝ, IsMinOn (fun x ↦ A.f x 0) Set.univ xStar) ↔
      ¬ ∃ (ξ : Fin n → ℝ) (ω : Fin s → ℝ),
        1 + (A.tildeJ *ᵥ ξ + A.tildeY *ᵥ ω) 0 = 0 ∧
        Complementarity.IsNCPSolution (fun v ↦ A.tildeZ *ᵥ ξ + A.tildeL *ᵥ v) ω := by
  have hpa : TauCeti.IsPiecewiseAffineOn (fun x ↦ A.f x 0) Set.univ := by
    obtain ⟨m, C, B, hC, hcov, heq⟩ := TauCeti.isPiecewiseAffineOn_iff.mp A.isPiecewiseAffine
    refine TauCeti.isPiecewiseAffineOn_iff.mpr ⟨m, C,
      fun i ↦ (ContinuousLinearMap.proj (0 : Fin 1)).toContinuousAffineMap.comp (B i),
      hC, hcov, fun i x hx ↦ ?_⟩
    simp [heq i hx]
  rw [exists_isMinOn_iff_not_exists_horizonFun_add_one_eq_zero hpa]
  refine not_congr (exists_congr fun ξ ↦ ?_)
  rw [A.horizonFun_eq_horizonANF ξ]
  have hshift_iff : (A.horizonANF.f ξ 0 : EReal) + 1 = 0 ↔ A.horizonANF.f ξ 0 + 1 = 0 := by
    rw [← EReal.coe_one, ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_eq_coe_iff]
  rw [hshift_iff]
  let shiftANF : AbsNormalForm n 1 s :=
    AbsNormalForm.ofMatrices 0 (fun _ ↦ 1) A.Z A.L A.J A.Y A.strictLower_L
  have hsc : shiftANF.c = 0 := rfl
  have hsb : shiftANF.b = fun _ ↦ 1 := rfl
  have hsZ : shiftANF.Z = A.Z := rfl
  have hsL : shiftANF.L = A.L := rfl
  have hsJ : shiftANF.J = A.J := rfl
  have hsY : shiftANF.Y = A.Y := rfl
  have hshift_eq : shiftANF.f ξ = 0 ↔ A.horizonANF.f ξ 0 + 1 = 0 := by
    have h1 : shiftANF.f ξ 0 = A.horizonANF.f ξ 0 + 1 := by
      have hz_eq : shiftANF.z ξ = A.horizonANF.z ξ := by
        refine (shiftANF.z_unique ?_).symm
        simpa [hsc, hsZ, hsL] using A.horizonANF.z_eq ξ
      rw [shiftANF.f_eq ξ, A.horizonANF.f_eq ξ, hz_eq]
      simp only [hsb, hsJ, hsY, horizonANF_b, horizonANF_J, horizonANF_Y, Pi.add_apply, zero_add]
      ring
    constructor
    · intro h
      have h0 : shiftANF.f ξ 0 = 0 := congrFun h 0
      linarith
    · intro h
      ext i
      fin_cases i
      change shiftANF.f ξ 0 = 0
      linarith
  have htildeC : shiftANF.tildeC = 0 := by
    rw [tildeC_def, hsc, Matrix.mulVec_zero]
  have htildeB : shiftANF.tildeB = fun _ ↦ 1 := by
    rw [tildeB_def, htildeC, Matrix.mulVec_zero, add_zero]
    rfl
  have htildeZ : shiftANF.tildeZ = A.tildeZ := by simp only [tildeZ_def, hsZ, hsL]
  have htildeL : shiftANF.tildeL = A.tildeL := by simp only [tildeL_def, hsL]
  have htildeJ : shiftANF.tildeJ = A.tildeJ := by simp only [tildeJ_def, hsJ, hsY, htildeZ]
  have htildeY : shiftANF.tildeY = A.tildeY := by simp only [tildeY_def, hsY, htildeL]
  rw [← hshift_eq, shiftANF.eq_zero_iff_newMLCP ξ]
  refine exists_congr fun ω ↦ ?_
  simp only [htildeC, htildeB, htildeZ, htildeL, htildeJ, htildeY, zero_add]
  refine and_congr_left fun _ ↦ ?_
  constructor
  · intro h
    have h0 : ((fun _ : Fin 1 ↦ (1 : ℝ)) + A.tildeJ *ᵥ ξ + A.tildeY *ᵥ ω) 0 = 0 := congrFun h 0
    simp only [Pi.add_apply] at h0 ⊢
    linarith
  · intro h
    ext i
    fin_cases i
    convert h using 1
    simp [Pi.add_apply]
    ring

end AbsNormalForm

end AbsNormalFormHorizon

end Papers.arxiv_2501_18503
