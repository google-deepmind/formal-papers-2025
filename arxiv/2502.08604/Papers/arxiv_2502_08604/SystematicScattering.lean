module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.Defs
public import Papers.arxiv_2502_08604.LaxPair
public import Papers.arxiv_2502_08604.ScatteringConditions
public import Papers.arxiv_2502_08604.LocalCondition
public import Papers.arxiv_2502_08604.SobolevBridges
public import Papers.arxiv_2502_08604.SobolevScattering
public import Papers.arxiv_2502_08604.LocalExistence
public import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
public import Mathlib.Order.Filter.AtTopBot.Basic

import PaperLib.Analysis.Matrix.Perturbation
import PaperLib.LinearAlgebra.Determinant.CauchyInverse
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.ZeroCount
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Systematic Scattering, Local Condition, and Identity Scattering Map

Formalization under standard Lean axioms of the unconditional local scattering criterion (Theorem
1.1) and Section 4 (systematic scattering and identity scattering map) of Gaspard Ohlmann,
"Scattering of Rational Solutions to the Half-Wave Maps Equation" (arXiv:2502.08604):
1. Gershgorin + Rouché spectrum localization helper for perturbations of separated diagonal
   matrices.
2. Pole separation (`lemma_poles`) and Cauchy-inverse spin bounds (`lemma_spins`) under
   non-singular spectrum.
3. Systematic scattering (`theorem_systematicScattering`) and the unconditional local scattering
   condition (`theorem_localCondition`, without `SameOrderAsSpeeds`).
4. Triviality of the scattering map (`theorem_scatteringTrivial`) and exact asymptotic formulas for
   the scattering states (`theorem_scatteringMap_identity`), using the unified probe
   $z = t v_k - (\|G_{kk}\| + 2) i$ and the `+` sign on the asymptotic spin formula.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open scoped Matrix ComplexConjugate NNReal Topology BesselPotentialSpace
open Finset Filter

variable {N : ℕ}

/-! ### 1. Gershgorin + Rouché Spectrum Localization Helper -/

private lemma analyticOrderNatAt_sub_mul {z₀ : ℂ} {h : ℂ → ℂ} (hh : AnalyticAt ℂ h z₀)
    (hh0 : h z₀ ≠ 0) : analyticOrderNatAt (fun w ↦ (w - z₀) * h w) z₀ = 1 := by
  have hf : AnalyticAt ℂ (fun w ↦ (w - z₀) * h w) z₀ :=
    (analyticAt_id.sub analyticAt_const).mul hh
  have ho : analyticOrderAt (fun w ↦ (w - z₀) * h w) z₀ = (1 : ℕ) :=
    hf.analyticOrderAt_eq_natCast.mpr
      ⟨h, hh, hh0, Eventually.of_forall fun w ↦ by simp only [pow_one, smul_eq_mul]⟩
  simp [analyticOrderNatAt, ho]

private lemma gershgorin_rouche_charpoly_roots {d : Fin N → ℂ}
    {E : Matrix (Fin N) (Fin N) ℂ} {r : ℝ} (hr : 0 < r)
    (hsep : ∀ j k : Fin N, j ≠ k → 2 * r ≤ ‖d j - d k‖)
    (hE : ∀ j : Fin N, ∑ k : Fin N, ‖E j k‖ < r) :
    (Matrix.diagonal d + E).charpoly.Separable ∧
    (∀ j : Fin N, ∃! z : ℂ,
      z ∈ Metric.ball (d j) r ∧ (Matrix.diagonal d + E).charpoly.IsRoot z) ∧
    (∀ z : ℂ, (Matrix.diagonal d + E).charpoly.IsRoot z →
      ∃! j : Fin N, z ∈ Metric.ball (d j) r) := by
  classical
  let Aof (c : ℝ) : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal d + (c : ℂ) • E
  let g (c : ℝ) (z : ℂ) : ℂ := (Aof c).charpoly.eval z
  have hg_eq : ∀ c z, g c z = (Matrix.scalar (Fin N) z - Aof c).det := fun c z ↦ by
    simp [g, Matrix.eval_charpoly]
  have hg_an : ∀ c : ℝ, AnalyticOnNhd ℂ (g c) Set.univ := fun c z _ ↦ by
    have hdet : g c = fun w ↦ ∑ σ : Equiv.Perm (Fin N),
        (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N, (Matrix.scalar (Fin N) w - Aof c) (σ i) i :=
      funext fun w ↦ by rw [hg_eq, Matrix.det_apply']
    rw [hdet]
    refine Finset.analyticAt_fun_sum _ fun σ _ ↦
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ ↦ ?_)
    by_cases hsi : σ i = i
    · simp only [hsi, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      exact (analyticAt_id (𝕜 := ℂ)).sub analyticAt_const
    · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hsi, zero_sub]
      exact analyticAt_const
  have hne_sphere : ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ j : Fin N, ∀ z ∈ Metric.sphere (d j) r,
      g c z ≠ 0 := by
    intro c hc j z hz h0
    have hdet : (Matrix.scalar (Fin N) z - Aof c).det = 0 := by rwa [← hg_eq]
    obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have heig : Aof c *ᵥ w = z • w := by
      ext i
      have hi := congr_fun hw0 i
      simp only [Matrix.sub_mulVec, Pi.sub_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal,
        Pi.zero_apply] at hi
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination -hi
    obtain ⟨k, hk⟩ := Matrix.exists_mem_gershgorinRowDisk_of_mulVec_eq_smul heig hw_ne
    rw [Matrix.mem_gershgorinRowDisk_iff] at hk
    have hdiag : Aof c k k = d k + (c : ℂ) * E k k := by simp [Aof]
    have hoff : (Aof c).offDiagRowSum k = |c| * ∑ m ∈ univ.erase k, ‖E k m‖ := by
      rw [Matrix.offDiagRowSum_def, mul_sum]
      refine sum_congr rfl fun m hm ↦ ?_
      have hmk : k ≠ m := (ne_of_mem_erase hm).symm
      simp [Aof, hmk, Complex.norm_real]
    have hdist_k : ‖z - d k‖ < r := by
      have h1 : ‖z - d k‖ ≤ ‖z - Aof c k k‖ + ‖(c : ℂ) * E k k‖ := by
        rw [hdiag, show z - d k = (z - (d k + (c : ℂ) * E k k)) + (c : ℂ) * E k k by ring]
        exact norm_add_le _ _
      have hc1 : |c| ≤ 1 := abs_le.mpr ⟨by linarith [hc.1], hc.2⟩
      have h2 : |c| * ∑ m ∈ univ.erase k, ‖E k m‖ + |c| * ‖E k k‖ ≤ ∑ m : Fin N, ‖E k m‖ := by
        rw [← mul_add, ← add_sum_erase _ (fun m ↦ ‖E k m‖) (mem_univ k), add_comm (‖E k k‖)]
        exact mul_le_of_le_one_left (add_nonneg (sum_nonneg fun _ _ ↦ norm_nonneg _)
          (norm_nonneg _)) hc1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [hE k]
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    by_cases hkj : k = j
    · subst hkj; linarith
    · have htri : ‖d j - d k‖ ≤ ‖z - d j‖ + ‖z - d k‖ := by
        rw [show d j - d k = (z - d k) - (z - d j) by ring]
        exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      linarith [hsep j k (Ne.symm hkj)]
  have hcount : ∀ j : Fin N,
      (∑ᶠ z ∈ Metric.ball (d j) r, analyticOrderNatAt (g 1) z) =
        ∑ᶠ z ∈ Metric.ball (d j) r, analyticOrderNatAt (g 0) z := by
    intro j
    let F (c : ℝ) : ℕ := ∑ᶠ z ∈ Metric.ball (d j) r, analyticOrderNatAt (g c) z
    change F 1 = F 0
    let Φ : ℝ × ℂ → ℂ := fun p ↦ (Matrix.scalar (Fin N) p.2 - Aof p.1).det
    have hΦ_cont : Continuous Φ := by
      let term (σ : Equiv.Perm (Fin N)) (i : Fin N) (p : ℝ × ℂ) : ℂ :=
        (Matrix.scalar (Fin N) p.2 - Aof p.1) (σ i) i
      have hterm : ∀ σ i, Continuous (term σ i) := fun σ i ↦ by
        change Continuous fun p : ℝ × ℂ ↦ (Matrix.scalar (Fin N) p.2 - Aof p.1) (σ i) i
        by_cases hsi : σ i = i
        · simp only [hsi, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Aof,
            Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          exact continuous_snd.sub (continuous_const.add
            ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const))
        · simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hsi,
            zero_sub, Aof, Matrix.add_apply, zero_add, Matrix.smul_apply, smul_eq_mul]
          exact ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).neg
      have hprod : ∀ σ, Continuous fun p ↦ ∏ i : Fin N, term σ i p := fun σ ↦ by
        induction (univ : Finset (Fin N)) using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert a t ha ih =>
          rw [show (fun p ↦ ∏ i ∈ insert a t, term σ i p) =
              fun p ↦ term σ a p * ∏ i ∈ t, term σ i p from funext fun p ↦ prod_insert ha]
          exact (hterm σ a).mul ih
      have hsum : ∀ U : Finset (Equiv.Perm (Fin N)),
          Continuous fun p ↦ ∑ σ ∈ U, (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N, term σ i p := by
        intro U; induction U using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert a t ha ih =>
          rw [show (fun p ↦ ∑ σ ∈ insert a t,
              (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N, term σ i p) =
              fun p ↦ (Equiv.Perm.sign a : ℂ) * ∏ i : Fin N, term a i p +
                ∑ σ ∈ t, (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin N, term σ i p from
              funext fun p ↦ sum_insert ha]
          exact (continuous_const.mul (hprod a)).add ih
      simpa only [Φ, Matrix.det_apply'] using hsum univ
    have hK_uc : UniformContinuousOn Φ (Set.Icc (0 : ℝ) 1 ×ˢ Metric.sphere (d j) r) :=
      (isCompact_Icc.prod (isCompact_sphere (d j) r)).uniformContinuousOn_of_continuous
        hΦ_cont.continuousOn
    have hloc : ∀ c₀ ∈ Set.Icc (0 : ℝ) 1, ∃ δ > 0, ∀ c ∈ Set.Icc (0 : ℝ) 1,
        |c - c₀| < δ → F c = F c₀ := fun c₀ hc₀ ↦ by
      have hne_S : (Metric.sphere (d j) r).Nonempty := ⟨d j + (r : ℂ), by
        simp [Complex.norm_real, abs_of_pos hr]⟩
      obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (d j) r).exists_isMinOn hne_S
        (hΦ_cont.comp (continuous_const.prodMk continuous_id)).norm.continuousOn
      have hε : 0 < ‖Φ (c₀, z₀)‖ := norm_pos_iff.mpr <| by
        simpa only [Φ, ← hg_eq] using hne_sphere c₀ hc₀ j z₀ hz₀
      obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hK_uc ‖Φ (c₀, z₀)‖ hε
      refine ⟨δ, hδ, fun c hc hdist ↦ (TauCeti.rouche
        ((hg_an c₀).mono (Set.subset_univ _)) ((hg_an c).mono (Set.subset_univ _))
        fun z hz ↦ ?_).symm⟩
      rw [hg_eq, hg_eq, ← dist_eq_norm]
      have hd : dist (c₀, z) (c, z) < δ := by
        simpa [Prod.dist_eq, Real.dist_eq, abs_sub_comm] using hdist
      exact (huc (c₀, z) ⟨hc₀, hz⟩ (c, z) ⟨hc, hz⟩ hd).trans_le (hmin hz)
    let T : Set ℝ := {c ∈ Set.Icc (0 : ℝ) 1 | F c = F 0}
    have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, rfl⟩
    have hbdd : BddAbove T := ⟨1, fun _ hc ↦ hc.1.2⟩
    set cstar := sSup T
    have hcstar_mem : cstar ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csSup hbdd h0T, csSup_le ⟨0, h0T⟩ fun _ hc ↦ hc.1.2⟩
    obtain ⟨δ, hδ, hδ_eq⟩ := hloc cstar hcstar_mem
    obtain ⟨c₁, hc₁T, hc₁_gt⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩
      (by linarith : cstar - δ / 2 < cstar)
    have hcstar_eq : F cstar = F 0 :=
      (hδ_eq c₁ hc₁T.1 (abs_lt.mpr ⟨by linarith, by linarith [le_csSup hbdd hc₁T]⟩)).symm.trans
        hc₁T.2
    have hcstar_one : cstar = 1 := by
      by_contra hne
      have hlt : cstar < 1 := lt_of_le_of_ne hcstar_mem.2 hne
      let c₂ := min 1 (cstar + δ / 2)
      have hc₂_mem : c₂ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hcstar_mem.1.trans (le_min hcstar_mem.2 (by linarith)), min_le_left _ _⟩
      have hc₂_gt : cstar < c₂ := lt_min hlt (by linarith)
      have hdist2 : |c₂ - cstar| < δ := abs_lt.mpr
        ⟨by linarith, by linarith [min_le_right (1 : ℝ) (cstar + δ / 2)]⟩
      linarith [le_csSup hbdd ⟨hc₂_mem, (hδ_eq c₂ hc₂_mem hdist2).trans hcstar_eq⟩]
    exact hcstar_one ▸ hcstar_eq
  have hcount_one : ∀ j : Fin N,
      (∑ᶠ z ∈ Metric.ball (d j) r, analyticOrderNatAt (g 1) z) = 1 := fun j ↦ by
    rw [hcount j]
    have hg0 : g 0 = fun w ↦ (w - d j) * ∏ k ∈ univ.erase j, (w - d k) := funext fun w ↦ by
      simp only [g, Aof, Complex.ofReal_zero, zero_smul, add_zero, Matrix.charpoly_diagonal,
        Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      exact (mul_prod_erase univ (fun k ↦ w - d k) (mem_univ j)).symm
    have hh_an : AnalyticOnNhd ℂ (fun w ↦ ∏ k ∈ univ.erase j, (w - d k)) Set.univ := fun _ _ ↦
      Finset.analyticAt_fun_prod _ fun _ _ ↦ analyticAt_id.sub analyticAt_const
    have hh_ne : (∏ k ∈ univ.erase j, (d j - d k)) ≠ 0 := prod_ne_zero_iff.mpr fun k hk ↦
      sub_ne_zero.mpr fun h0 ↦ by
        have := hsep j k (ne_of_mem_erase hk).symm; rw [h0, sub_self, norm_zero] at this; linarith
    have hmem_s : d j + (r : ℂ) ∈ Metric.closedBall (d j) r := by
      simp [Metric.mem_closedBall, dist_eq_norm, Complex.norm_real, abs_of_pos hr]
    obtain ⟨S0, hS0_mem, hS0_sum⟩ :=
      ((hg_an 0).mono (Set.subset_univ _)).exists_finset_finsum_analyticOrderNatAt_ball_eq_sum
        hmem_s (hne_sphere 0 ⟨le_rfl, zero_le_one⟩ j _
          (by simp [Complex.norm_real, abs_of_pos hr]))
    have hS0_eq : S0 = {d j} := by
      ext z; rw [hS0_mem, mem_singleton]
      refine ⟨fun ⟨hzb, hgz⟩ ↦ ?_,
        fun hzd ↦ ⟨hzd ▸ Metric.mem_ball_self hr, by rw [hzd, hg0]; simp⟩⟩
      rcases mul_eq_zero.mp (hg0 ▸ hgz) with h1 | h2
      · exact sub_eq_zero.mp h1
      · obtain ⟨k, hk, hzk⟩ := prod_eq_zero_iff.mp h2
        have := hsep j k (ne_of_mem_erase hk).symm
        rw [sub_eq_zero.mp hzk, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hzb; linarith
    rw [hS0_sum, hS0_eq, sum_singleton, hg0]
    exact analyticOrderNatAt_sub_mul (hh_an (d j) trivial) hh_ne
  have hA1 : Aof 1 = Matrix.diagonal d + E := by simp [Aof]
  have hdisj : ∀ j k : Fin N, j ≠ k →
      Disjoint (Metric.ball (d j) r) (Metric.ball (d k) r) := fun j k hjk ↦
    Set.disjoint_left.mpr fun z hzj hzk ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hzj hzk
      have htri : ‖d j - d k‖ ≤ ‖z - d j‖ + ‖z - d k‖ := by
        rw [show d j - d k = (z - d k) - (z - d j) by ring]
        exact (norm_sub_le _ _).trans_eq (add_comm _ _)
      linarith [hsep j k hjk]
  have hex_root : ∀ j : Fin N, ∃ μ ∈ Metric.ball (d j) r,
      (Matrix.diagonal d + E).charpoly.IsRoot μ := fun j ↦ by
    have hmem_s : d j + (r : ℂ) ∈ Metric.sphere (d j) r := by
      simp [Complex.norm_real, abs_of_pos hr]
    have hiff := ((hg_an 1).mono (Set.subset_univ _)).finsum_analyticOrderNatAt_ball_eq_zero_iff
      ⟨d j + (r : ℂ), Metric.sphere_subset_closedBall hmem_s,
        hne_sphere 1 ⟨zero_le_one, le_rfl⟩ j _ hmem_s⟩
    by_contra hno; push Not at hno
    exact (by rw [hcount_one j]; exact one_ne_zero :
      (∑ᶠ z ∈ Metric.ball (d j) r, analyticOrderNatAt (g 1) z) ≠ 0)
      (hiff.mpr fun z hz ↦ by have hnr := hno z hz; rwa [← hA1, Polynomial.IsRoot.def] at hnr)
  choose μ hμ_ball hμ_root using hex_root
  have hμ_inj : Function.Injective μ := fun j k heq ↦ by
    by_contra hjk; exact Set.disjoint_left.mp (hdisj j k hjk) (hμ_ball j) (heq ▸ hμ_ball k)
  let p := (Matrix.diagonal d + E).charpoly
  have hp_ne : p ≠ 0 := (Matrix.charpoly_monic _).ne_zero
  let S := Finset.univ.image μ
  have hS_sub : S ⊆ p.roots.toFinset := fun z hz ↦ by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hz
    exact (Multiset.mem_toFinset).mpr ((Polynomial.mem_roots hp_ne).mpr (hμ_root j))
  have hS_card : S.card = N := by
    rw [Finset.card_image_of_injective _ hμ_inj, Finset.card_fin]
  have hroots_card : p.roots.card ≤ N :=
    (Polynomial.card_roots' p).trans_eq (by simp [p, Matrix.charpoly_natDegree_eq_dim])
  have hcard_eq : p.roots.toFinset.card = p.roots.card := by
    have := hS_card ▸ Finset.card_le_card hS_sub; have := Multiset.toFinset_card_le p.roots; omega
  have hnodup : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp hcard_eq
  have hS_eq : p.roots.toFinset = S :=
    (Finset.eq_of_subset_of_card_le hS_sub (by omega)).symm
  have hsplit : p.Splits := by
    simpa only [Polynomial.map_id] using IsAlgClosed.splits_domain (f := RingHom.id ℂ) p
  have hp_prod : p = ∏ j : Fin N, (Polynomial.X - Polynomial.C (μ j)) := by
    rw [hsplit.eq_prod_roots_of_monic (Matrix.charpoly_monic _),
      show p.roots = S.val from by
        rw [← hS_eq, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]]
    change (S.val.map fun a ↦ Polynomial.X - Polynomial.C a).prod = _
    rw [← Finset.prod_eq_multiset_prod, Finset.prod_image (fun j _ k _ h ↦ hμ_inj h)]
  have hsep_p : p.Separable := by
    rw [hp_prod, Polynomial.separable_prod_X_sub_C_iff]; exact hμ_inj
  have hroot_iff : ∀ z : ℂ, p.IsRoot z ↔ ∃ j : Fin N, z = μ j := fun z ↦ by
    rw [← Polynomial.mem_roots hp_ne, ← Multiset.mem_toFinset, hS_eq, Finset.mem_image]
    simp [eq_comm]
  refine ⟨hsep_p, fun j ↦ ⟨μ j, ⟨hμ_ball j, hμ_root j⟩, fun z ⟨hzb, hzr⟩ ↦ ?_⟩,
    fun z hzr ↦ ?_⟩
  · obtain ⟨k, rfl⟩ := (hroot_iff z).mp hzr
    have hkj : k = j := by
      by_contra hne; exact Set.disjoint_left.mp (hdisj j k (Ne.symm hne)) hzb (hμ_ball k)
    rw [hkj]
  · obtain ⟨j, rfl⟩ := (hroot_iff z).mp hzr
    refine ⟨j, hμ_ball j, fun k hzk ↦ ?_⟩
    by_contra hkj; exact Set.disjoint_left.mp (hdisj k j hkj) hzk (hμ_ball j)

/-! ### 2. Pole Separation (`lemma_poles`) and Spin Bounds (`lemma_spins`) -/

/-- Minimum pairwise separation $\min_{j \neq k} |v_j - v_k|$ of distinct real speeds (zero when
$N \le 1$). -/
def minSpeedGap (v : Fin N → ℝ) : ℝ :=
  if h : (univ : Finset (Fin N)).offDiag.Nonempty then
    (univ : Finset (Fin N)).offDiag.inf' h (fun p ↦ |v p.1 - v p.2|) else 0
theorem minSpeedGap_def (v : Fin N → ℝ) : minSpeedGap v =
    if h : (univ : Finset (Fin N)).offDiag.Nonempty then
      (univ : Finset (Fin N)).offDiag.inf' h (fun p ↦ |v p.1 - v p.2|) else 0 := by rfl
@[simp] theorem minSpeedGap_nonneg (v : Fin N → ℝ) : 0 ≤ minSpeedGap v := by
  rw [minSpeedGap_def]; split_ifs with h
  · exact le_inf' h _ fun _ _ ↦ abs_nonneg _
  · exact le_rfl
theorem minSpeedGap_le (v : Fin N → ℝ) {j k : Fin N} (hjk : j ≠ k) :
    minSpeedGap v ≤ |v j - v k| := by
  have hm : (j, k) ∈ (univ : Finset (Fin N)).offDiag :=
    mem_offDiag.mpr ⟨mem_univ j, mem_univ k, hjk⟩
  rw [minSpeedGap_def]; split_ifs with h
  · exact inf'_le (f := fun p : Fin N × Fin N ↦ |v p.1 - v p.2|) hm
  · exact (h ⟨(j, k), hm⟩).elim
theorem minSpeedGap_pos (hN : 2 ≤ N) {v : Fin N → ℝ} (hv : Function.Injective v) :
    0 < minSpeedGap v := by
  have hne : (univ : Finset (Fin N)).offDiag.Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨1, by omega⟩),
      mem_offDiag.mpr ⟨mem_univ _, mem_univ _, by simp [Fin.ext_iff]⟩⟩
  rw [minSpeedGap_def]; split_ifs
  exact (lt_inf'_iff hne).mpr fun p hp ↦
    abs_pos.mpr (sub_ne_zero.mpr (hv.ne (mem_offDiag.mp hp).2.2))

private lemma two_le_of_ne {j k : Fin N} (hjk : j ≠ k) : 2 ≤ N := by
  have := j.isLt; have := k.isLt; have : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h); omega

private lemma pole_continuous {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) (j : Fin N) : Continuous (fun t ↦ x t j) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hsol.hasDerivAt_pole t j).continuousAt

private lemma spin_continuous {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) (j : Fin N) : Continuous (fun t ↦ s t j) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hsol.hasDerivAt_spin t j).continuousAt

private lemma real_diag_of_hasNonSingularSpectrum {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    (hspec : HasNonSingularSpectrum hsol) :
    ∃ (v : Fin N → ℝ) (P : Matrix (Fin N) (Fin N) ℂ),
      IsUnit P ∧ Function.Injective v ∧
      laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹ := by
  obtain ⟨vC, P, hP, hvC, hL⟩ := (hasNonSingularSpectrum_def hsol).mp hspec
  have hre : ∀ j, ((vC j).re : ℂ) = vC j := fun j ↦
    Complex.ext rfl (nonSingularSpectrum_eigenvalues_real hsol hP hL j).symm
  refine ⟨fun j ↦ (vC j).re, P, hP, fun j k h ↦
    hvC ((hre j).symm.trans ((congr_arg Complex.ofReal h).trans (hre k))), ?_⟩
  simpa only [hre] using hL

private lemma pole_tracking_of_diag {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    {v : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnit P) (hv : Function.Injective v)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹) :
    ∃ (t₀ R₀ : ℝ) (σpos σneg : Equiv.Perm (Fin N)), 0 ≤ t₀ ∧ 0 < R₀ ∧
      (∀ t ≥ t₀, ∀ j : Fin N, ‖x t j - ((v (σpos j) * t : ℝ) : ℂ)‖ < R₀) ∧
      (∀ t ≤ -t₀, ∀ j : Fin N, ‖x t j - ((v (σneg j) * t : ℝ) : ℂ)‖ < R₀) ∧
      (∀ t : ℝ, t₀ ≤ |t| → ∀ j k : Fin N, j ≠ k →
        |t| * minSpeedGap v / 2 ≤ |(x t j).re - (x t k).re|) := by
  classical
  let G : Matrix (Fin N) (Fin N) ℂ := P⁻¹ * laxX x 0 * P
  let R₀ : ℝ := (∑ i : Fin N, ∑ j : Fin N, ‖G i j‖) + 1
  have hR₀ : 0 < R₀ := add_pos_of_nonneg_of_pos
    (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) one_pos
  have hG_bd : ∀ j : Fin N, ∑ k : Fin N, ‖G j k‖ < R₀ := fun j ↦
    (single_le_sum (fun i _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ j)).trans_lt
      (lt_add_one _)
  let t₀ : ℝ := if 2 ≤ N then 4 * R₀ / minSpeedGap v + 1 else 0
  have ht₀ : 0 ≤ t₀ := by
    dsimp only [t₀]; split_ifs with h
    · have := minSpeedGap_pos h hv; positivity
    · exact le_rfl
  have hchar : ∀ t : ℝ, (laxX x t).charpoly =
      (Matrix.diagonal (fun k : Fin N ↦ ((v k * t : ℝ) : ℂ)) + G).charpoly := fun t ↦ by
    have hPdet := (Matrix.isUnit_iff_isUnit_det P).mp hP
    have hconj : laxX x 0 + (t : ℂ) • laxL hsol 0 =
        P * (Matrix.diagonal (fun k : Fin N ↦ ((v k * t : ℝ) : ℂ)) + G) * P⁻¹ := by
      rw [hL, Matrix.mul_add, Matrix.add_mul,
        show P * G * P⁻¹ = laxX x 0 by
          simp only [G, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul]
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one],
        add_comm (laxX x 0)]
      congr 1; ext j k
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_assoc]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply]; rw [mul_sum]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (fun h ↦ (h (mem_univ a)).elim),
        sum_eq_single a (fun b _ hba ↦ by simp [hba.symm]) (fun h ↦ (h (mem_univ a)).elim)]
      simp [Complex.ofReal_mul]; ring
    obtain ⟨u, hu⟩ := hP
    rw [charpoly_laxX_eq hsol t, hconj, ← hu, Matrix.charpoly_units_conj]
  have hsep_t : ∀ t : ℝ, t₀ ≤ |t| → ∀ j k : Fin N, j ≠ k →
      2 * R₀ ≤ ‖((v j * t : ℝ) : ℂ) - ((v k * t : ℝ) : ℂ)‖ := fun t ht j k hjk ↦ by
    have hN : 2 ≤ N := two_le_of_ne hjk
    have hδ : 0 < minSpeedGap v := minSpeedGap_pos hN hv
    have ht₀' : 4 * R₀ / minSpeedGap v + 1 ≤ |t| := by simpa only [t₀, hN, ↓reduceIte] using ht
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul]
    have hgap := minSpeedGap_le v hjk
    have hmul : 4 * R₀ ≤ minSpeedGap v * |t| :=
      ((div_le_iff₀ hδ).mp (by linarith)).trans_eq (mul_comm _ _)
    nlinarith [abs_nonneg t]
  have hloc : ∀ t : ℝ, t₀ ≤ |t| → ∃ κ : Equiv.Perm (Fin N),
      ∀ j : Fin N, ‖x t j - ((v (κ j) * t : ℝ) : ℂ)‖ < R₀ := fun t ht ↦ by
    obtain ⟨-, huniq_j, huniq_z⟩ := gershgorin_rouche_charpoly_roots hR₀ (hsep_t t ht) hG_bd
    have hroot_x : ∀ j : Fin N,
        (Matrix.diagonal (fun k : Fin N ↦ ((v k * t : ℝ) : ℂ)) + G).charpoly.IsRoot (x t j) :=
      fun j ↦ by
        rw [Polynomial.IsRoot.def, ← hchar t, laxX_def, Matrix.charpoly_diagonal,
          Polynomial.eval_prod]
        exact prod_eq_zero (mem_univ j) (by simp)
    choose κ hκ_ball _ using fun j ↦ huniq_z (x t j) (hroot_x j)
    have hκ_inj : Function.Injective κ := fun j₁ j₂ heq ↦ by
      obtain ⟨w, -, hzu⟩ := huniq_j (κ j₁)
      exact (hsol.constraints t trivial).2.2.1
        ((hzu (x t j₁) ⟨hκ_ball j₁, hroot_x j₁⟩).trans
          (hzu (x t j₂) ⟨heq ▸ hκ_ball j₂, hroot_x j₂⟩).symm)
    refine ⟨Equiv.ofBijective κ
      ((Fintype.bijective_iff_injective_and_card κ).mpr ⟨hκ_inj, rfl⟩),
      fun j ↦ by simpa [Metric.mem_ball, dist_eq_norm] using hκ_ball j⟩
  have hconst_set : ∀ (I : Set ℝ), IsPreconnected I → (∀ t ∈ I, t₀ ≤ |t|) →
      ∀ t₁ ∈ I, ∃ σ : Equiv.Perm (Fin N), ∀ t ∈ I, ∀ j : Fin N,
        ‖x t j - ((v (σ j) * t : ℝ) : ℂ)‖ < R₀ := fun I hI hI_ge t₁ ht₁ ↦ by
    obtain ⟨σ, hσ⟩ := hloc t₁ (hI_ge t₁ ht₁)
    refine ⟨σ, fun t ht j ↦ ?_⟩
    let U (k : Fin N) : Set ℝ := {τ : ℝ | ‖x τ j - ((v k * τ : ℝ) : ℂ)‖ < R₀}
    have hU_open : ∀ k, IsOpen (U k) := fun k ↦ isOpen_lt
      ((pole_continuous hsol j).sub (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))).norm continuous_const
    have hcov : I ⊆ U (σ j) ∪ ⋃ m ∈ univ.erase (σ j), U m := fun τ hτ ↦ by
      obtain ⟨κτ, hκτ⟩ := hloc τ (hI_ge τ hτ)
      by_cases heq : κτ j = σ j
      · exact Or.inl (by simpa [U, heq] using hκτ j)
      · exact Or.inr (Set.mem_biUnion (mem_erase.mpr ⟨heq, mem_univ _⟩) (hκτ j))
    by_contra hnot
    obtain ⟨τ, hτI, hτA, hτB⟩ := hI _ _ (hU_open (σ j))
      (isOpen_biUnion fun m _ ↦ hU_open m) hcov ⟨t₁, ht₁, hσ j⟩
      ⟨t, ht, (hcov ht).resolve_left hnot⟩
    obtain ⟨m, hm, hτm⟩ := Set.mem_iUnion₂.mp hτB
    have hsepτ := hsep_t τ (hI_ge τ hτI) (σ j) m (ne_of_mem_erase hm).symm
    have htri : ‖((v (σ j) * τ : ℝ) : ℂ) - ((v m * τ : ℝ) : ℂ)‖ ≤
        ‖x τ j - ((v (σ j) * τ : ℝ) : ℂ)‖ + ‖x τ j - ((v m * τ : ℝ) : ℂ)‖ := by
      rw [show ((v (σ j) * τ : ℝ) : ℂ) - ((v m * τ : ℝ) : ℂ) =
        (x τ j - ((v m * τ : ℝ) : ℂ)) - (x τ j - ((v (σ j) * τ : ℝ) : ℂ)) by ring]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have hA' : ‖x τ j - ((v (σ j) * τ : ℝ) : ℂ)‖ < R₀ := hτA
    have hB' : ‖x τ j - ((v m * τ : ℝ) : ℂ)‖ < R₀ := hτm
    linarith
  obtain ⟨σpos, hσpos⟩ := hconst_set (Set.Ici t₀) isPreconnected_Ici
    (fun t ht ↦ (Set.mem_Ici.mp ht).trans (le_abs_self t)) t₀ Set.self_mem_Ici
  obtain ⟨σneg, hσneg⟩ := hconst_set (Set.Iic (-t₀)) isPreconnected_Iic
    (fun t ht ↦ (by linarith [Set.mem_Iic.mp ht] : t₀ ≤ -t).trans (neg_le_abs t))
    (-t₀) Set.self_mem_Iic
  refine ⟨t₀, R₀, σpos, σneg, ht₀, hR₀, hσpos, hσneg, fun t ht j k hjk ↦ ?_⟩
  have hN : 2 ≤ N := two_le_of_ne hjk
  have hδ : 0 < minSpeedGap v := minSpeedGap_pos hN hv
  have ht₀' : 4 * R₀ / minSpeedGap v + 1 ≤ |t| := by simpa only [t₀, hN, ↓reduceIte] using ht
  obtain ⟨σ, hj_bd, hk_bd⟩ : ∃ σ : Equiv.Perm (Fin N),
      ‖x t j - ((v (σ j) * t : ℝ) : ℂ)‖ < R₀ ∧ ‖x t k - ((v (σ k) * t : ℝ) : ℂ)‖ < R₀ := by
    rcases le_total 0 t with hnonneg | hnonpos
    · have ht' : t₀ ≤ t := by rwa [abs_of_nonneg hnonneg] at ht
      exact ⟨σpos, hσpos t ht' j, hσpos t ht' k⟩
    · have ht' : t ≤ -t₀ := by rw [abs_of_nonpos hnonpos] at ht; linarith
      exact ⟨σneg, hσneg t ht' j, hσneg t ht' k⟩
  have hj_re0 : |(x t j).re - v (σ j) * t| ≤ ‖x t j - ((v (σ j) * t : ℝ) : ℂ)‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (x t j - ((v (σ j) * t : ℝ) : ℂ))
  have hk_re0 : |(x t k).re - v (σ k) * t| ≤ ‖x t k - ((v (σ k) * t : ℝ) : ℂ)‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (x t k - ((v (σ k) * t : ℝ) : ℂ))
  have hgap : minSpeedGap v * |t| ≤ |(v (σ j) - v (σ k)) * t| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (minSpeedGap_le v (σ.injective.ne hjk))
      (abs_nonneg t)
  have h4 : 4 * R₀ ≤ minSpeedGap v * |t| :=
    ((div_le_iff₀ hδ).mp (by linarith)).trans_eq (mul_comm _ _)
  have htri : |(v (σ j) - v (σ k)) * t| ≤ |(x t j).re - (x t k).re| + 2 * R₀ := by
    rw [show (v (σ j) - v (σ k)) * t = ((x t j).re - (x t k).re) -
      ((x t j).re - v (σ j) * t) + ((x t k).re - v (σ k) * t) by ring]
    linarith [abs_add_le (((x t j).re - (x t k).re) - ((x t j).re - v (σ j) * t))
      ((x t k).re - v (σ k) * t), abs_sub ((x t j).re - (x t k).re) ((x t j).re - v (σ j) * t),
      hj_re0.trans_lt hj_bd, hk_re0.trans_lt hk_bd]
  nlinarith [mul_comm |t| (minSpeedGap v)]

/-- Lemma `lemma:poles` (Section 4.1): under non-singular spectrum, there exists $t_0 \ge 0$ such
that for all $|t| \ge t_0$ and all $j \neq k$,
$|x_j(t) - x_k(t)| \ge \frac{|t|}{2} \min_{a \neq b} |v_a - v_b|$. -/
theorem lemma_poles {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) {v : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnit P) (hv : Function.Injective v)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹) :
    ∃ t₀ ≥ (0 : ℝ), ∀ t : ℝ, t₀ ≤ |t| → ∀ j k : Fin N, j ≠ k →
      |t| * minSpeedGap v / 2 ≤ ‖x t j - x t k‖ := by
  obtain ⟨t₀, -, -, -, ht₀, -, -, -, hgap⟩ := pole_tracking_of_diag hsol hP hv hL
  refine ⟨t₀, ht₀, fun t ht j k hjk ↦ (hgap t ht j k hjk).trans ?_⟩
  simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x t j - x t k)

section LinftyOps
open scoped Matrix.Norms.Operator

private lemma resolvent_sqrt_inv_norm_le {v : Fin N → ℝ} (hv : Function.Injective v)
    (G : Matrix (Fin N) (Fin N) ℂ) :
    ∃ T_res ≥ (1 : ℝ), ∀ t : ℝ, T_res ≤ |t| → ∀ i : Fin N,
      let D := Matrix.diagonal (fun m : Fin N ↦
        ((v m * t - (v i * t + Real.sqrt |t|) : ℝ) : ℂ))
      IsUnit (D + G) ∧ ‖(D + G)⁻¹‖ ≤ 2 / Real.sqrt |t| ∧
      IsUnit D ∧ ‖D⁻¹‖ ≤ 1 / Real.sqrt |t| := by
  let δ := minSpeedGap v
  let R := if 2 ≤ N then max (2 / δ) (2 * ‖G‖) + 1 else 2 * ‖G‖ + 1
  have hR_pos : 0 < R := by
    dsimp only [R]; split_ifs with hN
    · have := minSpeedGap_pos hN hv; positivity
    · positivity
  have hR_G : 2 * ‖G‖ < R := by
    dsimp only [R]; split_ifs <;> linarith [le_max_right (2 / δ) (2 * ‖G‖)]
  refine ⟨max 1 (R ^ 2), le_max_left _ _, fun t ht i ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left 1 (R ^ 2)).trans ht
  have hsq_pos : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr (by linarith)
  have hR_le : R ≤ Real.sqrt |t| :=
    (Real.sqrt_sq hR_pos.le).symm ▸ Real.sqrt_le_sqrt ((le_max_right 1 (R ^ 2)).trans ht)
  have hd_ge : ∀ m : Fin N, Real.sqrt |t| ≤ |v m * t - (v i * t + Real.sqrt |t|)| := fun m ↦ by
    by_cases hmi : m = i
    · subst hmi; simp [abs_of_pos hsq_pos]
    · have hN : 2 ≤ N := two_le_of_ne hmi
      have hδ : 0 < δ := minSpeedGap_pos hN hv
      have hR_δ : 2 / δ < R := by
        dsimp only [R]; rw [ite_eq_left_iff.mpr fun h ↦ (h hN).elim]
        linarith [le_max_left (2 / δ) (2 * ‖G‖)]
      have h1 : 2 ≤ δ * Real.sqrt |t| :=
        ((div_le_iff₀ hδ).mp (hR_δ.le.trans hR_le)).trans_eq (mul_comm _ _)
      have h2 : 2 * Real.sqrt |t| ≤ δ * |t| :=
        (mul_le_mul_of_nonneg_right h1 hsq_pos.le).trans_eq
          (by rw [mul_assoc, Real.mul_self_sqrt (abs_nonneg t)])
      have hlin : δ * |t| ≤ |(v m - v i) * t| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (minSpeedGap_le v hmi) (abs_nonneg t)
      have htri := abs_sub_abs_le_abs_sub ((v m - v i) * t) (Real.sqrt |t|)
      rw [abs_of_pos hsq_pos] at htri
      rw [show v m * t - (v i * t + Real.sqrt |t|) = (v m - v i) * t - Real.sqrt |t| by ring]
      linarith
  let d : Fin N → ℂ := fun m ↦ ((v m * t - (v i * t + Real.sqrt |t|) : ℝ) : ℂ)
  let D := Matrix.diagonal d
  have hd_ne : ∀ m, d m ≠ 0 := fun m h0 ↦ by
    have := hd_ge m; simp only [d, Complex.ofReal_eq_zero] at h0
    rw [h0, abs_zero] at this; linarith
  have hD_unit : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr <|
    isUnit_iff_ne_zero.mpr (by
      rw [Matrix.det_diagonal]; exact prod_ne_zero_iff.mpr fun m _ ↦ hd_ne m)
  have hD_inv : D⁻¹ = Matrix.diagonal (fun m ↦ (d m)⁻¹) := Matrix.inv_eq_right_inv <| by
    ext a b; by_cases hab : a = b
    · subst hab; simp [D, mul_inv_cancel₀ (hd_ne a)]
    · simp [D, hab]
  have hDinv_le : ‖D⁻¹‖ ≤ 1 / Real.sqrt |t| := by
    rw [hD_inv, Matrix.linfty_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m ↦ ?_
    rw [norm_inv, one_div]; refine inv_anti₀ hsq_pos ?_
    simpa only [d, Complex.norm_real, Real.norm_eq_abs] using hd_ge m
  have hDG_lt : ‖D⁻¹‖ * ‖G‖ < 1 / 2 := by
    have hG_lt : ‖G‖ < Real.sqrt |t| / 2 := by linarith
    calc ‖D⁻¹‖ * ‖G‖ ≤ (1 / Real.sqrt |t|) * ‖G‖ :=
          mul_le_mul_of_nonneg_right hDinv_le (norm_nonneg _)
      _ < (1 / Real.sqrt |t|) * (Real.sqrt |t| / 2) := mul_lt_mul_of_pos_left hG_lt (by positivity)
      _ = 1 / 2 := by field_simp [hsq_pos.ne']
  obtain ⟨hunit, hnorm⟩ := Matrix.isUnit_add_and_linfty_opNorm_inv_le (E := G) hD_unit (by linarith)
  refine ⟨hunit, hnorm.trans <| ?_, hD_unit, hDinv_le⟩
  calc ‖D⁻¹‖ / (1 - ‖D⁻¹‖ * ‖G‖)
      ≤ (1 / Real.sqrt |t|) / (1 / 2) :=
        div_le_div₀ (by positivity) hDinv_le (by norm_num) (by linarith)
    _ = 2 / Real.sqrt |t| := by ring

private lemma prod_le_pow_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ m ∈ s, 0 ≤ f m ∧ f m ≤ C) : ∏ m ∈ s, f m ≤ C ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha, pow_succ']
    have h1 := hf a (mem_insert_self a t)
    exact mul_le_mul h1.2 (ih fun m hm ↦ hf m (mem_insert_of_mem hm))
      (prod_nonneg fun m hm ↦ (hf m (mem_insert_of_mem hm)).1) hC

private lemma cauchySubMatrixInv_entry_norm_le {v : Fin N → ℝ} (hv : Function.Injective v)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ T_c ≥ (1 : ℝ), ∃ C_c > (0 : ℝ), ∀ t : ℝ, T_c ≤ |t| →
      ∀ y : Fin N → ℂ, (∀ m : Fin N, 0 < (y m).im) →
      (∀ m : Fin N, ‖y m - ((v m * t : ℝ) : ℂ)‖ < R₀) →
      ∀ k i : Fin N,
        ‖(Matrix.cauchySubMatrix (fun m ↦ ((v m * t + Real.sqrt |t| : ℝ) : ℂ)) y)⁻¹ k i‖ ≤
          C_c * Real.sqrt |t| := by
  let δ := minSpeedGap v
  let B₀ := if 2 ≤ N then max R₀ (4 * (R₀ + 1) / δ) + 1 else R₀ + 1
  have hB₀ : 0 < B₀ := by
    dsimp only [B₀]; split_ifs with hN
    · exact lt_of_lt_of_le hR₀ ((le_max_left _ _).trans (lt_add_one _).le)
    · positivity
  let T_c := max 1 (B₀ ^ 2)
  let C_off := if 2 ≤ N then 8 / δ else 0
  let C_c := max 2 C_off * 2 ^ N * 3 ^ N + 1
  refine ⟨T_c, le_max_left _ _, C_c, by positivity, fun t ht y hy_im hy_near k i ↦ ?_⟩
  have ht1 : 1 ≤ |t| := (le_max_left 1 (B₀ ^ 2)).trans ht
  have ht_pos : 0 < |t| := by linarith
  have hsq_pos : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr ht_pos
  have hsq_ge1 : 1 ≤ Real.sqrt |t| := Real.one_le_sqrt.mpr ht1
  have hB_le : B₀ ≤ Real.sqrt |t| :=
    (Real.sqrt_sq hB₀.le).symm ▸ Real.sqrt_le_sqrt ((le_max_right 1 (B₀ ^ 2)).trans ht)
  have hR_le_sq : R₀ ≤ Real.sqrt |t| := by
    have hRB : R₀ ≤ B₀ := by
      dsimp only [B₀]; split_ifs
      · linarith [le_max_left R₀ (4 * (R₀ + 1) / δ)]
      · linarith
    exact hRB.trans hB_le
  let z : Fin N → ℂ := fun m ↦ ((v m * t + Real.sqrt |t| : ℝ) : ℂ)
  have hzy : ∀ a b, z a - y b ≠ 0 := fun a b h ↦ by
    have := congr_arg Complex.im h; simp only [z, Complex.sub_im, Complex.ofReal_im, zero_sub,
      Complex.zero_im, neg_eq_zero] at this
    linarith [hy_im b]
  have hz_inj : Function.Injective z := fun a b h ↦ hv <| by
    have hr := congr_arg Complex.re h
    simp only [z, Complex.ofReal_re] at hr
    exact mul_right_cancel₀ (abs_pos.mp ht_pos) (by linarith)
  have hy_inj : Function.Injective y := fun a b h ↦ by
    by_contra hab
    have hN : 2 ≤ N := two_le_of_ne hab
    have hδ : 0 < δ := minSpeedGap_pos hN hv
    have hB_δ : 4 * (R₀ + 1) / δ ≤ B₀ := by
      dsimp only [B₀]; rw [ite_eq_left_iff.mpr fun h ↦ (h hN).elim]
      linarith [le_max_right R₀ (4 * (R₀ + 1) / δ)]
    have h4 : 4 * (R₀ + 1) ≤ δ * Real.sqrt |t| :=
      ((div_le_iff₀ hδ).mp (hB_δ.trans hB_le)).trans_eq (mul_comm _ _)
    have h4t : 4 * (R₀ + 1) ≤ δ * |t| :=
      h4.trans (mul_le_mul_of_nonneg_left (by nlinarith [Real.mul_self_sqrt ht_pos.le]) hδ.le)
    have hdist : ‖((v a * t : ℝ) : ℂ) - ((v b * t : ℝ) : ℂ)‖ ≤
        ‖y a - ((v a * t : ℝ) : ℂ)‖ + ‖y b - ((v b * t : ℝ) : ℂ)‖ := by
      rw [show ((v a * t : ℝ) : ℂ) - ((v b * t : ℝ) : ℂ) =
        (y b - ((v b * t : ℝ) : ℂ)) - (y a - ((v a * t : ℝ) : ℂ)) by rw [h]; ring]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    have hgap : δ * |t| ≤ ‖((v a * t : ℝ) : ℂ) - ((v b * t : ℝ) : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (minSpeedGap_le v hab) ht_pos.le
    linarith [hy_near a, hy_near b]
  have hdiag_ub : ∀ m : Fin N, ‖z m - y m‖ ≤ 2 * Real.sqrt |t| := fun m ↦ by
    rw [show z m - y m = (Real.sqrt |t| : ℂ) - (y m - ((v m * t : ℝ) : ℂ)) by
      simp [z, Complex.ofReal_add]; ring]
    calc ‖(Real.sqrt |t| : ℂ) - (y m - ((v m * t : ℝ) : ℂ))‖
        ≤ ‖(Real.sqrt |t| : ℂ)‖ + ‖y m - ((v m * t : ℝ) : ℂ)‖ := norm_sub_le _ _
      _ ≤ Real.sqrt |t| + R₀ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos]
          exact add_le_add le_rfl (hy_near m).le
      _ ≤ 2 * Real.sqrt |t| := by linarith
  have hoff_bounds : ∀ a b : Fin N, a ≠ b →
      ‖z a - y b‖ ≤ (3 / 2 : ℝ) * |v a - v b| * |t| ∧
      (1 / 2 : ℝ) * |v a - v b| * |t| ≤ ‖z a - y b‖ ∧
      ‖z a - y b‖ ≤ (3 / 2 : ℝ) * ‖z a - z b‖ ∧
      ‖z a - y b‖ ≤ (3 / 2 : ℝ) * (2 * ‖y a - y b‖) ∧
      (1 / 2 : ℝ) * |v a - v b| * |t| ≤ ‖y a - y b‖ := by
    intro a b hab
    have hN : 2 ≤ N := two_le_of_ne hab
    have hδ : 0 < δ := minSpeedGap_pos hN hv
    have hB_δ : 4 * (R₀ + 1) / δ ≤ B₀ := by
      dsimp only [B₀]; rw [ite_eq_left_iff.mpr fun h ↦ (h hN).elim]
      linarith [le_max_right R₀ (4 * (R₀ + 1) / δ)]
    have h4 : 4 * (R₀ + 1) ≤ δ * Real.sqrt |t| :=
      ((div_le_iff₀ hδ).mp (hB_δ.trans hB_le)).trans_eq (mul_comm _ _)
    have h4sq : 4 ≤ δ * Real.sqrt |t| := by nlinarith
    have h2sum : 2 * (Real.sqrt |t| + R₀) ≤ δ * |t| := by
      have hsq2 : Real.sqrt |t| ^ 2 = |t| := Real.sq_sqrt ht_pos.le
      have h2 : 4 * Real.sqrt |t| ≤ δ * |t| := by
        calc 4 * Real.sqrt |t| ≤ (δ * Real.sqrt |t|) * Real.sqrt |t| :=
              mul_le_mul_of_nonneg_right h4sq hsq_pos.le
          _ = δ * |t| := by rw [mul_assoc, ← sq, hsq2]
      linarith
    have hgap : δ * |t| ≤ |v a - v b| * |t| :=
      mul_le_mul_of_nonneg_right (minSpeedGap_le v hab) ht_pos.le
    have hz_ab : ‖z a - z b‖ = |v a - v b| * |t| := by
      rw [show z a - z b = (((v a - v b) * t : ℝ) : ℂ) by simp [z]; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have hdiff_z : z a - y b = (((v a - v b) * t : ℝ) : ℂ) +
        ((Real.sqrt |t| : ℂ) - (y b - ((v b * t : ℝ) : ℂ))) := by
      simp [z]; ring
    have herr_z : ‖(Real.sqrt |t| : ℂ) - (y b - ((v b * t : ℝ) : ℂ))‖ ≤ Real.sqrt |t| + R₀ :=
      (norm_sub_le _ _).trans <| by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq_pos]
        exact add_le_add le_rfl (hy_near b).le
    have hub_z : ‖z a - y b‖ ≤ (3 / 2 : ℝ) * |v a - v b| * |t| := by
      rw [hdiff_z]
      calc ‖(((v a - v b) * t : ℝ) : ℂ) + _‖
          ≤ ‖(((v a - v b) * t : ℝ) : ℂ)‖ + (Real.sqrt |t| + R₀) :=
            (norm_add_le _ _).trans (add_le_add le_rfl herr_z)
        _ = |v a - v b| * |t| + (Real.sqrt |t| + R₀) := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
        _ ≤ |v a - v b| * |t| + (1 / 2 : ℝ) * |v a - v b| * |t| := by linarith
        _ = (3 / 2 : ℝ) * |v a - v b| * |t| := by ring
    have hlb_z : (1 / 2 : ℝ) * |v a - v b| * |t| ≤ ‖z a - y b‖ := by
      have hsub := norm_sub_norm_le (((v a - v b) * t : ℝ) : ℂ)
        (-((Real.sqrt |t| : ℂ) - (y b - ((v b * t : ℝ) : ℂ))))
      rw [sub_neg_eq_add, ← hdiff_z, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_mul] at hsub
      linarith
    have hlb_y : (1 / 2 : ℝ) * |v a - v b| * |t| ≤ ‖y a - y b‖ := by
      have hdiff_y : (((v a - v b) * t : ℝ) : ℂ) =
          (y a - y b) - (y a - ((v a * t : ℝ) : ℂ)) + (y b - ((v b * t : ℝ) : ℂ)) := by
        simp; ring
      have htri : |v a - v b| * |t| ≤ ‖y a - y b‖ + 2 * R₀ := by
        rw [← abs_mul, ← Real.norm_eq_abs, ← Complex.norm_real, hdiff_y]
        linarith [norm_add_le ((y a - y b) - (y a - ((v a * t : ℝ) : ℂ)))
          (y b - ((v b * t : ℝ) : ℂ)),
          norm_sub_le (y a - y b) (y a - ((v a * t : ℝ) : ℂ)), hy_near a, hy_near b]
      have hR2 : 2 * R₀ ≤ (1 / 2 : ℝ) * δ * |t| := by linarith [hsq_ge1]
      linarith
    refine ⟨hub_z, hlb_z, hub_z.trans_eq (by rw [hz_ab, mul_assoc]), ?_, hlb_y⟩
    linarith
  rw [Matrix.inv_cauchySubMatrix hz_inj hy_inj hzy, Matrix.invCauchySubMatrix_apply, norm_div]
  simp only [norm_mul, norm_prod]
  rw [← mul_prod_erase univ (fun m ↦ ‖z i - y m‖) (mem_univ i),
    ← mul_prod_erase univ (fun m ↦ ‖z m - y k‖) (mem_univ k)]
  have hratio1 : (∏ m ∈ univ.erase i, ‖z i - y m‖) /
      (∏ m ∈ univ.erase i, ‖z i - z m‖) ≤ (2 : ℝ) ^ N := by
    rw [← prod_div_distrib]
    refine (prod_le_pow_of_nonneg (univ.erase i) (by norm_num : (0 : ℝ) ≤ 2) fun m hm ↦ ?_).trans
      (pow_le_pow_right₀ (by norm_num) (card_erase_le.trans (by simp)))
    have him : i ≠ m := (ne_of_mem_erase hm).symm
    obtain ⟨_, _, hle, _, _⟩ := hoff_bounds i m him
    have hz_pos : 0 < ‖z i - z m‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz_inj.ne him))
    exact ⟨by positivity, (div_le_iff₀ hz_pos).mpr (hle.trans (by nlinarith [hz_pos]))⟩
  have hratio2 : (∏ m ∈ univ.erase k, ‖z m - y k‖) /
      (∏ m ∈ univ.erase k, ‖y m - y k‖) ≤ (3 : ℝ) ^ N := by
    rw [← prod_div_distrib]
    refine (prod_le_pow_of_nonneg (univ.erase k) (by norm_num : (0 : ℝ) ≤ 3) fun m hm ↦ ?_).trans
      (pow_le_pow_right₀ (by norm_num) (card_erase_le.trans (by simp)))
    have hmk : m ≠ k := ne_of_mem_erase hm
    obtain ⟨_, _, _, hle, _⟩ := hoff_bounds m k hmk
    have hy_pos : 0 < ‖y m - y k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy_inj.ne hmk))
    exact ⟨by positivity, (div_le_iff₀ hy_pos).mpr (hle.trans (by nlinarith [hy_pos]))⟩
  have hfront : ‖z i - y i‖ * ‖z k - y k‖ / ‖z i - y k‖ ≤ max 2 C_off * Real.sqrt |t| := by
    by_cases hki : k = i
    · subst hki
      rw [mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hzy _ _))]
      exact (hdiag_ub _).trans (mul_le_mul_of_nonneg_right (le_max_left 2 C_off) hsq_pos.le)
    · have hN : 2 ≤ N := two_le_of_ne hki
      have hδ : 0 < δ := minSpeedGap_pos hN hv
      obtain ⟨-, hlb, -, -, -⟩ := hoff_bounds i k (Ne.symm hki)
      have hgap : (1 / 2 : ℝ) * δ * |t| ≤ ‖z i - y k‖ :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (minSpeedGap_le v (Ne.symm hki))
          (by norm_num)) ht_pos.le).trans hlb
      have hnum : ‖z i - y i‖ * ‖z k - y k‖ ≤ 4 * |t| := by
        calc ‖z i - y i‖ * ‖z k - y k‖
            ≤ (2 * Real.sqrt |t|) * (2 * Real.sqrt |t|) :=
              mul_le_mul (hdiag_ub i) (hdiag_ub k) (norm_nonneg _) (by positivity)
          _ = 4 * |t| := by rw [show (2 * Real.sqrt |t|) * (2 * Real.sqrt |t|) =
              4 * (Real.sqrt |t| * Real.sqrt |t|) by ring, Real.mul_self_sqrt ht_pos.le]
      have hdiv : ‖z i - y i‖ * ‖z k - y k‖ / ‖z i - y k‖ ≤ 8 / δ := by
        rw [div_le_iff₀ (norm_pos_iff.mpr (hzy i k))]
        calc ‖z i - y i‖ * ‖z k - y k‖ ≤ 4 * |t| := hnum
          _ = (8 / δ) * ((1 / 2 : ℝ) * δ * |t|) := by field_simp [hδ.ne']; norm_num
          _ ≤ (8 / δ) * ‖z i - y k‖ := mul_le_mul_of_nonneg_left hgap (by positivity)
      have hCoff : 8 / δ = C_off := by simp [C_off, hN]
      calc ‖z i - y i‖ * ‖z k - y k‖ / ‖z i - y k‖ ≤ C_off := hCoff ▸ hdiv
        _ ≤ C_off * Real.sqrt |t| := le_mul_of_one_le_right (by rw [← hCoff]; positivity) hsq_ge1
        _ ≤ max 2 C_off * Real.sqrt |t| :=
            mul_le_mul_of_nonneg_right (le_max_right 2 C_off) hsq_pos.le
  calc (‖z i - y i‖ * ∏ m ∈ univ.erase i, ‖z i - y m‖) *
        (‖z k - y k‖ * ∏ m ∈ univ.erase k, ‖z m - y k‖) /
        (‖z i - y k‖ * (∏ m ∈ univ.erase i, ‖z i - z m‖) * ∏ m ∈ univ.erase k, ‖y m - y k‖)
      = (‖z i - y i‖ * ‖z k - y k‖ / ‖z i - y k‖) *
          ((∏ m ∈ univ.erase i, ‖z i - y m‖) / ∏ m ∈ univ.erase i, ‖z i - z m‖) *
          ((∏ m ∈ univ.erase k, ‖z m - y k‖) / ∏ m ∈ univ.erase k, ‖y m - y k‖) := by ring
    _ ≤ (max 2 C_off * Real.sqrt |t|) * 2 ^ N * 3 ^ N :=
        mul_le_mul (mul_le_mul hfront hratio1 (by positivity) (by positivity)) hratio2
          (by positivity) (by positivity)
    _ ≤ C_c * Real.sqrt |t| := by dsimp only [C_c]; nlinarith [hsq_pos]

private lemma spinNorm_le_of_perm_tracking {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    {v : Fin N → ℝ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : IsUnit P) (hv : Function.Injective v)
    (hL : laxL hsol 0 = P * Matrix.diagonal (fun j ↦ (v j : ℂ)) * P⁻¹)
    {R₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ T₁ ≥ (1 : ℝ), ∃ C_large > (0 : ℝ), ∀ t : ℝ, T₁ ≤ |t| →
      ∀ σ : Equiv.Perm (Fin N), (∀ k : Fin N, ‖x t (σ.symm k) - ((v k * t : ℝ) : ℂ)‖ < R₀) →
      ∀ j : Fin N, spinNorm (s t j) ≤ C_large := by
  let G : Matrix (Fin N) (Fin N) ℂ := P⁻¹ * laxX x 0 * P
  obtain ⟨T_res, hT_res, hres⟩ := resolvent_sqrt_inv_norm_le hv G
  obtain ⟨T_c, hT_c, C_c, hC_c, hcau⟩ := cauchySubMatrixInv_entry_norm_le hv hR₀
  let C_rhs : ℝ := 2 * ‖halfSpinMatE hsol 0‖ * ‖P‖ * ‖P⁻¹‖ * ‖halfSpinMatXi hsol 0‖
  let C_mat : ℝ := (N : ℝ) * C_c * C_rhs
  let C_large : ℝ := 2 * Real.sqrt 3 * (C_mat + 1)
  refine ⟨max T_res T_c, le_trans hT_res (le_max_left _ _), C_large, by positivity, ?_⟩
  intro t ht σ hnear j
  have ht_res : T_res ≤ |t| := (le_max_left _ _).trans ht
  have ht_c : T_c ≤ |t| := (le_max_right _ _).trans ht
  have ht_ge1 : 1 ≤ |t| := hT_res.trans ht_res
  have ht_ne : t ≠ 0 := abs_pos.mp (by linarith)
  have hsq_pos : 0 < Real.sqrt |t| := Real.sqrt_pos.mpr (by linarith)
  let z : Fin N → ℂ := fun i ↦ ((v i * t + Real.sqrt |t| : ℝ) : ℂ)
  let y : Fin N → ℂ := fun k ↦ x t (σ.symm k)
  have hy_im : ∀ k, 0 < (y k).im := fun k ↦ (hsol.constraints t trivial).2.1 (σ.symm k)
  have hzy : ∀ a b, z a - y b ≠ 0 := fun a b h ↦ by
    have := congr_arg Complex.im h; simp only [z, Complex.sub_im, Complex.ofReal_im, zero_sub,
      Complex.zero_im, neg_eq_zero] at this
    linarith [hy_im b]
  have hz_inj : Function.Injective z := fun a b h ↦ hv <| by
    have hr := congr_arg Complex.re h
    simp only [z, Complex.ofReal_re] at hr
    exact mul_right_cancel₀ ht_ne (by linarith)
  have hy_inj : Function.Injective y :=
    (hsol.constraints t trivial).2.2.1.comp σ.symm.injective
  have hPdet := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hR_bound : ∀ i : Fin N,
      ‖ratSolMatrixNeg (fun k ↦ pauliC (s t k)) (x t) (z i)‖ ≤ C_rhs / Real.sqrt |t| := by
    intro i
    have hzx : ∀ k, z i ≠ x t k := fun k h ↦ by
      have := congr_arg Complex.im h; simp only [z, Complex.ofReal_im] at this
      linarith [(hsol.constraints t trivial).2.1 k]
    obtain ⟨-, hinv_le, -, -⟩ := hres t ht_res i
    let D := Matrix.diagonal (fun m : Fin N ↦ ((v m * t - (v i * t + Real.sqrt |t|) : ℝ) : ℂ))
    have hconj : laxX x 0 + (t : ℂ) • laxL hsol 0 - z i • (1 : Matrix (Fin N) (Fin N) ℂ) =
        P * (D + G) * P⁻¹ := by
      rw [hL, Matrix.mul_add, Matrix.add_mul,
        show P * G * P⁻¹ = laxX x 0 by
          simp only [G, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPdet, Matrix.one_mul]
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPdet, Matrix.mul_one]]
      have hdiag : P * D * P⁻¹ =
          (t : ℂ) • (P * Matrix.diagonal (fun k ↦ (v k : ℂ)) * P⁻¹) -
            z i • (1 : Matrix (Fin N) (Fin N) ℂ) := by
        have hD_eq : D = (t : ℂ) • Matrix.diagonal (fun k ↦ (v k : ℂ)) -
            z i • (1 : Matrix (Fin N) (Fin N) ℂ) := by
          ext a b; by_cases hab : a = b
          · subst hab; simp [D, z, Complex.ofReal_mul]; ring
          · simp [D, hab]
        rw [hD_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _ hPdet]
      rw [hdiag]; abel
    have hinv_conj : (P * (D + G) * P⁻¹)⁻¹ = P * (D + G)⁻¹ * P⁻¹ := by
      have hDG_det : IsUnit (D + G).det := (Matrix.isUnit_iff_isUnit_det _).mp (hres t ht_res i).1
      refine Matrix.inv_eq_right_inv ?_
      calc (P * (D + G) * P⁻¹) * (P * (D + G)⁻¹ * P⁻¹)
          = P * ((D + G) * (P⁻¹ * P) * (D + G)⁻¹) * P⁻¹ := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hPdet, Matrix.mul_one, Matrix.mul_nonsing_inv _ hDG_det,
            Matrix.mul_one, Matrix.mul_nonsing_inv _ hPdet]
    rw [ratSolMatrixNeg_eq_neg_halfSpin_inv hsol t hzx, hconj, hinv_conj, norm_neg]
    have h1 := Matrix.linfty_opNorm_mul (halfSpinMatE hsol 0 * (P * (D + G)⁻¹ * P⁻¹))
      (halfSpinMatXi hsol 0)
    have h2 := Matrix.linfty_opNorm_mul (halfSpinMatE hsol 0) (P * (D + G)⁻¹ * P⁻¹)
    have h3 := Matrix.linfty_opNorm_mul (P * (D + G)⁻¹) P⁻¹
    have h4 := Matrix.linfty_opNorm_mul P (D + G)⁻¹
    calc ‖halfSpinMatE hsol 0 * (P * (D + G)⁻¹ * P⁻¹) * halfSpinMatXi hsol 0‖
        ≤ ‖halfSpinMatE hsol 0‖ * (‖P‖ * ‖(D + G)⁻¹‖ * ‖P⁻¹‖) * ‖halfSpinMatXi hsol 0‖ :=
          h1.trans (mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left
            (h3.trans (mul_le_mul_of_nonneg_right h4 (norm_nonneg _))) (norm_nonneg _)))
            (norm_nonneg _))
      _ ≤ ‖halfSpinMatE hsol 0‖ * (‖P‖ * (2 / Real.sqrt |t|) * ‖P⁻¹‖) *
            ‖halfSpinMatXi hsol 0‖ := by gcongr
      _ = C_rhs / Real.sqrt |t| := by dsimp only [C_rhs]; ring
  have hA_entry : ∀ (k : Fin N) (a b : Fin 2), ‖pauliC (s t (σ.symm k)) a b‖ ≤ C_mat := by
    intro k a b
    let L : Fin N → ℂ := fun i ↦ (ratSolMatrixNeg (fun m ↦ pauliC (s t m)) (x t) (z i)) a b
    let V : Fin N → ℂ := fun m ↦ pauliC (s t (σ.symm m)) a b
    have hCV : Matrix.cauchySubMatrix z y *ᵥ V = L := by
      ext i
      change ∑ m : Fin N, (z i - y m)⁻¹ * pauliC (s t (σ.symm m)) a b =
        (ratSolMatrixNeg (fun m ↦ pauliC (s t m)) (x t) (z i)) a b
      rw [ratSolMatrixNeg_def]
      simp only [y, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact σ.symm.sum_comp (fun m ↦ (z i - x t m)⁻¹ * pauliC (s t m) a b)
    have hV_eq : V = (Matrix.cauchySubMatrix z y)⁻¹ *ᵥ L := by
      have hdet : IsUnit (Matrix.cauchySubMatrix z y).det :=
        (Matrix.isUnit_iff_isUnit_det _).mp (by
          rw [isUnit_iff_exists]; exact ⟨Matrix.invCauchySubMatrix z y,
            Matrix.cauchySubMatrix_mul_invCauchySubMatrix hz_inj hy_inj hzy,
            Matrix.invCauchySubMatrix_mul_cauchySubMatrix hz_inj hy_inj hzy⟩)
      rw [← hCV, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    have hk_eq : pauliC (s t (σ.symm k)) a b =
        ∑ i : Fin N, (Matrix.cauchySubMatrix z y)⁻¹ k i * L i := by
      simpa only [V, Matrix.mulVec, dotProduct] using congr_fun hV_eq k
    rw [hk_eq]
    refine (norm_sum_le _ _).trans <| (sum_le_sum (g := fun _ ↦ C_c * C_rhs) fun i _ ↦ ?_).trans_eq
      (by simp [C_mat, mul_assoc])
    have hLi : ‖L i‖ ≤ C_rhs / Real.sqrt |t| :=
      (Matrix.norm_apply_le_linfty_opNorm _ a b).trans (hR_bound i)
    have hCi := hcau t ht_c y hy_im hnear k i
    rw [norm_mul]
    calc ‖(Matrix.cauchySubMatrix z y)⁻¹ k i‖ * ‖L i‖
        ≤ (C_c * Real.sqrt |t|) * (C_rhs / Real.sqrt |t|) :=
          mul_le_mul hCi hLi (norm_nonneg _) (by positivity)
      _ = C_c * C_rhs := by field_simp [hsq_pos.ne']
  have hcoord : ∀ (k : Fin N) (r : Fin 3), ‖s t (σ.symm k) r‖ ≤ C_mat := fun k r ↦ by
    rw [← pauliCoordC_pauliC (s t (σ.symm k)), pauliCoordC_apply]
    have hA := fun a b ↦ hA_entry k a b
    fin_cases r
    · change ‖(pauliC (s t (σ.symm k)) 1 0 + pauliC (s t (σ.symm k)) 0 1) / 2‖ ≤ C_mat
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_add_le (pauliC (s t (σ.symm k)) 1 0) (pauliC (s t (σ.symm k)) 0 1),
        hA 1 0, hA 0 1]
    · change ‖(pauliC (s t (σ.symm k)) 1 0 - pauliC (s t (σ.symm k)) 0 1) /
          (2 * Complex.I)‖ ≤ C_mat
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
      linarith [norm_sub_le (pauliC (s t (σ.symm k)) 1 0) (pauliC (s t (σ.symm k)) 0 1),
        hA 1 0, hA 0 1]
    · change ‖(pauliC (s t (σ.symm k)) 0 0 - pauliC (s t (σ.symm k)) 1 1) / 2‖ ≤ C_mat
      rw [norm_div, Complex.norm_ofNat]
      linarith [norm_sub_le (pauliC (s t (σ.symm k)) 0 0) (pauliC (s t (σ.symm k)) 1 1),
        hA 0 0, hA 1 1]
  have hj_coord : ∀ r : Fin 3, ‖s t j r‖ ≤ C_mat := fun r ↦ by
    simpa only [Equiv.symm_apply_apply] using hcoord (σ j) r
  have hsq : spinNormSq (s t j) ≤ 3 * C_mat ^ 2 := by
    rw [spinNormSq_def]
    calc ∑ r : Fin 3, ‖s t j r‖ ^ 2 ≤ ∑ _r : Fin 3, C_mat ^ 2 :=
          sum_le_sum fun r _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hj_coord r) 2
      _ = 3 * C_mat ^ 2 := by simp
  have hCm_nn : 0 ≤ C_mat := by dsimp only [C_mat, C_rhs]; positivity
  rw [spinNorm_def]
  calc Real.sqrt (spinNormSq (s t j)) ≤ Real.sqrt (3 * C_mat ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt 3 * C_mat := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hCm_nn]
    _ ≤ C_large := by dsimp only [C_large]; nlinarith [Real.sqrt_nonneg 3]

end LinftyOps

/-- Global-in-time uniform spin bound for any rational HWM solution with non-singular spectrum. -/
theorem spin_bounded_of_nonSingularSpectrum {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    (hspec : HasNonSingularSpectrum hsol) :
    ∃ C > (0 : ℝ), ∀ t : ℝ, ∀ j : Fin N, spinNorm (s t j) ≤ C := by
  obtain ⟨v, P, hP, hv, hL⟩ := real_diag_of_hasNonSingularSpectrum hsol hspec
  obtain ⟨t₀, R₀, σpos, σneg, ht₀, hR₀, hpos, hneg, -⟩ := pole_tracking_of_diag hsol hP hv hL
  obtain ⟨T₁, hT₁, C_large, hC_large, hbd⟩ := spinNorm_le_of_perm_tracking hsol hP hv hL hR₀
  let T := max t₀ T₁
  have hT_pos : 0 < T := lt_of_lt_of_le (by linarith) (le_max_right t₀ T₁)
  have hcompact : ∃ C_comp > (0 : ℝ), ∀ t ∈ Set.Icc (-T) T, ∀ j : Fin N,
      spinNorm (s t j) ≤ C_comp := by
    rcases isEmpty_or_nonempty (Fin N) with hE | hNE
    · exact ⟨1, one_pos, fun _ _ j ↦ (hE.false j).elim⟩
    · have hne : (Set.Icc (-T) T).Nonempty := ⟨0, ⟨by linarith, hT_pos.le⟩⟩
      have hmax : ∀ j : Fin N, ∃ M : ℝ, ∀ t ∈ Set.Icc (-T) T, spinNorm (s t j) ≤ M := fun j ↦ by
        obtain ⟨tₘ, -, htₘ⟩ := isCompact_Icc.exists_isMaxOn hne
          (continuous_spinNorm.comp (spin_continuous hsol j)).continuousOn
        exact ⟨spinNorm (s tₘ j), fun t ht ↦ htₘ ht⟩
      choose M hM using hmax
      refine ⟨(univ.sup' univ_nonempty M) + 1, ?_, fun t ht j ↦ ?_⟩
      · obtain ⟨j₀⟩ := hNE
        exact lt_of_le_of_lt (spinNorm_nonneg _)
          ((hM j₀ 0 ⟨by linarith, hT_pos.le⟩).trans_lt
            ((le_sup' M (mem_univ j₀)).trans_lt (lt_add_one _)))
      · exact (hM j t ht).trans ((le_sup' M (mem_univ j)).trans (lt_add_one _).le)
  obtain ⟨C_comp, hC_comp, hcomp_bd⟩ := hcompact
  refine ⟨max C_large C_comp, lt_max_of_lt_left hC_large, fun t j ↦ ?_⟩
  by_cases hIcc : t ∈ Set.Icc (-T) T
  · exact (hcomp_bd t hIcc j).trans (le_max_right _ _)
  · rw [Set.mem_Icc, not_and_or, not_le, not_le] at hIcc
    rcases hIcc with hlt | hgt
    · have ht_abs : T₁ ≤ |t| := by
        rw [abs_of_neg (by linarith)]; linarith [le_max_right t₀ T₁]
      have ht_neg : t ≤ -t₀ := by linarith [le_max_left t₀ T₁]
      refine (hbd t ht_abs σneg (fun k ↦ ?_) j).trans (le_max_left _ _)
      simpa only [Equiv.apply_symm_apply] using hneg t ht_neg (σneg.symm k)
    · have ht_abs : T₁ ≤ |t| := by
        rw [abs_of_pos (by linarith)]; linarith [le_max_right t₀ T₁]
      have ht_pos : t₀ ≤ t := by linarith [le_max_left t₀ T₁]
      refine (hbd t ht_abs σpos (fun k ↦ ?_) j).trans (le_max_left _ _)
      simpa only [Equiv.apply_symm_apply] using hpos t ht_pos (σpos.symm k)

/-- Lemma `lemma:spins` (Section 4.1): under non-singular spectrum, all spin norms are uniformly
bounded for $t \ge 0$. -/
theorem lemma_spins {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ} {x : ℝ → Fin N → ℂ}
    (hsol : IsRationalHWMSolution N m₀ s x) (hspec : HasNonSingularSpectrum hsol) :
    ∃ C > (0 : ℝ), ∀ t ≥ (0 : ℝ), ∀ j : Fin N, spinNorm (s t j) ≤ C := by
  obtain ⟨C, hC, hbd⟩ := spin_bounded_of_nonSingularSpectrum hsol hspec
  exact ⟨C, hC, fun t _ j ↦ hbd t j⟩

/-! ### 3. Systematic Scattering and Unconditional Local Condition -/

/-- Theorem `thm:systematicScattering` (Section 1.2 & Section 4.1): any global rational HWM
solution with non-singular spectrum enters the local scattering regime $\alpha(t_0) > 0$ (for
$N \ge 2$), satisfies $(C_3)$ with distinct asymptotic speeds and nonzero limiting spins, and
scatters in $H^r(\mathbb{R})$ and $\dot{H}^r(\mathbb{R})$ for every $r \ge 0$. -/
theorem theorem_systematicScattering {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x)
    (hspec : HasNonSingularSpectrum hsol) :
    (2 ≤ N → ∃ t₀ : ℝ, 0 < minReVelGap m₀ (s t₀) (x t₀) ∧ 0 < localAlpha m₀ (s t₀) (x t₀)) ∧
    ∃ (v : Fin N → ℝ) (xInf : Fin N → ℂ) (sInf : Fin N → Fin 3 → ℂ),
      Function.Injective v ∧ (∀ j, 0 < (xInf j).im) ∧ (∀ j, sInf j ≠ 0) ∧
      (∀ j, Tendsto (fun t ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) ∧
      (∀ j, Tendsto (fun t ↦ s t j) atTop (𝓝 (sInf j))) ∧
      (∀ j, Tendsto (fun t ↦ poleVelocity m₀ (s t) (x t) j) atTop (𝓝 (v j : ℂ))) ∧
      (∀ (r : ℝ) (hr : 0 ≤ r) (hx : ∀ j, 0 < (xInf j).im),
        Tendsto (fun t : ℝ ↦ ‖ratSolPerturbBessel r hr (s t) (x t) (fun j ↦ (hsol.constraints t
          (Set.mem_univ t)).2.1 j) - ratSolPerturbBessel r hr sInf (fun j ↦ ((v j * t : ℝ) : ℂ) +
          xInf j) (fun j ↦ by simpa using hx j)‖) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r (ratSolPerturbLp (s t) (x t)
          (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) - ratSolPerturbLp sInf
          (fun j ↦ ((v j * t : ℝ) : ℂ) + xInf j) (fun j ↦ by simpa using hx j)))
          atTop (𝓝 0)) := by
  obtain ⟨v₀, P, hP, hv₀, hL⟩ := real_diag_of_hasNonSingularSpectrum hsol hspec
  obtain ⟨t₀, ht₀, hsep_poles⟩ := lemma_poles hsol hP hv₀ hL
  obtain ⟨C, hC, hspin_bd⟩ := spin_bounded_of_nonSingularSpectrum hsol hspec
  have hC1 : ScatteringConditionC1 s x := (scatteringConditionC1_def s x).mpr <| by
    by_cases hN2 : 2 ≤ N
    · have hδ : 0 < minSpeedGap v₀ / 2 := half_pos (minSpeedGap_pos hN2 hv₀)
      refine ⟨max t₀ 0, minSpeedGap v₀ / 2, C, hδ, fun t ht j k hjk ↦ ?_,
        fun t _ j ↦ hspin_bd t j⟩
      have h1 : t₀ ≤ |t| := by
        have ht0 : 0 ≤ t := ((le_max_right t₀ 0).trans_lt ht).le
        rw [abs_of_nonneg ht0]; exact ((le_max_left t₀ 0).trans_lt ht).le
      exact (show minSpeedGap v₀ / 2 * t = |t| * minSpeedGap v₀ / 2 by
        rw [abs_of_pos ((le_max_right t₀ 0).trans_lt ht)]; ring) ▸ hsep_poles t h1 j k hjk
    · refine ⟨0, 1, C, one_pos, fun _ _ j k hjk ↦ (hN2 (two_le_of_ne hjk)).elim,
        fun t _ j ↦ hspin_bd t j⟩
  obtain ⟨v, xInf, sInf, hv_inj, hxInf_im, hx_lim, hs_lim, hv_lim⟩ :=
    (scatteringConditionC3Distinct_def m₀ s x).mp
      (scattering_conditionC1_imp_C3Distinct (hsol.on_Ici 0) hC1)
  have hsInf_ne : ∀ j : Fin N, sInf j ≠ 0 := fun j ↦ by
    obtain ⟨t₁, η, Sb, hη, hsep₁, hs₁⟩ := (scatteringConditionC1_def s x).mp hC1
    let T₁ := max t₁ 0 + 1
    have hT₁_pos : 0 < T₁ := by linarith [le_max_right t₁ (0 : ℝ)]
    have hT₁_gt : t₁ < T₁ := by linarith [le_max_left t₁ (0 : ℝ)]
    let S := max Sb 0
    have hS : 0 ≤ S := le_max_right _ _
    let Ck := 2 * (N : ℝ) * S / η ^ 2
    have hge := ge_of_tendsto (continuous_spinNorm.continuousAt.tendsto.comp (hs_lim j)) <| by
      filter_upwards [eventually_ge_atTop T₁] with t ht
      simpa only [zero_add, one_mul, Function.comp_def] using spinNorm_ge_of_deriv_le_inv_sq_mul
        (C := Ck) (D := 0) (η := 1) ht (by positivity) one_pos (by linarith)
        (fun τ _ ↦ hsol.spin_ne_zero τ trivial j)
        (fun τ _ ↦ (hsol.hasDerivAt_spin τ j).hasDerivWithinAt)
        (fun τ hτ ↦ (spinNorm_spinODERhs_le hS (mul_pos hη (hT₁_pos.trans_le hτ.1))
          (fun k ↦ (hs₁ τ (hT₁_gt.trans_le hτ.1) k).trans (le_max_left _ _))
          (fun j' k' hjk ↦ hsep₁ τ (hT₁_gt.trans_le hτ.1) j' k' hjk) j).trans_eq <| by
            dsimp only [Ck]; simp only [zero_add, one_mul]
            field_simp [hη.ne', (hT₁_pos.trans_le hτ.1).ne'])
    have hpos : 0 < spinNorm (sInf j) := lt_of_lt_of_le
      (mul_pos ((spinNorm_pos_iff _).mpr (hsol.spin_ne_zero T₁ trivial j)) (Real.exp_pos _)) hge
    exact (spinNorm_pos_iff _).mp hpos
  refine ⟨fun hN2 ↦ ?_, v, xInf, sInf, hv_inj, hxInf_im, hsInf_ne, hx_lim, hs_lim, hv_lim,
    fun r hr _ ↦ ?_⟩
  · let δ := minSpeedGap v
    have hδ : 0 < δ := minSpeedGap_pos hN2 hv_inj
    have hv_re : ∀ j : Fin N, Tendsto (fun t ↦ (poleVelocity m₀ (s t) (x t) j).re) atTop
        (𝓝 (v j)) := fun j ↦ by
      simpa only [Function.comp_def, Complex.ofReal_re] using
        Complex.continuous_re.continuousAt.tendsto.comp (hv_lim j)
    have h_ev_vel : ∀ᶠ t in atTop, δ / 2 ≤ minReVelGap m₀ (s t) (x t) := by
      have h1 : ∀ j k : Fin N, ∀ᶠ t in atTop, j ≠ k →
          δ / 2 ≤ |(poleVelocity m₀ (s t) (x t) j).re - (poleVelocity m₀ (s t) (x t) k).re| :=
        fun j k ↦ by
          by_cases hjk : j = k
          · exact Eventually.of_forall fun _ h ↦ (h hjk).elim
          · have hgap := minSpeedGap_le v hjk
            exact (((hv_re j).sub (hv_re k)).abs.eventually
              (le_mem_nhds (by linarith))).mono fun _ ht _ ↦ ht
      exact (eventually_all.2 fun j ↦ eventually_all.2 (h1 j)).mono fun t ht ↦
        (le_minReVelGap_iff hN2 m₀ (s t) (x t)).mpr ht
    let S_bd := ∑ j : Fin N, (spinNorm (sInf j) + 1)
    have hS_nn : 0 ≤ S_bd := sum_nonneg fun j _ ↦ by linarith [spinNorm_nonneg (sInf j)]
    have h_ev_spin : ∀ᶠ t in atTop, maxSpinNorm (s t) ≤ S_bd := by
      have h1 : ∀ j : Fin N, ∀ᶠ t in atTop, spinNorm (s t j) ≤ S_bd := fun j ↦ by
        have hlt : spinNorm (sInf j) < S_bd := lt_of_lt_of_le (lt_add_one _)
          (single_le_sum (f := fun m ↦ spinNorm (sInf m) + 1)
            (fun m _ ↦ by linarith [spinNorm_nonneg (sInf m)]) (mem_univ j))
        exact ((continuous_spinNorm.continuousAt.tendsto.comp (hs_lim j)).eventually
          (ge_mem_nhds hlt)).mono fun _ ht ↦ ht
      exact (eventually_all.2 h1).mono fun t ht ↦ (maxSpinNorm_le_iff hS_nn).mpr ht
    let R_x := ∑ j : Fin N, (‖xInf j‖ + 1)
    have h_ev_pole : ∀ᶠ t in atTop, δ * t - 2 * R_x ≤ minRePoleGap (x t) := by
      have hnear : ∀ j : Fin N, ∀ᶠ t in atTop, ‖x t j - ((v j * t : ℝ) : ℂ)‖ ≤ R_x := fun j ↦ by
        have hlt : ‖xInf j‖ < R_x := lt_of_lt_of_le (lt_add_one _)
          (single_le_sum (f := fun m ↦ ‖xInf m‖ + 1)
            (fun m _ ↦ by linarith [norm_nonneg (xInf m)]) (mem_univ j))
        exact ((hx_lim j).norm.eventually (ge_mem_nhds hlt)).mono fun _ ht ↦ ht
      refine ((eventually_all.2 hnear).and (eventually_ge_atTop 0)).mono fun t ⟨hnt, ht0⟩ ↦ ?_
      refine (le_minRePoleGap_iff hN2 (x t)).mpr fun j k hjk ↦ ?_
      have hjr0 : |(x t j).re - v j * t| ≤ ‖x t j - ((v j * t : ℝ) : ℂ)‖ := by
        simpa only [Complex.sub_re, Complex.ofReal_re] using
          Complex.abs_re_le_norm (x t j - ((v j * t : ℝ) : ℂ))
      have hkr0 : |(x t k).re - v k * t| ≤ ‖x t k - ((v k * t : ℝ) : ℂ)‖ := by
        simpa only [Complex.sub_re, Complex.ofReal_re] using
          Complex.abs_re_le_norm (x t k - ((v k * t : ℝ) : ℂ))
      have hjr : |(x t j).re - v j * t| ≤ R_x := hjr0.trans (hnt j)
      have hkr : |(x t k).re - v k * t| ≤ R_x := hkr0.trans (hnt k)
      have hgap : δ * t ≤ |(v j - v k) * t| := by
        rw [abs_mul, abs_of_nonneg ht0]
        exact mul_le_mul_of_nonneg_right (minSpeedGap_le v hjk) ht0
      have htri : |(v j - v k) * t| ≤ |(x t j).re - (x t k).re| + 2 * R_x := by
        rw [show (v j - v k) * t = ((x t j).re - (x t k).re) -
          ((x t j).re - v j * t) + ((x t k).re - v k * t) by ring]
        linarith [abs_add_le (((x t j).re - (x t k).re) - ((x t j).re - v j * t))
          ((x t k).re - v k * t),
          abs_sub ((x t j).re - (x t k).re) ((x t j).re - v j * t)]
      linarith
    let T_big := (16 * (N : ℝ) * S_bd / (δ / 2) + 2 * R_x + 1) / δ
    obtain ⟨t₁, ht₁, hvel, hsp, hpo⟩ :=
      (eventually_ge_atTop T_big).and (h_ev_vel.and (h_ev_spin.and h_ev_pole)) |>.exists
    have hvel_pos : 0 < minReVelGap m₀ (s t₁) (x t₁) := lt_of_lt_of_le (half_pos hδ) hvel
    have hmul_div : 16 * (N : ℝ) * maxSpinNorm (s t₁) / minReVelGap m₀ (s t₁) (x t₁) ≤
        16 * (N : ℝ) * S_bd / (δ / 2) :=
      div_le_div₀ (by positivity) (by gcongr) (half_pos hδ) hvel
    have hT_gt : 16 * (N : ℝ) * S_bd / (δ / 2) + 2 * R_x < δ * t₁ := by
      have := ((div_le_iff₀ hδ).mp ht₁).trans_eq (mul_comm _ _)
      linarith
    refine ⟨t₁, hvel_pos, ?_⟩
    rw [localAlpha_def]
    linarith
  · have hsob := proposition_scattering_sobolev r hr v xInf hxInf_im sInf x
      (fun t j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) hx_lim s hs_lim
    exact ⟨hsob.2.2.1, hsob.2.2.2⟩

/-- Theorem `thm:localCondition` (Section 1.2): any global rational HWM solution satisfying
$\nu(t_0) > 0$ and $\alpha(t_0) > 0$ at some time $t_0 \in \mathbb{R}$ (without requiring
`SameOrderAsSpeeds`) has non-singular spectrum, satisfies $(C_3)$ with distinct asymptotic speeds,
and scatters in $H^r(\mathbb{R})$ and $\dot{H}^r(\mathbb{R})$ for all $r \ge 0$. -/
theorem theorem_localCondition {m₀ : Fin 3 → ℝ} {s : ℝ → Fin N → Fin 3 → ℂ}
    {x : ℝ → Fin N → ℂ} (hsol : IsRationalHWMSolution N m₀ s x) (t₀ : ℝ)
    (hν : 0 < minReVelGap m₀ (s t₀) (x t₀))
    (hα : 0 < localAlpha m₀ (s t₀) (x t₀)) :
    ∃ (v : Fin N → ℝ) (xInf : Fin N → ℂ) (sInf : Fin N → Fin 3 → ℂ),
      Function.Injective v ∧ (∀ j, 0 < (xInf j).im) ∧
      (∀ j, Tendsto (fun t ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) ∧
      (∀ j, Tendsto (fun t ↦ s t j) atTop (𝓝 (sInf j))) ∧
      (∀ j, Tendsto (fun t ↦ poleVelocity m₀ (s t) (x t) j) atTop (𝓝 (v j : ℂ))) ∧
      (∀ (r : ℝ) (hr : 0 ≤ r) (hx : ∀ j, 0 < (xInf j).im),
        Tendsto (fun t : ℝ ↦ ‖ratSolPerturbBessel r hr (s t) (x t) (fun j ↦ (hsol.constraints t
          (Set.mem_univ t)).2.1 j) - ratSolPerturbBessel r hr sInf (fun j ↦ ((v j * t : ℝ) : ℂ) +
          xInf j) (fun j ↦ by simpa using hx j)‖) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r (ratSolPerturbLp (s t) (x t)
          (fun j ↦ (hsol.constraints t (Set.mem_univ t)).2.1 j) - ratSolPerturbLp sInf
          (fun j ↦ ((v j * t : ℝ) : ℂ) + xInf j) (fun j ↦ by simpa using hx j)))
          atTop (𝓝 0)) := by
  have hN : 2 ≤ N := by
    by_contra hlt; push Not at hlt
    have hempty : ¬ (univ : Finset (Fin N)).offDiag.Nonempty := by
      rintro ⟨⟨j, k⟩, hjk⟩; rw [mem_offDiag] at hjk; exact hjk.2.2 (by omega)
    simp [minReVelGap_def, hempty] at hν
  set S := maxSpinNorm (s t₀)
  set ν := minReVelGap m₀ (s t₀) (x t₀)
  set D := minRePoleGap (x t₀)
  have hS : 0 < S := maxSpinNorm_pos (by omega) (hsol.spin_ne_zero t₀ (Set.mem_univ t₀))
  have hα' : 16 * (N : ℝ) * S / ν < D := by rw [localAlpha_def] at hα; linarith
  have hD : 0 < D := lt_trans (by positivity) hα'
  let d : Fin N → ℂ := fun j ↦ poleVelocity m₀ (s t₀) (x t₀) j
  let E : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun j k ↦
    if j = k then 0 else -dotProduct (halfSpinXi hsol t₀ j) (halfSpinE hsol t₀ k) /
      (x t₀ j - x t₀ k)
  have hL_eq : laxL hsol t₀ = Matrix.diagonal d + E := by
    ext j k; by_cases hjk : j = k
    · subst hjk; simp [d, E, laxL_apply]
    · simp [d, E, laxL_apply, hjk]
  have hsep : ∀ j k : Fin N, j ≠ k → 2 * (ν / 2) ≤ ‖d j - d k‖ := fun j k hjk ↦ by
    have h1 := minReVelGap_le m₀ (s t₀) (x t₀) hjk
    have h2 : |(d j).re - (d k).re| ≤ ‖d j - d k‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (d j - d k)
    linarith
  have hE : ∀ j : Fin N, ∑ k : Fin N, ‖E j k‖ < ν / 2 := fun j ↦ by
    have h_entry : ∀ k : Fin N, ‖E j k‖ ≤ 2 * S / D := fun k ↦ by
      by_cases hjk : j = k
      · subst hjk; simp only [E, Matrix.of_apply, ↓reduceIte, norm_zero]; positivity
      · have hdot2 :
            ‖dotProduct (halfSpinXi hsol t₀ j) (halfSpinE hsol t₀ k)‖ ^ 2 ≤ (2 * S) ^ 2 := by
          rw [← norm_pow, halfSpinXi_dot_sq, norm_mul, norm_neg, Complex.norm_ofNat]
          have hle := norm_dotProduct_le_spinNorm_mul (s t₀ j) (s t₀ k)
          have hSj : spinNorm (s t₀ j) ≤ S := spinNorm_le_maxSpinNorm (s t₀) j
          have hSk : spinNorm (s t₀ k) ≤ S := spinNorm_le_maxSpinNorm (s t₀) k
          nlinarith [spinNorm_nonneg (s t₀ j), spinNorm_nonneg (s t₀ k)]
        have hdot : ‖dotProduct (halfSpinXi hsol t₀ j) (halfSpinE hsol t₀ k)‖ ≤ 2 * S := by
          nlinarith [norm_nonneg (dotProduct (halfSpinXi hsol t₀ j) (halfSpinE hsol t₀ k)),
            sq_nonneg (‖dotProduct (halfSpinXi hsol t₀ j) (halfSpinE hsol t₀ k)‖ - 2 * S)]
        have hden : D ≤ ‖x t₀ j - x t₀ k‖ := (minRePoleGap_le (x t₀) hjk).trans <| by
          simpa only [Complex.sub_re] using Complex.abs_re_le_norm (x t₀ j - x t₀ k)
        simp only [E, Matrix.of_apply, hjk, ↓reduceIte, norm_div, norm_neg]
        exact div_le_div₀ (by positivity) hdot hD hden
    have hsum : ∑ k : Fin N, ‖E j k‖ ≤ 2 * (N : ℝ) * S / D :=
      (sum_le_sum fun k _ ↦ h_entry k).trans_eq <| by simp; ring
    have hND : 16 * (N : ℝ) * S / D < ν := by
      rw [div_lt_iff₀ hD]
      have h1 := ((div_lt_iff₀ hν).mp hα').trans_eq (mul_comm _ _)
      linarith
    have hlt8 : 2 * (N : ℝ) * S / D < ν / 8 := by
      have heq : 2 * (N : ℝ) * S / D = (16 * (N : ℝ) * S / D) / 8 := by ring
      linarith
    linarith
  have hsep_char : (laxL hsol t₀).charpoly.Separable := by
    rw [hL_eq]
    exact (gershgorin_rouche_charpoly_roots (half_pos hν) hsep hE).1
  have hspec : HasNonSingularSpectrum hsol :=
    (hasNonSingularSpectrum_iff_charpoly_separable_at hsol t₀).mpr hsep_char
  obtain ⟨-, v, xInf, sInf, hv_inj, hxInf_im, -, hx_lim, hs_lim, hv_lim, hsob⟩ :=
    theorem_systematicScattering hsol hspec
  exact ⟨v, xInf, sInf, hv_inj, hxInf_im, hx_lim, hs_lim, hv_lim, hsob⟩

end Papers.arxiv_2502_08604
