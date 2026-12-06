module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emer Lopera, Nsoki Mavinga, Diana Sanchez,
   "Nonresonance for problems involving $(p,q)$-Laplacian equations with nonlinear
   perturbations", arXiv:2507.08229 (v1), https://arxiv.org/abs/2507.08229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08229.NehariManifold

import PaperLib.Analysis.Sobolev.WkpReflexive
import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Analysis.Calculus.LagrangeMultipliers
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Supercritical Eigenvalue Existence ($p < q$) and Complete Spectrum (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes items (iii)–(iv) of Lemma 12
(`Manuscript.tex:589–592`), Lemma 13 (`Manuscript.tex:720`), Theorem 1 (`Manuscript.tex:183`),
and Corollary 1 (`Manuscript.tex:187`) of `arXiv:2507.08229v1`:
* Lemma 12 (iii)–(iv) (`Manuscript.tex:589–592`): when `p < q` and `\lambda > \Lambda_q`, the
  Nehari infimum `m_\lambda` is strictly positive and `J_\lambda` attains `m_\lambda` on
  `\mathcal{N}_\lambda`.
* Lemma 13 (`Manuscript.tex:720`): via Lagrange multipliers on `\mathcal{N}_\lambda`, every
  `\lambda > \Lambda_q` is an eigenvalue when `p < q`.
* Theorem 1 (`Manuscript.tex:183`) and Corollary 1 (`Manuscript.tex:187`) (repaired over the
  unconstrained principal Rayleigh infima `\Lambda_q`, `\Gamma_q`, `\Pi_q`): complete
  characterization of the spectrum of `(2)` as `(\Lambda_q, \infty)`, together with the
  Steklov-like (`m = 0, \rho = 1`) and Neumann-like (`m = 1, \rho = 0`) special cases.

## Main declarations

* `nehariInf_pos`, `exists_isMinOn_nehariSet`: Lemma 12 (iii)–(iv) (`Manuscript.tex:589–592`).
* `isEigenvalue_of_gt_of_gt_Lambda_q`: Lemma 13 (repaired over `\Lambda_q`, `Manuscript.tex:720`).
* `isEigenvalue_iff_gt_Lambda_q`: Theorem 1 (repaired over `\Lambda_q`, `Manuscript.tex:183`).
* `isEigenvalue_steklov_iff_gt_Gamma_q`, `isEigenvalue_neumann_iff_gt_Pi_q`:
  Corollary 1 (i)–(ii) (repaired over unconstrained `\Gamma_q`, `\Pi_q`, `Manuscript.tex:187`).

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`):
* Theorem 1 and Corollary 1 (`Manuscript.tex:183–193`).
* Lemma 12 (iii)–(iv) (`Manuscript.tex:661–717`).
* Lemma 13 and proof of Theorem 1 (`Manuscript.tex:720–764`).

## Formalization notes

In `Manuscript.tex:160–171`, `\Lambda_q` is defined over the sign-change cone
`\mathcal{C} \setminus \{0\}`, which excludes positive principal eigenfunctions and invalidates
Theorem 1 and Corollary 1 for constant weights (`ErrataCounterexamples.lean`). Over the
unconstrained principal Rayleigh infimum `\Lambda_q`, Theorem 1 and Corollary 1 hold
unconditionally.
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2507_08229

/-! ### 1. Positivity and Attainment of the Nehari Infimum (Lemma 12) -/

section SupercriticalNehariAttainment

private lemma contDiff_weightedEnergy_w1p'' {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {c : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr1 : 1 < r) (hr_top : r ≠ ⊤) :
    ContDiff ℝ 1 (weightedEnergy Ω c r) := by
  have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans hr1).ne' hr_top
  have heq : weightedEnergy Ω c r =
      fun v : W1p volume Ω r ↦
        r.toReal * (pDirichletEnergy v + weightedLpPower c r (W1p.valueL v)) := by
    ext v
    rw [weightedEnergy_def, pDirichletEnergy_def, weightedLpPower_def, W1p.valueL_apply]
    field_simp [hr_pos.ne']
  rw [heq]
  exact ((contDiff_pDirichletEnergy_w1p Ω hr1 hr_top).add
    ((contDiff_weightedLpPower_real hr1 hr_top hc).comp W1p.valueL.contDiff)).const_smul r.toReal

private lemma integrable_bdd_mul_abs_rpow'' {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {c : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc_mem : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ⊤) (v : Lp ℝ r (volume.restrict (Ω : Set _))) :
    Integrable (fun x ↦ c x * |v x| ^ r.toReal)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hint_rpow := (Lp.memLp v).integrable_norm_rpow hr0 hr_top
  refine (hint_rpow.const_mul
    ((eLpNorm c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal)).mono'
    (hc_mem.aestronglyMeasurable.mul
      ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const r.toReal).aestronglyMeasurable) ?_
  filter_upwards [memLp_top_ae_abs_le hc_mem] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (abs_nonneg _) _)

private lemma convexOn_weightedEnergy'' {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc_mem : MemLp c ⊤ (volume.restrict (Ω : Set _)))
    (hc_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c x)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr_top : r ≠ ⊤) :
    ConvexOn ℝ univ (weightedEnergy Ω c r) := by
  have hr_ge1 : (1 : ℝ) ≤ r.toReal := ENNReal.toReal_mono hr_top (Fact.out : 1 ≤ r)
  have hr_pos : 0 < r.toReal := zero_lt_one.trans_le hr_ge1
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hgrad_le : ‖W1p.gradient (a • u + b • v)‖ ^ r.toReal ≤
      a * ‖W1p.gradient u‖ ^ r.toReal + b * ‖W1p.gradient v‖ ^ r.toReal := by
    have hgrad_eq : W1p.gradient (a • u + b • v) = a • W1p.gradient u + b • W1p.gradient v := by
      rw [← W1p.gradientL_apply, map_add, map_smul, map_smul, W1p.gradientL_apply,
        W1p.gradientL_apply]
    have hnorm_le : ‖W1p.gradient (a • u + b • v)‖ ≤
        a * ‖W1p.gradient u‖ + b * ‖W1p.gradient v‖ := by
      rw [hgrad_eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hr_pos.le).trans
      ((convexOn_rpow hr_ge1).2 (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (norm_nonneg _))
        ha hb hab)
  have hval_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c x * |W1p.value (a • u + b • v) x| ^ r.toReal ≤
        a * (c x * |W1p.value u x| ^ r.toReal) + b * (c x * |W1p.value v x| ^ r.toReal) := by
    filter_upwards [W1p.value_add_ae (a • u) (b • v), W1p.value_smul_ae a u,
      W1p.value_smul_ae b v, hc_nn] with x hadd hsm1 hsm2 hcx
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul]
    have habs_le : |a * W1p.value u x + b * W1p.value v x| ≤
        a * |W1p.value u x| + b * |W1p.value v x| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hpow := (Real.rpow_le_rpow (abs_nonneg _) habs_le hr_pos.le).trans
      ((convexOn_rpow hr_ge1).2 (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _))
        ha hb hab)
    calc c x * |a * W1p.value u x + b * W1p.value v x| ^ r.toReal
        ≤ c x * (a * |W1p.value u x| ^ r.toReal + b * |W1p.value v x| ^ r.toReal) :=
          mul_le_mul_of_nonneg_left hpow hcx
      _ = a * (c x * |W1p.value u x| ^ r.toReal) + b * (c x * |W1p.value v x| ^ r.toReal) := by
          ring
  have hint_u := (integrable_bdd_mul_abs_rpow'' Ω hc_mem hr_top (W1p.value u)).const_mul a
  have hint_v := (integrable_bdd_mul_abs_rpow'' Ω hc_mem hr_top (W1p.value v)).const_mul b
  have hval_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c x * |W1p.value (a • u + b • v) x| ^ r.toReal ≤
      a * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c x * |W1p.value u x| ^ r.toReal) +
        b * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c x * |W1p.value v x| ^ r.toReal) := by
    refine (integral_mono_ae
      (integrable_bdd_mul_abs_rpow'' Ω hc_mem hr_top (W1p.value (a • u + b • v)))
      (hint_u.add hint_v) hval_ae).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hint_u hint_v, integral_const_mul, integral_const_mul]
  rw [weightedEnergy_def, weightedEnergy_def, weightedEnergy_def, smul_eq_mul, smul_eq_mul]
  linarith

private lemma exists_minimizingSeq_nehariSet {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p < q)
    {lam : ℝ} (hlam : Lambda_q hΩ c₂ m ρ p q hq_top < lam) :
    BddBelow (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam ''
      NehariSet hΩ c₁ c₂ m ρ p q hq_top lam) ∧
    0 ≤ nehariInf hΩ c₁ c₂ m ρ p q hq_top lam ∧
    ∃ u : ℕ → W1p volume Ω (max p q),
      (∀ n, u n ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam) ∧
      Tendsto (fun n ↦ rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam (u n))
        atTop (𝓝 (nehariInf hΩ c₁ c₂ m ρ p q hq_top lam)) := by
  have hc₁_nn := (condC1_iff Ω c₁ c₂).mp hc1 |>.2.2.1
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hne := nehariSet_nonempty_of_gt_Lambda_q hN hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top hpq hlam
  have hc_qp_pos : 0 < (q.toReal - p.toReal) / (p.toReal * q.toReal) :=
    div_pos (sub_pos.mpr hpq_real) (mul_pos hp_pos hq_pos)
  have hbdd_below : BddBelow (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam ''
      NehariSet hΩ c₁ c₂ m ρ p q hq_top lam) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    rw [rayleighFunctional_eq_of_mem_nehariSet hΩ c₁ c₂ m ρ hp1 hp_top hq1 hq_top hv]
    exact mul_nonneg hc_qp_pos.le (weightedEnergy_nonneg hc₁_nn _)
  have hm_nn : 0 ≤ nehariInf hΩ c₁ c₂ m ρ p q hq_top lam := by
    rw [nehariInf_def]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [rayleighFunctional_eq_of_mem_nehariSet hΩ c₁ c₂ m ρ hp1 hp_top hq1 hq_top hv]
    exact mul_nonneg hc_qp_pos.le (weightedEnergy_nonneg hc₁_nn _)
  have hex_seq : ∀ n : ℕ, ∃ u_n ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam,
      rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam u_n ≤
        nehariInf hΩ c₁ c₂ m ρ p q hq_top lam + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
    obtain ⟨u_n, hu_n, _⟩ :=
      exists_isApproxMinOn hne hbdd_below (by positivity : 0 < ((n : ℝ) + 1)⁻¹)
    exact ⟨u_n, hu_n.mem, by rw [nehariInf_def]; exact hu_n.le_sInf_add⟩
  choose u hu_mem hu_approx using hex_seq
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ nehariInf hΩ c₁ c₂ m ρ p q hq_top lam + ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (nehariInf hΩ c₁ c₂ m ρ p q hq_top lam)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add h0
  have hu_min : Tendsto (fun n ↦ rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam (u n))
      atTop (𝓝 (nehariInf hΩ c₁ c₂ m ρ p q hq_top lam)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun n ↦ by rw [nehariInf_def]; exact csInf_le hbdd_below (mem_image_of_mem _ (hu_mem n)))
      hu_approx
  exact ⟨hbdd_below, hm_nn, u, hu_mem, hu_min⟩

private lemma tendsto_rpow_zero'' {f : ℕ → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k ↦ f k ^ θ) atTop (𝓝 0) := by
  have hcont : ContinuousAt (fun x : ℝ ↦ x ^ θ) 0 :=
    Real.continuousAt_rpow_const 0 θ (Or.inr hθ.le)
  have hlim := hcont.tendsto.comp hf
  rwa [Real.zero_rpow hθ.ne'] at hlim

private lemma tendsto_const_mul_zero'' {f : ℕ → ℝ} (c : ℝ)
    (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun k ↦ c * f k) atTop (𝓝 0) := by
  simpa only [mul_zero] using hf.const_mul c

private lemma lp_eq_zero_of_tendsto_of_ae_eq'' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤) (hpq : p < q)
    (hμ : μ univ < ⊤)
    {y : Lp ℝ q μ} {a : ℕ → Lp ℝ q μ} {b : ℕ → Lp ℝ p μ}
    (ha_lim : Tendsto a atTop (𝓝 y))
    (hb_lim : Tendsto (fun j ↦ ‖b j‖) atTop (𝓝 0))
    (hae : ∀ j, (b j : α → ℝ) =ᵐ[μ] (a j : α → ℝ)) :
    y = 0 := by
  apply Lp.ext
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hexp_nn : 0 ≤ 1 / p.toReal - 1 / q.toReal :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hp_pos hpq_real.le)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  obtain ⟨C_μ, hC_μ⟩ : ∃ C : ℝ, (μ univ ^ (1 / p.toReal - 1 / q.toReal)).toReal = C := ⟨_, rfl⟩
  have h_enorm_le : ∀ j : ℕ,
      (eLpNorm (y : α → ℝ) p μ).toReal ≤ C_μ * ‖y - a j‖ + ‖b j‖ := fun j ↦ by
    have htri : eLpNorm (y : α → ℝ) p μ ≤
        eLpNorm ((y : α → ℝ) - (b j : α → ℝ)) p μ + eLpNorm (b j : α → ℝ) p μ := by
      have hsum := eLpNorm_add_le (f := (y : α → ℝ) - (b j : α → ℝ)) (g := (b j : α → ℝ))
        (μ := μ) (Fact.out : 1 ≤ p)
      rwa [sub_add_cancel] at hsum
    have hae_diff : ((y : α → ℝ) - (b j : α → ℝ)) =ᵐ[μ] ((y - a j : Lp ℝ q μ) : α → ℝ) := by
      filter_upwards [Lp.coeFn_sub y (a j), hae j] with x hxsub hxj
      dsimp only [Pi.sub_apply]
      rw [hxsub, Pi.sub_apply, hxj]
    have h1 : eLpNorm ((y : α → ℝ) - (b j : α → ℝ)) p μ ≤
        eLpNorm ((y - a j : Lp ℝ q μ) : α → ℝ) q μ * μ univ ^ (1 / p.toReal - 1 / q.toReal) := by
      rw [eLpNorm_congr_ae hae_diff]
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le (Lp.aestronglyMeasurable (y - a j))
    have hfin1 : eLpNorm ((y - a j : Lp ℝ q μ) : α → ℝ) q μ *
        μ univ ^ (1 / p.toReal - 1 / q.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top (Lp.eLpNorm_ne_top _) (ENNReal.rpow_ne_top_of_nonneg hexp_nn hμ.ne)
    have hfin2 : eLpNorm (b j : α → ℝ) p μ ≠ ⊤ := Lp.eLpNorm_ne_top _
    have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin1, hfin2⟩)
      (htri.trans (add_le_add_left h1 _))
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul, hC_μ, ← Lp.norm_def, ← Lp.norm_def,
      mul_comm] at htoReal
    exact htoReal
  have hrhs0 : Tendsto (fun j ↦ C_μ * ‖y - a j‖ + ‖b j‖) atTop (𝓝 0) := by
    have hsub0 : Tendsto (fun j ↦ ‖y - a j‖) atTop (𝓝 0) := by
      simpa [sub_self] using ((tendsto_const_nhds (x := y)).sub ha_lim).norm
    simpa using (hsub0.const_mul C_μ).add hb_lim
  have heq0 : (eLpNorm (y : α → ℝ) p μ).toReal = 0 :=
    le_antisymm (ge_of_tendsto' hrhs0 h_enorm_le) ENNReal.toReal_nonneg
  have hfin_y : eLpNorm (y : α → ℝ) p μ ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top y) (ENNReal.rpow_ne_top_of_nonneg hexp_nn hμ.ne))
      (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq.le (Lp.aestronglyMeasurable y))
  have hae0 : (y : α → ℝ) =ᵐ[μ] 0 :=
    (eLpNorm_eq_zero_iff hp0).mp ((ENNReal.toReal_eq_zero_iff _).mp heq0 |>.resolve_right hfin_y)
  exact hae0.trans (Lp.coeFn_zero ℝ q μ).symm

private lemma tendsto_K_q_W_zero_of_tendsto_zero'' {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {w : ℕ → W1p volume Ω (max p q)}
    (hval : Tendsto (fun j ↦ W1p.valueL (toW1q hΩ p q (w j))) atTop (𝓝 0))
    (htr : Tendsto (fun j ↦ traceLq hΩ p q hq_top (w j)) atTop (𝓝 0)) :
    Tendsto (fun j ↦ K_q_W hΩ m ρ p q hq_top (w j)) atTop (𝓝 0) := by
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨hm_mem, hρ_mem, _, _, _⟩
  have hcont1 := (contDiff_weightedLpPower_real hq1 hq_top hm_mem).continuous
  have hcont2 := (contDiff_weightedLpPower_real hq1 hq_top hρ_mem).continuous
  have hv0 : W1p.valueL (toW1q hΩ p q 0) = 0 := by rw [map_zero, map_zero]
  have ht0 : traceLq hΩ p q hq_top 0 = 0 := map_zero _
  have hlim1 : Tendsto (fun j ↦ weightedLpPower m q (W1p.valueL (toW1q hΩ p q (w j)))) atTop
      (𝓝 (weightedLpPower m q (W1p.valueL (toW1q hΩ p q 0)))) :=
    (hcont1.tendsto _).comp (hv0.symm ▸ hval)
  have hlim2 : Tendsto (fun j ↦ weightedLpPower ρ q (traceLq hΩ p q hq_top (w j))) atTop
      (𝓝 (weightedLpPower ρ q (traceLq hΩ p q hq_top 0))) :=
    (hcont2.tendsto _).comp (ht0.symm ▸ htr)
  have hlim_all := (hlim1.add hlim2).const_mul q.toReal
  have htgt0 : q.toReal * (weightedLpPower m q (W1p.valueL (toW1q hΩ p q 0)) +
      weightedLpPower ρ q (traceLq hΩ p q hq_top 0)) = 0 :=
    (kqW_eq_weightedLpPower hΩ m ρ p q hq1 hq_top 0).symm.trans (K_q_W_zero hΩ m ρ p q hq_top)
  rw [htgt0] at hlim_all
  exact hlim_all.congr fun j ↦ (kqW_eq_weightedLpPower hΩ m ρ p q hq1 hq_top (w j)).symm

private lemma exists_subseq_K_q_W_tendsto_zero'' {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p < q)
    {v : ℕ → W1p volume Ω (max p q)} (hv_bdd : IsBounded (range v))
    (hv_p_lim : Tendsto (fun k ↦ ‖toW1p hΩ p q (v k)‖) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun j ↦ K_q_W hΩ m ρ p q hq_top (v (ψ j))) atTop (𝓝 0) := by
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have htr_comp : IsCompactOperator (traceLq hΩ p q hq_top) := by
    have htr_eq : (traceLq hΩ p q hq_top : W1p volume Ω (max p q) → _) =
        (euclideanFrontierTraceLp hΩ hq_top).comp (toW1q hΩ p q) :=
      funext fun w ↦ traceLq_def hΩ p q hq_top w
    rw [htr_eq]
    exact (isCompactOperator_euclideanFrontierTraceLp hΩ hq1 hq_top).comp_clm (toW1q hΩ p q)
  obtain ⟨y_val, _, ψ₁, hψ₁_mono, hψ₁_lim⟩ :=
    ((isCompactOperator_valueLq_W hΩ p q).isCompact_closure_image_of_bounded
      hv_bdd).tendsto_subseq fun n ↦
        subset_closure (mem_image_of_mem
          ((W1p.valueL (mu := volume) (Omega := Ω) (p := q)).comp (toW1q hΩ p q))
          (mem_range_self n))
  have hv_ψ₁_bdd : IsBounded (range fun j ↦ v (ψ₁ j)) :=
    hv_bdd.subset (by rintro _ ⟨j, rfl⟩; exact mem_range_self (ψ₁ j))
  obtain ⟨y_tr, _, ψ₂, hψ₂_mono, hψ₂_lim⟩ :=
    (htr_comp.isCompact_closure_image_of_bounded hv_ψ₁_bdd).tendsto_subseq fun j ↦
      subset_closure (mem_image_of_mem (traceLq hΩ p q hq_top) (mem_range_self j))
  have hψ_mono : StrictMono (fun j ↦ ψ₁ (ψ₂ j)) := hψ₁_mono.comp hψ₂_mono
  have hval_lim : Tendsto
      (fun j ↦ W1p.valueL (toW1q hΩ p q (v (ψ₁ (ψ₂ j))))) atTop (𝓝 y_val) :=
    hψ₁_lim.comp (StrictMono.tendsto_atTop hψ₂_mono)
  have htr_lim : Tendsto
      (fun j ↦ traceLq hΩ p q hq_top (v (ψ₁ (ψ₂ j)))) atTop (𝓝 y_tr) := hψ₂_lim
  have hv_ψ_p0 : Tendsto (fun j ↦ ‖toW1p hΩ p q (v (ψ₁ (ψ₂ j)))‖) atTop (𝓝 0) :=
    hv_p_lim.comp (StrictMono.tendsto_atTop hψ_mono)
  have hy_val_zero : y_val = 0 := by
    have hmeas_lt : volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))) univ < ⊤ := by
      rw [Measure.restrict_apply_univ]
      exact hΩ_bdd.measure_lt_top
    have hb_val0 : Tendsto
        (fun j ↦ ‖W1p.value (toW1p hΩ p q (v (ψ₁ (ψ₂ j))))‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ W1p.norm_value_le (toW1p hΩ p q (v (ψ₁ (ψ₂ j))))) hv_ψ_p0
    refine lp_eq_zero_of_tendsto_of_ae_eq'' hp1 hp_top hq_top hpq hmeas_lt hval_lim hb_val0
      fun j ↦ ?_
    have hval_eq : W1p.valueL (toW1q hΩ p q (v (ψ₁ (ψ₂ j)))) =
        W1p.value (toW1q hΩ p q (v (ψ₁ (ψ₂ j)))) := W1p.valueL_apply _
    exact (value_toW1p_ae hΩ p q (v (ψ₁ (ψ₂ j)))).trans
      ((value_toW1q_ae hΩ p q (v (ψ₁ (ψ₂ j)))).symm.trans
        (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ q _ ↦ (f : _ → ℝ)) hval_eq.symm)))
  have hy_tr_zero : y_tr = 0 := by
    have hσ_lt : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) univ < ⊤ := by
      have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
      rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt
      rwa [euclideanSurfaceMeasure_univ]
    have hb_tr0 : Tendsto
        (fun j ↦ ‖euclideanFrontierTraceLp hΩ hp_top (toW1p hΩ p q (v (ψ₁ (ψ₂ j))))‖)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun j ↦ (euclideanFrontierTraceLp hΩ hp_top).le_opNorm _)
        (by simpa only [mul_zero] using
          hv_ψ_p0.const_mul ‖euclideanFrontierTraceLp hΩ hp_top‖)
    refine lp_eq_zero_of_tendsto_of_ae_eq'' hp1 hp_top hq_top hpq hσ_lt htr_lim hb_tr0 fun j ↦ ?_
    have htp_eq : toW1p hΩ p q (v (ψ₁ (ψ₂ j))) =
        w1pToW1pOfLe hΩ_bdd hpq.le (toW1q hΩ p q (v (ψ₁ (ψ₂ j)))) := by
      apply W1p.ext_value; apply Lp.ext
      filter_upwards [value_toW1p_ae hΩ p q (v (ψ₁ (ψ₂ j))),
        value_w1pToW1pOfLe_ae hΩ_bdd hpq.le (toW1q hΩ p q (v (ψ₁ (ψ₂ j)))),
        value_toW1q_ae hΩ p q (v (ψ₁ (ψ₂ j)))] with x h1 h2 h3
      exact h1.trans (h2.trans h3).symm
    have h1 := congrArg (euclideanFrontierTraceLp hΩ hp_top) htp_eq
    exact (Filter.EventuallyEq.of_eq (congrArg (fun f : Lp ℝ p _ ↦
      (f : EuclideanSpace ℝ (Fin N) → ℝ)) h1)).trans
      ((frontierTraceLp_w1pToW1pOfLe_ae hΩ hp_top hq_top hpq.le
        (toW1q hΩ p q (v (ψ₁ (ψ₂ j))))).trans
        (Filter.EventuallyEq.of_eq
          (congrArg (fun f : Lp ℝ q _ ↦ (f : EuclideanSpace ℝ (Fin N) → ℝ))
            (traceLq_def hΩ p q hq_top (v (ψ₁ (ψ₂ j)))).symm)))
  refine ⟨fun j ↦ ψ₁ (ψ₂ j), hψ_mono,
    tendsto_K_q_W_zero_of_tendsto_zero'' hΩ hc2 hq1 hq_top
      (hy_val_zero ▸ hval_lim) (hy_tr_zero ▸ htr_lim)⟩

private lemma exists_norm_le_mul_toW1q'' {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hpq : p < q) :
    ∃ M_inv : ℝ, 0 < M_inv ∧
      ∀ w : W1p volume Ω (max p q), ‖w‖ ≤ M_inv * ‖toW1q hΩ p q w‖ := by
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hmax_le_q : max p q ≤ q := by rw [max_eq_right hpq.le]
  let invW : W1p volume Ω q →L[ℝ] W1p volume Ω (max p q) := w1pToW1pOfLe hΩ_bdd hmax_le_q
  refine ⟨‖invW‖ + 1, by positivity, fun w ↦ ?_⟩
  have hinvW : invW (toW1q hΩ p q w) = w := by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [value_w1pToW1pOfLe_ae hΩ_bdd hmax_le_q (toW1q hΩ p q w),
      value_toW1q_ae hΩ p q w] with x hx1 hx2
    exact hx1.trans hx2
  calc ‖w‖ = ‖invW (toW1q hΩ p q w)‖ := by rw [hinvW]
    _ ≤ ‖invW‖ * ‖toW1q hΩ p q w‖ := invW.le_opNorm _
    _ ≤ (‖invW‖ + 1) * ‖toW1q hΩ p q w‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)

private lemma nehari_rescaled_norm_rpow_le'' {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc₁_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c₁ x)
    (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hq_top : q ≠ ⊤)
    {α_q : ℝ} (hα_q_pos : 0 < α_q)
    (hα_q_le : ∀ w : W1p volume Ω q, α_q * ‖w‖ ^ q.toReal ≤ weightedEnergy Ω c₂ q w)
    (lam : ℝ) {w : W1p volume Ω (max p q)}
    (hw : w ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam) :
    ‖toW1q hΩ p q ((‖w‖)⁻¹ • w)‖ ^ q.toReal ≤
      (max lam 0 / α_q) * K_q_W hΩ m ρ p q hq_top ((‖w‖)⁻¹ • w) := by
  have hcon : weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
      weightedEnergy Ω c₂ q (toW1q hΩ p q w) -
      lam * K_q_W hΩ m ρ p q hq_top w = 0 :=
    (nehariConstraint_def hΩ c₁ c₂ m ρ p q hq_top lam w).symm.trans
      ((mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam w).mp hw).2
  have hE1_nn : 0 ≤ weightedEnergy Ω c₁ p (toW1p hΩ p q w) :=
    weightedEnergy_nonneg hc₁_nn (toW1p hΩ p q w)
  have hK_nn : 0 ≤ K_q_W hΩ m ρ p q hq_top w :=
    K_q_W_nonneg hΩ hc2 p q hq_top w
  have hmul : lam * K_q_W hΩ m ρ p q hq_top w ≤
      max lam 0 * K_q_W hΩ m ρ p q hq_top w :=
    mul_le_mul_of_nonneg_right (le_max_left lam 0) hK_nn
  have hE2_u_le : weightedEnergy Ω c₂ q (toW1q hΩ p q w) ≤
      max lam 0 * K_q_W hΩ m ρ p q hq_top w := by
    linarith only [hcon, hE1_nn, hmul]
  have hr_nn : 0 ≤ (‖w‖)⁻¹ := inv_nonneg.mpr (norm_nonneg w)
  have habs_r : |(‖w‖)⁻¹| = (‖w‖)⁻¹ := abs_of_nonneg hr_nn
  have hscale : weightedEnergy Ω c₂ q (toW1q hΩ p q ((‖w‖)⁻¹ • w)) =
      (‖w‖)⁻¹ ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) := by
    have h1 := weightedEnergy_smul Ω c₂ q (‖w‖)⁻¹ (toW1q hΩ p q w)
    have h2 : |(‖w‖)⁻¹| ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) =
        (‖w‖)⁻¹ ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) :=
      congrArg (fun x : ℝ ↦ x ^ q.toReal * _) habs_r
    exact (congrArg (weightedEnergy Ω c₂ q) ((toW1q hΩ p q).map_smul (‖w‖)⁻¹ w)).trans
      (h1.trans h2)
  have hscaleK : K_q_W hΩ m ρ p q hq_top ((‖w‖)⁻¹ • w) =
      (‖w‖)⁻¹ ^ q.toReal * K_q_W hΩ m ρ p q hq_top w := by
    have h1 := K_q_W_smul hΩ m ρ p q hq_top (‖w‖)⁻¹ w
    have h2 : |(‖w‖)⁻¹| ^ q.toReal * K_q_W hΩ m ρ p q hq_top w =
        (‖w‖)⁻¹ ^ q.toReal * K_q_W hΩ m ρ p q hq_top w :=
      congrArg (fun x : ℝ ↦ x ^ q.toReal * _) habs_r
    exact h1.trans h2
  have hm1 : (‖w‖)⁻¹ ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) ≤
      (‖w‖)⁻¹ ^ q.toReal * (max lam 0 * K_q_W hΩ m ρ p q hq_top w) :=
    mul_le_mul_of_nonneg_left hE2_u_le (Real.rpow_nonneg hr_nn _)
  have hm2 : (‖w‖)⁻¹ ^ q.toReal * (max lam 0 * K_q_W hΩ m ρ p q hq_top w) =
      max lam 0 * ((‖w‖)⁻¹ ^ q.toReal * K_q_W hΩ m ρ p q hq_top w) := by ring
  have hE2_v_le : weightedEnergy Ω c₂ q (toW1q hΩ p q ((‖w‖)⁻¹ • w)) ≤
      max lam 0 * K_q_W hΩ m ρ p q hq_top ((‖w‖)⁻¹ • w) :=
    (hscale.trans_le (hm1.trans_eq hm2)).trans_eq (congrArg (max lam 0 * ·) hscaleK.symm)
  have h1 : α_q * ‖toW1q hΩ p q ((‖w‖)⁻¹ • w)‖ ^ q.toReal ≤
      max lam 0 * K_q_W hΩ m ρ p q hq_top ((‖w‖)⁻¹ • w) :=
    (hα_q_le (toW1q hΩ p q ((‖w‖)⁻¹ • w))).trans hE2_v_le
  exact ((le_div_iff₀' hα_q_pos).mpr h1).trans_eq
    (div_mul_eq_mul_div (max lam 0) α_q _).symm

private lemma rescaled_E1_le_of_nehari_eq {p_r q_r s E1_u E2_u K_u E1_v K_v lam M_q : ℝ}
    (hs_pos : 0 < s) (hlam_pos : 0 < lam) (hE2_nn : 0 ≤ E2_u)
    (hcon : E1_u + E2_u - lam * K_u = 0)
    (hsm_E1 : E1_v = s⁻¹ ^ p_r * E1_u)
    (hsm_K : K_v = s⁻¹ ^ q_r * K_u)
    (hK_v_le : K_v ≤ M_q) :
    E1_v ≤ (lam * M_q) * s ^ (q_r - p_r) := by
  have hE1_u_le : E1_u ≤ lam * K_u := by linarith only [hcon, hE2_nn]
  have hpow_ne : s ^ q_r ≠ 0 := (Real.rpow_pos_of_pos hs_pos _).ne'
  have hK_u_eq : K_u = s ^ q_r * K_v := by
    rw [hsm_K, Real.inv_rpow hs_pos.le, ← mul_assoc, mul_inv_cancel₀ hpow_ne, one_mul]
  have hpow_id : s⁻¹ ^ p_r * s ^ q_r = s ^ (q_r - p_r) := by
    rw [Real.inv_rpow hs_pos.le, inv_mul_eq_div, ← Real.rpow_sub hs_pos]
  calc E1_v ≤ s⁻¹ ^ p_r * (lam * K_u) := by
        rw [hsm_E1]
        exact mul_le_mul_of_nonneg_left hE1_u_le (Real.rpow_nonneg (inv_nonneg.mpr hs_pos.le) _)
    _ = (lam * K_v) * s ^ (q_r - p_r) := by rw [hK_u_eq, ← hpow_id]; ring
    _ ≤ (lam * M_q) * s ^ (q_r - p_r) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_v_le hlam_pos.le)
          (Real.rpow_nonneg hs_pos.le _)

private lemma norm_tendsto_zero_of_energy_tendsto_zero {E : Type*} [SeminormedAddCommGroup E]
    {w : ℕ → E} {F : E → ℝ} {α r_real : ℝ} (hα_pos : 0 < α) (hr_pos : 0 < r_real)
    (hα_le : ∀ z : E, α * ‖z‖ ^ r_real ≤ F z)
    (hF_lim : Tendsto (fun k ↦ F (w k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖w k‖) atTop (𝓝 0) := by
  have hle : ∀ k : ℕ, ‖w k‖ ≤ ((1 / α) * F (w k)) ^ (1 / r_real) := fun k ↦ by
    have h1 : ‖w k‖ ^ r_real ≤ (1 / α) * F (w k) := by
      rw [one_div_mul_eq_div, le_div_iff₀' hα_pos]; exact hα_le (w k)
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (one_div_pos.mpr hr_pos).le
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr_pos.ne', Real.rpow_one] at hr
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hle
    (tendsto_rpow_zero'' (one_div_pos.mpr hr_pos)
      (tendsto_const_mul_zero'' (1 / α) hF_lim))

private lemma tendsto_norm_zero_subseq_of_nehari_E1_zero {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p < q)
    (lam : ℝ) {u : ℕ → W1p volume Ω (max p q)}
    (hu_mem : ∀ n, u n ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam)
    (hu_bdd : IsBounded (range u))
    (hE1_lim0 : Tendsto (fun n ↦ weightedEnergy Ω c₁ p (toW1p hΩ p q (u n))) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun k ↦ ‖u (φ k)‖) atTop (𝓝 0) := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  obtain ⟨α_p, hα_p_pos, hα_p_le⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos
  obtain ⟨α_q, hα_q_pos, hα_q_le⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hq_top hc₂_mem hc₂_nn hc₂_pos
  obtain ⟨M_inv, _, hnorm_le_inv⟩ := exists_norm_le_mul_toW1q'' hΩ hpq
  have hu_p_lim : Tendsto (fun n ↦ ‖toW1p hΩ p q (u n)‖) atTop (𝓝 0) :=
    norm_tendsto_zero_of_energy_tendsto_zero hα_p_pos hp_pos hα_p_le hE1_lim0
  obtain ⟨φ, hφ_mono, hK_u_lim0⟩ :=
    exists_subseq_K_q_W_tendsto_zero'' hΩ hc2 hp1 hp_top hq1 hq_top hpq hu_bdd hu_p_lim
  have hE2_u_lim0 :
      Tendsto (fun k ↦ weightedEnergy Ω c₂ q (toW1q hΩ p q (u (φ k)))) atTop (𝓝 0) := by
    have hle : ∀ k : ℕ, weightedEnergy Ω c₂ q (toW1q hΩ p q (u (φ k))) ≤
        lam * K_q_W hΩ m ρ p q hq_top (u (φ k)) := fun k ↦ by
      have hcon := ((mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam _).mp (hu_mem (φ k))).2
      rw [nehariConstraint_def] at hcon
      have hE1_nn := weightedEnergy_nonneg hc₁_nn (toW1p hΩ p q (u (φ k)))
      linarith only [hcon, hE1_nn]
    exact squeeze_zero (fun _ ↦ weightedEnergy_nonneg hc₂_nn _) hle
      (tendsto_const_mul_zero'' lam hK_u_lim0)
  have hu_q_lim0 : Tendsto (fun k ↦ ‖toW1q hΩ p q (u (φ k))‖) atTop (𝓝 0) :=
    norm_tendsto_zero_of_energy_tendsto_zero hα_q_pos hq_pos hα_q_le hE2_u_lim0
  refine ⟨φ, hφ_mono, squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hnorm_le_inv (u (φ k)))
    (tendsto_const_mul_zero'' M_inv hu_q_lim0)⟩

/-- Lemma 12 (iii) (`Manuscript.tex:589`): when `p < q` and `\lambda > \Lambda_q`, the Nehari
infimum `m_\lambda` is strictly positive. -/
theorem nehariInf_pos {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p < q)
    {lam : ℝ} (hlam : Lambda_q hΩ c₂ m ρ p q hq_top < lam) :
    0 < nehariInf hΩ c₁ c₂ m ρ p q hq_top lam := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hqp_pos : 0 < q.toReal - p.toReal := sub_pos.mpr hpq_real
  obtain ⟨hlam_q_pos, hlam_q_le⟩ :=
    lambda_q_le_Lambda_q hN hΩ hconn hc2 p q hp_top hq1 hq_top hc₂_mem hc₂_nn hc₂_pos
  have hlam_pos : 0 < lam := lt_trans (lt_of_lt_of_le hlam_q_pos hlam_q_le) hlam
  obtain ⟨α_p, hα_p_pos, hα_p_le⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos
  obtain ⟨α_q, hα_q_pos, hα_q_le⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hq_top hc₂_mem hc₂_nn hc₂_pos
  obtain ⟨C₁, _, hK_le⟩ := exists_K_q_le_mul_norm_rpow hΩ hc2 q hq_top
  obtain ⟨M_inv, hM_pos, hnorm_le_inv⟩ := exists_norm_le_mul_toW1q'' hΩ hpq
  obtain ⟨_, hm_nn, u, hu_mem, hu_min⟩ :=
    exists_minimizingSeq_nehariSet hN hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top hpq hlam
  by_contra hm_le0
  push Not at hm_le0
  have hm_eq0 : nehariInf hΩ c₁ c₂ m ρ p q hq_top lam = 0 := le_antisymm hm_le0 hm_nn
  have hu_bdd := bddAbove_norm_of_minimizingSeq_nehariSet hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top
    hpq lam hu_mem hu_min
  have hE1_lim0 : Tendsto (fun n ↦ weightedEnergy Ω c₁ p (toW1p hΩ p q (u n))) atTop (𝓝 0) := by
    have heq : (fun n ↦ weightedEnergy Ω c₁ p (toW1p hΩ p q (u n))) =
        fun n ↦ (1 / ((q.toReal - p.toReal) / (p.toReal * q.toReal))) *
          rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam (u n) := by
      ext n
      rw [rayleighFunctional_eq_of_mem_nehariSet hΩ c₁ c₂ m ρ hp1 hp_top hq1 hq_top (hu_mem n)]
      field_simp [hqp_pos.ne', hp_pos.ne', hq_pos.ne']
    rw [heq]
    simpa [hm_eq0] using hu_min.const_mul (1 / ((q.toReal - p.toReal) / (p.toReal * q.toReal)))
  obtain ⟨φ, _, hu_norm_lim0⟩ := tendsto_norm_zero_subseq_of_nehari_E1_zero hΩ hconn hc1 hc2
    hp1 hp_top hq1 hq_top hpq lam hu_mem hu_bdd hE1_lim0
  have hu_ne0 : ∀ k : ℕ, u (φ k) ≠ 0 :=
    fun k ↦ ((mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam _).mp (hu_mem (φ k))).1
  obtain ⟨v, hv_def⟩ : ∃ v : ℕ → W1p volume Ω (max p q),
      ∀ k, v k = (‖u (φ k)‖)⁻¹ • u (φ k) := ⟨fun k ↦ (‖u (φ k)‖)⁻¹ • u (φ k), fun _ ↦ rfl⟩
  have hv_norm : ∀ k : ℕ, ‖v k‖ = 1 := fun k ↦ by
    rw [hv_def k, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hu_ne0 k))]
  have hv_bdd : IsBounded (range v) :=
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨k, rfl⟩; exact (hv_norm k).le⟩
  obtain ⟨M_q, _, hK_v_le⟩ :
      ∃ M_q : ℝ, 0 < M_q ∧ ∀ k : ℕ, K_q_W hΩ m ρ p q hq_top (v k) ≤ M_q := by
    refine ⟨C₁ * (‖toW1q hΩ p q‖ + 1) ^ q.toReal, by positivity, fun k ↦ ?_⟩
    have hq_norm : ‖toW1q hΩ p q (v k)‖ ≤ ‖toW1q hΩ p q‖ + 1 := by
      have h1 : ‖toW1q hΩ p q (v k)‖ ≤ ‖toW1q hΩ p q‖ * 1 := by
        simpa only [hv_norm k] using (toW1q hΩ p q).le_opNorm (v k)
      linarith
    calc K_q_W hΩ m ρ p q hq_top (v k)
        = K_q hΩ m ρ q hq_top (toW1q hΩ p q (v k)) := K_q_W_def _ _ _ _ _ _ _
      _ ≤ C₁ * ‖toW1q hΩ p q (v k)‖ ^ q.toReal := hK_le _
      _ ≤ C₁ * (‖toW1q hΩ p q‖ + 1) ^ q.toReal :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (norm_nonneg _) hq_norm hq_pos.le) (by positivity)
  have hE1_v_lim0 :
      Tendsto (fun k ↦ weightedEnergy Ω c₁ p (toW1p hΩ p q (v k))) atTop (𝓝 0) := by
    have hle : ∀ k : ℕ, weightedEnergy Ω c₁ p (toW1p hΩ p q (v k)) ≤
        (lam * M_q) * ‖u (φ k)‖ ^ (q.toReal - p.toReal) := fun k ↦ by
      have hs_pos : 0 < ‖u (φ k)‖ := norm_pos_iff.mpr (hu_ne0 k)
      have hr_nn : 0 ≤ (‖u (φ k)‖)⁻¹ := inv_nonneg.mpr hs_pos.le
      have hcon : weightedEnergy Ω c₁ p (toW1p hΩ p q (u (φ k))) +
          weightedEnergy Ω c₂ q (toW1q hΩ p q (u (φ k))) -
          lam * K_q_W hΩ m ρ p q hq_top (u (φ k)) = 0 :=
        (nehariConstraint_def hΩ c₁ c₂ m ρ p q hq_top lam (u (φ k))).symm.trans
          ((mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam _).mp (hu_mem (φ k))).2
      have htp_sm : toW1p hΩ p q (v k) = (‖u (φ k)‖)⁻¹ • toW1p hΩ p q (u (φ k)) :=
        (congrArg (toW1p hΩ p q) (hv_def k)).trans
          ((toW1p hΩ p q).map_smul (‖u (φ k)‖)⁻¹ (u (φ k)))
      have hsm_E1 : weightedEnergy Ω c₁ p (toW1p hΩ p q (v k)) =
          (‖u (φ k)‖)⁻¹ ^ p.toReal * weightedEnergy Ω c₁ p (toW1p hΩ p q (u (φ k))) := by
        have h1 := weightedEnergy_smul Ω c₁ p (‖u (φ k)‖)⁻¹ (toW1p hΩ p q (u (φ k)))
        have h2 : |(‖u (φ k)‖)⁻¹| ^ p.toReal * weightedEnergy Ω c₁ p (toW1p hΩ p q (u (φ k))) =
            (‖u (φ k)‖)⁻¹ ^ p.toReal * weightedEnergy Ω c₁ p (toW1p hΩ p q (u (φ k))) :=
          congrArg (fun x : ℝ ↦ x ^ p.toReal * _) (abs_of_nonneg hr_nn)
        exact (congrArg (weightedEnergy Ω c₁ p) htp_sm).trans (h1.trans h2)
      have hsm_K : K_q_W hΩ m ρ p q hq_top (v k) =
          (‖u (φ k)‖)⁻¹ ^ q.toReal * K_q_W hΩ m ρ p q hq_top (u (φ k)) := by
        have h1 := K_q_W_smul hΩ m ρ p q hq_top (‖u (φ k)‖)⁻¹ (u (φ k))
        have h2 : |(‖u (φ k)‖)⁻¹| ^ q.toReal * K_q_W hΩ m ρ p q hq_top (u (φ k)) =
            (‖u (φ k)‖)⁻¹ ^ q.toReal * K_q_W hΩ m ρ p q hq_top (u (φ k)) :=
          congrArg (fun x : ℝ ↦ x ^ q.toReal * _) (abs_of_nonneg hr_nn)
        exact (congrArg (K_q_W hΩ m ρ p q hq_top) (hv_def k)).trans (h1.trans h2)
      exact rescaled_E1_le_of_nehari_eq hs_pos hlam_pos
        (weightedEnergy_nonneg hc₂_nn _) hcon hsm_E1 hsm_K (hK_v_le k)
    exact squeeze_zero (fun _ ↦ weightedEnergy_nonneg hc₁_nn _) hle
      (tendsto_const_mul_zero'' (lam * M_q) (tendsto_rpow_zero'' hqp_pos hu_norm_lim0))
  have hv_p_lim0 : Tendsto (fun k ↦ ‖toW1p hΩ p q (v k)‖) atTop (𝓝 0) :=
    norm_tendsto_zero_of_energy_tendsto_zero hα_p_pos hp_pos hα_p_le hE1_v_lim0
  obtain ⟨ψ, _, hK_v_lim0⟩ :=
    exists_subseq_K_q_W_tendsto_zero'' hΩ hc2 hp1 hp_top hq1 hq_top hpq hv_bdd hv_p_lim0
  have hq_norm_lim : Tendsto (fun j ↦ ‖toW1q hΩ p q (v (ψ j))‖ ^ q.toReal) atTop (𝓝 0) := by
    have hle : ∀ j : ℕ, ‖toW1q hΩ p q (v (ψ j))‖ ^ q.toReal ≤
        (max lam 0 / α_q) * K_q_W hΩ m ρ p q hq_top (v (ψ j)) := fun j ↦ by
      rw [hv_def (ψ j)]
      exact nehari_rescaled_norm_rpow_le'' hΩ hc₁_nn hc2 hq_top hα_q_pos hα_q_le lam
        (hu_mem (φ (ψ j)))
    exact squeeze_zero (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hle
      (tendsto_const_mul_zero'' (max lam 0 / α_q) hK_v_lim0)
  have h1_le : ∀ j : ℕ, (1 / M_inv) ^ q.toReal ≤ ‖toW1q hΩ p q (v (ψ j))‖ ^ q.toReal := fun j ↦ by
    have h2 : 1 ≤ M_inv * ‖toW1q hΩ p q (v (ψ j))‖ :=
      (hv_norm (ψ j)).symm.trans_le (hnorm_le_inv (v (ψ j)))
    have hle_q : 1 / M_inv ≤ ‖toW1q hΩ p q (v (ψ j))‖ := (div_le_iff₀' hM_pos).mpr h2
    exact Real.rpow_le_rpow (one_div_pos.mpr hM_pos).le hle_q hq_pos.le
  have hlim_ge : (1 / M_inv) ^ q.toReal ≤ 0 := ge_of_tendsto' hq_norm_lim h1_le
  have hpos_rpow : 0 < (1 / M_inv) ^ q.toReal :=
    Real.rpow_pos_of_pos (one_div_pos.mpr hM_pos) q.toReal
  linarith only [hlim_ge, hpos_rpow]

private lemma exists_tau_scaling_lt {p_r q_r lam E₁ E₂ K m_lam : ℝ}
    (hp_pos : 0 < p_r) (hpq : p_r < q_r)
    (hE1_pos : 0 < E₁) (hlt : E₁ + E₂ < lam * K)
    (hE1_le : E₁ ≤ (1 / ((q_r - p_r) / (p_r * q_r))) * m_lam) :
    ∃ τ : ℝ, 0 < τ ∧
      τ ^ p_r * E₁ + τ ^ q_r * E₂ - lam * (τ ^ q_r * K) = 0 ∧
      ((q_r - p_r) / (p_r * q_r)) * (τ ^ p_r * E₁) < m_lam := by
  have hqp_pos : 0 < q_r - p_r := sub_pos.mpr hpq
  have hq_pos : 0 < q_r := lt_trans hp_pos hpq
  have hc_qp_pos : 0 < (q_r - p_r) / (p_r * q_r) := div_pos hqp_pos (mul_pos hp_pos hq_pos)
  have hdiff_pos : 0 < lam * K - E₂ := by linarith only [hE1_pos, hlt]
  have hnum_lt_den : E₁ < lam * K - E₂ := by linarith only [hlt]
  let τ : ℝ := (E₁ / (lam * K - E₂)) ^ (1 / (q_r - p_r))
  have hτ_pos : 0 < τ := Real.rpow_pos_of_pos (div_pos hE1_pos hdiff_pos) _
  have hτ_lt1 : τ < 1 := by
    have hdiv_lt1 : E₁ / (lam * K - E₂) < 1 := (div_lt_one hdiff_pos).mpr hnum_lt_den
    exact Real.rpow_lt_one (div_nonneg hE1_pos.le hdiff_pos.le) hdiv_lt1 (one_div_pos.mpr hqp_pos)
  refine ⟨τ, hτ_pos, ?_, ?_⟩
  · have hτ_pow : τ ^ (q_r - p_r) = E₁ / (lam * K - E₂) := by
      dsimp only [τ]
      rw [← Real.rpow_mul (div_nonneg hE1_pos.le hdiff_pos.le),
        one_div_mul_cancel hqp_pos.ne', Real.rpow_one]
    have hτ_q : τ ^ q_r = τ ^ p_r * τ ^ (q_r - p_r) := by
      rw [← Real.rpow_add hτ_pos]; congr 1; ring
    rw [hτ_q, hτ_pow]; field_simp [hdiff_pos.ne']; ring
  · have hτ_p_lt1 : τ ^ p_r < 1 := Real.rpow_lt_one hτ_pos.le hτ_lt1 hp_pos
    have h1 : τ ^ p_r * E₁ < 1 * ((1 / ((q_r - p_r) / (p_r * q_r))) * m_lam) :=
      calc τ ^ p_r * E₁ < 1 * E₁ := mul_lt_mul_of_pos_right hτ_p_lt1 hE1_pos
        _ ≤ 1 * ((1 / ((q_r - p_r) / (p_r * q_r))) * m_lam) := by linarith only [hE1_le]
    calc ((q_r - p_r) / (p_r * q_r)) * (τ ^ p_r * E₁)
        < ((q_r - p_r) / (p_r * q_r)) *
            (1 * ((1 / ((q_r - p_r) / (p_r * q_r))) * m_lam)) :=
          mul_lt_mul_of_pos_left h1 hc_qp_pos
      _ = m_lam := by field_simp [hc_qp_pos.ne']

private lemma mem_nehariSet_smul_and_rayleigh_lt {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {lam m_lam τ : ℝ} {w : W1p volume Ω (max p q)}
    (hτ_pos : 0 < τ) (hw_ne : w ≠ 0)
    (hτ_con : τ ^ p.toReal * weightedEnergy Ω c₁ p (toW1p hΩ p q w) +
      τ ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) -
      lam * (τ ^ q.toReal * K_q_W hΩ m ρ p q hq_top w) = 0)
    (hτ_lt_m : ((q.toReal - p.toReal) / (p.toReal * q.toReal)) *
      (τ ^ p.toReal * weightedEnergy Ω c₁ p (toW1p hΩ p q w)) < m_lam) :
    τ • w ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam ∧
      rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam (τ • w) < m_lam := by
  have hsm_E1 : weightedEnergy Ω c₁ p (toW1p hΩ p q (τ • w)) =
      τ ^ p.toReal * weightedEnergy Ω c₁ p (toW1p hΩ p q w) := by
    have h1 := weightedEnergy_smul Ω c₁ p τ (toW1p hΩ p q w)
    have h2 : |τ| ^ p.toReal * weightedEnergy Ω c₁ p (toW1p hΩ p q w) =
        τ ^ p.toReal * weightedEnergy Ω c₁ p (toW1p hΩ p q w) :=
      congrArg (fun x : ℝ ↦ x ^ p.toReal * _) (abs_of_pos hτ_pos)
    exact (congrArg (weightedEnergy Ω c₁ p) ((toW1p hΩ p q).map_smul τ w)).trans (h1.trans h2)
  have hsm_E2 : weightedEnergy Ω c₂ q (toW1q hΩ p q (τ • w)) =
      τ ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) := by
    have h1 := weightedEnergy_smul Ω c₂ q τ (toW1q hΩ p q w)
    have h2 : |τ| ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) =
        τ ^ q.toReal * weightedEnergy Ω c₂ q (toW1q hΩ p q w) :=
      congrArg (fun x : ℝ ↦ x ^ q.toReal * _) (abs_of_pos hτ_pos)
    exact (congrArg (weightedEnergy Ω c₂ q) ((toW1q hΩ p q).map_smul τ w)).trans (h1.trans h2)
  have hsm_K : K_q_W hΩ m ρ p q hq_top (τ • w) =
      τ ^ q.toReal * K_q_W hΩ m ρ p q hq_top w := by
    have h1 := K_q_W_smul hΩ m ρ p q hq_top τ w
    have h2 : |τ| ^ q.toReal * K_q_W hΩ m ρ p q hq_top w =
        τ ^ q.toReal * K_q_W hΩ m ρ p q hq_top w :=
      congrArg (fun x : ℝ ↦ x ^ q.toReal * _) (abs_of_pos hτ_pos)
    exact h1.trans h2
  have hmem : τ • w ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam :=
    (mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam (τ • w)).mpr
      ⟨smul_ne_zero hτ_pos.ne' hw_ne,
        (nehariConstraint_def hΩ c₁ c₂ m ρ p q hq_top lam (τ • w)).trans
          (by rw [hsm_E1, hsm_E2, hsm_K]; exact hτ_con)⟩
  refine ⟨hmem, ?_⟩
  rw [rayleighFunctional_eq_of_mem_nehariSet hΩ c₁ c₂ m ρ hp1 hp_top hq1 hq_top hmem, hsm_E1]
  exact hτ_lt_m

/-- Lemma 12 (iv) (`Manuscript.tex:590`): when `p < q` and `\lambda > \Lambda_q`, `J_\lambda`
attains its infimum `m_\lambda` on the Nehari manifold `\mathcal{N}_\lambda`. -/
theorem exists_isMinOn_nehariSet {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p < q)
    {lam : ℝ} (hlam : Lambda_q hΩ c₂ m ρ p q hq_top < lam) :
    ∃ u_star ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam,
      IsMinOn (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam)
        (NehariSet hΩ c₁ c₂ m ρ p q hq_top lam) u_star ∧
      rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam u_star =
        nehariInf hΩ c₁ c₂ m ρ p q hq_top lam := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  have hqp_pos : 0 < q.toReal - p.toReal := sub_pos.mpr hpq_real
  have hm_pos := nehariInf_pos hN hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top hpq hlam
  obtain ⟨c_qp, hc_qp_def⟩ :
      ∃ c_qp : ℝ, c_qp = (q.toReal - p.toReal) / (p.toReal * q.toReal) := ⟨_, rfl⟩
  have hc_qp_pos : 0 < c_qp := hc_qp_def ▸ div_pos hqp_pos (mul_pos hp_pos hq_pos)
  obtain ⟨hbdd_below, _, u, hu_mem, hu_min⟩ :=
    exists_minimizingSeq_nehariSet hN hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top hpq hlam
  have hu_bdd := bddAbove_norm_of_minimizingSeq_nehariSet hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top
    hpq lam hu_mem hu_min
  have hmax1 : 1 < max p q := lt_max_of_lt_right hq1
  have hmax_top : max p q ≠ ⊤ := max_ne_top hp_top hq_top
  obtain ⟨u_star, φ, hφ_mono, hφ_weak⟩ :
      ∃ x : W1p volume Ω (max p q), ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (W1p volume Ω (max p q)) (u (φ k))) atTop
          (𝓝 (toWeakSpace ℝ (W1p volume Ω (max p q)) x)) :=
    TauCeti.Wkp.exists_subseq_tendsto_toWeakSpace hmax1 hmax_top 1 hu_bdd
  have hK_lim : Tendsto (fun k ↦ K_q_W hΩ m ρ p q hq_top (u (φ k))) atTop
      (𝓝 (K_q_W hΩ m ρ p q hq_top u_star)) :=
    tendsto_K_q_W_of_tendsto_toWeakSpace hΩ hc2 hq1 hq_top hφ_weak
  have hE1_lim : Tendsto (fun k ↦ weightedEnergy Ω c₁ p (toW1p hΩ p q (u (φ k)))) atTop
      (𝓝 ((1 / c_qp) * nehariInf hΩ c₁ c₂ m ρ p q hq_top lam)) := by
    have heq : (fun k ↦ weightedEnergy Ω c₁ p (toW1p hΩ p q (u (φ k)))) =
        fun k ↦ (1 / c_qp) * rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam (u (φ k)) := by
      ext k
      rw [rayleighFunctional_eq_of_mem_nehariSet hΩ c₁ c₂ m ρ hp1 hp_top hq1 hq_top
        (hu_mem (φ k)), ← hc_qp_def]
      field_simp [hc_qp_pos.ne']
    rw [heq]
    exact (hu_min.comp (StrictMono.tendsto_atTop hφ_mono)).const_mul (1 / c_qp)
  have hu_star_ne : u_star ≠ 0 := by
    intro h0
    have hK0 : Tendsto (fun k ↦ lam * K_q_W hΩ m ρ p q hq_top (u (φ k))) atTop (𝓝 0) := by
      simpa [h0, K_q_W_zero] using hK_lim.const_mul lam
    have hE2_lim : Tendsto (fun k ↦ weightedEnergy Ω c₂ q (toW1q hΩ p q (u (φ k)))) atTop
        (𝓝 (0 - (1 / c_qp) * nehariInf hΩ c₁ c₂ m ρ p q hq_top lam)) := by
      have heq : (fun k ↦ weightedEnergy Ω c₂ q (toW1q hΩ p q (u (φ k)))) =
          fun k ↦ lam * K_q_W hΩ m ρ p q hq_top (u (φ k)) -
            weightedEnergy Ω c₁ p (toW1p hΩ p q (u (φ k))) := by
        ext k
        have hcon := ((mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam _).mp (hu_mem (φ k))).2
        rw [nehariConstraint_def] at hcon
        linarith
      rw [heq]
      exact hK0.sub hE1_lim
    have hlim_nn : 0 ≤ 0 - (1 / c_qp) * nehariInf hΩ c₁ c₂ m ρ p q hq_top lam :=
      ge_of_tendsto' hE2_lim fun k ↦ weightedEnergy_nonneg hc₂_nn _
    have hpos_prod : 0 < (1 / c_qp) * nehariInf hΩ c₁ c₂ m ρ p q hq_top lam :=
      mul_pos (one_div_pos.mpr hc_qp_pos) hm_pos
    linarith
  have hE1_wlsc : weightedEnergy Ω c₁ p (toW1p hΩ p q u_star) ≤
      (1 / c_qp) * nehariInf hΩ c₁ c₂ m ρ p q hq_top lam := by
    have hconv1 : ConvexOn ℝ univ
        (fun w : W1p volume Ω (max p q) ↦ weightedEnergy Ω c₁ p (toW1p hΩ p q w)) :=
      (convexOn_weightedEnergy'' Ω hc₁_mem hc₁_nn p hp_top).comp_linearMap
        (toW1p hΩ p q).toLinearMap
    have hcont1 : Continuous
        (fun w : W1p volume Ω (max p q) ↦ weightedEnergy Ω c₁ p (toW1p hΩ p q w)) :=
      (contDiff_weightedEnergy_w1p'' Ω hc₁_mem hp1 hp_top).continuous.comp (toW1p hΩ p q).continuous
    have h1 := hconv1.le_liminf_of_tendsto_toWeakSpace isClosed_univ
      (hcont1.lowerSemicontinuous.lowerSemicontinuousOn univ) (mem_univ u_star)
      (fun k ↦ mem_univ (u (φ k))) hφ_weak hE1_lim.isCoboundedUnder_ge
    rwa [hE1_lim.liminf_eq] at h1
  have hsum_wlsc : weightedEnergy Ω c₁ p (toW1p hΩ p q u_star) +
      weightedEnergy Ω c₂ q (toW1q hΩ p q u_star) ≤
      lam * K_q_W hΩ m ρ p q hq_top u_star := by
    have hconv2 : ConvexOn ℝ univ
        (fun w : W1p volume Ω (max p q) ↦ weightedEnergy Ω c₂ q (toW1q hΩ p q w)) :=
      (convexOn_weightedEnergy'' Ω hc₂_mem hc₂_nn q hq_top).comp_linearMap
        (toW1q hΩ p q).toLinearMap
    have hcont2 : Continuous
        (fun w : W1p volume Ω (max p q) ↦ weightedEnergy Ω c₂ q (toW1q hΩ p q w)) :=
      (contDiff_weightedEnergy_w1p'' Ω hc₂_mem hq1 hq_top).continuous.comp (toW1q hΩ p q).continuous
    have hE2_seq_lim : Tendsto (fun k ↦ weightedEnergy Ω c₂ q (toW1q hΩ p q (u (φ k)))) atTop
        (𝓝 (lam * K_q_W hΩ m ρ p q hq_top u_star -
          (1 / c_qp) * nehariInf hΩ c₁ c₂ m ρ p q hq_top lam)) := by
      have heq : (fun k ↦ weightedEnergy Ω c₂ q (toW1q hΩ p q (u (φ k)))) =
          fun k ↦ lam * K_q_W hΩ m ρ p q hq_top (u (φ k)) -
            weightedEnergy Ω c₁ p (toW1p hΩ p q (u (φ k))) := by
        ext k
        have hcon := ((mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam _).mp (hu_mem (φ k))).2
        rw [nehariConstraint_def] at hcon
        linarith
      rw [heq]
      exact (hK_lim.const_mul lam).sub hE1_lim
    have h2 := hconv2.le_liminf_of_tendsto_toWeakSpace isClosed_univ
      (hcont2.lowerSemicontinuous.lowerSemicontinuousOn univ) (mem_univ u_star)
      (fun k ↦ mem_univ (u (φ k))) hφ_weak hE2_seq_lim.isCoboundedUnder_ge
    rw [hE2_seq_lim.liminf_eq] at h2
    linarith only [hE1_wlsc, h2]
  have hu_star_con : nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam u_star = 0 := by
    rw [nehariConstraint_def]
    by_contra hne0
    have hlt : weightedEnergy Ω c₁ p (toW1p hΩ p q u_star) +
        weightedEnergy Ω c₂ q (toW1q hΩ p q u_star) <
        lam * K_q_W hΩ m ρ p q hq_top u_star :=
      lt_of_le_of_ne hsum_wlsc (sub_ne_zero.mp hne0)
    have hu_star_p : toW1p hΩ p q u_star ≠ 0 :=
      fun h0 ↦ hu_star_ne (injective_toW1p hΩ p q (h0.trans (map_zero _).symm))
    have hE1_pos := weightedEnergy_pos_of_ne_zero hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos hu_star_p
    obtain ⟨τ, hτ_pos, hτ_con, hτ_lt_m⟩ := exists_tau_scaling_lt hp_pos hpq_real hE1_pos hlt
      (hc_qp_def ▸ hE1_wlsc)
    obtain ⟨hτ_mem, hJ_τ_lt⟩ := mem_nehariSet_smul_and_rayleigh_lt hΩ c₁ c₂ m ρ hp1 hp_top hq1
      hq_top hτ_pos hu_star_ne hτ_con hτ_lt_m
    have hm_le_τ : nehariInf hΩ c₁ c₂ m ρ p q hq_top lam ≤
        rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam (τ • u_star) := by
      rw [nehariInf_def]
      exact csInf_le hbdd_below (mem_image_of_mem _ hτ_mem)
    linarith only [hm_le_τ, hJ_τ_lt]
  have hu_star_mem : u_star ∈ NehariSet hΩ c₁ c₂ m ρ p q hq_top lam :=
    (mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam u_star).mpr ⟨hu_star_ne, hu_star_con⟩
  have hJ_u_star : rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam u_star =
      nehariInf hΩ c₁ c₂ m ρ p q hq_top lam := by
    apply le_antisymm
    · rw [rayleighFunctional_eq_of_mem_nehariSet hΩ c₁ c₂ m ρ hp1 hp_top hq1 hq_top hu_star_mem,
        ← hc_qp_def]
      calc c_qp * weightedEnergy Ω c₁ p (toW1p hΩ p q u_star)
          ≤ c_qp * ((1 / c_qp) * nehariInf hΩ c₁ c₂ m ρ p q hq_top lam) :=
            mul_le_mul_of_nonneg_left hE1_wlsc hc_qp_pos.le
        _ = nehariInf hΩ c₁ c₂ m ρ p q hq_top lam := by field_simp [hc_qp_pos.ne']
    · rw [nehariInf_def]
      exact csInf_le hbdd_below (mem_image_of_mem _ hu_star_mem)
  refine ⟨u_star, hu_star_mem, fun w hw ↦ ?_, hJ_u_star⟩
  rw [hJ_u_star, nehariInf_def]
  exact csInf_le hbdd_below (mem_image_of_mem _ hw)

end SupercriticalNehariAttainment

/-! ### 2. Lagrange Multipliers (Lemma 13, `Manuscript.tex:720`) and Main Spectral Theorem
(Theorem 1, `Manuscript.tex:183`) -/

section SupercriticalAndCompleteSpectrum

private lemma fderiv_eq_zero_of_isMinOn_constraint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {J g : E → ℝ} {u_star : E} {J' g' : E →L[ℝ] ℝ}
    (hu_ne : u_star ≠ 0) (hg_u : g u_star = 0)
    (hmin : IsMinOn J {v | v ≠ 0 ∧ g v = 0} u_star)
    (hg_strict : HasStrictFDerivAt g g' u_star)
    (hJ_strict : HasStrictFDerivAt J J' u_star)
    (hJ'_self : J' u_star = 0) (hg'_self : g' u_star ≠ 0) :
    J' = 0 := by
  have hlocal : IsLocalExtrOn J {v | g v = g u_star} u_star := by
    refine Or.inl ?_
    change ∀ᶠ v in 𝓝[{v | g v = g u_star}] u_star, J u_star ≤ J v
    rw [eventually_nhdsWithin_iff]
    filter_upwards [isOpen_ne.mem_nhds hu_ne] with v hv0 hgv
    exact hmin ⟨hv0, hgv.trans hg_u⟩
  obtain ⟨a, b, hab_ne, hmult⟩ :=
    hlocal.exists_multipliers_of_hasStrictFDerivAt_1d hg_strict hJ_strict
  have heval_self := congrArg (fun L : E →L[ℝ] ℝ ↦ L u_star) hmult
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul] at heval_self
  rw [hJ'_self, mul_zero, add_zero] at heval_self
  have ha0 : a = 0 := (mul_eq_zero.mp heval_self).resolve_right hg'_self
  have hb_ne0 : b ≠ 0 := fun hb0 ↦ hab_ne (Prod.ext ha0 hb0)
  rw [ha0, zero_smul, zero_add] at hmult
  ext v
  have hv := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hmult
  simp only [smul_apply, zero_apply, smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left hb_ne0

/-- Lemma 13 (`Manuscript.tex:720`, repaired over unconstrained `\Lambda_q`): when `N \ge 2`,
`(C1)` and `(C2)` hold, `p < q`, and `\lambda > \Lambda_q`, `\lambda` is an eigenvalue of
problem `(2)`. -/
theorem isEigenvalue_of_gt_of_gt_Lambda_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p < q)
    {lam : ℝ} (hlam : Lambda_q hΩ c₂ m ρ p q hq_top < lam) :
    IsEigenvalue hΩ c₁ c₂ m ρ p q hq_top lam := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, _, hc₁_nn, _, hc₁_pos, _⟩
  have hpq_real : p.toReal < q.toReal := ENNReal.toReal_strict_mono hq_top hpq
  obtain ⟨u_star, hu_mem, hmin, _⟩ :=
    exists_isMinOn_nehariSet hN hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top hpq hlam
  rcases (mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam u_star).mp hu_mem with ⟨hu_ne, hu_con⟩
  have hmin' : IsMinOn (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam)
      {v | v ≠ 0 ∧ nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam v = 0} u_star :=
    fun v hv ↦ hmin ((mem_nehariSet_iff hΩ c₁ c₂ m ρ p q hq_top lam v).mpr hv)
  have hg_strict : HasStrictFDerivAt (nehariConstraint hΩ c₁ c₂ m ρ p q hq_top lam)
      (nehariConstraintFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u_star) u_star :=
    ((contDiff_nehariConstraint hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam).contDiffAt
      (x := u_star)).hasStrictFDerivAt
      (hasFDerivAt_nehariConstraint hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u_star) one_ne_zero
  have hJ_strict : HasStrictFDerivAt (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam)
      (rayleighFunctionalFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u_star) u_star :=
    ((contDiff_rayleighFunctional hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam).contDiffAt
      (x := u_star)).hasStrictFDerivAt
      (hasFDerivAt_rayleighFunctional hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u_star) one_ne_zero
  have hJ'_self :
      rayleighFunctionalFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u_star u_star = 0 := by
    rw [rayleighFunctionalFDeriv_apply, weakFormB_self hΩ c₁ c₂ hp1 hp_top hq1 hq_top u_star]
    have hq_gt : 1 < q.toReal := by simpa using ENNReal.toReal_strict_mono hq_top hq1
    have hK_eq : (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        m x * (|W1p.value u_star x| ^ (q.toReal - 2) * W1p.value u_star x) *
          W1p.value u_star x) +
        ∫ x, ρ x * (|traceLq hΩ p q hq_top u_star x| ^ (q.toReal - 2) *
          traceLq hΩ p q hq_top u_star x) * traceLq hΩ p q hq_top u_star x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) =
        K_q_W hΩ m ρ p q hq_top u_star := by
      rw [K_q_W_eq]
      congr 1
      · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [mul_assoc, mul_assoc, ← sq (W1p.value u_star x), ← sq_abs]
        by_cases hx0 : W1p.value u_star x = 0
        · simp [hx0, (zero_lt_one.trans hq_gt).ne']
        · rw [← Real.rpow_natCast |W1p.value u_star x| 2, ← Real.rpow_add (abs_pos.mpr hx0)]
          congr 2; ring
      · refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only; rw [mul_assoc, mul_assoc, ← sq (traceLq hΩ p q hq_top u_star x), ← sq_abs]
        by_cases hx0 : traceLq hΩ p q hq_top u_star x = 0
        · simp [hx0, (zero_lt_one.trans hq_gt).ne']
        · rw [← Real.rpow_natCast |traceLq hΩ p q hq_top u_star x| 2,
            ← Real.rpow_add (abs_pos.mpr hx0)]
          congr 2; ring
    rw [hK_eq]
    have hcon := hu_con
    rw [nehariConstraint_def] at hcon
    exact hcon
  have hg'_self_ne :
      nehariConstraintFDeriv hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u_star u_star ≠ 0 := by
    rw [nehariConstraintFDeriv_self_of_mem_nehariSet hΩ hc1 hc2 hp1 hp_top hq1 hq_top hu_mem]
    have hu_p : toW1p hΩ p q u_star ≠ 0 :=
      fun h0 ↦ hu_ne (injective_toW1p hΩ p q (h0.trans (map_zero _).symm))
    have hE1 := weightedEnergy_pos_of_ne_zero hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos hu_p
    exact mul_ne_zero (sub_ne_zero.mpr hpq_real.ne) hE1.ne'
  have hJ'_eq0 := fderiv_eq_zero_of_isMinOn_constraint hu_ne hu_con hmin' hg_strict hJ_strict
    hJ'_self hg'_self_ne
  refine (isEigenvalue_iff_exists_ne_zero_fderiv_eq_zero hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam).mpr
    ⟨u_star, hu_ne, ?_⟩
  rw [(hasFDerivAt_rayleighFunctional hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam u_star).fderiv]
  exact hJ'_eq0

/-- Theorem 1 (`Manuscript.tex:183`, repaired over unconstrained `\Lambda_q`): when `N \ge 2`,
`(C1)` and `(C2)` hold, and `p \neq q`, the spectrum of problem `(2)` is `(\Lambda_q, \infty)`. -/
theorem isEigenvalue_iff_gt_Lambda_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p ≠ q)
    (lam : ℝ) :
    IsEigenvalue hΩ c₁ c₂ m ρ p q hq_top lam ↔
      Lambda_q hΩ c₂ m ρ p q hq_top < lam := by
  refine ⟨fun heig ↦ ?_, fun hlam ↦ ?_⟩
  · by_contra hle
    push Not at hle
    exact not_isEigenvalue_of_le_Lambda_q hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top hle heig
  · rcases lt_or_gt_of_ne hpq with hp_lt_q | hq_lt_p
    · exact isEigenvalue_of_gt_of_gt_Lambda_q hN hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top
        hp_lt_q hlam
    · exact isEigenvalue_of_lt_of_gt_Lambda_q hN hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top
        hq_lt_p hlam

/-- Corollary 1 (i) (`Manuscript.tex:189`, repaired over unconstrained
`\Gamma_q = \Lambda_q(0,1)`): when `m \equiv 0` and `\rho \equiv 1`, the spectrum of the
Steklov-like `(p,q)`-Laplacian eigenvalue problem is `(\Gamma_q, \infty)`. -/
theorem isEigenvalue_steklov_iff_gt_Gamma_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p ≠ q)
    (lam : ℝ) :
    IsEigenvalue hΩ c₁ c₂ 0 1 p q hq_top lam ↔
      Lambda_q hΩ c₂ 0 1 p q hq_top < lam := by
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty := by
    rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨_, _, _, _, hc₁_pos, _⟩
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    simp [h_empty] at hc₁_pos
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have hsurf_eq : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) univ =
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
      euclideanSurfaceMeasure_univ]
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨hsurf_eq ▸ euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  have hc2_steklov : CondC2 Ω 0 1 := by
    rw [condC2_iff]
    refine ⟨memLp_const 0, memLp_const 1, Eventually.of_forall fun _ ↦ le_rfl,
      Eventually.of_forall fun _ ↦ zero_le_one, ?_⟩
    simp only [Pi.zero_apply, integral_zero, Pi.one_apply, integral_const, Measure.real,
      smul_eq_mul, mul_one, zero_add]
    rw [hsurf_eq]
    exact ENNReal.toReal_pos
      (euclideanSurfaceMeasure_frontier_pos_of_isBoundedLipschitzDomain hΩ hΩ_ne).ne'
      (euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ).ne
  exact isEigenvalue_iff_gt_Lambda_q hN hΩ hconn hc1 hc2_steklov hp1 hp_top hq1 hq_top hpq lam

/-- Corollary 1 (ii) (`Manuscript.tex:191`, repaired over unconstrained
`\Pi_q = \Lambda_q(1,0)`): when `m \equiv 1` and `\rho \equiv 0`, the spectrum of the
Neumann-like `(p,q)`-Laplacian eigenvalue problem is `(\Pi_q, \infty)`. -/
theorem isEigenvalue_neumann_iff_gt_Pi_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hpq : p ≠ q)
    (lam : ℝ) :
    IsEigenvalue hΩ c₁ c₂ 1 0 p q hq_top lam ↔
      Lambda_q hΩ c₂ 1 0 p q hq_top < lam := by
  have hΩ_ne : (Ω : Set (EuclideanSpace ℝ (Fin N))).Nonempty := by
    rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨_, _, _, _, hc₁_pos, _⟩
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    simp [h_empty] at hc₁_pos
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  have hsurf_eq : euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))) univ =
      euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self,
      euclideanSurfaceMeasure_univ]
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    ⟨hsurf_eq ▸ euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ⟩
  have hc2_neumann : CondC2 Ω 1 0 := by
    rw [condC2_iff]
    refine ⟨memLp_const 1, memLp_const 0, Eventually.of_forall fun _ ↦ zero_le_one,
      Eventually.of_forall fun _ ↦ le_rfl, ?_⟩
    simp only [Pi.one_apply, Pi.zero_apply, integral_const, Measure.real,
      Measure.restrict_apply_univ, smul_eq_mul, mul_one, mul_zero, add_zero]
    exact ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ_bdd.measure_lt_top.ne
  exact isEigenvalue_iff_gt_Lambda_q hN hΩ hconn hc1 hc2_neumann hp1 hp_top hq1 hq_top hpq lam

end SupercriticalAndCompleteSpectrum

end Papers.arxiv_2507_08229
