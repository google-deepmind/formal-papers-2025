module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Mokliachuk, "Modelling with given
   reliability and accuracy in the space $L_p(T)$ of stochastic processes from $Sub_\varphi(\Omega)$
   decomposable in series with independent elements", arXiv:2505.02302v1,
   https://arxiv.org/abs/2505.02302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.SubPhiSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Core Definitions for Reliability and Accuracy Modelling in $L_p(T)$

Formalizes Definitions 1–7 and the specific Orlicz generating functions from:
Oleksandr Mokliachuk, *Modelling with given reliability and accuracy in the space $L_p(T)$ of
stochastic processes from $\mathrm{Sub}_\varphi(\Omega)$ decomposable in series with independent
elements* (`arXiv:2505.02302v1`, Section 1–4).

## Main declarations

* `Papers.arxiv_2505_02302.IsSubGaussianRV`, `Papers.arxiv_2505_02302.subGaussianStd`
  (Definition 1).
* `Papers.arxiv_2505_02302.IsNOrliczFunction`, `Papers.arxiv_2505_02302.HasOrliczDensity`
  (Definition 2).
* `Papers.arxiv_2505_02302.youngFenchel` (Definition 3).
* `Papers.arxiv_2505_02302.MemSubPhi`, `Papers.arxiv_2505_02302.tauPhi` (Definition 4).
* `Papers.arxiv_2505_02302.ApproxInLpMeasure`, `Papers.arxiv_2505_02302.ApproxInLp`
  (Definition 5).
* `Papers.arxiv_2505_02302.seriesModel` (Definition 6).
* `Papers.arxiv_2505_02302.IsFredholmEigenpair`,
  `Papers.arxiv_2505_02302.karhunenLoeveModel` (Definition 7).
* `Papers.arxiv_2505_02302.powerOrliczGen`,
  `Papers.arxiv_2505_02302.piecewisePowerOrliczGen`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_02302

/-! ### Definition 1: Sub-Gaussian random variables and standard -/

section Definition1
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition 1** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 81–87): a real random variable
`ξ` is *sub-Gaussian* under `P` if there exists `a ≥ 0` such that
`𝔼[exp(λ ξ)] ≤ exp(a² λ² / 2)` for all `λ ∈ ℝ`. -/
@[expose] def IsSubGaussianRV (ξ : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ lam : ℝ,
    Integrable (fun ω ↦ Real.exp (lam * ξ ω)) P ∧
      mgf ξ P lam ≤ Real.exp (a ^ 2 * lam ^ 2 / 2)

lemma isSubGaussianRV_def (ξ : Ω → ℝ) (P : Measure Ω) :
    IsSubGaussianRV ξ P =
      ∃ a : ℝ, 0 ≤ a ∧ ∀ lam : ℝ,
        Integrable (fun ω ↦ Real.exp (lam * ξ ω)) P ∧
          mgf ξ P lam ≤ Real.exp (a ^ 2 * lam ^ 2 / 2) := by rfl

lemma isSubGaussianRV_iff (ξ : Ω → ℝ) (P : Measure Ω) :
    IsSubGaussianRV ξ P ↔
      ∃ a : ℝ, 0 ≤ a ∧ ∀ lam : ℝ,
        Integrable (fun ω ↦ Real.exp (lam * ξ ω)) P ∧
          mgf ξ P lam ≤ Real.exp (a ^ 2 * lam ^ 2 / 2) := by exact Iff.rfl

/-- **Definition 1** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, line 86): the *sub-Gaussian standard*
`τ(ξ) = inf {a ≥ 0 : ∀ λ ∈ ℝ, 𝔼[exp(λ ξ)] ≤ exp(a² λ² / 2)}`. -/
@[expose] def subGaussianStd (ξ : Ω → ℝ) (P : Measure Ω) : ℝ :=
  sInf {a : ℝ | 0 ≤ a ∧ ∀ lam : ℝ,
    Integrable (fun ω ↦ Real.exp (lam * ξ ω)) P ∧
      mgf ξ P lam ≤ Real.exp (a ^ 2 * lam ^ 2 / 2)}

lemma subGaussianStd_def (ξ : Ω → ℝ) (P : Measure Ω) :
    subGaussianStd ξ P =
      sInf {a : ℝ | 0 ≤ a ∧ ∀ lam : ℝ,
        Integrable (fun ω ↦ Real.exp (lam * ξ ω)) P ∧
          mgf ξ P lam ≤ Real.exp (a ^ 2 * lam ^ 2 / 2)} := by rfl

/-- Equivalence between `IsSubGaussianRV` and `subPhiENorm subgaussianGen ⊤ ξ P < ⊤`. -/
theorem isSubGaussianRV_iff_subPhiENorm_lt_top (ξ : Ω → ℝ) (P : Measure Ω) :
    IsSubGaussianRV ξ P ↔ subPhiENorm subgaussianGen ⊤ ξ P < ⊤ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, hmgf⟩
    let τ : ℝ≥0 := ⟨a, ha⟩
    have hsubG : HasSubgaussianMGF ξ (τ ^ 2) P :=
      ⟨fun t ↦ (hmgf t).1, fun t ↦ (hmgf t).2.trans_eq (by
        have hcoe : (a : ℝ) ^ 2 = ((τ ^ 2 : ℝ≥0) : ℝ) := by push_cast; rfl
        rw [hcoe])⟩
    exact lt_of_le_of_lt (subPhiENorm_subgaussianGen_le_iff.mpr hsubG) ENNReal.coe_lt_top
  · intro hfin
    let τ : ℝ≥0 := (subPhiENorm subgaussianGen ⊤ ξ P).toNNReal
    have hle : subPhiENorm subgaussianGen ⊤ ξ P ≤ (τ : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal hfin.ne).ge
    have hsubG := subPhiENorm_subgaussianGen_le_iff.mp hle
    exact ⟨(τ : ℝ), τ.coe_nonneg, fun lam ↦ ⟨hsubG.integrable_exp_mul lam,
      (hsubG.mgf_le lam).trans_eq (by push_cast; rfl)⟩⟩

/-- Exact identity between `subGaussianStd` and `(subPhiENorm subgaussianGen ⊤ ξ P).toReal`. -/
theorem subGaussianStd_eq_subPhiENorm_toReal {ξ : Ω → ℝ} {P : Measure Ω}
    (h : IsSubGaussianRV ξ P) :
    subGaussianStd ξ P = (subPhiENorm subgaussianGen ⊤ ξ P).toReal := by
  have hfin : subPhiENorm subgaussianGen ⊤ ξ P < ⊤ :=
    (isSubGaussianRV_iff_subPhiENorm_lt_top ξ P).mp h
  let S : Set ℝ := {a : ℝ | 0 ≤ a ∧ ∀ lam : ℝ,
    Integrable (fun ω ↦ Real.exp (lam * ξ ω)) P ∧
      mgf ξ P lam ≤ Real.exp (a ^ 2 * lam ^ 2 / 2)}
  have hS_bdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨a, ha, hmgf⟩ := h
    exact ⟨a, ha, hmgf⟩
  refine le_antisymm ?_ ?_
  · refine csInf_le hS_bdd ⟨ENNReal.toReal_nonneg, fun lam ↦ ?_⟩
    let τ : ℝ≥0 := (subPhiENorm subgaussianGen ⊤ ξ P).toNNReal
    have hle : subPhiENorm subgaussianGen ⊤ ξ P ≤ (τ : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal hfin.ne).ge
    have hsubG := subPhiENorm_subgaussianGen_le_iff.mp hle
    refine ⟨hsubG.integrable_exp_mul lam, ?_⟩
    exact (hsubG.mgf_le lam).trans_eq (by
      have hτcoe : (τ : ℝ) = (subPhiENorm subgaussianGen ⊤ ξ P).toReal := rfl
      rw [← hτcoe]; push_cast; rfl)
  · refine le_csInf hS_ne ?_
    rintro a ⟨ha, hmgf⟩
    let τ : ℝ≥0 := ⟨a, ha⟩
    have hsubG : HasSubgaussianMGF ξ (τ ^ 2) P :=
      ⟨fun t ↦ (hmgf t).1, fun t ↦ (hmgf t).2.trans_eq (by
        have hcoe : (a : ℝ) ^ 2 = ((τ ^ 2 : ℝ≥0) : ℝ) := by push_cast; rfl
        rw [hcoe])⟩
    have hle : subPhiENorm subgaussianGen ⊤ ξ P ≤ (τ : ℝ≥0∞) :=
      subPhiENorm_subgaussianGen_le_iff.mpr hsubG
    exact (ENNReal.toReal_mono ENNReal.coe_ne_top hle).trans_eq rfl

end Definition1

/-! ### Definition 2 & Definition 3: $N$-Orlicz functions and Young–Fenchel transform -/

section Definitions2And3

/-- **Definition 2** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 90–93): a continuous even convex
function `φ : ℝ → ℝ` is an *$N$-Orlicz function* if `φ 0 = 0`, `φ` is strictly increasing on
`[0, ∞)` (hence `φ x > 0` for `x ≠ 0`), `lim_{x → 0⁺} φ(x)/x = 0`, and
`lim_{x → ∞} φ(x)/x = ∞`. -/
@[expose] def IsNOrliczFunction (φ : ℝ → ℝ) : Prop :=
  Continuous φ ∧ (∀ x : ℝ, φ (-x) = φ x) ∧ ConvexOn ℝ Set.univ φ ∧
    StrictMonoOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧
    Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ φ x / x) atTop atTop

lemma isNOrliczFunction_def (φ : ℝ → ℝ) :
    IsNOrliczFunction φ = (Continuous φ ∧ (∀ x : ℝ, φ (-x) = φ x) ∧ ConvexOn ℝ Set.univ φ ∧
      StrictMonoOn φ (Set.Ici 0) ∧ φ 0 = 0 ∧
      Tendsto (fun x : ℝ ↦ φ x / x) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ φ x / x) atTop atTop) := by rfl

lemma IsNOrliczFunction.even {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (x : ℝ) : φ (-x) = φ x :=
  hφ.2.1 x

lemma IsNOrliczFunction.map_zero {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) : φ 0 = 0 :=
  hφ.2.2.2.2.1

lemma IsNOrliczFunction.eq_abs {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (x : ℝ) : φ |x| = φ x := by
  rcases le_total 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
  · rw [abs_of_nonpos h0, hφ.even x]

lemma IsNOrliczFunction.nonneg {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) (x : ℝ) : 0 ≤ φ x := by
  rw [← hφ.eq_abs x, ← hφ.map_zero]
  exact hφ.2.2.2.1.monotoneOn le_rfl (abs_nonneg x) (abs_nonneg x)

lemma IsNOrliczFunction.pos_of_ne_zero {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ) {x : ℝ}
    (hx : x ≠ 0) : 0 < φ x := by
  rw [← hφ.eq_abs x, ← hφ.map_zero]
  exact hφ.2.2.2.1 le_rfl (abs_nonneg x) (abs_pos.mpr hx)

/-- Integral density representation `φ(u) = ∫ v in 0..u, f v` for `u > 0` with monotone right-
continuous density `f : ℝ → ℝ` on `(0, ∞)` (Theorems 1–5). -/
@[expose] def HasOrliczDensity (φ f : ℝ → ℝ) : Prop :=
  MonotoneOn f (Set.Ioi 0) ∧ (∀ x : ℝ, 0 < x → Tendsto f (𝓝[≥] x) (𝓝 (f x))) ∧
    ∀ u : ℝ, 0 < u → IntervalIntegrable f volume 0 u ∧ (∫ v in (0 : ℝ)..u, f v) = φ u

lemma hasOrliczDensity_def (φ f : ℝ → ℝ) :
    HasOrliczDensity φ f = (MonotoneOn f (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → Tendsto f (𝓝[≥] x) (𝓝 (f x))) ∧
      ∀ u : ℝ, 0 < u → IntervalIntegrable f volume 0 u ∧ (∫ v in (0 : ℝ)..u, f v) = φ u) := by rfl

/-- **Definition 3** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 97–98): the *Young–Fenchel
transform* `φ*(x) = sup_{y ∈ ℝ} (x y - φ(y))` (real-valued via `sSup`, matching
`(subPhiLegendre φ ⊤ x).toReal` on `x ≥ 0`). -/
@[expose] def youngFenchel (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup (Set.range fun y : ℝ ↦ x * y - φ y)

lemma youngFenchel_def (φ : ℝ → ℝ) (x : ℝ) :
    youngFenchel φ x = sSup (Set.range fun y : ℝ ↦ x * y - φ y) := by rfl

/-- Connection between `youngFenchel` and `ProbabilityTheory.subPhiLegendre` on `lam₀ = ⊤`. -/
theorem youngFenchel_eq_subPhiLegendre_toReal {φ : ℝ → ℝ} (hφ : IsNOrliczFunction φ)
    {x : ℝ} (hx : 0 ≤ x) :
    youngFenchel φ x = (subPhiLegendre φ ⊤ x).toReal := by
  have h0_mem : (0 : ℝ) ∈ Set.range fun y : ℝ ↦ x * y - φ y :=
    ⟨0, by simp [hφ.map_zero]⟩
  have hsup_eq : subPhiLegendre φ ⊤ x = ⨆ y : ℝ, ENNReal.ofReal (x * y - φ y) := by
    rw [subPhiLegendre_def]; simp [mul_comm x]
  have hbdd : BddAbove (Set.range fun y : ℝ ↦ x * y - φ y) := by
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      (hφ.2.2.2.2.2.2.eventually (Filter.eventually_gt_atTop (x + 1)))
    let R : ℝ := max 1 M
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 M)
    refine ⟨x * R, ?_⟩
    rintro _ ⟨y, rfl⟩
    by_cases hyR : |y| ≤ R
    · have h1 : x * y ≤ x * R :=
        mul_le_mul_of_nonneg_left ((le_abs_self y).trans hyR) hx
      linarith [hφ.nonneg y]
    · push Not at hyR
      have habs_pos : 0 < |y| := lt_trans hR_pos hyR
      have hgeM : M ≤ |y| := le_trans (le_max_right 1 M) hyR.le
      have hdiv : x + 1 < φ |y| / |y| := hM |y| hgeM
      have hphi_gt : (x + 1) * |y| < φ |y| := (lt_div_iff₀ habs_pos).mp hdiv
      rw [hφ.eq_abs y] at hphi_gt
      have hxy : x * y ≤ x * |y| := mul_le_mul_of_nonneg_left (le_abs_self y) hx
      have hneg : x * y - φ y ≤ 0 := by nlinarith
      exact hneg.trans (mul_nonneg hx hR_pos.le)
  have hnonneg : 0 ≤ youngFenchel φ x := le_csSup hbdd h0_mem
  have hofReal : ENNReal.ofReal (youngFenchel φ x) = subPhiLegendre φ ⊤ x := by
    have hne_top : (⨆ z : ℝ, ENNReal.ofReal (x * z - φ z)) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (iSup_le fun z ↦
        ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨z, rfl⟩)) ENNReal.ofReal_lt_top)
    rw [hsup_eq]
    refine le_antisymm ?_ ?_
    · rw [ENNReal.ofReal_le_iff_le_toReal hne_top]
      refine csSup_le ⟨0, h0_mem⟩ ?_
      rintro _ ⟨y, rfl⟩
      have hle_iSup : ENNReal.ofReal (x * y - φ y) ≤
          ⨆ z : ℝ, ENNReal.ofReal (x * z - φ z) :=
        le_iSup (fun z : ℝ ↦ ENNReal.ofReal (x * z - φ z)) y
      exact (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hle_iSup
    · refine iSup_le fun y ↦ ?_
      exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨y, rfl⟩)
  rw [← hofReal, ENNReal.toReal_ofReal hnonneg]

end Definitions2And3

/-! ### Definition 4: The space $\mathrm{Sub}_\varphi(\Omega)$ and norm $\tau_\varphi$ -/

section Definition4
variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Definition 4** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 101–104): membership
`ξ ∈ Sub_φ(Ω)` for centered random variables with finite `subPhiENorm φ ⊤ ξ P`. -/
@[expose] def MemSubPhi (φ : ℝ → ℝ) (ξ : Ω → ℝ) (P : Measure Ω) : Prop :=
  P[ξ] = 0 ∧ subPhiENorm φ ⊤ ξ P < ⊤

lemma memSubPhi_def (φ : ℝ → ℝ) (ξ : Ω → ℝ) (P : Measure Ω) :
    MemSubPhi φ ξ P = (P[ξ] = 0 ∧ subPhiENorm φ ⊤ ξ P < ⊤) := by rfl

lemma memSubPhi_iff (φ : ℝ → ℝ) (ξ : Ω → ℝ) (P : Measure Ω) :
    MemSubPhi φ ξ P ↔ P[ξ] = 0 ∧ subPhiENorm φ ⊤ ξ P < ⊤ := by exact Iff.rfl

/-- **Definition 4** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, line 116): the norm
`τ_φ(ξ) = inf {a ≥ 0 : ∀ λ ∈ ℝ, 𝔼[exp(λ ξ)] ≤ exp(φ(λ a))}` realized as
`(subPhiENorm φ ⊤ ξ P).toReal`. -/
@[expose] def tauPhi (φ : ℝ → ℝ) (ξ : Ω → ℝ) (P : Measure Ω) : ℝ :=
  (subPhiENorm φ ⊤ ξ P).toReal

lemma tauPhi_def (φ : ℝ → ℝ) (ξ : Ω → ℝ) (P : Measure Ω) :
    tauPhi φ ξ P = (subPhiENorm φ ⊤ ξ P).toReal := by rfl

lemma tauPhi_nonneg (φ : ℝ → ℝ) (ξ : Ω → ℝ) (P : Measure Ω) :
    0 ≤ tauPhi φ ξ P :=
  ENNReal.toReal_nonneg

lemma ofReal_tauPhi_eq {φ : ℝ → ℝ} {ξ : Ω → ℝ} {P : Measure Ω}
    (hfin : subPhiENorm φ ⊤ ξ P < ⊤) :
    ENNReal.ofReal (tauPhi φ ξ P) = subPhiENorm φ ⊤ ξ P :=
  ENNReal.ofReal_toReal hfin.ne

/-- MGF bound at `τ = tauPhi φ ξ P` when `subPhiENorm φ ⊤ ξ P < ⊤`. -/
theorem hasSubPhiMGF_tauPhi {φ : ℝ → ℝ} (hzero : φ 0 = 0) (hcont : Continuous φ)
    {ξ : Ω → ℝ} {P : Measure Ω} (hfin : subPhiENorm φ ⊤ ξ P < ⊤) :
    HasSubPhiMGF φ ⊤ ξ ⟨tauPhi φ ξ P, tauPhi_nonneg φ ξ P⟩ P := by
  have h := hasSubPhiMGF_of_subPhiENorm_lt_top (by simp) hzero hcont.continuousOn hfin
  have heq : (⟨tauPhi φ ξ P, tauPhi_nonneg φ ξ P⟩ : ℝ≥0) = (subPhiENorm φ ⊤ ξ P).toNNReal := by
    ext; rfl
  rwa [heq]

/-- Pointwise MGF inequality `𝔼[exp(λ ξ)] ≤ exp(φ(λ τ_φ(ξ)))` for all `λ ∈ ℝ`. -/
theorem mgf_le_exp_tauPhi {φ : ℝ → ℝ} (hzero : φ 0 = 0) (hcont : Continuous φ)
    {ξ : Ω → ℝ} {P : Measure Ω} (hfin : subPhiENorm φ ⊤ ξ P < ⊤) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * ξ ω)) P ∧
      mgf ξ P lam ≤ Real.exp (φ (lam * tauPhi φ ξ P)) :=
  (hasSubPhiMGF_tauPhi hzero hcont hfin).integrable_and_mgf_le hzero ENNReal.ofReal_lt_top

/-- Positive homogeneity `τ_φ(c ξ) = |c| τ_φ(ξ)` for even `φ`. -/
theorem tauPhi_const_mul {φ : ℝ → ℝ} (heven : ∀ x : ℝ, φ (-x) = φ x)
    {ξ : Ω → ℝ} {P : Measure Ω} [IsZeroOrProbabilityMeasure P] (c : ℝ) :
    tauPhi φ (fun ω ↦ c * ξ ω) P = |c| * tauPhi φ ξ P := by
  rw [tauPhi_def, subPhiENorm_const_mul (fun x _ ↦ heven x) c, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c), tauPhi_def]

end Definition4

/-! ### Definitions 5, 6, 7 and Specific Orlicz Generators -/

section ModelsAndGenerators

/-- **Definition 5** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 107–110) on a general measure
space `(𝕋, μ)`: `X_N` approximates `X` with reliability `1 - α` and accuracy `δ` in `L_p(𝕋, μ)`
when `P.real {ω | δ < (∫ t, |X t ω - XN t ω| ^ p ∂μ) ^ (1 / p)} ≤ α`. -/
@[expose] def ApproxInLpMeasure {Ω 𝕋 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕋]
    (μ : Measure 𝕋) (X XN : 𝕋 → Ω → ℝ) (p α δ : ℝ) (P : Measure Ω) : Prop :=
  P.real {ω : Ω | δ < (∫ t : 𝕋, |X t ω - XN t ω| ^ p ∂μ) ^ (1 / p)} ≤ α

lemma approxInLpMeasure_def {Ω 𝕋 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝕋] (μ : Measure 𝕋)
    (X XN : 𝕋 → Ω → ℝ) (p α δ : ℝ) (P : Measure Ω) :
    ApproxInLpMeasure μ X XN p α δ P =
      (P.real {ω : Ω | δ < (∫ t : 𝕋, |X t ω - XN t ω| ^ p ∂μ) ^ (1 / p)} ≤ α) := by rfl

/-- **Definition 5** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 107–110) on `[0, T]`:
`X_N` approximates `X` with reliability `1 - α` and accuracy `δ` in `L_p(0, T)`. -/
@[expose] def ApproxInLp {Ω : Type*} [MeasurableSpace Ω] (T : ℝ) (X XN : ℝ → Ω → ℝ)
    (p α δ : ℝ) (P : Measure Ω) : Prop :=
  P.real {ω : Ω | δ < (∫ t in (0 : ℝ)..T, |X t ω - XN t ω| ^ p) ^ (1 / p)} ≤ α

lemma approxInLp_def {Ω : Type*} [MeasurableSpace Ω] (T : ℝ) (X XN : ℝ → Ω → ℝ)
    (p α δ : ℝ) (P : Measure Ω) :
    ApproxInLp T X XN p α δ P =
      (P.real {ω : Ω | δ < (∫ t in (0 : ℝ)..T, |X t ω - XN t ω| ^ p) ^ (1 / p)} ≤ α) := by rfl

/-- **Definition 6** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 250–252): the truncated
series approximation model `X_N(t) = ∑_{k ∈ Finset.range N} ξ_k \hat{a}_k(t)`. -/
@[expose] def seriesModel {Ω : Type*} (ξ : ℕ → Ω → ℝ) (aHat : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ)
    (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, ξ k ω * aHat k t

lemma seriesModel_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (aHat : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) (ω : Ω) :
    seriesModel ξ aHat N t ω = ∑ k ∈ Finset.range N, ξ k ω * aHat k t := by rfl

@[simp]
lemma seriesModel_apply {Ω : Type*} (ξ : ℕ → Ω → ℝ) (aHat : ℕ → ℝ → ℝ) (N : ℕ) (t : ℝ) (ω : Ω) :
    seriesModel ξ aHat N t ω = ∑ k ∈ Finset.range N, ξ k ω * aHat k t := by rfl

/-- **Definition 7 (Fredholm integral equation)** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`,
equation (4), lines 344–350): `(a, λ)` is an eigenpair of `a(t) = λ ∫_0^T B(t, s) a(s) ds` with
`0 < λ`. -/
@[expose] def IsFredholmEigenpair (T : ℝ) (B : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, a t = lam * ∫ s in (0 : ℝ)..T, B t s * a s

lemma isFredholmEigenpair_def (T : ℝ) (B : ℝ → ℝ → ℝ) (a : ℝ → ℝ) (lam : ℝ) :
    IsFredholmEigenpair T B a lam =
      (0 < lam ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, a t = lam * ∫ s in (0 : ℝ)..T, B t s * a s) := by rfl

/-- **Definition 7** (`Mokliachuk_Appl_Stat-ArXiv-2025.tex`, lines 359–366): the Karhunen–Loève
approximation model `X_N(t) = ∑_{k ∈ Finset.range N} (\hat{a}_k(t) / √\hat{λ}_k) ξ_k`. -/
@[expose] def karhunenLoeveModel {Ω : Type*} (ξ : ℕ → Ω → ℝ) (aHat : ℕ → ℝ → ℝ) (lamHat : ℕ → ℝ)
    (N : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range N, (aHat k t / Real.sqrt (lamHat k)) * ξ k ω

lemma karhunenLoeveModel_def {Ω : Type*} (ξ : ℕ → Ω → ℝ) (aHat : ℕ → ℝ → ℝ) (lamHat : ℕ → ℝ)
    (N : ℕ) (t : ℝ) (ω : Ω) :
    karhunenLoeveModel ξ aHat lamHat N t ω =
      ∑ k ∈ Finset.range N, (aHat k t / Real.sqrt (lamHat k)) * ξ k ω := by rfl

@[simp]
lemma karhunenLoeveModel_apply {Ω : Type*} (ξ : ℕ → Ω → ℝ) (aHat : ℕ → ℝ → ℝ) (lamHat : ℕ → ℝ)
    (N : ℕ) (t : ℝ) (ω : Ω) :
    karhunenLoeveModel ξ aHat lamHat N t ω =
      ∑ k ∈ Finset.range N, (aHat k t / Real.sqrt (lamHat k)) * ξ k ω := by rfl

/-- Power Orlicz generator `φ(t) = |t|^γ / γ` for `1 < γ ≤ 2` (Theorems 3, 8, 11). -/
@[expose] def powerOrliczGen (γ : ℝ) (t : ℝ) : ℝ := |t| ^ γ / γ

lemma powerOrliczGen_def (γ : ℝ) (t : ℝ) : powerOrliczGen γ t = |t| ^ γ / γ := by rfl

@[simp]
lemma powerOrliczGen_apply (γ : ℝ) (t : ℝ) : powerOrliczGen γ t = |t| ^ γ / γ := by rfl

/-- Piecewise quadratic-power Orlicz generator `φ(t) = t² / γ` for `|t| < 1` and
`|t|^γ / γ` for `|t| ≥ 1`, with `γ > 2` (Theorems 4, 7, 9, 10). -/
@[expose] def piecewisePowerOrliczGen (γ : ℝ) (t : ℝ) : ℝ :=
  if |t| < 1 then t ^ 2 / γ else |t| ^ γ / γ

lemma piecewisePowerOrliczGen_def (γ : ℝ) (t : ℝ) :
    piecewisePowerOrliczGen γ t = if |t| < 1 then t ^ 2 / γ else |t| ^ γ / γ := by rfl

@[simp]
lemma piecewisePowerOrliczGen_apply (γ : ℝ) (t : ℝ) :
    piecewisePowerOrliczGen γ t = if |t| < 1 then t ^ 2 / γ else |t| ^ γ / γ := by rfl

end ModelsAndGenerators

end Papers.arxiv_2505_02302
