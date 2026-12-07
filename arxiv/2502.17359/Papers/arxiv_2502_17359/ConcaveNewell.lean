module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Ravi Seshadri, Thomas
   Kjær Rasmussen, Otto Anker Nielsen, "Travel Time Reliability in Stochastic Kinematic Flow
   Models", arXiv:2502.17359 (v2), https://arxiv.org/abs/2502.17359v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17359.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Concave Newell-Lax-Hopf Variational Principle (Lemma 2.1)

Formalization of Lemma 2.1 (`Reliability_KinematicFlow.tex:154-157`),
the integral conservation law Eq. (1), and the classical PDE conservation law Eqs. (2)-(4) for an
arbitrary concave fundamental diagram `D : FundamentalDiagramData` (arbitrary `kj > 0`, `l > 0`,
`qbn > 0`, and `IsConcaveDiagramFlux D.kj D.q`), together with a non-unit Greenshields rarefaction
witness (`kj = 3`, `u_max = 2`, `l = 2`, `q_max = 3 / 2`).

All results are proved with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2502_17359

noncomputable section

public section

open MeasureTheory Filter Set Topology

/-! ## General Concave Legendre-Fenchel Flux and Newell-Lax-Hopf Count -/

/-- Legendre-Fenchel flux transform `R(w) = sup_{k ∈ [0, k_j]} (Q(k) - w k)` for a general
concave fundamental diagram `Q` on `[0, k_j]`. -/
def concaveLegendreFlux (Q : ℝ → ℝ) (kj w : ℝ) : ℝ :=
  sSup { y : ℝ | ∃ k ∈ Set.Icc (0 : ℝ) kj, y = Q k - w * k }

@[simp]
theorem concaveLegendreFlux_apply (Q : ℝ → ℝ) (kj w : ℝ) :
    concaveLegendreFlux Q kj w =
      sSup { y : ℝ | ∃ k ∈ Set.Icc (0 : ℝ) kj, y = Q k - w * k } := by rfl

/-- Newell-Lax-Hopf candidate cumulative count `N(0, s) + (t - s) R(x / (t - s))` emanating
from upstream time `s < t` to `(x, t)` for a general fundamental diagram `Q` on `[0, k_j]`
(`Reliability_KinematicFlow.tex:154-157`). -/
def concaveNewellCharCount (Q : ℝ → ℝ) (kj : ℝ) (N0 : ℝ → ℝ) (x t s : ℝ) : ℝ :=
  N0 s + (t - s) * concaveLegendreFlux Q kj (x / (t - s))

@[simp]
theorem concaveNewellCharCount_apply (Q : ℝ → ℝ) (kj : ℝ) (N0 : ℝ → ℝ) (x t s : ℝ) :
    concaveNewellCharCount Q kj N0 x t s =
      N0 s + (t - s) * concaveLegendreFlux Q kj (x / (t - s)) := by rfl

/-- Newell-Lax-Hopf variational cumulative count `N(x, t)` at spacetime point `(x, t)` for a
general fundamental diagram `Q` on `[0, k_j]` (`Reliability_KinematicFlow.tex:154-157`,
Lemma 2.1). -/
def concaveNewellVariationalCount (Q : ℝ → ℝ) (kj : ℝ) (N0 : ℝ → ℝ) (x t : ℝ) : ℝ :=
  sInf { y : ℝ | ∃ s < t, y = concaveNewellCharCount Q kj N0 x t s }

@[simp]
theorem concaveNewellVariationalCount_apply (Q : ℝ → ℝ) (kj : ℝ) (N0 : ℝ → ℝ) (x t : ℝ) :
    concaveNewellVariationalCount Q kj N0 x t =
      sInf { y : ℝ | ∃ s < t, y = concaveNewellCharCount Q kj N0 x t s } := by rfl

private lemma concave_tangent_bound {Q : ℝ → ℝ} {kj w k₀ k : ℝ}
    (hk : ConcaveOn ℝ (Set.Icc (0 : ℝ) kj) Q)
    (hk₀ : k₀ ∈ Set.Icc (0 : ℝ) kj) (hQ : HasDerivAt Q w k₀)
    (hk_mem : k ∈ Set.Icc (0 : ℝ) kj) :
    Q k - w * k ≤ Q k₀ - w * k₀ := by
  rcases lt_trichotomy k k₀ with hlt | rfl | hgt
  · have hslope := hk.deriv_le_slope hk_mem hk₀ hlt hQ.differentiableAt
    rw [hQ.deriv, slope_def_field] at hslope
    have hmul := mul_le_mul_of_nonneg_right hslope (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith
  · exact le_rfl
  · have hslope := hk.slope_le_deriv hk₀ hk_mem hgt hQ.differentiableAt
    rw [hQ.deriv, slope_def_field] at hslope
    have hmul := mul_le_mul_of_nonneg_right hslope (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hmul
    linarith

/-- Legendre-Fenchel attainment for a concave traffic flux: if `k₀ ∈ (0, k_j)` and `Q'(k₀) = w`,
then `R(w) = Q(k₀) - w k₀`. -/
theorem concaveLegendreFlux_eq_of_hasDerivAt {Q : ℝ → ℝ} {kj w k₀ : ℝ}
    (hk : ConcaveOn ℝ (Set.Icc (0 : ℝ) kj) Q)
    (hk₀ : k₀ ∈ Set.Ioo (0 : ℝ) kj) (hQ : HasDerivAt Q w k₀) :
    concaveLegendreFlux Q kj w = Q k₀ - w * k₀ := by
  let S : Set ℝ := { y : ℝ | ∃ k ∈ Set.Icc (0 : ℝ) kj, y = Q k - w * k }
  have hk₀_icc : k₀ ∈ Set.Icc (0 : ℝ) kj := ⟨hk₀.1.le, hk₀.2.le⟩
  have hne : S.Nonempty := ⟨Q k₀ - w * k₀, k₀, hk₀_icc, rfl⟩
  have hle_all : ∀ y ∈ S, y ≤ Q k₀ - w * k₀ := by
    rintro y ⟨k, hk_mem, rfl⟩
    exact concave_tangent_bound hk hk₀_icc hQ hk_mem
  exact le_antisymm (csSup_le hne hle_all) (le_csSup ⟨Q k₀ - w * k₀, hle_all⟩ ⟨k₀, hk₀_icc, rfl⟩)

/-- Derivative of the concave Legendre-Fenchel rate `R(w)`: if `kInv` is continuous at `w₀` and
locally inverts `Q'` into `(0, k_j)` near `w₀`, then `HasDerivAt (concaveLegendreFlux Q kj)
(-kInv w₀) w₀`. -/
theorem concaveLegendreFlux_hasDerivAt {Q : ℝ → ℝ} {kj : ℝ} {kInv : ℝ → ℝ} {w₀ : ℝ}
    (hk : ConcaveOn ℝ (Set.Icc (0 : ℝ) kj) Q)
    (hkCont : ContinuousAt kInv w₀)
    (hkProp : ∀ᶠ w in 𝓝 w₀, kInv w ∈ Set.Ioo (0 : ℝ) kj ∧ HasDerivAt Q w (kInv w)) :
    HasDerivAt (concaveLegendreFlux Q kj) (-kInv w₀) w₀ := by
  obtain ⟨hk₀, hQ₀⟩ := hkProp.self_of_nhds
  have hR₀ := concaveLegendreFlux_eq_of_hasDerivAt hk hk₀ hQ₀
  have hbound : ∀ᶠ w in 𝓝[≠] w₀,
      ‖slope (concaveLegendreFlux Q kj) w₀ w - (-kInv w₀)‖ ≤ ‖kInv w - kInv w₀‖ := by
    filter_upwards [hkProp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with w hw hw_ne
    have hRw := concaveLegendreFlux_eq_of_hasDerivAt hk hw.1 hw.2
    have hlow_q := concave_tangent_bound hk ⟨hw.1.1.le, hw.1.2.le⟩ hw.2 ⟨hk₀.1.le, hk₀.2.le⟩
    have hup_q := concave_tangent_bound hk ⟨hk₀.1.le, hk₀.2.le⟩ hQ₀ ⟨hw.1.1.le, hw.1.2.le⟩
    have hlow : -(w - w₀) * kInv w₀ ≤
        concaveLegendreFlux Q kj w - concaveLegendreFlux Q kj w₀ := by rw [hRw, hR₀]; linarith
    have hup : concaveLegendreFlux Q kj w - concaveLegendreFlux Q kj w₀ ≤
        -(w - w₀) * kInv w := by rw [hRw, hR₀]; linarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, slope_def_field]
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hw_ne) with hlt | hgt
    · have hden : w - w₀ < 0 := sub_neg.mpr hlt
      have h1 := (le_div_iff_of_neg hden).mpr (by linarith : (-kInv w) * (w - w₀) ≥
        concaveLegendreFlux Q kj w - concaveLegendreFlux Q kj w₀)
      have h2 := (div_le_iff_of_neg hden).mpr (by linarith :
        concaveLegendreFlux Q kj w - concaveLegendreFlux Q kj w₀ ≥ (-kInv w₀) * (w - w₀))
      exact abs_le.mpr ⟨by linarith [le_abs_self (kInv w - kInv w₀)],
        by linarith [abs_nonneg (kInv w - kInv w₀)]⟩
    · have hden : 0 < w - w₀ := sub_pos.mpr hgt
      have h1 := (le_div_iff₀ hden).mpr (by linarith : (-kInv w₀) * (w - w₀) ≤
        concaveLegendreFlux Q kj w - concaveLegendreFlux Q kj w₀)
      have h2 := (div_le_iff₀ hden).mpr (by linarith :
        concaveLegendreFlux Q kj w - concaveLegendreFlux Q kj w₀ ≤ (-kInv w) * (w - w₀))
      exact abs_le.mpr ⟨by linarith [abs_nonneg (kInv w - kInv w₀)],
        by linarith [neg_abs_le (kInv w - kInv w₀)]⟩
  have hlim0 : Tendsto (fun w ↦ ‖kInv w - kInv w₀‖) (𝓝[≠] w₀) (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hkCont.tendsto).mono_left nhdsWithin_le_nhds
  exact hasDerivAt_iff_tendsto_slope.mpr (tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hbound hlim0))

/-! ## Characteristic Derivatives and General Concave Lemma 2.1 -/

private lemma hasDerivAt_mul_concaveLegendreFlux {Q : ℝ → ℝ} {kj : ℝ} {kInv : ℝ → ℝ}
    {x u : ℝ} (hk : ConcaveOn ℝ (Set.Icc (0 : ℝ) kj) Q) (hu : 0 < u)
    (hkCont : ContinuousAt kInv (x / u))
    (hkProp : ∀ᶠ w in 𝓝 (x / u), kInv w ∈ Set.Ioo (0 : ℝ) kj ∧ HasDerivAt Q w (kInv w)) :
    HasDerivAt (fun u' ↦ u' * concaveLegendreFlux Q kj (x / u')) (Q (kInv (x / u))) u := by
  obtain ⟨hk₀, hQ₀⟩ := hkProp.self_of_nhds
  have hR₀ := concaveLegendreFlux_eq_of_hasDerivAt hk hk₀ hQ₀
  have hdiv : HasDerivAt (fun u' : ℝ ↦ x / u') (-x / u ^ 2) u := by
    have h := (hasDerivAt_const u x).fun_div (hasDerivAt_id u) hu.ne'
    have hder : (0 * u - x * 1) / u ^ 2 = -x / u ^ 2 := by ring
    exact hder ▸ h
  have hprod :=
    (hasDerivAt_id u).mul ((concaveLegendreFlux_hasDerivAt hk hkCont hkProp).comp u hdiv)
  have hder :
      1 * concaveLegendreFlux Q kj (x / u) + u * (-kInv (x / u) * (-x / u ^ 2)) =
        Q (kInv (x / u)) := by
    rw [hR₀]; field_simp [hu.ne']; ring
  exact hder ▸ hprod

/-- Spatial partial derivative of the concave Newell-Lax-Hopf characteristic count along `s < t`. -/
theorem concaveNewellCharCount_hasDerivAt_x {Q : ℝ → ℝ} {kj : ℝ} {N0 kInv : ℝ → ℝ}
    {x t s : ℝ} (hk : ConcaveOn ℝ (Set.Icc (0 : ℝ) kj) Q) (hs : s < t)
    (hkCont : ContinuousAt kInv (x / (t - s)))
    (hkProp : ∀ᶠ w in 𝓝 (x / (t - s)),
      kInv w ∈ Set.Ioo (0 : ℝ) kj ∧ HasDerivAt Q w (kInv w)) :
    HasDerivAt (fun x' ↦ concaveNewellCharCount Q kj N0 x' t s) (-kInv (x / (t - s))) x := by
  have hts : t - s ≠ 0 := (sub_pos.mpr hs).ne'
  have hdiv : HasDerivAt (fun x' : ℝ ↦ x' / (t - s)) (1 / (t - s)) x := by
    simpa using (hasDerivAt_id x).div_const (t - s)
  have hadd :=
    (((concaveLegendreFlux_hasDerivAt hk hkCont hkProp).comp x hdiv).const_mul (t - s)).const_add
      (N0 s)
  have hder : (t - s) * (-kInv (x / (t - s)) * (1 / (t - s))) = -kInv (x / (t - s)) := by
    field_simp [hts]
  simpa only [concaveNewellCharCount_apply, Function.comp_apply] using hder ▸ hadd

/-- Temporal partial derivative of the concave Newell-Lax-Hopf characteristic count on `s < t`. -/
theorem concaveNewellCharCount_hasDerivAt_t {Q : ℝ → ℝ} {kj : ℝ} {N0 kInv : ℝ → ℝ}
    {x t s : ℝ} (hk : ConcaveOn ℝ (Set.Icc (0 : ℝ) kj) Q) (hs : s < t)
    (hkCont : ContinuousAt kInv (x / (t - s)))
    (hkProp : ∀ᶠ w in 𝓝 (x / (t - s)),
      kInv w ∈ Set.Ioo (0 : ℝ) kj ∧ HasDerivAt Q w (kInv w)) :
    HasDerivAt (fun t' ↦ concaveNewellCharCount Q kj N0 x t' s) (Q (kInv (x / (t - s)))) t := by
  have hsub : HasDerivAt (fun t' : ℝ ↦ t' - s) 1 t := by
    simpa using (hasDerivAt_id t).sub_const s
  have hcomp :=
    (hasDerivAt_mul_concaveLegendreFlux hk (sub_pos.mpr hs) hkCont hkProp).comp t hsub
  simpa only [concaveNewellCharCount_apply, Function.comp_apply,
    mul_one] using hcomp.const_add (N0 s)

/-- Variational upper bound for general concave fundamental diagrams
(`Reliability_KinematicFlow.tex:154-157`). -/
theorem lemma_2_1_concave_variational_le {Q : ℝ → ℝ} {kj : ℝ} {N0 : ℝ → ℝ} {x t s : ℝ}
    (hbdd : BddBelow { y : ℝ | ∃ s' < t, y = concaveNewellCharCount Q kj N0 x t s' })
    (hs : s < t) :
    concaveNewellVariationalCount Q kj N0 x t ≤ concaveNewellCharCount Q kj N0 x t s :=
  csInf_le hbdd ⟨s, hs, rfl⟩

/-- Infimum attainment for the general concave Newell-Lax-Hopf variational count. -/
theorem lemma_2_1_concave_characteristic_attains {Q : ℝ → ℝ} {kj : ℝ} {N0 : ℝ → ℝ} {x t s₀ : ℝ}
    (hs₀ : s₀ < t)
    (hmin : ∀ s < t,
      concaveNewellCharCount Q kj N0 x t s₀ ≤ concaveNewellCharCount Q kj N0 x t s) :
    concaveNewellVariationalCount Q kj N0 x t = concaveNewellCharCount Q kj N0 x t s₀ := by
  have hne : { y : ℝ | ∃ s < t, y = concaveNewellCharCount Q kj N0 x t s }.Nonempty :=
    ⟨concaveNewellCharCount Q kj N0 x t s₀, s₀, hs₀, rfl⟩
  have hbdd : BddBelow { y : ℝ | ∃ s < t, y = concaveNewellCharCount Q kj N0 x t s } :=
    ⟨concaveNewellCharCount Q kj N0 x t s₀, fun _ ⟨s, hs, h⟩ ↦ h ▸ hmin s hs⟩
  exact le_antisymm (csInf_le hbdd ⟨s₀, hs₀, rfl⟩)
    (le_csInf hne fun _ ⟨s, hs, h⟩ ↦ h ▸ hmin s hs)

/-- Spatial and temporal partial derivatives of the general concave Newell-Lax-Hopf variational
count `N(x, t)` (`Reliability_KinematicFlow.tex:154-157`) at any
differentiability point attained by `s₀ < t`. -/
theorem lemma_2_1_concave_derivs_of_differentiable (D : FundamentalDiagramData)
    {N0 kInv : ℝ → ℝ} {x t s₀ : ℝ} (hs₀ : s₀ < t)
    (hkCont : ContinuousAt kInv (x / (t - s₀)))
    (hkProp : ∀ᶠ w in 𝓝 (x / (t - s₀)),
      kInv w ∈ Set.Ioo (0 : ℝ) D.kj ∧ HasDerivAt D.q w (kInv w))
    (hatt : concaveNewellVariationalCount D.q D.kj N0 x t =
      concaveNewellCharCount D.q D.kj N0 x t s₀)
    (hbdd : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      BddBelow { y : ℝ | ∃ s < p.2, y = concaveNewellCharCount D.q D.kj N0 p.1 p.2 s })
    (hdx : DifferentiableAt ℝ (fun x' ↦ concaveNewellVariationalCount D.q D.kj N0 x' t) x)
    (hdt : DifferentiableAt ℝ (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x t') t) :
    HasDerivAt (fun x' ↦ concaveNewellVariationalCount D.q D.kj N0 x' t)
        (-kInv (x / (t - s₀))) x ∧
      HasDerivAt (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x t')
        (D.q (kInv (x / (t - s₀)))) t := by
  have hbdd_x := ((continuous_id.prodMk continuous_const).tendsto x).eventually hbdd
  have hbdd_t := ((continuous_const.prodMk continuous_id).tendsto t).eventually hbdd
  have hmin_x : IsLocalMin (fun x' ↦ concaveNewellCharCount D.q D.kj N0 x' t s₀ -
      concaveNewellVariationalCount D.q D.kj N0 x' t) x := by
    refine Filter.Eventually.mono hbdd_x fun x' hx' ↦ ?_
    change concaveNewellCharCount D.q D.kj N0 x t s₀ -
        concaveNewellVariationalCount D.q D.kj N0 x t ≤
      concaveNewellCharCount D.q D.kj N0 x' t s₀ -
        concaveNewellVariationalCount D.q D.kj N0 x' t
    rw [hatt, sub_self]
    exact sub_nonneg.mpr (lemma_2_1_concave_variational_le hx' hs₀)
  have hmin_t : IsLocalMin (fun t' ↦ concaveNewellCharCount D.q D.kj N0 x t' s₀ -
      concaveNewellVariationalCount D.q D.kj N0 x t') t := by
    refine Filter.Eventually.mono (hbdd_t.and (isOpen_Ioi.mem_nhds hs₀)) fun t' ht' ↦ ?_
    change concaveNewellCharCount D.q D.kj N0 x t s₀ -
        concaveNewellVariationalCount D.q D.kj N0 x t ≤
      concaveNewellCharCount D.q D.kj N0 x t' s₀ -
        concaveNewellVariationalCount D.q D.kj N0 x t'
    rw [hatt, sub_self]
    exact sub_nonneg.mpr (lemma_2_1_concave_variational_le ht'.1 ht'.2)
  have hx0 := hmin_x.hasDerivAt_eq_zero
    ((concaveNewellCharCount_hasDerivAt_x (N0 := N0) D.hk.concaveOn hs₀ hkCont hkProp).sub
      hdx.hasDerivAt)
  have ht0 := hmin_t.hasDerivAt_eq_zero
    ((concaveNewellCharCount_hasDerivAt_t (N0 := N0) D.hk.concaveOn hs₀ hkCont hkProp).sub
      hdt.hasDerivAt)
  exact ⟨(show deriv (fun x' ↦ concaveNewellVariationalCount D.q D.kj N0 x' t) x =
      -kInv (x / (t - s₀)) by linarith) ▸ hdx.hasDerivAt,
    (show deriv (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x t') t =
      D.q (kInv (x / (t - s₀))) by linarith) ▸ hdt.hasDerivAt⟩

/-- General concave integral conservation law (Eq. (1),
`Reliability_KinematicFlow.tex:78-81`) for Lemma 2.1 (lines 154-157). -/
theorem lemma_2_1_concave_integral_conservation (D : FundamentalDiagramData)
    {N0 : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {kInv₁ kInv₂ : ℝ → ℝ} {x₁ x₂ t s₁ s₂ : ℝ}
    (hx : x₁ ≤ x₂)
    (hs₁ : s₁ < t) (hkCont₁ : ContinuousAt kInv₁ (x₁ / (t - s₁)))
    (hkProp₁ : ∀ᶠ w in 𝓝 (x₁ / (t - s₁)),
      kInv₁ w ∈ Set.Ioo (0 : ℝ) D.kj ∧ HasDerivAt D.q w (kInv₁ w))
    (hs₂ : s₂ < t) (hkCont₂ : ContinuousAt kInv₂ (x₂ / (t - s₂)))
    (hkProp₂ : ∀ᶠ w in 𝓝 (x₂ / (t - s₂)),
      kInv₂ w ∈ Set.Ioo (0 : ℝ) D.kj ∧ HasDerivAt D.q w (kInv₂ w))
    (hspatial : ∀ᶠ t' in 𝓝 t,
      (∀ x' ∈ Set.Icc x₁ x₂,
        HasDerivAt (fun y ↦ concaveNewellVariationalCount D.q D.kj N0 y t') (-k t' x') x') ∧
        ContinuousOn (k t') (Set.Icc x₁ x₂))
    (hatt₁ : concaveNewellVariationalCount D.q D.kj N0 x₁ t =
      concaveNewellCharCount D.q D.kj N0 x₁ t s₁)
    (hatt₂ : concaveNewellVariationalCount D.q D.kj N0 x₂ t =
      concaveNewellCharCount D.q D.kj N0 x₂ t s₂)
    (hbdd₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₁, t),
      BddBelow { y : ℝ | ∃ s < p.2, y = concaveNewellCharCount D.q D.kj N0 p.1 p.2 s })
    (hbdd₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (x₂, t),
      BddBelow { y : ℝ | ∃ s < p.2, y = concaveNewellCharCount D.q D.kj N0 p.1 p.2 s })
    (hdt₁ : DifferentiableAt ℝ (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x₁ t') t)
    (hdt₂ : DifferentiableAt ℝ (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x₂ t') t) :
    HasDerivAt (fun t' ↦ ∫ x' in x₁..x₂, k t' x') (-(D.q (k t x₂) - D.q (k t x₁))) t ∧
      k t x₁ = kInv₁ (x₁ / (t - s₁)) ∧
      k t x₂ = kInv₂ (x₂ / (t - s₂)) := by
  have hsp_t := hspatial.self_of_nhds
  have hdx₁_k := hsp_t.1 x₁ (Set.left_mem_Icc.mpr hx)
  have hdx₂_k := hsp_t.1 x₂ (Set.right_mem_Icc.mpr hx)
  obtain ⟨hdx₁_c, hdt₁_c⟩ := lemma_2_1_concave_derivs_of_differentiable D hs₁ hkCont₁ hkProp₁
    hatt₁ hbdd₁ hdx₁_k.differentiableAt hdt₁
  obtain ⟨hdx₂_c, hdt₂_c⟩ := lemma_2_1_concave_derivs_of_differentiable D hs₂ hkCont₂ hkProp₂
    hatt₂ hbdd₂ hdx₂_k.differentiableAt hdt₂
  have hk₁ : k t x₁ = kInv₁ (x₁ / (t - s₁)) := by have := hdx₁_k.unique hdx₁_c; linarith
  have hk₂ : k t x₂ = kInv₂ (x₂ / (t - s₂)) := by have := hdx₂_k.unique hdx₂_c; linarith
  have hdiff_t : HasDerivAt (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x₁ t' -
        concaveNewellVariationalCount D.q D.kj N0 x₂ t')
      (-(D.q (k t x₂) - D.q (k t x₁))) t := by
    have hval : D.q (kInv₁ (x₁ / (t - s₁))) - D.q (kInv₂ (x₂ / (t - s₂))) =
        -(D.q (k t x₂) - D.q (k t x₁)) := by rw [hk₁, hk₂]; ring
    exact hval ▸ hdt₁_c.sub hdt₂_c
  have hev_int : (fun t' ↦ ∫ x' in x₁..x₂, k t' x') =ᶠ[𝓝 t]
      fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x₁ t' -
        concaveNewellVariationalCount D.q D.kj N0 x₂ t' := by
    filter_upwards [hspatial] with t' ht'
    have hu : Set.uIcc x₁ x₂ = Set.Icc x₁ x₂ := Set.uIcc_of_le hx
    have hder : ∀ x' ∈ Set.uIcc x₁ x₂,
        HasDerivAt (fun y ↦ -concaveNewellVariationalCount D.q D.kj N0 y t') (k t' x') x' := by
      intro x' hx'
      rw [hu] at hx'
      have hfn := (ht'.1 x' hx').fun_neg
      rw [neg_neg] at hfn
      exact hfn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hu ▸ ht'.2).intervalIntegrable]
    ring
  exact ⟨hdiff_t.congr_of_eventuallyEq hev_int, hk₁, hk₂⟩

/-- General concave differential conservation law (Eqs. (2)-(4),
`Reliability_KinematicFlow.tex:88-107`) for Lemma 2.1: if `N(x, t)` is
`C²` on `Ω ×ˢ I` and locally attained with `C⁰` inverse wave-speed derivative `kInv`, then
`k t x = -∂N/∂x(x, t)` is a classical conservation solution for `D.q` on `I × Ω`. -/
theorem lemma_2_1_concave_classical_conservation (D : FundamentalDiagramData)
    {N0 : ℝ → ℝ} {k : ℝ → ℝ → ℝ} {I Ω : Set ℝ}
    (hI : IsOpen I) (hΩ : IsOpen Ω)
    (hN : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ ↦ concaveNewellVariationalCount D.q D.kj N0 q.1 q.2) (Ω ×ˢ I))
    (hbdd : ∀ t ∈ I, ∀ x ∈ Ω,
      BddBelow { y : ℝ | ∃ s < t, y = concaveNewellCharCount D.q D.kj N0 x t s })
    (hatt : ∀ t ∈ I, ∀ x ∈ Ω,
      ∃ (s₀ : ℝ) (kInv : ℝ → ℝ), s₀ < t ∧
        ContinuousAt kInv (x / (t - s₀)) ∧
        (∀ᶠ w in 𝓝 (x / (t - s₀)),
          kInv w ∈ Set.Ioo (0 : ℝ) D.kj ∧ HasDerivAt D.q w (kInv w)) ∧
        concaveNewellVariationalCount D.q D.kj N0 x t =
          concaveNewellCharCount D.q D.kj N0 x t s₀)
    (hk : ∀ t ∈ I, ∀ x ∈ Ω,
      HasDerivAt (fun y ↦ concaveNewellVariationalCount D.q D.kj N0 y t) (-k t x) x) :
    TauCeti.PDE.IsClassicalConservationSolution D.q I Ω (fun p ↦ k p.1 p.2) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ concaveNewellVariationalCount D.q D.kj N0 p.2 p.1
  have hF_on : ContDiffOn ℝ 2 F (I ×ˢ Ω) :=
    hN.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨hp.2, hp.1⟩
  have hpart : ∀ t' ∈ I, ∀ x' ∈ Ω,
      fderiv ℝ F (t', x') (0, 1) = -k t' x' ∧
        fderiv ℝ F (t', x') (1, 0) = D.q (k t' x') := by
    intro t' ht' x' hx'
    have hF_at := hF_on.contDiffAt ((hI.prod hΩ).mem_nhds (Set.mk_mem_prod ht' hx'))
    have hDF := (hF_at.differentiableAt (by simp)).hasFDerivAt
    have hslice_x := hDF.comp_hasDerivAt x' ((hasDerivAt_const x' t').prodMk (hasDerivAt_id x'))
    have hslice_t := hDF.comp_hasDerivAt t' ((hasDerivAt_id t').prodMk (hasDerivAt_const t' x'))
    obtain ⟨s₀, kInv, hs₀, hkCont, hkProp, hatt₀⟩ := hatt t' ht' x' hx'
    have hbdd_at : ∀ᶠ q : ℝ × ℝ in 𝓝 (x', t'),
        BddBelow { y : ℝ | ∃ s < q.2, y = concaveNewellCharCount D.q D.kj N0 q.1 q.2 s } :=
      Filter.eventually_of_mem ((hΩ.prod hI).mem_nhds (Set.mk_mem_prod hx' ht'))
        fun q hq ↦ hbdd q.2 hq.2 q.1 hq.1
    obtain ⟨hdx_c, hdt_c⟩ := lemma_2_1_concave_derivs_of_differentiable D hs₀ hkCont hkProp
      hatt₀ hbdd_at hslice_x.differentiableAt hslice_t.differentiableAt
    have hk_eq : k t' x' = kInv (x' / (t' - s₀)) := by
      have := (hk t' ht' x' hx').unique hdx_c; linarith
    exact ⟨hslice_x.unique (hk t' ht' x' hx'),
      (hslice_t.unique hdt_c).trans (by rw [hk_eq])⟩
  rw [TauCeti.PDE.isClassicalConservationSolution_iff]
  intro t ht x hx
  have hF_at := hF_on.contDiffAt ((hI.prod hΩ).mem_nhds (Set.mk_mem_prod ht hx))
  have hsymm : fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0) :=
    (hF_at.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hDF_fderiv := ((hF_at.fderiv_right
    (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiableAt (by simp)).hasFDerivAt
  have hkt_raw : HasDerivAt (fun s ↦ fderiv ℝ F (s, x) (0, 1))
      (fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1)) t := by
    have hclm := hDF_fderiv.clm_apply (hasFDerivAt_const (0, 1) (t, x))
    have hc := hclm.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
    refine hc.congr_deriv ?_
    simp [ContinuousLinearMap.flip_apply]
  have hkt : HasDerivAt (fun s ↦ k s x) (-(fderiv ℝ (fderiv ℝ F) (t, x) (1, 0) (0, 1))) t := by
    refine hkt_raw.fun_neg.congr_of_eventuallyEq ?_
    filter_upwards [hI.mem_nhds ht] with s hs
    rw [(hpart s hs x hx).1, neg_neg]
  have hqx_raw : HasDerivAt (fun y ↦ fderiv ℝ F (t, y) (1, 0))
      (fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0)) x := by
    have hclm := hDF_fderiv.clm_apply (hasFDerivAt_const (1, 0) (t, x))
    have hc := hclm.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id' x))
    refine hc.congr_deriv ?_
    simp [ContinuousLinearMap.flip_apply]
  have hqx : HasDerivAt (fun y ↦ D.q (k t y)) (fderiv ℝ (fderiv ℝ F) (t, x) (0, 1) (1, 0)) x :=
    hqx_raw.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦ (hpart t ht y hy).2.symm)
  refine ⟨hkt.differentiableAt, hqx.differentiableAt, ?_⟩
  rw [hkt.deriv, hqx.deriv, hsymm]
  ring

/-! ## Non-Unit Greenshields Rarefaction Witness -/

private lemma greenshields23_legendreFlux_of_nonneg {w : ℝ} (hw : 0 ≤ w) :
    concaveLegendreFlux (TrafficNetwork.greenshieldsFlux 2 3) 3 w =
      if w ≤ 2 then (3 / 8 : ℝ) * (2 - w) ^ 2 else 0 := by
  let S : Set ℝ :=
    { y : ℝ | ∃ k ∈ Set.Icc (0 : ℝ) 3, y = TrafficNetwork.greenshieldsFlux 2 3 k - w * k }
  have hne : S.Nonempty := ⟨0, 0, ⟨le_rfl, by norm_num⟩, by simp⟩
  have hbdd : BddAbove S := by
    refine ⟨6 + |w| * 3, fun y ⟨k, hk, h⟩ ↦ ?_⟩
    rw [h, TrafficNetwork.greenshieldsFlux_apply]
    have h1 : 2 * k * (1 - k / 3) ≤ 6 := by nlinarith [hk.1, hk.2]
    have h2 : -w * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hw) hk.1
    linarith [mul_nonneg (abs_nonneg w) (by norm_num : (0 : ℝ) ≤ 3)]
  rw [concaveLegendreFlux_apply]
  split_ifs with hw2
  · refine le_antisymm (csSup_le hne fun y ⟨k, _, h⟩ ↦ ?_) (le_csSup hbdd
      ⟨(3 / 4 : ℝ) * (2 - w), ⟨by linarith, by linarith⟩,
        by simp [TrafficNetwork.greenshieldsFlux_apply]; ring⟩)
    rw [h, TrafficNetwork.greenshieldsFlux_apply]
    linarith [show (0 : ℝ) ≤ (2 / 3 : ℝ) * (k - (3 / 4 : ℝ) * (2 - w)) ^ 2 by positivity]
  · push Not at hw2
    refine le_antisymm (csSup_le hne fun y ⟨k, hk, h⟩ ↦ ?_)
      (le_csSup hbdd ⟨0, ⟨le_rfl, by norm_num⟩, by simp⟩)
    rw [h, TrafficNetwork.greenshieldsFlux_apply]
    nlinarith [hk.1, hk.2]

private lemma greenshields23_rarefaction_min {x t s : ℝ} (hx : 0 < x) (hxt : x < 2 * t)
    (hs : s < t) :
    concaveNewellCharCount (TrafficNetwork.greenshieldsFlux 2 3) 3
        (fun r ↦ if r ≤ 0 then 0 else (3 / 2 : ℝ) * r) x t 0 ≤
      concaveNewellCharCount (TrafficNetwork.greenshieldsFlux 2 3) 3
        (fun r ↦ if r ≤ 0 then 0 else (3 / 2 : ℝ) * r) x t s := by
  have ht : 0 < t := by linarith
  have hts : 0 < t - s := sub_pos.mpr hs
  have hw0_le : x / t ≤ 2 := (div_le_iff₀ ht).mpr (by linarith)
  rw [concaveNewellCharCount_apply, concaveNewellCharCount_apply, sub_zero,
    ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), zero_add,
    greenshields23_legendreFlux_of_nonneg (div_pos hx ht).le,
    ite_eq_left_iff.mpr (fun h ↦ absurd hw0_le h),
    greenshields23_legendreFlux_of_nonneg (div_pos hx hts).le]
  by_cases hs0 : s ≤ 0
  · have hws_le : x / (t - s) ≤ 2 := (div_le_iff₀ hts).mpr (by linarith)
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs0 h), zero_add,
      ite_eq_left_iff.mpr (fun h ↦ absurd hws_le h)]
    have hdiff : (t - s) * ((3 / 8 : ℝ) * (2 - x / (t - s)) ^ 2) -
        t * ((3 / 8 : ℝ) * (2 - x / t) ^ 2) =
        3 * (-s) * (4 * (t - s) * t - x ^ 2) / (8 * (t - s) * t) := by
      field_simp [ht.ne', hts.ne']; ring
    have hnum : 0 ≤ 3 * (-s) * (4 * (t - s) * t - x ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (neg_nonneg.mpr hs0))
        (sub_nonneg.mpr (by nlinarith : x ^ 2 < 4 * (t - s) * t).le)
    linarith [div_nonneg hnum (by positivity : 0 ≤ 8 * (t - s) * t)]
  · push Not at hs0
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hs0))]
    split_ifs with hws_le
    · have hdiff : (3 / 2 : ℝ) * s + (t - s) * ((3 / 8 : ℝ) * (2 - x / (t - s)) ^ 2) -
          t * ((3 / 8 : ℝ) * (2 - x / t) ^ 2) = 3 * s * x ^ 2 / (8 * (t - s) * t) := by
        field_simp [ht.ne', hts.ne']; ring
      linarith [show 0 ≤ 3 * s * x ^ 2 / (8 * (t - s) * t) by positivity]
    · push Not at hws_le
      rw [mul_zero, add_zero]
      have hxt_lt : t - x / 2 < s := by have := (lt_div_iff₀ hts).mp hws_le; linarith
      have h1 : t * ((3 / 8 : ℝ) * (2 - x / t) ^ 2) = 3 * (2 * t - x) ^ 2 / (8 * t) := by
        field_simp [ht.ne']
      have h2 : 3 * (2 * t - x) ^ 2 / (8 * t) ≤ (3 / 2 : ℝ) * (t - x / 2) := by
        rw [div_le_iff₀ (by positivity : 0 < 8 * t)]; nlinarith
      linarith

/-- Non-unit Greenshields rarefaction witness for general concave Lemma 2.1 (`kj = 3`,
free-flow speed `u_max = 2`, `l = 2`, `q_max = 3 / 2`, `q_bn = 1`), verifying `D.kj ≠ 1`,
`D.l ≠ 1`, `D.qMax = 3 / 2`, classical PDE conservation on `(1, ∞) × (0, 2)`, and Eq. (1) on
`[1 / 2, 3 / 2]` at `t = 2` with `q₁ ≠ q₂`. -/
theorem lemma_2_1_concave_witness :
    let D : FundamentalDiagramData :=
      { kj := 3
        q := TrafficNetwork.greenshieldsFlux 2 3
        hk := isConcaveDiagramFlux_of_isConcaveTrafficFlux
          (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux (by norm_num) (by norm_num))
        l := 2
        hl := by norm_num
        qbn := 1
        hqbn := zero_lt_one }
    ∃ (N0 : ℝ → ℝ) (k : ℝ → ℝ → ℝ) (q₁ q₂ : ℝ),
      D.kj ≠ 1 ∧
      D.l ≠ 1 ∧
      D.qMax = 3 / 2 ∧
      Monotone N0 ∧
      (∀ t ∈ Set.Ioi (1 : ℝ), ∀ x ∈ Set.Ioo (0 : ℝ) 2,
        k t x ∈ Set.Ioo (0 : ℝ) D.kCrit ∧
          concaveNewellVariationalCount D.q D.kj N0 x t =
            concaveNewellCharCount D.q D.kj N0 x t 0 ∧
          concaveNewellVariationalCount D.q D.kj N0 x t = 3 * (2 * t - x) ^ 2 / (8 * t)) ∧
      TauCeti.PDE.IsClassicalConservationSolution D.q
        (Set.Ioi 1) (Set.Ioo 0 2) (fun p ↦ k p.1 p.2) ∧
      HasDerivAt (fun t' ↦ ∫ x' in (1 / 2 : ℝ)..(3 / 2 : ℝ), k t' x') (-(q₂ - q₁)) 2 ∧
      q₁ = D.q (k 2 (1 / 2)) ∧
      q₂ = D.q (k 2 (3 / 2)) ∧
      q₁ ≠ q₂ := by
  intro D
  let N0 : ℝ → ℝ := fun s ↦ if s ≤ 0 then 0 else (3 / 2 : ℝ) * s
  let k : ℝ → ℝ → ℝ := fun t x ↦ (3 / 2 : ℝ) * (1 - x / (2 * t))
  let kInv : ℝ → ℝ := fun w ↦ (3 / 2 : ℝ) * (1 - w / 2)
  let q₁ : ℝ := D.q (k 2 (1 / 2))
  let q₂ : ℝ := D.q (k 2 (3 / 2))
  have hkCrit : D.kCrit = 3 / 2 := by
    rw [D.kCrit_eq_fluxMaximizer
      (TrafficNetwork.isConcaveTrafficFlux_greenshieldsFlux (by norm_num) (by norm_num))]
    exact TrafficNetwork.fluxMaximizer_greenshieldsFlux (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) < 3)
  have hqMax : D.qMax = 3 / 2 := by
    rw [FundamentalDiagramData.qMax_def, hkCrit]; simp [D, TrafficNetwork.greenshieldsFlux_apply]
    norm_num
  have hN0_mono : Monotone N0 := fun a b hab ↦ by simp only [N0]; split_ifs <;> linarith
  have hbdd_all : ∀ x' t',
      BddBelow { y : ℝ | ∃ s < t', y = concaveNewellCharCount D.q D.kj N0 x' t' s } := by
    intro x' t'
    refine ⟨0, fun y ⟨s, hs, h⟩ ↦ ?_⟩
    rw [h, concaveNewellCharCount_apply]
    have hN0_nn : 0 ≤ N0 s := by simp only [N0]; split_ifs <;> linarith
    have hbdd' : BddAbove { z : ℝ | ∃ r ∈ Set.Icc (0 : ℝ) D.kj,
        z = D.q r - (x' / (t' - s)) * r } := by
      refine ⟨6 + |x' / (t' - s)| * 3, fun z ⟨r, hr, hz⟩ ↦ ?_⟩
      rw [hz]; simp only [D, TrafficNetwork.greenshieldsFlux_apply] at hr ⊢
      have h1 : 2 * r * (1 - r / 3) ≤ 6 := by nlinarith [hr.1, hr.2]
      have h2 : -(x' / (t' - s)) * r ≤ |x' / (t' - s)| * 3 := by
        calc -(x' / (t' - s)) * r ≤ |-(x' / (t' - s)) * r| := le_abs_self _
          _ = |x' / (t' - s)| * |r| := by rw [abs_mul, abs_neg]
          _ ≤ |x' / (t' - s)| * 3 :=
              mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hr.1]; exact hr.2) (abs_nonneg _)
      linarith
    have hR_nn : 0 ≤ concaveLegendreFlux D.q D.kj (x' / (t' - s)) :=
      le_csSup hbdd' ⟨0, ⟨le_rfl, by simp [D]⟩, by simp [D, TrafficNetwork.greenshieldsFlux_apply]⟩
    exact add_nonneg hN0_nn (mul_nonneg (sub_pos.mpr hs).le hR_nn)
  have hatt_pt : ∀ {t' x' : ℝ}, 0 < x' → x' < 2 * t' →
      concaveNewellVariationalCount D.q D.kj N0 x' t' =
          concaveNewellCharCount D.q D.kj N0 x' t' 0 ∧
        concaveNewellVariationalCount D.q D.kj N0 x' t' = 3 * (2 * t' - x') ^ 2 / (8 * t') := by
    intro t' x' hx' hxt'
    have ht' : 0 < t' := by linarith
    have hatt0 := lemma_2_1_concave_characteristic_attains ht'
      (fun s hs ↦ greenshields23_rarefaction_min hx' hxt' hs)
    have hval : concaveNewellCharCount D.q D.kj N0 x' t' 0 = 3 * (2 * t' - x') ^ 2 / (8 * t') := by
      rw [concaveNewellCharCount_apply, sub_zero]
      simp only [N0, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), zero_add, D]
      rw [greenshields23_legendreFlux_of_nonneg (div_pos hx' ht').le,
        ite_eq_left_iff.mpr fun h ↦ absurd ((div_le_iff₀ ht').mpr (by linarith)) h]
      field_simp [ht'.ne']
    exact ⟨hatt0, hatt0.trans hval⟩
  have hk_deriv : ∀ t' ∈ Set.Ioi (1 : ℝ), ∀ x' ∈ Set.Ioo (0 : ℝ) 2,
      HasDerivAt (fun y ↦ concaveNewellVariationalCount D.q D.kj N0 y t') (-k t' x') x' := by
    intro t' ht' x' hx'
    have ht1 : 1 < t' := Set.mem_Ioi.mp ht'
    have ht0 : 0 < t' := zero_lt_one.trans ht1
    have hpoly : HasDerivAt (fun y : ℝ ↦ 3 * (2 * t' - y) ^ 2 / (8 * t')) (-k t' x') x' := by
      have hsub := (hasDerivAt_const x' (2 * t')).fun_sub (hasDerivAt_id x')
      have hsq := (hasDerivAt_pow 2 (2 * t' - x')).comp x' hsub
      have hmul := (hsq.const_mul 3).div_const (8 * t')
      have hder : 3 * ((2 : ℝ) * (2 * t' - x') ^ (2 - 1) * (0 - 1)) / (8 * t') = -k t' x' := by
        dsimp [k]; field_simp [ht0.ne']; ring
      exact hder ▸ hmul
    exact hpoly.congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx')
      fun y hy ↦ (hatt_pt hy.1 (by linarith [hy.2, ht1])).2)
  have hN_c2 : ContDiffOn ℝ 2
      (fun q : ℝ × ℝ ↦ concaveNewellVariationalCount D.q D.kj N0 q.1 q.2)
      (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioi (1 : ℝ)) := by
    have hnum : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (3 : ℝ) * (2 * q.2 - q.1) ^ 2)
        (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioi (1 : ℝ)) :=
      (contDiff_const.mul (((contDiff_const.mul contDiff_snd).sub contDiff_fst).pow 2)).contDiffOn
    have hden : ContDiffOn ℝ 2 (fun q : ℝ × ℝ ↦ (8 : ℝ) * q.2)
        (Set.Ioo (0 : ℝ) 2 ×ˢ Set.Ioi (1 : ℝ)) :=
      (contDiff_const.mul contDiff_snd).contDiffOn
    have hdiv := hnum.div hden fun q hq ↦ mul_ne_zero (by norm_num)
      (by linarith [Set.mem_Ioi.mp hq.2])
    exact hdiv.congr fun q hq ↦ (hatt_pt hq.1.1 (by linarith [hq.1.2, Set.mem_Ioi.mp hq.2])).2
  have hkInv_nhds : ∀ {t' x' : ℝ}, 1 < t' → x' ∈ Set.Ioo (0 : ℝ) 2 →
      ContinuousAt kInv (x' / t') ∧
        ∀ᶠ w in 𝓝 (x' / t'), kInv w ∈ Set.Ioo (0 : ℝ) D.kj ∧ HasDerivAt D.q w (kInv w) := by
    intro t' x' ht' hx'
    have hw_mem : x' / t' ∈ Set.Ioo (0 : ℝ) 2 :=
      ⟨div_pos hx'.1 (zero_lt_one.trans ht'),
        (div_lt_iff₀ (zero_lt_one.trans ht')).mpr (by linarith [hx'.2])⟩
    refine ⟨by fun_prop, Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hw_mem) fun w hw ↦ ?_⟩
    refine ⟨⟨by dsimp [kInv]; linarith [hw.2], by dsimp [kInv, D]; linarith [hw.1]⟩, ?_⟩
    have hfn : D.q = fun r : ℝ ↦ 2 * r - (2 / 3 : ℝ) * r ^ 2 := by
      ext r; simp only [D, TrafficNetwork.greenshieldsFlux_apply]; ring
    rw [hfn]
    have hd := ((hasDerivAt_id' (kInv w)).const_mul 2).fun_sub
      ((hasDerivAt_pow 2 (kInv w)).const_mul (2 / 3 : ℝ))
    have hder : 2 * 1 - (2 / 3 : ℝ) * ((2 : ℝ) * kInv w ^ (2 - 1)) = w := by dsimp [kInv]; ring
    exact hd.congr_deriv hder
  have hclass : TauCeti.PDE.IsClassicalConservationSolution D.q
      (Set.Ioi 1) (Set.Ioo 0 2) (fun p ↦ k p.1 p.2) :=
    lemma_2_1_concave_classical_conservation D isOpen_Ioi isOpen_Ioo hN_c2
      (fun t _ x _ ↦ hbdd_all x t)
      (fun t ht x hx ↦ ⟨0, kInv, zero_lt_one.trans (Set.mem_Ioi.mp ht),
        by simpa only [sub_zero] using (hkInv_nhds (Set.mem_Ioi.mp ht) hx).1,
        by simpa only [sub_zero] using (hkInv_nhds (Set.mem_Ioi.mp ht) hx).2,
        (hatt_pt hx.1 (by linarith [hx.2, Set.mem_Ioi.mp ht])).1⟩)
      hk_deriv
  have hint_t : HasDerivAt (fun t' ↦ ∫ x' in (1 / 2 : ℝ)..(3 / 2 : ℝ), k t' x')
      (-(q₂ - q₁)) 2 := by
    have hspatial : ∀ᶠ t' in 𝓝 (2 : ℝ),
        (∀ x' ∈ Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ),
          HasDerivAt (fun y ↦ concaveNewellVariationalCount D.q D.kj N0 y t') (-k t' x') x') ∧
          ContinuousOn (k t') (Set.Icc (1 / 2 : ℝ) (3 / 2 : ℝ)) := by
      filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2)] with t' ht'
      refine ⟨fun x' hx' ↦ hk_deriv t' ht' x' ⟨by linarith [hx'.1], by linarith [hx'.2]⟩, ?_⟩
      exact continuousOn_const.mul (continuousOn_const.sub (continuousOn_id.div_const (2 * t')))
    have hdt_at : ∀ x' ∈ Set.Ioo (0 : ℝ) 2,
        DifferentiableAt ℝ (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x' t') 2 := by
      intro x' hx'
      have hev : (fun t' ↦ concaveNewellVariationalCount D.q D.kj N0 x' t') =ᶠ[𝓝 (2 : ℝ)]
          fun t' ↦ 3 * (2 * t' - x') ^ 2 / (8 * t') :=
        Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by norm_num : (1 : ℝ) < 2))
          fun t' ht' ↦ (hatt_pt hx'.1 (by linarith [hx'.2, Set.mem_Ioi.mp ht'])).2
      refine DifferentiableAt.congr_of_eventuallyEq ?_ hev
      fun_prop (disch := norm_num)
    have h1 := hkInv_nhds (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 2)
    have h2 := hkInv_nhds (by norm_num : (1 : ℝ) < 2) (by norm_num : (3 / 2 : ℝ) ∈ Set.Ioo 0 2)
    have hcons := lemma_2_1_concave_integral_conservation D (N0 := N0) (k := k)
      (by norm_num : (1 / 2 : ℝ) ≤ 3 / 2)
      (by norm_num : (0 : ℝ) < 2) (by simpa only [sub_zero] using h1.1)
      (by simpa only [sub_zero] using h1.2)
      (by norm_num : (0 : ℝ) < 2) (by simpa only [sub_zero] using h2.1)
      (by simpa only [sub_zero] using h2.2)
      hspatial (hatt_pt (by norm_num) (by norm_num)).1 (hatt_pt (by norm_num) (by norm_num)).1
      (Eventually.of_forall fun p ↦ hbdd_all p.1 p.2)
      (Eventually.of_forall fun p ↦ hbdd_all p.1 p.2)
      (hdt_at (1 / 2) (by norm_num)) (hdt_at (3 / 2) (by norm_num))
    simpa only [q₁, q₂] using hcons.1
  refine ⟨N0, k, q₁, q₂, by simp [D], by simp [D], hqMax, hN0_mono, fun t ht x hx ↦ ?_,
    hclass, hint_t, rfl, rfl, ?_⟩
  · have ht1 := Set.mem_Ioi.mp ht
    have h0 : 0 < x / (2 * t) := div_pos hx.1 (by linarith)
    have h1 : x / (2 * t) < 1 := (div_lt_one (by linarith)).mpr (by linarith [hx.2])
    exact ⟨⟨by dsimp [k]; linarith, by rw [hkCrit]; dsimp [k]; linarith⟩,
      hatt_pt hx.1 (by linarith [hx.2])⟩
  · simp only [q₁, q₂, k, D, TrafficNetwork.greenshieldsFlux_apply]; norm_num

end

end

end Papers.arxiv_2502_17359
