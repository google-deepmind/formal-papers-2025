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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2501_06975.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Data.EReal.BigOperators
import Mathlib.Data.List.TFAE
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Zorn
import Papers.arxiv_2501_06975.MultiMarginalCharacterization
import Papers.arxiv_2501_06975.MultiMarginalDuality
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Exposure of Coordinatewise Monotone Sets and Explicit Potential Construction

Formalization of the exposure statement in Proposition `multiconvex` (`MonotoneCurve.tex:564-565`),
Remark `constructiond` (`\eqref{potential3}`, `supp_monotone.tex:7-23`), and Remark `potential'`
(`supp_monotone.tex:184-191`) from *Monotone Curve Estimation via Convex Duality*
(`arXiv:2501.06975v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2501_06975.exists_isCConjugate_subset_zeroSetGamma`: exposure of any
  coordinatewise monotone set $\Gamma \subseteq \mathbb{R}^k$ inside $\Gamma_{\mathbf{f}}$ for a
  $c$-conjugate tuple $\mathbf{f} \in \mathcal{A}(\mathbb{R})^k$.
- `Papers.arxiv_2501_06975.potentialFromProj`, `potentialFromProj_def`,
  `potentialFromProj_apply`, `sum_potentialFromProj_eq_pairs`, `potentialFromProj_add_quadHalf`,
  `constructiond`: explicit integral potential construction from pairwise monotone projections.
- `Papers.arxiv_2501_06975.potential_proj_contDiff_deriv_bounds`: $C^1$ regularity and two-sided
  derivative bounds $1 / m_2 \le \Gamma_{ij}' \le m_2$ when $f_i \in \mathcal{C}_{\mathbf{m}}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_06975

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace InnerProductSpace

private lemma isProperLscConvex_fenchelConjugate_real {φ : ℝ → EReal}
    (hφ : IsProperLscConvex φ) :
    IsProperLscConvex (TauCeti.fenchelConjugate (innerₗ ℝ) φ) :=
  isProperLscConvex_iff.mpr
    ⟨TauCeti.isProper_fenchelConjugate_innerₗ hφ.isProper hφ.convex_epigraph
        hφ.lowerSemicontinuous,
      TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ φ,
      TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) φ⟩

private lemma hasDerivAt_quadHalf (s : ℝ) : HasDerivAt quadHalf s s := by
  have h : quadHalf = fun t : ℝ ↦ t ^ 2 / 2 := funext quadHalf_def
  rw [h]
  convert ((hasDerivAt_pow 2 s).div_const 2) using 1
  ring

/-! ### Part 3: Exposure of Any Coordinatewise Monotone Set (`Proposition \ref{multiconvex}`) -/

section Exposure

private lemma exists_isMaxCoordMonotone_superset {k : ℕ} {Γ : Set (EuclideanSpace ℝ (Fin k))}
    (hΓ : IsCoordMonotone Γ) :
    ∃ Γ' : Set (EuclideanSpace ℝ (Fin k)), IsMaxCoordMonotone Γ' ∧ Γ ⊆ Γ' := by
  let S : Set (Set (EuclideanSpace ℝ (Fin k))) := {Δ | IsCoordMonotone Δ}
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch _
    refine ⟨⋃₀ c, ?_, fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    change IsCoordMonotone (⋃₀ c)
    rw [isCoordMonotone_def]
    intro a ha b hb i j
    obtain ⟨Δ₁, hΔ₁, ha₁⟩ := Set.mem_sUnion.mp ha
    obtain ⟨Δ₂, hΔ₂, hb₂⟩ := Set.mem_sUnion.mp hb
    rcases hch.total hΔ₁ hΔ₂ with hsub | hsub
    · exact (isCoordMonotone_def Δ₂).mp (Set.mem_ofPred_eq.mp (hc hΔ₂)) a (hsub ha₁) b hb₂ i j
    · exact (isCoordMonotone_def Δ₁).mp (Set.mem_ofPred_eq.mp (hc hΔ₁)) a ha₁ b (hsub hb₂) i j
  obtain ⟨Γ', hsub, hmax⟩ := zorn_subset_nonempty S hchain Γ hΓ
  refine ⟨Γ', ?_, hsub⟩
  rw [isMaxCoordMonotone_def]
  exact ⟨hmax.prop, fun Δ hΔ hΓ'Δ ↦ Set.Subset.antisymm (hmax.le_of_ge hΔ hΓ'Δ) hΓ'Δ⟩

private lemma quad_upper_of_lipschitz_deriv {h γ : ℝ → ℝ}
    (hd : ∀ s : ℝ, HasDerivAt h (γ s) s) (hlip : LipschitzWith 1 γ) (s u : ℝ) :
    h u ≤ h s + γ s * (u - s) + (u - s) ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun t ↦ h s + γ s * (t - s) + (t - s) ^ 2 / 2 - h t
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (γ s + (t - s) - γ t) t := fun t ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ h s + γ s * (r - s)) (γ s) t := by
      simpa using (((hasDerivAt_id t).sub_const s).const_mul (γ s)).const_add (h s)
    have h2 : HasDerivAt (fun r : ℝ ↦ (r - s) ^ 2 / 2) (t - s) t := by
      have hp := (((hasDerivAt_id t).sub_const s).pow 2).div_const 2
      convert hp using 1
      · rfl
      · dsimp only [id_eq]; norm_num
    exact (h1.add h2).sub (hd t)
  have hφ_s : φ s = 0 := by simp [φ]
  have hφ_diff : Differentiable ℝ φ := fun t ↦ (hφ_deriv t).differentiableAt
  have hφ_nonneg : 0 ≤ φ u := by
    rcases le_total s u with hsu | hus
    · have hmono : MonotoneOn φ (Set.Ici s) :=
        monotoneOn_of_deriv_nonneg (convex_Ici s) hφ_diff.continuous.continuousOn
          hφ_diff.differentiableOn fun t ht ↦ by
            rw [(hφ_deriv t).deriv]
            have hlt : s < t := by simpa [interior_Ici] using ht
            have hd_le := hlip.dist_le_mul t s
            rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
              abs_of_pos (sub_pos.mpr hlt)] at hd_le
            linarith [(abs_le.mp hd_le).2]
      rw [← hφ_s]; exact hmono Set.self_mem_Ici hsu hsu
    · have hanti : AntitoneOn φ (Set.Iic s) :=
        antitoneOn_of_deriv_nonpos (convex_Iic s) hφ_diff.continuous.continuousOn
          hφ_diff.differentiableOn fun t ht ↦ by
            rw [(hφ_deriv t).deriv]
            have hlt : t < s := by simpa [interior_Iic] using ht
            have hd_le := hlip.dist_le_mul s t
            rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq,
              abs_of_pos (sub_pos.mpr hlt)] at hd_le
            linarith [(abs_le.mp hd_le).2]
      rw [← hφ_s]; exact hanti hus Set.self_mem_Iic hus
  dsimp only [φ] at hφ_nonneg; linarith

private lemma lsc_add_continuous_coe {g : ℝ → EReal} {c : ℝ → ℝ}
    (hg_bot : ∀ t, g t ≠ ⊥) (hg : LowerSemicontinuous g) (hc : Continuous c) :
    LowerSemicontinuous (fun t ↦ g t + (c t : EReal)) := by
  intro t r hr
  dsimp only at hr ⊢
  cases r using EReal.rec with
  | bot =>
      exact Filter.Eventually.of_forall fun t' ↦
        bot_lt_iff_ne_bot.mpr (EReal.add_ne_bot_iff.mpr ⟨hg_bot t', EReal.coe_ne_bot _⟩)
  | top => exact absurd hr not_top_lt
  | coe a =>
      cases hgt : g t using EReal.rec with
      | bot => exact absurd hgt (hg_bot t)
      | top =>
          let R : ℝ := a - c t + 1
          have ev1 : ∀ᶠ t' in 𝓝 t, (R : EReal) < g t' := by
            refine hg t R ?_
            change (R : EReal) < g t
            rw [hgt]; exact EReal.coe_lt_top _
          have ev2 : ∀ᶠ t' in 𝓝 t, c t - 1 < c t' :=
            (isOpen_lt continuous_const hc).mem_nhds (show c t - 1 < c t by linarith)
          refine (ev1.and ev2).mono fun t' ⟨ht1, ht2⟩ ↦ ?_
          change (a : EReal) < g t' + (c t' : EReal)
          have hlt : ((R + (c t - 1) : ℝ) : EReal) < g t' + (c t' : EReal) := by
            rw [EReal.coe_add]
            exact EReal.add_lt_add_of_lt_of_le ht1 (EReal.coe_le_coe_iff.mpr ht2.le)
              (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          rwa [show R + (c t - 1) = a by dsimp [R]; ring] at hlt
      | coe v =>
          have hr' : a < v + c t := by
            change (a : EReal) < g t + (c t : EReal) at hr
            rwa [hgt, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hr
          let δ : ℝ := (v + c t - a) / 2
          have ev1 : ∀ᶠ t' in 𝓝 t, ((v - δ : ℝ) : EReal) < g t' := by
            refine hg t (v - δ) ?_
            change ((v - δ : ℝ) : EReal) < g t
            rw [hgt, EReal.coe_lt_coe_iff]; dsimp [δ]; linarith
          have ev2 : ∀ᶠ t' in 𝓝 t, c t - δ < c t' :=
            (isOpen_lt continuous_const hc).mem_nhds (by dsimp [δ]; linarith)
          refine (ev1.and ev2).mono fun t' ⟨ht1, ht2⟩ ↦ ?_
          change (a : EReal) < g t' + (c t' : EReal)
          have hlt : (((v - δ) + (c t - δ) : ℝ) : EReal) < g t' + (c t' : EReal) := by
            rw [EReal.coe_add]
            exact EReal.add_lt_add_of_lt_of_le ht1 (EReal.coe_le_coe_iff.mpr ht2.le)
              (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
          rwa [show (v - δ) + (c t - δ) = a by dsimp [δ]; ring] at hlt

private lemma isProperLscConvex_conj_sub_quadHalf {h γ : ℝ → ℝ}
    (hd : ∀ s : ℝ, HasDerivAt h (γ s) s) (hmono : Monotone γ) (hlip : LipschitzWith 1 γ) :
    let g : ℝ → EReal := TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (h s : EReal))
    IsProperLscConvex (fun t ↦ g t + ((-quadHalf t : ℝ) : EReal)) := by
  intro g
  have hh_diff : Differentiable ℝ h := fun s ↦ (hd s).differentiableAt
  have hh_conv : ConvexOn ℝ Set.univ h := by
    refine MonotoneOn.convexOn_of_deriv convex_univ hh_diff.continuous.continuousOn
      hh_diff.differentiableOn ?_
    rw [show deriv h = γ from funext fun s ↦ (hd s).deriv]
    exact hmono.monotoneOn _
  have hh_plc := isProperLscConvex_coe hh_conv hh_diff.continuous
  have hg_plc := isProperLscConvex_fenchelConjugate_real hh_plc
  have hnegq_cont : Continuous (fun t : ℝ ↦ -quadHalf t) := by
    rw [show (fun t : ℝ ↦ -quadHalf t) = fun t ↦ -(t ^ 2 / 2) from funext fun t ↦ by
      rw [quadHalf_def]]
    exact ((continuous_id.pow 2).div_const 2).neg
  refine isProperLscConvex_iff.mpr
    ⟨?_, lsc_add_continuous_coe hg_plc.ne_bot hg_plc.lowerSemicontinuous hnegq_cont, ?_⟩
  · rw [TauCeti.isProper_iff]
    refine ⟨fun t ↦ EReal.add_ne_bot_iff.mpr ⟨hg_plc.ne_bot t, EReal.coe_ne_bot _⟩, ?_⟩
    obtain ⟨t₀, ht₀⟩ := hg_plc.exists_ne_top
    exact ⟨t₀, EReal.add_ne_top ht₀ (EReal.coe_ne_top _)⟩
  · intro p hp q hq α β hα hβ hαβ
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    have hgp_top : g p.1 ≠ ⊤ := fun ht ↦
      not_lt_of_ge (by rwa [ht, EReal.top_add_coe] at hp) (EReal.coe_lt_top _)
    have hgq_top : g q.1 ≠ ⊤ := fun ht ↦
      not_lt_of_ge (by rwa [ht, EReal.top_add_coe] at hq) (EReal.coe_lt_top _)
    set a₁ := (g p.1).toReal; set a₂ := (g q.1).toReal
    have ha₁ : g p.1 = (a₁ : EReal) := (EReal.coe_toReal hgp_top (hg_plc.ne_bot p.1)).symm
    have ha₂ : g q.1 = (a₂ : EReal) := (EReal.coe_toReal hgq_top (hg_plc.ne_bot q.1)).symm
    rw [ha₁, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp
    rw [ha₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hq
    set x := α * p.1 + β * q.1
    have hle_g : g x ≤
        ((α * p.2 + β * q.2 + quadHalf x : ℝ) : EReal) := by
      dsimp only [g]
      rw [TauCeti.fenchelConjugate_le_iff]
      intro s
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, ← EReal.coe_sub,
        EReal.coe_le_coe_iff]
      set s₁ := s + β * (p.1 - q.1)
      set s₂ := s - α * (p.1 - q.1)
      have hfy₁ : s₁ * p.1 - h s₁ ≤ a₁ := by
        have h1 := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun u ↦ (h u : EReal)) s₁ p.1
        change ((p.1 * s₁ : ℝ) : EReal) - (h s₁ : EReal) ≤ g p.1 at h1
        rw [ha₁, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1; linarith
      have hfy₂ : s₂ * q.1 - h s₂ ≤ a₂ := by
        have h2 := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) (fun u ↦ (h u : EReal)) s₂ q.1
        change ((q.1 * s₂ : ℝ) : EReal) - (h s₂ : EReal) ≤ g q.1 at h2
        rw [ha₂, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h2; linarith
      have hsm₁ := quad_upper_of_lipschitz_deriv hd hlip s s₁
      have hsm₂ := quad_upper_of_lipschitz_deriv hd hlip s s₂
      have hcomb_fy : α * (s₁ * p.1 - h s₁) + β * (s₂ * q.1 - h s₂) ≤ α * a₁ + β * a₂ := by
        nlinarith
      have hcomb_sm : α * h s₁ + β * h s₂ ≤
          h s + (α * β / 2) * (p.1 - q.1) ^ 2 := by
        have hlin : α * (s₁ - s) + β * (s₂ - s) = 0 := by dsimp [s₁, s₂]; ring
        have hsq : α * (s₁ - s) ^ 2 + β * (s₂ - s) ^ 2 = α * β * (p.1 - q.1) ^ 2 := by
          dsimp [s₁, s₂]
          have : α * β ^ 2 + β * α ^ 2 = α * β * (α + β) := by ring
          rw [show α * (s + β * (p.1 - q.1) - s) ^ 2 + β * (s - α * (p.1 - q.1) - s) ^ 2 =
              (α * β ^ 2 + β * α ^ 2) * (p.1 - q.1) ^ 2 by ring, this, hαβ, mul_one]
        have hconst : α * h s + β * h s = h s := by rw [← add_mul, hαβ, one_mul]
        nlinarith
      have hlin_id : α * (s₁ * p.1) + β * (s₂ * q.1) = s * x + α * β * (p.1 - q.1) ^ 2 := by
        dsimp [s₁, s₂, x]; ring
      have hquad_id : quadHalf x + (α * β / 2) * (p.1 - q.1) ^ 2 =
          α * quadHalf p.1 + β * quadHalf q.1 := by
        simp only [quadHalf_def, x]
        have h1 : (α * p.1 + β * q.1) ^ 2 + α * β * (p.1 - q.1) ^ 2 =
            (α + β) * (α * p.1 ^ 2 + β * q.1 ^ 2) := by ring
        rw [hαβ, one_mul] at h1
        linarith
      have hpq_le : α * a₁ + β * a₂ ≤
          α * p.2 + β * q.2 + (α * quadHalf p.1 + β * quadHalf q.1) := by nlinarith
      nlinarith
    have hadd := add_le_add hle_g (le_rfl : ((-quadHalf x : ℝ) : EReal) ≤ _)
    rw [← EReal.coe_add, show α * p.2 + β * q.2 + quadHalf x + -quadHalf x =
      α * p.2 + β * q.2 by ring] at hadd
    exact hadd

/-- **Last sentence of Proposition `multiconvex`** (`MonotoneCurve.tex:564-565`): for $k \ge 1$,
every coordinatewise monotone set $\Gamma \subseteq \mathbb{R}^k$ is contained in
$\Gamma_{\mathbf{f}}$ for some $c$-conjugate tuple $\mathbf{f} \in \mathcal{A}(\mathbb{R})^k$. -/
theorem exists_isCConjugate_subset_zeroSetGamma {k : ℕ} (hk : 1 ≤ k)
    {Γ : Set (EuclideanSpace ℝ (Fin k))} (hΓ : IsCoordMonotone Γ) :
    ∃ f : Fin k → ℝ → EReal, IsCConjugate f ∧ Γ ⊆ zeroSetGamma f := by
  obtain ⟨Γ', hΓ'_max, hΓ_sub⟩ := exists_isMaxCoordMonotone_superset hΓ
  obtain ⟨hΓ'_mono, hΓ'_diag⟩ := (isMaxCoordMonotone_iff_diagImage_eq_univ hk Γ').mp hΓ'_max
  let γ : ℝ → EuclideanSpace ℝ (Fin k) := monotoneCurve Γ'
  have hγ_sum : ∀ s : ℝ, diagSum (γ s) = s := fun s ↦
    diagSum_monotoneCurve_of_mem (by rw [hΓ'_diag]; trivial)
  have hγ_mono : ∀ i : Fin k, Monotone (fun s ↦ (γ s).ofLp i) := fun i s₁ s₂ hle ↦
    monotoneOn_monotoneCurve_comp hΓ'_mono i (by rw [hΓ'_diag]; trivial)
      (by rw [hΓ'_diag]; trivial) hle
  have hγ_lip : ∀ i : Fin k, LipschitzWith 1 (fun s ↦ (γ s).ofLp i) := fun i ↦ by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
    · rw [dist_comm ((γ s₁).ofLp i), dist_comm s₁ s₂]; exact this s₂ s₁ (le_of_not_ge hle)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, abs_sub_comm s₁ s₂,
      abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (hγ_mono i hle))]
    have hnonneg : ∀ j : Fin k, 0 ≤ (γ s₂).ofLp j - (γ s₁).ofLp j := fun j ↦
      sub_nonneg.mpr (hγ_mono j hle)
    have hsingle := Finset.single_le_sum (fun j _ ↦ hnonneg j) (Finset.mem_univ i)
    rw [Finset.sum_sub_distrib, ← diagSum_def, ← diagSum_def, hγ_sum s₂, hγ_sum s₁] at hsingle
    exact hsingle
  let h : Fin k → ℝ → ℝ := fun i s ↦ ∫ u in (0 : ℝ)..s, (γ u).ofLp i
  have hh_deriv : ∀ (i : Fin k) (s : ℝ), HasDerivAt (h i) ((γ s).ofLp i) s := fun i s ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hγ_lip i).continuous.intervalIntegrable _ _)
      (hγ_lip i).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      (hγ_lip i).continuous.continuousAt
  have hh_conv : ∀ i : Fin k, ConvexOn ℝ Set.univ (h i) := fun i ↦ by
    have hd : Differentiable ℝ (h i) := fun s ↦ (hh_deriv i s).differentiableAt
    refine MonotoneOn.convexOn_of_deriv convex_univ hd.continuous.continuousOn
      hd.differentiableOn ?_
    rw [show deriv (h i) = fun s ↦ (γ s).ofLp i from funext fun s ↦ (hh_deriv i s).deriv]
    exact (hγ_mono i).monotoneOn _
  have hh_sum : ∀ s : ℝ, ∑ i : Fin k, h i s = quadHalf s := fun s ↦ by
    have hd : ∀ u : ℝ, HasDerivAt (fun t ↦ (∑ i : Fin k, h i t) - quadHalf t) 0 u := fun u ↦ by
      have h1 : HasDerivAt (fun t ↦ ∑ i : Fin k, h i t) u u := by
        have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hh_deriv i u
        rwa [← diagSum_def, hγ_sum u] at hs
      exact (h1.sub (hasDerivAt_quadHalf u)).congr_deriv (sub_self u)
    have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt)
      (fun u ↦ (hd u).deriv) s 0
    have h0 : (∑ i : Fin k, h i 0) - quadHalf 0 = 0 := by
      simp [h]
    linarith
  let g : Fin k → ℝ → EReal := fun i ↦
    TauCeti.fenchelConjugate (innerₗ ℝ) (fun s ↦ (h i s : EReal))
  let f : Fin k → ℝ → EReal := fun i t ↦ g i t + ((-quadHalf t : ℝ) : EReal)
  have hf_plc : ∀ i : Fin k, IsProperLscConvex (f i) := fun i ↦
    isProperLscConvex_conj_sub_quadHalf (hh_deriv i) (hγ_mono i) (hγ_lip i)
  have hql_eq : ∀ i : Fin k, quadLift f i = g i := fun i ↦ by
    funext t
    rw [quadLift_apply]
    dsimp only [f]
    rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero]
  have hql_conj : ∀ (i : Fin k) (s : ℝ),
      TauCeti.fenchelConjugate (innerₗ ℝ) (quadLift f i) s = (h i s : EReal) := fun i s ↦ by
    rw [hql_eq i]
    have hh_plc := isProperLscConvex_coe (hh_conv i)
      (continuous_iff_continuousAt.mpr fun u ↦ (hh_deriv i u).continuousAt)
    exact congrFun (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      hh_plc.convex_epigraph hh_plc.lowerSemicontinuous hh_plc.ne_bot) s
  have hdual : IsInDuality f := by
    rw [isInDuality_def]
    refine ⟨hf_plc, fun x ↦ ?_⟩
    rw [lossH_eq_tildeLossH_quadLift, tildeLossH_def]
    set s := diagSum x
    have hfy : ∀ i : Fin k, ((x.ofLp i * s : ℝ) : EReal) ≤
        quadLift f i (x.ofLp i) + (h i s : EReal) := fun i ↦ by
      have h1 := TauCeti.le_add_fenchelConjugate (innerₗ ℝ)
        ((isProperLscConvex_quadLift hf_plc i).ne_bot (x.ofLp i))
        (by rw [hql_conj i s]; exact EReal.coe_ne_bot _)
      rw [hql_conj i s, innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm s] at h1
      exact h1
    have hsum_le : ∑ i : Fin k, ((x.ofLp i * s : ℝ) : EReal) ≤
        ∑ i : Fin k, (quadLift f i (x.ofLp i) + (h i s : EReal)) :=
      Finset.sum_le_sum fun i _ ↦ hfy i
    have hlhs : ∑ i : Fin k, ((x.ofLp i * s : ℝ) : EReal) = ((s * s : ℝ) : EReal) := by
      rw [← EReal.coe_finsetSum, ← Finset.sum_mul, ← diagSum_def]
    have hrhs : ∑ i : Fin k, (quadLift f i (x.ofLp i) + (h i s : EReal)) =
        (∑ i : Fin k, quadLift f i (x.ofLp i)) + (quadHalf s : EReal) := by
      rw [Finset.sum_add_distrib, ← EReal.coe_finsetSum, hh_sum s]
    rw [hlhs, hrhs] at hsum_le
    have hadd := add_le_add hsum_le (le_rfl : ((-quadHalf s - tildeCost x : ℝ) : EReal) ≤ _)
    have hle_lhs : (0 : EReal) ≤
      ((s * s : ℝ) : EReal) + ((-quadHalf s - tildeCost x : ℝ) : EReal) := by
      rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, quadHalf_def, tildeCost_def]
      change 0 ≤ s * s + (-(s ^ 2 / 2) - s ^ 2 / 2); linarith
    have heq_rhs : (∑ i : Fin k, quadLift f i (x.ofLp i)) + (quadHalf s : EReal) +
        ((-quadHalf s - tildeCost x : ℝ) : EReal) =
        (∑ i : Fin k, quadLift f i (x.ofLp i)) + ((-tildeCost x : ℝ) : EReal) := by
      rw [add_assoc, ← EReal.coe_add]; congr 2; ring
    exact hle_lhs.trans (hadd.trans_eq heq_rhs)
  have hcconj : IsCConjugate f := by
    refine isCConjugate_of_sum_fenchelConjugate_quadLift_eq hk hdual fun s ↦ ?_
    simp_rw [hql_conj, EReal.toReal_coe]
    exact hh_sum s
  refine ⟨f, hcconj, fun x hx ↦ ?_⟩
  have hx' : x ∈ Γ' := hΓ_sub hx
  set s := diagSum x
  have hxs : x = γ s := (monotoneCurve_diagSum_of_mem hΓ'_mono hx').symm
  rw [mem_zeroSetGamma_iff,
    lossH_eq_zero_iff_mem_subdifferential_quadLift_of_isCConjugate hk hcconj]
  intro i
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, hql_conj i s, hql_eq i,
    innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, mul_comm s]
  have hsub_h : (γ s).ofLp i ∈ TauCeti.subdifferential (innerₗ ℝ) (fun u ↦ (h i u : EReal)) s := by
    rw [TauCeti.mem_subdifferential_coe_iff]
    intro u
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    rcases lt_trichotomy s u with hlt | rfl | hgt
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (h i) (fun t ↦ (γ t).ofLp i) hlt
        (fun t _ ↦ (hh_deriv i t).continuousAt.continuousWithinAt) (fun t _ ↦ hh_deriv i t)
      have hle : (γ s).ofLp i ≤ (γ c).ofLp i := hγ_mono i hc.1.le
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
      nlinarith [sub_pos.mpr hlt]
    · simp
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (h i) (fun t ↦ (γ t).ofLp i) hgt
        (fun t _ ↦ (hh_deriv i t).continuousAt.continuousWithinAt) (fun t _ ↦ hh_deriv i t)
      have hle : (γ c).ofLp i ≤ (γ s).ofLp i := hγ_mono i hc.2.le
      rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hmv
      nlinarith [sub_pos.mpr hgt]
  have hfy_h := (TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ ℝ)).mp hsub_h
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at hfy_h
  rw [hxs, add_comm]
  simpa only [g, mul_comm] using hfy_h

end Exposure

/-! ### Part 4: Remark `constructiond` (`\eqref{potential3}`, `supp_monotone.tex:7-23`) -/

section ConstructionD

private lemma young_pair_integral_ineq {γ γInv : ℝ → ℝ}
    (hcont : Continuous γ) (hmono : StrictMono γ) (hsurj : Function.Surjective γ)
    (hleft : Function.LeftInverse γInv γ) :
    (∀ u v : ℝ, u * v ≤ (∫ t in (0 : ℝ)..u, γ t) + (∫ t in (γ 0)..v, γInv t)) ∧
    (∀ u v : ℝ, (∫ t in (0 : ℝ)..u, γ t) + (∫ t in (γ 0)..v, γInv t) = u * v ↔
      v = γ u) := by
  let e : ℝ ≃ ℝ := Equiv.ofBijective γ ⟨hmono.injective, hsurj⟩
  have hinv_eq : γInv = e.symm := funext fun v ↦ by
    obtain ⟨u, rfl⟩ := hsurj v
    rw [hleft u]
    exact (e.symm_apply_apply u).symm
  rw [hinv_eq]
  let eOrd : ℝ ≃o ℝ := { toEquiv := e, map_rel_iff' := fun {a b} ↦ hmono.le_iff_le }
  have hinv_cont : Continuous e.symm := eOrd.symm.continuous
  have hinv_mono : StrictMono e.symm := eOrd.symm.strictMono
  let F : ℝ → ℝ := fun u ↦ ∫ t in (0 : ℝ)..u, γ t
  let G : ℝ → ℝ := fun v ↦ ∫ t in (γ 0)..v, e.symm t
  have hF_deriv : ∀ u : ℝ, HasDerivAt F (γ u) u := fun u ↦
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hG_deriv : ∀ v : ℝ, HasDerivAt G (e.symm v) v := fun v ↦
    intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable _ _)
      hinv_cont.stronglyMeasurable.stronglyMeasurableAtFilter hinv_cont.continuousAt
  have hK_deriv : ∀ u : ℝ, HasDerivAt (fun x ↦ x * γ x - G (γ x)) (γ u) u := fun u ↦ by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hbound : ∀ t : ℝ, t ≠ 0 →
        ‖t⁻¹ • (((u + t) * γ (u + t) - G (γ (u + t))) - (u * γ u - G (γ u))) - γ u‖ ≤
          2 * ‖γ (u + t) - γ u‖ := fun t ht ↦ by
      have hint_eq : G (γ (u + t)) - G (γ u) - u * (γ (u + t) - γ u) =
          ∫ s in (γ u)..(γ (u + t)), (e.symm s - u) := by
        have hG_sub : G (γ (u + t)) - G (γ u) = ∫ s in (γ u)..(γ (u + t)), e.symm s := by
          dsimp only [G]
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hinv_cont.intervalIntegrable (γ 0) (γ u))
            (hinv_cont.intervalIntegrable (γ u) (γ (u + t)))]
          ring
        have hconst_int : u * (γ (u + t) - γ u) = ∫ _ in (γ u)..(γ (u + t)), u := by
          rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
        rw [hG_sub, hconst_int, ← intervalIntegral.integral_sub
          (hinv_cont.intervalIntegrable _ _) intervalIntegrable_const]
      have hint_bound : |∫ s in (γ u)..(γ (u + t)), (e.symm s - u)| ≤
          |t| * |γ (u + t) - γ u| := by
        have hmem_bound : ∀ s ∈ Set.uIoc (γ u) (γ (u + t)), |e.symm s - u| ≤ |t| := fun s hs ↦ by
          have heu : γ u = e u := rfl
          have hevt : γ (u + t) = e (u + t) := rfl
          rcases le_total (γ u) (γ (u + t)) with hle | hge
          · rw [Set.uIoc_of_le hle, Set.mem_Ioc] at hs
            have hs1 : u < e.symm s := by
              have := hinv_mono hs.1; rw [heu, e.symm_apply_apply] at this; exact this
            have hs2 : e.symm s ≤ u + t := by
              have := hinv_mono.monotone hs.2; rw [hevt, e.symm_apply_apply] at this; exact this
            rw [abs_le]
            constructor <;> linarith [abs_nonneg t, le_abs_self t, neg_abs_le t]
          · rw [Set.uIoc_of_ge hge, Set.mem_Ioc] at hs
            have hs1 : u + t < e.symm s := by
              have := hinv_mono hs.1; rw [hevt, e.symm_apply_apply] at this; exact this
            have hs2 : e.symm s ≤ u := by
              have := hinv_mono.monotone hs.2; rw [heu, e.symm_apply_apply] at this; exact this
            rw [abs_le]
            constructor <;> linarith [abs_nonneg t, le_abs_self t, neg_abs_le t]
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
          (f := fun s ↦ e.symm s - u) (a := γ u) (b := γ (u + t)) (C := |t|)
          fun s hs ↦ by rw [Real.norm_eq_abs]; exact hmem_bound s hs
        rw [Real.norm_eq_abs] at hnorm
        exact hnorm
      have halg : t⁻¹ • (((u + t) * γ (u + t) - G (γ (u + t))) - (u * γ u - G (γ u))) - γ u =
          (γ (u + t) - γ u) - t⁻¹ * (∫ s in (γ u)..(γ (u + t)), (e.symm s - u)) := by
        rw [← hint_eq, smul_eq_mul]
        field_simp [ht]
        ring
      rw [halg, Real.norm_eq_abs, Real.norm_eq_abs]
      have hdiv_bound : |t⁻¹ * (∫ s in (γ u)..(γ (u + t)), (e.symm s - u))| ≤
        |γ (u + t) - γ u| := by
        rw [abs_mul, abs_inv]
        calc |t|⁻¹ * |∫ s in (γ u)..(γ (u + t)), (e.symm s - u)|
            ≤ |t|⁻¹ * (|t| * |γ (u + t) - γ u|) :=
              mul_le_mul_of_nonneg_left hint_bound (inv_nonneg.mpr (abs_nonneg t))
          _ = |γ (u + t) - γ u| := by field_simp [abs_ne_zero.mpr ht]
      have htri := abs_sub_le (γ (u + t) - γ u) 0 (t⁻¹ * ∫ s in (γ u)..(γ (u + t)), (e.symm s - u))
      rw [sub_zero, zero_sub, abs_neg] at htri
      linarith
    have htend : Tendsto (fun t : ℝ ↦ 2 * ‖γ (u + t) - γ u‖) (𝓝[≠] 0) (𝓝 0) := by
      have hcont_at : Tendsto (fun t : ℝ ↦ 2 * ‖γ (u + t) - γ u‖) (𝓝 0) (𝓝 (2 * ‖γ (u +
        0) - γ u‖)) :=
        ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const).norm.const_mul 2
          |>.tendsto 0
      rw [add_zero, sub_self, norm_zero, mul_zero] at hcont_at
      exact hcont_at.mono_left nhdsWithin_le_nhds
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ htend
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbound t ht
  have hK_eq_F : ∀ u : ℝ, F u + G (γ u) = u * γ u := fun u ↦ by
    have hdiff : ∀ x : ℝ, HasDerivAt (fun t ↦ (t * γ t - G (γ t)) - F t) 0 x := fun x ↦
      ((hK_deriv x).sub (hF_deriv x)).congr_deriv (sub_self _)
    have hconst := is_const_of_deriv_eq_zero (fun x ↦ (hdiff x).differentiableAt)
      (fun x ↦ (hdiff x).deriv) u 0
    have h0 : (0 * γ 0 - G (γ 0)) - F 0 = 0 := by
      simp [F, G]
    linarith
  have hstrict : ∀ u v : ℝ, v ≠ γ u → u * v - G v < u * γ u - G (γ u) := fun u v hne ↦ by
    let φ : ℝ → ℝ := fun y ↦ u * y - G y
    have hφ_deriv : ∀ y : ℝ, HasDerivAt φ (u - e.symm y) y := fun y ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ u * t) u y := by
        simpa using (hasDerivAt_id y).const_mul u
      exact h1.sub (hG_deriv y)
    have hφ_cont : Continuous φ :=
      (continuous_const.mul continuous_id).sub
        (continuous_iff_continuousAt.mpr fun y ↦ (hG_deriv y).continuousAt)
    have heu : γ u = e u := rfl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ (fun y ↦ u - e.symm y) hlt
        hφ_cont.continuousOn (fun y _ ↦ hφ_deriv y)
      have hc_lt : e.symm c < u := by
        have := hinv_mono hc.2
        rwa [heu, e.symm_apply_apply] at this
      have hpos : 0 < u - e.symm c := sub_pos.mpr hc_lt
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
      have hsub_pos : 0 < φ (γ u) - φ v := by rw [← hmv]; exact mul_pos hpos (sub_pos.mpr hlt)
      dsimp only [φ] at hsub_pos; linarith
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope φ (fun y ↦ u - e.symm y) hgt
        hφ_cont.continuousOn (fun y _ ↦ hφ_deriv y)
      have hlt_c : u < e.symm c := by
        have := hinv_mono hc.1
        rwa [heu, e.symm_apply_apply] at this
      have hneg : u - e.symm c < 0 := sub_neg.mpr hlt_c
      rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hmv
      have hsub_neg : φ v - φ (γ u) < 0 := by
        rw [← hmv]; exact mul_neg_of_neg_of_pos hneg (sub_pos.mpr hgt)
      dsimp only [φ] at hsub_neg; linarith
  refine ⟨fun u v ↦ ?_, fun u v ↦ ?_⟩
  · by_cases hv : v = γ u
    · subst hv; linarith [hK_eq_F u]
    · linarith [hstrict u v hv, hK_eq_F u]
  · constructor
    · intro heq
      by_contra hne
      linarith [hstrict u v hne, hK_eq_F u]
    · rintro rfl; exact hK_eq_F u

/-- The explicit potential tuple of `\eqref{potential3}` (`supp_monotone.tex:11`) built from
pairwise monotone projections $\Gamma_{ij}$:
$f_i(x_i) = \sum_{j < i} \int_{\Gamma_{ji}(0)}^{x_i} \Gamma_{ij}(u)\,du +
\sum_{j > i} \int_0^{x_i} \Gamma_{ij}(u)\,du$. -/
def potentialFromProj {k : ℕ} (Γij : Fin k → Fin k → ℝ → ℝ) (i : Fin k) (x : ℝ) : ℝ :=
  ∑ j : Fin k,
    if j < i then ∫ u in (Γij j i 0)..x, Γij i j u
    else if i < j then ∫ u in (0 : ℝ)..x, Γij i j u
    else 0

theorem potentialFromProj_def {k : ℕ} (Γij : Fin k → Fin k → ℝ → ℝ) (i : Fin k) (x : ℝ) :
    potentialFromProj Γij i x =
      ∑ j : Fin k,
        if j < i then ∫ u in (Γij j i 0)..x, Γij i j u
        else if i < j then ∫ u in (0 : ℝ)..x, Γij i j u
        else 0 := (rfl)

@[simp, grind =]
theorem potentialFromProj_apply {k : ℕ} (Γij : Fin k → Fin k → ℝ → ℝ) (i : Fin k) (x : ℝ) :
    potentialFromProj Γij i x =
      ∑ j : Fin k,
        if j < i then ∫ u in (Γij j i 0)..x, Γij i j u
        else if i < j then ∫ u in (0 : ℝ)..x, Γij i j u
        else 0 := (rfl)

/-- Pairwise regrouping identity for `potentialFromProj` (`supp_monotone.tex:15`). -/
theorem sum_potentialFromProj_eq_pairs {k : ℕ} (Γij : Fin k → Fin k → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ∑ i : Fin k, potentialFromProj Γij i (x.ofLp i) =
      ∑ i : Fin k, ∑ j : Fin k,
        if i < j then
          (∫ u in (0 : ℝ)..x.ofLp i, Γij i j u) +
            (∫ u in (Γij i j 0)..x.ofLp j, Γij j i u)
        else 0 := by
  simp_rw [potentialFromProj_apply]
  have hsplit : ∀ i j : Fin k,
      (if j < i then ∫ u in (Γij j i 0)..x.ofLp i, Γij i j u
        else if i < j then ∫ u in (0 : ℝ)..x.ofLp i, Γij i j u else 0) =
      (if i < j then ∫ u in (0 : ℝ)..x.ofLp i, Γij i j u else 0) +
        (if j < i then ∫ u in (Γij j i 0)..x.ofLp i, Γij i j u else 0) := fun i j ↦ by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [hij, hij.not_gt]
    · simp
    · simp [hji, hji.not_gt]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin k, ∑ j : Fin k,
      if j < i then ∫ u in (Γij j i 0)..x.ofLp i, Γij i j u else 0) =
      ∑ i : Fin k, ∑ j : Fin k,
        if i < j then ∫ u in (Γij i j 0)..x.ofLp j, Γij j i u else 0 :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i < j <;> simp [hij]

/-- Quadratic-lift formula of `Remark \ref{constructiond}` (`supp_monotone.tex:21`): when
$\Gamma_{ii} = \mathrm{id}$,
$f_i(x) + x^2 / 2 = \sum_{j < i} \int_{\Gamma_{ji}(0)}^x \Gamma_{ij}(u)\,du +
\sum_{j \ge i} \int_0^x \Gamma_{ij}(u)\,du$. -/
theorem potentialFromProj_add_quadHalf {k : ℕ} {Γij : Fin k → Fin k → ℝ → ℝ}
    (hΓii : ∀ i : Fin k, Γij i i = id) (i : Fin k) (x : ℝ) :
    potentialFromProj Γij i x + quadHalf x =
      ∑ j : Fin k,
        if j < i then ∫ u in (Γij j i 0)..x, Γij i j u
        else ∫ u in (0 : ℝ)..x, Γij i j u := by
  have hq : quadHalf x = ∫ u in (0 : ℝ)..x, Γij i i u := by
    rw [hΓii i]
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := quadHalf) (f' := id)
      (fun u _ ↦ hasDerivAt_quadHalf u) (continuous_id.intervalIntegrable 0 x)
    simp only [quadHalf_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      sub_zero] at h1
    rw [quadHalf_def]
    exact h1.symm
  rw [potentialFromProj_apply, hq]
  have hite : (∫ u in (0 : ℝ)..x, Γij i i u) =
      ∑ j : Fin k, if j = i then ∫ u in (0 : ℝ)..x, Γij i j u else 0 := by
    simp
  rw [hite, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [hji, hji.ne]
  · simp
  · simp [hij, hij.not_gt, hij.ne']

/-- **Remark `constructiond`** (`supp_monotone.tex:7-23`): for continuous, strictly monotone,
surjective pairwise projections $\Gamma_{ij}$ with $\Gamma_{ji} = \Gamma_{ij}^{-1}$ cutting out
$\Gamma = \{\mathbf{x} \mid \forall i < j,\, x_j = \Gamma_{ij}(x_i)\}$, the potential tuple
`f := potentialFromProj Γij` satisfies:
1. each `coeTuple f i` is proper, LSC, and convex (and `f i` is $C^1$);
2. `coeTuple f` is in duality position;
3. `zeroSetGamma (coeTuple f) = Γ`;
4. `IsMaxCoordMonotone Γ ↔ IsCConjugate (coeTuple f)`. -/
theorem constructiond {k : ℕ} (hk : 1 ≤ k) {Γ : Set (EuclideanSpace ℝ (Fin k))}
    {Γij : Fin k → Fin k → ℝ → ℝ}
    (hΓij_prop : ∀ i j : Fin k, i ≠ j →
      Continuous (Γij i j) ∧ StrictMono (Γij i j) ∧ Function.Surjective (Γij i j))
    (hΓij_inv : ∀ i j : Fin k, i ≠ j → Function.LeftInverse (Γij j i) (Γij i j))
    (hΓ_mem : ∀ x : EuclideanSpace ℝ (Fin k),
      x ∈ Γ ↔ ∀ i j : Fin k, i < j → x.ofLp j = Γij i j (x.ofLp i)) :
    let f := potentialFromProj Γij
    (∀ i : Fin k, ContDiff ℝ 1 (f i)) ∧
    (∀ i : Fin k, IsProperLscConvex (coeTuple f i)) ∧
    IsInDuality (coeTuple f) ∧
    zeroSetGamma (coeTuple f) = Γ ∧
    (IsMaxCoordMonotone Γ ↔ IsCConjugate (coeTuple f)) := by
  intro f
  have hterm_deriv : ∀ (i j : Fin k) (hji : j ≠ i) (c x : ℝ),
      HasDerivAt (fun t ↦ ∫ u in c..t, Γij i j u) (Γij i j x) x := fun i j hji c x ↦ by
    have hcont := (hΓij_prop i j hji.symm).1
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable _ _)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hf_deriv : ∀ (i : Fin k) (x : ℝ),
      HasDerivAt (f i) (∑ j : Fin k, if j ≠ i then Γij i j x else 0) x := fun i x ↦ by
    have heq : f i = fun t ↦ ∑ j : Fin k,
        if j < i then ∫ u in (Γij j i 0)..t, Γij i j u
        else if i < j then ∫ u in (0 : ℝ)..t, Γij i j u else 0 :=
          funext (potentialFromProj_def Γij i)
    rw [heq]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    rcases lt_trichotomy j i with hji | rfl | hij
    · simp only [hji, ↓reduceIte, hji.ne, ne_eq, not_false_eq_true]
      exact hterm_deriv i j hji.ne (Γij j i 0) x
    · simp only [lt_self_iff_false, ↓reduceIte, ne_eq, not_true_eq_false]
      exact hasDerivAt_const x (0 : ℝ)
    · simp only [hij.not_gt, ↓reduceIte, hij, hij.ne', ne_eq, not_false_eq_true]
      exact hterm_deriv i j hij.ne' 0 x
  have hf_c1 : ∀ i : Fin k, ContDiff ℝ 1 (f i) := fun i ↦ by
    refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hf_deriv i x).differentiableAt, ?_⟩
    rw [show deriv (f i) = fun x ↦ ∑ j : Fin k, if j ≠ i then Γij i j x else 0 from
      funext fun x ↦ (hf_deriv i x).deriv]
    refine continuous_finsetSum _ fun j _ ↦ ?_
    split_ifs with hji
    · exact (hΓij_prop i j hji.symm).1
    · exact continuous_const
  have hf_plc : ∀ i : Fin k, IsProperLscConvex (coeTuple f i) := fun i ↦ by
    have hdiff : Differentiable ℝ (f i) := (hf_c1 i).differentiable (by decide)
    have hconv : ConvexOn ℝ Set.univ (f i) := by
      refine MonotoneOn.convexOn_of_deriv convex_univ hdiff.continuous.continuousOn
        hdiff.differentiableOn ?_
      rw [show deriv (f i) = fun x ↦ ∑ j : Fin k, if j ≠ i then Γij i j x else 0 from
        funext fun x ↦ (hf_deriv i x).deriv]
      intro x _ y _ hxy
      refine Finset.sum_le_sum fun j _ ↦ ?_
      split_ifs with hji
      · exact (hΓij_prop i j hji.symm).2.1.monotone hxy
      · exact le_rfl
    have hcoe : coeTuple f i = fun t ↦ (f i t : EReal) := funext (coeTuple_apply f i)
    rw [hcoe]
    exact isProperLscConvex_coe hconv hdiff.continuous
  have hpair : ∀ (i j : Fin k) (hij : i < j),
      (∀ u v : ℝ, u * v ≤
        (∫ t in (0 : ℝ)..u, Γij i j t) + (∫ t in (Γij i j 0)..v, Γij j i t)) ∧
      (∀ u v : ℝ,
        (∫ t in (0 : ℝ)..u, Γij i j t) + (∫ t in (Γij i j 0)..v, Γij j i t) = u * v ↔
          v = Γij i j u) := fun i j hij ↦ by
    obtain ⟨hc, hm, hs⟩ := hΓij_prop i j hij.ne
    exact young_pair_integral_ineq hc hm hs (hΓij_inv i j hij.ne)
  have hdual : IsInDuality (coeTuple f) := by
    rw [isInDuality_def]
    refine ⟨hf_plc, fun x ↦ ?_⟩
    rw [lossH_coeTuple, ← EReal.coe_zero, EReal.coe_le_coe_iff, lossHReal_def, sub_nonneg,
      sum_potentialFromProj_eq_pairs, multiCost_def]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]
      exact (hpair i j hij).1 (x.ofLp i) (x.ofLp j)
    · simp only [hij, ↓reduceIte]; exact le_rfl
  have hzero : zeroSetGamma (coeTuple f) = Γ := by
    ext x
    rw [mem_zeroSetGamma_iff, lossH_coeTuple, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
      lossHReal_def, sub_eq_zero, sum_potentialFromProj_eq_pairs, multiCost_def, hΓ_mem]
    have hle_outer : ∀ i ∈ (Finset.univ : Finset (Fin k)),
        (∑ j : Fin k, if i < j then x.ofLp i * x.ofLp j else 0) ≤
        ∑ j : Fin k, if i < j then
          (∫ u in (0 : ℝ)..x.ofLp i, Γij i j u) +
            (∫ u in (Γij i j 0)..x.ofLp j, Γij j i u) else 0 := fun i _ ↦
      Finset.sum_le_sum fun j _ ↦ by
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte]; exact (hpair i j hij).1 (x.ofLp i) (x.ofLp j)
        · simp only [hij, ↓reduceIte]; exact le_rfl
    have hle_inner : ∀ (i : Fin k) (j : Fin k), j ∈ (Finset.univ : Finset (Fin k)) →
        (if i < j then x.ofLp i * x.ofLp j else 0) ≤
        if i < j then
          (∫ u in (0 : ℝ)..x.ofLp i, Γij i j u) +
            (∫ u in (Γij i j 0)..x.ofLp j, Γij j i u) else 0 := fun i j _ ↦ by
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]; exact (hpair i j hij).1 (x.ofLp i) (x.ofLp j)
      · simp only [hij, ↓reduceIte]; exact le_rfl
    rw [eq_comm, Finset.sum_eq_sum_iff_of_le hle_outer]
    constructor
    · intro h i j hij
      have hi := (Finset.sum_eq_sum_iff_of_le (hle_inner i)).mp (h i (Finset.mem_univ i)) j
        (Finset.mem_univ j)
      simp only [hij, ↓reduceIte] at hi
      exact (hpair i j hij).2 (x.ofLp i) (x.ofLp j) |>.mp hi.symm
    · intro h i _
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        exact ((hpair i j hij).2 (x.ofLp i) (x.ofLp j) |>.mpr (h i j hij)).symm
      · simp only [hij, ↓reduceIte]
  refine ⟨hf_c1, hf_plc, hdual, hzero, ?_⟩
  rw [← hzero]
  exact ((multiconvex_tfae hk hdual).out 2 1)

end ConstructionD

/-! ### Part 5: Remark `potential'` (`supp_monotone.tex:184-191`) -/

section PotentialPrime

private lemma deriv_add_proximalMap_of_admissible {m₀ m₁ m₂ m₃ : ℝ} {φ : ℝ → ℝ}
    (hφ : φ ∈ admissibleClass m₀ m₁ m₂ m₃) (s : ℝ) :
    deriv φ (TauCeti.proximalMap (fun t ↦ (φ t : EReal)) 1 s) +
      TauCeti.proximalMap (fun t ↦ (φ t : EReal)) 1 s = s := by
  have hplc := isProperLscConvex_coe_of_mem_admissibleClass hφ
  set p := TauCeti.proximalMap (fun t ↦ (φ t : EReal)) 1 s
  have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential hplc.isProper hplc.convex_epigraph
    hplc.lowerSemicontinuous one_pos s
  simp only [NNReal.coe_one, inv_one, one_smul] at hsub
  have hineq : ∀ t : ℝ, φ p + (t - p) * (s - p) ≤ φ t := fun t ↦ by
    have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ ℝ) φ).mp hsub t
    simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at h1
    linarith
  have hmin : IsLocalMin (fun t : ℝ ↦ φ t - (s - p) * t) p :=
    Filter.Eventually.of_forall fun t ↦ by dsimp only; linarith [hineq t]
  have hdiff : DifferentiableAt ℝ φ p :=
    ((mem_admissibleClass_iff.mp hφ).1.differentiable (by decide)) p
  have hd : HasDerivAt (fun t : ℝ ↦ φ t - (s - p) * t) (deriv φ p - (s - p)) p :=
    hdiff.hasDerivAt.sub (by simpa using (hasDerivAt_id p).const_mul (s - p))
  linarith [hmin.hasDerivAt_eq_zero hd]

private lemma proximalMap_deriv_add_id_of_admissible {m₀ m₁ m₂ m₃ : ℝ} {φ : ℝ → ℝ}
    (hφ : φ ∈ admissibleClass m₀ m₁ m₂ m₃) (t : ℝ) :
    TauCeti.proximalMap (fun u ↦ (φ u : EReal)) 1 (deriv φ t + t) = t := by
  have hplc := isProperLscConvex_coe_of_mem_admissibleClass hφ
  symm
  rw [← mem_subdifferential_quadLift_iff hplc]
  have hconv := (convexOn_of_mem_admissibleClass hφ).add quadHalf_convexOn
  have hdiff : Differentiable ℝ (fun u ↦ φ u + quadHalf u) :=
    ((mem_admissibleClass_iff.mp hφ).1.differentiable (by decide)).add
      (fun u ↦ (hasDerivAt_quadHalf u).differentiableAt)
  have hd : ∀ x : ℝ, HasDerivAt (fun u ↦ φ u + quadHalf u) (deriv φ x + x) x := fun x ↦
    (((mem_admissibleClass_iff.mp hφ).1.differentiable (by decide)) x).hasDerivAt.add
      (hasDerivAt_quadHalf x)
  have heq : (fun u ↦ (φ u : EReal) + (quadHalf u : EReal)) =
      fun u ↦ ((φ u + quadHalf u : ℝ) : EReal) := by
    funext u; rw [EReal.coe_add]
  rw [heq, TauCeti.mem_subdifferential_coe_iff]
  intro u
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
  have hderiv_eq : deriv (φ + quadHalf) = fun x ↦ deriv φ x + x :=
    funext fun x ↦ (hd x).deriv
  have hineq : φ t + quadHalf t + (deriv φ t + t) * (u - t) ≤ φ u + quadHalf u := by
    rcases lt_trichotomy t u with hlt | rfl | hgt
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x ↦ φ x + quadHalf x)
        (fun x ↦ deriv φ x + x) hlt hdiff.continuous.continuousOn (fun x _ ↦ hd x)
      have hmono := hconv.monotoneOn_deriv (fun x _ ↦ hdiff x)
        (Set.mem_univ t) (Set.mem_univ c) hc.1.le
      rw [hderiv_eq] at hmono
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hmv
      nlinarith [sub_pos.mpr hlt]
    · simp
    · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun x ↦ φ x + quadHalf x)
        (fun x ↦ deriv φ x + x) hgt hdiff.continuous.continuousOn (fun x _ ↦ hd x)
      have hmono := hconv.monotoneOn_deriv (fun x _ ↦ hdiff x)
        (Set.mem_univ c) (Set.mem_univ t) hc.2.le
      rw [hderiv_eq] at hmono
      rw [eq_div_iff (sub_pos.mpr hgt).ne'] at hmv
      nlinarith [sub_pos.mpr hgt]
  linarith

private lemma contDiff_one_proximalMap_of_admissible {m₀ m₁ m₂ m₃ : ℝ} {φ : ℝ → ℝ}
    (hφ : φ ∈ admissibleClass m₀ m₁ m₂ m₃) :
    ContDiff ℝ 1 (fun s : ℝ ↦ TauCeti.proximalMap (fun u ↦ (φ u : EReal)) 1 s) := by
  have hmem := mem_admissibleClass_iff.mp hφ
  have hplc := isProperLscConvex_coe_of_mem_admissibleClass hφ
  let g' : ℝ → ℝ := fun t ↦ deriv φ t + t
  let γ : ℝ → ℝ := fun s ↦ TauCeti.proximalMap (fun u ↦ (φ u : EReal)) 1 s
  have hγ_cont : Continuous γ :=
    (TauCeti.lipschitzWith_proximalMap hplc.isProper hplc.convex_epigraph
      hplc.lowerSemicontinuous one_pos).continuous
  have hg'_deriv : ∀ t : ℝ, HasDerivAt g' (iteratedDeriv 2 φ t + 1) t := fun t ↦ by
    have hd2 : DifferentiableAt ℝ (deriv φ) t := hmem.1.differentiable_deriv_two t
    have heq : deriv (deriv φ) t = iteratedDeriv 2 φ t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [← heq]
    exact hd2.hasDerivAt.add (hasDerivAt_id t)
  have hpos : ∀ t : ℝ, 0 < iteratedDeriv 2 φ t + 1 := fun t ↦ by
    linarith [(hmem.2.2.2.1 t).1]
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (iteratedDeriv 2 φ (γ s) + 1)⁻¹ s := fun s ↦ by
    have hfg : ∀ᶠ u in 𝓝 s, g' (γ u) = u :=
      Filter.Eventually.of_forall (deriv_add_proximalMap_of_admissible hφ)
    have hcont_at : ContinuousAt γ s := hγ_cont.continuousAt
    have hg'_at : HasDerivAt g' (iteratedDeriv 2 φ (γ s) + 1) (γ s) := hg'_deriv (γ s)
    exact hg'_at.of_local_left_inverse hcont_at (hpos (γ s)).ne' hfg
  refine contDiff_one_iff_deriv.mpr ⟨fun s ↦ (hγ_deriv s).differentiableAt, ?_⟩
  rw [show deriv γ = fun s ↦ (iteratedDeriv 2 φ (γ s) + 1)⁻¹ from
    funext fun s ↦ (hγ_deriv s).deriv]
  have hcont_d2 : Continuous (iteratedDeriv 2 φ) :=
    hmem.1.continuous_iteratedDeriv' 2
  exact ((hcont_d2.comp hγ_cont).add continuous_const).inv₀ fun s ↦ (hpos (γ s)).ne'

/-- **Remark `potential'`** (`supp_monotone.tex:184-191`): under the setup of `Remark
\ref{constructiond}` with $k \ge 2$, maximally monotone $\Gamma$, and
$f_i \in \mathcal{C}_{\mathbf{m}}$ for all $i$, we have $m_2 > 0$, each projection
$\Gamma_{ij}$ ($i \ne j$) is $C^1$, and $1 / m_2 \le \Gamma_{ij}'(x) \le m_2$ for all
$x \in \mathbb{R}$. -/
theorem potential_proj_contDiff_deriv_bounds {k : ℕ} (hk : 2 ≤ k)
    {m₀ m₁ m₂ m₃ : ℝ} {Γ : Set (EuclideanSpace ℝ (Fin k))}
    {Γij : Fin k → Fin k → ℝ → ℝ}
    (hΓij_prop : ∀ i j : Fin k, i ≠ j →
      Continuous (Γij i j) ∧ StrictMono (Γij i j) ∧ Function.Surjective (Γij i j))
    (hΓij_inv : ∀ i j : Fin k, i ≠ j → Function.LeftInverse (Γij j i) (Γij i j))
    (hΓ_mem : ∀ x : EuclideanSpace ℝ (Fin k),
      x ∈ Γ ↔ ∀ i j : Fin k, i < j → x.ofLp j = Γij i j (x.ofLp i))
    (hΓ_max : IsMaxCoordMonotone Γ)
    (hm : ∀ i : Fin k, potentialFromProj Γij i ∈ admissibleClass m₀ m₁ m₂ m₃) :
    0 < m₂ ∧
      (∀ i j : Fin k, i ≠ j → ContDiff ℝ 1 (Γij i j)) ∧
      (∀ i j : Fin k, i ≠ j → ∀ x : ℝ,
        1 / m₂ ≤ deriv (Γij i j) x ∧ deriv (Γij i j) x ≤ m₂) := by
  let f := potentialFromProj Γij
  have hcd := constructiond (by omega : 1 ≤ k) hΓij_prop hΓij_inv hΓ_mem
  have hcconj : IsCConjugate (coeTuple f) := hcd.2.2.2.2.mp hΓ_max
  have hzero : zeroSetGamma (coeTuple f) = Γ := hcd.2.2.2.1
  let g' : Fin k → ℝ → ℝ := fun i t ↦ deriv (f i) t + t
  let γ : Fin k → ℝ → ℝ := fun i s ↦ TauCeti.proximalMap (coeTuple f i) 1 s
  have hΓij_eq : ∀ (i j : Fin k), i ≠ j → Γij i j = fun t ↦ γ j (g' i t) := fun i j hij ↦ by
    funext t
    set s := g' i t
    have hx_mem : curveFromTuple (coeTuple f) s ∈ Γ := by
      rw [← hzero]
      exact curveFromTuple_mem_zeroSetGamma_of_isCConjugate (by omega : 1 ≤ k) hcconj s
    have hxi : (curveFromTuple (coeTuple f) s).ofLp i = t := by
      rw [curveFromTuple_apply_ofLp, show coeTuple f i = fun u ↦ (f i u : EReal) from
        funext (coeTuple_apply f i)]
      exact proximalMap_deriv_add_id_of_admissible (hm i) t
    have hxj : (curveFromTuple (coeTuple f) s).ofLp j = γ j s := by
      rw [curveFromTuple_apply_ofLp]
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hrel := (hΓ_mem _).mp hx_mem i j hlt
      rw [hxi, hxj] at hrel; exact hrel.symm
    · have hrel := (hΓ_mem _).mp hx_mem j i hgt
      rw [hxi, hxj] at hrel
      have happ := congrArg (Γij i j) hrel
      rwa [hΓij_inv j i hij.symm (γ j s)] at happ
  have hΓij_c1 : ∀ i j : Fin k, i ≠ j → ContDiff ℝ 1 (Γij i j) := fun i j hij ↦ by
    rw [hΓij_eq i j hij]
    have hγ_c1 : ContDiff ℝ 1 (γ j) := by
      have heq : γ j = fun s ↦ TauCeti.proximalMap (fun u ↦ (f j u : EReal)) 1 s := by
        ext s; dsimp [γ]; rw [show coeTuple f j = fun u ↦ (f j u : EReal) from
          funext (coeTuple_apply f j)]
      rw [heq]
      exact contDiff_one_proximalMap_of_admissible (hm j)
    have hg'_c1 : ContDiff ℝ 1 (g' i) := by
      have h1 : ContDiff ℝ 1 (deriv (f i)) :=
        (mem_admissibleClass_iff.mp (hm i)).1.deriv'
      exact h1.add contDiff_id
    exact hγ_c1.comp hg'_c1
  have hderiv_nonneg : ∀ (i j : Fin k), i ≠ j → ∀ x : ℝ, 0 ≤ deriv (Γij i j) x :=
    fun i j hij x ↦ (hΓij_prop i j hij).2.1.monotone.deriv_nonneg
  have hf_deriv : ∀ (i : Fin k) (x : ℝ),
      deriv (f i) x = ∑ j ∈ Finset.univ.erase i, Γij i j x := fun i x ↦ by
    have hd : HasDerivAt (f i) (∑ j : Fin k, if j ≠ i then Γij i j x else 0) x := by
      have heq : f i = fun t ↦ ∑ j : Fin k,
          if j < i then ∫ u in (Γij j i 0)..t, Γij i j u
          else if i < j then ∫ u in (0 : ℝ)..t, Γij i j u else 0 :=
        funext (potentialFromProj_def Γij i)
      rw [heq]
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      rcases lt_trichotomy j i with hji | rfl | hij
      · simp only [hji, ↓reduceIte, hji.ne, ne_eq, not_false_eq_true]
        have hc := (hΓij_prop i j hji.ne.symm).1
        exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
          hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
      · simp only [lt_self_iff_false, ↓reduceIte, ne_eq, not_true_eq_false]
        exact hasDerivAt_const x (0 : ℝ)
      · simp only [hij.not_gt, ↓reduceIte, hij, hij.ne', ne_eq, not_false_eq_true]
        have hc := (hΓij_prop i j hij.ne).1
        exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
          hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    rw [hd.deriv, ← Finset.sum_filter]
    congr 1; ext j; simp [Finset.mem_erase]
  have hf_deriv2 : ∀ (i : Fin k) (x : ℝ),
      iteratedDeriv 2 (f i) x = ∑ j ∈ Finset.univ.erase i, deriv (Γij i j) x := fun i x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have heq : deriv (f i) = fun t ↦ ∑ j ∈ Finset.univ.erase i, Γij i j t :=
      funext (hf_deriv i)
    rw [heq]
    have hd : HasDerivAt (fun t ↦ ∑ j ∈ Finset.univ.erase i, Γij i j t)
        (∑ j ∈ Finset.univ.erase i, deriv (Γij i j) x) x :=
      HasDerivAt.fun_sum fun j hj ↦
        ((hΓij_c1 i j (Finset.ne_of_mem_erase hj).symm).differentiable (by decide) x).hasDerivAt
    exact hd.deriv
  have hderiv_le : ∀ (i j : Fin k), i ≠ j → ∀ x : ℝ, deriv (Γij i j) x ≤ m₂ := fun i j hij x ↦ by
    have hsingle := Finset.single_le_sum (fun l hl ↦
      hderiv_nonneg i l (Finset.ne_of_mem_erase hl).symm x)
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
    rw [← hf_deriv2 i x] at hsingle
    exact hsingle.trans ((mem_admissibleClass_iff.mp (hm i)).2.2.2.1 x).2
  have hchain : ∀ (i j : Fin k), i ≠ j → ∀ x : ℝ,
      deriv (Γij j i) (Γij i j x) * deriv (Γij i j) x = 1 := fun i j hij x ↦ by
    have hd1 : HasDerivAt (Γij i j) (deriv (Γij i j) x) x :=
      ((hΓij_c1 i j hij).differentiable (by decide) x).hasDerivAt
    have hd2 : HasDerivAt (Γij j i) (deriv (Γij j i) (Γij i j x)) (Γij i j x) :=
      ((hΓij_c1 j i hij.symm).differentiable (by decide) (Γij i j x)).hasDerivAt
    have hcomp := hd2.comp x hd1
    have hid : (Γij j i ∘ Γij i j) = id := funext (hΓij_inv i j hij)
    rw [hid] at hcomp
    exact hcomp.unique (hasDerivAt_id x)
  have hm₂_pos : 0 < m₂ := by
    let i₀ : Fin k := ⟨0, by omega⟩
    let j₀ : Fin k := ⟨1, by omega⟩
    have hne : i₀ ≠ j₀ := by intro h; exact absurd (Fin.mk.inj h) (by decide)
    have hprod := hchain i₀ j₀ hne 0
    have hle1 := hderiv_le j₀ i₀ hne.symm (Γij i₀ j₀ 0)
    have hpos1 : 0 < deriv (Γij j₀ i₀) (Γij i₀ j₀ 0) := by
      by_contra hle0
      have h0 : deriv (Γij j₀ i₀) (Γij i₀ j₀ 0) = 0 :=
        le_antisymm (not_lt.mp hle0) (hderiv_nonneg j₀ i₀ hne.symm _)
      rw [h0, zero_mul] at hprod; norm_num at hprod
    exact hpos1.trans_le hle1
  refine ⟨hm₂_pos, hΓij_c1, fun i j hij x ↦ ⟨?_, hderiv_le i j hij x⟩⟩
  rw [div_le_iff₀ hm₂_pos, mul_comm]
  have hprod := hchain i j hij x
  have hle := hderiv_le j i hij.symm (Γij i j x)
  have hnn := hderiv_nonneg i j hij x
  nlinarith

end PotentialPrime

end Papers.arxiv_2501_06975
