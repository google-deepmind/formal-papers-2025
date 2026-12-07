module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhun Gou, Nan-Jing Huang, Jian-Hao Kang,
   Jen-Chih Yao, "Nash Equilibria of Noncooperative/Mixed Differential Games with Density
   Constraints in Infinite Dimensions", arXiv:2508.07623 (v2), https://arxiv.org/abs/2508.07623.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07623.Stability
public import Papers.arxiv_2508_07623.WaterFilling

/-!
# Existence, Uniqueness, Water-Filling Iteration, and Stability of Mixed Nash Equilibria

This module formalizes Section 4 of Gou, Huang, Kang, and Yao (`arXiv:2508.07623v2`), establishing
the equivalence between mixed Nash equilibria (MNEs) and their componentwise and product-space
infinite-dimensional variational inequalities (ID-VIs), the coordinatewise block formulation of the
perturbed MNE variational inequality, projected water-filling contraction iteration with Lagrange
multiplier convergence, and stability of MNEs, value functions, and overall weighted aggregate
payoffs (OWAPs) under negative definiteness of `P^{\mathrm{MNE}}`, formalized in Lean with
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_07623.IsComponentwiseMNEVI`,
  `Papers.arxiv_2508_07623.isComponentwiseMNEVI_iff_isMNEVI`,
  `Papers.arxiv_2508_07623.IsMNE.isComponentwiseMNEVI`, `Papers.arxiv_2508_07623.IsMNE.isMNEVI`,
  `Papers.arxiv_2508_07623.IsMNEVI.isMNE`,
  `Papers.arxiv_2508_07623.isMNE_iff_isMNEVI_of_nonpos`,
  `Papers.arxiv_2508_07623.isMNE_iff_isMNEVI`,
  `Papers.arxiv_2508_07623.isMNE_iff_isComponentwiseMNEVI`,
  `Papers.arxiv_2508_07623.not_isMNE_constOne_nneErrataCounterexampleGame`:
  componentwise and product-space MNE variational inequalities (Eq. (37), Problem 4.1),
  equivalence with Problem 2.2 (`IsMNE`) under negative semidefiniteness/definiteness, and
  counterexample witnessing necessity of negative semidefiniteness for `IsMNEVI → IsMNE`.
- `Papers.arxiv_2508_07623.isPerturbedMNEVI_iff_componentwise`,
  `Papers.arxiv_2508_07623.isPerturbedMNEVI_iff_coord`:
  coordinatewise and explicit block-integral characterization of Problem 4.2 (`IsPerturbedMNEVI`).
- `Papers.arxiv_2508_07623.IsMNEStable`, `Papers.arxiv_2508_07623.IsMNEPayoffStable`,
  `Papers.arxiv_2508_07623.IsMNEOWAPStable`:
  stability predicates for MNE strategies, value functions, and OWAPs.
- `Papers.arxiv_2508_07623.mneStepMap`, `Papers.arxiv_2508_07623.mneIterSeq`,
  `Papers.arxiv_2508_07623.mneLagrangeSeq`,
  `Papers.arxiv_2508_07623.mneIterSeq_succ_eq_waterFilling`,
  `Papers.arxiv_2508_07623.existsUnique_isMNEVI`, `Papers.arxiv_2508_07623.existsUnique_isMNE`,
  `Papers.arxiv_2508_07623.tendsto_mneIterSeq`,
  `Papers.arxiv_2508_07623.tendsto_mneLagrangeSeq`,
  `Papers.arxiv_2508_07623.eventually_existsUnique_isPerturbedMNEVI`,
  `Papers.arxiv_2508_07623.tendsto_perturbedMNEVI`,
  `Papers.arxiv_2508_07623.tendsto_perturbedMNEPayoffVector`,
  `Papers.arxiv_2508_07623.tendsto_perturbedMNEOWAP`,
  `Papers.arxiv_2508_07623.isMNEStable_of_isNegativeDefiniteOperator`,
  `Papers.arxiv_2508_07623.isMNEPayoffStable_of_isNegativeDefiniteOperator`,
  `Papers.arxiv_2508_07623.isMNEOWAPStable_of_isNegativeDefiniteOperator`:
  Theorem 4.1: unique existence of MNEs, geometric convergence of projected
  water-filling iterates (Eq. (38)) and multipliers, and stability under negative definiteness.

## Source correspondence

Anchored to `Gou-2025_Cournot_game.tex` (`arXiv:2508.07623v2`):

- Problem 2.2 (lines 182–186), Section 4 (Eq. (37), lines 849–852), and
  Problem 4.1 (lines 863–866):
  `IsComponentwiseMNEVI`, `isComponentwiseMNEVI_iff_isMNEVI`, `IsMNE.isComponentwiseMNEVI`,
  `IsMNE.isMNEVI`, `IsMNEVI.isMNE`, `isMNE_iff_isMNEVI_of_nonpos`, `isMNE_iff_isMNEVI`,
  `isMNE_iff_isComponentwiseMNEVI`, `not_isMNE_constOne_nneErrataCounterexampleGame`.
- Problem 4.2 (lines 868–886):
  `isPerturbedMNEVI_iff_componentwise`, `isPerturbedMNEVI_iff_coord`.
- MNE stability definitions (Eq. (30) and Remark 3.4, line 887) and Theorem 4.1
  (lines 888–898, Eq. (38)):
  `IsMNEStable`, `IsMNEPayoffStable`, `IsMNEOWAPStable`, `mneStepMap`, `mneIterSeq`,
  `mneLagrangeSeq`, `mneIterSeq_succ_eq_waterFilling`, `existsUnique_isMNEVI`,
  `existsUnique_isMNE`, `tendsto_mneIterSeq`, `tendsto_mneLagrangeSeq`,
  `eventually_existsUnique_isPerturbedMNEVI`, `tendsto_perturbedMNEVI`,
  `tendsto_perturbedMNEPayoffVector`, `tendsto_perturbedMNEOWAP`,
  `isMNEStable_of_isNegativeDefiniteOperator`, `isMNEPayoffStable_of_isNegativeDefiniteOperator`,
  `isMNEOWAPStable_of_isNegativeDefiniteOperator`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2508_07623

/-! ### Componentwise and Product-Space MNE Variational Inequalities -/

/-- Componentwise infinite-dimensional variational inequality (Eq. (37)) for the mixed
differential game: `u ∈ U^n` and `⟪(P^{\mathrm{MNE}} u + Q)_i, Z_i - u_i⟫_H ≤ 0` for every market
`i` and every admissible density `Z_i ∈ U`. -/
@[expose] def IsComponentwiseMNEVI {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) : Prop :=
  u ∈ admissibleMarketSet a b n ∧
    ∀ i : Fin n, ∀ Z_i ∈ admissibleDensitySet a b,
      ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, Z_i - u i⟫ ≤ 0

/-- Definitional unfolding of `IsComponentwiseMNEVI`. -/
theorem isComponentwiseMNEVI_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) :
    IsComponentwiseMNEVI G hsT u =
      (u ∈ admissibleMarketSet a b n ∧
        ∀ i : Fin n, ∀ Z_i ∈ admissibleDensitySet a b,
          ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, Z_i - u i⟫ ≤ 0) :=
  rfl

@[grind =]
theorem isComponentwiseMNEVI_iff {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {hsT : s ≤ T} {u : MarketL2 a b n} :
    IsComponentwiseMNEVI G hsT u ↔
      u ∈ admissibleMarketSet a b n ∧
        ∀ i : Fin n, ∀ Z_i ∈ admissibleDensitySet a b,
          ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, Z_i - u i⟫ ≤ 0 :=
  Iff.rfl

/-- Equivalence between the componentwise mixed variational inequality `IsComponentwiseMNEVI`
(Eq. (37)) and the product-space variational inequality `IsMNEVI` (Problem 4.1). -/
theorem isComponentwiseMNEVI_iff_isMNEVI {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (u : MarketL2 a b n) :
    IsComponentwiseMNEVI G hsT u ↔ IsMNEVI G hsT u := by
  rw [isComponentwiseMNEVI_iff, isMNEVI_iff]
  refine and_congr_right fun hu ↦ ⟨fun hcomp Z hZ ↦ ?_, fun hprod i Z_i hZ_i ↦ ?_⟩
  · rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [PiLp.add_apply, PiLp.sub_apply]
    exact hcomp i (Z i) ((mem_admissibleMarketSet_iff.mp hZ) i)
  · have hupd_mem := updateMarketStrategy_mem_admissibleMarketSet hu i hZ_i
    have htest := hprod (updateMarketStrategy u i Z_i) hupd_mem
    rw [PiLp.inner_apply] at htest
    have hsum : ∑ j : Fin n,
        ⟪(mneGameOperator G hsT u + gamePayoffConst G hsT) j,
          (updateMarketStrategy u i Z_i - u) j⟫ =
        ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, Z_i - u i⟫ := by
      rw [Finset.sum_eq_single i]
      · rw [PiLp.add_apply, PiLp.sub_apply, updateMarketStrategy_same]
      · intro j _ hji
        rw [PiLp.sub_apply, updateMarketStrategy_ne _ _ hji, sub_self, inner_zero_right]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rwa [hsum] at htest

/-- Unconditional necessary condition for a mixed Nash equilibrium (Problem 2.2):
every `IsMNE G hsT u` satisfies `IsComponentwiseMNEVI G hsT u` (Eq. (37)). -/
theorem IsMNE.isComponentwiseMNEVI {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {hsT : s ≤ T} {u : MarketL2 a b n} (h : IsMNE G hsT u) :
    IsComponentwiseMNEVI G hsT u := by
  rw [isComponentwiseMNEVI_iff]
  refine ⟨h.1, fun i Z_i hZ_i ↦ ?_⟩
  have hu_i : u i ∈ admissibleDensitySet a b := (mem_admissibleMarketSet_iff.mp h.1) i
  let d_i : SpatialL2 a b := Z_i - u i
  let e_d : MarketL2 a b n := WithLp.toLp 2 (Pi.single i d_i)
  let c₁ : ℝ := ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, d_i⟫
  let c₂ : ℝ := (2 : ℝ)⁻¹ * ⟪mneGameOperator G hsT e_d i, d_i⟫
  have hdiv : ∀ t ∈ Ioo (0 : ℝ) 1, c₁ + t * c₂ ≤ 0 := by
    intro t ht
    let v_t : SpatialL2 a b := (1 - t) • u i + t • Z_i
    have hv_mem : v_t ∈ admissibleDensitySet a b :=
      convex_admissibleDensitySet a b hu_i hZ_i (sub_nonneg.mpr ht.2.le) ht.1.le
        (sub_add_cancel 1 t)
    have hdiff_v : v_t - u i = t • d_i := by
      dsimp only [v_t, d_i]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hsingle : (WithLp.toLp 2 (Pi.single i (v_t - u i)) : MarketL2 a b n) = t • e_d := by
      refine PiLp.ext fun j ↦ ?_
      rcases eq_or_ne j i with rfl | hji
      · simp [e_d, hdiff_v]
      · simp [e_d, hji]
    have hexp := inner_playerPayoffMap_sub_eq G hsT u i v_t
    rw [hsingle, hdiff_v, map_smul, PiLp.smul_apply, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right] at hexp
    have hpay : ⟪v_t, playerPayoffMap G hsT u i v_t⟫ - ⟪u i, marketPayoff G hsT u i⟫ ≤ 0 :=
      sub_nonpos.mpr (h.2 i v_t hv_mem)
    have hmul : t * (c₁ + t * c₂) ≤ 0 := by
      have heq : t * (c₁ + t * c₂) =
          ⟪v_t, playerPayoffMap G hsT u i v_t⟫ - ⟪u i, marketPayoff G hsT u i⟫ := by
        dsimp only [c₁, c₂]
        linarith
      rwa [heq]
    by_contra hgt
    push Not at hgt
    have hpos : 0 < t * (c₁ + t * c₂) := mul_pos ht.1 hgt
    linarith
  have htend : Tendsto (fun t : ℝ ↦ c₁ + t * c₂) (𝓝[>] (0 : ℝ)) (𝓝 c₁) := by
    have ht0 : Tendsto (fun t : ℝ ↦ c₁ + t * c₂) (𝓝[>] (0 : ℝ)) (𝓝 (c₁ + 0 * c₂)) :=
      tendsto_const_nhds.add (continuousWithinAt_id.mul tendsto_const_nhds)
    simpa using ht0
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), c₁ + t * c₂ ≤ 0 := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht
    exact hdiv t ht
  exact le_of_tendsto htend hev

/-- Unconditional necessary condition for a mixed Nash equilibrium: every `IsMNE G hsT u`
satisfies the product-space variational inequality `IsMNEVI G hsT u` (Problem 4.1). -/
theorem IsMNE.isMNEVI {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {hsT : s ≤ T} {u : MarketL2 a b n} (h : IsMNE G hsT u) :
    IsMNEVI G hsT u :=
  (isComponentwiseMNEVI_iff_isMNEVI G hsT u).mp h.isComponentwiseMNEVI

/-- Sufficient condition for `IsMNEVI G hsT u` to yield a mixed Nash equilibrium `IsMNE G hsT u`:
holds whenever `P^{\mathrm{MNE}}` is negative semidefinite (`∀ Z, ⟪P^{\mathrm{MNE}} Z, Z⟫ ≤ 0`). -/
theorem IsMNEVI.isMNE {a b s T : ℝ} {n : ℕ} {G : DifferentialGame a b s T n}
    {hsT : s ≤ T} {u : MarketL2 a b n} (h : IsMNEVI G hsT u)
    (hnd : ∀ Z : MarketL2 a b n, ⟪mneGameOperator G hsT Z, Z⟫ ≤ 0) :
    IsMNE G hsT u := by
  have hcomp := (isComponentwiseMNEVI_iff_isMNEVI G hsT u).mpr h
  rw [isMNE_iff]
  refine ⟨h.1, fun i v_i hv_i ↦ ?_⟩
  let w : MarketL2 a b n := WithLp.toLp 2 (Pi.single i (v_i - u i))
  have hw_inner : ⟪mneGameOperator G hsT w i, v_i - u i⟫ = ⟪mneGameOperator G hsT w, w⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · have hwi : w i = v_i - u i := by simp [w]
      rw [hwi]
    · intro j _ hji
      have hwj : w j = 0 := by simp [w, hji]
      rw [hwj, inner_zero_right]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  have hquad : (2 : ℝ)⁻¹ * ⟪mneGameOperator G hsT w i, v_i - u i⟫ ≤ 0 := by
    rw [hw_inner]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hnd w)
  have hlin : ⟪mneGameOperator G hsT u i + gamePayoffConst G hsT i, v_i - u i⟫ ≤ 0 :=
    hcomp.2 i v_i hv_i
  have hexp := inner_playerPayoffMap_sub_eq G hsT u i v_i
  linarith

/-- Whenever `mneGameOperator G hsT` is negative definite with modulus `ε'_P ≥ 0`, every solution of
`IsMNEVI G hsT u` is a mixed Nash equilibrium `IsMNE G hsT u`. -/
theorem IsMNEVI.isMNE_of_isNegativeDefiniteOperator {a b s T : ℝ} {n : ℕ}
    {G : DifferentialGame a b s T n} {hsT : s ≤ T} {ε'_P : ℝ} (hεP : 0 ≤ ε'_P)
    (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    {u : MarketL2 a b n} (h : IsMNEVI G hsT u) :
    IsMNE G hsT u := by
  refine h.isMNE fun Z ↦ ?_
  have hZ := isNegativeDefiniteOperator_iff.mp hP Z
  have hnonneg : 0 ≤ ε'_P * ‖Z‖ ^ 2 := mul_nonneg hεP (sq_nonneg _)
  linarith

/-- Equivalence between mixed Nash equilibria (Problem 2.2) and the product-space
mixed variational inequality (Problem 4.1) under negative definiteness of
`P^{\mathrm{MNE}}` (`0 ≤ ε'_P`). -/
theorem isMNE_iff_isMNEVI {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    {ε'_P : ℝ} (hεP : 0 ≤ ε'_P) (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    (u : MarketL2 a b n) :
    IsMNE G hsT u ↔ IsMNEVI G hsT u :=
  ⟨IsMNE.isMNEVI, fun h ↦ h.isMNE_of_isNegativeDefiniteOperator hεP hP⟩

/-- Equivalence between mixed Nash equilibria (Problem 2.2) and the componentwise
mixed variational inequality (Eq. (37)) under negative definiteness of `P^{\mathrm{MNE}}`
(`0 ≤ ε'_P`). -/
theorem isMNE_iff_isComponentwiseMNEVI {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε'_P : ℝ} (hεP : 0 ≤ ε'_P)
    (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT)) (u : MarketL2 a b n) :
    IsMNE G hsT u ↔ IsComponentwiseMNEVI G hsT u :=
  (isMNE_iff_isMNEVI G hsT hεP hP u).trans (isComponentwiseMNEVI_iff_isMNEVI G hsT u).symm

/-- Equivalence between mixed Nash equilibria (Problem 2.2) and the product-space
mixed variational inequality (Problem 4.1) under negative semidefiniteness of
`P^{\mathrm{MNE}}` (`∀ Z, ⟪P^{\mathrm{MNE}} Z, Z⟫ ≤ 0`). -/
theorem isMNE_iff_isMNEVI_of_nonpos {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (hnd : ∀ Z : MarketL2 a b n, ⟪mneGameOperator G hsT Z, Z⟫ ≤ 0)
    (u : MarketL2 a b n) :
    IsMNE G hsT u ↔ IsMNEVI G hsT u :=
  ⟨IsMNE.isMNEVI, fun h ↦ h.isMNE hnd⟩

/-- Equivalence between mixed Nash equilibria (Problem 2.2) and the componentwise
mixed variational inequality (Eq. (37)) under negative semidefiniteness of
`P^{\mathrm{MNE}}`. -/
theorem isMNE_iff_isComponentwiseMNEVI_of_nonpos {a b s T : ℝ} {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (hnd : ∀ Z : MarketL2 a b n, ⟪mneGameOperator G hsT Z, Z⟫ ≤ 0)
    (u : MarketL2 a b n) :
    IsMNE G hsT u ↔ IsComponentwiseMNEVI G hsT u :=
  (isMNE_iff_isMNEVI_of_nonpos G hsT hnd u).trans (isComponentwiseMNEVI_iff_isMNEVI G hsT u).symm

private lemma mneGameOperator_nneErrataCounterexampleGame :
    mneGameOperator nneErrataCounterexampleGame zero_le_one =
      (2 : ℝ) • ContinuousLinearMap.id ℝ (MarketL2 0 1 1) := by
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine PiLp.ext fun i ↦ ?_
  rcases Subsingleton.elim i 0 with rfl
  have h1 : nneGameOperator nneErrataCounterexampleGame zero_le_one =
      ContinuousLinearMap.id ℝ (MarketL2 0 1 1) := nneGameOperator_nneErrataCounterexampleGame
  rw [mneGameOperator_apply_eq_nneGameOperator_add]
  have hblock : nneBlockEntry nneErrataCounterexampleGame zero_le_one 0 0 =
      ContinuousLinearMap.id ℝ (SpatialL2 0 1) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    let V : MarketL2 0 1 1 := WithLp.toLp 2 fun _ ↦ v
    have hV : nneGameOperator nneErrataCounterexampleGame zero_le_one V 0 = v := by
      rw [h1]
      rfl
    have hsum := nneGameOperator_apply_eq_sum nneErrataCounterexampleGame zero_le_one V 0
    rw [Finset.univ_unique, Finset.sum_singleton] at hsum
    exact hsum.symm.trans hV
  rw [h1, hblock, ContinuousLinearMap.adjoint_id]
  change u 0 + u 0 = ((2 : ℝ) • u) 0
  rw [PiLp.smul_apply, two_smul]

/-- Section 4 sharpness witness: on `nneErrataCounterexampleGame` (`P^{\mathrm{MNE}} = 2 I`,
`Q = 0`, which is positive definite rather than negative semidefinite), the uniform density
`u₀ = const 1` solves `IsMNEVI`, yet is not a mixed Nash equilibrium `IsMNE` (since
`errataCounterexampleDensity` achieves strictly larger payoff `2 > 1`). -/
theorem not_isMNE_constOne_nneErrataCounterexampleGame :
    let u₀ : MarketL2 0 1 1 := WithLp.toLp 2 fun _ ↦ constL2 0 1 1
    IsMNEVI nneErrataCounterexampleGame zero_le_one u₀ ∧
      ¬ IsMNE nneErrataCounterexampleGame zero_le_one u₀ := by
  intro u₀
  have hu₀_mem : u₀ ∈ admissibleMarketSet 0 1 1 := by
    rw [mem_admissibleMarketSet_iff]
    intro i
    fin_cases i
    simpa [u₀] using constL2_inv_sub_mem_admissibleDensitySet (zero_lt_one (α := ℝ))
  have hvi : IsMNEVI nneErrataCounterexampleGame zero_le_one u₀ := by
    rw [isMNEVI_iff, mneGameOperator_nneErrataCounterexampleGame,
      gamePayoffConst_nneErrataCounterexampleGame]
    refine ⟨hu₀_mem, fun Z hZ ↦ ?_⟩
    rw [add_zero, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      PiLp.inner_apply, Finset.univ_unique, Finset.sum_singleton, PiLp.sub_apply, inner_sub_right]
    have hz1 : ⟪u₀ default, Z default⟫ = 1 := by
      change ⟪constL2 0 1 1, Z default⟫ = 1
      rw [inner_constL2_one_left]
      exact admissibleDensitySet_integral_eq_one (mem_admissibleMarketSet_iff.mp hZ default)
    have hu1 : ⟪u₀ default, u₀ default⟫ = 1 := by
      change ⟪constL2 0 1 1, constL2 0 1 1⟫ = 1
      rw [real_inner_self_eq_norm_sq, norm_constL2_sq zero_le_one 1]
      norm_num
    simp only [conj_trivial, hz1, hu1, sub_self, mul_zero, le_refl]
  refine ⟨hvi, fun hmne ↦ ?_⟩
  have hv_mem : errataCounterexampleDensity 0 ∈ admissibleDensitySet 0 1 :=
    (mem_admissibleMarketSet_iff.mp isNNE_errataCounterexampleDensity.1) 0
  have hpay := (isMNE_iff.mp hmne).2 0 (errataCounterexampleDensity 0) hv_mem
  have hupd : updateMarketStrategy u₀ 0 (errataCounterexampleDensity 0) =
      errataCounterexampleDensity := by
    refine PiLp.ext fun i ↦ ?_
    rcases Subsingleton.elim i 0 with rfl
    rw [updateMarketStrategy_same]
  have hj : playerPayoffMap nneErrataCounterexampleGame zero_le_one u₀ 0
      (errataCounterexampleDensity 0) = errataCounterexampleDensity 0 := by
    rw [playerPayoffMap_def, hupd, marketPayoff_eq_nneGameOperator_add,
      nneGameOperator_nneErrataCounterexampleGame, gamePayoffConst_nneErrataCounterexampleGame]
    simp
  have hm : marketPayoff nneErrataCounterexampleGame zero_le_one u₀ 0 = u₀ 0 := by
    rw [marketPayoff_eq_nneGameOperator_add, nneGameOperator_nneErrataCounterexampleGame,
      gamePayoffConst_nneErrataCounterexampleGame]
    simp
  rw [hj, hm] at hpay
  have hu_norm : ⟪u₀ 0, u₀ 0⟫ = 1 := by
    change ⟪constL2 0 1 1, constL2 0 1 1⟫ = 1
    rw [real_inner_self_eq_norm_sq, norm_constL2_sq zero_le_one 1]
    norm_num
  rw [hu_norm, errataCounterexampleDensity_inner_self] at hpay
  norm_num at hpay

/-! ### Coordinatewise Characterization of Perturbed MNE Variational Inequalities -/

/-- Coordinatewise variational inequality equivalence for `IsPerturbedMNEVI G_k hsT ε₁ ε₂ v_k`. -/
theorem isPerturbedMNEVI_iff_componentwise {a b s T : ℝ} {n : ℕ}
    (G_k : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₁ : ℝ)
    (ε₂ : EuclideanSpace ℝ (Fin n)) (v_k : MarketL2 a b n) :
    IsPerturbedMNEVI G_k hsT ε₁ ε₂ v_k ↔
      v_k ∈ perturbedMarketSet a b ε₁ ε₂ ∧
        ∀ i : Fin n, ∀ Z_i : SpatialL2 a b,
          ⟪Z_i, constL2 a b 1⟫ = 1 + ε₁ →
          (∀ᵐ x ∂spatialMeasure a b, ε₂ i ≤ Z_i x) →
          ⟪mneGameOperator G_k hsT v_k i + gamePayoffConst G_k hsT i, Z_i - v_k i⟫ ≤ 0 := by
  rw [isPerturbedMNEVI_iff]
  refine and_congr_right fun hv ↦ ⟨fun hprod i Z_i hZ_int hZ_ae ↦ ?_, fun hcoord Z hZ ↦ ?_⟩
  · have hupd_mem : updateMarketStrategy v_k i Z_i ∈ perturbedMarketSet a b ε₁ ε₂ := by
      rw [mem_perturbedMarketSet_iff] at hv ⊢
      intro j
      rcases eq_or_ne j i with rfl | hji
      · rw [inner_marketBasisConst, updateMarketStrategy_same]
        exact ⟨hZ_int, hZ_ae⟩
      · rw [inner_marketBasisConst, updateMarketStrategy_ne _ _ hji]
        simpa [inner_marketBasisConst] using hv j
    have htest := hprod (updateMarketStrategy v_k i Z_i) hupd_mem
    rw [PiLp.inner_apply] at htest
    have hsum : ∑ j : Fin n,
        ⟪(mneGameOperator G_k hsT v_k + gamePayoffConst G_k hsT) j,
          (updateMarketStrategy v_k i Z_i - v_k) j⟫ =
        ⟪mneGameOperator G_k hsT v_k i + gamePayoffConst G_k hsT i, Z_i - v_k i⟫ := by
      rw [Finset.sum_eq_single i]
      · rw [PiLp.add_apply, PiLp.sub_apply, updateMarketStrategy_same]
      · intro j _ hji
        rw [PiLp.sub_apply, updateMarketStrategy_ne _ _ hji, sub_self, inner_zero_right]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rwa [hsum] at htest
  · rw [PiLp.inner_apply]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    rw [PiLp.add_apply, PiLp.sub_apply]
    obtain ⟨hZ_int, hZ_ae⟩ := mem_perturbedMarketSet_iff.mp hZ i
    rw [inner_marketBasisConst] at hZ_int
    exact hcoord i (Z i) hZ_int hZ_ae

/-- Explicit block-system coordinatewise characterization of Problem 4.2
(`IsPerturbedMNEVI G_k hsT ε₁ ε₂ v_k`): `v_k ∈ U_ε^n` and for each market `i`,
`⟪∫_s^T \mathcal{P}_{ik}(t) v_{ik} dt + ∑_{j ≠ i} ∫_s^T Y_{ik}(t) B_{ijk}(t) v_{jk} dt +`
`\overline{Y}_{ik}, Z_i - v_{ik}⟫_H ≤ 0` for all `Z_i ∈ H` satisfying `⟪Z_i, 1⟫_H = 1 + ε₁` and
`Z_i(x) ≥ ε₂^{(i)}` a.e.

Note on source erratum: in `Gou-2025_Cournot_game.tex` line 879, the `(2, n)` entry of `P_k(t)` is
printed as `Y_2(t) B_{2nk}(t)` with unsubscripted `Y_2(t)` instead of `Y_{2k}(t) B_{2nk}(t)`;
the theorem uses the perturbed backward operator `backwardOperator G_k hsT i t` (`Y_{ik}(t)`)
consistently across every row `i`. -/
theorem isPerturbedMNEVI_iff_coord {a b s T : ℝ} {n : ℕ}
    (G_k : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₁ : ℝ)
    (ε₂ : EuclideanSpace ℝ (Fin n)) (v_k : MarketL2 a b n) :
    IsPerturbedMNEVI G_k hsT ε₁ ε₂ v_k ↔
      v_k ∈ perturbedMarketSet a b ε₁ ε₂ ∧
        ∀ i : Fin n, ∀ Z_i : SpatialL2 a b,
          ⟪Z_i, constL2 a b 1⟫ = 1 + ε₁ →
          (∀ᵐ x ∂spatialMeasure a b, ε₂ i ≤ Z_i x) →
          ⟪(iccIntegral hsT
              ⟨fun t ↦ mneDiagCurve G_k hsT i t (v_k i),
                (ContinuousLinearMap.apply ℝ (SpatialL2 a b) (v_k i)).continuous.comp
                  (mneDiagCurve G_k hsT i).continuous⟩ s T +
            ∑ j ∈ Finset.univ.erase i, iccIntegral hsT
              ⟨fun t ↦ backwardOperator G_k hsT i t (G_k.controlOp i j t (v_k j)),
                isBoundedBilinearMap_apply.continuous.comp
                  ((backwardOperator G_k hsT i).continuous.prodMk
                    ((ContinuousLinearMap.apply ℝ (SpatialL2 a b) (v_k j)).continuous.comp
                      (G_k.controlOp i j).continuous))⟩ s T) +
            gamePayoffConst G_k hsT i, Z_i - v_k i⟫ ≤ 0 := by
  rw [isPerturbedMNEVI_iff_componentwise G_k hsT ε₁ ε₂ v_k]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ forall_congr' fun Z_i ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  rw [mneGameOperator_apply_coord G_k hsT v_k i]

/-! ### Stability Predicates for Mixed Equilibria, Value Functions, and OWAPs -/

/-- Stability predicate (Eq. (30) for MNEs, line 887) for a mixed equilibrium strategy profile
`u ∈ H^n`: `lim_{k → ∞} ‖u - v_seq k‖_{H^n} = 0` whenever `(G_seq k, ε₁ k, ε₂ k)` satisfies
`TendstoPerturbedGame` and `v_seq k` eventually solves Problem 4.2 (`IsPerturbedMNEVI`). -/
@[expose] def IsMNEStable {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
    (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
    TendstoPerturbedGame G G_seq ε₁ ε₂ →
      (∀ᶠ k in atTop, IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
      Tendsto (fun k ↦ ‖u - v_seq k‖) atTop (𝓝 0)

/-- Definitional unfolding of `IsMNEStable`. -/
theorem isMNEStable_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsMNEStable G hsT u =
      ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
        (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
        TendstoPerturbedGame G G_seq ε₁ ε₂ →
          (∀ᶠ k in atTop, IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
          Tendsto (fun k ↦ ‖u - v_seq k‖) atTop (𝓝 0) := rfl

/-- Stability predicate (Remark 3.4 for MNEs, line 887) for the equilibrium value
function `\widehat{V} = P u + Q`: `lim_{k → ∞} ‖\widehat{V} - \widehat{W}_k‖_{H^n} = 0` along
perturbed MNE variational solutions `v_seq k`. -/
@[expose] def IsMNEPayoffStable {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n)
    (hsT : s ≤ T) (u : MarketL2 a b n) : Prop :=
  ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
    (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
    TendstoPerturbedGame G G_seq ε₁ ε₂ →
      (∀ᶠ k in atTop, IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
      Tendsto (fun k ↦ ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖)
        atTop (𝓝 0)

/-- Definitional unfolding of `IsMNEPayoffStable`. -/
theorem isMNEPayoffStable_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsMNEPayoffStable G hsT u =
      ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
        (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
        TendstoPerturbedGame G G_seq ε₁ ε₂ →
          (∀ᶠ k in atTop, IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
          Tendsto (fun k ↦ ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖)
            atTop (𝓝 0) := rfl

/-- Stability predicate (Eq. (30) for OWAPs at MNEs, line 887) for the overall weighted
aggregate payoff: `lim_{k → ∞} |⟪u, \widehat{V}⟫_{H^n} - ⟪v_seq k, \widehat{W}_k⟫_{H^n}| = 0`
along perturbed MNE variational solutions `v_seq k`. -/
@[expose] def IsMNEOWAPStable {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) : Prop :=
  ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
    (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
    TendstoPerturbedGame G G_seq ε₁ ε₂ →
      (∀ᶠ k in atTop, IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
      Tendsto
        (fun k ↦ |⟪u, payoffVector G hsT u⟫ - ⟪v_seq k, payoffVector (G_seq k) hsT (v_seq k)⟫|)
        atTop (𝓝 0)

/-- Definitional unfolding of `IsMNEOWAPStable`. -/
theorem isMNEOWAPStable_def {a b s T : ℝ} {n : ℕ} (G : DifferentialGame a b s T n) (hsT : s ≤ T)
    (u : MarketL2 a b n) :
    IsMNEOWAPStable G hsT u =
      ∀ (G_seq : ℕ → DifferentialGame a b s T n) (ε₁ : ℕ → ℝ)
        (ε₂ : ℕ → EuclideanSpace ℝ (Fin n)) (v_seq : ℕ → MarketL2 a b n),
        TendstoPerturbedGame G G_seq ε₁ ε₂ →
          (∀ᶠ k in atTop, IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) →
          Tendsto
            (fun k ↦
              |⟪u, payoffVector G hsT u⟫ - ⟪v_seq k, payoffVector (G_seq k) hsT (v_seq k)⟫|)
            atTop (𝓝 0) := rfl

/-! ### Theorem 4.1: Existence, Uniqueness, Water-Filling Iteration, and Stability of MNEs -/

/-- Projected contraction step map `u ↦ P_{U^n}(u + ε₀ • (P^{\mathrm{MNE}} u + Q))` for the mixed
differential game `G`, obtained by applying `projAffineStep` to `-mneGameOperator G hsT` and
`-gamePayoffConst G hsT`. -/
@[expose] noncomputable def mneStepMap {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (u : MarketL2 a b n) :
    MarketL2 a b n :=
  projAffineStep hab (-mneGameOperator G hsT) (-gamePayoffConst G hsT) ε₀ u

/-- Definitional unfolding of `mneStepMap`. -/
theorem mneStepMap_def {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (u : MarketL2 a b n) :
    mneStepMap hab G hsT ε₀ u =
      projAffineStep hab (-mneGameOperator G hsT) (-gamePayoffConst G hsT) ε₀ u := rfl

/-- Explicit projection formula
`mneStepMap hab G hsT ε₀ u = P_{U^n}(u + ε₀ • (P^{\mathrm{MNE}} u + Q))` matching Eq. (38). -/
@[simp, grind =]
theorem mneStepMap_apply {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (u : MarketL2 a b n) :
    mneStepMap hab G hsT ε₀ u =
      marketProjection hab n (u + ε₀ • (mneGameOperator G hsT u + gamePayoffConst G hsT)) := by
  rw [mneStepMap_def hab G hsT ε₀ u, projAffineStep_def]
  congr 1
  simp only [neg_apply, ← neg_add, smul_neg, sub_neg_eq_add]

/-- Projected fixed-point reformulation of `IsMNEVI G hsT u` when `0 < ε₀`. -/
theorem isMNEVI_iff_mneStepMap_fixed {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (u : MarketL2 a b n) :
    IsMNEVI G hsT u ↔ mneStepMap hab G hsT ε₀ u = u := by
  rw [isMNEVI_iff_isVariationalInequalitySol, mneStepMap_def]
  have hop : (fun z : MarketL2 a b n ↦ -(mneGameOperator G hsT z + gamePayoffConst G hsT)) =
      fun z ↦ (-mneGameOperator G hsT) z + (-gamePayoffConst G hsT) :=
    funext fun z ↦ neg_add (mneGameOperator G hsT z) (gamePayoffConst G hsT)
  simp_rw [hop]
  exact isVariationalInequalitySol_iff_projAffineStep_fixed hab
    (-mneGameOperator G hsT) (-gamePayoffConst G hsT) hε₀ u

/-- Contraction iteration sequence `u^{(m)}` (Eq. (38)) for the mixed differential game `G`
starting at the constant vector `(1, ..., 1) ∈ H^n`. -/
@[expose] noncomputable def mneIterSeq {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) : MarketL2 a b n :=
  projAffineIterSeq hab (-mneGameOperator G hsT) (-gamePayoffConst G hsT) ε₀
    (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m

/-- Definitional unfolding of `mneIterSeq`. -/
theorem mneIterSeq_def {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) :
    mneIterSeq hab G hsT ε₀ m =
      projAffineIterSeq hab (-mneGameOperator G hsT) (-gamePayoffConst G hsT) ε₀
        (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m := rfl

@[simp, grind =]
theorem mneIterSeq_zero {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) :
    mneIterSeq hab G hsT ε₀ 0 = WithLp.toLp 2 fun _ ↦ constL2 a b 1 := rfl

@[simp, grind =]
theorem mneIterSeq_succ {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) :
    mneIterSeq hab G hsT ε₀ (m + 1) = mneStepMap hab G hsT ε₀ (mneIterSeq hab G hsT ε₀ m) :=
  projAffineIterSeq_succ hab (-mneGameOperator G hsT) (-gamePayoffConst G hsT) ε₀
    (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m

/-- Water-filling Lagrange multiplier sequence `λ^{(m)} ∈ ℝ^n` (Eq. (38)) for the mixed
differential game `G`. -/
@[expose] noncomputable def mneLagrangeSeq {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) : EuclideanSpace ℝ (Fin n) :=
  projAffineLagrangeSeq hab (-mneGameOperator G hsT) (-gamePayoffConst G hsT) ε₀
    (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m

/-- Definitional unfolding of `mneLagrangeSeq`. -/
theorem mneLagrangeSeq_def {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) :
    mneLagrangeSeq hab G hsT ε₀ m =
      projAffineLagrangeSeq hab (-mneGameOperator G hsT) (-gamePayoffConst G hsT) ε₀
        (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m := rfl

/-- Water-filling characterization of `mneIterSeq` (Eq. (38)) with unique multiplier
`mneLagrangeSeq`. -/
theorem mneIterSeq_succ_eq_waterFilling {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) (ε₀ : ℝ) (m : ℕ) :
    let u_m := mneIterSeq hab G hsT ε₀ m
    let u_next := mneIterSeq hab G hsT ε₀ (m + 1)
    let lam := mneLagrangeSeq hab G hsT ε₀ m
    (∀ i : Fin n,
      u_next i = ((u_m + ε₀ • (mneGameOperator G hsT u_m + gamePayoffConst G hsT) -
        vecConstL2 a b lam) i) ⊔ 0) ∧
    (∀ i : Fin n, ⟪u_next, marketBasisConst a b n i⟫ = 1) ∧
    ∀ lam' : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n,
        u_next i = ((u_m + ε₀ • (mneGameOperator G hsT u_m + gamePayoffConst G hsT) -
          vecConstL2 a b lam') i) ⊔ 0) →
        lam' = lam := by
  have hwf := projAffineIterSeq_succ_eq_waterFilling hab (-mneGameOperator G hsT)
    (-gamePayoffConst G hsT) ε₀ (WithLp.toLp 2 fun _ ↦ constL2 a b 1) m
  have hrew : ∀ (w : MarketL2 a b n) (l : EuclideanSpace ℝ (Fin n)),
      w - ε₀ • ((-mneGameOperator G hsT) w + (-gamePayoffConst G hsT)) - vecConstL2 a b l =
        w + ε₀ • (mneGameOperator G hsT w + gamePayoffConst G hsT) - vecConstL2 a b l := by
    intro w l
    simp only [neg_apply, ← neg_add, smul_neg, sub_neg_eq_add]
  simpa only [mneIterSeq_def, mneLagrangeSeq_def, hrew] using hwf

/-- Unique existence of the fixed point of `mneStepMap hab G hsT ε₀` under negative definiteness of
`P^{\mathrm{MNE}}` (`0 < ε'_P`) and `ε₀ ∈ (0, 2 * ε'_P * ‖P^{\mathrm{MNE}}‖⁻¹ ^ 2)`. -/
theorem existsUnique_mneStepMap_fixed {a b s T : ℝ} (hab : a < b) {n : ℕ} [NeZero n]
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε'_P : ℝ} (hεP : 0 < ε'_P)
    (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 (2 * ε'_P * ‖mneGameOperator G hsT‖⁻¹ ^ 2)) :
    ∃! u : MarketL2 a b n, mneStepMap hab G hsT ε₀ u = u := by
  rw [← norm_neg (mneGameOperator G hsT)] at hε₀
  exact existsUnique_projAffineStep_fixed hab hεP
    ((isNegativeDefiniteOperator_iff_isCoerciveOperator_neg ε'_P (mneGameOperator G hsT)).mp hP)
    (-gamePayoffConst G hsT) hε₀

/-- Unique existence of the mixed variational inequality equilibrium `IsMNEVI G hsT` (Problem 4.1)
under negative definiteness of `mneGameOperator G hsT` (`0 < ε'_P`) for all `n : ℕ`. -/
theorem existsUnique_isMNEVI {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε'_P : ℝ} (hεP : 0 < ε'_P)
    (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT)) :
    ∃! u : MarketL2 a b n, IsMNEVI G hsT u := by
  simp_rw [isMNEVI_iff_isVariationalInequalitySol]
  have hop : (fun z : MarketL2 a b n ↦ -(mneGameOperator G hsT z + gamePayoffConst G hsT)) =
      fun z ↦ (-mneGameOperator G hsT) z + (-gamePayoffConst G hsT) :=
    funext fun z ↦ neg_add (mneGameOperator G hsT z) (gamePayoffConst G hsT)
  simp_rw [hop]
  exact existsUnique_isVariationalInequalitySol_affine hab n hεP
    ((isNegativeDefiniteOperator_iff_isCoerciveOperator_neg ε'_P (mneGameOperator G hsT)).mp hP)
    (-gamePayoffConst G hsT)

/-- Unique existence of a mixed Nash equilibrium `IsMNE G hsT` (Problem 2.2,
Theorem 4.1) under negative definiteness of `mneGameOperator G hsT` (`0 < ε'_P`). -/
theorem existsUnique_isMNE {a b s T : ℝ} (hab : a < b) {n : ℕ}
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε'_P : ℝ} (hεP : 0 < ε'_P)
    (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT)) :
    ∃! u : MarketL2 a b n, IsMNE G hsT u := by
  simp_rw [isMNE_iff_isMNEVI G hsT hεP.le hP]
  exact existsUnique_isMNEVI hab G hsT hεP hP

/-- Geometric convergence of the projected contraction iterates `mneIterSeq hab G hsT ε₀`
(Eq. (38)) to the unique fixed point `u` (which is also the unique `IsMNEVI` and `IsMNE`
solution) for `ε₀ ∈ (0, 2 * ε'_P * ‖P^{\mathrm{MNE}}‖⁻¹ ^ 2)`. -/
theorem tendsto_mneIterSeq {a b s T : ℝ} (hab : a < b) {n : ℕ} [NeZero n]
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε'_P : ℝ} (hεP : 0 < ε'_P)
    (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 (2 * ε'_P * ‖mneGameOperator G hsT‖⁻¹ ^ 2))
    {u : MarketL2 a b n} (hu : mneStepMap hab G hsT ε₀ u = u) :
    Tendsto (mneIterSeq hab G hsT ε₀) atTop (𝓝 u) := by
  rw [← norm_neg (mneGameOperator G hsT)] at hε₀
  exact tendsto_projAffineIterSeq hab hεP
    ((isNegativeDefiniteOperator_iff_isCoerciveOperator_neg ε'_P (mneGameOperator G hsT)).mp hP)
    (-gamePayoffConst G hsT) hε₀ _ hu

/-- Convergence of the water-filling Lagrange multiplier sequence `mneLagrangeSeq hab G hsT ε₀`
(Eq. (38)) to the unique equilibrium multiplier vector `λ` satisfying the fixed-point
water-filling equation `u_i = ((u + ε₀ • (P^{\mathrm{MNE}} u + Q) - vecConstL2 a b λ)_i) ⊔ 0`. -/
theorem tendsto_mneLagrangeSeq {a b s T : ℝ} (hab : a < b) {n : ℕ} [NeZero n]
    (G : DifferentialGame a b s T n) (hsT : s ≤ T) {ε'_P : ℝ} (hεP : 0 < ε'_P)
    (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    {ε₀ : ℝ} (hε₀ : ε₀ ∈ Ioo 0 (2 * ε'_P * ‖mneGameOperator G hsT‖⁻¹ ^ 2))
    {u : MarketL2 a b n} (hu : mneStepMap hab G hsT ε₀ u = u) :
    ∃! lam : EuclideanSpace ℝ (Fin n),
      (∀ i : Fin n,
        u i = ((u + ε₀ • (mneGameOperator G hsT u + gamePayoffConst G hsT) -
          vecConstL2 a b lam) i) ⊔ 0) ∧
      (∀ i : Fin n, ⟪u, marketBasisConst a b n i⟫ = 1) ∧
      Tendsto (mneLagrangeSeq hab G hsT ε₀) atTop (𝓝 lam) := by
  rw [← norm_neg (mneGameOperator G hsT)] at hε₀
  have hlim := tendsto_projAffineLagrangeSeq hab hεP
    ((isNegativeDefiniteOperator_iff_isCoerciveOperator_neg ε'_P (mneGameOperator G hsT)).mp hP)
    (-gamePayoffConst G hsT) hε₀ (WithLp.toLp 2 fun _ ↦ constL2 a b 1) hu
  have hrew : ∀ l : EuclideanSpace ℝ (Fin n),
      u - ε₀ • ((-mneGameOperator G hsT) u + (-gamePayoffConst G hsT)) - vecConstL2 a b l =
        u + ε₀ • (mneGameOperator G hsT u + gamePayoffConst G hsT) - vecConstL2 a b l := by
    intro l
    simp only [neg_apply, ← neg_add, smul_neg, sub_neg_eq_add]
  have hseq : projAffineLagrangeSeq hab (-mneGameOperator G hsT) (-gamePayoffConst G hsT) ε₀
      (WithLp.toLp 2 fun _ ↦ constL2 a b 1) = mneLagrangeSeq hab G hsT ε₀ := rfl
  simpa only [hseq, hrew] using hlim

private lemma tendsto_neg_sub_norm {E : Type*} [SeminormedAddCommGroup E] {x : E} {y : ℕ → E}
    (h : Tendsto (fun k ↦ ‖x - y k‖) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ‖(-x) - (-y k)‖) atTop (𝓝 0) := by
  have heq : (fun k ↦ ‖(-x) - (-y k)‖) = fun k ↦ ‖x - y k‖ :=
    funext fun k ↦ by rw [← neg_sub', norm_neg]
  rwa [heq]

private lemma eventually_norm_le_add_one {E : Type*} [SeminormedAddCommGroup E] {u : E}
    {v : ℕ → E} (h : Tendsto (fun k ↦ ‖u - v k‖) atTop (𝓝 0)) :
    ∀ᶠ k in atTop, ‖v k‖ ≤ ‖u‖ + 1 := by
  filter_upwards [h.eventually (gt_mem_nhds one_pos)] with k hk
  calc ‖v k‖ = ‖u - (u - v k)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖u‖ + ‖u - v k‖ := norm_sub_le _ _
    _ ≤ ‖u‖ + 1 := by linarith

/-- Eventual unique existence of solutions to Problem 4.2 (`IsPerturbedMNEVI`) when `a < b`,
`mneGameOperator G hsT` is `ε'_P`-negative-definite (`0 < ε'_P`), and `TendstoPerturbedGame`
holds. -/
theorem eventually_existsUnique_isPerturbedMNEVI {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε'_P : ℝ} (hεP : 0 < ε'_P) (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂) :
    ∀ᶠ k in atTop, ∃! v : MarketL2 a b n,
      IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) v := by
  simp_rw [isPerturbedMNEVI_iff_isVariationalInequalitySol]
  have hop : ∀ k : ℕ,
      (fun z : MarketL2 a b n ↦
        -(mneGameOperator (G_seq k) hsT z + gamePayoffConst (G_seq k) hsT)) =
      fun z ↦ (-mneGameOperator (G_seq k) hsT) z + (-gamePayoffConst (G_seq k) hsT) :=
    fun k ↦ funext fun z ↦ neg_add (mneGameOperator (G_seq k) hsT z) (gamePayoffConst (G_seq k) hsT)
  simp_rw [hop]
  exact eventually_existsUnique_perturbedAffineVI hab hεP
    ((isNegativeDefiniteOperator_iff_isCoerciveOperator_neg ε'_P (mneGameOperator G hsT)).mp hP)
    (fun k ↦ -gamePayoffConst (G_seq k) hsT)
    (tendsto_neg_sub_norm (tendsto_mneGameOperator_of_tendstoPerturbedGame hsT hG))
    hG.tendsto_eps1 hG.tendsto_eps2

/-- Norm convergence `lim_{k → ∞} ‖u - v_seq k‖_{H^n} = 0` of perturbed mixed variational
equilibria to the unperturbed equilibrium `u` under negative definiteness of `P^{\mathrm{MNE}}`
and `TendstoPerturbedGame`. -/
theorem tendsto_perturbedMNEVI {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε'_P : ℝ} (hεP : 0 < ε'_P) (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂)
    {u : MarketL2 a b n} (hu : IsMNEVI G hsT u)
    {v_seq : ℕ → MarketL2 a b n}
    (hv : ∀ᶠ k in atTop, IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) :
    Tendsto (fun k ↦ ‖u - v_seq k‖) atTop (𝓝 0) := by
  rw [isMNEVI_iff_isVariationalInequalitySol] at hu
  simp_rw [isPerturbedMNEVI_iff_isVariationalInequalitySol] at hv
  have hop₀ : (fun z : MarketL2 a b n ↦ -(mneGameOperator G hsT z + gamePayoffConst G hsT)) =
      fun z ↦ (-mneGameOperator G hsT) z + (-gamePayoffConst G hsT) :=
    funext fun z ↦ neg_add (mneGameOperator G hsT z) (gamePayoffConst G hsT)
  have hop_seq : ∀ k : ℕ,
      (fun z : MarketL2 a b n ↦
        -(mneGameOperator (G_seq k) hsT z + gamePayoffConst (G_seq k) hsT)) =
      fun z ↦ (-mneGameOperator (G_seq k) hsT) z + (-gamePayoffConst (G_seq k) hsT) :=
    fun k ↦ funext fun z ↦ neg_add (mneGameOperator (G_seq k) hsT z) (gamePayoffConst (G_seq k) hsT)
  rw [hop₀] at hu
  simp_rw [hop_seq] at hv
  exact tendsto_perturbedAffineVI hab hεP
    ((isNegativeDefiniteOperator_iff_isCoerciveOperator_neg ε'_P (mneGameOperator G hsT)).mp hP)
    (-gamePayoffConst G hsT) (fun k ↦ -gamePayoffConst (G_seq k) hsT)
    (tendsto_neg_sub_norm (tendsto_mneGameOperator_of_tendstoPerturbedGame hsT hG))
    (tendsto_neg_sub_norm (tendsto_gamePayoffConst_of_tendstoPerturbedGame hsT hG))
    hG.tendsto_eps1 hG.tendsto_eps2 hu hv

/-- Norm convergence `lim_{k → ∞} ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖ = 0`
of the equilibrium value functions along perturbed MNE variational solutions. -/
theorem tendsto_perturbedMNEPayoffVector {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε'_P : ℝ} (hεP : 0 < ε'_P) (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂)
    {u : MarketL2 a b n} (hu : IsMNEVI G hsT u)
    {v_seq : ℕ → MarketL2 a b n}
    (hv : ∀ᶠ k in atTop, IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) :
    Tendsto (fun k ↦ ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖)
      atTop (𝓝 0) := by
  have hv_lim := tendsto_perturbedMNEVI hab hsT hεP hP hG hu hv
  have hP_lim := tendsto_nneGameOperator_of_tendstoPerturbedGame hsT hG
  have hQ_lim := tendsto_gamePayoffConst_of_tendstoPerturbedGame hsT hG
  have hev_v_bd := eventually_norm_le_add_one hv_lim
  have hbound : ∀ k : ℕ,
      ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖ ≤
        ‖nneGameOperator G hsT‖ * ‖u - v_seq k‖ +
          ‖nneGameOperator G hsT - nneGameOperator (G_seq k) hsT‖ * ‖v_seq k‖ +
          ‖gamePayoffConst G hsT - gamePayoffConst (G_seq k) hsT‖ := by
    intro k
    rw [payoffVector_eq_nneGameOperator_add, payoffVector_eq_nneGameOperator_add]
    have hsplit : (nneGameOperator G hsT u + gamePayoffConst G hsT) -
        (nneGameOperator (G_seq k) hsT (v_seq k) + gamePayoffConst (G_seq k) hsT) =
        nneGameOperator G hsT (u - v_seq k) +
          (nneGameOperator G hsT - nneGameOperator (G_seq k) hsT) (v_seq k) +
          (gamePayoffConst G hsT - gamePayoffConst (G_seq k) hsT) := by
      simp only [map_sub, sub_apply]
      abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((nneGameOperator G hsT).le_opNorm _)
        ((nneGameOperator G hsT - nneGameOperator (G_seq k) hsT).le_opNorm _))) le_rfl)
  have ht1 : Tendsto (fun k ↦ ‖nneGameOperator G hsT‖ * ‖u - v_seq k‖) atTop (𝓝 0) := by
    simpa using hv_lim.const_mul ‖nneGameOperator G hsT‖
  have ht2 : Tendsto
      (fun k ↦ ‖nneGameOperator G hsT - nneGameOperator (G_seq k) hsT‖ * ‖v_seq k‖)
      atTop (𝓝 0) := by
    simpa [mul_comm] using tendsto_zero_mul_of_eventually_bounded
      (fun _ ↦ norm_nonneg _) hev_v_bd (fun _ ↦ norm_nonneg _) hP_lim
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound (by simpa using (ht1.add ht2).add hQ_lim)

/-- Convergence of the overall weighted aggregate payoff
`lim_{k → ∞} |⟪u, \widehat{V}⟫ - ⟪v_seq k, \widehat{W}_k⟫| = 0` along perturbed MNE variational
solutions. -/
theorem tendsto_perturbedMNEOWAP {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} {G_seq : ℕ → DifferentialGame a b s T n}
    {ε₁ : ℕ → ℝ} {ε₂ : ℕ → EuclideanSpace ℝ (Fin n)} (hsT : s ≤ T)
    {ε'_P : ℝ} (hεP : 0 < ε'_P) (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    (hG : TendstoPerturbedGame G G_seq ε₁ ε₂)
    {u : MarketL2 a b n} (hu : IsMNEVI G hsT u)
    {v_seq : ℕ → MarketL2 a b n}
    (hv : ∀ᶠ k in atTop, IsPerturbedMNEVI (G_seq k) hsT (ε₁ k) (ε₂ k) (v_seq k)) :
    Tendsto
      (fun k ↦ |⟪u, payoffVector G hsT u⟫ - ⟪v_seq k, payoffVector (G_seq k) hsT (v_seq k)⟫|)
      atTop (𝓝 0) := by
  have hv_lim := tendsto_perturbedMNEVI hab hsT hεP hP hG hu hv
  have hW_lim := tendsto_perturbedMNEPayoffVector hab hsT hεP hP hG hu hv
  have hev_v_bd := eventually_norm_le_add_one hv_lim
  have hbound : ∀ k : ℕ,
      |⟪u, payoffVector G hsT u⟫ - ⟪v_seq k, payoffVector (G_seq k) hsT (v_seq k)⟫| ≤
        ‖u - v_seq k‖ * ‖payoffVector G hsT u‖ +
          ‖v_seq k‖ * ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖ := by
    intro k
    have hsplit : ⟪u, payoffVector G hsT u⟫ - ⟪v_seq k, payoffVector (G_seq k) hsT (v_seq k)⟫ =
        ⟪u - v_seq k, payoffVector G hsT u⟫ +
          ⟪v_seq k, payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)⟫ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [hsplit]
    calc |⟪u - v_seq k, payoffVector G hsT u⟫ +
          ⟪v_seq k, payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)⟫|
        ≤ |⟪u - v_seq k, payoffVector G hsT u⟫| +
            |⟪v_seq k, payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)⟫| :=
          abs_add_le _ _
      _ ≤ ‖u - v_seq k‖ * ‖payoffVector G hsT u‖ +
            ‖v_seq k‖ * ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
  have ht1 : Tendsto (fun k ↦ ‖u - v_seq k‖ * ‖payoffVector G hsT u‖) atTop (𝓝 0) := by
    simpa using hv_lim.mul_const ‖payoffVector G hsT u‖
  have ht2 : Tendsto
      (fun k ↦ ‖v_seq k‖ * ‖payoffVector G hsT u - payoffVector (G_seq k) hsT (v_seq k)‖)
      atTop (𝓝 0) :=
    tendsto_zero_mul_of_eventually_bounded (fun _ ↦ norm_nonneg _) hev_v_bd
      (fun _ ↦ norm_nonneg _) hW_lim
  exact squeeze_zero (fun _ ↦ abs_nonneg _) hbound (by simpa using ht1.add ht2)

/-- Under `a < b` and `ε'_P`-negative-definiteness (`0 < ε'_P`) of `mneGameOperator G hsT`, the
unique variational equilibrium `u` satisfying `IsMNEVI G hsT u` is `IsMNEStable`. -/
theorem isMNEStable_of_isNegativeDefiniteOperator {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} (hsT : s ≤ T)
    {ε'_P : ℝ} (hεP : 0 < ε'_P) (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    {u : MarketL2 a b n} (hu : IsMNEVI G hsT u) :
    IsMNEStable G hsT u :=
  fun _ _ _ _ hG hv ↦ tendsto_perturbedMNEVI hab hsT hεP hP hG hu hv

/-- Under `a < b` and `ε'_P`-negative-definiteness (`0 < ε'_P`) of `mneGameOperator G hsT`, the
equilibrium value function at `u` is `IsMNEPayoffStable`. -/
theorem isMNEPayoffStable_of_isNegativeDefiniteOperator {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} (hsT : s ≤ T)
    {ε'_P : ℝ} (hεP : 0 < ε'_P) (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    {u : MarketL2 a b n} (hu : IsMNEVI G hsT u) :
    IsMNEPayoffStable G hsT u :=
  fun _ _ _ _ hG hv ↦ tendsto_perturbedMNEPayoffVector hab hsT hεP hP hG hu hv

/-- Under `a < b` and `ε'_P`-negative-definiteness (`0 < ε'_P`) of `mneGameOperator G hsT`, the
equilibrium OWAP at `u` is `IsMNEOWAPStable`. -/
theorem isMNEOWAPStable_of_isNegativeDefiniteOperator {a b s T : ℝ} (hab : a < b) {n : ℕ}
    {G : DifferentialGame a b s T n} (hsT : s ≤ T)
    {ε'_P : ℝ} (hεP : 0 < ε'_P) (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT))
    {u : MarketL2 a b n} (hu : IsMNEVI G hsT u) :
    IsMNEOWAPStable G hsT u :=
  fun _ _ _ _ hG hv ↦ tendsto_perturbedMNEOWAP hab hsT hεP hP hG hu hv

/-- Joint uniqueness and stability theorem (Theorem 4.1) for both the mixed Nash
equilibrium and the overall weighted aggregate payoff under `a < b` and `ε'_P`-negative-definiteness
(`0 < ε'_P`) of `mneGameOperator G hsT`. -/
theorem isMNEStable_and_isMNEOWAPStable_of_isNegativeDefiniteOperator {a b s T : ℝ}
    (hab : a < b) {n : ℕ} {G : DifferentialGame a b s T n} (hsT : s ≤ T)
    {ε'_P : ℝ} (hεP : 0 < ε'_P) (hP : IsNegativeDefiniteOperator ε'_P (mneGameOperator G hsT)) :
    ∃! u : MarketL2 a b n,
      IsMNE G hsT u ∧ IsMNEStable G hsT u ∧ IsMNEOWAPStable G hsT u := by
  obtain ⟨u, hu_vi, hu_uniq⟩ := existsUnique_isMNEVI hab G hsT hεP hP
  have hu_mne : IsMNE G hsT u := (isMNE_iff_isMNEVI G hsT hεP.le hP u).mpr hu_vi
  refine ⟨u, ⟨hu_mne, isMNEStable_of_isNegativeDefiniteOperator hab hsT hεP hP hu_vi,
    isMNEOWAPStable_of_isNegativeDefiniteOperator hab hsT hεP hP hu_vi⟩, fun y hy ↦ ?_⟩
  exact hu_uniq y ((isMNE_iff_isMNEVI G hsT hεP.le hP y).mp hy.1)

end Papers.arxiv_2508_07623
