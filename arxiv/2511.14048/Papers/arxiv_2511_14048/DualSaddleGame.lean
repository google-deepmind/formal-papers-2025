module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Georgios Pantazis, Sergio
   Grammatico, Michael M. Zavlanos, Karl H. Johansson, "Wasserstein Distributionally Robust Nash
   Equilibrium Seeking with Heterogeneous Data: A Lagrangian Approach", arXiv:2511.14048,
   https://arxiv.org/abs/2511.14048. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2511_14048.WassersteinGame

/-!
# Kantorovich–Rubinstein Dual Saddle Game Reformulation

This module formalizes the $\ell^1$ Kantorovich–Rubinstein dual saddle reformulation in Section 2
(`eq:saddle`, lines 186–195) of Zifan Wang, Georgios Pantazis, Sergio Grammatico, Michael M.
Zavlanos, and Karl H. Johansson, *Wasserstein Distributionally Robust Nash Equilibrium Seeking with
Heterogeneous Data: A Lagrangian Approach* (`arXiv:2511.14048v2`), in Lean with standard axioms:

- **Dual saddle objective and equilibrium**: `dualSaddleObj`, `dualSaddleObj_eq_wassersteinDualObj`,
  and `IsDualSaddleNE` using the exact $\ell^1$ ground norm `∑ j : Fin m, |ξ j - ξSample i k j|`.
- **Primal recovery**: `isWassersteinDRNE_of_isDualSaddleNE`, transporting $\ell^1$ ambiguity balls
  via `PiLp 1` to recover an `IsWassersteinDRNE` of $(G)$ for the $\ell^1$ $1$-Wasserstein
  ambiguity set.

## Main declarations

- `Papers.arxiv_2511_14048.dualSaddleObj`,
  `Papers.arxiv_2511_14048.dualSaddleObj_eq_wassersteinDualObj`,
  `Papers.arxiv_2511_14048.IsDualSaddleNE`,
  `Papers.arxiv_2511_14048.isWassersteinDRNE_of_isDualSaddleNE`.

## Source correspondence

Source file: `ifacconf.tex` (`\label{sec:1_problem}`, lines
186–195):

- `\label{eq:saddle}`: `dualSaddleObj`, `IsDualSaddleNE`, `isWassersteinDRNE_of_isDualSaddleNE`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_14048

private def toL1Homeo (m : ℕ) : UncertaintyVec m ≃ₜ PiLp 1 (fun _ : Fin m ↦ ℝ) where
  toFun u := WithLp.toLp 1 (WithLp.ofLp u)
  invFun v := WithLp.toLp 2 (WithLp.ofLp v)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (PiLp.continuous_toLp 1 (fun _ : Fin m ↦ ℝ)).comp
    (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))
  continuous_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp
    (PiLp.continuous_ofLp 1 (fun _ : Fin m ↦ ℝ))

private def toL1Equiv (m : ℕ) : UncertaintyVec m ≃ᵐ PiLp 1 (fun _ : Fin m ↦ ℝ) :=
  (toL1Homeo m).toMeasurableEquiv

private lemma norm_toL1_sub {m : ℕ} (u v : UncertaintyVec m) :
    ‖toL1Equiv m u - toL1Equiv m v‖ = ∑ j : Fin m, |u j - v j| := by
  rw [PiLp.norm_eq_of_L1]
  simp [toL1Equiv, toL1Homeo, Real.norm_eq_abs]

/-- Kantorovich–Rubinstein dual objective of agent `i` for the $\ell^1$ 1-Wasserstein
distributionally robust game:
$\lambda_i \varepsilon_i + \frac{1}{K_i} \sum_{k=1}^{K_i} \sup_{\xi \in \Xi_i}
(f_i(x, \xi) - \lambda_i \|\xi - \xi_i^{(k)}\|_1)$. -/
def dualSaddleObj {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (ε : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (lam_i : ℝ) : ℝ :=
  lam_i * ε i +
    (K i : ℝ)⁻¹ * ∑ k : Fin (K i),
      sSup ((fun ξ ↦ f i x ξ - lam_i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i)

/-- Definitional unfolding of `dualSaddleObj`. -/
theorem dualSaddleObj_def {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (ε : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (lam_i : ℝ) :
    dualSaddleObj f Ξ ξSample ε i x lam_i =
      lam_i * ε i +
        (K i : ℝ)⁻¹ * ∑ k : Fin (K i),
          sSup ((fun ξ ↦ f i x ξ - lam_i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i) :=
  rfl

@[simp, grind =]
theorem dualSaddleObj_apply {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (ε : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (lam_i : ℝ) :
    dualSaddleObj f Ξ ξSample ε i x lam_i =
      lam_i * ε i +
        (K i : ℝ)⁻¹ * ∑ k : Fin (K i),
          sSup ((fun ξ ↦ f i x ξ - lam_i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i) :=
  rfl

/-- Exact bridge between `dualSaddleObj` and `Optimization.wassersteinDualObj` on `PiLp 1`
with uniform weights `(K i : ℝ)⁻¹`. -/
theorem dualSaddleObj_eq_wassersteinDualObj {N n m : ℕ} {K : Fin N → ℕ}
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (ε : Fin N → ℝ) (i : Fin N) (x : JointDecision N n) (lam_i : ℝ) :
    dualSaddleObj f Ξ ξSample ε i x lam_i =
      Optimization.wassersteinDualObj
        ((fun u : UncertaintyVec m ↦ WithLp.toLp 1 (WithLp.ofLp u)) '' Ξ i)
        (fun k ↦ WithLp.toLp 1 (WithLp.ofLp (ξSample i k)))
        (fun _ ↦ (K i : ℝ)⁻¹) (ε i)
        (fun ζ ↦ f i x (WithLp.toLp 2 (WithLp.ofLp ζ))) lam_i := by
  rw [dualSaddleObj_def, Optimization.wassersteinDualObj_apply, Finset.mul_sum]
  congr 2; ext k; congr 2; ext r
  simp only [Set.mem_image]
  have hnorm : ∀ ξ : UncertaintyVec m,
      ‖(WithLp.toLp 1 (WithLp.ofLp ξ) : PiLp 1 (fun _ : Fin m ↦ ℝ)) -
        WithLp.toLp 1 (WithLp.ofLp (ξSample i k))‖ = ∑ j : Fin m, |ξ j - ξSample i k j| :=
    fun ξ ↦ norm_toL1_sub ξ (ξSample i k)
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨WithLp.toLp 1 (WithLp.ofLp ξ), ⟨ξ, hξ, rfl⟩, ?_⟩
    dsimp only
    rw [hnorm ξ]
  · rintro ⟨ζ, ⟨ξ, hξ, rfl⟩, rfl⟩
    refine ⟨ξ, hξ, ?_⟩
    dsimp only
    rw [hnorm ξ]

/-- Nash equilibrium of the $\ell^1$ joint primal-multiplier dual reformulation game: `(xTilde,
lamTilde)` is feasible (`xTilde ∈ jointStrategySet X`,
`0 ≤ lamTilde i`, with finite inner suprema at `(xTilde, lamTilde i)`) and no player `i` can
reduce `dualSaddleObj` over `x_i ∈ X i` and dual multipliers `0 ≤ lam_i` with bounded inner
suprema. -/
def IsDualSaddleNE {N n m : ℕ} {K : Fin N → ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (ε : Fin N → ℝ) (xTilde : JointDecision N n) (lamTilde : Fin N → ℝ) : Prop :=
  xTilde ∈ jointStrategySet X ∧
    (∀ i, 0 ≤ lamTilde i) ∧
    (∀ i k, BddAbove ((fun ξ ↦ f i xTilde ξ -
      lamTilde i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i)) ∧
    ∀ i : Fin N, ∀ x_i ∈ X i, ∀ lam_i : ℝ, 0 ≤ lam_i →
      (∀ k, BddAbove ((fun ξ ↦ f i (updateDecision xTilde i x_i) ξ -
        lam_i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i)) →
      dualSaddleObj f Ξ ξSample ε i xTilde (lamTilde i) ≤
        dualSaddleObj f Ξ ξSample ε i (updateDecision xTilde i x_i) lam_i

/-- Definitional unfolding of `IsDualSaddleNE`. -/
theorem isDualSaddleNE_def {N n m : ℕ} {K : Fin N → ℕ} (X : Fin N → Set (DecisionVec n))
    (f : Fin N → JointDecision N n → UncertaintyVec m → ℝ)
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m)
    (ε : Fin N → ℝ) (xTilde : JointDecision N n) (lamTilde : Fin N → ℝ) :
    IsDualSaddleNE X f Ξ ξSample ε xTilde lamTilde =
      (xTilde ∈ jointStrategySet X ∧
        (∀ i, 0 ≤ lamTilde i) ∧
        (∀ i k, BddAbove ((fun ξ ↦ f i xTilde ξ -
          lamTilde i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i)) ∧
        ∀ i : Fin N, ∀ x_i ∈ X i, ∀ lam_i : ℝ, 0 ≤ lam_i →
          (∀ k, BddAbove ((fun ξ ↦ f i (updateDecision xTilde i x_i) ξ -
            lam_i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i)) →
          dualSaddleObj f Ξ ξSample ε i xTilde (lamTilde i) ≤
            dualSaddleObj f Ξ ξSample ε i (updateDecision xTilde i x_i) lam_i) :=
  rfl

@[simp, grind =]
theorem isDualSaddleNE_iff {N n m : ℕ} {K : Fin N → ℕ} {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {ε : Fin N → ℝ} {xTilde : JointDecision N n} {lamTilde : Fin N → ℝ} :
    IsDualSaddleNE X f Ξ ξSample ε xTilde lamTilde ↔
      xTilde ∈ jointStrategySet X ∧
        (∀ i, 0 ≤ lamTilde i) ∧
        (∀ i k, BddAbove ((fun ξ ↦ f i xTilde ξ -
          lamTilde i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i)) ∧
        ∀ i : Fin N, ∀ x_i ∈ X i, ∀ lam_i : ℝ, 0 ≤ lam_i →
          (∀ k, BddAbove ((fun ξ ↦ f i (updateDecision xTilde i x_i) ξ -
            lam_i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i)) →
          dualSaddleObj f Ξ ξSample ε i xTilde (lamTilde i) ≤
            dualSaddleObj f Ξ ξSample ε i (updateDecision xTilde i x_i) lam_i :=
  Iff.rfl

private lemma map_empiricalDist_toL1 {N m : ℕ} {K : Fin N → ℕ}
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (i : Fin N) :
    (empiricalDist ξSample i).map (toL1Equiv m) =
      MeasureTheory.finiteProbMeasure (fun k ↦ toL1Equiv m (ξSample i k))
        (fun _ ↦ (K i : ℝ)⁻¹) := by
  rw [empiricalDist_eq_finiteProbMeasure]
  ext s hs
  rw [Measure.map_apply (toL1Equiv m).measurable hs,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
    MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
  rfl

private lemma wassersteinCostDist_l1_eq_edist_map {m : ℕ}
    (Q₁ Q₂ : Measure (UncertaintyVec m)) :
    wassersteinCostDist (fun u v ↦ ∑ j : Fin m, |u j - v j|) 1 Q₁ Q₂ =
      TauCeti.wassersteinEDist 1 (Q₁.map (toL1Equiv m)) (Q₂.map (toL1Equiv m)) := by
  rw [wassersteinCostDist_one, otDiscrepancy_def,
    TauCeti.wassersteinEDist_one_eq_transportCost measurable_edist,
    ← TauCeti.transportCost_comp_prodMap (toL1Equiv m) (toL1Equiv m)]
  congr 1; funext z
  rw [edist_dist, dist_eq_norm, norm_toL1_sub]

private lemma mem_wassersteinAmbiguitySet_l1_iff {N m : ℕ} {K : Fin N → ℕ}
    (Ξ : Fin N → Set (UncertaintyVec m))
    (ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m) (ε : Fin N → ℝ)
    (i : Fin N) (Q : Measure (UncertaintyVec m)) :
    Q ∈ wassersteinAmbiguitySet (fun u v ↦ ∑ j : Fin m, |u j - v j|) 1
        (Ξ i) (empiricalDist ξSample i) (ε i) ↔
      Q.map (toL1Equiv m) ∈ ChanceConstrained.wassersteinAmbiguityBall 1
        (toL1Equiv m '' Ξ i)
        (MeasureTheory.finiteProbMeasure (fun k ↦ toL1Equiv m (ξSample i k))
          (fun _ ↦ (K i : ℝ)⁻¹)) (ε i) := by
  let e := toL1Equiv m
  have he_pre : e ⁻¹' (e '' Ξ i)ᶜ = (Ξ i)ᶜ := by
    ext ξ; simp
  have hprob_iff : IsProbabilityMeasure Q ↔ IsProbabilityMeasure (Q.map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).symm
  rw [mem_wassersteinAmbiguitySet_iff, ChanceConstrained.mem_wassersteinAmbiguityBall_iff,
    hprob_iff, ← map_empiricalDist_toL1 ξSample i, wassersteinCostDist_l1_eq_edist_map]
  change _ ∧ Q (Ξ i)ᶜ = 0 ∧ _ ↔ _ ∧ (Q.map e) (e '' Ξ i)ᶜ = 0 ∧ _
  rw [MeasurableEquiv.map_apply e (e '' Ξ i)ᶜ, he_pre]

/-- **Primal recovery from Kantorovich–Rubinstein dual Nash equilibrium**: if `(xTilde, lamTilde)`
is an `IsDualSaddleNE` of the $\ell^1$ 1-Wasserstein dual game (`0 < K i`, `ξSample i k ∈ Ξ i`,
`0 < ε i`, and `f i (updateDecision xTilde i x_i)` integrable across the $\ell^1$ ambiguity ball),
then `xTilde` is a distributionally robust Nash equilibrium (`IsWassersteinDRNE`) of $(G)$ for the
$\ell^1$ 1-Wasserstein ambiguity ball. -/
theorem isWassersteinDRNE_of_isDualSaddleNE {N n m : ℕ} {K : Fin N → ℕ}
    {X : Fin N → Set (DecisionVec n)}
    {f : Fin N → JointDecision N n → UncertaintyVec m → ℝ}
    {Ξ : Fin N → Set (UncertaintyVec m)}
    {ξSample : ∀ i : Fin N, Fin (K i) → UncertaintyVec m}
    {ε : Fin N → ℝ} {xTilde : JointDecision N n} {lamTilde : Fin N → ℝ}
    (hK : ∀ i, 0 < K i) (hξ : ∀ i k, ξSample i k ∈ Ξ i) (hε : ∀ i, 0 < ε i)
    (hf_int : ∀ i, ∀ x_i ∈ X i, ∀ Q ∈ wassersteinAmbiguitySet
      (fun u v ↦ ∑ j : Fin m, |u j - v j|) 1 (Ξ i) (empiricalDist ξSample i) (ε i),
      Integrable (f i (updateDecision xTilde i x_i)) Q)
    (hDual : IsDualSaddleNE X f Ξ ξSample ε xTilde lamTilde) :
    IsWassersteinDRNE X f
      (fun i ↦ wassersteinAmbiguitySet (fun u v ↦ ∑ j : Fin m, |u j - v j|) 1 (Ξ i)
        (empiricalDist ξSample i) (ε i)) xTilde := by
  rcases hDual with ⟨hxTilde, hlam0, hbdd_tilde, hmin⟩
  refine ⟨hxTilde, fun i x_i hxi ↦ ?_⟩
  let e := toL1Equiv m
  let P_i := wassersteinAmbiguitySet (fun u v ↦ ∑ j : Fin m, |u j - v j|) 1
    (Ξ i) (empiricalDist ξSample i) (ε i)
  let B_i := ChanceConstrained.wassersteinAmbiguityBall 1 (e '' Ξ i)
    (MeasureTheory.finiteProbMeasure (fun k ↦ e (ξSample i k)) (fun _ ↦ (K i : ℝ)⁻¹)) (ε i)
  have hw : MeasureTheory.IsWeightVec (fun _ : Fin (K i) ↦ (K i : ℝ)⁻¹) :=
    isWeightVec_empirical (hK i)
  have hint_star : ∀ Q ∈ P_i, Integrable (f i xTilde) Q := fun Q hQ ↦ by
    simpa only [updateDecision_eq_self] using
      hf_int i (xTilde i) (mem_jointStrategySet_iff.mp hxTilde i) Q hQ
  have hP_ne : P_i.Nonempty := by
    have : IsProbabilityMeasure (empiricalDist ξSample i) :=
      isProbabilityMeasure_empiricalDist ξSample (hK i)
    refine ⟨empiricalDist ξSample i, mem_wassersteinAmbiguitySet_self ?_ (fun x ↦ by simp)
      zero_lt_one _ (empiricalDist_compl_eq_zero ξSample (hξ i)) (ε i)⟩
    refine Finset.measurable_sum _ fun j _ ↦ ?_
    exact (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp continuous_fst).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) j).comp continuous_snd)).abs.measurable
  have hbdd_tilde' : ∀ k, BddAbove ((fun ζ ↦ f i xTilde (e.symm ζ) -
      lamTilde i * ‖ζ - e (ξSample i k)‖) '' (e '' Ξ i)) := fun k ↦ by
    rcases hbdd_tilde i k with ⟨M, hM⟩
    refine ⟨M, ?_⟩
    rintro _ ⟨ζ, ⟨ξ, hξm, rfl⟩, rfl⟩
    refine hM ⟨ξ, hξm, ?_⟩
    simp [norm_toL1_sub, e]
  have hupper_tilde : worstCaseCostEReal f (fun j ↦ wassersteinAmbiguitySet
      (fun u v ↦ ∑ k : Fin m, |u k - v k|) 1 (Ξ j) (empiricalDist ξSample j) (ε j)) i xTilde ≤
      ((dualSaddleObj f Ξ ξSample ε i xTilde (lamTilde i) : ℝ) : EReal) := by
    rw [worstCaseCostEReal_def]
    refine iSup₂_le fun Q hQ ↦ EReal.coe_le_coe_iff.mpr ?_
    rw [dualSaddleObj_eq_wassersteinDualObj]
    have hQ' : Q.map e ∈ B_i := (mem_wassersteinAmbiguitySet_l1_iff Ξ ξSample ε i Q).mp hQ
    have hint_Q' : Integrable (fun ζ ↦ f i xTilde (e.symm ζ)) (Q.map e) := by
      have hintQ := hint_star Q hQ
      rw [← e.map_symm_map (μ := Q)] at hintQ
      exact hintQ.comp_measurable e.symm.measurable
    have hint_eq : ∫ ξ, f i xTilde ξ ∂Q = ∫ ζ, f i xTilde (e.symm ζ) ∂(Q.map e) := by
      rw [e.measurableEmbedding.integral_map]
      simp [e]
    rw [hint_eq]
    exact Optimization.integral_le_wassersteinDualObj hw (hε i).le hQ' hint_Q'
      (hlam0 i) hbdd_tilde'
  by_cases hbddP : BddAbove ((fun Q ↦ ∫ ξ, f i (updateDecision xTilde i x_i) ξ ∂Q) '' P_i)
  · have hbddB : BddAbove
        ((fun Q' ↦ ∫ ζ, f i (updateDecision xTilde i x_i) (e.symm ζ) ∂Q') '' B_i) := by
      rcases hbddP with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨Q', hQ', rfl⟩
      have hQ_mem : Q'.map e.symm ∈ P_i := by
        rw [mem_wassersteinAmbiguitySet_l1_iff]
        change (Q'.map e.symm).map e ∈ B_i
        rw [e.map_map_symm]
        exact hQ'
      have hint_eq : ∫ ζ, f i (updateDecision xTilde i x_i) (e.symm ζ) ∂Q' =
          ∫ ξ, f i (updateDecision xTilde i x_i) ξ ∂(Q'.map e.symm) :=
        (e.symm.measurableEmbedding.integral_map _).symm
      dsimp only
      rw [hint_eq]
      exact hM ⟨_, hQ_mem, rfl⟩
    have hf_int_B : ∀ Q' ∈ B_i, Integrable (fun ζ ↦ f i (updateDecision xTilde i x_i)
        (e.symm ζ)) Q' := fun Q' hQ' ↦ by
      have hQ_mem : Q'.map e.symm ∈ P_i := by
        rw [mem_wassersteinAmbiguitySet_l1_iff]
        change (Q'.map e.symm).map e ∈ B_i
        rw [e.map_map_symm]
        exact hQ'
      exact (hf_int i x_i hxi (Q'.map e.symm) hQ_mem).comp_measurable e.symm.measurable
    obtain ⟨lam_i, hlam_i, hbdd_i', _, heq_i⟩ :=
      Optimization.exists_isLeast_wassersteinDualObj_of_pos_of_bddAbove
        (fun k ↦ Set.mem_image_of_mem _ (hξ i k)) hw (hε i) hf_int_B hbddB
    have hbdd_i : ∀ k, BddAbove ((fun ξ ↦ f i (updateDecision xTilde i x_i) ξ -
        lam_i * ∑ j : Fin m, |ξ j - ξSample i k j|) '' Ξ i) := fun k ↦ by
      rcases hbdd_i' k with ⟨M, hM⟩
      refine ⟨M, ?_⟩
      rintro _ ⟨ξ, hξm, rfl⟩
      refine hM ⟨e ξ, ⟨ξ, hξm, rfl⟩, ?_⟩
      simp [norm_toL1_sub, e]
    have hdual_le := hmin i x_i hxi lam_i hlam_i hbdd_i
    rw [dualSaddleObj_eq_wassersteinDualObj _ _ _ _ _ (updateDecision xTilde i x_i)] at hdual_le
    change _ ≤ Optimization.wassersteinDualObj (e '' Ξ i) (fun k ↦ e (ξSample i k))
      (fun _ ↦ (K i : ℝ)⁻¹) (ε i)
      (fun ζ ↦ f i (updateDecision xTilde i x_i) (e.symm ζ)) lam_i at hdual_le
    rw [heq_i] at hdual_le
    have hsSup_eq : sSup ((fun Q' ↦ ∫ ζ, f i (updateDecision xTilde i x_i) (e.symm ζ) ∂Q') ''
        B_i) = sSup ((fun Q ↦ ∫ ξ, f i (updateDecision xTilde i x_i) ξ ∂Q) '' P_i) := by
      congr 1; ext r; simp only [Set.mem_image]
      constructor
      · rintro ⟨Q', hQ', rfl⟩
        have hQ_mem : Q'.map e.symm ∈ P_i := by
          rw [mem_wassersteinAmbiguitySet_l1_iff]
          change (Q'.map e.symm).map e ∈ B_i
          rw [e.map_map_symm]
          exact hQ'
        exact ⟨Q'.map e.symm, hQ_mem, e.symm.measurableEmbedding.integral_map _⟩
      · rintro ⟨Q, hQ, rfl⟩
        refine ⟨Q.map e, (mem_wassersteinAmbiguitySet_l1_iff Ξ ξSample ε i Q).mp hQ, ?_⟩
        rw [e.measurableEmbedding.integral_map]; simp [e]
    rw [hsSup_eq] at hdual_le
    have hcoe_eq := worstCaseCostEReal_eq_coe_sSup (f := f)
      (P_amb := fun j ↦ wassersteinAmbiguitySet (fun u v ↦ ∑ k : Fin m, |u k - v k|) 1 (Ξ j)
        (empiricalDist ξSample j) (ε j))
      (i := i) (x := updateDecision xTilde i x_i) hP_ne hbddP
    exact hupper_tilde.trans ((EReal.coe_le_coe_iff.mpr hdual_le).trans hcoe_eq.symm.le)
  · have htop : worstCaseCostEReal f (fun j ↦ wassersteinAmbiguitySet
        (fun u v ↦ ∑ k : Fin m, |u k - v k|) 1 (Ξ j) (empiricalDist ξSample j) (ε j))
        i (updateDecision xTilde i x_i) = ⊤ := by
      rw [worstCaseCostEReal_def]
      by_contra hne_top
      obtain ⟨Q₀, hQ₀⟩ := hP_ne
      have hne_bot : (⨆ Q ∈ P_i, ((∫ ξ, f i (updateDecision xTilde i x_i) ξ ∂Q : ℝ) : EReal)) ≠
          ⊥ := by
        intro hb
        have hle_bot : ((∫ ξ, f i (updateDecision xTilde i x_i) ξ ∂Q₀ : ℝ) : EReal) ≤ ⊥ :=
          hb ▸ le_iSup₂
            (f := fun Q (_ : Q ∈ P_i) ↦
              ((∫ ξ, f i (updateDecision xTilde i x_i) ξ ∂Q : ℝ) : EReal)) Q₀ hQ₀
        exact EReal.coe_ne_bot _ (le_bot_iff.mp hle_bot)
      lift (⨆ Q ∈ P_i, ((∫ ξ, f i (updateDecision xTilde i x_i) ξ ∂Q : ℝ) : EReal)) to ℝ
        using ⟨hne_top, hne_bot⟩ with M hM
      refine hbddP ⟨M, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      exact EReal.coe_le_coe_iff.mp (hM ▸
        le_iSup₂ (f := fun Q (_ : Q ∈ P_i) ↦
          ((∫ ξ, f i (updateDecision xTilde i x_i) ξ ∂Q : ℝ) : EReal)) Q hQ)
    rw [htop]
    exact le_top

end Papers.arxiv_2511_14048
