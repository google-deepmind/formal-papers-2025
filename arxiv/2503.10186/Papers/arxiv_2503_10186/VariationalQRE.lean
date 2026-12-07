module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Leonte, Aamal Hussain, Raphael Huser,
   Francesco Belardinelli, Dario Paccagnan, "Convergence and Connectivity: Dynamics of
   Multi-Agent Q-Learning in Random Networks", arXiv:2503.10186 (v2),
   https://arxiv.org/abs/2503.10186. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10186.PolymatrixQRE

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Variational Inequalities, Entropic Strong Convexity, and QRE Uniqueness

This module formalizes the variational inequality reformulations of Nash equilibria and logit
Quantal Response Equilibria (QRE) for network polymatrix games, strong convexity of the Shannon
entropy regularizer, strong monotonicity of the regularized pseudo-gradient for monotone network
games, and uniqueness of the logit QRE.

## Main declarations

- `Papers.arxiv_2503_10186.pseudoGrad`, `Papers.arxiv_2503_10186.regUtility`,
  `Papers.arxiv_2503_10186.regPseudoGrad`: pseudo-gradient, entropy-regularized utility, and
  regularized pseudo-gradient operators.
- `Papers.arxiv_2503_10186.isNashEquilibrium_iff_isVariationalInequalitySol`,
  `Papers.arxiv_2503_10186.isQRE_iff_isVariationalInequalitySol`: Stampacchia variational
  inequality characterizations of Nash equilibria and logit QRE.
- `Papers.arxiv_2503_10186.IsMonotoneGame`, `Papers.arxiv_2503_10186.IsStrictlyMonotoneGame`,
  `Papers.arxiv_2503_10186.IsStronglyMonotoneGame`: monotonicity hierarchy for network
  polymatrix games.
- `Papers.arxiv_2503_10186.negEntropy_grad_ineq`,
  `Papers.arxiv_2503_10186.negEntropy_stronglyConvex`,
  `Papers.arxiv_2503_10186.isStronglyMonotoneOperatorOn_regPseudoGrad_of_isMonotoneGame`,
  `Papers.arxiv_2503_10186.existsUnique_isQRE_of_stronglyMonotone_reg`,
  `Papers.arxiv_2503_10186.existsUnique_isQRE_of_isMonotoneGame`: entropic strong convexity,
  strong monotonicity of the regularized pseudo-gradient, and QRE uniqueness.
- `Papers.arxiv_2503_10186.matchingPenniesNetworkGame`,
  `Papers.arxiv_2503_10186.isMonotoneGame_matchingPenniesNetworkGame`,
  `Papers.arxiv_2503_10186.existsUnique_isQRE_matchingPenniesNetworkGame`: two-agent network
  Matching Pennies benchmark witness.

## Source correspondence

Corresponds to `tex_files/appendix.tex` (`\label{appendix:A}`,
Subsection `Variational Inequalities and Monotone Games`):
- `\label{eqn::VIdef}` and `\label{melo:qre}`: `pseudoGrad`, `regUtility`, `regPseudoGrad`,
  `isNashEquilibrium_iff_isVariationalInequalitySol`, `isQRE_iff_isVariationalInequalitySol`.
- `\label{lem::unique-qre}` and `\label{prop::strong-conv}`: `IsMonotoneGame`,
  `IsStrictlyMonotoneGame`, `IsStronglyMonotoneGame`, `negEntropy_grad_ineq`,
  `negEntropy_stronglyConvex`, `isStronglyMonotoneOperatorOn_regPseudoGrad_of_isMonotoneGame`,
  `existsUnique_isQRE_of_stronglyMonotone_reg`, `existsUnique_isQRE_of_isMonotoneGame`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_10186

/-! ### 1. Variational Inequalities, Regularized Games, and QRE Uniqueness -/

section VariationalInequalityAndUniqueness

/-- The pseudo-gradient map $F(\mathbf{x})_{ki} = -r_{ki}(\mathbf{x}_{-k})$ of a network
polymatrix game `G`. -/
noncomputable def pseudoGrad {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) : JointSpace V Act :=
  WithLp.toLp 2 fun a : Σ k : V, Act k ↦ -actionReward G x a.1 a.2

/-- Definitional unfolding of `pseudoGrad`. -/
theorem pseudoGrad_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) :
    pseudoGrad G x = WithLp.toLp 2 fun a : Σ k : V, Act k ↦ -actionReward G x a.1 a.2 :=
  rfl

/-- Coordinate evaluation of `pseudoGrad`. -/
@[simp, grind =]
theorem pseudoGrad_apply {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) (k : V) (i : Act k) :
    pseudoGrad G x ⟨k, i⟩ = -actionReward G x k i :=
  rfl

/-- Stampacchia variational inequality characterization of Nash equilibria for network polymatrix
games: `x` is a Nash equilibrium of `G` if and only if `x` solves `VI(jointSimplex V Act,
pseudoGrad G)`. -/
theorem isNashEquilibrium_iff_isVariationalInequalitySol {V : Type*} [Fintype V]
    {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (x : JointSpace V Act) :
    IsNashEquilibrium G x ↔
      GameTheory.IsVariationalInequalitySol (jointSimplex V Act) (pseudoGrad G) x := by
  rw [isNashEquilibrium_iff, GameTheory.isVariationalInequalitySol_iff]
  refine and_congr_right fun hx ↦ ⟨fun hne y hy ↦ ?_, fun hvi k z hz ↦ ?_⟩
  · rw [inner_jointSpace]
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hyk : (fun i : Act k ↦ y ⟨k, i⟩) ∈ agentSimplex (Act k) :=
      ⟨fun i ↦ hy.1 k i, hy.2 k⟩
    have hle := hne k (fun i ↦ y ⟨k, i⟩) hyk
    have hid : ∑ i : Act k, pseudoGrad G x ⟨k, i⟩ * (y - x) ⟨k, i⟩ =
        agentUtility G x k - agentUtility G (updateAgent x k (fun i ↦ y ⟨k, i⟩)) k := by
      rw [agentUtility_updateAgent, agentUtility_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pseudoGrad_apply, PiLp.sub_apply]
      ring
    linarith
  · have hupd_mem : updateAgent x k z ∈ jointSimplex V Act := updateAgent_mem_jointSimplex hx hz
    have h0 := hvi (updateAgent x k z) hupd_mem
    rw [inner_jointSpace] at h0
    have hcollapse :
        ∑ l : V, ∑ i : Act l, pseudoGrad G x ⟨l, i⟩ * (updateAgent x k z - x) ⟨l, i⟩ =
          agentUtility G x k - agentUtility G (updateAgent x k z) k := by
      rw [Finset.sum_eq_single k]
      · rw [agentUtility_updateAgent, agentUtility_apply, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pseudoGrad_apply, PiLp.sub_apply, updateAgent_apply_same]
        ring
      · intro l _ hlk
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [pseudoGrad_apply, PiLp.sub_apply, updateAgent_apply_of_ne x hlk z i, sub_self, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    linarith

/-- Entropy-regularized utility $u_k^H(\mathbf{x}_k, \mathbf{x}_{-k}) = u_k(\mathbf{x}) -
T_k \sum_{i \in \mathcal{A}_k} x_{ki} \ln x_{ki}$ of agent `k` in the regularized game $G^H$. -/
noncomputable def regUtility {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) (k : V) : ℝ :=
  agentUtility G x k - T k * ∑ i : Act k, x ⟨k, i⟩ * Real.log (x ⟨k, i⟩)

/-- Definitional unfolding of `regUtility`. -/
theorem regUtility_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) (k : V) :
    regUtility G T x k =
      agentUtility G x k - T k * ∑ i : Act k, x ⟨k, i⟩ * Real.log (x ⟨k, i⟩) :=
  rfl

/-- Pointwise evaluation of `regUtility`. -/
@[grind =]
theorem regUtility_apply {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) (k : V) :
    regUtility G T x k =
      agentUtility G x k - T k * ∑ i : Act k, x ⟨k, i⟩ * Real.log (x ⟨k, i⟩) :=
  rfl

/-- Pseudo-gradient $F^H(\mathbf{x})_{ki} = T_k (\ln x_{ki} + 1) - r_{ki}(\mathbf{x}_{-k})$ of
the entropy-regularized game $G^H$. -/
noncomputable def regPseudoGrad {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) : JointSpace V Act :=
  WithLp.toLp 2 fun a : Σ k : V, Act k ↦
    T a.1 * (Real.log (x a) + 1) - actionReward G x a.1 a.2

/-- Definitional unfolding of `regPseudoGrad`. -/
theorem regPseudoGrad_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) :
    regPseudoGrad G T x =
      WithLp.toLp 2 fun a : Σ k : V, Act k ↦
        T a.1 * (Real.log (x a) + 1) - actionReward G x a.1 a.2 :=
  rfl

/-- Coordinate evaluation of `regPseudoGrad`. -/
@[simp, grind =]
theorem regPseudoGrad_apply {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (T : V → ℝ) (x : JointSpace V Act) (k : V) (i : Act k) :
    regPseudoGrad G T x ⟨k, i⟩ =
      T k * (Real.log (x ⟨k, i⟩) + 1) - actionReward G x k i :=
  rfl

/-- Variational inequality characterization of logit QRE: for `∀ k, 0 < T k`, `x` is a QRE of
`G` if and only if `x ∈ interiorSimplex V Act` and `x` solves `VI(jointSimplex V Act,
regPseudoGrad G T)`. -/
theorem isQRE_iff_isVariationalInequalitySol {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] {G : NetworkPolymatrixGame V Act} {T : V → ℝ}
    (hT : ∀ k, 0 < T k) {x : JointSpace V Act} :
    IsQRE G T x ↔
      x ∈ interiorSimplex V Act ∧
        GameTheory.IsVariationalInequalitySol (jointSimplex V Act) (regPseudoGrad G T) x := by
  classical
  constructor
  · intro hx
    have hne : ∀ k : V, Nonempty (Act k) := jointSimplex.nonempty_act hx.1
    refine ⟨hx.mem_interiorSimplex, hx.1, fun y hy ↦ ?_⟩
    rw [inner_jointSpace]
    refine le_of_eq (Finset.sum_eq_zero fun k _ ↦ ?_).symm
    let Z : ℝ := ∑ j : Act k, Real.exp (actionReward G x k j / T k)
    have hZ_pos : 0 < Z :=
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hconst : ∀ i : Act k,
        regPseudoGrad G T x ⟨k, i⟩ = T k * (1 - Real.log Z) := by
      intro i
      rw [regPseudoGrad_apply, hx.2 k i, boltzmannStrategy_apply]
      change T k * (Real.log (Real.exp (actionReward G x k i / T k) / Z) + 1) -
        actionReward G x k i = T k * (1 - Real.log Z)
      rw [Real.log_div (Real.exp_pos _).ne' hZ_pos.ne', Real.log_exp]
      have hTk : T k ≠ 0 := (hT k).ne'
      field_simp
      ring
    calc ∑ i : Act k, regPseudoGrad G T x ⟨k, i⟩ * (y - x) ⟨k, i⟩
        = ∑ i : Act k, (T k * (1 - Real.log Z)) * (y ⟨k, i⟩ - x ⟨k, i⟩) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hconst i, PiLp.sub_apply]
      _ = (T k * (1 - Real.log Z)) * (∑ i : Act k, y ⟨k, i⟩ - ∑ i : Act k, x ⟨k, i⟩) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib]
      _ = 0 := by rw [hy.2 k, hx.1.2 k, sub_self, mul_zero]
  · rintro ⟨hx_int, _, hvi⟩
    have hx_mem : x ∈ jointSimplex V Act := interiorSimplex_subset_jointSimplex V Act hx_int
    refine ⟨hx_mem, fun k i ↦ ?_⟩
    let c : Act k → ℝ := fun j ↦ regPseudoGrad G T x ⟨k, j⟩
    let μ : ℝ := ∑ j : Act k, x ⟨k, j⟩ * c j
    have hμ_le : ∀ m : Act k, μ ≤ c m := by
      intro m
      let pm : Act k → ℝ := Pi.single m 1
      have hpm : pm ∈ agentSimplex (Act k) := by
        refine ⟨fun r ↦ ?_, by simp [pm]⟩
        by_cases hrm : r = m
        · simp [pm, hrm]
        · simp [pm, hrm]
      have hym : updateAgent x k pm ∈ jointSimplex V Act := updateAgent_mem_jointSimplex hx_mem hpm
      have h0 := hvi (updateAgent x k pm) hym
      rw [inner_jointSpace, Finset.sum_eq_single k] at h0
      · have hid : ∑ r : Act k, regPseudoGrad G T x ⟨k, r⟩ * (updateAgent x k pm - x) ⟨k, r⟩ =
            c m - μ := by
          have hpm_sum : ∑ r : Act k, c r * pm r = c m := by
            rw [Finset.sum_eq_single m]
            · simp [pm]
            · intro r _ hrm
              simp [pm, hrm]
            · intro hm
              exact absurd (Finset.mem_univ m) hm
          calc ∑ r : Act k, regPseudoGrad G T x ⟨k, r⟩ * (updateAgent x k pm - x) ⟨k, r⟩
              = ∑ r : Act k, (c r * pm r - x ⟨k, r⟩ * c r) := by
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                rw [PiLp.sub_apply, updateAgent_apply_same]
                dsimp only [c]
                ring
            _ = (∑ r : Act k, c r * pm r) - (∑ r : Act k, x ⟨k, r⟩ * c r) :=
                Finset.sum_sub_distrib (fun r ↦ c r * pm r) (fun r ↦ x ⟨k, r⟩ * c r)
            _ = c m - μ := by rw [hpm_sum]
        linarith
      · intro l _ hlk
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [PiLp.sub_apply, updateAgent_apply_of_ne x hlk pm r, sub_self, mul_zero]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    have hsum_zero : ∑ m : Act k, x ⟨k, m⟩ * (c m - μ) = 0 := by
      calc ∑ m : Act k, x ⟨k, m⟩ * (c m - μ)
          = (∑ m : Act k, x ⟨k, m⟩ * c m) - (∑ m : Act k, x ⟨k, m⟩) * μ := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = μ - 1 * μ := by rw [hx_int.2 k]
        _ = 0 := by ring
    have hc_eq : ∀ m : Act k, c m = μ := by
      intro m
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
        mul_nonneg (hx_int.1 k r).le (sub_nonneg.mpr (hμ_le r))).mp hsum_zero
      have hm := hall m (Finset.mem_univ m)
      have hpos : x ⟨k, m⟩ ≠ 0 := (hx_int.1 k m).ne'
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hpos)
    have hexp_eq : ∀ m : Act k,
        x ⟨k, m⟩ = Real.exp (actionReward G x k m / T k) * Real.exp (μ / T k - 1) := by
      intro m
      have hm := hc_eq m
      dsimp only [c] at hm
      rw [regPseudoGrad_apply] at hm
      have hTk : T k ≠ 0 := (hT k).ne'
      have hlog : Real.log (x ⟨k, m⟩) = actionReward G x k m / T k + (μ / T k - 1) := by
        have hmul : T k * Real.log (x ⟨k, m⟩) = actionReward G x k m + μ - T k := by linarith
        calc Real.log (x ⟨k, m⟩)
            = (T k * Real.log (x ⟨k, m⟩)) / T k := (mul_div_cancel_left₀ _ hTk).symm
          _ = (actionReward G x k m + μ - T k) / T k := by rw [hmul]
          _ = actionReward G x k m / T k + (μ / T k - 1) := by
            field_simp
            ring
      calc x ⟨k, m⟩
          = Real.exp (Real.log (x ⟨k, m⟩)) := (Real.exp_log (hx_int.1 k m)).symm
        _ = Real.exp (actionReward G x k m / T k + (μ / T k - 1)) := by rw [hlog]
        _ = Real.exp (actionReward G x k m / T k) * Real.exp (μ / T k - 1) := Real.exp_add _ _
    have hZ_eq :
        (∑ m : Act k, Real.exp (actionReward G x k m / T k)) * Real.exp (μ / T k - 1) = 1 := by
      calc (∑ m : Act k, Real.exp (actionReward G x k m / T k)) * Real.exp (μ / T k - 1)
          = ∑ m : Act k, Real.exp (actionReward G x k m / T k) * Real.exp (μ / T k - 1) :=
            Finset.sum_mul _ _ _
        _ = ∑ m : Act k, x ⟨k, m⟩ := Finset.sum_congr rfl fun m _ ↦ (hexp_eq m).symm
        _ = 1 := hx_int.2 k
    rw [hexp_eq i, boltzmannStrategy_apply]
    have hZ_ne : ∑ m : Act k, Real.exp (actionReward G x k m / T k) ≠ 0 :=
      left_ne_zero_of_mul_eq_one hZ_eq
    have hfactor : Real.exp (μ / T k - 1) =
        (∑ m : Act k, Real.exp (actionReward G x k m / T k))⁻¹ := by
      exact mul_left_cancel₀ hZ_ne (hZ_eq.trans (mul_inv_cancel₀ hZ_ne).symm)
    rw [hfactor, ← div_eq_mul_inv]

/-- A network polymatrix game `G` is monotone if its pseudo-gradient `pseudoGrad G` is a monotone
operator on `jointSimplex V Act`. -/
def IsMonotoneGame {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) : Prop :=
  GameTheory.IsMonotoneOperatorOn (jointSimplex V Act) (pseudoGrad G)

/-- Definitional unfolding of `IsMonotoneGame`. -/
theorem isMonotoneGame_def {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) :
    IsMonotoneGame G = GameTheory.IsMonotoneOperatorOn (jointSimplex V Act) (pseudoGrad G) :=
  rfl

/-- Logical characterization of `IsMonotoneGame`. -/
@[simp, grind =]
theorem isMonotoneGame_iff {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    {G : NetworkPolymatrixGame V Act} :
    IsMonotoneGame G ↔
      ∀ x ∈ jointSimplex V Act, ∀ y ∈ jointSimplex V Act,
        0 ≤ inner ℝ (pseudoGrad G x - pseudoGrad G y) (x - y) :=
  Iff.rfl

/-- A network polymatrix game `G` is strictly monotone if its pseudo-gradient `pseudoGrad G` is a
strictly monotone operator on `jointSimplex V Act`. -/
def IsStrictlyMonotoneGame {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) : Prop :=
  GameTheory.IsStrictlyMonotoneOperatorOn (jointSimplex V Act) (pseudoGrad G)

/-- Definitional unfolding of `IsStrictlyMonotoneGame`. -/
theorem isStrictlyMonotoneGame_def {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) :
    IsStrictlyMonotoneGame G =
      GameTheory.IsStrictlyMonotoneOperatorOn (jointSimplex V Act) (pseudoGrad G) :=
  rfl

/-- Logical characterization of `IsStrictlyMonotoneGame`. -/
@[simp, grind =]
theorem isStrictlyMonotoneGame_iff {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] {G : NetworkPolymatrixGame V Act} :
    IsStrictlyMonotoneGame G ↔
      ∀ x ∈ jointSimplex V Act, ∀ y ∈ jointSimplex V Act, x ≠ y →
        0 < inner ℝ (pseudoGrad G x - pseudoGrad G y) (x - y) :=
  Iff.rfl

/-- Every strictly monotone network polymatrix game is monotone. -/
theorem IsStrictlyMonotoneGame.isMonotoneGame {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] {G : NetworkPolymatrixGame V Act} (h : IsStrictlyMonotoneGame G) :
    IsMonotoneGame G :=
  GameTheory.IsStrictlyMonotoneOperatorOn.isMonotoneOperatorOn h

/-- A network polymatrix game `G` is `α`-strongly monotone if its pseudo-gradient `pseudoGrad G` is
an `α`-strongly monotone operator on `jointSimplex V Act`. -/
def IsStronglyMonotoneGame {V : Type*} [Fintype V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    (G : NetworkPolymatrixGame V Act) (α : ℝ) : Prop :=
  GameTheory.IsStronglyMonotoneOperatorOn (jointSimplex V Act) α (pseudoGrad G)

/-- Definitional unfolding of `IsStronglyMonotoneGame`. -/
theorem isStronglyMonotoneGame_def {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] (G : NetworkPolymatrixGame V Act) (α : ℝ) :
    IsStronglyMonotoneGame G α =
      GameTheory.IsStronglyMonotoneOperatorOn (jointSimplex V Act) α (pseudoGrad G) :=
  rfl

/-- Logical characterization of `IsStronglyMonotoneGame`. -/
@[simp, grind =]
theorem isStronglyMonotoneGame_iff {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] {G : NetworkPolymatrixGame V Act} {α : ℝ} :
    IsStronglyMonotoneGame G α ↔
      ∀ x ∈ jointSimplex V Act, ∀ y ∈ jointSimplex V Act,
        α * ‖x - y‖ ^ 2 ≤ inner ℝ (pseudoGrad G x - pseudoGrad G y) (x - y) :=
  Iff.rfl

/-- Every `α`-strongly monotone game with `0 < α` is strictly monotone. -/
theorem IsStronglyMonotoneGame.isStrictlyMonotoneGame {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] {G : NetworkPolymatrixGame V Act} {α : ℝ}
    (h : IsStronglyMonotoneGame G α) (hα : 0 < α) :
    IsStrictlyMonotoneGame G :=
  GameTheory.IsStronglyMonotoneOperatorOn.isStrictlyMonotoneOperatorOn h hα

/-- Every `α`-strongly monotone game with `0 ≤ α` is monotone. -/
theorem IsStronglyMonotoneGame.isMonotoneGame {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] {G : NetworkPolymatrixGame V Act} {α : ℝ}
    (h : IsStronglyMonotoneGame G α) (hα : 0 ≤ α) :
    IsMonotoneGame G :=
  GameTheory.IsStronglyMonotoneOperatorOn.isMonotoneOperatorOn h hα

/-- Scalar quadratic Taylor lower bound for $t \mapsto t \log t$ on $[0, 1]$ around $p \in (0, 1]$:
$p \log p + (\log p + 1)(q - p) + \frac{1}{2}(p - q)^2 \le q \log q$. -/
private lemma scalar_mul_log_grad_ineq {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    p * Real.log p + (Real.log p + 1) * (q - p) + (1 / 2) * (p - q) ^ 2 ≤ q * Real.log q := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · simp only [Real.log_zero, mul_zero, zero_sub]
    have hrew : p * Real.log p + (Real.log p + 1) * -p + (1 / 2) * (p - 0) ^ 2 =
        p * ((1 / 2) * p - 1) := by ring
    rw [hrew]
    nlinarith
  · let φ : ℝ → ℝ := fun t ↦
      t * Real.log t - t * Real.log p - t + p - (1 / 2) * (t - p) ^ 2
    let φ' : ℝ → ℝ := fun t ↦ Real.log t - Real.log p - (t - p)
    have hderiv : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ' t) t := by
      intro t ht
      have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.log s) (Real.log t + 1) t := by
        convert (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne') using 1
        · rfl
        · simp [mul_inv_cancel₀ ht.ne', add_comm]
      have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.log p) (Real.log p) t := by
        simpa using (hasDerivAt_id t).mul_const (Real.log p)
      have h3 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (s - p) ^ 2) (t - p) t := by
        have hsub : HasDerivAt (fun s : ℝ ↦ s - p) 1 t := by
          convert (hasDerivAt_id t).sub (hasDerivAt_const t p) using 1
          · rfl
          · ring
        convert (hsub.pow 2).const_mul (1 / 2 : ℝ) using 1
        ring
      convert ((h1.sub h2).sub (hasDerivAt_id t)).add_const p |>.sub h3 using 1
      · ext s
        dsimp only [φ, Pi.sub_apply, id_eq]
      · ring
    have hcont : ∀ {a b : ℝ}, 0 < a → ContinuousOn φ (Set.Icc a b) := by
      intro a b ha
      refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
      refine ContinuousOn.add ?_ continuousOn_const
      refine ContinuousOn.sub ?_ continuousOn_id
      refine ContinuousOn.sub ?_ (Continuous.continuousOn (by fun_prop))
      exact ContinuousOn.mul continuousOn_id
        (Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (lt_of_lt_of_le ha ht.1))
    have hφ_nonneg : 0 ≤ φ q := by
      rcases le_total p q with hpq | hqp
      · have hmono : MonotoneOn φ (Set.Icc p q) := by
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := φ') (convex_Icc p q) (hcont hp0)
            (fun t ht ↦ ?_) (fun t ht ↦ ?_)
          · rw [interior_Icc] at ht
            exact (hderiv t (lt_trans hp0 ht.1)).hasDerivWithinAt
          · rw [interior_Icc] at ht
            have ht_pos : 0 < t := lt_trans hp0 ht.1
            have hlog := Real.log_le_sub_one_of_pos (div_pos hp0 ht_pos)
            rw [Real.log_div hp0.ne' ht_pos.ne'] at hlog
            have hp_div : p / t - 1 = -((t - p) / t) := by
              field_simp [ht_pos.ne']
              ring
            have hdiv : (t - p) / t ≥ t - p := by
              rw [ge_iff_le, le_div_iff₀ ht_pos]
              nlinarith [ht.1, lt_of_lt_of_le ht.2 hq1]
            dsimp only [φ']
            linarith
        have hp_mem : p ∈ Set.Icc p q := ⟨le_rfl, hpq⟩
        have hq_mem : q ∈ Set.Icc p q := ⟨hpq, le_rfl⟩
        have hle := hmono hp_mem hq_mem hpq
        have hφp : φ p = 0 := by
          dsimp only [φ]
          ring
        linarith
      · have hanti : AntitoneOn φ (Set.Icc q p) := by
          refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := φ') (convex_Icc q p) (hcont hq_pos)
            (fun t ht ↦ ?_) (fun t ht ↦ ?_)
          · rw [interior_Icc] at ht
            exact (hderiv t (lt_trans hq_pos ht.1)).hasDerivWithinAt
          · rw [interior_Icc] at ht
            have ht_pos : 0 < t := lt_trans hq_pos ht.1
            have hlog := Real.log_le_sub_one_of_pos (div_pos ht_pos hp0)
            rw [Real.log_div ht_pos.ne' hp0.ne'] at hlog
            have ht_div : t / p - 1 = (t - p) / p := by field_simp [hp0.ne']
            have hdiv : (t - p) / p ≤ t - p := by
              rw [div_le_iff₀ hp0]
              nlinarith [ht.2]
            dsimp only [φ']
            linarith
        have hq_mem : q ∈ Set.Icc q p := ⟨le_rfl, hqp⟩
        have hp_mem : p ∈ Set.Icc q p := ⟨hqp, le_rfl⟩
        have hle := hanti hq_mem hp_mem hqp
        have hφp : φ p = 0 := by
          dsimp only [φ]
          ring
        linarith
    dsimp only [φ] at hφ_nonneg
    linarith [show (p - q) ^ 2 = (q - p) ^ 2 by ring]

/-- First-order strong convexity gradient inequality for scaled negative Shannon entropy
$g(p) = T_k \sum_{i \in \alpha} p_i \ln p_i$ at any strictly positive $p \in \Delta(\alpha)$
and arbitrary $q \in \Delta(\alpha)$. -/
theorem negEntropy_grad_ineq {α : Type*} [Fintype α] {T_k : ℝ} (hT : 0 < T_k)
    {p q : α → ℝ} (hp : p ∈ agentSimplex α) (hp_pos : ∀ i, 0 < p i) (hq : q ∈ agentSimplex α) :
    T_k * ∑ i : α, p i * Real.log (p i) +
        ∑ i : α, (T_k * (Real.log (p i) + 1)) * (q i - p i) +
        (T_k / 2) * ∑ i : α, (p i - q i) ^ 2 ≤
      T_k * ∑ i : α, q i * Real.log (q i) := by
  have hsum :
      ∑ i : α, (p i * Real.log (p i) + (Real.log (p i) + 1) * (q i - p i) +
          (1 / 2) * (p i - q i) ^ 2) ≤
        ∑ i : α, q i * Real.log (q i) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    exact scalar_mul_log_grad_ineq (hp_pos i) (agentSimplex.le_one hp i)
      (hq.1 i) (agentSimplex.le_one hq i)
  have hmul := mul_le_mul_of_nonneg_left hsum hT.le
  have hlhs :
      T_k * ∑ i : α, (p i * Real.log (p i) + (Real.log (p i) + 1) * (q i - p i) +
          (1 / 2) * (p i - q i) ^ 2) =
        T_k * ∑ i : α, p i * Real.log (p i) +
          ∑ i : α, (T_k * (Real.log (p i) + 1)) * (q i - p i) +
          (T_k / 2) * ∑ i : α, (p i - q i) ^ 2 := by
    simp only [Finset.sum_add_distrib, mul_add, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Convex-combination strong convexity of scaled negative Shannon entropy
$g(p) = T_k \sum_{i \in \alpha} p_i \ln p_i$ across the entire probability simplex `agentSimplex α`
(including boundary distributions). -/
theorem negEntropy_stronglyConvex {α : Type*} [Fintype α] {T_k : ℝ} (hT : 0 < T_k)
    {p q : α → ℝ} (hp : p ∈ agentSimplex α) (hq : q ∈ agentSimplex α)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    T_k * ∑ i : α, (a • p + b • q) i * Real.log ((a • p + b • q) i) +
        a * b * (T_k / 2) * ∑ i : α, (p i - q i) ^ 2 ≤
      a * (T_k * ∑ i : α, p i * Real.log (p i)) +
        b * (T_k * ∑ i : α, q i * Real.log (q i)) := by
  have hscalar : ∀ i : α,
      (a * p i + b * q i) * Real.log (a * p i + b * q i) +
          a * b * (1 / 2) * (p i - q i) ^ 2 ≤
        a * (p i * Real.log (p i)) + b * (q i * Real.log (q i)) := by
    intro i
    rcases ha.eq_or_lt with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp
    rcases hb.eq_or_lt with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simp
    have hp0 : 0 ≤ p i := hp.1 i
    have hq0 : 0 ≤ q i := hq.1 i
    have hp1 : p i ≤ 1 := agentSimplex.le_one hp i
    have hq1 : q i ≤ 1 := agentSimplex.le_one hq i
    by_cases hpq0 : p i = 0 ∧ q i = 0
    · simp [hpq0.1, hpq0.2]
    · set z := a * p i + b * q i
      have hz_pos : 0 < z := by
        rcases hp0.eq_or_lt with hp_eq | hp_pos
        · have hq_pos : 0 < q i := hq0.lt_of_ne' fun hq_eq ↦ hpq0 ⟨hp_eq.symm, hq_eq⟩
          exact add_pos_of_nonneg_of_pos (mul_nonneg ha_pos.le hp0) (mul_pos hb_pos hq_pos)
        · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hp_pos) (mul_nonneg hb_pos.le hq0)
      have hz1 : z ≤ 1 := by nlinarith
      have h1 := scalar_mul_log_grad_ineq hz_pos hz1 hp0 hp1
      have h2 := scalar_mul_log_grad_ineq hz_pos hz1 hq0 hq1
      have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha_pos.le)
        (mul_le_mul_of_nonneg_left h2 hb_pos.le)
      have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
      have hlin : a * (p i - z) + b * (q i - z) = 0 := by
        dsimp only [z]
        rw [hb_eq]
        ring
      have hquad : a * ((1 / 2) * (z - p i) ^ 2) + b * ((1 / 2) * (z - q i) ^ 2) =
          a * b * (1 / 2) * (p i - q i) ^ 2 := by
        dsimp only [z]
        rw [hb_eq]
        ring
      have hsum_z : a * (z * Real.log z) + b * (z * Real.log z) = z * Real.log z := by
        rw [hb_eq]
        ring
      nlinarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hscalar i
  have hmul := mul_le_mul_of_nonneg_left hsum hT.le
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum] at hmul ⊢
  have h1 : (∑ i : α, a * b * (T_k / 2) * (p i - q i) ^ 2) =
      ∑ i : α, T_k * (a * b * (1 / 2) * (p i - q i) ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 : (∑ i : α, a * (T_k * (p i * Real.log (p i)))) =
      ∑ i : α, T_k * (a * (p i * Real.log (p i))) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have h3 : (∑ i : α, b * (T_k * (q i * Real.log (q i)))) =
      ∑ i : α, T_k * (b * (q i * Real.log (q i))) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, h3]
  exact hmul

/-- When `G` is a monotone network polymatrix game and `∀ k, 0 < T k`, the regularized
pseudo-gradient `regPseudoGrad G T` is strongly monotone on `interiorSimplex V Act` with modulus
`Finset.univ.inf' Finset.univ_nonempty T`. -/
theorem isStronglyMonotoneOperatorOn_regPseudoGrad_of_isMonotoneGame {V : Type*} [Fintype V]
    [Nonempty V] {Act : V → Type*} [∀ k, Fintype (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} (hT : ∀ k, 0 < T k)
    (hmono : IsMonotoneGame G) :
    GameTheory.IsStronglyMonotoneOperatorOn (interiorSimplex V Act)
      (Finset.univ.inf' Finset.univ_nonempty T) (regPseudoGrad G T) := by
  intro x hx y hy
  set τ : ℝ := Finset.univ.inf' Finset.univ_nonempty T
  have hx_mem : x ∈ jointSimplex V Act := interiorSimplex_subset_jointSimplex V Act hx
  have hy_mem : y ∈ jointSimplex V Act := interiorSimplex_subset_jointSimplex V Act hy
  have hgame : 0 ≤ inner ℝ (pseudoGrad G x - pseudoGrad G y) (x - y) :=
    hmono x hx_mem y hy_mem
  have hent_k : ∀ k : V,
      τ * ∑ i : Act k, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 ≤
        ∑ i : Act k,
          (T k * (Real.log (x ⟨k, i⟩) + 1) - T k * (Real.log (y ⟨k, i⟩) + 1)) *
            (x ⟨k, i⟩ - y ⟨k, i⟩) := by
    intro k
    let px : Act k → ℝ := fun i ↦ x ⟨k, i⟩
    let py : Act k → ℝ := fun i ↦ y ⟨k, i⟩
    have hpx : px ∈ agentSimplex (Act k) := ⟨fun i ↦ hx_mem.1 k i, hx_mem.2 k⟩
    have hpy : py ∈ agentSimplex (Act k) := ⟨fun i ↦ hy_mem.1 k i, hy_mem.2 k⟩
    have h1 := negEntropy_grad_ineq (hT k) hpx (fun i ↦ hx.1 k i) hpy
    have h2 := negEntropy_grad_ineq (hT k) hpy (fun i ↦ hy.1 k i) hpx
    have hadd := add_le_add h1 h2
    have hsq : ∑ i : Act k, (y ⟨k, i⟩ - x ⟨k, i⟩) ^ 2 =
        ∑ i : Act k, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hgrad_sum :
        -(∑ i : Act k, (T k * (Real.log (x ⟨k, i⟩) + 1)) * (y ⟨k, i⟩ - x ⟨k, i⟩)) -
          (∑ i : Act k, (T k * (Real.log (y ⟨k, i⟩) + 1)) * (x ⟨k, i⟩ - y ⟨k, i⟩)) =
          ∑ i : Act k,
            (T k * (Real.log (x ⟨k, i⟩) + 1) - T k * (Real.log (y ⟨k, i⟩) + 1)) *
              (x ⟨k, i⟩ - y ⟨k, i⟩) := by
      simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hTk_bound : T k * ∑ i : Act k, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 ≤
        ∑ i : Act k,
          (T k * (Real.log (x ⟨k, i⟩) + 1) - T k * (Real.log (y ⟨k, i⟩) + 1)) *
            (x ⟨k, i⟩ - y ⟨k, i⟩) := by
      dsimp only [px, py] at hadd
      rw [hsq] at hadd
      linarith
    have hτ_le : τ ≤ T k := Finset.inf'_le T (Finset.mem_univ k)
    have hτ_mul : τ * ∑ i : Act k, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 ≤
        T k * ∑ i : Act k, (x ⟨k, i⟩ - y ⟨k, i⟩) ^ 2 :=
      mul_le_mul_of_nonneg_right hτ_le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    exact hτ_mul.trans hTk_bound
  have hsplit : inner ℝ (regPseudoGrad G T x - regPseudoGrad G T y) (x - y) =
      (∑ k : V, ∑ i : Act k,
        (T k * (Real.log (x ⟨k, i⟩) + 1) - T k * (Real.log (y ⟨k, i⟩) + 1)) *
          (x ⟨k, i⟩ - y ⟨k, i⟩)) +
        inner ℝ (pseudoGrad G x - pseudoGrad G y) (x - y) := by
    rw [inner_sub_jointSpace, inner_sub_jointSpace, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [regPseudoGrad_apply, pseudoGrad_apply]
    ring
  rw [norm_sub_sq_jointSpace, Finset.mul_sum, hsplit]
  linarith [Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hent_k k]

/-- Uniqueness of logit QRE under strong monotonicity of the regularized pseudo-gradient on
`interiorSimplex V Act`. -/
theorem existsUnique_isQRE_of_stronglyMonotone_reg {V : Type*} [Fintype V] {Act : V → Type*}
    [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} {α : ℝ}
    (hT : ∀ k, 0 < T k) (hα : 0 < α)
    (hstrong : GameTheory.IsStronglyMonotoneOperatorOn (interiorSimplex V Act) α
      (regPseudoGrad G T)) :
    ∃! x, IsQRE G T x := by
  obtain ⟨x, hx⟩ := exists_isQRE G T
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  obtain ⟨hy_int, hy_vi⟩ := (isQRE_iff_isVariationalInequalitySol hT).mp hy
  obtain ⟨hx_int, hx_vi⟩ := (isQRE_iff_isVariationalInequalitySol hT).mp hx
  have hy_vi' : GameTheory.IsVariationalInequalitySol (interiorSimplex V Act)
      (regPseudoGrad G T) y :=
    ⟨hy_int, fun z hz ↦ hy_vi.2 z (interiorSimplex_subset_jointSimplex V Act hz)⟩
  have hx_vi' : GameTheory.IsVariationalInequalitySol (interiorSimplex V Act)
      (regPseudoGrad G T) x :=
    ⟨hx_int, fun z hz ↦ hx_vi.2 z (interiorSimplex_subset_jointSimplex V Act hz)⟩
  exact GameTheory.eq_of_isVariationalInequalitySol_of_isStrictlyMonotoneOperatorOn
    (hstrong.isStrictlyMonotoneOperatorOn hα) hy_vi' hx_vi'

/-- Every monotone network polymatrix game admits a unique logit QRE at any strictly positive
exploration rates `∀ k, 0 < T k`. -/
theorem existsUnique_isQRE_of_isMonotoneGame {V : Type*} [Fintype V] [Nonempty V]
    {Act : V → Type*} [∀ k, Fintype (Act k)] [∀ k, Nonempty (Act k)]
    {G : NetworkPolymatrixGame V Act} {T : V → ℝ} (hT : ∀ k, 0 < T k)
    (hmono : IsMonotoneGame G) :
    ∃! x, IsQRE G T x := by
  have hα : 0 < Finset.univ.inf' Finset.univ_nonempty T :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun k _ ↦ hT k
  exact existsUnique_isQRE_of_stronglyMonotone_reg hT hα
    (isStronglyMonotoneOperatorOn_regPseudoGrad_of_isMonotoneGame hT hmono)

end VariationalInequalityAndUniqueness

/-! ### 2. Concrete Two-Agent Benchmark Witness -/

section BenchmarkWitness

/-- Two-agent zero-sum Matching Pennies network polymatrix game on the complete two-vertex graph
`⊤ : SimpleGraph (Fin 2)`. -/
def matchingPenniesNetworkGame : NetworkPolymatrixGame (Fin 2) (fun _ ↦ Fin 2) where
  graph := ⊤
  payoff k l :=
    if k = 0 ∧ l = 1 then Matrix.of fun a b : Fin 2 ↦ if a = b then (1 : ℝ) else -1
    else if k = 1 ∧ l = 0 then Matrix.of fun a b : Fin 2 ↦ if a = b then (-1 : ℝ) else 1
    else 0

/-- `matchingPenniesNetworkGame` is a monotone network polymatrix game (with identically zero
pseudo-gradient inner product). -/
theorem isMonotoneGame_matchingPenniesNetworkGame :
    IsMonotoneGame matchingPenniesNetworkGame := by
  intro x _ y _
  rw [inner_sub_jointSpace]
  have hact : ∀ (z : JointSpace (Fin 2) (fun _ ↦ Fin 2)) (k i : Fin 2),
      actionReward matchingPenniesNetworkGame z k i =
        ∑ l : Fin 2, if k ≠ l then
          ∑ j : Fin 2, matchingPenniesNetworkGame.payoff k l i j * z ⟨l, j⟩ else 0 := by
    intro z k i
    rw [actionReward_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
    simp [matchingPenniesNetworkGame]
  have hid :
      (∑ k : Fin 2, ∑ i : Fin 2,
        (pseudoGrad matchingPenniesNetworkGame x ⟨k, i⟩ -
          pseudoGrad matchingPenniesNetworkGame y ⟨k, i⟩) * (x ⟨k, i⟩ - y ⟨k, i⟩)) = 0 := by
    simp only [Fin.sum_univ_two, Fin.isValue, pseudoGrad_apply, hact]
    dsimp only [matchingPenniesNetworkGame]
    simp
    ring
  exact hid.ge

/-- `matchingPenniesNetworkGame` admits a unique logit QRE for any positive exploration rates
`T : Fin 2 → ℝ`. -/
theorem existsUnique_isQRE_matchingPenniesNetworkGame {T : Fin 2 → ℝ} (hT : ∀ k, 0 < T k) :
    ∃! x, IsQRE matchingPenniesNetworkGame T x :=
  existsUnique_isQRE_of_isMonotoneGame hT isMonotoneGame_matchingPenniesNetworkGame

end BenchmarkWitness

end Papers.arxiv_2503_10186
