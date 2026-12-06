module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: István Balázs, Ábel Garab, "Discrete
   Lyapunov functional for cyclic systems of differential equations with time-variable or
   state-dependent delay", arXiv:2502.03648, https://arxiv.org/abs/2502.03648, DOI:
   https://doi.org/10.1016/j.jde.2025.113768. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_03648.ThresholdDelay
public import Papers.arxiv_2502_03648.InfiniteOscillation
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall

/-!
# Cyclic Systems with Implicit Two-Value State-Dependent Delay

Formalization of Section 4.2 (`\ref{eq:delay:implicit-tau}`--`\ref{eq:delay:implicit-cond}`) of
Balázs and Garab (`arXiv:2502.03648`): implicit two-value delays
$\tau(t, x_t) = R(x(t), x^0(t - \tau), t)$ on the Lipschitz phase space $\mathcal{C}_{\mathbb{K},
L_0}$, existence, uniqueness, and joint Lipschitz continuity of $\tau(t, \varphi)$ (Proposition
4.1), strict monotonicity of $\eta(t) = t - \tau(t, x_t)$ and verification of `(H_3)`
(Proposition 4.2), and triviality from backward-orbit zeros and finiteness of $V$ along nontrivial
backwards-bounded entire solutions when $R$ is independent of $t$ (Proposition 4.3).

## Main declarations

- `ImplicitTwoValDelay`, `ImplicitTwoValDelay.lipR₂_mul_L₀_lt_one`,
  `ImplicitTwoValDelay.slope_lt_one`, `implicitDelayStep`, `implicitDelayStep_mapsTo`,
  `implicitDelayStep_contracting`, `implicitDelay`: implicit two-value delay data and contraction
  fixed-point construction.
- `implicitDelay_wellDefined_and_lip`: Proposition 4.1.
- `implicitSDDECyclic`, `coord_lipschitz_on_Icc`, `segment_isLipSegment_and_lip`,
  `implicitDelay_sol_lip`, `implicitDelay_eta_strictMono`, `implicitDelay_isValidDelay`:
  Proposition 4.2 and verification of `(H_3)`.
- `implicitDelay_eq_zero_of_orbit_zeros`, `implicitDelay_lyapunovVAt_lt_top`: Proposition 4.3.

## Source correspondence

- Compiled source `Lyapunov_function_for_cyclic_DDEs_with_variable_delay.tex` (`arXiv:2502.03648`):
  - Section 4.2 (`\ref{eq:delay:implicit-tau}`--`\ref{eq:delay:implicit-cond}`,
    Propositions 4.1--4.3 ,
    , ).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_03648

open Set Filter Topology
open scoped NNReal

/-! ### Section 4.2: Implicit delay given by two values
(`\ref{eq:delay:implicit-tau}`--`\ref{eq:delay:implicit-cond}`) -/

section ImplicitTwoValueDelay

/-- Data and hypotheses `\ref{eq:delay:implicit-tau}`--`\ref{eq:delay:implicit-cond}` for an
implicit delay given by two values $\tau(t, x_t) = R(x(t), x^0(t - \tau), t)$. -/
structure ImplicitTwoValDelay (N : ℕ) where
  /-- Upper bound $r > 0$ on the delay. -/
  r : ℝ
  /-- Lipschitz constant $L_0 > 0$ on phase-space segments $\varphi|_{[-r, 0]}$. -/
  L₀ : ℝ
  /-- Lipschitz constant $\mathrm{Lip}(R_1) \ge 0$ in the first argument
  $u \in \mathbb{R}^{N+1}$. -/
  lipR₁ : ℝ
  /-- Lipschitz constant $\mathrm{Lip}(R_2) \ge 0$ in the second argument $v \in \mathbb{R}$. -/
  lipR₂ : ℝ
  /-- Lipschitz constant $\mathrm{Lip}(R_3) \in [0, 1)$ in the third argument $t \in \mathbb{R}$. -/
  lipR₃ : ℝ
  /-- Delay kernel $R : \mathbb{R}^{N+1} \times \mathbb{R} \times \mathbb{R} \to (0, r]$. -/
  R : (Fin (N + 1) → ℝ) → ℝ → ℝ → ℝ
  /-- Positivity $0 < r$. -/
  r_pos : 0 < r
  /-- Positivity $0 < L_0$. -/
  L₀_pos : 0 < L₀
  /-- Nonnegativity $0 \le \mathrm{Lip}(R_1)$. -/
  lipR₁_nonneg : 0 ≤ lipR₁
  /-- Nonnegativity $0 \le \mathrm{Lip}(R_2)$. -/
  lipR₂_nonneg : 0 ≤ lipR₂
  /-- Nonnegativity $0 \le \mathrm{Lip}(R_3)$. -/
  lipR₃_nonneg : 0 ≤ lipR₃
  /-- Contraction bound $\mathrm{Lip}(R_3) < 1$. -/
  lipR₃_lt_one : lipR₃ < 1
  /-- Coupling condition $(\mathrm{Lip}(R_1) + 2\mathrm{Lip}(R_2)) / (1 - \mathrm{Lip}(R_3)) <
  1 / L_0$. -/
  cond : (lipR₁ + 2 * lipR₂) / (1 - lipR₃) < 1 / L₀
  /-- Range condition $R(u, v, t) \in (0, r]$. -/
  R_mem_Ioc : ∀ u v t, 0 < R u v t ∧ R u v t ≤ r
  /-- Lipschitz condition in the first argument $u \in \mathbb{R}^{N+1}$ with respect to
  $\max_i |u_1^i - u_2^i|$. -/
  lip_first : ∀ u₁ u₂ v t, |R u₁ v t - R u₂ v t| ≤ lipR₁ * ‖u₁ - u₂‖
  /-- Lipschitz condition in the second argument $v \in \mathbb{R}$. -/
  lip_second : ∀ u v₁ v₂ t, |R u v₁ t - R u v₂ t| ≤ lipR₂ * |v₁ - v₂|
  /-- Lipschitz condition in the third argument $t \in \mathbb{R}$. -/
  lip_third : ∀ u v t₁ t₂, |R u v t₁ - R u v t₂| ≤ lipR₃ * |t₁ - t₂|

/-- Contraction factor $K = \mathrm{Lip}(R_2) L_0 < 1$ and denominator positivity
$0 < 1 - \mathrm{Lip}(R_2) L_0$. -/
lemma ImplicitTwoValDelay.lipR₂_mul_L₀_lt_one {N : ℕ} (d : ImplicitTwoValDelay N) :
    d.lipR₂ * d.L₀ < 1 := by
  have h1 : 0 < 1 - d.lipR₃ := sub_pos.mpr d.lipR₃_lt_one
  have h2 := (div_lt_div_iff₀ h1 d.L₀_pos).mp d.cond
  have h3 : 0 ≤ d.lipR₁ * d.L₀ := mul_nonneg d.lipR₁_nonneg d.L₀_pos.le
  nlinarith [d.lipR₃_nonneg]

/-- Combined slope inequality $(\mathrm{Lip}(R_3) + (\mathrm{Lip}(R_1) + \mathrm{Lip}(R_2)) L_0) /
(1 - \mathrm{Lip}(R_2) L_0) < 1$ used in Proposition 4.2. -/
lemma ImplicitTwoValDelay.slope_lt_one {N : ℕ} (d : ImplicitTwoValDelay N) :
    (d.lipR₃ + (d.lipR₁ + d.lipR₂) * d.L₀) / (1 - d.lipR₂ * d.L₀) < 1 := by
  have h1 : 0 < 1 - d.lipR₃ := sub_pos.mpr d.lipR₃_lt_one
  have h2 := (div_lt_div_iff₀ h1 d.L₀_pos).mp d.cond
  rw [div_lt_one (sub_pos.mpr d.lipR₂_mul_L₀_lt_one)]
  linarith

/-- One-step evaluation operator $\sigma(t, \varphi)(s) = R(\varphi(0), \dots, \varphi(N),
\varphi(-s), t)$ in the proof of Proposition 4.1. -/
noncomputable def implicitDelayStep {N : ℕ} (d : ImplicitTwoValDelay N) (t : ℝ)
    (φ : PhaseSpace d.r N) (s : ℝ) : ℝ :=
  d.R (fun i : Fin (N + 1) ↦ extendByZero d.r N φ (i : ℝ)) (extendByZero d.r N φ (-s)) t

/-- Evaluation of `implicitDelayStep`. -/
lemma implicitDelayStep_apply {N : ℕ} (d : ImplicitTwoValDelay N) (t : ℝ)
    (φ : PhaseSpace d.r N) (s : ℝ) :
    implicitDelayStep d t φ s =
      d.R (fun i : Fin (N + 1) ↦ extendByZero d.r N φ (i : ℝ))
        (extendByZero d.r N φ (-s)) t := by
  unfold implicitDelayStep; rfl

/-- `implicitDelayStep d t φ` maps `[0, d.r]` into `[0, d.r]`. -/
lemma implicitDelayStep_mapsTo {N : ℕ} (d : ImplicitTwoValDelay N) (t : ℝ)
    (φ : PhaseSpace d.r N) :
    MapsTo (implicitDelayStep d t φ) (Icc 0 d.r) (Icc 0 d.r) := by
  intro s _
  have hr := d.R_mem_Ioc (fun i : Fin (N + 1) ↦ extendByZero d.r N φ (i : ℝ))
    (extendByZero d.r N φ (-s)) t
  exact ⟨hr.1.le, hr.2⟩

/-- `implicitDelayStep d t φ` is `ContractingWith (d.lipR₂ * d.L₀)` on `[0, d.r]` whenever
$\varphi \in \mathcal{C}_{\mathbb{K}, L_0}$. -/
lemma implicitDelayStep_contracting {N : ℕ} (d : ImplicitTwoValDelay N) (t : ℝ)
    {φ : PhaseSpace d.r N} (hφ : IsLipSegment d.r N d.L₀ φ) :
    ContractingWith (Real.toNNReal (d.lipR₂ * d.L₀))
      ((implicitDelayStep_mapsTo d t φ).restrict _ (Icc 0 d.r) (Icc 0 d.r)) := by
  have hK_nn : 0 ≤ d.lipR₂ * d.L₀ := mul_nonneg d.lipR₂_nonneg d.L₀_pos.le
  refine ⟨?_, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hK_nn, NNReal.coe_one]
    exact d.lipR₂_mul_L₀_lt_one
  · rw [lipschitzWith_iff_dist_le_mul]
    intro s₁ s₂
    rw [Real.coe_toNNReal _ hK_nn]
    simp only [MapsTo.val_restrict_apply, Subtype.dist_eq, Real.dist_eq]
    have hs₁ : -s₁.1 ∈ Icc (-d.r) 0 := ⟨by linarith [s₁.2.2], by linarith [s₁.2.1]⟩
    have hs₂ : -s₂.1 ∈ Icc (-d.r) 0 := ⟨by linarith [s₂.2.2], by linarith [s₂.2.1]⟩
    calc |implicitDelayStep d t φ s₁.1 - implicitDelayStep d t φ s₂.1|
        ≤ d.lipR₂ * |extendByZero d.r N φ (-s₁.1) - extendByZero d.r N φ (-s₂.1)| :=
          d.lip_second _ _ _ _
      _ ≤ d.lipR₂ * (d.L₀ * |-s₁.1 - (-s₂.1)|) :=
          mul_le_mul_of_nonneg_left (hφ (-s₁.1) hs₁ (-s₂.1) hs₂) d.lipR₂_nonneg
      _ = d.lipR₂ * d.L₀ * |s₁.1 - s₂.1| := by
          rw [show -s₁.1 - -s₂.1 = -(s₁.1 - s₂.1) by ring, abs_neg]; ring

/-- Implicit delay $\tau(t, \varphi)$ defined as the unique fixed point of
`implicitDelayStep d t φ` on `[0, d.r]` via `ContractingWith.efixedPoint'`. -/
noncomputable def implicitDelay {N : ℕ} (d : ImplicitTwoValDelay N) (t : ℝ)
    (φ : PhaseSpace d.r N) : ℝ := by
  classical
  exact if hφ : IsLipSegment d.r N d.L₀ φ then
    ContractingWith.efixedPoint' (implicitDelayStep d t φ) isClosed_Icc.isComplete
      (implicitDelayStep_mapsTo d t φ) (implicitDelayStep_contracting d t hφ)
      0 (left_mem_Icc.mpr d.r_pos.le) (edist_ne_top _ _)
  else
    d.r

/-- Proposition 4.1: for $\varphi, \psi \in
\mathcal{C}_{\mathbb{K}, L_0}$ and $t, s \in \mathbb{R}$, $\tau(t, \varphi) \in (0, r]$ is the
unique fixed point of `\ref{eq:delay:implicit-tau}` and satisfies the Lipschitz bound
$|\tau(t, \varphi) - \tau(s, \psi)| \le \frac{\mathrm{Lip}(R_3)}{1 - \mathrm{Lip}(R_2) L_0}|t - s|
+ \frac{\mathrm{Lip}(R_1) + \mathrm{Lip}(R_2)}{1 - \mathrm{Lip}(R_2) L_0}\|\varphi - \psi\|$. -/
theorem implicitDelay_wellDefined_and_lip {N : ℕ} (d : ImplicitTwoValDelay N) (t s : ℝ)
    {φ ψ : PhaseSpace d.r N} (hφ : IsLipSegment d.r N d.L₀ φ)
    (hψ : IsLipSegment d.r N d.L₀ ψ) :
    0 < implicitDelay d t φ ∧
    implicitDelay d t φ ≤ d.r ∧
    implicitDelay d t φ =
      d.R (fun i : Fin (N + 1) ↦ extendByZero d.r N φ (i : ℝ))
        (extendByZero d.r N φ (-implicitDelay d t φ)) t ∧
    (∀ τ' : ℝ,
      d.R (fun i : Fin (N + 1) ↦ extendByZero d.r N φ (i : ℝ))
        (extendByZero d.r N φ (-τ')) t = τ' → τ' = implicitDelay d t φ) ∧
    |implicitDelay d t φ - implicitDelay d s ψ| ≤
      (d.lipR₃ / (1 - d.lipR₂ * d.L₀)) * |t - s| +
        ((d.lipR₁ + d.lipR₂) / (1 - d.lipR₂ * d.L₀)) * ‖φ - ψ‖ := by
  have hfp_of : ∀ (u : ℝ) (η : PhaseSpace d.r N) (hη : IsLipSegment d.r N d.L₀ η),
      implicitDelayStep d u η (implicitDelay d u η) = implicitDelay d u η ∧
      0 < implicitDelay d u η ∧ implicitDelay d u η ≤ d.r := by
    intro u η hη
    have hdef : implicitDelay d u η =
        ContractingWith.efixedPoint' (implicitDelayStep d u η) isClosed_Icc.isComplete
          (implicitDelayStep_mapsTo d u η) (implicitDelayStep_contracting d u hη)
          0 (left_mem_Icc.mpr d.r_pos.le) (edist_ne_top _ _) := by
      classical
      unfold implicitDelay
      exact dite_eq_left hη
    have hfp : implicitDelayStep d u η (implicitDelay d u η) = implicitDelay d u η := by
      rw [hdef]
      exact ContractingWith.efixedPoint_isFixedPt' isClosed_Icc.isComplete
        (implicitDelayStep_mapsTo d u η) (implicitDelayStep_contracting d u hη)
        (left_mem_Icc.mpr d.r_pos.le) (edist_ne_top _ _)
    have hm := d.R_mem_Ioc (fun i : Fin (N + 1) ↦ extendByZero d.r N η (i : ℝ))
      (extendByZero d.r N η (-implicitDelay d u η)) u
    change 0 < implicitDelayStep d u η (implicitDelay d u η) ∧
      implicitDelayStep d u η (implicitDelay d u η) ≤ d.r at hm
    rw [hfp] at hm; exact ⟨hfp, hm.1, hm.2⟩
  obtain ⟨hfp_φ, hφ_pos, hφ_le⟩ := hfp_of t φ hφ
  obtain ⟨hfp_ψ, hψ_pos, hψ_le⟩ := hfp_of s ψ hψ
  have huniq : ∀ τ' : ℝ,
      d.R (fun i : Fin (N + 1) ↦ extendByZero d.r N φ (i : ℝ))
        (extendByZero d.r N φ (-τ')) t = τ' → τ' = implicitDelay d t φ := by
    intro τ' hτ'
    have hm := d.R_mem_Ioc (fun i : Fin (N + 1) ↦ extendByZero d.r N φ (i : ℝ))
      (extendByZero d.r N φ (-τ')) t
    rw [hτ'] at hm
    rcases (implicitDelayStep_contracting d t hφ).eq_or_edist_eq_top_of_fixedPoints
      (Subtype.ext hτ' :
        Function.IsFixedPt ((implicitDelayStep_mapsTo d t φ).restrict _ (Icc 0 d.r) _)
          ⟨τ', ⟨hm.1.le, hm.2⟩⟩)
      (Subtype.ext hfp_φ :
        Function.IsFixedPt ((implicitDelayStep_mapsTo d t φ).restrict _ (Icc 0 d.r) _)
          ⟨implicitDelay d t φ, ⟨hφ_pos.le, hφ_le⟩⟩) with heq | htop
    · exact congrArg Subtype.val heq
    · exact absurd htop (edist_ne_top _ _)
  set uφ : Fin (N + 1) → ℝ := fun i ↦ extendByZero d.r N φ (i : ℝ)
  set uψ : Fin (N + 1) → ℝ := fun i ↦ extendByZero d.r N ψ (i : ℝ)
  have hu_norm : ‖uφ - uψ‖ ≤ ‖φ - ψ‖ := by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]; intro i
    rw [Pi.sub_apply, Real.norm_eq_abs, ← extendByZero_sub]; exact abs_extendByZero_le_norm _ _
  set τ₁ := implicitDelay d t φ; set τ₂ := implicitDelay d s ψ
  change d.R uφ (extendByZero d.r N φ (-τ₁)) t = τ₁ at hfp_φ
  change d.R uψ (extendByZero d.r N ψ (-τ₂)) s = τ₂ at hfp_ψ
  have h3 : |d.R uψ (extendByZero d.r N φ (-τ₁)) s - d.R uψ (extendByZero d.r N φ (-τ₂)) s| ≤
      d.lipR₂ * (d.L₀ * |τ₁ - τ₂|) := by
    refine (d.lip_second _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ d.lipR₂_nonneg)
    have hseg := hφ (-τ₁) ⟨by linarith, by linarith⟩ (-τ₂) ⟨by linarith, by linarith⟩
    rwa [show -τ₁ - -τ₂ = -(τ₁ - τ₂) by ring, abs_neg] at hseg
  have h4 : |d.R uψ (extendByZero d.r N φ (-τ₂)) s - d.R uψ (extendByZero d.r N ψ (-τ₂)) s| ≤
      d.lipR₂ * ‖φ - ψ‖ := (d.lip_second _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (by rw [← extendByZero_sub]; exact abs_extendByZero_le_norm _ _)
      d.lipR₂_nonneg)
  have htri : |τ₁ - τ₂| ≤
      d.lipR₃ * |t - s| + (d.lipR₁ + d.lipR₂) * ‖φ - ψ‖ + d.lipR₂ * d.L₀ * |τ₁ - τ₂| := by
    calc |τ₁ - τ₂|
        = |(d.R uφ (extendByZero d.r N φ (-τ₁)) t - d.R uφ (extendByZero d.r N φ (-τ₁)) s) +
           ((d.R uφ (extendByZero d.r N φ (-τ₁)) s - d.R uψ (extendByZero d.r N φ (-τ₁)) s) +
           ((d.R uψ (extendByZero d.r N φ (-τ₁)) s - d.R uψ (extendByZero d.r N φ (-τ₂)) s) +
            (d.R uψ (extendByZero d.r N φ (-τ₂)) s - d.R uψ (extendByZero d.r N ψ (-τ₂)) s)))| := by
          conv_lhs => rw [← hfp_φ, ← hfp_ψ]
          congr 1; ring
      _ ≤ |d.R uφ (extendByZero d.r N φ (-τ₁)) t - d.R uφ (extendByZero d.r N φ (-τ₁)) s| +
          (|d.R uφ (extendByZero d.r N φ (-τ₁)) s - d.R uψ (extendByZero d.r N φ (-τ₁)) s| +
          (|d.R uψ (extendByZero d.r N φ (-τ₁)) s - d.R uψ (extendByZero d.r N φ (-τ₂)) s| +
           |d.R uψ (extendByZero d.r N φ (-τ₂)) s - d.R uψ (extendByZero d.r N ψ (-τ₂)) s|)) :=
          (abs_add_le _ _).trans (add_le_add le_rfl
            ((abs_add_le _ _).trans (add_le_add le_rfl (abs_add_le _ _))))
      _ ≤ d.lipR₃ * |t - s| + (d.lipR₁ * ‖φ - ψ‖ +
          (d.lipR₂ * (d.L₀ * |τ₁ - τ₂|) + d.lipR₂ * ‖φ - ψ‖)) :=
          add_le_add (d.lip_third _ _ _ _) (add_le_add
            ((d.lip_first _ _ _ _).trans (mul_le_mul_of_nonneg_left hu_norm d.lipR₁_nonneg))
            (add_le_add h3 h4))
      _ = d.lipR₃ * |t - s| + (d.lipR₁ + d.lipR₂) * ‖φ - ψ‖ + d.lipR₂ * d.L₀ * |τ₁ - τ₂| := by
          ring
  refine ⟨hφ_pos, hφ_le, hfp_φ.symm, huniq, ?_⟩
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    le_div_iff₀ (sub_pos.mpr d.lipR₂_mul_L₀_lt_one)]
  linarith

/-- State-dependent cyclic DDE with implicit two-value delay
`\ref{eq:delay:implicit-tau}`--`\ref{eq:delay:implicit-cond}`. -/
@[expose] noncomputable def implicitSDDECyclic {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ)
    (d : ImplicitTwoValDelay N) (δ : ℝ) : SDDECyclic N where
  f := f
  δ := δ
  r := d.r
  τ t φ := implicitDelay d t φ

/-- Projection of `f` on `implicitSDDECyclic`. -/
@[simp]
lemma implicitSDDECyclic_f {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ)
    (d : ImplicitTwoValDelay N) (δ : ℝ) :
    (implicitSDDECyclic f d δ).f = f := rfl

/-- Projection of `δ` on `implicitSDDECyclic`. -/
@[simp]
lemma implicitSDDECyclic_δ {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ)
    (d : ImplicitTwoValDelay N) (δ : ℝ) :
    (implicitSDDECyclic f d δ).δ = δ := rfl

/-- Projection of `r` on `implicitSDDECyclic`. -/
@[simp]
lemma implicitSDDECyclic_r {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ)
    (d : ImplicitTwoValDelay N) (δ : ℝ) :
    (implicitSDDECyclic f d δ).r = d.r := rfl

/-- Projection of `τ` on `implicitSDDECyclic`. -/
@[simp]
lemma implicitSDDECyclic_τ {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ)
    (d : ImplicitTwoValDelay N) (δ : ℝ) (t : ℝ) (φ : PhaseSpace d.r N) :
    (implicitSDDECyclic f d δ).τ t φ = implicitDelay d t φ := rfl

/-- Mean-value Lipschitz bound $|x^i(u) - x^i(v)| \le L_0 |u - v|$ on an interval $[a, b] \subseteq
I$ when $|f^i| \le L_0$. -/
lemma coord_lipschitz_on_Icc {N : ℕ} {sys : SDDECyclic N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDESolOn sys I x) {L₀ : ℝ}
    (hf_bound : ∀ i t u v, |sys.f i t u v| ≤ L₀) (i : Fin (N + 1)) {a b : ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ I) :
    |x i b - x i a| ≤ L₀ * (b - a) := by
  have hdiff : ∀ u ∈ Icc a b, HasDerivWithinAt (x i)
      (sys.f i u (x i u) (nextCoord N (fun s ↦ s - sys.τ s (segment sys.r N x s)) x i.val u))
      (Icc a b) u := fun u hu ↦ (hx.hasDerivWithinAt i u (hsub hu)).mono hsub
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hdiff
      (fun u _ ↦ hf_bound i u _ _) (convex_Icc a b) (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)

/-- For any solution on an interval $I$ whose segments belong to $\mathcal{C}_{\mathbb{K}, L_0}$
with $|f^i| \le L_0$, the segment map $t \mapsto x_t$ is $L_0$-Lipschitz on $I$. -/
lemma segment_lip_of_isLipSegment {N : ℕ} {sys : SDDECyclic N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDESolOn sys I x) (hr : 0 < sys.r) {L₀ : ℝ}
    (hL₀ : 0 < L₀) (hf_bound : ∀ i t u v, |sys.f i t u v| ≤ L₀)
    (hlip_seg : ∀ t ∈ I, IsLipSegment sys.r N L₀ (segment sys.r N x t))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    ‖segment sys.r N x t - segment sys.r N x s‖ ≤ L₀ * (t - s) := by
  rw [ContinuousMap.norm_le _ (mul_nonneg hL₀.le (sub_nonneg.mpr hst))]
  intro ⟨w, hwK⟩
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs,
    ← extendByZero_of_mem (segment sys.r N x t) hwK,
    ← extendByZero_of_mem (segment sys.r N x s) hwK]
  have hsub_st : Icc s t ⊆ I := by
    have := hx.interval_ordConnected.uIcc_subset hs ht
    rwa [uIcc_of_le hst] at this
  rcases hwK with hwIcc | ⟨k, hk, rfl⟩
  · rw [segment_apply_Icc hr N (hx.to_isSolOn.continuousOn_Icc ht) hwIcc,
      segment_apply_Icc hr N (hx.to_isSolOn.continuousOn_Icc hs) hwIcc,
      coord_of_le _ (Nat.zero_le N), coord_of_le _ (Nat.zero_le N)]
    by_cases htw : t + w ≤ s
    · have hw2 : (t + w) - s ∈ Icc (-sys.r) 0 := ⟨by linarith [hwIcc.1, hst], by linarith⟩
      have hseg := hlip_seg s hs ((t + w) - s) hw2 w hwIcc
      rw [segment_apply_Icc hr N (hx.to_isSolOn.continuousOn_Icc hs) hw2,
        segment_apply_Icc hr N (hx.to_isSolOn.continuousOn_Icc hs) hwIcc,
        coord_of_le _ (Nat.zero_le N), coord_of_le _ (Nat.zero_le N)] at hseg
      have h1 : s + (t + w - s) = t + w := by ring
      have h2 : |(t + w - s) - w| = t - s := by
        rw [show t + w - s - w = t - s by ring, abs_of_nonneg (sub_nonneg.mpr hst)]
      rw [h1, h2] at hseg
      exact hseg
    · push Not at htw
      by_cases hsw : s ≤ s + w
      · have hlip := coord_lipschitz_on_Icc hx hf_bound 0 (a := s + w) (b := t + w) (by linarith)
          ((Icc_subset_Icc hsw (by linarith [hwIcc.2])).trans hsub_st)
        change |x ⟨0, Nat.zero_lt_succ N⟩ (t + w) - x ⟨0, Nat.zero_lt_succ N⟩ (s + w)| ≤ _ at hlip
        linarith
      · push Not at hsw
        have hlip1 := coord_lipschitz_on_Icc hx hf_bound 0 (a := s) (b := t + w) htw.le
          ((Icc_subset_Icc le_rfl (by linarith [hwIcc.2])).trans hsub_st)
        change |x ⟨0, Nat.zero_lt_succ N⟩ (t + w) - x ⟨0, Nat.zero_lt_succ N⟩ s| ≤ _ at hlip1
        have h0_mem : (0 : ℝ) ∈ Icc (-sys.r) 0 := ⟨by linarith, le_rfl⟩
        have hlip2 := hlip_seg s hs 0 h0_mem w hwIcc
        rw [segment_apply_Icc hr N (hx.to_isSolOn.continuousOn_Icc hs) h0_mem,
          segment_apply_Icc hr N (hx.to_isSolOn.continuousOn_Icc hs) hwIcc,
          coord_of_le _ (Nat.zero_le N), coord_of_le _ (Nat.zero_le N), add_zero] at hlip2
        have habs_w : |(0 : ℝ) - w| = -w := by rw [zero_sub, abs_neg, abs_of_nonpos hwIcc.2]
        rw [habs_w] at hlip2
        have htri : |x ⟨0, Nat.zero_lt_succ N⟩ (t + w) - x ⟨0, Nat.zero_lt_succ N⟩ (s + w)| ≤
            |x ⟨0, Nat.zero_lt_succ N⟩ (t + w) - x ⟨0, Nat.zero_lt_succ N⟩ s| +
              |x ⟨0, Nat.zero_lt_succ N⟩ s - x ⟨0, Nat.zero_lt_succ N⟩ (s + w)| := by
          simpa [sub_eq_add_neg, add_assoc] using
            abs_add_le (x ⟨0, Nat.zero_lt_succ N⟩ (t + w) - x ⟨0, Nat.zero_lt_succ N⟩ s)
              (x ⟨0, Nat.zero_lt_succ N⟩ s - x ⟨0, Nat.zero_lt_succ N⟩ (s + w))
        linarith
  · rw [segment_apply_nat hr N (hx.to_isSolOn.continuousOn_Icc ht) hk,
      segment_apply_nat hr N (hx.to_isSolOn.continuousOn_Icc hs) hk,
      coord_of_le _ hk.2, coord_of_le _ hk.2]
    exact coord_lipschitz_on_Icc hx hf_bound ⟨k, Nat.lt_succ_of_le hk.2⟩ (a := s) (b := t)
      hst hsub_st

/-- Solution segments $x_t$ satisfy `IsLipSegment` and $L_0$-Lipschitz continuity in $t$ on $I$
when $t - r \in I$ for all $t \in I$ and $|f^i| \le L_0$. -/
lemma segment_isLipSegment_and_lip {N : ℕ} {sys : SDDECyclic N} {I : Set ℝ}
    {x : Fin (N + 1) → ℝ → ℝ} (hx : IsSDDESolOn sys I x) (hr : 0 < sys.r) {L₀ : ℝ}
    (hL₀ : 0 < L₀) (hf_bound : ∀ i t u v, |sys.f i t u v| ≤ L₀)
    (hhist : ∀ t ∈ I, t - sys.r ∈ I) :
    (∀ t ∈ I, IsLipSegment sys.r N L₀ (segment sys.r N x t)) ∧
    (∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖segment sys.r N x t - segment sys.r N x s‖ ≤ L₀ * (t - s)) := by
  have hlip_seg : ∀ t ∈ I, IsLipSegment sys.r N L₀ (segment sys.r N x t) := by
    intro t ht s₁ hs₁ s₂ hs₂
    have hsub : Icc (t - sys.r) t ⊆ I := by
      have := hx.interval_ordConnected.uIcc_subset (hhist t ht) ht
      rwa [uIcc_of_le (by linarith)] at this
    rw [segment_apply_Icc hr N (hx.to_isSolOn.continuousOn_Icc ht) hs₁,
      segment_apply_Icc hr N (hx.to_isSolOn.continuousOn_Icc ht) hs₂,
      coord_of_le _ (Nat.zero_le N), coord_of_le _ (Nat.zero_le N)]
    rcases le_total s₁ s₂ with h12 | h21
    · rw [abs_sub_comm, abs_sub_comm s₁ s₂, abs_of_nonneg (sub_nonneg.mpr h12)]
      have hlip := coord_lipschitz_on_Icc hx hf_bound 0 (a := t + s₁) (b := t + s₂) (by linarith)
        ((Icc_subset_Icc (by linarith [hs₁.1]) (by linarith [hs₂.2])).trans hsub)
      change |x ⟨0, Nat.zero_lt_succ N⟩ (t + s₂) - x ⟨0, Nat.zero_lt_succ N⟩ (t + s₁)| ≤ _ at hlip
      linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      have hlip := coord_lipschitz_on_Icc hx hf_bound 0 (a := t + s₂) (b := t + s₁) (by linarith)
        ((Icc_subset_Icc (by linarith [hs₂.1]) (by linarith [hs₁.2])).trans hsub)
      change |x ⟨0, Nat.zero_lt_succ N⟩ (t + s₁) - x ⟨0, Nat.zero_lt_succ N⟩ (t + s₂)| ≤ _ at hlip
      linarith
  exact ⟨hlip_seg, fun s hs t ht hst ↦
    segment_lip_of_isLipSegment hx hr hL₀ hf_bound hlip_seg hs ht hst⟩

/-- Strict contraction bound on $\tau(t, x_t) - \tau(s, x_s)$ along a solution on $I$
with segments in $\mathcal{C}_{\mathbb{K}, L_0}$ (used in Proposition 4.2 and continuity of
$\eta$). -/
lemma implicitDelay_sol_lip {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {d : ImplicitTwoValDelay N} {δ : ℝ} {I : Set ℝ} {x : Fin (N + 1) → ℝ → ℝ}
    (hf_bound : ∀ i t u v, |f i t u v| ≤ d.L₀)
    (hx : IsSDDESolOn (implicitSDDECyclic f d δ) I x)
    (hlip_seg : ∀ t ∈ I, IsLipSegment d.r N d.L₀ (segment d.r N x t))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s < t) :
    |implicitDelay d t (segment d.r N x t) - implicitDelay d s (segment d.r N x s)| <
      t - s := by
  have hlip_t := segment_lip_of_isLipSegment hx d.r_pos d.L₀_pos hf_bound hlip_seg hs ht hst.le
  have hwd := implicitDelay_wellDefined_and_lip d t s (hlip_seg t ht) (hlip_seg s hs)
  have hden : 0 < 1 - d.lipR₂ * d.L₀ := sub_pos.mpr d.lipR₂_mul_L₀_lt_one
  have hcoeff_nn : 0 ≤ (d.lipR₁ + d.lipR₂) / (1 - d.lipR₂ * d.L₀) :=
    div_nonneg (add_nonneg d.lipR₁_nonneg d.lipR₂_nonneg) hden.le
  rw [abs_of_pos (sub_pos.mpr hst)] at hwd
  have hmul : ((d.lipR₁ + d.lipR₂) / (1 - d.lipR₂ * d.L₀)) *
      ‖segment d.r N x t - segment d.r N x s‖ ≤
    ((d.lipR₁ + d.lipR₂) / (1 - d.lipR₂ * d.L₀)) * (d.L₀ * (t - s)) :=
    mul_le_mul_of_nonneg_left hlip_t hcoeff_nn
  have hwd_lip : |implicitDelay d t (segment d.r N x t) - implicitDelay d s (segment d.r N x s)| ≤
      (d.lipR₃ / (1 - d.lipR₂ * d.L₀)) * (t - s) +
        ((d.lipR₁ + d.lipR₂) / (1 - d.lipR₂ * d.L₀)) *
          ‖segment d.r N x t - segment d.r N x s‖ := hwd.2.2.2.2
  have halg : (d.lipR₃ / (1 - d.lipR₂ * d.L₀)) * (t - s) +
      ((d.lipR₁ + d.lipR₂) / (1 - d.lipR₂ * d.L₀)) * (d.L₀ * (t - s)) =
      ((d.lipR₃ + (d.lipR₁ + d.lipR₂) * d.L₀) / (1 - d.lipR₂ * d.L₀)) * (t - s) := by ring
  have hle_slope : |implicitDelay d t (segment d.r N x t) - implicitDelay d s (segment d.r N x s)| ≤
      ((d.lipR₃ + (d.lipR₁ + d.lipR₂) * d.L₀) / (1 - d.lipR₂ * d.L₀)) * (t - s) := by
    linarith
  exact lt_of_le_of_lt hle_slope ((mul_lt_iff_lt_one_left (sub_pos.mpr hst)).mpr d.slope_lt_one)

/-- Proposition 4.2: if $|f^i| \le L_0$ and $x$ solves the
implicit-delay SDDE on an interval $I$ with segments in $\mathcal{C}_{\mathbb{K}, L_0}$, then
$\eta(t) = t - \tau(t, x_t)$ is strictly increasing on $I$. -/
theorem implicitDelay_eta_strictMono {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {d : ImplicitTwoValDelay N} {δ : ℝ} {I : Set ℝ} {x : Fin (N + 1) → ℝ → ℝ}
    (hf_bound : ∀ i t u v, |f i t u v| ≤ d.L₀)
    (hx : IsSDDESolOn (implicitSDDECyclic f d δ) I x)
    (hlip_seg : ∀ t ∈ I, IsLipSegment d.r N d.L₀ (segment d.r N x t)) :
    StrictMonoOn (fun t ↦ t - implicitDelay d t (segment d.r N x t)) I :=
  fun _ hs _ ht hst ↦ by
    have := (abs_lt.mp (implicitDelay_sol_lip hf_bound hx hlip_seg hs ht hst)).2; linarith

/-- For any entire solution of the implicit-delay SDDE with $|f^i| \le L_0$, the induced
`CyclicDDE` satisfies `(H_3)` (`IsValidDelay`). -/
theorem implicitDelay_isValidDelay {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {d : ImplicitTwoValDelay N} {δ : ℝ} {x : Fin (N + 1) → ℝ → ℝ}
    (hf_bound : ∀ i t u v, |f i t u v| ≤ d.L₀)
    (hx : IsSDDEEntireSol (implicitSDDECyclic f d δ) x) :
    ((implicitSDDECyclic f d δ).toCyclicDDE x).IsValidDelay := by
  set sys := (implicitSDDECyclic f d δ).toCyclicDDE x
  have hx' : IsSDDESolOn (implicitSDDECyclic f d δ) univ x := isSDDEEntireSol_iff.mp hx
  obtain ⟨hlip_seg, _⟩ :=
    segment_isLipSegment_and_lip hx' d.r_pos d.L₀_pos hf_bound (fun _ _ ↦ trivial)
  have hmono : StrictMono sys.η :=
    fun _ _ hlt ↦ implicitDelay_eta_strictMono hf_bound hx' hlip_seg trivial trivial hlt
  have hbounds : ∀ t : ℝ, 0 < sys.delay t ∧ sys.delay t ≤ d.r := by
    intro t
    have hwd := implicitDelay_wellDefined_and_lip d t t (hlip_seg t trivial) (hlip_seg t trivial)
    have hdel : sys.delay t = implicitDelay d t (segment d.r N x t) := by
      dsimp only [sys]
      rw [SDDECyclic.toCyclicDDE_delay]
      dsimp only [implicitSDDECyclic]
    rw [hdel]; exact ⟨hwd.1, hwd.2.1⟩
  have hcont : Continuous sys.η := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε / 2, half_pos hε, fun s hst ↦ ?_⟩
    rw [Real.dist_eq] at hst ⊢
    have hbound_le : ∀ a b : ℝ, a ≤ b → |sys.η b - sys.η a| ≤ 2 * (b - a) := by
      intro a b hab
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have h1 := (abs_lt.mp (implicitDelay_sol_lip hf_bound hx' hlip_seg
          trivial trivial hlt)).1
        rw [abs_of_pos (sub_pos.mpr (hmono hlt))]
        dsimp only [sys]
        rw [SDDECyclic.toCyclicDDE_η, SDDECyclic.toCyclicDDE_η]
        dsimp only [implicitSDDECyclic]; linarith
    rcases le_total s t with hst' | hts'
    · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst')] at hst
      rw [abs_sub_comm (sys.η s) (sys.η t)]; linarith [hbound_le s t hst']
    · rw [abs_of_nonneg (sub_nonneg.mpr hts')] at hst; linarith [hbound_le t s hts']
  exact ⟨d.r_pos, hcont, hmono, hbounds⟩

/-- Proposition 4.3(i): if $x$ is a backwards-bounded entire solution of the
implicit-delay SDDE with $|f^i| \le L_0$ and $R$ independent of its third argument $t$, and
$x(\eta^k(\sigma)) = 0$ for some $\sigma \in \mathbb{R}$ and all $k \in \mathbb{N}$, then
$x(t) = 0$ for all $t \in \mathbb{R}$. -/
theorem implicitDelay_eq_zero_of_orbit_zeros {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {d : ImplicitTwoValDelay N} {δ : ℝ} {x : Fin (N + 1) → ℝ → ℝ}
    (hf1 : ((implicitSDDECyclic f d δ).toCyclicDDE x).IsContinuousC1)
    (hf2 : ((implicitSDDECyclic f d δ).toCyclicDDE x).HasFeedback)
    (hf4 : ((implicitSDDECyclic f d δ).toCyclicDDE x).IsLinearlyBounded)
    (hf_bound : ∀ i t u v, |f i t u v| ≤ d.L₀)
    (hR_indep : ∀ u v t₁ t₂, d.R u v t₁ = d.R u v t₂)
    (hbdd : IsBackwardsBounded x)
    (hx : IsSDDEEntireSol (implicitSDDECyclic f d δ) x)
    (horbit : ∃ σ : ℝ, ∀ (k : ℕ) (i : Fin (N + 1)),
      x i (((implicitSDDECyclic f d δ).toCyclicDDE x).η^[k] σ) = 0) :
    ∀ (i : Fin (N + 1)) (t : ℝ), x i t = 0 := by
  set sys := (implicitSDDECyclic f d δ).toCyclicDDE x
  have hx' : IsSDDESolOn (implicitSDDECyclic f d δ) univ x := isSDDEEntireSol_iff.mp hx
  have hdelay : sys.IsValidDelay := implicitDelay_isValidDelay hf_bound hx
  have hx_cont : ∀ i : Fin (N + 1), Continuous (x i) := fun i ↦
    continuousOn_univ.mp (hx'.contDiffOn_coord i).continuousOn
  obtain ⟨σ, hσ_orbit⟩ := horbit
  have hη_lt_self : ∀ w : ℝ, sys.η w < w := fun w ↦ by
    have hd := (hdelay.2.2.2 w).1; rw [CyclicDDE.delay_def] at hd; linarith
  have hη_iter_le : ∀ k : ℕ, sys.η^[k] σ ≤ σ := fun k ↦ Nat.recOn k le_rfl fun _ ih ↦ by
    rw [Function.iterate_succ_apply']; exact (hη_lt_self _).le.trans ih
  obtain ⟨M, hM_pos, hM_bound⟩ := hbdd.exists_bound_le hx_cont (σ + d.r)
  obtain ⟨C, hC_pos, hC_bound⟩ := hf4 M hM_pos
  let z : ℕ → Fin (N + 1) → ℝ → ℝ := fun k i t ↦ x i (sys.η^[k] σ + t)
  have hz_bound : ∀ (k : ℕ) (i : Fin (N + 1)) (t : ℝ), t ∈ Icc 0 d.r → |z k i t| ≤ M :=
    fun k i t ht ↦ hM_bound i _ (by linarith [hη_iter_le k, ht.2])
  let Φ : ℝ → ℝ := fun t ↦ ⨆ p : ℕ × Fin (N + 1), |z p.1 p.2 t|
  have hΦ_bdd : ∀ t ∈ Icc 0 d.r, BddAbove (range fun p : ℕ × Fin (N + 1) ↦ |z p.1 p.2 t|) := by
    intro t ht; refine ⟨M, ?_⟩; rintro _ ⟨⟨k, i⟩, rfl⟩; exact hz_bound k i t ht
  have hΦ_ge : ∀ (k : ℕ) (i : Fin (N + 1)) (t : ℝ), t ∈ Icc 0 d.r → |z k i t| ≤ Φ t :=
    fun k i t ht ↦ le_ciSup (hΦ_bdd t ht) (k, i)
  have hΦ_nonneg : ∀ t ∈ Icc 0 d.r, 0 ≤ Φ t :=
    fun t ht ↦ (abs_nonneg _).trans (hΦ_ge 0 0 t ht)
  have hΦ_le_M : ∀ t ∈ Icc 0 d.r, Φ t ≤ M :=
    fun t ht ↦ ciSup_le fun ⟨k, i⟩ ↦ hz_bound k i t ht
  have hΦ_zero : Φ 0 = 0 := by
    have heq0 : (fun p : ℕ × Fin (N + 1) ↦ |z p.1 p.2 0|) = fun _ ↦ 0 := by
      ext ⟨k, i⟩; simp [z, hσ_orbit k i]
    dsimp [Φ]; rw [heq0, ciSup_const]
  obtain ⟨hlip_seg, _⟩ :=
    segment_isLipSegment_and_lip hx' d.r_pos d.L₀_pos hf_bound (fun _ _ ↦ trivial)
  have hx0_lip : ∀ u v : ℝ, |x 0 u - x 0 v| ≤ d.L₀ * |u - v| := fun u v ↦ by
    rcases le_total u v with huv | hvu
    · rw [abs_sub_comm, abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
      exact coord_lipschitz_on_Icc hx' hf_bound 0 huv (subset_univ _)
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact coord_lipschitz_on_Icc hx' hf_bound 0 hvu (subset_univ _)
  have hden : 0 < 1 - d.lipR₂ * d.L₀ := sub_pos.mpr d.lipR₂_mul_L₀_lt_one
  let K : ℝ := C * (2 + (d.lipR₁ * d.L₀ + 1) / (1 - d.lipR₂ * d.L₀))
  have hdiv_pos : 0 < (d.lipR₁ * d.L₀ + 1) / (1 - d.lipR₂ * d.L₀) :=
    div_pos (by nlinarith [d.lipR₁_nonneg, d.L₀_pos]) hden
  have hK_pos : 0 < K := mul_pos hC_pos (by linarith)
  let dz : ℕ → Fin (N + 1) → ℝ → ℝ := fun k i t ↦
    f i (sys.η^[k] σ + t) (z k i t) (nextCoord N sys.η x i.val (sys.η^[k] σ + t))
  have hz_deriv : ∀ (k : ℕ) (i : Fin (N + 1)) (t : ℝ), HasDerivAt (z k i) (dz k i t) t :=
    fun k i t ↦ by
      have h1 := (hx'.hasDerivWithinAt i (sys.η^[k] σ + t) trivial).hasDerivAt Filter.univ_mem
      have h2 : HasDerivAt (fun s : ℝ ↦ sys.η^[k] σ + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add (sys.η^[k] σ)
      have hc := h1.comp t h2
      rw [mul_one] at hc
      exact hc
  have hdz_bound : ∀ (k : ℕ) (i : Fin (N + 1)) (t : ℝ), t ∈ Icc 0 d.r →
      |dz k i t| ≤ K * Φ t := by
    intro k i t ht
    set w := sys.η^[k] σ + t
    have hw_le : w ≤ σ + d.r := by linarith [hη_iter_le k, ht.2]
    have hnext_le_M : |nextCoord N sys.η x i.val w| ≤ M := by
      by_cases hi : i.val < N
      · rw [nextCoord_of_lt _ _ hi, coord_of_le _ (Nat.succ_le_of_lt hi)]
        exact hM_bound _ w hw_le
      · have hi_eq : i = Fin.last N := by ext; dsimp; omega
        subst hi_eq
        simp only [Fin.val_last, nextCoord_last, coord_of_le _ (Nat.zero_le N)]
        exact hM_bound 0 (sys.η w) ((hη_lt_self w).le.trans hw_le)
    have hf_lin : |dz k i t| ≤ C * (|z k i t| + |nextCoord N sys.η x i.val w|) :=
      hC_bound i w (z k i t) (nextCoord N sys.η x i.val w) (hz_bound k i t ht) hnext_le_M
    by_cases hi : i.val < N
    · have hnext_eq : nextCoord N sys.η x i.val w = z k ⟨i.val + 1, Nat.succ_lt_succ hi⟩ t := by
        rw [nextCoord_of_lt _ _ hi, coord_of_le _ (Nat.succ_le_of_lt hi)]
      rw [hnext_eq] at hf_lin
      have hid : C * (Φ t + Φ t) + C * ((d.lipR₁ * d.L₀ + 1) / (1 - d.lipR₂ * d.L₀)) * Φ t =
          K * Φ t := by dsimp only [K]; ring
      have hterm_nn : 0 ≤ C * ((d.lipR₁ * d.L₀ + 1) / (1 - d.lipR₂ * d.L₀)) * Φ t :=
        mul_nonneg (mul_nonneg hC_pos.le hdiv_pos.le) (hΦ_nonneg t ht)
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add (hΦ_ge k i t ht) (hΦ_ge k ⟨i.val + 1, Nat.succ_lt_succ hi⟩ t ht)) hC_pos.le
      linarith
    · have hi_eq : i = Fin.last N := by ext; dsimp; omega
      subst hi_eq
      simp only [Fin.val_last, nextCoord_last, coord_of_le _ (Nat.zero_le N)] at hf_lin
      change |dz k (Fin.last N) t| ≤ C * (|z k (Fin.last N) t| + |x 0 (sys.η w)|) at hf_lin
      set τ : ℝ → ℝ := fun s ↦ implicitDelay d s (segment d.r N x s)
      have hτ_fp : ∀ s : ℝ, τ s = d.R (fun j : Fin (N + 1) ↦ x j s) (x 0 (sys.η s)) s := by
        intro s
        have hlip_s : IsLipSegment d.r N d.L₀ (segment d.r N x s) := hlip_seg s trivial
        have hwd := implicitDelay_wellDefined_and_lip d s s hlip_s hlip_s
        have hseg_val : (fun j : Fin (N + 1) ↦ extendByZero d.r N (segment d.r N x s) (j : ℝ)) =
            fun j : Fin (N + 1) ↦ x j s := by
          ext j
          rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
          · have hj_eq : j = 0 := Fin.ext hj0
            subst hj_eq
            simp only [Fin.val_zero, Nat.cast_zero]
            rw [segment_apply_Icc d.r_pos N (hx'.to_isSolOn.continuousOn_Icc trivial)
              ⟨by linarith [d.r_pos], le_rfl⟩, coord_of_le _ (Nat.zero_le N), add_zero]
            rfl
          · have hj_mem : j.val ∈ Icc 1 N := ⟨hjpos, Nat.le_of_lt_succ j.isLt⟩
            rw [segment_apply_nat d.r_pos N (hx'.to_isSolOn.continuousOn_Icc trivial) hj_mem,
              coord_of_le _ hj_mem.2]
        have hτ_Icc : -τ s ∈ Icc (-d.r) 0 := ⟨by linarith [hwd.2.1], by linarith [hwd.1]⟩
        have hseg_del : extendByZero d.r N (segment d.r N x s) (-τ s) = x 0 (sys.η s) := by
          rw [segment_apply_Icc d.r_pos N (hx'.to_isSolOn.continuousOn_Icc trivial) hτ_Icc,
            coord_of_le _ (Nat.zero_le N)]
          rfl
        have hfp : τ s = d.R (fun j : Fin (N + 1) ↦ extendByZero d.r N (segment d.r N x s) (j : ℝ))
            (extendByZero d.r N (segment d.r N x s) (-τ s)) s := hwd.2.2.1
        rw [hseg_val, hseg_del] at hfp
        exact hfp
      have hτ_diff : |τ (sys.η^[k] σ) - τ w| ≤ d.lipR₁ * Φ t + d.lipR₂ * |x 0 (sys.η w)| := by
        have hv0 : x 0 (sys.η (sys.η^[k] σ)) = 0 := by
          rw [← Function.iterate_succ_apply' sys.η k]; exact hσ_orbit (k + 1) 0
        rw [hτ_fp (sys.η^[k] σ), hτ_fp w,
          hR_indep (fun j ↦ x j (sys.η^[k] σ)) (x 0 (sys.η (sys.η^[k] σ))) (sys.η^[k] σ) w, hv0]
        have htri := abs_sub_le (d.R (fun j ↦ x j (sys.η^[k] σ)) 0 w)
          (d.R (fun j ↦ x j w) 0 w) (d.R (fun j ↦ x j w) (x 0 (sys.η w)) w)
        have hR1 := d.lip_first (fun j ↦ x j (sys.η^[k] σ)) (fun j ↦ x j w) 0 w
        have hR2 := d.lip_second (fun j ↦ x j w) 0 (x 0 (sys.η w)) w
        rw [zero_sub, abs_neg] at hR2
        have hunorm : ‖(fun j : Fin (N + 1) ↦ x j (sys.η^[k] σ)) - (fun j ↦ x j w)‖ ≤ Φ t := by
          rw [pi_norm_le_iff_of_nonneg (hΦ_nonneg t ht)]
          intro j; rw [Pi.sub_apply, Real.norm_eq_abs, hσ_orbit k j, zero_sub, abs_neg]
          exact hΦ_ge k j t ht
        have hmul1 := mul_le_mul_of_nonneg_left hunorm d.lipR₁_nonneg
        linarith
      have hx0_est : |x 0 (sys.η w)| ≤ ((d.lipR₁ * d.L₀ + 1) / (1 - d.lipR₂ * d.L₀)) * Φ t := by
        have htri := abs_sub_le (x 0 (sys.η w)) (x 0 (sys.η^[k + 1] σ + t)) 0
        rw [sub_zero, sub_zero] at htri
        have hlip_x0 := hx0_lip (sys.η w) (sys.η^[k + 1] σ + t)
        have hdiff_arg : sys.η w - (sys.η^[k + 1] σ + t) = τ (sys.η^[k] σ) - τ w := by
          have hη_eq : ∀ s : ℝ, sys.η s = s - τ s := fun _ ↦ rfl
          rw [Function.iterate_succ_apply', hη_eq w, hη_eq (sys.η^[k] σ)]
          dsimp only [w]; ring
        rw [hdiff_arg] at hlip_x0
        have hz_k1 : |x 0 (sys.η^[k + 1] σ + t)| ≤ Φ t := hΦ_ge (k + 1) 0 t ht
        have hmul := mul_le_mul_of_nonneg_left hτ_diff d.L₀_pos.le
        rw [div_mul_eq_mul_div, le_div_iff₀ hden]
        linarith
      have hid : C * (Φ t + ((d.lipR₁ * d.L₀ + 1) / (1 - d.lipR₂ * d.L₀)) * Φ t) + C * Φ t =
          K * Φ t := by dsimp only [K]; ring
      have hnonneg_CΦ : 0 ≤ C * Φ t := mul_nonneg hC_pos.le (hΦ_nonneg t ht)
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add (hΦ_ge k (Fin.last N) t ht) hx0_est) hC_pos.le
      linarith
  have hΦ_lip : ∀ s ∈ Icc 0 d.r, ∀ t ∈ Icc 0 d.r, |Φ t - Φ s| ≤ (K * M) * |t - s| := by
    have hstep : ∀ s ∈ Icc 0 d.r, ∀ t ∈ Icc 0 d.r, s ≤ t → |Φ t - Φ s| ≤ (K * M) * (t - s) := by
      intro s hs t ht hst
      have hcomp_le : ∀ (k : ℕ) (i : Fin (N + 1)), |z k i t - z k i s| ≤ (K * M) * (t - s) := by
        intro k i
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u _ ↦ (hz_deriv k i u).hasDerivWithinAt (s := Icc s t))
          (fun u hu ↦ by
            have hu_r : u ∈ Icc 0 d.r := Icc_subset_Icc hs.1 ht.2 hu
            rw [Real.norm_eq_abs]
            exact (hdz_bound k i u hu_r).trans
              (mul_le_mul_of_nonneg_left (hΦ_le_M u hu_r) hK_pos.le))
          (convex_Icc s t) (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
        simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] using hmvt
      rw [abs_le]; refine ⟨?_, ?_⟩
      · have h2 : Φ s ≤ Φ t + (K * M) * (t - s) := ciSup_le fun ⟨k, i⟩ ↦ by
          have := abs_sub_le (z k i s) (z k i t) 0; rw [sub_zero, sub_zero, abs_sub_comm] at this
          linarith [hcomp_le k i, hΦ_ge k i t ht]
        linarith
      · have h1 : Φ t ≤ Φ s + (K * M) * (t - s) := ciSup_le fun ⟨k, i⟩ ↦ by
          have := abs_sub_le (z k i t) (z k i s) 0; rw [sub_zero, sub_zero] at this
          linarith [hcomp_le k i, hΦ_ge k i s hs]
        linarith
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]; exact hstep s hs t ht hst
    · rw [abs_sub_comm, abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hstep t ht s hs hts
  have hΦ_cont : ContinuousOn Φ (Icc 0 d.r) := by
    rw [Metric.continuousOn_iff]; intro t ht ε hε
    refine ⟨ε / (K * M + 1), div_pos hε (by positivity), fun s hs hst ↦ ?_⟩
    rw [Real.dist_eq] at hst ⊢
    have hpos1 : 0 < K * M + 1 := by positivity
    nlinarith [hΦ_lip t ht s hs, abs_nonneg (s - t), mul_div_cancel₀ ε hpos1.ne']
  have hgron : ∀ t ∈ Icc 0 d.r, Φ t ≤ gronwallBound 0 K 0 (t - 0) := by
    refine le_gronwallBound_of_liminf_deriv_right_le (f' := fun s ↦ K * Φ s)
      hΦ_cont (fun t₀ ht₀ r' hr' ↦ ?_) (by simp [hΦ_zero]) (fun t₀ ht₀ ↦ by simp)
    set r'' := (K * Φ t₀ + r') / 2
    have hr''_gt : K * Φ t₀ < r'' := by dsimp only [r'']; linarith
    have hr''_lt : r'' < r' := by dsimp only [r'']; linarith
    have hev_Icc := Tendsto.eventually_lt_const hr''_gt
      (continuousWithinAt_const.mul (hΦ_cont t₀ ⟨ht₀.1, ht₀.2.le⟩))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_Icc
    obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := hev_Icc
    rw [Filter.frequently_iff]; intro U hU
    rw [mem_nhdsWithin] at hU; obtain ⟨V, hV_open, ht₀V, hVU⟩ := hU
    rw [Metric.isOpen_iff] at hV_open; obtain ⟨δ₂, hδ₂_pos, hδ₂_ball⟩ := hV_open t₀ ht₀V
    set η_step := min (min (δ₁ / 2) (δ₂ / 2)) ((d.r - t₀) / 2)
    have hstep_pos : 0 < η_step :=
      lt_min (lt_min (half_pos hδ₁_pos) (half_pos hδ₂_pos)) (half_pos (sub_pos.mpr ht₀.2))
    set u := t₀ + η_step
    have hu_gt : t₀ < u := by linarith
    have hu_lt_r : u < d.r := by have : η_step ≤ (d.r - t₀) / 2 := min_le_right _ _; linarith
    have hu_Icc : u ∈ Icc 0 d.r := ⟨by linarith [ht₀.1], hu_lt_r.le⟩
    have hu_V : u ∈ V := by
      apply hδ₂_ball
      rw [Metric.mem_ball, Real.dist_eq, show u - t₀ = η_step by ring, abs_of_pos hstep_pos]
      have : η_step ≤ δ₂ / 2 := (min_le_left _ _).trans (min_le_right _ _); linarith
    refine ⟨u, hVU ⟨hu_V, hu_gt⟩, ?_⟩
    have hcomp_le : ∀ (k : ℕ) (i : Fin (N + 1)), |z k i u - z k i t₀| ≤ r'' * (u - t₀) := by
      intro k i
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hz_deriv k i s).hasDerivWithinAt (s := Icc t₀ u))
        (fun s hs ↦ by
          have hs_r : s ∈ Icc 0 d.r := Icc_subset_Icc ht₀.1 hu_Icc.2 hs
          have hs_dist : dist s t₀ < δ₁ := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            have : η_step ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith [hs.2]
          rw [Real.norm_eq_abs]; exact (hdz_bound k i s hs_r).trans (hδ₁_spec hs_dist hs_r).le)
        (convex_Icc t₀ u) (left_mem_Icc.mpr hu_gt.le) (right_mem_Icc.mpr hu_gt.le)
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu_gt.le)] using hmvt
    have hΦu_le : Φ u ≤ Φ t₀ + r'' * (u - t₀) := ciSup_le fun ⟨k, i⟩ ↦ by
      have := abs_sub_le (z k i u) (z k i t₀) 0; rw [sub_zero, sub_zero] at this
      linarith [hcomp_le k i, hΦ_ge k i t₀ ⟨ht₀.1, ht₀.2.le⟩]
    have hinv_pos : 0 < (u - t₀)⁻¹ := inv_pos.mpr (sub_pos.mpr hu_gt)
    have hquot : (u - t₀)⁻¹ * (Φ u - Φ t₀) ≤ r'' := by
      calc (u - t₀)⁻¹ * (Φ u - Φ t₀)
          ≤ (u - t₀)⁻¹ * (r'' * (u - t₀)) := mul_le_mul_of_nonneg_left (by linarith) hinv_pos.le
        _ = r'' := by field_simp
    exact lt_of_le_of_lt hquot hr''_lt
  have hz_all_zero : ∀ (k : ℕ) (i : Fin (N + 1)) (t : ℝ), t ∈ Icc 0 d.r → z k i t = 0 :=
    fun k i t ht ↦ abs_nonpos_iff.mp
      ((hΦ_ge k i t ht).trans (gronwallBound_ε0_δ0 K (t - 0) ▸ hgron t ht))
  have hseg_zero : ∀ k : ℕ, segment d.r N x (sys.η^[k] σ + d.r) = 0 := by
    intro k; ext ⟨s, hsK⟩; simp only [ContinuousMap.zero_apply]
    have hzero_ext : extendByZero d.r N (segment d.r N x (sys.η^[k] σ + d.r)) s = 0 := by
      rcases hsK with hsIcc | ⟨j, hj, rfl⟩
      · rw [segment_apply_Icc d.r_pos N (t := sys.η^[k] σ + d.r)
            (hx'.to_isSolOn.continuousOn_Icc trivial) hsIcc,
          coord_of_le _ (Nat.zero_le N),
          show (sys.η^[k] σ + d.r) + s = sys.η^[k] σ + (d.r + s) by ring]
        exact hz_all_zero k 0 (d.r + s) ⟨by linarith [hsIcc.1], by linarith [hsIcc.2]⟩
      · rw [segment_apply_nat d.r_pos N (t := sys.η^[k] σ + d.r)
            (hx'.to_isSolOn.continuousOn_Icc trivial) hj,
          coord_of_le _ hj.2]
        exact hz_all_zero k ⟨j, Nat.lt_succ_of_le hj.2⟩ d.r ⟨d.r_pos.le, le_rfl⟩
    rwa [extendByZero_of_mem _ hsK] at hzero_ext
  have hη_atBot : Tendsto (fun k : ℕ ↦ sys.η^[k] σ) atTop atBot :=
    tendsto_eta_iterate_atBot hdelay σ
  intro i t
  obtain ⟨k, hk⟩ := ((tendsto_atBot.mp hη_atBot) (t - d.r)).exists
  have hinv : segment d.r N x t = 0 := linearReduction_zero_invariant hf1 hf2 hdelay
    hx'.to_isSolOn trivial (hseg_zero k) trivial (by linarith)
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq
    have h0_mem : (0 : ℝ) ∈ Icc (-d.r) 0 := ⟨by linarith [d.r_pos], le_rfl⟩
    have hseg_t := segment_apply_Icc d.r_pos N (t := t)
      (hx'.to_isSolOn.continuousOn_Icc trivial) h0_mem
    rw [hinv, extendByZero_of_mem _ (mem_KSet_of_mem_Icc h0_mem)] at hseg_t
    simp only [ContinuousMap.zero_apply, coord_of_le _ (Nat.zero_le N), add_zero] at hseg_t
    exact hseg_t.symm
  · have hj_mem : i.val ∈ Icc 1 N := ⟨hipos, Nat.le_of_lt_succ i.isLt⟩
    have hseg_nat := segment_apply_nat d.r_pos N (t := t)
      (hx'.to_isSolOn.continuousOn_Icc trivial) hj_mem
    rw [hinv, extendByZero_of_mem _ (mem_KSet_of_nat_mem_Icc hj_mem)] at hseg_nat
    simp only [ContinuousMap.zero_apply, coord_of_le _ hj_mem.2] at hseg_nat
    exact hseg_nat.symm

/-- Proposition 4.3(ii): if $x$ is a nontrivial backwards-bounded entire
solution of the autonomous-delay implicit SDDE, then $V(x_t, -\tau(t)) < \infty$ for all
$t \in \mathbb{R}$. -/
theorem implicitDelay_lyapunovVAt_lt_top {N : ℕ} {f : Fin (N + 1) → ℝ → ℝ → ℝ → ℝ}
    {d : ImplicitTwoValDelay N} {δ : ℝ} {x : Fin (N + 1) → ℝ → ℝ}
    (hf1 : ((implicitSDDECyclic f d δ).toCyclicDDE x).IsContinuousC1)
    (hf2 : ((implicitSDDECyclic f d δ).toCyclicDDE x).HasFeedback)
    (hf4 : ((implicitSDDECyclic f d δ).toCyclicDDE x).IsLinearlyBounded)
    (hf_bound : ∀ i t u v, |f i t u v| ≤ d.L₀)
    (hR_indep : ∀ u v t₁ t₂, d.R u v t₁ = d.R u v t₂)
    (hbdd : IsBackwardsBounded x)
    (hx : IsSDDEEntireSol (implicitSDDECyclic f d δ) x)
    (hnontriv : ∃ (i : Fin (N + 1)) (t : ℝ), x i t ≠ 0) :
    ∀ t : ℝ, lyapunovVAt δ d.r N (segment d.r N x t)
      (-implicitDelay d t (segment d.r N x t)) < ⊤ := by
  set sys := (implicitSDDECyclic f d δ).toCyclicDDE x
  have hdelay : sys.IsValidDelay := implicitDelay_isValidDelay hf_bound hx
  intro t₀
  by_contra hnot_lt
  have htop : lyapunovVAt sys.δ sys.r N (segment sys.r N x t₀) (-sys.delay t₀) = ⊤ := by
    have heq : sys.delay t₀ = implicitDelay d t₀ (segment d.r N x t₀) := by
      dsimp only [sys]
      rw [SDDECyclic.toCyclicDDE_delay]
      dsimp only [implicitSDDECyclic]
    rw [heq]
    exact top_le_iff.mp (not_lt.mp hnot_lt)
  obtain ⟨σ, _, hiop⟩ := exists_isInfiniteOscillationPoint_of_lyapunovVAt_eq_top
    hdelay hx.to_isEntireSol (mem_univ t₀) (mem_univ (sys.η t₀)) htop
  have hiop_iter : ∀ k : ℕ, IsInfiniteOscillationPoint sys.r univ x (sys.η^[k] σ) := by
    intro k; induction k with
    | zero => simpa using hiop
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact isInfiniteOscillationPoint_eta hf1 hf2 hdelay hx.to_isEntireSol ih (mem_univ _)
  have hzeros : ∀ (k : ℕ) (j : Fin (N + 1)), x j (sys.η^[k] σ) = 0 := fun k j ↦
    eq_zero_of_isInfiniteOscillationPoint hf1 hf2 hdelay hx.to_isEntireSol (hiop_iter k)
      ⟨sys.η^[k] σ - 1, mem_univ _, by linarith⟩ j
  obtain ⟨i, t, hne⟩ := hnontriv
  exact hne (implicitDelay_eq_zero_of_orbit_zeros hf1 hf2 hf4 hf_bound hR_indep hbdd hx
    ⟨σ, hzeros⟩ i t)

end ImplicitTwoValueDelay

end Papers.arxiv_2502_03648
