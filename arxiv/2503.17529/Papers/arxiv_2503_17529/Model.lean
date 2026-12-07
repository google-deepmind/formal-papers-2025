module

/- Source paper attribution (adapted work):
Title: Network-Driven Global Stability Analysis: SVIRS Epidemic Model
Authors: Madhab Barman, Nachiketa Mishra
Source: arXiv:2503.17529 (v1), https://arxiv.org/abs/2503.17529, DOI: 10.1142/S0218339025500093
Copyright: Copyright (c) 2025 Madhab Barman, Nachiketa Mishra
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import PaperLib.Combinatorics.WeightedGraph.DifferentialCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Networked SVIRS Epidemic Model: Formulation, Well-Posedness, and Conservation

This module formalizes the weighted-undirected networked Susceptible–Vaccinated–Infected–Removed–
Susceptible (SVIRS) epidemic model with discrete graph Laplacian diffusion introduced in Section 1
of Barman and Mishra (`arXiv:2503.17529v1`).

The spatial domain is a finite vertex set `V` equipped with symmetric nonnegative edge weights
`w : V → V → ℝ` (`WeightedGraph.IsGraphWeight w`), whose discrete Laplacian operator
`WeightedGraph.graphLaplacian w` satisfies
`(Δ F)(x) = ∑ y : V, w x y * (F y - F x)` (matching Eq. (1.1), `main.tex:110`, when `w x y = 0` for
non-adjacent vertices).

## Main declarations

- `Papers.arxiv_2503_17529.Params`: canonical parameter record `(N, r, μ, p, β, ξ, η, σ, γ, ε)`
  with the standing nonnegativity and range assumptions from Section 1 and Table 1 (`N > 0`,
  `0 < r < 1`, `0 ≤ p ≤ 1`, `0 ≤ σ ≤ 1`, `0 < ε ≤ 1`, `μ, β, ξ, η, γ ≥ 0`).
- `Papers.arxiv_2503_17529.FullState`, `Papers.arxiv_2503_17529.ReducedState`: full
  four-compartment state `(S, V, I, R)` and reduced three-compartment state `(S, V, I)` on `V`.
- `Papers.arxiv_2503_17529.rhsS`, `Papers.arxiv_2503_17529.rhsV`,
  `Papers.arxiv_2503_17529.rhsI`, `Papers.arxiv_2503_17529.rhsR`,
  `Papers.arxiv_2503_17529.reducedRhsS`: right-hand sides of the full and
  reduced networked SVIRS ODE systems.
- `Papers.arxiv_2503_17529.IsFullSolution`, `Papers.arxiv_2503_17529.IsReducedSolution`:
  solution predicates for the full system and the reduced system obtained by `R = N - S - V - I`.
- `Papers.arxiv_2503_17529.totalPop_eq_const`: exact per-node total population conservation
  `S x t + V x t + I x t + R x t = N` for all `x ∈ V` and `t ≥ 0` from initial condition
  Eq. (1.3) (`main.tex:126-131`), proved directly via the heat/damping ODE for
  `U(x, t) = S + V + I + R - N` without invoking external citations.
- `Papers.arxiv_2503_17529.nonneg_of_isFullSolution`,
  `Papers.arxiv_2503_17529.le_totalPop_of_isFullSolution`,
  `Papers.arxiv_2503_17529.strictPos_of_isReducedSolution`: forward invariance of the nonnegative
  bounded region (`0 ≤ S, V, I, R ≤ N`) and strict positivity of `(S, V, I)` from strictly
  positive initial data.
- `Papers.arxiv_2503_17529.isReducedSolution_of_isFullSolution`,
  `Papers.arxiv_2503_17529.isFullSolution_of_isReducedSolution`: exact equivalence between the
  full SVIRS system and the reduced `(S, V, I)` system.

## Source correspondence

- `main.tex` (Section 1, Table 1, and Section 2 Eq. (2.1)):
  - Eq. (1.1) (`main.tex:110-112`): `WeightedGraph.graphLaplacian`.
  - Table 1 (`main.tex:138-161`): `Papers.arxiv_2503_17529.Params`.
  - System Eqs. (1.2)–(1.3) (`main.tex:114-131`): `Papers.arxiv_2503_17529.IsFullSolution`.
  - Section 1 conservation & nonnegativity/boundedness claims (`main.tex:133`):
    `Papers.arxiv_2503_17529.totalPop_eq_const`,
    `Papers.arxiv_2503_17529.nonneg_of_isFullSolution`,
    `Papers.arxiv_2503_17529.le_totalPop_of_isFullSolution`.
  - Reduced system Eq. (2.1) (`main.tex:297-305`) & equivalence:
    `Papers.arxiv_2503_17529.IsReducedSolution`,
    `Papers.arxiv_2503_17529.isReducedSolution_of_isFullSolution`,
    `Papers.arxiv_2503_17529.isFullSolution_of_isReducedSolution`.

## Formalization Notes

`Params` preserves Table 1's `0 ≤ μ` (`main.tex:132, 149`); see `README.md#formalization-notes`
for the positive-`μ` and nonempty-graph conditions required by downstream equilibrium and
stability theorems.
-/

public section

open Filter Set Topology WeightedGraph

namespace Papers.arxiv_2503_17529

/-! ### 1. Model Parameters and State Spaces -/

/-- Parameter structure for the networked SVIRS epidemic model (Eq. (1.2), Table 1,
`main.tex:114-161`). -/
@[ext]
structure Params where
  /-- Total population per node $N > 0$. -/
  N : ℝ
  /-- Fraction of newborns vaccinated $0 < r < 1$. -/
  r : ℝ
  /-- Natural birth and death rate $\mu \ge 0$. -/
  μ : ℝ
  /-- Vaccination rate $0 \le p \le 1$. -/
  p : ℝ
  /-- Disease transmission rate $\beta \ge 0$. -/
  β : ℝ
  /-- Vaccine-induced immunity waning rate $\xi \ge 0$. -/
  ξ : ℝ
  /-- Post-recovery immunity waning rate $\eta \ge 0$. -/
  η : ℝ
  /-- Vaccine ineffectiveness factor $0 \le \sigma \le 1$. -/
  σ : ℝ
  /-- Recovery / removal rate $\gamma \ge 0$. -/
  γ : ℝ
  /-- Population mobility / Laplacian diffusion rate $0 < \varepsilon \le 1$. -/
  ε : ℝ
  /-- Positivity of per-node total population $N > 0$. -/
  N_pos : 0 < N
  /-- Lower bound $0 < r$. -/
  r_pos : 0 < r
  /-- Upper bound $r < 1$. -/
  r_lt_one : r < 1
  /-- Nonnegativity $\mu \ge 0$. -/
  μ_nonneg : 0 ≤ μ
  /-- Nonnegativity $0 \le p$. -/
  p_nonneg : 0 ≤ p
  /-- Upper bound $p \le 1$. -/
  p_le_one : p ≤ 1
  /-- Nonnegativity $\beta \ge 0$. -/
  β_nonneg : 0 ≤ β
  /-- Nonnegativity $\xi \ge 0$. -/
  ξ_nonneg : 0 ≤ ξ
  /-- Nonnegativity $\eta \ge 0$. -/
  η_nonneg : 0 ≤ η
  /-- Nonnegativity $0 \le \sigma$. -/
  σ_nonneg : 0 ≤ σ
  /-- Upper bound $\sigma \le 1$. -/
  σ_le_one : σ ≤ 1
  /-- Nonnegativity $\gamma \ge 0$. -/
  γ_nonneg : 0 ≤ γ
  /-- Positivity of diffusion rate $0 < \varepsilon$. -/
  ε_pos : 0 < ε
  /-- Upper bound $\varepsilon \le 1$. -/
  ε_le_one : ε ≤ 1

/-- Convenience lemma: `0 < 1 - P.r`. -/
lemma Params.one_sub_r_pos (P : Params) : 0 < 1 - P.r := sub_pos.mpr P.r_lt_one

/-- Convenience lemma: `0 ≤ P.N`. -/
lemma Params.N_nonneg (P : Params) : 0 ≤ P.N := P.N_pos.le

/-- Convenience lemma: `0 ≤ P.ε`. -/
lemma Params.ε_nonneg (P : Params) : 0 ≤ P.ε := P.ε_pos.le

/-- Full four-compartment spatial state `(S, V, I, R)` on vertex set `ν`. -/
@[ext]
structure FullState (ν : Type*) where
  /-- Susceptible population at each node. -/
  S : ν → ℝ
  /-- Vaccinated population at each node. -/
  V : ν → ℝ
  /-- Infected population at each node. -/
  I : ν → ℝ
  /-- Removed population at each node. -/
  R : ν → ℝ

/-- Reduced three-compartment spatial state `(S, V, I)` on vertex set `ν`. -/
@[ext]
structure ReducedState (ν : Type*) where
  /-- Susceptible population at each node. -/
  S : ν → ℝ
  /-- Vaccinated population at each node. -/
  V : ν → ℝ
  /-- Infected population at each node. -/
  I : ν → ℝ

section Equations

variable {V : Type*} [Fintype V]

/-! ### 2. Networked SVIRS Right-Hand Sides and Solution Predicates -/

/-- Right-hand side for `dS/dt(x, t)` in the full SVIRS system. -/
@[expose] noncomputable def rhsS (P : Params) (w : V → V → ℝ) (S V_ I R : V → ℝ) (x : V) :
    ℝ :=
  P.ε * graphLaplacian w S x + P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S x -
    P.β * S x * I x + P.ξ * V_ x + P.η * R x

/-- Right-hand side for `dV/dt(x, t)` in the full SVIRS system. -/
@[expose] noncomputable def rhsV (P : Params) (w : V → V → ℝ) (S V_ I : V → ℝ) (x : V) : ℝ :=
  P.ε * graphLaplacian w V_ x + P.μ * P.r * P.N + P.p * S x -
    P.β * P.σ * V_ x * I x - (P.μ + P.ξ) * V_ x

/-- Right-hand side for `dI/dt(x, t)` in the full SVIRS system. -/
@[expose] noncomputable def rhsI (P : Params) (w : V → V → ℝ) (S V_ I : V → ℝ) (x : V) : ℝ :=
  P.ε * graphLaplacian w I x + P.β * S x * I x + P.β * P.σ * V_ x * I x -
    (P.μ + P.γ) * I x

/-- Right-hand side for `dR/dt(x, t)` in the full SVIRS system. -/
@[expose] noncomputable def rhsR (P : Params) (w : V → V → ℝ) (I R : V → ℝ) (x : V) : ℝ :=
  P.ε * graphLaplacian w R x + P.γ * I x - (P.μ + P.η) * R x

/-- Right-hand side for `dS/dt(x, t)` in the reduced SVIRS system,
obtained by substituting `R = N - S - V - I`. -/
@[expose] noncomputable def reducedRhsS (P : Params) (w : V → V → ℝ) (S V_ I : V → ℝ) (x : V) :
    ℝ :=
  P.ε * graphLaplacian w S x + P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S x -
    P.β * S x * I x + P.ξ * V_ x + P.η * (P.N - S x - V_ x - I x)

lemma rhsS_def (P : Params) (w : V → V → ℝ) (S V_ I R : V → ℝ) (x : V) :
    rhsS P w S V_ I R x = P.ε * graphLaplacian w S x + P.μ * (1 - P.r) * P.N -
      (P.μ + P.p) * S x - P.β * S x * I x + P.ξ * V_ x + P.η * R x := rfl

lemma rhsV_def (P : Params) (w : V → V → ℝ) (S V_ I : V → ℝ) (x : V) :
    rhsV P w S V_ I x = P.ε * graphLaplacian w V_ x + P.μ * P.r * P.N + P.p * S x -
      P.β * P.σ * V_ x * I x - (P.μ + P.ξ) * V_ x := rfl

lemma rhsI_def (P : Params) (w : V → V → ℝ) (S V_ I : V → ℝ) (x : V) :
    rhsI P w S V_ I x = P.ε * graphLaplacian w I x + P.β * S x * I x +
      P.β * P.σ * V_ x * I x - (P.μ + P.γ) * I x := rfl

lemma rhsR_def (P : Params) (w : V → V → ℝ) (I R : V → ℝ) (x : V) :
    rhsR P w I R x = P.ε * graphLaplacian w R x + P.γ * I x - (P.μ + P.η) * R x := rfl

lemma reducedRhsS_def (P : Params) (w : V → V → ℝ) (S V_ I : V → ℝ) (x : V) :
    reducedRhsS P w S V_ I x = P.ε * graphLaplacian w S x + P.μ * (1 - P.r) * P.N -
      (P.μ + P.p) * S x - P.β * S x * I x + P.ξ * V_ x + P.η * (P.N - S x - V_ x - I x) := rfl

/-- The sum of the four full-system right-hand sides at node `x` equals
`ε * Δ(S + V + I + R - N)(x) - μ * (S + V + I + R - N)(x)`. -/
theorem rhs_sum_eq (P : Params) (w : V → V → ℝ) (S V_ I R : V → ℝ) (x : V) :
    rhsS P w S V_ I R x + rhsV P w S V_ I x + rhsI P w S V_ I x + rhsR P w I R x =
      P.ε * graphLaplacian w (fun y ↦ S y + V_ y + I y + R y - P.N) x -
        P.μ * (S x + V_ x + I x + R x - P.N) := by
  simp only [rhsS_def, rhsV_def, rhsI_def, rhsR_def, graphLaplacian_apply]
  have hlap :
      ∑ y : V, w x y * (S y - S x) + ∑ y : V, w x y * (V_ y - V_ x) +
        ∑ y : V, w x y * (I y - I x) + ∑ y : V, w x y * (R y - R x) =
      ∑ y : V, w x y * ((S y + V_ y + I y + R y - P.N) - (S x + V_ x + I x + R x - P.N)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  linarith [congrArg (P.ε * ·) hlap]

/-- A global forward solution `(S, V, I, R) : V → ℝ → ℝ` to the full networked SVIRS ODE system
on `[0, ∞)` (differentiable on `[0, ∞)` in time at every node `x`). -/
@[expose] def IsFullSolution (P : Params) (w : V → V → ℝ)
    (S V_ I R : V → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ x : V,
    HasDerivAt (S x) (rhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t)
      (fun y ↦ R y t) x) t ∧
    HasDerivAt (V_ x) (rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t ∧
    HasDerivAt (I x) (rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t ∧
    HasDerivAt (R x) (rhsR P w (fun y ↦ I y t) (fun y ↦ R y t) x) t

lemma isFullSolution_def (P : Params) (w : V → V → ℝ) (S V_ I R : V → ℝ → ℝ) :
    IsFullSolution P w S V_ I R =
      (∀ t ≥ 0, ∀ x : V,
        HasDerivAt (S x) (rhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t)
          (fun y ↦ R y t) x) t ∧
        HasDerivAt (V_ x) (rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t ∧
        HasDerivAt (I x) (rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t ∧
        HasDerivAt (R x) (rhsR P w (fun y ↦ I y t) (fun y ↦ R y t) x) t) := rfl

/-- A global forward solution `(S, V, I) : V → ℝ → ℝ` to the reduced networked SVIRS ODE system
on `[0, ∞)`. -/
@[expose] def IsReducedSolution (P : Params) (w : V → V → ℝ)
    (S V_ I : V → ℝ → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ x : V,
    HasDerivAt (S x) (reducedRhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t ∧
    HasDerivAt (V_ x) (rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t ∧
    HasDerivAt (I x) (rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t

lemma isReducedSolution_def (P : Params) (w : V → V → ℝ) (S V_ I : V → ℝ → ℝ) :
    IsReducedSolution P w S V_ I =
      (∀ t ≥ 0, ∀ x : V,
        HasDerivAt (S x) (reducedRhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t ∧
        HasDerivAt (V_ x) (rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t ∧
        HasDerivAt (I x) (rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t) := rfl

/-! ### 3. Conservation of Total Population and Nonnegativity / Boundedness -/

/-- Auxiliary Grönwall zero-uniqueness lemma on `[0, T]`: if `E : ℝ → ℝ` satisfies `E 0 = 0`,
`0 ≤ E t` on `[0, T]`, and `HasDerivAt E (E' t) t` with `E' t ≤ C * E t` on `[0, T]`, then
`E t = 0` for all `t ∈ [0, T]`. -/
private lemma eq_zero_of_hasDerivAt_le_mul {E E' : ℝ → ℝ} {C T : ℝ} (hT : 0 ≤ T)
    (hE0 : E 0 = 0) (hEnn : ∀ t ∈ Icc 0 T, 0 ≤ E t)
    (hEd : ∀ t ∈ Icc 0 T, HasDerivAt E (E' t) t)
    (hle : ∀ t ∈ Icc 0 T, E' t ≤ C * E t) :
    ∀ t ∈ Icc 0 T, E t = 0 := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * E t
  have hF_cont : ContinuousOn F (Icc 0 T) := fun t ht ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
      (hEd t ht).continuousAt).continuousWithinAt
  have hF_deriv : ∀ t ∈ Icc 0 T, HasDerivAt F (Real.exp (-C * t) * (E' t - C * E t)) t := by
    intro t ht
    have hexp : HasDerivAt (fun s ↦ Real.exp (-C * s)) (Real.exp (-C * t) * (-C)) t := by
      simpa using ((hasDerivAt_id t).const_mul (-C)).exp
    have hmul := hexp.mul (hEd t ht)
    convert hmul using 1
    ring
  have hF_anti : AntitoneOn F (Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hF_cont
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (sub_nonpos.mpr (hle t (interior_subset ht))))
  intro t ht
  have hFt_le : F t ≤ F 0 := hF_anti ⟨le_rfl, hT⟩ ht ht.1
  have hF0 : F 0 = 0 := by simp [F, hE0]
  have hFt_nn : 0 ≤ F t := mul_nonneg (Real.exp_pos _).le (hEnn t ht)
  have hFt_eq : F t = 0 := le_antisymm (hF0 ▸ hFt_le) hFt_nn
  exact (mul_eq_zero.mp hFt_eq).resolve_left (Real.exp_pos _).ne'

/-- **Exact per-node total population conservation** (Section 1 of `arXiv:2503.17529v1`):
for any solution `(S, V, I, R)` of the full networked SVIRS system on a weighted
undirected graph (`WeightedGraph.IsGraphWeight w`) whose initial condition satisfies
`S x 0 + V x 0 + I x 0 + R x 0 = N` for all `x ∈ V`, the total population at
every node remains identically equal to `N` for all `t ≥ 0`. -/
theorem totalPop_eq_const {P : Params} {w : V → V → ℝ} (hw : IsGraphWeight w)
    {S V_ I R : V → ℝ → ℝ} (hsol : IsFullSolution P w S V_ I R)
    (hinit : ∀ x : V, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) :
    ∀ t ≥ 0, ∀ x : V, S x t + V_ x t + I x t + R x t = P.N := by
  let U : V → ℝ → ℝ := fun x t ↦ S x t + V_ x t + I x t + R x t - P.N
  let E : ℝ → ℝ := fun t ↦ ∑ x : V, (U x t) ^ 2
  have hU_deriv : ∀ t ≥ 0, ∀ x : V,
      HasDerivAt (U x) (P.ε * graphLaplacian w (fun y ↦ U y t) x - P.μ * U x t) t := by
    intro t ht x
    obtain ⟨hS, hV, hI, hR⟩ := hsol t ht x
    have hsum := (((hS.add hV).add hI).add hR).sub_const P.N
    have hrhs := rhs_sum_eq P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t)
      (fun y ↦ R y t) x
    rw [hrhs] at hsum
    exact hsum
  have hE_deriv : ∀ t ≥ 0,
      HasDerivAt E (2 * ∑ x : V, U x t *
        (P.ε * graphLaplacian w (fun y ↦ U y t) x - P.μ * U x t)) t := by
    intro t ht
    have hsum : HasDerivAt E (∑ x : V, 2 * U x t *
        (P.ε * graphLaplacian w (fun y ↦ U y t) x - P.μ * U x t)) t :=
      HasDerivAt.fun_sum fun x _ ↦ by
        have hsq : HasDerivAt (fun s ↦ (U x s) ^ 2)
            (2 * U x t * (P.ε * graphLaplacian w (fun y ↦ U y t) x - P.μ * U x t)) t := by
          have hc := ((hasDerivAt_pow 2 (U x t)).comp t (hU_deriv t ht x))
          simpa [Function.comp_def, mul_comm, mul_assoc, mul_left_comm] using hc
        exact hsq
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  have hE_nonpos : ∀ t ≥ 0,
      2 * ∑ x : V, U x t * (P.ε * graphLaplacian w (fun y ↦ U y t) x - P.μ * U x t) ≤ 0 := by
    intro t _
    have hsplit : ∑ x : V, U x t * (P.ε * graphLaplacian w (fun y ↦ U y t) x - P.μ * U x t) =
        P.ε * (∑ x : V, U x t * graphLaplacian w (fun y ↦ U y t) x) -
          P.μ * ∑ x : V, (U x t) ^ 2 := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit]
    have hlap : ∑ x : V, U x t * graphLaplacian w (fun y ↦ U y t) x ≤ 0 :=
      sum_mul_graphLaplacian_self_nonpos hw (fun y ↦ U y t)
    have hsq : 0 ≤ ∑ x : V, (U x t) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    nlinarith [P.ε_nonneg, P.μ_nonneg]
  intro t ht x
  have hE_zero : E t = 0 :=
    eq_zero_of_hasDerivAt_le_mul (C := 0) ht
      (Finset.sum_eq_zero fun y _ ↦ by simp [U, hinit y])
      (fun s _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (fun s hs ↦ hE_deriv s hs.1)
      (fun s hs ↦ by simpa using hE_nonpos s hs.1)
      t ⟨ht, le_rfl⟩
  have hx0 : (U x t) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hE_zero x (Finset.mem_univ x)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx0)

/-- The negative-part square `r ↦ (min r 0) ^ 2` has derivative `2 * min r 0` everywhere on `ℝ`. -/
private lemma hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    exact hpow.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have habs0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
        continuous_abs.continuousAt.tendsto
      rw [abs_zero] at h0; exact h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ habs0
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin_le : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin_le hmin_le (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

/-- Key discrete Laplacian dissipation inequality for the negative-part function `u ↦ min u 0`:
for any symmetric nonnegative graph weight `w` and any `u : V → ℝ`,
`∑ x, min (u x) 0 * (Δ u)(x) ≤ 0`. -/
private lemma sum_min_zero_mul_graphLaplacian_nonpos {w : V → V → ℝ} (hw : IsGraphWeight w)
    (u : V → ℝ) :
    ∑ x : V, min (u x) 0 * graphLaplacian w u x ≤ 0 := by
  have hgreen : ∑ x : V, min (u x) 0 * graphLaplacian w u x =
      -(1 / 2 : ℝ) * ∑ x : V, ∑ y : V, w x y * (min (u y) 0 - min (u x) 0) * (u y - u x) := by
    have h1 := sum_mul_graphLaplacian_eq_neg_edgeInner hw (fun x ↦ min (u x) 0) u
    rw [h1, edgeInner_def]
    have hterm : ∀ x y : V,
        graphGrad w (fun z ↦ min (u z) 0) x y * graphGrad w u x y =
          w x y * (min (u y) 0 - min (u x) 0) * (u y - u x) := by
      intro x y
      rw [graphGrad_apply, graphGrad_apply]
      have hsq : Real.sqrt (w x y) * Real.sqrt (w x y) = w x y :=
        Real.mul_self_sqrt (hw.nonneg x y)
      calc Real.sqrt (w x y) * (min (u x) 0 - min (u y) 0) * (Real.sqrt (w x y) * (u x - u y))
        _ = (Real.sqrt (w x y) * Real.sqrt (w x y)) *
              ((min (u y) 0 - min (u x) 0) * (u y - u x)) := by ring
        _ = w x y * (min (u y) 0 - min (u x) 0) * (u y - u x) := by rw [hsq]; ring
    simp_rw [hterm]
    ring
  rw [hgreen]
  have hsum_nn : 0 ≤ ∑ x : V, ∑ y : V, w x y * (min (u y) 0 - min (u x) 0) * (u y - u x) := by
    refine Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦ ?_
    have hmono : 0 ≤ (min (u y) 0 - min (u x) 0) * (u y - u x) := by
      rcases le_total (u x) (u y) with hxy | hyx
      · exact mul_nonneg (sub_nonneg.mpr (min_le_min_right 0 hxy)) (sub_nonneg.mpr hxy)
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (min_le_min_right 0 hyx)) (sub_nonpos.mpr hyx)
    have hprod : w x y * (min (u y) 0 - min (u x) 0) * (u y - u x) =
        w x y * ((min (u y) 0 - min (u x) 0) * (u y - u x)) := by ring
    rw [hprod]
    exact mul_nonneg (hw.nonneg x y) hmono
  linarith

/-- Pointwise reaction-term quadratic bound for the negative-part energy on `[0, T]`. -/
private lemma node_negPart_reaction_le (P : Params) {M s v i r : ℝ}
    (hs : |s| ≤ M) (hv : |v| ≤ M) (hi : |i| ≤ M) :
    min s 0 * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * s - P.β * s * i + P.ξ * v + P.η * r) +
    min v 0 * (P.μ * P.r * P.N + P.p * s - P.β * P.σ * v * i - (P.μ + P.ξ) * v) +
    min i 0 * (P.β * s * i + P.β * P.σ * v * i - (P.μ + P.γ) * i) +
    min r 0 * (P.γ * i - (P.μ + P.η) * r) ≤
    (P.μ + P.p + P.ξ + P.η + P.γ + P.β * M + P.β * P.σ * M) *
      ((min s 0) ^ 2 + (min v 0) ^ 2 + (min i 0) ^ 2 + (min r 0) ^ 2) := by
  have hcross : ∀ a b : ℝ, min a 0 * b ≤ ((min a 0) ^ 2 + (min b 0) ^ 2) / 2 := by
    intro a b
    have h1 : min a 0 * b ≤ min a 0 * min b 0 :=
      mul_le_mul_of_nonpos_left (min_le_left b 0) (min_le_right a 0)
    nlinarith [sq_nonneg (min a 0 - min b 0)]
  have hself : ∀ a : ℝ, min a 0 * a = (min a 0) ^ 2 := by
    intro a
    rcases le_total a 0 with ha | ha
    · rw [min_eq_left ha, sq]
    · rw [min_eq_right ha, zero_mul, zero_pow two_ne_zero]
  set sm := min s 0; set vm := min v 0; set im := min i 0; set rm := min r 0
  have hs1 : -M ≤ s := (abs_le.mp hs).1
  have hs2 : s ≤ M := (abs_le.mp hs).2
  have hv2 : v ≤ M := (abs_le.mp hv).2
  have hi1 : -M ≤ i := (abs_le.mp hi).1
  have hM0 : 0 ≤ M := (abs_nonneg s).trans hs
  have h1 : sm * (P.μ * (1 - P.r) * P.N) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (min_le_right s 0)
      (mul_nonneg (mul_nonneg P.μ_nonneg P.one_sub_r_pos.le) P.N_nonneg)
  have h2 : vm * (P.μ * P.r * P.N) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (min_le_right v 0)
      (mul_nonneg (mul_nonneg P.μ_nonneg P.r_pos.le) P.N_nonneg)
  have h3 : -(P.μ + P.p) * (sm * s) ≤ 0 := by
    rw [hself s]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [P.μ_nonneg, P.p_nonneg])
      (sq_nonneg _)
  have h4 : -(P.μ + P.ξ) * (vm * v) ≤ 0 := by
    rw [hself v]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [P.μ_nonneg, P.ξ_nonneg])
      (sq_nonneg _)
  have h5 : -(P.μ + P.γ) * (im * i) ≤ 0 := by
    rw [hself i]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [P.μ_nonneg, P.γ_nonneg])
      (sq_nonneg _)
  have h6 : -(P.μ + P.η) * (rm * r) ≤ 0 := by
    rw [hself r]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith [P.μ_nonneg, P.η_nonneg])
      (sq_nonneg _)
  have h7 : -(P.β * i) * (sm * s) ≤ (P.β * M) * sm ^ 2 := by
    have hsm : sm * s = sm ^ 2 := hself s
    rw [hsm]
    have hle : -(P.β * i) ≤ P.β * M := by nlinarith [P.β_nonneg]
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg sm)
  have h8 : -(P.β * P.σ * i) * (vm * v) ≤ (P.β * P.σ * M) * vm ^ 2 := by
    have hvm : vm * v = vm ^ 2 := hself v
    rw [hvm]
    have hle : -(P.β * P.σ * i) ≤ P.β * P.σ * M := by
      have hβσ : 0 ≤ P.β * P.σ := mul_nonneg P.β_nonneg P.σ_nonneg
      nlinarith
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg vm)
  have h9 : (P.β * s) * (im * i) ≤ (P.β * M) * im ^ 2 := by
    have him : im * i = im ^ 2 := hself i
    rw [him]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2 P.β_nonneg) (sq_nonneg im)
  have h10 : (P.β * P.σ * v) * (im * i) ≤ (P.β * P.σ * M) * im ^ 2 := by
    have him : im * i = im ^ 2 := hself i
    rw [him]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hv2 (mul_nonneg P.β_nonneg P.σ_nonneg)) (sq_nonneg im)
  have h11 : P.ξ * (sm * v) ≤ P.ξ * ((sm ^ 2 + vm ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (hcross s v) P.ξ_nonneg
  have h12 : P.η * (sm * r) ≤ P.η * ((sm ^ 2 + rm ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (hcross s r) P.η_nonneg
  have h13 : P.p * (vm * s) ≤ P.p * ((vm ^ 2 + sm ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (hcross v s) P.p_nonneg
  have h14 : P.γ * (rm * i) ≤ P.γ * ((rm ^ 2 + im ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (hcross r i) P.γ_nonneg
  have hlhs :
      sm * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * s - P.β * s * i + P.ξ * v + P.η * r) +
      vm * (P.μ * P.r * P.N + P.p * s - P.β * P.σ * v * i - (P.μ + P.ξ) * v) +
      im * (P.β * s * i + P.β * P.σ * v * i - (P.μ + P.γ) * i) +
      rm * (P.γ * i - (P.μ + P.η) * r) =
      sm * (P.μ * (1 - P.r) * P.N) + vm * (P.μ * P.r * P.N) +
      (-(P.μ + P.p) * (sm * s)) + (-(P.μ + P.ξ) * (vm * v)) +
      (-(P.μ + P.γ) * (im * i)) + (-(P.μ + P.η) * (rm * r)) +
      (-(P.β * i) * (sm * s)) + (-(P.β * P.σ * i) * (vm * v)) +
      (P.β * s) * (im * i) + (P.β * P.σ * v) * (im * i) +
      P.ξ * (sm * v) + P.η * (sm * r) + P.p * (vm * s) + P.γ * (rm * i) := by ring
  have hsum_le :
      sm * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * s - P.β * s * i + P.ξ * v + P.η * r) +
      vm * (P.μ * P.r * P.N + P.p * s - P.β * P.σ * v * i - (P.μ + P.ξ) * v) +
      im * (P.β * s * i + P.β * P.σ * v * i - (P.μ + P.γ) * i) +
      rm * (P.γ * i - (P.μ + P.η) * r) ≤
      (P.β * M) * sm ^ 2 + (P.β * P.σ * M) * vm ^ 2 +
      (P.β * M) * im ^ 2 + (P.β * P.σ * M) * im ^ 2 +
      P.ξ * ((sm ^ 2 + vm ^ 2) / 2) + P.η * ((sm ^ 2 + rm ^ 2) / 2) +
      P.p * ((vm ^ 2 + sm ^ 2) / 2) + P.γ * ((rm ^ 2 + im ^ 2) / 2) := by
    rw [hlhs]; linarith
  have hrem_nn : 0 ≤
      (P.μ + P.p / 2 + P.ξ / 2 + P.η / 2 + P.γ + P.β * P.σ * M) * sm ^ 2 +
      (P.μ + P.p / 2 + P.ξ / 2 + P.η + P.γ + P.β * M) * vm ^ 2 +
      (P.μ + P.p + P.ξ + P.η + P.γ / 2) * im ^ 2 +
      (P.μ + P.p + P.ξ + P.η / 2 + P.γ / 2 + P.β * M + P.β * P.σ * M) * rm ^ 2 := by
    have hμ := P.μ_nonneg; have hp := P.p_nonneg; have hξ := P.ξ_nonneg
    have hη := P.η_nonneg; have hγ := P.γ_nonneg; have hβ := P.β_nonneg; have hσ := P.σ_nonneg
    positivity
  linarith

/-- **Forward invariance of the nonnegative region** (Section 1 of `arXiv:2503.17529v1`,
proved directly without invoking external references): any solution `(S, V, I, R)` of the full
networked SVIRS system with nonnegative initial values at `t = 0` remains
nonnegative at every node for all `t ≥ 0`. -/
theorem nonneg_of_isFullSolution {P : Params} {w : V → V → ℝ} (hw : IsGraphWeight w)
    {S V_ I R : V → ℝ → ℝ} (hsol : IsFullSolution P w S V_ I R)
    (hS0 : ∀ x : V, 0 ≤ S x 0) (hV0 : ∀ x : V, 0 ≤ V_ x 0)
    (hI0 : ∀ x : V, 0 ≤ I x 0) (hR0 : ∀ x : V, 0 ≤ R x 0) :
    ∀ t ≥ 0, ∀ x : V, 0 ≤ S x t ∧ 0 ≤ V_ x t ∧ 0 ≤ I x t ∧ 0 ≤ R x t := by
  intro T hT
  have hS_cont : ∀ x : V, ContinuousOn (S x) (Icc 0 T) := fun x t ht ↦
    (hsol t ht.1 x).1.continuousAt.continuousWithinAt
  have hV_cont : ∀ x : V, ContinuousOn (V_ x) (Icc 0 T) := fun x t ht ↦
    (hsol t ht.1 x).2.1.continuousAt.continuousWithinAt
  have hI_cont : ∀ x : V, ContinuousOn (I x) (Icc 0 T) := fun x t ht ↦
    (hsol t ht.1 x).2.2.1.continuousAt.continuousWithinAt
  have hbd : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x : V,
      |S x t| ≤ M ∧ |V_ x t| ≤ M ∧ |I x t| ≤ M := by
    have hcomp := isCompact_Icc (a := (0 : ℝ)) (b := T)
    have hbd_fn : ∀ f : V → ℝ → ℝ, (∀ x, ContinuousOn (f x) (Icc 0 T)) →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, ∀ x : V, |f x t| ≤ M := by
      intro f hf
      have hx : ∀ x : V, ∃ Mx : ℝ, ∀ t ∈ Icc 0 T, |f x t| ≤ Mx := fun x ↦ by
        obtain ⟨Mx, hMx⟩ := (hcomp.image_of_continuousOn (hf x).abs).bddAbove
        exact ⟨Mx, fun t ht ↦ hMx ⟨t, ht, rfl⟩⟩
      choose Mf hMf using hx
      refine ⟨max 0 (Finset.univ.sum fun x ↦ max 0 (Mf x)), le_max_left _ _, fun t ht x ↦ ?_⟩
      calc |f x t| ≤ Mf x := hMf x t ht
        _ ≤ max 0 (Mf x) := le_max_right _ _
        _ ≤ Finset.univ.sum (fun y ↦ max 0 (Mf y)) :=
            Finset.single_le_sum (fun y _ ↦ le_max_left 0 (Mf y)) (Finset.mem_univ x)
        _ ≤ max 0 (Finset.univ.sum fun y ↦ max 0 (Mf y)) := le_max_right _ _
    obtain ⟨MS, hMS0, hMS⟩ := hbd_fn S hS_cont
    obtain ⟨MV, hMV0, hMV⟩ := hbd_fn V_ hV_cont
    obtain ⟨MI, hMI0, hMI⟩ := hbd_fn I hI_cont
    refine ⟨max MS (max MV MI), le_trans hMS0 (le_max_left _ _), fun t ht x ↦
      ⟨(hMS t ht x).trans (le_max_left _ _),
       (hMV t ht x).trans ((le_max_left _ _).trans (le_max_right _ _)),
       (hMI t ht x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  obtain ⟨M, _, hM⟩ := hbd
  let E : ℝ → ℝ := fun t ↦
    ∑ x : V, ((min (S x t) 0) ^ 2 + (min (V_ x t) 0) ^ 2 +
      (min (I x t) 0) ^ 2 + (min (R x t) 0) ^ 2)
  let E' : ℝ → ℝ := fun t ↦
    2 * ∑ x : V,
      (min (S x t) 0 * rhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t)
          (fun y ↦ R y t) x +
       min (V_ x t) 0 * rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x +
       min (I x t) 0 * rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x +
       min (R x t) 0 * rhsR P w (fun y ↦ I y t) (fun y ↦ R y t) x)
  have hE_deriv : ∀ t ∈ Icc 0 T, HasDerivAt E (E' t) t := by
    intro t ht
    have hsum : HasDerivAt E (∑ x : V,
        (2 * min (S x t) 0 * rhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t)
            (fun y ↦ R y t) x +
         2 * min (V_ x t) 0 * rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x +
         2 * min (I x t) 0 * rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x +
         2 * min (R x t) 0 * rhsR P w (fun y ↦ I y t) (fun y ↦ R y t) x)) t := by
      refine HasDerivAt.fun_sum fun x _ ↦ ?_
      obtain ⟨hS, hV, hI, hR⟩ := hsol t ht.1 x
      exact ((((hasDerivAt_sq_min_zero (S x t)).comp t hS).add
        ((hasDerivAt_sq_min_zero (V_ x t)).comp t hV)).add
        ((hasDerivAt_sq_min_zero (I x t)).comp t hI)).add
        ((hasDerivAt_sq_min_zero (R x t)).comp t hR)
    convert hsum using 1
    dsimp [E']
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  let C : ℝ := 2 * (P.μ + P.p + P.ξ + P.η + P.γ + P.β * M + P.β * P.σ * M)
  have hE_le : ∀ t ∈ Icc 0 T, E' t ≤ C * E t := by
    intro t ht
    have hlapS : P.ε * ∑ x : V, min (S x t) 0 * graphLaplacian w (fun y ↦ S y t) x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos P.ε_nonneg (sum_min_zero_mul_graphLaplacian_nonpos hw _)
    have hlapV : P.ε * ∑ x : V, min (V_ x t) 0 * graphLaplacian w (fun y ↦ V_ y t) x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos P.ε_nonneg (sum_min_zero_mul_graphLaplacian_nonpos hw _)
    have hlapI : P.ε * ∑ x : V, min (I x t) 0 * graphLaplacian w (fun y ↦ I y t) x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos P.ε_nonneg (sum_min_zero_mul_graphLaplacian_nonpos hw _)
    have hlapR : P.ε * ∑ x : V, min (R x t) 0 * graphLaplacian w (fun y ↦ R y t) x ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos P.ε_nonneg (sum_min_zero_mul_graphLaplacian_nonpos hw _)
    have hsum_node :
        ∑ x : V,
          (min (S x t) 0 * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S x t -
              P.β * S x t * I x t + P.ξ * V_ x t + P.η * R x t) +
           min (V_ x t) 0 * (P.μ * P.r * P.N + P.p * S x t -
              P.β * P.σ * V_ x t * I x t - (P.μ + P.ξ) * V_ x t) +
           min (I x t) 0 * (P.β * S x t * I x t + P.β * P.σ * V_ x t * I x t -
              (P.μ + P.γ) * I x t) +
           min (R x t) 0 * (P.γ * I x t - (P.μ + P.η) * R x t)) ≤
        ∑ x : V,
          (P.μ + P.p + P.ξ + P.η + P.γ + P.β * M + P.β * P.σ * M) *
            ((min (S x t) 0) ^ 2 + (min (V_ x t) 0) ^ 2 +
              (min (I x t) 0) ^ 2 + (min (R x t) 0) ^ 2) :=
      Finset.sum_le_sum fun x _ ↦
        node_negPart_reaction_le P (hM t ht x).1 (hM t ht x).2.1 (hM t ht x).2.2
    have hE'_split : E' t =
        2 * (P.ε * ∑ x : V, min (S x t) 0 * graphLaplacian w (fun y ↦ S y t) x +
             P.ε * ∑ x : V, min (V_ x t) 0 * graphLaplacian w (fun y ↦ V_ y t) x +
             P.ε * ∑ x : V, min (I x t) 0 * graphLaplacian w (fun y ↦ I y t) x +
             P.ε * ∑ x : V, min (R x t) 0 * graphLaplacian w (fun y ↦ R y t) x +
             ∑ x : V,
              (min (S x t) 0 * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S x t -
                  P.β * S x t * I x t + P.ξ * V_ x t + P.η * R x t) +
               min (V_ x t) 0 * (P.μ * P.r * P.N + P.p * S x t -
                  P.β * P.σ * V_ x t * I x t - (P.μ + P.ξ) * V_ x t) +
               min (I x t) 0 * (P.β * S x t * I x t + P.β * P.σ * V_ x t * I x t -
                  (P.μ + P.γ) * I x t) +
               min (R x t) 0 * (P.γ * I x t - (P.μ + P.η) * R x t))) := by
      dsimp [E']
      congr 1
      have hterm : ∀ x : V,
          min (S x t) 0 * rhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t)
              (fun y ↦ R y t) x +
            min (V_ x t) 0 * rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x +
            min (I x t) 0 * rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x +
            min (R x t) 0 * rhsR P w (fun y ↦ I y t) (fun y ↦ R y t) x =
          (P.ε * (min (S x t) 0 * graphLaplacian w (fun y ↦ S y t) x) +
           P.ε * (min (V_ x t) 0 * graphLaplacian w (fun y ↦ V_ y t) x) +
           P.ε * (min (I x t) 0 * graphLaplacian w (fun y ↦ I y t) x) +
           P.ε * (min (R x t) 0 * graphLaplacian w (fun y ↦ R y t) x)) +
          (min (S x t) 0 * (P.μ * (1 - P.r) * P.N - (P.μ + P.p) * S x t -
              P.β * S x t * I x t + P.ξ * V_ x t + P.η * R x t) +
           min (V_ x t) 0 * (P.μ * P.r * P.N + P.p * S x t -
              P.β * P.σ * V_ x t * I x t - (P.μ + P.ξ) * V_ x t) +
           min (I x t) 0 * (P.β * S x t * I x t + P.β * P.σ * V_ x t * I x t -
              (P.μ + P.γ) * I x t) +
           min (R x t) 0 * (P.γ * I x t - (P.μ + P.η) * R x t)) := by
        intro x; simp only [rhsS_def, rhsV_def, rhsI_def, rhsR_def]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [graphLaplacian_apply]
    rw [hE'_split]
    have hCE : C * E t =
        2 * ∑ x : V, (P.μ + P.p + P.ξ + P.η + P.γ + P.β * M + P.β * P.σ * M) *
          ((min (S x t) 0) ^ 2 + (min (V_ x t) 0) ^ 2 +
            (min (I x t) 0) ^ 2 + (min (R x t) 0) ^ 2) := by
      dsimp [C, E]
      rw [← Finset.mul_sum]; ring
    linarith
  have hE0 : E 0 = 0 := Finset.sum_eq_zero fun x _ ↦ by
    rw [min_eq_right (hS0 x), min_eq_right (hV0 x), min_eq_right (hI0 x), min_eq_right (hR0 x)]
    norm_num
  have hE_zero : E T = 0 :=
    eq_zero_of_hasDerivAt_le_mul hT hE0
      (fun s _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)
      hE_deriv hE_le T ⟨hT, le_rfl⟩
  intro x
  have hterm0 : (min (S x T) 0) ^ 2 + (min (V_ x T) 0) ^ 2 +
      (min (I x T) 0) ^ 2 + (min (R x T) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp hE_zero x (Finset.mem_univ x)
  have hsqS : 0 ≤ (min (S x T) 0) ^ 2 := sq_nonneg _
  have hsqV : 0 ≤ (min (V_ x T) 0) ^ 2 := sq_nonneg _
  have hsqI : 0 ≤ (min (I x T) 0) ^ 2 := sq_nonneg _
  have hsqR : 0 ≤ (min (R x T) 0) ^ 2 := sq_nonneg _
  have h1 : (min (S x T) 0) ^ 2 = 0 := by linarith
  have h2 : (min (V_ x T) 0) ^ 2 = 0 := by linarith
  have h3 : (min (I x T) 0) ^ 2 = 0 := by linarith
  have h4 : (min (R x T) 0) ^ 2 = 0 := by linarith
  exact ⟨min_eq_right_iff.mp (sq_eq_zero_iff.mp h1),
         min_eq_right_iff.mp (sq_eq_zero_iff.mp h2),
         min_eq_right_iff.mp (sq_eq_zero_iff.mp h3),
         min_eq_right_iff.mp (sq_eq_zero_iff.mp h4)⟩

/-- **Uniform boundedness** (Section 1 of `arXiv:2503.17529v1`): every compartment of a nonnegative
solution with initial total population `N` stays in `[0, N]` for all `t ≥ 0` and `x ∈ V`. -/
theorem le_totalPop_of_isFullSolution {P : Params} {w : V → V → ℝ} (hw : IsGraphWeight w)
    {S V_ I R : V → ℝ → ℝ} (hsol : IsFullSolution P w S V_ I R)
    (hS0 : ∀ x : V, 0 ≤ S x 0) (hV0 : ∀ x : V, 0 ≤ V_ x 0)
    (hI0 : ∀ x : V, 0 ≤ I x 0) (hR0 : ∀ x : V, 0 ≤ R x 0)
    (hinit : ∀ x : V, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) :
    ∀ t ≥ 0, ∀ x : V, S x t ≤ P.N ∧ V_ x t ≤ P.N ∧ I x t ≤ P.N ∧ R x t ≤ P.N := by
  intro t ht x
  obtain ⟨hS, hV, hI, hR⟩ := nonneg_of_isFullSolution hw hsol hS0 hV0 hI0 hR0 t ht x
  have htot := totalPop_eq_const hw hsol hinit t ht x
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### 4. Equivalence Between Full and Reduced Systems -/

/-- Any full SVIRS solution with conserved total population `S + V + I + R = N`
induces a solution `(S, V, I)` of the reduced system. -/
theorem isReducedSolution_of_isFullSolution {P : Params} {w : V → V → ℝ} (hw : IsGraphWeight w)
    {S V_ I R : V → ℝ → ℝ} (hsol : IsFullSolution P w S V_ I R)
    (hinit : ∀ x : V, S x 0 + V_ x 0 + I x 0 + R x 0 = P.N) :
    IsReducedSolution P w S V_ I := by
  intro t ht x
  obtain ⟨hS, hV, hI, _⟩ := hsol t ht x
  have hR_eq : R x t = P.N - S x t - V_ x t - I x t := by
    linarith [totalPop_eq_const hw hsol hinit t ht x]
  refine ⟨?_, hV, hI⟩
  convert hS using 1
  simp only [reducedRhsS_def, rhsS_def, hR_eq]

/-- Conversely, any solution `(S, V, I)` of the reduced system extends to
a full SVIRS solution by setting
`R(x, t) = N - S(x, t) - V(x, t) - I(x, t)`. -/
theorem isFullSolution_of_isReducedSolution {P : Params} {w : V → V → ℝ}
    {S V_ I : V → ℝ → ℝ} (hred : IsReducedSolution P w S V_ I) :
    IsFullSolution P w S V_ I (fun x t ↦ P.N - S x t - V_ x t - I x t) := by
  intro t ht x
  obtain ⟨hS, hV, hI⟩ := hred t ht x
  refine ⟨?_, hV, hI, ?_⟩
  · convert hS using 1
    simp only [rhsS_def, reducedRhsS_def]
  · have hR_deriv : HasDerivAt (fun s ↦ P.N - S x s - V_ x s - I x s)
        (-(reducedRhsS P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) -
          rhsV P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x -
          rhsI P w (fun y ↦ S y t) (fun y ↦ V_ y t) (fun y ↦ I y t) x) t := by
      have h1 := ((hasDerivAt_const t P.N).sub hS).sub hV |>.sub hI
      convert h1 using 1
      ring
    convert hR_deriv using 1
    simp only [rhsR_def, reducedRhsS_def, rhsV_def, rhsI_def, graphLaplacian_apply]
    have hlap :
        ∑ y : V, w x y * ((P.N - S y t - V_ y t - I y t) - (P.N - S x t - V_ x t - I x t)) =
        -(∑ y : V, w x y * (S y t - S x t)) - ∑ y : V, w x y * (V_ y t - V_ x t) -
          ∑ y : V, w x y * (I y t - I x t) := by
      simp only [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    linarith [congrArg (P.ε * ·) hlap]

/-- Any solution of the reduced system with nonnegative initial data
satisfying `S x 0 + V x 0 + I x 0 ≤ N` remains nonnegative with `S + V + I ≤ N` for all `t ≥ 0`. -/
theorem nonneg_and_sum_le_of_isReducedSolution {P : Params} {w : V → V → ℝ} (hw : IsGraphWeight w)
    {S V_ I : V → ℝ → ℝ} (hred : IsReducedSolution P w S V_ I)
    (hS0 : ∀ x : V, 0 ≤ S x 0) (hV0 : ∀ x : V, 0 ≤ V_ x 0) (hI0 : ∀ x : V, 0 ≤ I x 0)
    (hsum0 : ∀ x : V, S x 0 + V_ x 0 + I x 0 ≤ P.N) :
    ∀ t ≥ 0, ∀ x : V, 0 ≤ S x t ∧ 0 ≤ V_ x t ∧ 0 ≤ I x t ∧ S x t + V_ x t + I x t ≤ P.N := by
  have hfull := isFullSolution_of_isReducedSolution hred
  have hnn := nonneg_of_isFullSolution hw hfull hS0 hV0 hI0 (fun x ↦ by linarith [hsum0 x])
  intro t ht x
  obtain ⟨hS, hV, hI, hR⟩ := hnn t ht x
  exact ⟨hS, hV, hI, by linarith⟩

/-- Strict positivity preservation for a single scalar compartment `u` solving
`u'(x, t) ≥ ε Δ u(x, t) - C * u(x, t)` with `u ≥ 0` everywhere and `u(x, 0) > 0`:
`u(x, t) > 0` for all `t ≥ 0` and `x ∈ V`. -/
theorem pos_of_deriv_ge_laplacian_sub_mul {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ε C : ℝ} (hε : 0 ≤ ε) {u : V → ℝ → ℝ}
    (hderiv : ∀ t ≥ 0, ∀ x : V, ∃ d : ℝ, HasDerivAt (u x) d t ∧
      ε * graphLaplacian w (fun y ↦ u y t) x - C * u x t ≤ d)
    (hnn : ∀ t ≥ 0, ∀ x : V, 0 ≤ u x t)
    (hpos0 : ∀ x : V, 0 < u x 0) :
    ∀ t ≥ 0, ∀ x : V, 0 < u x t := by
  intro t ht x
  set deg : ℝ := ∑ y : V, w x y
  set K : ℝ := C + ε * deg
  have hderiv_ge : ∀ s ≥ 0, ∃ d : ℝ, HasDerivAt (u x) d s ∧ -K * u x s ≤ d := by
    intro s hs
    obtain ⟨d, hd, hle⟩ := hderiv s hs x
    refine ⟨d, hd, ?_⟩
    have hlap_ge : -deg * u x s ≤ graphLaplacian w (fun y ↦ u y s) x := by
      rw [graphLaplacian_apply]
      have hterm : ∑ y : V, w x y * (u y s - u x s) =
          (∑ y : V, w x y * u y s) - deg * u x s := by
        dsimp [deg]
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hterm]
      have hpos_sum : 0 ≤ ∑ y : V, w x y * u y s :=
        Finset.sum_nonneg fun y _ ↦ mul_nonneg (hw.nonneg x y) (hnn s hs y)
      linarith
    have := mul_le_mul_of_nonneg_left hlap_ge hε
    dsimp [K]
    linarith
  let g : ℝ → ℝ := fun s ↦ Real.exp (K * s) * u x s
  have hg_mono : MonotoneOn g (Icc 0 t) := by
    have hcont : ContinuousOn g (Icc 0 t) := fun s hs ↦ by
      obtain ⟨_, hd, _⟩ := hderiv_ge s hs.1
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt.mul
        hd.continuousAt).continuousWithinAt
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hcont (f' := fun s ↦
      Real.exp (K * s) * (deriv (u x) s + K * u x s)) ?_ ?_
    · intro s hs
      obtain ⟨d, hd, _⟩ := hderiv_ge s (interior_subset hs).1
      rw [hd.deriv]
      have hexp : HasDerivAt (fun r ↦ Real.exp (K * r)) (Real.exp (K * s) * K) s := by
        simpa using ((hasDerivAt_id s).const_mul K).exp
      have hmul := hexp.mul hd
      exact (by convert hmul using 1; ring : HasDerivAt g (Real.exp (K * s) * (d + K * u x s)) s)
        |>.hasDerivWithinAt
    · intro s hs
      obtain ⟨d, hd, hle⟩ := hderiv_ge s (interior_subset hs).1
      rw [hd.deriv]
      exact mul_nonneg (Real.exp_pos _).le (by linarith)
  have hge : g 0 ≤ g t := hg_mono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hg0 : 0 < g 0 := by simpa [g] using hpos0 x
  exact pos_of_mul_pos_right (hg0.trans_le hge) (Real.exp_pos _).le

/-- Strict positivity preservation for `(S, V, I)` under the reduced system
when all initial compartments are strictly positive (`S x 0 > 0`, `V x 0 > 0`, `I x 0 > 0`) and
`S x 0 + V x 0 + I x 0 ≤ N`. -/
theorem strictPos_of_isReducedSolution {P : Params} {w : V → V → ℝ} (hw : IsGraphWeight w)
    {S V_ I : V → ℝ → ℝ} (hred : IsReducedSolution P w S V_ I)
    (hS0 : ∀ x : V, 0 < S x 0) (hV0 : ∀ x : V, 0 < V_ x 0) (hI0 : ∀ x : V, 0 < I x 0)
    (hsum0 : ∀ x : V, S x 0 + V_ x 0 + I x 0 ≤ P.N) :
    ∀ t ≥ 0, ∀ x : V, 0 < S x t ∧ 0 < V_ x t ∧ 0 < I x t := by
  have hnn := nonneg_and_sum_le_of_isReducedSolution hw hred
    (fun x ↦ (hS0 x).le) (fun x ↦ (hV0 x).le) (fun x ↦ (hI0 x).le) hsum0
  have hSpos : ∀ t ≥ 0, ∀ x : V, 0 < S x t :=
    pos_of_deriv_ge_laplacian_sub_mul hw (C := P.μ + P.p + P.β * P.N) P.ε_nonneg
      (fun t ht x ↦ by
        obtain ⟨hS, _, _⟩ := hred t ht x
        obtain ⟨hSnn, hVnn, hInn, hleN⟩ := hnn t ht x
        refine ⟨_, hS, ?_⟩
        rw [reducedRhsS_def]
        have hI_le : I x t ≤ P.N := by linarith
        have h1 : 0 ≤ P.μ * (1 - P.r) * P.N :=
          mul_nonneg (mul_nonneg P.μ_nonneg P.one_sub_r_pos.le) P.N_nonneg
        have h2 : 0 ≤ P.ξ * V_ x t := mul_nonneg P.ξ_nonneg hVnn
        have h3 : 0 ≤ P.η * (P.N - S x t - V_ x t - I x t) :=
          mul_nonneg P.η_nonneg (by linarith)
        have h4 : P.β * S x t * I x t ≤ P.β * P.N * S x t := by
          have : P.β * S x t * I x t ≤ P.β * S x t * P.N :=
            mul_le_mul_of_nonneg_left hI_le (mul_nonneg P.β_nonneg hSnn)
          linarith
        linarith)
      (fun t ht x ↦ (hnn t ht x).1) hS0
  have hVpos : ∀ t ≥ 0, ∀ x : V, 0 < V_ x t :=
    pos_of_deriv_ge_laplacian_sub_mul hw (C := P.μ + P.ξ + P.β * P.σ * P.N) P.ε_nonneg
      (fun t ht x ↦ by
        obtain ⟨_, hV, _⟩ := hred t ht x
        obtain ⟨hSnn, hVnn, hInn, hleN⟩ := hnn t ht x
        refine ⟨_, hV, ?_⟩
        rw [rhsV_def]
        have hI_le : I x t ≤ P.N := by linarith
        have h1 : 0 ≤ P.μ * P.r * P.N :=
          mul_nonneg (mul_nonneg P.μ_nonneg P.r_pos.le) P.N_nonneg
        have h2 : 0 ≤ P.p * S x t := mul_nonneg P.p_nonneg hSnn
        have h3 : P.β * P.σ * V_ x t * I x t ≤ P.β * P.σ * P.N * V_ x t := by
          have : P.β * P.σ * V_ x t * I x t ≤ P.β * P.σ * V_ x t * P.N :=
            mul_le_mul_of_nonneg_left hI_le (mul_nonneg (mul_nonneg P.β_nonneg P.σ_nonneg) hVnn)
          linarith
        linarith)
      (fun t ht x ↦ (hnn t ht x).2.1) hV0
  have hIpos : ∀ t ≥ 0, ∀ x : V, 0 < I x t :=
    pos_of_deriv_ge_laplacian_sub_mul hw (C := P.μ + P.γ) P.ε_nonneg
      (fun t ht x ↦ by
        obtain ⟨_, _, hI⟩ := hred t ht x
        obtain ⟨hSnn, hVnn, hInn, _⟩ := hnn t ht x
        refine ⟨_, hI, ?_⟩
        rw [rhsI_def]
        have h1 : 0 ≤ P.β * S x t * I x t := mul_nonneg (mul_nonneg P.β_nonneg hSnn) hInn
        have h2 : 0 ≤ P.β * P.σ * V_ x t * I x t :=
          mul_nonneg (mul_nonneg (mul_nonneg P.β_nonneg P.σ_nonneg) hVnn) hInn
        linarith)
      (fun t ht x ↦ (hnn t ht x).2.2.1) hI0
  exact fun t ht x ↦ ⟨hSpos t ht x, hVpos t ht x, hIpos t ht x⟩

end Equations

end Papers.arxiv_2503_17529
