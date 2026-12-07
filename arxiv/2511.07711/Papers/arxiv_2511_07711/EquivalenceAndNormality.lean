module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Arenas-Uribe, Hasan A. Poonawala,
   Jesse B. Hoagg, "Geometric Conditions for Lossless Convexification in Linear Optimal Control
   with Discrete-Valued Inputs: Real-Time Implementation for Spacecraft Rendezvous",
   arXiv:2511.07711 (v3), https://arxiv.org/abs/2511.07711v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.NonlinearKineticDecoupling.CounterPropRiemann
public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2511_07711.Defs
public import Papers.arxiv_2511_07711.PolytopeAndExamples

public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Tactic.Linter.Style

/-!
# Mayer-Form Equivalence, Normality Preservation, and Lossless Convexification

Formalizes the optimal control problem formulations (Problems 1–3) and the main theoretical
results of `main.tex` (`arXiv:2511.07711v3`, Sections 2–4):

- **Optimal control problems (`prob:MICP`, `prob:MICP_Mayer`, `prob:CP_Mayer`)**: admissibility
  and global optimality predicates `IsLagrangeMicpAdmissible`, `IsLagrangeMicpOptimal`,
  `IsMayerMicpAdmissible`, `IsMayerMicpOptimal`, `IsMayerCpAdmissible`, and `IsMayerCpOptimal`
  built directly on `Dynamics.IsPiecewiseAdmissibleProcess`, together with full trajectory-level
  equivalence between Problem 1 and Problem 2.
- **Lemma 1 (`lemma:MICP2mayer`)**: pointwise Hamiltonian minimization equivalence between $H_1$
  over $\mathcal{U}$ and $H_2$ (with $p_c = 1$) over $\mathcal{U}_e$ (`min_mayerHamiltonian_iff`),
  as well as its convex-hull counterpart over $\mathrm{conv}(\mathcal{U})$ and
  $\tilde{\mathcal{U}}_e$ (`min_mayerHamiltonian_relaxed_iff`).
- **Lemma 2 (`lemma:vertices_normality`)**: under strong normality of $(\hat{A}, \hat{B})$ with
  respect to $\tilde{\mathcal{U}}_e$, every pointwise minimizer $\hat{u}^*(t)$ lies in
  $\mathrm{ex}(\tilde{\mathcal{U}}_e)$ off a finite switching set $S$, and modifying $\hat{u}^*$
  on $S \cup \{0, t_f\}$ produces a finitely-jumped piecewise-constant control
  (`MeasureTheory.IsPiecewiseConstantWithFiniteJumps`) valued in
  $\mathrm{ex}(\tilde{\mathcal{U}}_e)$ everywhere on $[0, t_f]$.
- **Lemma 3 (`lemma:Normality_augmented`)**: exact equivalence between Lagrange-form strong
  normality of $(A, B, \psi)$ with respect to $\mathrm{conv}(\mathcal{U})$ and normal-extremal
  Mayer strong normality of $(\hat{A}, \hat{B})$ with respect to $\tilde{\mathcal{U}}_e$
  (`lagrangeStronglyNormal_iff_mayerNormalExtremal`).
- **Theorem 1 (`thm:CP_for_MICP`)**: under strong normality and Assumption (A1), any normal
  Pontryagin extremal $(x^*, x_c^*, u^*, \mu^*)$ of Problem 3 (`prob:CP_Mayer`) agrees off a
  finite set with a finitely-jumped piecewise-constant discrete control $u_{\mathrm{feas}} :
  [0, t_f] \to \mathcal{U}$ that is feasible and globally optimal for Problem 1 (`prob:MICP`)
  and Problem 2 (`prob:MICP_Mayer`) with identical trajectory $x^*$ and identical optimal cost.

## Main declarations

- `IsLagrangeMicpAdmissible`, `lagrangeCost`, `IsLagrangeMicpOptimal`.
- `IsMayerMicpAdmissible`, `IsMayerMicpOptimal`, `IsMayerCpAdmissible`, `IsMayerCpOptimal`.
- `isLagrangeMicpOptimal_iff_isMayerMicpOptimal`.
- `min_mayerHamiltonian_iff`, `min_mayerHamiltonian_relaxed_iff`.
- `isMinOn_extremePoints_of_hasUniqueMinOn`, `lemma_vertices_normality`.
- `lagrangeStronglyNormal_iff_mayerNormalExtremal`.
- `cp_for_micp_pontryagin`, `cp_for_micp_pointwise_hamiltonian_min`.

## Source correspondence

`main.tex` (`arXiv:2511.07711v3`, Sections 2–4):
- Section 2: `IsLagrangeMicpAdmissible`, `lagrangeCost`,
  `IsLagrangeMicpOptimal`.
- Section 3: `IsMayerMicpAdmissible`,
  `IsMayerMicpOptimal`, `isLagrangeMicpOptimal_iff_isMayerMicpOptimal`,
  `min_mayerHamiltonian_iff`.
- Section 4: `IsMayerCpAdmissible`,
  `IsMayerCpOptimal`, `lemma_vertices_normality`,
  `lagrangeStronglyNormal_iff_mayerNormalExtremal`, `cp_for_micp_pontryagin`,
  `cp_for_micp_pointwise_hamiltonian_min`.

## Formalization notes

Four formalization refinements relative to literal statements in
`main.tex` (`arXiv:2511.07711v3`) are documented in
`Papers/arxiv_2511_07711/README.md` (`## Formalization Notes`) with formal counterexamples in
`Papers/arxiv_2511_07711/ErrataAndWitnesses.lean`:
- **Lower epigraph bound in $\mathcal{U}_e$ (`main.tex` line 206)**: $\mathcal{U}_e$ is stated
  with $[0, \bar{u}]$ instead of $[\underline{u}, \bar{u}]$, excluding $(u, \psi(u))$ when
  $\underline{u} < 0$; repaired via `augmentedInputSet`.
- **Lower bound $\underline{u}$ over $\mathrm{conv}(\mathcal{U})$ (`main.tex` lines 130, 398)**:
  $\underline{u} = \min_{u \in \mathcal{U}} \psi(u)$ need not bound $\psi$ below on
  $\mathrm{conv}(\mathcal{U})$ for general polyhedral convex $\psi$;
  `lagrangeStronglyNormal_iff_mayerNormalExtremal` and `cp_for_micp_pontryagin` assume
  $\underline{u} \le \psi(u)$ on $\mathrm{conv}(\mathcal{U})$ so $(u, \psi(u)) \in
  \tilde{\mathcal{U}}_e$.
- **Abnormal costate directions in Definition 1 (`main.tex:368`), Lemma 3 (`main.tex:380`), and
  Theorem 1 (`main.tex:420`)**: quantifying over all $(p_0, p_{c0}) \in
  \mathbb{R}^{n+1} \setminus \{0\}$ fails along abnormal directions $(0, 1)$ when $\psi = 0$ and
  $|\mathcal{U}| \ge 2$; `lagrangeStronglyNormal_iff_mayerNormalExtremal` and
  `cp_for_micp_pontryagin` use normal-extremal Mayer strong normality
  (`IsMayerNormalExtremalStronglyNormal`, $p_c \equiv 1, p_0 \neq 0$).
- **Pointwise-everywhere extreme-point membership in Lemma 2 (`main.tex:374`) and Theorem 1
  (`main.tex:420`)**: Definition 1 guarantees
  uniqueness only off a finite switching set $S$; `lemma_vertices_normality` and
  `cp_for_micp_pontryagin` establish membership off $S \cup \{0, t_f\}$ and construct an
  almost-everywhere equal finitely-jumped discrete control $u_{\mathrm{feas}}$ valued in
  $\mathcal{U}$ everywhere on $[0, t_f]$.
-/

public section

namespace Papers.arxiv_2511_07711

open Set Finset Filter
open scoped Matrix Topology

/-! ### 1. Optimal Control Formulations (Problems 1–3) and Lagrange–Mayer Equivalence -/

section OptimalControlProblems

/-- Admissibility for the Lagrange-form Mixed-Integer Problem (`prob:MICP`): `(x, u)` is a
piecewise-admissible process with piecewise-continuous control $u(t) \in \mathcal{U}$ for
$\dot{x} = A(t)x + B(t)u$ on $[0, t_f]$, $x(0) = x_0$, and $x(t_f) = x_f$. -/
@[expose, nolint defsWithUnderscore]
def IsLagrangeMicpAdmissible {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  Dynamics.IsPiecewiseAdmissibleProcess (ltvDrift A B) (fun _ _ v ↦ ψ v)
      (Uset : Set (EuclideanSpace ℝ (Fin m))) 0 tf x₀ x u ∧
    (∃ Fu : Finset ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (Fu : Set ℝ), ContinuousAt u t) ∧
    x tf = xf

/-- Definitional unfolding of `IsLagrangeMicpAdmissible`. -/
theorem isLagrangeMicpAdmissible_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin n))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    IsLagrangeMicpAdmissible A B Uset ψ tf x₀ xf x u =
      (Dynamics.IsPiecewiseAdmissibleProcess (ltvDrift A B) (fun _ _ v ↦ ψ v)
        (Uset : Set (EuclideanSpace ℝ (Fin m))) 0 tf x₀ x u ∧
      (∃ Fu : Finset ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (Fu : Set ℝ), ContinuousAt u t) ∧
      x tf = xf) := rfl

/-- Characterization of `IsLagrangeMicpAdmissible`. -/
@[simp, grind =]
lemma isLagrangeMicpAdmissible_iff {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {Uset : Finset (EuclideanSpace ℝ (Fin m))}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {u : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsLagrangeMicpAdmissible A B Uset ψ tf x₀ xf x u ↔
      Dynamics.IsPiecewiseAdmissibleProcess (ltvDrift A B) (fun _ _ v ↦ ψ v)
        (Uset : Set (EuclideanSpace ℝ (Fin m))) 0 tf x₀ x u ∧
      (∃ Fu : Finset ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (Fu : Set ℝ), ContinuousAt u t) ∧
      x tf = xf := Iff.rfl

/-- Integral objective $J(u) = \int_0^{t_f} \psi(u(t))\,dt$ of Problem 1 (`prob:MICP`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def lagrangeCost {m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ψ (u t)

/-- Definitional unfolding of `lagrangeCost`. -/
theorem lagrangeCost_def {m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    lagrangeCost ψ tf u = ∫ t in (0 : ℝ)..tf, ψ (u t) := rfl

/-- `lagrangeCost` equals `Dynamics.bolzaCost` with zero terminal cost. -/
lemma lagrangeCost_eq_bolzaCost {n m : ℕ} (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (u : ℝ → EuclideanSpace ℝ (Fin m)) :
    lagrangeCost ψ tf u = Dynamics.bolzaCost (fun _ _ v ↦ ψ v) (fun _ ↦ 0) 0 tf x u := by
  simp [lagrangeCost_def, Dynamics.bolzaCost_apply]

/-- Global optimality for the Lagrange-form Mixed-Integer Problem (`prob:MICP`). -/
@[nolint defsWithUnderscore]
def IsLagrangeMicpOptimal {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ) (x₀ xf : EuclideanSpace ℝ (Fin n))
    (xStar : ℝ → EuclideanSpace ℝ (Fin n)) (uStar : ℝ → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsLagrangeMicpAdmissible A B Uset ψ tf x₀ xf xStar uStar ∧
    ∀ x u, IsLagrangeMicpAdmissible A B Uset ψ tf x₀ xf x u →
      lagrangeCost ψ tf uStar ≤ lagrangeCost ψ tf u

/-- Admissibility for the Mayer-form Mixed-Integer Problem (`prob:MICP_Mayer`): `((x, x_c), (u, μ))`
is a piecewise-admissible process with piecewise-continuous control $(u(t), \mu(t)) \in
\mathcal{U}_e$ and integrable running cost $\psi(u(t))$ on $[0, t_f]$, $x(0) = x_0$,
$x_c(0) = 0$, and $x(t_f) = x_f$. -/
@[expose, nolint defsWithUnderscore]
def IsMayerMicpAdmissible {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (x₀ xf : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (xc : ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (μ : ℝ → ℝ) : Prop :=
  Dynamics.IsPiecewiseAdmissibleProcess (augmentedDrift A B) (fun _ _ _ ↦ 0)
      (augmentedInputSet Uset hU ψ) 0 tf (WithLp.toLp 2 (x₀, (0 : ℝ)))
      (fun t ↦ WithLp.toLp 2 (x t, xc t)) (fun t ↦ (u t, μ t)) ∧
    IntervalIntegrable (fun t ↦ ψ (u t)) MeasureTheory.volume 0 tf ∧
    (∃ Fu : Finset ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (Fu : Set ℝ), ContinuousAt u t) ∧
    x tf = xf

/-- Definitional unfolding of `IsMayerMicpAdmissible`. -/
theorem isMayerMicpAdmissible_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (x₀ xf : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (xc : ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (μ : ℝ → ℝ) :
    IsMayerMicpAdmissible A B Uset hU ψ tf x₀ xf x xc u μ =
      (Dynamics.IsPiecewiseAdmissibleProcess (augmentedDrift A B) (fun _ _ _ ↦ 0)
        (augmentedInputSet Uset hU ψ) 0 tf (WithLp.toLp 2 (x₀, (0 : ℝ)))
        (fun t ↦ WithLp.toLp 2 (x t, xc t)) (fun t ↦ (u t, μ t)) ∧
      IntervalIntegrable (fun t ↦ ψ (u t)) MeasureTheory.volume 0 tf ∧
      (∃ Fu : Finset ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (Fu : Set ℝ), ContinuousAt u t) ∧
      x tf = xf) := rfl

/-- Characterization of `IsMayerMicpAdmissible`. -/
@[simp, grind =]
lemma isMayerMicpAdmissible_iff {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {Uset : Finset (EuclideanSpace ℝ (Fin m))}
    {hU : Uset.Nonempty} {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {tf : ℝ}
    {x₀ xf : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} {xc : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {μ : ℝ → ℝ} :
    IsMayerMicpAdmissible A B Uset hU ψ tf x₀ xf x xc u μ ↔
      Dynamics.IsPiecewiseAdmissibleProcess (augmentedDrift A B) (fun _ _ _ ↦ 0)
        (augmentedInputSet Uset hU ψ) 0 tf (WithLp.toLp 2 (x₀, (0 : ℝ)))
        (fun t ↦ WithLp.toLp 2 (x t, xc t)) (fun t ↦ (u t, μ t)) ∧
      IntervalIntegrable (fun t ↦ ψ (u t)) MeasureTheory.volume 0 tf ∧
      (∃ Fu : Finset ℝ, ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (Fu : Set ℝ), ContinuousAt u t) ∧
      x tf = xf := Iff.rfl

/-- Global optimality for the Mayer-form Mixed-Integer Problem (`prob:MICP_Mayer`). -/
@[nolint defsWithUnderscore]
def IsMayerMicpOptimal {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (x₀ xf : EuclideanSpace ℝ (Fin n)) (xStar : ℝ → EuclideanSpace ℝ (Fin n))
    (xcStar : ℝ → ℝ) (uStar : ℝ → EuclideanSpace ℝ (Fin m)) (μStar : ℝ → ℝ) : Prop :=
  IsMayerMicpAdmissible A B Uset hU ψ tf x₀ xf xStar xcStar uStar μStar ∧
    ∀ x xc u μ, IsMayerMicpAdmissible A B Uset hU ψ tf x₀ xf x xc u μ → xcStar tf ≤ xc tf

/-- Admissibility for the Mayer-form Convex Problem (`prob:CP_Mayer`): `((x, x_c), (u, μ))` is a
piecewise-admissible process with $(u(t), \mu(t)) \in \tilde{\mathcal{U}}_e$ for the augmented
dynamics on $[0, t_f]$, $x(0) = x_0$, $x_c(0) = 0$, and $x(t_f) = x_f$. -/
@[expose, nolint defsWithUnderscore]
def IsMayerCpAdmissible {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (x₀ xf : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (xc : ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (μ : ℝ → ℝ) : Prop :=
  Dynamics.IsPiecewiseAdmissibleProcess (augmentedDrift A B) (fun _ _ _ ↦ 0)
      (relaxedAugmentedSet Uset hU ψ) 0 tf (WithLp.toLp 2 (x₀, (0 : ℝ)))
      (fun t ↦ WithLp.toLp 2 (x t, xc t)) (fun t ↦ (u t, μ t)) ∧ x tf = xf

/-- Definitional unfolding of `IsMayerCpAdmissible`. -/
theorem isMayerCpAdmissible_def {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (x₀ xf : EuclideanSpace ℝ (Fin n)) (x : ℝ → EuclideanSpace ℝ (Fin n)) (xc : ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin m)) (μ : ℝ → ℝ) :
    IsMayerCpAdmissible A B Uset hU ψ tf x₀ xf x xc u μ =
      (Dynamics.IsPiecewiseAdmissibleProcess (augmentedDrift A B) (fun _ _ _ ↦ 0)
        (relaxedAugmentedSet Uset hU ψ) 0 tf (WithLp.toLp 2 (x₀, (0 : ℝ)))
        (fun t ↦ WithLp.toLp 2 (x t, xc t)) (fun t ↦ (u t, μ t)) ∧ x tf = xf) := rfl

/-- Characterization of `IsMayerCpAdmissible`. -/
@[simp, grind =]
lemma isMayerCpAdmissible_iff {n m : ℕ} {A : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : ℝ → Matrix (Fin n) (Fin m) ℝ} {Uset : Finset (EuclideanSpace ℝ (Fin m))}
    {hU : Uset.Nonempty} {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {tf : ℝ}
    {x₀ xf : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} {xc : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {μ : ℝ → ℝ} :
    IsMayerCpAdmissible A B Uset hU ψ tf x₀ xf x xc u μ ↔
      Dynamics.IsPiecewiseAdmissibleProcess (augmentedDrift A B) (fun _ _ _ ↦ 0)
        (relaxedAugmentedSet Uset hU ψ) 0 tf (WithLp.toLp 2 (x₀, (0 : ℝ)))
        (fun t ↦ WithLp.toLp 2 (x t, xc t)) (fun t ↦ (u t, μ t)) ∧ x tf = xf := Iff.rfl

/-- Global optimality for the Mayer-form Convex Problem (`prob:CP_Mayer`). -/
@[nolint defsWithUnderscore]
def IsMayerCpOptimal {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (tf : ℝ)
    (x₀ xf : EuclideanSpace ℝ (Fin n)) (xStar : ℝ → EuclideanSpace ℝ (Fin n))
    (xcStar : ℝ → ℝ) (uStar : ℝ → EuclideanSpace ℝ (Fin m)) (μStar : ℝ → ℝ) : Prop :=
  IsMayerCpAdmissible A B Uset hU ψ tf x₀ xf xStar xcStar uStar μStar ∧
    ∀ x xc u μ, IsMayerCpAdmissible A B Uset hU ψ tf x₀ xf x xc u μ → xcStar tf ≤ xc tf

/-- Every Problem 2 (`prob:MICP_Mayer`) admissible process is Problem 3 (`prob:CP_Mayer`)
admissible, since $\mathcal{U}_e \subseteq \tilde{\mathcal{U}}_e$. -/
lemma isMayerCpAdmissible_of_isMayerMicpAdmissible {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {Uset : Finset (EuclideanSpace ℝ (Fin m))} {hU : Uset.Nonempty}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {tf : ℝ} {x₀ xf : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {xc : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {μ : ℝ → ℝ}
    (hadm : IsMayerMicpAdmissible A B Uset hU ψ tf x₀ xf x xc u μ) :
    IsMayerCpAdmissible A B Uset hU ψ tf x₀ xf x xc u μ := by
  rw [isMayerMicpAdmissible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff] at hadm
  rw [isMayerCpAdmissible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff]
  rcases hadm with ⟨⟨hinit, hcont, hmem, hf_int, hL_int, F, hderiv⟩, _, _, hterm⟩
  refine ⟨⟨hinit, hcont, fun t ht ↦ ?_, hf_int, hL_int, F, hderiv⟩, hterm⟩
  exact augmentedInputSet_subset_relaxedAugmentedSet Uset hU ψ (hmem t ht)

/-- Any Problem 1 (`prob:MICP`) admissible trajectory lifts via $\mu(t) = \psi(u(t))$ and
$x_c(t) = \int_0^t \psi(u(s))\,ds$ to a Problem 2 (`prob:MICP_Mayer`) admissible trajectory with
terminal cost $x_c(t_f) = \int_0^{t_f} \psi(u(t))\,dt$. -/
theorem isMayerMicpAdmissible_of_isLagrangeMicpAdmissible {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {Uset : Finset (EuclideanSpace ℝ (Fin m))} (hU : Uset.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ_cont : Continuous ψ) {tf : ℝ} (htf : 0 ≤ tf)
    {x₀ xf : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {u : ℝ → EuclideanSpace ℝ (Fin m)}
    (hadm : IsLagrangeMicpAdmissible A B Uset ψ tf x₀ xf x u) :
    let μ : ℝ → ℝ := fun t ↦ ψ (u t)
    let xc : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ψ (u s)
    IsMayerMicpAdmissible A B Uset hU ψ tf x₀ xf x xc u μ ∧ xc tf = lagrangeCost ψ tf u := by
  intro μ xc
  rw [isLagrangeMicpAdmissible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff] at hadm
  rcases hadm with ⟨⟨hx0, hx_cont, hu_mem, hf_int, hψ_int, Fx, hdx⟩, ⟨Fu, hu_cont⟩, hxf⟩
  have hxc_cont_all : ContinuousOn xc (Set.uIcc (0 : ℝ) tf) :=
    intervalIntegral.continuousOn_primitive_interval' hψ_int Set.left_mem_uIcc
  rw [Set.uIcc_of_le htf] at hxc_cont_all
  let toLpCLM : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
    (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).symm.toLinearMap.toContinuousLinearMap
  have hcont_aug : ContinuousOn (fun t ↦ WithLp.toLp 2 (x t, xc t)) (Set.Icc (0 : ℝ) tf) :=
    toLpCLM.continuous.comp_continuousOn (hx_cont.prodMk hxc_cont_all)
  have hinit_aug : WithLp.toLp 2 (x 0, xc 0) = WithLp.toLp 2 (x₀, (0 : ℝ)) := by
    simp [xc, hx0]
  have hmem_aug : ∀ t ∈ Set.Icc (0 : ℝ) tf, (u t, μ t) ∈ augmentedInputSet Uset hU ψ := fun t ht ↦
    graph_mem_augmentedInputSet hU ψ (Finset.mem_coe.mp (hu_mem t ht))
  have hf_int_aug : IntervalIntegrable
      (fun t ↦ augmentedDrift A B t (WithLp.toLp 2 (x t, xc t)) (u t, μ t))
      MeasureTheory.volume 0 tf := by
    have hprod_int : IntervalIntegrable (fun t ↦ (ltvDrift A B t (x t) (u t), ψ (u t)))
        MeasureTheory.volume 0 tf :=
      ⟨hf_int.1.prodMk hψ_int.1, hf_int.2.prodMk hψ_int.2⟩
    exact ⟨toLpCLM.integrable_comp hprod_int.1, toLpCLM.integrable_comp hprod_int.2⟩
  have hopen_Fu : IsOpen (Set.Ioo (0 : ℝ) tf \ (Fu : Set ℝ)) :=
    isOpen_Ioo.sdiff Fu.finite_toSet.isClosed
  have hψu_contAll : ∀ r ∈ Set.Ioo (0 : ℝ) tf \ (Fu : Set ℝ), ContinuousAt (fun s ↦ ψ (u s)) r :=
    fun r hr ↦ hψ_cont.continuousAt.comp (hu_cont r hr)
  let inlLp : EuclideanSpace ℝ (Fin n) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
    toLpCLM.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
  let inrLp : ℝ →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
    toLpCLM.comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) ℝ)
  have hfn_eq : (⇑inlLp ∘ x + ⇑inrLp ∘ xc) = fun s ↦ WithLp.toLp 2 (x s, xc s) := by
    funext s
    change toLpCLM (x s, (0 : ℝ)) + toLpCLM ((0 : EuclideanSpace ℝ (Fin n)), xc s) =
      WithLp.toLp 2 (x s, xc s)
    rw [← map_add]
    simp [toLpCLM]
  have hdx_aug : ∀ t ∈ Set.Ioo (0 : ℝ) tf \ ((Fx ∪ Fu : Finset ℝ) : Set ℝ),
      HasDerivAt (fun s ↦ WithLp.toLp 2 (x s, xc s))
        (augmentedDrift A B t (WithLp.toLp 2 (x t, xc t)) (u t, μ t)) t := by
    intro t ht
    have ht_Fx : t ∉ (Fx : Set ℝ) :=
      fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left Fu h))
    have ht_Fu : t ∉ (Fu : Set ℝ) :=
      fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right Fx h))
    have hdx_t := hdx t ⟨ht.1, ht_Fx⟩
    have hψu_cont : ContinuousAt (fun s ↦ ψ (u s)) t := hψu_contAll t ⟨ht.1, ht_Fu⟩
    have ht_cc : t ∈ Set.Icc (0 : ℝ) tf := Set.Ioo_subset_Icc_self ht.1
    have hψ_int_t : IntervalIntegrable (fun s ↦ ψ (u s)) MeasureTheory.volume 0 t :=
      hψ_int.mono_set (Set.uIcc_subset_uIcc_left (Set.Icc_subset_uIcc ht_cc))
    have hdxc_t : HasDerivAt xc (μ t) t :=
      intervalIntegral.integral_hasDerivAt_right hψ_int_t
        (ContinuousAt.stronglyMeasurableAtFilter hopen_Fu hψu_contAll t ⟨ht.1, ht_Fu⟩) hψu_cont
    have hsum := (inlLp.hasFDerivAt.comp_hasDerivAt t hdx_t).add
      (inrLp.hasFDerivAt.comp_hasDerivAt t hdxc_t)
    have hval_eq : inlLp (ltvDrift A B t (x t) (u t)) + inrLp (μ t) =
        augmentedDrift A B t (WithLp.toLp 2 (x t, xc t)) (u t, μ t) := by
      change toLpCLM (ltvDrift A B t (x t) (u t), (0 : ℝ)) +
        toLpCLM ((0 : EuclideanSpace ℝ (Fin n)), μ t) =
        augmentedDrift A B t (WithLp.toLp 2 (x t, xc t)) (u t, μ t)
      rw [← map_add]
      simp [toLpCLM, augmentedDrift_def]
    simpa only [hfn_eq, hval_eq] using hsum
  refine ⟨⟨?_, hψ_int, ⟨Fu, hu_cont⟩, hxf⟩, rfl⟩
  rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
  exact ⟨hinit_aug, hcont_aug, hmem_aug, hf_int_aug, intervalIntegrable_const, Fx ∪ Fu, hdx_aug⟩

/-- Every Problem 2 (`prob:MICP_Mayer`) admissible process projects to a Problem 1 (`prob:MICP`)
admissible process with $\int_0^{t_f} \psi(u(t))\,dt \le x_c(t_f)$. -/
theorem isLagrangeMicpAdmissible_of_isMayerMicpAdmissible {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {Uset : Finset (EuclideanSpace ℝ (Fin m))} {hU : Uset.Nonempty}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {tf : ℝ} (htf : 0 ≤ tf)
    {x₀ xf : EuclideanSpace ℝ (Fin n)} {x : ℝ → EuclideanSpace ℝ (Fin n)} {xc : ℝ → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin m)} {μ : ℝ → ℝ}
    (hadm : IsMayerMicpAdmissible A B Uset hU ψ tf x₀ xf x xc u μ) :
    IsLagrangeMicpAdmissible A B Uset ψ tf x₀ xf x u ∧ lagrangeCost ψ tf u ≤ xc tf := by
  rw [isMayerMicpAdmissible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff] at hadm
  rcases hadm with ⟨⟨hinit, hcont, hmem, hf_int, _, F, hdx⟩, hψ_int, ⟨Fu, hu_cont⟩, hxf⟩
  let fstCLM : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (LinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).toLinearMap |>.toContinuousLinearMap
  let sndCLM : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).toLinearMap |>.toContinuousLinearMap
  have hx0 : x 0 = x₀ := congrArg (fun p ↦ p.ofLp.1) hinit
  have hxc0 : xc 0 = 0 := congrArg (fun p ↦ p.ofLp.2) hinit
  have hx_cont : ContinuousOn x (Set.Icc (0 : ℝ) tf) := fstCLM.continuous.comp_continuousOn hcont
  have hxc_cont : ContinuousOn xc (Set.Icc (0 : ℝ) tf) := sndCLM.continuous.comp_continuousOn hcont
  have hu_mem : ∀ t ∈ Set.Icc (0 : ℝ) tf, u t ∈ (Uset : Set (EuclideanSpace ℝ (Fin m))) :=
    fun t ht ↦ Finset.mem_coe.mpr (mem_augmentedInputSet_iff.mp (hmem t ht)).1
  have hf_x_int : IntervalIntegrable (fun t ↦ ltvDrift A B t (x t) (u t))
      MeasureTheory.volume 0 tf :=
    ⟨fstCLM.integrable_comp hf_int.1, fstCLM.integrable_comp hf_int.2⟩
  have hμ_int : IntervalIntegrable μ MeasureTheory.volume 0 tf :=
    ⟨sndCLM.integrable_comp hf_int.1, sndCLM.integrable_comp hf_int.2⟩
  have hdx_x : ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (F : Set ℝ),
      HasDerivAt x (ltvDrift A B t (x t) (u t)) t := fun t ht ↦ by
    have hcomp := (fstCLM.hasFDerivAt (x := WithLp.toLp 2 (x t, xc t))).comp_hasDerivAt t (hdx t ht)
    exact hcomp
  have hdxc : ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (F : Set ℝ), HasDerivAt xc (μ t) t := fun t ht ↦ by
    have hcomp := (sndCLM.hasFDerivAt (x := WithLp.toLp 2 (x t, xc t))).comp_hasDerivAt t (hdx t ht)
    exact hcomp
  have hxc_eq : xc tf = ∫ t in (0 : ℝ)..tf, μ t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
      (by rwa [Set.uIcc_of_le htf])
      (by simpa [min_eq_left htf, max_eq_right htf] using hdxc)
      hμ_int
    linarith [hftc, hxc0]
  have hcost_le : lagrangeCost ψ tf u ≤ xc tf := by
    rw [lagrangeCost_def, hxc_eq]
    refine intervalIntegral.integral_mono_on htf hψ_int hμ_int fun t ht ↦ ?_
    exact (mem_augmentedInputSet_iff.mp (hmem t ht)).2.2.2
  refine ⟨⟨?_, ⟨Fu, hu_cont⟩, hxf⟩, hcost_le⟩
  rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
  exact ⟨hx0, hx_cont, hu_mem, hf_x_int, hψ_int, F, hdx_x⟩

/-- **Trajectory-level equivalence of Problems 1 and 2 (`prob:MICP` $\iff$ `prob:MICP_Mayer`)**:
a process `(xStar, uStar)` solves the Lagrange-form Mixed-Integer Problem if and only if
`(xStar, fun t ↦ ∫ s in 0..t, ψ (uStar s), uStar, fun t ↦ ψ (uStar t))` solves the Mayer-form
Mixed-Integer Problem, and the two problems share the same optimal value. -/
theorem isLagrangeMicpOptimal_iff_isMayerMicpOptimal {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {Uset : Finset (EuclideanSpace ℝ (Fin m))} (hU : Uset.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ_cont : Continuous ψ) {tf : ℝ} (htf : 0 ≤ tf)
    {x₀ xf : EuclideanSpace ℝ (Fin n)} {xStar : ℝ → EuclideanSpace ℝ (Fin n)}
    {uStar : ℝ → EuclideanSpace ℝ (Fin m)} :
    IsLagrangeMicpOptimal A B Uset ψ tf x₀ xf xStar uStar ↔
      IsMayerMicpOptimal A B Uset hU ψ tf x₀ xf xStar
        (fun t ↦ ∫ s in (0 : ℝ)..t, ψ (uStar s)) uStar (fun t ↦ ψ (uStar t)) := by
  constructor
  · rintro ⟨hadm, hopt⟩
    obtain ⟨hadm_mayer, hcost_eq⟩ :=
      isMayerMicpAdmissible_of_isLagrangeMicpAdmissible hU hψ_cont htf hadm
    refine ⟨hadm_mayer, fun x xc u μ hcomp ↦ ?_⟩
    obtain ⟨hcomp_lag, hle⟩ := isLagrangeMicpAdmissible_of_isMayerMicpAdmissible htf hcomp
    linarith [hopt x u hcomp_lag, hcost_eq]
  · rintro ⟨hadm_mayer, hopt_mayer⟩
    obtain ⟨hadm_lag, _⟩ := isLagrangeMicpAdmissible_of_isMayerMicpAdmissible htf hadm_mayer
    have hcost_star : (∫ s in (0 : ℝ)..tf, ψ (uStar s)) = lagrangeCost ψ tf uStar := rfl
    refine ⟨hadm_lag, fun x u hcomp ↦ ?_⟩
    obtain ⟨hcomp_mayer, hcost_comp⟩ :=
      isMayerMicpAdmissible_of_isLagrangeMicpAdmissible hU hψ_cont htf hcomp
    linarith [hopt_mayer x (fun t ↦ ∫ s in (0 : ℝ)..t, ψ (u s)) u (fun t ↦ ψ (u t)) hcomp_mayer,
      hcost_comp, hcost_star]

end OptimalControlProblems

/-! ### 2. Pointwise Hamiltonian Equivalence (Lemma 1) -/

section HamiltonianEquivalence

/-- **Lemma 1 (`lemma:MICP2mayer`)**: for any fixed $(t, x, x_c, p)$ and normal cost multiplier
$p_c = 1$, $u^*$ minimizes the Lagrange Hamiltonian $H_1(t, x, \cdot, p)$ over $\mathcal{U}$ if
and only if $(u^*, \psi(u^*))$ minimizes the Mayer Hamiltonian $H_2(t, (x, x_c), \cdot, (p, 1))$
over $\mathcal{U}_e$. -/
theorem min_mayerHamiltonian_iff {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) (ψ : EuclideanSpace ℝ (Fin m) → ℝ) (t : ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) (xc : ℝ) (uStar : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun u ↦ lagrangeHamiltonian A B ψ t x p u)
        (Uset : Set (EuclideanSpace ℝ (Fin m))) uStar ↔
      IsMinOn (fun uhat ↦
          mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ))) uhat)
        (augmentedInputSet Uset hU ψ) (uStar, ψ uStar) := by
  constructor
  · rintro hmin ⟨u, μ⟩ huhat
    rw [mem_augmentedInputSet_iff] at huhat
    have hu_min : lagrangeHamiltonian A B ψ t x p uStar ≤
        lagrangeHamiltonian A B ψ t x p u := hmin (Finset.mem_coe.mpr huhat.1)
    simp only [lagrangeHamiltonian_apply] at hu_min
    rw [add_comm (ψ uStar), add_comm (ψ u)] at hu_min
    change mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ)))
        (uStar, ψ uStar) ≤
      mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ))) (u, μ)
    simp only [mayerHamiltonian_apply, one_mul]
    linarith [huhat.2.2.2]
  · intro hmin u hu
    have hmem_e : (u, ψ u) ∈ augmentedInputSet Uset hU ψ :=
      graph_mem_augmentedInputSet hU ψ (Finset.mem_coe.mp hu)
    have hle : mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ)))
        (uStar, ψ uStar) ≤
        mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ))) (u, ψ u) :=
      hmin hmem_e
    simp only [mayerHamiltonian_apply, one_mul] at hle
    change lagrangeHamiltonian A B ψ t x p uStar ≤ lagrangeHamiltonian A B ψ t x p u
    simp only [lagrangeHamiltonian_apply]
    rw [add_comm (ψ uStar), add_comm (ψ u)]
    linarith

/-- Every minimizer $(u^*, \mu^*)$ of $H_2$ (with $p_c = 1$) over $\mathcal{U}_e$ satisfies
$\mu^* = \psi(u^*)$ and minimizes $H_1$ over $\mathcal{U}$. -/
theorem eq_cost_and_isMinOn_of_isMinOn_mayerHamiltonian {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {Uset : Finset (EuclideanSpace ℝ (Fin m))} {hU : Uset.Nonempty}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} {t : ℝ} {x p : EuclideanSpace ℝ (Fin n)} {xc : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} {μStar : ℝ}
    (hmem : (uStar, μStar) ∈ augmentedInputSet Uset hU ψ)
    (hmin : IsMinOn (fun uhat ↦
        mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ))) uhat)
      (augmentedInputSet Uset hU ψ) (uStar, μStar)) :
    μStar = ψ uStar ∧
      IsMinOn (fun u ↦ lagrangeHamiltonian A B ψ t x p u)
        (Uset : Set (EuclideanSpace ℝ (Fin m))) uStar := by
  rw [mem_augmentedInputSet_iff] at hmem
  have hgraph : (uStar, ψ uStar) ∈ augmentedInputSet Uset hU ψ :=
    graph_mem_augmentedInputSet hU ψ hmem.1
  have hle : mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ)))
      (uStar, μStar) ≤
      mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ)))
        (uStar, ψ uStar) :=
    hmin hgraph
  simp only [mayerHamiltonian_apply, one_mul] at hle
  have hμ_eq : μStar = ψ uStar := le_antisymm (by linarith) hmem.2.2.2
  rw [hμ_eq] at hmin
  exact ⟨hμ_eq, (min_mayerHamiltonian_iff A B Uset hU ψ t x p xc uStar).mpr hmin⟩

/-- Whenever $\psi$ is nonneg on $\mathbb{R}^m$ with $\psi(0) = 0$ and $0 \in \mathcal{U}$ (as for
$\psi(u) = \|u\|_1$ in Examples 1 and 2), $\underline{u} = \min_{u \in \mathcal{U}} \psi(u) = 0
\le \psi(v)$ holds for every $v \in \mathrm{conv}(\mathcal{U})$. -/
lemma minCost_le_on_convexHull_of_zero {U : Type*} [AddCommGroup U]
    {Uset : Finset U} (hU : Uset.Nonempty) (h0 : (0 : U) ∈ Uset) {ψ : U → ℝ}
    (hψ0 : ψ 0 = 0) (hψ_nonneg : ∀ v, 0 ≤ ψ v) (v : U) :
    minCost Uset hU ψ ≤ ψ v := by
  have hmin0 : minCost Uset hU ψ ≤ 0 := hψ0 ▸ minCost_le hU h0
  exact hmin0.trans (hψ_nonneg v)

/-- Convex-hull counterpart of Lemma 1: for any convex cost $\psi$ satisfying $\underline{u} \le
\psi(u)$ on $\mathrm{conv}(\mathcal{U})$, $u^*$ minimizes $H_1$ over $\mathrm{conv}(\mathcal{U})$ if
and only if $(u^*, \psi(u^*))$ minimizes $H_2$ (with $p_c = 1$) over $\tilde{\mathcal{U}}_e$. -/
theorem min_mayerHamiltonian_relaxed_iff {n m : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : ℝ → Matrix (Fin n) (Fin m) ℝ) (Uset : Finset (EuclideanSpace ℝ (Fin m)))
    (hU : Uset.Nonempty) {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hlower : ∀ u ∈ convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m))),
      minCost Uset hU ψ ≤ ψ u)
    (t : ℝ) (x p : EuclideanSpace ℝ (Fin n)) (xc : ℝ) (uStar : EuclideanSpace ℝ (Fin m)) :
    IsMinOn (fun u ↦ lagrangeHamiltonian A B ψ t x p u)
        (convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m)))) uStar ↔
      IsMinOn (fun uhat ↦
          mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ))) uhat)
        (relaxedAugmentedSet Uset hU ψ) (uStar, ψ uStar) := by
  constructor
  · rintro hmin ⟨u, μ⟩ huhat
    rw [mem_relaxedAugmentedSet_iff] at huhat
    have hu_min : lagrangeHamiltonian A B ψ t x p uStar ≤
        lagrangeHamiltonian A B ψ t x p u := hmin huhat.1
    simp only [lagrangeHamiltonian_apply] at hu_min
    rw [add_comm (ψ uStar), add_comm (ψ u)] at hu_min
    change mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ)))
        (uStar, ψ uStar) ≤
      mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ))) (u, μ)
    simp only [mayerHamiltonian_apply, one_mul]
    linarith [huhat.2.2.2]
  · intro hmin u hu
    have hmem_e : (u, ψ u) ∈ relaxedAugmentedSet Uset hU ψ := by
      rw [mem_relaxedAugmentedSet_iff]
      exact ⟨hu, hlower u hu, convexHull_le_maxCost hU hψ hu, le_rfl⟩
    have hle : mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ)))
        (uStar, ψ uStar) ≤
        mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ))) (u, ψ u) :=
      hmin hmem_e
    simp only [mayerHamiltonian_apply, one_mul] at hle
    change lagrangeHamiltonian A B ψ t x p uStar ≤ lagrangeHamiltonian A B ψ t x p u
    simp only [lagrangeHamiltonian_apply]
    rw [add_comm (ψ uStar), add_comm (ψ u)]
    linarith

/-- Every minimizer $(u^*, \mu^*)$ of $H_2$ (with $p_c = 1$) over $\tilde{\mathcal{U}}_e$
satisfies $\mu^* = \psi(u^*)$ and minimizes $H_1$ over $\mathrm{conv}(\mathcal{U})$. -/
theorem eq_cost_and_isMinOn_of_isMinOn_relaxed {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {Uset : Finset (EuclideanSpace ℝ (Fin m))} {hU : Uset.Nonempty}
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hlower : ∀ u ∈ convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m))),
      minCost Uset hU ψ ≤ ψ u)
    {t : ℝ} {x p : EuclideanSpace ℝ (Fin n)} {xc : ℝ}
    {uStar : EuclideanSpace ℝ (Fin m)} {μStar : ℝ}
    (hmem : (uStar, μStar) ∈ relaxedAugmentedSet Uset hU ψ)
    (hmin : IsMinOn (fun uhat ↦
        mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ))) uhat)
      (relaxedAugmentedSet Uset hU ψ) (uStar, μStar)) :
    μStar = ψ uStar ∧
      IsMinOn (fun u ↦ lagrangeHamiltonian A B ψ t x p u)
        (convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m)))) uStar := by
  rw [mem_relaxedAugmentedSet_iff] at hmem
  have hgraph : (uStar, ψ uStar) ∈ relaxedAugmentedSet Uset hU ψ := by
    rw [mem_relaxedAugmentedSet_iff]
    exact ⟨hmem.1, hlower uStar hmem.1, convexHull_le_maxCost hU hψ hmem.1, le_rfl⟩
  have hle : mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ)))
      (uStar, μStar) ≤
      mayerHamiltonian A B t (WithLp.toLp 2 (x, xc)) (WithLp.toLp 2 (p, (1 : ℝ)))
        (uStar, ψ uStar) :=
    hmin hgraph
  simp only [mayerHamiltonian_apply, one_mul] at hle
  have hμ_eq : μStar = ψ uStar := le_antisymm (by linarith) hmem.2.2.2
  rw [hμ_eq] at hmin
  exact ⟨hμ_eq,
    (min_mayerHamiltonian_relaxed_iff A B Uset hU hψ hlower t x p xc uStar).mpr hmin⟩

end HamiltonianEquivalence

/-! ### 3. Extreme-Point Support and Piecewise Constancy (Lemma 2) -/

section VerticesAndPiecewiseConstant

/-- Any unique minimizer of a linear functional `L : E →ₗ[ℝ] ℝ` over a set `K` is an extreme
point of `K`. -/
theorem isMinOn_extremePoints_of_hasUniqueMinOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Set E} (L : E →ₗ[ℝ] ℝ) {uStar : E}
    (hu_mem : uStar ∈ K)
    (hu_min : IsMinOn L K uStar)
    (hu_uniq : ∀ v ∈ K, IsMinOn L K v → v = uStar) :
    uStar ∈ K.extremePoints ℝ := by
  refine mem_extremePoints.mpr ⟨hu_mem, ?_⟩
  rintro u₁ h1 u₂ h2 ⟨a, b, ha, hb, hab, hmix⟩
  have hle1 : L uStar ≤ L u₁ := hu_min h1
  have hle2 : L uStar ≤ L u₂ := hu_min h2
  have haff : L uStar = a * L u₁ + b * L u₂ := by
    rw [← hmix, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hsplit : L uStar = a * L uStar + b * L uStar := by linear_combination -L uStar * hab
  have ha_le : a * L uStar ≤ a * L u₁ := mul_le_mul_of_nonneg_left hle1 ha.le
  have hb_le : b * L uStar ≤ b * L u₂ := mul_le_mul_of_nonneg_left hle2 hb.le
  have heq1 : L u₁ = L uStar := by
    have ha_eq : a * L u₁ = a * L uStar := by linarith only [haff, hsplit, ha_le, hb_le]
    exact mul_left_cancel₀ (ne_of_gt ha) ha_eq
  have heq2 : L u₂ = L uStar := by
    have hb_eq : b * L u₂ = b * L uStar := by linarith only [haff, hsplit, ha_le, hb_le]
    exact mul_left_cancel₀ (ne_of_gt hb) hb_eq
  have hmin1 : IsMinOn L K u₁ := fun v hv ↦ by
    have hv_le : L uStar ≤ L v := hu_min hv
    dsimp only [Set.mem_ofPred_eq]
    linarith
  have hmin2 : IsMinOn L K u₂ := fun v hv ↦ by
    have hv_le : L uStar ≤ L v := hu_min hv
    dsimp only [Set.mem_ofPred_eq]
    linarith
  exact ⟨hu_uniq u₁ h1 hmin1, hu_uniq u₂ h2 hmin2⟩

/-- If `uStar : ℝ → α` selects at every $t \in [0, t_f] \setminus S$ the unique strict minimizer
in a finite set `V : Finset α` of continuous objective functions `g v : ℝ → ℝ`, then modifying
`uStar` on `S ∪ {0, tf}` yields a finitely-jumped piecewise-constant function
(`IsPiecewiseConstantWithFiniteJumps`) taking values in `V` everywhere on `[0, tf]`. -/
theorem piecewiseConstant_of_uniqueMinOn_finset {α : Type*} [TopologicalSpace α]
    (V : Finset α) (v₀ : α) (hv₀ : v₀ ∈ V) (g : α → ℝ → ℝ) {tf : ℝ}
    (hg_cont : ∀ v ∈ V, ContinuousOn (g v) (Set.Icc (0 : ℝ) tf))
    (S : Finset ℝ) (uStar : ℝ → α)
    (huniq : ∀ t ∈ Set.Icc (0 : ℝ) tf \ (S : Set ℝ),
      uStar t ∈ V ∧ ∀ w ∈ V, w ≠ uStar t → g (uStar t) t < g w t) :
    let J : Finset ℝ := S ∪ {0, tf}
    let uClean : ℝ → α := fun t ↦ if t ∈ Set.Ioo (0 : ℝ) tf \ (J : Set ℝ) then uStar t else v₀
    MeasureTheory.IsPiecewiseConstantWithFiniteJumps J uClean ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tf \ (J : Set ℝ), uClean t = uStar t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) tf, uClean t ∈ V := by
  classical
  intro J uClean
  have hconst_sub : ∀ a b : ℝ, a < b → Disjoint (J : Set ℝ) (Set.Ioo a b) →
      ∃ c : α, ∀ x ∈ Set.Ioo a b, uClean x = c := by
    intro a b hab hdisj
    have h0_not : (0 : ℝ) ∉ Set.Ioo a b := fun h0 ↦
      Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (by simp [J])) h0
    have htf_not : tf ∉ Set.Ioo a b := fun htf' ↦
      Set.disjoint_left.mp hdisj (Finset.mem_coe.mpr (by simp [J])) htf'
    by_cases hsub_in : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) tf
    · have ht₀ : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
      have ht₀_cc : (a + b) / 2 ∈ Set.Icc (0 : ℝ) tf \ (S : Set ℝ) := by
        refine ⟨Set.Ioo_subset_Icc_self (hsub_in ht₀), fun ht₀S ↦ ?_⟩
        exact Set.disjoint_left.mp hdisj
          (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp ht₀S))) ht₀
      let c : α := uStar ((a + b) / 2)
      have hcV : c ∈ V := (huniq _ ht₀_cc).1
      let U_of (w : α) : Set ℝ :=
        {y ∈ Set.Ioo a b | ∀ v ∈ V.erase w, g w y < g v y}
      have hU_open : ∀ w ∈ V, IsOpen (U_of w) := by
        intro w hw
        rw [isOpen_iff_mem_nhds]
        intro y hy
        obtain ⟨hy_ab, hlt_all⟩ := hy
        have hopen_v : ∀ v ∈ V.erase w, {z : ℝ | g w z < g v z} ∈ 𝓝 y := by
          intro v hv
          have hvV : v ∈ V := (Finset.mem_erase.mp hv).2
          have hsub_cont : ContinuousOn (fun z ↦ g w z - g v z) (Set.Ioo a b) :=
            ((hg_cont w hw).sub (hg_cont v hvV)).mono
              (fun z hz ↦ Set.Ioo_subset_Icc_self (hsub_in hz))
          have hwithin : ContinuousWithinAt (fun z ↦ g w z - g v z) (Set.Ioo a b) y :=
            hsub_cont y hy_ab
          have hat : ContinuousAt (fun z ↦ g w z - g v z) y :=
            hwithin.continuousAt (isOpen_Ioo.mem_nhds hy_ab)
          have hneg : g w y - g v y < 0 := sub_neg.mpr (hlt_all v hv)
          have hpre : (fun z ↦ g w z - g v z) ⁻¹' Set.Iio 0 ∈ 𝓝 y :=
            hat.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg)
          filter_upwards [hpre] with z hz
          exact sub_neg.mp hz
        have hfin_nhds : (⋂ v ∈ V.erase w, {z : ℝ | g w z < g v z}) ∈ 𝓝 y :=
          (Filter.biInter_finset_mem (V.erase w)).mpr hopen_v
        filter_upwards [isOpen_Ioo.mem_nhds hy_ab, hfin_nhds] with z hz_ab hz_int
        rw [Set.mem_iInter₂] at hz_int
        exact ⟨hz_ab, hz_int⟩
      have hy_in_U_iff : ∀ y ∈ Set.Ioo a b, ∀ w ∈ V, y ∈ U_of w ↔ uStar y = w := by
        intro y hy w hw
        have hy_cc : y ∈ Set.Icc (0 : ℝ) tf \ (S : Set ℝ) := by
          refine ⟨Set.Ioo_subset_Icc_self (hsub_in hy), fun hyS ↦ ?_⟩
          exact Set.disjoint_left.mp hdisj
            (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hyS))) hy
        constructor
        · rintro ⟨_, hlt⟩
          by_contra hne
          have h1 := hlt (uStar y) (Finset.mem_erase.mpr ⟨hne, (huniq y hy_cc).1⟩)
          have h2 := (huniq y hy_cc).2 w hw (Ne.symm hne)
          linarith
        · rintro rfl
          refine ⟨hy, fun v hv ↦ ?_⟩
          exact (huniq y hy_cc).2 v (Finset.mem_erase.mp hv).2 (Finset.mem_erase.mp hv).1
      have hcover : Set.Ioo a b ⊆ U_of c ∪ ⋃ w ∈ V.erase c, U_of w := by
        intro y hy
        have hy_cc : y ∈ Set.Icc (0 : ℝ) tf \ (S : Set ℝ) := by
          refine ⟨Set.Ioo_subset_Icc_self (hsub_in hy), fun hyS ↦ ?_⟩
          exact Set.disjoint_left.mp hdisj
            (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hyS))) hy
        by_cases huc : uStar y = c
        · exact Or.inl ((hy_in_U_iff y hy c hcV).mpr huc)
        · refine Or.inr (Set.mem_iUnion₂.mpr ⟨uStar y,
            Finset.mem_erase.mpr ⟨huc, (huniq y hy_cc).1⟩, ?_⟩)
          exact (hy_in_U_iff y hy (uStar y) (huniq y hy_cc).1).mpr rfl
      have hdisj_U : Disjoint (U_of c) (⋃ w ∈ V.erase c, U_of w) := by
        rw [Set.disjoint_left]
        intro y hyc hyother
        obtain ⟨w, hw, hyw⟩ := Set.mem_iUnion₂.mp hyother
        have hw_ne : w ≠ c := (Finset.mem_erase.mp hw).1
        have hwV : w ∈ V := (Finset.mem_erase.mp hw).2
        have h1 := (hy_in_U_iff y hyc.1 c hcV).mp hyc
        have h2 := (hy_in_U_iff y hyw.1 w hwV).mp hyw
        exact hw_ne (h2.symm.trans h1)
      have hsub_Uc : Set.Ioo a b ⊆ U_of c := by
        intro x hx
        rcases hcover hx with hxc | hx_other
        · exact hxc
        · exfalso
          have hcomp_open : IsOpen (⋃ w ∈ V.erase c, U_of w) :=
            isOpen_biUnion fun w hw ↦ hU_open w (Finset.mem_erase.mp hw).2
          have hne_inter : (Set.Ioo a b ∩ U_of c).Nonempty :=
            ⟨(a + b) / 2, ht₀, (hy_in_U_iff _ ht₀ c hcV).mpr rfl⟩
          obtain ⟨y, _, hyc, hyother⟩ :=
            isPreconnected_Ioo (U_of c) (⋃ w ∈ V.erase c, U_of w)
              (hU_open c hcV) hcomp_open hcover hne_inter ⟨x, hx, hx_other⟩
          exact Set.disjoint_left.mp hdisj_U hyc hyother
      refine ⟨c, fun x hx ↦ ?_⟩
      have hx_in : x ∈ Set.Ioo (0 : ℝ) tf \ (J : Set ℝ) :=
        ⟨hsub_in hx, fun hmem ↦ Set.disjoint_left.mp hdisj hmem hx⟩
      simp only [uClean, hx_in, ↓reduceIte]
      exact (hy_in_U_iff x hx c hcV).mp (hsub_Uc hx)
    · refine ⟨v₀, fun x hx ↦ ?_⟩
      have hx_not : x ∉ Set.Ioo (0 : ℝ) tf \ (J : Set ℝ) := by
        rintro ⟨hx0, _⟩
        apply hsub_in
        intro y hy
        have ha0 : 0 ≤ a := by
          by_contra hlt
          exact h0_not ⟨not_le.mp hlt, lt_trans hx0.1 hx.2⟩
        have hbtf : b ≤ tf := by
          by_contra hlt
          exact htf_not ⟨lt_trans hx.1 hx0.2, not_le.mp hlt⟩
        exact ⟨lt_of_le_of_lt ha0 hy.1, lt_of_lt_of_le hy.2 hbtf⟩
      simp only [uClean, hx_not, ↓reduceIte]
  have hpw : MeasureTheory.IsPiecewiseConstantWithFiniteJumps J uClean := by
    rw [MeasureTheory.isPiecewiseConstantWithFiniteJumps_iff]
    refine ⟨hconst_sub, fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
    · let D : Finset ℝ := (J.erase x₀).image (fun y ↦ |y - x₀|)
      let δ : ℝ := if hD : D.Nonempty then D.min' hD else 1
      have hδ_pos : 0 < δ := by
        by_cases hD : D.Nonempty
        · have hmem : δ ∈ D := by simpa [δ, hD] using D.min'_mem hD
          obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
          rw [← hy_eq]
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hy).1)
        · simp [δ, hD]
      have hdisj_L : Disjoint (J : Set ℝ) (Set.Ioo (x₀ - δ) x₀) := by
        rw [Set.disjoint_left]
        intro y hyJ hyIoo
        have hy_ne : y ≠ x₀ := hyIoo.2.ne
        have hyD : |y - x₀| ∈ D :=
          Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_coe.mp hyJ⟩, rfl⟩
        have hD_ne : D.Nonempty := ⟨|y - x₀|, hyD⟩
        have hle : δ ≤ |y - x₀| := by
          simpa [δ, hD_ne] using D.min'_le _ hyD
        have habs : |y - x₀| < δ := abs_lt.mpr ⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩
        linarith
      obtain ⟨cL, hcL⟩ := hconst_sub (x₀ - δ) x₀ (by linarith) hdisj_L
      refine ⟨cL, Filter.Tendsto.congr' (Filter.eventuallyEq_of_mem
        (Ioo_mem_nhdsLT (by linarith : x₀ - δ < x₀)) fun y hy ↦ (hcL y hy).symm)
        tendsto_const_nhds⟩
    · let D : Finset ℝ := (J.erase x₀).image (fun y ↦ |y - x₀|)
      let δ : ℝ := if hD : D.Nonempty then D.min' hD else 1
      have hδ_pos : 0 < δ := by
        by_cases hD : D.Nonempty
        · have hmem : δ ∈ D := by simpa [δ, hD] using D.min'_mem hD
          obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hmem
          rw [← hy_eq]
          exact abs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hy).1)
        · simp [δ, hD]
      have hdisj_R : Disjoint (J : Set ℝ) (Set.Ioo x₀ (x₀ + δ)) := by
        rw [Set.disjoint_left]
        intro y hyJ hyIoo
        have hy_ne : y ≠ x₀ := hyIoo.1.ne'
        have hyD : |y - x₀| ∈ D :=
          Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hy_ne, Finset.mem_coe.mp hyJ⟩, rfl⟩
        have hD_ne : D.Nonempty := ⟨|y - x₀|, hyD⟩
        have hle : δ ≤ |y - x₀| := by
          simpa [δ, hD_ne] using D.min'_le _ hyD
        have habs : |y - x₀| < δ := abs_lt.mpr ⟨by linarith [hyIoo.1], by linarith [hyIoo.2]⟩
        linarith
      obtain ⟨cR, hcR⟩ := hconst_sub x₀ (x₀ + δ) (by linarith) hdisj_R
      refine ⟨cR, Filter.Tendsto.congr' (Filter.eventuallyEq_of_mem
        (Ioo_mem_nhdsGT (by linarith : x₀ < x₀ + δ)) fun y hy ↦ (hcR y hy).symm)
        tendsto_const_nhds⟩
  refine ⟨hpw, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht_ne0 : t ≠ 0 := fun h ↦ ht.2 (Finset.mem_coe.mpr (by simp [J, h]))
    have ht_netf : t ≠ tf := fun h ↦ ht.2 (Finset.mem_coe.mpr (by simp [J, h]))
    have ht_in : t ∈ Set.Ioo (0 : ℝ) tf \ (J : Set ℝ) :=
      ⟨⟨lt_of_le_of_ne ht.1.1 ht_ne0.symm, lt_of_le_of_ne ht.1.2 ht_netf⟩, ht.2⟩
    simp only [uClean, ht_in, ↓reduceIte]
  · by_cases ht_in : t ∈ Set.Ioo (0 : ℝ) tf \ (J : Set ℝ)
    · simp only [uClean, ht_in, ↓reduceIte]
      have ht_cc : t ∈ Set.Icc (0 : ℝ) tf \ (S : Set ℝ) :=
        ⟨Set.Ioo_subset_Icc_self ht_in.1, fun hS ↦
          ht_in.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hS)))⟩
      exact (huniq t ht_cc).1
    · simp only [uClean, ht_in, ↓reduceIte, hv₀]

/-- **Lemma 2 (`lemma:vertices_normality`)**: suppose $(\hat{A}, \hat{B})$ is strongly normal with
respect to $\tilde{\mathcal{U}}_e$ along a nonzero augmented co-state $(p, p_c)$ (`A, B` continuous
on $[0, t_f]$, $\psi$ polyhedral convex), and $\hat{u}^*(t) = (u^*(t), \mu^*(t)) \in
\tilde{\mathcal{U}}_e$ minimizes $H_2(t, \hat{x}(t), \cdot, (p(t), p_c(t)))$ at every $t \in
(0, t_f)$. Then there exists a finite switching set $S \subseteq \mathbb{R}$ such that:
1. $\hat{u}^*(t) \in \mathrm{ex}(\tilde{\mathcal{U}}_e)$ for all $t \in (0, t_f) \setminus S$;
2. Modifying $\hat{u}^*$ on $S \cup \{0, t_f\}$ produces a finitely-jumped piecewise-constant
   control $\hat{u}_{\mathrm{clean}} : \mathbb{R} \to \mathbb{R}^m \times \mathbb{R}$
   (`MeasureTheory.IsPiecewiseConstantWithFiniteJumps (S ∪ {0, tf})`) taking values in
   $\mathrm{ex}(\tilde{\mathcal{U}}_e)$ everywhere on $[0, t_f]$. -/
theorem lemma_vertices_normality {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {tf : ℝ} (hB_cont : ContinuousOn B (Set.Icc (0 : ℝ) tf))
    {Uset : Finset (EuclideanSpace ℝ (Fin m))} (hU : Uset.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : IsPolyhedralConvexFun ψ)
    {p₀ : EuclideanSpace ℝ (Fin n)} (hp₀ : p₀ ≠ 0)
    (hnorm : IsMayerNormalExtremalStronglyNormal A B tf (relaxedAugmentedSet Uset hU ψ))
    {p : ℝ → EuclideanSpace ℝ (Fin n)}
    (hadj : IsLtvAdjoint A tf p) (hp_init : p 0 = p₀)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {xc : ℝ → ℝ}
    {uhatStar : ℝ → EuclideanSpace ℝ (Fin m) × ℝ}
    (huhat_mem : ∀ t ∈ Set.Icc (0 : ℝ) tf, uhatStar t ∈ relaxedAugmentedSet Uset hU ψ)
    (huhat_min : ∀ t ∈ Set.Ioo (0 : ℝ) tf,
      IsMinOn (fun uhat ↦
          mayerHamiltonian A B t (WithLp.toLp 2 (x t, xc t)) (WithLp.toLp 2 (p t, (1 : ℝ))) uhat)
        (relaxedAugmentedSet Uset hU ψ) (uhatStar t)) :
    ∃ S : Finset ℝ,
      (∀ t ∈ Set.Ioo (0 : ℝ) tf \ (S : Set ℝ),
        uhatStar t ∈ (relaxedAugmentedSet Uset hU ψ).extremePoints ℝ) ∧
      ∃ uhatClean : ℝ → EuclideanSpace ℝ (Fin m) × ℝ,
        MeasureTheory.IsPiecewiseConstantWithFiniteJumps (S ∪ {0, tf}) uhatClean ∧
        (∀ t ∈ Set.Icc (0 : ℝ) tf \ ((S ∪ {0, tf} : Finset ℝ) : Set ℝ),
          uhatClean t = uhatStar t) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) tf,
          uhatClean t ∈ (relaxedAugmentedSet Uset hU ψ).extremePoints ℝ := by
  classical
  obtain ⟨S, hS_uniq⟩ := hnorm p₀ hp₀ p hadj hp_init
  have hK_poly := relaxedAugmentedSet_eq_convexHull_extremePoints Uset hU hψ
  let V : Finset (EuclideanSpace ℝ (Fin m) × ℝ) := hK_poly.1.toFinset
  have hV_iff : ∀ v, v ∈ V ↔ v ∈ (relaxedAugmentedSet Uset hU ψ).extremePoints ℝ := fun v ↦
    hK_poly.1.mem_toFinset
  have hV_ne : V.Nonempty := by
    by_contra hV_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hV_empty
    have hex_empty : (relaxedAugmentedSet Uset hU ψ).extremePoints ℝ = ∅ := by
      ext v; simp [← hV_iff, hV_empty]
    have hK_empty : relaxedAugmentedSet Uset hU ψ = ∅ := by
      rw [hK_poly.2, hex_empty, convexHull_empty]
    obtain ⟨p₀', hp₀'⟩ := relaxedAugmentedSet_nonempty Uset hU ψ
    rw [hK_empty] at hp₀'
    exact hp₀'
  obtain ⟨v₀, hv₀⟩ := hV_ne
  let g : (EuclideanSpace ℝ (Fin m) × ℝ) → ℝ → ℝ := fun v t ↦
    inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ v.1.ofLp)) + v.2
  have hg_cont : ∀ v ∈ V, ContinuousOn (g v) (Set.Icc (0 : ℝ) tf) := by
    intro v _
    have hp_cont : ContinuousOn p (Set.Icc (0 : ℝ) tf) := hadj.1
    have hBv_cont :
        ContinuousOn (fun t ↦ WithLp.toLp 2 (B t *ᵥ v.1.ofLp)) (Set.Icc (0 : ℝ) tf) := by
      let toLpCLM : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.toContinuousLinearMap
      refine toLpCLM.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
      simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_finsetSum _ fun j _ ↦ ?_
      have hBij : ContinuousOn (fun t ↦ B t i j) (Set.Icc (0 : ℝ) tf) :=
        (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hB_cont)
      exact hBij.mul continuousOn_const
    exact (hp_cont.inner hBv_cont).add continuousOn_const
  have hS_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (S : Set ℝ),
      uhatStar t ∈ V ∧ ∀ w ∈ V, w ≠ uhatStar t → g (uhatStar t) t < g w t := by
    intro t ht
    have ht_cc : t ∈ Set.Icc (0 : ℝ) tf \ (S : Set ℝ) := ⟨Set.Ioo_subset_Icc_self ht.1, ht.2⟩
    obtain ⟨u_ex, hu_mem_ex, hu_min_ex, hu_uniq_ex⟩ := hS_uniq t ht_cc
    have hmin_t : IsMinOn (g · t) (relaxedAugmentedSet Uset hU ψ) (uhatStar t) := by
      intro v hv
      have hle := huhat_min t ht.1 hv
      dsimp only [Set.mem_ofPred_eq] at hle ⊢
      rw [mayerHamiltonian_split, mayerHamiltonian_split] at hle
      simp only [one_mul] at hle
      dsimp only [g]
      linarith
    have huhat_eq : uhatStar t = u_ex :=
      hu_uniq_ex (uhatStar t) (huhat_mem t (Set.Ioo_subset_Icc_self ht.1)) hmin_t
    let L : (EuclideanSpace ℝ (Fin m) × ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ g v t
        map_add' := fun v₁ v₂ ↦ by
          dsimp only [g]
          have hlin : (WithLp.toLp 2 (B t *ᵥ (v₁ + v₂).1.ofLp) : EuclideanSpace ℝ (Fin n)) =
              WithLp.toLp 2 (B t *ᵥ v₁.1.ofLp) + WithLp.toLp 2 (B t *ᵥ v₂.1.ofLp) := by
            ext i
            simp [Matrix.mulVec_add]
          rw [hlin, inner_add_right]
          simp only [Prod.snd_add]
          ring
        map_smul' := fun c v ↦ by
          dsimp only [g]
          have hlin : (WithLp.toLp 2 (B t *ᵥ (c • v).1.ofLp) : EuclideanSpace ℝ (Fin n)) =
              c • WithLp.toLp 2 (B t *ᵥ v.1.ofLp) := by
            ext i
            simp [Matrix.mulVec_smul]
          rw [hlin, inner_smul_right, RingHom.id_apply, smul_eq_mul]
          change c * inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ v.1.ofLp)) + c * v.2 =
            c * (inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ v.1.ofLp)) + v.2)
          ring }
    have hextr : uhatStar t ∈ (relaxedAugmentedSet Uset hU ψ).extremePoints ℝ := by
      rw [huhat_eq]
      exact isMinOn_extremePoints_of_hasUniqueMinOn L hu_mem_ex hu_min_ex hu_uniq_ex
    refine ⟨(hV_iff (uhatStar t)).mpr hextr, fun w hw hne ↦ ?_⟩
    have hw_in : w ∈ relaxedAugmentedSet Uset hU ψ :=
      extremePoints_subset ((hV_iff w).mp hw)
    have hle : g (uhatStar t) t ≤ g w t := hmin_t hw_in
    refine lt_of_le_of_ne hle fun heq ↦ hne ?_
    have hw_min : IsMinOn (g · t) (relaxedAugmentedSet Uset hU ψ) w := fun z hz ↦ by
      have hz_le : g (uhatStar t) t ≤ g z t := hmin_t hz
      dsimp only [Set.mem_ofPred_eq]
      linarith
    have hw_eq := hu_uniq_ex w hw_in hw_min
    exact hw_eq.trans huhat_eq.symm
  let uhatExt : ℝ → EuclideanSpace ℝ (Fin m) × ℝ :=
    fun t ↦ if t = 0 ∨ t = tf then v₀ else uhatStar t
  have hS_cc : ∀ t ∈ Set.Icc (0 : ℝ) tf \ ((S ∪ {0, tf} : Finset ℝ) : Set ℝ),
      uhatExt t ∈ V ∧ ∀ w ∈ V, w ≠ uhatExt t → g (uhatExt t) t < g w t := by
    intro t ht
    have hne0 : t ≠ 0 := fun h ↦ ht.2 (Finset.mem_coe.mpr (by simp [h]))
    have hnetf : t ≠ tf := fun h ↦ ht.2 (Finset.mem_coe.mpr (by simp [h]))
    have hnotS : t ∉ (S : Set ℝ) := fun hS ↦
      ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp hS)))
    have hnot0tf : ¬ (t = 0 ∨ t = tf) := not_or.mpr ⟨hne0, hnetf⟩
    simp only [uhatExt, hnot0tf, ↓reduceIte]
    exact hS_Ioo t ⟨⟨lt_of_le_of_ne ht.1.1 hne0.symm, lt_of_le_of_ne ht.1.2 hnetf⟩, hnotS⟩
  obtain ⟨hpw, hclean_eq, hclean_mem⟩ :=
    piecewiseConstant_of_uniqueMinOn_finset V v₀ hv₀ g hg_cont (S ∪ {0, tf}) uhatExt hS_cc
  have hJ_simp : (S ∪ {0, tf}) ∪ {0, tf} = S ∪ {0, tf} := by
    ext x; simp
  rw [hJ_simp] at hpw hclean_eq hclean_mem
  refine ⟨S, fun t ht ↦ (hV_iff (uhatStar t)).mp (hS_Ioo t ht).1,
    fun t ↦ if t ∈ Set.Ioo (0 : ℝ) tf \ ((S ∪ {0, tf} : Finset ℝ) : Set ℝ) then uhatExt t else v₀,
    hpw, fun t ht ↦ ?_, fun t ht ↦ (hV_iff _).mp (hclean_mem t ht)⟩
  have hnot0tf : ¬ (t = 0 ∨ t = tf) := by
    rintro (rfl | rfl) <;> exact ht.2 (Finset.mem_coe.mpr (by simp))
  simpa [uhatExt, hnot0tf] using hclean_eq t ht

end VerticesAndPiecewiseConstant

/-! ### 4. Normality Preservation under Epigraph Lifting (Lemma 3) -/

section NormalityPreservation

/-- **Lemma 3 (`lemma:Normality_augmented`)**: for any finite nonempty input set $\mathcal{U}$
and convex cost $\psi$ satisfying $\underline{u} \le \psi(u)$ on $\mathrm{conv}(\mathcal{U})$,
$(A, B, \psi)$ is strongly normal in Lagrange form with respect to $\mathrm{conv}(\mathcal{U})$
if and only if $(\hat{A}, \hat{B})$ is normal-extremal strongly normal with respect to
$\tilde{\mathcal{U}}_e$. -/
theorem lagrangeStronglyNormal_iff_mayerNormalExtremal {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (Uset : Finset (EuclideanSpace ℝ (Fin m))) (hU : Uset.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ : ConvexOn ℝ Set.univ ψ)
    (hlower : ∀ u ∈ convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m))),
      minCost Uset hU ψ ≤ ψ u)
    (tf : ℝ) :
    IsLagrangeStronglyNormal A B ψ tf (convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m)))) ↔
      IsMayerNormalExtremalStronglyNormal A B tf (relaxedAugmentedSet Uset hU ψ) := by
  constructor
  · intro hlag p₀ hp₀ p hadj hp_init
    obtain ⟨S, hS⟩ := hlag p₀ hp₀ p hadj hp_init
    refine ⟨S, fun t ht ↦ ?_⟩
    obtain ⟨uStar, hu_mem, hu_min, hu_uniq⟩ := hS t ht
    have hgraph_mem : (uStar, ψ uStar) ∈ relaxedAugmentedSet Uset hU ψ := by
      rw [mem_relaxedAugmentedSet_iff]
      exact ⟨hu_mem, hlower uStar hu_mem, convexHull_le_maxCost hU hψ hu_mem, le_rfl⟩
    refine ⟨(uStar, ψ uStar), hgraph_mem, ?_, ?_⟩
    · rintro ⟨u, μ⟩ huhat
      rw [mem_relaxedAugmentedSet_iff] at huhat
      have hψ_le_μ : ψ u ≤ μ := huhat.2.2.2
      have hle : ψ uStar + inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uStar.ofLp)) ≤
          ψ u + inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp)) := hu_min huhat.1
      dsimp only [Set.mem_ofPred_eq]
      generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uStar.ofLp)) = aStar at hle ⊢
      generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp)) = aU at hle ⊢
      generalize ψ u = c1 at hle hψ_le_μ
      generalize ψ uStar = c2 at hle ⊢
      linarith only [hle, hψ_le_μ]
    · rintro ⟨u, μ⟩ huhat hmin_uhat
      rw [mem_relaxedAugmentedSet_iff] at huhat
      have hψ_le_μ : ψ u ≤ μ := huhat.2.2.2
      have hle_graph := hmin_uhat hgraph_mem
      dsimp only [Set.mem_ofPred_eq] at hle_graph
      have hle_u : ψ uStar + inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uStar.ofLp)) ≤
          ψ u + inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp)) := hu_min huhat.1
      have hμ_eq : μ = ψ u := by
        generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uStar.ofLp)) = aStar at hle_graph hle_u
        generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp)) = aU at hle_graph hle_u
        generalize ψ u = c1 at hle_u hψ_le_μ ⊢
        generalize ψ uStar = c2 at hle_graph hle_u
        linarith only [hle_graph, hle_u, hψ_le_μ]
      have huhat_min : IsMinOn
          (fun w ↦ ψ w + inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ w.ofLp)))
          (convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m)))) u := by
        intro v hv
        have hv_mem : (v, ψ v) ∈ relaxedAugmentedSet Uset hU ψ := by
          rw [mem_relaxedAugmentedSet_iff]
          exact ⟨hv, hlower v hv, convexHull_le_maxCost hU hψ hv, le_rfl⟩
        have hle_v := hmin_uhat hv_mem
        dsimp only [Set.mem_ofPred_eq] at hle_v ⊢
        generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ u.ofLp)) = aU at hle_v ⊢
        generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ v.ofLp)) = aV at hle_v ⊢
        generalize ψ u = c1 at hμ_eq ⊢
        generalize ψ v = c3 at hle_v ⊢
        linarith only [hle_v, hμ_eq]
      have hu1_eq : u = uStar := hu_uniq u huhat.1 huhat_min
      exact Prod.ext hu1_eq (by rw [hμ_eq, hu1_eq])
  · intro hmayer p₀ hp₀ p hadj hp_init
    obtain ⟨S, hS⟩ := hmayer p₀ hp₀ p hadj hp_init
    refine ⟨S, fun t ht ↦ ?_⟩
    obtain ⟨⟨uStar, μStar⟩, huhat_mem, huhat_min, huhat_uniq⟩ := hS t ht
    rw [mem_relaxedAugmentedSet_iff] at huhat_mem
    have hψ_le_μStar : ψ uStar ≤ μStar := huhat_mem.2.2.2
    have hgraph_mem : (uStar, ψ uStar) ∈ relaxedAugmentedSet Uset hU ψ := by
      rw [mem_relaxedAugmentedSet_iff]
      exact ⟨huhat_mem.1, hlower uStar huhat_mem.1,
        convexHull_le_maxCost hU hψ huhat_mem.1, le_rfl⟩
    have hle_graph := huhat_min hgraph_mem
    dsimp only [Set.mem_ofPred_eq] at hle_graph
    have hμ_eq : μStar = ψ uStar := by
      generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uStar.ofLp)) = aStar at hle_graph
      generalize ψ uStar = cStar at hle_graph hψ_le_μStar ⊢
      linarith only [hle_graph, hψ_le_μStar]
    refine ⟨uStar, huhat_mem.1, ?_, ?_⟩
    · intro v hv
      have hv_mem : (v, ψ v) ∈ relaxedAugmentedSet Uset hU ψ := by
        rw [mem_relaxedAugmentedSet_iff]
        exact ⟨hv, hlower v hv, convexHull_le_maxCost hU hψ hv, le_rfl⟩
      have hle_v := huhat_min hv_mem
      dsimp only [Set.mem_ofPred_eq] at hle_v ⊢
      generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uStar.ofLp)) = aStar at hle_v ⊢
      generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ v.ofLp)) = aV at hle_v ⊢
      generalize ψ uStar = cStar at hμ_eq ⊢
      generalize ψ v = cV at hle_v ⊢
      linarith only [hle_v, hμ_eq]
    · intro v hv hmin_v
      have hv_mem : (v, ψ v) ∈ relaxedAugmentedSet Uset hU ψ := by
        rw [mem_relaxedAugmentedSet_iff]
        exact ⟨hv, hlower v hv, convexHull_le_maxCost hU hψ hv, le_rfl⟩
      have hv_min_aug : IsMinOn
          (fun uhat ↦ inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ uhat.1.ofLp)) + uhat.2)
          (relaxedAugmentedSet Uset hU ψ) (v, ψ v) := by
        intro w hw
        rw [mem_relaxedAugmentedSet_iff] at hw
        have hψ_le_w2 : ψ w.1 ≤ w.2 := hw.2.2.2
        have hle_w : ψ v + inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ v.ofLp)) ≤
            ψ w.1 + inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ w.1.ofLp)) := hmin_v hw.1
        dsimp only [Set.mem_ofPred_eq]
        generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ v.ofLp)) = aV at hle_w ⊢
        generalize inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ w.1.ofLp)) = aW at hle_w ⊢
        generalize ψ v = cV at hle_w ⊢
        generalize ψ w.1 = cW at hle_w hψ_le_w2
        linarith only [hle_w, hψ_le_w2]
      exact congrArg Prod.fst (huhat_uniq (v, ψ v) hv_mem hv_min_aug)

/-- When $\psi = 0$, Lagrange-form strong normality coincides identically with standard
cost-free Mayer strong normality. -/
lemma lagrangeStronglyNormal_zero_iff_standardMayer {n m : ℕ}
    (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (B : ℝ → Matrix (Fin n) (Fin m) ℝ)
    (tf : ℝ) (W : Set (EuclideanSpace ℝ (Fin m))) :
    IsLagrangeStronglyNormal A B 0 tf W ↔ IsStandardMayerStronglyNormal A B tf W := by
  simp [isLagrangeStronglyNormal_iff, isStandardMayerStronglyNormal_iff]

end NormalityPreservation

/-! ### 5. Main Lossless Convexification Theorem (Theorem 1) -/

section LosslessConvexificationMain

/-- **Theorem 1 (`thm:CP_for_MICP`) — Lossless Convexification for Discrete-Valued Linear
Optimal Control**: assume `A` and `B` are continuous on $[0, t_f]$ ($0 \le t_f$), $\psi$ is
polyhedral convex with $\underline{u} \le \psi(u)$ on $\mathrm{conv}(\mathcal{U})$, $(A, B, \psi)$
is strongly normal with respect to $\mathrm{conv}(\mathcal{U})$, and Assumption (A1) holds.
Let $(x^*, x_c^*, u^*, \mu^*)$ be a normal Pontryagin extremal of the relaxed Mayer-form Convex
Problem (`prob:CP_Mayer`) associated with a nonzero co-state $p$ ($p(0) \neq 0$, $p_c \equiv 1$).
Then there exists a finite switching set $S \subseteq \mathbb{R}$ and a finitely-jumped
piecewise-constant discrete control $u_{\mathrm{feas}} : \mathbb{R} \to \mathbb{R}^m$
(`MeasureTheory.IsPiecewiseConstantWithFiniteJumps (S ∪ {0, tf}) uFeas`) taking values in
$\mathcal{U}$ everywhere on $[0, t_f]$ such that:
1. $u^*(t) = u_{\mathrm{feas}}(t) \in \mathcal{U}$ and $\mu^*(t) = \psi(u^*(t))$ for all
   $t \in [0, t_f] \setminus (S \cup \{0, t_f\})$;
2. $(x^*, u_{\mathrm{feas}})$ is admissible for Problem 1 (`IsLagrangeMicpAdmissible`) and
   $(x^*, x_c^*, u_{\mathrm{feas}}, \psi \circ u_{\mathrm{feas}})$ is admissible for Problem 2
   (`IsMayerMicpAdmissible`) with identical state trajectory $x^*$ and identical objective value
   $\int_0^{t_f} \psi(u_{\mathrm{feas}}(t))\,dt = x_c^*(t_f)$;
3. $(x^*, x_c^*, u^*, \mu^*)$ globally minimizes Problem 3 (`IsMayerCpOptimal`),
   $(x^*, x_c^*, u_{\mathrm{feas}}, \psi \circ u_{\mathrm{feas}})$ globally minimizes Problem 2
   (`IsMayerMicpOptimal`), and $(x^*, u_{\mathrm{feas}})$ globally minimizes Problem 1
   (`IsLagrangeMicpOptimal`). -/
theorem cp_for_micp_pontryagin {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {tf : ℝ} (htf : 0 ≤ tf)
    (hA_cont : ContinuousOn A (Set.Icc (0 : ℝ) tf))
    (hB_cont : ContinuousOn B (Set.Icc (0 : ℝ) tf))
    {Uset : Finset (EuclideanSpace ℝ (Fin m))} (hU : Uset.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ_poly : IsPolyhedralConvexFun ψ)
    (hlower : ∀ u ∈ convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m))),
      minCost Uset hU ψ ≤ ψ u)
    (hnorm : IsLagrangeStronglyNormal A B ψ tf
      (convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m)))))
    (hA1 : AssumptionA1 Uset hU ψ)
    {x₀ xf : EuclideanSpace ℝ (Fin n)}
    {xStar : ℝ → EuclideanSpace ℝ (Fin n)} {xcStar : ℝ → ℝ}
    {uStar : ℝ → EuclideanSpace ℝ (Fin m)} {μStar : ℝ → ℝ}
    (hadm_cp : IsMayerCpAdmissible A B Uset hU ψ tf x₀ xf xStar xcStar uStar μStar)
    {p : ℝ → EuclideanSpace ℝ (Fin n)} (hadj : IsLtvAdjoint A tf p) (hp0 : p 0 ≠ 0)
    (hmin : ∀ t ∈ Set.Ioo (0 : ℝ) tf,
      IsMinOn (fun uhat ↦
          mayerHamiltonian A B t (WithLp.toLp 2 (xStar t, xcStar t))
            (WithLp.toLp 2 (p t, (1 : ℝ))) uhat)
        (relaxedAugmentedSet Uset hU ψ) (uStar t, μStar t)) :
    ∃ (S : Finset ℝ) (uFeas : ℝ → EuclideanSpace ℝ (Fin m)),
      MeasureTheory.IsPiecewiseConstantWithFiniteJumps (S ∪ {0, tf}) uFeas ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tf, uFeas t ∈ Uset) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tf \ ((S ∪ {0, tf} : Finset ℝ) : Set ℝ),
        uStar t = uFeas t ∧ μStar t = ψ (uFeas t)) ∧
      IsLagrangeMicpAdmissible A B Uset ψ tf x₀ xf xStar uFeas ∧
      IsMayerMicpAdmissible A B Uset hU ψ tf x₀ xf xStar xcStar uFeas (fun t ↦ ψ (uFeas t)) ∧
      lagrangeCost ψ tf uFeas = xcStar tf ∧
      IsMayerCpOptimal A B Uset hU ψ tf x₀ xf xStar xcStar uStar μStar ∧
      IsMayerMicpOptimal A B Uset hU ψ tf x₀ xf xStar xcStar uFeas (fun t ↦ ψ (uFeas t)) ∧
      IsLagrangeMicpOptimal A B Uset ψ tf x₀ xf xStar uFeas := by
  classical
  have hψ_cont : Continuous ψ := hψ_poly.continuous
  have hmayer_norm : IsMayerNormalExtremalStronglyNormal A B tf (relaxedAugmentedSet Uset hU ψ) :=
    (lagrangeStronglyNormal_iff_mayerNormalExtremal A B Uset hU hψ_poly.convexOn hlower tf).mp hnorm
  have hadm_copy := hadm_cp
  rw [isMayerCpAdmissible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff] at hadm_cp
  rcases hadm_cp with ⟨⟨hx0_aug, hx_cont_aug, huhat_mem, hf_int_aug, _, Fx, hdx_aug⟩, hxf⟩
  obtain ⟨S, _, uhatClean, hpw_clean, hclean_eq, hclean_extr⟩ :=
    lemma_vertices_normality hB_cont hU hψ_poly hp0 hmayer_norm hadj rfl huhat_mem hmin
  let J : Finset ℝ := S ∪ {0, tf}
  let uFeas : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ (uhatClean t).1
  have huFeas_pw : MeasureTheory.IsPiecewiseConstantWithFiniteJumps J uFeas := by
    rw [MeasureTheory.isPiecewiseConstantWithFiniteJumps_iff] at hpw_clean ⊢
    rcases hpw_clean with ⟨h1, h2, h3⟩
    refine ⟨fun a b hab hdisj ↦ ?_, fun x₀ hx₀ ↦ ?_, fun x₀ hx₀ ↦ ?_⟩
    · obtain ⟨c, hc⟩ := h1 a b hab hdisj
      exact ⟨c.1, fun x hx ↦ congrArg Prod.fst (hc x hx)⟩
    · obtain ⟨uL, huL⟩ := h2 x₀ hx₀
      exact ⟨uL.1, continuous_fst.continuousAt.tendsto.comp huL⟩
    · obtain ⟨uR, huR⟩ := h3 x₀ hx₀
      exact ⟨uR.1, continuous_fst.continuousAt.tendsto.comp huR⟩
  have huFeas_mem :
      ∀ t ∈ Set.Icc (0 : ℝ) tf, uFeas t ∈ Uset ∧ uhatClean t = (uFeas t, ψ (uFeas t)) := by
    intro t ht
    have hextr := hclean_extr t ht
    rw [assumptionA1_iff] at hA1
    rw [hA1] at hextr
    obtain ⟨u_d, hu_d, heq⟩ := hextr
    have hu_eq : u_d = uFeas t := congrArg Prod.fst heq
    subst hu_eq
    exact ⟨Finset.mem_coe.mp hu_d, heq.symm⟩
  have hagree : ∀ t ∈ Set.Icc (0 : ℝ) tf \ (J : Set ℝ),
      uStar t = uFeas t ∧ μStar t = ψ (uFeas t) := by
    intro t ht
    have h1 := hclean_eq t ht
    have h2 := (huFeas_mem t ht.1).2
    have hpair : (uStar t, μStar t) = (uFeas t, ψ (uFeas t)) := h1.symm.trans h2
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
  have hnot_J : ∀ᵐ t ∂MeasureTheory.volume, t ∉ (J : Set ℝ) := by
    rw [MeasureTheory.ae_iff]
    simpa only [not_not, ← Finset.mem_coe, ofPred_mem_eq] using
      J.finite_toSet.measure_zero MeasureTheory.volume
  have hf_int_feas : IntervalIntegrable
      (fun t ↦ augmentedDrift A B t (WithLp.toLp 2 (xStar t, xcStar t)) (uFeas t, ψ (uFeas t)))
      MeasureTheory.volume 0 tf := by
    refine hf_int_aug.congr_ae ?_
    rw [Set.uIoc_of_le htf, Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hnot_J] with t htJ htIoc
    obtain ⟨hu_eq, hμ_eq⟩ := hagree t ⟨Set.Ioc_subset_Icc_self htIoc, htJ⟩
    rw [hu_eq, hμ_eq]
  have hdx_feas : ∀ t ∈ Set.Ioo (0 : ℝ) tf \ ((Fx ∪ J : Finset ℝ) : Set ℝ),
      HasDerivAt (fun s ↦ WithLp.toLp 2 (xStar s, xcStar s))
        (augmentedDrift A B t (WithLp.toLp 2 (xStar t, xcStar t)) (uFeas t, ψ (uFeas t))) t := by
    intro t ht
    have ht_Fx : t ∉ (Fx : Set ℝ) :=
      fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left J h))
    have ht_J : t ∉ (J : Set ℝ) :=
      fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right Fx h))
    obtain ⟨hu_eq, hμ_eq⟩ := hagree t ⟨Set.Ioo_subset_Icc_self ht.1, ht_J⟩
    have hdx_t := hdx_aug t ⟨ht.1, ht_Fx⟩
    rwa [hu_eq, hμ_eq] at hdx_t
  let sndCLM : WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ] ℝ :=
    (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).comp
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).toLinearMap |>.toContinuousLinearMap
  have hμStar_int : IntervalIntegrable μStar MeasureTheory.volume 0 tf :=
    ⟨sndCLM.integrable_comp hf_int_aug.1, sndCLM.integrable_comp hf_int_aug.2⟩
  have hψ_int_feas : IntervalIntegrable (fun t ↦ ψ (uFeas t)) MeasureTheory.volume 0 tf := by
    refine hμStar_int.congr_ae ?_
    rw [Set.uIoc_of_le htf, Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hnot_J] with t htJ htIoc
    exact (hagree t ⟨Set.Ioc_subset_Icc_self htIoc, htJ⟩).2
  have huFeas_cont : ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (J : Set ℝ), ContinuousAt uFeas t := by
    intro t ht
    have hopen : IsOpen (Set.Ioo (0 : ℝ) tf \ (J : Set ℝ)) :=
      isOpen_Ioo.sdiff J.finite_toSet.isClosed
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t ht
    have hsub_Ioo : Set.Ioo (t - ε) (t + ε) ⊆ Set.Ioo (0 : ℝ) tf \ (J : Set ℝ) := fun s hs ↦ by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hs.1, hs.2]
    have hdisj_Ioo : Disjoint (J : Set ℝ) (Set.Ioo (t - ε) (t + ε)) := by
      rw [Set.disjoint_left]
      intro s hsJ hsIoo
      exact (hsub_Ioo hsIoo).2 hsJ
    obtain ⟨c, hc⟩ := huFeas_pw.exists_const_on_Ioo (by linarith) hdisj_Ioo
    exact (continuousAt_const (y := c)).congr (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds (by linarith) (by linarith)) fun s hs ↦ (hc s hs).symm)
  have hadm_mayer_feas : IsMayerMicpAdmissible A B Uset hU ψ tf x₀ xf xStar xcStar uFeas
      (fun t ↦ ψ (uFeas t)) := by
    rw [isMayerMicpAdmissible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff]
    refine ⟨⟨hx0_aug, hx_cont_aug, fun t ht ↦ ?_, hf_int_feas, intervalIntegrable_const,
      Fx ∪ J, hdx_feas⟩, hψ_int_feas, ⟨J, huFeas_cont⟩, hxf⟩
    exact graph_mem_augmentedInputSet hU ψ (huFeas_mem t ht).1
  obtain ⟨hadm_lag_feas, _⟩ :=
    isLagrangeMicpAdmissible_of_isMayerMicpAdmissible htf hadm_mayer_feas
  have hxc0 : xcStar 0 = 0 := congrArg (fun q ↦ q.ofLp.2) hx0_aug
  have hxc_cont : ContinuousOn xcStar (Set.Icc (0 : ℝ) tf) :=
    sndCLM.continuous.comp_continuousOn hx_cont_aug
  have hdxc :
      ∀ t ∈ Set.Ioo (0 : ℝ) tf \ (Fx : Set ℝ), HasDerivAt xcStar (μStar t) t := fun t ht ↦ by
    have hcomp :=
      (sndCLM.hasFDerivAt (x := WithLp.toLp 2 (xStar t, xcStar t))).comp_hasDerivAt t (hdx_aug t ht)
    exact hcomp
  have hxcStar_eq : xcStar tf = ∫ t in (0 : ℝ)..tf, μStar t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
      (by rwa [Set.uIcc_of_le htf])
      (by simpa [min_eq_left htf, max_eq_right htf] using hdxc)
      hμStar_int
    linarith [hftc, hxc0]
  have hcost_eq : lagrangeCost ψ tf uFeas = xcStar tf := by
    rw [lagrangeCost_def, hxcStar_eq]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le htf]
    filter_upwards [hnot_J] with t htJ htIoc
    exact (hagree t ⟨Set.Ioc_subset_Icc_self htIoc, htJ⟩).2.symm
  have hopt_cp : IsMayerCpOptimal A B Uset hU ψ tf x₀ xf xStar xcStar uStar μStar := by
    refine ⟨hadm_copy, fun x xc u μ hcomp ↦ ?_⟩
    rw [isMayerCpAdmissible_iff, Dynamics.isPiecewiseAdmissibleProcess_iff] at hcomp
    rcases hcomp with ⟨⟨hx0_c, hx_cont_c, huhat_mem_c, hf_int_c, _, Fx_c, hdx_c⟩, hxf_c⟩
    let phat : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
      fun t ↦ WithLp.toLp 2 (p t, (1 : ℝ))
    let phat' : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
      fun t ↦ WithLp.toLp 2 (WithLp.toLp 2 (-((A t)ᵀ *ᵥ (p t).ofLp)), (0 : ℝ))
    let toLpCLM : (EuclideanSpace ℝ (Fin n) × ℝ) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) :=
      (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin n) × ℝ)).symm.toLinearMap.toContinuousLinearMap
    have hphat_cont : ContinuousOn phat (Set.Icc (0 : ℝ) tf) :=
      toLpCLM.continuous.comp_continuousOn (hadj.1.prodMk continuousOn_const)
    have hphat_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) tf \ ((Fx_c ∪ Fx : Finset ℝ) : Set ℝ),
        HasDerivAt phat (phat' t) t := by
      intro t ht
      have hp_t := hadj.2 t (Set.Ioo_subset_Icc_self ht.1)
      have hpair : HasDerivAt (fun s ↦ (p s, (1 : ℝ)))
          (WithLp.toLp 2 (-((A t)ᵀ *ᵥ (p t).ofLp)), (0 : ℝ)) t :=
        hp_t.prodMk (hasDerivAt_const t (1 : ℝ))
      exact (toLpCLM.hasFDerivAt (x := (p t, (1 : ℝ)))).comp_hasDerivAt t hpair
    have hphat'_int : IntervalIntegrable phat' MeasureTheory.volume 0 tf := by
      have hp'_cont : ContinuousOn (fun t ↦ WithLp.toLp 2 (-((A t)ᵀ *ᵥ (p t).ofLp)))
          (Set.Icc (0 : ℝ) tf) := by
        let toLpN : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap.toContinuousLinearMap
        refine toLpN.continuous.comp_continuousOn (continuousOn_pi.mpr fun i ↦ ?_)
        simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        refine (continuousOn_finsetSum _ fun j _ ↦ ?_).neg
        have hAji : ContinuousOn (fun t ↦ A t j i) (Set.Icc (0 : ℝ) tf) :=
          (continuous_apply i).comp_continuousOn ((continuous_apply j).comp_continuousOn hA_cont)
        have hpj : ContinuousOn (fun t ↦ (p t) j) (Set.Icc (0 : ℝ) tf) :=
          (PiLp.continuous_apply 2 _ j).comp_continuousOn hadj.1
        exact hAji.mul hpj
      exact (toLpCLM.continuous.comp_continuousOn
        (hp'_cont.prodMk continuousOn_const)).intervalIntegrable_of_Icc htf
    let xDiff : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := fun t ↦
      WithLp.toLp 2 (x t, xc t) - WithLp.toLp 2 (xStar t, xcStar t)
    let fDiff : ℝ → WithLp 2 (EuclideanSpace ℝ (Fin n) × ℝ) := fun t ↦
      augmentedDrift A B t (WithLp.toLp 2 (x t, xc t)) (u t, μ t) -
        augmentedDrift A B t (WithLp.toLp 2 (xStar t, xcStar t)) (uStar t, μStar t)
    have hdxDiff : ∀ t ∈ Set.Ioo (0 : ℝ) tf \ ((Fx_c ∪ Fx : Finset ℝ) : Set ℝ),
        HasDerivAt xDiff (fDiff t) t := by
      intro t ht
      have ht1 : t ∉ (Fx_c : Set ℝ) :=
        fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left Fx h))
      have ht2 : t ∉ (Fx : Set ℝ) :=
        fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right Fx_c h))
      exact (hdx_c t ⟨ht.1, ht1⟩).sub (hdx_aug t ⟨ht.1, ht2⟩)
    have hibp := intervalIntegral.integral_inner_add_eq_sub_of_hasDerivAt_off_finset
      htf (hx_cont_c.sub hx_cont_aug) hphat_cont (hf_int_c.sub hf_int_aug) hphat'_int
      hdxDiff hphat_deriv
    change ∫ t in (0 : ℝ)..tf, (inner ℝ (phat t) (fDiff t) + inner ℝ (phat' t) (xDiff t)) =
      inner ℝ (phat tf) (xDiff tf) - inner ℝ (phat 0) (xDiff 0) at hibp
    have hxDiff0 : xDiff 0 = 0 := by
      dsimp only [xDiff]
      rw [hx0_c, hx0_aug, sub_self]
    rw [hxDiff0, inner_zero_right, sub_zero] at hibp
    have hint_ibp := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn
      htf (hx_cont_c.sub hx_cont_aug) hphat_cont (hf_int_c.sub hf_int_aug) hphat'_int
    have hnonneg : (0 : ℝ) ≤
        ∫ t in (0 : ℝ)..tf, (inner ℝ (phat t) (fDiff t) + inner ℝ (phat' t) (xDiff t)) := by
      have hzero_int : (0 : ℝ) = ∫ _ in (0 : ℝ)..tf, (0 : ℝ) :=
        intervalIntegral.integral_zero.symm
      refine hzero_int.trans_le (intervalIntegral.integral_mono_on_of_le_Ioo htf
        intervalIntegrable_const hint_ibp fun t ht ↦ ?_)
      have hmin_t := hmin t ht (huhat_mem_c t (Set.Ioo_subset_Icc_self ht))
      dsimp only [Set.mem_ofPred_eq] at hmin_t
      rw [mayerHamiltonian_split, mayerHamiltonian_split] at hmin_t
      have h_eq1 : inner ℝ (phat t)
          (augmentedDrift A B t (WithLp.toLp 2 (x t, xc t)) (u t, μ t)) =
          inner ℝ (p t) (WithLp.toLp 2 (A t *ᵥ (x t).ofLp)) +
            (inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ (u t).ofLp)) + 1 * μ t) := by
        simpa [phat, mayerHamiltonian_split] using
          (mayerHamiltonian_split A B t (x t) (xc t) (p t) 1 (u t) (μ t))
      have h_eq2 : inner ℝ (phat t)
          (augmentedDrift A B t (WithLp.toLp 2 (xStar t, xcStar t)) (uStar t, μStar t)) =
          inner ℝ (p t) (WithLp.toLp 2 (A t *ᵥ (xStar t).ofLp)) +
            (inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ (uStar t).ofLp)) + 1 * μStar t) := by
        simpa [phat, mayerHamiltonian_split] using
          (mayerHamiltonian_split A B t (xStar t) (xcStar t) (p t) 1 (uStar t) (μStar t))
      have h_adj : inner ℝ (phat' t) (xDiff t) =
          -(inner ℝ (p t) (WithLp.toLp 2 (A t *ᵥ (x t).ofLp)) -
            inner ℝ (p t) (WithLp.toLp 2 (A t *ᵥ (xStar t).ofLp))) := by
        dsimp only [phat', xDiff]
        simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub,
          Prod.fst_sub, Prod.snd_sub, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial, Pi.neg_apply, Matrix.mulVec, dotProduct,
          Matrix.transpose_apply, mul_zero, add_zero]
        rw [neg_sub, ← Finset.sum_sub_distrib]
        conv_rhs =>
          arg 2; ext i
          rw [← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [Pi.sub_apply]
        ring
      have h_sub : inner ℝ (phat t) (fDiff t) =
          inner ℝ (phat t) (augmentedDrift A B t (WithLp.toLp 2 (x t, xc t)) (u t, μ t)) -
          inner ℝ (phat t)
            (augmentedDrift A B t (WithLp.toLp 2 (xStar t, xcStar t)) (uStar t, μStar t)) :=
        inner_sub_right _ _ _
      set a1 : ℝ := inner ℝ (p t) (WithLp.toLp 2 (A t *ᵥ (x t).ofLp))
      set a2 : ℝ := inner ℝ (p t) (WithLp.toLp 2 (A t *ᵥ (xStar t).ofLp))
      set b1 : ℝ := inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ (u t).ofLp))
      set b2 : ℝ := inner ℝ (p t) (WithLp.toLp 2 (B t *ᵥ (uStar t).ofLp))
      linarith only [hmin_t, h_eq1, h_eq2, h_adj, h_sub]
    rw [hibp] at hnonneg
    have hterm_inner : inner ℝ (phat tf) (xDiff tf) = xc tf - xcStar tf := by
      dsimp only [phat, xDiff]
      simp only [WithLp.prod_inner_apply, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
        hxf_c, hxf, sub_self, inner_zero_right, RCLike.inner_apply, conj_trivial,
        mul_one, zero_add]
    linarith only [hnonneg, hterm_inner]
  have hopt_mayer_feas : IsMayerMicpOptimal A B Uset hU ψ tf x₀ xf xStar xcStar uFeas
      (fun t ↦ ψ (uFeas t)) := by
    refine ⟨hadm_mayer_feas, fun x xc u μ hcomp ↦ ?_⟩
    exact hopt_cp.2 x xc u μ (isMayerCpAdmissible_of_isMayerMicpAdmissible hcomp)
  have hopt_lag_feas : IsLagrangeMicpOptimal A B Uset ψ tf x₀ xf xStar uFeas := by
    refine ⟨hadm_lag_feas, fun x u hcomp ↦ ?_⟩
    obtain ⟨hcomp_mayer, hcomp_cost⟩ :=
      isMayerMicpAdmissible_of_isLagrangeMicpAdmissible hU hψ_cont htf hcomp
    have hopt_m := hopt_mayer_feas.2 x (fun t ↦ ∫ s in (0 : ℝ)..t, ψ (u s))
      u (fun t ↦ ψ (u t)) hcomp_mayer
    linarith [hopt_m, hcomp_cost, hcost_eq]
  exact ⟨S, uFeas, huFeas_pw, fun t ht ↦ (huFeas_mem t ht).1, hagree, hadm_lag_feas,
    hadm_mayer_feas, hcost_eq, hopt_cp, hopt_mayer_feas, hopt_lag_feas⟩

/-- Pointwise Lagrange-Hamiltonian optimality corollary of Theorem 1 (`thm:CP_for_MICP`): under
the hypotheses of `cp_for_micp_pontryagin`, the discrete control $u_{\mathrm{feas}}(t) \in
\mathcal{U}$ minimizes the Lagrange Hamiltonian $H_1(t, x^*(t), \cdot, p(t))$ over $\mathcal{U}$
at every $t \in (0, t_f) \setminus (S \cup \{0, t_f\})$. -/
theorem cp_for_micp_pointwise_hamiltonian_min {n m : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} {B : ℝ → Matrix (Fin n) (Fin m) ℝ}
    {tf : ℝ} (htf : 0 ≤ tf)
    (hA_cont : ContinuousOn A (Set.Icc (0 : ℝ) tf))
    (hB_cont : ContinuousOn B (Set.Icc (0 : ℝ) tf))
    {Uset : Finset (EuclideanSpace ℝ (Fin m))} (hU : Uset.Nonempty)
    {ψ : EuclideanSpace ℝ (Fin m) → ℝ} (hψ_poly : IsPolyhedralConvexFun ψ)
    (hlower : ∀ u ∈ convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m))),
      minCost Uset hU ψ ≤ ψ u)
    (hnorm : IsLagrangeStronglyNormal A B ψ tf
      (convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m)))))
    (hA1 : AssumptionA1 Uset hU ψ)
    {x₀ xf : EuclideanSpace ℝ (Fin n)}
    {xStar : ℝ → EuclideanSpace ℝ (Fin n)} {xcStar : ℝ → ℝ}
    {uStar : ℝ → EuclideanSpace ℝ (Fin m)} {μStar : ℝ → ℝ}
    (hadm_cp : IsMayerCpAdmissible A B Uset hU ψ tf x₀ xf xStar xcStar uStar μStar)
    {p : ℝ → EuclideanSpace ℝ (Fin n)} (hadj : IsLtvAdjoint A tf p) (hp0 : p 0 ≠ 0)
    (hmin : ∀ t ∈ Set.Ioo (0 : ℝ) tf,
      IsMinOn (fun uhat ↦
          mayerHamiltonian A B t (WithLp.toLp 2 (xStar t, xcStar t))
            (WithLp.toLp 2 (p t, (1 : ℝ))) uhat)
        (relaxedAugmentedSet Uset hU ψ) (uStar t, μStar t)) :
    ∃ (S : Finset ℝ) (uFeas : ℝ → EuclideanSpace ℝ (Fin m)),
      (∀ t ∈ Set.Icc (0 : ℝ) tf, uFeas t ∈ Uset) ∧
      ∀ t ∈ Set.Ioo (0 : ℝ) tf \ ((S ∪ {0, tf} : Finset ℝ) : Set ℝ),
        IsMinOn (fun u ↦ lagrangeHamiltonian A B ψ t (xStar t) (p t) u)
          (Uset : Set (EuclideanSpace ℝ (Fin m))) (uFeas t) := by
  obtain ⟨S, uFeas, _, hmem, hagree, _, _, _, _, _, _⟩ :=
    cp_for_micp_pontryagin htf hA_cont hB_cont hU hψ_poly hlower hnorm hA1
      hadm_cp hadj hp0 hmin
  refine ⟨S, uFeas, hmem, fun t ht ↦ ?_⟩
  have ht_cc : t ∈ Set.Icc (0 : ℝ) tf \ ((S ∪ {0, tf} : Finset ℝ) : Set ℝ) :=
    ⟨Set.Ioo_subset_Icc_self ht.1, ht.2⟩
  obtain ⟨hu_eq, hμ_eq⟩ := hagree t ht_cc
  have hmin_t := hmin t ht.1
  rw [hu_eq, hμ_eq] at hmin_t
  have hmin_conv :=
    (min_mayerHamiltonian_relaxed_iff A B Uset hU hψ_poly.convexOn hlower
      t (xStar t) (p t) (xcStar t) (uFeas t)).mpr hmin_t
  exact fun u hu ↦ hmin_conv (subset_convexHull ℝ (Uset : Set (EuclideanSpace ℝ (Fin m))) hu)

end LosslessConvexificationMain

end Papers.arxiv_2511_07711

