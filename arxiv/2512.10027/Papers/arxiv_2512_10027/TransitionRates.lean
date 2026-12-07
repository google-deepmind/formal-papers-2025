module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassin Bahid, Eduardo Corona, Nancy
   Rodriguez, "A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social
   Phenomena", arXiv:2512.10027 (v1), https://arxiv.org/abs/2512.10027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Kernel.Basic

/-!
# Dirac Transition Kernels, Sample Social Transition Families, and Collocation Gain Reduction

This module formalizes the measure-theoretic transition rate kernels, parametric social interaction
transition families, and one-dimensional collocation coefficient reductions under standard Lean
axioms for Yassin Bahid, Eduardo Corona, and Nancy Rodriguez, *"A Mass Preserving Numerical Scheme
for Kinetic Equations that Model Social Phenomena"* (`arXiv:2512.10027v1`).

## Main declarations

* `Papers.«arxiv-2512.10027».diracTransitionMeasure`,
  `Papers.«arxiv-2512.10027».diracTransitionKernel`, and
  `Papers.«arxiv-2512.10027».routedDiracMeasure`: Dirac delta transition measures and deterministic
  Markov kernels $T_{ij}^k(x, y, \cdot) = \delta_{\phi(x, y)}$, together with multi-subsystem
  routed transition measures.
* `Papers.«arxiv-2512.10027».integral_diracTransitionMeasure_eq_ite`,
  `Papers.«arxiv-2512.10027».forall_integral_diracTransitionMeasure_eq_one_iff`, and
  `Papers.«arxiv-2512.10027».forall_sum_integral_routedDiracMeasure_eq_one_iff`: set-integral
  indicator evaluation and necessary and sufficient image-inclusion criteria for unit transition
  mass conservation on single and routed multi-subsystem domains.
* `Papers.«arxiv-2512.10027».phiLeft`, `Papers.«arxiv-2512.10027».phiRight`,
  `Papers.«arxiv-2512.10027».phiAway`, and `Papers.«arxiv-2512.10027».phiToward`: the four
  representative bilinear and piecewise-bilinear social transition functions, their mirror
  duality, joint measurability, monotonicity and threshold-contraction laws, and exact
  unit-interval and sub-interval domain-invariance equivalences.
* `Papers.«arxiv-2512.10027».phiLeftGradNormSq`,
  `Papers.«arxiv-2512.10027».setIntegral_phiLeft_pullback`,
  `Papers.«arxiv-2512.10027».repairedPhiLeftGainCoeff`, and
  `Papers.«arxiv-2512.10027».paperUnweightedPhiLeftGainCoeff`: Euclidean gradient norm of
  $\phi_L(x, y) = x - \gamma x y$, exact Fubini and Jacobian change-of-variables reduction of the
  two-dimensional gain functional with weight $(1 - \gamma y)^{-1}$, and comparison against the
  unweighted collocation integral.
* `Papers.«arxiv-2512.10027».integral_repairedPhiLeftGainCoeff_const_one` and
  `Papers.«arxiv-2512.10027».integral_paperUnweightedPhiLeftGainCoeff_const_eq`: unit-mass
  preservation of the Jacobian-weighted gain kernel versus the strict mass deficit $1 - \gamma / 2$
  of the unweighted expression for constant unit encounter rate and degree-$0$ Lagrange basis.

## Source correspondence

* Section 2.3, condition Equation (2) —
  `forall_sum_integral_routedDiracMeasure_eq_one_iff`,
  `forall_sum_integral_routedDiracMeasure_eq_one_iff_mapsTo`.
* Section 3, Proposition 1 —
  `integral_diracTransitionMeasure_eq_ite`, `measureReal_diracTransitionMeasure_eq_ite`,
  `integral_diracTransitionKernel_eq_ite`, `forall_integral_diracTransitionMeasure_eq_one_iff`,
  `forall_integral_diracTransitionMeasure_eq_one_iff_mapsTo`,
  `forall_integral_diracTransitionKernel_eq_one_iff`.
* Section 3.1 and Table 1 — `phiLeft`, `phiRight`, `phiAway`, `phiToward`,
  `image_phiLeft_unitSquare_subset_iff`, `image_phiRight_unitSquare_subset_iff`,
  `image_phiAway_unitSquare_subset_of_mem_Icc`, `image_phiAway_unitSquare_subset_iff`,
  `forall_image_phiAway_unitSquare_subset_iff`,
  `image_phiToward_unitSquare_subset_of_mem_Icc`, `image_phiToward_unitSquare_subset_iff`,
  `image_phiToward_subintervals_subset_iff`, `forall_image_phiToward_unitSquare_subset_iff`,
  `forall_integral_phiLeft_eq_one_iff`, `forall_integral_phiRight_eq_one_iff`,
  `forall_integral_phiAway_eq_one_iff`, `forall_integral_phiToward_eq_one_iff`.
* Appendix G — `phiLeftGradNormSq`, `hasFDerivAt_phiLeft`,
  `phiLeftGradNormSq_ne_paperFormula`, `setIntegral_phiLeft_pullback`,
  `setIntegral_phiLeft_pullback_continuousOn`, `repairedPhiLeftGainCoeff`,
  `repairedPhiLeftLagrangeGainCoeff`, `paperUnweightedPhiLeftGainCoeff`,
  `integral_repairedPhiLeftGainCoeff_const_one`,
  `integral_repairedPhiLeftLagrangeGainCoeff_singleton`,
  `integral_paperUnweightedPhiLeftGainCoeff_const_eq`,
  `integral_paperUnweightedPhiLeftGainCoeff_const_ne_one`,
  `integral_paperUnweightedPhiLeftGainCoeff_half_eq`.

## Domain and Convention Notes

* Section 3.1 prose vs. Table 1: in the prose headers of Examples 3 and 4
  (lines 333 and 344), the symbols $\phi_T$ and $\phi_A$ are transposed relative to Table 1,
  Figures 3–4, Section 5, and Appendix B, and Example 4 (line 354) prints
  $\phi_A(1, y) = \gamma(1 - a)(1 - y)$ at $x = 1 > a$, whereas Example 4's displayed attractive
  branch $x - \gamma(x - a)y$ gives $1 - \gamma(1 - a)y$ (`phiToward_one_of_lt`) and the repulsive
  branch $x + \gamma(1 - x)(1 - y)$ gives $1$ (`phiAway_one_left_of_lt`). Following Table 1,
  Section 5, and Appendix B, `phiAway` denotes the repulsive away-from-$a$ rule and `phiToward`
  denotes the attractive toward-$a$ rule.
* Appendix G: in the worked example $\phi_L(x, y) = x - \gamma x y$,
  the display writes $|\nabla(x - \gamma x y - u)| = \sqrt{(x - \gamma)^2 + \gamma^2}$ instead of
  $\sqrt{(1 - \gamma y)^2 + (-\gamma x)^2}$ (`phiLeftGradNormSq_ne_paperFormula`) and omits the
  horizontal Jacobian factor $(1 - \gamma y)^{-1}$ when parameterizing the level set
  $x = x_j / (1 - \gamma y)$ by $y \in [0, \min(1, (1 - x_j)/\gamma)]$. Theorem
  `setIntegral_phiLeft_pullback` proves the repaired reduction carrying $(1 - \gamma y)^{-1}$, and
  `integral_paperUnweightedPhiLeftGainCoeff_const_ne_one` (with specialization at $\gamma = 1/2$ in
  `integral_paperUnweightedPhiLeftGainCoeff_half_eq`) shows that omitting $(1 - \gamma y)^{-1}$
  yields total mass $1 - \gamma / 2 \neq 1$ for constant unit encounter rate and degree-$0$
  Lagrange basis $B_0 \equiv 1$ on $[0, 1]$.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped Polynomial

namespace Papers.arxiv_2512_10027

/-! ### 1. Dirac Transition Measures, Deterministic Kernels, and Mass Conservation -/

section DiracTransition

/-- The Dirac transition measure $\delta_{\phi(x, y)}$ on $\mathbb{R}$ centered at the
post-interaction microstate $\phi(x, y)$ resulting from an agent at $x$ interacting with an
agent at $y$. -/
noncomputable def diracTransitionMeasure (φ : ℝ → ℝ → ℝ) (x y : ℝ) : Measure ℝ :=
  Measure.dirac (φ x y)

lemma diracTransitionMeasure_def (φ : ℝ → ℝ → ℝ) (x y : ℝ) :
    diracTransitionMeasure φ x y = Measure.dirac (φ x y) := by rfl

/-- The Dirac transition measure $\delta_{\phi(x, y)}$ is a probability measure on $\mathbb{R}$. -/
instance instIsProbabilityMeasureDiracTransitionMeasure (φ : ℝ → ℝ → ℝ) (x y : ℝ) :
    IsProbabilityMeasure (diracTransitionMeasure φ x y) := by
  rw [diracTransitionMeasure_def]; infer_instance

/-- Deterministic Markov transition kernel $(x, y) \mapsto \delta_{\phi(x, y)}$ associated to a
jointly measurable binary transition map $\phi : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$. -/
noncomputable def diracTransitionKernel (φ : ℝ → ℝ → ℝ)
    (hφ : Measurable (Function.uncurry φ)) : Kernel (ℝ × ℝ) ℝ :=
  Kernel.deterministic (Function.uncurry φ) hφ

lemma diracTransitionKernel_def (φ : ℝ → ℝ → ℝ) (hφ : Measurable (Function.uncurry φ)) :
    diracTransitionKernel φ hφ = Kernel.deterministic (Function.uncurry φ) hφ := by rfl

/-- `diracTransitionKernel φ hφ` is a Markov kernel from $\mathbb{R} \times \mathbb{R}$ to
$\mathbb{R}$. -/
instance instIsMarkovKernelDiracTransitionKernel (φ : ℝ → ℝ → ℝ)
    (hφ : Measurable (Function.uncurry φ)) :
    IsMarkovKernel (diracTransitionKernel φ hφ) := by
  rw [diracTransitionKernel_def]; infer_instance

@[simp]
lemma diracTransitionKernel_apply (φ : ℝ → ℝ → ℝ) (hφ : Measurable (Function.uncurry φ))
    (p : ℝ × ℝ) : diracTransitionKernel φ hφ p = diracTransitionMeasure φ p.1 p.2 := by rfl

@[simp]
lemma integral_diracTransitionMeasure (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (x y : ℝ) :
    ∫ u, ψ u ∂(diracTransitionMeasure φ x y) = ψ (φ x y) := by
  rw [diracTransitionMeasure_def, integral_dirac]

/-- Set integral of a test function $\psi$ over a domain $D_k$ against the Dirac transition
measure $\delta_{\phi(x, y)}$. -/
lemma setIntegral_diracTransitionMeasure (φ : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ) (Dk : Set ℝ) (x y : ℝ)
    [Decidable (φ x y ∈ Dk)] :
    ∫ u in Dk, ψ u ∂(diracTransitionMeasure φ x y) = if φ x y ∈ Dk then ψ (φ x y) else 0 := by
  rw [diracTransitionMeasure_def, setIntegral_dirac]

/-- Set integral of a test function $\psi$ over $D_k$ against the deterministic Markov kernel
`diracTransitionKernel φ hφ` at $(x, y)$. -/
lemma setIntegral_diracTransitionKernel {φ : ℝ → ℝ → ℝ} (hφ : Measurable (Function.uncurry φ))
    (ψ : ℝ → ℝ) (Dk : Set ℝ) (x y : ℝ) [Decidable (φ x y ∈ Dk)] :
    ∫ u in Dk, ψ u ∂(diracTransitionKernel φ hφ (x, y)) =
      if φ x y ∈ Dk then ψ (φ x y) else 0 := by
  rw [diracTransitionKernel_apply, setIntegral_diracTransitionMeasure]

/-- Real-valued measure assigned to a measurable target microstate domain $D_k$ by the Dirac
transition measure $\delta_{\phi(x, y)}$. -/
theorem measureReal_diracTransitionMeasure_eq_ite {Dk : Set ℝ} (φ : ℝ → ℝ → ℝ)
    (hDk : MeasurableSet Dk) (x y : ℝ) [Decidable (φ x y ∈ Dk)] :
    (diracTransitionMeasure φ x y).real Dk = if φ x y ∈ Dk then 1 else 0 := by
  classical
  rw [diracTransitionMeasure_def, measureReal_def, Measure.dirac_apply' _ hDk]
  by_cases hmem : φ x y ∈ Dk <;> simp [hmem]

/-- Integrating the unit density over a measurable target domain $D_k$ against the Dirac transition
measure $\delta_{\phi(x, y)}$ yields $1$ when $\phi(x, y) \in D_k$ and $0$ otherwise. -/
theorem integral_diracTransitionMeasure_eq_ite {Dk : Set ℝ} (φ : ℝ → ℝ → ℝ)
    (hDk : MeasurableSet Dk) (x y : ℝ) [Decidable (φ x y ∈ Dk)] :
    ∫ _u in Dk, (1 : ℝ) ∂(diracTransitionMeasure φ x y) = if φ x y ∈ Dk then 1 else 0 := by
  rw [diracTransitionMeasure_def, setIntegral_dirac' stronglyMeasurable_const _ hDk]

/-- Integrating the unit density over a measurable target domain $D_k$ against the deterministic
Markov kernel `diracTransitionKernel φ hφ` at $(x, y)$ yields $1$ when $\phi(x, y) \in D_k$ and
$0$ otherwise. -/
theorem integral_diracTransitionKernel_eq_ite {Dk : Set ℝ} {φ : ℝ → ℝ → ℝ}
    (hDk : MeasurableSet Dk) (hφ : Measurable (Function.uncurry φ)) (x y : ℝ)
    [Decidable (φ x y ∈ Dk)] :
    ∫ _u in Dk, (1 : ℝ) ∂(diracTransitionKernel φ hφ (x, y)) =
      if φ x y ∈ Dk then 1 else 0 := by
  rw [diracTransitionKernel_apply, integral_diracTransitionMeasure_eq_ite φ hDk x y]

/-- Necessary and sufficient condition for a Dirac transition measure $\delta_{\phi(x, y)}$ to
place unit mass in a measurable set $D_k$ for all $(x, y) \in D_i \times D_j$: the image
$\phi(D_i \times D_j)$ must be contained in $D_k$. -/
theorem forall_integral_diracTransitionMeasure_eq_one_iff {Di Dj Dk : Set ℝ} {φ : ℝ → ℝ → ℝ}
    (hDk : MeasurableSet Dk) :
    (∀ x ∈ Di, ∀ y ∈ Dj, ∫ _u in Dk, (1 : ℝ) ∂(diracTransitionMeasure φ x y) = 1) ↔
      Function.uncurry φ '' (Di ×ˢ Dj) ⊆ Dk := by
  classical
  constructor
  · rintro h _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    dsimp only [Function.uncurry]
    have hxy := h x hx y hy
    rw [integral_diracTransitionMeasure_eq_ite φ hDk x y] at hxy
    by_contra hnot
    rw [ite_eq_right hnot] at hxy
    exact zero_ne_one hxy
  · intro hsub x hx y hy
    rw [integral_diracTransitionMeasure_eq_ite φ hDk x y]
    exact ite_eq_left (hsub ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

/-- Reformulation of `forall_integral_diracTransitionMeasure_eq_one_iff` in terms of `Set.MapsTo`
on the product microstate domain $D_i \times D_j$. -/
theorem forall_integral_diracTransitionMeasure_eq_one_iff_mapsTo {Di Dj Dk : Set ℝ}
    {φ : ℝ → ℝ → ℝ} (hDk : MeasurableSet Dk) :
    (∀ x ∈ Di, ∀ y ∈ Dj, ∫ _u in Dk, (1 : ℝ) ∂(diracTransitionMeasure φ x y) = 1) ↔
      MapsTo (Function.uncurry φ) (Di ×ˢ Dj) Dk := by
  rw [forall_integral_diracTransitionMeasure_eq_one_iff hDk, mapsTo_iff_image_subset]

/-- Necessary and sufficient condition for the deterministic Markov transition kernel
`diracTransitionKernel φ hφ` to preserve unit mass from $D_i \times D_j$ into a measurable domain
$D_k$. -/
theorem forall_integral_diracTransitionKernel_eq_one_iff {Di Dj Dk : Set ℝ} {φ : ℝ → ℝ → ℝ}
    (hDk : MeasurableSet Dk) (hφ : Measurable (Function.uncurry φ)) :
    (∀ x ∈ Di, ∀ y ∈ Dj, ∫ _u in Dk, (1 : ℝ) ∂(diracTransitionKernel φ hφ (x, y)) = 1) ↔
      Function.uncurry φ '' (Di ×ˢ Dj) ⊆ Dk := by
  simp_rw [diracTransitionKernel_apply]
  exact forall_integral_diracTransitionMeasure_eq_one_iff hDk

/-- Multi-subsystem routed Dirac transition measure $T_{hk}^i(x, y, \cdot)$, equal to
$\delta_{\phi_{hk}(x, y)}$ when $i$ is the designated target subsystem $\mathrm{target}(h, k)$
and the zero measure otherwise. -/
noncomputable def routedDiracMeasure {n : ℕ} (target : Fin n → Fin n → Fin n)
    (φ : Fin n → Fin n → ℝ → ℝ → ℝ) (h k i : Fin n) (x y : ℝ) : Measure ℝ :=
  if i = target h k then diracTransitionMeasure (φ h k) x y else 0

lemma routedDiracMeasure_def {n : ℕ} (target : Fin n → Fin n → Fin n)
    (φ : Fin n → Fin n → ℝ → ℝ → ℝ) (h k i : Fin n) (x y : ℝ) :
    routedDiracMeasure target φ h k i x y =
      if i = target h k then diracTransitionMeasure (φ h k) x y else 0 := by rfl

@[simp]
lemma routedDiracMeasure_eq_self {n : ℕ} (target : Fin n → Fin n → Fin n)
    (φ : Fin n → Fin n → ℝ → ℝ → ℝ) (h k : Fin n) (x y : ℝ) :
    routedDiracMeasure target φ h k (target h k) x y = diracTransitionMeasure (φ h k) x y := by
  rw [routedDiracMeasure_def, ite_eq_left rfl]

lemma routedDiracMeasure_eq_zero_of_ne {n : ℕ} (target : Fin n → Fin n → Fin n)
    (φ : Fin n → Fin n → ℝ → ℝ → ℝ) {h k i : Fin n} (hi : i ≠ target h k) (x y : ℝ) :
    routedDiracMeasure target φ h k i x y = 0 := by
  rw [routedDiracMeasure_def, ite_eq_right hi]

/-- Summed transition mass of a routed Dirac measure family across all $n$ subsystems reduces to
the single target-subsystem Dirac integral. -/
lemma sum_integral_routedDiracMeasure {n : ℕ} (D : Fin n → Set ℝ)
    (target : Fin n → Fin n → Fin n) (φ : Fin n → Fin n → ℝ → ℝ → ℝ)
    (h k : Fin n) (x y : ℝ) :
    (∑ i : Fin n, ∫ _u in D i, (1 : ℝ) ∂(routedDiracMeasure target φ h k i x y)) =
      ∫ _u in D (target h k), (1 : ℝ) ∂(diracTransitionMeasure (φ h k) x y) := by
  rw [Finset.sum_eq_single (target h k)]
  · rw [routedDiracMeasure_eq_self]
  · intro i _ hi
    rw [routedDiracMeasure_eq_zero_of_ne target φ hi, Measure.restrict_zero, integral_zero_measure]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ (target h k)))

/-- Multi-subsystem mass-conservation characterization: a routed Dirac transition family on
measurable domains $\{D_i\}$ satisfies $\sum_{i} \int_{D_i} T_{hk}^i(x, y, u)\,du = 1$ for all
$h, k$ and $(x, y) \in D_h \times D_k$ if and only if each transition map $\phi_{hk}$ sends
$D_h \times D_k$ into $D_{\mathrm{target}(h,k)}$. -/
theorem forall_sum_integral_routedDiracMeasure_eq_one_iff {n : ℕ} {D : Fin n → Set ℝ}
    (hD : ∀ i, MeasurableSet (D i)) (target : Fin n → Fin n → Fin n)
    (φ : Fin n → Fin n → ℝ → ℝ → ℝ) :
    (∀ h k : Fin n, ∀ x ∈ D h, ∀ y ∈ D k,
      (∑ i : Fin n, ∫ _u in D i, (1 : ℝ) ∂(routedDiracMeasure target φ h k i x y)) = 1) ↔
      ∀ h k : Fin n, Function.uncurry (φ h k) '' (D h ×ˢ D k) ⊆ D (target h k) := by
  refine forall₂_congr fun h k ↦ ?_
  simp_rw [sum_integral_routedDiracMeasure]
  exact forall_integral_diracTransitionMeasure_eq_one_iff (hD (target h k))

/-- `Set.MapsTo` reformulation of `forall_sum_integral_routedDiracMeasure_eq_one_iff`. -/
theorem forall_sum_integral_routedDiracMeasure_eq_one_iff_mapsTo {n : ℕ} {D : Fin n → Set ℝ}
    (hD : ∀ i, MeasurableSet (D i)) (target : Fin n → Fin n → Fin n)
    (φ : Fin n → Fin n → ℝ → ℝ → ℝ) :
    (∀ h k : Fin n, ∀ x ∈ D h, ∀ y ∈ D k,
      (∑ i : Fin n, ∫ _u in D i, (1 : ℝ) ∂(routedDiracMeasure target φ h k i x y)) = 1) ↔
      ∀ h k : Fin n, MapsTo (Function.uncurry (φ h k)) (D h ×ˢ D k) (D (target h k)) := by
  rw [forall_sum_integral_routedDiracMeasure_eq_one_iff hD target φ]
  simp_rw [mapsTo_iff_image_subset]

end DiracTransition

/-! ### 2. Four Representative Social Transition Function Families -/

section SampleTransitionFamilies

/-- Lowering ("Left") bilinear social transition function $\phi_L(x, y) = x - \gamma x y$. -/
def phiLeft (γ x y : ℝ) : ℝ := x - γ * x * y

/-- Reinforcing ("Right") bilinear social transition function
$\phi_R(x, y) = x + \gamma (1 - x)(1 - y)$. -/
def phiRight (γ x y : ℝ) : ℝ := x + γ * (1 - x) * (1 - y)

/-- Repulsive threshold ("Away") piecewise-bilinear social transition function $\phi_A$, equal to
$x - \gamma x y$ for $x \le a$ and $x + \gamma (1 - x)(1 - y)$ for $x > a$. -/
noncomputable def phiAway (γ a x y : ℝ) : ℝ :=
  if x ≤ a then x - γ * x * y else x + γ * (1 - x) * (1 - y)

/-- Attractive threshold ("Toward") piecewise-bilinear social transition function $\phi_T$, equal
to $x - \gamma (x - a) y$ for $x > a$ and $x + \gamma (a - x)(1 - y)$ for $x \le a$. -/
noncomputable def phiToward (γ a x y : ℝ) : ℝ :=
  if a < x then x - γ * (x - a) * y else x + γ * (a - x) * (1 - y)

lemma phiLeft_def (γ x y : ℝ) : phiLeft γ x y = x - γ * x * y := by rfl

lemma phiRight_def (γ x y : ℝ) : phiRight γ x y = x + γ * (1 - x) * (1 - y) := by rfl

lemma phiAway_def (γ a x y : ℝ) :
    phiAway γ a x y = if x ≤ a then x - γ * x * y else x + γ * (1 - x) * (1 - y) := by rfl

lemma phiToward_def (γ a x y : ℝ) :
    phiToward γ a x y = if a < x then x - γ * (x - a) * y else x + γ * (a - x) * (1 - y) := by
  rfl

lemma phiLeft_eq_mul (γ x y : ℝ) : phiLeft γ x y = x * (1 - γ * y) := by
  rw [phiLeft_def]; ring

lemma phiAway_of_le {γ a x y : ℝ} (hx : x ≤ a) : phiAway γ a x y = phiLeft γ x y := by
  rw [phiAway_def, ite_eq_left hx, phiLeft_def]

lemma phiAway_of_gt {γ a x y : ℝ} (hx : a < x) : phiAway γ a x y = phiRight γ x y := by
  rw [phiAway_def, ite_eq_right (not_le.mpr hx), phiRight_def]

lemma phiToward_of_gt {γ a x y : ℝ} (hx : a < x) :
    phiToward γ a x y = x - γ * (x - a) * y := by
  rw [phiToward_def, ite_eq_left hx]

lemma phiToward_of_le {γ a x y : ℝ} (hx : x ≤ a) :
    phiToward γ a x y = x + γ * (a - x) * (1 - y) := by
  rw [phiToward_def, ite_eq_right (not_lt.mpr hx)]

@[simp] lemma phiLeft_zero_left (γ y : ℝ) : phiLeft γ 0 y = 0 := by rw [phiLeft_def]; ring
@[simp] lemma phiLeft_zero_right (γ x : ℝ) : phiLeft γ x 0 = x := by rw [phiLeft_def]; ring
@[simp] lemma phiLeft_zero_param (x y : ℝ) : phiLeft 0 x y = x := by rw [phiLeft_def]; ring
@[simp] lemma phiLeft_one_left (γ y : ℝ) : phiLeft γ 1 y = 1 - γ * y := by rw [phiLeft_def]; ring
@[simp] lemma phiRight_one_left (γ y : ℝ) : phiRight γ 1 y = 1 := by rw [phiRight_def]; ring
@[simp] lemma phiRight_one_right (γ x : ℝ) : phiRight γ x 1 = x := by rw [phiRight_def]; ring
@[simp] lemma phiRight_zero_param (x y : ℝ) : phiRight 0 x y = x := by rw [phiRight_def]; ring

@[simp] lemma phiRight_zero_left (γ y : ℝ) : phiRight γ 0 y = γ * (1 - y) := by
  rw [phiRight_def]; ring

@[simp] lemma phiToward_self (γ a y : ℝ) : phiToward γ a a y = a := by
  rw [phiToward_of_le le_rfl]; ring

@[simp] lemma phiToward_zero_param (a x y : ℝ) : phiToward 0 a x y = x := by
  rw [phiToward_def]; split_ifs <;> ring

@[simp] lemma phiAway_zero_param (a x y : ℝ) : phiAway 0 a x y = x := by
  rw [phiAway_def]; split_ifs <;> ring

lemma phiAway_zero_left_of_nonneg {γ a y : ℝ} (ha : 0 ≤ a) : phiAway γ a 0 y = 0 := by
  rw [phiAway_of_le ha, phiLeft_zero_left]

lemma phiAway_one_left_of_lt {γ a y : ℝ} (ha : a < 1) : phiAway γ a 1 y = 1 := by
  rw [phiAway_of_gt ha, phiRight_one_left]

lemma phiToward_zero_left_of_nonneg {γ a y : ℝ} (ha : 0 ≤ a) :
    phiToward γ a 0 y = γ * a * (1 - y) := by
  rw [phiToward_of_le ha]; ring

/-- Evaluating the attractive threshold rule $\phi_T$ at the upper boundary $x = 1 > a$ gives
$1 - \gamma(1 - a)y$. -/
lemma phiToward_one_of_lt {γ a y : ℝ} (ha : a < 1) :
    phiToward γ a 1 y = 1 - γ * (1 - a) * y := by
  rw [phiToward_of_gt ha]

/-- Exact reflection symmetry between the reinforcing ("Right") and lowering ("Left") transition
functions under $(x, y) \mapsto (1 - x, 1 - y)$. -/
theorem one_sub_phiRight_eq_phiLeft (γ x y : ℝ) :
    1 - phiRight γ x y = phiLeft γ (1 - x) (1 - y) := by
  rw [phiRight_def, phiLeft_def]; ring

/-- Equivalent mirror-duality identity expressing `phiRight` in terms of `phiLeft`. -/
theorem phiRight_eq_one_sub_phiLeft (γ x y : ℝ) :
    phiRight γ x y = 1 - phiLeft γ (1 - x) (1 - y) := by
  linarith [one_sub_phiRight_eq_phiLeft γ x y]

/-- Reflection symmetry of `phiToward` around threshold $a \mapsto 1 - a$. -/
theorem one_sub_phiToward_eq_phiToward (γ a x y : ℝ) (hne : x ≠ a) :
    1 - phiToward γ a x y = phiToward γ (1 - a) (1 - x) (1 - y) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [phiToward_of_le hlt.le, phiToward_of_gt (sub_lt_sub_left hlt 1)]; ring
  · rw [phiToward_of_gt hgt, phiToward_of_le (sub_le_sub_left hgt.le 1)]; ring

/-- When the attractive threshold is placed at $a = 0$, `phiToward` coincides with `phiLeft` for
all $x \ge 0$. -/
theorem phiToward_zero_threshold_eq_phiLeft {γ x y : ℝ} (hx : 0 ≤ x) :
    phiToward γ 0 x y = phiLeft γ x y := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · rw [phiToward_self, phiLeft_zero_left]
  · rw [phiToward_of_gt hpos, phiLeft_def]; ring

/-- When the attractive threshold is placed at $a = 1$, `phiToward` coincides with `phiRight` for
all $x \le 1$. -/
theorem phiToward_one_threshold_eq_phiRight {γ x y : ℝ} (hx : x ≤ 1) :
    phiToward γ 1 x y = phiRight γ x y := by
  rw [phiToward_of_le hx, phiRight_def]

lemma continuous_uncurry_phiLeft (γ : ℝ) : Continuous (Function.uncurry (phiLeft γ)) := by
  have h : Function.uncurry (phiLeft γ) = fun p : ℝ × ℝ ↦ p.1 - γ * p.1 * p.2 := rfl
  rw [h]; fun_prop

lemma continuous_uncurry_phiRight (γ : ℝ) : Continuous (Function.uncurry (phiRight γ)) := by
  have h : Function.uncurry (phiRight γ) =
      fun p : ℝ × ℝ ↦ p.1 + γ * (1 - p.1) * (1 - p.2) := rfl
  rw [h]; fun_prop

/-- Joint measurability of `phiLeft γ` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_uncurry_phiLeft (γ : ℝ) : Measurable (Function.uncurry (phiLeft γ)) :=
  (continuous_uncurry_phiLeft γ).measurable

/-- Joint measurability of `phiRight γ` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_uncurry_phiRight (γ : ℝ) : Measurable (Function.uncurry (phiRight γ)) :=
  (continuous_uncurry_phiRight γ).measurable

/-- Joint measurability of the piecewise threshold map `phiAway γ a` on
$\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_uncurry_phiAway (γ a : ℝ) : Measurable (Function.uncurry (phiAway γ a)) :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const)
    (continuous_uncurry_phiLeft γ).measurable (continuous_uncurry_phiRight γ).measurable

lemma continuous_uncurry_phiToward (γ a : ℝ) :
    Continuous (Function.uncurry (phiToward γ a)) := by
  have h : Function.uncurry (phiToward γ a) = fun p : ℝ × ℝ ↦
      if p.1 ≤ a then p.1 + γ * (a - p.1) * (1 - p.2) else p.1 - γ * (p.1 - a) * p.2 := by
    ext ⟨x, y⟩; dsimp only [Function.uncurry]; rw [phiToward_def]
    by_cases hle : x ≤ a
    · rw [ite_eq_right (not_lt.mpr hle), ite_eq_left hle]
    · rw [ite_eq_left (not_le.mp hle), ite_eq_right hle]
  rw [h]
  refine continuous_if_le continuous_fst continuous_const
    (Continuous.continuousOn (by fun_prop)) (Continuous.continuousOn (by fun_prop))
    fun p hpa ↦ by rw [hpa]; ring

/-- Joint measurability of `phiToward γ a` on $\mathbb{R} \times \mathbb{R}$. -/
@[fun_prop]
theorem measurable_uncurry_phiToward (γ a : ℝ) :
    Measurable (Function.uncurry (phiToward γ a)) :=
  (continuous_uncurry_phiToward γ a).measurable

/-- Under $0 \le \gamma$ and $x, y \ge 0$, `phiLeft` never increases the agent's microstate. -/
theorem phiLeft_le_self {γ x y : ℝ} (hγ : 0 ≤ γ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    phiLeft γ x y ≤ x := by
  rw [phiLeft_def]; linarith [mul_nonneg (mul_nonneg hγ hx) hy]

/-- Under $0 \le \gamma \le 1$, $0 \le x$, and $y \le 1$, `phiLeft` preserves nonnegativity. -/
theorem phiLeft_nonneg {γ x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : 0 ≤ x)
    (hy1 : y ≤ 1) : 0 ≤ phiLeft γ x y := by
  rw [phiLeft_eq_mul]
  exact mul_nonneg hx (by linarith [mul_le_of_le_one_right hγ0 hy1])

/-- On the unit square $[0, 1]^2$ with $0 \le \gamma \le 1$, `phiLeft` maps into $[0, 1]$. -/
theorem phiLeft_mem_Icc {γ x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) : phiLeft γ x y ∈ Icc 0 1 :=
  ⟨phiLeft_nonneg hγ0 hγ1 hx.1 hy.2, (phiLeft_le_self hγ0 hx.1 hy.1).trans hx.2⟩

/-- Under $0 \le \gamma$ and $x, y \le 1$, `phiRight` never decreases the agent's microstate. -/
theorem self_le_phiRight {γ x y : ℝ} (hγ : 0 ≤ γ) (hx : x ≤ 1) (hy : y ≤ 1) :
    x ≤ phiRight γ x y := by
  rw [phiRight_def]
  linarith [mul_nonneg (mul_nonneg hγ (sub_nonneg.mpr hx)) (sub_nonneg.mpr hy)]

/-- Under $0 \le \gamma \le 1$, $x \le 1$, and $0 \le y$, `phiRight` stays bounded above by $1$. -/
theorem phiRight_le_one {γ x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) : phiRight γ x y ≤ 1 := by
  have h := phiLeft_nonneg hγ0 hγ1 (sub_nonneg.mpr hx1) (by linarith : 1 - y ≤ 1)
  rw [← one_sub_phiRight_eq_phiLeft] at h; linarith

/-- On the unit square $[0, 1]^2$ with $0 \le \gamma \le 1$, `phiRight` maps into $[0, 1]$. -/
theorem phiRight_mem_Icc {γ x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) : phiRight γ x y ∈ Icc 0 1 :=
  ⟨hx.1.trans (self_le_phiRight hγ0 hx.2 hy.2), phiRight_le_one hγ0 hγ1 hx.2 hy.1⟩

/-- Below or at threshold $a$, `phiAway` pushes microstates downward within $[0, a]$. -/
theorem phiAway_mem_Icc_left_and_le {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hx : x ∈ Icc 0 a) (hy : y ∈ Icc 0 1) :
    phiAway γ a x y ∈ Icc 0 a ∧ phiAway γ a x y ≤ x := by
  rw [phiAway_of_le hx.2]
  have hle : phiLeft γ x y ≤ x := phiLeft_le_self hγ0 hx.1 hy.1
  exact ⟨⟨phiLeft_nonneg hγ0 hγ1 hx.1 hy.2, hle.trans hx.2⟩, hle⟩

/-- Strictly above threshold $a$, `phiAway` pushes microstates upward within $(a, 1]$. -/
theorem phiAway_mem_Ioc_right_and_ge {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hx : x ∈ Ioc a 1) (hy : y ∈ Icc 0 1) :
    phiAway γ a x y ∈ Ioc a 1 ∧ x ≤ phiAway γ a x y := by
  rw [phiAway_of_gt hx.1]
  have hge : x ≤ phiRight γ x y := self_le_phiRight hγ0 hx.2 hy.2
  exact ⟨⟨lt_of_lt_of_le hx.1 hge, phiRight_le_one hγ0 hγ1 hx.2 hy.1⟩, hge⟩

/-- On $[0, 1]^2$ with $0 \le \gamma \le 1$, `phiAway` preserves $[0, 1]$ for every real
threshold $a$. -/
theorem phiAway_mem_Icc {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) : phiAway γ a x y ∈ Icc 0 1 := by
  by_cases hxa : x ≤ a
  · rw [phiAway_of_le hxa]; exact phiLeft_mem_Icc hγ0 hγ1 hx hy
  · rw [phiAway_of_gt (not_le.mp hxa)]; exact phiRight_mem_Icc hγ0 hγ1 hx hy

/-- Below or at threshold $a$, `phiToward` moves microstates upward toward $a$ within $[0, a]$. -/
theorem phiToward_mem_Icc_left_and_ge {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hx : x ∈ Icc 0 a) (hy : y ∈ Icc 0 1) :
    phiToward γ a x y ∈ Icc 0 a ∧ x ≤ phiToward γ a x y := by
  rw [phiToward_of_le hx.2]
  have hge : x ≤ x + γ * (a - x) * (1 - y) := by
    linarith [mul_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hx.2)) (sub_nonneg.mpr hy.2)]
  have hfac : γ * (1 - y) ≤ 1 := (mul_le_of_le_one_right hγ0 (by linarith [hy.1])).trans hγ1
  have hprod : γ * (a - x) * (1 - y) ≤ a - x := by
    calc
      γ * (a - x) * (1 - y) = (γ * (1 - y)) * (a - x) := by ring
      _ ≤ 1 * (a - x) := mul_le_mul_of_nonneg_right hfac (sub_nonneg.mpr hx.2)
      _ = a - x := one_mul _
  exact ⟨⟨hx.1.trans hge, by linarith⟩, hge⟩

/-- Above or at threshold $a$, `phiToward` moves microstates downward toward $a$ within $[a, 1]$. -/
theorem phiToward_mem_Icc_right_and_le {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hx : x ∈ Icc a 1) (hy : y ∈ Icc 0 1) :
    phiToward γ a x y ∈ Icc a 1 ∧ phiToward γ a x y ≤ x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · rw [phiToward_self]; exact ⟨⟨le_rfl, hx.2⟩, le_rfl⟩
  · rw [phiToward_of_gt hgt]
    have hle : x - γ * (x - a) * y ≤ x := by
      linarith [mul_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hgt.le)) hy.1]
    have hfac : γ * y ≤ 1 := (mul_le_of_le_one_right hγ0 hy.2).trans hγ1
    have hprod : γ * (x - a) * y ≤ x - a := by
      calc
        γ * (x - a) * y = (γ * y) * (x - a) := by ring
        _ ≤ 1 * (x - a) := mul_le_mul_of_nonneg_right hfac (sub_nonneg.mpr hgt.le)
        _ = x - a := one_mul _
    exact ⟨⟨by linarith, hle.trans hx.2⟩, hle⟩

/-- When $0 \le \gamma < 1$, `phiToward` strictly preserves $(a, \infty)$ for all $y \in [0, 1]$. -/
theorem phiToward_gt_threshold_of_lt_one {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hx : a < x) (hy : y ∈ Icc 0 1) : a < phiToward γ a x y := by
  rw [phiToward_of_gt hx]
  have hfac : γ * y < 1 := lt_of_le_of_lt (mul_le_of_le_one_right hγ0 hy.2) hγ1
  have hpos : 0 < (1 - γ * y) * (x - a) := mul_pos (sub_pos.mpr hfac) (sub_pos.mpr hx)
  linarith [show x - γ * (x - a) * y - a = (1 - γ * y) * (x - a) by ring]

/-- Distance contraction to the threshold $a$: for $0 \le \gamma \le 1$ and $y \in [0, 1]$,
`phiToward` never increases $|x - a|$. -/
theorem abs_phiToward_sub_le {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hy : y ∈ Icc 0 1) :
    |phiToward γ a x y - a| ≤ |x - a| := by
  by_cases hgt : a < x
  · have hfac0 : 0 ≤ 1 - γ * y := by linarith [(mul_le_of_le_one_right hγ0 hy.2).trans hγ1]
    rw [phiToward_of_gt hgt, show x - γ * (x - a) * y - a = (1 - γ * y) * (x - a) by ring, abs_mul,
      abs_of_nonneg hfac0]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [mul_nonneg hγ0 hy.1])
  · have h1y : 1 - y ≤ 1 := by linarith [hy.1]
    have hfac0 : 0 ≤ 1 - γ * (1 - y) := by linarith [(mul_le_of_le_one_right hγ0 h1y).trans hγ1]
    rw [phiToward_of_le (not_lt.mp hgt),
      show x + γ * (a - x) * (1 - y) - a = (1 - γ * (1 - y)) * (x - a) by ring, abs_mul,
      abs_of_nonneg hfac0]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (by linarith [mul_nonneg hγ0 (sub_nonneg.mpr hy.2)])

/-- On $[0, 1]^2$ with $0 \le \gamma \le 1$ and $a \in [0, 1]$, `phiToward` maps into $[0, 1]$. -/
theorem phiToward_mem_Icc {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (ha : a ∈ Icc 0 1)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : phiToward γ a x y ∈ Icc 0 1 := by
  by_cases hxa : x ≤ a
  · have h := (phiToward_mem_Icc_left_and_ge hγ0 hγ1 ⟨hx.1, hxa⟩ hy).1
    exact ⟨h.1, h.2.trans ha.2⟩
  · have h := (phiToward_mem_Icc_right_and_le hγ0 hγ1 ⟨(not_le.mp hxa).le, hx.2⟩ hy).1
    exact ⟨ha.1.trans h.1, h.2⟩

/-- Necessary and sufficient parameter range for `phiLeft` to map $[0, 1]^2$ into $[0, 1]$. -/
theorem image_phiLeft_unitSquare_subset_iff (γ : ℝ) :
    Function.uncurry (phiLeft γ) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ Icc 0 1 ↔ 0 ≤ γ ∧ γ ≤ 1 := by
  constructor
  · intro hsub
    have h11 : phiLeft γ 1 1 ∈ Icc 0 1 :=
      hsub ⟨(1, 1), ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩, rfl⟩
    rw [phiLeft_one_left, mul_one] at h11
    exact ⟨by linarith [h11.2], by linarith [h11.1]⟩
  · rintro ⟨hγ0, hγ1⟩ _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact phiLeft_mem_Icc hγ0 hγ1 hx hy

/-- Necessary and sufficient parameter range for `phiRight` to map $[0, 1]^2$ into $[0, 1]$. -/
theorem image_phiRight_unitSquare_subset_iff (γ : ℝ) :
    Function.uncurry (phiRight γ) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ Icc 0 1 ↔ 0 ≤ γ ∧ γ ≤ 1 := by
  constructor
  · intro hsub
    have h00 : phiRight γ 0 0 ∈ Icc 0 1 :=
      hsub ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
    rw [phiRight_zero_left, sub_zero, mul_one] at h00
    exact ⟨h00.1, h00.2⟩
  · rintro ⟨hγ0, hγ1⟩ _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact phiRight_mem_Icc hγ0 hγ1 hx hy

/-- Sufficiency of $0 \le \gamma \le 1$ for `phiAway` to preserve $[0, 1]$ for any threshold $a$.
-/
theorem image_phiAway_unitSquare_subset_of_mem_Icc {γ : ℝ} (hγ : γ ∈ Icc 0 1) (a : ℝ) :
    Function.uncurry (phiAway γ a) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ Icc 0 1 := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact phiAway_mem_Icc hγ.1 hγ.2 hx hy

/-- Exact real parameter range for `phiAway` at a fixed interior threshold $a \in (0, 1)$ to map
$[0, 1]^2$ into $[0, 1]$: $\max(1 - a^{-1}, 1 - (1 - a)^{-1}) \le \gamma \le 1$. -/
theorem image_phiAway_unitSquare_subset_iff {γ a : ℝ} (ha : a ∈ Ioo 0 1) :
    Function.uncurry (phiAway γ a) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ Icc 0 1 ↔
      max (1 - a⁻¹) (1 - (1 - a)⁻¹) ≤ γ ∧ γ ≤ 1 := by
  have ha0 : 0 < a := ha.1
  have ha1_pos : 0 < 1 - a := sub_pos.mpr ha.2
  constructor
  · intro hsub
    have ha1 : phiAway γ a a 1 ∈ Icc 0 1 :=
      hsub ⟨(a, 1), ⟨⟨ha0.le, ha.2.le⟩, ⟨zero_le_one, le_rfl⟩⟩, rfl⟩
    rw [phiAway_of_le le_rfl, phiLeft_eq_mul, mul_one] at ha1
    have hγ1 : γ ≤ 1 := by linarith [nonneg_of_mul_nonneg_right ha1.1 ha0]
    have hlow1 : 1 - a⁻¹ ≤ γ := by
      have hdiv : 1 - γ ≤ 1 / a := (le_div_iff₀' ha0).mpr ha1.2
      rw [one_div] at hdiv; linarith
    have hlow2 : 1 - (1 - a)⁻¹ ≤ γ := by
      by_contra hlt; push Not at hlt
      have h1γ_gt : (1 - a)⁻¹ < 1 - γ := by linarith
      have h1γ_pos : 0 < 1 - γ := (inv_pos.mpr ha1_pos).trans h1γ_gt
      have hprod_gt : 1 < (1 - a) * (1 - γ) := by
        calc
          1 = (1 - a) * (1 - a)⁻¹ := (mul_inv_cancel₀ ha1_pos.ne').symm
          _ < (1 - a) * (1 - γ) := mul_lt_mul_of_pos_left h1γ_gt ha1_pos
      have hinv_lt : (1 - γ)⁻¹ < 1 - a := by
        calc
          (1 - γ)⁻¹ = 1 * (1 - γ)⁻¹ := (one_mul _).symm
          _ < ((1 - a) * (1 - γ)) * (1 - γ)⁻¹ :=
            mul_lt_mul_of_pos_right hprod_gt (inv_pos.mpr h1γ_pos)
          _ = 1 - a := mul_inv_cancel_right₀ h1γ_pos.ne' (1 - a)
      let x₀ : ℝ := (a + (1 - (1 - γ)⁻¹)) / 2
      have hx₀_gt_a : a < x₀ := by change a < (a + (1 - (1 - γ)⁻¹)) / 2; linarith
      have hx₀_lt_root : x₀ < 1 - (1 - γ)⁻¹ := by
        change (a + (1 - (1 - γ)⁻¹)) / 2 < 1 - (1 - γ)⁻¹; linarith
      have hx₀_mem : x₀ ∈ Icc 0 1 := ⟨by linarith, by linarith [inv_pos.mpr h1γ_pos]⟩
      have hval_mem : phiAway γ a x₀ 0 ∈ Icc 0 1 :=
        hsub ⟨(x₀, 0), ⟨hx₀_mem, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
      rw [phiAway_of_gt hx₀_gt_a, phiRight_def] at hval_mem
      have hmul_gt : 1 < (1 - x₀) * (1 - γ) := by
        calc
          1 = (1 - γ)⁻¹ * (1 - γ) := (inv_mul_cancel₀ h1γ_pos.ne').symm
          _ < (1 - x₀) * (1 - γ) := mul_lt_mul_of_pos_right (by linarith) h1γ_pos
      linarith [hval_mem.1, show x₀ + γ * (1 - x₀) * (1 - 0) = 1 - (1 - x₀) * (1 - γ) by ring]
    exact ⟨max_le hlow1 hlow2, hγ1⟩
  · rintro ⟨hlow, hγ1⟩ _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    dsimp only [Function.uncurry] at hx hy ⊢
    by_cases hγ0 : 0 ≤ γ
    · exact phiAway_mem_Icc hγ0 hγ1 hx hy
    · push Not at hγ0
      have ha_mul : a * (1 - γ) ≤ 1 := by
        calc
          a * (1 - γ) ≤ a * a⁻¹ :=
            mul_le_mul_of_nonneg_left (by linarith [(le_max_left _ _).trans hlow]) ha0.le
          _ = 1 := mul_inv_cancel₀ ha0.ne'
      have h1a_mul : (1 - a) * (1 - γ) ≤ 1 := by
        calc
          (1 - a) * (1 - γ) ≤ (1 - a) * (1 - a)⁻¹ :=
            mul_le_mul_of_nonneg_left (by linarith [(le_max_right _ _).trans hlow]) ha1_pos.le
          _ = 1 := mul_inv_cancel₀ ha1_pos.ne'
      by_cases hxa : x ≤ a
      · rw [phiAway_of_le hxa, phiLeft_eq_mul]
        have hfac_ge : 1 ≤ 1 - γ * y := by
          linarith [mul_nonpos_of_nonpos_of_nonneg hγ0.le hy.1]
        have hfac_le : 1 - γ * y ≤ 1 - γ := by nlinarith [hy.2]
        refine ⟨mul_nonneg hx.1 (by linarith), ?_⟩
        calc
          x * (1 - γ * y) ≤ a * (1 - γ * y) := mul_le_mul_of_nonneg_right hxa (by linarith)
          _ ≤ a * (1 - γ) := mul_le_mul_of_nonneg_left hfac_le ha0.le
          _ ≤ 1 := ha_mul
      · have hgt : a < x := not_le.mp hxa
        rw [phiAway_of_gt hgt, phiRight_def]
        have hneg : γ * (1 - x) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hγ0.le (sub_nonneg.mpr hx.2)
        have hupper : x + γ * (1 - x) * (1 - y) ≤ 1 := by
          linarith [hx.2, mul_nonpos_of_nonpos_of_nonneg hneg (sub_nonneg.mpr hy.2)]
        have hstep1 : γ * (1 - x) ≤ γ * (1 - x) * (1 - y) := by nlinarith [hy.1]
        have hprod_le : (1 - x) * (1 - γ) ≤ (1 - a) * (1 - γ) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        exact ⟨by linarith [show x + γ * (1 - x) = 1 - (1 - x) * (1 - γ) by ring], hupper⟩

/-- Uniformly across all interior thresholds $a \in (0, 1)$, `phiAway γ a` maps $[0, 1]^2$ into
$[0, 1]$ if and only if $0 \le \gamma \le 1$. -/
theorem forall_image_phiAway_unitSquare_subset_iff (γ : ℝ) :
    (∀ a ∈ Ioo 0 1, Function.uncurry (phiAway γ a) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ Icc 0 1) ↔
      0 ≤ γ ∧ γ ≤ 1 := by
  constructor
  · intro hall
    have hhalf := (image_phiAway_unitSquare_subset_iff (a := 1 / 2) ⟨by norm_num, by norm_num⟩).mp
      (hall (1 / 2) ⟨by norm_num, by norm_num⟩)
    refine ⟨?_, hhalf.2⟩
    by_contra hneg; push Not at hneg
    let a₀ : ℝ := (1 - γ / 2)⁻¹
    have ha₀_pos : 0 < a₀ := inv_pos.mpr (by linarith)
    have ha₀_lt_one : a₀ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    have ha₀_cond := (image_phiAway_unitSquare_subset_iff ⟨ha₀_pos, ha₀_lt_one⟩).mp
      (hall a₀ ⟨ha₀_pos, ha₀_lt_one⟩)
    have hlow1 : 1 - a₀⁻¹ ≤ γ := (le_max_left _ _).trans ha₀_cond.1
    rw [show a₀⁻¹ = 1 - γ / 2 from inv_inv (1 - γ / 2)] at hlow1
    linarith
  · rintro ⟨hγ0, hγ1⟩ a _
    exact image_phiAway_unitSquare_subset_of_mem_Icc ⟨hγ0, hγ1⟩ a

/-- Sufficiency of $0 \le \gamma \le 1$ and $a \in [0, 1]$ for `phiToward` to preserve $[0, 1]$. -/
theorem image_phiToward_unitSquare_subset_of_mem_Icc {γ a : ℝ} (hγ : γ ∈ Icc 0 1)
    (ha : a ∈ Icc 0 1) :
    Function.uncurry (phiToward γ a) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ Icc 0 1 := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
  exact phiToward_mem_Icc hγ.1 hγ.2 ha hx hy

/-- Exact real parameter range for `phiToward` at a fixed interior threshold $a \in (0, 1)$ to map
$[0, 1]^2$ into $[0, 1]$: $0 \le \gamma \le \min(a^{-1}, (1 - a)^{-1})$. -/
theorem image_phiToward_unitSquare_subset_iff {γ a : ℝ} (ha : a ∈ Ioo 0 1) :
    Function.uncurry (phiToward γ a) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ Icc 0 1 ↔
      0 ≤ γ ∧ γ ≤ min a⁻¹ (1 - a)⁻¹ := by
  have ha0 : 0 < a := ha.1
  have ha1_pos : 0 < 1 - a := sub_pos.mpr ha.2
  constructor
  · intro hsub
    have h00 : phiToward γ a 0 0 ∈ Icc 0 1 :=
      hsub ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
    rw [phiToward_zero_left_of_nonneg ha0.le, sub_zero, mul_one] at h00
    have h11 : phiToward γ a 1 1 ∈ Icc 0 1 :=
      hsub ⟨(1, 1), ⟨⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩⟩, rfl⟩
    rw [phiToward_one_of_lt ha.2, mul_one] at h11
    have hmul : γ * (1 - a) ≤ 1 := by linarith [h11.1]
    refine ⟨nonneg_of_mul_nonneg_left h00.1 ha0, le_min ?_ ?_⟩
    · simpa only [one_div] using (le_div_iff₀ ha0).mpr h00.2
    · simpa only [one_div] using (le_div_iff₀ ha1_pos).mpr hmul
  · rintro ⟨hγ0, hup⟩ _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    dsimp only [Function.uncurry] at hx hy ⊢
    have hγa : γ * a ≤ 1 := by
      calc
        γ * a ≤ a⁻¹ * a := mul_le_mul_of_nonneg_right (hup.trans (min_le_left _ _)) ha0.le
        _ = 1 := inv_mul_cancel₀ ha0.ne'
    have hγ1a : γ * (1 - a) ≤ 1 := by
      calc
        γ * (1 - a) ≤ (1 - a)⁻¹ * (1 - a) :=
          mul_le_mul_of_nonneg_right (hup.trans (min_le_right _ _)) ha1_pos.le
        _ = 1 := inv_mul_cancel₀ ha1_pos.ne'
    by_cases hgt : a < x
    · rw [phiToward_of_gt hgt]
      have hupper : x - γ * (x - a) * y ≤ 1 := by
        linarith [hx.2, mul_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hgt.le)) hy.1]
      have hprod1 : γ * (x - a) * y ≤ γ * (x - a) :=
        mul_le_of_le_one_right (mul_nonneg hγ0 (sub_nonneg.mpr hgt.le)) hy.2
      have hid : (1 - a) * (x - γ * (x - a)) =
          (1 - x) * a + (x - a) * (1 - γ * (1 - a)) := by ring
      have hnonneg_rhs : 0 ≤ (1 - x) * a + (x - a) * (1 - γ * (1 - a)) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) ha0.le)
          (mul_nonneg (sub_nonneg.mpr hgt.le) (by linarith))
      have hx_nonneg : 0 ≤ x - γ * (x - a) :=
        nonneg_of_mul_nonneg_right (by linarith) ha1_pos
      exact ⟨by linarith, hupper⟩
    · have hle : x ≤ a := not_lt.mp hgt
      rw [phiToward_of_le hle]
      have hlower : 0 ≤ x + γ * (a - x) * (1 - y) := by
        linarith [hx.1, mul_nonneg (mul_nonneg hγ0 (sub_nonneg.mpr hle)) (sub_nonneg.mpr hy.2)]
      have hprod1 : γ * (a - x) * (1 - y) ≤ γ * (a - x) :=
        mul_le_of_le_one_right (mul_nonneg hγ0 (sub_nonneg.mpr hle)) (by linarith [hy.1])
      have hid : a * (1 - (x + γ * (a - x))) =
          (a - x) * (1 - γ * a) + x * (1 - a) := by ring
      have hnonneg_rhs : 0 ≤ (a - x) * (1 - γ * a) + x * (1 - a) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hle) (by linarith))
          (mul_nonneg hx.1 ha1_pos.le)
      have hx_le_one : 0 ≤ 1 - (x + γ * (a - x)) :=
        nonneg_of_mul_nonneg_right (by linarith) ha0
      exact ⟨hlower, by linarith⟩

/-- Necessary and sufficient condition for `phiToward` with interior threshold $a \in (0, 1)$ to
preserve both sides $[0, a]$ and $[a, 1]$ without overshooting the threshold $a$:
$0 \le \gamma \le 1$. -/
theorem image_phiToward_subintervals_subset_iff {γ a : ℝ} (ha : a ∈ Ioo 0 1) :
    (Function.uncurry (phiToward γ a) '' (Icc 0 a ×ˢ Icc 0 1) ⊆ Icc 0 a ∧
      Function.uncurry (phiToward γ a) '' (Icc a 1 ×ˢ Icc 0 1) ⊆ Icc a 1) ↔
      0 ≤ γ ∧ γ ≤ 1 := by
  constructor
  · rintro ⟨hleft, _⟩
    have h00 : phiToward γ a 0 0 ∈ Icc 0 a :=
      hleft ⟨(0, 0), ⟨⟨le_rfl, ha.1.le⟩, ⟨le_rfl, zero_le_one⟩⟩, rfl⟩
    rw [phiToward_zero_left_of_nonneg ha.1.le, sub_zero, mul_one] at h00
    exact ⟨nonneg_of_mul_nonneg_left h00.1 ha.1,
      le_of_mul_le_mul_right (by linarith [h00.2]) ha.1⟩
  · rintro ⟨hγ0, hγ1⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact (phiToward_mem_Icc_left_and_ge hγ0 hγ1 hx hy).1
    · rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact (phiToward_mem_Icc_right_and_le hγ0 hγ1 hx hy).1

/-- Uniformly across all interior thresholds $a \in (0, 1)$, `phiToward γ a` maps $[0, 1]^2$ into
$[0, 1]$ if and only if $0 \le \gamma \le 1$. -/
theorem forall_image_phiToward_unitSquare_subset_iff (γ : ℝ) :
    (∀ a ∈ Ioo 0 1, Function.uncurry (phiToward γ a) '' (Icc 0 1 ×ˢ Icc 0 1) ⊆ Icc 0 1) ↔
      0 ≤ γ ∧ γ ≤ 1 := by
  constructor
  · intro hall
    have hhalf := (image_phiToward_unitSquare_subset_iff (a := 1 / 2) ⟨by norm_num, by norm_num⟩).mp
      (hall (1 / 2) ⟨by norm_num, by norm_num⟩)
    refine ⟨hhalf.1, ?_⟩
    by_contra hgt; push Not at hgt
    let a₀ : ℝ := (γ + 1) / (2 * γ)
    have hγ_pos : 0 < γ := by linarith
    have ha₀_pos : 0 < a₀ := div_pos (by linarith) (by linarith)
    have ha₀_lt_one : a₀ < 1 := by
      change (γ + 1) / (2 * γ) < 1; rw [div_lt_one (by linarith)]; linarith
    have ha₀_cond := (image_phiToward_unitSquare_subset_iff ⟨ha₀_pos, ha₀_lt_one⟩).mp
      (hall a₀ ⟨ha₀_pos, ha₀_lt_one⟩)
    have hmul : γ * a₀ ≤ 1 := by
      calc
        γ * a₀ ≤ a₀⁻¹ * a₀ :=
          mul_le_mul_of_nonneg_right (ha₀_cond.2.trans (min_le_left _ _)) ha₀_pos.le
        _ = 1 := inv_mul_cancel₀ ha₀_pos.ne'
    have hcalc : γ * a₀ = (γ + 1) / 2 := by
      change γ * ((γ + 1) / (2 * γ)) = (γ + 1) / 2; field_simp [hγ_pos.ne']
    linarith
  · rintro ⟨hγ0, hγ1⟩ a ha
    exact image_phiToward_unitSquare_subset_of_mem_Icc ⟨hγ0, hγ1⟩ ⟨ha.1.le, ha.2.le⟩

/-- Unit-interval Dirac mass conservation equivalence for `phiLeft`. -/
theorem forall_integral_phiLeft_eq_one_iff (γ : ℝ) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ∫ _u in Icc (0 : ℝ) 1, (1 : ℝ) ∂(diracTransitionMeasure (phiLeft γ) x y) = 1) ↔
      0 ≤ γ ∧ γ ≤ 1 := by
  rw [forall_integral_diracTransitionMeasure_eq_one_iff measurableSet_Icc,
    image_phiLeft_unitSquare_subset_iff]

/-- Unit-interval Dirac mass conservation equivalence for `phiRight`. -/
theorem forall_integral_phiRight_eq_one_iff (γ : ℝ) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ∫ _u in Icc (0 : ℝ) 1, (1 : ℝ) ∂(diracTransitionMeasure (phiRight γ) x y) = 1) ↔
      0 ≤ γ ∧ γ ≤ 1 := by
  rw [forall_integral_diracTransitionMeasure_eq_one_iff measurableSet_Icc,
    image_phiRight_unitSquare_subset_iff]

/-- Unit-interval Dirac mass conservation equivalence for `phiAway` at threshold $a \in (0, 1)$. -/
theorem forall_integral_phiAway_eq_one_iff {γ a : ℝ} (ha : a ∈ Ioo 0 1) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ∫ _u in Icc (0 : ℝ) 1, (1 : ℝ) ∂(diracTransitionMeasure (phiAway γ a) x y) = 1) ↔
      max (1 - a⁻¹) (1 - (1 - a)⁻¹) ≤ γ ∧ γ ≤ 1 := by
  rw [forall_integral_diracTransitionMeasure_eq_one_iff measurableSet_Icc,
    image_phiAway_unitSquare_subset_iff ha]

/-- Unit-interval Dirac mass conservation equivalence for `phiToward` at threshold $a \in (0, 1)$.
-/
theorem forall_integral_phiToward_eq_one_iff {γ a : ℝ} (ha : a ∈ Ioo 0 1) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      ∫ _u in Icc (0 : ℝ) 1, (1 : ℝ) ∂(diracTransitionMeasure (phiToward γ a) x y) = 1) ↔
      0 ≤ γ ∧ γ ≤ min a⁻¹ (1 - a)⁻¹ := by
  rw [forall_integral_diracTransitionMeasure_eq_one_iff measurableSet_Icc,
    image_phiToward_unitSquare_subset_iff ha]

end SampleTransitionFamilies

/-! ### 3. Repaired Jacobian Collocation Reduction and Counterexample to the Unweighted Formula -/

section CollocationGainReduction

/-- Squared Euclidean gradient norm $|\nabla \phi_L(x, y)|^2 = (1 - \gamma y)^2 + (-\gamma x)^2$
of the lowering transition map $\phi_L(x, y) = x - \gamma x y$. -/
def phiLeftGradNormSq (γ x y : ℝ) : ℝ :=
  (1 - γ * y) ^ 2 + (-γ * x) ^ 2

lemma phiLeftGradNormSq_def (γ x y : ℝ) :
    phiLeftGradNormSq γ x y = (1 - γ * y) ^ 2 + (-γ * x) ^ 2 := by
  rfl

/-- Exact Fréchet derivative of $(x, y) \mapsto \phi_L(x, y) - u$ at $(x, y) \in \mathbb{R}^2$:
$D(\phi_L - u)(x, y)(dx, dy) = (1 - \gamma y)\,dx + (-\gamma x)\,dy$, confirming that its squared
Euclidean gradient norm is `phiLeftGradNormSq γ x y`. -/
theorem hasFDerivAt_phiLeft (γ u x y : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ phiLeft γ p.1 p.2 - u)
      ((1 - γ * y) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-γ * x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) := by
  have hid : (fun p : ℝ × ℝ ↦ phiLeft γ p.1 p.2 - u) =
      fun p : ℝ × ℝ ↦ p.1 - (γ * p.1) * p.2 - u := by
    ext p
    simp [phiLeft_def, mul_assoc]
  rw [hid]
  have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (x, y) :=
    ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.fst ℝ ℝ ℝ)
  have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (x, y) :=
    ContinuousLinearMap.hasFDerivAt (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hmul : HasFDerivAt (fun p : ℝ × ℝ ↦ (γ * p.1) * p.2)
      ((γ * x) • ContinuousLinearMap.snd ℝ ℝ ℝ +
        y • (γ • ContinuousLinearMap.fst ℝ ℝ ℝ)) (x, y) :=
    (h1.const_mul γ).mul h2
  have hsub := (h1.sub hmul).sub_const u
  refine hsub.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

/-- The true squared Euclidean gradient norm $(1 - \gamma y)^2 + (-\gamma x)^2$ of $\phi_L$
differs from the misprinted expression $(x - \gamma)^2 + \gamma^2$ (demonstrated at
$\gamma = 1/2$, $x = 1/2$, $y = 0$). -/
theorem phiLeftGradNormSq_ne_paperFormula :
    phiLeftGradNormSq (1 / 2) (1 / 2) 0 ≠ (1 / 2 - 1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 := by
  rw [phiLeftGradNormSq_def]
  norm_num

/-- Repaired one-dimensional integral representation of the collocation gain kernel for
$\phi_L(x, y) = x - \gamma x y$ on $[0, 1]^2$, carrying the horizontal Jacobian factor
$(1 - \gamma y)^{-1}$. -/
noncomputable def repairedPhiLeftGainCoeff (γ : ℝ) (η : ℝ → ℝ → ℝ) (Bp Bq : ℝ → ℝ)
    (u : ℝ) : ℝ :=
  ∫ y in Icc 0 (min 1 ((1 - u) / γ)), (1 - γ * y)⁻¹ * (η (u / (1 - γ * y)) y *
    Bp (u / (1 - γ * y)) * Bq y)

lemma repairedPhiLeftGainCoeff_def (γ : ℝ) (η : ℝ → ℝ → ℝ) (Bp Bq : ℝ → ℝ) (u : ℝ) :
    repairedPhiLeftGainCoeff γ η Bp Bq u =
      ∫ y in Icc 0 (min 1 ((1 - u) / γ)), (1 - γ * y)⁻¹ * (η (u / (1 - γ * y)) y *
        Bp (u / (1 - γ * y)) * Bq y) := by
  rfl

/-- Specialization of `repairedPhiLeftGainCoeff` to genuine Mathlib Lagrange interpolation basis
polynomials `Lagrange.basis s nodes p` and `Lagrange.basis s nodes q` evaluated at collocation
node `nodes j`. -/
noncomputable def repairedPhiLeftLagrangeGainCoeff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (nodes : ι → ℝ) (γ : ℝ) (η : ℝ → ℝ → ℝ) (p q j : ι) : ℝ :=
  repairedPhiLeftGainCoeff γ η (fun x ↦ (Lagrange.basis s nodes p).eval x)
    (fun y ↦ (Lagrange.basis s nodes q).eval y) (nodes j)

lemma repairedPhiLeftLagrangeGainCoeff_def {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (nodes : ι → ℝ) (γ : ℝ) (η : ℝ → ℝ → ℝ) (p q j : ι) :
    repairedPhiLeftLagrangeGainCoeff s nodes γ η p q j =
      repairedPhiLeftGainCoeff γ η (fun x ↦ (Lagrange.basis s nodes p).eval x)
        (fun y ↦ (Lagrange.basis s nodes q).eval y) (nodes j) := by
  rfl

/-- Unweighted one-dimensional integral printed in the worked example for $\phi_L$, omitting the
Jacobian factor $(1 - \gamma y)^{-1}$. -/
noncomputable def paperUnweightedPhiLeftGainCoeff (γ : ℝ) (η : ℝ → ℝ → ℝ) (Bp Bq : ℝ → ℝ)
    (u : ℝ) : ℝ :=
  ∫ y in Icc 0 (min 1 ((1 - u) / γ)),
    η (u / (1 - γ * y)) y * Bp (u / (1 - γ * y)) * Bq y

lemma paperUnweightedPhiLeftGainCoeff_def (γ : ℝ) (η : ℝ → ℝ → ℝ) (Bp Bq : ℝ → ℝ) (u : ℝ) :
    paperUnweightedPhiLeftGainCoeff γ η Bp Bq u =
      ∫ y in Icc 0 (min 1 ((1 - u) / γ)),
        η (u / (1 - γ * y)) y * Bp (u / (1 - γ * y)) * Bq y := by
  rfl

private lemma one_sub_mul_pos_of_mem_Icc {γ y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hy : y ∈ Icc (0 : ℝ) 1) : 0 < 1 - γ * y := by
  have hle : γ * y ≤ γ := by
    calc
      γ * y ≤ γ * 1 := mul_le_mul_of_nonneg_left hy.2 hγ0
      _ = γ := mul_one γ
  linarith

private lemma mem_Icc_min_iff_upper {γ u y : ℝ} (hγ0 : 0 < γ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (y ∈ Icc (0 : ℝ) 1 ∧ u ∈ Icc (0 : ℝ) (1 - γ * y)) ↔
      y ∈ Icc 0 (min 1 ((1 - u) / γ)) := by
  simp only [mem_Icc, le_min_iff]
  constructor
  · rintro ⟨⟨hy0, hy1⟩, ⟨_hu0, hu_up⟩⟩
    refine ⟨hy0, hy1, ?_⟩
    rw [le_div_iff₀ hγ0]
    linarith
  · rintro ⟨hy0, hy1, hy_div⟩
    have hmul : y * γ ≤ 1 - u := (le_div_iff₀ hγ0).mp hy_div
    exact ⟨⟨hy0, hy1⟩, ⟨hu.1, by linarith⟩⟩

private lemma setIntegral_scale_Icc {c : ℝ} (hc : 0 < c) (F : ℝ → ℝ) :
    ∫ x in Icc (0 : ℝ) 1, F (c * x) = c⁻¹ * ∫ u in Icc 0 c, F u := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left F hc.ne', mul_zero, mul_one, smul_eq_mul,
    intervalIntegral.integral_of_le hc.le, ← integral_Icc_eq_integral_Ioc]

/-- Exact one-dimensional pullback and Jacobian reduction for $\phi_L(x, y) = x - \gamma x y$ on
$[0, 1]^2$: for $0 < \gamma < 1$, any integrable weight $g$ on $[0, 1]^2$, and any bounded Borel
measurable test function $\psi : \mathbb{R} \to \mathbb{R}$, integrating $\psi(\phi_L(x, y)) g(x,y)$
against Lebesgue measure on $[0, 1]^2$ equals integrating $\psi(u)$ against the Jacobian-weighted
fiber integral $\int_0^{\min(1, (1 - u)/\gamma)} (1 - \gamma y)^{-1} g(u / (1 - \gamma y), y)\,dy$
over $u \in [0, 1]$. -/
theorem setIntegral_phiLeft_pullback {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {g : ℝ → ℝ → ℝ} (hg_meas : Measurable (Function.uncurry g))
    (hg_int : IntegrableOn (Function.uncurry g) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {C : ℝ} (hψ_bdd : ∀ u ∈ Icc (0 : ℝ) 1, ‖ψ u‖ ≤ C) :
    (∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, ψ (phiLeft γ x y) * g x y) =
      ∫ u in Icc (0 : ℝ) 1, ψ u *
        (∫ y in Icc 0 (min 1 ((1 - u) / γ)), (1 - γ * y)⁻¹ * g (u / (1 - γ * y)) y) := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprod_eq : μ.prod μ = volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
    rw [Measure.prod_restrict, Measure.volume_eq_prod]
  have hF_int : Integrable (fun p : ℝ × ℝ ↦ ψ (phiLeft γ p.1 p.2) * g p.1 p.2) (μ.prod μ) := by
    rw [hprod_eq]
    have hg' : Integrable (Function.uncurry g)
        (volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := hg_int
    refine hg'.bdd_mul (c := C) ?_ ?_
    · exact (hψ_meas.comp (measurable_uncurry_phiLeft γ)).aestronglyMeasurable
    · rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
      refine Filter.Eventually.of_forall fun p hp ↦ hψ_bdd _ ?_
      exact phiLeft_mem_Icc hγ0.le hγ1.le hp.1 hp.2
  -- Step 1: Swap x and y on [0, 1]^2 via Fubini's theorem.
  have hswap1 :
      (∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, ψ (phiLeft γ x y) * g x y) =
        ∫ y in Icc (0 : ℝ) 1, ∫ x in Icc (0 : ℝ) 1, ψ (phiLeft γ x y) * g x y :=
    integral_integral_swap hF_int
  -- Step 2: For each fixed y ∈ [0, 1], apply the scaling u = (1 - γ * y) * x.
  let H : ℝ → ℝ → ℝ := fun y u ↦
    (Icc (0 : ℝ) (1 - γ * y)).indicator
      (fun u ↦ ψ u * ((1 - γ * y)⁻¹ * g (u / (1 - γ * y)) y)) u
  have hinner : ∀ y ∈ Icc (0 : ℝ) 1,
      (∫ x in Icc (0 : ℝ) 1, ψ (phiLeft γ x y) * g x y) = ∫ u in Icc (0 : ℝ) 1, H y u := by
    intro y hy
    have hc : 0 < 1 - γ * y := one_sub_mul_pos_of_mem_Icc hγ0.le hγ1 hy
    have hc_le : 1 - γ * y ≤ 1 := by
      have h : 0 ≤ γ * y := mul_nonneg hγ0.le hy.1
      linarith
    have hfun : ∀ x : ℝ, ψ (phiLeft γ x y) * g x y =
        ψ ((1 - γ * y) * x) * g (((1 - γ * y) * x) / (1 - γ * y)) y := by
      intro x
      have hx_eq : ((1 - γ * y) * x) / (1 - γ * y) = x := mul_div_cancel_left₀ x hc.ne'
      have hphi_eq : phiLeft γ x y = (1 - γ * y) * x := by
        rw [phiLeft_eq_mul, mul_comm]
      rw [hx_eq, hphi_eq]
    simp_rw [hfun]
    rw [setIntegral_scale_Icc hc (fun u ↦ ψ u * g (u / (1 - γ * y)) y),
      ← integral_const_mul]
    have hsub_set : Icc (0 : ℝ) 1 ∩ Icc (0 : ℝ) (1 - γ * y) = Icc (0 : ℝ) (1 - γ * y) :=
      inter_eq_self_of_subset_right (Icc_subset_Icc_right hc_le)
    symm
    calc
      (∫ u in Icc (0 : ℝ) 1, H y u) =
          ∫ u in Icc (0 : ℝ) 1 ∩ Icc (0 : ℝ) (1 - γ * y),
            ψ u * ((1 - γ * y)⁻¹ * g (u / (1 - γ * y)) y) :=
        setIntegral_indicator measurableSet_Icc
      _ = ∫ u in Icc (0 : ℝ) (1 - γ * y),
            (1 - γ * y)⁻¹ * (ψ u * g (u / (1 - γ * y)) y) := by
        rw [hsub_set]
        refine setIntegral_congr_fun measurableSet_Icc fun u _ ↦ ?_
        ring
  -- Step 3: Prove joint integrability of `H` on `μ.prod μ` via Tonelli's theorem.
  have hH_meas : Measurable (Function.uncurry H) := by
    have hset : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1 - γ * q.1} :=
      (measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd
          (measurable_const.sub (measurable_const.mul measurable_fst)))
    have hbody_meas : Measurable (fun q : ℝ × ℝ ↦
        ψ q.2 * ((1 - γ * q.1)⁻¹ * g (q.2 / (1 - γ * q.1)) q.1)) := by
      have hg_comp : Measurable (fun q : ℝ × ℝ ↦ g (q.2 / (1 - γ * q.1)) q.1) := by
        refine hg_meas.comp (Measurable.prodMk ?_ measurable_fst)
        exact measurable_snd.div (measurable_const.sub (measurable_const.mul measurable_fst))
      exact (hψ_meas.comp measurable_snd).mul
        ((measurable_const.sub (measurable_const.mul measurable_fst)).inv.mul hg_comp)
    have heq : Function.uncurry H = {q : ℝ × ℝ | 0 ≤ q.2 ∧ q.2 ≤ 1 - γ * q.1}.indicator
        (fun q : ℝ × ℝ ↦ ψ q.2 * ((1 - γ * q.1)⁻¹ * g (q.2 / (1 - γ * q.1)) q.1)) := by
      ext ⟨y, u⟩
      simp [H, Set.indicator, mem_Icc]
    rw [heq]
    exact hbody_meas.indicator hset
  have hH_int : Integrable (Function.uncurry H) (μ.prod μ) := by
    refine ⟨hH_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def, lintegral_prod _ hH_meas.eNorm.aemeasurable]
    have hinner_enorm : ∀ y ∈ Icc (0 : ℝ) 1,
        (∫⁻ u, ‖H y u‖ₑ ∂μ) =
          ∫⁻ x in Icc (0 : ℝ) 1, ‖ψ (phiLeft γ x y) * g x y‖ₑ := by
      intro y hy
      have hc : 0 < 1 - γ * y := one_sub_mul_pos_of_mem_Icc hγ0.le hγ1 hy
      have hc_le : 1 - γ * y ≤ 1 := by
        have h : 0 ≤ γ * y := mul_nonneg hγ0.le hy.1
        linarith
      have hmap : volume = ENNReal.ofReal (1 - γ * y) • Measure.map ((1 - γ * y) * ·) volume := by
        simpa [abs_of_pos hc] using (Real.smul_map_volume_mul_left hc.ne').symm
      have hf_meas : Measurable (fun a : ℝ ↦
          ‖ψ a * ((1 - γ * y)⁻¹ * g (a / (1 - γ * y)) y)‖ₑ) := by
        have hg_y : Measurable (fun a : ℝ ↦ g (a / (1 - γ * y)) y) :=
          hg_meas.comp (Measurable.prodMk (measurable_id.div_const (1 - γ * y)) measurable_const)
        exact (hψ_meas.mul (measurable_const.mul hg_y)).eNorm
      have hsub_set : Icc (0 : ℝ) 1 ∩ Icc (0 : ℝ) (1 - γ * y) = Icc (0 : ℝ) (1 - γ * y) :=
        inter_eq_self_of_subset_right (Icc_subset_Icc_right hc_le)
      have hind_enorm : ∀ u : ℝ, ‖H y u‖ₑ =
          (Icc (0 : ℝ) (1 - γ * y)).indicator
            (fun u ↦ ‖ψ u * ((1 - γ * y)⁻¹ * g (u / (1 - γ * y)) y)‖ₑ) u := by
        intro u
        by_cases hu : u ∈ Icc (0 : ℝ) (1 - γ * y) <;> simp [H, hu]
      simp_rw [hind_enorm]
      change ∫⁻ u in Icc (0 : ℝ) 1,
          (Icc (0 : ℝ) (1 - γ * y)).indicator
            (fun u ↦ ‖ψ u * ((1 - γ * y)⁻¹ * g (u / (1 - γ * y)) y)‖ₑ) u = _
      rw [lintegral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
        inter_comm, hsub_set]
      conv_lhs => rw [hmap]
      rw [Measure.restrict_smul, lintegral_smul_measure,
        setLIntegral_map measurableSet_Icc hf_meas (measurable_const_mul (1 - γ * y)),
        smul_eq_mul]
      have hpre : ((fun x : ℝ ↦ (1 - γ * y) * x) ⁻¹' Icc (0 : ℝ) (1 - γ * y)) =
          Icc (0 : ℝ) 1 := by
        ext x
        simp only [mem_preimage, mem_Icc]
        constructor
        · rintro ⟨hx0, hx1⟩
          exact ⟨nonneg_of_mul_nonneg_right hx0 hc,
            le_of_mul_le_mul_left (by simpa using hx1) hc⟩
        · rintro ⟨hx0, hx1⟩
          exact ⟨mul_nonneg hc.le hx0,
            by simpa using mul_le_mul_of_nonneg_left hx1 hc.le⟩
      rw [hpre, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      have hx_eq : ((1 - γ * y) * x) / (1 - γ * y) = x := mul_div_cancel_left₀ x hc.ne'
      have hphi_eq : phiLeft γ x y = (1 - γ * y) * x := by
        rw [phiLeft_eq_mul, mul_comm]
      have hc_inv_pos : 0 ≤ (1 - γ * y)⁻¹ := inv_nonneg.mpr hc.le
      rw [hx_eq, ← hphi_eq]
      have hmul_id :
          (1 - γ * y) * ‖ψ (phiLeft γ x y) * ((1 - γ * y)⁻¹ * g x y)‖ =
            ‖ψ (phiLeft γ x y) * g x y‖ := by
        rw [norm_mul, norm_mul, Real.norm_of_nonneg hc_inv_pos]
        calc
          (1 - γ * y) * (‖ψ (phiLeft γ x y)‖ * ((1 - γ * y)⁻¹ * ‖g x y‖)) =
              ((1 - γ * y) * (1 - γ * y)⁻¹) * (‖ψ (phiLeft γ x y)‖ * ‖g x y‖) := by ring
          _ = 1 * (‖ψ (phiLeft γ x y)‖ * ‖g x y‖) := by rw [mul_inv_cancel₀ hc.ne']
          _ = ‖ψ (phiLeft γ x y) * g x y‖ := by rw [one_mul, norm_mul]
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc.le, hmul_id]
    have hcongr :
        (∫⁻ y, ∫⁻ u, ‖H y u‖ₑ ∂μ ∂μ) =
          ∫⁻ y, ∫⁻ x, ‖ψ (phiLeft γ x y) * g x y‖ₑ ∂μ ∂μ := by
      refine setLIntegral_congr_fun measurableSet_Icc fun y hy ↦ hinner_enorm y hy
    dsimp only [Function.uncurry]
    rw [hcongr, ← lintegral_prod_symm _ hF_int.aestronglyMeasurable.eNorm]
    exact hF_int.hasFiniteIntegral
  -- Step 4: Swap y and u back via Fubini's theorem and simplify the y-indicator domain.
  rw [hswap1, setIntegral_congr_fun measurableSet_Icc (fun y hy ↦ hinner y hy)]
  have hswap2 :
      (∫ y in Icc (0 : ℝ) 1, ∫ u in Icc (0 : ℝ) 1, H y u) =
        ∫ u in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, H y u :=
    integral_integral_swap hH_int
  rw [hswap2]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu ↦ ?_
  have hind_y : ∀ y : ℝ,
      (Icc (0 : ℝ) 1).indicator
          (fun y ↦ H y u) y =
        (Icc 0 (min 1 ((1 - u) / γ))).indicator
          (fun y ↦ ψ u * ((1 - γ * y)⁻¹ * g (u / (1 - γ * y)) y)) y := by
    intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · by_cases hu_mem : u ∈ Icc (0 : ℝ) (1 - γ * y)
      · have hy_min : y ∈ Icc 0 (min 1 ((1 - u) / γ)) :=
          (mem_Icc_min_iff_upper hγ0 hu).mp ⟨hy, hu_mem⟩
        simp [H, hy, hu_mem, hy_min]
      · have hy_min : y ∉ Icc 0 (min 1 ((1 - u) / γ)) := fun h ↦
          hu_mem ((mem_Icc_min_iff_upper hγ0 hu).mpr h).2
        simp [H, hy, hu_mem, hy_min]
    · have hy_min : y ∉ Icc 0 (min 1 ((1 - u) / γ)) := fun h ↦
        hy ((mem_Icc_min_iff_upper hγ0 hu).mpr h).1
      simp [hy, hy_min]
  rw [← integral_indicator measurableSet_Icc, funext hind_y,
    integral_indicator measurableSet_Icc, integral_const_mul]

/-- Continuous specialization of `setIntegral_phiLeft_pullback` for continuous encounter rate
$\eta$ and continuous basis functions $B_p, B_q$ on $[0, 1]$, directly expressing the integrated
collocation gain pairing in terms of `repairedPhiLeftGainCoeff`. -/
theorem setIntegral_phiLeft_pullback_continuousOn {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {η : ℝ → ℝ → ℝ} (hη : Continuous (Function.uncurry η))
    {Bp Bq : ℝ → ℝ} (hBp : Continuous Bp) (hBq : Continuous Bq)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    (∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1,
        ψ (phiLeft γ x y) * (η x y * Bp x * Bq y)) =
      ∫ u in Icc (0 : ℝ) 1, ψ u * repairedPhiLeftGainCoeff γ η Bp Bq u := by
  let g : ℝ → ℝ → ℝ := fun x y ↦ η x y * Bp x * Bq y
  have hg_cont : Continuous (Function.uncurry g) := by
    have h : Function.uncurry g =
        fun p : ℝ × ℝ ↦ Function.uncurry η p * Bp p.1 * Bq p.2 := rfl
    rw [h]
    exact (hη.mul (hBp.comp continuous_fst)).mul (hBq.comp continuous_snd)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact setIntegral_phiLeft_pullback hγ0 hγ1 hg_cont.measurable
    (hg_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
    hψ.measurable hC

/-! #### Compiling Counterexample to the Unweighted Gain Formula -/

/-- For constant unit encounter rate $\eta \equiv 1$ and constant unit basis functions
$B_p = B_q \equiv 1$ (the degree-$0$ Lagrange basis on $[0, 1]$), the repaired Jacobian-weighted
gain coefficient integrates to $1$ over $[0, 1]$ for every $\gamma \in (0, 1)$, matching exact
unit mass conservation. -/
theorem integral_repairedPhiLeftGainCoeff_const_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∫ u in Icc (0 : ℝ) 1,
        repairedPhiLeftGainCoeff γ (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) u) = 1 := by
  have hpull := setIntegral_phiLeft_pullback_continuousOn hγ0 hγ1
    (η := fun _ _ ↦ 1) continuous_const (Bp := fun _ ↦ 1) (Bq := fun _ ↦ 1)
    continuous_const continuous_const (ψ := fun _ ↦ 1) continuous_const
  simp only [one_mul, mul_one] at hpull
  rw [← hpull]
  simp [Real.volume_real_Icc]

/-- Specialization of `integral_repairedPhiLeftGainCoeff_const_one` to the genuine degree-$0$
Mathlib Lagrange basis `Lagrange.basis {0} nodes 0 = 1` on $[0, 1]$. -/
theorem integral_repairedPhiLeftLagrangeGainCoeff_singleton {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (x₀ : ℝ) :
    (∫ u in Icc (0 : ℝ) 1,
        repairedPhiLeftGainCoeff γ (fun _ _ ↦ 1)
          (fun x ↦ (Lagrange.basis ({0} : Finset (Fin 1)) (fun _ ↦ x₀) 0).eval x)
          (fun y ↦ (Lagrange.basis ({0} : Finset (Fin 1)) (fun _ ↦ x₀) 0).eval y) u) = 1 := by
  simp only [Lagrange.basis_singleton, Polynomial.eval_one]
  exact integral_repairedPhiLeftGainCoeff_const_one hγ0 hγ1

/-- Closed-form evaluation of `paperUnweightedPhiLeftGainCoeff` for constant unit encounter rate
$\eta \equiv 1$ and degree-$0$ Lagrange basis $B_0 \equiv 1$: for $u \in [0, 1]$ and
$\gamma \in (0, 1)$, the unweighted integral evaluates to $\min(1, (1 - u)/\gamma)$, whose integral
over $u \in [0, 1]$ is $1 - \gamma / 2$. -/
theorem integral_paperUnweightedPhiLeftGainCoeff_const_eq {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    (∫ u in Icc (0 : ℝ) 1,
        paperUnweightedPhiLeftGainCoeff γ (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) u) =
      1 - γ / 2 := by
  have hval : ∀ u ∈ Icc (0 : ℝ) 1,
      paperUnweightedPhiLeftGainCoeff γ (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) u =
        min 1 ((1 - u) / γ) := by
    intro u hu
    rw [paperUnweightedPhiLeftGainCoeff_def]
    simp only [mul_one]
    have hnonneg : 0 ≤ min 1 ((1 - u) / γ) :=
      le_min zero_le_one (div_nonneg (sub_nonneg.mpr hu.2) hγ0.le)
    rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left hnonneg, smul_eq_mul,
      mul_one]
  rw [setIntegral_congr_fun measurableSet_Icc hval, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  have hcont : Continuous (fun u : ℝ ↦ min 1 ((1 - u) / γ)) :=
    continuous_const.min ((continuous_const.sub continuous_id).div_const γ)
  have hmid1 : IntervalIntegrable (fun u : ℝ ↦ min 1 ((1 - u) / γ)) volume 0 (1 - γ) :=
    hcont.intervalIntegrable 0 (1 - γ)
  have hmid2 : IntervalIntegrable (fun u : ℝ ↦ min 1 ((1 - u) / γ)) volume (1 - γ) 1 :=
    hcont.intervalIntegrable (1 - γ) 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hmid1 hmid2]
  have hleft_eq : (∫ u in (0 : ℝ)..(1 - γ), min 1 ((1 - u) / γ)) = 1 - γ := by
    have hcongr : EqOn (fun u : ℝ ↦ min 1 ((1 - u) / γ)) (fun _ ↦ (1 : ℝ))
        (uIcc 0 (1 - γ)) := by
      intro u hu
      rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ 1 - γ)] at hu
      have hge : 1 ≤ (1 - u) / γ := (le_div_iff₀ hγ0).mpr (by linarith [hu.2])
      exact min_eq_left hge
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
  have hright_eq : (∫ u in (1 - γ)..1, min 1 ((1 - u) / γ)) = γ / 2 := by
    have hcongr : EqOn (fun u : ℝ ↦ min 1 ((1 - u) / γ)) (fun u : ℝ ↦ (1 - u) / γ)
        (uIcc (1 - γ) 1) := by
      intro u hu
      rw [uIcc_of_le (by linarith : 1 - γ ≤ 1)] at hu
      have hle : (1 - u) / γ ≤ 1 := (div_le_one hγ0).mpr (by linarith [hu.1])
      exact min_eq_right hle
    rw [intervalIntegral.integral_congr hcongr]
    have hlin : (fun u : ℝ ↦ (1 - u) / γ) = fun u : ℝ ↦ γ⁻¹ * (1 - u) := by
      ext u
      ring
    rw [hlin, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun v : ℝ ↦ v) 1, sub_self,
      show (1 : ℝ) - (1 - γ) = γ by ring, integral_id]
    field_simp [hγ0.ne']
    ring
  rw [hleft_eq, hright_eq]
  ring

/-- For every $\gamma \in (0, 1)$, the unweighted collocation integral fails unit mass conservation
on the standing-assumption benchmark $\eta \equiv 1$, $B_0 \equiv 1$. -/
theorem integral_paperUnweightedPhiLeftGainCoeff_const_ne_one {γ : ℝ} (hγ0 : 0 < γ)
    (hγ1 : γ < 1) :
    (∫ u in Icc (0 : ℝ) 1,
        paperUnweightedPhiLeftGainCoeff γ (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) u) ≠ 1 := by
  rw [integral_paperUnweightedPhiLeftGainCoeff_const_eq hγ0 hγ1]
  linarith

/-- Explicit numerical witness at $\gamma = 1/2$: omitting the Jacobian factor $(1 - \gamma y)^{-1}$
yields total mass $3/4 \neq 1$, whereas `repairedPhiLeftGainCoeff` preserves unit mass $1$. -/
theorem integral_paperUnweightedPhiLeftGainCoeff_half_eq :
    (∫ u in Icc (0 : ℝ) 1,
        paperUnweightedPhiLeftGainCoeff (1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) u) =
      3 / 4 ∧
    (∫ u in Icc (0 : ℝ) 1,
        repairedPhiLeftGainCoeff (1 / 2) (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) u) = 1 := by
  refine ⟨?_, integral_repairedPhiLeftGainCoeff_const_one (by norm_num) (by norm_num)⟩
  rw [integral_paperUnweightedPhiLeftGainCoeff_const_eq (by norm_num) (by norm_num)]
  norm_num

end CollocationGainReduction

end Papers.arxiv_2512_10027
