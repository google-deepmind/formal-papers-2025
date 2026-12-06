module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Alemayehu Negash, Sandhya M.
   L., Meaza Bogale, "Common Fixed Points via Rational φ-Contractive Conditions in Orbitally
   Complete Metric Spaces", arXiv:2509.06960v1, https://arxiv.org/abs/2509.06960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Preliminaries for Rational $\varphi$-Contractive Conditions in Orbitally Complete Metric Spaces

This module defines the control-function class $\Phi$, $(S, T, A)$-orbits and orbital
completeness, weak commutativity, compatibility, compatibility of type $(A)$, reciprocal
continuity, and rational $\varphi$-contractive conditions on a metric space $(X, d)$, together
with their basic properties and coincidence-commutativity lemmas.

## Main declarations

- `IsControlFunction`, `IsControlFunction.tendsto_iterate_of_pos`,
  `IsControlFunction.isComparisonFunction`: continuous nondecreasing control functions
  $\varphi : \mathbb{R}_+ \to \mathbb{R}_+$ with $0 \le \varphi(t) < t$ for $t > 0$, and the
  Singh–Meade iterate-convergence lemma connecting $\Phi$ to `IsComparisonFunction`.
- `IsSTAOrbit`, `staOrbitSet`, `IsSTAOrbitallyComplete`: $(S, T, A)$-orbits and $(S, T, A)$-orbital
  completeness at a basepoint $x_0 \in X$.
- `IsWeaklyCommuting`, `IsCompatible`, `IsCompatibleTypeA`, `IsReciprocalContinuous`,
  `IsWeaklyCommuting.isCompatible`, `IsCompatible.commute_at_coincidence`,
  `IsCompatibleTypeA.commute_at_coincidence`, `IsReciprocalContinuous.of_continuous`:
  commutativity and continuity notions for pairs of selfmaps.
- `rationalContractiveExpr`, `IsRationalPhiContractive`, `IsRationalPhiContractive₂`,
  `IsRationalPhiContractive₁`, `IsRationalPhiContractiveProd`: rational $\varphi$-contractive
  inequalities for three maps, two maps, one map, and the product variant.

## Source correspondence

- Source: `Orbitally_complete_metric_spaces.tex` (`arXiv:2509.06960v1`)
- Section 2 (`Preliminaries`):
  - Definition 2.1, Eq. (2.1): `IsSTAOrbit`, `staOrbitSet`
  - Definition 2.2: `IsSTAOrbitallyComplete`
  - Definition 2.3: `IsWeaklyCommuting`
  - Definition 2.6: `IsCompatible`, `IsWeaklyCommuting.isCompatible`
  - Definition 2.7: `IsCompatibleTypeA`
  - Lemma 2.8: `IsCompatible.commute_at_coincidence`, `IsCompatibleTypeA.commute_at_coincidence`
  - Definition 2.9: `IsReciprocalContinuous`, `IsReciprocalContinuous.of_continuous`
  - Lemma 2.10: `IsControlFunction`, `IsControlFunction.tendsto_iterate_of_pos`,
    `IsControlFunction.isComparisonFunction`
  - Definition 2.11, Eqs. (2.3), (2.4), (2.5):
    `rationalContractiveExpr`, `IsRationalPhiContractive`, `IsRationalPhiContractive₂`,
    `IsRationalPhiContractive₁`
- Section 4, Note 4.9, Eq. (4.2): `IsRationalPhiContractiveProd`
-/

namespace Papers.arxiv_2509_06960

public section

open Filter Set

section ControlFunctions

variable {φ : ℝ → ℝ}

/-- A real function $\varphi : \mathbb{R} \to \mathbb{R}$ belongs to the control-function class
$\Phi$ if it is continuous on $[0, \infty)$, maps $[0, \infty)$ into $[0, \infty)$, is
monotonically increasing on $[0, \infty)$, and satisfies $\varphi(t) < t$ for every $t > 0$. -/
@[nolint defsWithUnderscore]
def IsControlFunction (φ : ℝ → ℝ) : Prop :=
  ContinuousOn φ (Ici 0) ∧ MapsTo φ (Ici 0) (Ici 0) ∧ MonotoneOn φ (Ici 0) ∧
    ∀ t > 0, φ t < t

/-- Unfolding identity for `IsControlFunction φ`. -/
lemma isControlFunction_def (φ : ℝ → ℝ) :
    IsControlFunction φ = (ContinuousOn φ (Ici 0) ∧ MapsTo φ (Ici 0) (Ici 0) ∧
      MonotoneOn φ (Ici 0) ∧ ∀ t > 0, φ t < t) := by
  exact rfl

/-- Characterization of `IsControlFunction φ`. -/
@[simp, grind =]
lemma isControlFunction_iff :
    IsControlFunction φ ↔ ContinuousOn φ (Ici 0) ∧ MapsTo φ (Ici 0) (Ici 0) ∧
      MonotoneOn φ (Ici 0) ∧ ∀ t > 0, φ t < t := by
  exact Iff.rfl

/-- Continuity on $[0, \infty)$ of a control function in $\Phi$. -/
lemma IsControlFunction.continuousOn (hφ : IsControlFunction φ) :
    ContinuousOn φ (Ici 0) := hφ.1

/-- Nonnegativity preservation of a control function in $\Phi$. -/
lemma IsControlFunction.mapsTo (hφ : IsControlFunction φ) :
    MapsTo φ (Ici 0) (Ici 0) := hφ.2.1

/-- Monotonicity on $[0, \infty)$ of a control function in $\Phi$. -/
lemma IsControlFunction.monotoneOn (hφ : IsControlFunction φ) :
    MonotoneOn φ (Ici 0) := hφ.2.2.1

/-- Strict sub-identity property $\varphi(t) < t$ for $t > 0$. -/
lemma IsControlFunction.apply_lt_self (hφ : IsControlFunction φ) {t : ℝ} (ht : 0 < t) :
    φ t < t := hφ.2.2.2 t ht

/-- Nonnegativity $\varphi(t) \ge 0$ for $t \ge 0$. -/
lemma IsControlFunction.apply_nonneg (hφ : IsControlFunction φ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ φ t := hφ.mapsTo ht

/-- Singh–Meade iterate convergence lemma: for every $\varphi \in \Phi$ and $t > 0$,
$\lim_{n \to \infty} \varphi^{[n]}(t) = 0$. -/
theorem IsControlFunction.tendsto_iterate_of_pos (hφ : IsControlFunction φ) {t : ℝ}
    (ht : 0 < t) : Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds 0) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (φ^[n]) t := fun n ↦ (hφ.mapsTo.iterate n) (le_of_lt ht)
  have hanti : Antitone (fun n ↦ (φ^[n]) t) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [Function.iterate_succ_apply']
    rcases (hnonneg n).eq_or_lt with h0 | hpos
    · rw [← h0]
      have h0le : φ 0 ≤ φ 1 := hφ.monotoneOn le_rfl zero_le_one zero_le_one
      have h1lt : φ 1 < 1 := hφ.apply_lt_self zero_lt_one
      have h0eps : ∀ ε > 0, φ 0 ≤ ε := fun ε hε ↦ by
        rcases le_or_gt 1 ε with h1ε | hε1
        · linarith
        · exact le_trans (hφ.monotoneOn le_rfl (le_of_lt hε) (le_of_lt hε))
            (le_of_lt (hφ.apply_lt_self hε))
      by_contra hgt
      push Not at hgt
      linarith [h0eps (φ 0 / 2) (half_pos hgt)]
    · exact le_of_lt (hφ.apply_lt_self hpos)
  have hbdd : BddBelow (range fun n ↦ (φ^[n]) t) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg n⟩
  have htend : Tendsto (fun n ↦ (φ^[n]) t) atTop (nhds (⨅ n, (φ^[n]) t)) :=
    tendsto_atTop_ciInf hanti hbdd
  set L : ℝ := ⨅ n, (φ^[n]) t
  have hL0 : 0 ≤ L := le_ciInf hnonneg
  suffices hL : L = 0 by simpa [hL] using htend
  by_contra hLne
  have hLpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hLne)
  have hφ_tend : Tendsto (fun n ↦ φ ((φ^[n]) t)) atTop (nhds (φ L)) :=
    (hφ.continuousOn L hL0).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
        (Eventually.of_forall hnonneg))
  have hshift : Tendsto (fun n ↦ φ ((φ^[n]) t)) atTop (nhds L) := by
    have h1 := (tendsto_add_atTop_iff_nat 1).mpr htend
    simpa [Function.iterate_succ_apply'] using h1
  have hfix : φ L = L := tendsto_nhds_unique hφ_tend hshift
  linarith [hφ.apply_lt_self hLpos]

/-- Every control function in $\Phi$ is a Matkowski–Rus comparison function. -/
theorem IsControlFunction.isComparisonFunction (hφ : IsControlFunction φ) :
    IsComparisonFunction φ :=
  ⟨hφ.mapsTo, hφ.monotoneOn, fun _ ht ↦ hφ.tendsto_iterate_of_pos ht⟩

/-- Weak inequality $\varphi(t) \le t$ for $t \ge 0$. -/
lemma IsControlFunction.apply_le_self (hφ : IsControlFunction φ) {t : ℝ} (ht : 0 ≤ t) :
    φ t ≤ t := hφ.isComparisonFunction.apply_le_self ht

/-- Value at zero $\varphi(0) = 0$. -/
lemma IsControlFunction.map_zero (hφ : IsControlFunction φ) : φ 0 = 0 :=
  hφ.isComparisonFunction.map_zero

/-- Iterated bound $\varphi^{[n]}(t) \le t$ for $t \ge 0$. -/
lemma IsControlFunction.iterate_le_self (hφ : IsControlFunction φ) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : (φ^[n]) t ≤ t := hφ.isComparisonFunction.iterate_le_self n ht

/-- Monotonicity of iterates $\varphi^{[n]}$ on $[0, \infty)$. -/
lemma IsControlFunction.monotoneOn_iterate (hφ : IsControlFunction φ) (n : ℕ) :
    MonotoneOn (φ^[n]) (Ici 0) := hφ.isComparisonFunction.monotoneOn_iterate n

/-- Nonnegativity of iterates $\varphi^{[n]}(t)$ for $t \ge 0$. -/
lemma IsControlFunction.iterate_nonneg (hφ : IsControlFunction φ) (n : ℕ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ (φ^[n]) t := hφ.isComparisonFunction.iterate_nonneg n ht

/-- Linear scaling $t \mapsto c t$ with $c \in [0, 1)$ belongs to $\Phi$. -/
theorem isControlFunction_const_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) :
    IsControlFunction (fun t ↦ c * t) :=
  ⟨(continuous_const.mul continuous_id').continuousOn,
   fun _ ht ↦ mul_nonneg hc0 ht,
   fun _ _ _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hc0,
   fun _ ht ↦ mul_lt_of_lt_one_left ht hc1⟩

/-- The rational comparison function $t \mapsto t / (t + 1)$ belongs to $\Phi$. -/
theorem isControlFunction_ratComparison : IsControlFunction ratComparison := by
  refine ⟨?_, isComparisonFunction_ratComparison.mapsTo,
    isComparisonFunction_ratComparison.monotoneOn,
    fun _ ht ↦ isComparisonFunction_ratComparison.apply_lt_self ht⟩
  intro t ht
  have hne : t + 1 ≠ 0 := by linarith [show (0 : ℝ) ≤ t from ht]
  exact (continuousAt_id.div (continuousAt_id.add continuousAt_const) hne).continuousWithinAt

end ControlFunctions

section Orbits

universe u

variable {X : Type u}

/-- A sequence $x : \mathbb{N} \to X$ starting at $x(0) = x_0$ generates an $(S, T, A)$-orbit
at $x_0$ if $A(x(n)) = S(x(n - 1))$ for odd $n \ge 1$ and $A(x(n)) = T(x(n - 1))$ for even
$n \ge 2$. -/
@[nolint defsWithUnderscore]
def IsSTAOrbit (S T A : X → X) (x₀ : X) (x : ℕ → X) : Prop :=
  x 0 = x₀ ∧ ∀ n : ℕ, A (x (n + 1)) = if Even n then S (x n) else T (x n)

/-- Unfolding identity for `IsSTAOrbit S T A x₀ x`. -/
lemma isSTAOrbit_def (S T A : X → X) (x₀ : X) (x : ℕ → X) :
    IsSTAOrbit S T A x₀ x =
      (x 0 = x₀ ∧ ∀ n : ℕ, A (x (n + 1)) = if Even n then S (x n) else T (x n)) := by
  exact rfl

/-- Characterization of `IsSTAOrbit S T A x₀ x`. -/
@[simp, grind =]
lemma isSTAOrbit_iff {S T A : X → X} {x₀ : X} {x : ℕ → X} :
    IsSTAOrbit S T A x₀ x ↔
      x 0 = x₀ ∧ ∀ n : ℕ, A (x (n + 1)) = if Even n then S (x n) else T (x n) := by
  exact Iff.rfl

/-- Odd-index step $A(x_{2k+1}) = S(x_{2k})$ of an $(S, T, A)$-orbit. -/
lemma IsSTAOrbit.apply_two_mul_add_one {S T A : X → X} {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) (k : ℕ) : A (x (2 * k + 1)) = S (x (2 * k)) := by
  simpa using hx.2 (2 * k)

/-- Even-index step $A(x_{2k+2}) = T(x_{2k+1})$ of an $(S, T, A)$-orbit. -/
lemma IsSTAOrbit.apply_two_mul_add_two {S T A : X → X} {x₀ : X} {x : ℕ → X}
    (hx : IsSTAOrbit S T A x₀ x) (k : ℕ) : A (x (2 * k + 2)) = T (x (2 * k + 1)) := by
  have hodd : ¬ Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  simpa [hodd] using hx.2 (2 * k + 1)

/-- The $(S, T, A)$-orbit set $\mathcal{O}_{STA}(x_0) = \{A(x_{n+1}) \mid n \in \mathbb{N}\}$
associated to an orbit sequence $x$. -/
@[nolint defsWithUnderscore]
def staOrbitSet (A : X → X) (x : ℕ → X) : Set X :=
  range fun n : ℕ ↦ A (x (n + 1))

/-- Unfolding identity for `staOrbitSet`. -/
lemma staOrbitSet_def (A : X → X) (x : ℕ → X) :
    staOrbitSet A x = range fun n : ℕ ↦ A (x (n + 1)) := by
  exact rfl

/-- Membership characterization for `staOrbitSet`. -/
@[simp]
lemma mem_staOrbitSet {A : X → X} {x : ℕ → X} {y : X} :
    y ∈ staOrbitSet A x ↔ ∃ n : ℕ, A (x (n + 1)) = y := by
  exact Iff.rfl

/-- Every term $A(x_{n+1})$ belongs to $\mathcal{O}_{STA}(x_0)$. -/
lemma apply_mem_staOrbitSet (A : X → X) (x : ℕ → X) (n : ℕ) :
    A (x (n + 1)) ∈ staOrbitSet A x := ⟨n, rfl⟩

end Orbits

section Commutativity

universe u

variable {X : Type u} [PseudoMetricSpace X]

/-- A space $(X, d)$ is $(S, T, A)$-orbitally complete along an orbit sequence $x$ at $x_0$
if every Cauchy sequence taking values in $\mathcal{O}_{STA}(x_0)$ converges in $X$. -/
@[nolint defsWithUnderscore]
def IsSTAOrbitallyComplete (S T A : X → X) (x₀ : X) (x : ℕ → X) : Prop :=
  IsSTAOrbit S T A x₀ x ∧
    ∀ c : ℕ → X, (∀ n : ℕ, c n ∈ staOrbitSet A x) → CauchySeq c →
      ∃ u : X, Tendsto c atTop (nhds u)

/-- Unfolding identity for `IsSTAOrbitallyComplete`. -/
lemma isSTAOrbitallyComplete_def (S T A : X → X) (x₀ : X) (x : ℕ → X) :
    IsSTAOrbitallyComplete S T A x₀ x = (IsSTAOrbit S T A x₀ x ∧
      ∀ c : ℕ → X, (∀ n : ℕ, c n ∈ staOrbitSet A x) → CauchySeq c →
        ∃ u : X, Tendsto c atTop (nhds u)) := by
  exact rfl

/-- Characterization of `IsSTAOrbitallyComplete`. -/
@[simp, grind =]
lemma isSTAOrbitallyComplete_iff {S T A : X → X} {x₀ : X} {x : ℕ → X} :
    IsSTAOrbitallyComplete S T A x₀ x ↔ IsSTAOrbit S T A x₀ x ∧
      ∀ c : ℕ → X, (∀ n : ℕ, c n ∈ staOrbitSet A x) → CauchySeq c →
        ∃ u : X, Tendsto c atTop (nhds u) := by
  exact Iff.rfl

/-- Two selfmaps $A, S : X \to X$ are *weakly commuting* on $X$ if
$d(S(Ax), A(Sx)) \le d(Ax, Sx)$ for all $x \in X$. -/
@[nolint defsWithUnderscore]
def IsWeaklyCommuting (A S : X → X) : Prop :=
  ∀ x : X, dist (S (A x)) (A (S x)) ≤ dist (A x) (S x)

/-- Unfolding identity for `IsWeaklyCommuting`. -/
lemma isWeaklyCommuting_def (A S : X → X) :
    IsWeaklyCommuting A S = ∀ x : X, dist (S (A x)) (A (S x)) ≤ dist (A x) (S x) := by
  exact rfl

/-- Characterization of `IsWeaklyCommuting`. -/
@[simp, grind =]
lemma isWeaklyCommuting_iff {A S : X → X} :
    IsWeaklyCommuting A S ↔ ∀ x : X, dist (S (A x)) (A (S x)) ≤ dist (A x) (S x) := by
  exact Iff.rfl

/-- Two selfmaps $A, S : X \to X$ are *compatible* if $\lim_{n \to \infty} d(S(Ax_n), A(Sx_n)) = 0$
whenever $A x_n \to t$ and $S x_n \to t$ for some $t \in X$. -/
@[nolint defsWithUnderscore]
def IsCompatible (A S : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X), Tendsto (fun n ↦ A (x n)) atTop (nhds t) →
    Tendsto (fun n ↦ S (x n)) atTop (nhds t) →
    Tendsto (fun n ↦ dist (S (A (x n))) (A (S (x n)))) atTop (nhds 0)

/-- Unfolding identity for `IsCompatible`. -/
lemma isCompatible_def (A S : X → X) :
    IsCompatible A S = ∀ (x : ℕ → X) (t : X), Tendsto (fun n ↦ A (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ S (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ dist (S (A (x n))) (A (S (x n)))) atTop (nhds 0) := by
  exact rfl

/-- Characterization of `IsCompatible`. -/
@[simp, grind =]
lemma isCompatible_iff {A S : X → X} :
    IsCompatible A S ↔ ∀ (x : ℕ → X) (t : X), Tendsto (fun n ↦ A (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ S (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ dist (S (A (x n))) (A (S (x n)))) atTop (nhds 0) := by
  exact Iff.rfl

/-- Every weakly commuting pair of selfmaps is compatible. -/
theorem IsWeaklyCommuting.isCompatible {A S : X → X} (h : IsWeaklyCommuting A S) :
    IsCompatible A S := by
  intro x t hA hS
  have hdist : Tendsto (fun n ↦ dist (A (x n)) (S (x n))) atTop (nhds (dist t t)) :=
    hA.dist hS
  rw [dist_self] at hdist
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdist
    (fun _ ↦ dist_nonneg) (fun n ↦ h (x n))

/-- Two selfmaps $A, S : X \to X$ are *compatible of type $(A)$* if
$\lim_{n \to \infty} d(S(Ax_n), S(Sx_n)) = 0$ and $\lim_{n \to \infty} d(S(Ax_n), A(Ax_n)) = 0$
whenever $A x_n \to t$ and $S x_n \to t$ for some $t \in X$. -/
@[nolint defsWithUnderscore]
def IsCompatibleTypeA (A S : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X), Tendsto (fun n ↦ A (x n)) atTop (nhds t) →
    Tendsto (fun n ↦ S (x n)) atTop (nhds t) →
    Tendsto (fun n ↦ dist (S (A (x n))) (S (S (x n)))) atTop (nhds 0) ∧
    Tendsto (fun n ↦ dist (S (A (x n))) (A (A (x n)))) atTop (nhds 0)

/-- Unfolding identity for `IsCompatibleTypeA`. -/
lemma isCompatibleTypeA_def (A S : X → X) :
    IsCompatibleTypeA A S = ∀ (x : ℕ → X) (t : X), Tendsto (fun n ↦ A (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ S (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ dist (S (A (x n))) (S (S (x n)))) atTop (nhds 0) ∧
      Tendsto (fun n ↦ dist (S (A (x n))) (A (A (x n)))) atTop (nhds 0) := by
  exact rfl

/-- Characterization of `IsCompatibleTypeA`. -/
@[simp, grind =]
lemma isCompatibleTypeA_iff {A S : X → X} :
    IsCompatibleTypeA A S ↔ ∀ (x : ℕ → X) (t : X), Tendsto (fun n ↦ A (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ S (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ dist (S (A (x n))) (S (S (x n)))) atTop (nhds 0) ∧
      Tendsto (fun n ↦ dist (S (A (x n))) (A (A (x n)))) atTop (nhds 0) := by
  exact Iff.rfl

/-- Two selfmaps $A, S : X \to X$ are *reciprocal continuous* on $X$ if
$A(Sx_n) \to At$ and $S(Ax_n) \to St$ whenever $Ax_n \to t$ and $Sx_n \to t$. -/
@[nolint defsWithUnderscore]
def IsReciprocalContinuous (A S : X → X) : Prop :=
  ∀ (x : ℕ → X) (t : X), Tendsto (fun n ↦ A (x n)) atTop (nhds t) →
    Tendsto (fun n ↦ S (x n)) atTop (nhds t) →
    Tendsto (fun n ↦ A (S (x n))) atTop (nhds (A t)) ∧
    Tendsto (fun n ↦ S (A (x n))) atTop (nhds (S t))

/-- Unfolding identity for `IsReciprocalContinuous`. -/
lemma isReciprocalContinuous_def (A S : X → X) :
    IsReciprocalContinuous A S = ∀ (x : ℕ → X) (t : X), Tendsto (fun n ↦ A (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ S (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ A (S (x n))) atTop (nhds (A t)) ∧
      Tendsto (fun n ↦ S (A (x n))) atTop (nhds (S t)) := by
  exact rfl

/-- Characterization of `IsReciprocalContinuous`. -/
@[simp, grind =]
lemma isReciprocalContinuous_iff {A S : X → X} :
    IsReciprocalContinuous A S ↔ ∀ (x : ℕ → X) (t : X), Tendsto (fun n ↦ A (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ S (x n)) atTop (nhds t) →
      Tendsto (fun n ↦ A (S (x n))) atTop (nhds (A t)) ∧
      Tendsto (fun n ↦ S (A (x n))) atTop (nhds (S t)) := by
  exact Iff.rfl

/-- Every pair of continuous selfmaps is reciprocal continuous. -/
theorem IsReciprocalContinuous.of_continuous {A S : X → X} (hA : Continuous A)
    (hS : Continuous S) : IsReciprocalContinuous A S :=
  fun _ _ hxA hxS ↦ ⟨(hA.tendsto _).comp hxS, (hS.tendsto _).comp hxA⟩

end Commutativity

section CoincidenceAndContractions

universe u

variable {X : Type u} [MetricSpace X]

/-- Compatible selfmaps commute at every coincidence point ($Au = Su \implies S(Au) = A(Su)$). -/
theorem IsCompatible.commute_at_coincidence {A S : X → X} (h : IsCompatible A S)
    {u : X} (hu : A u = S u) : S (A u) = A (S u) := by
  have hconst : Tendsto (fun _ : ℕ ↦ dist (S (A u)) (A (S u))) atTop (nhds 0) :=
    h (fun _ ↦ u) (A u) tendsto_const_nhds (by simp [hu])
  exact dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)

/-- Selfmaps compatible of type $(A)$ commute at every coincidence point. -/
theorem IsCompatibleTypeA.commute_at_coincidence {A S : X → X} (h : IsCompatibleTypeA A S)
    {u : X} (hu : A u = S u) : S (A u) = A (S u) := by
  obtain ⟨h1, h2⟩ := h (fun _ ↦ u) (A u) tendsto_const_nhds (by simp [hu])
  have e1 : S (A u) = S (S u) := dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h1)
  have e2 : S (A u) = A (A u) := dist_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h2)
  rw [e2, hu]

/-- The rational maximum expression
$\max\{d(Ax, Ay), \frac{d(Ax, Sx)\,d(Ay, Ty)}{d(Ax, Ay)}, \frac{d(Ax, Ty)\,d(Ay, Sx)}{d(Ax, Ay)}\}$
appearing in the rational $\varphi$-contractive condition. -/
@[nolint defsWithUnderscore]
noncomputable def rationalContractiveExpr (S T A : X → X) (x y : X) : ℝ :=
  max (dist (A x) (A y))
    (max (dist (A x) (S x) * dist (A y) (T y) / dist (A x) (A y))
         (dist (A x) (T y) * dist (A y) (S x) / dist (A x) (A y)))

/-- Unfolding identity for `rationalContractiveExpr`. -/
lemma rationalContractiveExpr_def (S T A : X → X) (x y : X) :
    rationalContractiveExpr S T A x y =
      max (dist (A x) (A y))
        (max (dist (A x) (S x) * dist (A y) (T y) / dist (A x) (A y))
             (dist (A x) (T y) * dist (A y) (S x) / dist (A x) (A y))) := by
  exact rfl

/-- Nonnegativity of `rationalContractiveExpr S T A x y`. -/
lemma rationalContractiveExpr_nonneg (S T A : X → X) (x y : X) :
    0 ≤ rationalContractiveExpr S T A x y :=
  le_max_of_le_left dist_nonneg

/-- Three selfmaps $(S, T, A)$ satisfy the *rational $\varphi$-contractive condition* for
$\varphi \in \Phi$ if $d(Sx, Ty) \le \varphi(M_{S,T,A}(x, y))$ whenever $Ax \ne Ay$, and
$d(Sx, Ty) = 0$ whenever $d(Ax, Ay) = 0$. -/
@[nolint defsWithUnderscore]
def IsRationalPhiContractive (φ : ℝ → ℝ) (S T A : X → X) : Prop :=
  IsControlFunction φ ∧
    ∀ x y : X, (A x ≠ A y → dist (S x) (T y) ≤ φ (rationalContractiveExpr S T A x y)) ∧
      (dist (A x) (A y) = 0 → dist (S x) (T y) = 0)

/-- Unfolding identity for `IsRationalPhiContractive`. -/
lemma isRationalPhiContractive_def (φ : ℝ → ℝ) (S T A : X → X) :
    IsRationalPhiContractive φ S T A = (IsControlFunction φ ∧
      ∀ x y : X, (A x ≠ A y → dist (S x) (T y) ≤ φ (rationalContractiveExpr S T A x y)) ∧
        (dist (A x) (A y) = 0 → dist (S x) (T y) = 0)) := by
  exact rfl

/-- Characterization of `IsRationalPhiContractive`. -/
@[simp, grind =]
lemma isRationalPhiContractive_iff {φ : ℝ → ℝ} {S T A : X → X} :
    IsRationalPhiContractive φ S T A ↔ IsControlFunction φ ∧
      ∀ x y : X, (A x ≠ A y → dist (S x) (T y) ≤ φ (rationalContractiveExpr S T A x y)) ∧
        (dist (A x) (A y) = 0 → dist (S x) (T y) = 0) := by
  exact Iff.rfl

/-- Contraction bound when $Ax \ne Ay$. -/
lemma IsRationalPhiContractive.dist_le {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x y : X} (hxy : A x ≠ A y) :
    dist (S x) (T y) ≤ φ (rationalContractiveExpr S T A x y) := (h.2 x y).1 hxy

/-- Coincidence preservation $Ax = Ay \implies Sx = Ty$. -/
lemma IsRationalPhiContractive.eq_of_apply_eq {φ : ℝ → ℝ} {S T A : X → X}
    (h : IsRationalPhiContractive φ S T A) {x y : X} (hxy : A x = A y) :
    S x = T y := dist_eq_zero.mp ((h.2 x y).2 (dist_eq_zero.mpr hxy))

/-- Two-map specialization ($S = T$) of the rational $\varphi$-contractive condition. -/
@[nolint defsWithUnderscore]
def IsRationalPhiContractive₂ (φ : ℝ → ℝ) (S A : X → X) : Prop :=
  IsRationalPhiContractive φ S S A

/-- Unfolding identity for `IsRationalPhiContractive₂`. -/
lemma isRationalPhiContractive₂_def (φ : ℝ → ℝ) (S A : X → X) :
    IsRationalPhiContractive₂ φ S A = IsRationalPhiContractive φ S S A := by
  exact rfl

/-- Characterization of `IsRationalPhiContractive₂`. -/
@[simp, grind =]
lemma isRationalPhiContractive₂_iff {φ : ℝ → ℝ} {S A : X → X} :
    IsRationalPhiContractive₂ φ S A ↔ IsRationalPhiContractive φ S S A := by
  exact Iff.rfl

/-- Single-map specialization ($S = T$, $A = \mathrm{id}$) of the rational $\varphi$-contractive
condition. -/
@[nolint defsWithUnderscore]
def IsRationalPhiContractive₁ (φ : ℝ → ℝ) (S : X → X) : Prop :=
  IsRationalPhiContractive φ S S id

/-- Unfolding identity for `IsRationalPhiContractive₁`. -/
lemma isRationalPhiContractive₁_def (φ : ℝ → ℝ) (S : X → X) :
    IsRationalPhiContractive₁ φ S = IsRationalPhiContractive φ S S id := by
  exact rfl

/-- Characterization of `IsRationalPhiContractive₁`. -/
@[simp, grind =]
lemma isRationalPhiContractive₁_iff {φ : ℝ → ℝ} {S : X → X} :
    IsRationalPhiContractive₁ φ S ↔ IsRationalPhiContractive φ S S id := by
  exact Iff.rfl

/-- Product-form rational $\varphi$-contractive inequality (without denominator division) from
Note 4.9 (Eq. (4.2)). -/
@[nolint defsWithUnderscore]
def IsRationalPhiContractiveProd (φ : ℝ → ℝ) (S T A : X → X) : Prop :=
  IsControlFunction φ ∧
    ∀ x y : X, dist (S x) (T y) * dist (A x) (A y) ≤
      φ (max (dist (A x) (A y) ^ 2)
        (max (dist (A x) (S x) * dist (A y) (T y))
             (dist (A x) (T y) * dist (A y) (S x))))

/-- Unfolding identity for `IsRationalPhiContractiveProd`. -/
lemma isRationalPhiContractiveProd_def (φ : ℝ → ℝ) (S T A : X → X) :
    IsRationalPhiContractiveProd φ S T A = (IsControlFunction φ ∧
      ∀ x y : X, dist (S x) (T y) * dist (A x) (A y) ≤
        φ (max (dist (A x) (A y) ^ 2)
          (max (dist (A x) (S x) * dist (A y) (T y))
               (dist (A x) (T y) * dist (A y) (S x))))) := by
  exact rfl

/-- Characterization of `IsRationalPhiContractiveProd`. -/
@[simp, grind =]
lemma isRationalPhiContractiveProd_iff {φ : ℝ → ℝ} {S T A : X → X} :
    IsRationalPhiContractiveProd φ S T A ↔ IsControlFunction φ ∧
      ∀ x y : X, dist (S x) (T y) * dist (A x) (A y) ≤
        φ (max (dist (A x) (A y) ^ 2)
          (max (dist (A x) (S x) * dist (A y) (T y))
               (dist (A x) (T y) * dist (A y) (S x)))) := by
  exact Iff.rfl

end CoincidenceAndContractions

end

end Papers.arxiv_2509_06960
