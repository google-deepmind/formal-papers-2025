module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kuehn, Pascal Sedlmeier,
   "Stability of N-front and N-back solutions in the Barkley model", arXiv:2502.08349,
   https://arxiv.org/abs/2502.08349. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.TwistedHeteroclinic.FastSlowLoop
public import PaperLib.Dynamics.Flow.TwistedHeteroclinic.MultiPulse
public import Papers.arxiv_2502_08349.AsymptoticIntegrals

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Singular Loop, Persisted Twisted Heteroclinic Loop, and Mass Operator for the Barkley Model

This module formalizes in Lean the slow-fast singular loop construction, Fenichel-Deng
persistence of the twisted heteroclinic loop, asymptotic decay and positivity hypotheses
(`H_2`-`H_6`, Theorem 3.11, Appendices A-B), and the Melnikov-Evans mass-operator negativity
theorem (`H_7`, Theorem 3.14) for Christian Kuehn and Pascal Sedlmeier, *"Stability of
$N$-front and $N$-back solutions in the Barkley model"*, `arXiv:2502.08349`:

1. **Barkley slow-fast formulation (`barkleySlowPsi`, `barkleyKappa1`, `barkleyKappa2`,
   `barkleyODEVecField_eq_fastSlowVecField`)**: exact identification of `barkleyODEVecField` at
   wave speed $c = -(\mu + \zeta)$ with `PaperLib.Dynamics.fastSlowVecField`.
2. **Singular fast-slow heteroclinic loop (`barkleyK10`, `barkleyK20`, `barkleyUdom`,
   `barkleyWParam`, `barkley_isFastSlowSingularLoop`)**: compact slow manifold subsets
   $K_{1,0} \subset M_1$ and $K_{2,0} \subset M_2(r)$ (`(R5)`), explicit open parameter/slow
   domains avoiding both the $q = 0$ fold at $u = 21/10$ and the $u = c$ pole, and verification
   of all `(S0)`-`(S3)` clauses of `PaperLib.Dynamics.IsFastSlowSingularLoop`.
3. **Persisted twisted heteroclinic loop (`barkley_persisted_twisted_loop`,
   `barkley_persisted_loop_tendsto_thm311`, `barkley_persisted_loop_twist_H6`)**: application of
   `PaperLib.Dynamics.fenichel_deng_fastSlow_twisted_loop_persistence` in the double-twisted regime
   $r \in (2/3, 253/350)$, yielding `Dynamics.IsSandstedeTwistedLoop`, equilibrium and zero
   adjoint convergence as $\xi \to +\infty$ (Theorem 3.11), and all four strict twist inner
   product inequalities (`H_6`, Appendices A-B).
4. **Barkley mass operator and Theorem 3.14 (`barkleyMassOp`, `contDiffOn_barkleyMassOp`,
   `barkleyMassOp_apply_deriv_eq_dmu`, `barkley_melnikov_evans_negative`)**: $C^3$ regularity of
   the $3 \times 3$ mass operator on $\Omega \times W$, exact derivative identity
   $\mathcal{B}(\gamma, \omega)\dot{\gamma} = \partial_\mu \mathcal{F}(\gamma, \omega)$
   (`\eqref{dmu}`), and strict negativity $M_f(\varepsilon) < 0$ and $M_b(\varepsilon) < 0$
   (`PaperLib.Dynamics.IsSandstedeStableMassOperator`, Hypothesis `H_7`) for small
   $\varepsilon > 0$.

## Main declarations

* `Papers.arxiv_2502_08349.barkleySlowPsi`, `Papers.arxiv_2502_08349.barkleyKappa1`,
  `Papers.arxiv_2502_08349.barkleyKappa2`,
  `Papers.arxiv_2502_08349.barkleyODEVecField_eq_fastSlowVecField`.
* `Papers.arxiv_2502_08349.barkleyK10`, `Papers.arxiv_2502_08349.barkleyK20`,
  `Papers.arxiv_2502_08349.barkleyUdom`, `Papers.arxiv_2502_08349.barkleyWParam`,
  `Papers.arxiv_2502_08349.neg_barkleyMu0_add_lt_barkleyUb_of_pos`,
  `Papers.arxiv_2502_08349.barkley_isFastSlowSingularLoop`.
* `Papers.arxiv_2502_08349.barkley_transverse_crossing_cor39`,
  `Papers.arxiv_2502_08349.barkley_persisted_twisted_loop`,
  `Papers.arxiv_2502_08349.barkley_persisted_loop_tendsto_thm311`,
  `Papers.arxiv_2502_08349.barkley_persisted_loop_twist_H6`.
* `Papers.arxiv_2502_08349.barkleyMassOp`,
  `Papers.arxiv_2502_08349.contDiffOn_barkleyMassOp`,
  `Papers.arxiv_2502_08349.barkleyMassOp_apply_deriv_eq_dmu`,
  `Papers.arxiv_2502_08349.isSandstedeStableMassOperator_barkley_eventually`,
  `Papers.arxiv_2502_08349.barkley_melnikov_evans_negative`.

## Source correspondence

* Section 3.1 `(R5)`-`(R12)`, Sections 3.4-3.8 (`H_2`, `H_3` Corollary 3.9, `H_4` Theorem 3.11,
  `H_5`, `H_6`, Appendices A-B): `barkleySlowPsi`, `barkleyKappa1`, `barkleyKappa2`,
  `barkleyK10`, `barkleyK20`, `barkley_isFastSlowSingularLoop`,
  `barkley_transverse_crossing_cor39`, `barkley_persisted_twisted_loop`,
  `barkley_persisted_loop_tendsto_thm311`, `barkley_persisted_loop_twist_H6`.
* Section 3.10 (`H_7`), Eq. `\eqref{dmu}`, Theorem 3.14 (`\label{Melnikovtheorem}`):
  `barkleyMassOp`, `contDiffOn_barkleyMassOp`, `barkleyMassOp_apply_deriv_eq_dmu`,
  `isSandstedeStableMassOperator_barkley_eventually`, `barkley_melnikov_evans_negative`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_08349

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

/-! ### 1. Barkley Slow-Fast Formulation -/

/-- Barkley slow-subsystem vector field $\Psi_\zeta(q, u, D, \mu) = g(q, u) / (u + \mu + \zeta)$,
matching $g(q, u) / (u - c)$ under $\mu = -(\zeta + c)$. -/
noncomputable def barkleySlowPsi (ζ : ℝ) (q u _D μ : ℝ) : ℝ :=
  barkleyG q u / (u + μ + ζ)

/-- Definitional equality for `barkleySlowPsi`. -/
lemma barkleySlowPsi_def (ζ q u D μ : ℝ) :
    barkleySlowPsi ζ q u D μ = barkleyG q u / (u + μ + ζ) := by rfl

/-- Evaluation of `barkleySlowPsi`. -/
@[simp, grind =]
theorem barkleySlowPsi_apply (ζ q u D μ : ℝ) :
    barkleySlowPsi ζ q u D μ = barkleyG q u / (u + μ + ζ) := by rfl

/-- Lower critical manifold branch $\kappa_1(u) = 0$ (laminar line $M_1$). -/
def barkleyKappa1 (_u : ℝ) : ℝ := 0

/-- Definitional equality for `barkleyKappa1`. -/
lemma barkleyKappa1_def : barkleyKappa1 = fun _ ↦ (0 : ℝ) := by rfl

/-- Evaluation of `barkleyKappa1`. -/
@[simp, grind =]
theorem barkleyKappa1_apply (u : ℝ) : barkleyKappa1 u = 0 := by rfl

/-- Upper right critical manifold branch
$\kappa_2(r, u) = 1 + \sqrt{(r + u - 2) / (r + 1 / 10)}$ of $M_2(r)$. -/
noncomputable def barkleyKappa2 (r u : ℝ) : ℝ :=
  1 + Real.sqrt ((r + u - 2) / (r + 1 / 10))

/-- Definitional equality for `barkleyKappa2`. -/
lemma barkleyKappa2_def (r u : ℝ) :
    barkleyKappa2 r u = 1 + Real.sqrt ((r + u - 2) / (r + 1 / 10)) := by rfl

/-- Evaluation of `barkleyKappa2`. -/
@[simp, grind =]
theorem barkleyKappa2_apply (r u : ℝ) :
    barkleyKappa2 r u = 1 + Real.sqrt ((r + u - 2) / (r + 1 / 10)) := by rfl

/-- Identification of `barkleyKappa2` with `barkleyRightBranchQ`. -/
theorem barkleyKappa2_eq_barkleyRightBranchQ (r u : ℝ) :
    barkleyKappa2 r u = barkleyRightBranchQ r u := by rfl

/-- Evaluation of `barkleyKappa2` at $u = 2$: $\kappa_2(r, 2) = q_{f,+}(r)$. -/
theorem barkleyKappa2_two (r : ℝ) : barkleyKappa2 r 2 = barkleyQfPlus r := by
  rw [barkleyKappa2_def, barkleyQfPlus_def]
  ring_nf

/-- Evaluation of `barkleyKappa2` at $u = u_b(r)$: $\kappa_2(r, u_b(r)) = q_{b,+}(r)$. -/
theorem barkleyKappa2_barkleyUb (r : ℝ) : barkleyKappa2 r (barkleyUb r) = barkleyQbPlus r := by
  rw [barkleyKappa2_def, barkleyQbPlus_def]

/-- Strict separation $\kappa_1(u) < \kappa_2(r, u)$ between the two critical branches. -/
theorem barkleyKappa1_lt_barkleyKappa2 (r u : ℝ) :
    barkleyKappa1 u < barkleyKappa2 r u := by
  rw [barkleyKappa1_apply, barkleyKappa2_apply]
  linarith [Real.sqrt_nonneg ((r + u - 2) / (r + 1 / 10))]

/-- On the hyperbolic side $u > 2 - r$ (with $r > -1/10$), $\kappa_2(r, u) > 1$. -/
theorem one_lt_barkleyKappa2 {r u : ℝ} (hr : -1 / 10 < r) (hu : 2 - r < u) :
    1 < barkleyKappa2 r u := by
  rw [barkleyKappa2_apply]
  have hpos : 0 < (r + u - 2) / (r + 1 / 10) := div_pos (by linarith) (by linarith)
  linarith [Real.sqrt_pos.mpr hpos]

/-- Exact equality between `barkleyODEVecField` at wave speed $c = -(\mu + \zeta)$ and
`PaperLib.Dynamics.fastSlowVecField`. -/
theorem barkleyODEVecField_eq_fastSlowVecField (D μ r ε ζ : ℝ)
    (X : EuclideanSpace ℝ (Fin 3)) :
    barkleyODEVecField D μ r ε (-(μ + ζ)) X =
      PaperLib.Dynamics.fastSlowVecField
        (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
        (fun q u (ω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u ω.1 ω.2) (D, μ) ε X := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · change barkleyODEVecField D μ r ε (-(μ + ζ)) X 2 =
      PaperLib.Dynamics.fastSlowVecField
        (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
        (fun q u (ω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u ω.1 ω.2) (D, μ) ε X 2
    rw [barkleyODEVecField_apply_two, PaperLib.Dynamics.fastSlowVecField_apply_two,
      barkleySlowPsi_apply]
    rw [show X 2 - -(μ + ζ) = X 2 + μ + ζ by ring]
    ring

/-! ### 2. Critical Manifold Pieces, Open Domains, and `IsFastSlowSingularLoop` -/

/-- Compact subset $K_{1,0} = \{(0, 0, u) : u \in [a, b]\}$ of the laminar manifold $M_1$. -/
def barkleyK10 (a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X | ∃ u ∈ Icc a b, X = !₂[barkleyKappa1 u, 0, u]}

/-- Definitional equality for `barkleyK10`. -/
lemma barkleyK10_def (a b : ℝ) :
    barkleyK10 a b = {X | ∃ u ∈ Icc a b, X = !₂[barkleyKappa1 u, 0, u]} := by rfl

/-- Membership characterization for `barkleyK10`. -/
@[simp, grind =]
theorem mem_barkleyK10_iff {a b : ℝ} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ barkleyK10 a b ↔ ∃ u ∈ Icc a b, X = !₂[barkleyKappa1 u, 0, u] := by rfl

/-- Compact subset $K_{2,0} = \{(\kappa_2(r, u), 0, u) : u \in [a, b]\}$ of the turbulent
manifold $M_2(r)$. -/
noncomputable def barkleyK20 (r a b : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {X | ∃ u ∈ Icc a b, X = !₂[barkleyKappa2 r u, 0, u]}

/-- Definitional equality for `barkleyK20`. -/
lemma barkleyK20_def (r a b : ℝ) :
    barkleyK20 r a b = {X | ∃ u ∈ Icc a b, X = !₂[barkleyKappa2 r u, 0, u]} := by rfl

/-- Membership characterization for `barkleyK20`. -/
@[simp, grind =]
theorem mem_barkleyK20_iff {r a b : ℝ} {X : EuclideanSpace ℝ (Fin 3)} :
    X ∈ barkleyK20 r a b ↔ ∃ u ∈ Icc a b, X = !₂[barkleyKappa2 r u, 0, u] := by rfl

/-- Inclusion $K_{1,0} \subseteq M_1$. -/
theorem barkleyK10_subset_barkleyM1 (a b : ℝ) : barkleyK10 a b ⊆ barkleyM1 := by
  rintro X ⟨u, _, rfl⟩
  simp [mem_barkleyM1_iff]

/-- Inclusion $K_{2,0} \subseteq M_2(r)$ for $r > -1/10$ and $a \ge 2 - r$. -/
theorem barkleyK20_subset_barkleyM2 {r a b : ℝ} (hr : -1 / 10 < r) (ha : 2 - r ≤ a) :
    barkleyK20 r a b ⊆ barkleyM2 r := by
  rintro X ⟨u, hu, rfl⟩
  refine ⟨rfl, ?_⟩
  change u = 2 - r + (r + 1 / 10) * (barkleyKappa2 r u - 1) ^ 2
  rw [barkleyKappa2_apply, add_sub_cancel_left]
  have hnn : 0 ≤ (r + u - 2) / (r + 1 / 10) := div_nonneg (by linarith [hu.1]) (by linarith)
  rw [Real.sq_sqrt hnn, mul_div_cancel₀ _ (by linarith)]
  ring

/-- Compactness of $K_{1,0}$ for any $a, b \in \mathbb{R}$. -/
theorem isCompact_barkleyK10 (a b : ℝ) : IsCompact (barkleyK10 a b) := by
  have himg : barkleyK10 a b =
      (fun u : ℝ ↦ (!₂[barkleyKappa1 u, 0, u] : EuclideanSpace ℝ (Fin 3))) '' Icc a b := by
    ext X
    simp [barkleyK10, eq_comm]
  rw [himg]
  have hcont :
      Continuous (fun u : ℝ ↦ (!₂[barkleyKappa1 u, 0, u] : EuclideanSpace ℝ (Fin 3))) := by
    have heq : (fun u : ℝ ↦ (!₂[barkleyKappa1 u, 0, u] : EuclideanSpace ℝ (Fin 3))) =
        fun u ↦ !₂[0, 0, u] := funext fun u ↦ by simp
    rw [heq]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_const;
        exact continuous_const; exact continuous_id])
  exact isCompact_Icc.image hcont

/-- Compactness of $K_{2,0}$ for any $r, a, b \in \mathbb{R}$. -/
theorem isCompact_barkleyK20 (r a b : ℝ) : IsCompact (barkleyK20 r a b) := by
  have himg : barkleyK20 r a b =
      (fun u : ℝ ↦ (!₂[barkleyKappa2 r u, 0, u] : EuclideanSpace ℝ (Fin 3))) '' Icc a b := by
    ext X
    simp [barkleyK20, eq_comm]
  rw [himg]
  have hk2 : Continuous (barkleyKappa2 r) := by
    rw [funext (barkleyKappa2_def r)]
    exact continuous_const.add (Real.continuous_sqrt.comp (by fun_prop))
  have hcont :
      Continuous (fun u : ℝ ↦ (!₂[barkleyKappa2 r u, 0, u] : EuclideanSpace ℝ (Fin 3))) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ by fin_cases i <;> [exact hk2; exact continuous_const;
        exact continuous_id])
  exact isCompact_Icc.image hcont

/-- Lower slow threshold $\max(2 - r, -(\mu_0(r) + \zeta))$ for the singular loop domain. -/
noncomputable def barkleyUMin (r ζ : ℝ) : ℝ :=
  max (2 - r) (-(barkleyMu0 r + ζ))

/-- Definitional equality for `barkleyUMin`. -/
lemma barkleyUMin_def (r ζ : ℝ) :
    barkleyUMin r ζ = max (2 - r) (-(barkleyMu0 r + ζ)) := by rfl

/-- Left endpoint $a_1 = a_2 = (\mathrm{barkleyUMin}\,r\,\zeta + u_b(r)) / 2$ of the compact
slow-manifold intervals in `IsFastSlowSingularLoop`. -/
noncomputable def barkleyUMid (r ζ : ℝ) : ℝ :=
  (barkleyUMin r ζ + barkleyUb r) / 2

/-- Definitional equality for `barkleyUMid`. -/
lemma barkleyUMid_def (r ζ : ℝ) :
    barkleyUMid r ζ = (barkleyUMin r ζ + barkleyUb r) / 2 := by rfl

/-- Open slow lower cutoff strictly between $\mathrm{barkleyUMin}$ and $\mathrm{barkleyUMid}$. -/
noncomputable def barkleyULo (r ζ : ℝ) : ℝ :=
  (barkleyUMin r ζ + barkleyUMid r ζ) / 2

/-- Definitional equality for `barkleyULo`. -/
lemma barkleyULo_def (r ζ : ℝ) :
    barkleyULo r ζ = (barkleyUMin r ζ + barkleyUMid r ζ) / 2 := by rfl

/-- Open slow domain $U_{\mathrm{dom}}(r, \zeta) = (\mathrm{barkleyULo}\,r\,\zeta, 21 / 10)$
containing $[a_k, 41/20]$ while avoiding both the $M_2(r)$ fold at $2 - r$, the $u = c$ pole,
and the $M_1$ fast-saddle degeneracy at $u = 21 / 10$. -/
noncomputable def barkleyUdom (r ζ : ℝ) : Set ℝ :=
  Set.Ioo (barkleyULo r ζ) (21 / 10)

/-- Definitional equality for `barkleyUdom`. -/
lemma barkleyUdom_def (r ζ : ℝ) :
    barkleyUdom r ζ = Set.Ioo (barkleyULo r ζ) (21 / 10) := by rfl

/-- Open parameter domain $W_{D\mu}(r, \zeta) = (0, \infty) \times
(-(\mathrm{barkleyULo}\,r\,\zeta + \zeta), \infty)$ containing $(D_0(r), \mu_0(r))$. -/
noncomputable def barkleyWParam (r ζ : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (-(barkleyULo r ζ + ζ))

/-- Definitional equality for `barkleyWParam`. -/
lemma barkleyWParam_def (r ζ : ℝ) :
    barkleyWParam r ζ = Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (-(barkleyULo r ζ + ζ)) := by rfl

/-- Membership characterization for `barkleyUdom`. -/
@[simp, grind =]
theorem mem_barkleyUdom_iff {r ζ u : ℝ} :
    u ∈ barkleyUdom r ζ ↔ barkleyULo r ζ < u ∧ u < 21 / 10 := by rfl

/-- Membership characterization for `barkleyWParam`. -/
@[simp, grind =]
theorem mem_barkleyWParam_iff {r ζ : ℝ} {ω : ℝ × ℝ} :
    ω ∈ barkleyWParam r ζ ↔ 0 < ω.1 ∧ -(barkleyULo r ζ + ζ) < ω.2 := by rfl

/-- Automatic speed inequality $-(\mu_0(r) + \zeta) < u_b(r)$ in the double-twisted regime
$r \in (2/3, 253/350)$ whenever $\zeta \ge 0$. -/
theorem neg_barkleyMu0_add_lt_barkleyUb_of_pos {r ζ : ℝ} (hr : 2 / 3 < r) (hβ : r < 253 / 350)
    (hζ : 0 ≤ ζ) : -(barkleyMu0 r + ζ) < barkleyUb r := by
  linarith [barkleyMu0_add_barkleyUb_pos_of_lt hr hβ]

/-- On `barkleyUdom r ζ ×ˢ barkleyWParam r ζ`, both $D > 0$ and $u + \mu + \zeta > 0$ hold
strictly (and in particular both denominators are nonzero). -/
theorem barkleyUdom_barkleyWParam_nonzero {r ζ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} {ω : ℝ × ℝ}
    (hx : x 2 ∈ barkleyUdom r ζ) (hω : ω ∈ barkleyWParam r ζ) :
    0 < ω.1 ∧ 0 < x 2 + ω.2 + ζ ∧ ω.1 ≠ 0 ∧ x 2 + ω.2 + ζ ≠ 0 := by
  rw [mem_barkleyUdom_iff] at hx
  rw [mem_barkleyWParam_iff] at hω
  have hsum : 0 < x 2 + ω.2 + ζ := by linarith [hx.1, hω.2]
  exact ⟨hω.1, hsum, hω.1.ne', hsum.ne'⟩

private lemma barkleyUMin_order {r ζ : ℝ} (hr : 2 / 3 < r)
    (hζ : -(barkleyMu0 r + ζ) < barkleyUb r) :
    barkleyUMin r ζ < barkleyULo r ζ ∧
      barkleyULo r ζ < barkleyUMid r ζ ∧
      barkleyUMid r ζ < barkleyUb r ∧
      2 - r ≤ barkleyUMin r ζ ∧
      -(barkleyMu0 r + ζ) ≤ barkleyUMin r ζ := by
  have h2r : 2 - r < barkleyUb r := by linarith [barkleyUb_shift_pos hr]
  have hmin : barkleyUMin r ζ < barkleyUb r := max_lt h2r hζ
  have hmid : barkleyUMin r ζ < barkleyUMid r ζ := by
    rw [barkleyUMid]; linarith
  have hmid_ub : barkleyUMid r ζ < barkleyUb r := by
    rw [barkleyUMid]; linarith
  have hlo1 : barkleyUMin r ζ < barkleyULo r ζ := by
    rw [barkleyULo]; linarith
  have hlo2 : barkleyULo r ζ < barkleyUMid r ζ := by
    rw [barkleyULo]; linarith
  exact ⟨hlo1, hlo2, hmid_ub, le_max_left _ _, le_max_right _ _⟩

private lemma hasDerivAt_barkleyF_q (q u r : ℝ) :
    HasDerivAt (fun x ↦ barkleyF x u r)
      (r + u - 2 - (r + 1 / 10) * (q - 1) ^ 2 - 2 * (r + 1 / 10) * q * (q - 1)) q := by
  have heq : (fun x ↦ barkleyF x u r) =
      fun x ↦ x * (r + u - 2 - (r + 1 / 10) * (x - 1) ^ 2) := funext fun x ↦ barkleyF_def x u r
  rw [heq]
  have hsq : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) (2 * (q - 1)) q := by
    simpa [pow_one] using ((hasDerivAt_id' q).sub_const 1).fun_pow 2
  have hfac := (hasDerivAt_const q (r + u - 2)).fun_sub (hsq.const_mul (r + 1 / 10))
  exact ((hasDerivAt_id' q).fun_mul hfac).congr_deriv (by ring)

private lemma hasDerivAt_barkleyFastPhi_q (r q u D μ : ℝ) :
    HasDerivAt (fun x ↦ barkleyFastPhi r x 0 u D μ)
      (-(r + u - 2 - (r + 1 / 10) * (q - 1) ^ 2 - 2 * (r + 1 / 10) * q * (q - 1)) / D) q := by
  have heq : (fun x ↦ barkleyFastPhi r x 0 u D μ) = fun x ↦ -barkleyF x u r / D :=
    funext fun x ↦ by rw [barkleyFastPhi_def]; ring
  rw [heq]
  exact ((hasDerivAt_barkleyF_q q u r).neg.div_const D).congr_deriv (by ring)

/-- **Verification of `PaperLib.Dynamics.IsFastSlowSingularLoop` for the Barkley traveling-wave
ODE**: for every $r > 2/3$ and $\zeta \in \mathbb{R}$ satisfying the slow-sink speed condition
$-(\mu_0(r) + \zeta) < u_b(r)$, the Barkley system `(barkleyFastPhi r, barkleySlowPsi ζ)` forms
a genuine singular fast-slow heteroclinic loop on `(barkleyUdom r ζ, barkleyWParam r ζ)`. -/
theorem barkley_isFastSlowSingularLoop {r ζ : ℝ} (hr : 2 / 3 < r)
    (hζ : -(barkleyMu0 r + ζ) < barkleyUb r) :
    PaperLib.Dynamics.IsFastSlowSingularLoop
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
      (fun q u (ω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u ω.1 ω.2)
      (barkleyUdom r ζ) (barkleyWParam r ζ) (barkleyD0 r, barkleyMu0 r) 2 (barkleyUb r)
      (barkleyUMid r ζ) (41 / 20) (barkleyUMid r ζ) (41 / 20)
      barkleyKappa1 (barkleyKappa2 r)
      (barkleyQfProfile r (barkleyD0 r)) (barkleyQbProfile r (barkleyD0 r)) := by
  obtain ⟨hmin_lo, hlo_mid, hmid_ub, h2r_min, hζ_min⟩ := barkleyUMin_order hr hζ
  have hub := barkleyUb_mem_Ioo hr
  have hD₀_pos : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  have hr10 : 0 < r + 1 / 10 := by linarith
  have hUdom_open : IsOpen (barkleyUdom r ζ) := isOpen_Ioo
  have hW_open : IsOpen (barkleyWParam r ζ) := isOpen_Ioi.prod isOpen_Ioi
  have hDμ_mem : (barkleyD0 r, barkleyMu0 r) ∈ barkleyWParam r ζ := by
    rw [mem_barkleyWParam_iff]
    exact ⟨hD₀_pos, by linarith⟩
  have hΦ_cd : ContDiffOn ℝ ⊤
      (fun p : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦
        barkleyFastPhi r p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (Set.univ ×ˢ (Set.univ ×ˢ (barkleyUdom r ζ ×ˢ barkleyWParam r ζ))) := by
    have hfun : (fun p : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦
          barkleyFastPhi r p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) =
        fun p ↦ ((p.2.2.1 + p.2.2.2.2) * p.2.1 -
          p.1 * (r + p.2.2.1 - 2 - (r + 1 / 10) * (p.1 - 1) ^ 2)) / p.2.2.2.1 :=
      funext fun p ↦ by rw [barkleyFastPhi_def, barkleyF_def]
    rw [hfun]
    have hp1 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ p.1) := contDiff_fst
    have hp2 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ p.2.1) :=
      contDiff_fst.comp contDiff_snd
    have hp3 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ p.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
    have hp4 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ p.2.2.2.1) :=
      contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hp5 : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦ p.2.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))
    have hnum : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × ℝ × (ℝ × ℝ) ↦
        (p.2.2.1 + p.2.2.2.2) * p.2.1 -
          p.1 * (r + p.2.2.1 - 2 - (r + 1 / 10) * (p.1 - 1) ^ 2)) :=
      ((hp3.add hp5).mul hp2).sub
        (hp1.mul (((contDiff_const.add hp3).sub contDiff_const).sub
          (contDiff_const.mul ((hp1.sub contDiff_const).pow 2))))
    refine hnum.contDiffOn.div hp4.contDiffOn fun p hp ↦ ?_
    exact hp.2.2.2.1.ne'
  have hΨ_cd : ContDiffOn ℝ ⊤
      (fun p : ℝ × ℝ × (ℝ × ℝ) ↦ barkleySlowPsi ζ p.1 p.2.1 p.2.2.1 p.2.2.2)
      (Set.univ ×ˢ (barkleyUdom r ζ ×ˢ barkleyWParam r ζ)) := by
    have hfun : (fun p : ℝ × ℝ × (ℝ × ℝ) ↦
          barkleySlowPsi ζ p.1 p.2.1 p.2.2.1 p.2.2.2) =
        fun p ↦ (2 - p.2.1 + 2 * p.1 * (1 - p.2.1)) / (p.2.1 + p.2.2.2 + ζ) :=
      funext fun p ↦ by rw [barkleySlowPsi_apply, barkleyG_def]
    rw [hfun]
    have hq : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × (ℝ × ℝ) ↦ p.1) := contDiff_fst
    have hu : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × (ℝ × ℝ) ↦ p.2.1) := contDiff_fst.comp contDiff_snd
    have hμ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × (ℝ × ℝ) ↦ p.2.2.2) :=
      contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
    have hnum : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × (ℝ × ℝ) ↦
        2 - p.2.1 + 2 * p.1 * (1 - p.2.1)) :=
      (contDiff_const.sub hu).add ((contDiff_const.mul hq).mul (contDiff_const.sub hu))
    have hden : ContDiff ℝ ⊤ (fun p : ℝ × ℝ × (ℝ × ℝ) ↦ p.2.1 + p.2.2.2 + ζ) :=
      (hu.add hμ).add contDiff_const
    refine hnum.contDiffOn.div hden.contDiffOn fun p hp ↦ ?_
    have hlo : barkleyULo r ζ < p.2.1 := hp.2.1.1
    have hμ_gt : -(barkleyULo r ζ + ζ) < p.2.2.2 := hp.2.2.2
    linarith
  have hu21 : barkleyUb r < 2 := by linarith [hub.2]
  have hb1 : (2 : ℝ) < 41 / 20 := by norm_num
  have hIcc_sub : Icc (barkleyUMid r ζ) (41 / 20) ⊆ barkleyUdom r ζ := fun u hu ↦
    ⟨lt_of_lt_of_le hlo_mid hu.1, lt_of_le_of_lt hu.2 (by norm_num)⟩
  have hκ₁_cd : ContDiffOn ℝ ⊤ barkleyKappa1 (barkleyUdom r ζ) := by
    rw [barkleyKappa1_def]
    exact contDiffOn_const
  have hκ₂_cd : ContDiffOn ℝ ⊤ (barkleyKappa2 r) (barkleyUdom r ζ) := by
    intro u hu
    have hu_pos : 0 < r + u - 2 := by linarith [hu.1]
    have harg : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ (r + x - 2) / (r + 1 / 10)) u :=
      ((contDiffAt_const.add contDiffAt_id).sub contDiffAt_const).div_const (r + 1 / 10)
    have hsqrt := harg.sqrt (div_pos hu_pos hr10).ne'
    have hcd : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ 1 + Real.sqrt ((r + x - 2) / (r + 1 / 10))) u :=
      contDiffAt_const.add hsqrt
    refine (hcd.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ ?_)).contDiffWithinAt
    exact (barkleyKappa2_def r x).symm
  have hκ_lt : ∀ u ∈ Icc (barkleyUb r) 2, barkleyKappa1 u < barkleyKappa2 r u :=
    fun u _ ↦ barkleyKappa1_lt_barkleyKappa2 r u
  have hκ₁_sad : ∀ u ∈ Icc (barkleyUMid r ζ) (41 / 20),
      barkleyFastPhi r (barkleyKappa1 u) 0 u (barkleyD0 r) (barkleyMu0 r) = 0 ∧
        0 < deriv (fun q ↦ barkleyFastPhi r q 0 u (barkleyD0 r) (barkleyMu0 r))
          (barkleyKappa1 u) := fun u hu ↦ by
    refine ⟨?_, ?_⟩
    · simp [barkleyKappa1_apply, barkleyFastPhi_def]
    · rw [barkleyKappa1_apply,
        (hasDerivAt_barkleyFastPhi_q r 0 u (barkleyD0 r) (barkleyMu0 r)).deriv]
      have hnum : 0 < -(r + u - 2 - (r + 1 / 10) * (0 - 1) ^ 2 -
          2 * (r + 1 / 10) * 0 * (0 - 1)) := by linarith [hu.2]
      exact div_pos hnum hD₀_pos
  have hκ₂_sad : ∀ u ∈ Icc (barkleyUMid r ζ) (41 / 20),
      barkleyFastPhi r (barkleyKappa2 r u) 0 u (barkleyD0 r) (barkleyMu0 r) = 0 ∧
        0 < deriv (fun q ↦ barkleyFastPhi r q 0 u (barkleyD0 r) (barkleyMu0 r))
          (barkleyKappa2 r u) := fun u hu ↦ by
    have hu_gt : 2 - r < u := by linarith [h2r_min, hmin_lo, hlo_mid, hu.1]
    have hq_gt : 1 < barkleyKappa2 r u := one_lt_barkleyKappa2 (by linarith) hu_gt
    have hnn : 0 ≤ (r + u - 2) / (r + 1 / 10) := div_nonneg (by linarith) hr10.le
    have hpar : r + u - 2 - (r + 1 / 10) * (barkleyKappa2 r u - 1) ^ 2 = 0 := by
      rw [barkleyKappa2_apply, add_sub_cancel_left, Real.sq_sqrt hnn, mul_div_cancel₀ _ hr10.ne']
      ring
    refine ⟨?_, ?_⟩
    · rw [barkleyFastPhi_def, barkleyF_def, hpar]
      simp
    · rw [(hasDerivAt_barkleyFastPhi_q r
        (barkleyKappa2 r u) u (barkleyD0 r) (barkleyMu0 r)).deriv, hpar]
      have hnum : 0 < -(0 - 2 * (r + 1 / 10) * barkleyKappa2 r u * (barkleyKappa2 r u - 1)) := by
        have hmul : 0 < barkleyKappa2 r u * (barkleyKappa2 r u - 1) :=
          mul_pos (by linarith) (by linarith)
        nlinarith
      exact div_pos hnum hD₀_pos
  have heq_W : ∀ ω ∈ barkleyWParam r ζ,
      barkleyFastPhi r (barkleyKappa1 2) 0 2 ω.1 ω.2 = 0 ∧
      barkleySlowPsi ζ (barkleyKappa1 2) 2 ω.1 ω.2 = 0 ∧
      barkleyFastPhi r (barkleyKappa2 r (barkleyUb r)) 0 (barkleyUb r) ω.1 ω.2 = 0 ∧
      barkleySlowPsi ζ (barkleyKappa2 r (barkleyUb r)) (barkleyUb r) ω.1 ω.2 = 0 := by
    intro ω _
    obtain ⟨hM2, hH0⟩ := barkleyX2_mem_barkleyM2_inter_barkleyH0 hr
    have hM0 : barkleyX2 r ∈ barkleyM0 r := by
      rw [barkleyM0_eq_union]; exact Or.inr hM2
    have hf2 : barkleyF (barkleyQbPlus r) (barkleyUb r) r = 0 := hM0.2
    have hg2 : barkleyG (barkleyQbPlus r) (barkleyUb r) = 0 := hH0.2
    refine ⟨by simp [barkleyFastPhi_def], by simp [barkleySlowPsi_apply], ?_, ?_⟩
    · rw [barkleyKappa2_barkleyUb, barkleyFastPhi_def, hf2]; simp
    · rw [barkleyKappa2_barkleyUb, barkleySlowPsi_apply, hg2]; simp
  have hΨ₁_fun : (fun u ↦ barkleySlowPsi ζ (barkleyKappa1 u) u (barkleyD0 r) (barkleyMu0 r)) =
      barkleySlowM1 (-(barkleyMu0 r + ζ)) := by
    ext u
    rw [barkleySlowPsi_apply, barkleyKappa1_apply,
      show u + barkleyMu0 r + ζ = u - -(barkleyMu0 r + ζ) by ring]
    rfl
  have hΨ₂_fun : (fun u ↦ barkleySlowPsi ζ (barkleyKappa2 r u) u (barkleyD0 r) (barkleyMu0 r)) =
      barkleySlowM2Right r (-(barkleyMu0 r + ζ)) := by
    ext u
    rw [barkleySlowPsi_apply, barkleyKappa2_eq_barkleyRightBranchQ,
      show u + barkleyMu0 r + ζ = u - -(barkleyMu0 r + ζ) by ring]
    rfl
  have hsinks :
      deriv (fun u ↦ barkleySlowPsi ζ (barkleyKappa1 u) u (barkleyD0 r) (barkleyMu0 r)) 2 < 0 ∧
      deriv (fun u ↦ barkleySlowPsi ζ (barkleyKappa2 r u) u (barkleyD0 r) (barkleyMu0 r))
        (barkleyUb r) < 0 := by
    rw [hΨ₁_fun, hΨ₂_fun]
    exact (deriv_barkleySlow_neg_iff hr (by linarith [hub.2]) hζ.ne).mpr hζ
  have hΨ₁_pos : ∀ u ∈ Ico (barkleyUb r) 2,
      0 < barkleySlowPsi ζ (barkleyKappa1 u) u (barkleyD0 r) (barkleyMu0 r) := fun u hu ↦ by
    rw [barkleySlowPsi_apply, barkleyKappa1_apply, barkleyG_def]
    have hden : 0 < u + barkleyMu0 r + ζ := by linarith [hu.1, hζ]
    exact div_pos (by linarith [hu.2]) hden
  have hΨ₂_neg : ∀ u ∈ Ioc (barkleyUb r) 2,
      barkleySlowPsi ζ (barkleyKappa2 r u) u (barkleyD0 r) (barkleyMu0 r) < 0 := fun u hu ↦ by
    rw [barkleySlowPsi_apply]
    have hden : 0 < u + barkleyMu0 r + ζ := by linarith [hu.1, hζ]
    have hqb_pos : 0 < barkleyQbPlus r := by linarith [(barkleyQbPlus_bounds hr).1]
    have hκ₂_gt : barkleyQbPlus r < barkleyKappa2 r u := by
      rw [← barkleyKappa2_barkleyUb r, barkleyKappa2_apply, barkleyKappa2_apply]
      have hpos : 0 ≤ (r + barkleyUb r - 2) / (r + 1 / 10) :=
        div_nonneg (barkleyUb_shift_pos hr).le hr10.le
      have hlt : (r + barkleyUb r - 2) / (r + 1 / 10) < (r + u - 2) / (r + 1 / 10) :=
        div_lt_div_of_pos_right (by linarith [hu.1]) hr10
      linarith [Real.sqrt_lt_sqrt hpos hlt]
    have hG_ub : barkleyG (barkleyQbPlus r) (barkleyUb r) = 0 :=
      (barkleyX2_mem_barkleyM2_inter_barkleyH0 hr).2.2
    have h1u : 1 - u < 0 := by linarith [hub.1, hu.1]
    have hmul_lt : 2 * barkleyKappa2 r u * (1 - u) < 2 * barkleyQbPlus r * (1 - barkleyUb r) := by
      have h1 : 2 * barkleyKappa2 r u * (1 - u) < 2 * barkleyQbPlus r * (1 - u) := by nlinarith
      have h2 : 2 * barkleyQbPlus r * (1 - u) < 2 * barkleyQbPlus r * (1 - barkleyUb r) := by
        nlinarith [hu.1]
      exact lt_trans h1 h2
    have hG_neg : barkleyG (barkleyKappa2 r u) u < 0 := by
      rw [barkleyG_def]
      rw [barkleyG_def] at hG_ub
      linarith [hu.1]
    exact div_neg_of_neg_of_pos hG_neg hden
  obtain ⟨hqf_bot, hsf_bot, hqf_top, hsf_top⟩ := tendsto_barkleyQfProfile hr hD₀_pos
  obtain ⟨hqb_bot, hsb_bot, hqb_top, hsb_top⟩ := tendsto_barkleyQbProfile hr hD₀_pos
  have hsf_eq : deriv (barkleyQfProfile r (barkleyD0 r)) = barkleySfProfile r (barkleyD0 r) :=
    funext fun ξ ↦ (barkleySfProfile_def r (barkleyD0 r) ξ).symm
  have hsb_eq : deriv (barkleyQbProfile r (barkleyD0 r)) = barkleySbProfile r (barkleyD0 r) :=
    funext fun ξ ↦ (barkleySbProfile_def r (barkleyD0 r) ξ).symm
  refine ⟨hUdom_open, hW_open, hDμ_mem, hΦ_cd, hΨ_cd, hu21,
    hmid_ub, hb1, hIcc_sub, hmid_ub, hb1, hIcc_sub,
    hκ₁_cd, hκ₂_cd, hκ_lt, hκ₁_sad, hκ₂_sad, heq_W,
    hsinks.1, hsinks.2, hΨ₁_pos, hΨ₂_neg,
    contDiff_barkleyQfProfile r (barkleyD0 r), contDiff_barkleyQbProfile r (barkleyD0 r),
    deriv_barkleyQfProfile_pos hr hD₀_pos, deriv_barkleyQbProfile_neg hr hD₀_pos,
    deriv_deriv_barkleyQfProfile_eq_barkleyFastPhi hr,
    deriv_deriv_barkleyQbProfile_eq_barkleyFastPhi hr,
    by rw [barkleyKappa1_apply]; exact hqf_bot,
    hsf_eq ▸ hsf_bot,
    by rw [barkleyKappa2_two]; exact hqf_top,
    hsf_eq ▸ hsf_top,
    by rw [barkleyKappa2_barkleyUb]; exact hqb_bot,
    hsb_eq ▸ hsb_bot,
    by rw [barkleyKappa1_apply]; exact hqb_top,
    hsb_eq ▸ hsb_top⟩

/-! ### 3. Persisted Twisted Heteroclinic Loop (`H_2`–`H_6`, Thm 3.11, Appendices A–B) -/

private lemma contDiff_barkleyFastPhi_qs (r u₀ D μ : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ barkleyFastPhi r p.1 p.2 u₀ D μ) := by
  have htop : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ barkleyFastPhi r p.1 p.2 u₀ D μ) := by
    have hq : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.1) := contDiff_fst
    have hs : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ p.2) := contDiff_snd
    have hf : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ barkleyF p.1 u₀ r) := by
      have heq : (fun p : ℝ × ℝ ↦ barkleyF p.1 u₀ r) =
          fun p ↦ p.1 * (r + u₀ - 2 - (r + 1 / 10) * (p.1 - 1) ^ 2) :=
        funext fun p ↦ barkleyF_def p.1 u₀ r
      rw [heq]
      exact hq.mul (contDiff_const.sub (contDiff_const.mul ((hq.sub contDiff_const).pow 2)))
    have heq : (fun p : ℝ × ℝ ↦ barkleyFastPhi r p.1 p.2 u₀ D μ) =
        fun p ↦ ((u₀ + μ) * p.2 - barkleyF p.1 u₀ r) * D⁻¹ :=
      funext fun p ↦ by rw [barkleyFastPhi_def, div_eq_mul_inv]
    rw [heq]
    exact ((contDiff_const.mul hs).sub hf).mul contDiff_const
  exact htop.of_le (by simp)

private lemma transverse_span_of_fastMelnikovU_ne_zero
    {Φ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u₀ D μ : ℝ} {q : ℝ → ℝ}
    {zU zS : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Φ p.1 p.2 u₀ D μ))
    (hq₁ : ∀ ξ : ℝ, HasDerivAt q (deriv q ξ) ξ)
    (hq₂ : ∀ ξ : ℝ, HasDerivAt (deriv q) (Φ (q ξ) (deriv q ξ) u₀ D μ) ξ)
    (hdq0 : deriv q 0 ≠ 0)
    (hMel : PaperLib.Dynamics.fastMelnikovU
      (fun q₀ s₀ u (ω : ℝ × ℝ) ↦ Φ q₀ s₀ u ω.1 ω.2) u₀ (D, μ) q ≠ 0)
    (hzU : Dynamics.IsInhomVariationalSolOn
      (fun ξ ↦ fderiv ℝ (PaperLib.Dynamics.planarFastVecField (fun q₀ s₀ ↦ Φ q₀ s₀ u₀ D μ))
        (PaperLib.Dynamics.planarPhaseCurve q ξ))
      (fun ξ ↦ !₂[0, deriv (fun u' ↦ Φ (q ξ) (deriv q ξ) u' D μ) u₀]) (Iic 0) zU)
    (hlimU : Tendsto (fun ξ ↦ ⟪PaperLib.Dynamics.abelFastAdjoint
      (fun q₀ s₀ ↦ Φ q₀ s₀ u₀ D μ) q ξ, zU ξ⟫) atBot (𝓝 0))
    (hzS : Dynamics.IsInhomVariationalSolOn
      (fun ξ ↦ fderiv ℝ (PaperLib.Dynamics.planarFastVecField (fun q₀ s₀ ↦ Φ q₀ s₀ u₀ D μ))
        (PaperLib.Dynamics.planarPhaseCurve q ξ))
      (fun ξ ↦ !₂[0, deriv (fun u' ↦ Φ (q ξ) (deriv q ξ) u' D μ) u₀]) (Ici 0) zS)
    (hlimS : Tendsto (fun ξ ↦ ⟪PaperLib.Dynamics.abelFastAdjoint
      (fun q₀ s₀ ↦ Φ q₀ s₀ u₀ D μ) q ξ, zS ξ⟫) atTop (𝓝 0)) :
    let vOrb : EuclideanSpace ℝ (Fin 3) := !₂[deriv q 0, deriv (deriv q) 0, 0]
    let vU : EuclideanSpace ℝ (Fin 3) := !₂[zU 0 0, zU 0 1, 1]
    let vS : EuclideanSpace ℝ (Fin 3) := !₂[zS 0 0, zS 0 1, 1]
    LinearIndependent ℝ ![vOrb, vU, vS] ∧
      Submodule.span ℝ {vOrb, vU} ⊔ Submodule.span ℝ {vOrb, vS} = ⊤ := by
  intro vOrb vU vS
  have hint : Integrable (fun ξ ↦ ⟪PaperLib.Dynamics.abelFastAdjoint
      (fun q₀ s₀ ↦ Φ q₀ s₀ u₀ D μ) q ξ,
      !₂[0, deriv (fun u' ↦ Φ (q ξ) (deriv q ξ) u' D μ) u₀]⟫) := by
    by_contra hni
    exact hMel (by
      rw [PaperLib.Dynamics.fastMelnikovU_def, PaperLib.Dynamics.fastMelnikovIntegral_def]
      exact integral_undef hni)
  obtain ⟨hψ_adj, hψ_zero⟩ :=
    PaperLib.Dynamics.isAdjointVariationalSol_abelFastAdjoint
      (F := fun q₀ s₀ ↦ Φ q₀ s₀ u₀ D μ) hΦ hq₁ hq₂
  have hftc : PaperLib.Dynamics.fastMelnikovU
        (fun q₀ s₀ u (ω : ℝ × ℝ) ↦ Φ q₀ s₀ u ω.1 ω.2) u₀ (D, μ) q =
      ⟪PaperLib.Dynamics.abelFastAdjoint (fun q₀ s₀ ↦ Φ q₀ s₀ u₀ D μ) q 0, zU 0 - zS 0⟫ := by
    rw [PaperLib.Dynamics.fastMelnikovU_def, PaperLib.Dynamics.fastMelnikovIntegral_def]
    exact PaperLib.Dynamics.integral_inner_adjoint_inhom_eq_sub_at_zero
      hψ_adj hzU hlimU hzS hlimS hint
  set dq := deriv q 0
  set ddq := deriv (deriv q) 0
  set Δ := ddq * (zU 0 0 - zS 0 0) - dq * (zU 0 1 - zS 0 1)
  have hΔ_eq : Δ = PaperLib.Dynamics.fastMelnikovU
      (fun q₀ s₀ u (ω : ℝ × ℝ) ↦ Φ q₀ s₀ u ω.1 ω.2) u₀ (D, μ) q := by
    rw [hftc, hψ_zero, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_two, dotProduct, star_trivial, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    dsimp [Δ, dq, ddq]
    ring
  have hΔ : Δ ≠ 0 := hΔ_eq.symm ▸ hMel
  refine ⟨Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_, ?_⟩
  · have h0 : c 0 * dq + c 1 * zU 0 0 + c 2 * zS 0 0 = 0 := by
      simpa [Fin.sum_univ_three, vOrb, vU, vS, dq] using
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) hc
    have h1 : c 0 * ddq + c 1 * zU 0 1 + c 2 * zS 0 1 = 0 := by
      simpa [Fin.sum_univ_three, vOrb, vU, vS, ddq] using
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) hc
    have h2 : c 1 + c 2 = 0 := by
      simpa [Fin.sum_univ_three, vOrb, vU, vS] using
        congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) hc
    have hc1Δ : c 1 * Δ = 0 := by
      dsimp [Δ]
      linear_combination ddq * h0 - dq * h1 - (ddq * zS 0 0 - dq * zS 0 1) * h2
    have hc1 : c 1 = 0 := (mul_eq_zero.mp hc1Δ).resolve_right hΔ
    have hc2 : c 2 = 0 := by linarith
    have hc0dq : c 0 * dq = 0 := by linear_combination h0 - zU 0 0 * hc1 - zS 0 0 * hc2
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hc0dq).resolve_right hdq0
    fin_cases i <;> assumption
  · rw [eq_top_iff]
    intro w _
    set r0 := w 0 - w 2 * zS 0 0
    set r1 := w 1 - w 2 * zS 0 1
    set c1 := (ddq * r0 - dq * r1) / Δ
    set c0 := (r0 - c1 * (zU 0 0 - zS 0 0)) / dq
    set c2 := w 2 - c1
    have hc1_mul : c1 * Δ = ddq * r0 - dq * r1 := div_mul_cancel₀ _ hΔ
    have hc0_mul : c0 * dq = r0 - c1 * (zU 0 0 - zS 0 0) := div_mul_cancel₀ _ hdq0
    have hw_eq : (c0 • vOrb + c1 • vU) + c2 • vS = w := by
      ext i
      fin_cases i
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vOrb, vU, vS]
        change (c0 * dq + c1 * zU 0 0) + c2 * zS 0 0 = w 0
        dsimp [c2, r0] at hc0_mul ⊢
        linear_combination hc0_mul
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vOrb, vU, vS]
        change (c0 * ddq + c1 * zU 0 1) + c2 * zS 0 1 = w 1
        apply mul_left_cancel₀ hdq0
        dsimp [c2, r0, r1, Δ] at hc0_mul hc1_mul ⊢
        linear_combination ddq * hc0_mul - hc1_mul
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vOrb, vU, vS]
        change (c0 * 0 + c1 * 1) + c2 * 1 = w 2
        dsimp [c2]
        ring
    rw [← hw_eq]
    exact Submodule.add_mem_sup
      (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
      (Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

/-- **Corollary 3.9 (Transverse Manifold Crossings Along the Singular Front and Back)**: for every
$r \in (2/3, 253/350) \cup (2, +\infty)$:
1. along the singular fast front $q_f(\cdot; r, D_0(r))$ in layer $u = 2$ (connecting $K_{1,0}$ to
   $K_{2,0}$), for any slow-variation tangent trajectories $z_{f,u}$ on $(-\infty, 0]$ and
   $z_{f,s}$ on $[0, +\infty)$ decaying against the fast adjoint at $\mp\infty$, the 2D tangent
   planes $\mathrm{span}\{\dot{X}_f(0), (z_{f,u}(0), 1)\}$ of $W^u_{\alpha_0}(K_{1,0})$ and
   $\mathrm{span}\{\dot{X}_f(0), (z_{f,s}(0), 1)\}$ of $W^s_{\alpha_0}(K_{2,0})$ intersect
   transversely in $\mathbb{R}^3$ (their sum equals $\top$); and
2. along the singular fast back $q_b(\cdot; r, D_0(r))$ in layer $u = u_b(r)$ (connecting
   $K_{2,0}$ to $K_{1,0}$), the corresponding 2D tangent planes of $W^u_{\alpha_0}(K_{2,0})$ and
   $W^s_{\alpha_0}(K_{1,0})$ likewise intersect transversely in $\mathbb{R}^3$. -/
theorem barkley_transverse_crossing_cor39 {r : ℝ}
    (hmem : r ∈ Set.Ioo (2 / 3) (253 / 350) ∪ Set.Ioi 2) :
    (let qf := barkleyQfProfile r (barkleyD0 r)
      ∀ {zU zS : ℝ → EuclideanSpace ℝ (Fin 2)},
        Dynamics.IsInhomVariationalSolOn
          (fun ξ ↦ fderiv ℝ
            (PaperLib.Dynamics.planarFastVecField
              (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ 2 (barkleyD0 r) (barkleyMu0 r)))
            (PaperLib.Dynamics.planarPhaseCurve qf ξ))
          (fun ξ ↦ !₂[0, deriv (fun u' ↦ barkleyFastPhi r (qf ξ) (deriv qf ξ) u'
            (barkleyD0 r) (barkleyMu0 r)) 2]) (Iic 0) zU →
        Tendsto (fun ξ ↦ ⟪PaperLib.Dynamics.abelFastAdjoint
          (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ 2 (barkleyD0 r) (barkleyMu0 r)) qf ξ, zU ξ⟫)
          atBot (𝓝 0) →
        Dynamics.IsInhomVariationalSolOn
          (fun ξ ↦ fderiv ℝ
            (PaperLib.Dynamics.planarFastVecField
              (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ 2 (barkleyD0 r) (barkleyMu0 r)))
            (PaperLib.Dynamics.planarPhaseCurve qf ξ))
          (fun ξ ↦ !₂[0, deriv (fun u' ↦ barkleyFastPhi r (qf ξ) (deriv qf ξ) u'
            (barkleyD0 r) (barkleyMu0 r)) 2]) (Ici 0) zS →
        Tendsto (fun ξ ↦ ⟪PaperLib.Dynamics.abelFastAdjoint
          (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ 2 (barkleyD0 r) (barkleyMu0 r)) qf ξ, zS ξ⟫)
          atTop (𝓝 0) →
        let vOrb : EuclideanSpace ℝ (Fin 3) := !₂[deriv qf 0, deriv (deriv qf) 0, 0]
        let vU : EuclideanSpace ℝ (Fin 3) := !₂[zU 0 0, zU 0 1, 1]
        let vS : EuclideanSpace ℝ (Fin 3) := !₂[zS 0 0, zS 0 1, 1]
        LinearIndependent ℝ ![vOrb, vU, vS] ∧
          Submodule.span ℝ {vOrb, vU} ⊔ Submodule.span ℝ {vOrb, vS} = ⊤) ∧
    (let qb := barkleyQbProfile r (barkleyD0 r)
      ∀ {zU zS : ℝ → EuclideanSpace ℝ (Fin 2)},
        Dynamics.IsInhomVariationalSolOn
          (fun ξ ↦ fderiv ℝ
            (PaperLib.Dynamics.planarFastVecField
              (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ (barkleyUb r) (barkleyD0 r) (barkleyMu0 r)))
            (PaperLib.Dynamics.planarPhaseCurve qb ξ))
          (fun ξ ↦ !₂[0, deriv (fun u' ↦ barkleyFastPhi r (qb ξ) (deriv qb ξ) u'
            (barkleyD0 r) (barkleyMu0 r)) (barkleyUb r)]) (Iic 0) zU →
        Tendsto (fun ξ ↦ ⟪PaperLib.Dynamics.abelFastAdjoint
          (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ (barkleyUb r) (barkleyD0 r) (barkleyMu0 r))
          qb ξ, zU ξ⟫) atBot (𝓝 0) →
        Dynamics.IsInhomVariationalSolOn
          (fun ξ ↦ fderiv ℝ
            (PaperLib.Dynamics.planarFastVecField
              (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ (barkleyUb r) (barkleyD0 r) (barkleyMu0 r)))
            (PaperLib.Dynamics.planarPhaseCurve qb ξ))
          (fun ξ ↦ !₂[0, deriv (fun u' ↦ barkleyFastPhi r (qb ξ) (deriv qb ξ) u'
            (barkleyD0 r) (barkleyMu0 r)) (barkleyUb r)]) (Ici 0) zS →
        Tendsto (fun ξ ↦ ⟪PaperLib.Dynamics.abelFastAdjoint
          (fun q₀ s₀ ↦ barkleyFastPhi r q₀ s₀ (barkleyUb r) (barkleyD0 r) (barkleyMu0 r))
          qb ξ, zS ξ⟫) atTop (𝓝 0) →
        let vOrb : EuclideanSpace ℝ (Fin 3) := !₂[deriv qb 0, deriv (deriv qb) 0, 0]
        let vU : EuclideanSpace ℝ (Fin 3) := !₂[zU 0 0, zU 0 1, 1]
        let vS : EuclideanSpace ℝ (Fin 3) := !₂[zS 0 0, zS 0 1, 1]
        LinearIndependent ℝ ![vOrb, vU, vS] ∧
          Submodule.span ℝ {vOrb, vU} ⊔ Submodule.span ℝ {vOrb, vS} = ⊤) := by
  have hr : 2 / 3 < r := by
    rcases hmem with ⟨hr1, _⟩ | hr2
    · exact hr1
    · linarith [Set.mem_Ioi.mp hr2]
  have hD₀ : 0 < barkleyD0 r := (barkleyD0_pos hr).2
  obtain ⟨hMf, hMb⟩ := barkley_fastMelnikovU_ne_zero r hmem
  refine ⟨fun hzU hlimU hzS hlimS ↦
    transverse_span_of_fastMelnikovU_ne_zero
      (contDiff_barkleyFastPhi_qs r 2 (barkleyD0 r) (barkleyMu0 r))
      (fun ξ ↦ ((contDiff_barkleyQfProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt)
      (fun ξ ↦ by
        have h1 :=
          ((contDiff_barkleySfProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
        rwa [show deriv (barkleySfProfile r (barkleyD0 r)) ξ =
          deriv (deriv (barkleyQfProfile r (barkleyD0 r))) ξ from rfl,
          deriv_deriv_barkleyQfProfile_eq_barkleyFastPhi hr ξ] at h1)
      (deriv_barkleyQfProfile_pos hr hD₀ 0).ne' hMf hzU hlimU hzS hlimS,
    fun hzU hlimU hzS hlimS ↦
    transverse_span_of_fastMelnikovU_ne_zero
      (contDiff_barkleyFastPhi_qs r (barkleyUb r) (barkleyD0 r) (barkleyMu0 r))
      (fun ξ ↦ ((contDiff_barkleyQbProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt)
      (fun ξ ↦ by
        have h1 :=
          ((contDiff_barkleySbProfile r (barkleyD0 r)).differentiable (by simp) ξ).hasDerivAt
        rwa [show deriv (barkleySbProfile r (barkleyD0 r)) ξ =
          deriv (deriv (barkleyQbProfile r (barkleyD0 r))) ξ from rfl,
          deriv_deriv_barkleyQbProfile_eq_barkleyFastPhi hr ξ] at h1)
      (deriv_barkleyQbProfile_neg hr hD₀ 0).ne hMb hzU hlimU hzS hlimS⟩

private lemma tendsto_exp_smul_zero_of_tendsto_atTop
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3)} {lam : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hlam : 0 < lam) (ht : Tendsto (fun ξ ↦ Real.exp (lam * ξ) • ψ ξ) atTop (𝓝 w)) :
    Tendsto ψ atTop (𝓝 0) := by
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (-lam * ξ)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id)
  have hprod := hexp.smul ht
  rw [zero_smul] at hprod
  refine hprod.congr fun ξ ↦ ?_
  rw [smul_smul, ← Real.exp_add, show -lam * ξ + lam * ξ = 0 by ring, Real.exp_zero, one_smul]

private lemma tendsto_exp_smul_zero_of_tendsto_atBot
    {ψ : ℝ → EuclideanSpace ℝ (Fin 3)} {lam : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hlam : lam < 0) (ht : Tendsto (fun ξ ↦ Real.exp (lam * ξ) • ψ ξ) atBot (𝓝 w)) :
    Tendsto ψ atBot (𝓝 0) := by
  have hexp : Tendsto (fun ξ : ℝ ↦ Real.exp (-lam * ξ)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (neg_pos.mpr hlam) tendsto_id)
  have hprod := hexp.smul ht
  rw [zero_smul] at hprod
  refine hprod.congr fun ξ ↦ ?_
  rw [smul_smul, ← Real.exp_add, show -lam * ξ + lam * ξ = 0 by ring, Real.exp_zero, one_smul]

/-- **Theorem 3.11 (Equilibrium and Adjoint Convergence along a Twisted Loop)**: along any
`Dynamics.IsSandstedeTwistedLoop`, the primary front and back orbits converge to the equilibria
as $\xi \to \pm\infty$ and both bounded adjoint modes converge to $0$ as $\xi \to \pm\infty$. -/
theorem barkley_persisted_loop_tendsto_thm311
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)}
    {X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus : EuclideanSpace ℝ (Fin 3)}
    (hLoop : Dynamics.IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁
      lam1₂ lam2₂ lam3₂ γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus
      wfPlus wbMinus wbPlus wfMinus) :
    Tendsto γf atBot (𝓝 (X₁ ωStar)) ∧ Tendsto γf atTop (𝓝 (X₂ ωStar)) ∧
    Tendsto γb atBot (𝓝 (X₂ ωStar)) ∧ Tendsto γb atTop (𝓝 (X₁ ωStar)) ∧
    Tendsto ψf atTop (𝓝 0) ∧ Tendsto ψb atTop (𝓝 0) ∧
    Tendsto ψf atBot (𝓝 0) ∧ Tendsto ψb atBot (𝓝 0) := by
  rcases hLoop with ⟨_, _, _, _, _, _, _, hS₁, hS₂, hγf, hγb, _, _, _, _, _, _, _, hTwist, _⟩
  rcases hS₁ with ⟨_, hlam2₁, hlam3₁, _⟩
  rcases hS₂ with ⟨_, hlam2₂, hlam3₂, _⟩
  rcases hTwist with ⟨_, _, _, _, hwfP, hwbM, hwbP, hwfM, _⟩
  exact ⟨hγf.2.2.2.2.1, hγf.2.2.2.2.2, hγb.2.2.2.2.1, hγb.2.2.2.2.2,
    tendsto_exp_smul_zero_of_tendsto_atTop hlam3₂ hwfP,
    tendsto_exp_smul_zero_of_tendsto_atTop hlam3₁ hwbP,
    tendsto_exp_smul_zero_of_tendsto_atBot hlam2₁ hwfM,
    tendsto_exp_smul_zero_of_tendsto_atBot hlam2₂ hwbM⟩

/-- **Hypotheses $H_5$–$H_6$ and Appendices A–B**: along any `Dynamics.IsSandstedeTwistedLoop`,
all four twist inner products are strictly positive and all eight asymptotic tangent/adjoint
vectors are nonzero. -/
theorem barkley_persisted_loop_twist_H6
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)} {ωStar : ℝ × ℝ}
    {F : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) → EuclideanSpace ℝ (Fin 3)}
    {X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ}
    {γf γb ψf ψb : ℝ → EuclideanSpace ℝ (Fin 3)}
    {vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus : EuclideanSpace ℝ (Fin 3)}
    (hLoop : Dynamics.IsSandstedeTwistedLoop Ω W ωStar F X₁ X₂ lam1₁ lam2₁ lam3₁
      lam1₂ lam2₂ lam3₂ γf γb ψf ψb vfMinus vbPlus vbMinus vfPlus
      wfPlus wbMinus wbPlus wfMinus) :
    0 < ⟪wfPlus, vbMinus⟫ ∧ 0 < ⟪wfMinus, vbPlus⟫ ∧
    0 < ⟪wbPlus, vfMinus⟫ ∧ 0 < ⟪wbMinus, vfPlus⟫ ∧
    wfPlus ≠ 0 ∧ vbMinus ≠ 0 ∧ wfMinus ≠ 0 ∧ vbPlus ≠ 0 ∧
    wbPlus ≠ 0 ∧ vfMinus ≠ 0 ∧ wbMinus ≠ 0 ∧ vfPlus ≠ 0 := by
  rcases hLoop with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTwist, _⟩
  rcases hTwist with ⟨_, _, _, _, _, _, _, _, hip1, hip2, hip3, hip4⟩
  refine ⟨hip1, hip2, hip3, hip4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rw [h, inner_zero_left] at hip1; linarith
  · intro h; rw [h, inner_zero_right] at hip1; linarith
  · intro h; rw [h, inner_zero_left] at hip2; linarith
  · intro h; rw [h, inner_zero_right] at hip2; linarith
  · intro h; rw [h, inner_zero_left] at hip3; linarith
  · intro h; rw [h, inner_zero_right] at hip3; linarith
  · intro h; rw [h, inner_zero_left] at hip4; linarith
  · intro h; rw [h, inner_zero_right] at hip4; linarith

/-- **Persistence of the Barkley Twisted Heteroclinic Loop (`H_2`–`H_6`, `(R12)`)**: for every
$r \in (2/3, 253/350)$ and $\zeta \in \mathbb{R}$ with $-(\mu_0(r) + \zeta) < u_b(r)$,
there exist $\varepsilon_0 > 0$, open domains $\Omega \subseteq \mathbb{R}^3$ and
$W \subseteq \mathbb{R}^2$, and $\varepsilon$-families satisfying `IsPersistedFastSlowDomains`,
`IsSandstedeTwistedLoop` (between `barkleyX1` and `barkleyX2 r`),
`IsPersistedFastSlowAsymptotics`, Theorem 3.11 equilibrium/adjoint convergence, and all four
`H_6` twist inner-product inequalities for every $\varepsilon \in (0, \varepsilon_0)$. -/
theorem barkley_persisted_twisted_loop {r ζ : ℝ} (hr : r ∈ Ioo (2 / 3) (253 / 350))
    (hζ : -(barkleyMu0 r + ζ) < barkleyUb r) :
    ∃ (ε₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (ωStar : ℝ → ℝ × ℝ)
      (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ → ℝ)
      (γf γb ψf ψb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
      (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
        ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₀ ∧
      PaperLib.Dynamics.IsPersistedFastSlowDomains (barkleyUdom r ζ) (barkleyWParam r ζ)
        (barkleyD0 r) (barkleyMu0 r) Ω W ∧
      (∀ ε ∈ Ioo 0 ε₀,
        Dynamics.IsSandstedeTwistedLoop Ω W (ωStar ε)
          (fun p ↦ PaperLib.Dynamics.fastSlowVecField
            (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
            (fun q u (ω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u ω.1 ω.2)
            p.2 ε p.1)
          (fun _ ↦ barkleyX1) (fun _ ↦ barkleyX2 r)
          (lam1₁ ε) (lam2₁ ε) (lam3₁ ε) (lam1₂ ε) (lam2₂ ε) (lam3₂ ε)
          (γf ε) (γb ε) (ψf ε) (ψb ε)
          (vfMinus ε) (vbPlus ε) (vbMinus ε) (vfPlus ε)
          (wfPlus ε) (wbMinus ε) (wbPlus ε) (wfMinus ε) ∧
        (Tendsto (γf ε) atBot (𝓝 barkleyX1) ∧ Tendsto (γf ε) atTop (𝓝 (barkleyX2 r)) ∧
          Tendsto (γb ε) atBot (𝓝 (barkleyX2 r)) ∧ Tendsto (γb ε) atTop (𝓝 barkleyX1) ∧
          Tendsto (ψf ε) atTop (𝓝 0) ∧ Tendsto (ψb ε) atTop (𝓝 0)) ∧
        (0 < ⟪wfPlus ε, vbMinus ε⟫ ∧ 0 < ⟪wfMinus ε, vbPlus ε⟫ ∧
          0 < ⟪wbPlus ε, vfMinus ε⟫ ∧ 0 < ⟪wbMinus ε, vfPlus ε⟫) ∧
        γf ε 0 ∈ Dynamics.orthoSection
          !₂[barkleyQfProfile r (barkleyD0 r) 0, deriv (barkleyQfProfile r (barkleyD0 r)) 0, 2]
          !₂[deriv (barkleyQfProfile r (barkleyD0 r)) 0,
            deriv (deriv (barkleyQfProfile r (barkleyD0 r))) 0, 0] ∧
        γb ε 0 ∈ Dynamics.orthoSection
          !₂[barkleyQbProfile r (barkleyD0 r) 0, deriv (barkleyQbProfile r (barkleyD0 r)) 0,
            barkleyUb r]
          !₂[deriv (barkleyQbProfile r (barkleyD0 r)) 0,
            deriv (deriv (barkleyQbProfile r (barkleyD0 r))) 0, 0] ∧
        ψf ε 0 1 = -deriv (barkleyQfProfile r (barkleyD0 r)) 0 ∧
        ψb ε 0 1 = -deriv (barkleyQbProfile r (barkleyD0 r)) 0) ∧
      PaperLib.Dynamics.IsPersistedFastSlowAsymptotics (barkleyFastPhi r) (barkleySlowPsi ζ)
        (barkleyD0 r) (barkleyMu0 r) 2 (barkleyUb r) barkleyKappa1 (barkleyKappa2 r)
        (barkleyQfProfile r (barkleyD0 r)) (barkleyQbProfile r (barkleyD0 r))
        ωStar lam2₁ lam3₁ lam2₂ lam3₂ γf γb ψf ψb := by
  obtain ⟨ε₀, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₀, hDom, hLoop, hAsym⟩ :=
    PaperLib.Dynamics.fenichel_deng_fastSlow_twisted_loop_persistence
      (barkleyFastPhi r) (barkleySlowPsi ζ) (barkleyUdom r ζ) (barkleyWParam r ζ)
      (barkleyD0 r) (barkleyMu0 r) 2 (barkleyUb r)
      (barkleyUMid r ζ) (41 / 20) (barkleyUMid r ζ) (41 / 20)
      barkleyKappa1 (barkleyKappa2 r)
      (barkleyQfProfile r (barkleyD0 r)) (barkleyQbProfile r (barkleyD0 r))
      (barkley_isFastSlowSingularLoop hr.1 hζ)
      (fastMelnikovDet_barkley_ne_zero hr.1)
      (fastMelnikovU_barkleyQfProfile_pos_of_lt hr.1 hr.2).1
      (fastMelnikovU_barkleyQbProfile_neg hr.1)
  have hX₁_eq : (fun _ : ℝ × ℝ ↦ (!₂[barkleyKappa1 2, 0, 2] : EuclideanSpace ℝ (Fin 3))) =
      fun _ ↦ barkleyX1 := funext fun _ ↦ by
    rw [barkleyKappa1_apply]
    rfl
  have hX₂_eq : (fun _ : ℝ × ℝ ↦
        (!₂[barkleyKappa2 r (barkleyUb r), 0, barkleyUb r] : EuclideanSpace ℝ (Fin 3))) =
      fun _ ↦ barkleyX2 r := funext fun _ ↦ by
    rw [barkleyKappa2_barkleyUb]
    rfl
  refine ⟨ε₀, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₀, hDom, fun ε hε ↦ ?_, hAsym⟩
  obtain ⟨hL, ⟨hSf, hSb, hψf, hψb⟩⟩ := hLoop ε hε
  rw [hX₁_eq, hX₂_eq] at hL
  obtain ⟨ht1, ht2, ht3, ht4, ht5, ht6, _, _⟩ := barkley_persisted_loop_tendsto_thm311 hL
  obtain ⟨hip1, hip2, hip3, hip4, _⟩ := barkley_persisted_loop_twist_H6 hL
  exact ⟨hL, ⟨ht1, ht2, ht3, ht4, ht5, ht6⟩, ⟨hip1, hip2, hip3, hip4⟩, hSf, hSb, hψf, hψb⟩

/-! ### 4. Barkley Mass Operator and Theorem 3.14 (`H_7`) -/

private noncomputable def barkleyMassE10 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ !₂[0, y 0, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

private noncomputable def barkleyMassE22 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y ↦ !₂[0, 0, y 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }

@[simp]
private lemma barkleyMassE10_apply (y : EuclideanSpace ℝ (Fin 3)) :
    barkleyMassE10 y = !₂[0, y 0, 0] := rfl

@[simp]
private lemma barkleyMassE22_apply (y : EuclideanSpace ℝ (Fin 3)) :
    barkleyMassE22 y = !₂[0, 0, y 2] := rfl

/-- Barkley generalized-eigenvalue mass operator
$\mathcal{B}_\zeta(x, (D, \mu)) = \begin{pmatrix} 0 & 0 & 0 \\ 1 / D & 0 & 0 \\
0 & 0 & -1 / (x_2 + \mu + \zeta) \end{pmatrix}$ matching $\lambda B(\xi)$ in `\eqref{eq251}`
under $c = -(\mu + \zeta)$. -/
noncomputable def barkleyMassOp (ζ : ℝ) (p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (1 / p.2.1) • barkleyMassE10 + (1 / (-(p.1 2 + p.2.2 + ζ))) • barkleyMassE22

/-- Explicit action of `barkleyMassOp`. -/
lemma barkleyMassOp_def (ζ : ℝ) (p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ))
    (y : EuclideanSpace ℝ (Fin 3)) :
    barkleyMassOp ζ p y = !₂[0, (1 / p.2.1) * y 0, (1 / (-(p.1 2 + p.2.2 + ζ))) * y 2] := by
  ext i
  fin_cases i <;> simp [barkleyMassOp]

/-- Zeroth coordinate evaluation of `barkleyMassOp`. -/
@[simp, grind =]
theorem barkleyMassOp_apply_zero (ζ : ℝ) (p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ))
    (y : EuclideanSpace ℝ (Fin 3)) :
    barkleyMassOp ζ p y 0 = 0 := by
  rw [barkleyMassOp_def]; rfl

/-- First coordinate evaluation of `barkleyMassOp`. -/
@[simp, grind =]
theorem barkleyMassOp_apply_one (ζ : ℝ) (p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ))
    (y : EuclideanSpace ℝ (Fin 3)) :
    barkleyMassOp ζ p y 1 = (1 / p.2.1) * y 0 := by
  rw [barkleyMassOp_def]; rfl

/-- Second coordinate evaluation of `barkleyMassOp`. -/
@[simp, grind =]
theorem barkleyMassOp_apply_two (ζ : ℝ) (p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ))
    (y : EuclideanSpace ℝ (Fin 3)) :
    barkleyMassOp ζ p y 2 = (1 / (-(p.1 2 + p.2.2 + ζ))) * y 2 := by
  rw [barkleyMassOp_def]; rfl

/-- **$C^3$ Regularity of the Barkley Mass Operator**: whenever $D \neq 0$ and
$x_2 + \mu + \zeta \neq 0$ across $\Omega \times W$, `barkleyMassOp ζ` is $C^3$ (and in fact
$C^\infty$) on $\Omega \times W$. -/
theorem contDiffOn_barkleyMassOp (ζ : ℝ)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)}
    (hdom : ∀ x ∈ Ω, ∀ ω ∈ W, ω.1 ≠ 0 ∧ x 2 + ω.2 + ζ ≠ 0) :
    ContDiffOn ℝ 3 (barkleyMassOp ζ) (Ω ×ˢ W) := by
  have hD_cd : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦ p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have hx2_cd : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦ p.1 2) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      contDiff_fst
  have hμ_cd : ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦ p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hden_cd : ContDiff ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦ -(p.1 2 + p.2.2 + ζ)) :=
    ((hx2_cd.add hμ_cd).add contDiff_const).neg
  have hc1 : ContDiffOn ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦ 1 / p.2.1)
      (Ω ×ˢ W) :=
    contDiffOn_const.div hD_cd.contDiffOn fun p hp ↦ (hdom p.1 hp.1 p.2 hp.2).1
  have hc2 : ContDiffOn ℝ ⊤
      (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦ 1 / (-(p.1 2 + p.2.2 + ζ))) (Ω ×ˢ W) :=
    contDiffOn_const.div hden_cd.contDiffOn fun p hp ↦
      neg_ne_zero.mpr (hdom p.1 hp.1 p.2 hp.2).2
  have htop : ContDiffOn ℝ ⊤ (barkleyMassOp ζ) (Ω ×ˢ W) := by
    rw [show barkleyMassOp ζ = fun p ↦
        (1 / p.2.1) • barkleyMassE10 + (1 / (-(p.1 2 + p.2.2 + ζ))) • barkleyMassE22 from rfl]
    exact (hc1.smul contDiffOn_const).add (hc2.smul contDiffOn_const)
  exact htop.of_le le_top

private lemma hasDerivAt_toLp_three {f₀ f₁ f₂ : ℝ → ℝ} {v₀ v₁ v₂ μ : ℝ}
    (h₀ : HasDerivAt f₀ v₀ μ) (h₁ : HasDerivAt f₁ v₁ μ) (h₂ : HasDerivAt f₂ v₂ μ) :
    HasDerivAt (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3)))
      !₂[v₀, v₁, v₂] μ := by
  set e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have hfun : (fun t ↦ (!₂[f₀ t, f₁ t, f₂ t] : EuclideanSpace ℝ (Fin 3))) =
      fun t ↦ f₀ t • e₀ + f₁ t • e₁ + f₂ t • e₂ := by
    ext t i; fin_cases i <;> simp [e₀, e₁, e₂]
  have hval : (!₂[v₀, v₁, v₂] : EuclideanSpace ℝ (Fin 3)) =
      v₀ • e₀ + v₁ • e₁ + v₂ • e₂ := by
    ext i; fin_cases i <;> simp [e₀, e₁, e₂]
  rw [hfun, hval]
  exact ((h₀.smul_const e₀).add (h₁.smul_const e₁)).add (h₂.smul_const e₂)

/-- **Pointwise Mass-Operator Parameter Identity (Eq. `\eqref{dmu}`)**: at any point $\xi$ where
$\dot{\gamma}(\xi) = \mathcal{V}(\gamma(\xi), \omega)$ and $\gamma(\xi)_2 + \omega_2 + \zeta \neq
0$, $\mathcal{B}_\zeta(\gamma(\xi), \omega)\dot{\gamma}(\xi) =
\partial_\mu \mathcal{V}(\gamma(\xi), \omega)$. -/
theorem barkleyMassOp_apply_deriv_eq_dmu_at {r ζ : ℝ} {ω : ℝ × ℝ} {ε : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {ξ : ℝ}
    (hγ : HasDerivAt γ
      (PaperLib.Dynamics.fastSlowVecField
        (fun q s u (p : ℝ × ℝ) ↦ barkleyFastPhi r q s u p.1 p.2)
        (fun q u (p : ℝ × ℝ) ↦ barkleySlowPsi ζ q u p.1 p.2) ω ε (γ ξ)) ξ)
    (hden : γ ξ 2 + ω.2 + ζ ≠ 0) :
    barkleyMassOp ζ (γ ξ, ω) (deriv γ ξ) =
      deriv (fun μ' ↦ PaperLib.Dynamics.fastSlowVecField
        (fun q s u (p : ℝ × ℝ) ↦ barkleyFastPhi r q s u p.1 p.2)
        (fun q u (p : ℝ × ℝ) ↦ barkleySlowPsi ζ q u p.1 p.2) (ω.1, μ') ε (γ ξ)) ω.2 := by
  have hfun : (fun μ' ↦ PaperLib.Dynamics.fastSlowVecField
        (fun q s u (p : ℝ × ℝ) ↦ barkleyFastPhi r q s u p.1 p.2)
        (fun q u (p : ℝ × ℝ) ↦ barkleySlowPsi ζ q u p.1 p.2) (ω.1, μ') ε (γ ξ)) =
      fun μ' ↦ (!₂[γ ξ 1,
        ((γ ξ 2 + μ') * γ ξ 1 - barkleyF (γ ξ 0) (γ ξ 2) r) / ω.1,
        ε * (barkleyG (γ ξ 0) (γ ξ 2) / (γ ξ 2 + μ' + ζ))] : EuclideanSpace ℝ (Fin 3)) :=
    funext fun μ' ↦ by
      ext i
      fin_cases i <;>
        simp [PaperLib.Dynamics.fastSlowVecField_def, barkleyFastPhi_def, barkleySlowPsi_apply]
  have h₀ : HasDerivAt (fun _ : ℝ ↦ γ ξ 1) 0 ω.2 := hasDerivAt_const ω.2 (γ ξ 1)
  have h₁ : HasDerivAt
      (fun μ' ↦ ((γ ξ 2 + μ') * γ ξ 1 - barkleyF (γ ξ 0) (γ ξ 2) r) / ω.1)
      ((1 / ω.1) * γ ξ 1) ω.2 := by
    have hlin := (((hasDerivAt_id ω.2).const_add (γ ξ 2)).mul_const (γ ξ 1)).sub_const
      (barkleyF (γ ξ 0) (γ ξ 2) r)
    exact (hlin.div_const ω.1).congr_deriv (by ring)
  have h₂ : HasDerivAt (fun μ' ↦ ε * (barkleyG (γ ξ 0) (γ ξ 2) / (γ ξ 2 + μ' + ζ)))
      ((1 / (-(γ ξ 2 + ω.2 + ζ))) *
        (ε * (barkleyG (γ ξ 0) (γ ξ 2) / (γ ξ 2 + ω.2 + ζ)))) ω.2 := by
    have heq2 : (fun μ' ↦ ε * (barkleyG (γ ξ 0) (γ ξ 2) / (γ ξ 2 + μ' + ζ))) =
        fun μ' ↦ (ε * barkleyG (γ ξ 0) (γ ξ 2)) * (γ ξ 2 + μ' + ζ)⁻¹ :=
      funext fun μ' ↦ by ring
    rw [heq2]
    have hinv := (hasDerivAt_inv hden).comp ω.2
      (((hasDerivAt_id ω.2).const_add (γ ξ 2)).add_const ζ)
    refine (hinv.const_mul (ε * barkleyG (γ ξ 0) (γ ξ 2))).congr_deriv ?_
    field_simp [hden]
  have hd : HasDerivAt
      (fun μ' ↦ PaperLib.Dynamics.fastSlowVecField
        (fun q s u (p : ℝ × ℝ) ↦ barkleyFastPhi r q s u p.1 p.2)
        (fun q u (p : ℝ × ℝ) ↦ barkleySlowPsi ζ q u p.1 p.2) (ω.1, μ') ε (γ ξ))
      !₂[0, (1 / ω.1) * γ ξ 1,
        (1 / (-(γ ξ 2 + ω.2 + ζ))) *
          (ε * (barkleyG (γ ξ 0) (γ ξ 2) / (γ ξ 2 + ω.2 + ζ)))] ω.2 := by
    rw [hfun]
    exact hasDerivAt_toLp_three h₀ h₁ h₂
  rw [hd.deriv, hγ.deriv]
  ext i
  fin_cases i
  · simp [barkleyMassOp_apply_zero]
  · simp [barkleyMassOp_apply_one, PaperLib.Dynamics.fastSlowVecField_apply_zero]
  · simp [barkleyMassOp_apply_two, PaperLib.Dynamics.fastSlowVecField_apply_two,
      barkleySlowPsi_apply]

/-- **Global Mass-Operator Parameter Identity (Eq. `\eqref{dmu}`)**: along any integral curve
$\gamma$ of the Barkley fast-slow vector field inside $\Omega$ avoiding $u + \mu + \zeta = 0$,
$\mathcal{B}_\zeta(\gamma(\xi), \omega)\dot{\gamma}(\xi) =
\partial_\mu \mathcal{V}(\gamma(\xi), \omega)$ for every $\xi \in \mathbb{R}$. -/
theorem barkleyMassOp_apply_deriv_eq_dmu {r ζ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ω : ℝ × ℝ} {ε : ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Dynamics.IsODEIntegralCurveOn
      (PaperLib.Dynamics.fastSlowVecField
        (fun q s u (p : ℝ × ℝ) ↦ barkleyFastPhi r q s u p.1 p.2)
        (fun q u (p : ℝ × ℝ) ↦ barkleySlowPsi ζ q u p.1 p.2) ω ε) Ω γ)
    (hden : ∀ x ∈ Ω, x 2 + ω.2 + ζ ≠ 0) (ξ : ℝ) :
    barkleyMassOp ζ (γ ξ, ω) (deriv γ ξ) =
      deriv (fun μ' ↦ PaperLib.Dynamics.fastSlowVecField
        (fun q s u (p : ℝ × ℝ) ↦ barkleyFastPhi r q s u p.1 p.2)
        (fun q u (p : ℝ × ℝ) ↦ barkleySlowPsi ζ q u p.1 p.2) (ω.1, μ') ε (γ ξ)) ω.2 :=
  barkleyMassOp_apply_deriv_eq_dmu_at (hγ.2 ξ) (hden (γ ξ) (hγ.1 ξ))

/-- Exact pointwise equality between the Barkley mass-operator Melnikov integrand and the
second-parameter Melnikov integrand `Dynamics.paramMelnikovIntegrand₂`. -/
theorem inner_barkleyMassOp_deriv_eq_paramMelnikovIntegrand₂
    {r ζ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 3))} {ω : ℝ × ℝ} {ε : ℝ}
    {γ ψ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : Dynamics.IsODEIntegralCurveOn
      (PaperLib.Dynamics.fastSlowVecField
        (fun q s u (p : ℝ × ℝ) ↦ barkleyFastPhi r q s u p.1 p.2)
        (fun q u (p : ℝ × ℝ) ↦ barkleySlowPsi ζ q u p.1 p.2) ω ε) Ω γ)
    (hden : ∀ x ∈ Ω, x 2 + ω.2 + ζ ≠ 0) :
    (fun ξ ↦ ⟪ψ ξ, barkleyMassOp ζ (γ ξ, ω) (deriv γ ξ)⟫) =
      Dynamics.paramMelnikovIntegrand₂
        (fun p ↦ PaperLib.Dynamics.fastSlowVecField
          (fun q s u (qω : ℝ × ℝ) ↦ barkleyFastPhi r q s u qω.1 qω.2)
          (fun q u (qω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u qω.1 qω.2) p.2 ε p.1)
        ω γ ψ := by
  ext ξ
  rw [barkleyMassOp_apply_deriv_eq_dmu hγ hden ξ]
  rfl

/-- **Theorem 3.14 (Eventually Negative Melnikov-Evans Integrals along Any Persisted Barkley
Twisted Loop)**: given any persisted family satisfying `IsPersistedFastSlowDomains`,
`IsSandstedeTwistedLoop`, and `IsPersistedFastSlowAsymptotics`, there exists
$\varepsilon_1 \in (0, \varepsilon_0)$ such that `PaperLib.Dynamics.IsSandstedeStableMassOperator`
holds with `barkleyMassOp ζ` for every $\varepsilon \in (0, \varepsilon_1)$. -/
theorem isSandstedeStableMassOperator_barkley_eventually
    {r ζ ε₀ : ℝ} (hr : 2 / 3 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {W : Set (ℝ × ℝ)}
    {ωStar : ℝ → ℝ × ℝ} {X₁ X₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ → ℝ}
    {γf γb ψf ψb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    {vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
      ℝ → EuclideanSpace ℝ (Fin 3)}
    (hε₀ : 0 < ε₀)
    (hDom : PaperLib.Dynamics.IsPersistedFastSlowDomains (barkleyUdom r ζ) (barkleyWParam r ζ)
      (barkleyD0 r) (barkleyMu0 r) Ω W)
    (hLoop : ∀ ε ∈ Ioo 0 ε₀,
      Dynamics.IsSandstedeTwistedLoop Ω W (ωStar ε)
        (fun p ↦ PaperLib.Dynamics.fastSlowVecField
          (fun q s u (qω : ℝ × ℝ) ↦ barkleyFastPhi r q s u qω.1 qω.2)
          (fun q u (qω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u qω.1 qω.2) p.2 ε p.1)
        X₁ X₂ (lam1₁ ε) (lam2₁ ε) (lam3₁ ε) (lam1₂ ε) (lam2₂ ε) (lam3₂ ε)
        (γf ε) (γb ε) (ψf ε) (ψb ε)
        (vfMinus ε) (vbPlus ε) (vbMinus ε) (vfPlus ε)
        (wfPlus ε) (wbMinus ε) (wbPlus ε) (wfMinus ε))
    (hAsym : PaperLib.Dynamics.IsPersistedFastSlowAsymptotics (barkleyFastPhi r) (barkleySlowPsi ζ)
      (barkleyD0 r) (barkleyMu0 r) 2 (barkleyUb r) barkleyKappa1 (barkleyKappa2 r)
      (barkleyQfProfile r (barkleyD0 r)) (barkleyQbProfile r (barkleyD0 r))
      ωStar lam2₁ lam3₁ lam2₂ lam3₂ γf γb ψf ψb) :
    ∃ ε₁ ∈ Ioo 0 ε₀, ∀ ε ∈ Ioo 0 ε₁,
      PaperLib.Dynamics.IsSandstedeStableMassOperator Ω W (ωStar ε)
        (γf ε) (γb ε) (ψf ε) (ψb ε) (barkleyMassOp ζ) := by
  have hdom_nz : ∀ x ∈ Ω, ∀ ω ∈ W, ω.1 ≠ 0 ∧ x 2 + ω.2 + ζ ≠ 0 := fun x hx ω hω ↦
    let h := barkleyUdom_barkleyWParam_nonzero (hDom.1 x hx) (hDom.2.1 hω)
    ⟨h.2.2.1, h.2.2.2⟩
  have hB_cd : ContDiffOn ℝ 3 (barkleyMassOp ζ) (Ω ×ˢ W) :=
    contDiffOn_barkleyMassOp ζ hdom_nz
  rcases hAsym with ⟨_, _, _, _, _, hMf_lim, hMb_lim, _, _⟩
  have hMf_snd : Tendsto (fun ε ↦ (Dynamics.paramMelnikovVec
      (fun p ↦ PaperLib.Dynamics.fastSlowVecField
        (fun q s u (qω : ℝ × ℝ) ↦ barkleyFastPhi r q s u qω.1 qω.2)
        (fun q u (qω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u qω.1 qω.2) p.2 ε p.1)
      (ωStar ε) (γf ε) (ψf ε)).2) (𝓝[>] 0) (𝓝 (barkleyMelnikovAF r)) := by
    rw [← fastMelnikovMu_barkleyQfProfile_eq r]
    exact (continuous_snd.tendsto _).comp hMf_lim
  have hMb_snd : Tendsto (fun ε ↦ (Dynamics.paramMelnikovVec
      (fun p ↦ PaperLib.Dynamics.fastSlowVecField
        (fun q s u (qω : ℝ × ℝ) ↦ barkleyFastPhi r q s u qω.1 qω.2)
        (fun q u (qω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u qω.1 qω.2) p.2 ε p.1)
      (ωStar ε) (γb ε) (ψb ε)).2) (𝓝[>] 0) (𝓝 (barkleyMelnikovAB r)) := by
    rw [← fastMelnikovMu_barkleyQbProfile_eq r]
    exact (continuous_snd.tendsto _).comp hMb_lim
  have hev_neg : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (Dynamics.paramMelnikovVec
        (fun p ↦ PaperLib.Dynamics.fastSlowVecField
          (fun q s u (qω : ℝ × ℝ) ↦ barkleyFastPhi r q s u qω.1 qω.2)
          (fun q u (qω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u qω.1 qω.2) p.2 ε p.1)
        (ωStar ε) (γf ε) (ψf ε)).2 < 0 ∧
      (Dynamics.paramMelnikovVec
        (fun p ↦ PaperLib.Dynamics.fastSlowVecField
          (fun q s u (qω : ℝ × ℝ) ↦ barkleyFastPhi r q s u qω.1 qω.2)
          (fun q u (qω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u qω.1 qω.2) p.2 ε p.1)
        (ωStar ε) (γb ε) (ψb ε)).2 < 0 :=
    (hMf_snd.eventually (Iio_mem_nhds (barkleyMelnikovAF_neg hr))).and
      (hMb_snd.eventually (Iio_mem_nhds (barkleyMelnikovAB_neg hr)))
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev_neg
  obtain ⟨δ, hδ_pos, hδ⟩ := hev_neg
  set ε₁ : ℝ := min ε₀ δ / 2
  have hε₁_pos : 0 < ε₁ := half_pos (lt_min hε₀ hδ_pos)
  have hε₁_lt : ε₁ < ε₀ := by dsimp only [ε₁]; linarith [min_le_left ε₀ δ]
  refine ⟨ε₁, ⟨hε₁_pos, hε₁_lt⟩, fun ε hε ↦ ?_⟩
  have hε₀_mem : ε ∈ Ioo 0 ε₀ := ⟨hε.1, lt_trans hε.2 hε₁_lt⟩
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ ∩ Ioi 0 := by
    refine ⟨?_, hε.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε.1]
    have hε_lt : ε < min ε₀ δ / 2 := hε.2
    linarith [min_le_right ε₀ δ]
  obtain ⟨hMf_neg, hMb_neg⟩ := hδ hε_ball
  have hL := hLoop ε hε₀_mem
  rcases hL with ⟨_, _, hω, _, _, _, _, _, _, hγf, hγb, _, _, _, _, _, _, _, _, hTrans⟩
  rcases hTrans with ⟨_, hintf2, _, hintb2, _⟩
  have hden : ∀ x ∈ Ω, x 2 + (ωStar ε).2 + ζ ≠ 0 := fun x hx ↦
    (hdom_nz x hx (ωStar ε) hω).2
  have heqf := inner_barkleyMassOp_deriv_eq_paramMelnikovIntegrand₂ (ψ := ψf ε)
    hγf.isODEIntegralCurveOn hden
  have heqb := inner_barkleyMassOp_deriv_eq_paramMelnikovIntegrand₂ (ψ := ψb ε)
    hγb.isODEIntegralCurveOn hden
  refine ⟨hB_cd, heqf ▸ hintf2, heqb ▸ hintb2, ?_, ?_⟩
  · rw [heqf, ← Dynamics.paramMelnikovVec_snd]
    exact hMf_neg
  · rw [heqb, ← Dynamics.paramMelnikovVec_snd]
    exact hMb_neg

/-- **Theorem 3.14 (Negative Melnikov-Evans Integrals along the Persisted Barkley Loop,
Hypothesis $H_7$)**: for every $r \in (2/3, 253/350)$ and $\zeta \in \mathbb{R}$ satisfying
$-(\mu_0(r) + \zeta) < u_b(r)$, there exist $\varepsilon_1 > 0$, open domains
$\Omega \subseteq \mathbb{R}^3$ and $W \subseteq \mathbb{R}^2$, and persisted loop families
satisfying `IsPersistedFastSlowDomains`, `IsSandstedeTwistedLoop`,
`IsSandstedeStableMassOperator` ($M_f(\varepsilon) < 0$ and $M_b(\varepsilon) < 0$) with
`barkleyMassOp ζ`, and `IsPersistedFastSlowAsymptotics` for every
$\varepsilon \in (0, \varepsilon_1)$. -/
theorem barkley_melnikov_evans_negative {r ζ : ℝ} (hr : r ∈ Ioo (2 / 3) (253 / 350))
    (hζ : -(barkleyMu0 r + ζ) < barkleyUb r) :
    ∃ (ε₁ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (ωStar : ℝ → ℝ × ℝ)
      (lam1₁ lam2₁ lam3₁ lam1₂ lam2₂ lam3₂ : ℝ → ℝ)
      (γf γb ψf ψb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
      (vfMinus vbPlus vbMinus vfPlus wfPlus wbMinus wbPlus wfMinus :
        ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₁ ∧
      PaperLib.Dynamics.IsPersistedFastSlowDomains (barkleyUdom r ζ) (barkleyWParam r ζ)
        (barkleyD0 r) (barkleyMu0 r) Ω W ∧
      (∀ ε ∈ Ioo 0 ε₁,
        Dynamics.IsSandstedeTwistedLoop Ω W (ωStar ε)
          (fun p ↦ PaperLib.Dynamics.fastSlowVecField
            (fun q s u (qω : ℝ × ℝ) ↦ barkleyFastPhi r q s u qω.1 qω.2)
            (fun q u (qω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u qω.1 qω.2) p.2 ε p.1)
          (fun _ ↦ barkleyX1) (fun _ ↦ barkleyX2 r)
          (lam1₁ ε) (lam2₁ ε) (lam3₁ ε) (lam1₂ ε) (lam2₂ ε) (lam3₂ ε)
          (γf ε) (γb ε) (ψf ε) (ψb ε)
          (vfMinus ε) (vbPlus ε) (vbMinus ε) (vfPlus ε)
          (wfPlus ε) (wbMinus ε) (wbPlus ε) (wfMinus ε) ∧
        PaperLib.Dynamics.IsSandstedeStableMassOperator Ω W (ωStar ε)
          (γf ε) (γb ε) (ψf ε) (ψb ε) (barkleyMassOp ζ)) ∧
      PaperLib.Dynamics.IsPersistedFastSlowAsymptotics (barkleyFastPhi r) (barkleySlowPsi ζ)
        (barkleyD0 r) (barkleyMu0 r) 2 (barkleyUb r) barkleyKappa1 (barkleyKappa2 r)
        (barkleyQfProfile r (barkleyD0 r)) (barkleyQbProfile r (barkleyD0 r))
        ωStar lam2₁ lam3₁ lam2₂ lam3₂ γf γb ψf ψb := by
  obtain ⟨ε₀, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₀, hDom, hLoop, hAsym⟩ := barkley_persisted_twisted_loop hr hζ
  obtain ⟨ε₁, hε₁, hMass⟩ := isSandstedeStableMassOperator_barkley_eventually
    hr.1 hε₀ hDom (fun ε hε ↦ (hLoop ε hε).1) hAsym
  exact ⟨ε₁, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₁.1, hDom, fun ε hε ↦ ⟨(hLoop ε ⟨hε.1, lt_trans hε.2 hε₁.2⟩).1, hMass ε hε⟩, hAsym⟩

end Papers.arxiv_2502_08349
