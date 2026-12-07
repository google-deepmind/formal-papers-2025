module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungki Kim, Phong Q. Nguyen, "On
   counterexamples to the Mertens conjecture", arXiv:2502.21021v1,
   https://arxiv.org/abs/2502.21021, DOI: https://doi.org/10.1007/s40993-024-00603-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.GeometryOfNumbers.LLLReduction
public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.EffectiveDisproof

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Review of Previous Works on Counterexamples to Mertens's Conjecture

Formalization of Sections 1 and 2 of Seungki Kim and Phong Q. Nguyen, *On counterexamples to the
Mertens conjecture* (`main.tex`, `arXiv:2502.21021v1`, lines
239–412), inside `namespace Papers.arxiv_2502_21021`:

1. **Introductory analytic bridges and finite trigonometric zeta-zero sums**:
   zero-free half-planes and `RiemannHypothesis` from power-law bounds $M(x) = O(x^\theta)$,
   derivation under standard Lean axioms of `RiemannHypothesis`, simplicity of all nontrivial
   zeros, and $0 < \alpha \le 1$ from `MertensConjecture`, the $x$-coordinate finite trigonometric
   sum `mertensTrigSumAt`, and quadratic simultaneous Diophantine bounds in terms of
   $|\gamma \log x - \psi|_{2\pi}$ and $|\gamma \log x - \psi - \pi|_{2\pi}$.
2. **Odlyzko–te Riele's $(N + 2) \times (N + 2)$ lattice and reduced basis structure**:
   `otrMatrix` (with `(2 : ℝ) ^ ((ν : ℤ) - 10)` via integer exponentiation and
   `(2 : ℤ) ^ ν * (N : ℤ) ^ 4`), lower triangularity and exact determinant, Euclidean row basis
   `otrRowBasis` and lattice `otrRowLattice` in `EuclideanSpace ℝ (Fin (N + 2))`, coordinate
   characterization, LLL-reduced basis existence, penultimate-coordinate nonvanishing, the $\pm 1$
   multiplier theorem yielding `otrCandidateVec`, and the phase-rounding bound at
   $y = z \cdot 2^{-10}$.
3. **Approximate closest-vector problem (aCVP) reduction and intended-domain witness**:
   `otrCvpMatrix`, `otrCvpRowBasis`, `otrCvpRowLattice`, `otrCvpTarget`, `otrCvpProj`, exact slice
   bijections and Pythagorean distance identity, and a non-degenerate $N = 2$, $\nu = 10$ witness
   satisfying linear independence, Lovász reduction, and the penultimate-entry norm bound jointly.
4. **Effective counterexample criteria of Pintz and Saouter–te Riele**:
   `pintz_theorem_exists`, existential upper-bound transfer, Gaussian weight comparison, and
   `saouterTeRiele_theorem_of_mem_Icc`.

## Main declarations (`namespace Papers.arxiv_2502_21021`)

- **Analytic bridges and finite trigonometric sums**:
  `otr_riemannZeta_ne_zero_of_mertens_isBigO`,
  `otr_abs_mertens_le_implies_rh_and_simple_zeros`,
  `otr_mertensConjecture_implies_rh_and_simple_zeros`,
  `mertensTrigSumAt`, `mertensTrigSumAt_def`, `mertensTrigSumAt_exp`,
  `mertensTrigSumAt_eq_two_mul_sum`, `continuousOn_mertensTrigSumAt`, `le_mertensTrigSumAt`,
  `mertensTrigSumAt_le`.
- **Odlyzko–te Riele $(N + 2) \times (N + 2)$ and $(N + 1) \times (N + 1)$ matrices**:
  `otrMatrix`, `isLowerTriangular_otrMatrix`, `det_otrMatrix`, `otrCvpMatrix`,
  `isLowerTriangular_otrCvpMatrix`, `det_otrCvpMatrix`.
- **Euclidean lattices, LLL basis vectors, and aCVP projection**:
  `otrRowBasis`, `linearIndependent_otrRowBasis`, `otrRowLattice`, `mem_otrRowLattice_iff`,
  `otrCandidateVec`, `abs_centeredModTwoPi_le_otrCandidateVec`,
  `exists_otr_basis_penultimate_ne_zero`, `otr_basis_eq_otrCandidateVec_or_neg_of_norm_lt`,
  `exists_otr_isLovaszReduced_basis`, `otrCvpRowBasis`, `linearIndependent_otrCvpRowBasis`,
  `otrCvpRowLattice`, `mem_otrCvpRowLattice_iff`, `otrCvpTarget`, `otrCvpProj`,
  `norm_sq_eq_norm_sq_otrCvpProj_add_penultimate_sq`, `otrCvpProj_slice_pos_eq`,
  `otrCvpProj_slice_neg_eq`, `exists_mem_otrCvpRowLattice_norm_sq_eq`, `otrWitnessAlpha`,
  `otrWitnessGamma`, `otrWitnessPsi`, `otrWitnessPermGL`, `otr_witness_joint_nonvacuity`.
- **Effective upper bounds on the smallest counterexample**:
  `pintz_theorem_exists`, `smallestMertensCounterexample_lt_of_exists_pintzSum`,
  `zetaZeroDampedAlpha_pintz_lt_saouterTeRiele`, `saouterTeRiele_theorem_of_mem_Icc`.

## Source correspondence

In `main.tex`:
- Section 1 (`eq:mertens`, `eq:growth`, lines 241–265) and Section 2.1 (`eq:q`, `eq:qN`,
  lines 303–324): `otr_riemannZeta_ne_zero_of_mertens_isBigO`,
  `otr_abs_mertens_le_implies_rh_and_simple_zeros`,
  `otr_mertensConjecture_implies_rh_and_simple_zeros`, `mertensTrigSumAt`, `mertensTrigSumAt_exp`,
  `mertensTrigSumAt_eq_two_mul_sum`, `le_mertensTrigSumAt`, `mertensTrigSumAt_le`.
- Section 2.1 (`eq:otrmat`, `eq:otrvr`, `eq:otrmat'`, lines 325–372): `otrMatrix`,
  `det_otrMatrix`, `otrRowBasis`, `linearIndependent_otrRowBasis`, `otrRowLattice`,
  `mem_otrRowLattice_iff`, `otrCandidateVec`, `abs_centeredModTwoPi_le_otrCandidateVec`,
  `exists_otr_basis_penultimate_ne_zero`, `otr_basis_eq_otrCandidateVec_or_neg_of_norm_lt`,
  `exists_otr_isLovaszReduced_basis`, `otrCvpMatrix`, `det_otrCvpMatrix`, `otrCvpRowBasis`,
  `otrCvpRowLattice`, `otrCvpTarget`, `otrCvpProj`, `otrCvpProj_slice_pos_eq`,
  `otrCvpProj_slice_neg_eq`, `exists_mem_otrCvpRowLattice_norm_sq_eq`,
  `otr_witness_joint_nonvacuity`.
- Section 2.2 (`thm:pintz`, `eq:hp`, `eq:hstr`, lines 376–412): `pintz_theorem_exists`,
  `smallestMertensCounterexample_lt_of_exists_pintzSum`,
  `zetaZeroDampedAlpha_pintz_lt_saouterTeRiele`, `saouterTeRiele_theorem_of_mem_Icc`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_21021

open Filter Set ArithmeticFunction PaperLib.ArithmeticFunction Matrix ZLattice
open scoped Asymptotics Matrix

@[local simp]
private lemma castSucc_castSucc_eq_castAdd_two {N : ℕ} (i : Fin N) :
    Fin.castSucc (Fin.castSucc i) = Fin.castAdd 2 i :=
  Fin.ext rfl

private lemma fin_add_one_cases {N : ℕ} (r : Fin (N + 1)) :
    (∃ i : Fin N, r = Fin.castSucc i) ∨ r = Fin.last N := by
  by_cases hr : r.1 < N
  · exact Or.inl ⟨⟨r.1, hr⟩, Fin.ext rfl⟩
  · exact Or.inr (Fin.ext (by simp; omega))

private lemma fin_add_two_cases {N : ℕ} (r : Fin (N + 2)) :
    (∃ i : Fin N, r = Fin.castAdd 2 i) ∨ r = Fin.castSucc (Fin.last N) ∨ r = Fin.last (N + 1) := by
  by_cases hr : r.1 < N
  · exact Or.inl ⟨⟨r.1, hr⟩, Fin.ext rfl⟩
  · by_cases hrN : r.1 = N
    · exact Or.inr (Or.inl (Fin.ext (by simp [hrN])))
    · exact Or.inr (Or.inr (Fin.ext (by simp; omega)))

private lemma sum_fin_add_two {N : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin (N + 2) → M) :
    ∑ i : Fin (N + 2), f i =
      (∑ i : Fin N, f (Fin.castAdd 2 i)) + f (Fin.castSucc (Fin.last N)) +
        f (Fin.last (N + 1)) := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  simp [add_assoc]

/-! ## 1. Analytic Zeta-Zero Bridges and Finite Trigonometric Sums -/

/-- Power-law growth bounds $M(x) = O(x^\theta)$ exclude zeros of $\zeta(s)$ on the punctured open
half-plane $\{\mathrm{Re}(s) > \theta, s \ne 1\}$, and holding for all $\theta = 1/2 + \varepsilon$
($\varepsilon > 0$) implies `RiemannHypothesis`. -/
theorem otr_riemannZeta_ne_zero_of_mertens_isBigO :
    (∀ {θ : ℝ}, (mertens =O[atTop] fun x : ℝ ↦ x ^ θ) →
      ∀ {s : ℂ}, θ < s.re → s ≠ 1 → riemannZeta s ≠ 0) ∧
    ((∀ ε : ℝ, 0 < ε → mertens =O[atTop] fun x : ℝ ↦ x ^ (1 / 2 + ε)) → RiemannHypothesis) :=
  ⟨fun h _ hs hs1 ↦ riemannZeta_ne_zero_of_mertens_isBigO h hs hs1,
    riemannHypothesis_of_forall_pos_mertens_isBigO⟩

/-- Quantitative consequence under standard Lean axioms of a square-root Mertens bound
$|M(x)| \le C x^{1/2}$ for all $x \ge 1$ ($C > 0$): `RiemannHypothesis` holds, every
upper-half-plane nontrivial zero $\rho$ of $\zeta(s)$ is simple, and its reciprocal residue modulus
satisfies $0 < \alpha \le C$. -/
theorem otr_abs_mertens_le_implies_rh_and_simple_zeros {C : ℝ} (hC : 0 < C)
    (hM : ∀ x : ℝ, 1 ≤ x → |mertens x| ≤ C * x ^ (1 / 2 : ℝ)) :
    RiemannHypothesis ∧
      (∀ ρ ∈ riemannZetaUpperZeros, deriv riemannZeta ρ ≠ 0) ∧
      (∀ ρ ∈ riemannZetaUpperZeros, 0 < zetaZeroAlpha ρ ∧ zetaZeroAlpha ρ ≤ C) := by
  obtain ⟨hRH, hzero⟩ := riemannHypothesis_and_one_le_mul_norm_deriv_of_abs_mertens_le hC.le hM
  refine ⟨hRH, fun ρ hρ ↦ ?_, fun ρ hρ ↦ ?_⟩
  · obtain ⟨h0, h1, _, hζ⟩ := mem_riemannZetaUpperZeros.mp hρ
    exact (hzero ρ h0 h1 hζ).2
  · obtain ⟨h0, h1, _, hζ⟩ := mem_riemannZetaUpperZeros.mp hρ
    have hle : 1 ≤ C * ‖ρ * deriv riemannZeta ρ‖ := (hzero ρ h0 h1 hζ).1
    have hnorm_pos : 0 < ‖ρ * deriv riemannZeta ρ‖ := by
      by_contra hnp
      have h0_eq : ‖ρ * deriv riemannZeta ρ‖ = 0 := le_antisymm (not_lt.mp hnp) (norm_nonneg _)
      rw [h0_eq, mul_zero] at hle; linarith
    rw [zetaZeroAlpha_def]
    exact ⟨inv_pos.mpr hnorm_pos, (inv_le_iff_one_le_mul₀ hnorm_pos).mpr hle⟩

/-- Consequence of `MertensConjecture` under standard Lean axioms (proved directly from
Dirichlet-series inversion without invoking `not_mertensConjecture`): `RiemannHypothesis` holds,
every upper-half-plane nontrivial zero $\rho$ of $\zeta(s)$ is simple, and $0 < \alpha \le 1$. -/
theorem otr_mertensConjecture_implies_rh_and_simple_zeros (hM : MertensConjecture) :
    RiemannHypothesis ∧
      (∀ ρ ∈ riemannZetaUpperZeros, deriv riemannZeta ρ ≠ 0) ∧
      (∀ ρ ∈ riemannZetaUpperZeros, 0 < zetaZeroAlpha ρ ∧ zetaZeroAlpha ρ ≤ 1) := by
  refine otr_abs_mertens_le_implies_rh_and_simple_zeros zero_lt_one fun x hx ↦ ?_
  rw [one_mul]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [mertens_one]
  · exact (mertensConjecture_iff.mp hM x hlt).le

/-- Finite Odlyzko–te Riele trigonometric zeta-zero sum in the $x$-coordinate,
$q_N(x) = 2 \sum_{0 < \gamma < N} \alpha \cos(\gamma \log x - \psi)$. -/
@[expose]
noncomputable def mertensTrigSumAt (N x : ℝ) : ℝ :=
  mertensTrigSum N (Real.log x)

/-- Definitional unfolding of `mertensTrigSumAt`. -/
theorem mertensTrigSumAt_def (N x : ℝ) :
    mertensTrigSumAt N x = mertensTrigSum N (Real.log x) := rfl

@[simp, grind =]
theorem mertensTrigSumAt_exp (N y : ℝ) :
    mertensTrigSumAt N (Real.exp y) = mertensTrigSum N y := by
  rw [mertensTrigSumAt_def, Real.log_exp]

/-- Guarded explicit sum formula for `mertensTrigSumAt N x` on the positive half-line $x > 0$,
together with $\exp(\log x) = x$. -/
theorem mertensTrigSumAt_eq_two_mul_sum {x : ℝ} (hx : 0 < x) (N : ℝ) :
    Real.exp (Real.log x) = x ∧
      mertensTrigSumAt N x =
        2 * ∑ ρ ∈ riemannZetaUpperZerosFinset N,
          zetaZeroAlpha ρ * Real.cos (zetaZeroOrdinate ρ * Real.log x - zetaZeroPsi ρ) := by
  refine ⟨Real.exp_log hx, ?_⟩
  conv_lhs => rw [← Real.exp_log hx, mertensTrigSumAt_exp]
  rw [mertensTrigSum_def, mertensGaussianSum_def]
  simp only [zetaZeroDampedAlpha_zero, zetaZeroOrdinate_def]

/-- Continuity of $x \mapsto q_N(x)$ on the open positive half-line $(0, \infty)$. -/
theorem continuousOn_mertensTrigSumAt (N : ℝ) :
    ContinuousOn (mertensTrigSumAt N) (Ioi 0) :=
  (continuous_mertensGaussianSum N 0).comp_continuousOn
    (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)

/-- Positive-alignment simultaneous Diophantine lower bound on $q_N(x)$ for $x > 0$:
$2 \sum_{0 < \gamma < N} \alpha - \sum_{0 < \gamma < N} \alpha |\gamma \log x - \psi|_{2\pi}^2
\le q_N(x)$. -/
theorem le_mertensTrigSumAt {x : ℝ} (hx : 0 < x) (N : ℝ) :
    2 * (∑ ρ ∈ riemannZetaUpperZerosFinset N, zetaZeroAlpha ρ) -
        ∑ ρ ∈ riemannZetaUpperZerosFinset N,
          zetaZeroAlpha ρ * (Real.centeredModTwoPi (ρ.im * Real.log x - zetaZeroPsi ρ)) ^ 2 ≤
      mertensTrigSumAt N x := by
  conv_rhs => rw [← Real.exp_log hx, mertensTrigSumAt_exp]
  exact le_mertensTrigSum N (Real.log x)

/-- Negative-alignment simultaneous Diophantine upper bound on $q_N(x)$ for $x > 0$:
$q_N(x) \le -2 \sum_{0 < \gamma < N} \alpha +
\sum_{0 < \gamma < N} \alpha |\gamma \log x - \psi - \pi|_{2\pi}^2$. -/
theorem mertensTrigSumAt_le {x : ℝ} (hx : 0 < x) (N : ℝ) :
    mertensTrigSumAt N x ≤
      -(2 * ∑ ρ ∈ riemannZetaUpperZerosFinset N, zetaZeroAlpha ρ) +
        ∑ ρ ∈ riemannZetaUpperZerosFinset N,
          zetaZeroAlpha ρ *
            (Real.centeredModTwoPi (ρ.im * Real.log x - zetaZeroPsi ρ - Real.pi)) ^ 2 := by
  conv_lhs => rw [← Real.exp_log hx, mertensTrigSumAt_exp]
  exact mertensTrigSum_le N (Real.log x)


/-! ## 2. Odlyzko–te Riele $(N + 2) \times (N + 2)$ and $(N + 1) \times (N + 1)$ Matrices -/


/-- Odlyzko–te Riele's $(N + 2) \times (N + 2)$ integer basis matrix for weighted inhomogeneous
simultaneous Diophantine approximation of zeta-zero phases, using exact integer-exponent scaling
$(2 : \mathbb{R})^{\nu - 10}$ in the final row and $(2 : \mathbb{Z})^\nu N^4$ in the penultimate
diagonal entry. -/
@[expose]
noncomputable def otrMatrix {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) :
    Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ :=
  Matrix.of fun r c ↦
    if hr : r.1 < N then
      if c.1 = r.1 then ⌊2 * Real.pi * Real.sqrt (α ⟨r.1, hr⟩) * (2 : ℝ) ^ ν⌋ else 0
    else if r.1 = N then
      if hc : c.1 < N then -⌊Real.sqrt (α ⟨c.1, hc⟩) * ψ ⟨c.1, hc⟩ * (2 : ℝ) ^ ν⌋
      else if c.1 = N then (2 : ℤ) ^ ν * (N : ℤ) ^ 4
      else 0
    else
      if hc : c.1 < N then
        ⌊Real.sqrt (α ⟨c.1, hc⟩) * γ ⟨c.1, hc⟩ * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋
      else if c.1 = N then 0
      else 1

/-- Definitional unfolding of `otrMatrix`. -/
theorem otrMatrix_def {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) :
    otrMatrix α γ ψ ν = Matrix.of fun r c ↦
      if hr : r.1 < N then
        if c.1 = r.1 then ⌊2 * Real.pi * Real.sqrt (α ⟨r.1, hr⟩) * (2 : ℝ) ^ ν⌋ else 0
      else if r.1 = N then
        if hc : c.1 < N then -⌊Real.sqrt (α ⟨c.1, hc⟩) * ψ ⟨c.1, hc⟩ * (2 : ℝ) ^ ν⌋
        else if c.1 = N then (2 : ℤ) ^ ν * (N : ℤ) ^ 4
        else 0
      else
        if hc : c.1 < N then
          ⌊Real.sqrt (α ⟨c.1, hc⟩) * γ ⟨c.1, hc⟩ * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋
        else if c.1 = N then 0
        else 1 := rfl

@[simp, grind =]
theorem otrMatrix_castAdd_castAdd {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (i j : Fin N) :
    otrMatrix α γ ψ ν (Fin.castAdd 2 i) (Fin.castAdd 2 j) =
      if j = i then ⌊2 * Real.pi * Real.sqrt (α i) * (2 : ℝ) ^ ν⌋ else 0 := by
  simp [otrMatrix_def, Fin.ext_iff]

@[simp, grind =]
theorem otrMatrix_castAdd_penultimate {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (i : Fin N) :
    otrMatrix α γ ψ ν (Fin.castAdd 2 i) (Fin.castSucc (Fin.last N)) = 0 := by
  simp [otrMatrix_def, i.2.ne']

@[simp, grind =]
theorem otrMatrix_castAdd_last {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (i : Fin N) :
    otrMatrix α γ ψ ν (Fin.castAdd 2 i) (Fin.last (N + 1)) = 0 := by
  have hne : N + 1 ≠ i.1 := by omega
  simp [otrMatrix_def, hne]

@[simp, grind =]
theorem otrMatrix_penultimate_castAdd {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (j : Fin N) :
    otrMatrix α γ ψ ν (Fin.castSucc (Fin.last N)) (Fin.castAdd 2 j) =
      -⌊Real.sqrt (α j) * ψ j * (2 : ℝ) ^ ν⌋ := by simp [otrMatrix_def]

@[simp, grind =]
theorem otrMatrix_penultimate_penultimate {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) :
    otrMatrix α γ ψ ν (Fin.castSucc (Fin.last N)) (Fin.castSucc (Fin.last N)) =
      (2 : ℤ) ^ ν * (N : ℤ) ^ 4 := by simp [otrMatrix_def]

@[simp, grind =]
theorem otrMatrix_penultimate_last {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) :
    otrMatrix α γ ψ ν (Fin.castSucc (Fin.last N)) (Fin.last (N + 1)) = 0 := by simp [otrMatrix_def]

@[simp, grind =]
theorem otrMatrix_last_castAdd {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (j : Fin N) :
    otrMatrix α γ ψ ν (Fin.last (N + 1)) (Fin.castAdd 2 j) =
      ⌊Real.sqrt (α j) * γ j * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋ := by simp [otrMatrix_def]

@[simp, grind =]
theorem otrMatrix_last_penultimate {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) :
    otrMatrix α γ ψ ν (Fin.last (N + 1)) (Fin.castSucc (Fin.last N)) = 0 := by simp [otrMatrix_def]

@[simp, grind =]
theorem otrMatrix_last_last {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) :
    otrMatrix α γ ψ ν (Fin.last (N + 1)) (Fin.last (N + 1)) = 1 := by simp [otrMatrix_def]

/-- `otrMatrix α γ ψ ν` is lower triangular (`otrMatrix α γ ψ ν r c = 0` for `r < c`). -/
theorem isLowerTriangular_otrMatrix {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) :
    (otrMatrix α γ ψ ν).IsLowerTriangular := by
  intro r c hrc
  have hlt : r.1 < c.1 := OrderDual.toDual_lt_toDual.mp hrc
  rw [otrMatrix_def, Matrix.of_apply]
  split_ifs <;> omega

/-- Exact determinant of `otrMatrix`:
$\det(\mathrm{otrMatrix}) = 2^\nu N^4 \prod_{i < N} \lfloor 2\pi \sqrt{\alpha_i} 2^\nu \rfloor$. -/
theorem det_otrMatrix {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) :
    (otrMatrix α γ ψ ν).det =
      (2 : ℤ) ^ ν * (N : ℤ) ^ 4 *
        ∏ i : Fin N, ⌊2 * Real.pi * Real.sqrt (α i) * (2 : ℝ) ^ ν⌋ := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_otrMatrix α γ ψ ν),
    Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
  simp only [castSucc_castSucc_eq_castAdd_two, otrMatrix_castAdd_castAdd, ↓reduceIte,
    otrMatrix_penultimate_penultimate, otrMatrix_last_last, mul_one]
  ring

/-- The $(N + 1) \times (N + 1)$ integer basis matrix for the approximate closest-vector problem
(aCVP) interpretation of Odlyzko–te Riele's lattice reduction. -/
@[expose]
noncomputable def otrCvpMatrix {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℤ :=
  Matrix.of fun r c ↦
    if hr : r.1 < N then
      if c.1 = r.1 then ⌊2 * Real.pi * Real.sqrt (α ⟨r.1, hr⟩) * (2 : ℝ) ^ ν⌋ else 0
    else
      if hc : c.1 < N then
        ⌊Real.sqrt (α ⟨c.1, hc⟩) * γ ⟨c.1, hc⟩ * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋
      else 1

/-- Definitional unfolding of `otrCvpMatrix`. -/
theorem otrCvpMatrix_def {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) :
    otrCvpMatrix α γ ν = Matrix.of fun r c ↦
      if hr : r.1 < N then
        if c.1 = r.1 then ⌊2 * Real.pi * Real.sqrt (α ⟨r.1, hr⟩) * (2 : ℝ) ^ ν⌋ else 0
      else
        if hc : c.1 < N then
          ⌊Real.sqrt (α ⟨c.1, hc⟩) * γ ⟨c.1, hc⟩ * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋
        else 1 := rfl

@[simp, grind =]
theorem otrCvpMatrix_castSucc_castSucc {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) (i j : Fin N) :
    otrCvpMatrix α γ ν (Fin.castSucc i) (Fin.castSucc j) =
      if j = i then ⌊2 * Real.pi * Real.sqrt (α i) * (2 : ℝ) ^ ν⌋ else 0 := by
  simp [otrCvpMatrix_def, Fin.ext_iff]

@[simp, grind =]
theorem otrCvpMatrix_castSucc_last {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) (i : Fin N) :
    otrCvpMatrix α γ ν (Fin.castSucc i) (Fin.last N) = 0 := by simp [otrCvpMatrix_def, i.2.ne']

@[simp, grind =]
theorem otrCvpMatrix_last_castSucc {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) (j : Fin N) :
    otrCvpMatrix α γ ν (Fin.last N) (Fin.castSucc j) =
      ⌊Real.sqrt (α j) * γ j * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋ := by simp [otrCvpMatrix_def]

@[simp, grind =]
theorem otrCvpMatrix_last_last {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) :
    otrCvpMatrix α γ ν (Fin.last N) (Fin.last N) = 1 := by simp [otrCvpMatrix_def]

/-- `otrCvpMatrix α γ ν` is lower triangular. -/
theorem isLowerTriangular_otrCvpMatrix {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) :
    (otrCvpMatrix α γ ν).IsLowerTriangular := by
  intro r c hrc
  have hlt : r.1 < c.1 := OrderDual.toDual_lt_toDual.mp hrc
  rw [otrCvpMatrix_def, Matrix.of_apply]; split_ifs <;> omega

/-- Exact determinant of `otrCvpMatrix`:
$\det(\mathrm{otrCvpMatrix}) = \prod_{i < N} \lfloor 2\pi \sqrt{\alpha_i} 2^\nu \rfloor$. -/
theorem det_otrCvpMatrix {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) :
    (otrCvpMatrix α γ ν).det =
      ∏ i : Fin N, ⌊2 * Real.pi * Real.sqrt (α i) * (2 : ℝ) ^ ν⌋ := by
  rw [Matrix.det_of_isLowerTriangular _ (isLowerTriangular_otrCvpMatrix α γ ν),
    Fin.prod_univ_castSucc]; simp


/-! ## 3. Euclidean Row Lattices, Reduced Basis Vectors, and aCVP Correspondence -/


private lemma ofLp_sum_smul {d : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (b : ι → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    (∑ i ∈ s, c i • b i) j = ∑ i ∈ s, c i * b i j := by
  simp [WithLp.ofLp_sum, Finset.sum_apply]

/-- The $i$-th row of `otrMatrix α γ ψ ν` embedded in `EuclideanSpace ℝ (Fin (N + 2))`
equipped with the standard Euclidean $L^2$ norm. -/
@[expose]
noncomputable def otrRowBasis {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (i : Fin (N + 2)) : EuclideanSpace ℝ (Fin (N + 2)) :=
  (EuclideanSpace.equiv (Fin (N + 2)) ℝ).symm fun j ↦ (otrMatrix α γ ψ ν i j : ℝ)

/-- Definitional unfolding of `otrRowBasis`. -/
theorem otrRowBasis_def {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (i : Fin (N + 2)) :
    otrRowBasis α γ ψ ν i =
      (EuclideanSpace.equiv (Fin (N + 2)) ℝ).symm fun j ↦ (otrMatrix α γ ψ ν i j : ℝ) := rfl

@[simp, grind =]
theorem otrRowBasis_apply {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (i j : Fin (N + 2)) :
    otrRowBasis α γ ψ ν i j = (otrMatrix α γ ψ ν i j : ℝ) := rfl

/-- `otrRowBasis` coincides with the Euclidean column family of the transpose
`(otrMatrix α γ ψ ν)ᵀ`. -/
theorem colVec_transpose_otrMatrix {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) :
    (otrMatrix α γ ψ ν)ᵀ.colVec = otrRowBasis α γ ψ ν := by
  ext i j; simp [Matrix.colVec_apply]

/-- When $0 < N$ and every quantized modulus $\lfloor 2\pi \sqrt{\alpha_i} 2^\nu \rfloor$ is
strictly positive, `otrRowBasis α γ ψ ν` is $\mathbb{R}$-linearly independent in
`EuclideanSpace ℝ (Fin (N + 2))`. -/
theorem linearIndependent_otrRowBasis {N : ℕ} {α : Fin N → ℝ} (γ ψ : Fin N → ℝ) {ν : ℕ}
    (hN : 0 < N)
    (hα : ∀ i : Fin N, 0 < ⌊2 * Real.pi * Real.sqrt (α i) * (2 : ℝ) ^ ν⌋) :
    LinearIndependent ℝ (otrRowBasis α γ ψ ν) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord : ∀ j : Fin (N + 2),
      ∑ i : Fin (N + 2), c i * (otrMatrix α γ ψ ν i j : ℝ) = 0 := fun j ↦ by
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (N + 2)) ↦ v j) hc
    rwa [ofLp_sum_smul] at hj
  have hc_last : c (Fin.last (N + 1)) = 0 := by
    have h := hcoord (Fin.last (N + 1))
    rw [sum_fin_add_two] at h; simpa using h
  have hc_pen : c (Fin.castSucc (Fin.last N)) = 0 := by
    have h := hcoord (Fin.castSucc (Fin.last N))
    rw [sum_fin_add_two] at h
    simp only [otrMatrix_castAdd_penultimate, Int.cast_zero, mul_zero, Finset.sum_const_zero,
      zero_add, otrMatrix_penultimate_penultimate, otrMatrix_last_penultimate,
      add_zero] at h
    have hM_pos : (0 : ℝ) < (((2 : ℤ) ^ ν * (N : ℤ) ^ 4 : ℤ) : ℝ) := by positivity
    exact (mul_eq_zero.mp h).resolve_right hM_pos.ne'
  intro r
  rcases fin_add_two_cases r with ⟨j, rfl⟩ | rfl | rfl
  · have h := hcoord (Fin.castAdd 2 j)
    rw [sum_fin_add_two, hc_pen, hc_last, zero_mul, zero_mul, add_zero, add_zero,
      Finset.sum_eq_single j] at h
    · simp only [otrMatrix_castAdd_castAdd, ↓reduceIte] at h
      have hd_pos : (0 : ℝ) < (⌊2 * Real.pi * Real.sqrt (α j) * (2 : ℝ) ^ ν⌋ : ℝ) := by
        exact_mod_cast hα j
      exact (mul_eq_zero.mp h).resolve_right hd_pos.ne'
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · exact hc_pen
  · exact hc_last

/-- The Odlyzko–te Riele lattice $L_0 \le \mathbb{R}^{N + 2}$ in
`EuclideanSpace ℝ (Fin (N + 2))` generated by integer linear combinations of `otrRowBasis`. -/
@[expose]
noncomputable def otrRowLattice {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) :
    AddSubgroup (EuclideanSpace ℝ (Fin (N + 2))) where
  carrier := {v | ∃ c : Fin (N + 2) → ℤ, ∑ i : Fin (N + 2), (c i : ℝ) • otrRowBasis α γ ψ ν i = v}
  add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
    subst h₁ h₂; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨c, hc⟩ ↦ ⟨-c, by
    subst hc; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [neg_smul]⟩

/-- Definitional unfolding of `otrRowLattice`. -/
theorem mem_otrRowLattice_iff_sum {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (v : EuclideanSpace ℝ (Fin (N + 2))) :
    v ∈ otrRowLattice α γ ψ ν ↔
      ∃ c : Fin (N + 2) → ℤ, ∑ i : Fin (N + 2), (c i : ℝ) • otrRowBasis α γ ψ ν i = v := Iff.rfl

/-- Equivalence between membership in `otrRowLattice` and membership in the matrix column
lattice `((otrMatrix α γ ψ ν)ᵀ.map Int.cast).colLattice`. -/
@[simp, grind =]
theorem mem_otrRowLattice_iff_colLattice {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (v : EuclideanSpace ℝ (Fin (N + 2))) :
    v ∈ otrRowLattice α γ ψ ν ↔
      (EuclideanSpace.equiv (Fin (N + 2)) ℝ v) ∈
        ((otrMatrix α γ ψ ν)ᵀ.map (Int.cast : ℤ → ℝ)).colLattice := by
  rw [mem_otrRowLattice_iff_sum, Matrix.mem_colLattice_iff_sum]
  refine exists_congr fun c ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · subst hv; ext j
    change (∑ i, (c i : ℝ) • ((otrMatrix α γ ψ ν)ᵀ.map Int.cast).col i) j =
      (∑ i, (c i : ℝ) • otrRowBasis α γ ψ ν i) j
    rw [ofLp_sum_smul]; simp [Finset.sum_apply, Matrix.col_apply]
  · ext j; have hj := congrFun hv j; rw [ofLp_sum_smul]
    simpa [Finset.sum_apply, Matrix.col_apply] using hj

/-- Exact coordinate characterization of all vectors in `otrRowLattice α γ ψ ν`. -/
theorem mem_otrRowLattice_iff {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (v : EuclideanSpace ℝ (Fin (N + 2))) :
    v ∈ otrRowLattice α γ ψ ν ↔
      ∃ (p : Fin N → ℤ) (k z : ℤ),
        (∀ j : Fin N,
          v (Fin.castAdd 2 j) =
            ((p j * ⌊2 * Real.pi * Real.sqrt (α j) * (2 : ℝ) ^ ν⌋ +
              z * ⌊Real.sqrt (α j) * γ j * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋ -
              k * ⌊Real.sqrt (α j) * ψ j * (2 : ℝ) ^ ν⌋ : ℤ) : ℝ)) ∧
        v (Fin.castSucc (Fin.last N)) = ((k * ((2 : ℤ) ^ ν * (N : ℤ) ^ 4) : ℤ) : ℝ) ∧
        v (Fin.last (N + 1)) = (z : ℝ) := by
  rw [mem_otrRowLattice_iff_sum]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j ↦ c (Fin.castAdd 2 j), c (Fin.castSucc (Fin.last N)), c (Fin.last (N + 1)),
      fun j ↦ ?_, ?_, ?_⟩
    · rw [ofLp_sum_smul, sum_fin_add_two, Finset.sum_eq_single j]
      · simp; ring
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [ofLp_sum_smul, sum_fin_add_two]; simp
    · rw [ofLp_sum_smul, sum_fin_add_two]; simp
  · rintro ⟨p, k, z, hfirst, hpen, hlast⟩
    refine ⟨fun i ↦ if hi : i.1 < N then p ⟨i.1, hi⟩ else if i.1 = N then k else z, ?_⟩
    ext col; rw [ofLp_sum_smul, sum_fin_add_two]
    rcases fin_add_two_cases col with ⟨j, rfl⟩ | rfl | rfl
    · rw [hfirst j, Finset.sum_eq_single j]
      · simp; ring
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [hpen]; simp
    · rw [hlast]; simp

/-- The canonical Odlyzko–te Riele lattice vector with positive penultimate coordinate $+2^\nu N^4$
associated to integer winding numbers $p : \mathrm{Fin}\,N \to \mathbb{Z}$ and discrete height
parameter $z \in \mathbb{Z}$. -/
@[expose]
noncomputable def otrCandidateVec {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (p : Fin N → ℤ) (z : ℤ) : EuclideanSpace ℝ (Fin (N + 2)) :=
  (EuclideanSpace.equiv (Fin (N + 2)) ℝ).symm fun c ↦
    if hc : c.1 < N then
      ((p ⟨c.1, hc⟩ * ⌊2 * Real.pi * Real.sqrt (α ⟨c.1, hc⟩) * (2 : ℝ) ^ ν⌋ +
        z * ⌊Real.sqrt (α ⟨c.1, hc⟩) * γ ⟨c.1, hc⟩ * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋ -
        ⌊Real.sqrt (α ⟨c.1, hc⟩) * ψ ⟨c.1, hc⟩ * (2 : ℝ) ^ ν⌋ : ℤ) : ℝ)
    else if c.1 = N then (((2 : ℤ) ^ ν * (N : ℤ) ^ 4 : ℤ) : ℝ)
    else (z : ℝ)

/-- Definitional unfolding of `otrCandidateVec`. -/
theorem otrCandidateVec_def {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (p : Fin N → ℤ) (z : ℤ) :
    otrCandidateVec α γ ψ ν p z =
      (EuclideanSpace.equiv (Fin (N + 2)) ℝ).symm fun c ↦
        if hc : c.1 < N then
          ((p ⟨c.1, hc⟩ * ⌊2 * Real.pi * Real.sqrt (α ⟨c.1, hc⟩) * (2 : ℝ) ^ ν⌋ +
            z * ⌊Real.sqrt (α ⟨c.1, hc⟩) * γ ⟨c.1, hc⟩ * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋ -
            ⌊Real.sqrt (α ⟨c.1, hc⟩) * ψ ⟨c.1, hc⟩ * (2 : ℝ) ^ ν⌋ : ℤ) : ℝ)
        else if c.1 = N then (((2 : ℤ) ^ ν * (N : ℤ) ^ 4 : ℤ) : ℝ)
        else (z : ℝ) := rfl

@[simp, grind =]
theorem otrCandidateVec_castAdd {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (p : Fin N → ℤ) (z : ℤ) (j : Fin N) :
    otrCandidateVec α γ ψ ν p z (Fin.castAdd 2 j) =
      ((p j * ⌊2 * Real.pi * Real.sqrt (α j) * (2 : ℝ) ^ ν⌋ +
        z * ⌊Real.sqrt (α j) * γ j * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋ -
        ⌊Real.sqrt (α j) * ψ j * (2 : ℝ) ^ ν⌋ : ℤ) : ℝ) := by simp [otrCandidateVec_def]

@[simp, grind =]
theorem otrCandidateVec_penultimate {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (p : Fin N → ℤ) (z : ℤ) :
    otrCandidateVec α γ ψ ν p z (Fin.castSucc (Fin.last N)) =
      (((2 : ℤ) ^ ν * (N : ℤ) ^ 4 : ℤ) : ℝ) := by simp [otrCandidateVec_def]

@[simp, grind =]
theorem otrCandidateVec_last {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (p : Fin N → ℤ) (z : ℤ) :
    otrCandidateVec α γ ψ ν p z (Fin.last (N + 1)) = (z : ℝ) := by simp [otrCandidateVec_def]

/-- Every candidate vector `otrCandidateVec α γ ψ ν p z` belongs to `otrRowLattice α γ ψ ν`. -/
theorem otrCandidateVec_mem_otrRowLattice {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (p : Fin N → ℤ) (z : ℤ) :
    otrCandidateVec α γ ψ ν p z ∈ otrRowLattice α γ ψ ν :=
  (mem_otrRowLattice_iff α γ ψ ν _).mpr ⟨p, 1, z, fun _ ↦ by simp, by simp, by simp⟩

/-- Rigorous phase-alignment rounding bound: at $y = z \cdot 2^{-10}$, the $i$-th coordinate of
`otrCandidateVec α γ ψ ν p z` bounds $2^\nu \sqrt{\alpha_i} |\gamma_i y - \psi_i|_{2\pi}$ up to
the quantization error $|p_i| + |z| + 1$. -/
theorem abs_centeredModTwoPi_le_otrCandidateVec {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (p : Fin N → ℤ) (z : ℤ) (i : Fin N) :
    (2 : ℝ) ^ ν * Real.sqrt (α i) *
        |Real.centeredModTwoPi (γ i * ((z : ℝ) * (2 : ℝ) ^ (-10 : ℤ)) - ψ i)| ≤
      |otrCandidateVec α γ ψ ν p z (Fin.castAdd 2 i)| + |(p i : ℝ)| + |(z : ℝ)| + 1 := by
  set A : ℝ := 2 * Real.pi * Real.sqrt (α i) * (2 : ℝ) ^ ν
  set B : ℝ := Real.sqrt (α i) * γ i * (2 : ℝ) ^ ((ν : ℤ) - 10)
  set C : ℝ := Real.sqrt (α i) * ψ i * (2 : ℝ) ^ ν
  have hA : |(⌊A⌋ : ℝ) - A| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor A], by linarith [Int.floor_le A]⟩
  have hB : |(⌊B⌋ : ℝ) - B| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor B], by linarith [Int.floor_le B]⟩
  have hC : |(⌊C⌋ : ℝ) - C| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Int.sub_one_lt_floor C], by linarith [Int.floor_le C]⟩
  have hzpow : (2 : ℝ) ^ ((ν : ℤ) - 10) = (2 : ℝ) ^ ν * (2 : ℝ) ^ (-10 : ℤ) := by
    rw [show ((ν : ℤ) - 10) = (ν : ℤ) + (-10 : ℤ) by ring, zpow_add₀ two_ne_zero, zpow_natCast]
  set E : ℝ := otrCandidateVec α γ ψ ν p z (Fin.castAdd 2 i)
  set R : ℝ := (2 : ℝ) ^ ν * Real.sqrt (α i) *
    ((γ i * ((z : ℝ) * (2 : ℝ) ^ (-10 : ℤ)) - ψ i) + (p i : ℝ) * (2 * Real.pi))
  have hdiff : R - E =
      -(p i : ℝ) * ((⌊A⌋ : ℝ) - A) - (z : ℝ) * ((⌊B⌋ : ℝ) - B) + ((⌊C⌋ : ℝ) - C) := by
    simp only [E, otrCandidateVec_castAdd, Int.cast_sub, Int.cast_add, Int.cast_mul, R, A, B, C,
      hzpow]; ring
  have hp_err : |-(p i : ℝ) * ((⌊A⌋ : ℝ) - A)| ≤ |(p i : ℝ)| := by
    rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) hA
  have hz_err : |(z : ℝ) * ((⌊B⌋ : ℝ) - B)| ≤ |(z : ℝ)| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hB
  have htri1 := abs_add_le
    (-(p i : ℝ) * ((⌊A⌋ : ℝ) - A) - (z : ℝ) * ((⌊B⌋ : ℝ) - B)) ((⌊C⌋ : ℝ) - C)
  have htri2 := abs_sub (-(p i : ℝ) * ((⌊A⌋ : ℝ) - A)) ((z : ℝ) * ((⌊B⌋ : ℝ) - B))
  have htri3 : |R| ≤ |E| + |R - E| := by
    simpa [show E + (R - E) = R by ring] using abs_add_le E (R - E)
  have hmod_le :
      (2 : ℝ) ^ ν * Real.sqrt (α i) *
          |Real.centeredModTwoPi (γ i * ((z : ℝ) * (2 : ℝ) ^ (-10 : ℤ)) - ψ i)| ≤ |R| := by
    have hnn : 0 ≤ (2 : ℝ) ^ ν * Real.sqrt (α i) := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
    rw [show |R| = (2 : ℝ) ^ ν * Real.sqrt (α i) *
        |(γ i * ((z : ℝ) * (2 : ℝ) ^ (-10 : ℤ)) - ψ i) + (p i : ℝ) * (2 * Real.pi)| by
      simp only [R, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ν),
        abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]]
    exact mul_le_mul_of_nonneg_left
      (Real.abs_centeredModTwoPi_le_abs_add_intCast_mul_two_pi _ (p i)) hnn
  rw [← hdiff] at htri1
  linarith

private lemma otr_transpose_mul_penultimate {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (M : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) (j : Fin (N + 2)) :
    ((otrMatrix α γ ψ ν)ᵀ * M) (Fin.castSucc (Fin.last N)) j =
      M (Fin.castSucc (Fin.last N)) j * ((2 : ℤ) ^ ν * (N : ℤ) ^ 4) := by
  rw [Matrix.mul_apply, sum_fin_add_two]
  simp [Matrix.transpose_apply, mul_comm]

/-- For every $N > 0$ and every unimodular integer basis transformation
$U \in \mathrm{GL}_{N+2}(\mathbb{Z})$, the transformed basis
$B' = (\mathrm{otrMatrix})^\top U$ spans `otrRowLattice` over $\mathbb{Z}$ and contains at least one
column whose penultimate entry is a nonzero integer multiple of $2^\nu N^4$. -/
theorem exists_otr_basis_penultimate_ne_zero {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (hN : 0 < N) (U : GL (Fin (N + 2)) ℤ) :
    (∀ v : EuclideanSpace ℝ (Fin (N + 2)),
      (∃ c : Fin (N + 2) → ℤ,
        ∑ j : Fin (N + 2),
          (c j : ℝ) •
            ((otrMatrix α γ ψ ν)ᵀ *
              (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ)).colVec j = v) ↔
        v ∈ otrRowLattice α γ ψ ν) ∧
    ∃ (j : Fin (N + 2)) (k : ℤ),
      k ≠ 0 ∧
      ((otrMatrix α γ ψ ν)ᵀ * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ))
        (Fin.castSucc (Fin.last N)) j ≠ 0 ∧
      ((otrMatrix α γ ψ ν)ᵀ * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ))
        (Fin.castSucc (Fin.last N)) j = k * ((2 : ℤ) ^ ν * (N : ℤ) ^ 4) := by
  let B := (otrMatrix α γ ψ ν)ᵀ
  refine ⟨fun v ↦ ?_, ?_⟩
  · rw [mem_otrRowLattice_iff_colLattice, ← Matrix.colLattice_map_mul_gl_eq B U,
      Matrix.mem_colLattice_iff_sum]
    refine exists_congr fun c ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
    · ext r; have hr := congrArg (fun w : EuclideanSpace ℝ (Fin (N + 2)) ↦ w r) hv
      rw [ofLp_sum_smul] at hr; simpa [Finset.sum_apply, Matrix.colVec_apply, Matrix.col_apply]
        using hr
    · ext r; have hr := congrFun hv r; rw [ofLp_sum_smul]
      simpa [Finset.sum_apply, Matrix.colVec_apply, Matrix.col_apply] using hr
  · let r₀ : Fin (N + 2) := Fin.castSucc (Fin.last N)
    have hex : ∃ j : Fin (N + 2), (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) r₀ j ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 : ((U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) *
          ((U⁻¹ : GL (Fin (N + 2)) ℤ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ)) r₀ r₀ = 1 := by
        rw [U.mul_inv]; simp
      rw [Matrix.mul_apply] at h1; simp [hall] at h1
    obtain ⟨j, hj⟩ := hex
    have hM_ne : (2 : ℤ) ^ ν * (N : ℤ) ^ 4 ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero 4 (Nat.cast_ne_zero.mpr hN.ne'))
    have hpen := otr_transpose_mul_penultimate α γ ψ ν
      (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) j
    exact ⟨j, (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) r₀ j, hj,
      hpen ▸ mul_ne_zero hj hM_ne, hpen⟩

/-- Whenever $N > 0$ and a basis column of $B' = (\mathrm{otrMatrix})^\top U$ has nonzero
penultimate entry and Euclidean $L^2$ norm strictly less than $2 \cdot 2^\nu N^4$, its penultimate
multiplier is $k \in \{1, -1\}$, so either the basis vector itself or its negation equals
`otrCandidateVec α γ ψ ν p z` for explicit integers $p_1, \dots, p_N, z$. -/
theorem otr_basis_eq_otrCandidateVec_or_neg_of_norm_lt {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (hN : 0 < N) (U : GL (Fin (N + 2)) ℤ) (j : Fin (N + 2))
    (hne : ((otrMatrix α γ ψ ν)ᵀ * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ))
      (Fin.castSucc (Fin.last N)) j ≠ 0)
    (hnorm : ‖((otrMatrix α γ ψ ν)ᵀ *
        (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ)).colVec j‖ <
      2 * ((2 : ℝ) ^ ν * (N : ℝ) ^ 4)) :
    let B' := (otrMatrix α γ ψ ν)ᵀ * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ)
    let k : ℤ := (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) (Fin.castSucc (Fin.last N)) j
    (k = 1 ∨ k = -1) ∧
      ∃ (p : Fin N → ℤ) (z : ℤ),
        (k = 1 → B'.colVec j = otrCandidateVec α γ ψ ν p z) ∧
        (k = -1 → -B'.colVec j = otrCandidateVec α γ ψ ν p z) ∧
        (B'.colVec j = otrCandidateVec α γ ψ ν p z ∨
          -B'.colVec j = otrCandidateVec α γ ψ ν p z) := by
  intro B' k
  have hpen_eq : ((otrMatrix α γ ψ ν)ᵀ * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ))
      (Fin.castSucc (Fin.last N)) j = k * ((2 : ℤ) ^ ν * (N : ℤ) ^ 4) :=
    otr_transpose_mul_penultimate α γ ψ ν _ j
  have hk_ne : k ≠ 0 := fun hk0 ↦ hne (by rw [hpen_eq, hk0, zero_mul])
  set M : ℝ := (2 : ℝ) ^ ν * (N : ℝ) ^ 4
  have hM_pos : 0 < M := by positivity
  have hcoord_le : |B'.colVec j (Fin.castSucc (Fin.last N))| ≤ ‖B'.colVec j‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (B'.colVec j) (Fin.castSucc (Fin.last N))
  have habs_pen : |B'.colVec j (Fin.castSucc (Fin.last N))| = |(k : ℝ)| * M := by
    rw [Matrix.colVec_apply]; change ((B' (Fin.castSucc (Fin.last N)) j : ℝ) |> abs) = _
    rw [show B' (Fin.castSucc (Fin.last N)) j = k * ((2 : ℤ) ^ ν * (N : ℤ) ^ 4) from hpen_eq]
    push_cast; rw [abs_mul, abs_of_pos hM_pos]
  have hk_abs_lt : |k| < 2 := by
    exact_mod_cast lt_of_mul_lt_mul_right (habs_pen ▸ hcoord_le.trans_lt hnorm) hM_pos.le
  obtain ⟨hk_lo, hk_hi⟩ := abs_lt.mp hk_abs_lt
  have hk_pm : k = 1 ∨ k = -1 := by
    rcases lt_trichotomy k 0 with hlt | heq | hgt
    · exact Or.inr (le_antisymm (Int.le_sub_one_of_lt hlt) (Int.add_one_le_of_lt hk_lo))
    · exact absurd heq hk_ne
    · exact Or.inl (le_antisymm (Int.le_of_lt_add_one hk_hi) (Int.add_one_le_of_lt hgt))
  have hcol_sum : B'.colVec j =
      ∑ r : Fin (N + 2),
        ((U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) r j : ℝ) • otrRowBasis α γ ψ ν r := by
    rw [← colVec_transpose_otrMatrix]; exact Matrix.colVec_mul (otrMatrix α γ ψ ν)ᵀ _ j
  have hpos_branch : k = 1 → B'.colVec j = otrCandidateVec α γ ψ ν
      (fun i ↦ k * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) (Fin.castAdd 2 i) j)
      (k * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) (Fin.last (N + 1)) j) := fun hk1 ↦ by
    ext c; rw [hcol_sum, ofLp_sum_smul, sum_fin_add_two]
    rcases fin_add_two_cases c with ⟨i, rfl⟩ | rfl | rfl
    · rw [Finset.sum_eq_single i]
      · simp [k, hk1]; ring
      · intro r _ hri; simp [hri.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [k, hk1]
    · simp [k, hk1]
  have hneg_branch : k = -1 → -B'.colVec j = otrCandidateVec α γ ψ ν
      (fun i ↦ k * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) (Fin.castAdd 2 i) j)
      (k * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ) (Fin.last (N + 1)) j) := fun hk_neg ↦ by
    ext c; rw [PiLp.neg_apply, hcol_sum, ofLp_sum_smul, sum_fin_add_two]
    rcases fin_add_two_cases c with ⟨i, rfl⟩ | rfl | rfl
    · rw [Finset.sum_eq_single i]
      · simp [k, hk_neg]; ring
      · intro r _ hri; simp [hri.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [k, hk_neg]
    · simp [k, hk_neg]
  exact ⟨hk_pm, _, _, hpos_branch, hneg_branch,
    hk_pm.imp hpos_branch hneg_branch⟩

/-- Unconditional existence of a $\delta$-Lovász-reduced integer basis of `otrRowLattice α γ ψ ν`
for any $\delta < 1$ when $0 < N$ and all quantized moduli are positive, together with a reduced
basis vector carrying a nonzero penultimate multiple of $2^\nu N^4$. -/
theorem exists_otr_isLovaszReduced_basis {N : ℕ} {α : Fin N → ℝ} (γ ψ : Fin N → ℝ) {ν : ℕ}
    (hN : 0 < N)
    (hα : ∀ i : Fin N, 0 < ⌊2 * Real.pi * Real.sqrt (α i) * (2 : ℝ) ^ ν⌋)
    {δ : ℝ} (hδ : δ < 1) :
    ∃ (U : GL (Fin (N + 2)) ℤ) (j : Fin (N + 2)) (k : ℤ),
      LinearIndependent ℝ
        (((otrMatrix α γ ψ ν)ᵀ * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ)).colVec) ∧
      IsLovaszReduced δ
        (((otrMatrix α γ ψ ν)ᵀ * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ)).colVec) ∧
      k ≠ 0 ∧
      ((otrMatrix α γ ψ ν)ᵀ * (U : Matrix (Fin (N + 2)) (Fin (N + 2)) ℤ))
        (Fin.castSucc (Fin.last N)) j = k * ((2 : ℤ) ^ ν * (N : ℤ) ^ 4) := by
  have hLI : LinearIndependent ℝ (otrMatrix α γ ψ ν)ᵀ.colVec := by
    rw [colVec_transpose_otrMatrix]; exact linearIndependent_otrRowBasis γ ψ hN hα
  obtain ⟨U, hred⟩ := Matrix.exists_gl_isLovaszReduced (otrMatrix α γ ψ ν)ᵀ hLI hδ
  obtain ⟨j, k, hk, _, hpen⟩ := (exists_otr_basis_penultimate_ne_zero α γ ψ ν hN U).2
  exact ⟨U, j, k, Matrix.linearIndependent_colVec_mul_gl hLI U, hred, hk, hpen⟩

/-! ### Approximate Closest-Vector Problem (aCVP) Lattice and Projection Equivalence -/

/-- The $i$-th row of `otrCvpMatrix α γ ν` embedded in `EuclideanSpace ℝ (Fin (N + 1))`. -/
@[expose]
noncomputable def otrCvpRowBasis {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ)
    (i : Fin (N + 1)) : EuclideanSpace ℝ (Fin (N + 1)) :=
  (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun j ↦ (otrCvpMatrix α γ ν i j : ℝ)

/-- Definitional unfolding of `otrCvpRowBasis`. -/
theorem otrCvpRowBasis_def {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) (i : Fin (N + 1)) :
    otrCvpRowBasis α γ ν i =
      (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun j ↦ (otrCvpMatrix α γ ν i j : ℝ) :=
  rfl

@[simp, grind =]
theorem otrCvpRowBasis_apply {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) (i j : Fin (N + 1)) :
    otrCvpRowBasis α γ ν i j = (otrCvpMatrix α γ ν i j : ℝ) := rfl

/-- When all quantized moduli $\lfloor 2\pi \sqrt{\alpha_i} 2^\nu \rfloor$ are positive,
`otrCvpRowBasis α γ ν` is $\mathbb{R}$-linearly independent in `EuclideanSpace ℝ (Fin (N + 1))`. -/
theorem linearIndependent_otrCvpRowBasis {N : ℕ} {α : Fin N → ℝ} (γ : Fin N → ℝ) {ν : ℕ}
    (hα : ∀ i : Fin N, 0 < ⌊2 * Real.pi * Real.sqrt (α i) * (2 : ℝ) ^ ν⌋) :
    LinearIndependent ℝ (otrCvpRowBasis α γ ν) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcoord : ∀ j : Fin (N + 1),
      ∑ i : Fin (N + 1), c i * (otrCvpMatrix α γ ν i j : ℝ) = 0 := fun j ↦ by
    have hj := congrArg (fun v : EuclideanSpace ℝ (Fin (N + 1)) ↦ v j) hc
    rwa [ofLp_sum_smul] at hj
  have hc_last : c (Fin.last N) = 0 := by
    have h := hcoord (Fin.last N); rw [Fin.sum_univ_castSucc] at h; simpa using h
  intro r
  rcases fin_add_one_cases r with ⟨j, rfl⟩ | rfl
  · have h := hcoord (Fin.castSucc j)
    rw [Fin.sum_univ_castSucc, hc_last, zero_mul, add_zero, Finset.sum_eq_single j] at h
    · simp only [otrCvpMatrix_castSucc_castSucc, ↓reduceIte] at h
      have hd_pos : (0 : ℝ) < (⌊2 * Real.pi * Real.sqrt (α j) * (2 : ℝ) ^ ν⌋ : ℝ) := by
        exact_mod_cast hα j
      exact (mul_eq_zero.mp h).resolve_right hd_pos.ne'
    · intro i _ hij; simp [hij.symm]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · exact hc_last

/-- The $(N + 1)$-dimensional aCVP lattice in `EuclideanSpace ℝ (Fin (N + 1))` generated over
$\mathbb{Z}$ by the rows of `otrCvpMatrix α γ ν`. -/
@[expose]
noncomputable def otrCvpRowLattice {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ) :
    AddSubgroup (EuclideanSpace ℝ (Fin (N + 1))) where
  carrier := {u | ∃ c : Fin (N + 1) → ℤ, ∑ i : Fin (N + 1), (c i : ℝ) • otrCvpRowBasis α γ ν i = u}
  add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
    subst h₁ h₂; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_smul]⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨c, hc⟩ ↦ ⟨-c, by
    subst hc; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [neg_smul]⟩

/-- Definitional unfolding of `otrCvpRowLattice`. -/
theorem mem_otrCvpRowLattice_iff_sum {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ)
    (u : EuclideanSpace ℝ (Fin (N + 1))) :
    u ∈ otrCvpRowLattice α γ ν ↔
      ∃ c : Fin (N + 1) → ℤ, ∑ i : Fin (N + 1), (c i : ℝ) • otrCvpRowBasis α γ ν i = u := Iff.rfl

/-- Exact coordinate characterization of `otrCvpRowLattice α γ ν`. -/
theorem mem_otrCvpRowLattice_iff {N : ℕ} (α γ : Fin N → ℝ) (ν : ℕ)
    (u : EuclideanSpace ℝ (Fin (N + 1))) :
    u ∈ otrCvpRowLattice α γ ν ↔
      ∃ (p : Fin N → ℤ) (z : ℤ),
        (∀ j : Fin N,
          u (Fin.castSucc j) =
            ((p j * ⌊2 * Real.pi * Real.sqrt (α j) * (2 : ℝ) ^ ν⌋ +
              z * ⌊Real.sqrt (α j) * γ j * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋ : ℤ) : ℝ)) ∧
        u (Fin.last N) = (z : ℝ) := by
  rw [mem_otrCvpRowLattice_iff_sum]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨fun j ↦ c (Fin.castSucc j), c (Fin.last N), fun j ↦ ?_, ?_⟩
    · rw [ofLp_sum_smul, Fin.sum_univ_castSucc, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [ofLp_sum_smul, Fin.sum_univ_castSucc]; simp
  · rintro ⟨p, z, hfirst, hlast⟩
    refine ⟨fun i ↦ if hi : i.1 < N then p ⟨i.1, hi⟩ else z, ?_⟩
    ext col; rw [ofLp_sum_smul, Fin.sum_univ_castSucc]
    rcases fin_add_one_cases col with ⟨j, rfl⟩ | rfl
    · rw [hfirst j, Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij.symm]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    · rw [hlast]; simp

/-- The target vector
$(-\lfloor \sqrt{\alpha_1}\psi_1 2^\nu \rfloor, \dots, -\lfloor \sqrt{\alpha_N}\psi_N 2^\nu \rfloor,
0) \in \mathbb{R}^{N + 1}$ for the aCVP formulation of Odlyzko–te Riele's lattice reduction. -/
@[expose]
noncomputable def otrCvpTarget {N : ℕ} (α ψ : Fin N → ℝ) (ν : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun c ↦
    if hc : c.1 < N then ((-⌊Real.sqrt (α ⟨c.1, hc⟩) * ψ ⟨c.1, hc⟩ * (2 : ℝ) ^ ν⌋ : ℤ) : ℝ)
    else 0

/-- Definitional unfolding of `otrCvpTarget`. -/
theorem otrCvpTarget_def {N : ℕ} (α ψ : Fin N → ℝ) (ν : ℕ) :
    otrCvpTarget α ψ ν =
      (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun c ↦
        if hc : c.1 < N then ((-⌊Real.sqrt (α ⟨c.1, hc⟩) * ψ ⟨c.1, hc⟩ * (2 : ℝ) ^ ν⌋ : ℤ) : ℝ)
        else 0 := rfl

@[simp, grind =]
theorem otrCvpTarget_castSucc {N : ℕ} (α ψ : Fin N → ℝ) (ν : ℕ) (j : Fin N) :
    otrCvpTarget α ψ ν (Fin.castSucc j) =
      ((-⌊Real.sqrt (α j) * ψ j * (2 : ℝ) ^ ν⌋ : ℤ) : ℝ) := by simp [otrCvpTarget_def]

@[simp, grind =]
theorem otrCvpTarget_last {N : ℕ} (α ψ : Fin N → ℝ) (ν : ℕ) :
    otrCvpTarget α ψ ν (Fin.last N) = 0 := by simp [otrCvpTarget_def]

/-- Coordinate projection $\mathbb{R}^{N + 2} \to \mathbb{R}^{N + 1}$ dropping the penultimate
coordinate (column $N$) and retaining columns $0, \dots, N - 1$ and $N + 1$. -/
@[expose]
noncomputable def otrCvpProj {N : ℕ} (v : EuclideanSpace ℝ (Fin (N + 2))) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun c ↦
    if hc : c.1 < N then v (Fin.castAdd 2 ⟨c.1, hc⟩) else v (Fin.last (N + 1))

/-- Definitional unfolding of `otrCvpProj`. -/
theorem otrCvpProj_def {N : ℕ} (v : EuclideanSpace ℝ (Fin (N + 2))) :
    otrCvpProj v =
      (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun c ↦
        if hc : c.1 < N then v (Fin.castAdd 2 ⟨c.1, hc⟩) else v (Fin.last (N + 1)) := rfl

@[simp, grind =]
theorem otrCvpProj_castSucc {N : ℕ} (v : EuclideanSpace ℝ (Fin (N + 2))) (j : Fin N) :
    otrCvpProj v (Fin.castSucc j) = v (Fin.castAdd 2 j) := by
  rw [otrCvpProj_def]
  change (if hc : (Fin.castSucc j).1 < N then v (Fin.castAdd 2 ⟨(Fin.castSucc j).1, hc⟩)
    else v (Fin.last (N + 1))) = v (Fin.castAdd 2 j)
  simp only [Fin.val_castSucc, j.2, ↓reduceDIte]

@[simp, grind =]
theorem otrCvpProj_last {N : ℕ} (v : EuclideanSpace ℝ (Fin (N + 2))) :
    otrCvpProj v (Fin.last N) = v (Fin.last (N + 1)) := by simp [otrCvpProj_def]

@[simp]
theorem otrCvpProj_neg {N : ℕ} (v : EuclideanSpace ℝ (Fin (N + 2))) :
    otrCvpProj (-v) = -otrCvpProj v := by
  ext c; rcases fin_add_one_cases c with ⟨j, rfl⟩ | rfl <;> simp

/-- Pythagorean norm decomposition splitting the Euclidean squared norm on $\mathbb{R}^{N + 2}$
into the squared norm of `otrCvpProj v` on $\mathbb{R}^{N + 1}$ plus the square of the penultimate
coordinate. -/
theorem norm_sq_eq_norm_sq_otrCvpProj_add_penultimate_sq {N : ℕ}
    (v : EuclideanSpace ℝ (Fin (N + 2))) :
    ‖v‖ ^ 2 = ‖otrCvpProj v‖ ^ 2 + (v (Fin.castSucc (Fin.last N))) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_fin_add_two, Fin.sum_univ_castSucc]
  simp only [Real.norm_eq_abs, sq_abs, otrCvpProj_castSucc, otrCvpProj_last]
  ring

/-- For $N > 0$, the projections under `otrCvpProj` of vectors in `otrRowLattice α γ ψ ν` with
penultimate coordinate $+2^\nu N^4$ are precisely the translates `u + otrCvpTarget α ψ ν` for
`u ∈ otrCvpRowLattice α γ ν`. -/
theorem otrCvpProj_slice_pos_eq {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (hN : 0 < N) :
    {w : EuclideanSpace ℝ (Fin (N + 1)) |
        ∃ v ∈ otrRowLattice α γ ψ ν,
          v (Fin.castSucc (Fin.last N)) = (((2 : ℤ) ^ ν * (N : ℤ) ^ 4 : ℤ) : ℝ) ∧
          otrCvpProj v = w} =
      {w : EuclideanSpace ℝ (Fin (N + 1)) |
        ∃ u ∈ otrCvpRowLattice α γ ν, u + otrCvpTarget α ψ ν = w} := by
  have hM_ne : ((2 : ℤ) ^ ν * (N : ℤ) ^ 4) ≠ 0 := by positivity
  ext w; simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv_mem, hv_pen, rfl⟩
    obtain ⟨p, k, z, hfirst, hpen, hlast⟩ := (mem_otrRowLattice_iff α γ ψ ν v).mp hv_mem
    have hk1 : k = 1 := by
      have hint : k * ((2 : ℤ) ^ ν * (N : ℤ) ^ 4) = 1 * ((2 : ℤ) ^ ν * (N : ℤ) ^ 4) := by
        rw [one_mul]; exact_mod_cast hpen.symm.trans hv_pen
      exact mul_right_cancel₀ hM_ne hint
    subst hk1
    let u : EuclideanSpace ℝ (Fin (N + 1)) :=
      (EuclideanSpace.equiv (Fin (N + 1)) ℝ).symm fun c ↦
        if hc : c.1 < N then
          ((p ⟨c.1, hc⟩ * ⌊2 * Real.pi * Real.sqrt (α ⟨c.1, hc⟩) * (2 : ℝ) ^ ν⌋ +
            z * ⌊Real.sqrt (α ⟨c.1, hc⟩) * γ ⟨c.1, hc⟩ * (2 : ℝ) ^ ((ν : ℤ) - 10)⌋ : ℤ) : ℝ)
        else (z : ℝ)
    refine ⟨u, (mem_otrCvpRowLattice_iff α γ ν u).mpr ⟨p, z, fun j ↦ by simp [u], by simp [u]⟩, ?_⟩
    ext c; rcases fin_add_one_cases c with ⟨j, rfl⟩ | rfl
    · rw [PiLp.add_apply, otrCvpProj_castSucc, hfirst j, otrCvpTarget_castSucc]
      simp [u]; ring
    · rw [PiLp.add_apply, otrCvpProj_last, hlast, otrCvpTarget_last]; simp [u]
  · rintro ⟨u, hu_mem, rfl⟩
    obtain ⟨p, z, hfirst, hlast⟩ := (mem_otrCvpRowLattice_iff α γ ν u).mp hu_mem
    refine ⟨otrCandidateVec α γ ψ ν p z, otrCandidateVec_mem_otrRowLattice α γ ψ ν p z,
      otrCandidateVec_penultimate α γ ψ ν p z, ?_⟩
    ext c; rcases fin_add_one_cases c with ⟨j, rfl⟩ | rfl
    · rw [otrCvpProj_castSucc, otrCandidateVec_castAdd, PiLp.add_apply, hfirst j,
        otrCvpTarget_castSucc]; push_cast; ring
    · rw [otrCvpProj_last, otrCandidateVec_last, PiLp.add_apply, hlast, otrCvpTarget_last, add_zero]

/-- For $N > 0$, the projections under `otrCvpProj` of vectors in `otrRowLattice α γ ψ ν` with
penultimate coordinate $-2^\nu N^4$ are precisely the differences `u - otrCvpTarget α ψ ν` for
`u ∈ otrCvpRowLattice α γ ν`. -/
theorem otrCvpProj_slice_neg_eq {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ) (hN : 0 < N) :
    {w : EuclideanSpace ℝ (Fin (N + 1)) |
        ∃ v ∈ otrRowLattice α γ ψ ν,
          v (Fin.castSucc (Fin.last N)) = -(((2 : ℤ) ^ ν * (N : ℤ) ^ 4 : ℤ) : ℝ) ∧
          otrCvpProj v = w} =
      {w : EuclideanSpace ℝ (Fin (N + 1)) |
        ∃ u ∈ otrCvpRowLattice α γ ν, u - otrCvpTarget α ψ ν = w} := by
  ext w
  have hslice := Set.ext_iff.mp (otrCvpProj_slice_pos_eq α γ ψ ν hN) (-w)
  simp only [mem_ofPred_eq] at hslice ⊢
  refine ⟨fun ⟨v, hv_mem, hv_pen, hw⟩ ↦ ?_, fun ⟨u, hu_mem, hw⟩ ↦ ?_⟩
  · subst hw
    obtain ⟨u, hu_mem, hu_eq⟩ := hslice.mp ⟨-v, (otrRowLattice α γ ψ ν).neg_mem hv_mem,
      by simp [hv_pen], otrCvpProj_neg v⟩
    refine ⟨-u, (otrCvpRowLattice α γ ν).neg_mem hu_mem, ?_⟩
    calc -u - otrCvpTarget α ψ ν = -(u + otrCvpTarget α ψ ν) := by abel
      _ = otrCvpProj v := by rw [hu_eq, neg_neg]
  · subst hw
    obtain ⟨v', hv'_mem, hv'_pen, hv'_proj⟩ := hslice.mpr ⟨-u,
      (otrCvpRowLattice α γ ν).neg_mem hu_mem, by abel⟩
    exact ⟨-v', (otrRowLattice α γ ψ ν).neg_mem hv'_mem, by simp [hv'_pen],
      by rw [otrCvpProj_neg, hv'_proj, neg_neg]⟩

/-- Exact Kannan-embedding aCVP distance correspondence: for $N > 0$, every lattice vector
$v \in L_0$ with penultimate coordinate $\pm 2^\nu N^4$ corresponds to a lattice point
$u \in \mathrm{otrCvpRowLattice}$ such that `±otrCvpProj v = u - otrCvpTarget α ψ ν` and
$\|v\|^2 = \mathrm{dist}(u, \mathrm{otrCvpTarget})^2 + (2^\nu N^4)^2$. -/
theorem exists_mem_otrCvpRowLattice_norm_sq_eq {N : ℕ} (α γ ψ : Fin N → ℝ) (ν : ℕ)
    (hN : 0 < N) {v : EuclideanSpace ℝ (Fin (N + 2))} (hv : v ∈ otrRowLattice α γ ψ ν)
    (hpen : v (Fin.castSucc (Fin.last N)) = (((2 : ℤ) ^ ν * (N : ℤ) ^ 4 : ℤ) : ℝ) ∨
      v (Fin.castSucc (Fin.last N)) = -(((2 : ℤ) ^ ν * (N : ℤ) ^ 4 : ℤ) : ℝ)) :
    ∃ u ∈ otrCvpRowLattice α γ ν,
      (otrCvpProj v = u - otrCvpTarget α ψ ν ∨ -otrCvpProj v = u - otrCvpTarget α ψ ν) ∧
      ‖v‖ ^ 2 = dist u (otrCvpTarget α ψ ν) ^ 2 + ((2 : ℝ) ^ ν * (N : ℝ) ^ 4) ^ 2 := by
  rcases hpen with hpos | hneg
  · have hmem : otrCvpProj v ∈ {w : EuclideanSpace ℝ (Fin (N + 1)) |
        ∃ u ∈ otrCvpRowLattice α γ ν, u + otrCvpTarget α ψ ν = w} := by
      rw [← otrCvpProj_slice_pos_eq α γ ψ ν hN]; exact ⟨v, hv, hpos, rfl⟩
    obtain ⟨u₁, hu₁_mem, hu₁_eq⟩ := hmem
    refine ⟨-u₁, (otrCvpRowLattice α γ ν).neg_mem hu₁_mem, Or.inr (by rw [← hu₁_eq]; abel), ?_⟩
    rw [norm_sq_eq_norm_sq_otrCvpProj_add_penultimate_sq, hpos, dist_eq_norm,
      show ‖otrCvpProj v‖ = ‖-u₁ - otrCvpTarget α ψ ν‖ by
        rw [← hu₁_eq, show -u₁ - otrCvpTarget α ψ ν = -(u₁ + otrCvpTarget α ψ ν) by abel, norm_neg]]
    push_cast; ring
  · have hmem : otrCvpProj v ∈ {w : EuclideanSpace ℝ (Fin (N + 1)) |
        ∃ u ∈ otrCvpRowLattice α γ ν, u - otrCvpTarget α ψ ν = w} := by
      rw [← otrCvpProj_slice_neg_eq α γ ψ ν hN]; exact ⟨v, hv, hneg, rfl⟩
    obtain ⟨u, hu_mem, hu_eq⟩ := hmem
    refine ⟨u, hu_mem, Or.inl hu_eq.symm, ?_⟩
    rw [norm_sq_eq_norm_sq_otrCvpProj_add_penultimate_sq, hneg, ← hu_eq, dist_eq_norm]
    push_cast; ring

/-! ### Non-Degenerate Intended-Domain Witness ($N = 2$, $\nu = 10$) -/

/-- Strictly descending residue weights $\alpha = (1, 1/4)$ in $(0, 1]$ for the $N = 2$, $\nu = 10$
Odlyzko–te Riele lattice witness. -/
@[expose]
noncomputable def otrWitnessAlpha (i : Fin 2) : ℝ := if i.1 = 0 then 1 else 1 / 4

/-- Definitional unfolding of `otrWitnessAlpha`. -/
theorem otrWitnessAlpha_def (i : Fin 2) :
    otrWitnessAlpha i = if i.1 = 0 then 1 else 1 / 4 := rfl

/-- Strictly increasing positive ordinates $\gamma = (1/4, 1/2)$ for the $N = 2$, $\nu = 10$
Odlyzko–te Riele lattice witness. -/
@[expose]
noncomputable def otrWitnessGamma (i : Fin 2) : ℝ := (i.1 + 1 : ℝ) / 4

/-- Definitional unfolding of `otrWitnessGamma`. -/
theorem otrWitnessGamma_def (i : Fin 2) : otrWitnessGamma i = (i.1 + 1 : ℝ) / 4 := rfl

/-- Nonzero phases $\psi = (1/8, 1/4) \in (-\pi, \pi]$ for the $N = 2$, $\nu = 10$ Odlyzko–te Riele
lattice witness. -/
@[expose]
noncomputable def otrWitnessPsi (i : Fin 2) : ℝ := (i.1 + 1 : ℝ) / 8

/-- Definitional unfolding of `otrWitnessPsi`. -/
theorem otrWitnessPsi_def (i : Fin 2) : otrWitnessPsi i = (i.1 + 1 : ℝ) / 8 := rfl

/-- Explicit unimodular permutation matrix $U \in \mathrm{GL}_4(\mathbb{Z})$ reordering the rows
$(3, 1, 0, 2)$ of `otrMatrix otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10` into a
$(3/4)$-Lovász-reduced basis. -/
@[expose]
def otrWitnessPermGL : GL (Fin 4) ℤ where
  val := Matrix.of fun r c ↦
    if r = (if c = 0 then 3 else if c = 1 then 1 else if c = 2 then 0 else 2) then 1 else 0
  inv := Matrix.of fun r c ↦
    if r = (if c = 0 then 2 else if c = 1 then 1 else if c = 2 then 3 else 0) then 1 else 0
  val_inv := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide
  inv_val := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> decide

private lemma inner_colVec_four (M : Matrix (Fin 4) (Fin 4) ℤ) (c₁ c₂ : Fin 4) :
    inner ℝ (M.colVec c₁) (M.colVec c₂) =
      (M 0 c₁ : ℝ) * (M 0 c₂ : ℝ) + (M 1 c₁ : ℝ) * (M 1 c₂ : ℝ) +
        (M 2 c₁ : ℝ) * (M 2 c₂ : ℝ) + (M 3 c₁ : ℝ) * (M 3 c₂ : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp [Matrix.colVec_apply, mul_comm]

private lemma norm_sq_colVec_four (M : Matrix (Fin 4) (Fin 4) ℤ) (c : Fin 4) :
    ‖M.colVec c‖ ^ 2 =
      (M 0 c : ℝ) ^ 2 + (M 1 c : ℝ) ^ 2 + (M 2 c : ℝ) ^ 2 + (M 3 c : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Matrix.colVec_apply, Real.norm_eq_abs, sq_abs]

private lemma otrWitness_quantized_bounds :
    (6144 ≤ ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 0) * (2 : ℝ) ^ 10⌋ ∧
      ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 0) * (2 : ℝ) ^ 10⌋ ≤ 8192) ∧
    (3072 ≤ ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 1) * (2 : ℝ) ^ 10⌋ ∧
      ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 1) * (2 : ℝ) ^ 10⌋ ≤ 4096) ∧
    (∀ i : Fin 2, 0 < ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha i) * (2 : ℝ) ^ 10⌋) ∧
    ⌊Real.sqrt (otrWitnessAlpha 0) * otrWitnessPsi 0 * (2 : ℝ) ^ 10⌋ = 128 ∧
    ⌊Real.sqrt (otrWitnessAlpha 1) * otrWitnessPsi 1 * (2 : ℝ) ^ 10⌋ = 128 ∧
    ⌊Real.sqrt (otrWitnessAlpha 0) * otrWitnessGamma 0 * (2 : ℝ) ^ ((10 : ℤ) - 10)⌋ = 0 ∧
    ⌊Real.sqrt (otrWitnessAlpha 1) * otrWitnessGamma 1 * (2 : ℝ) ^ ((10 : ℤ) - 10)⌋ = 0 := by
  have hsqrt0 : Real.sqrt (otrWitnessAlpha 0) = 1 := by simp [otrWitnessAlpha_def]
  have hsqrt1 : Real.sqrt (otrWitnessAlpha 1) = 1 / 2 := by
    rw [show otrWitnessAlpha 1 = (1 / 2 : ℝ) ^ 2 by simp [otrWitnessAlpha_def]; norm_num,
      Real.sqrt_sq (by norm_num)]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hd0 :
      6144 ≤ ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 0) * (2 : ℝ) ^ 10⌋ ∧
        ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 0) * (2 : ℝ) ^ 10⌋ ≤ 8192 :=
    ⟨Int.le_floor.mpr (by simp only [hsqrt0]; push_cast; linarith),
      Int.floor_le_iff.mpr (by simp only [hsqrt0]; push_cast; linarith)⟩
  have hd1 :
      3072 ≤ ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 1) * (2 : ℝ) ^ 10⌋ ∧
        ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 1) * (2 : ℝ) ^ 10⌋ ≤ 4096 :=
    ⟨Int.le_floor.mpr (by simp only [hsqrt1]; push_cast; linarith),
      Int.floor_le_iff.mpr (by simp only [hsqrt1]; push_cast; linarith)⟩
  refine ⟨hd0, hd1, fun i ↦ ?_, ?_, ?_, ?_, ?_⟩
  · fin_cases i
    · exact lt_of_lt_of_le (by norm_num) hd0.1
    · exact lt_of_lt_of_le (by norm_num) hd1.1
  · rw [hsqrt0, otrWitnessPsi_def]; norm_num
  · rw [hsqrt1, otrWitnessPsi_def]; norm_num
  · rw [hsqrt0, otrWitnessGamma_def]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  · rw [hsqrt1, otrWitnessGamma_def]; exact Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩

private lemma otrWitness_perm_entry (r c : Fin 4) :
    ((otrMatrix otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10)ᵀ *
        (otrWitnessPermGL : Matrix (Fin 4) (Fin 4) ℤ)) r c =
      if c = 0 then (if r = 3 then 1 else 0)
      else if c = 1 then
        (if r = 1 then ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 1) * (2 : ℝ) ^ 10⌋ else 0)
      else if c = 2 then
        (if r = 0 then ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 0) * (2 : ℝ) ^ 10⌋ else 0)
      else if r = 0 ∨ r = 1 then -128
      else if r = 2 then 16384
      else 0 := by
  obtain ⟨_, _, _, hpsi0, hpsi1, hgam0, hgam1⟩ := otrWitness_quantized_bounds
  let P : Fin 4 → Fin 4 := fun col ↦
    if col = 0 then 3 else if col = 1 then 1 else if col = 2 then 0 else 2
  have hU : ∀ k : Fin 4,
      (otrWitnessPermGL : Matrix (Fin 4) (Fin 4) ℤ) k c = if k = P c then 1 else 0 :=
    fun _ ↦ rfl
  have hB'_entry :
      ((otrMatrix otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10)ᵀ *
          (otrWitnessPermGL : Matrix (Fin 4) (Fin 4) ℤ)) r c =
        otrMatrix otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10 (P c) r := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (P c)]
    · rw [hU, ite_eq_left rfl, mul_one]; rfl
    · intro k _ hk; rw [hU]; simp [hk]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hB'_entry]
  fin_cases c <;> fin_cases r <;>
    first
    | exact hgam0
    | exact hgam1
    | simp [P, otrMatrix_def, hpsi0, hpsi1]

private lemma otrWitness_gso_prefix :
    let B' :=
      (otrMatrix otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10)ᵀ *
        (otrWitnessPermGL : Matrix (Fin 4) (Fin 4) ℤ)
    let d₀ : ℝ := (⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 0) * (2 : ℝ) ^ 10⌋ : ℝ)
    let d₁ : ℝ := (⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 1) * (2 : ℝ) ^ 10⌋ : ℝ)
    gsoVec B'.colVec 0 = B'.colVec 0 ∧
    gsoVec B'.colVec 1 = B'.colVec 1 ∧
    gsoVec B'.colVec 2 = B'.colVec 2 ∧
    gsoMu B'.colVec 1 0 = 0 ∧
    gsoMu B'.colVec 2 0 = 0 ∧
    gsoMu B'.colVec 2 1 = 0 ∧
    ‖gsoVec B'.colVec 0‖ ^ 2 = 1 ∧
    ‖gsoVec B'.colVec 1‖ ^ 2 = d₁ ^ 2 ∧
    ‖gsoVec B'.colVec 2‖ ^ 2 = d₀ ^ 2 := by
  intro B' d₀ d₁
  have hgso0 : gsoVec B'.colVec 0 = B'.colVec 0 := gsoVec_zero (d := 4) (by decide)
  have horth10 : inner ℝ (B'.colVec 1) (B'.colVec 0) = 0 := by
    rw [inner_colVec_four]; simp [B', otrWitness_perm_entry]
  have hIio1 : Finset.Iio (1 : Fin 4) = {0} := by ext x; fin_cases x <;> simp
  have hgso1 : gsoVec B'.colVec 1 = B'.colVec 1 := by
    rw [gsoVec_eq_sub_sum, hIio1, Finset.sum_singleton, gsoMu_def, hgso0, horth10, zero_div,
      zero_smul, sub_zero]
  have horth20 : inner ℝ (B'.colVec 2) (B'.colVec 0) = 0 := by
    rw [inner_colVec_four]; simp [B', otrWitness_perm_entry]
  have horth21 : inner ℝ (B'.colVec 2) (B'.colVec 1) = 0 := by
    rw [inner_colVec_four]; simp [B', otrWitness_perm_entry]
  have hIio2 : Finset.Iio (2 : Fin 4) = {0, 1} := by ext x; fin_cases x <;> simp
  have hgso2 : gsoVec B'.colVec 2 = B'.colVec 2 := by
    rw [gsoVec_eq_sub_sum, hIio2, Finset.sum_pair (by decide), gsoMu_def, gsoMu_def, hgso0, hgso1,
      horth20, horth21]; simp
  have hmu10 : gsoMu B'.colVec 1 0 = 0 := by rw [gsoMu_def, hgso0, horth10, zero_div]
  have hmu20 : gsoMu B'.colVec 2 0 = 0 := by rw [gsoMu_def, hgso0, horth20, zero_div]
  have hmu21 : gsoMu B'.colVec 2 1 = 0 := by rw [gsoMu_def, hgso1, horth21, zero_div]
  have hnorm0 : ‖gsoVec B'.colVec 0‖ ^ 2 = 1 := by
    rw [hgso0, norm_sq_colVec_four]; simp [B', otrWitness_perm_entry]
  have hnorm1 : ‖gsoVec B'.colVec 1‖ ^ 2 = d₁ ^ 2 := by
    rw [hgso1, norm_sq_colVec_four]; simp [B', otrWitness_perm_entry, d₁]
  have hnorm2 : ‖gsoVec B'.colVec 2‖ ^ 2 = d₀ ^ 2 := by
    rw [hgso2, norm_sq_colVec_four]; simp [B', otrWitness_perm_entry, d₀]
  exact ⟨hgso0, hgso1, hgso2, hmu10, hmu20, hmu21, hnorm0, hnorm1, hnorm2⟩

private lemma otrWitness_gso_col3 :
    let B' :=
      (otrMatrix otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10)ᵀ *
        (otrWitnessPermGL : Matrix (Fin 4) (Fin 4) ℤ)
    let d₀ : ℝ := (⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 0) * (2 : ℝ) ^ 10⌋ : ℝ)
    let d₁ : ℝ := (⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 1) * (2 : ℝ) ^ 10⌋ : ℝ)
    gsoMu B'.colVec 3 0 = 0 ∧
    gsoMu B'.colVec 3 1 = -128 / d₁ ∧
    gsoMu B'.colVec 3 2 = -128 / d₀ ∧
    ‖gsoVec B'.colVec 3‖ ^ 2 = 16384 ^ 2 := by
  intro B' d₀ d₁
  obtain ⟨hd0, hd1, _, _, _, _, _⟩ := otrWitness_quantized_bounds
  have hd0_pos : (0 : ℝ) < d₀ := by
    have h6144 : (6144 : ℝ) ≤ d₀ := by dsimp only [d₀]; exact_mod_cast hd0.1
    linarith
  have hd1_pos : (0 : ℝ) < d₁ := by
    have h3072 : (3072 : ℝ) ≤ d₁ := by dsimp only [d₁]; exact_mod_cast hd1.1
    linarith
  obtain ⟨hgso0', hgso1', hgso2', _, _, _, _, hnorm1', hnorm2'⟩ := otrWitness_gso_prefix
  have hgso0 : gsoVec B'.colVec 0 = B'.colVec 0 := hgso0'
  have hgso1 : gsoVec B'.colVec 1 = B'.colVec 1 := hgso1'
  have hgso2 : gsoVec B'.colVec 2 = B'.colVec 2 := hgso2'
  have hnorm1 : ‖gsoVec B'.colVec 1‖ ^ 2 = d₁ ^ 2 := hnorm1'
  have hnorm2 : ‖gsoVec B'.colVec 2‖ ^ 2 = d₀ ^ 2 := hnorm2'
  have hmu30 : gsoMu B'.colVec 3 0 = 0 := by
    rw [gsoMu_def, hgso0, inner_colVec_four]; simp [B', otrWitness_perm_entry]
  have hmu31 : gsoMu B'.colVec 3 1 = -128 / d₁ := by
    rw [gsoMu_def, hnorm1, hgso1, inner_colVec_four]
    simp only [B', otrWitness_perm_entry, Fin.reduceEq, ↓reduceIte, true_or, false_or, or_self]
    change (((-128 : ℤ) : ℝ) * ((0 : ℤ) : ℝ) + ((-128 : ℤ) : ℝ) * d₁ +
        ((16384 : ℤ) : ℝ) * ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * ((0 : ℤ) : ℝ)) / d₁ ^ 2 =
      -128 / d₁
    push_cast; field_simp [hd1_pos.ne']; ring
  have hmu32 : gsoMu B'.colVec 3 2 = -128 / d₀ := by
    rw [gsoMu_def, hnorm2, hgso2, inner_colVec_four]
    simp only [B', otrWitness_perm_entry, Fin.reduceEq, ↓reduceIte, true_or, false_or, or_self]
    change (((-128 : ℤ) : ℝ) * d₀ + ((-128 : ℤ) : ℝ) * ((0 : ℤ) : ℝ) +
        ((16384 : ℤ) : ℝ) * ((0 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * ((0 : ℤ) : ℝ)) / d₀ ^ 2 =
      -128 / d₀
    push_cast; field_simp [hd0_pos.ne']; ring
  have hIio3 : Finset.Iio (3 : Fin 4) = {0, 1, 2} := by ext x; fin_cases x <;> simp
  have h0_not_mem : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) := by simp
  have hgso3_expand : ∀ r : Fin 4, gsoVec B'.colVec 3 r =
      (B' r 3 : ℝ) - ((-128 / d₁) * (B' r 1 : ℝ) + (-128 / d₀) * (B' r 2 : ℝ)) := fun r ↦ by
    rw [gsoVec_eq_sub_sum, hIio3, Finset.sum_insert h0_not_mem,
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), hmu30, zero_smul, zero_add, hmu31, hmu32,
      hgso1, hgso2]
    simp [B', Matrix.colVec_apply]
  have hgso3_0 : gsoVec B'.colVec 3 0 = 0 := by
    rw [hgso3_expand 0]
    simp only [B', otrWitness_perm_entry, Fin.reduceEq, ↓reduceIte, true_or]
    change ((-128 : ℤ) : ℝ) - ((-128 / d₁) * ((0 : ℤ) : ℝ) + (-128 / d₀) * d₀) = 0
    push_cast; field_simp [hd0_pos.ne']; ring
  have hgso3_1 : gsoVec B'.colVec 3 1 = 0 := by
    rw [hgso3_expand 1]
    simp only [B', otrWitness_perm_entry, Fin.reduceEq, ↓reduceIte, or_true]
    change ((-128 : ℤ) : ℝ) - ((-128 / d₁) * d₁ + (-128 / d₀) * ((0 : ℤ) : ℝ)) = 0
    push_cast; field_simp [hd1_pos.ne']; ring
  have hgso3_2 : gsoVec B'.colVec 3 2 = 16384 := by
    rw [hgso3_expand 2]; simp [B', otrWitness_perm_entry]
  have hgso3_3 : gsoVec B'.colVec 3 3 = 0 := by
    rw [hgso3_expand 3]; simp [B', otrWitness_perm_entry]
  have hnorm3 : ‖gsoVec B'.colVec 3‖ ^ 2 = 16384 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs, sq_abs,
      hgso3_0, hgso3_1, hgso3_2, hgso3_3]
    norm_num
  exact ⟨hmu30, hmu31, hmu32, hnorm3⟩

private lemma otrWitness_isLovaszReduced :
    let B' :=
      (otrMatrix otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10)ᵀ *
        (otrWitnessPermGL : Matrix (Fin 4) (Fin 4) ℤ)
    IsLovaszReduced (3 / 4) B'.colVec := by
  intro B'
  set d₀ : ℝ := (⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 0) * (2 : ℝ) ^ 10⌋ : ℝ)
  set d₁ : ℝ := (⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha 1) * (2 : ℝ) ^ 10⌋ : ℝ)
  obtain ⟨hd0, hd1, _, _, _, _, _⟩ := otrWitness_quantized_bounds
  have hd0_real : (6144 : ℝ) ≤ d₀ ∧ d₀ ≤ 8192 :=
    ⟨by dsimp only [d₀]; exact_mod_cast hd0.1, by dsimp only [d₀]; exact_mod_cast hd0.2⟩
  have hd1_real : (3072 : ℝ) ≤ d₁ ∧ d₁ ≤ 4096 :=
    ⟨by dsimp only [d₁]; exact_mod_cast hd1.1, by dsimp only [d₁]; exact_mod_cast hd1.2⟩
  obtain ⟨_, _, _, hmu10', hmu20', hmu21', hnorm0', hnorm1', hnorm2'⟩ := otrWitness_gso_prefix
  obtain ⟨hmu30', hmu31', hmu32', hnorm3'⟩ := otrWitness_gso_col3
  have hmu10 : gsoMu B'.colVec 1 0 = 0 := hmu10'
  have hmu20 : gsoMu B'.colVec 2 0 = 0 := hmu20'
  have hmu21 : gsoMu B'.colVec 2 1 = 0 := hmu21'
  have hnorm0 : ‖gsoVec B'.colVec 0‖ ^ 2 = 1 := hnorm0'
  have hnorm1 : ‖gsoVec B'.colVec 1‖ ^ 2 = d₁ ^ 2 := hnorm1'
  have hnorm2 : ‖gsoVec B'.colVec 2‖ ^ 2 = d₀ ^ 2 := hnorm2'
  have hmu30 : gsoMu B'.colVec 3 0 = 0 := hmu30'
  have hmu31 : gsoMu B'.colVec 3 1 = -128 / d₁ := hmu31'
  have hmu32 : gsoMu B'.colVec 3 2 = -128 / d₀ := hmu32'
  have hnorm3 : ‖gsoVec B'.colVec 3‖ ^ 2 = 16384 ^ 2 := hnorm3'
  rw [isLovaszReduced_iff, isSizeReduced_iff]
  refine ⟨fun i j hji ↦ ?_, fun i hi ↦ ?_⟩
  · have hcases : (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨
        (i = 3 ∧ j = 0) ∨ (i = 3 ∧ j = 1) ∨ (i = 3 ∧ j = 2) := by
      revert hji; fin_cases i <;> fin_cases j <;> decide
    rcases hcases with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hmu10]; norm_num
    · rw [hmu20]; norm_num
    · rw [hmu21]; norm_num
    · rw [hmu30]; norm_num
    · rw [hmu31, abs_div, abs_of_pos (by linarith : (0 : ℝ) < d₁)]
      norm_num; rw [div_le_iff₀ (by linarith)]; linarith
    · rw [hmu32, abs_div, abs_of_pos (by linarith : (0 : ℝ) < d₀)]
      norm_num; rw [div_le_iff₀ (by linarith)]; linarith
  · fin_cases i
    · change (3 / 4 - gsoMu B'.colVec 1 0 ^ 2) * ‖gsoVec B'.colVec 0‖ ^ 2 ≤
          ‖gsoVec B'.colVec 1‖ ^ 2
      rw [hmu10, hnorm0, hnorm1]
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3072) hd1_real.1 2]
    · change (3 / 4 - gsoMu B'.colVec 2 1 ^ 2) * ‖gsoVec B'.colVec 1‖ ^ 2 ≤
          ‖gsoVec B'.colVec 2‖ ^ 2
      rw [hmu21, hnorm1, hnorm2]
      linarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ d₁) hd1_real.2 2,
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6144) hd0_real.1 2]
    · change (3 / 4 - gsoMu B'.colVec 3 2 ^ 2) * ‖gsoVec B'.colVec 2‖ ^ 2 ≤
          ‖gsoVec B'.colVec 3‖ ^ 2
      rw [hnorm2, hnorm3]
      have hle1 : (3 / 4 - gsoMu B'.colVec 3 2 ^ 2) * d₀ ^ 2 ≤ d₀ ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) (by linarith [sq_nonneg (gsoMu B'.colVec 3 2)])
      linarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ d₀) hd0_real.2 2]
    · exact absurd hi (by decide)

/-- Joint non-vacuity witness at $N = 2$, $\nu = 10$: `otrWitnessAlpha`, `otrWitnessGamma`, and
`otrWitnessPsi` satisfy $0 < \alpha_1 < \alpha_0 \le 1$, positive quantized moduli, linear
independence of `otrRowBasis`, and under `otrWitnessPermGL` form an explicit $(3/4)$-Lovász-reduced
basis whose penultimate-bearing vector has Euclidean norm $< 2 \cdot 2^{10} \cdot 2^4$ and equals
`otrCandidateVec`. -/
theorem otr_witness_joint_nonvacuity :
    let B := (otrMatrix otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10)ᵀ
    let B' := B * (otrWitnessPermGL : Matrix (Fin 4) (Fin 4) ℤ)
    (0 < otrWitnessAlpha 1 ∧ otrWitnessAlpha 1 < otrWitnessAlpha 0 ∧ otrWitnessAlpha 0 ≤ 1) ∧
    (∀ i : Fin 2, 0 < ⌊2 * Real.pi * Real.sqrt (otrWitnessAlpha i) * (2 : ℝ) ^ 10⌋) ∧
    LinearIndependent ℝ (otrRowBasis otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10) ∧
    IsLovaszReduced (3 / 4) B'.colVec ∧
    B' (Fin.castSucc (Fin.last 2)) 3 ≠ 0 ∧
    ‖B'.colVec 3‖ < 2 * ((2 : ℝ) ^ 10 * (2 : ℝ) ^ 4) ∧
    ∃ (p : Fin 2 → ℤ) (z : ℤ),
      B'.colVec 3 = otrCandidateVec otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10 p z := by
  intro B B'
  obtain ⟨_, _, hmod_pos, _, _, _, _⟩ := otrWitness_quantized_bounds
  have hLI := linearIndependent_otrRowBasis otrWitnessGamma otrWitnessPsi (by decide) hmod_pos
  have hpen_ne : B' (Fin.castSucc (Fin.last 2)) 3 ≠ 0 := by
    change B' 2 3 ≠ 0; simp [B', B, otrWitness_perm_entry]
  have hcol3_norm : ‖B'.colVec 3‖ < 2 * ((2 : ℝ) ^ 10 * (2 : ℝ) ^ 4) := by
    have hsq : ‖B'.colVec 3‖ ^ 2 < (2 * ((2 : ℝ) ^ 10 * (2 : ℝ) ^ 4)) ^ 2 := by
      rw [norm_sq_colVec_four]; simp [B', B, otrWitness_perm_entry]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hk_one :
      (otrWitnessPermGL : Matrix (Fin 4) (Fin 4) ℤ) (Fin.castSucc (Fin.last 2)) 3 = 1 := rfl
  obtain ⟨_, p, z, hpos, _, _⟩ :=
    otr_basis_eq_otrCandidateVec_or_neg_of_norm_lt otrWitnessAlpha otrWitnessGamma otrWitnessPsi 10
      (by decide) otrWitnessPermGL 3 hpen_ne hcol3_norm
  refine ⟨?_, hmod_pos, hLI, otrWitness_isLovaszReduced, hpen_ne, hcol3_norm, p, z, hpos hk_one⟩
  simp only [otrWitnessAlpha_def]; norm_num


/-! ## 4. Pintz's Theorem and Saouter–te Riele's Refined Effective Criterion -/


/-- **Pintz's Effective Mertens Criterion**: if $y \in [e^7, e^{50000}]$ satisfies
$1 + e^{-40} < |h_P(y)|$, then the smallest counterexample $\mathfrak{x}$ to Mertens's conjecture
satisfies $\mathfrak{x} < \exp(y + \sqrt{y})$. -/
theorem pintz_theorem_exists {y : ℝ}
    (hy : y ∈ Icc (Real.exp 7) (Real.exp 50000))
    (hP : 1 + Real.exp (-40) < |pintzSum y|) :
    smallestMertensCounterexample < Real.exp (y + Real.sqrt y) :=
  smallestMertensCounterexample_lt_exp_add_sqrt_of_pintzSum hy hP

/-- Existential upper-bound transfer form of Pintz's criterion: if there exists
$y \in [e^7, e^{50000}]$ with $1 + e^{-40} < |h_P(y)|$ and $\exp(y + \sqrt{y}) \le B$, then
$\mathfrak{x} < B$. -/
theorem smallestMertensCounterexample_lt_of_exists_pintzSum {B : ℝ}
    (hex : ∃ y ∈ Icc (Real.exp 7) (Real.exp 50000),
      1 + Real.exp (-40) < |pintzSum y| ∧ Real.exp (y + Real.sqrt y) ≤ B) :
    smallestMertensCounterexample < B := by
  obtain ⟨y, hy, hP, hB⟩ := hex
  exact (pintz_theorem_exists hy hP).trans_le hB

/-- At every upper-half-plane nontrivial zero $\rho$ of $\zeta(s)$ with $\alpha > 0$, the
Saouter–te Riele Gaussian damping weight $\alpha \exp(-3 \cdot 10^{-9} \gamma^2)$ strictly exceeds
Pintz's Gaussian damping weight $\alpha \exp(-1.5 \cdot 10^{-6} \gamma^2)$. -/
theorem zetaZeroDampedAlpha_pintz_lt_saouterTeRiele {ρ : ℂ}
    (hρ : ρ ∈ riemannZetaUpperZeros) (hα : 0 < zetaZeroAlpha ρ) :
    zetaZeroDampedAlpha (3 / (2 * 10 ^ 6)) ρ < zetaZeroDampedAlpha (3 / 10 ^ 9) ρ := by
  obtain ⟨_, _, him, _⟩ := mem_riemannZetaUpperZeros.mp hρ
  rw [zetaZeroDampedAlpha_def, zetaZeroDampedAlpha_def]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hα
  have hsq : 0 < ρ.im ^ 2 := sq_pos_of_pos him
  nlinarith

/-- **Saouter–te Riele's Refined Effective Mertens Criterion**: if $y \in [e^7, e^{100}]$
satisfies $1 + 6 \times 10^{-8} < |h_{\mathrm{StR}}(y)| \le \frac{11}{10}$, then the smallest
counterexample $\mathfrak{x}$ to Mertens's conjecture satisfies
$\mathfrak{x} < \exp(y + \sqrt{y})$. -/
theorem saouterTeRiele_theorem_of_mem_Icc {y : ℝ}
    (hy : y ∈ Icc (Real.exp 7) (Real.exp 100))
    (hS : 1 + (6 / 10 ^ 8 : ℝ) < |saouterTeRieleSum y|)
    (hS_le : |saouterTeRieleSum y| ≤ (11 / 10 : ℝ)) :
    smallestMertensCounterexample < Real.exp (y + Real.sqrt y) :=
  smallestMertensCounterexample_lt_exp_add_sqrt_of_saouterTeRieleSum hy hS hS_le

end Papers.arxiv_2502_21021
