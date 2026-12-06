module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donovan Snyder, "A Markov Chain Arising
   from the Hopf Square Map on a Non-cocommutative Quantum Group", arXiv:2510.05298,
   https://arxiv.org/abs/2510.05298. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05298.GrowthChainBasics
public import Papers.arxiv_2510_05298.HopfSquareDiaconis
public import Papers.arxiv_2510_05298.HopfSquareQuantumChain
public import Papers.arxiv_2510_05298.MartingaleAsymptotics
public import Papers.arxiv_2510_05298.PhaseTransition
public import Papers.arxiv_2510_05298.QuantumSl2Algebra

/-!
# A Markov Chain Arising from the Hopf Square Map on a Non-cocommutative Quantum Group

Complete Lean 4 formalization of Donovan Snyder, *A Markov Chain Arising from the Hopf Square Map
on a Non-cocommutative Quantum Group* (`arXiv:2510.05298v1`, submitted 2025-10-06), proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

- `Papers.arxiv_2510_05298.HopfSquareDiaconis`: Section 2 Hopf square operator
  `\Psi^2 = \mu \circ \Delta`, Markov basis representations, counterexample to Theorem 3 on
  degree-2 graded `ℝ[X]`, and repaired eigenbasis, polynomial, and riffle-shuffle theorems.
- `Papers.arxiv_2510_05298.QuantumSl2Algebra`: Section 3.1 real quantum group
  `U_q(\mathfrak{sl}_2)`, PBW basis `{E^i F^j K^l}`, positive Borel graded subbialgebra
  `PosBorel q`, antipode erratum, genuine Borel Hopf subalgebra, and coproduct identity
  Eq. (3).
- `Papers.arxiv_2510_05298.GrowthChainBasics`: Section 1 transition probabilities
  Eq. (1), Section 3.2 exact distributions (Theorem 4), hitting times
  (Theorem 5), `q = 1` binomial formulas, generalized pure-growth chain `X_n^\alpha`,
  and fundamental matrix `(I_N - Q_N)^{-1} = W_N`.
- `Papers.arxiv_2510_05298.HopfSquareQuantumChain`: Section 3.2 Hopf square expansion
  `\Psi^2(E^i K^l)`, `i = 0` deterministic doubling, `i = 1` decomposition `D` and `\Phi_1`
  inducing the Hopf-square Markov chain, `q = 0` and `q \to \infty` boundary regimes, and
  Section 4 two-step martingale difference equation and `i = 2` grading formula.
- `Papers.arxiv_2510_05298.PhaseTransition`: Section 3.2 shift recursion, asymptotic
  shift-invariance, phase transition for `X_n^\alpha` (Theorem 6), and phase transition
  at `q = 1` for the Hopf-square chain (Theorem 1 / Corollary 7).
- `Papers.arxiv_2510_05298.MartingaleAsymptotics`: Section 3.2 martingale theorems
  (Theorem 8, Corollary 9 / Eq. (10)), supercritical `O(\ln n)` upper bound (Theorem 10),
  subcritical Azuma concentration and Doob martingale convergence (Theorem 11), and
  generalized chain asymptotics (Theorem 12).
-/

public section
namespace Papers.arxiv_2510_05298.HopfSquare

open Filter MeasureTheory ProbabilityTheory

/-- **End-to-end Introduction Theorem (Theorem 1)**: for every `0 < q`, the
normalized reduced Hopf square operator `PosBorel.normalizedReducedHopfOp q` on the `i = 1`
grading of `U_q(\mathfrak{sl}_2)` is a Markov basis map whose transition kernel equals
`hopfKernel q`, and any realization `X` of the resulting Markov chain (`hopfChainLaw q hq.le`)
undergoes a phase transition at `q = 1` with asymptotic normalized expectation `1` for `0 < q < 1`,
`1 / 2` for `q = 1`, and `0` for `q > 1`. -/
theorem hopfSquare_quantumGroup_intro_theorem {q : ℝ} (hq : 0 < q) :
    have : Fact (q ≠ 0) := ⟨hq.ne'⟩
    Bialgebra.IsMarkovBasisMap (PosBorel.normalizedReducedHopfOp q) (PosBorel.gradeBasis q 1) ∧
    (ProbabilityTheory.Kernel.transitionKernelOfMatrix fun i j ↦
      ((PosBorel.gradeBasis q 1).repr
        (PosBorel.normalizedReducedHopfOp q (PosBorel.gradeBasis q 1 i))) j) =
      hopfKernel q ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {X : ℕ → Ω → ℕ}, HasLaw (fun ω n ↦ X n ω) (hopfChainLaw q hq.le) μ →
      (q < 1 → Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / (n : ℝ)) atTop (nhds 1)) ∧
      (q = 1 → Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / (n : ℝ)) atTop (nhds (1 / 2))) ∧
      (1 < q → Tendsto (fun n : ℕ ↦ (∫ ω, (X n ω : ℝ) ∂μ) / (n : ℝ)) atTop (nhds 0)) := by
  have : Fact (q ≠ 0) := ⟨hq.ne'⟩
  exact ⟨PosBorel.isMarkovBasisMap_normalizedReducedHopfOp q hq.le,
    PosBorel.transitionKernel_normalizedReducedHopfOp_eq_hopfKernel q hq.le,
    fun hX ↦ hopfChain_phase_transition hq.le hX⟩

end Papers.arxiv_2510_05298.HopfSquare
