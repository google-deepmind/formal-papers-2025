module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Dynamics of rotationally invariant polynomial root sets under iterated differentiations",
   arXiv:2506.06263, https://arxiv.org/abs/2506.06263. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06263.AsymptoticRoots
public import Papers.arxiv_2506_06263.Defs
public import Papers.arxiv_2506_06263.ErrataCounterexamples
public import Papers.arxiv_2506_06263.LevyLipschitz
public import Papers.arxiv_2506_06263.RadialConstruction
public import Papers.arxiv_2506_06263.RadialRootBounds
public import Papers.arxiv_2506_06263.RadialWeakConvergence
public import Papers.arxiv_2506_06263.RealRootMonotonicity
public import Papers.arxiv_2506_06263.RegularityAndPDE
public import Papers.arxiv_2506_06263.WeakConvergence


/-!
# Dynamics of Rotationally Invariant Polynomial Root Sets Under Iterated Differentiations

Complete Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) of André Galligo, Joseph Najnudel, and Truong Vu, *Dynamics of rotationally
invariant polynomial root sets under iterated differentiations* (`arXiv:2506.06263v2`).

## Formalized Modules

- `Papers.arxiv_2506_06263.Defs`: ordered root simplices $\Delta_n$, weighted derivative
  polynomials, sorted real/complex root empirical measures, rotationally invariant polynomials
  $P_{n,m}(z) = \prod_{j=1}^n (z^m - r_j^m)$, polar product measures $\nu \otimes \mathrm{unif}$,
  finite-measure quantiles $q_\nu$, and limiting laws $\nu_t$ and
  $\mu_t = \nu_t \otimes \mathrm{unif}$.
- `Papers.arxiv_2506_06263.RealRootMonotonicity`: Theorem 2.1 Part 1 — real-root splitting,
  interlacing, partial-fraction characterization, Vieta root-sum identity, and strict monotonicity
  on $\Delta_n$.
- `Papers.arxiv_2506_06263.LevyLipschitz`: Theorem 2.1 Part 2 ($n / (n - 1)$ Lévy Lipschitz
  contraction for equal positive weights) and the Section 2 Proposition (universality of the
  limiting root distribution for real-rooted polynomials).
- `Papers.arxiv_2506_06263.RadialConstruction`: Lemma 3.1 (differentiation of $z^q Q(z^m)$ and
  interlacing of roots of $S$ and $Q'$), Lemma 4.2 (monotonicity of radial step root maps), and
  the iterated polynomial family $(Q_k)_{1 \le k \le m}$.
- `Papers.arxiv_2506_06263.RadialRootBounds`: Lemma 4.3 (upper bounds), Lemma 4.4 (lower
  bounds), and Lemma 4.5 ($m$-th derivative factorization and two-sided radius bounds for
  $P_{n,m}^{(m)}$).
- `Papers.arxiv_2506_06263.AsymptoticRoots`: Lemma 4.6 (root decomposition and bilateral
  asymptotic radius bounds for $P_{n, m_n}^{(\lfloor n m_n t \rfloor)}$ when
  $m_n / (n \log n) \to \infty$).
- `Papers.arxiv_2506_06263.RadialWeakConvergence`: empirical quantile representation, radial
  weak convergence to $\nu_t$, and finite-cloud Lévy–Prokhorov perturbation bounds.
- `Papers.arxiv_2506_06263.WeakConvergence`: Theorem 4.1 Part 1 (weak convergence in
  `ProbabilityMeasure ℂ` of the empirical root measure of $P_{n, m_n}^{(\lfloor n m_n t \rfloor)}$
  to $\mu_t = \nu_t \otimes \mathrm{unif}$).
- `Papers.arxiv_2506_06263.RegularityAndPDE`: Theorem 4.1 Parts 2–5 (quantile identity
  $q_{(1-t)\nu_t}(x) = x q_{\nu_0}(x + t) / (x + t)$, bijection inverse ratio, $C^1$ regularity
  and transport PDE for $\Psi_t$, and $C^1$ regularity and radial-density PDE for $\psi$).
- `Papers.arxiv_2506_06263.ErrataCounterexamples`: compiling counterexamples on canonical
  carriers disproving two literal domain-swap typos in Theorem 4.1 (documented in
  `Papers/arxiv_2506_06263/README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology

namespace Papers.arxiv_2506_06263

/-- **Main Theorem (Theorem 4.1, `\label{main}`, unified Parts 1–5)**: combines weak convergence
of the empirical root measure of $P_{n, m_n}^{(\lfloor n m_n t \rfloor)}$ to
$\mu_t = \nu_t \otimes \mathrm{unif}$, the quantile identity `\eqref{eqquantiles}`, the
bijection inverse ratio `\eqref{Psi}` (on the repaired domain $[0, A] \to [0, 1]$), $C^1$
regularity and the transport PDE `\eqref{equationPsixt}` for $\Psi_t$, and $C^1$ regularity and
the radial-density PDE `\eqref{PDErotationalmaintheorem}` for $\psi$ (with $C^1$ density
assumed on $(0, A)$). -/
theorem main_theorem
    {ν₀ : ProbabilityMeasure ℝ} (hsupp0 : (ν₀ : Measure ℝ) (Set.Iio 0) = 0)
    {A : ℝ} (hA0 : 0 < A) (hsuppA : (ν₀ : Measure ℝ) (Set.Ioi A) = 0)
    {r : ∀ n, PosOrderedTuple n}
    (hr : Tendsto (fun n : ℕ ↦ TauCeti.Probability.empiricalMeasureOfFintype (r (n + 1)).1)
      atTop (𝓝 ν₀))
    {m : ℕ → ℕ} (hm_pos : ∀ n, 1 ≤ m n)
    (hm_growth : Tendsto (fun n : ℕ ↦ (m n : ℝ) / ((n : ℝ) * Real.log (n : ℝ))) atTop atTop) :
    (∀ {t : ℝ}, 0 < t → ∀ (ht1 : t < 1),
      Tendsto (fun n : ℕ ↦ derivativeRootEmpiricalMeasure n (r n) (m n) t)
        atTop (𝓝 (limitingPolarLaw ν₀ ht1))) ∧
    (∀ {t : ℝ}, 0 ≤ t → ∀ (ht1 : t < 1),
      ∀ x ∈ Set.Icc (0 : ℝ) (1 - t),
        finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ)) x =
          x * (ν₀ : Measure ℝ).quantile (x + t) / (x + t)) ∧
    ((ν₀ : Measure ℝ) {0} = 0 →
      ContinuousOn (fun x : ℝ ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A) →
      StrictMonoOn (fun x : ℝ ↦ (ν₀ : Measure ℝ).real (Set.Iic x)) (Set.Icc 0 A) →
      ∀ {t : ℝ}, 0 ≤ t → ∀ (ht1 : t < 1),
        Set.BijOn (scaledRadialCdf ν₀ ht1) (Set.Icc 0 (A * (1 - t))) (Set.Icc 0 (1 - t)) ∧
        ∀ x ∈ Set.Icc (0 : ℝ) (1 - t),
          scaledRadialCdf ν₀ ht1
            (finiteQuantile (ENNReal.ofReal (1 - t) • (limitingRadialLaw ν₀ ht1 : Measure ℝ)) x) =
              x) ∧
    (∀ (ψ₀ : ℝ → ℝ),
      ContinuousOn ψ₀ (Set.Ioo 0 A) →
      (∀ x ∈ Set.Ioo 0 A, 0 < ψ₀ x) →
      (∫ x in Set.Ioc 0 A, ψ₀ x = 1) →
      ((ν₀ : Measure ℝ) =
        (volume.restrict (Set.Ioc 0 A)).withDensity (fun x ↦ ENNReal.ofReal (ψ₀ x))) →
      (ContDiffOn ℝ 1
          (fun p : ℝ × ℝ ↦ if h : p.1 < 1 then scaledRadialCdf ν₀ h p.2 else 0)
          (pdeDomain A) ∧
        ∀ p ∈ pdeDomain A, ∀ (ht1 : p.1 < 1),
          derivWithin (fun s ↦ if hs : s < 1 then scaledRadialCdf ν₀ hs p.2 else 0)
            (Set.Ici 0) p.1 =
              p.2 * scaledRadialDensity ν₀ ht1 p.2 / scaledRadialCdf ν₀ ht1 p.2 - 1) ∧
      (ContDiffOn ℝ 1 ψ₀ (Set.Ioo 0 A) →
        ContDiffOn ℝ 1
          (fun p : ℝ × ℝ ↦ if h : p.1 < 1 then scaledRadialDensity ν₀ h p.2 else 0)
          (pdeDomain A) ∧
        ∀ p ∈ pdeDomain A, ∀ (ht1 : p.1 < 1),
          derivWithin (fun s ↦ if hs : s < 1 then scaledRadialDensity ν₀ hs p.2 else 0)
            (Set.Ici 0) p.1 =
              deriv (fun y ↦ scaledRadialDensity ν₀ ht1 y /
                ((1 / y) * ∫ u in Set.Ioc 0 y, scaledRadialDensity ν₀ ht1 u)) p.2)) := by
  refine ⟨fun ht0 ht1 ↦
      tendsto_radialPoly_derivative_empiricalMeasure hsupp0 hA0 hsuppA hr hm_pos hm_growth ht0 ht1,
    fun ht0 ht1 _ hx ↦ limitingRadialLaw_scaled_quantile_eq ν₀ hsupp0 ht0 ht1 hx,
    fun hzero0 hcont hmono {t} ht0 ht1 ↦ ?_,
    fun ψ₀ hψ₀_cont hψ₀_pos hψ₀_int hν₀ ↦ ?_⟩
  · obtain ⟨hbij, _, _, hinv, _⟩ :=
      limitingRadialLaw_bijection_and_inverse_ratio ν₀ hA0 hsupp0 hzero0 hsuppA hcont hmono
        (t := t) ht0 ht1
    exact ⟨hbij, hinv.2⟩
  · obtain ⟨_, hpde_cdf⟩ :=
      limitingRadialLaw_cdf_contDiff_and_pde ν₀ hA0 ψ₀ hψ₀_cont hψ₀_pos hψ₀_int hν₀
    exact ⟨hpde_cdf, fun hψ₀_cd ↦
      limitingRadialLaw_density_contDiff_and_pde ν₀ hA0 ψ₀ hψ₀_cd hψ₀_pos hψ₀_int hν₀⟩

end Papers.arxiv_2506_06263
