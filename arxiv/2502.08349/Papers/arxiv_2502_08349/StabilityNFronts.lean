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

public import Papers.arxiv_2502_08349.HeteroclinicLoop

/-!
# Existence, Return-Time Asymptotics, and Spectral Stability of $N$-Fronts and $N$-Backs

This module formalizes the two headline theorems (Sections 3.9 and 3.11) of Christian Kuehn and
Pascal Sedlmeier, *"Stability of $N$-front and $N$-back solutions in the Barkley model"*,
`arXiv:2502.08349`, together with a concrete joint non-vacuity witness at $r = 7/10$,
$\zeta = 1/10$, $N = 2$:

1. **Existence, local uniqueness, and return-time asymptotics (Section 3.9, Theorem 3.13)**:
   `barkley_nFront_existence_and_return_asymptotics`,
   `barkley_nBack_existence_and_return_asymptotics`, and
   `barkley_nFront_return_ratio_tendsto` apply Sandstede's Lin's-method existence pillar to the
   persisted Barkley twisted heteroclinic loop on $r \in (2/3, 253/350)$, yielding for every
   $N \ge 1$ locally unique $C^1$ parameter branches in $(D, \mu)$ of $N$-front and $N$-back
   traveling-wave solutions together with their exact logarithmic inter-crossing flight-time
   asymptotics and strictly decreasing odd-to-even layer-time ratios $\sigma_{2k+1}$.
2. **Spectral stability in $U_{\delta_*}(0)$ (Section 3.11, Theorem 3.15)**:
   `barkley_nFront_spectral_stability` and `barkley_nBack_spectral_stability` combine
   `barkley_melnikov_evans_negative` (Hypothesis $H_7$, $M_f(\varepsilon) < 0$ and
   $M_b(\varepsilon) < 0$) with Sandstede's Evans-function spectral stability theorem to obtain an
   $N$-independent spectral radius $\delta_* > 0$ such that for every $N \ge 1$ the generalized
   eigenvalue problem `\eqref{eq251}` has $2N + 1$ bounded $C^1$ eigenpairs in $U_{\delta_*}(0)$:
   a simple translational zero mode $\lambda_{2N} = 0$ and $2N$ interaction eigenvalues in the open
   left half-plane $\mathrm{Re}\,\lambda < 0$ with exact algebraic leading asymptotics.
3. **Joint non-vacuity witness**: `barkley_seven_tenths_admissible` and
   `barkley_nonvacuity_witness_seven_tenths` verify that the concrete physical parameter values
   $r = 7/10 \in (2/3, 253/350)$ and $\zeta = 1/10 > 0$ satisfy all standing assumptions of
   Sections 3.1–3.11 simultaneously and instantiate $N = 2$ $N$-front and $N$-back existence,
   return-time ratio monotonicity, and left-half-plane spectral stability.

## Main declarations

* `Papers.arxiv_2502_08349.not_isHeteroclinicConnectionOn_barkley_eps_zero`
* `Papers.arxiv_2502_08349.barkley_nFront_existence_and_return_asymptotics`
* `Papers.arxiv_2502_08349.barkley_nBack_existence_and_return_asymptotics`
* `Papers.arxiv_2502_08349.barkley_nFront_return_ratio_tendsto`
* `Papers.arxiv_2502_08349.barkley_nFront_spectral_stability`
* `Papers.arxiv_2502_08349.barkley_nBack_spectral_stability`
* `Papers.arxiv_2502_08349.barkley_seven_tenths_admissible`
* `Papers.arxiv_2502_08349.barkley_nonvacuity_witness_seven_tenths`

## Source correspondence

* Section 3.9 (`\label{PS}`), Theorem 3.13 (`\label{thm:Sandexist}`, `\label{First Theorem}`),
  Eqs. `\eqref{Fallunt}`, `\eqref{beta2eps}`, and layer-time ratio $\sigma_{2k+1}$:
  `not_isHeteroclinicConnectionOn_barkley_eps_zero`,
  `barkley_nFront_existence_and_return_asymptotics`,
  `barkley_nBack_existence_and_return_asymptotics`, `barkley_nFront_return_ratio_tendsto`.
* Section 3.11, Theorem 3.15 (`\eqref{eq251}`):
  `barkley_nFront_spectral_stability`, `barkley_nBack_spectral_stability`.

## Formalization notes

* Section 3.9, Theorem 3.13 (`main.tex` lines 1344–1348): for each $N > 1$ and fixed
  $r \in (2/3, \beta)$, the printed statement asserts a unique $C^1$ curve
  $\omega_N \colon [0, \rho_0) \to \mathbb{R}^2$ in $(\mu, \varepsilon)$-space with $D$ fixed
  carrying $N$-front solutions. However, at $\varepsilon = 0$ no heteroclinic connection (and hence
  no $N$-front or $N$-back) exists between $X_1$ and $X_2(r)$
  (`not_isHeteroclinicConnectionOn_barkley_eps_zero`) and $\lambda_2^0(X_k) = 0$ is
  non-hyperbolic, while Section 3.6 (`main.tex` lines 759–765, Hypothesis $H_4$) proves linear
  independence of the two-parameter unfolding gradients with respect to $(D, \mu) \in \mathbb{R}^2$.
  See `README.md#formalization-notes` (Item 5).
-/

public section

namespace Papers.arxiv_2502_08349

open Filter Set
open scoped Topology

/-! ### 1. Existence, Local Uniqueness, and Return-Time Asymptotics (Theorem 3.13) -/

/-- **Formalization Note 5 Counterexample (No Heteroclinic or Multi-Front Connection at
$\varepsilon = 0$)**: for every $r > 2/3$, $D, \mu, c \in \mathbb{R}$, and domain
$\Omega \subseteq \mathbb{R}^3$, the singular $\varepsilon = 0$ Barkley traveling-wave ODE admits
*no* heteroclinic connection (and hence no $N$-front or $N$-back) between $X_1 = (0, 0, 2)$ and
$X_2(r) = (q_{b,+}(r), 0, u_b(r))$ in either direction because their slow coordinates
$2 \neq u_b(r)$ lie in distinct invariant fast layers. Consequently, Sandstede's two-parameter
bifurcation curve unfolds in $(D, \mu)$-space at fixed $\varepsilon \in (0, \varepsilon_0)$ rather
than around $\varepsilon = 0$. -/
theorem not_isHeteroclinicConnectionOn_barkley_eps_zero {r : ℝ} (hr : 2 / 3 < r)
    (D μ c : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3)))
    (γ : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ¬ Dynamics.IsHeteroclinicConnectionOn (barkleyODEVecField D μ r 0 c)
        Ω barkleyX1 (barkleyX2 r) γ ∧
      ¬ Dynamics.IsHeteroclinicConnectionOn (barkleyODEVecField D μ r 0 c)
        Ω (barkleyX2 r) barkleyX1 γ := by
  have hvec : barkleyODEVecField D μ r 0 c =
      PaperLib.Dynamics.fastSlowVecField
        (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
        (fun q u (ω : ℝ × ℝ) ↦ barkleySlowPsi (-μ - c) q u ω.1 ω.2) (D, μ) 0 := by
    funext x
    have hc : c = -(μ + (-μ - c)) := by ring
    conv_lhs => rw [hc]
    exact barkleyODEVecField_eq_fastSlowVecField D μ r 0 (-μ - c) x
  have hub := barkleyUb_mem_Ioo hr
  have hne12 : barkleyX1 2 ≠ barkleyX2 r 2 := by
    rw [barkleyX1_two, barkleyX2_two]
    linarith [hub.2]
  rw [hvec]
  exact ⟨PaperLib.Dynamics.not_isHeteroclinicConnectionOn_fastSlow_zero_of_ne_slow
      _ _ (D, μ) Ω hne12 γ,
    PaperLib.Dynamics.not_isHeteroclinicConnectionOn_fastSlow_zero_of_ne_slow
      _ _ (D, μ) Ω hne12.symm γ⟩

private lemma barkleyODEVecField_prod_eq_fastSlowVecField (r ε ζ : ℝ) :
    (fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦
      barkleyODEVecField p.2.1 p.2.2 r ε (-(p.2.2 + ζ)) p.1) =
    fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦
      PaperLib.Dynamics.fastSlowVecField
        (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi r q s u ω.1 ω.2)
        (fun q u (ω : ℝ × ℝ) ↦ barkleySlowPsi ζ q u ω.1 ω.2) p.2 ε p.1 := by
  funext p
  exact barkleyODEVecField_eq_fastSlowVecField p.2.1 p.2.2 r ε ζ p.1

/-- **Theorem 3.13 (Existence, Local Uniqueness, and Return-Time Asymptotics of Barkley
$N$-Fronts)**: for every $r \in (2/3, 253/350)$ and $\zeta \in \mathbb{R}$ with
$-(\mu_0(r) + \zeta) < u_b(r)$ (so $c_0 = -(\mu_0(r) + \zeta) < u_b(r)$, automatically satisfied
for all $\zeta \ge 0$), there exist $\varepsilon_0 > 0$, open domains
$\Omega \subseteq \mathbb{R}^3$ and $W \subseteq \mathbb{R}^2$, and a persisted twisted
heteroclinic loop family at
$\omega^*(\varepsilon) \to (D_0(r), \mu_0(r))$ such that for every $\varepsilon \in (0,
\varepsilon_0)$ there exist transverse local orthogonal Poincaré sections
(`PaperLib.Dynamics.IsTransverseLoopSections`) and, for every integer $N \ge 1$ (in particular
$N > 1$), a locally unique $C^1$ parameter branch $\tilde{\omega} \colon (0, \rho_0) \to W_N
\subseteq W$ in $(D, \mu)$-space carrying $N$-front solutions of the Barkley traveling-wave ODE
`\eqref{eqdiff}` with Sandstede's exact even and odd logarithmic return-time asymptotics. -/
theorem barkley_nFront_existence_and_return_asymptotics
    {r ζ : ℝ} (hr : r ∈ Ioo (2 / 3) (253 / 350))
    (hζ : -(barkleyMu0 r + ζ) < barkleyUb r) :
    ∃ (ε₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (ωStar : ℝ → ℝ × ℝ)
      (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ → ℝ)
      (γf γb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₀ ∧
      PaperLib.Dynamics.IsPersistedFastSlowDomains (barkleyUdom r ζ) (barkleyWParam r ζ)
        (barkleyD0 r) (barkleyMu0 r) Ω W ∧
      Tendsto ωStar (𝓝[>] 0) (𝓝 (barkleyD0 r, barkleyMu0 r)) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        let F := fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦
          barkleyODEVecField p.2.1 p.2.2 r ε (-(p.2.2 + ζ)) p.1
        1 < -lam3₁ ε / lam2₁ ε ∧ 1 < -lam3₂ ε / lam2₂ ε ∧
        ∃ (δSec : ℝ) (Uloop : Set (EuclideanSpace ℝ (Fin 3))),
          PaperLib.Dynamics.IsTransverseLoopSections Ω F (ωStar ε) (γf ε) (γb ε) δSec Uloop ∧
          ∀ (N : ℕ), 1 ≤ N →
            ∃ (r₀ : ℝ) (W_N : Set (ℝ × ℝ)) (ωTilde : ℝ → ℝ × ℝ)
              (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
              (tCross : ℝ → Fin (2 * N + 1) → ℝ),
              PaperLib.Dynamics.IsSandstedeNFrontBranch Ω W (ωStar ε) F
                (fun _ ↦ barkleyX1) (fun _ ↦ barkleyX2 r)
                (lam2₁ ε) (lam3₁ ε) (lam2₂ ε) (lam3₂ ε)
                (γf ε) (γb ε) δSec Uloop N r₀ W_N ωTilde γMulti tCross := by
  obtain ⟨ε₀, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₀, hDom, hLoop, hAsym⟩ := barkley_persisted_twisted_loop hr hζ
  refine ⟨ε₀, Ω, W, ωStar, lam2₁, lam3₁, lam2₂, lam3₂, γf, γb,
    hε₀, hDom, hAsym.1, fun ε hε ↦ ?_⟩
  have hL := (hLoop ε hε).1
  have hS₁ := hL.2.2.2.2.2.2.2.1
  have hS₂ := hL.2.2.2.2.2.2.2.2.1
  have hβ₁ : 1 < -lam3₁ ε / lam2₁ ε := by
    have hpos : 0 < -lam2₁ ε := neg_pos.mpr hS₁.2.1
    rw [show -lam3₁ ε / lam2₁ ε = lam3₁ ε / (-lam2₁ ε) by ring, one_lt_div hpos]
    exact hS₁.2.2.2.1
  have hβ₂ : 1 < -lam3₂ ε / lam2₂ ε := by
    have hpos : 0 < -lam2₂ ε := neg_pos.mpr hS₂.2.1
    rw [show -lam3₂ ε / lam2₂ ε = lam3₂ ε / (-lam2₂ ε) by ring, one_lt_div hpos]
    exact hS₂.2.2.2.1
  refine ⟨hβ₁, hβ₂, ?_⟩
  rw [barkleyODEVecField_prod_eq_fastSlowVecField]
  exact PaperLib.Dynamics.sandstede_nFront_existence_and_return_asymptotics Ω W (ωStar ε) _
    (fun _ ↦ barkleyX1) (fun _ ↦ barkleyX2 r)
    (lam1₁ ε) (lam2₁ ε) (lam3₁ ε) (lam1₂ ε) (lam2₂ ε) (lam3₂ ε)
    (γf ε) (γb ε) (ψf ε) (ψb ε)
    (vfMinus ε) (vbPlus ε) (vbMinus ε) (vfPlus ε)
    (wfPlus ε) (wbMinus ε) (wbPlus ε) (wfMinus ε) hL

/-- **Theorem 3.13 (Existence, Local Uniqueness, and Return-Time Asymptotics of Barkley
$N$-Backs)**: exact symmetric companion to `barkley_nFront_existence_and_return_asymptotics`
yielding locally unique $C^1$ parameter curves of $N$-back solutions connecting `barkleyX2 r` to
`barkleyX1` with swapped even and odd logarithmic return-time asymptotics. -/
theorem barkley_nBack_existence_and_return_asymptotics
    {r ζ : ℝ} (hr : r ∈ Ioo (2 / 3) (253 / 350))
    (hζ : -(barkleyMu0 r + ζ) < barkleyUb r) :
    ∃ (ε₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (ωStar : ℝ → ℝ × ℝ)
      (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ → ℝ)
      (γf γb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₀ ∧
      PaperLib.Dynamics.IsPersistedFastSlowDomains (barkleyUdom r ζ) (barkleyWParam r ζ)
        (barkleyD0 r) (barkleyMu0 r) Ω W ∧
      Tendsto ωStar (𝓝[>] 0) (𝓝 (barkleyD0 r, barkleyMu0 r)) ∧
      ∀ ε ∈ Ioo 0 ε₀,
        let F := fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦
          barkleyODEVecField p.2.1 p.2.2 r ε (-(p.2.2 + ζ)) p.1
        ∃ (δSec : ℝ) (Uloop : Set (EuclideanSpace ℝ (Fin 3))),
          PaperLib.Dynamics.IsTransverseLoopSections Ω F (ωStar ε) (γb ε) (γf ε) δSec Uloop ∧
          ∀ (N : ℕ), 1 ≤ N →
            ∃ (r₀ : ℝ) (W_N : Set (ℝ × ℝ)) (ωTilde : ℝ → ℝ × ℝ)
              (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
              (tCross : ℝ → Fin (2 * N + 1) → ℝ),
              PaperLib.Dynamics.IsSandstedeNFrontBranch Ω W (ωStar ε) F
                (fun _ ↦ barkleyX2 r) (fun _ ↦ barkleyX1)
                (lam2₂ ε) (lam3₂ ε) (lam2₁ ε) (lam3₁ ε)
                (γb ε) (γf ε) δSec Uloop N r₀ W_N ωTilde γMulti tCross := by
  obtain ⟨ε₀, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₀, hDom, hLoop, hAsym⟩ := barkley_persisted_twisted_loop hr hζ
  refine ⟨ε₀, Ω, W, ωStar, lam2₁, lam3₁, lam2₂, lam3₂, γf, γb,
    hε₀, hDom, hAsym.1, fun ε hε ↦ ?_⟩
  rw [barkleyODEVecField_prod_eq_fastSlowVecField]
  exact PaperLib.Dynamics.sandstede_nBack_existence_and_return_asymptotics Ω W (ωStar ε) _
    (fun _ ↦ barkleyX1) (fun _ ↦ barkleyX2 r)
    (lam1₁ ε) (lam2₁ ε) (lam3₁ ε) (lam1₂ ε) (lam2₂ ε) (lam3₂ ε)
    (γf ε) (γb ε) (ψf ε) (ψb ε)
    (vfMinus ε) (vbPlus ε) (vbMinus ε) (vfPlus ε)
    (wfPlus ε) (wbMinus ε) (wbPlus ε) (wfMinus ε) (hLoop ε hε).1

/-- **Odd-to-Even Layer Return-Time Ratio Asymptotics (Section 3.9, $\sigma_{2k+1}$)**: for every
$r \in (2/3, 253/350)$, $\zeta$ with $-(\mu_0(r) + \zeta) < u_b(r)$, sufficiently small
$\varepsilon > 0$, and integer $N \ge 1$, the ratio $\Delta t_{2k+1}(\rho) / \Delta t_{2k}(\rho)$
of the odd-layer time near $X_1$ to the even-layer time near $X_2$ converges as $\rho \to 0^+$ to
`Dynamics.sandstedeReturnRatio (lam2₁ ε) (lam3₁ ε) (lam2₂ ε) (lam3₂ ε) N k`, which is strictly
positive and strictly decreasing in $k \in \{0, \dots, N - 1\}$. -/
theorem barkley_nFront_return_ratio_tendsto
    {r ζ : ℝ} (hr : r ∈ Ioo (2 / 3) (253 / 350))
    (hζ : -(barkleyMu0 r + ζ) < barkleyUb r) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (ε₀ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ → ℝ)
      (γf γb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₀ ∧
      ∀ ε ∈ Ioo 0 ε₀,
        let F := fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦
          barkleyODEVecField p.2.1 p.2.2 r ε (-(p.2.2 + ζ)) p.1
        ∃ (δSec r₀ : ℝ) (ωTilde : ℝ → ℝ × ℝ)
          (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
          (tCross : ℝ → Fin (2 * N + 1) → ℝ),
          0 < δSec ∧ 0 < r₀ ∧
          (∀ ρ ∈ Ioo 0 r₀, ωTilde ρ ∈ W ∧
            Dynamics.IsNFrontBetween (fun x ↦ F (x, ωTilde ρ)) Ω barkleyX1 (barkleyX2 r)
              (PaperLib.Dynamics.localOrthoSection (γf ε 0) (deriv (γf ε) 0) δSec)
              (PaperLib.Dynamics.localOrthoSection (γb ε 0) (deriv (γb ε) 0) δSec)
              N (γMulti ρ) (tCross ρ)) ∧
          StrictAntiOn
            (Dynamics.sandstedeReturnRatio (lam2₁ ε) (lam3₁ ε) (lam2₂ ε) (lam3₂ ε) N)
            (Set.Iio N) ∧
          ∀ k : Fin N,
            0 < Dynamics.sandstedeReturnRatio (lam2₁ ε) (lam3₁ ε) (lam2₂ ε) (lam3₂ ε) N k ∧
            Tendsto
              (fun ρ ↦ Dynamics.interCrossingTime (tCross ρ) ⟨2 * (k : ℕ) + 1, by omega⟩ /
                Dynamics.interCrossingTime (tCross ρ) ⟨2 * (k : ℕ), by omega⟩)
              (𝓝[>] 0)
              (𝓝 (Dynamics.sandstedeReturnRatio (lam2₁ ε) (lam3₁ ε) (lam2₂ ε) (lam3₂ ε) N k)) := by
  obtain ⟨ε₀, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₀, _, hLoop, _⟩ := barkley_persisted_twisted_loop hr hζ
  refine ⟨ε₀, Ω, W, lam2₁, lam3₁, lam2₂, lam3₂, γf, γb, hε₀, fun ε hε ↦ ?_⟩
  rw [barkleyODEVecField_prod_eq_fastSlowVecField]
  exact PaperLib.Dynamics.sandstede_nFront_return_ratio_tendsto N hN Ω W (ωStar ε) _
    (fun _ ↦ barkleyX1) (fun _ ↦ barkleyX2 r)
    (lam1₁ ε) (lam2₁ ε) (lam3₁ ε) (lam1₂ ε) (lam2₂ ε) (lam3₂ ε)
    (γf ε) (γb ε) (ψf ε) (ψb ε)
    (vfMinus ε) (vbPlus ε) (vbMinus ε) (vfPlus ε)
    (wfPlus ε) (wbMinus ε) (wbPlus ε) (wfMinus ε) (hLoop ε hε).1

/-! ### 2. Spectral Stability of Barkley $N$-Fronts and $N$-Backs (Theorem 3.15) -/

/-- **Theorem 3.15 (Spectral Stability of Barkley $N$-Fronts)**: for every
$r \in (2/3, 253/350)$ and $\zeta \in \mathbb{R}$ with $-(\mu_0(r) + \zeta) < u_b(r)$, there
exists $\varepsilon_1 > 0$ such that for every $\varepsilon \in (0, \varepsilon_1)$ there exists an
$N$-independent spectral radius $\delta_* > 0$ with the following property: for every integer
$N \ge 1$ (in particular $N > 1$) and sufficiently small $\rho_0 > 0$, along the bifurcating
$N$-front branch $\gamma_{\mathrm{multi}}(\rho)$ of `\eqref{eqdiff}` there exist $2N + 1$
bounded $C^1$ generalized eigenpairs $(\lambda_i(\rho), Y_i(\rho))$ of `\eqref{eq251}` inside
$U_{\delta_*}(0)$ with:
* $\lambda_{2N}(\rho) = 0$ the geometrically simple translational mode;
* $\lambda_{2k}(\rho) / \rho \to a_{\mathrm{odd}}(k) < 0$ and
  $\lambda_{2k+1}(\rho) / \rho^{\beta_2^\varepsilon + \eta_{k+1}} \to a_{\mathrm{even}}(k) < 0$;
* $\mathrm{Re}\,\lambda_i(\rho) < 0$ for every $i < 2N$;
* every bounded $C^1$ generalized eigenpair $(Y, \lambda)$ in $U_{\delta_*}(0)$ satisfies either
  $\lambda = 0$ (a scalar multiple of $\iota_{\mathbb{C}} \circ \dot{\gamma}_{\mathrm{multi}}$) or
  $\mathrm{Re}\,\lambda < 0$. -/
theorem barkley_nFront_spectral_stability
    {r ζ : ℝ} (hr : r ∈ Ioo (2 / 3) (253 / 350))
    (hζ : -(barkleyMu0 r + ζ) < barkleyUb r) :
    ∃ (ε₁ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (ωStar : ℝ → ℝ × ℝ)
      (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ → ℝ)
      (γf γb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₁ ∧
      PaperLib.Dynamics.IsPersistedFastSlowDomains (barkleyUdom r ζ) (barkleyWParam r ζ)
        (barkleyD0 r) (barkleyMu0 r) Ω W ∧
      ∀ ε ∈ Ioo 0 ε₁,
        let F := fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦
          barkleyODEVecField p.2.1 p.2.2 r ε (-(p.2.2 + ζ)) p.1
        ∃ (δSec δStar : ℝ) (Uloop : Set (EuclideanSpace ℝ (Fin 3))),
          0 < δStar ∧
          PaperLib.Dynamics.IsTransverseLoopSections Ω F (ωStar ε) (γf ε) (γb ε) δSec Uloop ∧
          ∀ (N : ℕ), 1 ≤ N →
            ∃ (r₀ : ℝ) (W_N : Set (ℝ × ℝ)) (ωTilde : ℝ → ℝ × ℝ)
              (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
              (tCross : ℝ → Fin (2 * N + 1) → ℝ)
              (aOdd aEven : Fin N → ℝ)
              (lamEig : ℝ → Fin (2 * N + 1) → ℂ)
              (YEig : ℝ → Fin (2 * N + 1) → ℝ → (Fin 3 → ℂ)),
              0 < r₀ ∧ IsOpen W_N ∧ W_N ⊆ W ∧ ωStar ε ∈ W_N ∧
              ContDiffOn ℝ 1 ωTilde (Ioo 0 r₀) ∧
              Tendsto ωTilde (𝓝[>] 0) (𝓝 (ωStar ε)) ∧
              (∀ ρ ∈ Ioo 0 r₀,
                ωTilde ρ ∈ W_N ∧
                Set.range (γMulti ρ) ⊆ Uloop ∧
                tCross ρ 0 = 0 ∧
                Dynamics.IsNFrontBetween (fun x ↦ F (x, ωTilde ρ)) Ω barkleyX1 (barkleyX2 r)
                  (PaperLib.Dynamics.localOrthoSection (γf ε 0) (deriv (γf ε) 0) δSec)
                  (PaperLib.Dynamics.localOrthoSection (γb ε 0) (deriv (γb ε) 0) δSec)
                  N (γMulti ρ) (tCross ρ)) ∧
              (∀ k : Fin N,
                Tendsto
                  (fun ρ ↦ Dynamics.interCrossingTime (tCross ρ) ⟨2 * (k : ℕ), by omega⟩ /
                    (-Real.log ρ))
                  (𝓝[>] 0) (𝓝 (1 / (-lam2₂ ε))) ∧
                Tendsto
                  (fun ρ ↦ Dynamics.interCrossingTime (tCross ρ) ⟨2 * (k : ℕ) + 1, by omega⟩ /
                    (-Real.log ρ))
                  (𝓝[>] 0)
                  (𝓝 (((-lam3₂ ε / lam2₂ ε) +
                    Dynamics.sandstedeEta (-lam3₁ ε / lam2₁ ε) (-lam3₂ ε / lam2₂ ε) N
                      ((k : ℕ) + 1)) / (-lam2₁ ε)))) ∧
              (∀ k : Fin N,
                aOdd k < 0 ∧ aEven k < 0 ∧
                Tendsto (fun ρ : ℝ ↦ lamEig ρ ⟨2 * (k : ℕ), by omega⟩ / (ρ : ℂ))
                  (𝓝[>] 0) (𝓝 (aOdd k : ℂ)) ∧
                Tendsto (fun ρ : ℝ ↦ lamEig ρ ⟨2 * (k : ℕ) + 1, by omega⟩ /
                  (((ρ ^ ((-lam3₂ ε / lam2₂ ε) +
                    Dynamics.sandstedeEta (-lam3₁ ε / lam2₁ ε) (-lam3₂ ε / lam2₂ ε) N
                      ((k : ℕ) + 1)) : ℝ) : ℂ)))
                  (𝓝[>] 0) (𝓝 (aEven k : ℂ))) ∧
              ∀ ρ ∈ Ioo 0 r₀,
                lamEig ρ ⟨2 * N, by omega⟩ = 0 ∧
                YEig ρ ⟨2 * N, by omega⟩ = Dynamics.realToComplexThree ∘ deriv (γMulti ρ) ∧
                (∀ i : Fin (2 * N + 1), (i : ℕ) < 2 * N → (lamEig ρ i).re < 0) ∧
                (∀ i : Fin (2 * N + 1),
                  ‖lamEig ρ i‖ < δStar ∧
                  Dynamics.IsBoundedGenEigenpair
                    (fun ξ ↦ Dynamics.sandstedeLinOp F (ωTilde ρ) (γMulti ρ ξ))
                    (fun ξ ↦ barkleyMassOp ζ (γMulti ρ ξ, ωTilde ρ))
                    (lamEig ρ i) (YEig ρ i)) ∧
                ∀ (lam : ℂ) (Y : ℝ → (Fin 3 → ℂ)),
                  ‖lam‖ < δStar →
                  Dynamics.IsBoundedGenEigenpair
                    (fun ξ ↦ Dynamics.sandstedeLinOp F (ωTilde ρ) (γMulti ρ ξ))
                    (fun ξ ↦ barkleyMassOp ζ (γMulti ρ ξ, ωTilde ρ)) lam Y →
                  (∃ i : Fin (2 * N + 1), lam = lamEig ρ i) ∧
                    ((lam = 0 ∧ ∃ c : ℂ,
                        Y = fun ξ ↦ c • Dynamics.realToComplexThree (deriv (γMulti ρ) ξ)) ∨
                      lam.re < 0) := by
  obtain ⟨ε₁, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₁, hDom, hBoth, _⟩ := barkley_melnikov_evans_negative hr hζ
  refine ⟨ε₁, Ω, W, ωStar, lam2₁, lam3₁, lam2₂, lam3₂, γf, γb, hε₁, hDom, fun ε hε ↦ ?_⟩
  rw [barkleyODEVecField_prod_eq_fastSlowVecField]
  exact PaperLib.Dynamics.sandstede_nFront_spectral_stability Ω W (ωStar ε) _
    (fun _ ↦ barkleyX1) (fun _ ↦ barkleyX2 r)
    (lam1₁ ε) (lam2₁ ε) (lam3₁ ε) (lam1₂ ε) (lam2₂ ε) (lam3₂ ε)
    (γf ε) (γb ε) (ψf ε) (ψb ε)
    (vfMinus ε) (vbPlus ε) (vbMinus ε) (vfPlus ε)
    (wfPlus ε) (wbMinus ε) (wbPlus ε) (wfMinus ε) (barkleyMassOp ζ)
    (hBoth ε hε).1 (hBoth ε hε).2

/-- **Theorem 3.15 (Spectral Stability of Barkley $N$-Backs)**: exact symmetric companion to
`barkley_nFront_spectral_stability` establishing left-half-plane spectral stability in
$U_{\delta_*}(0)$ and leading eigenvalue asymptotics for every $N$-back solution ($N \ge 1$) of
the Barkley model. -/
theorem barkley_nBack_spectral_stability
    {r ζ : ℝ} (hr : r ∈ Ioo (2 / 3) (253 / 350))
    (hζ : -(barkleyMu0 r + ζ) < barkleyUb r) :
    ∃ (ε₁ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (ωStar : ℝ → ℝ × ℝ)
      (lam2₁ lam3₁ lam2₂ lam3₂ : ℝ → ℝ)
      (γf γb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₁ ∧
      PaperLib.Dynamics.IsPersistedFastSlowDomains (barkleyUdom r ζ) (barkleyWParam r ζ)
        (barkleyD0 r) (barkleyMu0 r) Ω W ∧
      ∀ ε ∈ Ioo 0 ε₁,
        let F := fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦
          barkleyODEVecField p.2.1 p.2.2 r ε (-(p.2.2 + ζ)) p.1
        ∃ (δSec δStar : ℝ) (Uloop : Set (EuclideanSpace ℝ (Fin 3))),
          0 < δStar ∧
          PaperLib.Dynamics.IsTransverseLoopSections Ω F (ωStar ε) (γb ε) (γf ε) δSec Uloop ∧
          ∀ (N : ℕ), 1 ≤ N →
            ∃ (r₀ : ℝ) (W_N : Set (ℝ × ℝ)) (ωTilde : ℝ → ℝ × ℝ)
              (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
              (tCross : ℝ → Fin (2 * N + 1) → ℝ)
              (aOdd aEven : Fin N → ℝ)
              (lamEig : ℝ → Fin (2 * N + 1) → ℂ)
              (YEig : ℝ → Fin (2 * N + 1) → ℝ → (Fin 3 → ℂ)),
              0 < r₀ ∧ IsOpen W_N ∧ W_N ⊆ W ∧ ωStar ε ∈ W_N ∧
              ContDiffOn ℝ 1 ωTilde (Ioo 0 r₀) ∧
              Tendsto ωTilde (𝓝[>] 0) (𝓝 (ωStar ε)) ∧
              (∀ ρ ∈ Ioo 0 r₀,
                ωTilde ρ ∈ W_N ∧
                Set.range (γMulti ρ) ⊆ Uloop ∧
                tCross ρ 0 = 0 ∧
                Dynamics.IsNBackBetween (fun x ↦ F (x, ωTilde ρ)) Ω barkleyX1 (barkleyX2 r)
                  (PaperLib.Dynamics.localOrthoSection (γf ε 0) (deriv (γf ε) 0) δSec)
                  (PaperLib.Dynamics.localOrthoSection (γb ε 0) (deriv (γb ε) 0) δSec)
                  N (γMulti ρ) (tCross ρ)) ∧
              (∀ k : Fin N,
                Tendsto
                  (fun ρ ↦ Dynamics.interCrossingTime (tCross ρ) ⟨2 * (k : ℕ), by omega⟩ /
                    (-Real.log ρ))
                  (𝓝[>] 0) (𝓝 (1 / (-lam2₁ ε))) ∧
                Tendsto
                  (fun ρ ↦ Dynamics.interCrossingTime (tCross ρ) ⟨2 * (k : ℕ) + 1, by omega⟩ /
                    (-Real.log ρ))
                  (𝓝[>] 0)
                  (𝓝 (((-lam3₁ ε / lam2₁ ε) +
                    Dynamics.sandstedeEta (-lam3₂ ε / lam2₂ ε) (-lam3₁ ε / lam2₁ ε) N
                      ((k : ℕ) + 1)) / (-lam2₂ ε)))) ∧
              (∀ k : Fin N,
                aOdd k < 0 ∧ aEven k < 0 ∧
                Tendsto (fun ρ : ℝ ↦ lamEig ρ ⟨2 * (k : ℕ), by omega⟩ / (ρ : ℂ))
                  (𝓝[>] 0) (𝓝 (aOdd k : ℂ)) ∧
                Tendsto (fun ρ : ℝ ↦ lamEig ρ ⟨2 * (k : ℕ) + 1, by omega⟩ /
                  (((ρ ^ ((-lam3₁ ε / lam2₁ ε) +
                    Dynamics.sandstedeEta (-lam3₂ ε / lam2₂ ε) (-lam3₁ ε / lam2₁ ε) N
                      ((k : ℕ) + 1)) : ℝ) : ℂ)))
                  (𝓝[>] 0) (𝓝 (aEven k : ℂ))) ∧
              ∀ ρ ∈ Ioo 0 r₀,
                lamEig ρ ⟨2 * N, by omega⟩ = 0 ∧
                YEig ρ ⟨2 * N, by omega⟩ = Dynamics.realToComplexThree ∘ deriv (γMulti ρ) ∧
                (∀ i : Fin (2 * N + 1), (i : ℕ) < 2 * N → (lamEig ρ i).re < 0) ∧
                (∀ i : Fin (2 * N + 1),
                  ‖lamEig ρ i‖ < δStar ∧
                  Dynamics.IsBoundedGenEigenpair
                    (fun ξ ↦ Dynamics.sandstedeLinOp F (ωTilde ρ) (γMulti ρ ξ))
                    (fun ξ ↦ barkleyMassOp ζ (γMulti ρ ξ, ωTilde ρ))
                    (lamEig ρ i) (YEig ρ i)) ∧
                ∀ (lam : ℂ) (Y : ℝ → (Fin 3 → ℂ)),
                  ‖lam‖ < δStar →
                  Dynamics.IsBoundedGenEigenpair
                    (fun ξ ↦ Dynamics.sandstedeLinOp F (ωTilde ρ) (γMulti ρ ξ))
                    (fun ξ ↦ barkleyMassOp ζ (γMulti ρ ξ, ωTilde ρ)) lam Y →
                  (∃ i : Fin (2 * N + 1), lam = lamEig ρ i) ∧
                    ((lam = 0 ∧ ∃ c : ℂ,
                        Y = fun ξ ↦ c • Dynamics.realToComplexThree (deriv (γMulti ρ) ξ)) ∨
                      lam.re < 0) := by
  obtain ⟨ε₁, Ω, W, ωStar, lam1₁, lam2₁, lam3₁, lam1₂, lam2₂, lam3₂,
    γf, γb, ψf, ψb, vfMinus, vbPlus, vbMinus, vfPlus, wfPlus, wbMinus, wbPlus, wfMinus,
    hε₁, hDom, hBoth, _⟩ := barkley_melnikov_evans_negative hr hζ
  refine ⟨ε₁, Ω, W, ωStar, lam2₁, lam3₁, lam2₂, lam3₂, γf, γb, hε₁, hDom, fun ε hε ↦ ?_⟩
  rw [barkleyODEVecField_prod_eq_fastSlowVecField]
  exact PaperLib.Dynamics.sandstede_nBack_spectral_stability Ω W (ωStar ε) _
    (fun _ ↦ barkleyX1) (fun _ ↦ barkleyX2 r)
    (lam1₁ ε) (lam2₁ ε) (lam3₁ ε) (lam1₂ ε) (lam2₂ ε) (lam3₂ ε)
    (γf ε) (γb ε) (ψf ε) (ψb ε)
    (vfMinus ε) (vbPlus ε) (vbMinus ε) (vfPlus ε)
    (wfPlus ε) (wbMinus ε) (wbPlus ε) (wfMinus ε) (barkleyMassOp ζ)
    (hBoth ε hε).1 (hBoth ε hε).2

/-! ### 3. Concrete Joint Non-Vacuity Witness at $r = 7/10$, $\zeta = 1/10$, $N = 2$ -/

/-- **Admissibility of the concrete physical parameters $r = 7/10$, $\zeta = 1/10$**: proved
strictly under standard Lean axioms, verifying that $r \in (2/3, 253/350)$,
$-(\mu_0(7/10) + 1/10) < u_b(7/10)$, `barkley_isFastSlowSingularLoop`,
`fastMelnikovDet ≠ 0`, `fastMelnikovU > 0` on the front, and `fastMelnikovU < 0` on the back
all hold jointly at $(r, \zeta) = (7/10, 1/10)$. -/
theorem barkley_seven_tenths_admissible :
    (7 / 10 : ℝ) ∈ Ioo (2 / 3) (253 / 350) ∧
    -(barkleyMu0 (7 / 10) + (1 / 10 : ℝ)) < barkleyUb (7 / 10) ∧
    PaperLib.Dynamics.IsFastSlowSingularLoop
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi (7 / 10) q s u ω.1 ω.2)
      (fun q u (ω : ℝ × ℝ) ↦ barkleySlowPsi (1 / 10) q u ω.1 ω.2)
      (barkleyUdom (7 / 10) (1 / 10)) (barkleyWParam (7 / 10) (1 / 10))
      (barkleyD0 (7 / 10), barkleyMu0 (7 / 10)) 2 (barkleyUb (7 / 10))
      (barkleyUMid (7 / 10) (1 / 10)) (41 / 20) (barkleyUMid (7 / 10) (1 / 10)) (41 / 20)
      barkleyKappa1 (barkleyKappa2 (7 / 10))
      (barkleyQfProfile (7 / 10) (barkleyD0 (7 / 10)))
      (barkleyQbProfile (7 / 10) (barkleyD0 (7 / 10))) ∧
    PaperLib.Dynamics.fastMelnikovDet
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi (7 / 10) q s u ω.1 ω.2) 2 (barkleyUb (7 / 10))
      (barkleyD0 (7 / 10), barkleyMu0 (7 / 10)) (1, 0) (0, 1)
      (barkleyQfProfile (7 / 10) (barkleyD0 (7 / 10)))
      (barkleyQbProfile (7 / 10) (barkleyD0 (7 / 10))) ≠ 0 ∧
    0 < PaperLib.Dynamics.fastMelnikovU
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi (7 / 10) q s u ω.1 ω.2) 2
      (barkleyD0 (7 / 10), barkleyMu0 (7 / 10))
      (barkleyQfProfile (7 / 10) (barkleyD0 (7 / 10))) ∧
    PaperLib.Dynamics.fastMelnikovU
      (fun q s u (ω : ℝ × ℝ) ↦ barkleyFastPhi (7 / 10) q s u ω.1 ω.2) (barkleyUb (7 / 10))
      (barkleyD0 (7 / 10), barkleyMu0 (7 / 10))
      (barkleyQbProfile (7 / 10) (barkleyD0 (7 / 10))) < 0 := by
  have hr : (7 / 10 : ℝ) ∈ Ioo (2 / 3) (253 / 350) := by norm_num
  have hζ : -(barkleyMu0 (7 / 10) + (1 / 10 : ℝ)) < barkleyUb (7 / 10) :=
    neg_barkleyMu0_add_lt_barkleyUb_of_pos hr.1 hr.2 (by norm_num)
  exact ⟨hr, hζ, barkley_isFastSlowSingularLoop hr.1 hζ,
    fastMelnikovDet_barkley_ne_zero hr.1,
    (fastMelnikovU_barkleyQfProfile_pos_of_lt hr.1 hr.2).1,
    fastMelnikovU_barkleyQbProfile_neg hr.1⟩

/-- **Joint Non-Vacuity Witness at $r = 7/10$, $\zeta = 1/10$, $N = 2$**: instantiates both
Theorem 3.13 ($2$-front existence and return-time asymptotics) and Theorem 3.15 ($2$-front and
$2$-back open-left-half-plane spectral stability in $U_{\delta_*}(0)$) at the concrete physical
parameters $r = 7/10$, $\zeta = 1/10$, $N = 2$. -/
theorem barkley_nonvacuity_witness_seven_tenths :
    ∃ (ε₁ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 3))) (W : Set (ℝ × ℝ))
      (γf γb : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)),
      0 < ε₁ ∧
      ∀ ε ∈ Ioo 0 ε₁,
        let F := fun p : EuclideanSpace ℝ (Fin 3) × (ℝ × ℝ) ↦
          barkleyODEVecField p.2.1 p.2.2 (7 / 10) ε (-(p.2.2 + 1 / 10)) p.1
        ∃ (δSec δStar r₀ : ℝ) (ωTilde : ℝ → ℝ × ℝ)
          (γMulti : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
          (tCross : ℝ → Fin 5 → ℝ),
          0 < δSec ∧ 0 < δStar ∧ 0 < r₀ ∧
          ∀ ρ ∈ Ioo 0 r₀,
            ωTilde ρ ∈ W ∧
            Dynamics.IsNFrontBetween (fun x ↦ F (x, ωTilde ρ)) Ω
              barkleyX1 (barkleyX2 (7 / 10))
              (PaperLib.Dynamics.localOrthoSection (γf ε 0) (deriv (γf ε) 0) δSec)
              (PaperLib.Dynamics.localOrthoSection (γb ε 0) (deriv (γb ε) 0) δSec)
              2 (γMulti ρ) (tCross ρ) ∧
            ∀ (lam : ℂ) (Y : ℝ → (Fin 3 → ℂ)),
              ‖lam‖ < δStar →
              Dynamics.IsBoundedGenEigenpair
                (fun ξ ↦ Dynamics.sandstedeLinOp F (ωTilde ρ) (γMulti ρ ξ))
                (fun ξ ↦ barkleyMassOp (1 / 10) (γMulti ρ ξ, ωTilde ρ)) lam Y →
              (lam = 0 ∧ ∃ c : ℂ,
                  Y = fun ξ ↦ c • Dynamics.realToComplexThree (deriv (γMulti ρ) ξ)) ∨
                lam.re < 0 := by
  have hadm := barkley_seven_tenths_admissible
  obtain ⟨ε₁, Ω, W, _, _, _, _, _, γf, γb, hε₁, _, hSpec⟩ :=
    barkley_nFront_spectral_stability hadm.1 hadm.2.1
  refine ⟨ε₁, Ω, W, γf, γb, hε₁, fun ε hε ↦ ?_⟩
  obtain ⟨δSec, δStar, Uloop, hδStar, hSec, hAll⟩ := hSpec ε hε
  obtain ⟨r₀, W_N, ωTilde, γMulti, tCross, aOdd, aEven, lamEig, YEig,
    hr₀, _, hWN_sub, _, _, _, hFront, _, _, hEig⟩ := hAll 2 (by norm_num)
  exact ⟨δSec, δStar, r₀, ωTilde, γMulti, tCross, hSec.1, hδStar, hr₀, fun ρ hρ ↦
    ⟨hWN_sub (hFront ρ hρ).1, (hFront ρ hρ).2.2.2,
      fun lam Y hnorm hGen ↦ ((hEig ρ hρ).2.2.2.2 lam Y hnorm hGen).2⟩⟩

end Papers.arxiv_2502_08349
