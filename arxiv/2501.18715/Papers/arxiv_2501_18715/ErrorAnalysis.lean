module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harshwardhan Praveen, Jacob Brown,
   Christopher Earls, "chebgreen: Learning and Interpolating Continuous Empirical Green's
   Functions from Data", arXiv:2501.18715 (v5), https://arxiv.org/abs/2501.18715v5. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_18715.L2Quasimatrix
public import PaperLib.Geometry.Riemannian.HilbertStiefel.GramSchmidtRetraction
public import PaperLib.Geometry.Riemannian.HilbertStiefel.TangentProjectionError
public import PaperLib.Analysis.Calculus.HermiteGenocchi.DividedDifference
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Theoretical Error Analysis for Stiefel Tangent-Space Interpolation

This module formalizes Section 3 and Appendix B of `arXiv:2501.18715v5` on the Hilbert–Stiefel
manifold $S_K(L^2(\Omega))$ for $H = (L^2(\Omega))^K$, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). For general frame rank $K \ge 1$, Lemma 1 and Proposition 1
explicitly take `HilbertStiefel.FiniteDimStiefelInjectivityRadiusHypothesis K` as a hypothesis;
at rank $K = 1$, both results are completely unconditional.

## Main declarations

* `lemma1_injectivityRadius_pi_of_hypothesis`, `lemma1_injectivityRadius_one_pi`:
  injectivity radius $\pi$ of the Riemannian exponential map on $S_K(L^2([a, b]))$ for $a < b$.
* `prop1_cubic_tangentProj_error_of_hypothesis`,
  `prop1_cubic_tangentProj_error_image_of_hypothesis`,
  `prop1_cubic_tangentProj_error_one`, `prop1_cubic_tangentProj_error_image_one`:
  cubic approximation error $\|v - P_\phi(y - \phi)\|_H \le C \|y - \phi\|_H^3$ of the tangent
  projection for $y = \exp_\phi(v)$ with $\|v\|_H < \pi$.
* `prop2_quadratic_retraction_error`, `prop2_quadratic_retraction_error_of_submanifold`:
  quadratic error $\|R(x, t\eta) - (x + t\eta)\|_H \le L t^2 \|\eta\|_H^2$ for any $C^2$
  retraction on an embedded Hilbert submanifold $M \subset H$.
* `lemma2_isOpen_fullRankSet`, `lemma2_qf_contDiffOn`, `lemma2_qf_recursive`,
  `lemma2_qf_retraction_quadratic_error`: openness of the full-rank quasimatrix locus,
  smoothness of the Gram–Schmidt map `qfMap`, and quadratic retraction error of `qfRetraction`.
* `lagrangeInterpVec_error_bound`, `combined_interpolation_error_bound`,
  `combined_algorithm2_error_bound_of_hypothesis`, `combined_algorithm2_error_bound_one`:
  $\mathcal{O}(h^{n+1})$ vector-valued Lagrange interpolation error via Hermite–Genocchi and
  combined interpolation error bounds on $(L^2(\Omega))^K$.
* `intended_domain_nonvacuity_rank_one`, `intended_domain_nonvacuity_rank_two`:
  explicit non-degenerate orthonormal frames and nonzero tangent perturbations on
  $L^2([0, 1])^K$ jointly witnessing all hypotheses.

## Source correspondence

* Section 3.1 & Appendix B, Lemma 1 (`main.tex:560–564`, `905–911`):
  `lemma1_injectivityRadius_pi_of_hypothesis`, `lemma1_injectivityRadius_one_pi`,
  `lemma1_geodesicDist_eq_norm_of_hypothesis`, `lemma1_geodesicDist_eq_norm_one`.
* Section 3.1 & Appendix B, Proposition 1 (`main.tex:568–577`, `913–961`):
  `prop1_cubic_tangentProj_error_of_hypothesis`,
  `prop1_cubic_tangentProj_error_image_of_hypothesis`,
  `prop1_cubic_tangentProj_error_one`, `prop1_cubic_tangentProj_error_image_one`.
* Section 3.2 & Appendix B, Proposition 2 (`main.tex:584–602`, `963–1026`):
  `prop2_quadratic_retraction_error`, `prop2_quadratic_retraction_error_of_submanifold`.
* Section 3.2 & Appendix B, Lemma 2 (`main.tex:605–636`, `1028–1074`):
  `lemma2_fullRankSet_eq`, `lemma2_isOpen_fullRankSet`, `lemma2_qf_contDiffOn`,
  `lemma2_qf_mem_stiefelSet`, `lemma2_qf_recursive`, `lemma2_qf_retraction_quadratic_error`.
* Section 3.3 (`main.tex:638–640`): `lagrangeInterpVec_error_bound`,
  `combined_interpolation_error_bound`, `combined_algorithm2_error_bound_of_hypothesis`,
  `combined_algorithm2_error_bound_one`.

## Formalization Notes

* In `main.tex:593–601`, Proposition 2 asks for `‖R(x, tη) - (x + tη)‖ ≤ L t^2 ‖η‖^2` with the
  same constant `L > 0` bounding `‖D^2 R(x, 0)[η, η]‖`; Taylor's theorem gives `(L/2) t^2 ‖η‖^2 +
  o(t^2)`, which absorbs into `L t^2 ‖η‖^2` near `t = 0`.
* In `main.tex:560–562`, `905–911`, Lemma 1 reduces `r_inj(S_K(L^2(Ω))) = π` to finite-dimensional
  Euclidean Stiefel manifolds `S_K(ℝ^m)` (`m ≥ K + 1`), which is unconditional for `K = 1` and
  explicitly conditional on `HilbertStiefel.FiniteDimStiefelInjectivityRadiusHypothesis K` for
  arbitrary `K ≥ 1`.
-/

public section

namespace Papers.arxiv_2501_18715

open scoped InnerProductSpace
open MeasureTheory HilbertStiefel

/-! ### Section 3.1 (Lemma 1): Injectivity radius $\pi$ on $S_K((L^2(\Omega))^K)$ -/

section LemmaOne

/-- General domain form of Lemma 1: for any measurable domain $\Omega \subseteq \mathbb{R}$
whose $L^2(\Omega)$ space has linear dimension at least $2K$ ($K \ge 1$), assuming
`HilbertStiefel.FiniteDimStiefelInjectivityRadiusHypothesis K`, the intrinsic Riemannian
injectivity radius of $S_K(L^2(\Omega))$ equals $\pi$. -/
theorem lemma1_injectivityRadius_pi_of_rank_of_hypothesis {Ω : Set ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hrank : (2 * K : Cardinal) ≤ Module.rank ℝ (L2Space Ω))
    (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K) :
    IsInjectivityRadius (L2Space Ω) K Real.pi :=
  isInjectivityRadius_hilbertStiefel_pi_of_hypothesis hK hrank hfin

/-- **Lemma 1**: For any nondegenerate closed interval $[a, b]$ ($a < b$)
and any positive frame rank $K \ge 1$, assuming
`HilbertStiefel.FiniteDimStiefelInjectivityRadiusHypothesis K`, the intrinsic Riemannian
injectivity radius of the Hilbert–Stiefel manifold $S_K(L^2([a, b]))$ equals $\pi$. -/
theorem lemma1_injectivityRadius_pi_of_hypothesis {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 1 ≤ K)
    (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K) :
    IsInjectivityRadius (L2Space (Set.Icc a b)) K Real.pi :=
  isInjectivityRadius_hilbertStiefel_pi_of_hypothesis hK (two_mul_le_rank_l2Space_Icc hab K) hfin

/-- Unconditional rank-$1$ specialization of Lemma 1: for $a < b$, the injectivity radius of
$S_1(L^2([a, b]))$ equals $\pi$ without external hypotheses. -/
theorem lemma1_injectivityRadius_one_pi {a b : ℝ} (hab : a < b) :
    IsInjectivityRadius (L2Space (Set.Icc a b)) 1 Real.pi := by
  refine isInjectivityRadius_hilbertStiefel_one_pi (L2Space (Set.Icc a b)) ?_
  simpa using two_mul_le_rank_l2Space_Icc hab 1

/-- Geodesic distance equals ambient tangent norm inside the injectivity ball (`main.tex:564`):
for $a < b$, $1 \le K$, $\Phi \in S_K(L^2([a, b]))$, and $v \in T_\Phi S_K$ with $\|v\| < \pi$,
$d_{S_K}(\Phi, \exp_\Phi(v)) = \|v\|_H$. -/
theorem lemma1_geodesicDist_eq_norm_of_hypothesis {a b : ℝ} (hab : a < b) {K : ℕ} (hK : 1 ≤ K)
    (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K)
    {Φ v : QuasimatrixSpace (Set.Icc a b) K}
    (hΦ : Φ ∈ stiefelSet (L2Space (Set.Icc a b)) K)
    (hv : v ∈ tangentSubmodule (L2Space (Set.Icc a b)) K Φ) (hvn : ‖v‖ < Real.pi) :
    stiefelDist (L2Space (Set.Icc a b)) K Φ (hilbertStiefelExp Φ v) = ENNReal.ofReal ‖v‖ :=
  ((lemma1_injectivityRadius_pi_of_hypothesis hab hK hfin).1.2 Φ hΦ).2.1 v hv hvn

/-- Unconditional rank-$1$ geodesic-distance identity inside the injectivity ball on
$S_1(L^2([a, b]))$. -/
theorem lemma1_geodesicDist_eq_norm_one {a b : ℝ} (hab : a < b)
    {Φ v : QuasimatrixSpace (Set.Icc a b) 1}
    (hΦ : Φ ∈ stiefelSet (L2Space (Set.Icc a b)) 1)
    (hv : v ∈ tangentSubmodule (L2Space (Set.Icc a b)) 1 Φ) (hvn : ‖v‖ < Real.pi) :
    stiefelDist (L2Space (Set.Icc a b)) 1 Φ (hilbertStiefelExp Φ v) = ENNReal.ofReal ‖v‖ :=
  ((lemma1_injectivityRadius_one_pi hab).1.2 Φ hΦ).2.1 v hv hvn

end LemmaOne

/-! ### Section 3.1 (Proposition 1): Cubic tangent-projection approximation error -/

section PropositionOne

/-- **Proposition 1**: On $H = (L^2(\Omega))^K$, let $\phi \in S_K$ and let
$U \subseteq \{v \in T_\phi S_K \mid \|v\|_H < \pi\}$. Assuming
`FiniteDimStiefelInjectivityRadiusHypothesis K`, there exists $C > 0$ such that for every
$v \in U$ and $y = \exp_\phi(v)$, $\|v - P_\phi(y - \phi)\|_H \le C \|y - \phi\|_H^3$. -/
theorem prop1_cubic_tangentProj_error_of_hypothesis {Ω : Set ℝ} {K : ℕ}
    (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K)
    {ϕ : QuasimatrixSpace Ω K} (hϕ : ϕ ∈ stiefelSet (L2Space Ω) K)
    {U : Set (QuasimatrixSpace Ω K)}
    (hU : U ⊆ {v ∈ tangentSubmodule (L2Space Ω) K ϕ | ‖v‖ < Real.pi}) :
    ∃ C > 0, ∀ v ∈ U,
      let y := hilbertStiefelExp ϕ v
      ‖v - tangentProjCLM ϕ (y - ϕ)‖ ≤ C * ‖y - ϕ‖ ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := cubic_tangentProj_error_of_hypothesis hfin hϕ
  refine ⟨C, hC, fun v hv ↦ ?_⟩
  obtain ⟨hv_tan, hv_lt⟩ := hU hv
  exact hbound v hv_tan hv_lt

/-- Image-set formulation of Proposition 1: for every
$y \in W = \exp_\phi(U)$, there is a unique $v \in U$ with $y = \exp_\phi(v)$ and
$\|v - P_\phi(y - \phi)\|_H \le C \|y - \phi\|_H^3$. -/
theorem prop1_cubic_tangentProj_error_image_of_hypothesis {Ω : Set ℝ} {K : ℕ}
    (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K)
    {ϕ : QuasimatrixSpace Ω K} (hϕ : ϕ ∈ stiefelSet (L2Space Ω) K)
    {U : Set (QuasimatrixSpace Ω K)}
    (hU : U ⊆ {v ∈ tangentSubmodule (L2Space Ω) K ϕ | ‖v‖ < Real.pi}) :
    ∃ C > 0, ∀ y ∈ hilbertStiefelExp ϕ '' U,
      ∃! v ∈ U, hilbertStiefelExp ϕ v = y ∧
        ‖v - tangentProjCLM ϕ (y - ϕ)‖ ≤ C * ‖y - ϕ‖ ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := prop1_cubic_tangentProj_error_of_hypothesis hfin hϕ hU
  refine ⟨C, hC, ?_⟩
  rintro y ⟨v, hvU, rfl⟩
  refine ⟨v, ⟨hvU, rfl, hbound v hvU⟩, ?_⟩
  rintro w ⟨hwU, hweq, _⟩
  obtain ⟨hv_tan, hv_lt⟩ := hU hvU
  obtain ⟨hw_tan, hw_lt⟩ := hU hwU
  exact exp_injOn_ball_pi_of_hypothesis hfin hϕ hw_tan hv_tan hw_lt hv_lt hweq

/-- Unconditional rank-$1$ specialization of Proposition 1 on $(L^2(\Omega))^1$. -/
theorem prop1_cubic_tangentProj_error_one {Ω : Set ℝ}
    {ϕ : QuasimatrixSpace Ω 1} (hϕ : ϕ ∈ stiefelSet (L2Space Ω) 1)
    {U : Set (QuasimatrixSpace Ω 1)}
    (hU : U ⊆ {v ∈ tangentSubmodule (L2Space Ω) 1 ϕ | ‖v‖ < Real.pi}) :
    ∃ C > 0, ∀ v ∈ U,
      let y := hilbertStiefelExp ϕ v
      ‖v - tangentProjCLM ϕ (y - ϕ)‖ ≤ C * ‖y - ϕ‖ ^ 3 := by
  obtain ⟨C, hC, hbound⟩ := cubic_tangentProj_error_one hϕ
  refine ⟨C, hC, fun v hv ↦ ?_⟩
  obtain ⟨hv_tan, hv_lt⟩ := hU hv
  exact hbound v hv_tan hv_lt

/-- Unconditional rank-$1$ image-set formulation of Proposition 1 on $(L^2(\Omega))^1$: for every
$y \in W = \exp_\phi(U)$, there is a unique $v \in U$ with $y = \exp_\phi(v)$ and
$\|v - P_\phi(y - \phi)\|_H \le C \|y - \phi\|_H^3$. -/
theorem prop1_cubic_tangentProj_error_image_one {Ω : Set ℝ}
    {ϕ : QuasimatrixSpace Ω 1} (hϕ : ϕ ∈ stiefelSet (L2Space Ω) 1)
    {U : Set (QuasimatrixSpace Ω 1)}
    (hU : U ⊆ {v ∈ tangentSubmodule (L2Space Ω) 1 ϕ | ‖v‖ < Real.pi}) :
    ∃ C > 0, ∀ y ∈ hilbertStiefelExp ϕ '' U,
      ∃! v ∈ U, hilbertStiefelExp ϕ v = y ∧
        ‖v - tangentProjCLM ϕ (y - ϕ)‖ ≤ C * ‖y - ϕ‖ ^ 3 :=
  prop1_cubic_tangentProj_error_image_of_hypothesis
    finiteDimStiefelInjectivityRadiusHypothesis_one hϕ hU

end PropositionOne

/-! ### Section 3.2 (Proposition 2): Quadratic error for a $C^2$ retraction -/

section PropositionTwo

/-- Any basepoint $x$ with a kinematic tangent vector $\eta \in T_x M$ necessarily lies in $M$. -/
theorem mem_of_mem_tangentSpaceOfSlice {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {M : Set H} {x η : H} (hη : η ∈ tangentSpaceOfSlice M x) :
    x ∈ M := by
  rcases hη with ⟨γ, _, hγM, hγ0, _⟩
  exact hγ0 ▸ hγM.self_of_nhds

/-- Existence of a positive second-derivative quadratic constant $L > 0$ for any map $R(x, \cdot)$
on a real normed space (`main.tex:593–595`). -/
theorem prop2_exists_secondDeriv_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : H → H → H) (x : H) :
    ∃ L > 0, ∀ η : H, ‖fderiv ℝ (fderiv ℝ (R x)) 0 η η‖ ≤ L * ‖η‖ ^ 2 :=
  exists_secondDeriv_zero_bound (R x)

/-- **Proposition 2**: For a $C^2$ retraction $R : H \times H \to H$ around
$x$ on $M \subset H$ satisfying $R(x, 0) = x$, $DR(x, 0)[\eta] = \eta$, and
$\|D^2 R(x, 0)[\eta, \eta]\|_H \le L \|\eta\|_H^2$ ($L > 0$) on $B_\varepsilon(0) \cap T_x M$,
for every $\eta \in T_x M$ with $\|\eta\|_H < \varepsilon$ there exists $\delta > 0$ (such that
$\|t\eta\|_H < \varepsilon$ for $|t| < \delta$) obeying
$\|R(x, t\eta) - (x + t\eta)\|_H \le L t^2 \|\eta\|_H^2$ for all $|t| < \delta$. -/
theorem prop2_quadratic_retraction_error {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Set H} {R : H → H → H} {x : H} {ε L : ℝ}
    (hε : 0 < ε) (hL : 0 < L)
    (hR : ContDiffOn ℝ 2 (R x) (Metric.ball 0 ε)) (hR0 : R x 0 = x)
    (hDR : ∀ η ∈ tangentSpaceOfSlice M x, fderiv ℝ (R x) 0 η = η)
    (hD2R : ∀ η ∈ tangentSpaceOfSlice M x,
      ‖η‖ < ε → ‖fderiv ℝ (fderiv ℝ (R x)) 0 η η‖ ≤ L * ‖η‖ ^ 2)
    {η : H} (hηT : η ∈ tangentSpaceOfSlice M x) (hη : ‖η‖ < ε) :
    ∃ δ > 0, (∀ t : ℝ, |t| < δ → ‖t • η‖ < ε) ∧
      ∀ t : ℝ, |t| < δ → ‖R x (t • η) - (x + t • η)‖ ≤ L * t ^ 2 * ‖η‖ ^ 2 :=
  quadratic_retraction_error hε hR hR0 hη (hDR η hηT) hL (hD2R η hηT hη)

/-- Intrinsic Hilbert-submanifold form of Proposition 2 (`main.tex:585, 984`): for an embedded
Hilbert submanifold $M \subset H$ (`IsEmbeddedHilbertSubmanifold M`) and $x \in M$, the slice
chart identifies $T_x M$ with a closed linear subspace $T \le H$. If $R(x, \cdot)$ is $C^2$ on
$B_\varepsilon(0) \subset T$ with $R(x, 0) = x$ and $D(R(x, \cdot)|_T)(0)[\eta] = \eta$, then
there exists $L > 0$ such that every $\eta \in T_x M$ with $\|\eta\|_H < \varepsilon$ satisfies
the quadratic retraction estimate along $t\eta$ for $|t| < \delta$. -/
theorem prop2_quadratic_retraction_error_of_submanifold {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {M : Set H} (hM : IsEmbeddedHilbertSubmanifold M)
    {x : H} (hx : x ∈ M) {R : H → H → H} {ε : ℝ} (hε : 0 < ε)
    (hR_sub : ∀ (T : Submodule ℝ H), (T : Set H) = tangentSpaceOfSlice M x →
      ContDiffOn ℝ 2 (fun v : T ↦ R x (v : H)) (Metric.ball 0 ε) ∧
        (∀ η : T, fderiv ℝ (fun v : T ↦ R x (v : H)) 0 η = (η : H)))
    (hR0 : R x 0 = x) :
    ∃ L > 0, ∀ η ∈ tangentSpaceOfSlice M x, ‖η‖ < ε →
      ∃ δ > 0, (∀ t : ℝ, |t| < δ → ‖t • η‖ < ε) ∧
        ∀ t : ℝ, |t| < δ → ‖R x (t • η) - (x + t • η)‖ ≤ L * t ^ 2 * ‖η‖ ^ 2 := by
  obtain ⟨T, φ, hT, hxsrc, hx0, hφ_sm, hφ_inv, hslice, hfderiv⟩ := hM x hx
  have htan : tangentSpaceOfSlice M x = (T : Set H) :=
    tangentSpaceOfSlice_eq_of_sliceChart hT hxsrc hx0 hφ_sm hφ_inv hslice hfderiv
  obtain ⟨hRT_sm, hRT_deriv⟩ := hR_sub T htan.symm
  let R_T : T → H := fun v ↦ R x (v : H)
  let L : ℝ := max ‖fderiv ℝ (fderiv ℝ R_T) (0 : T)‖ 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD2 : ∀ η : T, ‖fderiv ℝ (fderiv ℝ R_T) 0 η η‖ ≤ L * ‖η‖ ^ 2 := fun η ↦ by
    have hstep1 : ‖fderiv ℝ (fderiv ℝ R_T) 0 η η‖ ≤ ‖fderiv ℝ (fderiv ℝ R_T) 0 η‖ * ‖η‖ :=
      (fderiv ℝ (fderiv ℝ R_T) 0 η).le_opNorm η
    have hstep2 : ‖fderiv ℝ (fderiv ℝ R_T) 0 η‖ ≤ L * ‖η‖ :=
      ((fderiv ℝ (fderiv ℝ R_T) 0).le_opNorm η).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg η))
    calc ‖fderiv ℝ (fderiv ℝ R_T) 0 η η‖
        ≤ ‖fderiv ℝ (fderiv ℝ R_T) 0 η‖ * ‖η‖ := hstep1
      _ ≤ (L * ‖η‖) * ‖η‖ := mul_le_mul_of_nonneg_right hstep2 (norm_nonneg η)
      _ = L * ‖η‖ ^ 2 := by ring
  refine ⟨L, hL, fun η hηT hη ↦ ?_⟩
  let ηT : T := ⟨η, by change η ∈ (T : Set H); rw [← htan]; exact hηT⟩
  have hR0T : R_T 0 = x := hR0
  let φ₁ : ℝ → H := fun s ↦ fderiv ℝ R_T (s • ηT) ηT - (ηT : H)
  let φ : ℝ → H := fun s ↦ R_T (s • ηT) - (x + (s • ηT : H))
  have hcont_d2 : ContinuousAt (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ R_T) (s • ηT) ηT ηT) 0 := by
    have hball0 : (0 : T) ∈ Metric.ball (0 : T) ε := Metric.mem_ball_self hε
    have hsm0 : ContDiffAt ℝ 2 R_T 0 := hRT_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hball0)
    have hd2_cont : ContinuousAt (fun v : T ↦ fderiv ℝ (fderiv ℝ R_T) v) 0 :=
      ((hsm0.fderiv_right (m := 1) (by norm_num)).fderiv_right
        (m := 0) (by norm_num)).continuousAt
    have happly : ContinuousAt (fun v : T ↦ fderiv ℝ (fderiv ℝ R_T) v ηT ηT) 0 :=
      (ContinuousLinearMap.apply ℝ H ηT).continuous.continuousAt.comp
        ((ContinuousLinearMap.apply ℝ (T →L[ℝ] H) ηT).continuous.continuousAt.comp hd2_cont)
    have hray_cont : ContinuousAt (fun s : ℝ ↦ s • ηT) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have happly0 : ContinuousAt (fun v : T ↦ fderiv ℝ (fderiv ℝ R_T) v ηT ηT) ((0 : ℝ) • ηT) := by
      rw [zero_smul]
      exact happly
    exact ContinuousAt.comp (g := fun v : T ↦ fderiv ℝ (fderiv ℝ R_T) v ηT ηT) happly0 hray_cont
  have hε0 : 0 < (L / 2) * ‖ηT‖ ^ 2 ∨ ηT = 0 := by
    by_cases h0 : ηT = 0
    · exact Or.inr h0
    · exact Or.inl (mul_pos (half_pos hL) (sq_pos_of_pos (norm_pos_iff.mpr h0)))
  rcases hε0 with hslack_pos | hηT0
  · obtain ⟨δ₀, hδ₀_pos, hosc⟩ := Metric.continuousAt_iff.mp hcont_d2 _ hslack_pos
    have hε_div : ∃ δ₁ > 0, ∀ t : ℝ, |t| < δ₁ → ‖t • η‖ < ε := by
      refine ⟨ε / max ‖η‖ 1, div_pos hε (lt_of_lt_of_le zero_lt_one (le_max_right _ _)),
        fun t ht ↦ ?_⟩
      rw [norm_smul, Real.norm_eq_abs]
      calc |t| * ‖η‖ ≤ |t| * max ‖η‖ 1 := mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg t)
        _ < (ε / max ‖η‖ 1) * max ‖η‖ 1 :=
            mul_lt_mul_of_pos_right ht (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
        _ = ε := div_mul_cancel₀ _ (lt_of_lt_of_le zero_lt_one (le_max_right _ _)).ne'
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := hε_div
    refine ⟨min δ₀ δ₁, lt_min hδ₀_pos hδ₁_pos,
      fun t ht ↦ hδ₁_ball t (lt_of_lt_of_le ht (min_le_right _ _)), fun t ht ↦ ?_⟩
    have ht0 : |t| < δ₀ := lt_of_lt_of_le ht (min_le_left _ _)
    have ht1 : |t| < δ₁ := lt_of_lt_of_le ht (min_le_right _ _)
    have hderivs : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt φ₁ (fderiv ℝ (fderiv ℝ R_T) (s • ηT) ηT ηT) s ∧
          HasDerivAt φ (φ₁ s) s ∧
          ‖fderiv ℝ (fderiv ℝ R_T) (s • ηT) ηT ηT - fderiv ℝ (fderiv ℝ R_T) 0 ηT ηT‖ ≤
            (L / 2) * ‖ηT‖ ^ 2 := fun s hs ↦ by
      have hs_abs : |s| ≤ |t| := by
        rcases Set.mem_uIcc.mp hs with ⟨hs0, hst⟩ | ⟨hst, hs0⟩
        · rw [abs_of_nonneg hs0, abs_of_nonneg (hs0.trans hst)]; exact hst
        · rw [abs_of_nonpos hs0, abs_of_nonpos (hst.trans hs0)]; linarith
      have hs_ball : s • ηT ∈ Metric.ball (0 : T) ε := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hδ₁_ball s (lt_of_le_of_lt hs_abs ht1)
      have hRs : ContDiffAt ℝ 2 R_T (s • ηT) :=
        hRT_sm.contDiffAt (Metric.isOpen_ball.mem_nhds hs_ball)
      have hray : HasDerivAt (fun u : ℝ ↦ u • ηT) ηT s := by
        simpa using (hasDerivAt_id s).smul_const ηT
      have hray_H : HasDerivAt (fun u : ℝ ↦ ((u • ηT : T) : H)) (ηT : H) s :=
        T.subtypeL.hasFDerivAt.comp_hasDerivAt s hray
      have hR_diff : DifferentiableAt ℝ R_T (s • ηT) := hRs.differentiableAt (by norm_num)
      have hR_fderiv : HasFDerivAt R_T (fderiv ℝ R_T (s • ηT)) (s • ηT) := hR_diff.hasFDerivAt
      have hR_line : HasDerivAt (fun u : ℝ ↦ R_T (u • ηT)) (fderiv ℝ R_T (s • ηT) ηT) s := by
        simpa [Function.comp_def] using (hR_fderiv.comp s hray.hasFDerivAt).hasDerivAt
      have hDR_diff : DifferentiableAt ℝ (fderiv ℝ R_T) (s • ηT) :=
        (hRs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
      have hDR_line : HasDerivAt (fun u : ℝ ↦ fderiv ℝ R_T (u • ηT) ηT)
          (fderiv ℝ (fderiv ℝ R_T) (s • ηT) ηT ηT) s :=
        (ContinuousLinearMap.apply ℝ H ηT).hasFDerivAt.comp_hasDerivAt s
          (hDR_diff.hasFDerivAt.comp_hasDerivAt s hray)
      have hosc_s := hosc (by simpa [Real.dist_eq] using lt_of_le_of_lt hs_abs ht0)
      rw [dist_eq_norm, zero_smul] at hosc_s
      exact ⟨hDR_line.sub_const _, hR_line.sub (hray_H.const_add x), hosc_s.le⟩
    let v₂ : H := fderiv ℝ (fderiv ℝ R_T) 0 ηT ηT
    let ψ₁ : ℝ → H := fun s ↦ fderiv ℝ R_T (s • ηT) ηT - (ηT : H) - s • v₂
    let ψ : ℝ → H := fun s ↦ R_T (s • ηT) - (x + (s • ηT : H)) - (s ^ 2 / 2 : ℝ) • v₂
    have hψ₁0 : ψ₁ 0 = 0 := by
      dsimp only [ψ₁]
      rw [zero_smul, hRT_deriv ηT, zero_smul, sub_self, sub_zero]
    have hψ0 : ψ 0 = 0 := by simp [ψ, hR0T]
    have hψ_derivs : ∀ s ∈ Set.uIcc 0 t,
        HasDerivAt ψ₁ (fderiv ℝ (fderiv ℝ R_T) (s • ηT) ηT ηT - v₂) s ∧
          HasDerivAt ψ (ψ₁ s) s := fun s hs ↦ by
      have hv₂_ray : HasDerivAt (fun u : ℝ ↦ u • v₂) v₂ s := by
        simpa using (hasDerivAt_id s).smul_const v₂
      have hsq_d : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2 : ℝ) • v₂) (s • v₂) s := by
        have hsc : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
          convert ((hasDerivAt_pow 2 s).div_const 2) using 1; ring
        exact hsc.smul_const v₂
      exact ⟨(hderivs s hs).1.sub hv₂_ray, (hderivs s hs).2.1.sub hsq_d⟩
    have hψ₁_le : ∀ s ∈ Set.uIcc 0 t, ‖ψ₁ s‖ ≤ ((L / 2) * ‖ηT‖ ^ 2) * |t| := fun s hs ↦ by
      have hsub : Set.uIcc 0 s ⊆ Set.uIcc 0 t := Set.uIcc_subset_uIcc Set.left_mem_uIcc hs
      have hs_abs : |s| ≤ |t| := by
        rcases Set.mem_uIcc.mp hs with ⟨hs0, hst⟩ | ⟨hst, hs0⟩
        · rw [abs_of_nonneg hs0, abs_of_nonneg (hs0.trans hst)]; exact hst
        · rw [abs_of_nonpos hs0, abs_of_nonpos (hst.trans hs0)]; linarith
      have hconv : Convex ℝ (Set.uIcc (0 : ℝ) s) := convex_Icc (min 0 s) (max 0 s)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ₁) (f' := fun u ↦ fderiv ℝ (fderiv ℝ R_T) (u • ηT) ηT ηT - v₂)
        (s := Set.uIcc 0 s) (C := (L / 2) * ‖ηT‖ ^ 2)
        (fun u hu ↦ (hψ_derivs u (hsub hu)).1.hasDerivWithinAt)
        (fun u hu ↦ (hderivs u (hsub hu)).2.2)
        hconv Set.left_mem_uIcc Set.right_mem_uIcc
      rw [hψ₁0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left hs_abs (by positivity))
    have hψ_le : ‖ψ t‖ ≤ (L / 2) * t ^ 2 * ‖η‖ ^ 2 := by
      have hconv : Convex ℝ (Set.uIcc (0 : ℝ) t) := convex_Icc (min 0 t) (max 0 t)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := ψ) (f' := ψ₁) (s := Set.uIcc 0 t) (C := ((L / 2) * ‖ηT‖ ^ 2) * |t|)
        (fun s hs ↦ (hψ_derivs s hs).2.hasDerivWithinAt) hψ₁_le
        hconv Set.left_mem_uIcc Set.right_mem_uIcc
      rw [hψ0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
      have hmul : ((L / 2) * ‖ηT‖ ^ 2) * |t| * |t| = (L / 2) * t ^ 2 * ‖η‖ ^ 2 := by
        calc ((L / 2) * ‖ηT‖ ^ 2) * |t| * |t|
            = (L / 2) * (|t| * |t|) * ‖η‖ ^ 2 := by change ((L / 2) * ‖η‖ ^ 2) * |t| * |t| = _; ring
          _ = (L / 2) * t ^ 2 * ‖η‖ ^ 2 := by rw [← sq, sq_abs]
      exact hmvt.trans_eq hmul
    have hdecomp : R x (t • η) - (x + t • η) = ψ t + (t ^ 2 / 2 : ℝ) • v₂ := by
      simp [ψ, R_T, ηT]
    rw [hdecomp]
    have hv₂_norm : ‖(t ^ 2 / 2 : ℝ) • v₂‖ ≤ (L / 2) * t ^ 2 * ‖η‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      calc (t ^ 2 / 2) * ‖v₂‖ ≤ (t ^ 2 / 2) * (L * ‖ηT‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hD2 ηT) (by positivity)
        _ = (L / 2) * t ^ 2 * ‖η‖ ^ 2 := by change (t ^ 2 / 2) * (L * ‖η‖ ^ 2) = _; ring
    calc ‖ψ t + (t ^ 2 / 2 : ℝ) • v₂‖
        ≤ ‖ψ t‖ + ‖(t ^ 2 / 2 : ℝ) • v₂‖ := norm_add_le _ _
      _ ≤ (L / 2) * t ^ 2 * ‖η‖ ^ 2 + (L / 2) * t ^ 2 * ‖η‖ ^ 2 := add_le_add hψ_le hv₂_norm
      _ = L * t ^ 2 * ‖η‖ ^ 2 := by ring
  · have hη0 : η = 0 := congrArg Subtype.val hηT0
    refine ⟨1, one_pos, fun t _ ↦ by simpa [hη0] using hε, fun t _ ↦ ?_⟩
    simp [hη0, hR0]

end PropositionTwo

/-! ### Section 3.2 (Lemma 2): Smoothness and quadratic error of the Gram–Schmidt retraction -/

section LemmaTwo

/-- Exact equivalence between the paper's open domain
$U = \{\phi \in (L^2(\Omega))^K : \|\phi_i\|_H > 0\text{ and }\{\phi_1,\dots,\phi_K\}
\text{ linearly independent}\}$ (`main.tex:632, 1055`) and `HilbertStiefel.fullRankSet`. -/
theorem lemma2_fullRankSet_eq (Ω : Set ℝ) (K : ℕ) :
    {ϕ : QuasimatrixSpace Ω K |
        (∀ i : Fin K, 0 < ‖ϕ i‖) ∧ LinearIndependent ℝ (⇑ϕ)} =
      fullRankSet (L2Space Ω) K := by
  ext ϕ
  refine ⟨fun h ↦ mem_fullRankSet_iff.mpr h.2, fun h ↦ ?_⟩
  exact ⟨fun i ↦ norm_col_pos_of_mem_fullRankSet h i, mem_fullRankSet_iff.mp h⟩

/-- **Lemma 2 (openness)**: The full-rank set
`HilbertStiefel.fullRankSet (L2Space Ω) K` is open in $(L^2(\Omega))^K$. -/
theorem lemma2_isOpen_fullRankSet (Ω : Set ℝ) (K : ℕ) :
    IsOpen (fullRankSet (L2Space Ω) K) :=
  isOpen_fullRankSet

/-- **Lemma 2 (smoothness)**: The Gram–Schmidt map `qfMap` is smooth
($C^\omega$, hence $C^\infty$) on `fullRankSet (L2Space Ω) K`. -/
theorem lemma2_qf_contDiffOn (Ω : Set ℝ) (K : ℕ) :
    ContDiffOn ℝ ⊤ (qfMap (E := L2Space Ω) (K := K)) (fullRankSet (L2Space Ω) K) :=
  contDiffOn_qfMap

/-- Target property of `qfMap`: for every $\phi \in \mathrm{fullRankSet}$, `qfMap ϕ` lies on
the Hilbert–Stiefel manifold $S_K(L^2(\Omega))$. -/
theorem lemma2_qf_mem_stiefelSet {Ω : Set ℝ} {K : ℕ} {ϕ : QuasimatrixSpace Ω K}
    (hϕ : ϕ ∈ fullRankSet (L2Space Ω) K) :
    qfMap ϕ ∈ stiefelSet (L2Space Ω) K :=
  qfMap_mem_stiefelSet hϕ

/-- Recursive Gram–Schmidt characterization (`main.tex:617–625`): on
`fullRankSet (L2Space Ω) K`, each column $q_j = (\mathrm{qfMap}\;\phi)_j$ equals
$p_j / \|p_j\|$, where $p_j = \phi_j - \sum_{i < j} \langle q_i, \phi_j \rangle q_i$. -/
theorem lemma2_qf_recursive {Ω : Set ℝ} {K : ℕ} {ϕ : QuasimatrixSpace Ω K}
    (hϕ : ϕ ∈ fullRankSet (L2Space Ω) K) (j : Fin K) :
    let p_j := ϕ j - ∑ i ∈ Finset.Iio j, ⟪qfMap ϕ i, ϕ j⟫_ℝ • qfMap ϕ i
    0 < ‖p_j‖ ∧ qfMap ϕ j = ‖p_j‖⁻¹ • p_j := by
  dsimp only
  have hgs_eq :
      InnerProductSpace.gramSchmidt ℝ (⇑ϕ) j =
        ϕ j - ∑ i ∈ Finset.Iio j, ⟪qfMap ϕ i, ϕ j⟫_ℝ • qfMap ϕ i := by
    have hdef :
        InnerProductSpace.gramSchmidt ℝ (⇑ϕ) j =
          ϕ j - ∑ i ∈ Finset.Iio j,
            (⟪InnerProductSpace.gramSchmidt ℝ (⇑ϕ) i, ϕ j⟫_ℝ /
              ‖InnerProductSpace.gramSchmidt ℝ (⇑ϕ) i‖ ^ 2) •
              InnerProductSpace.gramSchmidt ℝ (⇑ϕ) i :=
      eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' (𝕜 := ℝ) (⇑ϕ) j).symm
    rw [hdef]
    refine congrArg (ϕ j - ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [qfMap_apply, InnerProductSpace.gramSchmidtNormed, real_inner_smul_left, smul_smul]
    congr 1
    set nrm : ℝ := ‖InnerProductSpace.gramSchmidt ℝ (⇑ϕ) i‖
    change ⟪InnerProductSpace.gramSchmidt ℝ (⇑ϕ) i, ϕ j⟫_ℝ / nrm ^ 2 =
      nrm⁻¹ * ⟪InnerProductSpace.gramSchmidt ℝ (⇑ϕ) i, ϕ j⟫_ℝ * nrm⁻¹
    ring
  have hpos : 0 < ‖ϕ j - ∑ i ∈ Finset.Iio j, ⟪qfMap ϕ i, ϕ j⟫_ℝ • qfMap ϕ i‖ := by
    rw [← hgs_eq, ← qfRMatrix_diag]
    exact qfRMatrix_diag_pos hϕ j
  have hq : qfMap ϕ j = ‖ϕ j - ∑ i ∈ Finset.Iio j, ⟪qfMap ϕ i, ϕ j⟫_ℝ • qfMap ϕ i‖⁻¹ •
      (ϕ j - ∑ i ∈ Finset.Iio j, ⟪qfMap ϕ i, ϕ j⟫_ℝ • qfMap ϕ i) := by
    rw [qfMap_apply, InnerProductSpace.gramSchmidtNormed, hgs_eq]
    rfl
  exact ⟨hpos, hq⟩

/-- **Lemma 2 + Proposition 2 consequence** (`main.tex:605–636`): for every frame
$\phi \in S_K(L^2(\Omega))$, `qfRetraction ϕ` maps $T_\phi S_K$ into $S_K$, is smooth at every
tangent vector, satisfies `qfRetraction ϕ 0 = ϕ` and $D(\mathrm{qfRetraction}\;\phi)(0)[\eta]
= \eta$, and obeys a ball-uniform quadratic error bound on $T_\phi S_K$. -/
theorem lemma2_qf_retraction_quadratic_error {Ω : Set ℝ} {K : ℕ}
    {ϕ : QuasimatrixSpace Ω K} (hϕ : ϕ ∈ stiefelSet (L2Space Ω) K) :
    (∀ η ∈ tangentSubmodule (L2Space Ω) K ϕ, qfRetraction ϕ η ∈ stiefelSet (L2Space Ω) K) ∧
      (∀ η ∈ tangentSubmodule (L2Space Ω) K ϕ, ContDiffAt ℝ ⊤ (qfRetraction ϕ) η) ∧
      qfRetraction ϕ 0 = ϕ ∧
      (∀ η ∈ tangentSubmodule (L2Space Ω) K ϕ, fderiv ℝ (qfRetraction ϕ) 0 η = η) ∧
      (∃ r > 0, ∃ C > 0, ∀ η ∈ tangentSubmodule (L2Space Ω) K ϕ, ‖η‖ < r →
        ‖qfRetraction ϕ η - (ϕ + η)‖ ≤ C * ‖η‖ ^ 2) :=
  ⟨fun _ hη ↦ qfRetraction_mem_stiefelSet hϕ hη,
    fun _ hη ↦ contDiffAt_qfRetraction_tangent hϕ hη,
    qfRetraction_zero hϕ,
    fun _ hη ↦ fderiv_qfRetraction_zero_apply hϕ hη,
    exists_qfRetraction_quadratic_error hϕ⟩

/-- Directional retraction error for `qfRetraction` derived directly via Proposition 2
(`prop2_quadratic_retraction_error`) on the Hilbert submanifold $S_K(L^2(\Omega))$. -/
theorem lemma2_qf_retraction_directional_error {Ω : Set ℝ} {K : ℕ}
    {ϕ : QuasimatrixSpace Ω K} (hϕ : ϕ ∈ stiefelSet (L2Space Ω) K) :
    ∃ (ε L : ℝ), 0 < ε ∧ 0 < L ∧
      ∀ η ∈ tangentSubmodule (L2Space Ω) K ϕ, ‖η‖ < ε →
        ∃ δ > 0, (∀ t : ℝ, |t| < δ → ‖t • η‖ < ε) ∧
          ∀ t : ℝ, |t| < δ → ‖qfRetraction ϕ (t • η) - (ϕ + t • η)‖ ≤ L * t ^ 2 * ‖η‖ ^ 2 := by
  have hopen : IsOpen ((fun v : QuasimatrixSpace Ω K ↦ ϕ + v) ⁻¹' fullRankSet (L2Space Ω) K) :=
    isOpen_fullRankSet.preimage (continuous_const.add continuous_id)
  have h0mem : (0 : QuasimatrixSpace Ω K) ∈
      (fun v : QuasimatrixSpace Ω K ↦ ϕ + v) ⁻¹' fullRankSet (L2Space Ω) K := by
    simpa using stiefelSet_subset_fullRankSet hϕ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 h0mem
  have hsmooth : ContDiffOn ℝ 2 (qfRetraction ϕ) (Metric.ball 0 ε) :=
    fun v hv ↦ (contDiffAt_qfRetraction (hball hv)).contDiffWithinAt
  obtain ⟨L, hL, hD2⟩ := prop2_exists_secondDeriv_bound qfRetraction ϕ
  have htan := tangentSpaceOfSlice_stiefelSet hϕ
  refine ⟨ε, L, hε, hL, fun η hη hη_lt ↦ ?_⟩
  have hw_tan : ∀ w : QuasimatrixSpace Ω K,
      w ∈ tangentSpaceOfSlice (stiefelSet (L2Space Ω) K) ϕ →
        w ∈ tangentSubmodule (L2Space Ω) K ϕ := fun w hw ↦ by
    change w ∈ (tangentSubmodule (L2Space Ω) K ϕ : Set (QuasimatrixSpace Ω K))
    rw [← htan]
    exact hw
  have hη_slice : η ∈ tangentSpaceOfSlice (stiefelSet (L2Space Ω) K) ϕ := by
    rw [htan]
    exact hη
  exact prop2_quadratic_retraction_error (M := stiefelSet (L2Space Ω) K) hε hL hsmooth
    (qfRetraction_zero hϕ) (fun w hw ↦ fderiv_qfRetraction_zero_apply hϕ (hw_tan w hw))
    (fun w _ _ ↦ hD2 w) hη_slice hη_lt

end LemmaTwo

/-! ### Section 3.3: Vector-valued Lagrange error & combined interpolation error bounds -/

section CombinedError

private lemma lagrange_remainder_eq_nodal_smul_dividedDiffVec
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}
    (θ : Fin (n + 1) → ℝ) {θ_star : ℝ}
    (hne : ∀ i : Fin (n + 1), θ_star ≠ θ i) (Γ : ℝ → F) :
    Γ θ_star - ∑ i : Fin (n + 1), (Lagrange.basis Finset.univ θ i).eval θ_star • Γ (θ i) =
      (∏ j : Fin (n + 1), (θ_star - θ j)) •
        Lagrange.dividedDiffVec (Fin.cons θ_star θ) Γ := by
  let x : Fin (n + 2) → ℝ := Fin.cons θ_star θ
  let ω : ℝ := ∏ j : Fin (n + 1), (θ_star - θ j)
  have hω_ne : ω ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hne j)
  have hω_eq : ω = (Lagrange.nodal Finset.univ θ).eval θ_star := by
    rw [Lagrange.eval_nodal]
  have h0_prod :
      ∏ l ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, (x 0 - x l)⁻¹ = ω⁻¹ := by
    have hbij :
        ∏ l ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, (x 0 - x l)⁻¹ =
          ∏ j : Fin (n + 1), (θ_star - θ j)⁻¹ := by
      refine (Finset.prod_bij (fun (j : Fin (n + 1)) _ ↦ j.succ)
        (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun l hl ↦ ?_) (fun j _ ↦ rfl)).symm
      obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp hl).1
      exact ⟨j, Finset.mem_univ _, rfl⟩
    rw [hbij, Finset.prod_inv_distrib]
  have hi_prod : ∀ i : Fin (n + 1),
      ∏ l ∈ (Finset.univ : Finset (Fin (n + 2))).erase i.succ, (x i.succ - x l)⁻¹ =
        (θ i - θ_star)⁻¹ * Lagrange.nodalWeight Finset.univ θ i := fun i ↦ by
    have h0_mem : (0 : Fin (n + 2)) ∈ (Finset.univ : Finset (Fin (n + 2))).erase i.succ :=
      Finset.mem_erase.mpr ⟨(Fin.succ_ne_zero i).symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ h0_mem]
    congr 1
    rw [Lagrange.nodalWeight]
    refine (Finset.prod_bij (fun (j : Fin (n + 1)) _ ↦ j.succ)
      (fun j hj ↦ Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j,
        Finset.mem_erase.mpr ⟨Fin.succ_inj.not.mpr (Finset.mem_erase.mp hj).1,
          Finset.mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Fin.succ_inj.mp h) (fun l hl ↦ ?_) (fun _ _ ↦ rfl)).symm
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero (Finset.mem_erase.mp hl).1
    exact ⟨j, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1 (congrArg Fin.succ h),
        Finset.mem_univ _⟩, rfl⟩
  have hdd_sum :
      Lagrange.dividedDiffVec (Fin.cons θ_star θ) Γ =
        ((∏ l ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, (x 0 - x l)⁻¹) • Γ (x 0) +
          ∑ i : Fin (n + 1),
            (∏ l ∈ (Finset.univ : Finset (Fin (n + 2))).erase i.succ, (x i.succ - x l)⁻¹) •
              Γ (x i.succ)) := by
    rw [Lagrange.dividedDiffVec_apply, Fin.sum_univ_succ]
  have hterm0 :
      ω • ((∏ l ∈ (Finset.univ : Finset (Fin (n + 2))).erase 0, (x 0 - x l)⁻¹) • Γ (x 0)) =
        Γ θ_star := by
    rw [h0_prod, smul_smul, mul_inv_cancel₀ hω_ne, one_smul]; rfl
  have htermi :
      ω • (∑ i : Fin (n + 1),
        (∏ l ∈ (Finset.univ : Finset (Fin (n + 2))).erase i.succ, (x i.succ - x l)⁻¹) •
          Γ (x i.succ)) =
        - ∑ i : Fin (n + 1), (Lagrange.basis Finset.univ θ i).eval θ_star • Γ (θ i) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hi_prod i, smul_smul, show x i.succ = θ i from rfl]
    have hcoeff :
        ω * ((θ i - θ_star)⁻¹ * Lagrange.nodalWeight Finset.univ θ i) =
          -(Lagrange.basis Finset.univ θ i).eval θ_star := by
      rw [Lagrange.eval_basis_not_at_node (Finset.mem_univ i) (hne i), ← hω_eq,
        show θ i - θ_star = -(θ_star - θ i) by ring, inv_neg]
      ring
    rw [hcoeff, neg_smul]
  rw [hdd_sum, smul_add, hterm0, htermi, sub_eq_add_neg]

/-- **Vector-valued Lagrange polynomial interpolation error bound** (`main.tex:639`): for
distinct nodes $\theta : \mathrm{Fin}(n+1) \to \mathbb{R}$, target $\theta_* \in U$, step bound
$\max_i |\theta_* - \theta_i| \le h$, and $\Gamma \in C^{n+1}(U, F)$ on a convex open set
$U \subseteq \mathbb{R}$ with $\sup_{t \in \mathrm{conv}\{\theta_*, \theta_0, \dots, \theta_n\}}
\|\Gamma^{(n+1)}(t)\| \le M$,
$$\|\Gamma(\theta_*) - \sum_{i=0}^n L_i(\theta_*) \Gamma(\theta_i)\| \le
\frac{M}{(n+1)!}\, h^{n+1}.$$ -/
theorem lagrangeInterpVec_error_bound
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n : ℕ} {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {Γ : ℝ → F} (hΓ : ContDiffOn ℝ (n + 1 : ℕ) Γ U)
    {θ : Fin (n + 1) → ℝ} (hθ : Function.Injective θ) (hθU : ∀ i, θ i ∈ U)
    {θ_star : ℝ} (hθ_starU : θ_star ∈ U)
    {h M : ℝ} (hstep : ∀ i : Fin (n + 1), |θ_star - θ i| ≤ h)
    (hM : ∀ t ∈ convexHull ℝ (Set.range (Fin.cons θ_star θ)),
      ‖iteratedDeriv (n + 1) Γ t‖ ≤ M) :
    ‖Γ θ_star - ∑ i : Fin (n + 1),
        (Lagrange.basis Finset.univ θ i).eval θ_star • Γ (θ i)‖ ≤
      (M / ((n + 1).factorial : ℝ)) * h ^ (n + 1) := by
  have hh : 0 ≤ h := (abs_nonneg _).trans (hstep 0)
  have hM_nonneg : 0 ≤ M := by
    have hmem0 : θ_star ∈ convexHull ℝ (Set.range (Fin.cons θ_star θ)) :=
      subset_convexHull ℝ _ ⟨0, rfl⟩
    exact (norm_nonneg _).trans (hM θ_star hmem0)
  by_cases hnode : ∃ i : Fin (n + 1), θ_star = θ i
  · obtain ⟨i₀, rfl⟩ := hnode
    have hsum :
        ∑ i : Fin (n + 1), (Lagrange.basis Finset.univ θ i).eval (θ i₀) • Γ (θ i) =
          Γ (θ i₀) := by
      rw [Finset.sum_eq_single i₀]
      · rw [Lagrange.eval_basis_self hθ.injOn (Finset.mem_univ i₀), one_smul]
      · intro i _ hi
        rw [Lagrange.eval_basis_of_ne hi (Finset.mem_univ i₀), zero_smul]
      · intro hi0; exact absurd (Finset.mem_univ i₀) hi0
    rw [hsum, sub_self, norm_zero]
    positivity
  · push Not at hnode
    let x : Fin (n + 2) → ℝ := Fin.cons θ_star θ
    have hx_inj : Function.Injective x := by
      intro a b hab
      induction a using Fin.cases with
      | zero =>
        induction b using Fin.cases with
        | zero => rfl
        | succ j => exact absurd hab (hnode j)
      | succ i =>
        induction b using Fin.cases with
        | zero => exact absurd hab.symm (hnode i)
        | succ j => exact congrArg Fin.succ (hθ hab)
    have hxU : ∀ k : Fin (n + 2), x k ∈ U := Fin.cases hθ_starU hθU
    have hrem := lagrange_remainder_eq_nodal_smul_dividedDiffVec θ hnode Γ
    have hhg : Lagrange.dividedDiffVec x Γ = Lagrange.hermiteGenocchi (n + 1) Γ x :=
      Lagrange.dividedDiffVec_eq_hermiteGenocchi hU_open hU_conv hΓ hxU hx_inj
    have hnorm_hg : ‖Lagrange.hermiteGenocchi (n + 1) Γ x‖ ≤ M / ((n + 1).factorial : ℝ) :=
      Lagrange.norm_hermiteGenocchi_le hM
    have hnorm_ω : |∏ j : Fin (n + 1), (θ_star - θ j)| ≤ h ^ (n + 1) := by
      rw [Finset.abs_prod]
      have hprod_le : ∀ s : Finset (Fin (n + 1)),
          ∏ j ∈ s, |θ_star - θ j| ≤ ∏ _j ∈ s, h := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (hstep a) ih
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (abs_nonneg _ |>.trans (hstep a))
      exact (hprod_le Finset.univ).trans_eq (by simp)
    rw [hrem, hhg, norm_smul, Real.norm_eq_abs]
    calc |∏ j : Fin (n + 1), (θ_star - θ j)| * ‖Lagrange.hermiteGenocchi (n + 1) Γ x‖
        ≤ h ^ (n + 1) * (M / ((n + 1).factorial : ℝ)) :=
          mul_le_mul hnorm_ω hnorm_hg (norm_nonneg _) (pow_nonneg hh _)
      _ = (M / ((n + 1).factorial : ℝ)) * h ^ (n + 1) := mul_comm _ _

/-- **Combined triangle-inequality error assembly on $(L^2(\Omega))^K$** (`main.tex:638–640`):
around any basepoint $U_0 \in S_K(L^2(\Omega))$, there exist a retraction radius $r_{\mathrm{ret}}
> 0$ and constant $C_{\mathrm{ret}} > 0$ such that whenever a smooth tangent-space curve
$\Gamma_{\mathrm{true}}$ has nodal interpolant $\Gamma_* \in B(0, r_{\mathrm{ret}})$ and
$v_{\mathrm{target}} = U_{\mathrm{target}} - U_0$, the retracted error
$\|\mathrm{qfRetraction}(U_0, \Gamma_*) - U_{\mathrm{target}}\|_H$ is bounded by the sum of the
quadratic retraction error, the $\mathcal{O}(h^{n+1})$ Lagrange interpolation error, and the
target approximation error $\|\Gamma_{\mathrm{true}}(\theta_*) - v_{\mathrm{target}}\|_H$. -/
theorem combined_interpolation_error_bound {Ω : Set ℝ} {K : ℕ}
    {U_0 : QuasimatrixSpace Ω K} (hU0 : U_0 ∈ stiefelSet (L2Space Ω) K) :
    ∃ r_ret > 0, ∃ C_ret > 0,
      ∀ {n : ℕ} {U : Set ℝ} (_hU_open : IsOpen U) (_hU_conv : Convex ℝ U)
        {Γ_true : ℝ → QuasimatrixSpace Ω K} (_hΓ : ContDiffOn ℝ (n + 1 : ℕ) Γ_true U)
        {θ : Fin (n + 1) → ℝ} (_hθ : Function.Injective θ) (_hθU : ∀ i, θ i ∈ U)
        (_hΓ_tan : ∀ i : Fin (n + 1), Γ_true (θ i) ∈ tangentSubmodule (L2Space Ω) K U_0)
        {θ_star : ℝ} (_hθ_starU : θ_star ∈ U)
        {h M_deriv : ℝ} (_hstep : ∀ i : Fin (n + 1), |θ_star - θ i| ≤ h)
        (_hM : ∀ t ∈ convexHull ℝ (Set.range (Fin.cons θ_star θ)),
          ‖iteratedDeriv (n + 1) Γ_true t‖ ≤ M_deriv)
        (U_target : QuasimatrixSpace Ω K),
        let Γ_star := ∑ i : Fin (n + 1),
          (Lagrange.basis Finset.univ θ i).eval θ_star • Γ_true (θ i)
        let v_target := U_target - U_0
        ‖Γ_star‖ < r_ret →
          ‖qfRetraction U_0 Γ_star - U_target‖ ≤
            C_ret * ‖Γ_star‖ ^ 2 + (M_deriv / ((n + 1).factorial : ℝ)) * h ^ (n + 1) +
              ‖Γ_true θ_star - v_target‖ := by
  obtain ⟨r_ret, hr_ret, C_ret, hC_ret, hret⟩ := exists_qfRetraction_quadratic_error hU0
  refine ⟨r_ret, hr_ret, C_ret, hC_ret, ?_⟩
  intro n U hU_open hU_conv Γ_true hΓ θ hθ hθU hΓ_tan θ_star hθ_starU h M_deriv hstep hM
    U_target Γ_star v_target hΓ_lt
  have hΓ_star_tan : Γ_star ∈ tangentSubmodule (L2Space Ω) K U_0 :=
    (tangentSubmodule (L2Space Ω) K U_0).sum_mem fun i _ ↦
      (tangentSubmodule (L2Space Ω) K U_0).smul_mem _ (hΓ_tan i)
  have h1 : ‖qfRetraction U_0 Γ_star - (U_0 + Γ_star)‖ ≤ C_ret * ‖Γ_star‖ ^ 2 :=
    hret Γ_star hΓ_star_tan hΓ_lt
  have h2 : ‖Γ_true θ_star - Γ_star‖ ≤ (M_deriv / ((n + 1).factorial : ℝ)) * h ^ (n + 1) :=
    lagrangeInterpVec_error_bound hU_open hU_conv hΓ hθ hθU hθ_starU hstep hM
  have hsplit : qfRetraction U_0 Γ_star - U_target =
      (qfRetraction U_0 Γ_star - (U_0 + Γ_star)) + (-(Γ_true θ_star - Γ_star)) +
        (Γ_true θ_star - (U_target - U_0)) := by
    abel
  have htri1 :
      ‖(qfRetraction U_0 Γ_star - (U_0 + Γ_star)) + (-(Γ_true θ_star - Γ_star)) +
          (Γ_true θ_star - (U_target - U_0))‖ ≤
        ‖(qfRetraction U_0 Γ_star - (U_0 + Γ_star)) + (-(Γ_true θ_star - Γ_star))‖ +
          ‖Γ_true θ_star - (U_target - U_0)‖ := norm_add_le _ _
  have htri2 :
      ‖(qfRetraction U_0 Γ_star - (U_0 + Γ_star)) + (-(Γ_true θ_star - Γ_star))‖ ≤
        ‖qfRetraction U_0 Γ_star - (U_0 + Γ_star)‖ + ‖-(Γ_true θ_star - Γ_star)‖ :=
    norm_add_le _ _
  rw [norm_neg] at htri2
  rw [hsplit]
  change _ ≤ _ + _ + ‖Γ_true θ_star - (U_target - U_0)‖
  linarith

/-- **Full end-to-end Algorithm 2 error bound** (`main.tex:638–640`): combining Proposition 1
(cubic projection error at the sample nodes), `lagrangeInterpVec_error_bound`
($\mathcal{O}(h^{n+1})$ Lagrange error), Lemma 2 + Proposition 2 (quadratic `qfRetraction` error),
and the second-order geodesic deviation $\|\exp_{U_0}(v_{\mathrm{target}}) - (U_0 +
v_{\mathrm{target}})\|_H \le C_{\exp} \|v_{\mathrm{target}}\|_H^2$. -/
theorem combined_algorithm2_error_bound_of_hypothesis {Ω : Set ℝ} {K : ℕ}
    (hfin : FiniteDimStiefelInjectivityRadiusHypothesis K)
    {U_0 : QuasimatrixSpace Ω K} (hU0 : U_0 ∈ stiefelSet (L2Space Ω) K) :
    ∃ (r_ret C_ret r_exp C_exp C_proj : ℝ),
      0 < r_ret ∧ 0 < C_ret ∧ 0 < r_exp ∧ 0 < C_exp ∧ 0 < C_proj ∧
      ∀ {n : ℕ} {U : Set ℝ} (_hU_open : IsOpen U) (_hU_conv : Convex ℝ U)
        {Γ_true : ℝ → QuasimatrixSpace Ω K} (_hΓ : ContDiffOn ℝ (n + 1 : ℕ) Γ_true U)
        {θ : Fin (n + 1) → ℝ} (_hθ : Function.Injective θ) (_hθU : ∀ i, θ i ∈ U)
        (_hΓ_tan : ∀ i : Fin (n + 1), Γ_true (θ i) ∈ tangentSubmodule (L2Space Ω) K U_0)
        (_hΓ_rad : ∀ i : Fin (n + 1), ‖Γ_true (θ i)‖ < Real.pi)
        {θ_star : ℝ} (_hθ_starU : θ_star ∈ U)
        {h M_deriv : ℝ} (_hstep : ∀ i : Fin (n + 1), |θ_star - θ i| ≤ h)
        (_hM : ∀ t ∈ convexHull ℝ (Set.range (Fin.cons θ_star θ)),
          ‖iteratedDeriv (n + 1) Γ_true t‖ ≤ M_deriv)
        {v_target : QuasimatrixSpace Ω K}
        (_hv_tan : v_target ∈ tangentSubmodule (L2Space Ω) K U_0),
        let U_nodes := fun i ↦ hilbertStiefelExp U_0 (Γ_true (θ i))
        let Γ_proj := fun i ↦ tangentProjCLM U_0 (U_nodes i - U_0)
        let Γ_star := ∑ i : Fin (n + 1), (Lagrange.basis Finset.univ θ i).eval θ_star • Γ_proj i
        let U_target := hilbertStiefelExp U_0 v_target
        ‖Γ_star‖ < r_ret → ‖v_target‖ < r_exp →
          ‖qfRetraction U_0 Γ_star - U_target‖ ≤
            C_ret * ‖Γ_star‖ ^ 2 +
            C_proj * ∑ i : Fin (n + 1),
              |(Lagrange.basis Finset.univ θ i).eval θ_star| * ‖U_nodes i - U_0‖ ^ 3 +
            (M_deriv / ((n + 1).factorial : ℝ)) * h ^ (n + 1) +
            ‖Γ_true θ_star - v_target‖ +
            C_exp * ‖v_target‖ ^ 2 := by
  obtain ⟨r_ret, hr_ret, C_ret, hC_ret, hret⟩ := exists_qfRetraction_quadratic_error hU0
  obtain ⟨r_exp, hr_exp, _, C_exp, hC_exp, hexp_quad⟩ :=
    uniform_quadratic_retraction_error_on_ball (H := QuasimatrixSpace Ω K)
      (R := hilbertStiefelExp U_0) (x := U_0) one_pos
      (contDiff_hilbertStiefelExp_right U_0).contDiffOn (hilbertStiefelExp_zero U_0)
  obtain ⟨C_proj, hC_proj, hproj⟩ := cubic_tangentProj_error_of_hypothesis hfin hU0
  refine ⟨r_ret, C_ret, r_exp, C_exp, C_proj, hr_ret, hC_ret, hr_exp, hC_exp, hC_proj, ?_⟩
  intro n U hU_open hU_conv Γ_true hΓ θ hθ hθU hΓ_tan hΓ_rad θ_star hθ_starU h M_deriv hstep hM
    v_target _ U_nodes Γ_proj Γ_star U_target hΓ_lt hv_lt
  let Γ_interp := ∑ i : Fin (n + 1),
    (Lagrange.basis Finset.univ θ i).eval θ_star • Γ_true (θ i)
  have hΓ_star_tan : Γ_star ∈ tangentSubmodule (L2Space Ω) K U_0 :=
    (tangentSubmodule (L2Space Ω) K U_0).sum_mem fun i _ ↦
      (tangentSubmodule (L2Space Ω) K U_0).smul_mem _ (tangentProjCLM_mem hU0 _)
  have h1 : ‖qfRetraction U_0 Γ_star - (U_0 + Γ_star)‖ ≤ C_ret * ‖Γ_star‖ ^ 2 :=
    hret Γ_star hΓ_star_tan hΓ_lt
  have h2 : ‖Γ_star - Γ_interp‖ ≤
      C_proj * ∑ i : Fin (n + 1),
        |(Lagrange.basis Finset.univ θ i).eval θ_star| * ‖U_nodes i - U_0‖ ^ 3 := by
    have hdiff : Γ_star - Γ_interp =
        ∑ i : Fin (n + 1),
          (Lagrange.basis Finset.univ θ i).eval θ_star • (Γ_proj i - Γ_true (θ i)) := by
      simp only [Γ_star, Γ_interp, ← Finset.sum_sub_distrib, smul_sub]
    rw [hdiff, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [norm_sub_rev]
    exact hproj (Γ_true (θ i)) (hΓ_tan i) (hΓ_rad i)
  have h3 : ‖Γ_interp - Γ_true θ_star‖ ≤
      (M_deriv / ((n + 1).factorial : ℝ)) * h ^ (n + 1) := by
    rw [norm_sub_rev]
    exact lagrangeInterpVec_error_bound hU_open hU_conv hΓ hθ hθU hθ_starU hstep hM
  have h5 : ‖(U_0 + v_target) - hilbertStiefelExp U_0 v_target‖ ≤ C_exp * ‖v_target‖ ^ 2 := by
    rw [norm_sub_rev]
    refine hexp_quad v_target (by simpa [Metric.mem_ball] using hv_lt) ?_
    rw [fderiv_hilbertStiefelExp_zero, ContinuousLinearMap.id_apply]
  have hsplit : qfRetraction U_0 Γ_star - hilbertStiefelExp U_0 v_target =
      (qfRetraction U_0 Γ_star - (U_0 + Γ_star)) + (Γ_star - Γ_interp) +
        (Γ_interp - Γ_true θ_star) + (Γ_true θ_star - v_target) +
        ((U_0 + v_target) - hilbertStiefelExp U_0 v_target) := by
    abel
  have ht1 := norm_add_le
    ((qfRetraction U_0 Γ_star - (U_0 + Γ_star)) + (Γ_star - Γ_interp) +
      (Γ_interp - Γ_true θ_star) + (Γ_true θ_star - v_target))
    ((U_0 + v_target) - hilbertStiefelExp U_0 v_target)
  have ht2 := norm_add_le
    ((qfRetraction U_0 Γ_star - (U_0 + Γ_star)) + (Γ_star - Γ_interp) +
      (Γ_interp - Γ_true θ_star))
    (Γ_true θ_star - v_target)
  have ht3 := norm_add_le
    ((qfRetraction U_0 Γ_star - (U_0 + Γ_star)) + (Γ_star - Γ_interp))
    (Γ_interp - Γ_true θ_star)
  have ht4 := norm_add_le (qfRetraction U_0 Γ_star - (U_0 + Γ_star)) (Γ_star - Γ_interp)
  rw [hsplit]
  linarith

/-- Unconditional rank-$1$ specialization of `combined_algorithm2_error_bound_of_hypothesis` on
$S_1(L^2(\Omega))$. -/
theorem combined_algorithm2_error_bound_one {Ω : Set ℝ}
    {U_0 : QuasimatrixSpace Ω 1} (hU0 : U_0 ∈ stiefelSet (L2Space Ω) 1) :
    ∃ (r_ret C_ret r_exp C_exp C_proj : ℝ),
      0 < r_ret ∧ 0 < C_ret ∧ 0 < r_exp ∧ 0 < C_exp ∧ 0 < C_proj ∧
      ∀ {n : ℕ} {U : Set ℝ} (_hU_open : IsOpen U) (_hU_conv : Convex ℝ U)
        {Γ_true : ℝ → QuasimatrixSpace Ω 1} (_hΓ : ContDiffOn ℝ (n + 1 : ℕ) Γ_true U)
        {θ : Fin (n + 1) → ℝ} (_hθ : Function.Injective θ) (_hθU : ∀ i, θ i ∈ U)
        (_hΓ_tan : ∀ i : Fin (n + 1), Γ_true (θ i) ∈ tangentSubmodule (L2Space Ω) 1 U_0)
        (_hΓ_rad : ∀ i : Fin (n + 1), ‖Γ_true (θ i)‖ < Real.pi)
        {θ_star : ℝ} (_hθ_starU : θ_star ∈ U)
        {h M_deriv : ℝ} (_hstep : ∀ i : Fin (n + 1), |θ_star - θ i| ≤ h)
        (_hM : ∀ t ∈ convexHull ℝ (Set.range (Fin.cons θ_star θ)),
          ‖iteratedDeriv (n + 1) Γ_true t‖ ≤ M_deriv)
        {v_target : QuasimatrixSpace Ω 1}
        (_hv_tan : v_target ∈ tangentSubmodule (L2Space Ω) 1 U_0),
        let U_nodes := fun i ↦ hilbertStiefelExp U_0 (Γ_true (θ i))
        let Γ_proj := fun i ↦ tangentProjCLM U_0 (U_nodes i - U_0)
        let Γ_star := ∑ i : Fin (n + 1), (Lagrange.basis Finset.univ θ i).eval θ_star • Γ_proj i
        let U_target := hilbertStiefelExp U_0 v_target
        ‖Γ_star‖ < r_ret → ‖v_target‖ < r_exp →
          ‖qfRetraction U_0 Γ_star - U_target‖ ≤
            C_ret * ‖Γ_star‖ ^ 2 +
            C_proj * ∑ i : Fin (n + 1),
              |(Lagrange.basis Finset.univ θ i).eval θ_star| * ‖U_nodes i - U_0‖ ^ 3 +
            (M_deriv / ((n + 1).factorial : ℝ)) * h ^ (n + 1) +
            ‖Γ_true θ_star - v_target‖ +
            C_exp * ‖v_target‖ ^ 2 :=
  combined_algorithm2_error_bound_of_hypothesis
    finiteDimStiefelInjectivityRadiusHypothesis_one hU0

end CombinedError

/-! ### Joint Intended-Domain Non-Vacuity on $L^2([0, 1])^K$ -/

section NonVacuity

private noncomputable def unitSubIoo (N : ℕ) (j : Fin N) : Set ℝ :=
  Set.Ioo ((j : ℝ) / N) (((j : ℝ) + 1) / N)

private lemma unitSubIoo_subset_Icc {N : ℕ} (hN : 0 < N) (j : Fin N) :
    unitSubIoo N j ⊆ Set.Icc (0 : ℝ) 1 := by
  intro x hx
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hj_le : (j : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  refine ⟨le_trans (div_nonneg (Nat.cast_nonneg j.1) hNr.le) hx.1.le, ?_⟩
  exact hx.2.le.trans ((div_le_one hNr).mpr hj_le)

private lemma measure_unitSubIoo_ne_top {N : ℕ} (hN : 0 < N) (j : Fin N) :
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)) (unitSubIoo N j) ≠ ⊤ := by
  have hsub := unitSubIoo_subset_Icc hN j
  dsimp only [unitSubIoo] at hsub ⊢
  rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
  exact ENNReal.ofReal_ne_top

private lemma measureReal_unitSubIoo_eq {N : ℕ} (hN : 0 < N) (j : Fin N) :
    (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real (unitSubIoo N j) = 1 / (N : ℝ) := by
  have hsub := unitSubIoo_subset_Icc hN j
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  dsimp only [unitSubIoo] at hsub ⊢
  rw [Measure.real_def, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub,
    Real.volume_Ioo, show ((j : ℝ) + 1) / N - (j : ℝ) / N = 1 / N by ring,
    ENNReal.toReal_ofReal (by positivity)]

private lemma unitSubIoo_inter_eq_empty {N : ℕ} (hN : 0 < N) {i j : Fin N} (hij : i ≠ j) :
    unitSubIoo N i ∩ unitSubIoo N j = ∅ := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hxi hxj
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have hle : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hdiv : ((i : ℝ) + 1) / N ≤ (j : ℝ) / N := div_le_div_of_nonneg_right hle hNr.le
    linarith [hxi.2, hxj.1]
  · have hle : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hdiv : ((j : ℝ) + 1) / N ≤ (i : ℝ) / N := div_le_div_of_nonneg_right hle hNr.le
    linarith [hxj.2, hxi.1]

private noncomputable def unitPartitionVec {N : ℕ} (hN : 0 < N) (j : Fin N) :
    L2Space (Set.Icc (0 : ℝ) 1) :=
  Real.sqrt (N : ℝ) •
    MeasureTheory.indicatorConstLp 2 (s := unitSubIoo N j) measurableSet_Ioo
      (measure_unitSubIoo_ne_top hN j) (1 : ℝ)

private lemma orthonormal_unitPartitionVec {N : ℕ} (hN : 0 < N) :
    Orthonormal ℝ (unitPartitionVec hN) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hinner :
      ⟪MeasureTheory.indicatorConstLp 2 (s := unitSubIoo N i) measurableSet_Ioo
          (measure_unitSubIoo_ne_top hN i) (1 : ℝ),
        MeasureTheory.indicatorConstLp 2 (s := unitSubIoo N j) measurableSet_Ioo
          (measure_unitSubIoo_ne_top hN j) (1 : ℝ)⟫_ℝ =
        (MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)).real
          (unitSubIoo N i ∩ unitSubIoo N j) :=
    MeasureTheory.L2.real_inner_indicatorConstLp_one_indicatorConstLp_one
      measurableSet_Ioo measurableSet_Ioo
      (measure_unitSubIoo_ne_top hN i) (measure_unitSubIoo_ne_top hN j)
  rw [unitPartitionVec, unitPartitionVec, real_inner_smul_left, real_inner_smul_right, hinner]
  split_ifs with hij
  · subst hij
    have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    rw [Set.inter_self, measureReal_unitSubIoo_eq hN i, ← mul_assoc,
      Real.mul_self_sqrt hNr.le, mul_one_div_cancel hNr.ne']
  · rw [unitSubIoo_inter_eq_empty hN hij, measureReal_empty, mul_zero, mul_zero]

private noncomputable def orthoFrameOnIcc (K : ℕ) :
    QuasimatrixSpace (Set.Icc (0 : ℝ) 1) K :=
  WithLp.toLp 2 fun k : Fin K ↦ unitPartitionVec (Nat.succ_pos K) k.castSucc

private noncomputable def unitTangentOnIcc {K : ℕ} (hK : 1 ≤ K) :
    QuasimatrixSpace (Set.Icc (0 : ℝ) 1) K :=
  WithLp.toLp 2 fun k : Fin K ↦
    if k = ⟨0, hK⟩ then unitPartitionVec (Nat.succ_pos K) (Fin.last K) else 0

private lemma orthoFrameOnIcc_mem (K : ℕ) :
    orthoFrameOnIcc K ∈ stiefelSet (L2Space (Set.Icc (0 : ℝ) 1)) K := by
  rw [mem_stiefelSet_iff_orthonormal]
  exact (orthonormal_unitPartitionVec (Nat.succ_pos K)).comp Fin.castSucc
    (Fin.castSucc_injective K)

private lemma unitTangentOnIcc_mem {K : ℕ} (hK : 1 ≤ K) :
    unitTangentOnIcc hK ∈
      tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) K (orthoFrameOnIcc K) := by
  rw [mem_tangentSubmodule_iff]
  have horth := orthonormal_iff_ite.mp (orthonormal_unitPartitionVec (Nat.succ_pos K))
  have h0 : outerProd (orthoFrameOnIcc K) (unitTangentOnIcc hK) = 0 := by
    ext i j
    simp only [outerProd_apply, orthoFrameOnIcc, unitTangentOnIcc, Matrix.zero_apply]
    split_ifs with hj
    · rw [horth i.castSucc (Fin.last K), ite_eq_right_iff]
      intro heq
      exact absurd heq (Fin.castSucc_lt_last i).ne
    · exact inner_zero_right _
  have h1 : outerProd (unitTangentOnIcc hK) (orthoFrameOnIcc K) = 0 := by
    rw [← transpose_outerProd, h0, Matrix.transpose_zero]
  rw [h0, h1, neg_zero]

private lemma norm_unitTangentOnIcc {K : ℕ} (hK : 1 ≤ K) :
    ‖unitTangentOnIcc hK‖ = 1 := by
  have hsq : ‖unitTangentOnIcc hK‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single (⟨0, hK⟩ : Fin K)]
    · simp only [unitTangentOnIcc, ↓reduceIte]
      rw [(orthonormal_unitPartitionVec (Nat.succ_pos K)).norm_eq_one (Fin.last K), one_pow]
    · intro k _ hk; simp [unitTangentOnIcc, hk]
    · intro h0; exact absurd (Finset.mem_univ (⟨0, hK⟩ : Fin K)) h0
  nlinarith [norm_nonneg (unitTangentOnIcc hK)]

/-- **Joint intended-domain non-vacuity ($K = 1$)**: exhibits an explicit non-degenerate
unit frame $\Phi \in S_1(L^2([0, 1]))$, a nonzero unit tangent perturbation
$\eta_0 \in T_\Phi S_1$ with $\|\eta_0\| = 1 < \pi$, and a scaled quadratic tangent curve
$\Gamma(t) = t^2 \eta_0$ on $L^2([0, 1])^1$ jointly satisfying Lemma 1, Proposition 1,
Lemma 2, `lagrangeInterpVec_error_bound`, and `combined_interpolation_error_bound`
unconditionally under standard Lean axioms. -/
theorem intended_domain_nonvacuity_rank_one :
    ∃ (Φ η₀ : QuasimatrixSpace (Set.Icc (0 : ℝ) 1) 1),
      Φ ∈ stiefelSet (L2Space (Set.Icc (0 : ℝ) 1)) 1 ∧
      η₀ ∈ tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 1 Φ ∧
      ‖η₀‖ = 1 ∧ ‖η₀‖ < Real.pi ∧
      hilbertStiefelExp Φ η₀ ≠ Φ ∧
      IsInjectivityRadius (L2Space (Set.Icc (0 : ℝ) 1)) 1 Real.pi ∧
      ∃ (r_ret C_ret C_proj : ℝ), 0 < r_ret ∧ 0 < C_ret ∧ 0 < C_proj ∧
        let t := min (r_ret / 2) 1
        let η := t • η₀
        0 < ‖η‖ ∧ ‖η‖ < r_ret ∧ ‖η‖ < Real.pi ∧
        η ∈ tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 1 Φ ∧
        Φ + η ∈ fullRankSet (L2Space (Set.Icc (0 : ℝ) 1)) 1 ∧
        qfRetraction Φ η ∈ stiefelSet (L2Space (Set.Icc (0 : ℝ) 1)) 1 ∧
        ‖qfRetraction Φ η - (Φ + η)‖ ≤ C_ret * ‖η‖ ^ 2 ∧
        ‖η - tangentProjCLM Φ (hilbertStiefelExp Φ η - Φ)‖ ≤
          C_proj * ‖hilbertStiefelExp Φ η - Φ‖ ^ 3 ∧
        let Γ : ℝ → QuasimatrixSpace (Set.Icc (0 : ℝ) 1) 1 := fun s ↦ (s ^ 2) • η₀
        let θ : Fin 2 → ℝ := ![0, t]
        let Γ_star := ∑ i : Fin 2, (Lagrange.basis Finset.univ θ i).eval (t / 2) • Γ (θ i)
        ‖Γ (t / 2) - Γ_star‖ ≤ (2 / ((2 : ℕ).factorial : ℝ)) * (t / 2) ^ 2 := by
  let Φ := orthoFrameOnIcc 1
  let η₀ := unitTangentOnIcc (K := 1) le_rfl
  have hΦ : Φ ∈ stiefelSet (L2Space (Set.Icc (0 : ℝ) 1)) 1 := orthoFrameOnIcc_mem 1
  have hη₀ : η₀ ∈ tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 1 Φ :=
    unitTangentOnIcc_mem le_rfl
  have hnorm0 : ‖η₀‖ = 1 := norm_unitTangentOnIcc le_rfl
  have hpi0 : ‖η₀‖ < Real.pi := by rw [hnorm0]; exact lt_of_lt_of_le one_lt_two Real.two_le_pi
  have hinj : IsInjectivityRadius (L2Space (Set.Icc (0 : ℝ) 1)) 1 Real.pi :=
    lemma1_injectivityRadius_one_pi zero_lt_one
  have hexp_ne0 : hilbertStiefelExp Φ η₀ ≠ Φ := by
    intro heq
    have hdist := lemma1_geodesicDist_eq_norm_one zero_lt_one hΦ hη₀ hpi0
    rw [heq] at hdist
    have h0dist : stiefelDist (L2Space (Set.Icc (0 : ℝ) 1)) 1 Φ Φ = 0 := by
      have htmp := (hinj.1.2 Φ hΦ).2.1 0 (Submodule.zero_mem _) (by simp [Real.pi_pos])
      simpa [hilbertStiefelExp_zero] using htmp
    rw [h0dist] at hdist
    have h0' := ENNReal.ofReal_eq_zero.mp hdist.symm
    linarith
  obtain ⟨_, _, _, _, ⟨r_ret, hr_ret, C_ret, hC_ret, hret⟩⟩ :=
    lemma2_qf_retraction_quadratic_error hΦ
  obtain ⟨C_proj, hC_proj, hproj⟩ := prop1_cubic_tangentProj_error_one hΦ
    (U := {v ∈ tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 1 Φ | ‖v‖ < Real.pi}) Set.Subset.rfl
  refine ⟨Φ, η₀, hΦ, hη₀, hnorm0, hpi0, hexp_ne0, hinj,
    r_ret, C_ret, C_proj, hr_ret, hC_ret, hC_proj, ?_⟩
  dsimp only
  let t : ℝ := min (r_ret / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hr_ret) zero_lt_one
  have ht_le1 : t ≤ 1 := min_le_right _ _
  have ht_lt_r : t < r_ret := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_ret)
  let η : QuasimatrixSpace (Set.Icc (0 : ℝ) 1) 1 := t • η₀
  have hη_norm : ‖η‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hnorm0, mul_one]
  have hη_pos : 0 < ‖η‖ := hη_norm ▸ ht_pos
  have hη_lt_r : ‖η‖ < r_ret := hη_norm ▸ ht_lt_r
  have hη_lt_pi : ‖η‖ < Real.pi := by
    calc ‖η‖ = t := hη_norm
      _ ≤ 1 := ht_le1
      _ < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
  have hη_tan : η ∈ tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 1 Φ :=
    (tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 1 Φ).smul_mem t hη₀
  refine ⟨hη_pos, hη_lt_r, hη_lt_pi, hη_tan,
    add_mem_fullRankSet_of_mem_tangentSubmodule hΦ hη_tan,
    qfRetraction_mem_stiefelSet hΦ hη_tan,
    hret η hη_tan hη_lt_r,
    hproj η ⟨hη_tan, hη_lt_pi⟩, ?_⟩
  let Γ : ℝ → QuasimatrixSpace (Set.Icc (0 : ℝ) 1) 1 := fun s ↦ (s ^ 2) • η₀
  let θ : Fin 2 → ℝ := ![0, t]
  have hΓ_sm : ContDiff ℝ (2 : ℕ) Γ :=
    ((contDiff_id.pow 2).smul contDiff_const).of_le le_top
  have hθ_inj : Function.Injective θ := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [θ, ht_pos.ne, ht_pos.ne']
  have hstep : ∀ i : Fin 2, |t / 2 - θ i| ≤ t / 2 := fun i ↦ by
    fin_cases i
    · have h0 : θ 0 = 0 := rfl
      change |t / 2 - θ 0| ≤ t / 2
      rw [h0, sub_zero, abs_of_pos (half_pos ht_pos)]
    · have h1 : θ 1 = t := rfl
      change |t / 2 - θ 1| ≤ t / 2
      rw [h1, show t / 2 - t = -(t / 2) by ring, abs_neg, abs_of_pos (half_pos ht_pos)]
  have hM : ∀ s ∈ convexHull ℝ (Set.range (Fin.cons (t / 2) θ)),
      ‖iteratedDeriv 2 Γ s‖ ≤ 2 := fun s _ ↦ by
    have hcd : ContDiffAt ℝ 2 (fun u : ℝ ↦ u ^ 2) s := (contDiff_id.pow 2).contDiffAt
    rw [show Γ = (fun u : ℝ ↦ u ^ 2 • η₀) from rfl, iteratedDeriv_smul_const hcd η₀,
      show (fun u : ℝ ↦ u ^ 2) = (· ^ 2) from rfl, iteratedDeriv_pow, Nat.descFactorial_self,
      Nat.factorial_two, Nat.sub_self, pow_zero, mul_one, Nat.cast_ofNat, norm_smul,
      Real.norm_of_nonneg (by norm_num), hnorm0, mul_one]
  exact lagrangeInterpVec_error_bound isOpen_univ convex_univ hΓ_sm.contDiffOn
    hθ_inj (fun _ ↦ Set.mem_univ _) (Set.mem_univ _) hstep hM

/-- **Joint intended-domain non-vacuity ($K = 2$)**: exhibits an explicit non-degenerate
$2$-column orthonormal frame $\Phi \in S_2(L^2([0, 1]))$ and nonzero tangent vector
$\eta_0 \in T_\Phi S_2$ with $\|\eta_0\| = 1 < \pi$ jointly satisfying Lemma 1, Proposition 1
(under `FiniteDimStiefelInjectivityRadiusHypothesis 2`), Lemma 2, and
`combined_interpolation_error_bound` on $L^2([0, 1])^2$. -/
theorem intended_domain_nonvacuity_rank_two
    (hfin : FiniteDimStiefelInjectivityRadiusHypothesis 2) :
    ∃ (Φ η₀ : QuasimatrixSpace (Set.Icc (0 : ℝ) 1) 2),
      Φ ∈ stiefelSet (L2Space (Set.Icc (0 : ℝ) 1)) 2 ∧
      η₀ ∈ tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 2 Φ ∧
      ‖η₀‖ = 1 ∧ ‖η₀‖ < Real.pi ∧
      hilbertStiefelExp Φ η₀ ≠ Φ ∧
      IsInjectivityRadius (L2Space (Set.Icc (0 : ℝ) 1)) 2 Real.pi ∧
      ∃ (r_ret C_ret C_proj : ℝ), 0 < r_ret ∧ 0 < C_ret ∧ 0 < C_proj ∧
        let t := min (r_ret / 2) 1
        let η := t • η₀
        0 < ‖η‖ ∧ ‖η‖ < r_ret ∧ ‖η‖ < Real.pi ∧
        η ∈ tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 2 Φ ∧
        Φ + η ∈ fullRankSet (L2Space (Set.Icc (0 : ℝ) 1)) 2 ∧
        qfRetraction Φ η ∈ stiefelSet (L2Space (Set.Icc (0 : ℝ) 1)) 2 ∧
        ‖qfRetraction Φ η - (Φ + η)‖ ≤ C_ret * ‖η‖ ^ 2 ∧
        ‖η - tangentProjCLM Φ (hilbertStiefelExp Φ η - Φ)‖ ≤
          C_proj * ‖hilbertStiefelExp Φ η - Φ‖ ^ 3 := by
  let Φ := orthoFrameOnIcc 2
  let η₀ := unitTangentOnIcc (K := 2) (by norm_num)
  have hΦ : Φ ∈ stiefelSet (L2Space (Set.Icc (0 : ℝ) 1)) 2 := orthoFrameOnIcc_mem 2
  have hη₀ : η₀ ∈ tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 2 Φ :=
    unitTangentOnIcc_mem (by norm_num)
  have hnorm0 : ‖η₀‖ = 1 := norm_unitTangentOnIcc (by norm_num)
  have hpi0 : ‖η₀‖ < Real.pi := by rw [hnorm0]; exact lt_of_lt_of_le one_lt_two Real.two_le_pi
  have hinj : IsInjectivityRadius (L2Space (Set.Icc (0 : ℝ) 1)) 2 Real.pi :=
    lemma1_injectivityRadius_pi_of_hypothesis zero_lt_one (by norm_num) hfin
  have hexp_ne0 : hilbertStiefelExp Φ η₀ ≠ Φ :=
    hilbertStiefelExp_ne_self_of_pos_of_le_pi_of_hypothesis hfin hΦ hη₀
      (by linarith [hnorm0]) hpi0.le
  obtain ⟨_, _, _, _, ⟨r_ret, hr_ret, C_ret, hC_ret, hret⟩⟩ :=
    lemma2_qf_retraction_quadratic_error hΦ
  obtain ⟨C_proj, hC_proj, hproj⟩ := prop1_cubic_tangentProj_error_of_hypothesis hfin hΦ
    (U := {v ∈ tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 2 Φ | ‖v‖ < Real.pi}) Set.Subset.rfl
  refine ⟨Φ, η₀, hΦ, hη₀, hnorm0, hpi0, hexp_ne0, hinj,
    r_ret, C_ret, C_proj, hr_ret, hC_ret, hC_proj, ?_⟩
  dsimp only
  let t : ℝ := min (r_ret / 2) 1
  have ht_pos : 0 < t := lt_min (half_pos hr_ret) zero_lt_one
  have ht_le1 : t ≤ 1 := min_le_right _ _
  have ht_lt_r : t < r_ret := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_ret)
  let η : QuasimatrixSpace (Set.Icc (0 : ℝ) 1) 2 := t • η₀
  have hη_norm : ‖η‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hnorm0, mul_one]
  have hη_pos : 0 < ‖η‖ := hη_norm ▸ ht_pos
  have hη_lt_r : ‖η‖ < r_ret := hη_norm ▸ ht_lt_r
  have hη_lt_pi : ‖η‖ < Real.pi := by
    calc ‖η‖ = t := hη_norm
      _ ≤ 1 := ht_le1
      _ < Real.pi := lt_of_lt_of_le one_lt_two Real.two_le_pi
  have hη_tan : η ∈ tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 2 Φ :=
    (tangentSubmodule (L2Space (Set.Icc (0 : ℝ) 1)) 2 Φ).smul_mem t hη₀
  exact ⟨hη_pos, hη_lt_r, hη_lt_pi, hη_tan,
    add_mem_fullRankSet_of_mem_tangentSubmodule hΦ hη_tan,
    qfRetraction_mem_stiefelSet hΦ hη_tan,
    hret η hη_tan hη_lt_r,
    hproj η ⟨hη_tan, hη_lt_pi⟩⟩

end NonVacuity

end Papers.arxiv_2501_18715
