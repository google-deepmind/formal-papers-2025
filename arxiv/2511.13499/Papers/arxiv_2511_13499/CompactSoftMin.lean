module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Alan, Bart De Schutter, "Uniform
   Feasibility For Smoothed Backup Control Barrier Functions", arXiv:2511.13499,
   https://arxiv.org/abs/2511.13499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13499.SoftMin
public import Papers.arxiv_2511_13499.ConverseSafety

/-!
# Uniform CBF Thresholds for Soft-Min Barriers on Compact Sets

Formalization of Section III.B (`Compact Sets`, Lemma 1, Theorem 3, Eq. (40), and Remark 4,
`ECC2025.tex` lines 457–632) of Anil Alan and Bart De Schutter, "Uniform Feasibility For Smoothed
Backup Control Barrier Functions" (`arXiv:2511.13499v2`), proved in Lean with standard axioms
(`propext`, `Classical.choice`, `Quot.sound`) by reusing the canonical `Dynamics.*` theory from
`PaperLib.Optimization.Control.SoftMinBarrier`:

1. **Strict invariance from positive zero-level Lie derivatives**:
   `StrictLieBoundaryOnZeroSet`, `regularValue_zero_of_lieDeriv_pos_zeroSet`,
   `strictlyInside_Ioc_of_lieDeriv_pos_zeroSet`, `strictlyInside_of_lieDeriv_pos_zeroSet`, and
   `isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet`.
2. **Uniform smoothing threshold and active/bad-index partition bound**:
   `thetaStarCore`, `thetaStarCompact`, `lieDeriv_softMin_pos_of_partitionBounds`, and
   `lieDeriv_softMin_pos_of_literalBounds`.
3. **Repaired Lemma 1 and Theorem 3**:
   `exists_epsTube_partitionBounds` (repaired Lemma 1), `isCBF_softMin_of_partitionBounds`,
   `isCBF_softMin_of_partitionBounds_openLoop`, `isCBF_softMin_compact` (Theorem 3, closed-loop),
   and `isCBF_softMin_compact_openLoop` (Theorem 3, open-loop control system).
4. **Linear class-$\mathcal{K}$ gain and offline computability**:
   `softMinNegRateBound`, `gammaStarLiteral`, `gammaStarRepaired`, `thetaStarLinear`,
   `isCompact_softMinSet`, `bddAbove_negLieDeriv_softMinSet`, `softMinNegRateBound_nonneg`,
   `neg_lieDeriv_le_softMinNegRateBound`, `sub_log_div_pos_of_gt_thetaStarCompact`,
   `linearCBF_ineq_of_partitionBounds`, `linearCBF_ineq_of_negRate_zero`,
   `linearCBF_ineq_of_one`, `linearCBF_ineq_of_twoMul_threshold`,
   `isCBF_softMin_linear_of_partitionBounds`,
   `isCBF_softMin_linear_of_partitionBounds_openLoop`, and
   `feasible_linear_cbfSafetyFilter_of_partitionBounds`.

## Main declarations

* `Papers.arxiv_2511_13499.StrictLieBoundaryOnZeroSet`,
  `Papers.arxiv_2511_13499.strictlyInside_Ioc_of_lieDeriv_pos_zeroSet`,
  `Papers.arxiv_2511_13499.strictlyInside_of_lieDeriv_pos_zeroSet`,
  `Papers.arxiv_2511_13499.isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet`.
* `Papers.arxiv_2511_13499.thetaStarCore`,
  `Papers.arxiv_2511_13499.thetaStarCompact`,
  `Papers.arxiv_2511_13499.lieDeriv_softMin_pos_of_partitionBounds`.
* `Papers.arxiv_2511_13499.exists_epsTube_partitionBounds`,
  `Papers.arxiv_2511_13499.isCBF_softMin_of_partitionBounds`,
  `Papers.arxiv_2511_13499.isCBF_softMin_of_partitionBounds_openLoop`,
  `Papers.arxiv_2511_13499.isCBF_softMin_compact`,
  `Papers.arxiv_2511_13499.isCBF_softMin_compact_openLoop`.
* `Papers.arxiv_2511_13499.softMinNegRateBound`,
  `Papers.arxiv_2511_13499.gammaStarLiteral`,
  `Papers.arxiv_2511_13499.gammaStarRepaired`,
  `Papers.arxiv_2511_13499.thetaStarLinear`,
  `Papers.arxiv_2511_13499.thetaStarCompact_le_thetaStarLinear`,
  `Papers.arxiv_2511_13499.isCompact_softMinSet`,
  `Papers.arxiv_2511_13499.bddAbove_negLieDeriv_softMinSet`,
  `Papers.arxiv_2511_13499.softMinNegRateBound_nonneg`,
  `Papers.arxiv_2511_13499.neg_lieDeriv_le_softMinNegRateBound`,
  `Papers.arxiv_2511_13499.sub_log_div_pos_of_gt_thetaStarCompact`,
  `Papers.arxiv_2511_13499.linearCBF_ineq_of_partitionBounds`,
  `Papers.arxiv_2511_13499.linearCBF_ineq_of_negRate_zero`,
  `Papers.arxiv_2511_13499.linearCBF_ineq_of_one`,
  `Papers.arxiv_2511_13499.linearCBF_ineq_of_twoMul_threshold`,
  `Papers.arxiv_2511_13499.isCBF_softMin_linear_of_partitionBounds`,
  `Papers.arxiv_2511_13499.isCBF_softMin_linear_of_partitionBounds_openLoop`,
  `Papers.arxiv_2511_13499.feasible_linear_cbfSafetyFilter_of_partitionBounds`.

## Source correspondence

* Source file: `ECC2025.tex` (`arXiv:2511.13499v2`).
* Section III.B (lines 457–633):
  `exists_epsTube_partitionBounds`, `thetaStarCompact`, `isCBF_softMin_compact`,
  `isCBF_softMin_compact_openLoop`, `softMinNegRateBound`, `gammaStarLiteral`,
  `gammaStarRepaired`, `thetaStarLinear`, `linearCBF_ineq_of_partitionBounds`,
  `isCBF_softMin_linear_of_partitionBounds`,
  `isCBF_softMin_linear_of_partitionBounds_openLoop`,
  `feasible_linear_cbfSafetyFilter_of_partitionBounds`.

## Formalization Notes

1. Strict safety (Definition 3, lines 381–388) plus MFCQ yields $L_F h_i(x) \ge 0$ rather than
   $L_F h_i(x) > 0$ on $\partial \hat{\mathcal{S}}$.
2. `T_ε = {x | 0 ≤ ĥ(x) ≤ ε}` shrinks to `{x | ĥ(x) = 0}` rather than `∂ Ŝ`, requiring
   `StrictLieBoundaryOnZeroSet`.
3. At boundary corners where multiple constraints vanish simultaneously,
   $\Lambda = \{(x, j) \mid x \in \partial \hat{\mathcal{S}}, j \in \mathcal{P}(x)\}$ is not
   compact and $\inf_{x \in T_\varepsilon} \min_{j \in \mathcal{P}(x)} \delta_j(x) = 0$.
   Partitioning indices by $L_F h_i(x) \ge r$ versus $L_F h_i(x) < r$ repairs Lemma 1 and
   preserves Theorem 3 verbatim. See `Papers.arxiv_2511_13499.CompactCounterexamples` for the
   corresponding Section III.B counterexamples and `EuclideanSpace ℝ (Fin 2)` joint witness.
4. In Eq. (40) (lines 616–619) and Remark 4 (lines 626–632), the literal gain threshold
   $\gamma^* = L_{\max} / \varepsilon$ can fail at interior points in
   $\tilde{\mathcal{S}}_\theta \setminus T_\varepsilon$ where
   $\tilde{h}_\theta(x) < \varepsilon$ when $N \ge 2$ and $L_{\max} > 0$, because
   $x \notin T_\varepsilon$ only guarantees $\hat{h}(x) > \varepsilon$ and hence
   $\tilde{h}_\theta(x) > \varepsilon - \frac{\log N}{\theta}$. The bound is repaired sharply
   via $\gamma^*_{\mathrm{rep}} = L_{\max} / (\varepsilon - \frac{\log N}{\theta})$
   (`gammaStarRepaired`), with $\gamma^*_{\mathrm{rep}} = L_{\max} / \varepsilon$ when $N = 1$
   (`gammaStarRepaired_eq_literal_of_one`, `linearCBF_ineq_of_one`), any $\gamma > 0$ valid when
   $L_{\max} = 0$ (`linearCBF_ineq_of_negRate_zero`), and $\gamma^*_{\mathrm{rep}} \le 2\gamma^*$
   above `thetaStarLinear` (`linearCBF_ineq_of_twoMul_threshold`).
-/

public section

namespace Papers.arxiv_2511_13499

open Set

/-! ## 1. Strict Invariance from Positive Zero-Level Lie Derivatives -/

section StrictInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Strict positive Lie derivative condition on the zero level set `{x | pointwiseMin h x = 0}`
for every active constraint index. -/
public abbrev StrictLieBoundaryOnZeroSet := @Dynamics.StrictLieBoundaryOnZeroSet

omit [FiniteDimensional ℝ E] in
/-- Defining equality for `StrictLieBoundaryOnZeroSet`. -/
theorem strictLieBoundaryOnZeroSet_def {N : ℕ} [NeZero N] (h : Fin N → E → ℝ) (F : E → E) :
    StrictLieBoundaryOnZeroSet h F =
      (∀ x : E, pointwiseMin h x = 0 → ∀ i ∈ activeSet h x, 0 < lieDeriv (h i) (F x) x) := rfl

omit [FiniteDimensional ℝ E] in
/-- Characterization of `StrictLieBoundaryOnZeroSet`. -/
theorem strictLieBoundaryOnZeroSet_iff {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} {F : E → E} :
    StrictLieBoundaryOnZeroSet h F ↔
      ∀ x : E, pointwiseMin h x = 0 → ∀ i ∈ activeSet h x, 0 < lieDeriv (h i) (F x) x := Iff.rfl

/-- If `lieDeriv g (F x) x > 0` whenever `g x = 0`, then `0` is a regular value of `g`. -/
theorem regularValue_zero_of_lieDeriv_pos_zeroSet {g : E → ℝ} {F : E → E}
    (hpos : ∀ x : E, g x = 0 → 0 < lieDeriv g (F x) x) : RegularValue g 0 := by
  intro x hx hgrad
  have hlt := hpos x hx
  rw [lieDeriv_def, hgrad, inner_zero_left] at hlt
  exact lt_irrefl 0 hlt

omit [FiniteDimensional ℝ E] in
/-- **Local forward strict-interior invariance**: for a `C¹` barrier `g` satisfying
`∀ x, g x = 0 → 0 < lieDeriv g (F x) x`, any local forward ODE solution
`ODE.IsLocalForwardODESol F univ x₀ T x` starting in `safeSet g` satisfies `0 < g (x t)` for
all `t ∈ Ioc 0 T`. -/
theorem strictlyInside_Ioc_of_lieDeriv_pos_zeroSet {g : E → ℝ} {F : E → E}
    (hg : ContDiff ℝ 1 g) (hpos : ∀ x : E, g x = 0 → 0 < lieDeriv g (F x) x)
    {x : ℝ → E} {x₀ : E} {T : ℝ} (hx₀ : x₀ ∈ safeSet g)
    (hx_sol : ODE.IsLocalForwardODESol F univ x₀ T x) :
    ∀ t ∈ Ioc 0 T, 0 < g (x t) :=
  Dynamics.strictlyInside_Ioc_of_lieDeriv_pos_zeroSet hg hpos hx₀ hx_sol

/-- **Trajectory strict-interior invariance**: if `g` is `C¹` and `lieDeriv g (F x) x > 0`
whenever `g x = 0`, then every global forward ODE solution starting in `safeSet g` enters and
remains in `interior (safeSet g)` for all `t > 0`. -/
theorem strictlyInside_of_lieDeriv_pos_zeroSet {g : E → ℝ} {F : E → E}
    (hg : ContDiff ℝ 1 g) (hpos : ∀ x : E, g x = 0 → 0 < lieDeriv g (F x) x)
    {x : ℝ → E} {x₀ : E} (hx₀ : x₀ ∈ safeSet g)
    (hx_sol : ODE.IsGlobalForwardODESol F univ x₀ x) :
    ∀ t > (0 : ℝ), x t ∈ interior (safeSet g) :=
  Dynamics.strictlyInside_of_lieDeriv_pos_zeroSet hg hpos hx₀ hx_sol

/-- **Strict safety on compact barrier sets**: if `F` is locally Lipschitz, `g` is `C¹`,
`safeSet g` is compact, and `lieDeriv g (F x) x > 0` whenever `g x = 0`, then `F` is strictly
safe with respect to `safeSet g`. -/
theorem isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet {g : E → ℝ} {F : E → E}
    (hF : LocallyLipschitz F) (hg : ContDiff ℝ 1 g) (hcomp : IsCompact (safeSet g))
    (hpos : ∀ x : E, g x = 0 → 0 < lieDeriv g (F x) x) :
    IsStrictlySafe F (safeSet g) :=
  Dynamics.isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet hF hg hcomp hpos

end StrictInvariance

/-! ## 2. Uniform Smoothing Threshold, Repaired Lemma 1, and Theorem 3 -/

section CompactThreshold

/-- Core uniform smoothing threshold
$\theta^*_{\mathrm{core}} = \frac{1}{d} \log \frac{N(r + M)}{r}$ (`ECC2025.tex`, Eq. (39)). -/
public noncomputable abbrev thetaStarCore := @Dynamics.thetaStarCore

/-- Defining equality for `thetaStarCore`. -/
theorem thetaStarCore_def (N : ℕ) (r M d : ℝ) :
    thetaStarCore N r M d = (1 / d) * Real.log (((N : ℝ) * (r + M)) / r) :=
  Dynamics.thetaStarCore_def N r M d

/-- Positivity of `thetaStarCore` when `1 ≤ N` and `r, M, d > 0`. -/
theorem thetaStarCore_pos {N : ℕ} (hN : 1 ≤ N) {r M d : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hd : 0 < d) :
    0 < thetaStarCore N r M d :=
  Dynamics.thetaStarCore_pos hN hr hM hd

/-- Compact-case uniform smoothing threshold
$\theta^* = \max\{\frac{\log N}{\varepsilon}, \theta^*_{\mathrm{core}}\}$ (`ECC2025.tex`,
Eq. (33)). -/
public noncomputable abbrev thetaStarCompact := @Dynamics.thetaStarCompact

/-- Defining equality for `thetaStarCompact`. -/
theorem thetaStarCompact_def (N : ℕ) (ε r M d : ℝ) :
    thetaStarCompact N ε r M d = max (Real.log N / ε) (thetaStarCore N r M d) :=
  Dynamics.thetaStarCompact_def N ε r M d

/-- Positivity of `thetaStarCompact` when `1 ≤ N` and `r, M, d > 0`. -/
theorem thetaStarCompact_pos {N : ℕ} (hN : 1 ≤ N) {ε r M d : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hd : 0 < d) :
    0 < thetaStarCompact N ε r M d :=
  Dynamics.thetaStarCompact_pos hN hr hM hd

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Core soft-min Lie-derivative lower bound under an active-containing partition**:
if `activeSet h x ⊆ I`, `lieDeriv (h i) (F x) x ≥ r` for all `i ∈ I`, and
`|lieDeriv (h j) (F x) x| ≤ M` with `gap h j x ≥ d` for all `j ∉ I`, then
`lieDeriv (softMin h θ) (F x) x > 0` for every `θ > thetaStarCore N r M d`. -/
theorem lieDeriv_softMin_pos_of_partitionBounds {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} {x : E} {r M d θ : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hd : 0 < d) (hθ : 0 < θ) (hθ_gt : thetaStarCore N r M d < θ)
    (hx_diff : ∀ i : Fin N, DifferentiableAt ℝ (h i) x)
    {I : Finset (Fin N)}
    (hI_pos : ∀ i ∈ I, r ≤ lieDeriv (h i) (F x) x)
    (hJ_bound : ∀ j ∈ Finset.univ \ I,
      |lieDeriv (h j) (F x) x| ≤ M ∧ d ≤ gap h j x) :
    0 < lieDeriv (softMin h θ) (F x) x :=
  Dynamics.lieDeriv_softMin_pos_of_partitionBounds hr hM hd hθ hθ_gt hx_diff hI_pos hJ_bound

/-- Specialization of `lieDeriv_softMin_pos_of_partitionBounds` to the exact active/inactive
split (`I = activeSet h x`). -/
theorem lieDeriv_softMin_pos_of_literalBounds {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} {x : E} {r M d θ : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hd : 0 < d) (hθ : 0 < θ) (hθ_gt : thetaStarCore N r M d < θ)
    (hx_diff : ∀ i : Fin N, DifferentiableAt ℝ (h i) x)
    (hact : ∀ i ∈ activeSet h x, r ≤ lieDeriv (h i) (F x) x)
    (hinact_M : ∀ j ∈ inactiveSet h x, |lieDeriv (h j) (F x) x| ≤ M)
    (hinact_d : ∀ j ∈ inactiveSet h x, d ≤ gap h j x) :
    0 < lieDeriv (softMin h θ) (F x) x :=
  lieDeriv_softMin_pos_of_partitionBounds hr hM hd hθ hθ_gt hx_diff hact fun j hj ↦
    ⟨hinact_M j hj, hinact_d j hj⟩

omit [FiniteDimensional ℝ E] in
/-- **Repaired Lemma 1 (`ECC2025.tex`, lines 488–552)**: on a compact pointwise-minimum safe set
with `C¹` constraints `h_i`, continuous vector field `F`, and strictly positive active Lie
derivatives on `{x | pointwiseMin h x = 0}`, there exist `ε, M, r, d > 0` such that at every
`x ∈ epsTube h ε`, some index subset `I ⊇ activeSet h x` satisfies `lieDeriv (h i) (F x) x ≥ r` on
`I` and `|lieDeriv (h j) (F x) x| ≤ M`, `gap h j x ≥ d` outside `I`. -/
theorem exists_epsTube_partitionBounds {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E}
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i)) (hF : Continuous F)
    (hpos : StrictLieBoundaryOnZeroSet h F) :
    ∃ ε M r d : ℝ, 0 < ε ∧ 0 < M ∧ 0 < r ∧ 0 < d ∧
      ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin N),
        activeSet h x ⊆ I ∧
        (∀ i ∈ I, r ≤ lieDeriv (h i) (F x) x) ∧
        (∀ j ∈ Finset.univ \ I, |lieDeriv (h j) (F x) x| ≤ M ∧ d ≤ gap h j x) :=
  Dynamics.exists_epsTube_partitionBounds hcomp hh hF hpos

/-- **Threshold CBF certification from tube partition bounds**: given `ε, M, r, d > 0`
witnessing partitioned Lie-derivative and gap bounds on `epsTube h ε`, for every
`θ > thetaStarCompact N ε r M d`, `softMin h θ` is a CBF for the autonomous closed-loop
system `F`. -/
theorem isCBF_softMin_of_partitionBounds {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} {ε M r d : ℝ}
    (hF : LocallyLipschitz F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hε : 0 < ε) (hM : 0 < M) (hr : 0 < r) (hd : 0 < d)
    (hbounds : ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin N),
      activeSet h x ⊆ I ∧
      (∀ i ∈ I, r ≤ lieDeriv (h i) (F x) x) ∧
      (∀ j ∈ Finset.univ \ I, |lieDeriv (h j) (F x) x| ≤ M ∧ d ≤ gap h j x)) :
    ∀ θ > thetaStarCompact N ε r M d,
      IsCBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) :=
  Dynamics.isCBF_softMin_of_partitionBounds hF hh hcomp hε hM hr hd hbounds

/-- **Threshold CBF certification from tube partition bounds (open-loop control system)**:
given `ε, M, r, d > 0` witnessing partitioned Lie-derivative and gap bounds along
`F x = f x (k x)` on `epsTube h ε` with `k x ∈ Uset` on `safeSet (pointwiseMin h)`, for every
`θ > thetaStarCompact N ε r M d`, `softMin h θ` is a CBF for `(f, Uset)`. -/
theorem isCBF_softMin_of_partitionBounds_openLoop {U : Type*} {N : ℕ} [NeZero N]
    {f : E → U → E} {Uset : Set U} {k : E → U}
    {h : Fin N → E → ℝ} {ε M r d : ℝ}
    (hF : LocallyLipschitz (fun x ↦ f x (k x))) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hk_mem : ∀ x ∈ safeSet (pointwiseMin h), k x ∈ Uset)
    (hε : 0 < ε) (hM : 0 < M) (hr : 0 < r) (hd : 0 < d)
    (hbounds : ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin N),
      activeSet h x ⊆ I ∧
      (∀ i ∈ I, r ≤ lieDeriv (h i) (f x (k x)) x) ∧
      (∀ j ∈ Finset.univ \ I, |lieDeriv (h j) (f x (k x)) x| ≤ M ∧ d ≤ gap h j x)) :
    ∀ θ > thetaStarCompact N ε r M d,
      IsCBF f Uset (softMin h θ) := by
  intro θ hθ
  have hN_ge : 1 ≤ N := Nat.succ_le_of_lt (NeZero.pos N)
  have hθ_pos : 0 < θ := (thetaStarCompact_pos hN_ge hr hM hd).trans hθ
  rcases isCBF_iff.mp (isCBF_softMin_of_partitionBounds hF hh hcomp hε hM hr hd hbounds θ hθ) with
    ⟨hsoft_c1, α, hα, hspec⟩
  refine isCBF_iff.mpr ⟨hsoft_c1, α, hα, fun x hx ε' hε' ↦ ?_⟩
  have hx_pt : x ∈ safeSet (pointwiseMin h) :=
    mem_safeSet_iff.mpr (softMinSet_subset_pointwiseSafeSet hθ_pos h (mem_safeSet_iff.mp hx))
  obtain ⟨_, _, hlt⟩ := hspec x hx ε' hε'
  exact ⟨k x, hk_mem x hx_pt, hlt⟩

/-- **Theorem 3**: if `safeSet (pointwiseMin h)` is compact, each `h i` is
`C¹`, `F` is locally Lipschitz, and `StrictLieBoundaryOnZeroSet h F` holds, then there exists
`θ* > 0` such that for every `θ > θ*`, `softMin h θ` is a CBF for the autonomous closed-loop
system `F`. -/
theorem isCBF_softMin_compact {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E}
    (hF : LocallyLipschitz F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hpos : StrictLieBoundaryOnZeroSet h F) :
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star,
      IsCBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) :=
  Dynamics.isCBF_softMin_compact hF hh hcomp hpos

/-- **Theorem 3 (`ECC2025.tex`, lines 559–567, open-loop control system Eq. (1))**: if
`safeSet (pointwiseMin h)` is compact, each `h i` is `C¹`, `k : E → U` maps
`safeSet (pointwiseMin h)` into `Uset` such that `F x = f x (k x)` is locally Lipschitz, and
`StrictLieBoundaryOnZeroSet h F` holds, then there exists `θ_star > 0` such that for every
`θ > θ_star`, `softMin h θ` is a CBF for `(f, Uset)`. -/
theorem isCBF_softMin_compact_openLoop {U : Type*} {N : ℕ} [NeZero N]
    {f : E → U → E} {Uset : Set U} {k : E → U}
    {h : Fin N → E → ℝ}
    (hF : LocallyLipschitz (fun x ↦ f x (k x))) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hk_mem : ∀ x ∈ safeSet (pointwiseMin h), k x ∈ Uset)
    (hpos : StrictLieBoundaryOnZeroSet h (fun x ↦ f x (k x))) :
    ∃ θ_star > (0 : ℝ), ∀ θ > θ_star,
      IsCBF f Uset (softMin h θ) :=
  Dynamics.isCBF_softMin_compact_openLoop hF hh hcomp hk_mem hpos

end CompactThreshold

/-! ## 3. Linear Class-$\mathcal{K}$ Gain and Offline Computability -/

section LinearGain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Worst-case non-positive Lie-derivative rate bound
$L_{\max} = \sup_{x \in \tilde{\mathcal{S}}_\theta} \max(0, -L_F \tilde{h}_\theta(x))$ on the
smoothed safe set (`ECC2025.tex`, Eq. (40)). -/
@[expose] public noncomputable def softMinNegRateBound {N : ℕ} (h : Fin N → E → ℝ) (F : E → E)
    (θ : ℝ) : ℝ :=
  sSup ((fun x ↦ max (0 : ℝ) (-lieDeriv (softMin h θ) (F x) x)) '' safeSet (softMin h θ))

omit [FiniteDimensional ℝ E] in
/-- Defining equality for `softMinNegRateBound`. -/
theorem softMinNegRateBound_def {N : ℕ} (h : Fin N → E → ℝ) (F : E → E) (θ : ℝ) :
    softMinNegRateBound h F θ =
      sSup ((fun x ↦ max (0 : ℝ) (-lieDeriv (softMin h θ) (F x) x)) '' safeSet (softMin h θ)) :=
  rfl

/-- Literal linear class-$\mathcal{K}$ gain threshold $\gamma^* = L_{\max} / \varepsilon$
(`ECC2025.tex`, Eq. (40)). -/
@[expose] public noncomputable def gammaStarLiteral (ε Lmax : ℝ) : ℝ := Lmax / ε

/-- Defining equality for `gammaStarLiteral`. -/
theorem gammaStarLiteral_def (ε Lmax : ℝ) :
    gammaStarLiteral ε Lmax = Lmax / ε := rfl

/-- Repaired linear class-$\mathcal{K}$ gain threshold
$\gamma^*_{\mathrm{rep}} = L_{\max} / (\varepsilon - \frac{\log N}{\theta})$ accounting for the
soft-min offset between $\tilde{h}_\theta$ and $\hat{h}$ on $\tilde{\mathcal{S}}_\theta \setminus
T_\varepsilon$. -/
@[expose] public noncomputable def gammaStarRepaired (N : ℕ) (ε θ Lmax : ℝ) : ℝ :=
  Lmax / (ε - Real.log N / θ)

/-- Defining equality for `gammaStarRepaired`. -/
theorem gammaStarRepaired_def (N : ℕ) (ε θ Lmax : ℝ) :
    gammaStarRepaired N ε θ Lmax = Lmax / (ε - Real.log N / θ) := rfl

/-- When `N = 1`, `gammaStarRepaired` equals the literal threshold `gammaStarLiteral`. -/
theorem gammaStarRepaired_eq_literal_of_one (ε θ Lmax : ℝ) :
    gammaStarRepaired 1 ε θ Lmax = gammaStarLiteral ε Lmax := by
  simp [gammaStarRepaired, gammaStarLiteral]

/-- Doubled-margin smoothing threshold
$\theta^*_{\mathrm{lin}} = \max\{\frac{2 \log N}{\varepsilon}, \theta^*_{\mathrm{core}}\}$,
ensuring $\gamma^*_{\mathrm{rep}} \le 2 \gamma^*$ whenever $\theta > \theta^*_{\mathrm{lin}}$. -/
@[expose] public noncomputable def thetaStarLinear (N : ℕ) (ε r M d : ℝ) : ℝ :=
  max (2 * Real.log N / ε) (thetaStarCore N r M d)

/-- Defining equality for `thetaStarLinear`. -/
theorem thetaStarLinear_def (N : ℕ) (ε r M d : ℝ) :
    thetaStarLinear N ε r M d = max (2 * Real.log N / ε) (thetaStarCore N r M d) := rfl

/-- The compact smoothing threshold is bounded above by `thetaStarLinear` for `1 ≤ N` and
`0 < ε`. -/
theorem thetaStarCompact_le_thetaStarLinear {N : ℕ} (hN : 1 ≤ N) {ε r M d : ℝ}
    (hε : 0 < ε) :
    thetaStarCompact N ε r M d ≤ thetaStarLinear N ε r M d := by
  rw [thetaStarCompact_def, thetaStarLinear_def]
  refine max_le_max_right _ (div_le_div_of_nonneg_right ?_ hε.le)
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  linarith

omit [FiniteDimensional ℝ E] in
/-- For `θ > 0` and `C¹` constraints `h i` with compact pointwise-minimum safe set, the
smoothed safe set `safeSet (softMin h θ)` is compact. -/
theorem isCompact_softMinSet {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} {θ : ℝ}
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i)) (hθ : 0 < θ) :
    IsCompact (safeSet (softMin h θ)) := by
  refine hcomp.of_isClosed_subset
    (isClosed_safeSet (continuous_softMin (fun i ↦ (hh i).continuous) θ)) ?_
  intro x hx
  exact softMinSet_subset_pointwiseSafeSet hθ h hx

/-- On a compact pointwise-minimum safe set with `C¹` constraints `h i`, continuous vector field
`F`, and `θ > 0`, the image of `x ↦ max 0 (-lieDeriv (softMin h θ) (F x) x)` over
`safeSet (softMin h θ)` is bounded above. -/
theorem bddAbove_negLieDeriv_softMinSet {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} {F : E → E}
    {θ : ℝ} (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i)) (hF : Continuous F) (hθ : 0 < θ) :
    BddAbove
      ((fun x ↦ max (0 : ℝ) (-lieDeriv (softMin h θ) (F x) x)) '' safeSet (softMin h θ)) := by
  have hcomp_soft : IsCompact (safeSet (softMin h θ)) := isCompact_softMinSet hcomp hh hθ
  have hsoft_c1 : ContDiff ℝ 1 (softMin h θ) := contDiff_softMin hh hθ.ne'
  have hcont_lie : ContinuousOn (fun x ↦ lieDeriv (softMin h θ) (F x) x)
      (safeSet (softMin h θ)) :=
    continuousOn_lieDeriv hsoft_c1 hF.continuousOn
  exact hcomp_soft.bddAbove_image (continuousOn_const.sup hcont_lie.neg)

/-- Nonnegativity of `softMinNegRateBound` (both when `safeSet (softMin h θ)` is empty and when it
is nonempty). -/
theorem softMinNegRateBound_nonneg {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} {F : E → E} {θ : ℝ}
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i)) (hF : Continuous F) (hθ : 0 < θ) :
    0 ≤ softMinNegRateBound h F θ := by
  rw [softMinNegRateBound_def]
  rcases (safeSet (softMin h θ)).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp]
  · refine (le_max_left (0 : ℝ) (-lieDeriv (softMin h θ) (F x₀) x₀)).trans ?_
    exact le_csSup (bddAbove_negLieDeriv_softMinSet hcomp hh hF hθ) ⟨x₀, hx₀, rfl⟩

/-- Pointwise upper bound `-lieDeriv (softMin h θ) (F x) x ≤ softMinNegRateBound h F θ` on
`safeSet (softMin h θ)`. -/
theorem neg_lieDeriv_le_softMinNegRateBound {N : ℕ} [NeZero N] {h : Fin N → E → ℝ} {F : E → E}
    {θ : ℝ} (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i)) (hF : Continuous F) (hθ : 0 < θ)
    {x : E} (hx : x ∈ safeSet (softMin h θ)) :
    -lieDeriv (softMin h θ) (F x) x ≤ softMinNegRateBound h F θ := by
  rw [softMinNegRateBound_def]
  refine (le_max_right (0 : ℝ) (-lieDeriv (softMin h θ) (F x) x)).trans ?_
  exact le_csSup (bddAbove_negLieDeriv_softMinSet hcomp hh hF hθ) ⟨x, hx, rfl⟩

/-- Whenever `1 ≤ N`, `ε, r, M, d > 0`, and `thetaStarCompact N ε r M d < θ`, the repaired
denominator `ε - Real.log N / θ` is strictly positive. -/
theorem sub_log_div_pos_of_gt_thetaStarCompact {N : ℕ} (hN : 1 ≤ N) {ε r M d θ : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hM : 0 < M) (hd : 0 < d)
    (hθ_gt : thetaStarCompact N ε r M d < θ) :
    0 < ε - Real.log N / θ := by
  have hθ_pos : 0 < θ := (thetaStarCompact_pos hN hr hM hd).trans hθ_gt
  rcases Nat.eq_or_lt_of_le hN with rfl | hN_gt
  · simp [hε]
  · have hlog_lt : Real.log N / ε < θ :=
      (le_max_left (Real.log N / ε) (thetaStarCore N r M d)).trans_lt
        (by simpa only [thetaStarCompact_def] using hθ_gt)
    have h1 : Real.log N < θ * ε := (div_lt_iff₀ hε).mp hlog_lt
    have h2 : Real.log N / θ < ε := (div_lt_iff₀ hθ_pos).mpr (by linarith)
    exact sub_pos.mpr h2

/-- **Linear class-$\mathcal{K}$ CBF inequality from tube partition bounds (repaired Eq. (40),
`ECC2025.tex`, lines 616–623)**: for any continuous closed-loop vector field `F`,
`θ > thetaStarCompact`, and `γ > 0` satisfying
`γ ≥ gammaStarRepaired N ε θ (softMinNegRateBound h F θ)`, the linear map `s ↦ γ * s` is class
$\mathcal{K}$ and satisfies `-(γ * softMin h θ x) ≤ lieDeriv (softMin h θ) (F x) x` for every
`x ∈ safeSet (softMin h θ)`. -/
theorem linearCBF_ineq_of_partitionBounds {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} {ε M r d : ℝ}
    (hF : Continuous F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hε : 0 < ε) (hM : 0 < M) (hr : 0 < r) (hd : 0 < d)
    (hbounds : ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin N),
      activeSet h x ⊆ I ∧
      (∀ i ∈ I, r ≤ lieDeriv (h i) (F x) x) ∧
      (∀ j ∈ Finset.univ \ I, |lieDeriv (h j) (F x) x| ≤ M ∧ d ≤ gap h j x))
    {θ γ : ℝ} (hθ_gt : thetaStarCompact N ε r M d < θ) (hγ_pos : 0 < γ)
    (hγ_ge : gammaStarRepaired N ε θ (softMinNegRateBound h F θ) ≤ γ) :
    ODE.IsClassK (fun s ↦ γ * s) ∧
      ∀ x ∈ safeSet (softMin h θ), -(γ * softMin h θ x) ≤ lieDeriv (softMin h θ) (F x) x := by
  refine ⟨⟨continuousOn_const.mul continuousOn_id, mul_zero γ,
    fun _ _ _ _ hab ↦ mul_lt_mul_of_pos_left hab hγ_pos⟩, fun x hx ↦ ?_⟩
  have hN : 1 ≤ N := Nat.succ_le_of_lt (NeZero.pos N)
  have hθ_pos : 0 < θ := (thetaStarCompact_pos hN hr hM hd).trans hθ_gt
  have hx_soft : 0 ≤ softMin h θ x := mem_safeSet_iff.mp hx
  by_cases hx_tube : x ∈ epsTube h ε
  · obtain ⟨I, _, hI, hJ⟩ := hbounds x hx_tube
    have hθ_core : thetaStarCore N r M d < θ :=
      (le_max_right (Real.log N / ε) (thetaStarCore N r M d)).trans_lt
        (by simpa only [thetaStarCompact_def] using hθ_gt)
    have hlie_pos : 0 < lieDeriv (softMin h θ) (F x) x :=
      lieDeriv_softMin_pos_of_partitionBounds hr hM hd hθ_pos hθ_core
        (fun i ↦ (hh i).differentiable one_ne_zero x) hI hJ
    have hprod_nonneg : 0 ≤ γ * softMin h θ x := mul_nonneg hγ_pos.le hx_soft
    linarith
  · have hx_pt : 0 ≤ pointwiseMin h x := softMinSet_subset_pointwiseSafeSet hθ_pos h hx_soft
    have hε_lt : ε < pointwiseMin h x := by
      by_contra hle
      exact hx_tube (mem_epsTube_iff h ε x |>.mpr ⟨hx_pt, not_lt.mp hle⟩)
    have hsoft_gt : ε - Real.log N / θ < softMin h θ x :=
      (sub_lt_sub_right hε_lt (Real.log N / θ)).trans_le (pointwiseMin_sub_log_div_le_softMin
        hθ_pos h x)
    have hden_pos : 0 < ε - Real.log N / θ :=
      sub_log_div_pos_of_gt_thetaStarCompact hN hε hr hM hd hθ_gt
    have hL_le : softMinNegRateBound h F θ ≤ γ * (ε - Real.log N / θ) := by
      rw [gammaStarRepaired_def] at hγ_ge
      exact (div_le_iff₀ hden_pos).mp hγ_ge
    have hprod_lt : γ * (ε - Real.log N / θ) < γ * softMin h θ x :=
      mul_lt_mul_of_pos_left hsoft_gt hγ_pos
    have hneg_le : -lieDeriv (softMin h θ) (F x) x ≤ softMinNegRateBound h F θ :=
      neg_lieDeriv_le_softMinNegRateBound hcomp hh hF hθ_pos hx
    linarith

/-- Special case of the linear CBF inequality when `softMinNegRateBound h F θ = 0`: every `γ > 0`
yields a valid linear class-$\mathcal{K}$ gain `s ↦ γ * s` on `safeSet (softMin h θ)`. -/
theorem linearCBF_ineq_of_negRate_zero {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E}
    (hF : Continuous F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    {θ γ : ℝ} (hθ : 0 < θ) (hL0 : softMinNegRateBound h F θ = 0) (hγ_pos : 0 < γ) :
    ODE.IsClassK (fun s ↦ γ * s) ∧
      ∀ x ∈ safeSet (softMin h θ), -(γ * softMin h θ x) ≤ lieDeriv (softMin h θ) (F x) x := by
  refine ⟨⟨continuousOn_const.mul continuousOn_id, mul_zero γ,
    fun _ _ _ _ hab ↦ mul_lt_mul_of_pos_left hab hγ_pos⟩, fun x hx ↦ ?_⟩
  have hneg_le : -lieDeriv (softMin h θ) (F x) x ≤ 0 := by
    rw [← hL0]
    exact neg_lieDeriv_le_softMinNegRateBound hcomp hh hF hθ hx
  have hprod_nonneg : 0 ≤ γ * softMin h θ x := mul_nonneg hγ_pos.le (mem_safeSet_iff.mp hx)
  linarith

/-- Special case `N = 1`: when there is a single constraint, the literal Eq. (40) threshold
`gammaStarLiteral ε (softMinNegRateBound h F θ) ≤ γ` with `0 < γ` suffices. -/
theorem linearCBF_ineq_of_one
    {h : Fin 1 → E → ℝ} {F : E → E} {ε M r d : ℝ}
    (hF : Continuous F) (hh : ∀ i : Fin 1, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hε : 0 < ε) (hM : 0 < M) (hr : 0 < r) (hd : 0 < d)
    (hbounds : ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin 1),
      activeSet h x ⊆ I ∧
      (∀ i ∈ I, r ≤ lieDeriv (h i) (F x) x) ∧
      (∀ j ∈ Finset.univ \ I, |lieDeriv (h j) (F x) x| ≤ M ∧ d ≤ gap h j x))
    {θ γ : ℝ} (hθ_gt : thetaStarCompact 1 ε r M d < θ) (hγ_pos : 0 < γ)
    (hγ_ge : gammaStarLiteral ε (softMinNegRateBound h F θ) ≤ γ) :
    ODE.IsClassK (fun s ↦ γ * s) ∧
      ∀ x ∈ safeSet (softMin h θ), -(γ * softMin h θ x) ≤ lieDeriv (softMin h θ) (F x) x := by
  refine linearCBF_ineq_of_partitionBounds hF hh hcomp hε hM hr hd hbounds hθ_gt hγ_pos ?_
  rwa [gammaStarRepaired_eq_literal_of_one]

/-- Doubled literal gain bound above `thetaStarLinear`: whenever `thetaStarLinear N ε r M d < θ`,
`0 < γ`, and `2 * gammaStarLiteral ε (softMinNegRateBound h F θ) ≤ γ`, the linear CBF inequality
holds on `safeSet (softMin h θ)`. -/
theorem linearCBF_ineq_of_twoMul_threshold {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} {ε M r d : ℝ}
    (hF : Continuous F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hε : 0 < ε) (hM : 0 < M) (hr : 0 < r) (hd : 0 < d)
    (hbounds : ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin N),
      activeSet h x ⊆ I ∧
      (∀ i ∈ I, r ≤ lieDeriv (h i) (F x) x) ∧
      (∀ j ∈ Finset.univ \ I, |lieDeriv (h j) (F x) x| ≤ M ∧ d ≤ gap h j x))
    {θ γ : ℝ} (hθ_gt : thetaStarLinear N ε r M d < θ) (hγ_pos : 0 < γ)
    (hγ_ge : 2 * gammaStarLiteral ε (softMinNegRateBound h F θ) ≤ γ) :
    ODE.IsClassK (fun s ↦ γ * s) ∧
      ∀ x ∈ safeSet (softMin h θ), -(γ * softMin h θ x) ≤ lieDeriv (softMin h θ) (F x) x := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (NeZero.pos N)
  have hθ_comp : thetaStarCompact N ε r M d < θ :=
    (thetaStarCompact_le_thetaStarLinear hN hε).trans_lt hθ_gt
  have hθ_pos : 0 < θ := (thetaStarCompact_pos hN hr hM hd).trans hθ_comp
  have hlog_lt : 2 * Real.log N / ε < θ :=
    (le_max_left _ _).trans_lt (by simpa only [thetaStarLinear_def] using hθ_gt)
  have hhalf_le : ε / 2 ≤ ε - Real.log N / θ := by
    have h1 : 2 * Real.log N < θ * ε := (div_lt_iff₀ hε).mp hlog_lt
    have h2 : Real.log N / θ < ε / 2 := (div_lt_iff₀ hθ_pos).mpr (by linarith)
    linarith
  have hL_nonneg : 0 ≤ softMinNegRateBound h F θ :=
    softMinNegRateBound_nonneg hcomp hh hF hθ_pos
  have hrep_le : gammaStarRepaired N ε θ (softMinNegRateBound h F θ) ≤
      2 * gammaStarLiteral ε (softMinNegRateBound h F θ) := by
    rw [gammaStarRepaired_def, gammaStarLiteral_def]
    calc
      softMinNegRateBound h F θ / (ε - Real.log N / θ)
        ≤ softMinNegRateBound h F θ / (ε / 2) :=
          div_le_div_of_nonneg_left hL_nonneg (half_pos hε) hhalf_le
      _ = 2 * (softMinNegRateBound h F θ / ε) := by ring
  exact linearCBF_ineq_of_partitionBounds hF hh hcomp hε hM hr hd hbounds hθ_comp hγ_pos
    (hrep_le.trans hγ_ge)

/-- **Constructive CBF certification via linear gain (closed-loop, continuous `F` only)**:
using the explicit linear gain `s ↦ γ * s` from `linearCBF_ineq_of_partitionBounds` avoids the
converse-safety ODE step, requiring only `Continuous F` instead of `LocallyLipschitz F`. -/
theorem isCBF_softMin_linear_of_partitionBounds {N : ℕ} [NeZero N]
    {h : Fin N → E → ℝ} {F : E → E} {ε M r d : ℝ}
    (hF : Continuous F) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hε : 0 < ε) (hM : 0 < M) (hr : 0 < r) (hd : 0 < d)
    (hbounds : ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin N),
      activeSet h x ⊆ I ∧
      (∀ i ∈ I, r ≤ lieDeriv (h i) (F x) x) ∧
      (∀ j ∈ Finset.univ \ I, |lieDeriv (h j) (F x) x| ≤ M ∧ d ≤ gap h j x)) :
    ∀ θ > thetaStarCompact N ε r M d,
      IsCBF (fun x (_ : Unit) ↦ F x) univ (softMin h θ) := by
  intro θ hθ_gt
  have hN : 1 ≤ N := Nat.succ_le_of_lt (NeZero.pos N)
  have hθ_pos : 0 < θ := (thetaStarCompact_pos hN hr hM hd).trans hθ_gt
  let γ : ℝ := max 1 (gammaStarRepaired N ε θ (softMinNegRateBound h F θ))
  obtain ⟨hα, hlie⟩ := linearCBF_ineq_of_partitionBounds hF hh hcomp hε hM hr hd hbounds hθ_gt
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_right _ _)
  exact IsCBF.of_controller (contDiff_softMin hh hθ_pos.ne') hα (fun _ ↦ ())
    (fun _ _ ↦ mem_univ _) hlie

/-- **Constructive CBF certification via linear gain (open-loop control system, continuous
`x ↦ f x (k x)` only)**: lifts `isCBF_softMin_linear_of_partitionBounds` along an admissible
feedback controller `k : E → U`. -/
theorem isCBF_softMin_linear_of_partitionBounds_openLoop {U : Type*} {N : ℕ} [NeZero N]
    {f : E → U → E} {Uset : Set U} {k : E → U}
    {h : Fin N → E → ℝ} {ε M r d : ℝ}
    (hF : Continuous (fun x ↦ f x (k x))) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hk_mem : ∀ x ∈ safeSet (pointwiseMin h), k x ∈ Uset)
    (hε : 0 < ε) (hM : 0 < M) (hr : 0 < r) (hd : 0 < d)
    (hbounds : ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin N),
      activeSet h x ⊆ I ∧
      (∀ i ∈ I, r ≤ lieDeriv (h i) (f x (k x)) x) ∧
      (∀ j ∈ Finset.univ \ I, |lieDeriv (h j) (f x (k x)) x| ≤ M ∧ d ≤ gap h j x)) :
    ∀ θ > thetaStarCompact N ε r M d,
      IsCBF f Uset (softMin h θ) := by
  intro θ hθ_gt
  have hN : 1 ≤ N := Nat.succ_le_of_lt (NeZero.pos N)
  have hθ_pos : 0 < θ := (thetaStarCompact_pos hN hr hM hd).trans hθ_gt
  let F : E → E := fun x ↦ f x (k x)
  let γ : ℝ := max 1 (gammaStarRepaired N ε θ (softMinNegRateBound h F θ))
  obtain ⟨hα, hlie⟩ := linearCBF_ineq_of_partitionBounds hF hh hcomp hε hM hr hd hbounds hθ_gt
    (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (le_max_right _ _)
  exact IsCBF.of_controller (contDiff_softMin hh hθ_pos.ne') hα k
    (fun x hx ↦ hk_mem x (softMinSet_subset_pointwiseSafeSet hθ_pos h hx)) hlie

/-- **A priori feasibility of the linear-gain CBF safety filter (`ECC2025.tex`, Remark 4
and Eq. (5))**: for any `θ > thetaStarCompact N ε r M d` and `γ > 0`
exceeding `gammaStarRepaired N ε θ (softMinNegRateBound h (fun x ↦ f x (k x)) θ)`, the backup
feedback control `k x` lies in `cbfSafetyFilterSet f Uset (softMin h θ) (fun s ↦ γ * s) x` for
every `x ∈ safeSet (softMin h θ)`, ensuring uniform safety-filter feasibility. -/
theorem feasible_linear_cbfSafetyFilter_of_partitionBounds {U : Type*} {N : ℕ} [NeZero N]
    {f : E → U → E} {Uset : Set U} {k : E → U}
    {h : Fin N → E → ℝ} {ε M r d : ℝ}
    (hF : Continuous (fun x ↦ f x (k x))) (hh : ∀ i : Fin N, ContDiff ℝ 1 (h i))
    (hcomp : IsCompact {x : E | 0 ≤ pointwiseMin h x})
    (hk_mem : ∀ x ∈ safeSet (pointwiseMin h), k x ∈ Uset)
    (hε : 0 < ε) (hM : 0 < M) (hr : 0 < r) (hd : 0 < d)
    (hbounds : ∀ x ∈ epsTube h ε, ∃ I : Finset (Fin N),
      activeSet h x ⊆ I ∧
      (∀ i ∈ I, r ≤ lieDeriv (h i) (f x (k x)) x) ∧
      (∀ j ∈ Finset.univ \ I, |lieDeriv (h j) (f x (k x)) x| ≤ M ∧ d ≤ gap h j x))
    {θ γ : ℝ} (hθ_gt : thetaStarCompact N ε r M d < θ) (hγ_pos : 0 < γ)
    (hγ_ge : gammaStarRepaired N ε θ (softMinNegRateBound h (fun x ↦ f x (k x)) θ) ≤ γ) :
    ∀ x ∈ safeSet (softMin h θ),
      k x ∈ cbfSafetyFilterSet f Uset (softMin h θ) (fun s ↦ γ * s) x ∧
        (cbfSafetyFilterSet f Uset (softMin h θ) (fun s ↦ γ * s) x).Nonempty := by
  have hN : 1 ≤ N := Nat.succ_le_of_lt (NeZero.pos N)
  have hθ_pos : 0 < θ := (thetaStarCompact_pos hN hr hM hd).trans hθ_gt
  obtain ⟨_, hlie⟩ := linearCBF_ineq_of_partitionBounds hF hh hcomp hε hM hr hd hbounds
    hθ_gt hγ_pos hγ_ge
  intro x hx
  have hmem : k x ∈ cbfSafetyFilterSet f Uset (softMin h θ) (fun s ↦ γ * s) x :=
    mem_cbfSafetyFilterSet_iff.mpr
      ⟨hk_mem x (softMinSet_subset_pointwiseSafeSet hθ_pos h hx), hlie x hx⟩
  exact ⟨hmem, ⟨k x, hmem⟩⟩

end LinearGain

end Papers.arxiv_2511_13499
