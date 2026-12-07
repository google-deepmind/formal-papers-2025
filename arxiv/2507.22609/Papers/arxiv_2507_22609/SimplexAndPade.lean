module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Pezzella, "A Structure-Preserving
   Rational Integrator for the Replicator Dynamics on the Probability Simplex",
   arXiv:2507.22609, https://arxiv.org/abs/2507.22609, DOI:
   https://doi.org/10.1016/j.cnsns.2025.109425. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import PaperLib.NumericalAnalysis.Approximation.PadeExp

/-!
# Probability Simplex Geometry, Nonuniform Time Meshes, and the `[2/2]` Padé Approximant

Foundational structures and algebraic-analytic estimates for the normalized rational replicator
integrator on the probability simplex:

1. **Simplex geometry, faces, vertices, and normalization**:
   equivalences between `ODE.massSimplex (Fin N) 1` in `EuclideanSpace ℝ (Fin N)` and
   `Convexity.StdSimplex ℝ (Fin N)`, the closed convex faces
   `Papers.arxiv_2507_22609.faceSimplex`, the canonical corner vertices
   `Papers.arxiv_2507_22609.cornerVec`, and the positive-orthant mass normalization map
   `Papers.arxiv_2507_22609.simplexNormalize`.
2. **Time meshes and nonuniform discrete Grönwall inequalities**:
   recursive grid times `Papers.arxiv_2507_22609.timeGrid`, mesh size
   `Papers.arxiv_2507_22609.maxStepsize`, and exponentially weighted discrete Grönwall bounds
   independent of step count and mesh ratio.
3. **The `[2/2]` Padé rational exponential approximant**:
   `Papers.arxiv_2507_22609.pade22`, its difference-quotient slope
   `Papers.arxiv_2507_22609.pade22Slope`, vector lift `Papers.arxiv_2507_22609.pade22Vec`,
   uniform positive bounds `[1 / 15, 15]`, exact Taylor factorizations through order two, global
   Lipschitz bounds, and fifth-order exponential approximation error linked to
   `Polynomial.padeExpNum` and `Polynomial.padeExpDenom`.

## Main declarations

- `Papers.arxiv_2507_22609.simplexEquivStdSimplex`, `Papers.arxiv_2507_22609.faceSimplex`,
  `Papers.arxiv_2507_22609.cornerVec`, `Papers.arxiv_2507_22609.simplexNormalize`: simplex
  geometry and normalization API.
- `Papers.arxiv_2507_22609.timeGrid`, `Papers.arxiv_2507_22609.maxStepsize`,
  `Papers.arxiv_2507_22609.nonuniform_discrete_gronwall`,
  `Papers.arxiv_2507_22609.nonuniform_discrete_gronwall_cube`,
  `Papers.arxiv_2507_22609.nonuniform_discrete_gronwall_sq`: nonuniform time mesh and discrete
  Grönwall estimates.
- `Papers.arxiv_2507_22609.pade22`, `Papers.arxiv_2507_22609.pade22Slope`,
  `Papers.arxiv_2507_22609.pade22Vec`, `Papers.arxiv_2507_22609.pade22_sub_exp_isBigO`,
  `Papers.arxiv_2507_22609.pade22_sub_exp_bound_on_Icc`: the `[2/2]` Padé rational factor, slope
  factorization, Lipschitz regularity, and `O(z⁵)` exponential remainder estimate.

## Source correspondence

- Paper: `arXiv:2507.22609v1` (Section 2, Section 3, and Section 4).
- Probability simplex `\label{eq:simplex_def}`, faces `\label{eq:Faces_simplices}`, and corners
  `\label{eq:e_i-Def}`: `ODE.massSimplex (Fin N) 1`,
  `Papers.arxiv_2507_22609.simplexEquivStdSimplex`, `Papers.arxiv_2507_22609.faceSimplex`,
  `Papers.arxiv_2507_22609.cornerVec`.
- Nonuniform partition `\label{eq:Stepsizes_variation}`: `Papers.arxiv_2507_22609.timeGrid`,
  `Papers.arxiv_2507_22609.maxStepsize`.
- Padé `[2/2]` scalar and vector factor `\label{eq:Rational_Integrator}`,
  `\label{eq:Compact_Rational_Integrator}`: `Papers.arxiv_2507_22609.pade22`,
  `Papers.arxiv_2507_22609.pade22Vec`.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2507_22609

open Convexity Filter Function Metric Set Topology
open scoped BigOperators NNReal Topology

/-! ## 1. Probability Simplex Geometry, Faces, Vertices, and Normalization -/

section SimplexGeometry

/-- Every inhabitant of `ODE.massSimplex (Fin N) 1` forces positive dimension `0 < N`. -/
theorem pos_of_mem_massSimplex {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.massSimplex (Fin N) 1) : 0 < N := by
  by_contra h
  have hN : N = 0 := by omega
  subst hN
  have hs := hx.2
  simp at hs

/-- Canonical bijection between `{x : EuclideanSpace ℝ (Fin N) // x ∈ ODE.massSimplex (Fin N) 1}`
and Mathlib's `Convexity.StdSimplex ℝ (Fin N)`. -/
noncomputable def simplexEquivStdSimplex (N : ℕ) :
    {x : EuclideanSpace ℝ (Fin N) // x ∈ ODE.massSimplex (Fin N) 1} ≃ StdSimplex ℝ (Fin N) where
  toFun x :=
    { weights := Finsupp.equivFunOnFinite.symm (fun i ↦ x.1 i)
      nonneg i := by simpa using x.2.1 i
      total := by simpa [Finsupp.sum_fintype] using x.2.2 }
  invFun w :=
    ⟨WithLp.toLp 2 (fun i ↦ w.weights i), w.weights_nonneg, w.total_of_fintype⟩
  left_inv x := by ext i; rfl
  right_inv w := by ext i; rfl

/-- Evaluation of `Papers.arxiv_2507_22609.simplexEquivStdSimplex` at coordinate `i`. -/
@[simp, grind =]
theorem simplexEquivStdSimplex_apply {N : ℕ}
    (x : {x : EuclideanSpace ℝ (Fin N) // x ∈ ODE.massSimplex (Fin N) 1}) (i : Fin N) :
    (simplexEquivStdSimplex N x).weights i = x.1 i := rfl

/-- Coordinate evaluation of `(Papers.arxiv_2507_22609.simplexEquivStdSimplex N).symm w`. -/
@[simp, grind =]
theorem simplexEquivStdSimplex_symm_apply {N : ℕ} (w : StdSimplex ℝ (Fin N)) (i : Fin N) :
    ((simplexEquivStdSimplex N).symm w).1 i = w.weights i := rfl

/-- The simplex face `{ξ ∈ ODE.massSimplex (Fin N) 1 | ∀ i ∈ I, ξ i = 0}` corresponding to an
index set `I : Set (Fin N)`. -/
def faceSimplex {N : ℕ} (I : Set (Fin N)) : Set (EuclideanSpace ℝ (Fin N)) :=
  {ξ ∈ ODE.massSimplex (Fin N) 1 | ∀ i ∈ I, ξ i = 0}

/-- Defining equality for `Papers.arxiv_2507_22609.faceSimplex`. -/
theorem faceSimplex_def {N : ℕ} (I : Set (Fin N)) :
    faceSimplex I = {ξ ∈ ODE.massSimplex (Fin N) 1 | ∀ i ∈ I, ξ i = 0} := rfl

/-- Membership characterization for `Papers.arxiv_2507_22609.faceSimplex`. -/
@[simp, grind =]
theorem mem_faceSimplex_iff {N : ℕ} {I : Set (Fin N)} {ξ : EuclideanSpace ℝ (Fin N)} :
    ξ ∈ faceSimplex I ↔ ξ ∈ ODE.massSimplex (Fin N) 1 ∧ ∀ i ∈ I, ξ i = 0 := Iff.rfl

/-- Every face `Papers.arxiv_2507_22609.faceSimplex I` is contained in
`ODE.massSimplex (Fin N) 1`. -/
theorem faceSimplex_subset_massSimplex {N : ℕ} (I : Set (Fin N)) :
    faceSimplex I ⊆ ODE.massSimplex (Fin N) 1 := fun _ hx ↦ hx.1

/-- Every simplex face `Papers.arxiv_2507_22609.faceSimplex I` is convex. -/
theorem convex_faceSimplex {N : ℕ} (I : Set (Fin N)) : Convex ℝ (faceSimplex I) := by
  intro x hx y hy a b ha hb hab
  refine ⟨ODE.convex_massSimplex (Fin N) 1 hx.1 hy.1 ha hb hab, fun i hi ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hx.2 i hi, hy.2 i hi, mul_zero,
    add_zero]

/-- Every simplex face `Papers.arxiv_2507_22609.faceSimplex I` is closed in
`EuclideanSpace ℝ (Fin N)`. -/
theorem isClosed_faceSimplex {N : ℕ} (I : Set (Fin N)) : IsClosed (faceSimplex I) := by
  have heq : faceSimplex I =
      ODE.massSimplex (Fin N) 1 ∩ ⋂ i ∈ I, (fun x : EuclideanSpace ℝ (Fin N) ↦ x i) ⁻¹' {0} := by
    ext x; simp [mem_faceSimplex_iff]
  refine heq ▸ (ODE.isClosed_massSimplex (Fin N) 1).inter (isClosed_biInter fun i _ ↦ ?_)
  exact isClosed_singleton.preimage (EuclideanSpace.proj i).continuous

/-- Every simplex face `Papers.arxiv_2507_22609.faceSimplex I` is compact in
`EuclideanSpace ℝ (Fin N)`. -/
theorem isCompact_faceSimplex {N : ℕ} (I : Set (Fin N)) : IsCompact (faceSimplex I) :=
  (ODE.isCompact_massSimplex (Fin N) 1).of_isClosed_subset (isClosed_faceSimplex I)
    (faceSimplex_subset_massSimplex I)

/-- The face indexed by `∅` is the entire probability simplex. -/
@[simp]
theorem faceSimplex_empty (N : ℕ) : faceSimplex (∅ : Set (Fin N)) = ODE.massSimplex (Fin N) 1 := by
  ext x; simp

/-- The face indexed by `Set.univ` is empty. -/
@[simp]
theorem faceSimplex_univ (N : ℕ) : faceSimplex (Set.univ : Set (Fin N)) = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx ↦ ?_
  have hs : ∑ i : Fin N, x i = 1 := hx.1.2
  have hz : ∀ i : Fin N, x i = 0 := fun i ↦ hx.2 i (mem_univ i)
  simp [hz] at hs

/-- The `k`-th canonical basis corner vector `e^{(k)}` of `EuclideanSpace ℝ (Fin N)`. -/
def cornerVec {N : ℕ} (k : Fin N) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (Pi.single k (1 : ℝ) : Fin N → ℝ)

/-- Defining equality for `Papers.arxiv_2507_22609.cornerVec`. -/
theorem cornerVec_def {N : ℕ} (k : Fin N) :
    cornerVec k = WithLp.toLp 2 (Pi.single k (1 : ℝ) : Fin N → ℝ) := rfl

/-- Coordinate evaluation formula for `Papers.arxiv_2507_22609.cornerVec k`. -/
theorem cornerVec_apply {N : ℕ} (k l : Fin N) :
    cornerVec k l = if l = k then 1 else 0 := by
  classical
  change (Pi.single k (1 : ℝ) : Fin N → ℝ) l = if l = k then 1 else 0
  simp [Pi.single_apply]

/-- The `k`-th coordinate of `Papers.arxiv_2507_22609.cornerVec k` equals `1`. -/
@[simp, grind =]
theorem cornerVec_apply_self {N : ℕ} (k : Fin N) : cornerVec k k = 1 := by
  simp [cornerVec_apply]

/-- Off-diagonal coordinates of `Papers.arxiv_2507_22609.cornerVec k` equal `0`. -/
@[simp, grind =]
theorem cornerVec_apply_ne {N : ℕ} {k l : Fin N} (hlk : l ≠ k) : cornerVec k l = 0 := by
  simp [cornerVec_apply, hlk]

/-- Every canonical corner `Papers.arxiv_2507_22609.cornerVec k` lies in
`ODE.massSimplex (Fin N) 1`. -/
@[simp]
theorem cornerVec_mem_massSimplex {N : ℕ} (k : Fin N) :
    cornerVec k ∈ ODE.massSimplex (Fin N) 1 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · rw [cornerVec_apply]; split_ifs <;> norm_num
  · classical
    simp [cornerVec_apply]

/-- A corner `Papers.arxiv_2507_22609.cornerVec k` belongs to `faceSimplex I` iff `k ∉ I`. -/
theorem cornerVec_mem_faceSimplex_iff {N : ℕ} {I : Set (Fin N)} {k : Fin N} :
    cornerVec k ∈ faceSimplex I ↔ k ∉ I := by
  refine ⟨fun h hk ↦ ?_, fun hk ↦ ⟨cornerVec_mem_massSimplex k, fun i hi ↦ ?_⟩⟩
  · have := h.2 k hk; simp at this
  · exact cornerVec_apply_ne (fun hik ↦ hk (hik ▸ hi))

/-- Mass normalization `simplexNormalize v = (∑ j, v j)⁻¹ • v` onto the unit-sum hyperplane. -/
noncomputable def simplexNormalize {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  (∑ j : Fin N, v j)⁻¹ • v

/-- Defining equality for `Papers.arxiv_2507_22609.simplexNormalize`. -/
theorem simplexNormalize_def {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    simplexNormalize v = (∑ j : Fin N, v j)⁻¹ • v := rfl

/-- Coordinatewise formula for `Papers.arxiv_2507_22609.simplexNormalize`. -/
@[simp, grind =]
theorem simplexNormalize_apply {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    simplexNormalize v i = v i / ∑ j : Fin N, v j := by
  change (∑ j : Fin N, v j)⁻¹ * v i = v i / ∑ j : Fin N, v j
  rw [div_eq_mul_inv, mul_comm]

/-- Nonnegativity of normalized coordinates when `v` is componentwise nonnegative. -/
theorem simplexNormalize_nonneg {N : ℕ} {v : EuclideanSpace ℝ (Fin N)} (hv : ∀ i, 0 ≤ v i)
    (i : Fin N) : 0 ≤ simplexNormalize v i := by
  rw [simplexNormalize_apply]
  exact div_nonneg (hv i) (Finset.sum_nonneg fun j _ ↦ hv j)

/-- Sum of coordinates of `simplexNormalize v` equals `1` whenever `∑ j, v j ≠ 0`. -/
theorem simplexNormalize_sum_eq_one {N : ℕ} {v : EuclideanSpace ℝ (Fin N)}
    (hsum : ∑ j : Fin N, v j ≠ 0) : ∑ i : Fin N, simplexNormalize v i = 1 := by
  simp_rw [simplexNormalize_apply, ← Finset.sum_div]
  exact div_self hsum

/-- Any nonnegative vector with nonzero sum normalizes into `ODE.massSimplex (Fin N) 1`. -/
theorem simplexNormalize_mem_massSimplex {N : ℕ} {v : EuclideanSpace ℝ (Fin N)}
    (hv : ∀ i, 0 ≤ v i) (hsum : ∑ j : Fin N, v j ≠ 0) :
    simplexNormalize v ∈ ODE.massSimplex (Fin N) 1 :=
  ⟨simplexNormalize_nonneg hv, simplexNormalize_sum_eq_one hsum⟩

/-- Normalization preserves zero coordinates and hence membership in any face. -/
theorem simplexNormalize_mem_faceSimplex {N : ℕ} {I : Set (Fin N)}
    {v : EuclideanSpace ℝ (Fin N)} (hv : ∀ i, 0 ≤ v i) (hsum : ∑ j : Fin N, v j ≠ 0)
    (hI : ∀ i ∈ I, v i = 0) : simplexNormalize v ∈ faceSimplex I :=
  ⟨simplexNormalize_mem_massSimplex hv hsum, fun i hi ↦ by simp [hI i hi]⟩

/-- Normalization fixes every point already in `ODE.massSimplex (Fin N) 1`. -/
theorem simplexNormalize_eq_self {N : ℕ} {v : EuclideanSpace ℝ (Fin N)}
    (hv : v ∈ ODE.massSimplex (Fin N) 1) : simplexNormalize v = v := by
  ext i; simp [hv.2]

/-- Strictly positive coordinates stay strictly positive under normalization. -/
theorem simplexNormalize_pos {N : ℕ} {v : EuclideanSpace ℝ (Fin N)} {i : Fin N}
    (hvi : 0 < v i) (hsum : 0 < ∑ j : Fin N, v j) : 0 < simplexNormalize v i := by
  rw [simplexNormalize_apply]; exact div_pos hvi hsum

/-- Normalization cancels denominators in pairwise component ratios. -/
theorem simplexNormalize_div_eq {N : ℕ} {v : EuclideanSpace ℝ (Fin N)}
    (hsum : ∑ j : Fin N, v j ≠ 0) (i j : Fin N) :
    simplexNormalize v i / simplexNormalize v j = v i / v j := by
  simp only [simplexNormalize_apply]
  rw [div_div_div_cancel_right₀ hsum]

end SimplexGeometry

/-! ## 2. Nonuniform Time Meshes and Discrete Grönwall Estimates -/

section TimeMeshAndGronwall

/-- Cumulative grid times `t_n = ∑_{k < n} h_k` for a step-size sequence `hSeq : ℕ → ℝ`. -/
def timeGrid (hSeq : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => timeGrid hSeq n + hSeq n

/-- Defining equality for `Papers.arxiv_2507_22609.timeGrid`. -/
theorem timeGrid_def (hSeq : ℕ → ℝ) :
    timeGrid hSeq = Nat.rec 0 (fun n acc ↦ acc + hSeq n) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => change timeGrid hSeq n + hSeq n = _; rw [ih]

/-- Initial grid time `t_0 = 0`. -/
@[simp, grind =]
theorem timeGrid_zero (hSeq : ℕ → ℝ) : timeGrid hSeq 0 = 0 := rfl

/-- Recursive grid-time update `t_{n+1} = t_n + h_n`. -/
@[simp, grind =]
theorem timeGrid_succ (hSeq : ℕ → ℝ) (n : ℕ) :
    timeGrid hSeq (n + 1) = timeGrid hSeq n + hSeq n := rfl

/-- Closed sum representation `t_n = ∑ k ∈ Finset.range n, hSeq k`. -/
theorem timeGrid_eq_sum (hSeq : ℕ → ℝ) (n : ℕ) :
    timeGrid hSeq n = ∑ k ∈ Finset.range n, hSeq k := by
  induction n with
  | zero => simp
  | succ n ih => rw [timeGrid_succ, ih, Finset.sum_range_succ]

/-- Nonnegativity of `Papers.arxiv_2507_22609.timeGrid` for nonnegative stepsizes. -/
theorem timeGrid_nonneg {hSeq : ℕ → ℝ} {M : ℕ} (hh : ∀ n < M, 0 ≤ hSeq n) :
    ∀ n ≤ M, 0 ≤ timeGrid hSeq n := by
  intro n hn
  rw [timeGrid_eq_sum]
  exact Finset.sum_nonneg fun k hk ↦ hh k ((Finset.mem_range.mp hk).trans_le hn)

/-- Monotonicity of `Papers.arxiv_2507_22609.timeGrid` on `{0, ..., M}` for nonnegative
stepsizes. -/
theorem timeGrid_mono {hSeq : ℕ → ℝ} {M : ℕ} (hh : ∀ n < M, 0 ≤ hSeq n)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ M) : timeGrid hSeq m ≤ timeGrid hSeq n := by
  rw [timeGrid_eq_sum, timeGrid_eq_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    fun k hk _ ↦ hh k ((Finset.mem_range.mp hk).trans_le hn)

/-- Maximum stepsize `h = max_{i = 0, ..., M-1} h_i` (with `0` when `M = 0`). -/
def maxStepsize (hSeq : ℕ → ℝ) (M : ℕ) : ℝ :=
  if hM : 0 < M then (Finset.range M).sup' ⟨0, Finset.mem_range.mpr hM⟩ hSeq else 0

/-- Defining equality for `Papers.arxiv_2507_22609.maxStepsize`. -/
theorem maxStepsize_def (hSeq : ℕ → ℝ) (M : ℕ) :
    maxStepsize hSeq M =
      if hM : 0 < M then (Finset.range M).sup' ⟨0, Finset.mem_range.mpr hM⟩ hSeq else 0 := rfl

/-- At `M = 0`, `Papers.arxiv_2507_22609.maxStepsize` vanishes. -/
@[simp]
theorem maxStepsize_zero (hSeq : ℕ → ℝ) : maxStepsize hSeq 0 = 0 := by simp [maxStepsize]

/-- Bound `hSeq n ≤ maxStepsize hSeq M` for every `n < M`. -/
theorem le_maxStepsize {hSeq : ℕ → ℝ} {M n : ℕ} (hn : n < M) :
    hSeq n ≤ maxStepsize hSeq M := by
  have hM : 0 < M := lt_of_le_of_lt (Nat.zero_le n) hn
  rw [maxStepsize]
  split_ifs
  exact Finset.le_sup' hSeq (Finset.mem_range.mpr hn)

/-- Nonnegativity of `Papers.arxiv_2507_22609.maxStepsize` when stepsizes are nonnegative. -/
theorem maxStepsize_nonneg {hSeq : ℕ → ℝ} {M : ℕ} (hh : ∀ n < M, 0 ≤ hSeq n) :
    0 ≤ maxStepsize hSeq M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact (hh 0 hM).trans (le_maxStepsize hM)

/-- Strict positivity of `Papers.arxiv_2507_22609.maxStepsize` when `0 < M` and stepsizes are
positive. -/
theorem maxStepsize_pos {hSeq : ℕ → ℝ} {M : ℕ} (hM : 0 < M) (hh : ∀ n < M, 0 < hSeq n) :
    0 < maxStepsize hSeq M :=
  lt_of_lt_of_le (hh 0 hM) (le_maxStepsize hM)

/-- **Nonuniform discrete Grönwall inequality**: if `e 0 = 0`, `0 ≤ hSeq n`, `0 ≤ Λ`,
`0 ≤ C`, and `e (n + 1) ≤ (1 + hSeq n * Λ) * e n + C * hSeq n` for all `n < M`, then
`e n ≤ C * timeGrid hSeq n * Real.exp (Λ * timeGrid hSeq n)` for every `n ≤ M`. -/
theorem nonuniform_discrete_gronwall {e hSeq : ℕ → ℝ} {M : ℕ} {Λ C : ℝ}
    (he0 : e 0 = 0) (hh : ∀ n < M, 0 ≤ hSeq n) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hstep : ∀ n < M, e (n + 1) ≤ (1 + hSeq n * Λ) * e n + C * hSeq n) :
    ∀ n ≤ M, e n ≤ C * timeGrid hSeq n * Real.exp (Λ * timeGrid hSeq n) := by
  intro n hn
  induction n with
  | zero => simp [he0]
  | succ n ih =>
    have hnM : n < M := Nat.lt_of_succ_le hn
    have ihn := ih hnM.le
    have htn : 0 ≤ timeGrid hSeq n := timeGrid_nonneg hh n hnM.le
    have hhn : 0 ≤ hSeq n := hh n hnM
    have h1x : 1 + hSeq n * Λ ≤ Real.exp (hSeq n * Λ) := by
      linarith [Real.add_one_le_exp (hSeq n * Λ)]
    have hfac1 : 0 ≤ C * timeGrid hSeq n * Real.exp (Λ * timeGrid hSeq n) :=
      mul_nonneg (mul_nonneg hC htn) (Real.exp_nonneg _)
    have hexp_ge : 1 ≤ Real.exp (Λ * timeGrid hSeq (n + 1)) := by
      rw [Real.one_le_exp_iff]
      exact mul_nonneg hΛ (timeGrid_nonneg hh (n + 1) hn)
    calc e (n + 1)
      _ ≤ (1 + hSeq n * Λ) * e n + C * hSeq n := hstep n hnM
      _ ≤ (1 + hSeq n * Λ) * (C * timeGrid hSeq n * Real.exp (Λ * timeGrid hSeq n)) +
          C * hSeq n := by
          refine add_le_add
            (mul_le_mul_of_nonneg_left ihn (add_nonneg zero_le_one (mul_nonneg hhn hΛ))) le_rfl
      _ ≤ Real.exp (hSeq n * Λ) * (C * timeGrid hSeq n * Real.exp (Λ * timeGrid hSeq n)) +
          C * hSeq n * Real.exp (Λ * timeGrid hSeq (n + 1)) := by
          refine add_le_add (mul_le_mul_of_nonneg_right h1x hfac1) ?_
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hC hhn)
      _ = C * timeGrid hSeq (n + 1) * Real.exp (Λ * timeGrid hSeq (n + 1)) := by
          rw [timeGrid_succ, mul_add, Real.exp_add, mul_comm (hSeq n) Λ]
          ring

/-- Order-2 specialization of `Papers.arxiv_2507_22609.nonuniform_discrete_gronwall` for cubic
local truncation error `C * hSeq n ^ 3`. -/
theorem nonuniform_discrete_gronwall_cube {e hSeq : ℕ → ℝ} {M : ℕ} {Λ C T : ℝ}
    (he0 : e 0 = 0) (hh : ∀ n < M, 0 ≤ hSeq n)
    (hT : timeGrid hSeq M ≤ T) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hstep : ∀ n < M, e (n + 1) ≤ (1 + hSeq n * Λ) * e n + C * hSeq n ^ 3) :
    ∀ n ≤ M, e n ≤ C * T * Real.exp (Λ * T) * maxStepsize hSeq M ^ 2 := by
  let hMax := maxStepsize hSeq M
  have hhMax : 0 ≤ hMax := maxStepsize_nonneg hh
  have hT_nonneg : 0 ≤ T := (timeGrid_nonneg hh M le_rfl).trans hT
  have hbound := nonuniform_discrete_gronwall (C := C * hMax ^ 2) he0 hh hΛ
    (mul_nonneg hC (sq_nonneg hMax))
    (fun n hn ↦ (hstep n hn).trans <| by
      have hsq : hSeq n ^ 2 ≤ hMax ^ 2 :=
        pow_le_pow_left₀ (hh n hn) (le_maxStepsize hn) 2
      have h3 : C * hSeq n ^ 3 ≤ (C * hMax ^ 2) * hSeq n := by
        rw [show hSeq n ^ 3 = hSeq n ^ 2 * hSeq n by ring, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hsq (hh n hn)) hC
      linarith)
  intro n hn
  have htn : 0 ≤ timeGrid hSeq n := timeGrid_nonneg hh n hn
  have htn_T : timeGrid hSeq n ≤ T := (timeGrid_mono hh hn le_rfl).trans hT
  have hexp_le : Real.exp (Λ * timeGrid hSeq n) ≤ Real.exp (Λ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htn_T hΛ)
  have hc0 : 0 ≤ C * hMax ^ 2 := mul_nonneg hC (sq_nonneg hMax)
  calc e n
    _ ≤ C * hMax ^ 2 * timeGrid hSeq n * Real.exp (Λ * timeGrid hSeq n) := hbound n hn
    _ ≤ C * hMax ^ 2 * T * Real.exp (Λ * T) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left htn_T hc0) hexp_le
          (Real.exp_nonneg _) (mul_nonneg hc0 hT_nonneg)
    _ = C * T * Real.exp (Λ * T) * hMax ^ 2 := by ring

/-- Order-1 specialization of `Papers.arxiv_2507_22609.nonuniform_discrete_gronwall` for quadratic
local truncation error `C * hSeq n ^ 2`. -/
theorem nonuniform_discrete_gronwall_sq {e hSeq : ℕ → ℝ} {M : ℕ} {Λ C T : ℝ}
    (he0 : e 0 = 0) (hh : ∀ n < M, 0 ≤ hSeq n)
    (hT : timeGrid hSeq M ≤ T) (hΛ : 0 ≤ Λ) (hC : 0 ≤ C)
    (hstep : ∀ n < M, e (n + 1) ≤ (1 + hSeq n * Λ) * e n + C * hSeq n ^ 2) :
    ∀ n ≤ M, e n ≤ C * T * Real.exp (Λ * T) * maxStepsize hSeq M := by
  let hMax := maxStepsize hSeq M
  have hhMax : 0 ≤ hMax := maxStepsize_nonneg hh
  have hT_nonneg : 0 ≤ T := (timeGrid_nonneg hh M le_rfl).trans hT
  have hbound := nonuniform_discrete_gronwall (C := C * hMax) he0 hh hΛ (mul_nonneg hC hhMax)
    (fun n hn ↦ (hstep n hn).trans <| by
      have h2 : C * hSeq n ^ 2 ≤ (C * hMax) * hSeq n := by
        rw [sq, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (le_maxStepsize hn) (hh n hn)) hC
      linarith)
  intro n hn
  have htn_T : timeGrid hSeq n ≤ T := (timeGrid_mono hh hn le_rfl).trans hT
  have hexp_le : Real.exp (Λ * timeGrid hSeq n) ≤ Real.exp (Λ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htn_T hΛ)
  have hc0 : 0 ≤ C * hMax := mul_nonneg hC hhMax
  calc e n
    _ ≤ C * hMax * timeGrid hSeq n * Real.exp (Λ * timeGrid hSeq n) := hbound n hn
    _ ≤ C * hMax * T * Real.exp (Λ * T) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left htn_T hc0) hexp_le
          (Real.exp_nonneg _) (mul_nonneg hc0 hT_nonneg)
    _ = C * T * Real.exp (Λ * T) * hMax := by ring

end TimeMeshAndGronwall

/-! ## 3. The `[2/2]` Padé Approximant `pade22` and its Regularity/Taylor API -/

section Pade22

/-- The diagonal `[2/2]` Padé approximant `(z² + 6z + 12) / (z² - 6z + 12)` to `exp z`. -/
noncomputable def pade22 (z : ℝ) : ℝ := (z ^ 2 + 6 * z + 12) / (z ^ 2 - 6 * z + 12)

/-- Defining equality for `Papers.arxiv_2507_22609.pade22`. -/
theorem pade22_def (z : ℝ) : pade22 z = (z ^ 2 + 6 * z + 12) / (z ^ 2 - 6 * z + 12) := rfl

/-- Bounded `C^∞` difference-quotient factor `(pade22 z - 1) / z = 12 / (z² - 6z + 12)`. -/
noncomputable def pade22Slope (z : ℝ) : ℝ := 12 / (z ^ 2 - 6 * z + 12)

/-- Defining equality for `Papers.arxiv_2507_22609.pade22Slope`. -/
theorem pade22Slope_def (z : ℝ) : pade22Slope z = 12 / (z ^ 2 - 6 * z + 12) := rfl

private lemma pade22_denom_ge_three (z : ℝ) : 3 ≤ z ^ 2 - 6 * z + 12 := by
  nlinarith [sq_nonneg (z - 3)]

private lemma pade22_denom_pos (z : ℝ) : 0 < z ^ 2 - 6 * z + 12 := by
  linarith [pade22_denom_ge_three z]

private lemma pade22_num_ge_three (z : ℝ) : 3 ≤ z ^ 2 + 6 * z + 12 := by
  nlinarith [sq_nonneg (z + 3)]

/-- Strict positivity of `Papers.arxiv_2507_22609.pade22` on all of `ℝ`. -/
theorem pade22_pos (z : ℝ) : 0 < pade22 z :=
  div_pos (by linarith [pade22_num_ge_three z]) (pade22_denom_pos z)

/-- Nonvanishing of `Papers.arxiv_2507_22609.pade22` on all of `ℝ`. -/
theorem pade22_ne_zero (z : ℝ) : pade22 z ≠ 0 := (pade22_pos z).ne'

/-- Global uniform lower bound `1 / 15 ≤ pade22 z` for all `z : ℝ`. -/
theorem pade22_ge_inv_15 (z : ℝ) : (1 : ℝ) / 15 ≤ pade22 z := by
  rw [pade22_def, le_div_iff₀ (pade22_denom_pos z)]
  have hq : 14 * (z + 24 / 7) ^ 2 + 24 / 7 ≥ 0 := by positivity
  linarith

/-- Global uniform upper bound `pade22 z ≤ 15` for all `z : ℝ`. -/
theorem pade22_le_15 (z : ℝ) : pade22 z ≤ 15 := by
  rw [pade22_def, div_le_iff₀ (pade22_denom_pos z)]
  have hq : 14 * (z - 24 / 7) ^ 2 + 24 / 7 ≥ 0 := by positivity
  linarith

/-- Value at zero: `pade22 0 = 1`. -/
@[simp, grind =]
theorem pade22_zero : pade22 0 = 1 := by norm_num [pade22]

/-- Value at zero: `pade22Slope 0 = 1`. -/
@[simp, grind =]
theorem pade22Slope_zero : pade22Slope 0 = 1 := by norm_num [pade22Slope]

/-- Strict positivity of `Papers.arxiv_2507_22609.pade22Slope` on all of `ℝ`. -/
theorem pade22Slope_pos (z : ℝ) : 0 < pade22Slope z :=
  div_pos (by norm_num) (pade22_denom_pos z)

/-- Global uniform upper bound `pade22Slope z ≤ 4` on all of `ℝ`. -/
theorem pade22Slope_le_four (z : ℝ) : pade22Slope z ≤ 4 := by
  rw [pade22Slope_def, div_le_iff₀ (pade22_denom_pos z)]
  linarith [pade22_denom_ge_three z]

/-- Global norm bound `|pade22Slope z| ≤ 4` on all of `ℝ`. -/
theorem abs_pade22Slope_le_four (z : ℝ) : |pade22Slope z| ≤ 4 := by
  rw [abs_of_pos (pade22Slope_pos z)]
  exact pade22Slope_le_four z

/-- Exact first-order factorization `pade22 z - 1 = z * pade22Slope z`. -/
theorem pade22_sub_one (z : ℝ) : pade22 z - 1 = z * pade22Slope z := by
  rw [pade22_def, pade22Slope_def]
  have hd : z ^ 2 - 6 * z + 12 ≠ 0 := (pade22_denom_pos z).ne'
  rw [div_sub_one hd, mul_div_assoc']
  congr 1; ring

/-- Global increment bound `|pade22 z - 1| ≤ 4 * |z|` for all `z : ℝ`. -/
theorem abs_pade22_sub_one_le (z : ℝ) : |pade22 z - 1| ≤ 4 * |z| := by
  rw [pade22_sub_one, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_pade22Slope_le_four z) (abs_nonneg z)

/-- Exact second-order remainder `pade22 z - (1 + z) = z² * (6 - z) / (z² - 6z + 12)`. -/
theorem pade22_sub_one_add (z : ℝ) :
    pade22 z - (1 + z) = z ^ 2 * (6 - z) / (z ^ 2 - 6 * z + 12) := by
  rw [pade22_def]
  have hd : z ^ 2 - 6 * z + 12 ≠ 0 := (pade22_denom_pos z).ne'
  calc (z ^ 2 + 6 * z + 12) / (z ^ 2 - 6 * z + 12) - (1 + z)
    _ = (z ^ 2 + 6 * z + 12) / (z ^ 2 - 6 * z + 12) -
        (1 + z) * (z ^ 2 - 6 * z + 12) / (z ^ 2 - 6 * z + 12) := by
        rw [mul_div_cancel_right₀ _ hd]
    _ = (z ^ 2 + 6 * z + 12 - (1 + z) * (z ^ 2 - 6 * z + 12)) / (z ^ 2 - 6 * z + 12) := by
        rw [sub_div]
    _ = z ^ 2 * (6 - z) / (z ^ 2 - 6 * z + 12) := by
        congr 1; ring

/-- Exact third-order remainder
`pade22 z - (1 + z + z² / 2) = z³ * (4 - z) / (2 * (z² - 6z + 12))`. -/
theorem pade22_sub_taylor2 (z : ℝ) :
    pade22 z - (1 + z + z ^ 2 / 2) = z ^ 3 * (4 - z) / (2 * (z ^ 2 - 6 * z + 12)) := by
  rw [pade22_def]
  have hd : z ^ 2 - 6 * z + 12 ≠ 0 := (pade22_denom_pos z).ne'
  have hd2 : 2 * (z ^ 2 - 6 * z + 12) ≠ 0 := mul_ne_zero two_ne_zero hd
  have hmul :
      (z ^ 2 + 6 * z + 12) / (z ^ 2 - 6 * z + 12) * (2 * (z ^ 2 - 6 * z + 12)) =
        2 * ((z ^ 2 + 6 * z + 12) / (z ^ 2 - 6 * z + 12) * (z ^ 2 - 6 * z + 12)) := by ring
  rw [eq_div_iff hd2, sub_mul, hmul, div_mul_cancel₀ _ hd]
  ring

/-- On `|z| ≤ R`, `|pade22 z - (1 + z)| ≤ ((6 + R) / 3) * |z|²`. -/
theorem abs_pade22_sub_one_add_le {z R : ℝ} (hz : |z| ≤ R) :
    |pade22 z - (1 + z)| ≤ (6 + R) / 3 * |z| ^ 2 := by
  have hR0 : 0 ≤ R := (abs_nonneg z).trans hz
  rw [pade22_sub_one_add, abs_div, abs_mul, abs_pow, abs_of_pos (pade22_denom_pos z)]
  have hnum : |6 - z| ≤ 6 + R := by
    calc |6 - z| ≤ |(6 : ℝ)| + |z| := abs_sub 6 z
      _ ≤ 6 + R := by norm_num; linarith
  have hden := pade22_denom_ge_three z
  calc |z| ^ 2 * |6 - z| / (z ^ 2 - 6 * z + 12)
    _ ≤ |z| ^ 2 * (6 + R) / (z ^ 2 - 6 * z + 12) := by
        gcongr
    _ ≤ |z| ^ 2 * (6 + R) / 3 :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num) hden
    _ = (6 + R) / 3 * |z| ^ 2 := by ring

/-- On `|z| ≤ R`, `|pade22 z - (1 + z + z² / 2)| ≤ ((4 + R) / 6) * |z|³`. -/
theorem abs_pade22_sub_taylor2_le {z R : ℝ} (hz : |z| ≤ R) :
    |pade22 z - (1 + z + z ^ 2 / 2)| ≤ (4 + R) / 6 * |z| ^ 3 := by
  have hR0 : 0 ≤ R := (abs_nonneg z).trans hz
  rw [pade22_sub_taylor2, abs_div, abs_mul, abs_pow,
    abs_of_pos (by linarith [pade22_denom_pos z] : 0 < 2 * (z ^ 2 - 6 * z + 12))]
  have hnum : |4 - z| ≤ 4 + R := by
    calc |4 - z| ≤ |(4 : ℝ)| + |z| := abs_sub 4 z
      _ ≤ 4 + R := by norm_num; linarith
  have hden : 6 ≤ 2 * (z ^ 2 - 6 * z + 12) := by linarith [pade22_denom_ge_three z]
  calc |z| ^ 3 * |4 - z| / (2 * (z ^ 2 - 6 * z + 12))
    _ ≤ |z| ^ 3 * (4 + R) / (2 * (z ^ 2 - 6 * z + 12)) := by
        gcongr
    _ ≤ |z| ^ 3 * (4 + R) / 6 :=
        div_le_div_of_nonneg_left
          (mul_nonneg (pow_nonneg (abs_nonneg z) 3) (by linarith)) (by norm_num) hden
    _ = (4 + R) / 6 * |z| ^ 3 := by ring

/-- Derivative of `Papers.arxiv_2507_22609.pade22` at `z : ℝ`. -/
theorem hasDerivAt_pade22 (z : ℝ) :
    HasDerivAt pade22 (12 * (12 - z ^ 2) / (z ^ 2 - 6 * z + 12) ^ 2) z := by
  have h6 : HasDerivAt (fun w : ℝ ↦ 6 * w) 6 z := by
    simpa using (hasDerivAt_id' z).const_mul 6
  have hnum : HasDerivAt (fun w : ℝ ↦ w ^ 2 + 6 * w + 12) (2 * z + 6) z := by
    refine (((hasDerivAt_pow 2 z).fun_add h6).fun_add
      (hasDerivAt_const z 12)).congr_deriv ?_
    simp
  have hden : HasDerivAt (fun w : ℝ ↦ w ^ 2 - 6 * w + 12) (2 * z - 6) z := by
    refine (((hasDerivAt_pow 2 z).fun_sub h6).fun_add
      (hasDerivAt_const z 12)).congr_deriv ?_
    simp
  change HasDerivAt (fun w : ℝ ↦ (w ^ 2 + 6 * w + 12) / (w ^ 2 - 6 * w + 12)) _ z
  refine (hnum.fun_div hden (pade22_denom_pos z).ne').congr_deriv ?_
  ring

/-- Smoothness `ContDiff ℝ ⊤ pade22` on `ℝ`. -/
theorem contDiff_pade22 : ContDiff ℝ ⊤ pade22 := by
  change ContDiff ℝ ⊤ (fun z : ℝ ↦ (z ^ 2 + 6 * z + 12) / (z ^ 2 - 6 * z + 12))
  exact ContDiff.div (by fun_prop) (by fun_prop) fun z ↦ (pade22_denom_pos z).ne'

/-- Global continuity of `Papers.arxiv_2507_22609.pade22`. -/
theorem continuous_pade22 : Continuous pade22 := contDiff_pade22.continuous

/-- Derivative of `Papers.arxiv_2507_22609.pade22Slope` at `z : ℝ`. -/
theorem hasDerivAt_pade22Slope (z : ℝ) :
    HasDerivAt pade22Slope (-12 * (2 * z - 6) / (z ^ 2 - 6 * z + 12) ^ 2) z := by
  have h6 : HasDerivAt (fun w : ℝ ↦ 6 * w) 6 z := by
    simpa using (hasDerivAt_id' z).const_mul 6
  have hden : HasDerivAt (fun w : ℝ ↦ w ^ 2 - 6 * w + 12) (2 * z - 6) z := by
    refine (((hasDerivAt_pow 2 z).fun_sub h6).fun_add
      (hasDerivAt_const z 12)).congr_deriv ?_
    simp
  change HasDerivAt (fun w : ℝ ↦ 12 / (w ^ 2 - 6 * w + 12)) _ z
  refine ((hasDerivAt_const z (12 : ℝ)).fun_div hden (pade22_denom_pos z).ne').congr_deriv ?_
  ring

/-- Smoothness `ContDiff ℝ ⊤ pade22Slope` on `ℝ`. -/
theorem contDiff_pade22Slope : ContDiff ℝ ⊤ pade22Slope := by
  change ContDiff ℝ ⊤ (fun z : ℝ ↦ 12 / (z ^ 2 - 6 * z + 12))
  exact ContDiff.div contDiff_const (by fun_prop) fun z ↦ (pade22_denom_pos z).ne'

/-- Identification with the `[2/2]` Padé approximant from
`PaperLib.NumericalAnalysis.Approximation.PadeExp`. -/
theorem pade22_eq_padeExp (z : ℝ) :
    pade22 z =
      ((Polynomial.padeExpNum 2 2).map (algebraMap ℚ ℝ)).eval z /
        ((Polynomial.padeExpDenom 2 2).map (algebraMap ℚ ℝ)).eval z := by
  have hnum : ((Polynomial.padeExpNum 2 2).map (algebraMap ℚ ℝ)).eval z =
      (z ^ 2 + 6 * z + 12) / 12 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_padeExpNum]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Polynomial.coeff_padeExpNum, Polynomial.padeExpOmega_def]
    norm_num
    ring
  have hden : ((Polynomial.padeExpDenom 2 2).map (algebraMap ℚ ℝ)).eval z =
      (z ^ 2 - 6 * z + 12) / 12 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_padeExpDenom]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Polynomial.coeff_padeExpDenom, Polynomial.padeExpOmega_def]
    norm_num
    ring
  rw [pade22_def, hnum, hden, div_div_div_cancel_right₀ (by norm_num : (12 : ℝ) ≠ 0)]

/-- Asymptotic fifth-order accuracy `pade22 z - Real.exp z = O(z⁵)` as `z → 0`. -/
theorem pade22_sub_exp_isBigO :
    (fun z : ℝ ↦ pade22 z - Real.exp z) =O[𝓝 0] (fun z : ℝ ↦ z ^ 5) := by
  let g : ℝ → ℝ := fun z ↦ (z ^ 2 - 6 * z + 12) * Real.exp z - (z ^ 2 + 6 * z + 12)
  let g₁ : ℝ → ℝ := fun z ↦ (z ^ 2 - 4 * z + 6) * Real.exp z - (2 * z + 6)
  let g₂ : ℝ → ℝ := fun z ↦ (z ^ 2 - 2 * z + 2) * Real.exp z - 2
  let g₃ : ℝ → ℝ := fun z ↦ z ^ 2 * Real.exp z
  have hg : ∀ z, HasDerivAt g (g₁ z) z := fun z ↦ by
    have h6 : HasDerivAt (fun w : ℝ ↦ 6 * w) 6 z := by
      simpa using (hasDerivAt_id' z).const_mul 6
    have hden : HasDerivAt (fun w : ℝ ↦ w ^ 2 - 6 * w + 12) (2 * z - 6) z := by
      refine (((hasDerivAt_pow 2 z).fun_sub h6).fun_add
        (hasDerivAt_const z 12)).congr_deriv ?_
      simp
    have hnum : HasDerivAt (fun w : ℝ ↦ w ^ 2 + 6 * w + 12) (2 * z + 6) z := by
      refine (((hasDerivAt_pow 2 z).fun_add h6).fun_add
        (hasDerivAt_const z 12)).congr_deriv ?_
      simp
    refine ((hden.mul (Real.hasDerivAt_exp z)).sub hnum).congr_deriv ?_
    dsimp [g₁]; ring
  have hg₁ : ∀ z, HasDerivAt g₁ (g₂ z) z := fun z ↦ by
    have h4 : HasDerivAt (fun w : ℝ ↦ 4 * w) 4 z := by
      simpa using (hasDerivAt_id' z).const_mul 4
    have h2 : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 z := by
      simpa using (hasDerivAt_id' z).const_mul 2
    have hp1 : HasDerivAt (fun w : ℝ ↦ w ^ 2 - 4 * w + 6) (2 * z - 4) z := by
      refine (((hasDerivAt_pow 2 z).fun_sub h4).fun_add
        (hasDerivAt_const z 6)).congr_deriv ?_
      simp
    have hp2 : HasDerivAt (fun w : ℝ ↦ 2 * w + 6) 2 z := by
      refine (h2.fun_add (hasDerivAt_const z 6)).congr_deriv ?_
      simp
    refine ((hp1.mul (Real.hasDerivAt_exp z)).sub hp2).congr_deriv ?_
    dsimp [g₂]; ring
  have hg₂ : ∀ z, HasDerivAt g₂ (g₃ z) z := fun z ↦ by
    have h2 : HasDerivAt (fun w : ℝ ↦ 2 * w) 2 z := by
      simpa using (hasDerivAt_id' z).const_mul 2
    have hp : HasDerivAt (fun w : ℝ ↦ w ^ 2 - 2 * w + 2) (2 * z - 2) z := by
      refine (((hasDerivAt_pow 2 z).fun_sub h2).fun_add
        (hasDerivAt_const z 2)).congr_deriv ?_
      simp
    refine ((hp.mul (Real.hasDerivAt_exp z)).sub (hasDerivAt_const z 2)).congr_deriv ?_
    dsimp [g₃]; ring
  rw [Asymptotics.isBigO_iff]
  refine ⟨Real.exp 1 / 3, Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun w hw ↦ ?_⟩⟩
  have hw_le : |w| ≤ 1 := by
    rw [dist_zero_right, Real.norm_eq_abs] at hw
    exact hw.le
  have hs_le : ∀ s ∈ uIcc (0 : ℝ) w, |s| ≤ |w| := fun s hs ↦ by
    rcases le_total 0 w with hw0 | hw0
    · rw [uIcc_of_le hw0] at hs
      rw [abs_of_nonneg hs.1, abs_of_nonneg hw0]
      exact hs.2
    · rw [uIcc_of_ge hw0] at hs
      rw [abs_of_nonpos hs.2, abs_of_nonpos hw0]
      exact neg_le_neg hs.1
  have hg₃_bd : ∀ s ∈ uIcc (0 : ℝ) w, ‖g₃ s‖ ≤ |w| ^ 2 * Real.exp 1 := fun s hs ↦ by
    have hs1 : s ≤ 1 := (le_abs_self s).trans ((hs_le s hs).trans hw_le)
    have hsq : s ^ 2 ≤ |w| ^ 2 := by
      rw [← sq_abs s]
      exact pow_le_pow_left₀ (abs_nonneg s) (hs_le s hs) 2
    simp only [g₃, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg s),
      abs_of_pos (Real.exp_pos s)]
    exact mul_le_mul hsq (Real.exp_le_exp.mpr hs1) (Real.exp_pos s).le (sq_nonneg |w|)
  have hg₂_bd : ∀ u ∈ uIcc (0 : ℝ) w, ‖g₂ u‖ ≤ |w| ^ 3 * Real.exp 1 := fun u hu ↦ by
    have hmv := (convex_uIcc (0 : ℝ) w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hg₂ s).hasDerivWithinAt) hg₃_bd left_mem_uIcc hu
    have hg₂0 : g₂ 0 = 0 := by simp [g₂]
    rw [hg₂0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    calc ‖g₂ u‖
        ≤ |w| ^ 2 * Real.exp 1 * |u| := hmv
      _ ≤ |w| ^ 2 * Real.exp 1 * |w| :=
          mul_le_mul_of_nonneg_left (hs_le u hu) (by positivity)
      _ = |w| ^ 3 * Real.exp 1 := by ring
  have hg₁_bd : ∀ v ∈ uIcc (0 : ℝ) w, ‖g₁ v‖ ≤ |w| ^ 4 * Real.exp 1 := fun v hv ↦ by
    have hmv := (convex_uIcc (0 : ℝ) w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hg₁ s).hasDerivWithinAt) hg₂_bd left_mem_uIcc hv
    have hg₁0 : g₁ 0 = 0 := by simp [g₁]
    rw [hg₁0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
    calc ‖g₁ v‖
        ≤ |w| ^ 3 * Real.exp 1 * |v| := hmv
      _ ≤ |w| ^ 3 * Real.exp 1 * |w| :=
          mul_le_mul_of_nonneg_left (hs_le v hv) (by positivity)
      _ = |w| ^ 4 * Real.exp 1 := by ring
  have hg_bd : |g w| ≤ |w| ^ 5 * Real.exp 1 := by
    have hmv := (convex_uIcc (0 : ℝ) w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hg s).hasDerivWithinAt) hg₁_bd left_mem_uIcc right_mem_uIcc
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmv
    calc |g w|
        ≤ |w| ^ 4 * Real.exp 1 * |w| := hmv
      _ = |w| ^ 5 * Real.exp 1 := by ring
  have hsub : pade22 w - Real.exp w = -g w / (w ^ 2 - 6 * w + 12) := by
    rw [pade22_def]
    have hd : w ^ 2 - 6 * w + 12 ≠ 0 := (pade22_denom_pos w).ne'
    dsimp [g]
    rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  rw [hsub, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (pade22_denom_pos w), abs_pow]
  calc |g w| / (w ^ 2 - 6 * w + 12)
      ≤ (|w| ^ 5 * Real.exp 1) / (w ^ 2 - 6 * w + 12) :=
        div_le_div_of_nonneg_right hg_bd (pade22_denom_pos w).le
    _ ≤ (|w| ^ 5 * Real.exp 1) / 3 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (pade22_denom_ge_three w)
    _ = Real.exp 1 / 3 * |w| ^ 5 := by ring

/-- Compact-interval fifth-order error bound: for any `R ≥ 0`, there is `C > 0` such that
`|z| ≤ R → |pade22 z - Real.exp z| ≤ C * |z|⁵`. -/
theorem pade22_sub_exp_bound_on_Icc (R : ℝ) :
    ∃ C > 0, ∀ z : ℝ, |z| ≤ R → |pade22 z - Real.exp z| ≤ C * |z| ^ 5 := by
  obtain ⟨C₀, hC₀_ev⟩ := pade22_sub_exp_isBigO.bound
  rw [Metric.eventually_nhds_iff] at hC₀_ev
  obtain ⟨r, hr_pos, hr_bound⟩ := hC₀_ev
  let r' := min r 1
  have hr'_pos : 0 < r' := lt_min hr_pos zero_lt_one
  have hcont : ContinuousOn (fun z : ℝ ↦ |pade22 z - Real.exp z| / |z| ^ 5)
      ((Icc (-R) R) \ ball 0 r') := by
    refine ContinuousOn.div
      ((continuous_pade22.sub Real.continuous_exp).abs.continuousOn)
      (Continuous.pow continuous_abs 5).continuousOn ?_
    intro z hz
    have hzr : r' ≤ dist z 0 := not_lt.mp (by simpa [mem_ball] using hz.2)
    rw [Real.dist_eq, sub_zero] at hzr
    exact pow_ne_zero 5 (lt_of_lt_of_le hr'_pos hzr).ne'
  by_cases hR : 0 ≤ R
  · have hcomp : IsCompact ((Icc (-R) R) \ ball 0 r') := isCompact_Icc.diff isOpen_ball
    obtain ⟨M, hM⟩ := hcomp.bddAbove_image hcont
    refine ⟨max 1 (max C₀ M), by positivity, fun z hz ↦ ?_⟩
    by_cases hball : |z| < r
    · have hz' := hr_bound (by simpa [dist_zero_right, Real.norm_eq_abs] using hball)
      simp only [Real.norm_eq_abs, abs_pow] at hz'
      exact hz'.trans (mul_le_mul_of_nonneg_right
        ((le_max_left C₀ M).trans (le_max_right 1 _)) (pow_nonneg (abs_nonneg z) 5))
    · have hz_ge : r' ≤ |z| := (min_le_left r 1).trans (not_lt.mp hball)
      have hz_mem : z ∈ (Icc (-R) R) \ ball 0 r' :=
        ⟨abs_le.mp hz, by simpa [mem_ball, dist_zero_right] using not_lt.mpr hz_ge⟩
      have hdiv : |pade22 z - Real.exp z| / |z| ^ 5 ≤ M :=
        hM (mem_image_of_mem _ hz_mem)
      have hpow_pos : 0 < |z| ^ 5 := pow_pos (lt_of_lt_of_le hr'_pos hz_ge) 5
      calc |pade22 z - Real.exp z|
        _ = (|pade22 z - Real.exp z| / |z| ^ 5) * |z| ^ 5 := (div_mul_cancel₀ _ hpow_pos.ne').symm
        _ ≤ M * |z| ^ 5 := mul_le_mul_of_nonneg_right hdiv hpow_pos.le
        _ ≤ max 1 (max C₀ M) * |z| ^ 5 := mul_le_mul_of_nonneg_right
            ((le_max_right C₀ M).trans (le_max_right 1 _)) hpow_pos.le
  · refine ⟨1, zero_lt_one, fun z hz ↦ False.elim (hR ((abs_nonneg z).trans hz))⟩

/-- `Papers.arxiv_2507_22609.pade22` is globally `32`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_pade22 : LipschitzWith 32 pade22 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hbound : ∀ z : ℝ, ‖12 * (12 - z ^ 2) / (z ^ 2 - 6 * z + 12) ^ 2‖ ≤ (32 : ℝ) := fun z ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (pade22_denom_pos z)]
    have hnum : |12 * (12 - z ^ 2)| ≤ 12 * (z ^ 2 + 12) := by
      rw [abs_mul, show |(12 : ℝ)| = 12 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (by linarith [abs_sub (12 : ℝ) (z ^ 2), show |(12 : ℝ)| = 12 by norm_num,
          abs_of_nonneg (sq_nonneg z)]) (by norm_num)
    have hratio : z ^ 2 + 12 ≤ 8 * (z ^ 2 - 6 * z + 12) := by
      linarith [sq_nonneg (7 * z - 24)]
    have hden3 := pade22_denom_ge_three z
    have hden_pos := pade22_denom_pos z
    rw [div_le_iff₀ (pow_pos hden_pos 2)]
    calc |12 * (12 - z ^ 2)|
      _ ≤ 12 * (z ^ 2 + 12) := hnum
      _ ≤ 12 * (8 * (z ^ 2 - 6 * z + 12)) := by linarith
      _ = 32 * (3 * (z ^ 2 - 6 * z + 12)) := by ring
      _ ≤ 32 * (z ^ 2 - 6 * z + 12) ^ 2 := by nlinarith
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hasDerivAt_pade22 z).hasDerivWithinAt) (fun z _ ↦ hbound z)
    (mem_univ y) (mem_univ x)
  simpa only [Real.dist_eq, Real.norm_eq_abs, NNReal.coe_ofNat] using hmv

/-- `Papers.arxiv_2507_22609.pade22Slope` is globally `4`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_pade22Slope : LipschitzWith 4 pade22Slope := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hbound : ∀ z : ℝ, ‖-12 * (2 * z - 6) / (z ^ 2 - 6 * z + 12) ^ 2‖ ≤ (4 : ℝ) := fun z ↦ by
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (pade22_denom_pos z)]
    have h2 : 2 * |z - 3| ≤ z ^ 2 - 6 * z + 12 := by
      have hsq : |z - 3| ^ 2 = z ^ 2 - 6 * z + 9 := by rw [sq_abs]; ring
      nlinarith [sq_nonneg (|z - 3| - 1)]
    have hnum : |-12 * (2 * z - 6)| ≤ 12 * (z ^ 2 - 6 * z + 12) := by
      rw [show -12 * (2 * z - 6) = (-24 : ℝ) * (z - 3) by ring, abs_mul,
        show |(-24 : ℝ)| = 24 by norm_num]
      linarith
    have hden3 := pade22_denom_ge_three z
    have hden_pos := pade22_denom_pos z
    rw [div_le_iff₀ (pow_pos hden_pos 2)]
    nlinarith
  have hmv := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ ↦ (hasDerivAt_pade22Slope z).hasDerivWithinAt) (fun z _ ↦ hbound z)
    (mem_univ y) (mem_univ x)
  simpa only [Real.dist_eq, Real.norm_eq_abs, NNReal.coe_ofNat] using hmv

/-- Componentwise application of `Papers.arxiv_2507_22609.pade22` on
`EuclideanSpace ℝ (Fin N)`. -/
noncomputable def pade22Vec {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (fun i ↦ pade22 (x i))

/-- Defining equality for `Papers.arxiv_2507_22609.pade22Vec`. -/
theorem pade22Vec_def {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    pade22Vec x = WithLp.toLp 2 (fun i ↦ pade22 (x i)) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2507_22609.pade22Vec`. -/
@[simp, grind =]
theorem pade22Vec_apply {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    pade22Vec x i = pade22 (x i) := rfl

/-- At `0`, `Papers.arxiv_2507_22609.pade22Vec 0` is the all-ones vector. -/
@[simp]
theorem pade22Vec_zero (N : ℕ) :
    pade22Vec (0 : EuclideanSpace ℝ (Fin N)) = WithLp.toLp 2 (fun _ ↦ (1 : ℝ)) := by
  ext i; simp

/-- Every coordinate of `Papers.arxiv_2507_22609.pade22Vec x` is strictly positive. -/
theorem pade22Vec_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    0 < pade22Vec x i :=
  pade22_pos (x i)

/-- `Papers.arxiv_2507_22609.pade22Vec` is globally `32`-Lipschitz on
`EuclideanSpace ℝ (Fin N)`. -/
theorem lipschitzWith_pade22Vec (N : ℕ) :
    LipschitzWith 32 (pade22Vec (N := N)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, NNReal.coe_ofNat,
    ← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _)), mul_pow,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := lipschitzWith_pade22.dist_le_mul (x i) (y i)
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat] at h1
  rw [PiLp.sub_apply, pade22Vec_apply, PiLp.sub_apply]
  have hsq : |pade22 (x i) - pade22 (y i)| ^ 2 ≤ (32 * |x i - y i|) ^ 2 :=
    sq_le_sq' (by linarith [abs_nonneg (pade22 (x i) - pade22 (y i)), abs_nonneg (x i - y i)]) h1
  simpa [sq_abs, mul_pow] using hsq

end Pade22

end Papers.arxiv_2507_22609
