module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran T. A. Nghia, Nghia V. Vo, Khoa V. H.
   Vu, "Nonsmooth Newton methods with effective subspaces for polyhedral regularization",
   arXiv:2511.16514, https://arxiv.org/abs/2511.16514. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Papers.arxiv_2511_16514.Defs
public import Papers.arxiv_2511_16514.SortedL1

/-!
# Support Functions and Basic Polyhedral Regularizers ($\ell_1$ and $\ell_\infty$)

Formalization of Proposition 4.1 and Section 4 Examples (i) and (ii) ($\ell_1$ and $\ell_\infty$
norm regularizers) of Tran T. A. Nghia, Nghia V. Vo, and Khoa V. H. Vu, *Nonsmooth Newton methods
with effective subspaces for polyhedral regularization* (`arXiv:2511.16514`).

## Main declarations

- **Support functions**: `subdifferential_charIndicator_eq_normalCone`,
  `fenchelConjugate_supportFun_eq_charIndicator`, `effectiveSubspace_supportFun`.
- **$\ell_1$ norm regularizer**: `l1Fun`, `lInfUnitBall`, `l1Fun_eq_supportFun_lInfUnitBall`,
  `fenchelConjugate_l1Fun`, `isPolyhedralConvexFun_l1Fun`, `mem_normalCone_lInfUnitBall_iff`,
  `mem_subdifferential_fenchelConjugate_l1Fun_iff`, `mem_effectiveSubspace_l1Fun_iff`.
- **$\ell_\infty$ norm regularizer**: `lInfNorm`, `lInfFun`, `l1UnitBall`,
  `lInfFun_eq_supportFun_l1UnitBall`, `fenchelConjugate_lInfFun`, `isPolyhedralConvexFun_lInfFun`,
  `mem_subdifferential_l1Fun_iff`, `normalCone_l1UnitBall_of_lt_one`,
  `effectiveSubspace_lInfFun_of_lt_one`, `normalCone_l1UnitBall_of_eq_one`,
  `effectiveSubspace_lInfFun_of_eq_one`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.16514v3`):

- Proposition 4.1: `subdifferential_charIndicator_eq_normalCone`,
  `fenchelConjugate_supportFun_eq_charIndicator`, `effectiveSubspace_supportFun`.
- Section 4, Eqs. (1)–(2): `l1Fun`, `lInfUnitBall`,
  `l1Fun_eq_supportFun_lInfUnitBall`, `fenchelConjugate_l1Fun`, `isPolyhedralConvexFun_l1Fun`,
  `mem_normalCone_lInfUnitBall_iff`, `mem_subdifferential_fenchelConjugate_l1Fun_iff`,
  `mem_effectiveSubspace_l1Fun_iff`.
- Section 4, Eqs. (3)–(6): `lInfNorm`, `lInfFun`, `l1UnitBall`,
  `lInfFun_eq_supportFun_l1UnitBall`, `fenchelConjugate_lInfFun`, `isPolyhedralConvexFun_lInfFun`,
  `mem_subdifferential_l1Fun_iff`, `normalCone_l1UnitBall_of_lt_one`,
  `effectiveSubspace_lInfFun_of_lt_one`, `normalCone_l1UnitBall_of_eq_one`,
  `effectiveSubspace_lInfFun_of_eq_one`.

## Formalization notes

1. In `arXiv:2511.16514v3`, Section 4, Example (ii) (Eqs. (4) and (6)), the formulas
   $N_{\mathbb{B}_{\|\cdot\|_1}}(z) = \mathrm{cone}(\partial\|\cdot\|_1(z))$ and
   $\mathrm{par}\,\partial g^*(z) = \mathbb{R}^{I(z)} \times
   \mathbb{R}(\mathrm{sign}(z_i))_{i \notin I(z)}$
   hold on the boundary $\|z\|_1 = 1$, whereas at interior points $\|z\|_1 < 1$ one has
   $N_{\mathbb{B}_{\|\cdot\|_1}}(z) = \{0\}$ and $\mathrm{par}\,\partial g^*(z) = \{0\}$.
   Both cases are formalized sharply here.
-/

public section

namespace Papers.arxiv_2511_16514

open Filter Set Topology
open scoped InnerProductSpace NNReal BigOperators

/-! ### Private Euclidean inner-product helpers -/

private lemma inner_eq_sum {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ i : Fin n, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

private lemma inner_single_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) (a : ℝ) :
    ⟪v, EuclideanSpace.single i a⟫_ℝ = v.ofLp i * a := by
  rw [inner_eq_sum]
  simp

private lemma realSign_mul_self_one {a : ℝ} (ha : a ≠ 0) : realSign a * realSign a = 1 := by
  rcases ha.lt_or_gt with h | h
  · rw [realSign_neg h]; norm_num
  · rw [realSign_pos h]; norm_num

private lemma eq_abs_mul_realSign (a : ℝ) : a = |a| * realSign a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · rw [abs_of_neg ha, realSign_neg ha]; ring
  · simp
  · rw [abs_of_pos ha, realSign_pos ha, mul_one]

/-! ### 1. Support Functions (Proposition 4.1) -/

section SupportFunctions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The subdifferential of the characteristic indicator of `C` equals the normal cone
`normalCone C`. -/
theorem subdifferential_charIndicator_eq_normalCone (C : Set H) (z : H) :
    TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator C) z =
      Optimization.normalCone C z := by
  ext v
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff, Optimization.mem_normalCone_iff]
  simp only [innerₗ_apply_apply, real_inner_comm]

/-- For a closed convex set `C` in a real Hilbert space, the Fenchel conjugate of its support
function is the characteristic indicator of `C`. -/
theorem fenchelConjugate_supportFun_eq_charIndicator [CompleteSpace H] {C : Set H}
    (hCconv : Convex ℝ C) (hCcl : IsClosed C) :
    TauCeti.fenchelConjugate (innerₗ H) (VariationalAnalysis.supportFun (innerₗ H) C) =
      VariationalAnalysis.charIndicator C :=
  VariationalAnalysis.fenchelConjugate_innerₗ_supportFun_eq_charIndicator hCconv hCcl

/-- **Proposition 4.1 (Support functions).** For a closed convex set `C` in a
real Hilbert space and any `z ∈ C`, the effective subspace of the support function `σ_C` at `z`
equals the linear span of the normal cone `N_C(z)`. -/
theorem effectiveSubspace_supportFun [CompleteSpace H] {C : Set H} (hCconv : Convex ℝ C)
    (hCcl : IsClosed C) {z : H} (hz : z ∈ C) :
    effectiveSubspace (VariationalAnalysis.supportFun (innerₗ H) C) z =
      Submodule.span ℝ (Optimization.normalCone C z) := by
  rw [effectiveSubspace_def, fenchelConjugate_supportFun_eq_charIndicator hCconv hCcl,
    subdifferential_charIndicator_eq_normalCone]
  exact vectorSpan_eq_span_of_zero_mem (Optimization.zero_mem_normalCone hz)

end SupportFunctions

/-! ### 2. $\ell_1$ Norm Regularizer (Section 4, Example (i)) -/

section L1Regularizer

/-- The extended-real $\ell_1$ norm regularizer `x ↦ ∑ i, |x i|` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def l1Fun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  ((∑ i : Fin n, |x.ofLp i| : ℝ) : EReal)

/-- Definitional unfolding of `l1Fun`. -/
theorem l1Fun_def (n : ℕ) :
    (l1Fun (n := n)) = fun x ↦ ((∑ i : Fin n, |x.ofLp i| : ℝ) : EReal) := by
  ext x; rw [l1Fun]

/-- Pointwise evaluation of `l1Fun`. -/
@[simp]
theorem l1Fun_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    l1Fun x = ((∑ i : Fin n, |x.ofLp i| : ℝ) : EReal) := by
  rw [l1Fun]

/-- The $\ell_\infty$ unit ball `{v | ∀ i, |v i| ≤ 1}` in `EuclideanSpace ℝ (Fin n)`. -/
def lInfUnitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∀ i : Fin n, |v.ofLp i| ≤ 1}

/-- Definitional unfolding of `lInfUnitBall`. -/
theorem lInfUnitBall_def (n : ℕ) :
    lInfUnitBall n = {v : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |v.ofLp i| ≤ 1} := by
  rw [lInfUnitBall]

/-- Membership characterization for `lInfUnitBall`. -/
@[simp]
theorem mem_lInfUnitBall_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ lInfUnitBall n ↔ ∀ i : Fin n, |v.ofLp i| ≤ 1 := by
  rw [lInfUnitBall]; rfl

/-- The zero vector lies in `lInfUnitBall n`. -/
theorem zero_mem_lInfUnitBall (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ lInfUnitBall n := by
  simp

/-- The $\ell_\infty$ unit ball is convex. -/
theorem convex_lInfUnitBall (n : ℕ) : Convex ℝ (lInfUnitBall n) := by
  intro u hu v hv a b ha hb hab i
  simp only [mem_lInfUnitBall_iff] at hu hv ⊢
  change |a * u.ofLp i + b * v.ofLp i| ≤ 1
  calc
    |a * u.ofLp i + b * v.ofLp i| ≤ |a * u.ofLp i| + |b * v.ofLp i| := abs_add_le _ _
    _ = a * |u.ofLp i| + b * |v.ofLp i| := by
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (hu i) ha)
      (mul_le_mul_of_nonneg_left (hv i) hb)
    _ = 1 := by linarith

/-- The $\ell_\infty$ unit ball is closed. -/
theorem isClosed_lInfUnitBall (n : ℕ) : IsClosed (lInfUnitBall n) := by
  have heq : lInfUnitBall n = ⋂ i : Fin n, {v : EuclideanSpace ℝ (Fin n) | |v.ofLp i| ≤ 1} := by
    ext v; simp
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
  exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i)).abs

/-- The $\ell_1$ norm is the support function of the $\ell_\infty$ unit ball (Section 4, Eq. (1)).
-/
theorem l1Fun_eq_supportFun_lInfUnitBall (n : ℕ) :
    (l1Fun (n := n)) =
      VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin n))) (lInfUnitBall n) := by
  ext x
  refine le_antisymm ?_ ?_
  · let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i ↦ realSign (x.ofLp i))
    have hv : v ∈ lInfUnitBall n := fun i ↦ abs_realSign_le_one (x.ofLp i)
    have hinner : innerₗ (EuclideanSpace ℝ (Fin n)) v x = ∑ i : Fin n, |x.ofLp i| := by
      change ⟪v, x⟫_ℝ = _
      rw [inner_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ realSign_mul_self_eq_abs (x.ofLp i)
    rw [l1Fun_apply, ← hinner]
    exact VariationalAnalysis.le_supportFun (innerₗ (EuclideanSpace ℝ (Fin n))) hv x
  · rw [VariationalAnalysis.supportFun_le_iff]
    intro v hv
    rw [l1Fun_apply, EReal.coe_le_coe_iff]
    change ⟪v, x⟫_ℝ ≤ ∑ i : Fin n, |x.ofLp i|
    rw [inner_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      v.ofLp i * x.ofLp i ≤ |v.ofLp i * x.ofLp i| := le_abs_self _
      _ = |v.ofLp i| * |x.ofLp i| := abs_mul _ _
      _ ≤ 1 * |x.ofLp i| := mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)
      _ = |x.ofLp i| := one_mul _

/-- **Fenchel conjugate of the $\ell_1$ norm (Section 4, Eq. (1)).** The conjugate of `l1Fun` is
the characteristic indicator of `lInfUnitBall n`. -/
theorem fenchelConjugate_l1Fun (n : ℕ) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (l1Fun (n := n)) =
      VariationalAnalysis.charIndicator (lInfUnitBall n) := by
  rw [l1Fun_eq_supportFun_lInfUnitBall]
  exact fenchelConjugate_supportFun_eq_charIndicator
    (convex_lInfUnitBall n) (isClosed_lInfUnitBall n)

/-- The $\ell_1$ norm regularizer is a polyhedral convex function. -/
theorem isPolyhedralConvexFun_l1Fun (n : ℕ) :
    VariationalAnalysis.IsPolyhedralConvexFun (l1Fun (n := n)) := by
  rw [VariationalAnalysis.isPolyhedralConvexFun_iff]
  refine ⟨TauCeti.isProper_coe _, ?_⟩
  let u : (Fin n → Bool) → EuclideanSpace ℝ (Fin n) :=
    fun s ↦ WithLp.toLp 2 (fun i ↦ if s i then (1 : ℝ) else -1)
  let aff : (Fin n → Bool) → (EuclideanSpace ℝ (Fin n) × ℝ →ᴬ[ℝ] ℝ) := fun s ↦
    ((innerSL ℝ (u s)).comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) -
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).toContinuousAffineMap
  have hepi : {p : EuclideanSpace ℝ (Fin n) × ℝ | l1Fun p.1 ≤ (p.2 : EReal)} =
      {p : EuclideanSpace ℝ (Fin n) × ℝ | ∀ s : Fin n → Bool, aff s p ≤ 0} := by
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, l1Fun_apply, EReal.coe_le_coe_iff, aff,
      ContinuousLinearMap.coe_toContinuousAffineMap, sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, sub_nonpos]
    constructor
    · intro h s
      rw [inner_eq_sum]
      refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) h
      by_cases hs : s i
      · simp [u, hs, le_abs_self]
      · simp [u, hs, neg_le_abs]
    · intro h
      let s : Fin n → Bool := fun i ↦ decide (0 ≤ x.ofLp i)
      have hs := h s
      rw [inner_eq_sum] at hs
      have hsum : ∑ i : Fin n, (u s).ofLp i * x.ofLp i = ∑ i : Fin n, |x.ofLp i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hx : 0 ≤ x.ofLp i
        · simp [u, s, hx, abs_of_nonneg hx]
        · have hlt : x.ofLp i < 0 := not_le.mp hx
          simp [u, s, hx, abs_of_neg hlt]
      rwa [hsum] at hs
  rw [hepi]
  exact TauCeti.isConvexPolyhedron_setOf_forall aff

/-- Coordinate characterization of the normal cone to the $\ell_\infty$ unit ball. -/
theorem mem_normalCone_lInfUnitBall_iff {n : ℕ} {z x : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ lInfUnitBall n) :
    x ∈ Optimization.normalCone (lInfUnitBall n) z ↔
      (∀ i : Fin n, |z.ofLp i| < 1 → x.ofLp i = 0) ∧
      (∀ i : Fin n, |z.ofLp i| = 1 → 0 ≤ x.ofLp i * z.ofLp i) := by
  rw [Optimization.mem_normalCone_iff]
  constructor
  · rintro ⟨-, hnorm⟩
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · set ε : ℝ := (1 - |z.ofLp i|) / 2 with hε_def
      have hε : 0 < ε := by linarith
      have hstep (σ : ℝ) (hσ : |σ| = 1) : σ * ε * x.ofLp i ≤ 0 := by
        let y : EuclideanSpace ℝ (Fin n) := z + (σ * ε) • EuclideanSpace.single i 1
        have hy : y ∈ lInfUnitBall n := fun j ↦ by
          by_cases hji : j = i
          · subst hji
            have hyj : y.ofLp j = z.ofLp j + σ * ε := by simp [y]
            rw [hyj]
            calc
              |z.ofLp j + σ * ε| ≤ |z.ofLp j| + |σ * ε| := abs_add_le _ _
              _ = |z.ofLp j| + ε := by rw [abs_mul, hσ, one_mul, abs_of_pos hε]
              _ ≤ 1 := by linarith
          · have hyj : y.ofLp j = z.ofLp j := by simp [y, hji]
            rw [hyj]; exact hz j
        have hle := hnorm y hy
        have hsub : y - z = (σ * ε) • EuclideanSpace.single i 1 := by simp [y]
        rw [hsub, real_inner_smul_right, inner_single_right, mul_one] at hle
        linarith
      have hpos := hstep 1 (by norm_num)
      have hneg := hstep (-1) (by norm_num)
      nlinarith
    · let y : EuclideanSpace ℝ (Fin n) := z - z.ofLp i • EuclideanSpace.single i 1
      have hy : y ∈ lInfUnitBall n := fun j ↦ by
        by_cases hji : j = i
        · subst hji
          have hyj : y.ofLp j = 0 := by simp [y]
          rw [hyj]; norm_num
        · have hyj : y.ofLp j = z.ofLp j := by simp [y, hji]
          rw [hyj]; exact hz j
      have hle := hnorm y hy
      have hsub : y - z = -(z.ofLp i • EuclideanSpace.single i 1) := by simp [y]
      rw [hsub, inner_neg_right, real_inner_smul_right, inner_single_right, mul_one] at hle
      linarith
  · rintro ⟨hstrict, heq⟩
    refine ⟨hz, fun y hy ↦ ?_⟩
    rw [inner_eq_sum]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    change x.ofLp i * (y.ofLp i - z.ofLp i) ≤ 0
    rcases (hz i).lt_or_eq with hlt | h1
    · rw [hstrict i hlt, zero_mul]
    · have hprod := heq i h1
      rcases eq_or_eq_neg_of_abs_eq h1 with hpos | hneg
      · rw [hpos, mul_one] at hprod
        have hyi : y.ofLp i ≤ 1 := (le_abs_self _).trans (hy i)
        rw [hpos]
        exact mul_nonpos_of_nonneg_of_nonpos hprod (sub_nonpos.mpr hyi)
      · rw [hneg] at hprod
        have hxi : x.ofLp i ≤ 0 := by linarith
        have hyi : -1 ≤ y.ofLp i := (neg_le_neg (hy i)).trans (neg_abs_le _)
        rw [hneg]
        exact mul_nonpos_of_nonpos_of_nonneg hxi (by linarith)

/-- Exact subdifferential of the Fenchel conjugate `(l1Fun)*` at `z ∈ lInfUnitBall n`. -/
theorem mem_subdifferential_fenchelConjugate_l1Fun_iff {n : ℕ} {z x : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ lInfUnitBall n) :
    x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) l1Fun) z ↔
      (∀ i : Fin n, |z.ofLp i| < 1 → x.ofLp i = 0) ∧
      (∀ i : Fin n, |z.ofLp i| = 1 → 0 ≤ x.ofLp i * z.ofLp i) := by
  rw [fenchelConjugate_l1Fun, subdifferential_charIndicator_eq_normalCone,
    mem_normalCone_lInfUnitBall_iff hz]

/-- **Effective subspace of the $\ell_1$ norm (Section 4, Eq. (2)).** For `z ∈ lInfUnitBall n`,
`x ∈ effectiveSubspace l1Fun z` iff `x_i = 0` for every index `i` with `|z_i| < 1`. -/
theorem mem_effectiveSubspace_l1Fun_iff {n : ℕ} {z x : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ lInfUnitBall n) :
    x ∈ effectiveSubspace l1Fun z ↔ ∀ i : Fin n, |z.ofLp i| < 1 → x.ofLp i = 0 := by
  rw [effectiveSubspace_def, fenchelConjugate_l1Fun, subdifferential_charIndicator_eq_normalCone,
    mem_vectorSpan_iff_exists_sub_of_convex_cone (Optimization.zero_mem_normalCone hz)
      (fun u hu v hv ↦ Optimization.add_mem_normalCone hu hv)
      (fun t ht u hu ↦ Optimization.smul_mem_normalCone ht hu)]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩ i hi
    have hp0 := ((mem_normalCone_lInfUnitBall_iff hz).mp hp).1 i hi
    have hq0 := ((mem_normalCone_lInfUnitBall_iff hz).mp hq).1 i hi
    change p.ofLp i - q.ofLp i = 0
    rw [hp0, hq0, sub_self]
  · intro hx
    let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
      if |z.ofLp i| < 1 then 0 else max (x.ofLp i * z.ofLp i) 0 * z.ofLp i
    let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
      if |z.ofLp i| < 1 then 0 else max (-(x.ofLp i * z.ofLp i)) 0 * z.ofLp i
    have hp : p ∈ Optimization.normalCone (lInfUnitBall n) z := by
      rw [mem_normalCone_lInfUnitBall_iff hz]
      refine ⟨fun i hi ↦ by simp [p, hi], fun i hi ↦ ?_⟩
      have hnot : ¬ |z.ofLp i| < 1 := not_lt.mpr hi.ge
      have hz2 : z.ofLp i * z.ofLp i = 1 := by
        rw [← sq, ← sq_abs, hi]; norm_num
      simp only [p, hnot, ite_false]
      rw [mul_assoc, hz2, mul_one]
      exact le_max_right _ _
    have hq : q ∈ Optimization.normalCone (lInfUnitBall n) z := by
      rw [mem_normalCone_lInfUnitBall_iff hz]
      refine ⟨fun i hi ↦ by simp [q, hi], fun i hi ↦ ?_⟩
      have hnot : ¬ |z.ofLp i| < 1 := not_lt.mpr hi.ge
      have hz2 : z.ofLp i * z.ofLp i = 1 := by
        rw [← sq, ← sq_abs, hi]; norm_num
      simp only [q, hnot, ite_false]
      rw [mul_assoc, hz2, mul_one]
      exact le_max_right _ _
    refine ⟨p, hp, q, hq, ?_⟩
    ext i
    change x.ofLp i = p.ofLp i - q.ofLp i
    rcases (hz i).lt_or_eq with hlt | h1
    · simp [p, q, hlt, hx i hlt]
    · have hnot : ¬ |z.ofLp i| < 1 := not_lt.mpr h1.ge
      have hz2 : z.ofLp i * z.ofLp i = 1 := by
        rw [← sq, ← sq_abs, h1]; norm_num
      simp only [p, q, hnot, ite_false]
      have hdiff : max (x.ofLp i * z.ofLp i) 0 - max (-(x.ofLp i * z.ofLp i)) 0 =
          x.ofLp i * z.ofLp i := by
        rcases le_total 0 (x.ofLp i * z.ofLp i) with h | h
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
      calc
        x.ofLp i = x.ofLp i * (z.ofLp i * z.ofLp i) := by rw [hz2, mul_one]
        _ = (x.ofLp i * z.ofLp i) * z.ofLp i := by ring
        _ = (max (x.ofLp i * z.ofLp i) 0 - max (-(x.ofLp i * z.ofLp i)) 0) * z.ofLp i := by
          rw [hdiff]
        _ = max (x.ofLp i * z.ofLp i) 0 * z.ofLp i -
            max (-(x.ofLp i * z.ofLp i)) 0 * z.ofLp i := by ring

end L1Regularizer

/-! ### 3. $\ell_\infty$ Norm Regularizer (Section 4, Example (ii)) -/

section LInfRegularizer

/-- The real-valued $\ell_\infty$ norm on `EuclideanSpace ℝ (Fin n)` (equal to `0` when `n = 0`).
-/
noncomputable def lInfNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : (Finset.univ : Finset (Fin n)).Nonempty then
    Finset.univ.sup' h fun i ↦ |x.ofLp i|
  else 0

/-- Definitional unfolding of `lInfNorm`. -/
theorem lInfNorm_def (n : ℕ) :
    (lInfNorm (n := n)) = fun x ↦
      if h : (Finset.univ : Finset (Fin n)).Nonempty then
        Finset.univ.sup' h fun i ↦ |x.ofLp i|
      else 0 := by
  ext x; rw [lInfNorm]

/-- The $\ell_\infty$ norm is always nonnegative. -/
theorem lInfNorm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ lInfNorm x := by
  rw [lInfNorm]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |x.ofLp j|) hi)
  · exact le_rfl

/-- Every coordinate absolute value is bounded by `lInfNorm x`. -/
theorem abs_le_lInfNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ lInfNorm x := by
  have h : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  rw [lInfNorm, dite_eq_left h]
  exact Finset.le_sup' (fun j ↦ |x.ofLp j|) (Finset.mem_univ i)

/-- Upper-bound characterization of `lInfNorm x` for nonnegative bounds `r`. -/
theorem lInfNorm_le_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 ≤ r) :
    lInfNorm x ≤ r ↔ ∀ i : Fin n, |x.ofLp i| ≤ r := by
  rw [lInfNorm]
  split_ifs with h
  · simp [Finset.sup'_le_iff]
  · simp only [hr, true_iff]
    intro i
    exact absurd ⟨i, Finset.mem_univ i⟩ h

/-- The extended-real $\ell_\infty$ norm regularizer on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def lInfFun {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (lInfNorm x : EReal)

/-- Definitional unfolding of `lInfFun`. -/
theorem lInfFun_def (n : ℕ) :
    (lInfFun (n := n)) = fun x ↦ (lInfNorm x : EReal) := by
  ext x; rw [lInfFun]

/-- Pointwise evaluation of `lInfFun`. -/
@[simp]
theorem lInfFun_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    lInfFun x = (lInfNorm x : EReal) := by
  rw [lInfFun]

/-- The $\ell_1$ unit ball `{v | ∑ i, |v i| ≤ 1}` in `EuclideanSpace ℝ (Fin n)`. -/
def l1UnitBall (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {v | ∑ i : Fin n, |v.ofLp i| ≤ 1}

/-- Definitional unfolding of `l1UnitBall`. -/
theorem l1UnitBall_def (n : ℕ) :
    l1UnitBall n = {v : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, |v.ofLp i| ≤ 1} := by
  rw [l1UnitBall]

/-- Membership characterization for `l1UnitBall`. -/
@[simp]
theorem mem_l1UnitBall_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ l1UnitBall n ↔ ∑ i : Fin n, |v.ofLp i| ≤ 1 := by
  rw [l1UnitBall]; rfl

/-- The zero vector lies in `l1UnitBall n`. -/
theorem zero_mem_l1UnitBall (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ l1UnitBall n := by
  simp

/-- The $\ell_1$ unit ball is convex. -/
theorem convex_l1UnitBall (n : ℕ) : Convex ℝ (l1UnitBall n) := by
  intro u hu v hv a b ha hb hab
  simp only [mem_l1UnitBall_iff] at hu hv ⊢
  calc
    ∑ i : Fin n, |(a • u + b • v).ofLp i|
        = ∑ i : Fin n, |a * u.ofLp i + b * v.ofLp i| := rfl
    _ ≤ ∑ i : Fin n, (a * |u.ofLp i| + b * |v.ofLp i|) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      calc
        |a * u.ofLp i + b * v.ofLp i| ≤ |a * u.ofLp i| + |b * v.ofLp i| := abs_add_le _ _
        _ = a * |u.ofLp i| + b * |v.ofLp i| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ = a * (∑ i : Fin n, |u.ofLp i|) + b * (∑ i : Fin n, |v.ofLp i|) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hv hb)
    _ = 1 := by linarith

/-- The $\ell_1$ unit ball is closed. -/
theorem isClosed_l1UnitBall (n : ℕ) : IsClosed (l1UnitBall n) := by
  refine isClosed_le ?_ continuous_const
  have hcont (s : Finset (Fin n)) :
      Continuous fun v : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, |v.ofLp i| := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s has ih =>
      simpa [Finset.sum_insert has, Pi.add_def] using
        ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) a).abs).add ih
  exact hcont Finset.univ

/-- The $\ell_\infty$ norm is the support function of the $\ell_1$ unit ball. -/
theorem lInfFun_eq_supportFun_l1UnitBall (n : ℕ) :
    (lInfFun (n := n)) =
      VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin n))) (l1UnitBall n) := by
  ext x
  refine le_antisymm ?_ ?_
  · rw [lInfFun_apply, lInfNorm]
    split_ifs with h
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' h (fun i ↦ |x.ofLp i|)
      let v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i₀ (realSign (x.ofLp i₀))
      have hv : v ∈ l1UnitBall n := by
        rw [mem_l1UnitBall_iff]
        have hsum : ∑ i : Fin n, |v.ofLp i| = |realSign (x.ofLp i₀)| := by
          rw [Finset.sum_eq_single i₀]
          · simp [v]
          · intro j _ hji; simp [v, hji]
          · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
        rw [hsum]
        exact abs_realSign_le_one _
      have hinner : innerₗ (EuclideanSpace ℝ (Fin n)) v x = |x.ofLp i₀| := by
        change ⟪v, x⟫_ℝ = _
        rw [real_inner_comm, inner_single_right, mul_comm, realSign_mul_self_eq_abs]
      rw [hi₀, ← hinner]
      exact VariationalAnalysis.le_supportFun (innerₗ (EuclideanSpace ℝ (Fin n))) hv x
    · have hinner : innerₗ (EuclideanSpace ℝ (Fin n)) 0 x = 0 := by simp
      rw [← hinner]
      exact VariationalAnalysis.le_supportFun (innerₗ (EuclideanSpace ℝ (Fin n)))
        (zero_mem_l1UnitBall n) x
  · rw [VariationalAnalysis.supportFun_le_iff]
    intro v hv
    rw [lInfFun_apply, EReal.coe_le_coe_iff]
    change ⟪v, x⟫_ℝ ≤ lInfNorm x
    rw [inner_eq_sum]
    calc
      ∑ i : Fin n, v.ofLp i * x.ofLp i
          ≤ ∑ i : Fin n, |v.ofLp i| * lInfNorm x := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc
          v.ofLp i * x.ofLp i ≤ |v.ofLp i * x.ofLp i| := le_abs_self _
          _ = |v.ofLp i| * |x.ofLp i| := abs_mul _ _
          _ ≤ |v.ofLp i| * lInfNorm x :=
            mul_le_mul_of_nonneg_left (abs_le_lInfNorm x i) (abs_nonneg _)
      _ = (∑ i : Fin n, |v.ofLp i|) * lInfNorm x := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * lInfNorm x := mul_le_mul_of_nonneg_right hv (lInfNorm_nonneg x)
      _ = lInfNorm x := one_mul _

/-- **Fenchel conjugate of the $\ell_\infty$ norm.** The conjugate of `lInfFun` is the
characteristic indicator of `l1UnitBall n`. -/
theorem fenchelConjugate_lInfFun (n : ℕ) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin n))) (lInfFun (n := n)) =
      VariationalAnalysis.charIndicator (l1UnitBall n) := by
  rw [lInfFun_eq_supportFun_l1UnitBall]
  exact fenchelConjugate_supportFun_eq_charIndicator (convex_l1UnitBall n) (isClosed_l1UnitBall n)

/-- The $\ell_\infty$ norm regularizer is a polyhedral convex function. -/
theorem isPolyhedralConvexFun_lInfFun (n : ℕ) :
    VariationalAnalysis.IsPolyhedralConvexFun (lInfFun (n := n)) := by
  rw [VariationalAnalysis.isPolyhedralConvexFun_iff]
  refine ⟨TauCeti.isProper_coe _, ?_⟩
  let fPos : Fin n → (EuclideanSpace ℝ (Fin n) × ℝ →ᴬ[ℝ] ℝ) := fun i ↦
    ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) -
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).toContinuousAffineMap
  let fNeg : Fin n → (EuclideanSpace ℝ (Fin n) × ℝ →ᴬ[ℝ] ℝ) := fun i ↦
    ((innerSL ℝ (EuclideanSpace.single i (-1 : ℝ))).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin n)) ℝ) -
      ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ).toContinuousAffineMap
  let fZero : EuclideanSpace ℝ (Fin n) × ℝ →ᴬ[ℝ] ℝ :=
    (-(ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ)).toContinuousAffineMap
  have hepi : {p : EuclideanSpace ℝ (Fin n) × ℝ | lInfFun p.1 ≤ (p.2 : EReal)} =
      ({p | fZero p ≤ 0} ∩ {p | ∀ i : Fin n, fPos i p ≤ 0}) ∩
        {p | ∀ i : Fin n, fNeg i p ≤ 0} := by
    ext ⟨x, t⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, lInfFun_apply, EReal.coe_le_coe_iff,
      fZero, fPos, fNeg, ContinuousLinearMap.coe_toContinuousAffineMap,
      neg_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', innerSL_apply_apply, Left.neg_nonpos_iff, sub_nonpos]
    have hpos (i : Fin n) : ⟪EuclideanSpace.single i (1 : ℝ), x⟫_ℝ = x.ofLp i := by
      rw [real_inner_comm, inner_single_right, mul_one]
    have hneg (i : Fin n) : ⟪EuclideanSpace.single i (-1 : ℝ), x⟫_ℝ = -x.ofLp i := by
      rw [real_inner_comm, inner_single_right]; ring
    simp only [hpos, hneg]
    constructor
    · intro h
      have ht : 0 ≤ t := (lInfNorm_nonneg x).trans h
      have hall := (lInfNorm_le_iff ht).mp h
      exact ⟨⟨ht, fun i ↦ (le_abs_self _).trans (hall i)⟩,
        fun i ↦ (neg_le_abs _).trans (hall i)⟩
    · rintro ⟨⟨ht, h1⟩, h2⟩
      exact (lInfNorm_le_iff ht).mpr fun i ↦ abs_le.mpr ⟨by linarith [h2 i], h1 i⟩
  rw [hepi]
  exact ((TauCeti.isConvexPolyhedron_setOf_le fZero).inter
    (TauCeti.isConvexPolyhedron_setOf_forall fPos)).inter
    (TauCeti.isConvexPolyhedron_setOf_forall fNeg)

/-- Coordinate characterization of the subdifferential `∂‖·‖₁(z)` (Section 4, Eq. (4)). -/
theorem mem_subdifferential_l1Fun_iff {n : ℕ} {z x : EuclideanSpace ℝ (Fin n)} :
    x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) l1Fun z ↔
      (∀ i : Fin n, z.ofLp i = 0 → |x.ofLp i| ≤ 1) ∧
      (∀ i : Fin n, z.ofLp i ≠ 0 → x.ofLp i = realSign (z.ofLp i)) := by
  rw [TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq, fenchelConjugate_l1Fun]
  by_cases hx : x ∈ lInfUnitBall n
  · rw [VariationalAnalysis.charIndicator_of_mem hx, add_zero, l1Fun_apply,
      innerₗ_apply_apply, EReal.coe_eq_coe_iff, inner_eq_sum]
    constructor
    · intro hsum
      refine ⟨fun i _ ↦ hx i, fun i hi ↦ ?_⟩
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)), z.ofLp j * x.ofLp j ≤ |z.ofLp j| :=
        fun j _ ↦ by
          calc
            z.ofLp j * x.ofLp j ≤ |z.ofLp j * x.ofLp j| := le_abs_self _
            _ = |z.ofLp j| * |x.ofLp j| := abs_mul _ _
            _ ≤ |z.ofLp j| * 1 := mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
            _ = |z.ofLp j| := mul_one _
      have heq_all := (Finset.sum_eq_sum_iff_of_le hterm).mp hsum.symm
      have hi_eq := heq_all i (Finset.mem_univ i)
      have h0 : (x.ofLp i - realSign (z.ofLp i)) * z.ofLp i = 0 := by
        rw [sub_mul, mul_comm (x.ofLp i), hi_eq, realSign_mul_self_eq_abs, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hi)
    · rintro ⟨-, hnz⟩
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : z.ofLp i = 0
      · simp [hi]
      · rw [hnz i hi, mul_comm, realSign_mul_self_eq_abs]
  · rw [VariationalAnalysis.charIndicator_of_notMem hx, l1Fun_apply,
      EReal.coe_add_top, eq_comm]
    refine ⟨fun h ↦ absurd h (EReal.coe_ne_top _), ?_⟩
    rintro ⟨h0, hnz⟩
    exfalso
    refine hx fun i ↦ ?_
    by_cases hi : z.ofLp i = 0
    · exact h0 i hi
    · rw [hnz i hi]; exact abs_realSign_le_one _

/-- **Interior case for $\ell_1$ unit ball (Erratum #1).** At any interior point `∑ i, |z i| < 1`,
the normal cone to `l1UnitBall n` is `{0}`. -/
theorem normalCone_l1UnitBall_of_lt_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ∑ i : Fin n, |z.ofLp i| < 1) :
    Optimization.normalCone (l1UnitBall n) z = {0} := by
  have hz_mem : z ∈ l1UnitBall n := hz.le
  ext v
  simp only [Set.mem_singleton_iff]
  constructor
  · intro hv
    rw [Optimization.mem_normalCone_iff] at hv
    set ε : ℝ := 1 - ∑ i : Fin n, |z.ofLp i|
    have hε : 0 < ε := sub_pos.mpr hz
    ext i
    change v.ofLp i = 0
    have hstep (σ : ℝ) (hσ : |σ| = 1) : σ * ε * v.ofLp i ≤ 0 := by
      let y : EuclideanSpace ℝ (Fin n) := z + (σ * ε) • EuclideanSpace.single i 1
      have hy : y ∈ l1UnitBall n := by
        rw [mem_l1UnitBall_iff]
        calc
          ∑ j : Fin n, |y.ofLp j|
              ≤ ∑ j : Fin n, (|z.ofLp j| + |((σ * ε) • EuclideanSpace.single i 1).ofLp j|) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact abs_add_le (z.ofLp j) (((σ * ε) • EuclideanSpace.single i 1).ofLp j)
          _ = (∑ j : Fin n, |z.ofLp j|) +
              ∑ j : Fin n, |((σ * ε) • EuclideanSpace.single i 1).ofLp j| :=
            Finset.sum_add_distrib
          _ = (∑ j : Fin n, |z.ofLp j|) + ε := by
            congr 1
            have hsingle :
                ∑ j : Fin n, |((σ * ε) • EuclideanSpace.single i 1).ofLp j| = |σ * ε| := by
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hji; simp [hji]
              · intro hmem; exact absurd (Finset.mem_univ i) hmem
            rw [hsingle, abs_mul, hσ, one_mul, abs_of_pos hε]
          _ = 1 := by simp [ε]
      have hle := hv.2 y hy
      have hsub : y - z = (σ * ε) • EuclideanSpace.single i 1 := by simp [y]
      rw [hsub, real_inner_smul_right, inner_single_right, mul_one] at hle
      linarith
    have hpos := hstep 1 (by norm_num)
    have hneg := hstep (-1) (by norm_num)
    nlinarith
  · rintro rfl
    exact Optimization.zero_mem_normalCone hz_mem

/-- **Interior case for $\ell_\infty$ effective subspace (Erratum #1).** At any interior point
`∑ i, |z i| < 1` of the $\ell_1$ unit ball, `effectiveSubspace lInfFun z = ⊥`. -/
theorem effectiveSubspace_lInfFun_of_lt_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ∑ i : Fin n, |z.ofLp i| < 1) :
    effectiveSubspace lInfFun z = ⊥ := by
  rw [lInfFun_eq_supportFun_l1UnitBall,
    effectiveSubspace_supportFun (convex_l1UnitBall n) (isClosed_l1UnitBall n) hz.le,
    normalCone_l1UnitBall_of_lt_one hz]
  simp

private lemma mem_normalCone_l1UnitBall_of_eq_one_iff {n : ℕ} {z v : EuclideanSpace ℝ (Fin n)}
    (hz : ∑ i : Fin n, |z.ofLp i| = 1) :
    v ∈ Optimization.normalCone (l1UnitBall n) z ↔
      ∃ t : ℝ, 0 ≤ t ∧
        (∀ i : Fin n, z.ofLp i = 0 → |v.ofLp i| ≤ t) ∧
        (∀ i : Fin n, z.ofLp i ≠ 0 → v.ofLp i = t * realSign (z.ofLp i)) := by
  have hz_mem : z ∈ l1UnitBall n := hz.le
  constructor
  · intro hv
    rw [Optimization.mem_normalCone_iff] at hv
    have hex : ∃ i₀ : Fin n, z.ofLp i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ i : Fin n, |z.ofLp i| = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hall i, abs_zero]
      linarith
    obtain ⟨i₀, hi₀⟩ := hex
    have hi₀_pos : 0 < |z.ofLp i₀| := abs_pos.mpr hi₀
    set t : ℝ := v.ofLp i₀ * realSign (z.ofLp i₀)
    have ht_nonneg : 0 ≤ t := by
      let y : EuclideanSpace ℝ (Fin n) := z - z.ofLp i₀ • EuclideanSpace.single i₀ 1
      have hy : y ∈ l1UnitBall n := by
        rw [mem_l1UnitBall_iff]
        calc
          ∑ j : Fin n, |y.ofLp j| ≤ ∑ j : Fin n, |z.ofLp j| := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            by_cases hji : j = i₀
            · subst hji; simp [y]
            · simp [y, hji]
          _ = 1 := hz
      have hle := hv.2 y hy
      have hsub : y - z = -(z.ofLp i₀ • EuclideanSpace.single i₀ 1) := by simp [y]
      rw [hsub, inner_neg_right, real_inner_smul_right, inner_single_right, mul_one] at hle
      have hprod : 0 ≤ v.ofLp i₀ * z.ofLp i₀ := by linarith
      rw [eq_abs_mul_realSign (z.ofLp i₀)] at hprod
      have hmul : 0 ≤ |z.ofLp i₀| * t := by linarith
      exact nonneg_of_mul_nonneg_right hmul hi₀_pos
    have hshift_le (a b : Fin n) (ha : z.ofLp a ≠ 0) (hb : z.ofLp b ≠ 0) :
        v.ofLp b * realSign (z.ofLp b) ≤ v.ofLp a * realSign (z.ofLp a) := by
      by_cases hab : a = b
      · rw [hab]
      · set ε : ℝ := |z.ofLp a|
        have hε : 0 < ε := abs_pos.mpr ha
        let y : EuclideanSpace ℝ (Fin n) :=
          z - (ε * realSign (z.ofLp a)) • EuclideanSpace.single a 1 +
            (ε * realSign (z.ofLp b)) • EuclideanSpace.single b 1
        have hy : y ∈ l1UnitBall n := by
          rw [mem_l1UnitBall_iff]
          have hya : |y.ofLp a| = 0 := by
            have h1 : y.ofLp a = z.ofLp a - ε * realSign (z.ofLp a) := by
              simp [y, hab]
            rw [h1, ← eq_abs_mul_realSign (z.ofLp a), sub_self, abs_zero]
          have hyb : |y.ofLp b| = |z.ofLp b| + ε := by
            have h1 : y.ofLp b = z.ofLp b + ε * realSign (z.ofLp b) := by
              simp [y, Ne.symm hab]
            have h2 : y.ofLp b = (|z.ofLp b| + ε) * realSign (z.ofLp b) := by
              rw [h1]
              nth_rw 1 [eq_abs_mul_realSign (z.ofLp b)]
              ring
            rw [h2, abs_mul, abs_realSign_of_ne_zero hb, mul_one,
              abs_of_nonneg (by positivity)]
          have hy_other : ∀ j : Fin n, j ≠ a → j ≠ b → |y.ofLp j| = |z.ofLp j| := by
            intro j hja hjb
            have h1 : y.ofLp j = z.ofLp j := by simp [y, hja, hjb]
            rw [h1]
          have hsum_eq : ∑ j : Fin n, |y.ofLp j| = ∑ j : Fin n, |z.ofLp j| := by
            have hsum_y : ∑ j : Fin n, |y.ofLp j| =
                |y.ofLp a| + |y.ofLp b| +
                  ∑ j ∈ (Finset.univ.erase a).erase b, |y.ofLp j| := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              have hb_mem : b ∈ Finset.univ.erase a :=
                Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
              rw [← Finset.add_sum_erase _ _ hb_mem]; ring
            have hsum_z : ∑ j : Fin n, |z.ofLp j| =
                |z.ofLp a| + |z.ofLp b| +
                  ∑ j ∈ (Finset.univ.erase a).erase b, |z.ofLp j| := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              have hb_mem : b ∈ Finset.univ.erase a :=
                Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩
              rw [← Finset.add_sum_erase _ _ hb_mem]; ring
            rw [hsum_y, hsum_z, hya, hyb]
            have hrest :
                ∑ j ∈ (Finset.univ.erase a).erase b, |y.ofLp j| =
                  ∑ j ∈ (Finset.univ.erase a).erase b, |z.ofLp j| := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjb : j ≠ b := (Finset.mem_erase.mp hj).1
              have hja : j ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
              exact hy_other j hja hjb
            rw [hrest]; ring
          rw [hsum_eq, hz]
        have hle := hv.2 y hy
        have hsub : y - z =
            -((ε * realSign (z.ofLp a)) • EuclideanSpace.single a 1) +
              (ε * realSign (z.ofLp b)) • EuclideanSpace.single b 1 := by
          simp only [y]; abel
        rw [hsub, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
          inner_single_right, inner_single_right, mul_one, mul_one] at hle
        nlinarith
    refine ⟨t, ht_nonneg, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · have hji₀ : j ≠ i₀ := fun h ↦ hi₀ (h ▸ hj)
      set ε : ℝ := |z.ofLp i₀|
      have hstep (σ : ℝ) (hσ : |σ| = 1) : σ * v.ofLp j ≤ t := by
        let y : EuclideanSpace ℝ (Fin n) :=
          z - (ε * realSign (z.ofLp i₀)) • EuclideanSpace.single i₀ 1 +
            (σ * ε) • EuclideanSpace.single j 1
        have hy : y ∈ l1UnitBall n := by
          rw [mem_l1UnitBall_iff]
          have hyi₀ : |y.ofLp i₀| = 0 := by
            have h1 : y.ofLp i₀ = z.ofLp i₀ - ε * realSign (z.ofLp i₀) := by
              simp [y, Ne.symm hji₀]
            rw [h1, ← eq_abs_mul_realSign (z.ofLp i₀), sub_self, abs_zero]
          have hyj : |y.ofLp j| = ε := by
            have h1 : y.ofLp j = σ * ε := by simp [y, hji₀, hj]
            rw [h1, abs_mul, hσ, one_mul, abs_of_pos hi₀_pos]
          have hsum_y : ∑ k : Fin n, |y.ofLp k| =
              |y.ofLp i₀| + |y.ofLp j| +
                ∑ k ∈ (Finset.univ.erase i₀).erase j, |y.ofLp k| := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have hj_mem : j ∈ Finset.univ.erase i₀ :=
              Finset.mem_erase.mpr ⟨hji₀, Finset.mem_univ j⟩
            rw [← Finset.add_sum_erase _ _ hj_mem]; ring
          have hsum_z : ∑ k : Fin n, |z.ofLp k| =
              |z.ofLp i₀| + |z.ofLp j| +
                ∑ k ∈ (Finset.univ.erase i₀).erase j, |z.ofLp k| := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            have hj_mem : j ∈ Finset.univ.erase i₀ :=
              Finset.mem_erase.mpr ⟨hji₀, Finset.mem_univ j⟩
            rw [← Finset.add_sum_erase _ _ hj_mem]; ring
          have hrest :
              ∑ k ∈ (Finset.univ.erase i₀).erase j, |y.ofLp k| =
                ∑ k ∈ (Finset.univ.erase i₀).erase j, |z.ofLp k| := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
            have hki₀ : k ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
            have h1 : y.ofLp k = z.ofLp k := by simp [y, hkj, hki₀]
            rw [h1]
          rw [hsum_y, hyi₀, hyj, hrest]
          have hzj : |z.ofLp j| = 0 := by rw [hj, abs_zero]
          linarith
        have hle := hv.2 y hy
        have hsub : y - z =
            -((ε * realSign (z.ofLp i₀)) • EuclideanSpace.single i₀ 1) +
              (σ * ε) • EuclideanSpace.single j 1 := by
          simp only [y]; abel
        rw [hsub, inner_add_right, inner_neg_right, real_inner_smul_right, real_inner_smul_right,
          inner_single_right, inner_single_right, mul_one, mul_one] at hle
        nlinarith
      exact abs_le.mpr ⟨by linarith [hstep (-1) (by norm_num)], by linarith [hstep 1 (by norm_num)]⟩
    · have heq : v.ofLp j * realSign (z.ofLp j) = t :=
        le_antisymm (hshift_le i₀ j hi₀ hj) (hshift_le j i₀ hj hi₀)
      calc
        v.ofLp j = v.ofLp j * (realSign (z.ofLp j) * realSign (z.ofLp j)) := by
          rw [realSign_mul_self_one hj, mul_one]
        _ = (v.ofLp j * realSign (z.ofLp j)) * realSign (z.ofLp j) := by ring
        _ = t * realSign (z.ofLp j) := by rw [heq]
  · rintro ⟨t, ht, h0, hnz⟩
    rw [Optimization.mem_normalCone_iff]
    refine ⟨hz_mem, fun y hy ↦ ?_⟩
    rw [inner_eq_sum]
    have hvy : ∑ i : Fin n, v.ofLp i * y.ofLp i ≤ t := by
      calc
        ∑ i : Fin n, v.ofLp i * y.ofLp i
            ≤ ∑ i : Fin n, t * |y.ofLp i| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hvi : |v.ofLp i| ≤ t := by
            by_cases hi : z.ofLp i = 0
            · exact h0 i hi
            · rw [hnz i hi, abs_mul, abs_of_nonneg ht, abs_realSign_of_ne_zero hi, mul_one]
          calc
            v.ofLp i * y.ofLp i ≤ |v.ofLp i * y.ofLp i| := le_abs_self _
            _ = |v.ofLp i| * |y.ofLp i| := abs_mul _ _
            _ ≤ t * |y.ofLp i| := mul_le_mul_of_nonneg_right hvi (abs_nonneg _)
        _ = t * ∑ i : Fin n, |y.ofLp i| := (Finset.mul_sum _ _ _).symm
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hy ht
        _ = t := mul_one t
    have hvz : ∑ i : Fin n, v.ofLp i * z.ofLp i = t := by
      have h1 : ∑ i : Fin n, v.ofLp i * z.ofLp i = ∑ i : Fin n, t * |z.ofLp i| := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : z.ofLp i = 0
        · simp [hi]
        · rw [hnz i hi, mul_assoc, realSign_mul_self_eq_abs]
      rw [h1, ← Finset.mul_sum, hz, mul_one]
    have hsub : ∑ i : Fin n, v.ofLp i * (y - z).ofLp i =
        (∑ i : Fin n, v.ofLp i * y.ofLp i) - ∑ i : Fin n, v.ofLp i * z.ofLp i := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change v.ofLp i * (y.ofLp i - z.ofLp i) = _
      ring
    rw [hsub]
    linarith

/-- **Boundary normal cone to the $\ell_1$ unit ball (Section 4, Eq. (4); Erratum #1).** At any
boundary point `∑ i, |z i| = 1`, the normal cone to `l1UnitBall n` equals the pointed conic hull of
`∂‖·‖₁(z)`. -/
theorem normalCone_l1UnitBall_of_eq_one {n : ℕ} {z : EuclideanSpace ℝ (Fin n)}
    (hz : ∑ i : Fin n, |z.ofLp i| = 1) :
    Optimization.normalCone (l1UnitBall n) z =
      (PointedCone.hull ℝ
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) l1Fun z) :
        Set (EuclideanSpace ℝ (Fin n))) := by
  have hz_mem : z ∈ l1UnitBall n := hz.le
  refine Set.Subset.antisymm ?_ ?_
  · intro v hv
    obtain ⟨t, ht, h0, hnz⟩ := (mem_normalCone_l1UnitBall_of_eq_one_iff hz).mp hv
    rcases ht.eq_or_lt with rfl | ht_pos
    · have hv0 : v = 0 := by
        ext i
        change v.ofLp i = 0
        by_cases hi : z.ofLp i = 0
        · exact abs_nonpos_iff.mp (h0 i hi)
        · rw [hnz i hi, zero_mul]
      rw [hv0]
      exact (PointedCone.hull ℝ _).zero_mem
    · let u : EuclideanSpace ℝ (Fin n) := t⁻¹ • v
      have hu : u ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) l1Fun z := by
        rw [mem_subdifferential_l1Fun_iff]
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · change |t⁻¹ * v.ofLp i| ≤ 1
          rw [abs_mul, abs_of_pos (inv_pos.mpr ht_pos)]
          exact (inv_mul_le_iff₀ ht_pos).mpr (by simpa [mul_one] using h0 i hi)
        · change t⁻¹ * v.ofLp i = realSign (z.ofLp i)
          rw [hnz i hi, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
      have hv_eq : v = t • u := by
        change v = t • (t⁻¹ • v)
        rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
      rw [hv_eq]
      exact (PointedCone.hull ℝ _).smul_mem ht_pos.le (PointedCone.subset_hull hu)
  · let N : PointedCone ℝ (EuclideanSpace ℝ (Fin n)) :=
      { carrier := Optimization.normalCone (l1UnitBall n) z
        add_mem' := fun ha hb ↦ Optimization.add_mem_normalCone ha hb
        zero_mem' := Optimization.zero_mem_normalCone hz_mem
        smul_mem' := fun c _ hu ↦ Optimization.smul_mem_normalCone c.2 hu }
    have hhull :
        PointedCone.hull ℝ
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) l1Fun z) ≤ N := by
      rw [PointedCone.hull, Submodule.span_le]
      intro u hu
      change u ∈ Optimization.normalCone (l1UnitBall n) z
      rw [mem_normalCone_l1UnitBall_of_eq_one_iff hz]
      obtain ⟨h0, hnz⟩ := mem_subdifferential_l1Fun_iff.mp hu
      exact ⟨1, zero_le_one, h0, fun i hi ↦ by rw [one_mul]; exact hnz i hi⟩
    intro v hv
    exact hhull hv

/-- **Effective subspace of the $\ell_\infty$ norm on the boundary (Section 4, Eq. (6);
Erratum #1).** For `∑ i, |z i| = 1`, `x ∈ effectiveSubspace lInfFun z` iff there exists `α : ℝ` such
that `x_i = α * realSign (z_i)` for every `i` with `z_i ≠ 0`. -/
theorem effectiveSubspace_lInfFun_of_eq_one {n : ℕ} {z x : EuclideanSpace ℝ (Fin n)}
    (hz : ∑ i : Fin n, |z.ofLp i| = 1) :
    x ∈ effectiveSubspace lInfFun z ↔
      ∃ α : ℝ, ∀ i : Fin n, z.ofLp i ≠ 0 → x.ofLp i = α * realSign (z.ofLp i) := by
  have hz_mem : z ∈ l1UnitBall n := hz.le
  rw [effectiveSubspace_def, fenchelConjugate_lInfFun, subdifferential_charIndicator_eq_normalCone,
    mem_vectorSpan_iff_exists_sub_of_convex_cone (Optimization.zero_mem_normalCone hz_mem)
      (fun u hu v hv ↦ Optimization.add_mem_normalCone hu hv)
      (fun t ht u hu ↦ Optimization.smul_mem_normalCone ht hu)]
  constructor
  · rintro ⟨p, hp, q, hq, rfl⟩
    obtain ⟨tp, -, -, hp_nz⟩ := (mem_normalCone_l1UnitBall_of_eq_one_iff hz).mp hp
    obtain ⟨tq, -, -, hq_nz⟩ := (mem_normalCone_l1UnitBall_of_eq_one_iff hz).mp hq
    refine ⟨tp - tq, fun i hi ↦ ?_⟩
    change p.ofLp i - q.ofLp i = (tp - tq) * realSign (z.ofLp i)
    rw [hp_nz i hi, hq_nz i hi]; ring
  · rintro ⟨α, hα⟩
    set αPos : ℝ := max 0 α
    set αNeg : ℝ := max 0 (-α)
    set S₀ : ℝ := ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ z.ofLp j = 0), |x.ofLp j|
    have hS₀ : 0 ≤ S₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have htp : 0 ≤ S₀ + αPos := add_nonneg hS₀ (le_max_left _ _)
    have htq : 0 ≤ S₀ + αNeg := add_nonneg hS₀ (le_max_left _ _)
    let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
      if z.ofLp i = 0 then x.ofLp i else (S₀ + αPos) * realSign (z.ofLp i)
    let q : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
      if z.ofLp i = 0 then 0 else (S₀ + αNeg) * realSign (z.ofLp i)
    have hp : p ∈ Optimization.normalCone (l1UnitBall n) z := by
      rw [mem_normalCone_l1UnitBall_of_eq_one_iff hz]
      refine ⟨S₀ + αPos, htp, fun i hi ↦ ?_, fun i hi ↦ by simp [p, hi]⟩
      simp only [p, hi, ite_true]
      have hle : |x.ofLp i| ≤ S₀ :=
        Finset.single_le_sum (f := fun j : Fin n ↦ |x.ofLp j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      linarith [le_max_left (0 : ℝ) α]
    have hq : q ∈ Optimization.normalCone (l1UnitBall n) z := by
      rw [mem_normalCone_l1UnitBall_of_eq_one_iff hz]
      refine ⟨S₀ + αNeg, htq, fun i hi ↦ by simp [q, hi, htq], fun i hi ↦ by simp [q, hi]⟩
    refine ⟨p, hp, q, hq, ?_⟩
    ext i
    change x.ofLp i = p.ofLp i - q.ofLp i
    by_cases hi : z.ofLp i = 0
    · simp [p, q, hi]
    · simp only [p, q, hi, ite_false]
      have hdiff : αPos - αNeg = α := by
        rcases le_total 0 α with h | h
        · simp [αPos, αNeg, max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
        · simp [αPos, αNeg, max_eq_left h, max_eq_right (neg_nonneg.mpr h)]
      rw [hα i hi]
      calc
        α * realSign (z.ofLp i) = (αPos - αNeg) * realSign (z.ofLp i) := by rw [hdiff]
        _ = (S₀ + αPos) * realSign (z.ofLp i) - (S₀ + αNeg) * realSign (z.ofLp i) := by ring

end LInfRegularizer

end Papers.arxiv_2511_16514
