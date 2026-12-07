module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hadi Abbaszadehpeivasti and Moslem Zamani, "On the convergence rate of the Douglas-Rachford
splitting algorithm", arXiv:2509.06676v2 (preprint dated 2025-09-13),
https://arxiv.org/abs/2509.06676v2. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2509_06676.Defs

/-!
# Linear Convergence of the Douglas–Rachford Splitting Method (`arXiv:2509.06676v2`, Section 4)

Formalization of Section 4 of Hadi Abbaszadehpeivasti and Moslem Zamani,
*"On the convergence rate of the Douglas-Rachford splitting algorithm"* (`arXiv:2509.06676v2`,
2025-09-13):

1. **Distance sublevel set and error-bound condition (`\eqref{ER}`)**: `drSublevel`,
   `drSublevel_def`, `mem_drSublevel_iff`, sublevel invariance `drOperator_mem_drSublevel` and
   `drsW_mem_drSublevel`, fixed-point stationarity `drsW_eq_of_mem_fixedPoints`, and bridges
   `hasErrorBoundOn_drSublevel_iff` and `satisfiesErrorBoundOn_drSublevel_iff` to
   `MonotoneOperator.HasErrorBoundOn` and `MonotoneOperator.SatisfiesErrorBoundOn`.
2. **Linear convergence under the error bound (`Theorem \ref{Th.L}`)**:
   `linear_rate_of_errorBound`, multi-step trajectory bound `infDist_drsW_le_pow_mul_of_errorBound`,
   and the sharp modulus lower bound `sqrt_two_div_sub_one_le_of_hasErrorBoundOn` for
   $w^1 \notin \mathrm{Fix}(T)$.
3. **Necessity of the error bound (`Proposition \ref{Th.LtoE}`)**: `errorBound_of_linear_rate`,
   trajectory-level converse `errorBound_of_drsW_linear_rate`, and two-way equivalence
   `satisfiesErrorBoundOn_drSublevel_iff_exists_linear_rate`.
4. **Restricted strong monotonicity (`\eqref{Q_G_G_D}` and Section 4 proposition)**:
   bridge `isRestrictedStronglyMonotone_dr_iff` for
   `MonotoneOperator.IsRestrictedStronglyMonotone`, explicit error-bound modulus
   `errorBound_of_restrictedStronglyMonotone`, strict contraction factor bound
   `rate_restrictedStronglyMonotone_mem_Ioo`, and linear-rate corollary
   `linear_rate_of_restrictedStronglyMonotone`.
5. **Non-vacuity and sharpness witnesses on `EuclideanSpace ℝ (Fin 2)`**:
   `exists_nontrivial_restrictedStronglyMonotone_linear_rate` and
   `exists_counterexample_mu_lt_two_div_sub_one`.

All paper-specific declarations live in `namespace Papers.arxiv_2509_06676`.

## Main declarations

- `drSublevel`, `drSublevel_def`, `mem_drSublevel_iff`, `self_mem_drSublevel`,
  `drSublevel_subset_of_mem`, `drOperator_mem_drSublevel`, `drsW_mem_drSublevel`,
  `drsW_eq_of_mem_fixedPoints`.
- `hasErrorBoundOn_drSublevel_iff`, `satisfiesErrorBoundOn_drSublevel_iff`,
  `isRestrictedStronglyMonotone_dr_iff`.
- `linear_rate_of_errorBound`, `infDist_drsW_le_pow_mul_of_errorBound`,
  `sqrt_two_div_sub_one_le_of_hasErrorBoundOn`.
- `errorBound_of_linear_rate`, `errorBound_of_drsW_linear_rate`,
  `satisfiesErrorBoundOn_drSublevel_iff_exists_linear_rate`.
- `errorBound_of_restrictedStronglyMonotone`, `rate_restrictedStronglyMonotone_mem_Ioo`,
  `linear_rate_of_restrictedStronglyMonotone`.
- `exists_nontrivial_restrictedStronglyMonotone_linear_rate`,
  `exists_counterexample_mu_lt_two_div_sub_one`.

## Source correspondence

- `\label{Lin_S}`, `\eqref{ER}` (lines 384–389): `drSublevel`, `HasErrorBoundOn`,
  `SatisfiesErrorBoundOn`, `hasErrorBoundOn_drSublevel_iff`, `satisfiesErrorBoundOn_drSublevel_iff`.
- `Theorem \ref{Th.L}` (lines 393–426) and remark (line 428): `linear_rate_of_errorBound`,
  `infDist_drsW_le_pow_mul_of_errorBound`, `sqrt_two_div_sub_one_le_of_hasErrorBoundOn`.
- `Proposition \ref{Th.LtoE}` (lines 432–453): `errorBound_of_linear_rate`,
  `errorBound_of_drsW_linear_rate`, `satisfiesErrorBoundOn_drSublevel_iff_exists_linear_rate`.
- Restricted strong monotonicity `\eqref{Q_G_G_D}` (lines 464–471) and proposition (lines 473–544):
  `IsRestrictedStronglyMonotone`, `isRestrictedStronglyMonotone_dr_iff`,
  `errorBound_of_restrictedStronglyMonotone`, `rate_restrictedStronglyMonotone_mem_Ioo`,
  `linear_rate_of_restrictedStronglyMonotone`.

## Formalization Notes

In the prose remark immediately following `Theorem \ref{Th.L}` (line 428 of `arXiv:2509.06676v2`),
the lower bound on the error-bound modulus $\mu$ for $w^1 \notin W^\star$ is written without the
square root as $\tfrac{2}{\lambda} - 1$ rather than $\sqrt{\tfrac{2}{\lambda} - 1}$. Because the
contraction factor in `Theorem \ref{Th.L}` is $\sqrt{1 - \mu^{-2}(\tfrac{2}{\lambda} - 1)}$, the
sharp necessary bound for $w^1 \notin \mathrm{Fix}(T)$ is $\sqrt{\tfrac{2}{\lambda} - 1} \le \mu$
(`sqrt_two_div_sub_one_le_of_hasErrorBoundOn`), while $\mu < \tfrac{2}{\lambda} - 1$ can occur
for $\lambda \in (0, 1)$ (`exists_counterexample_mu_lt_two_div_sub_one`). When
$w^1 \in \mathrm{Fix}(T)$, the sublevel set reduces to $\mathrm{Fix}(T)$ and any $\mu \ge 0$
satisfies the error bound; `linear_rate_of_errorBound` handles both cases without imposing an
extra hypothesis on $\mu$.
-/

public section

namespace Papers.arxiv_2509_06676

open MonotoneOperator Set VariationalAnalysis
open scoped InnerProductSpace

/-! ### Sublevel Set and Error-Bound Bridges -/

section SublevelAndBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Distance sublevel set
$W = \{w \mid \mathrm{dist}(w, \mathrm{Fix}(T)) \le \mathrm{dist}(w_1, \mathrm{Fix}(T))\}$ of the
Douglas–Rachford operator around an initial point `w₁`. -/
@[expose] def drSublevel (A B : H → Set H) (γ lam : ℝ) (w₁ : H) : Set H :=
  {w | Metric.infDist w (Function.fixedPoints (drOperator A B γ lam)) ≤
    Metric.infDist w₁ (Function.fixedPoints (drOperator A B γ lam))}

/-- Definitional equation for `drSublevel`. -/
theorem drSublevel_def (A B : H → Set H) (γ lam : ℝ) (w₁ : H) :
    drSublevel A B γ lam w₁ =
      {w | Metric.infDist w (Function.fixedPoints (drOperator A B γ lam)) ≤
        Metric.infDist w₁ (Function.fixedPoints (drOperator A B γ lam))} := rfl

@[simp, grind =] theorem mem_drSublevel_iff {A B : H → Set H} {γ lam : ℝ} {w₁ w : H} :
    w ∈ drSublevel A B γ lam w₁ ↔
      Metric.infDist w (Function.fixedPoints (drOperator A B γ lam)) ≤
        Metric.infDist w₁ (Function.fixedPoints (drOperator A B γ lam)) := Iff.rfl

/-- Every center point `w₁` belongs to its own Douglas–Rachford distance sublevel set. -/
theorem self_mem_drSublevel (A B : H → Set H) (γ lam : ℝ) (w₁ : H) :
    w₁ ∈ drSublevel A B γ lam w₁ :=
  mem_drSublevel_iff.mpr le_rfl

/-- If `w₀` lies in the sublevel set around `w₁`, then the sublevel set around `w₀` is contained
in the sublevel set around `w₁`. -/
theorem drSublevel_subset_of_mem {A B : H → Set H} {γ lam : ℝ} {w₁ w₀ : H}
    (hw₀ : w₀ ∈ drSublevel A B γ lam w₁) :
    drSublevel A B γ lam w₀ ⊆ drSublevel A B γ lam w₁ :=
  fun _ hz ↦ mem_drSublevel_iff.mpr ((mem_drSublevel_iff.mp hz).trans (mem_drSublevel_iff.mp hw₀))

/-- Starting from a fixed point `w₁` of `drOperator A B γ lam`, every iterate `drsW` (`1 ≤ k`)
remains equal to `w₁`. -/
theorem drsW_eq_of_mem_fixedPoints {A B : H → Set H} {γ lam : ℝ} {w₁ : H}
    (hw₁ : w₁ ∈ Function.fixedPoints (drOperator A B γ lam)) {k : ℕ} (hk : 1 ≤ k) :
    drsW A B γ lam w₁ k = w₁ := by
  induction k, hk using Nat.le_induction with
  | base => exact drsW_one A B γ lam w₁
  | succ m hm ih =>
    rw [drsW_succ_eq_drOperator A B γ lam w₁ hm, ih]
    exact hw₁

/-- Characterization of the fixed-point error bound with modulus `μ` for `drOperator A B γ lam`
on `drSublevel A B γ lam w₁`. -/
theorem hasErrorBoundOn_drSublevel_iff {A B : H → Set H} {γ lam μ : ℝ} {w₁ : H} :
    HasErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁) μ ↔
      0 ≤ μ ∧ ∀ w ∈ drSublevel A B γ lam w₁,
        Metric.infDist w (Function.fixedPoints (drOperator A B γ lam)) ≤
          μ * ‖w - drOperator A B γ lam w‖ :=
  hasErrorBoundOn_iff

/-- Characterization of existence of an error-bound modulus `μ ≥ 0` for `drOperator A B γ lam`
on `drSublevel A B γ lam w₁`. -/
theorem satisfiesErrorBoundOn_drSublevel_iff {A B : H → Set H} {γ lam : ℝ} {w₁ : H} :
    SatisfiesErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁) ↔
      ∃ μ ≥ 0, ∀ w ∈ drSublevel A B γ lam w₁,
        Metric.infDist w (Function.fixedPoints (drOperator A B γ lam)) ≤
          μ * ‖w - drOperator A B γ lam w‖ := by
  simp only [satisfiesErrorBoundOn_iff, hasErrorBoundOn_iff]

/-- Characterization of restricted `μ_f`-strong monotonicity of `(A, B)` with respect to the
nearest-point projection onto `zeroSet (opAdd A B)`. -/
theorem isRestrictedStronglyMonotone_dr_iff {A B : H → Set H} {μ_f : ℝ} :
    IsRestrictedStronglyMonotone A B μ_f ↔
      0 < μ_f ∧ ∀ ⦃x u v : H⦄, u ∈ A x → v ∈ B x →
        μ_f * ‖x - Metric.nearestPointProj (zeroSet (opAdd A B)) x‖ ^ 2 ≤
          ⟪u + v, x - Metric.nearestPointProj (zeroSet (opAdd A B)) x⟫_ℝ :=
  isRestrictedStronglyMonotone_iff

end SublevelAndBridges

/-! ### Sublevel Invariance and Linear Convergence under the Error Bound -/

section LinearRate

/-- Under `Assumption1`, `γ > 0`, and `lam ∈ [0, 2]`, `drSublevel A B γ lam w₁` is invariant under
`drOperator A B γ lam`. -/
theorem drOperator_mem_drSublevel {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ lam : ℝ} {w₁ w : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 A B γ lam) (hγ : 0 < γ) (hlam : lam ∈ Set.Icc (0 : ℝ) 2)
    (hw : w ∈ drSublevel A B γ lam w₁) :
    drOperator A B γ lam w ∈ drSublevel A B γ lam w₁ :=
  (infDist_drOperator_le hA1.isMaximalMonotone_left hA1.isMaximalMonotone_right hγ hlam
    hA1.nonempty_fixedPoints w).trans hw

/-- Under `Assumption1`, `γ > 0`, and `lam ∈ [0, 2]`, every Douglas–Rachford iterate `drsW`
(`1 ≤ k`) remains inside `drSublevel A B γ lam w₁`. -/
theorem drsW_mem_drSublevel {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ lam : ℝ} (w₁ : EuclideanSpace ℝ (Fin n))
    (hA1 : Assumption1 A B γ lam) (hγ : 0 < γ) (hlam : lam ∈ Set.Icc (0 : ℝ) 2)
    {k : ℕ} (hk : 1 ≤ k) :
    drsW A B γ lam w₁ k ∈ drSublevel A B γ lam w₁ := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [drsW_one]
    exact self_mem_drSublevel A B γ lam w₁
  | succ m hm ih =>
    rw [drsW_succ_eq_drOperator A B γ lam w₁ hm]
    exact drOperator_mem_drSublevel hA1 hγ hlam ih

/-- If `w₁` is not a fixed point of `drOperator A B γ lam` (`γ > 0`, `lam ∈ (0, 2)`) and the
operator satisfies `HasErrorBoundOn` with modulus `μ` on `drSublevel A B γ lam w₁`, then
`Real.sqrt (2 / lam - 1) ≤ μ`. -/
theorem sqrt_two_div_sub_one_le_of_hasErrorBoundOn {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ lam μ : ℝ} {w₁ : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 A B γ lam) (hγ : 0 < γ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hw₁ : w₁ ∉ Function.fixedPoints (drOperator A B γ lam))
    (heb : HasErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁) μ) :
    Real.sqrt (2 / lam - 1) ≤ μ := by
  have hpos_sq := pos_and_sq_ge_of_hasErrorBoundOn_notMem hA1.isMaximalMonotone_left
    hA1.isMaximalMonotone_right hγ hlam hA1.nonempty_fixedPoints hw₁
    (by rwa [← drSublevel_def])
  have hsqrt := Real.sqrt_le_sqrt hpos_sq.2
  rwa [Real.sqrt_sq hpos_sq.1.le] at hsqrt

/-- Linear convergence rate of the Douglas–Rachford splitting sequence `drsW` on
`EuclideanSpace ℝ (Fin n)` under `Assumption1`, `γ > 0`, `lam ∈ (0, 2)`, and `HasErrorBoundOn` with
modulus `μ` on `drSublevel A B γ lam w₁`: for every `1 ≤ k`,
`dist(w^{k+1}, Fix T) ≤ √(1 - μ⁻² (2 / lam - 1)) dist(w^k, Fix T)`. -/
theorem linear_rate_of_errorBound {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ lam μ : ℝ} {w₁ : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 A B γ lam) (hγ : 0 < γ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (heb : HasErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁) μ)
    {k : ℕ} (hk : 1 ≤ k) :
    Metric.infDist (drsW A B γ lam w₁ (k + 1))
        (Function.fixedPoints (drOperator A B γ lam)) ≤
      Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) *
        Metric.infDist (drsW A B γ lam w₁ k)
          (Function.fixedPoints (drOperator A B γ lam)) := by
  by_cases hw₁ : w₁ ∈ Function.fixedPoints (drOperator A B γ lam)
  · rw [drsW_eq_of_mem_fixedPoints hw₁ (by omega : 1 ≤ k + 1),
      drsW_eq_of_mem_fixedPoints hw₁ hk, Metric.infDist_zero_of_mem hw₁, mul_zero]
  · refine infDist_fixedPoints_drSeq_succ_le_of_hasErrorBoundOn_notMem
      hA1.isMaximalMonotone_left hA1.isMaximalMonotone_right hγ hlam hA1.nonempty_fixedPoints
      (w := drsW A B γ lam w₁)
      (fun m hm ↦ drsW_succ_eq_drOperator A B γ lam w₁ hm) ?_ ?_ hk
    · rwa [drsW_one]
    · rw [drsW_one, ← drSublevel_def]
      exact heb

/-- Multi-step geometric distance bound for `drsW` starting at any point `w₀` in
`drSublevel A B γ lam w₁` under `HasErrorBoundOn` with modulus `μ`. -/
theorem infDist_drsW_le_pow_mul_of_errorBound {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ lam μ : ℝ} {w₁ w₀ : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 A B γ lam) (hγ : 0 < γ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (heb : HasErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁) μ)
    (hw₀ : w₀ ∈ drSublevel A B γ lam w₁) {k : ℕ} (hk : 1 ≤ k) :
    Metric.infDist (drsW A B γ lam w₀ k)
        (Function.fixedPoints (drOperator A B γ lam)) ≤
      Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) ^ (k - 1) *
        Metric.infDist w₀ (Function.fixedPoints (drOperator A B γ lam)) := by
  have heb₀ : HasErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₀) μ := by
    rw [hasErrorBoundOn_iff] at heb ⊢
    exact ⟨heb.1, fun z hz ↦ heb.2 z (drSublevel_subset_of_mem hw₀ hz)⟩
  induction k, hk using Nat.le_induction with
  | base =>
    rw [drsW_one, Nat.sub_self, pow_zero, one_mul]
  | succ m hm ih =>
    have hstep := linear_rate_of_errorBound hA1 hγ hlam heb₀ hm
    have hr_nn : 0 ≤ Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) := Real.sqrt_nonneg _
    calc Metric.infDist (drsW A B γ lam w₀ (m + 1))
            (Function.fixedPoints (drOperator A B γ lam))
        ≤ Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) *
            Metric.infDist (drsW A B γ lam w₀ m)
              (Function.fixedPoints (drOperator A B γ lam)) := hstep
      _ ≤ Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) *
            (Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) ^ (m - 1) *
              Metric.infDist w₀ (Function.fixedPoints (drOperator A B γ lam))) :=
          mul_le_mul_of_nonneg_left ih hr_nn
      _ = Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) ^ (m + 1 - 1) *
            Metric.infDist w₀ (Function.fixedPoints (drOperator A B γ lam)) := by
          rw [Nat.add_sub_cancel, ← mul_assoc, ← pow_succ',
            show m - 1 + 1 = m by omega]

end LinearRate

/-! ### Necessity of the Error Bound for Linear Convergence -/

section ConverseErrorBound

/-- If `drOperator A B γ lam` contracts distance to its fixed-point set by `r ∈ (0, 1)` on
`drSublevel A B γ lam w₁` under `Assumption1`, `γ > 0`, and `lam ∈ (0, 2)`, then it satisfies
`HasErrorBoundOn` on `drSublevel A B γ lam w₁` with modulus `1 / (1 - r)`. -/
theorem errorBound_of_linear_rate {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ lam r : ℝ} {w₁ : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 A B γ lam) (hγ : 0 < γ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hlin : ∀ w ∈ drSublevel A B γ lam w₁,
      Metric.infDist (drOperator A B γ lam w)
          (Function.fixedPoints (drOperator A B γ lam)) ≤
        r * Metric.infDist w (Function.fixedPoints (drOperator A B γ lam))) :
    HasErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁) (1 / (1 - r)) :=
  hasErrorBoundOn_of_infDist_drOperator_le hr hA1.nonempty_fixedPoints
    (isClosed_fixedPoints_drOperator hA1.isMaximalMonotone_left hA1.isMaximalMonotone_right
      hγ ⟨hlam.1.le, hlam.2.le⟩)
    hlin

/-- Uniform linear convergence `dist(w^k, Fix T) ≤ r^{k - 1} dist(w_0, Fix T)` (`1 ≤ k`) of all
Douglas–Rachford trajectories `drsW` initialized in `drSublevel A B γ lam w₁` implies
`HasErrorBoundOn` on `drSublevel A B γ lam w₁` with modulus `1 / (1 - r)`. -/
theorem errorBound_of_drsW_linear_rate {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ lam r : ℝ} {w₁ : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 A B γ lam) (hγ : 0 < γ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hlin : ∀ w₀ ∈ drSublevel A B γ lam w₁, ∀ k, 1 ≤ k →
      Metric.infDist (drsW A B γ lam w₀ k)
          (Function.fixedPoints (drOperator A B γ lam)) ≤
        r ^ (k - 1) *
          Metric.infDist w₀ (Function.fixedPoints (drOperator A B γ lam))) :
    HasErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁) (1 / (1 - r)) := by
  refine errorBound_of_linear_rate hA1 hγ hlam hr fun w hw ↦ ?_
  have h2 := hlin w hw 2 (by omega : 1 ≤ 2)
  have hdrs2 : drsW A B γ lam w 2 = drOperator A B γ lam w := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, drsW_succ_eq_drOperator A B γ lam w le_rfl, drsW_one]
  rwa [hdrs2, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h2

/-- Under `Assumption1`, `γ > 0`, and `lam ∈ (0, 2)`, `drOperator A B γ lam` satisfies the error
bound condition on `drSublevel A B γ lam w₁` if and only if trajectories `drsW` starting in
`drSublevel A B γ lam w₁` converge linearly with a uniform rate `r ∈ (0, 1)`. -/
theorem satisfiesErrorBoundOn_drSublevel_iff_exists_linear_rate {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ lam : ℝ} {w₁ : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 A B γ lam) (hγ : 0 < γ) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2) :
    SatisfiesErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁) ↔
      ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ w₀ ∈ drSublevel A B γ lam w₁, ∀ k, 1 ≤ k →
        Metric.infDist (drsW A B γ lam w₀ k)
            (Function.fixedPoints (drOperator A B γ lam)) ≤
          r ^ (k - 1) *
            Metric.infDist w₀ (Function.fixedPoints (drOperator A B γ lam)) := by
  constructor
  · rw [satisfiesErrorBoundOn_iff]
    rintro ⟨μ, heb⟩
    have h2lam : 0 < 2 / lam - 1 := by
      rw [sub_pos, one_lt_div hlam.1]
      exact hlam.2
    let μ' : ℝ := max μ (Real.sqrt (2 / lam - 1) + 1)
    have hμ_le : μ ≤ μ' := le_max_left _ _
    have hsqrt_lt : Real.sqrt (2 / lam - 1) < μ' :=
      lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hμ'_pos : 0 < μ' := lt_of_le_of_lt (Real.sqrt_nonneg _) hsqrt_lt
    have hsq_lt : 2 / lam - 1 < μ' ^ 2 := by
      have hsq := pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
      rwa [Real.sq_sqrt h2lam.le] at hsq
    have heb' : HasErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁) μ' := by
      rw [hasErrorBoundOn_iff] at heb ⊢
      exact ⟨hμ'_pos.le, fun w hw ↦
        (heb.2 w hw).trans (mul_le_mul_of_nonneg_right hμ_le (norm_nonneg _))⟩
    let q : ℝ := 1 - (1 / μ' ^ 2) * (2 / lam - 1)
    have hq_pos : 0 < q := by
      dsimp only [q]
      have hdiv_lt : (1 / μ' ^ 2) * (2 / lam - 1) < 1 := by
        rw [one_div, inv_mul_lt_iff₀ (sq_pos_of_pos hμ'_pos), mul_one]
        exact hsq_lt
      linarith
    have hq_lt : q < 1 := by
      dsimp only [q]
      have hterm_pos : 0 < (1 / μ' ^ 2) * (2 / lam - 1) := by positivity
      linarith
    refine ⟨Real.sqrt q, ⟨Real.sqrt_pos.mpr hq_pos, ?_⟩, fun w₀ hw₀ k hk ↦
      infDist_drsW_le_pow_mul_of_errorBound hA1 hγ hlam heb' hw₀ hk⟩
    calc Real.sqrt q < Real.sqrt 1 := Real.sqrt_lt_sqrt hq_pos.le hq_lt
      _ = 1 := Real.sqrt_one
  · rintro ⟨r, hr, hlin⟩
    rw [satisfiesErrorBoundOn_iff]
    exact ⟨1 / (1 - r), errorBound_of_drsW_linear_rate hA1 hγ hlam hr hlin⟩

end ConverseErrorBound

/-! ### Error Bound and Linear Rate under Restricted Strong Monotonicity -/

section RestrictedStrongMonotonicity

/-- Under `Assumption1`, set-valued `β`-cocoercive `B` (`β > 0`), restricted `μ_f`-strong
monotonicity of `(A, B)`, `lam ∈ (0, 2)`, and `0 < γ ≤ β`, `drOperator A B γ lam` satisfies
`HasErrorBoundOn` on `drSublevel A B γ lam w₁` with explicit modulus
`(γ + γ * min (μ_f * β) 1 + β) / (lam * γ * min (μ_f * β) 1)`. -/
theorem errorBound_of_restrictedStronglyMonotone {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ lam β μ_f : ℝ} {w₁ : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 A B γ lam) (hβ : 0 < β) (hcoc : IsSetCocoercive β B)
    (hrsm : IsRestrictedStronglyMonotone A B μ_f) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hγ : 0 < γ) (hγβ : γ ≤ β) :
    HasErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁)
      ((γ + γ * min (μ_f * β) 1 + β) / (lam * γ * min (μ_f * β) 1)) := by
  have heb_univ := hasErrorBoundOn_of_isRestrictedStronglyMonotone
    hA1.isMaximalMonotone_left hA1.isMaximalMonotone_right hcoc hβ hA1.nonempty_fixedPoints
    hrsm hlam hγ hγβ
  rw [hasErrorBoundOn_iff] at heb_univ ⊢
  exact ⟨heb_univ.1, fun w _ ↦ heb_univ.2 w (Set.mem_univ w)⟩

/-- For any `μ_f > 0`, `β > 0`, `lam ∈ (0, 2)`, and `0 < γ ≤ β`, the contraction factor associated
with the restricted-strong-monotonicity error-bound modulus
`μ = (γ + γ * min (μ_f * β) 1 + β) / (lam * γ * min (μ_f * β) 1)` lies strictly in `(0, 1)`. -/
theorem rate_restrictedStronglyMonotone_mem_Ioo {γ lam β μ_f : ℝ}
    (hμ_f : 0 < μ_f) (hβ : 0 < β) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hγ : 0 < γ) (hγβ : γ ≤ β) :
    let μ := (γ + γ * min (μ_f * β) 1 + β) / (lam * γ * min (μ_f * β) 1)
    Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) ∈ Set.Ioo (0 : ℝ) 1 := by
  intro μ
  let m : ℝ := min (μ_f * β) 1
  have hm_pos : 0 < m := lt_min (mul_pos hμ_f hβ) zero_lt_one
  have hm_le : m ≤ 1 := min_le_right _ _
  have h2lam : 0 < 2 / lam - 1 := by
    rw [sub_pos, one_lt_div hlam.1]
    exact hlam.2
  have hμ_ge : 3 / lam ≤ μ := by
    dsimp only [μ]
    change 3 / lam ≤ (γ + γ * m + β) / (lam * γ * m)
    rw [div_le_div_iff₀ hlam.1 (mul_pos (mul_pos hlam.1 hγ) hm_pos)]
    have hγm_le : γ * m ≤ γ := mul_le_of_le_one_right hγ.le hm_le
    have hnum : 3 * (γ * m) ≤ γ + γ * m + β := by linarith
    calc 3 * (lam * γ * m) = (3 * (γ * m)) * lam := by ring
      _ ≤ (γ + γ * m + β) * lam := mul_le_mul_of_nonneg_right hnum hlam.1.le
  have h3lam_pos : 0 < 3 / lam := div_pos (by norm_num) hlam.1
  have hμ_pos : 0 < μ := lt_of_lt_of_le h3lam_pos hμ_ge
  have hμ_sq_gt : 2 / lam - 1 < μ ^ 2 := by
    have hsq_ge : (3 / lam) ^ 2 ≤ μ ^ 2 := pow_le_pow_left₀ h3lam_pos.le hμ_ge 2
    have hgap : 0 < (3 / lam) ^ 2 - (2 / lam - 1) := by
      have hid : (3 / lam) ^ 2 - (2 / lam - 1) = (1 / lam - 1) ^ 2 + 8 / lam ^ 2 := by
        field_simp [hlam.1.ne']
        ring
      rw [hid]
      exact add_pos_of_nonneg_of_pos (sq_nonneg _)
        (div_pos (by norm_num) (sq_pos_of_pos hlam.1))
    linarith
  have hq_pos : 0 < 1 - (1 / μ ^ 2) * (2 / lam - 1) := by
    have hdiv_lt : (1 / μ ^ 2) * (2 / lam - 1) < 1 := by
      rw [one_div, inv_mul_lt_iff₀ (sq_pos_of_pos hμ_pos), mul_one]
      exact hμ_sq_gt
    linarith
  have hq_lt : 1 - (1 / μ ^ 2) * (2 / lam - 1) < 1 := by
    have hterm_pos : 0 < (1 / μ ^ 2) * (2 / lam - 1) :=
      mul_pos (div_pos one_pos (sq_pos_of_pos hμ_pos)) h2lam
    linarith
  refine ⟨Real.sqrt_pos.mpr hq_pos, ?_⟩
  calc Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1))
      < Real.sqrt 1 := Real.sqrt_lt_sqrt hq_pos.le hq_lt
    _ = 1 := Real.sqrt_one

/-- Linear convergence rate of `drsW` on `EuclideanSpace ℝ (Fin n)` under `Assumption1`,
set-valued `β`-cocoercive `B` (`β > 0`), restricted `μ_f`-strong monotonicity of `(A, B)`,
`lam ∈ (0, 2)`, and `0 < γ ≤ β`. -/
theorem linear_rate_of_restrictedStronglyMonotone {n : ℕ}
    {A B : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin n))}
    {γ lam β μ_f : ℝ} {w₁ : EuclideanSpace ℝ (Fin n)}
    (hA1 : Assumption1 A B γ lam) (hβ : 0 < β) (hcoc : IsSetCocoercive β B)
    (hrsm : IsRestrictedStronglyMonotone A B μ_f) (hlam : lam ∈ Set.Ioo (0 : ℝ) 2)
    (hγ : 0 < γ) (hγβ : γ ≤ β) {k : ℕ} (hk : 1 ≤ k) :
    let μ := (γ + γ * min (μ_f * β) 1 + β) / (lam * γ * min (μ_f * β) 1)
    Metric.infDist (drsW A B γ lam w₁ (k + 1))
        (Function.fixedPoints (drOperator A B γ lam)) ≤
      Real.sqrt (1 - (1 / μ ^ 2) * (2 / lam - 1)) *
        Metric.infDist (drsW A B γ lam w₁ k)
          (Function.fixedPoints (drOperator A B γ lam)) :=
  linear_rate_of_errorBound hA1 hγ hlam
    (errorBound_of_restrictedStronglyMonotone hA1 hβ hcoc hrsm hlam hγ hγβ) hk

end RestrictedStrongMonotonicity

/-! ### Non-Vacuity and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuity

private lemma infDist_singleton_zero_piL2 {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Metric.infDist x {(0 : EuclideanSpace ℝ (Fin n))} = ‖x‖ :=
  le_antisymm (by simp [dist_eq_norm])
    ((Metric.le_infDist (Set.singleton_nonempty 0)).mpr fun q hq ↦ by
      rw [Set.mem_singleton_iff.mp hq, dist_zero_right])

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (`A = convexNormalCone {0}`,
`B = ofFun (fun x ↦ x)`, `γ = lam = β = μ_f = 1`, `w₁ = !₂[1, 0]`) jointly instantiating
`Assumption1`, `IsSetCocoercive`, `IsRestrictedStronglyMonotone`,
`errorBound_of_restrictedStronglyMonotone`, and `linear_rate_of_errorBound` with a strictly
positive initial distance to `Fix T` and contraction rate in `(0, 1)`. -/
theorem exists_nontrivial_restrictedStronglyMonotone_linear_rate :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (w₁ : EuclideanSpace ℝ (Fin 2)),
      let μ := ((1 : ℝ) + 1 * min ((1 : ℝ) * 1) 1 + 1) / ((1 : ℝ) * 1 * min ((1 : ℝ) * 1) 1)
      Assumption1 A B 1 1 ∧
        IsSetCocoercive 1 B ∧
        IsRestrictedStronglyMonotone A B 1 ∧
        w₁ ∉ Function.fixedPoints (drOperator A B 1 1) ∧
        0 < Metric.infDist w₁ (Function.fixedPoints (drOperator A B 1 1)) ∧
        HasErrorBoundOn (drOperator A B 1 1) (drSublevel A B 1 1 w₁) μ ∧
        Real.sqrt (1 - (1 / μ ^ 2) * (2 / (1 : ℝ) - 1)) ∈ Set.Ioo (0 : ℝ) 1 ∧
        ∀ k, 1 ≤ k →
          Metric.infDist (drsW A B 1 1 w₁ (k + 1))
              (Function.fixedPoints (drOperator A B 1 1)) ≤
            Real.sqrt (1 - (1 / μ ^ 2) * (2 / (1 : ℝ) - 1)) *
              Metric.infDist (drsW A B 1 1 w₁ k)
                (Function.fixedPoints (drOperator A B 1 1)) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let A : E → Set E := convexNormalCone {(0 : E)}
  let B : E → Set E := ofFun (fun x : E ↦ x)
  let w₁ : E := !₂[(1 : ℝ), 0]
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty (0 : E)) isClosed_singleton
      (convex_singleton (0 : E))
  have hB : IsMaximalMonotone B := isMaximalMonotone_ofFun_id
  have hresB : ∀ w : E, resolvent B 1 w = (1 / 2 : ℝ) • w := fun w ↦ by
    symm
    refine (hB.eq_resolvent_iff zero_lt_one).mpr ⟨(1 / 2 : ℝ) • w, rfl, ?_⟩
    rw [one_smul]
    module
  have hresA : ∀ z : E, resolvent A 1 z = 0 := fun z ↦ by
    rw [resolvent_convexNormalCone_eq_nearestPointProj (Set.singleton_nonempty (0 : E))
      isClosed_singleton (convex_singleton (0 : E)) zero_lt_one]
    have hunp : z ∈ Metric.unpSet {(0 : E)} := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex (Set.singleton_nonempty (0 : E))
        isClosed_singleton (convex_singleton (0 : E))]
      trivial
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by simp)).symm
  have hT_eq : ∀ w : E, drOperator A B 1 1 w = (1 / 2 : ℝ) • w := fun w ↦ by
    rw [drOperator_eq_add_smul_sub, hresB w, hresA, zero_sub, one_smul]
    module
  have hfix_eq : Function.fixedPoints (drOperator A B 1 1) = {(0 : E)} := by
    ext w
    rw [Function.mem_fixedPoints_iff, hT_eq w, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, smul_zero]⟩
    have hsub : ((1 / 2 : ℝ) - 1) • w = 0 := by
      rw [sub_smul, one_smul, hw, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  have h0_fix : (0 : E) ∈ Function.fixedPoints (drOperator A B 1 1) := by
    rw [hfix_eq]
    exact Set.mem_singleton 0
  have hA1 : Assumption1 A B 1 1 := ⟨hA, hB, ⟨0, h0_fix⟩⟩
  have hcoc : IsSetCocoercive 1 B := by
    rw [isSetCocoercive_ofFun_iff, isCocoercive_iff]
    intro x y
    rw [one_mul, real_inner_self_eq_norm_sq]
  have hzer_eq : zeroSet (opAdd A B) = {(0 : E)} := by
    ext x
    rw [hA1.mem_zeroSet_iff zero_lt_one one_ne_zero, hfix_eq, Set.mem_singleton_iff]
    refine ⟨?_, fun hx ↦ ⟨0, Set.mem_singleton 0, by rw [hx, hresB 0, smul_zero]⟩⟩
    rintro ⟨wStar, hwStar, rfl⟩
    rw [Set.mem_singleton_iff.mp hwStar, hresB 0, smul_zero]
  have h0_mem_A : (0 : E) ∈ A 0 := by
    have h0z : (0 : E) ∈ zeroSet (opAdd A B) := by
      rw [hzer_eq]
      exact Set.mem_singleton 0
    rw [mem_zeroSet_iff, mem_opAdd_iff] at h0z
    obtain ⟨u, hu, v, hv, huv⟩ := h0z
    have hv0 : v = 0 := hv
    have hu0 : u = 0 := by rw [hv0, add_zero] at huv; exact huv
    exact hu0 ▸ hu
  have hrsm : IsRestrictedStronglyMonotone A B 1 := by
    rw [isRestrictedStronglyMonotone_iff]
    refine ⟨zero_lt_one, fun x u v hu hv ↦ ?_⟩
    have hproj : Metric.nearestPointProj (zeroSet (opAdd A B)) x = 0 := by
      rw [hzer_eq]
      have hunp : x ∈ Metric.unpSet {(0 : E)} := by
        rw [Metric.unpSet_eq_univ_of_isClosed_convex (Set.singleton_nonempty (0 : E))
          isClosed_singleton (convex_singleton (0 : E))]
        trivial
      exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by simp)).symm
    rw [hproj, sub_zero, one_mul, inner_add_left]
    have hv_eq : v = x := hv
    rw [hv_eq, real_inner_self_eq_norm_sq]
    have hmono := hA.isSetMonotone hu h0_mem_A
    rw [sub_zero, sub_zero, real_inner_comm] at hmono
    linarith
  have hw₁_ne : w₁ ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : E ↦ v 0) h0
    have hw10 : w₁ 0 = 1 := rfl
    simp only [PiLp.zero_apply, hw10, one_ne_zero] at hc
  have hw₁_not_fix : w₁ ∉ Function.fixedPoints (drOperator A B 1 1) := by
    rw [hfix_eq, Set.mem_singleton_iff]
    exact hw₁_ne
  have hdist_pos : 0 < Metric.infDist w₁ (Function.fixedPoints (drOperator A B 1 1)) := by
    rw [hfix_eq, infDist_singleton_zero_piL2]
    exact norm_pos_iff.mpr hw₁_ne
  have hlam : (1 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := ⟨zero_lt_one, by norm_num⟩
  have heb := errorBound_of_restrictedStronglyMonotone (w₁ := w₁) hA1 zero_lt_one hcoc hrsm hlam
    zero_lt_one le_rfl
  refine ⟨A, B, w₁, hA1, hcoc, hrsm, hw₁_not_fix, hdist_pos, heb,
    rate_restrictedStronglyMonotone_mem_Ioo zero_lt_one zero_lt_one hlam zero_lt_one le_rfl,
    fun k hk ↦ linear_rate_of_errorBound hA1 zero_lt_one hlam heb hk⟩

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that when `lam = 1 / 2 ∈ (0, 2)` and
`γ = 1`, `drOperator (convexNormalCone {0}) (ofFun 0) 1 (1 / 2)` satisfies `Assumption1` and
`HasErrorBoundOn` on `drSublevel` around `w₁ = !₂[1, 0] ∉ Fix T` with modulus `μ = 2`, so
`√(2 / lam - 1) = √3 ≤ 2 = μ` holds whereas `μ = 2 < 3 = 2 / lam - 1`. -/
theorem exists_counterexample_mu_lt_two_div_sub_one :
    ∃ (A B : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (γ lam μ : ℝ) (w₁ : EuclideanSpace ℝ (Fin 2)),
      0 < γ ∧ lam ∈ Set.Ioo (0 : ℝ) 2 ∧
        Assumption1 A B γ lam ∧
        w₁ ∉ Function.fixedPoints (drOperator A B γ lam) ∧
        HasErrorBoundOn (drOperator A B γ lam) (drSublevel A B γ lam w₁) μ ∧
        Real.sqrt (2 / lam - 1) ≤ μ ∧
        μ < 2 / lam - 1 := by
  let E := EuclideanSpace ℝ (Fin 2)
  let A : E → Set E := convexNormalCone {(0 : E)}
  let B : E → Set E := ofFun (0 : E → E)
  let w₁ : E := !₂[(1 : ℝ), 0]
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone (Set.singleton_nonempty (0 : E)) isClosed_singleton
      (convex_singleton (0 : E))
  have hB : IsMaximalMonotone B := isMaximalMonotone_zero
  have hresB : ∀ w : E, resolvent B 1 w = w := fun w ↦ by
    symm
    exact (hB.eq_resolvent_iff zero_lt_one).mpr ⟨0, rfl, by simp⟩
  have hresA : ∀ z : E, resolvent A 1 z = 0 := fun z ↦ by
    rw [resolvent_convexNormalCone_eq_nearestPointProj (Set.singleton_nonempty (0 : E))
      isClosed_singleton (convex_singleton (0 : E)) zero_lt_one]
    have hunp : z ∈ Metric.unpSet {(0 : E)} := by
      rw [Metric.unpSet_eq_univ_of_isClosed_convex (Set.singleton_nonempty (0 : E))
        isClosed_singleton (convex_singleton (0 : E))]
      trivial
    exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp (by simp)).symm
  have hT_eq : ∀ w : E, drOperator A B 1 (1 / 2) w = (1 / 2 : ℝ) • w := fun w ↦ by
    rw [drOperator_eq_add_smul_sub, hresB w, hresA, zero_sub]
    module
  have hfix_eq : Function.fixedPoints (drOperator A B 1 (1 / 2)) = {(0 : E)} := by
    ext w
    rw [Function.mem_fixedPoints_iff, hT_eq w, Set.mem_singleton_iff]
    refine ⟨fun hw ↦ ?_, fun hw ↦ by rw [hw, smul_zero]⟩
    have hsub : ((1 / 2 : ℝ) - 1) • w = 0 := by
      rw [sub_smul, one_smul, hw, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (by norm_num)
  have hA1 : Assumption1 A B 1 (1 / 2) :=
    ⟨hA, hB, ⟨0, by rw [hfix_eq]; exact Set.mem_singleton 0⟩⟩
  have hw₁_not_fix : w₁ ∉ Function.fixedPoints (drOperator A B 1 (1 / 2)) := by
    rw [hfix_eq, Set.mem_singleton_iff]
    intro h0
    have hc := congrArg (fun v : E ↦ v 0) h0
    have hw10 : w₁ 0 = 1 := rfl
    simp only [PiLp.zero_apply, hw10, one_ne_zero] at hc
  have heb : HasErrorBoundOn (drOperator A B 1 (1 / 2)) (drSublevel A B 1 (1 / 2) w₁) 2 := by
    rw [hasErrorBoundOn_iff]
    refine ⟨by norm_num, fun w _ ↦ ?_⟩
    rw [hfix_eq, infDist_singleton_zero_piL2, hT_eq w,
      show w - (1 / 2 : ℝ) • w = (1 / 2 : ℝ) • w by module,
      norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hlam : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  exact ⟨A, B, 1, 1 / 2, 2, w₁, zero_lt_one, hlam, hA1, hw₁_not_fix, heb,
    sqrt_two_div_sub_one_le_of_hasErrorBoundOn hA1 zero_lt_one hlam hw₁_not_fix heb,
    by norm_num⟩

end NonVacuity

end Papers.arxiv_2509_06676
