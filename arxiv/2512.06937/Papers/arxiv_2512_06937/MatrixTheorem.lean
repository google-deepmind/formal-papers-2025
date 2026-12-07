module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. G. Dani and Ojas Sahasrabudhe,
   "Continued fraction expansions of complex numbers, Lagrange's theorem, and badly approximable
   numbers", arXiv:2512.06937 (v1, Lagrange.tex), https://arxiv.org/abs/2512.06937v1.
   Original paper copyright (c) 2025 S. G. Dani and Ojas Sahasrabudhe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2512_06937.ContinuedFraction

/-!
# Matrix Version of Lagrange's Theorem, Quadratic Surds, and Non-Periodic Expansions

This module formalizes the matrix finiteness theorem for $\sigma$-symmetric binary forms along
neat subsets of complex continued fraction expansions, root transformation under convergent
matrices, standing-assumption counterexamples on the Gaussian integers, and the theory of quadratic
surds over discrete Euclidean subrings $\Gamma \le \mathbb{C}$ from S. G. Dani and Ojas
Sahasrabudhe, *Continued fraction expansions of complex numbers, Lagrange's theorem, and badly
approximable numbers* (`Lagrange.tex`, `arXiv:2512.06937v1`).

## Main declarations

* `Papers.arxiv_2512_06937.IsNontrivialSigmaZero`,
  `Papers.arxiv_2512_06937.isNontrivialSigmaZero_def`,
  `Papers.arxiv_2512_06937.isNontrivialSigmaZero_iff`,
  `Papers.arxiv_2512_06937.IsNontrivialSigmaZero.sigmaForm_div_one`: nontrivial
  zeroes $(\xi, \eta)^t \in \mathbb{C}^2$ of binary $\sigma$-forms with $\eta \ne 0$ and
  $\xi / \eta \notin K$.
* `Papers.arxiv_2512_06937.norm_sigmaCongr_cfMatrix_le_sigmaCongrEntryBound`,
  `Papers.arxiv_2512_06937.isBounded_sigmaCongr_cfMatrix_of_isNeatSubset`,
  `Papers.arxiv_2512_06937.finite_sigmaCongr_cfMatrix_of_isNeatSubset`: quantitative entrywise
  bound, boundedness in
  $\mathrm{M}(2, \mathbb{C})$, and finiteness in $\mathrm{M}(2, k^{-1}\Gamma)$ of the transformed
  matrices $\{X_{g_n, \sigma} \mid n \in N\}$ along any neat subset $N$.
* `Papers.arxiv_2512_06937.sigmaForm_eq_zero_iff_sigmaCongr_cfMatrix`: equivalence between
  $f(z_0, 1) = 0$ and $f_n(z_{n+1}, 1) = 0$ along any continued fraction expansion.
* `Papers.arxiv_2512_06937.finmat_proof_line392_counterexample`,
  `Papers.arxiv_2512_06937.remark38_denom_gaussianInt_counterexample`: concrete counterexamples
  over `gaussianIntSubring` satisfying every standing assumption and witnessing two minor
  typographical slips in `Lagrange.tex`.
* `Papers.arxiv_2512_06937.IsQuadraticSurd`,
  `Papers.arxiv_2512_06937.isQuadraticSurd_def`,
  `Papers.arxiv_2512_06937.isQuadraticSurd_iff`,
  `Papers.arxiv_2512_06937.isQuadraticSurd_sqrt_two`: quadratic surds over $\Gamma$ and
  verification for $\sqrt{2}$.
* `Papers.arxiv_2512_06937.finite_iter_and_partialQuot_of_isNeatSubset`: finiteness of
  $\{z_{n+1} \mid n \in N\}$ and $\{a_{n+1} \mid n \in N\}$ along any neat subset for a quadratic
  surd.
* `Papers.arxiv_2512_06937.isQuadraticSurd_of_eventuallyPeriodic`: every complex number admitting
  an eventually periodic continued fraction expansion over $\Gamma$ is a quadratic surd.
* `Papers.arxiv_2512_06937.exists_not_eventuallyPeriodic_isCFExpansion_sqrt_two`: explicit
  construction of a continued fraction expansion of $\sqrt{2}$ over any subring
  $\Gamma \le \mathbb{C}$ with iteration radius strictly less than $1$ whose partial quotients are
  not eventually periodic.

## Source correspondence

Coverage of Section 3.1 and Section 3.2 of `Lagrange.tex`
(`arXiv:2512.06937v1`):
* Nontrivial zeroes of $\sigma$-forms (`line 363`):
  `Papers.arxiv_2512_06937.IsNontrivialSigmaZero`.
* Theorem 3.1 (`lines 369–399`):
  `Papers.arxiv_2512_06937.isBounded_sigmaCongr_cfMatrix_of_isNeatSubset`,
  `Papers.arxiv_2512_06937.finite_sigmaCongr_cfMatrix_of_isNeatSubset`.
* Remark 3.2 (`lines 401–403`):
  `Papers.arxiv_2512_06937.norm_sigmaCongr_cfMatrix_le_sigmaCongrEntryBound`.
* Lemma 3.3 (`lines 407–415`):
  `Papers.arxiv_2512_06937.sigmaForm_eq_zero_iff_sigmaCongr_cfMatrix`.
* Quadratic surds and Corollary 3.4 (`lines 421–430`):
  `Papers.arxiv_2512_06937.IsQuadraticSurd`,
  `Papers.arxiv_2512_06937.isQuadraticSurd_sqrt_two`,
  `Papers.arxiv_2512_06937.finite_iter_and_partialQuot_of_isNeatSubset`.
* Converse direction from eventual periodicity (`line 432`):
  `Papers.arxiv_2512_06937.isQuadraticSurd_of_eventuallyPeriodic`.
* Non-periodic general expansion of $\sqrt{2}$ (`lines 454–457`):
  `Papers.arxiv_2512_06937.exists_not_eventuallyPeriodic_isCFExpansion_sqrt_two`.

## Formalization Notes

Two minor typographical slips in `Lagrange.tex`
(`arXiv:2512.06937v1`) are witnessed on `Papers.arxiv_2512_06937.gaussianIntSubring` under all
standing assumptions:
* In the proof of Theorem 3.1 (`line 392`), the quadratic error term in the display for
  $|D_n| = |f(p_{n-1}, q_{n-1})|$ is printed with coefficient $|Az|$ rather than $|A|$.
  `Papers.arxiv_2512_06937.finmat_proof_line392_counterexample` constructs a continued fraction
  expansion of $\sqrt{2}/10$ over $\mathbb{Z}[i]$ with $a_0 = 1$ for $X = \mathrm{diag}(50, -1)$ and
  $\sigma = \mathrm{id}$ where the printed right-hand side at $n = 1$ is strictly smaller than
  $\|(X_{g_1, \mathrm{id}})_{11}\| = 49$.
* In Remark 3.8 (`line 469`), the circle equation $|z + b/a|^2 = (|b|^2 - ac)/a^2$ is
  printed with denominator $a$ rather than $a^2$.
  `Papers.arxiv_2512_06937.remark38_denom_gaussianInt_counterexample` witnesses $a = -1, b = 0,
  c = 2 \in \mathbb{Z}[i]$ and $z = \sqrt{2} \notin \mathbb{Q}(i)$ with $P(z) = 0$ and
  $(|b|^2 - ac)/a = -2 < 0$.
-/

public section

namespace Papers.arxiv_2512_06937

open Complex Matrix

open scoped Matrix.Norms.Elementwise

/-! ### 1. Nontrivial zeroes of binary $\sigma$-forms -/

/-- Predicate that $(\xi, \eta)^t \in \mathbb{C}^2$ is a nontrivial zero of the binary $\sigma$-form
associated with $X \in \mathrm{M}(2, \mathbb{C})$ with respect to $\Gamma \le \mathbb{C}$:
$\eta \ne 0$, $\xi / \eta \notin K$, and $f(\xi, \eta) = 0$. -/
def IsNontrivialSigmaZero (Γ : Subring ℂ) (σ : ℂ →+* ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (ξ η : ℂ) : Prop :=
  η ≠ 0 ∧ ξ / η ∉ quotientSubfield Γ ∧ sigmaForm σ X ξ η = 0

/-- Definitional unfolding of `IsNontrivialSigmaZero`. -/
theorem isNontrivialSigmaZero_def (Γ : Subring ℂ) (σ : ℂ →+* ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    (ξ η : ℂ) :
    IsNontrivialSigmaZero Γ σ X ξ η =
      (η ≠ 0 ∧ ξ / η ∉ quotientSubfield Γ ∧ sigmaForm σ X ξ η = 0) := by
  rfl

@[grind =]
theorem isNontrivialSigmaZero_iff {Γ : Subring ℂ} {σ : ℂ →+* ℂ} {X : Matrix (Fin 2) (Fin 2) ℂ}
    {ξ η : ℂ} :
    IsNontrivialSigmaZero Γ σ X ξ η ↔
      η ≠ 0 ∧ ξ / η ∉ quotientSubfield Γ ∧ sigmaForm σ X ξ η = 0 := by
  rfl

/-- Dehomogenized zero identity $f(\xi / \eta, 1) = 0$ for any nontrivial zero of a binary
$\sigma$-form. -/
theorem IsNontrivialSigmaZero.sigmaForm_div_one {Γ : Subring ℂ} {σ : ℂ →+* ℂ}
    {X : Matrix (Fin 2) (Fin 2) ℂ} {ξ η : ℂ} (h : IsNontrivialSigmaZero Γ σ X ξ η) :
    sigmaForm σ X (ξ / η) 1 = 0 := by
  rw [isNontrivialSigmaZero_iff] at h
  exact (sigmaForm_eq_zero_iff_div_one h.1).mp h.2.2

@[simp, norm_cast]
private lemma coe_ofNat_subring {Γ : Subring ℂ} (n : ℕ) [Nat.AtLeastTwo n] :
    ((no_index (OfNat.ofNat n) : Γ) : ℂ) = OfNat.ofNat n :=
  rfl

/-! ### 2. Quantitative bounds, boundedness, finiteness, and root transformation -/

section MatrixFiniteness

variable {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]

/-- Along any neat subset $N \subseteq \mathbb{N}$ of a continued fraction expansion of $\xi / \eta$
for a nontrivial zero $(\xi, \eta)^t$ of a $\sigma$-symmetric matrix $X$ with
$\sigma \in \{\mathrm{id}, \mathrm{conj}\}$, every entry of $X_{g_n, \sigma}$ ($n \in N$) is bounded
in norm by `sigmaCongrEntryBound` evaluated at $\sup_{m \in N} \|\delta_m\|$. -/
theorem norm_sigmaCongr_cfMatrix_le_sigmaCongrEntryBound {σ : ℂ →+* ℂ}
    {X : Matrix (Fin 2) (Fin 2) ℂ} {ξ η : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} {N : Set ℕ}
    (hσ : IsConjOrId σ) (hX : IsSigmaSymm σ X)
    (hzero : IsNontrivialSigmaZero Γ σ X ξ η) (hcf : IsCFExpansion (ξ / η) a z)
    (hN : IsNeatSubset a z N) {n : ℕ} (hn : n ∈ N) (i j : Fin 2) :
    ‖sigmaCongr σ (cfMatrix a n) X i j‖ ≤
      sigmaCongrEntryBound X (sSup ((fun m ↦ ‖relError (ξ / η) a m‖) '' N)) := by
  obtain ⟨hN1, -, hNq⟩ := isNeatSubset_iff.mp hN
  have hn1 : 1 ≤ n := hN1 n hn
  have hq_mono : ‖(↑(convDen a (n - 1)) : ℂ)‖ ≤ ‖(↑(convDen a n) : ℂ)‖ := hNq n hn
  rcases n with _ | k
  · omega
  let M : ℝ := sSup ((fun m ↦ ‖relError (ξ / η) a m‖) '' N)
  have hbdd : BddAbove ((fun m ↦ ‖relError (ξ / η) a m‖) '' N) :=
    bddAbove_norm_relError_of_isNeatSubset hcf hN
  have hδ_le : ‖relError (ξ / η) a (k + 1)‖ ≤ M := le_csSup hbdd ⟨k + 1, hn, rfl⟩
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans hδ_le
  have hδ_pred_le : ‖relError (ξ / η) a k‖ ≤ M + 1 := by
    have hpred : ‖relError (ξ / η) a k‖ ≤ ‖relError (ξ / η) a (k + 1)‖ + 1 := by
      simpa only [Nat.add_sub_cancel] using norm_relError_pred_le hcf hn1 hq_mono
    linarith
  have hq0 : 1 ≤ ‖cfMatrix a (k + 1) 1 0‖ := by
    rw [cfMatrix_one_zero]
    exact one_le_norm_of_ne_zero (hcf.convDen_ne_zero (k + 1))
  have hq1 : 1 ≤ ‖cfMatrix a (k + 1) 1 1‖ := by
    rw [cfMatrix_one_one, convDenPrev_succ]
    exact one_le_norm_of_ne_zero (hcf.convDen_ne_zero k)
  have hδ0 : ‖cfMatrix a (k + 1) 1 0 *
      (cfMatrix a (k + 1) 1 0 * (ξ / η) - cfMatrix a (k + 1) 0 0)‖ ≤ M := by
    simpa only [cfMatrix_one_zero, cfMatrix_zero_zero, ← relError_def] using hδ_le
  have hδ1 : ‖cfMatrix a (k + 1) 1 1 *
      (cfMatrix a (k + 1) 1 1 * (ξ / η) - cfMatrix a (k + 1) 0 1)‖ ≤ M + 1 := by
    simpa only [cfMatrix_one_one, cfMatrix_zero_one, convDenPrev_succ, convNumPrev_succ,
      ← relError_def] using hδ_pred_le
  exact norm_sigmaCongr_entry_le_sigmaCongrEntryBound hσ hX hzero.sigmaForm_div_one
    (det_cfMatrix_eq_one_or_neg_one a (k + 1)) hq0 hq1 hM_nonneg hδ0 hδ1 i j

/-- Along any neat subset $N \subseteq \mathbb{N}$ of a continued fraction expansion of $\xi / \eta$
for a nontrivial zero $(\xi, \eta)^t$ of a $\sigma$-symmetric matrix $X$ with
$\sigma \in \{\mathrm{id}, \mathrm{conj}\}$, the set $\{X_{g_n, \sigma} \mid n \in N\}$ is bounded
in $\mathrm{M}(2, \mathbb{C})$. -/
theorem isBounded_sigmaCongr_cfMatrix_of_isNeatSubset {σ : ℂ →+* ℂ}
    {X : Matrix (Fin 2) (Fin 2) ℂ} {ξ η : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} {N : Set ℕ}
    (hσ : IsConjOrId σ) (hX : IsSigmaSymm σ X)
    (hzero : IsNontrivialSigmaZero Γ σ X ξ η) (hcf : IsCFExpansion (ξ / η) a z)
    (hN : IsNeatSubset a z N) :
    Bornology.IsBounded ((fun n ↦ sigmaCongr σ (cfMatrix a n) X) '' N) := by
  let R : ℝ := sigmaCongrEntryBound X (sSup ((fun m ↦ ‖relError (ξ / η) a m‖) '' N))
  rw [isBounded_iff_forall_norm_le]
  refine ⟨R, ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  rw [Matrix.norm_le_iff (sigmaCongrEntryBound_nonneg X _)]
  intro i j
  exact norm_sigmaCongr_cfMatrix_le_sigmaCongrEntryBound hσ hX hzero hcf hN hn i j

/-- Along any neat subset $N \subseteq \mathbb{N}$ of a continued fraction expansion of $\xi / \eta$
for a nontrivial zero $(\xi, \eta)^t$ of a $\sigma$-symmetric matrix $X \in
\mathrm{M}(2, k^{-1}\Gamma)$ ($k \in \mathbb{N}$) with $\sigma \in \{\mathrm{id}, \mathrm{conj}\}$,
the set $\{X_{g_n, \sigma} \mid n \in N\}$ is finite. -/
theorem finite_sigmaCongr_cfMatrix_of_isNeatSubset {σ : ℂ →+* ℂ}
    {X : Matrix (Fin 2) (Fin 2) ℂ} {ξ η : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} {N : Set ℕ} {k : ℕ}
    (hσ : IsConjOrId σ) (hX : IsSigmaSymm σ X)
    (hzero : IsNontrivialSigmaZero Γ σ X ξ η) (hcf : IsCFExpansion (ξ / η) a z)
    (hN : IsNeatSubset a z N) (hX_mem : X ∈ invScaleMatrixAddSubgroup Γ k) :
    ((fun n ↦ sigmaCongr σ (cfMatrix a n) X) '' N).Finite := by
  by_cases hk : k = 0
  · subst hk
    have hX0 : X = 0 := by
      ext i j
      obtain ⟨γ, hγ⟩ := mem_invScaleMatrixAddSubgroup_iff.mp hX_mem i j
      simpa using hγ
    refine (Set.finite_singleton (0 : Matrix (Fin 2) (Fin 2) ℂ)).subset ?_
    rintro _ ⟨n, -, rfl⟩
    simp [hX0, sigmaCongr_def]
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
    have hσΓ : ∀ γ ∈ Γ, σ γ ∈ Γ := by
      intro γ hγ
      rcases isConjOrId_iff.mp hσ with rfl | rfl
      · exact hγ
      · exact star_mem Γ hγ
    let R : ℝ := sigmaCongrEntryBound X (sSup ((fun m ↦ ‖relError (ξ / η) a m‖) '' N))
    let S : Set ℂ := {w : ℂ | ∃ γ : Γ, w = (γ : ℂ) / (k : ℂ)} ∩ Metric.closedBall 0 R
    have hS_fin : S.Finite := finite_invScale_inter_closedBall Γ hk_pos R
    have hpi_fin : (Set.pi Set.univ fun _ : Fin 2 × Fin 2 ↦ S).Finite :=
      Set.Finite.pi fun _ ↦ hS_fin
    let e : Matrix (Fin 2) (Fin 2) ℂ → (Fin 2 × Fin 2 → ℂ) := fun Y p ↦ Y p.1 p.2
    have he_inj : Function.Injective e := fun Y₁ Y₂ h ↦ Matrix.ext fun i j ↦ congr_fun h (i, j)
    refine Set.Finite.of_finite_image (f := e) ?_ he_inj.injOn
    refine hpi_fin.subset ?_
    rintro _ ⟨_, ⟨n, hn, rfl⟩, rfl⟩ p -
    have hmem : sigmaCongr σ (cfMatrix a n) X ∈ invScaleMatrixAddSubgroup Γ k :=
      sigmaCongr_mem_invScaleMatrixAddSubgroup hσΓ
        (mem_subringMatrixAddSubgroup_iff.mp (cfMatrix_mem_subringMatrixAddSubgroup a n))
        hk_pos hX_mem
    refine ⟨mem_invScaleMatrixAddSubgroup_iff.mp hmem p.1 p.2, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_sigmaCongr_cfMatrix_le_sigmaCongrEntryBound hσ hX hzero hcf hN hn p.1 p.2

end MatrixFiniteness

/-- Along any continued fraction expansion $(a, z)$ of $z_0 \in \mathbb{C}$ over a subring
$\Gamma \le \mathbb{C}$, $z_0$ is a dehomogenized root of the $\sigma$-form of $X$ if and only if
$z_{n+1}$ is a dehomogenized root of the $\sigma$-form of $X_{g_n, \sigma}$. -/
theorem sigmaForm_eq_zero_iff_sigmaCongr_cfMatrix {Γ : Subring ℂ} (X : Matrix (Fin 2) (Fin 2) ℂ)
    (σ : ℂ →+* ℂ) {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (hcf : IsCFExpansion z₀ a z) (n : ℕ) :
    sigmaForm σ X z₀ 1 = 0 ↔
      sigmaForm σ (sigmaCongr σ (cfMatrix a n) X) (z (n + 1)) 1 = 0 := by
  let c : ℂ := z (n + 1) * (↑(convDen a n) : ℂ) + (↑(convDenPrev a n) : ℂ)
  have hc_ne : c ≠ 0 := iter_mul_convDen_add_convDenPrev_ne_zero hcf n
  have hσc_ne : σ c ≠ 0 := (map_ne_zero_iff σ (RingHom.injective σ)).mpr hc_ne
  have hnum : cfMatrix a n 0 0 * z (n + 1) + cfMatrix a n 0 1 * 1 = c * z₀ := by
    rw [cfMatrix_zero_zero, cfMatrix_zero_one, mul_one, mul_comm _ (z (n + 1))]
    exact (iter_mul_convDen_add_convDenPrev_mul hcf n).symm
  have hden : cfMatrix a n 1 0 * z (n + 1) + cfMatrix a n 1 1 * 1 = c * 1 := by
    rw [cfMatrix_one_zero, cfMatrix_one_one, mul_one, mul_one, mul_comm _ (z (n + 1))]
  rw [sigmaForm_sigmaCongr, hnum, hden, sigmaForm_mul,
    mul_eq_zero, or_iff_right (mul_ne_zero hσc_ne hc_ne), eq_comm]

/-! ### 3. Irrationality of $\sqrt{2}$ over $K$ and standing-assumption counterexamples -/

private lemma nat_sq_ne_two_mul_sq : ∀ b a : ℕ, b ≠ 0 → a ^ 2 ≠ 2 * b ^ 2 := by
  intro b
  refine Nat.strongRecOn b fun b ih a hb hsq ↦ ?_
  have ha_even : a % 2 = 0 := by
    have hmod : (a * a) % 2 = 0 := by
      have : a * a = 2 * b ^ 2 := by simpa only [sq] using hsq
      omega
    rw [Nat.mul_mod] at hmod
    have hlt : a % 2 < 2 := Nat.mod_lt a (by decide)
    have hcases : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · exact h0
    · rw [h1] at hmod
      omega
  obtain ⟨a₁, rfl⟩ : ∃ a₁, a = 2 * a₁ := ⟨a / 2, by omega⟩
  have hb_sq : b ^ 2 = 2 * a₁ ^ 2 := by nlinarith
  have ha₁_ne : a₁ ≠ 0 := by
    intro ha0
    subst ha0
    have : b ^ 2 = 0 := by simpa using hb_sq
    exact hb (sq_eq_zero_iff.mp this)
  have ha₁_lt : a₁ < b := by
    by_contra! hle
    have hmul_le : b * b ≤ a₁ * a₁ := Nat.mul_le_mul hle hle
    have hpos : 0 < a₁ * a₁ := Nat.mul_pos (Nat.pos_of_ne_zero ha₁_ne) (Nat.pos_of_ne_zero ha₁_ne)
    have hb_mul : b * b = 2 * (a₁ * a₁) := by simpa only [sq] using hb_sq
    omega
  exact ih a₁ ha₁_lt b ha₁_ne hb_sq

private lemma ofReal_mem_quotientSubfield_exists_rat (Γ : Subring ℂ)
    [IsDiscreteEuclideanSubring Γ] {x : ℝ} (hx : (x : ℂ) ∈ quotientSubfield Γ) :
    ∃ m n : ℤ, n ≠ 0 ∧ x = (m : ℝ) / (n : ℝ) := by
  obtain ⟨p, q, hq, hxq⟩ := mem_quotientSubfield_iff.mp hx
  have hq_ne : (q : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hq
  obtain ⟨n, hn⟩ := exists_nat_normSq Γ q
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    rw [← hn]
    exact normSq_pos.mpr hq_ne
  have hn_ne : (n : ℤ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hprod_eq : ((x * (n : ℝ) : ℝ) : ℂ) = (p : ℂ) * starRingEnd ℂ (q : ℂ) := by
    have hconj : (q : ℂ) * starRingEnd ℂ (q : ℂ) = (n : ℂ) := by
      rw [mul_conj, hn]
      norm_cast
    calc
      ((x * (n : ℝ) : ℝ) : ℂ) = (x : ℂ) * (n : ℂ) := by push_cast; rfl
      _ = ((p : ℂ) / (q : ℂ)) * ((q : ℂ) * starRingEnd ℂ (q : ℂ)) := by rw [hxq, hconj]
      _ = (p : ℂ) * starRingEnd ℂ (q : ℂ) := by field_simp [hq_ne]
  have hmem : ((x * (n : ℝ) : ℝ) : ℂ) ∈ Γ := by
    rw [hprod_eq]
    exact Γ.mul_mem p.2 (star_mem Γ q.2)
  obtain ⟨m, hm⟩ := (ofReal_mem_iff_exists_int Γ (x * (n : ℝ))).mp hmem
  refine ⟨m, (n : ℤ), hn_ne, ?_⟩
  push_cast
  exact eq_div_of_mul_eq hn_pos.ne' hm

private lemma sqrt_two_not_mem_quotientSubfield (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] :
    (Real.sqrt 2 : ℂ) ∉ quotientSubfield Γ := by
  intro hmem
  obtain ⟨m, n, hn_ne, hdiv⟩ := ofReal_mem_quotientSubfield_exists_rat Γ hmem
  have hn_real_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn_ne
  have hmul : (m : ℝ) = Real.sqrt 2 * (n : ℝ) := ((eq_div_iff hn_real_ne).mp hdiv).symm
  have hsq_real : ((m ^ 2 : ℤ) : ℝ) = ((2 * n ^ 2 : ℤ) : ℝ) := by
    push_cast
    calc
      (m : ℝ) ^ 2 = (Real.sqrt 2 * (n : ℝ)) ^ 2 := by rw [hmul]
      _ = (Real.sqrt 2) ^ 2 * (n : ℝ) ^ 2 := by ring
      _ = 2 * (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq_int : m ^ 2 = 2 * n ^ 2 := Int.cast_injective hsq_real
  have hsq_nat : m.natAbs ^ 2 = 2 * n.natAbs ^ 2 := by
    have h1 : ((m.natAbs ^ 2 : ℕ) : ℤ) = m ^ 2 := Int.natCast_pow m.natAbs 2 ▸ Int.natAbs_sq m
    have h2 : ((2 * n.natAbs ^ 2 : ℕ) : ℤ) = 2 * n ^ 2 := by push_cast; rw [sq_abs]
    exact_mod_cast h1.trans (hsq_int.trans h2.symm)
  exact nat_sq_ne_two_mul_sq n.natAbs m.natAbs (Int.natAbs_ne_zero.mpr hn_ne) hsq_nat

private noncomputable def line392Alg (ζ : ℂ) : gaussianIntSubring := by
  classical
  exact if ζ = (Real.sqrt 2 : ℂ) / 10 then 1 else nearestIntAlgorithm gaussianIntSubring ζ

/-- Concrete counterexample over `gaussianIntSubring` (`X = twoByTwo 50 0 0 (-1)`,
$\sigma = \mathrm{id}$, $\xi = \sqrt{2} / 10$, $\eta = 1$, and a continued fraction expansion
$(a, z)$ with $a_0 = 1$) showing that replacing the quadratic coefficient $\|X_{00}\|$ by
$\|X_{00} (\xi / \eta)\|$ strictly underestimates $\|(X_{g_1, \mathrm{id}})_{11}\| = 49$. -/
theorem finmat_proof_line392_counterexample :
    ∃ (X : Matrix (Fin 2) (Fin 2) ℂ) (ξ η : ℂ) (a : ℕ → gaussianIntSubring) (z : ℕ → ℂ),
      X = twoByTwo (50 : ℂ) 0 0 (-1) ∧
        ξ = (Real.sqrt 2 : ℂ) / 10 ∧
        η = 1 ∧
        a 0 = 1 ∧
        IsSigmaSymm (RingHom.id ℂ) X ∧
        X ∈ subringMatrixAddSubgroup gaussianIntSubring ∧
        IsNontrivialSigmaZero gaussianIntSubring (RingHom.id ℂ) X ξ η ∧
        IsCFExpansion (ξ / η) a z ∧
        (‖2 * X 0 0 * (ξ / η)‖ + ‖X 0 1‖ + ‖X 1 0‖) * ‖relError (ξ / η) a 0‖ +
            ‖X 0 0 * (ξ / η)‖ * ‖relError (ξ / η) a 0‖ ^ 2 <
          ‖sigmaCongr (RingHom.id ℂ) (cfMatrix a 1) X 1 1‖ := by
  let X : Matrix (Fin 2) (Fin 2) ℂ := twoByTwo (50 : ℂ) 0 0 (-1)
  let ξ : ℂ := (Real.sqrt 2 : ℂ) / 10
  let η : ℂ := 1
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_lt_two : Real.sqrt 2 < 2 := by nlinarith
  have hξ_not_mem : ξ ∉ quotientSubfield gaussianIntSubring := by
    intro hmem
    have h10 : (10 : ℂ) ∈ quotientSubfield gaussianIntSubring := by simp
    have hmul : ξ * 10 ∈ quotientSubfield gaussianIntSubring :=
      (quotientSubfield gaussianIntSubring).mul_mem hmem h10
    have heq : ξ * 10 = (Real.sqrt 2 : ℂ) := by dsimp only [ξ]; ring
    exact sqrt_two_not_mem_quotientSubfield gaussianIntSubring (heq ▸ hmul)
  have halg : IsCFAlgorithm gaussianIntSubring line392Alg := by
    rw [isCFAlgorithm_iff]; intro ζ hζ; dsimp only [line392Alg]; split_ifs with h
    · rw [h, OneMemClass.coe_one]
      have hcast : (Real.sqrt 2 : ℂ) / 10 - 1 = ((Real.sqrt 2 / 10 - 1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith
    · exact (isCFAlgorithm_iff.mp (isCFAlgorithm_nearestIntAlgorithm gaussianIntSubring)) ζ hζ
  let a : ℕ → gaussianIntSubring := algPartialQuot (ξ / η) line392Alg
  let z : ℕ → ℂ := algIterSeq (ξ / η) line392Alg
  have hdiv_eq : ξ / η = ξ := div_one ξ
  have hdiv_not_mem : ξ / η ∉ quotientSubfield gaussianIntSubring := by rwa [hdiv_eq]
  have hcf : IsCFExpansion (ξ / η) a z :=
    (isAlgorithmicCFExpansion_algPartialQuot hdiv_not_mem halg).isCFExpansion
  have ha0 : a 0 = 1 := by
    dsimp only [a]; rw [algPartialQuot_apply, algIterSeq_zero, hdiv_eq]
    dsimp only [line392Alg, ξ]; simp
  have hsymm : IsSigmaSymm (RingHom.id ℂ) X := by
    rw [isSigmaSymm_iff]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hX_mem : X ∈ subringMatrixAddSubgroup gaussianIntSubring := by
    rw [mem_subringMatrixAddSubgroup_iff]; intro i j
    fin_cases i <;> fin_cases j <;> simp [X]
  have hzero : IsNontrivialSigmaZero gaussianIntSubring (RingHom.id ℂ) X ξ η := by
    rw [isNontrivialSigmaZero_iff]; refine ⟨one_ne_zero, hdiv_not_mem, ?_⟩
    rw [sigmaForm_def]
    have hcsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast hs_sq
    dsimp only [X, ξ, η]
    simp only [twoByTwo_zero_zero, twoByTwo_zero_one, twoByTwo_one_zero,
      twoByTwo_one_one, RingHom.id_apply]
    linear_combination (1 / 2 : ℂ) * hcsq
  refine ⟨X, ξ, η, a, z, rfl, rfl, rfl, ha0, hsymm, hX_mem, hzero, hcf, ?_⟩
  have hrel0 : ‖relError (ξ / η) a 0‖ = 1 - Real.sqrt 2 / 10 := by
    rw [relError_def, convDen_zero, convNum_zero, ha0, OneMemClass.coe_one, one_mul, one_mul,
      hdiv_eq]
    have hcast : ξ - 1 = ((Real.sqrt 2 / 10 - 1 : ℝ) : ℂ) := by dsimp only [ξ]; push_cast; ring
    rw [hcast, norm_real, Real.norm_of_nonpos (by linarith)]; ring
  have hD1 : ‖sigmaCongr (RingHom.id ℂ) (cfMatrix a 1) X 1 1‖ = 49 := by
    rw [sigmaCongr_one_one, cfMatrix_zero_one, cfMatrix_one_one, convNumPrev_succ,
      convDenPrev_succ, convNum_zero, convDen_zero, ha0, OneMemClass.coe_one, sigmaForm_def]
    dsimp only [X]; norm_num
  have h2Az : ‖2 * X 0 0 * (ξ / η)‖ = 10 * Real.sqrt 2 := by
    rw [hdiv_eq]
    have hcast : 2 * X 0 0 * ξ = ((10 * Real.sqrt 2 : ℝ) : ℂ) := by
      dsimp only [X, ξ]; simp only [twoByTwo_zero_zero]; push_cast; ring
    rw [hcast, norm_real, Real.norm_of_nonneg (by positivity)]
  have hAz : ‖X 0 0 * (ξ / η)‖ = 5 * Real.sqrt 2 := by
    rw [hdiv_eq]
    have hcast : X 0 0 * ξ = ((5 * Real.sqrt 2 : ℝ) : ℂ) := by
      dsimp only [X, ξ]; simp only [twoByTwo_zero_zero]; push_cast; ring
    rw [hcast, norm_real, Real.norm_of_nonneg (by positivity)]
  have hB : ‖X 0 1‖ = 0 := by simp [X]
  have hC : ‖X 1 0‖ = 0 := by simp [X]
  rw [hrel0, hD1, h2Az, hAz, hB, hC]; nlinarith

/-- Concrete counterexample over `gaussianIntSubring` ($a = -1$, $b = 0$, $c = 2$, $z = \sqrt{2}$)
with $\mathrm{Im}(a) = \mathrm{Im}(c) = 0$, $a \ne 0$, $z \notin \mathbb{Q}(i)$, and
`hermitianQuadPoly` vanishing at $z$, whereas $(\|b\|^2 - \mathrm{Re}(a)\mathrm{Re}(c)) /
\mathrm{Re}(a) = -2 < 0$. -/
theorem remark38_denom_gaussianInt_counterexample :
    ∃ (a b c : gaussianIntSubring) (z : ℂ),
      a = -1 ∧ b = 0 ∧ c = 2 ∧ z = (Real.sqrt 2 : ℂ) ∧
        (a : ℂ).im = 0 ∧ (c : ℂ).im = 0 ∧ a ≠ 0 ∧
        z ∉ quotientSubfield gaussianIntSubring ∧
        hermitianQuadPoly (a : ℂ) (b : ℂ) (c : ℂ) z = 0 ∧
        (‖(b : ℂ)‖ ^ 2 - (a : ℂ).re * (c : ℂ).re) / (a : ℂ).re < 0 := by
  have hce := hermitianQuadPoly_remark_denom_counterexample
  refine ⟨-1, 0, 2, (Real.sqrt 2 : ℂ), rfl, rfl, rfl, rfl, ?_, ?_, ?_,
    sqrt_two_not_mem_quotientSubfield gaussianIntSubring, ?_, ?_⟩
  · simp
  · simp
  · intro h0
    have hval : ((-1 : gaussianIntSubring) : ℂ) = ((0 : gaussianIntSubring) : ℂ) :=
      congrArg Subtype.val h0
    norm_num at hval
  · simpa using hce.2.2.2.1
  · simpa using hce.2.2.2.2

/-! ### 4. Quadratic surds, neat-subset finiteness, and the converse of Lagrange's theorem -/

/-- Predicate that $z \in \mathbb{C}$ is a quadratic surd with respect to a subring
$\Gamma \le \mathbb{C}$: $z$ lies outside `quotientSubfield Γ` and satisfies a quadratic equation
$a z^2 + b z + c = 0$ with coefficients $a, b, c \in \Gamma$ and $a \ne 0$. -/
def IsQuadraticSurd (Γ : Subring ℂ) (z : ℂ) : Prop :=
  z ∉ quotientSubfield Γ ∧ ∃ a b c : Γ, a ≠ 0 ∧ (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0

/-- Definitional unfolding of `IsQuadraticSurd`. -/
theorem isQuadraticSurd_def (Γ : Subring ℂ) (z : ℂ) :
    IsQuadraticSurd Γ z =
      (z ∉ quotientSubfield Γ ∧
        ∃ a b c : Γ, a ≠ 0 ∧ (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) := by
  rfl

@[grind =]
theorem isQuadraticSurd_iff {Γ : Subring ℂ} {z : ℂ} :
    IsQuadraticSurd Γ z ↔
      z ∉ quotientSubfield Γ ∧
        ∃ a b c : Γ, a ≠ 0 ∧ (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0 := by
  rfl

/-- Over every discrete Euclidean subring $\Gamma \le \mathbb{C}$, $\sqrt{2}$ is a quadratic
surd. -/
theorem isQuadraticSurd_sqrt_two (Γ : Subring ℂ) [IsDiscreteEuclideanSubring Γ] :
    IsQuadraticSurd Γ (Real.sqrt 2 : ℂ) := by
  refine ⟨sqrt_two_not_mem_quotientSubfield Γ, 1, 0, -2, one_ne_zero, ?_⟩
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  push_cast
  linear_combination hsq

private lemma quad_ne_zero_of_mem_quotientSubfield {Γ : Subring ℂ} {a b c : Γ} {w ζ : ℂ}
    (ha : a ≠ 0) (hw_not_mem : w ∉ quotientSubfield Γ)
    (hpoly : (a : ℂ) * w ^ 2 + (b : ℂ) * w + (c : ℂ) = 0)
    (hζ : ζ ∈ quotientSubfield Γ) :
    (a : ℂ) * ζ ^ 2 + (b : ℂ) * ζ + (c : ℂ) ≠ 0 := by
  intro hζ_zero
  have hfac : ((a : ℂ) * (w + ζ) + (b : ℂ)) * (w - ζ) = 0 := by
    linear_combination hpoly - hζ_zero
  rcases mul_eq_zero.mp hfac with hlin | hsub
  · have ha_ne : (a : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr ha
    have hw_eq : w = -(b : ℂ) / (a : ℂ) - ζ := by
      apply mul_left_cancel₀ ha_ne
      field_simp [ha_ne]
      linear_combination hlin
    have hmem : -(b : ℂ) / (a : ℂ) - ζ ∈ quotientSubfield Γ :=
      (quotientSubfield Γ).sub_mem
        ((quotientSubfield Γ).div_mem
          ((quotientSubfield Γ).neg_mem (coe_mem_quotientSubfield Γ b))
          (coe_mem_quotientSubfield Γ a))
        hζ
    exact hw_not_mem (hw_eq ▸ hmem)
  · exact hw_not_mem (sub_eq_zero.mp hsub ▸ hζ)

private lemma finite_setOf_quad_eq_zero {A B C : ℂ} (hA : A ≠ 0) :
    {w : ℂ | A * w ^ 2 + B * w + C = 0}.Finite := by
  let S : Set ℂ := {w : ℂ | A * w ^ 2 + B * w + C = 0}
  change S.Finite
  rcases S.eq_empty_or_nonempty with hempty | ⟨w₀, hw₀⟩
  · rw [hempty]
    exact Set.finite_empty
  · have hw₀_eq : A * w₀ ^ 2 + B * w₀ + C = 0 := hw₀
    refine ((Set.finite_singleton (-B / A - w₀)).insert w₀).subset ?_
    intro w hw
    have hw_eq : A * w ^ 2 + B * w + C = 0 := hw
    have hfac : (w - w₀) * (A * (w + w₀) + B) = 0 := by
      linear_combination hw_eq - hw₀_eq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rw [sub_eq_zero.mp h1]
      exact Set.mem_insert w₀ _
    · refine Set.mem_insert_of_mem w₀ (Set.mem_singleton_iff.mpr ?_)
      apply mul_left_cancel₀ hA
      field_simp [hA]
      linear_combination h2

/-- For any quadratic surd $z_0$ over a discrete Euclidean subring $\Gamma \le \mathbb{C}$, any
continued fraction expansion $(a, z)$ of $z_0$, and any neat subset $N \subseteq \mathbb{N}$ for
the expansion, both $\{z_{n+1} \mid n \in N\}$ and $\{a_{n+1} \mid n \in N\}$ are finite. -/
theorem finite_iter_and_partialQuot_of_isNeatSubset {Γ : Subring ℂ}
    [IsDiscreteEuclideanSubring Γ] {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} {N : Set ℕ}
    (hz : IsQuadraticSurd Γ z₀) (hcf : IsCFExpansion z₀ a z) (hN : IsNeatSubset a z N) :
    ((fun n ↦ z (n + 1)) '' N).Finite ∧ ((fun n ↦ a (n + 1)) '' N).Finite := by
  obtain ⟨hz_not_mem, a₀, b₀, c₀, ha₀, hpoly⟩ := hz
  let X : Matrix (Fin 2) (Fin 2) ℂ :=
    twoByTwo (a₀ : ℂ) ((b₀ : ℂ) / 2) ((b₀ : ℂ) / 2) (c₀ : ℂ)
  have hX_symm : IsSigmaSymm (RingHom.id ℂ) X := by
    rw [isSigmaSymm_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hf_z0 : sigmaForm (RingHom.id ℂ) X z₀ 1 = 0 := by
    rw [sigmaForm_def]
    dsimp only [X]
    simp only [twoByTwo_zero_zero, twoByTwo_zero_one, twoByTwo_one_zero,
      twoByTwo_one_one, RingHom.id_apply, mul_one]
    linear_combination hpoly
  have hzero : IsNontrivialSigmaZero Γ (RingHom.id ℂ) X z₀ 1 :=
    ⟨one_ne_zero, by simpa only [div_one] using hz_not_mem, hf_z0⟩
  have hX_mem : X ∈ invScaleMatrixAddSubgroup Γ 2 := by
    rw [mem_invScaleMatrixAddSubgroup_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · refine ⟨2 * a₀, ?_⟩
      dsimp only [X]; rw [twoByTwo_zero_zero]; push_cast; ring
    · exact ⟨b₀, rfl⟩
    · exact ⟨b₀, rfl⟩
    · refine ⟨2 * c₀, ?_⟩
      dsimp only [X]; rw [twoByTwo_one_one]; push_cast; ring
  have hcf_div : IsCFExpansion (z₀ / 1) a z := by simpa only [div_one] using hcf
  have hM_fin : ((fun n ↦ sigmaCongr (RingHom.id ℂ) (cfMatrix a n) X) '' N).Finite :=
    finite_sigmaCongr_cfMatrix_of_isNeatSubset isConjOrId_id hX_symm hzero hcf_div hN hX_mem
  have hY00_ne : ∀ n : ℕ, sigmaCongr (RingHom.id ℂ) (cfMatrix a n) X 0 0 ≠ 0 := by
    intro n h00
    rw [sigmaCongr_zero_zero, cfMatrix_zero_zero, cfMatrix_one_zero,
      sigmaForm_eq_zero_iff_div_one (hcf.coe_convDen_ne_zero n)] at h00
    let r : ℂ := (↑(convNum a n) : ℂ) / (↑(convDen a n) : ℂ)
    have hr_mem : r ∈ quotientSubfield Γ :=
      mem_quotientSubfield_iff.mpr ⟨convNum a n, convDen a n, hcf.convDen_ne_zero n, rfl⟩
    have hr_quad : (a₀ : ℂ) * r ^ 2 + (b₀ : ℂ) * r + (c₀ : ℂ) = 0 := by
      rw [sigmaForm_def] at h00; dsimp only [X] at h00
      simp only [twoByTwo_zero_zero, twoByTwo_zero_one, twoByTwo_one_zero,
        twoByTwo_one_one, RingHom.id_apply, mul_one] at h00
      linear_combination h00
    exact quad_ne_zero_of_mem_quotientSubfield ha₀ hz_not_mem hpoly hr_mem hr_quad
  have hZ_fin : ((fun n ↦ z (n + 1)) '' N).Finite := by
    refine ((hM_fin.sep fun Y ↦ Y 0 0 ≠ 0).biUnion fun Y hY ↦
      finite_setOf_quad_eq_zero (B := Y 0 1 + Y 1 0) (C := Y 1 1) hY.2).subset ?_
    rintro _ ⟨n, hn, rfl⟩
    let Y : Matrix (Fin 2) (Fin 2) ℂ := sigmaCongr (RingHom.id ℂ) (cfMatrix a n) X
    refine Set.mem_biUnion (x := Y) ⟨⟨n, hn, rfl⟩, hY00_ne n⟩ ?_
    have hroot : sigmaForm (RingHom.id ℂ) Y (z (n + 1)) 1 = 0 :=
      (sigmaForm_eq_zero_iff_sigmaCongr_cfMatrix X (RingHom.id ℂ) hcf n).mp hf_z0
    rw [sigmaForm_def] at hroot; simp only [RingHom.id_apply, mul_one] at hroot
    change Y 0 0 * z (n + 1) ^ 2 + (Y 0 1 + Y 1 0) * z (n + 1) + Y 1 1 = 0
    linear_combination hroot
  refine ⟨hZ_fin, (hZ_fin.biUnion fun ζ _ ↦ finite_setOf_norm_sub_le Γ ζ 1).subset ?_⟩
  rintro _ ⟨n, hn, rfl⟩
  exact Set.mem_biUnion ⟨n, hn, rfl⟩ (hcf.isIterationSeq.norm_sub_lt_one (n + 1)).le

/-- Converse of Lagrange's theorem for general complex continued fractions: if $z_0 \in \mathbb{C}$
admits a continued fraction expansion $(a, z)$ over a discrete Euclidean subring
$\Gamma \le \mathbb{C}$ whose partial quotient sequence $a$ is eventually periodic, then $z_0$ is a
quadratic surd with respect to $\Gamma$. -/
theorem isQuadraticSurd_of_eventuallyPeriodic {Γ : Subring ℂ} [IsDiscreteEuclideanSubring Γ]
    {z₀ : ℂ} {a : ℕ → Γ} {z : ℕ → ℂ} (hcf : IsCFExpansion z₀ a z)
    (hper : ∃ n₀ k : ℕ, 1 ≤ k ∧ ∀ n ≥ n₀, a (n + k) = a n) :
    IsQuadraticSurd Γ z₀ := by
  have hz₀_not_mem : z₀ ∉ quotientSubfield Γ := hcf.not_mem_quotientSubfield
  obtain ⟨n₀, k, hk, hper_eq⟩ := hper
  let a' : ℕ → Γ := fun j ↦ a (n₀ + j)
  have ha'_eq : (fun j ↦ a (n₀ + k + j)) = a' := funext fun j ↦ by
    rw [show n₀ + k + j = (n₀ + j) + k by omega]
    exact hper_eq (n₀ + j) (Nat.le_add_right n₀ j)
  have hcf₁ : IsCFExpansion (z n₀) a' (fun j ↦ z (n₀ + j)) := hcf.shift n₀
  have hcf₂ : IsCFExpansion (z (n₀ + k)) a' (fun j ↦ z (n₀ + k + j)) := by
    simpa only [ha'_eq] using hcf.shift (n₀ + k)
  have hz_eq : z (n₀ + k) = z n₀ :=
    tendsto_nhds_unique (tendsto_convergent_of_isCFExpansion hcf₂)
      (tendsto_convergent_of_isCFExpansion hcf₁)
  let m : ℕ := k - 1
  have hm_succ : n₀ + (m + 1) = n₀ + k := by omega
  let w : ℂ := z n₀
  have hw_not_mem : w ∉ quotientSubfield Γ := hcf.iter_not_mem_quotientSubfield n₀
  have hw_rel : (w * (↑(convDen a' m) : ℂ) + (↑(convDenPrev a' m) : ℂ)) * w =
      w * (↑(convNum a' m) : ℂ) + (↑(convNumPrev a' m) : ℂ) := by
    simpa only [w, hm_succ, hz_eq] using iter_mul_convDen_add_convDenPrev_mul hcf₁ m
  let A : Γ := convDen a' m
  let B : Γ := convDenPrev a' m - convNum a' m
  let C : Γ := -convNumPrev a' m
  have hA_ne : A ≠ 0 := hcf₁.convDen_ne_zero m
  have hw_quad : (A : ℂ) * w ^ 2 + (B : ℂ) * w + (C : ℂ) = 0 := by
    dsimp only [A, B, C]; rw [AddSubgroupClass.coe_sub, NegMemClass.coe_neg]
    linear_combination hw_rel
  rcases n₀ with _ | r
  · exact ⟨hz₀_not_mem, A, B, C, hA_ne, by simpa only [w, hcf.zero_eq] using hw_quad⟩
  · let P : Γ := convNum a r; let P' : Γ := convNumPrev a r
    let Q : Γ := convDen a r; let Q' : Γ := convDenPrev a r
    have hmob : w * ((Q : ℂ) * z₀ - (P : ℂ)) = (P' : ℂ) - (Q' : ℂ) * z₀ := by
      have hid := iter_mul_convDen_add_convDenPrev_mul hcf r
      dsimp only [w, P, P', Q, Q']; linear_combination hid
    let D : Γ := A * Q' ^ 2 - B * Q * Q' + C * Q ^ 2
    let E : Γ := -(2 * A * P' * Q') + B * (P' * Q + P * Q') - 2 * C * P * Q
    let F : Γ := A * P' ^ 2 - B * P * P' + C * P ^ 2
    have hD_ne : D ≠ 0 := by
      intro hD0
      have hQ_ne : Q ≠ 0 := hcf.convDen_ne_zero r
      have hQ_coe_ne : (Q : ℂ) ≠ 0 := Subtype.coe_ne_coe.mpr hQ_ne
      let ζ : ℂ := -(Q' : ℂ) / (Q : ℂ)
      have hζ_mem : ζ ∈ quotientSubfield Γ := by
        have hdiv : ζ = ((-Q' : Γ) : ℂ) / (Q : ℂ) := by push_cast; rfl
        exact hdiv ▸ mem_quotientSubfield_iff.mpr ⟨-Q', Q, hQ_ne, rfl⟩
      have hD_coe : (D : ℂ) = 0 := by simp [hD0]
      have hζ_quad : (A : ℂ) * ζ ^ 2 + (B : ℂ) * ζ + (C : ℂ) = 0 := by
        apply mul_right_cancel₀ (pow_ne_zero 2 hQ_coe_ne)
        have hexp : ((A : ℂ) * ζ ^ 2 + (B : ℂ) * ζ + (C : ℂ)) * (Q : ℂ) ^ 2 = (D : ℂ) := by
          dsimp only [ζ, D]; push_cast; field_simp [hQ_coe_ne]; ring
        rw [hexp, hD_coe, zero_mul]
      exact quad_ne_zero_of_mem_quotientSubfield hA_ne hw_not_mem hw_quad hζ_mem hζ_quad
    have hz₀_quad : (D : ℂ) * z₀ ^ 2 + (E : ℂ) * z₀ + (F : ℂ) = 0 := by
      let u : ℂ := (Q : ℂ) * z₀ - (P : ℂ); let v : ℂ := (P' : ℂ) - (Q' : ℂ) * z₀
      have hv_quad : (A : ℂ) * v ^ 2 + (B : ℂ) * v * u + (C : ℂ) * u ^ 2 = 0 := by
        calc (A : ℂ) * v ^ 2 + (B : ℂ) * v * u + (C : ℂ) * u ^ 2
            = (A : ℂ) * (w * u) ^ 2 + (B : ℂ) * (w * u) * u + (C : ℂ) * u ^ 2 := by rw [hmob]
          _ = u ^ 2 * ((A : ℂ) * w ^ 2 + (B : ℂ) * w + (C : ℂ)) := by ring
          _ = 0 := by rw [hw_quad, mul_zero]
      dsimp only [D, E, F, u, v] at hv_quad ⊢; push_cast; linear_combination hv_quad
    exact ⟨hz₀_not_mem, D, E, F, hD_ne, hz₀_quad⟩

/-! ### 5. Non-eventually-periodic continued fraction expansion of $\sqrt{2}$ -/

private def isBlock0 (n : ℕ) : Prop := ∃ k ≥ 1, n = 4 ^ k
private def isBlock1 (n : ℕ) : Prop := ∃ k ≥ 1, n = 4 ^ k + 1
private def isBlock2 (n : ℕ) : Prop := ∃ k ≥ 1, n = 4 ^ k + 2

private lemma four_pow_mod_four {k : ℕ} (hk : 1 ≤ k) : 4 ^ k % 4 = 0 := by
  rcases k with _ | m <;> [omega; simp [pow_succ]]

private lemma four_le_four_pow {k : ℕ} (hk : 1 ≤ k) : 4 ≤ 4 ^ k :=
  show 4 ^ 1 ≤ 4 ^ k from Nat.pow_le_pow_right (by decide) hk

private lemma lt_four_pow (m : ℕ) : m < 4 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [pow_succ]; omega

private lemma isBlock0_mod {n : ℕ} (h : isBlock0 n) : n % 4 = 0 ∧ 4 ≤ n := by
  obtain ⟨k, hk, rfl⟩ := h; exact ⟨four_pow_mod_four hk, four_le_four_pow hk⟩

private lemma isBlock1_mod {n : ℕ} (h : isBlock1 n) : n % 4 = 1 ∧ 5 ≤ n := by
  obtain ⟨k, hk, rfl⟩ := h
  have := four_pow_mod_four hk; have := four_le_four_pow hk; omega

private lemma isBlock2_mod {n : ℕ} (h : isBlock2 n) : n % 4 = 2 ∧ 6 ≤ n := by
  obtain ⟨k, hk, rfl⟩ := h
  have := four_pow_mod_four hk; have := four_le_four_pow hk; omega

private noncomputable def sqrtTwoNonPerQuot (Γ : Subring ℂ) (n : ℕ) : Γ := by
  classical
  exact if n = 0 then 1
    else if isBlock0 n ∨ isBlock2 n then 3
    else if isBlock1 n then -2
    else 2

private noncomputable def sqrtTwoNonPerIter (n : ℕ) : ℂ := by
  classical
  exact if n = 0 then (Real.sqrt 2 : ℂ)
    else if isBlock1 n then -1 - (Real.sqrt 2 : ℂ) / 2
    else if isBlock2 n then 2 + (Real.sqrt 2 : ℂ)
    else 1 + (Real.sqrt 2 : ℂ)

private lemma sqrtTwoNonPer_step (Γ : Subring ℂ) (n : ℕ) :
    0 < ‖sqrtTwoNonPerIter n - (sqrtTwoNonPerQuot Γ n : ℂ)‖ ∧
      ‖sqrtTwoNonPerIter n - (sqrtTwoNonPerQuot Γ n : ℂ)‖ ≤ 3 / 5 ∧
      sqrtTwoNonPerIter (n + 1) = (sqrtTwoNonPerIter n - (sqrtTwoNonPerQuot Γ n : ℂ))⁻¹ := by
  have hs_sq_real : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs_gt : (7 : ℝ) / 5 < Real.sqrt 2 := by nlinarith
  have hs_lt : Real.sqrt 2 < (3 : ℝ) / 2 := by nlinarith
  have hs_sq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by exact_mod_cast hs_sq_real
  have hinv_sub_one : ((Real.sqrt 2 : ℂ) - 1)⁻¹ = 1 + (Real.sqrt 2 : ℂ) :=
    inv_eq_of_mul_eq_one_right (by linear_combination hs_sq)
  have hinv_sub_two : ((Real.sqrt 2 : ℂ) - 2)⁻¹ = -1 - (Real.sqrt 2 : ℂ) / 2 :=
    inv_eq_of_mul_eq_one_right (by linear_combination -(1 / 2 : ℂ) * hs_sq)
  have hinv_one_sub_half : (1 - (Real.sqrt 2 : ℂ) / 2)⁻¹ = 2 + (Real.sqrt 2 : ℂ) :=
    inv_eq_of_mul_eq_one_right (by linear_combination -(1 / 2 : ℂ) * hs_sq)
  have hnorm_sub_one : 0 < ‖(Real.sqrt 2 : ℂ) - 1‖ ∧ ‖(Real.sqrt 2 : ℂ) - 1‖ ≤ 3 / 5 := by
    have hc : (Real.sqrt 2 : ℂ) - 1 = ((Real.sqrt 2 - 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_real, Real.norm_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hnorm_sub_two : 0 < ‖(Real.sqrt 2 : ℂ) - 2‖ ∧ ‖(Real.sqrt 2 : ℂ) - 2‖ ≤ 3 / 5 := by
    have hc : (Real.sqrt 2 : ℂ) - 2 = ((Real.sqrt 2 - 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_real, Real.norm_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩
  have hnorm_one_sub_half :
      0 < ‖1 - (Real.sqrt 2 : ℂ) / 2‖ ∧ ‖1 - (Real.sqrt 2 : ℂ) / 2‖ ≤ 3 / 5 := by
    have hc : 1 - (Real.sqrt 2 : ℂ) / 2 = ((1 - Real.sqrt 2 / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, norm_real, Real.norm_of_nonneg (by linarith)]; exact ⟨by linarith, by linarith⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · have hnb1 : ¬isBlock1 1 := fun h ↦ by have := (isBlock1_mod h).2; omega
    have hnb2 : ¬isBlock2 1 := fun h ↦ by have := (isBlock2_mod h).2; omega
    have hz1 : sqrtTwoNonPerIter 1 = 1 + (Real.sqrt 2 : ℂ) := by
      simp [sqrtTwoNonPerIter, hnb1, hnb2]
    have hz0 : sqrtTwoNonPerIter 0 = (Real.sqrt 2 : ℂ) := by simp [sqrtTwoNonPerIter]
    have ha0 : (sqrtTwoNonPerQuot Γ 0 : ℂ) = 1 := by simp [sqrtTwoNonPerQuot]
    rw [hz0, ha0, hz1, hinv_sub_one]; exact ⟨hnorm_sub_one.1, hnorm_sub_one.2, rfl⟩
  · by_cases hb0 : isBlock0 n
    · have hnb1 : ¬isBlock1 n := fun h ↦ by
        have := (isBlock0_mod hb0).1; have := (isBlock1_mod h).1; omega
      have hnb2 : ¬isBlock2 n := fun h ↦ by
        have := (isBlock0_mod hb0).1; have := (isBlock2_mod h).1; omega
      have hb1_succ : isBlock1 (n + 1) := by obtain ⟨k, hk, rfl⟩ := hb0; exact ⟨k, hk, rfl⟩
      have hzn : sqrtTwoNonPerIter n = 1 + (Real.sqrt 2 : ℂ) := by
        simp [sqrtTwoNonPerIter, hn0, hnb1, hnb2]
      have han : (sqrtTwoNonPerQuot Γ n : ℂ) = 3 := by simp [sqrtTwoNonPerQuot, hn0, hb0]
      have hz_succ : sqrtTwoNonPerIter (n + 1) = -1 - (Real.sqrt 2 : ℂ) / 2 := by
        simp [sqrtTwoNonPerIter, hb1_succ]
      have hdiff : sqrtTwoNonPerIter n - (sqrtTwoNonPerQuot Γ n : ℂ) =
          (Real.sqrt 2 : ℂ) - 2 := by rw [hzn, han]; ring
      rw [hdiff, hz_succ, hinv_sub_two]; exact ⟨hnorm_sub_two.1, hnorm_sub_two.2, rfl⟩
    · by_cases hb2 : isBlock2 n
      · have hnb1 : ¬isBlock1 n := fun h ↦ by
          have := (isBlock2_mod hb2).1; have := (isBlock1_mod h).1; omega
        have hnb1_succ : ¬isBlock1 (n + 1) := fun h ↦ by
          have := (isBlock2_mod hb2).1; have := (isBlock1_mod h).1; omega
        have hnb2_succ : ¬isBlock2 (n + 1) := fun h ↦ by
          have := (isBlock2_mod hb2).1; have := (isBlock2_mod h).1; omega
        have hzn : sqrtTwoNonPerIter n = 2 + (Real.sqrt 2 : ℂ) := by
          simp [sqrtTwoNonPerIter, hn0, hnb1, hb2]
        have han : (sqrtTwoNonPerQuot Γ n : ℂ) = 3 := by simp [sqrtTwoNonPerQuot, hn0, hb2]
        have hz_succ : sqrtTwoNonPerIter (n + 1) = 1 + (Real.sqrt 2 : ℂ) := by
          simp [sqrtTwoNonPerIter, hnb1_succ, hnb2_succ]
        have hdiff : sqrtTwoNonPerIter n - (sqrtTwoNonPerQuot Γ n : ℂ) =
            (Real.sqrt 2 : ℂ) - 1 := by rw [hzn, han]; ring
        rw [hdiff, hz_succ, hinv_sub_one]; exact ⟨hnorm_sub_one.1, hnorm_sub_one.2, rfl⟩
      · by_cases hb1 : isBlock1 n
        · have hb2_succ : isBlock2 (n + 1) := by
            obtain ⟨k, hk, rfl⟩ := hb1; exact ⟨k, hk, by omega⟩
          have hnb1_succ : ¬isBlock1 (n + 1) := fun h ↦ by
            have := (isBlock2_mod hb2_succ).1; have := (isBlock1_mod h).1; omega
          have hzn : sqrtTwoNonPerIter n = -1 - (Real.sqrt 2 : ℂ) / 2 := by
            simp [sqrtTwoNonPerIter, hn0, hb1]
          have han : (sqrtTwoNonPerQuot Γ n : ℂ) = -2 := by
            simp [sqrtTwoNonPerQuot, hn0, hb0, hb2, hb1]
          have hz_succ : sqrtTwoNonPerIter (n + 1) = 2 + (Real.sqrt 2 : ℂ) := by
            simp [sqrtTwoNonPerIter, hnb1_succ, hb2_succ]
          have hdiff : sqrtTwoNonPerIter n - (sqrtTwoNonPerQuot Γ n : ℂ) =
              1 - (Real.sqrt 2 : ℂ) / 2 := by rw [hzn, han]; ring
          rw [hdiff, hz_succ, hinv_one_sub_half]
          exact ⟨hnorm_one_sub_half.1, hnorm_one_sub_half.2, rfl⟩
        · have hnb1_succ : ¬isBlock1 (n + 1) := fun ⟨k, hk, heq⟩ ↦ hb0 ⟨k, hk, by omega⟩
          have hnb2_succ : ¬isBlock2 (n + 1) := fun ⟨k, hk, heq⟩ ↦ hb1 ⟨k, hk, by omega⟩
          have hzn : sqrtTwoNonPerIter n = 1 + (Real.sqrt 2 : ℂ) := by
            simp [sqrtTwoNonPerIter, hn0, hb1, hb2]
          have han : (sqrtTwoNonPerQuot Γ n : ℂ) = 2 := by
            simp [sqrtTwoNonPerQuot, hn0, hb0, hb2, hb1]
          have hz_succ : sqrtTwoNonPerIter (n + 1) = 1 + (Real.sqrt 2 : ℂ) := by
            simp [sqrtTwoNonPerIter, hnb1_succ, hnb2_succ]
          have hdiff : sqrtTwoNonPerIter n - (sqrtTwoNonPerQuot Γ n : ℂ) =
              (Real.sqrt 2 : ℂ) - 1 := by rw [hzn, han]; ring
          rw [hdiff, hz_succ, hinv_sub_one]; exact ⟨hnorm_sub_one.1, hnorm_sub_one.2, rfl⟩

private lemma sqrtTwoNonPerQuot_eq_neg_two_iff (Γ : Subring ℂ) (m : ℕ) :
    sqrtTwoNonPerQuot Γ m = -2 ↔ isBlock1 m := by
  constructor
  · intro ham
    have hcoe : (sqrtTwoNonPerQuot Γ m : ℂ) = -2 := by
      simpa using congrArg (Subtype.val : Γ → ℂ) ham
    dsimp only [sqrtTwoNonPerQuot] at hcoe
    split_ifs at hcoe with hm0 h02 hm1 <;> first | exact hm1 | norm_num at hcoe
  · intro hm1
    have hm_ne : m ≠ 0 := by have := (isBlock1_mod hm1).2; omega
    have hnb0 : ¬isBlock0 m := fun h ↦ by
      have := (isBlock0_mod h).1; have := (isBlock1_mod hm1).1; omega
    have hnb2 : ¬isBlock2 m := fun h ↦ by
      have := (isBlock2_mod h).1; have := (isBlock1_mod hm1).1; omega
    simp [sqrtTwoNonPerQuot, hm_ne, hnb0, hnb2, hm1]

/-- Over every subring $\Gamma \le \mathbb{C}$, there exists a continued fraction expansion
$(a, z)$ of $\sqrt{2}$ whose iteration radius is strictly less than $1$ and whose partial quotient
sequence $a$ is not eventually periodic (constructed by substituting $(3, -2, 3)$ at indices
$(4^k, 4^k + 1, 4^k + 2)$ for all $k \ge 1$ into $(1, 2, 2, 2, \dots)$). -/
theorem exists_not_eventuallyPeriodic_isCFExpansion_sqrt_two (Γ : Subring ℂ) :
    ∃ (a : ℕ → Γ) (z : ℕ → ℂ),
      IsCFExpansion (Real.sqrt 2 : ℂ) a z ∧
        iterRadius a z < 1 ∧
        ¬∃ n₀ k : ℕ, 1 ≤ k ∧ ∀ n ≥ n₀, a (n + k) = a n := by
  let a : ℕ → Γ := sqrtTwoNonPerQuot Γ
  let z : ℕ → ℂ := sqrtTwoNonPerIter
  have hcf : IsCFExpansion (Real.sqrt 2 : ℂ) a z := by
    rw [isCFExpansion_iff, isIterationSeq_iff]
    refine ⟨by simp [z, sqrtTwoNonPerIter], fun n ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := sqrtTwoNonPer_step Γ n
    exact ⟨h1, h2.trans_lt (by norm_num), h3⟩
  have hrad : iterRadius a z < 1 :=
    (iterRadius_le_of_forall (r := 3 / 5) (by norm_num) fun n _ ↦
      (sqrtTwoNonPer_step Γ n).2.1).trans_lt (by norm_num)
  refine ⟨a, z, hcf, hrad, ?_⟩
  rintro ⟨n₀, k, hk, hper⟩
  let l : ℕ := n₀ + k + 1
  have hl_ge : 1 ≤ l := by omega
  have hl_pow : l < 4 ^ l := lt_four_pow l
  have hn_ge : n₀ ≤ 4 ^ l + 1 := by omega
  have han : a (4 ^ l + 1) = -2 :=
    (sqrtTwoNonPerQuot_eq_neg_two_iff Γ (4 ^ l + 1)).mpr ⟨l, hl_ge, rfl⟩
  have hank : a ((4 ^ l + 1) + k) = -2 := (hper (4 ^ l + 1) hn_ge).trans han
  obtain ⟨j, -, hj_eq⟩ := (sqrtTwoNonPerQuot_eq_neg_two_iff Γ ((4 ^ l + 1) + k)).mp hank
  have hpow_eq : 4 ^ l + k = 4 ^ j := by omega
  by_cases hjl : j ≤ l
  · have hle : 4 ^ j ≤ 4 ^ l := Nat.pow_le_pow_right (by decide) hjl
    omega
  · have hlj : l + 1 ≤ j := by omega
    have hge : 4 ^ (l + 1) ≤ 4 ^ j := Nat.pow_le_pow_right (by decide) hlj
    have hsucc : 4 ^ (l + 1) = 4 * 4 ^ l := by rw [pow_succ]; ring
    omega

end Papers.arxiv_2512_06937

end
