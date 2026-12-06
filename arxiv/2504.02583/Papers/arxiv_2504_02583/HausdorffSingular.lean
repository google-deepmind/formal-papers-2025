module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Li, Bo Wang, "Ramírez's problems and
   fibers on well approximable set of systems of affine forms", arXiv:2504.02583 (v1),
   https://arxiv.org/abs/2504.02583. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Pillars
public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.SingularDimension
public import Papers.arxiv_2504_02583.KurzweilFibers

import Mathlib.Analysis.PSeries

/-!
# Hausdorff Dimension of Matrix Fibers and Nonemptiness via Singular Matrices

This module formalizes Section 4.1 of `arXiv:2504.02583v1`: the auxiliary shell-series set
$\Gamma^{\bm{\gamma}}(m, n)$ and resonant hyperplane union $\mathcal{R}^{\bm{\gamma}}(m, n)$,
the Hausdorff dimension of $\Omega^{\bm{0}}(m, n)$ for $mn > 1$ (Theorem 1.5(i), using the
Das–Fishman–Simmons–Urbański variational-principle dimension pillar from
`PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.Pillars`), the inhomogeneous
Hausdorff dimension lower bound for $\Omega^{\bm{\gamma}}(m, n)$ when $m > n$ (Theorem 1.5(ii),
proved under standard Lean axioms from Schleischitz's singular matrix dimension lower bound),
nonemptiness of $\Omega^{\bm{\gamma}}(m, n)$ for all $mn > 1$ and $\bm{\gamma} \in [0, 1)^m$
(Corollary 1.6, under standard Lean axioms), and the uniform $2/9$ lower bound for column fibers
when $m > 1$ (Remark 1.8, under standard Lean axioms).

Every declaration except `Papers.arxiv_2504_02583.dimH_omegaMat_zero` is proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2504_02583.gammaMat`, `Papers.arxiv_2504_02583.resonantHyperplanes`:
  the convergent $S_1$-series set $\Gamma^{\bm{\gamma}}(m, n)$ and the countable union
  $\mathcal{R}^{\bm{\gamma}}(m, n)$ of resonant affine hyperplanes.
- `Papers.arxiv_2504_02583.gammaMat_diff_resonantHyperplanes_eq`: set identity
  $\Gamma^{\bm{\gamma}}(m, n) \setminus \mathcal{R}^{\bm{\gamma}}(m, n) =
  \Omega^{\bm{\gamma}}(m, n) \setminus \mathcal{R}^{\bm{\gamma}}(m, n)$.
- `Papers.arxiv_2504_02583.iUnion_psiDirichletMat_subset_gammaMat`: inclusion
  $\bigcup_{\kappa > 1} D_{m,n}^{\bm{\gamma}}(\psi_\kappa) \subseteq \Gamma^{\bm{\gamma}}(m, n)$.
- `Papers.arxiv_2504_02583.dimH_resonantHyperplanes_le`,
  `Papers.arxiv_2504_02583.dimH_sdiff_eq_of_dimH_lt`: dimension bound
  $\dim_{\mathrm{H}}(\mathcal{R}^{\bm{\gamma}}(m, n)) \le m(n - 1)$ and preservation of Hausdorff
  dimension upon removing a strictly lower-dimensional subset.
- `Papers.arxiv_2504_02583.dimH_omegaMat_zero`: Theorem 1.5(i), exact Hausdorff dimension
  $\dim_{\mathrm{H}}(\Omega^{\bm{0}}(m, n)) = mn\bigl(1 - \frac{1}{m + n}\bigr)$ for $mn > 1$
  (via the Das–Fishman–Simmons–Urbański pillar).
- `Papers.arxiv_2504_02583.dimH_omegaMat_ge`: Theorem 1.5(ii), inhomogeneous lower bound
  $\dim_{\mathrm{H}}(\Omega^{\bm{\gamma}}(m, n)) \ge m(n - 1) + m\bigl(\frac{m - n}{m + n}\bigr)^2$
  for $1 \le n < m$ and $\bm{\gamma} \in [0, 1)^m$ (under standard Lean axioms).
- `Papers.arxiv_2504_02583.nonempty_omegaMat`: Corollary 1.6, nonemptiness of
  $\Omega^{\bm{\gamma}}(m, n)$ for all $mn > 1$ and $\bm{\gamma} \in [0, 1)^m$ (under standard
  Lean axioms).
- `Papers.arxiv_2504_02583.dimH_omegaMat_col_ge_two_ninths`: Remark 1.8 (`main.tex` lines 215–218),
  $\dim_{\mathrm{H}}(\Omega^{\bm{\gamma}}(m, 1)) \ge 2 / 9$ for $m > 1$ and
  $\bm{\gamma} \in [0, 1)^m$ (under standard Lean axioms).
- `Papers.arxiv_2504_02583.exists_nondegenerate_omegaMat_two_one`,
  `Papers.arxiv_2504_02583.exists_nondegenerate_omegaMat_three_two`,
  `Papers.arxiv_2504_02583.exists_nondegenerate_omegaMat_one_two`: intended-domain non-vacuity
  witnesses under standard Lean axioms.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.02583v1`):
- Section 4.1, Equations (4.1) and (4.2) (`main.tex` lines 843–859):
  `gammaMat`, `resonantHyperplanes`, `gammaMat_diff_resonantHyperplanes_eq`,
  `iUnion_psiDirichletMat_subset_gammaMat`, `dimH_resonantHyperplanes_le`,
  `dimH_sdiff_eq_of_dimH_lt`.
- Section 1.2 & Section 4.1, Theorem 1.5 (`main.tex` lines 195–198, 842–893):
  `dimH_omegaMat_zero`, `dimH_omegaMat_ge`.
- Section 1.2 & Section 4.1, Corollary 1.6 (`main.tex` lines 200–202, 895–911):
  `nonempty_omegaMat`.
- Section 1.2, Remark 1.8 (`main.tex` lines 215–218): `dimH_omegaMat_col_ge_two_ninths`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology DiophantineApproximation Matrix.Norms.Elementwise

namespace Papers.arxiv_2504_02583

open DiophantineApproximation

/-! ### Auxiliary Sets $\Gamma^{\bm{\gamma}}(m, n)$ and $\mathcal{R}^{\bm{\gamma}}(m, n)$ -/

/-- The auxiliary set $\Gamma^{\bm{\gamma}}(m, n) = \{A \in [0, 1)^{m \times n} :
S_1(A, \bm{\gamma}) < \infty\}$ of matrices with convergent first shell-minimum series. -/
def gammaMat (m n : ℕ) (γ : Fin m → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A ∈ unitCubeMat m n | shellMinSeries A γ 1 < ⊤}

theorem gammaMat_def (m n : ℕ) (γ : Fin m → ℝ) :
    gammaMat m n γ = {A ∈ unitCubeMat m n | shellMinSeries A γ 1 < ⊤} := by rfl

@[simp, grind =] theorem mem_gammaMat {m n : ℕ} {γ : Fin m → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ gammaMat m n γ ↔ A ∈ unitCubeMat m n ∧ shellMinSeries A γ 1 < ⊤ := by rfl

/-- The resonant hyperplane set $\mathcal{R}^{\bm{\gamma}}(m, n) =
\{A \in [0, 1)^{m \times n} : \exists \bm{q} \in \mathbb{Z}^n \setminus \{\bm{0}\},\;
A\bm{q} - \bm{\gamma} \in \mathbb{Z}^m\}$, expressed via vanishing torus distance
$\langle A\bm{q} - \bm{\gamma} \rangle = 0$. -/
def resonantHyperplanes (m n : ℕ) (γ : Fin m → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A ∈ unitCubeMat m n | ∃ q : Fin n → ℤ, q ≠ 0 ∧ distIntVec (affineResidual A γ q) = 0}

theorem resonantHyperplanes_def (m n : ℕ) (γ : Fin m → ℝ) :
    resonantHyperplanes m n γ =
      {A ∈ unitCubeMat m n | ∃ q : Fin n → ℤ, q ≠ 0 ∧ distIntVec (affineResidual A γ q) = 0} :=
  by rfl

@[simp, grind =] theorem mem_resonantHyperplanes {m n : ℕ} {γ : Fin m → ℝ}
    {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ resonantHyperplanes m n γ ↔
      A ∈ unitCubeMat m n ∧ ∃ q : Fin n → ℤ, q ≠ 0 ∧ distIntVec (affineResidual A γ q) = 0 :=
  by rfl

/-- **Equation (4.1)**: under standard Lean axioms, for $n \ge 1$ and
$\bm{\gamma} \in [0, 1)^m$, removing the resonant hyperplanes $\mathcal{R}^{\bm{\gamma}}(m, n)$
identifies $\Gamma^{\bm{\gamma}}(m, n)$ with $\Omega^{\bm{\gamma}}(m, n)$ via Corollary 2.3. -/
theorem gammaMat_diff_resonantHyperplanes_eq {m n : ℕ} (hn : 1 ≤ n)
    {γ : Fin m → ℝ} (hγ : γ ∈ unitCubeVec m) :
    gammaMat m n γ \ resonantHyperplanes m n γ =
      omegaMat m n γ \ resonantHyperplanes m n γ := by
  ext A
  simp only [Set.mem_sdiff, mem_gammaMat, mem_resonantHyperplanes]
  constructor
  · rintro ⟨⟨hA_cube, hS1⟩, hnot_res⟩
    have hpos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < distIntVec (affineResidual A γ q) := fun q hq ↦
      (distIntVec_nonneg _).lt_of_ne' fun h0 ↦ hnot_res ⟨hA_cube, q, hq, h0⟩
    exact ⟨(mem_omegaMat_iff_shellMinSeries_one_lt_top hn hA_cube hγ hpos).mpr hS1, hnot_res⟩
  · rintro ⟨hA_omega, hnot_res⟩
    have hA_cube : A ∈ unitCubeMat m n := omegaMat_subset_unitCubeMat m n γ hA_omega
    have hpos : ∀ q : Fin n → ℤ, q ≠ 0 → 0 < distIntVec (affineResidual A γ q) := fun q hq ↦
      (distIntVec_nonneg _).lt_of_ne' fun h0 ↦ hnot_res ⟨hA_cube, q, hq, h0⟩
    exact ⟨⟨hA_cube, (mem_omegaMat_iff_shellMinSeries_one_lt_top hn hA_cube hγ hpos).mp hA_omega⟩,
      hnot_res⟩

/-- **Equation (4.2)**: under standard Lean axioms, for $n \ge 1$ and any shift
$\bm{\gamma} \in \mathbb{R}^m$, every $\psi_\kappa$-Dirichlet matrix with $\kappa > 1$ has
convergent first shell-minimum series $S_1(A, \bm{\gamma}) < \infty$, i.e.,
$\bigcup_{\kappa > 1} D_{m,n}^{\bm{\gamma}}(\psi_\kappa) \subseteq \Gamma^{\bm{\gamma}}(m, n)$. -/
theorem iUnion_psiDirichletMat_subset_gammaMat {m n : ℕ} (hn : 1 ≤ n) (γ : Fin m → ℝ) :
    (⋃ (κ : ℝ) (_ : 1 < κ), psiDirichletMat m n γ (dirichletPowerRate κ)) ⊆ gammaMat m n γ := by
  rintro A hA
  simp only [mem_iUnion, exists_prop] at hA
  obtain ⟨κ, hκ, hA_cube, _, hev⟩ := hA
  refine ⟨hA_cube, (shellMinSeries_lt_top_iff_summable A γ 1).mpr ?_⟩
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev
  let M : ℕ := max T₀ 1
  have hp_lt : (n : ℝ) - 1 - (n : ℝ) * κ < -1 := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hsum_p : Summable (fun k : ℕ ↦ (((k + M : ℕ) : ℝ)) ^ ((n : ℝ) - 1 - (n : ℝ) * κ)) :=
    (summable_nat_add_iff M).mpr (Real.summable_nat_rpow.mpr hp_lt)
  rw [← summable_nat_add_iff M]
  refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) hsum_p
  · split_ifs
    · exact mul_nonneg (by positivity) (pow_nonneg (shellMinDist_nonneg A γ 1 _) m)
    · exact le_rfl
  · let t : ℕ := k + M
    have ht1 : 1 ≤ t := (le_max_right T₀ 1).trans (Nat.le_add_left M k)
    have htT₀ : T₀ ≤ t := (le_max_left T₀ 1).trans (Nat.le_add_left M k)
    have htn_ge : T₀ ≤ t ^ n := htT₀.trans (Nat.le_self_pow (by omega : n ≠ 0) t)
    obtain ⟨q, hq1_pow, hq_pow_le, hdist_lt⟩ := hT₀ (t ^ n) htn_ge
    have hq1 : 1 ≤ intVecSupNorm q := by
      by_contra hlt
      have h0 : intVecSupNorm q = 0 := by omega
      rw [h0, zero_pow (by omega : n ≠ 0)] at hq1_pow
      omega
    have hqt : intVecSupNorm q ≤ t := (Nat.pow_le_pow_iff_left (by omega : n ≠ 0)).mp hq_pow_le
    have hmin_pow : (shellMinDist A γ 1 t) ^ m ≤ ((t ^ n : ℕ) : ℝ) ^ (-κ) :=
      (pow_le_pow_left₀ (shellMinDist_nonneg A γ 1 t) (shellMinDist_le A γ hq1 hqt) m).trans
        hdist_lt.le
    have htR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    have hpow_eq : ((t ^ n : ℕ) : ℝ) ^ (-κ) = (t : ℝ) ^ (-(n : ℝ) * κ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast (t : ℝ) n, ← Real.rpow_mul htR.le]
      ring_nf
    have hmul_eq :
        (t : ℝ) ^ (n - 1) * (t : ℝ) ^ (-(n : ℝ) * κ) =
          (t : ℝ) ^ ((n : ℝ) - 1 - (n : ℝ) * κ) := by
      rw [← Real.rpow_natCast (t : ℝ) (n - 1), Nat.cast_sub hn, Nat.cast_one,
        ← Real.rpow_add htR]
      ring_nf
    change (if 1 ≤ t then (t : ℝ) ^ (n - 1) * (shellMinDist A γ 1 t) ^ m else 0) ≤
      (t : ℝ) ^ ((n : ℝ) - 1 - (n : ℝ) * κ)
    rw [ite_eq_left ht1, ← hmul_eq, ← hpow_eq]
    exact mul_le_mul_of_nonneg_left hmin_pow (by positivity)

/-! ### Hausdorff Dimension of Resonant Hyperplanes and Set-Difference Invariance -/

/-- A single resonant affine hyperplane $\{A : \forall i,\; \sum_j A_{ij} q_j - \gamma_i = p_i\}$
for nonzero $\bm{q} \in \mathbb{Z}^n \setminus \{\bm{0}\}$ and $\bm{p} \in \mathbb{Z}^m$ has
Hausdorff dimension at most $m(n - 1)$. -/
private lemma dimH_single_resonantHyperplane_le {m n : ℕ} (γ : Fin m → ℝ)
    (q : Fin n → ℤ) (hq : q ≠ 0) (p : Fin m → ℤ) :
    dimH {A : Matrix (Fin m) (Fin n) ℝ |
        ∀ i : Fin m, (∑ j : Fin n, A i j * (q j : ℝ)) - γ i = (p i : ℝ)} ≤
      ((m * (n - 1) : ℕ) : ℝ≥0∞) := by
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hq
  have hj₀_ne : (q j₀ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hj₀
  let ι := Fin m × {j : Fin n // j ≠ j₀}
  let φ : (ι → ℝ) → Matrix (Fin m) (Fin n) ℝ := fun x ↦
    Matrix.of fun i j ↦
      if hj : j = j₀ then
        (γ i + (p i : ℝ) - ∑ k : {k : Fin n // k ≠ j₀}, x (i, k) * (q k.1 : ℝ)) / (q j₀ : ℝ)
      else
        x (i, ⟨j, hj⟩)
  have hsub_range :
      {A : Matrix (Fin m) (Fin n) ℝ |
          ∀ i : Fin m, (∑ j : Fin n, A i j * (q j : ℝ)) - γ i = (p i : ℝ)} ⊆
        Set.range φ := by
    intro A hA
    refine ⟨fun r ↦ A r.1 r.2.1, ?_⟩
    ext i j
    simp only [φ, Matrix.of_apply]
    split_ifs with hj
    · rw [hj]
      have hrow := hA i
      rw [Fintype.sum_eq_add_sum_subtype_ne (fun k : Fin n ↦ A i k * (q k : ℝ)) j₀] at hrow
      exact (div_eq_iff hj₀_ne).mpr (by linarith)
    · rfl
  let K : ℝ≥0 := ⟨1 + ∑ k : Fin n, |(q k : ℝ)|, by positivity⟩
  have hK_coe : (K : ℝ) = 1 + ∑ k : Fin n, |(q k : ℝ)| := rfl
  have hφ_lip : LipschitzWith K φ := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (Matrix.norm_le_iff (mul_nonneg K.coe_nonneg (norm_nonneg _))).mpr fun i j ↦ ?_
    simp only [Matrix.sub_apply, φ, Matrix.of_apply, Real.norm_eq_abs]
    split_ifs with hj
    · have hsub_div :
          (γ i + (p i : ℝ) - ∑ k : {k : Fin n // k ≠ j₀}, x (i, k) * (q k.1 : ℝ)) / (q j₀ : ℝ) -
            (γ i + (p i : ℝ) - ∑ k : {k : Fin n // k ≠ j₀}, y (i, k) * (q k.1 : ℝ)) /
              (q j₀ : ℝ) =
            -(∑ k : {k : Fin n // k ≠ j₀}, (x (i, k) - y (i, k)) * (q k.1 : ℝ)) / (q j₀ : ℝ) := by
        rw [← sub_div]; congr 1
        simp only [sub_mul, Finset.sum_sub_distrib]; ring
      rw [hsub_div, abs_div, abs_neg]
      have hq0_ge1 : (1 : ℝ) ≤ |(q j₀ : ℝ)| := by
        have h1 : (1 : ℤ) ≤ |q j₀| := Int.one_le_abs hj₀
        exact_mod_cast h1
      have hsum_le :
          |∑ k : {k : Fin n // k ≠ j₀}, (x (i, k) - y (i, k)) * (q k.1 : ℝ)| ≤
            (∑ k : Fin n, |(q k : ℝ)|) * ‖x - y‖ := by
        calc |∑ k : {k : Fin n // k ≠ j₀}, (x (i, k) - y (i, k)) * (q k.1 : ℝ)|
            ≤ ∑ k : {k : Fin n // k ≠ j₀}, |(x (i, k) - y (i, k)) * (q k.1 : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ k : {k : Fin n // k ≠ j₀}, |(x - y) (i, k)| * |(q k.1 : ℝ)| := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [abs_mul, Pi.sub_apply]
          _ ≤ ∑ k : {k : Fin n // k ≠ j₀}, ‖x - y‖ * |(q k.1 : ℝ)| := by
              refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) (i, k)
          _ = (∑ k : {k : Fin n // k ≠ j₀}, |(q k.1 : ℝ)|) * ‖x - y‖ := by
              rw [← Finset.mul_sum, mul_comm]
          _ ≤ (∑ k : Fin n, |(q k : ℝ)|) * ‖x - y‖ := by
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              rw [Fintype.sum_eq_add_sum_subtype_ne (fun k : Fin n ↦ |(q k : ℝ)|) j₀]
              linarith [abs_nonneg (q j₀ : ℝ)]
      have hsum_le_K : ∑ k : Fin n, |(q k : ℝ)| ≤ (K : ℝ) := by rw [hK_coe]; linarith
      calc |∑ k : {k : Fin n // k ≠ j₀}, (x (i, k) - y (i, k)) * (q k.1 : ℝ)| / |(q j₀ : ℝ)|
          ≤ |∑ k : {k : Fin n // k ≠ j₀}, (x (i, k) - y (i, k)) * (q k.1 : ℝ)| :=
            div_le_self (abs_nonneg _) hq0_ge1
        _ ≤ (∑ k : Fin n, |(q k : ℝ)|) * ‖x - y‖ := hsum_le
        _ ≤ (K : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right hsum_le_K (norm_nonneg _)
    · have h1_le_K : (1 : ℝ) ≤ (K : ℝ) := by
        rw [hK_coe]
        linarith [Finset.sum_nonneg (s := Finset.univ) fun k _ ↦ abs_nonneg (q k : ℝ)]
      calc |x (i, ⟨j, hj⟩) - y (i, ⟨j, hj⟩)|
          = ‖(x - y) (i, ⟨j, hj⟩)‖ := by rw [Pi.sub_apply, Real.norm_eq_abs]
        _ ≤ ‖x - y‖ := norm_le_pi_norm (x - y) (i, ⟨j, hj⟩)
        _ = 1 * ‖x - y‖ := (one_mul _).symm
        _ ≤ (K : ℝ) * ‖x - y‖ := mul_le_mul_of_nonneg_right h1_le_K (norm_nonneg _)
  have hcard : Fintype.card ι = m * (n - 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin]
  calc dimH {A : Matrix (Fin m) (Fin n) ℝ |
          ∀ i : Fin m, (∑ j : Fin n, A i j * (q j : ℝ)) - γ i = (p i : ℝ)}
      ≤ dimH (Set.range φ) := dimH_mono hsub_range
    _ ≤ dimH (Set.univ : Set (ι → ℝ)) := hφ_lip.dimH_range_le
    _ = (Fintype.card ι : ℝ≥0∞) := Real.dimH_univ_pi ι
    _ = ((m * (n - 1) : ℕ) : ℝ≥0∞) := by rw [hcard]

/-- Under standard Lean axioms, the countable union of resonant hyperplanes
$\mathcal{R}^{\bm{\gamma}}(m, n)$ has Hausdorff dimension at most $m(n - 1)$. -/
theorem dimH_resonantHyperplanes_le (m n : ℕ) (γ : Fin m → ℝ) :
    dimH (resonantHyperplanes m n γ) ≤ ((m * (n - 1) : ℕ) : ℝ≥0∞) := by
  have hsub :
      resonantHyperplanes m n γ ⊆
        ⋃ (q : {q : Fin n → ℤ // q ≠ 0}) (p : Fin m → ℤ),
          {A : Matrix (Fin m) (Fin n) ℝ |
            ∀ i : Fin m, (∑ j : Fin n, A i j * (q.1 j : ℝ)) - γ i = (p i : ℝ)} := by
    rintro A ⟨_, q, hq, hdist0⟩
    obtain ⟨p, hp⟩ := distIntVec_eq_zero_iff.mp hdist0
    refine mem_iUnion.mpr ⟨⟨q, hq⟩, mem_iUnion.mpr ⟨p, fun i ↦ ?_⟩⟩
    simpa [affineResidual_apply] using hp i
  calc dimH (resonantHyperplanes m n γ)
      ≤ dimH (⋃ (q : {q : Fin n → ℤ // q ≠ 0}) (p : Fin m → ℤ),
          {A : Matrix (Fin m) (Fin n) ℝ |
            ∀ i : Fin m, (∑ j : Fin n, A i j * (q.1 j : ℝ)) - γ i = (p i : ℝ)}) :=
        dimH_mono hsub
    _ = ⨆ (q : {q : Fin n → ℤ // q ≠ 0}) (p : Fin m → ℤ),
          dimH {A : Matrix (Fin m) (Fin n) ℝ |
            ∀ i : Fin m, (∑ j : Fin n, A i j * (q.1 j : ℝ)) - γ i = (p i : ℝ)} := by
        simp only [dimH_iUnion]
    _ ≤ ((m * (n - 1) : ℕ) : ℝ≥0∞) :=
        iSup₂_le fun q p ↦ dimH_single_resonantHyperplane_le γ q.1 q.2 p

/-- Under standard Lean axioms, removing a subset $B$ with
$\dim_{\mathrm{H}}(B) < \dim_{\mathrm{H}}(A)$ does not change the Hausdorff dimension of $A$:
$\dim_{\mathrm{H}}(A \setminus B) = \dim_{\mathrm{H}}(A)$. -/
theorem dimH_sdiff_eq_of_dimH_lt {X : Type*} [EMetricSpace X] {A B : Set X}
    (h : dimH B < dimH A) : dimH (A \ B) = dimH A := by
  apply le_antisymm (dimH_mono sdiff_subset)
  have hunion : dimH A ≤ max (dimH (A \ B)) (dimH B) := by
    rw [← dimH_union]
    exact dimH_mono (subset_sdiff_union A B)
  exact (le_max_iff.mp hunion).resolve_right (not_le_of_gt h)

/-! ### Theorem 1.5: Hausdorff Dimension of $\Omega^{\bm{0}}$ and $\Omega^{\bm{\gamma}}$ -/

/-- **Theorem 1.5(i)**: for all positive integers $m, n$ with $mn > 1$,
\[
  \dim_{\mathrm{H}}(\Omega^{\bm{0}}(m, n)) = mn\left(1 - \frac{1}{m + n}\right).
\]
Proved from `omegaMat_subset_inhomSingularMat_one`, `gammaMat_diff_resonantHyperplanes_eq`,
`iUnion_psiDirichletMat_subset_gammaMat`, `dimH_resonantHyperplanes_le`, and the
Das–Fishman–Simmons–Urbański variational-principle dimension pillar
(`PaperLib.DiophantineApproximation.dfsu_dimH_inhomSingularMat_one` and
`PaperLib.DiophantineApproximation.dfsu_dimH_verySingularMat`). -/
theorem dimH_omegaMat_zero {m n : ℕ} (hmn : 1 < m * n) :
    dimH (omegaMat m n 0) =
      ENNReal.ofReal ((m * n : ℝ) * (1 - 1 / ((m + n : ℕ) : ℝ))) := by
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_right (Nat.zero_lt_one.trans hmn)
  have hn : 1 ≤ n := Nat.pos_of_mul_pos_left (Nat.zero_lt_one.trans hmn)
  let d : ℝ := (m * n : ℝ) * (1 - 1 / ((m + n : ℕ) : ℝ))
  have hupper : dimH (omegaMat m n 0) ≤ ENNReal.ofReal d :=
    (dimH_mono (omegaMat_subset_inhomSingularMat_one hn 0)).trans_eq
      (PaperLib.DiophantineApproximation.dfsu_dimH_inhomSingularMat_one hmn)
  have hvery_sub : verySingularMat m n ⊆ gammaMat m n 0 := by
    rw [verySingularMat_def]
    exact iUnion_psiDirichletMat_subset_gammaMat hn 0
  have hd_le_gamma : ENNReal.ofReal d ≤ dimH (gammaMat m n 0) :=
    (PaperLib.DiophantineApproximation.dfsu_dimH_verySingularMat hmn).symm.trans_le
      (dimH_mono hvery_sub)
  have hres_lt_d : ((m * (n - 1) : ℕ) : ℝ) < d := by
    have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsum_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := add_pos hmR hnR
    have hdiff : d - ((m * (n - 1) : ℕ) : ℝ) = (m : ℝ) ^ 2 / ((m : ℝ) + (n : ℝ)) := by
      dsimp [d]
      rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one, Nat.cast_add]
      field_simp [hsum_pos.ne']
      ring
    have hsq_pos : (0 : ℝ) < (m : ℝ) ^ 2 / ((m : ℝ) + (n : ℝ)) := by positivity
    linarith
  have hd_pos : 0 < d := lt_of_le_of_lt (Nat.cast_nonneg _) hres_lt_d
  have hres_lt_gamma : dimH (resonantHyperplanes m n 0) < dimH (gammaMat m n 0) := by
    calc dimH (resonantHyperplanes m n 0)
        ≤ ((m * (n - 1) : ℕ) : ℝ≥0∞) := dimH_resonantHyperplanes_le m n 0
      _ = ENNReal.ofReal ((m * (n - 1) : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ < ENNReal.ofReal d := (ENNReal.ofReal_lt_ofReal_iff hd_pos).mpr hres_lt_d
      _ ≤ dimH (gammaMat m n 0) := hd_le_gamma
  have hlower : ENNReal.ofReal d ≤ dimH (omegaMat m n 0) := by
    calc ENNReal.ofReal d
        ≤ dimH (gammaMat m n 0) := hd_le_gamma
      _ = dimH (gammaMat m n 0 \ resonantHyperplanes m n 0) :=
          (dimH_sdiff_eq_of_dimH_lt hres_lt_gamma).symm
      _ = dimH (omegaMat m n 0 \ resonantHyperplanes m n 0) := by
          rw [gammaMat_diff_resonantHyperplanes_eq hn (zero_mem_unitCubeVec m)]
      _ ≤ dimH (omegaMat m n 0) := dimH_mono sdiff_subset
  exact le_antisymm hupper hlower

/-- **Theorem 1.5(ii)**: under standard Lean axioms, for all integers $m > n \ge 1$
and every shift $\bm{\gamma} \in [0, 1)^m$,
\[
  m(n - 1) + m\left(\frac{m - n}{m + n}\right)^2 \le
    \dim_{\mathrm{H}}(\Omega^{\bm{\gamma}}(m, n)).
\] -/
theorem dimH_omegaMat_ge {m n : ℕ} (hn : 1 ≤ n) (hmn : n < m)
    {γ : Fin m → ℝ} (hγ : γ ∈ unitCubeVec m) :
    ENNReal.ofReal ((m * (n - 1) : ℝ) +
        (m : ℝ) * (((m : ℝ) - n) / ((m : ℝ) + n)) ^ 2) ≤
      dimH (omegaMat m n γ) := by
  have hm : 1 ≤ m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hmnR : (n : ℝ) < (m : ℝ) := by exact_mod_cast hmn
  let f : ℝ → ℝ := fun κ ↦
    (m * (n - 1) : ℝ) + (m : ℝ) * (((m : ℝ) - n * κ) / ((m : ℝ) + n * κ)) ^ 2
  let D : ℝ := (m * (n - 1) : ℝ) + (m : ℝ) * (((m : ℝ) - n) / ((m : ℝ) + n)) ^ 2
  have hbound_κ :
      ∀ κ : ℝ, 1 < κ → κ < (m : ℝ) / n → ENNReal.ofReal (f κ) ≤ dimH (gammaMat m n γ) :=
    fun κ hκ1 hκmn ↦ by
      have hsing_sub : inhomSingularMat m n γ κ ⊆ gammaMat m n γ := by
        intro A hA
        have hdir : A ∈ psiDirichletMat m n γ (dirichletPowerRate κ) := by
          simpa [one_mul] using mem_inhomSingularMat.mp hA 1 zero_lt_one
        exact iUnion_psiDirichletMat_subset_gammaMat hn γ
          (mem_iUnion.mpr ⟨κ, mem_iUnion.mpr ⟨hκ1, hdir⟩⟩)
      exact (le_dimH_inhomSingularMat hm hn hγ (by linarith) hκmn).trans (dimH_mono hsing_sub)
  let δ : ℝ := (m : ℝ) / n - 1
  have hδ : 0 < δ := sub_pos.mpr ((one_lt_div hnR).mpr hmnR)
  let κSeq : ℕ → ℝ := fun k ↦ 1 + δ / ((k : ℝ) + 2)
  have hκSeq_gt : ∀ k : ℕ, 1 < κSeq k := fun k ↦ by
    dsimp [κSeq]; linarith [div_pos hδ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
  have hκSeq_lt : ∀ k : ℕ, κSeq k < (m : ℝ) / n := fun k ↦ by
    dsimp [κSeq]
    have hdiv_lt : δ / ((k : ℝ) + 2) < δ :=
      div_lt_self hδ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    dsimp [δ] at hdiv_lt ⊢
    linarith
  have hκSeq_tend : Tendsto κSeq atTop (𝓝 1) := by
    have h0 : Tendsto (fun k : ℕ ↦ δ / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [κSeq, add_zero] using tendsto_const_nhds.add h0
  have hf_cont : ContinuousAt f 1 := by
    have hden_ne : (m : ℝ) + (n : ℝ) * 1 ≠ 0 := by linarith
    dsimp [f]
    fun_prop (disch := assumption)
  have hofReal_tend :
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal (f (κSeq k))) atTop (𝓝 (ENNReal.ofReal D)) := by
    have hf1 : f 1 = D := by dsimp [f, D]; simp
    rw [← hf1]
    exact (ENNReal.continuous_ofReal.continuousAt.comp hf_cont).tendsto.comp hκSeq_tend
  have hD_le_gamma : ENNReal.ofReal D ≤ dimH (gammaMat m n γ) :=
    le_of_tendsto hofReal_tend
      (Filter.Eventually.of_forall fun k ↦ hbound_κ (κSeq k) (hκSeq_gt k) (hκSeq_lt k))
  have hres_lt_D : ((m * (n - 1) : ℕ) : ℝ) < D := by
    have hcast : ((m * (n - 1) : ℕ) : ℝ) = (m * (n - 1) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    have hsq_pos : 0 < (m : ℝ) * (((m : ℝ) - n) / ((m : ℝ) + n)) ^ 2 := by
      have : 0 < (m : ℝ) - n := sub_pos.mpr hmnR
      have : 0 < (m : ℝ) + n := add_pos hmR hnR
      positivity
    dsimp [D]
    linarith
  have hD_pos : 0 < D := lt_of_le_of_lt (Nat.cast_nonneg _) hres_lt_D
  have hres_lt_gamma : dimH (resonantHyperplanes m n γ) < dimH (gammaMat m n γ) := by
    calc dimH (resonantHyperplanes m n γ)
        ≤ ((m * (n - 1) : ℕ) : ℝ≥0∞) := dimH_resonantHyperplanes_le m n γ
      _ = ENNReal.ofReal ((m * (n - 1) : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
      _ < ENNReal.ofReal D := (ENNReal.ofReal_lt_ofReal_iff hD_pos).mpr hres_lt_D
      _ ≤ dimH (gammaMat m n γ) := hD_le_gamma
  calc ENNReal.ofReal D
      ≤ dimH (gammaMat m n γ) := hD_le_gamma
    _ = dimH (gammaMat m n γ \ resonantHyperplanes m n γ) :=
        (dimH_sdiff_eq_of_dimH_lt hres_lt_gamma).symm
    _ = dimH (omegaMat m n γ \ resonantHyperplanes m n γ) := by
        rw [gammaMat_diff_resonantHyperplanes_eq hn hγ]
    _ ≤ dimH (omegaMat m n γ) := dimH_mono sdiff_subset

/-! ### Corollary 1.6 and Column-Fiber Dimension Remark (Remark 1.8) -/

/-- **Corollary 1.6**: under standard Lean axioms, for all positive integers $m, n$
with $mn > 1$ and every shift vector $\bm{\gamma} \in [0, 1)^m$, the matrix fiber
$\Omega^{\bm{\gamma}}(m, n)$ is nonempty. -/
theorem nonempty_omegaMat {m n : ℕ} (hmn : 1 < m * n)
    {γ : Fin m → ℝ} (hγ : γ ∈ unitCubeVec m) :
    (omegaMat m n γ).Nonempty := by
  have hm : 1 ≤ m := Nat.pos_of_mul_pos_right (Nat.zero_lt_one.trans hmn)
  have hn : 1 ≤ n := Nat.pos_of_mul_pos_left (Nat.zero_lt_one.trans hmn)
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hm2 : 1 < m := by omega
    have hdim_pos : 0 < dimH (omegaMat m 1 γ) := by
      have hterm_pos : 0 < (m : ℝ) * (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ 2 := by
        have hmR : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm2
        have : 0 < (m : ℝ) - 1 := sub_pos.mpr hmR
        have : 0 < (m : ℝ) + 1 := by linarith
        positivity
      have hge := dimH_omegaMat_ge le_rfl hm2 hγ
      simp only [Nat.cast_one] at hge
      have hofReal_pos :
          0 < ENNReal.ofReal
            ((m * (1 - 1) : ℝ) + (m : ℝ) * (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ 2) := by
        rw [ENNReal.ofReal_pos]
        linarith
      exact hofReal_pos.trans_le hge
    refine Set.nonempty_iff_ne_empty.mpr fun hempty ↦ ?_
    rw [hempty, dimH_empty] at hdim_pos
    exact lt_irrefl 0 hdim_pos
  · let A : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ if j.val = 0 then γ i else 0
    have hA_cube : A ∈ unitCubeMat m n := fun i j ↦ by
      simp only [A, Matrix.of_apply]
      split_ifs
      · exact mem_unitCubeVec.mp hγ i
      · exact ⟨le_rfl, zero_lt_one⟩
    refine ⟨A, ?_⟩
    rw [mem_omegaMat, mem_omegaPairs]
    intro ψ hψ
    refine ⟨hA_cube, hγ, ?_⟩
    let v : ℕ → Fin n → ℤ := fun k j ↦
      if j.val = 0 then 1 else if j.val = 1 then (k : ℤ) else 0
    have hv_inj : Function.Injective v := fun k₁ k₂ hEq ↦ by
      have h1 := congr_fun hEq ⟨1, hn2⟩
      simp only [v, Nat.one_ne_zero, ↓reduceIte] at h1
      exact Int.ofNat.inj h1
    have hv_norm : ∀ k : ℕ, 1 ≤ intVecSupNorm (v k) := fun k ↦ by
      have h0 := natAbs_le_intVecSupNorm (v k) ⟨0, hn⟩
      simpa [v] using h0
    have hv_res : ∀ k : ℕ, affineResidual A γ (v k) = 0 := fun k ↦ by
      ext i
      rw [affineResidual_apply, Pi.zero_apply]
      have hsum : ∑ j : Fin n, A i j * (v k j : ℝ) = γ i := by
        rw [Finset.sum_eq_single ⟨0, hn⟩]
        · simp [A, v]
        · intro j _ hj
          have hj0 : j.val ≠ 0 := fun h0 ↦ hj (Fin.ext h0)
          simp [A, hj0]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum, sub_self]
    refine (Set.infinite_range_of_injective hv_inj).mono ?_
    rintro _ ⟨k, rfl⟩
    change distIntVec (affineResidual A γ (v k)) < ψ (intVecSupNorm (v k))
    rw [hv_res k, distIntVec_zero]
    exact isDivergentApproxRate_pos hm hψ (hv_norm k)

/-- **Remark 1.8 (`main.tex` lines 215–218)**: under standard Lean axioms, for every $m > 1$ and
every shift vector $\bm{\gamma} \in [0, 1)^m$,
\[
  \dim_{\mathrm{H}}(\Omega^{\bm{\gamma}}(m, 1)) \ge m\left(\frac{m - 1}{m + 1}\right)^2 \ge
    \frac{2}{9}.
\] -/
theorem dimH_omegaMat_col_ge_two_ninths {m : ℕ} (hm : 1 < m)
    {γ : Fin m → ℝ} (hγ : γ ∈ unitCubeVec m) :
    ENNReal.ofReal (2 / 9 : ℝ) ≤ dimH (omegaMat m 1 γ) := by
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have hden_pos : (0 : ℝ) < ((m : ℝ) + 1) ^ 2 := by positivity
  have hpoly : (2 : ℝ) * ((m : ℝ) + 1) ^ 2 ≤ 9 * (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by
    have hfact :
        9 * (m : ℝ) * ((m : ℝ) - 1) ^ 2 - 2 * ((m : ℝ) + 1) ^ 2 =
          ((m : ℝ) - 2) * (9 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1) := by ring
    have hquad : 0 ≤ 9 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1 := by nlinarith
    have hnonneg : 0 ≤ ((m : ℝ) - 2) * (9 * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 1) :=
      mul_nonneg (sub_nonneg.mpr hm2) hquad
    linarith
  have hfrac : (2 / 9 : ℝ) ≤ (m : ℝ) * (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 9) hden_pos]
    linarith
  have hge := dimH_omegaMat_ge le_rfl hm hγ
  simp only [Nat.cast_one] at hge
  have hsimpl :
      (m * (1 - 1) : ℝ) + (m : ℝ) * (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ 2 =
        (m : ℝ) * (((m : ℝ) - 1) / ((m : ℝ) + 1)) ^ 2 := by ring
  rw [hsimpl] at hge
  exact (ENNReal.ofReal_le_ofReal hfrac).trans hge

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain non-vacuity witness for Theorem 1.5(ii), Corollary 1.6, and
Remark 1.8 at $(m, n) = (2, 1)$ with $\bm{\gamma} = (1/3, 1/5) \in [0, 1)^2$, proved
under standard Lean axioms. -/
theorem exists_nondegenerate_omegaMat_two_one :
    ∃ γ : Fin 2 → ℝ, γ ∈ unitCubeVec 2 ∧
      ENNReal.ofReal (2 / 9 : ℝ) ≤ dimH (omegaMat 2 1 γ) ∧
      (omegaMat 2 1 γ).Nonempty := by
  let γ : Fin 2 → ℝ := ![1 / 3, 1 / 5]
  have hγ : γ ∈ unitCubeVec 2 := by
    rw [mem_unitCubeVec]; intro i; fin_cases i <;> simp [γ] <;> norm_num
  exact ⟨γ, hγ, dimH_omegaMat_col_ge_two_ninths (by omega) hγ,
    nonempty_omegaMat (by omega) hγ⟩

/-- Concrete intended-domain non-vacuity witness for Theorem 1.5(ii) and Corollary 1.6 in the
higher-rank multi-column regime $(m, n) = (3, 2)$ with $\bm{\gamma} = (1/4, 1/5, 1/7) \in [0, 1)^3$,
proved under standard Lean axioms. -/
theorem exists_nondegenerate_omegaMat_three_two :
    ∃ γ : Fin 3 → ℝ, γ ∈ unitCubeVec 3 ∧
      ENNReal.ofReal (78 / 25 : ℝ) ≤ dimH (omegaMat 3 2 γ) ∧
      (omegaMat 3 2 γ).Nonempty := by
  let γ : Fin 3 → ℝ := ![1 / 4, 1 / 5, 1 / 7]
  have hγ : γ ∈ unitCubeVec 3 := by
    rw [mem_unitCubeVec]; intro i; fin_cases i <;> simp [γ] <;> norm_num
  have hdim := dimH_omegaMat_ge (m := 3) (n := 2) (by omega) (by omega) hγ
  have hval :
      ((3 : ℕ) * ((2 : ℕ) - 1) : ℝ) +
        ((3 : ℕ) : ℝ) * ((((3 : ℕ) : ℝ) - (2 : ℕ)) / (((3 : ℕ) : ℝ) + (2 : ℕ))) ^ 2 =
        (78 / 25 : ℝ) := by norm_num
  rw [hval] at hdim
  exact ⟨γ, hγ, hdim, nonempty_omegaMat (by omega) hγ⟩

/-- Concrete intended-domain non-vacuity witness for Corollary 1.6 in the $n \ge 2$, $m \le n$
regime $(m, n) = (1, 2)$ with $\bm{\gamma} = (1/3) \in [0, 1)$, under standard Lean axioms. -/
theorem exists_nondegenerate_omegaMat_one_two :
    ∃ γ : Fin 1 → ℝ, γ ∈ unitCubeVec 1 ∧ (omegaMat 1 2 γ).Nonempty := by
  let γ : Fin 1 → ℝ := ![1 / 3]
  have hγ : γ ∈ unitCubeVec 1 := by
    rw [mem_unitCubeVec]; intro i; fin_cases i; simp [γ]; norm_num
  exact ⟨γ, hγ, nonempty_omegaMat (by omega) hγ⟩

end Papers.arxiv_2504_02583
