module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas A. Buchheit, Jonathan K. Busse,
   Torsten Keßler, Filipp N. Rybakov, "Zeta expansion for long-range interactions under
   periodic boundary conditions with applications to micromagnetics", arXiv:2509.26274,
   https://arxiv.org/abs/2509.26274, DOI: https://doi.org/10.1016/j.jcp.2026.114885. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.PartialDeriv
public import PaperLib.NumberTheory.EpsteinZeta.BravaisPoisson
public import PaperLib.NumberTheory.EpsteinZeta.OriginLimits

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Set Zeta Functions, Crandall Representation, and Complex-Cone Holomorphy

Formalization under standard Lean axioms of Definitions 2.1–2.2, the base Crandall representation
of Theorem 2.6 (`thm:crandall`), and the complex-cone holomorphic extension of Corollary 2.7
(`cor:holomorphy`) from Andreas A. Buchheit, Jonathan K. Busse, Torsten Keßler, and
Filipp N. Rybakov, *Zeta expansion for long-range interactions under periodic boundary conditions
with applications to micromagnetics* (`arXiv:2509.26274v3`).

## Main declarations

- **Fourier transform and set / Epstein zeta functions (Definitions 2.1–2.2)**:
  - `Papers.«arxiv-2509.26274».fourierTransform`,
    `Papers.«arxiv-2509.26274».fourierTransform_shifted_gaussian`.
  - `Papers.«arxiv-2509.26274».setZeta`, `Papers.«arxiv-2509.26274».epsteinZetaShiftWave`,
    `Papers.«arxiv-2509.26274».epsteinZetaShiftWave_zero_wave_eq_setZeta`.
  - `Papers.«arxiv-2509.26274».bravaisVec`, `Papers.«arxiv-2509.26274».bravaisDualVec`,
    `Papers.«arxiv-2509.26274».bravaisVolume`, `Papers.«arxiv-2509.26274».bravaisLattice`,
    `Papers.«arxiv-2509.26274».summable_setZeta_bravais_far`.
- **Crandall representation and holomorphic cone extension (Theorem 2.6 & Corollary 2.7)**:
  - `Papers.«arxiv-2509.26274».farConeDomain`,
    `Papers.«arxiv-2509.26274».mem_farConeDomain_iff_norm`,
    `Papers.«arxiv-2509.26274».isOpen_farConeDomain`.
  - `Papers.«arxiv-2509.26274».crandallZeta`,
    `Papers.«arxiv-2509.26274».differentiableOn_crandallZeta`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2509.26274v3`):
- Definition 2.1 (lines 211–218), Definition 2.2 (lines 221–240).
- Theorem 2.6 (`thm:crandall`, lines 405–422, holomorphic Crandall series `crandallZeta`;
  Dirichlet-series agreement, multi-index derivatives, and Erratum 3 counterexamples are in
  `Papers.«arxiv-2509.26274».CrandallTheorem`).
- Corollary 2.7 (`cor:holomorphy`, lines 481–500).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Metric Set Topology
open scoped ContDiff Matrix Pointwise Real

namespace Papers.arxiv_2509_26274

/-! ### 1. Fourier Transform Convention (Definition 2.1) -/

/-- **Fourier Transformation** (Definition 2.1, `main.tex` lines 211–218):
$\hat f(\bm\xi) = \int_{\mathbb{R}^d} f(\bm x)\,e^{-2\pi i \bm x \cdot \bm\xi}\,\mathrm{d}\bm x$. -/
def fourierTransform {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin d),
    f x * Complex.exp (-2 * Real.pi * Complex.I * inner ℝ x ξ)

/-- Defining formula for `Papers.«arxiv-2509.26274».fourierTransform`. -/
theorem fourierTransform_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    fourierTransform f ξ =
      ∫ x : EuclideanSpace ℝ (Fin d),
        f x * Complex.exp (-2 * Real.pi * Complex.I * inner ℝ x ξ) := (rfl)

/-- Shifted isotropic Gaussian Fourier transform (`main.tex` Eq. 462–465):
$\mathcal{F}(e^{-\pi (\cdot - \bm r)^2 t^2 / \lambda^2})(\bm k) =
(\lambda / t)^n e^{-2\pi i \bm k \cdot \bm r} e^{-\pi \bm k^2 \lambda^2 / t^2}$. -/
theorem fourierTransform_shifted_gaussian {n : ℕ} (r k : EuclideanSpace ℝ (Fin n))
    {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    fourierTransform
        (fun x ↦ Complex.exp (-Real.pi * ‖x - r‖ ^ 2 * t ^ 2 / lam ^ 2)) k =
      ((lam / t : ℝ) : ℂ) ^ n *
        Complex.exp (-2 * Real.pi * Complex.I * inner ℝ k r) *
        Complex.exp (-Real.pi * ‖k‖ ^ 2 * lam ^ 2 / t ^ 2) := by
  rw [fourierTransform_def]
  have hcongr :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-Real.pi * ‖x - r‖ ^ 2 * t ^ 2 / lam ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * inner ℝ x k)) =
        fun x ↦
          Complex.exp (-Real.pi * ‖x - r‖ ^ 2 * t ^ 2 / lam ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * inner ℝ k x) := by
    ext x; rw [real_inner_comm]
  rw [hcongr]
  exact MeasureTheory.integral_cexp_neg_pi_norm_sub_sq_mul_cexp_neg_two_pi_I_inner r k hlam ht

/-! ### 2. Set Zeta Function, Epstein Zeta Function, and Bravais Sublattices (Definition 2.2) -/

/-- **Set Zeta Function** (Definition 2.2, `main.tex` lines 221–229): for $L \subseteq
\mathbb{R}^d$, $\bm r \in \mathbb{R}^d$, and $\nu \in \mathbb{C}$,
$Z_{L, \nu}(\bm r) = \sideset{}{'}\sum_{\bm z \in L} |\bm z - \bm r|^{-\nu}$, omitting any summand
with $\bm z = \bm r$. -/
def setZeta {d : ℕ} (L : Set (Fin d → ℝ)) (ν : ℂ) (r : Fin d → ℝ) : ℂ :=
  ∑' z : L,
    if (z : Fin d → ℝ) = r then 0
    else ((‖WithLp.toLp 2 ((z : Fin d → ℝ) - r)‖ : ℝ) : ℂ) ^ (-ν)

/-- Defining formula for `Papers.«arxiv-2509.26274».setZeta`. -/
theorem setZeta_def {d : ℕ} (L : Set (Fin d → ℝ)) (ν : ℂ) (r : Fin d → ℝ) :
    setZeta L ν r =
      ∑' z : L,
        if (z : Fin d → ℝ) = r then 0
        else ((‖WithLp.toLp 2 ((z : Fin d → ℝ) - r)‖ : ℝ) : ℂ) ^ (-ν) := (rfl)

/-- When $\bm r \notin L$, the primed sum in `setZeta L ν r` has no omitted term (`main.tex`
line 430). -/
theorem setZeta_of_notMem {d : ℕ} {L : Set (Fin d → ℝ)} (ν : ℂ) {r : Fin d → ℝ} (hr : r ∉ L) :
    setZeta L ν r =
      ∑' z : L, ((‖WithLp.toLp 2 ((z : Fin d → ℝ) - r)‖ : ℝ) : ℂ) ^ (-ν) := by
  rw [setZeta_def]
  refine tsum_congr fun z ↦ ite_eq_right ?_
  intro heq; exact hr (heq ▸ z.2)

/-- **Epstein Zeta Function with Shift and Wave Vector** (`main.tex` line 235):
$Z_{\Lambda, \nu}(\bm r, \bm k) = \sideset{}{'}\sum_{\bm z \in \Lambda}
e^{-2\pi i \bm k \cdot \bm z} |\bm z - \bm r|^{-\nu}$ for $\Lambda = A\mathbb{Z}^d$. -/
def epsteinZetaShiftWave {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (ν : ℂ) (r k : Fin d → ℝ) : ℂ :=
  ∑' m : Fin d → ℤ,
    if A.mulVec (fun j ↦ (m j : ℝ)) = r then 0
    else Complex.exp (-2 * Real.pi * Complex.I * ∑ i, k i * A.mulVec (fun j ↦ (m j : ℝ)) i) *
      ((‖WithLp.toLp 2 (A.mulVec (fun j ↦ (m j : ℝ)) - r)‖ : ℝ) : ℂ) ^ (-ν)

/-- Defining formula for `Papers.«arxiv-2509.26274».epsteinZetaShiftWave`. -/
theorem epsteinZetaShiftWave_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (ν : ℂ)
    (r k : Fin d → ℝ) :
    epsteinZetaShiftWave A ν r k =
      ∑' m : Fin d → ℤ,
        if A.mulVec (fun j ↦ (m j : ℝ)) = r then 0
        else Complex.exp (-2 * Real.pi * Complex.I * ∑ i, k i * A.mulVec (fun j ↦ (m j : ℝ)) i) *
          ((‖WithLp.toLp 2 (A.mulVec (fun j ↦ (m j : ℝ)) - r)‖ : ℝ) : ℂ) ^ (-ν) := (rfl)

/-- At zero wave vector $\bm k = \bm 0$, the Epstein zeta function `epsteinZetaShiftWave A ν r 0`
coincides with `setZeta` on the full-rank lattice $\Lambda = A\mathbb{Z}^d$. -/
theorem epsteinZetaShiftWave_zero_wave_eq_setZeta {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.det ≠ 0) (ν : ℂ) (r : Fin d → ℝ) :
    epsteinZetaShiftWave A ν r 0 =
      setZeta (Set.range fun m : Fin d → ℤ ↦ A.mulVec fun j ↦ (m j : ℝ)) ν r := by
  have hinj : Function.Injective (fun m : Fin d → ℤ ↦ A.mulVec fun j ↦ (m j : ℝ)) := by
    have hmul : Function.Injective A.mulVec :=
      Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hA))
    intro m₁ m₂ hm
    have hcast := hmul hm
    ext j; exact Int.cast_injective (congr_fun hcast j)
  rw [setZeta_def, ← (Equiv.ofInjective _ hinj).tsum_eq, epsteinZetaShiftWave_def]
  refine tsum_congr fun m ↦ ?_
  simp [Equiv.ofInjective_apply]

/-- Zero-padded embedding $\mathbb{R}^n \hookrightarrow \mathbb{R}^d$, $\bm v \mapsto
(\bm v, 0, \dots, 0)$. -/
def embedPar {d n : ℕ} (v : Fin n → ℝ) : Fin d → ℝ :=
  fun i ↦ if h : i.1 < n then v ⟨i.1, h⟩ else 0

/-- Defining formula for `Papers.«arxiv-2509.26274».embedPar`. -/
theorem embedPar_def {d n : ℕ} (v : Fin n → ℝ) (i : Fin d) :
    embedPar (d := d) v i = if h : i.1 < n then v ⟨i.1, h⟩ else 0 := (rfl)

/-- Projection onto the first $n$ parallel coordinates $\bm u^\parallel = (u_1, \dots, u_n)^T$. -/
def projPar {d n : ℕ} {α : Type*} (hn : n ≤ d) (u : Fin d → α) : Fin n → α :=
  fun i ↦ u ⟨i.1, i.2.trans_le hn⟩

/-- Defining formula for `Papers.«arxiv-2509.26274».projPar`. -/
theorem projPar_def {d n : ℕ} {α : Type*} (hn : n ≤ d) (u : Fin d → α) (i : Fin n) :
    projPar hn u i = u ⟨i.1, i.2.trans_le hn⟩ := (rfl)

/-- Projection onto the remaining $d - n$ perpendicular coordinates
$\bm u^\perp = (u_{n+1}, \dots, u_d)^T$. -/
def projPerp {d n : ℕ} {α : Type*} (hn : n ≤ d) (u : Fin d → α) : Fin (d - n) → α :=
  fun j ↦ u ⟨n + j.1, by omega⟩

/-- Defining formula for `Papers.«arxiv-2509.26274».projPerp`. -/
theorem projPerp_def {d n : ℕ} {α : Type*} (hn : n ≤ d) (u : Fin d → α) (j : Fin (d - n)) :
    projPerp hn u j = u ⟨n + j.1, by omega⟩ := (rfl)

/-- Embedded Bravais sublattice point $(A\bm m, \bm 0) \in \mathbb{R}^d$ for $\bm m \in
\mathbb{Z}^n$. -/
def bravaisVec {d n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℤ) : Fin d → ℝ :=
  embedPar (A.mulVec fun j ↦ (m j : ℝ))

/-- Defining formula for `Papers.«arxiv-2509.26274».bravaisVec`. -/
theorem bravaisVec_def {d n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : Fin n → ℤ) :
    bravaisVec (d := d) A m = embedPar (A.mulVec fun j ↦ (m j : ℝ)) := (rfl)

/-- Dual Bravais lattice vector $A^{-\mathsf{T}} \bm l \in \mathbb{R}^n$ for $\bm l \in
\mathbb{Z}^n$. -/
def bravaisDualVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℤ) : Fin n → ℝ :=
  A⁻¹ᵀ.mulVec fun j ↦ (l j : ℝ)

/-- Defining formula for `Papers.«arxiv-2509.26274».bravaisDualVec`. -/
theorem bravaisDualVec_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (l : Fin n → ℤ) :
    bravaisDualVec A l = A⁻¹ᵀ.mulVec fun j ↦ (l j : ℝ) := (rfl)

/-- Fundamental unit-cell volume $V_\Lambda = |\det A|$ of the $n$-dimensional Bravais lattice
$\Lambda = A\mathbb{Z}^n$. -/
def bravaisVolume {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ := |A.det|

/-- Defining formula for `Papers.«arxiv-2509.26274».bravaisVolume`. -/
theorem bravaisVolume_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bravaisVolume A = |A.det| := (rfl)

/-- Embedded $n$-dimensional Bravais sublattice $L = A\mathbb{Z}^n \times \{0\}^{d-n} \subseteq
\mathbb{R}^d$. -/
def bravaisLattice {d n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin d → ℝ) :=
  Set.range (bravaisVec (d := d) A)

/-- Defining formula for `Papers.«arxiv-2509.26274».bravaisLattice`. -/
theorem bravaisLattice_def {d n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bravaisLattice (d := d) A = Set.range (bravaisVec (d := d) A) := (rfl)

/-- Reciprocal (dual) Bravais lattice $\Lambda^* = A^{-\mathsf{T}}\mathbb{Z}^n \subseteq
\mathbb{R}^n$. -/
def bravaisDualLattice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  Set.range (bravaisDualVec A)

/-- Defining formula for `Papers.«arxiv-2509.26274».bravaisDualLattice`. -/
theorem bravaisDualLattice_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bravaisDualLattice A = Set.range (bravaisDualVec A) := (rfl)

theorem bravaisVec_injective {d n : ℕ} (hn : n ≤ d) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det ≠ 0) : Function.Injective (bravaisVec (d := d) A) := by
  have hmul : Function.Injective A.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr (Ne.isUnit hA))
  intro m₁ m₂ hm
  have hv : A.mulVec (fun j ↦ (m₁ j : ℝ)) = A.mulVec (fun j ↦ (m₂ j : ℝ)) := by
    ext i
    have hi := congr_fun hm ⟨i.1, i.2.trans_le hn⟩
    simpa [bravaisVec_def, embedPar_def, i.2] using hi
  have hm_eq := hmul hv
  ext j; exact Int.cast_injective (congr_fun hm_eq j)

theorem bravaisDualVec_injective {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    Function.Injective (bravaisDualVec A) := by
  have hAinv : A⁻¹ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hA
  have hmul : Function.Injective A⁻¹ᵀ.mulVec :=
    Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A⁻¹ᵀ).mpr (Ne.isUnit hAinv))
  intro l₁ l₂ hl
  have hl_eq := hmul hl
  ext j; exact Int.cast_injective (congr_fun hl_eq j)

private lemma sum_split_par_perp {d n : ℕ} {M : Type*} [AddCommMonoid M] (hn : n ≤ d)
    (g : Fin d → M) :
    (∑ i : Fin d, g i) =
      (∑ i : Fin n, g ⟨i.1, i.2.trans_le hn⟩) +
        (∑ j : Fin (d - n), g ⟨n + j.1, by omega⟩) := by
  have heq : d = n + (d - n) := (Nat.add_sub_of_le hn).symm
  let e : Fin (n + (d - n)) ≃ Fin d := finCongr heq.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  congr 1

theorem norm_sq_bravaisVec_sub {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (m : Fin n → ℤ) (r : Fin d → ℝ) :
    ‖WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ 2 =
      (∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i - projPar hn r i) ^ 2) +
        (∑ j : Fin (d - n), (projPerp hn r j) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, sum_split_par_perp hn]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
    simp [bravaisVec_def, embedPar_def, projPar_def, i.2]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnot : ¬ (n + j.1 < n) := by omega
    rw [Real.norm_eq_abs, sq_abs]
    simp [bravaisVec_def, embedPar_def, projPerp_def, hnot]

private lemma exists_inv_norm_bound_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ v : Fin n → ℝ,
      ‖v‖ ≤ K * ‖WithLp.toLp 2 (A.mulVec v)‖ := by
  let K : ℝ := 1 + ∑ i : Fin n, ∑ k : Fin n, |A⁻¹ i k|
  have hK : 1 ≤ K := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨K, hK, fun v ↦ ?_⟩
  have hinv : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (Ne.isUnit hA)
  have hv : v = A⁻¹.mulVec (A.mulVec v) := by
    rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg ( zero_le_one.trans hK) (norm_nonneg _))).mpr
    fun i ↦ ?_
  rw [Real.norm_eq_abs, congr_fun hv i, Matrix.mulVec, dotProduct]
  calc |∑ k : Fin n, A⁻¹ i k * A.mulVec v k|
      ≤ ∑ k : Fin n, |A⁻¹ i k * A.mulVec v k| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k : Fin n, |A⁻¹ i k| * |A.mulVec v k| :=
        Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
    _ ≤ ∑ k : Fin n, |A⁻¹ i k| * ‖WithLp.toLp 2 (A.mulVec v)‖ :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 (A.mulVec v)) k)
          (abs_nonneg _)
    _ = (∑ k : Fin n, |A⁻¹ i k|) * ‖WithLp.toLp 2 (A.mulVec v)‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ K * ‖WithLp.toLp 2 (A.mulVec v)‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hle : ∑ k : Fin n, |A⁻¹ i k| ≤ ∑ i' : Fin n, ∑ k : Fin n, |A⁻¹ i' k| :=
          Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ k : Fin n, |A⁻¹ i' k|)
            (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (Finset.mem_univ i)
        dsimp [K]; linarith

private lemma summable_int_one_add_abs_rpow {p : ℝ} (hp : 1 < p) :
    Summable (fun k : ℤ ↦ (1 + |(k : ℝ)|) ^ (-p)) := by
  have hnat : Summable (fun k : ℕ ↦ (1 + |(k : ℝ)|) ^ (-p)) := by
    have hp0 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ p)⁻¹) := Real.summable_nat_rpow_inv.mpr hp
    have hp1 : Summable (fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
      (summable_nat_add_iff 1).mpr hp0
    refine hp1.congr fun k ↦ ?_
    rw [abs_of_nonneg (Nat.cast_nonneg k), Nat.cast_add, Nat.cast_one, add_comm (1 : ℝ),
      Real.rpow_neg (by positivity)]
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, ?_⟩
  refine hnat.congr fun k ↦ ?_
  simp only [Int.cast_neg, Int.cast_natCast, abs_neg]

private lemma summable_pi_int_prod_rpow {n : ℕ} {p : ℝ} (hp : 1 < p) :
    Summable (fun m : Fin n → ℤ ↦ ∏ i : Fin n, (1 + |(m i : ℝ)|) ^ (-p)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)).summable_iff]
    have hprod :
        ((fun m : Fin (n + 1) → ℤ ↦ ∏ i : Fin (n + 1), (1 + |(m i : ℝ)|) ^ (-p)) ∘
          Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℤ)) =
        fun q : ℤ × (Fin n → ℤ) ↦
          (1 + |(q.1 : ℝ)|) ^ (-p) * ∏ j : Fin n, (1 + |(q.2 j : ℝ)|) ^ (-p) := by
      ext ⟨k, m⟩
      simp [Function.comp_apply, Fin.prod_univ_succ]
    rw [hprod]
    exact Summable.mul_of_nonneg (summable_int_one_add_abs_rpow hp) ih
      (fun _ ↦ by positivity) (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)

private lemma summable_pi_int_one_add_norm_rpow {n : ℕ} (hn_pos : 0 < n) {s : ℝ}
    (hs : (n : ℝ) < s) :
    Summable (fun m : Fin n → ℤ ↦ (1 + ‖fun j ↦ (m j : ℝ)‖) ^ (-s)) := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  let p : ℝ := s / n
  have hp : 1 < p := (one_lt_div hn_r).mpr hs
  refine (summable_pi_int_prod_rpow (n := n) hp).of_nonneg_of_le
    (fun _ ↦ by positivity) fun m ↦ ?_
  let M : ℝ := ‖fun j ↦ (m j : ℝ)‖
  have hM_nn : 0 ≤ M := norm_nonneg _
  have hfactor : ∀ i : Fin n, (1 + M) ^ (-p) ≤ (1 + |(m i : ℝ)|) ^ (-p) := fun i ↦ by
    have hle : 1 + |(m i : ℝ)| ≤ 1 + M := by
      have hi : |(m i : ℝ)| ≤ M := by
        simpa [Real.norm_eq_abs, M] using norm_le_pi_norm (fun j : Fin n ↦ (m j : ℝ)) i
      linarith
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hle (by linarith)
  have hprod_const : (∏ _i : Fin n, (1 + M) ^ (-p)) = (1 + M) ^ (-s) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 1; dsimp [p]; field_simp [hn_r.ne']
  rw [← hprod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hfactor i

/-- Summability transfer across a finite-support perturbation. -/
theorem summable_of_finite_diff {α β : Type*} [AddCommGroup β] [TopologicalSpace β]
    [ContinuousAdd β] {g f : α → β} (hf : (Function.support f).Finite)
    (hsub : Summable (fun x ↦ g x - f x)) : Summable g := by
  classical
  have hsum_f : Summable f := summable_of_ne_finset_zero (s := hf.toFinset) fun x hx ↦
    Function.notMem_support.mp fun hmem ↦ hx (hf.mem_toFinset.mpr hmem)
  simpa only [sub_add_cancel] using hsub.add hsum_f

/-- Absolute summability of the power-law Dirichlet series on any subset
$L_{\mathrm{far}} \subseteq A\mathbb{Z}^n \times \{0\}^{d-n}$ when $\mathrm{Re}(\nu) > n$. -/
theorem summable_setZeta_bravais_far {d n : ℕ} (hn_pos : 0 < n) (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {L : Set (Fin d → ℝ)}
    (hL : L ⊆ bravaisLattice (d := d) A) {ν : ℂ} (hν : (n : ℝ) < ν.re) (r : Fin d → ℝ) :
    Summable (fun z : L ↦
      if (z : Fin d → ℝ) = r then (0 : ℂ)
      else ((‖WithLp.toLp 2 ((z : Fin d → ℝ) - r)‖ : ℝ) : ℂ) ^ (-ν)) := by
  classical
  rcases exists_inv_norm_bound_mulVec hA with ⟨K, hK1, hK⟩
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hσ_pos : 0 < ν.re := (Nat.cast_pos.mpr hn_pos).trans hν
  let R₀ : ℝ := 2 * K * (‖WithLp.toLp 2 (projPar hn r)‖ + 1)
  let N₀ : ℤ := ⌈R₀⌉ + 1
  let B_box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-N₀) N₀
  have hfull : Summable (fun m : Fin n → ℤ ↦
      if bravaisVec (d := d) A m = r then (0 : ℝ)
      else ‖WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ (-ν.re)) := by
    let c₀ : ℝ := (2 * K)⁻¹
    have hc₀ : 0 < c₀ := by positivity
    have hmaj : Summable (fun m : Fin n → ℤ ↦
        c₀ ^ (-ν.re) * (1 + ‖fun j ↦ (m j : ℝ)‖) ^ (-ν.re)) :=
      (summable_pi_int_one_add_norm_rpow hn_pos hν).mul_left _
    refine summable_of_finite_diff
      (f := fun m : Fin n → ℤ ↦
        if m ∈ B_box then
          if bravaisVec (d := d) A m = r then (0 : ℝ)
          else ‖WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ ^ (-ν.re)
        else 0) ?_ ?_
    · refine (B_box.finite_toSet).subset fun m hm ↦ ?_
      simp only [Function.mem_support, ne_eq] at hm
      by_contra hnot; exact hm (ite_eq_right hnot)
    · refine hmaj.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
      · by_cases hm : m ∈ B_box
        · simp [hm]
        · rw [ite_eq_right hm, sub_zero]
          split_ifs <;> positivity
      · by_cases hm : m ∈ B_box
        · rw [ite_eq_left hm, sub_self]; positivity
        · rw [ite_eq_right hm, sub_zero]
          have hm_gt : R₀ < ‖fun j ↦ (m j : ℝ)‖ := by
            by_contra! hle
            refine hm (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_)
            have hj0 : |(m j : ℝ)| ≤ ‖fun i ↦ (m i : ℝ)‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (m i : ℝ)) j
            have hj : |(m j : ℝ)| ≤ R₀ := hj0.trans hle
            have hceil : R₀ ≤ (⌈R₀⌉ : ℝ) := Int.le_ceil R₀
            have hj_int : |(m j : ℝ)| ≤ (N₀ : ℝ) := by
              dsimp [N₀]; push_cast; linarith
            rw [abs_le] at hj_int
            exact ⟨by exact_mod_cast hj_int.1, by exact_mod_cast hj_int.2⟩
          have hAm_ge : (1 / K) * ‖fun j ↦ (m j : ℝ)‖ ≤
              ‖WithLp.toLp 2 (A.mulVec fun j ↦ (m j : ℝ))‖ := by
            rw [one_div]
            exact (inv_mul_le_iff₀ hK_pos).mpr (hK (fun j ↦ (m j : ℝ)))
          have hpar_ge : c₀ * (1 + ‖fun j ↦ (m j : ℝ)‖) ≤
              ‖WithLp.toLp 2 (A.mulVec (fun j ↦ (m j : ℝ)) - projPar hn r)‖ := by
            have htri : ‖WithLp.toLp 2 (A.mulVec fun j ↦ (m j : ℝ))‖ -
                ‖WithLp.toLp 2 (projPar hn r)‖ ≤
                ‖WithLp.toLp 2 (A.mulVec (fun j ↦ (m j : ℝ)) - projPar hn r)‖ :=
              norm_sub_norm_le (WithLp.toLp 2 (A.mulVec fun j ↦ (m j : ℝ)))
                (WithLp.toLp 2 (projPar hn r))
            have h1 : ‖WithLp.toLp 2 (projPar hn r)‖ + 1 ≤ c₀ * ‖fun j ↦ (m j : ℝ)‖ := by
              dsimp [c₀]
              exact (le_inv_mul_iff₀ (by positivity : 0 < 2 * K)).mpr hm_gt.le
            have h2 : 2 * (c₀ * ‖fun j ↦ (m j : ℝ)‖) ≤
                ‖WithLp.toLp 2 (A.mulVec fun j ↦ (m j : ℝ))‖ := by
              have heq2 : 2 * c₀ = 1 / K := by dsimp [c₀]; field_simp [hK_pos.ne']
              rwa [← mul_assoc, heq2]
            have hc₀_le : c₀ ≤ 1 := by
              dsimp [c₀]; exact inv_le_one_of_one_le₀ (by linarith)
            have hexp_c : c₀ * (1 + ‖fun j ↦ (m j : ℝ)‖) = c₀ + c₀ * ‖fun j ↦ (m j : ℝ)‖ := by
              ring
            linarith
          have htot_ge : c₀ * (1 + ‖fun j ↦ (m j : ℝ)‖) ≤
              ‖WithLp.toLp 2 (bravaisVec (d := d) A m - r)‖ := by
            refine hpar_ge.trans ?_
            rw [← Real.sqrt_sq (norm_nonneg _),
              ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (bravaisVec (d := d) A m - r))),
              norm_sq_bravaisVec_sub hn, EuclideanSpace.norm_sq_eq]
            refine Real.sqrt_le_sqrt ?_
            have hsum_eq : (∑ x : Fin n, ‖(WithLp.toLp 2
                (A.mulVec (fun j ↦ (m j : ℝ)) - projPar hn r)).ofLp x‖ ^ 2) =
                ∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i - projPar hn r i) ^ 2 :=
              Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]; rfl
            rw [hsum_eq]
            exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          have hne : bravaisVec (d := d) A m ≠ r := by
            intro heq
            have hpos : 0 < c₀ * (1 + ‖fun j ↦ (m j : ℝ)‖) :=
              mul_pos hc₀ (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _))
            rw [heq, sub_self, WithLp.toLp_zero, norm_zero] at htot_ge
            linarith
          rw [ite_eq_right hne, ← Real.mul_rpow hc₀.le (by positivity)]
          exact Real.rpow_le_rpow_of_nonpos (by positivity) htot_ge (by linarith)
  let emb : L → (Fin n → ℤ) := fun z ↦ Exists.choose (hL z.2)
  have hemb_spec : ∀ z : L, bravaisVec (d := d) A (emb z) = (z : Fin d → ℝ) :=
    fun z ↦ Exists.choose_spec (hL z.2)
  have hemb_inj : Function.Injective emb := fun z₁ z₂ h ↦ Subtype.ext (by
    rw [← hemb_spec z₁, ← hemb_spec z₂, h])
  refine Summable.of_norm ?_
  refine (hfull.comp_injective hemb_inj).congr fun z ↦ ?_
  simp only [Function.comp_apply, hemb_spec]
  by_cases hz : (z : Fin d → ℝ) = r
  · simp [hz]
  · rw [ite_eq_right hz, ite_eq_right hz]
    have hpos : 0 < ‖WithLp.toLp 2 ((z : Fin d → ℝ) - r)‖ :=
      norm_pos_iff.mpr fun h0 ↦ sub_ne_zero.mpr hz (congrArg WithLp.ofLp h0)
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re]

/-! ### 3. Complex Cone Domain $D_{L_{\mathrm{far}}}$ and Holomorphic Crandall Zeta Function -/

/-- **Far-Field Complex Cone Domain** (Corollary 2.7, `cor:holomorphy`, `main.tex` line 485):
$D_{L_{\mathrm{far}}} = \{\bm u \in \mathbb{C}^d : |\mathrm{Re}\,\bm u - \bm z| >
|\mathrm{Im}\,\bm u|\ \forall \bm z \in L_{\mathrm{far}}\}$. -/
def farConeDomain {d : ℕ} (L_far : Set (Fin d → ℝ)) : Set (Fin d → ℂ) :=
  {u : Fin d → ℂ | ∀ z ∈ L_far, Complex.inComplexCone (ofRealPi z - u)}

/-- Defining formula for `Papers.«arxiv-2509.26274».farConeDomain`. -/
theorem farConeDomain_def {d : ℕ} (L_far : Set (Fin d → ℝ)) :
    farConeDomain L_far =
      {u : Fin d → ℂ | ∀ z ∈ L_far, Complex.inComplexCone (ofRealPi z - u)} := (rfl)

/-- Explicit Euclidean norm characterization matching `main.tex` line 485:
$\bm u \in D_{L_{\mathrm{far}}} \iff \forall \bm z \in L_{\mathrm{far}},\,
\|\mathrm{Im}\,\bm u\|_2 < \|\mathrm{Re}\,\bm u - \bm z\|_2$. -/
theorem mem_farConeDomain_iff_norm {d : ℕ} {L_far : Set (Fin d → ℝ)} {u : Fin d → ℂ} :
    u ∈ farConeDomain L_far ↔
      ∀ z ∈ L_far,
        ‖WithLp.toLp 2 (fun i ↦ (u i).im)‖ < ‖WithLp.toLp 2 (fun i ↦ (u i).re - z i)‖ := by
  rw [farConeDomain_def, Set.mem_ofPred]
  refine forall₂_congr fun z _ ↦ ?_
  rw [Complex.inComplexCone_def, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h1 : (∑ i : Fin d, ((ofRealPi z - u) i).im ^ 2) =
      ∑ i : Fin d, ‖(WithLp.toLp 2 (fun j ↦ (u j).im)).ofLp i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]; simp [Pi.sub_apply]
  have h2 : (∑ i : Fin d, ((ofRealPi z - u) i).re ^ 2) =
      ∑ i : Fin d, ‖(WithLp.toLp 2 (fun j ↦ (u j).re - z j)).ofLp i‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs, sq_abs]; simp [Pi.sub_apply]; ring
  rw [h1, h2]

theorem ofRealPi_mem_farConeDomain {d : ℕ} {L_far : Set (Fin d → ℝ)} {r : Fin d → ℝ}
    (hr : r ∉ L_far) : ofRealPi r ∈ farConeDomain L_far := by
  intro z hz
  have hzr : z ≠ r := fun heq ↦ by rw [heq] at hz; exact hr hz
  have hne : WithLp.toLp 2 (z - r) ≠ 0 :=
    fun h0 ↦ sub_ne_zero.mpr hzr (congrArg WithLp.ofLp h0)
  have hcone := Complex.inComplexCone_ofReal hne
  refine (by convert hcone using 1; ext i; simp [Pi.sub_apply])

private lemma exists_pos_le_on_finset {α : Type*} (s : Finset α) (f : ∀ x ∈ s, ℝ)
    (hf : ∀ x (hx : x ∈ s), 0 < f x hx) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ x (hx : x ∈ s), δ ≤ f x hx := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, le_rfl, fun _ hx ↦ False.elim (Finset.notMem_empty _ hx)⟩
  | insert a s _ ih =>
    rcases ih (fun x hx ↦ f x (Finset.mem_insert_of_mem hx))
      (fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)) with ⟨δ, hδ_pos, hδ_le, hδ_all⟩
    refine ⟨min (f a (Finset.mem_insert_self a s)) δ,
      lt_min (hf a (Finset.mem_insert_self a s)) hδ_pos,
      (min_le_right _ _).trans hδ_le, fun x hx ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hδ_all x hxs)

/-- Local uniform cone-separation bound around every point $\bm u_0 \in D_{L_{\mathrm{far}}}$ when
$L_{\mathrm{far}} \subseteq A\mathbb{Z}^n \times \{0\}^{d-n}$ with $\det A \neq 0$. -/
private lemma exists_closedBall_cone_bound {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {L_far : Set (Fin d → ℝ)}
    (hL : L_far ⊆ bravaisLattice (d := d) A) {u₀ : Fin d → ℂ} (hu₀ : u₀ ∈ farConeDomain L_far) :
    ∃ δ > 0, ∃ ε₀ > 0, ∃ F_box : Finset (Fin n → ℤ),
      closedBall u₀ δ ⊆ farConeDomain L_far ∧
      (∀ z ∈ L_far, ∀ u ∈ closedBall u₀ δ,
        ε₀ ≤ (Complex.euclidSq (ofRealPi z - u)).re) ∧
      (∀ m : Fin n → ℤ, m ∉ F_box → ∀ u ∈ closedBall u₀ δ,
        (1 / 2 : ℝ) * (∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2) ≤
          (Complex.euclidSq (ofRealPi (bravaisVec (d := d) A m) - u)).re) := by
  classical
  rcases exists_inv_norm_bound_mulVec hA with ⟨K, hK1, hK⟩
  let B₀ : ℝ := 5 * (d : ℝ) * (‖u₀‖ + 1) ^ 2
  let M_rad : ℝ := K * Real.sqrt (4 * (B₀ + 1))
  let N₀ : ℤ := ⌈M_rad⌉ + 1
  let F_box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ ↦ Finset.Icc (-N₀) N₀
  have h_out : ∀ m : Fin n → ℤ, m ∉ F_box → ∀ u ∈ closedBall u₀ 1,
      (1 / 2 : ℝ) * (∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2) + 1 ≤
        (Complex.euclidSq (ofRealPi (bravaisVec (d := d) A m) - u)).re := by
    intro m hm u hu
    have hu_norm : ‖u‖ ≤ ‖u₀‖ + 1 := by
      have hd : ‖u - u₀‖ ≤ 1 := mem_closedBall_iff_norm.mp hu
      linarith [norm_sub_norm_le u u₀]
    have hcoord_sq : ∀ i : Fin d, (u i).re ^ 2 ≤ (‖u₀‖ + 1) ^ 2 ∧
        (u i).im ^ 2 ≤ (‖u₀‖ + 1) ^ 2 := fun i ↦ by
      have hi : ‖u i‖ ≤ ‖u₀‖ + 1 := (norm_le_pi_norm u i).trans hu_norm
      have hre : |(u i).re| ≤ ‖u₀‖ + 1 := (Complex.abs_re_le_norm (u i)).trans hi
      have him : |(u i).im| ≤ ‖u₀‖ + 1 := (Complex.abs_im_le_norm (u i)).trans hi
      exact ⟨by nlinarith [sq_abs (u i).re, abs_nonneg (u i).re],
        by nlinarith [sq_abs (u i).im, abs_nonneg (u i).im]⟩
    have hB_le : 4 * (∑ i : Fin d, (u i).re ^ 2) + (∑ i : Fin d, (u i).im ^ 2) ≤ B₀ := by
      have h1 : ∑ i : Fin d, (u i).re ^ 2 ≤ (d : ℝ) * (‖u₀‖ + 1) ^ 2 := by
        simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (u i).re ^ 2)
          ((‖u₀‖ + 1) ^ 2) fun i _ ↦ (hcoord_sq i).1
      have h2 : ∑ i : Fin d, (u i).im ^ 2 ≤ (d : ℝ) * (‖u₀‖ + 1) ^ 2 := by
        simpa using Finset.sum_le_card_nsmul Finset.univ (fun i ↦ (u i).im ^ 2)
          ((‖u₀‖ + 1) ^ 2) fun i _ ↦ (hcoord_sq i).2
      dsimp [B₀]; linarith
    have hm_gt : M_rad < ‖fun j ↦ (m j : ℝ)‖ := by
      by_contra! hle
      refine hm (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ?_)
      have hj0 : |(m j : ℝ)| ≤ ‖fun i ↦ (m i : ℝ)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun i ↦ (m i : ℝ)) j
      have hj : |(m j : ℝ)| ≤ M_rad := hj0.trans hle
      have hceil : M_rad ≤ (⌈M_rad⌉ : ℝ) := Int.le_ceil M_rad
      have hj_int : |(m j : ℝ)| ≤ (N₀ : ℝ) := by dsimp [N₀]; push_cast; linarith
      rw [abs_le] at hj_int
      exact ⟨by exact_mod_cast hj_int.1, by exact_mod_cast hj_int.2⟩
    have hAm_ge : 4 * (B₀ + 1) ≤ ∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2 := by
      have h1 : M_rad < K * ‖WithLp.toLp 2 (A.mulVec fun j ↦ (m j : ℝ))‖ :=
        hm_gt.trans_le (hK (fun j ↦ (m j : ℝ)))
      have hK_pos : 0 < K := zero_lt_one.trans_le hK1
      have h2 : Real.sqrt (4 * (B₀ + 1)) < ‖WithLp.toLp 2 (A.mulVec fun j ↦ (m j : ℝ))‖ := by
        dsimp [M_rad] at h1; exact lt_of_mul_lt_mul_left h1 hK_pos.le
      have hB_nn : 0 ≤ 4 * (B₀ + 1) := by dsimp [B₀]; positivity
      have hsq := (sq_lt_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mpr h2
      rw [Real.sq_sqrt hB_nn, EuclideanSpace.norm_sq_eq] at hsq
      refine hsq.le.trans_eq ?_
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hz_sum : ∑ i : Fin d, (bravaisVec (d := d) A m i) ^ 2 =
        ∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2 := by
      rw [sum_split_par_perp hn]
      have hp1 : (∑ i : Fin n, (bravaisVec (d := d) A m ⟨i.1, i.2.trans_le hn⟩) ^ 2) =
          ∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by simp [bravaisVec_def, embedPar_def, i.2]
      have hp2 : (∑ j : Fin (d - n), (bravaisVec (d := d) A m ⟨n + j.1, by omega⟩) ^ 2) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by
          have hnot : ¬ (n + j.1 < n) := by omega
          simp [bravaisVec_def, embedPar_def, hnot]
      rw [hp1, hp2, add_zero]
    rw [Complex.re_euclidSq]
    have hpt : (3 / 4 : ℝ) * (∑ i : Fin d, (bravaisVec (d := d) A m i) ^ 2) -
        4 * (∑ i : Fin d, (u i).re ^ 2) ≤
        ∑ i : Fin d, ((ofRealPi (bravaisVec (d := d) A m) - u) i).re ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [Pi.sub_apply, ofRealPi_apply, Complex.sub_re, Complex.ofReal_re]
      nlinarith [sq_nonneg (bravaisVec (d := d) A m i / 2 - 2 * (u i).re)]
    have him_eq : (∑ i : Fin d, ((ofRealPi (bravaisVec (d := d) A m) - u) i).im ^ 2) =
        ∑ i : Fin d, (u i).im ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Pi.sub_apply]
    linarith
  let F_in : Finset (Fin n → ℤ) := F_box.filter fun m ↦ bravaisVec (d := d) A m ∈ L_far
  have h_in_each : ∀ m ∈ F_in, ∃ δ_m > 0, ∃ ε_m > 0, ∀ u ∈ closedBall u₀ δ_m,
      ε_m ≤ (Complex.euclidSq (ofRealPi (bravaisVec (d := d) A m) - u)).re := by
    intro m hm
    have hzL : bravaisVec (d := d) A m ∈ L_far := (Finset.mem_filter.mp hm).2
    have hpos : 0 < (Complex.euclidSq (ofRealPi (bravaisVec (d := d) A m) - u₀)).re :=
      Complex.inComplexCone_iff_re_euclidSq_pos.mp (hu₀ _ hzL)
    let ε_m : ℝ := (Complex.euclidSq (ofRealPi (bravaisVec (d := d) A m) - u₀)).re / 2
    have hε_m : 0 < ε_m := half_pos hpos
    have hcont : Continuous (fun u : Fin d → ℂ ↦
        (Complex.euclidSq (ofRealPi (bravaisVec (d := d) A m) - u)).re) :=
      Complex.continuous_re.comp
        (Complex.differentiable_euclidSq.continuous.comp (continuous_const.sub continuous_id))
    have hopen : IsOpen {u : Fin d → ℂ |
        ε_m < (Complex.euclidSq (ofRealPi (bravaisVec (d := d) A m) - u)).re} :=
      isOpen_lt continuous_const hcont
    rcases Metric.isOpen_iff.mp hopen u₀ (by dsimp [ε_m]; linarith) with ⟨r_m, hr_m, hsub_m⟩
    refine ⟨r_m / 2, half_pos hr_m, ε_m, hε_m, fun u hu ↦ ?_⟩
    exact (hsub_m (closedBall_subset_ball (half_lt_self hr_m) hu)).le
  choose δ_fn hδ_pos ε_fn hε_pos h_in_bnd using fun m (hm : m ∈ F_in) ↦ h_in_each m hm
  rcases exists_pos_le_on_finset F_in δ_fn hδ_pos with ⟨δ₀, hδ₀_pos, hδ₀_le_one, hδ₀_all⟩
  rcases exists_pos_le_on_finset F_in ε_fn hε_pos with ⟨ε₀, hε₀_pos, _, hε₀_all⟩
  have h_all : ∀ z ∈ L_far, ∀ u ∈ closedBall u₀ δ₀,
      ε₀ ≤ (Complex.euclidSq (ofRealPi z - u)).re := by
    intro z hz u hu
    rcases hL hz with ⟨m, rfl⟩
    by_cases hm : m ∈ F_box
    · have hm_in : m ∈ F_in := Finset.mem_filter.mpr ⟨hm, hz⟩
      exact (hε₀_all m hm_in).trans
        (h_in_bnd m hm_in u (closedBall_subset_closedBall (hδ₀_all m hm_in) hu))
    · have h1 := h_out m hm u (closedBall_subset_closedBall hδ₀_le_one hu)
      have hnn : 0 ≤ ∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
  refine ⟨δ₀, hδ₀_pos, ε₀, hε₀_pos, F_box, ?_, h_all, ?_⟩
  · intro u hu z hz
    exact Complex.inComplexCone_iff_re_euclidSq_pos.mpr (hε₀_pos.trans_le (h_all z hz u hu))
  · intro m hm u hu
    have h1 := h_out m hm u (closedBall_subset_closedBall hδ₀_le_one hu)
    linarith

/-- **Openness of $D_{L_{\mathrm{far}}}$** when $L_{\mathrm{far}} \subseteq
A\mathbb{Z}^n \times \{0\}^{d-n}$ with $\det A \neq 0$. -/
theorem isOpen_farConeDomain {d n : ℕ} (hn : n ≤ d) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det ≠ 0) {L_far : Set (Fin d → ℝ)} (hL : L_far ⊆ bravaisLattice (d := d) A) :
    IsOpen (farConeDomain L_far) := by
  rw [Metric.isOpen_iff]
  intro u₀ hu₀
  rcases exists_closedBall_cone_bound hn hA hL hu₀ with ⟨δ, hδ, _, _, _, hsub, _, _⟩
  exact ⟨δ, hδ, ball_subset_closedBall.trans hsub⟩

/-- **Holomorphic Crandall Zeta Function** (Theorem 2.6 & Corollary 2.7, `main.tex` lines 405–412
and 481–488): meromorphic-in-$\nu$, holomorphic-in-$\bm u$ representation of $Z_{L_{\mathrm{far}},
\nu}(\bm u)$ on $D_{L_{\mathrm{far}}} \subseteq \mathbb{C}^d$. -/
def crandallZeta {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ) (u : Fin d → ℂ) : ℂ :=
  (((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) / Complex.Gamma (ν / 2)) *
    ((∑' z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))),
        Complex.upperCrandall ν (fun i ↦ ((z : Fin d → ℝ) i - u i) / (lam : ℂ))) -
      (∑ z ∈ L_near,
        Complex.lowerCrandall ν (fun i ↦ (z i - u i) / (lam : ℂ))) +
      ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
        ∑' k : ↑(bravaisDualLattice A),
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i) *
          Complex.incompleteBessel ((n : ℂ) - ν)
            (WithLp.toLp 2 (lam • (k : Fin n → ℝ)))
            (fun j ↦ projPerp hn u j / (lam : ℂ)))

/-- Defining formula for `Papers.«arxiv-2509.26274».crandallZeta`. -/
theorem crandallZeta_def {d n : ℕ} (hn : n ≤ d) (A : Matrix (Fin n) (Fin n) ℝ)
    (L_near : Finset (Fin d → ℝ)) (lam : ℝ) (ν : ℂ) (u : Fin d → ℂ) :
    crandallZeta hn A L_near lam ν u =
      (((Real.pi / lam ^ 2 : ℝ) : ℂ) ^ (ν / 2) / Complex.Gamma (ν / 2)) *
        ((∑' z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))),
            Complex.upperCrandall ν (fun i ↦ ((z : Fin d → ℝ) i - u i) / (lam : ℂ))) -
          (∑ z ∈ L_near,
            Complex.lowerCrandall ν (fun i ↦ (z i - u i) / (lam : ℂ))) +
          ((lam ^ n / bravaisVolume A : ℝ) : ℂ) *
            ∑' k : ↑(bravaisDualLattice A),
              Complex.exp (-2 * Real.pi * Complex.I *
                ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i) *
              Complex.incompleteBessel ((n : ℂ) - ν)
                (WithLp.toLp 2 (lam • (k : Fin n → ℝ)))
                (fun j ↦ projPerp hn u j / (lam : ℂ))) := (rfl)

private lemma summable_exp_neg_const_mul_bravais_sq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.det ≠ 0) {c : ℝ} (hc : 0 < c) :
    Summable (fun m : Fin n → ℤ ↦
      Real.exp (-c * ∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2)) := by
  let t : ℝ := Real.sqrt (c / Real.pi)
  have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hprimal := (Matrix.summable_bravais_gaussian_primal A hA 0 zero_lt_one ht).norm
  refine hprimal.congr fun m ↦ ?_
  rw [Complex.norm_exp]
  congr 1
  have ht2 : t ^ 2 = c / Real.pi := Real.sq_sqrt (by positivity)
  simp only [Pi.zero_apply, sub_zero]
  have hcast : -Real.pi * ((∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2 : ℝ) : ℂ) *
      (t : ℂ) ^ 2 / ((1 : ℝ) : ℂ) ^ 2 =
      ((-Real.pi * (∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2) * t ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcast, Complex.ofReal_re, ht2]
  field_simp [Real.pi_pos.ne']

theorem exists_local_bound_upperCrandall_far {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) (ν : ℂ)
    {u₀ : Fin d → ℂ}
    (hu₀ : u₀ ∈ farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) :
    let L_far := bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))
    ∃ r > 0, ∃ M : ↑L_far → ℝ,
      closedBall u₀ r ⊆ farConeDomain L_far ∧ Summable M ∧
      ∀ z : ↑L_far, ∀ u ∈ closedBall u₀ r,
        ‖Complex.upperCrandall ν (fun i ↦ ((z : Fin d → ℝ) i - u i) / (lam : ℂ))‖ ≤ M z := by
  classical
  intro L_far
  have hL_sub : L_far ⊆ bravaisLattice (d := d) A := Set.sdiff_subset
  rcases exists_closedBall_cone_bound hn hA hL_sub hu₀ with
    ⟨δ, hδ, ε₀, hε₀, F_box, hball_sub, hε_all, hquad_out⟩
  let a := max (ν.re / 2) 1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C₀ : ℝ := Real.Gamma a * (2 / (Real.pi * (ε₀ / lam ^ 2))) ^ a
  have hC₀_pos : 0 < C₀ := mul_pos (Real.Gamma_pos_of_pos ha_pos) (Real.rpow_pos_of_pos
    (by positivity) _)
  let c_exp : ℝ := Real.pi / (4 * lam ^ 2)
  have hc_exp : 0 < c_exp := by positivity
  let emb : ↑L_far → (Fin n → ℤ) := fun z ↦ Exists.choose (hL_sub z.2)
  have hemb_spec : ∀ z : ↑L_far, bravaisVec (d := d) A (emb z) = (z : Fin d → ℝ) :=
    fun z ↦ Exists.choose_spec (hL_sub z.2)
  have hemb_inj : Function.Injective emb := fun z₁ z₂ h ↦ Subtype.ext (by
    rw [← hemb_spec z₁, ← hemb_spec z₂, h])
  let M_lat : (Fin n → ℤ) → ℝ := fun m ↦
    if m ∈ F_box then C₀
    else C₀ * Real.exp (-c_exp * ∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2)
  have hM_lat_sum : Summable M_lat := by
    have htail : Summable (fun m : Fin n → ℤ ↦
        C₀ * Real.exp (-c_exp * ∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2)) :=
      (summable_exp_neg_const_mul_bravais_sq hA hc_exp).mul_left C₀
    refine summable_of_finite_diff
      (f := fun m : Fin n → ℤ ↦ if m ∈ F_box then C₀ -
        C₀ * Real.exp (-c_exp * ∑ i : Fin n, (A.mulVec (fun j ↦ (m j : ℝ)) i) ^ 2) else 0) ?_ ?_
    · refine F_box.finite_toSet.subset fun m hm ↦ ?_
      simp only [Function.mem_support, ne_eq] at hm
      by_contra hnot; exact hm (ite_eq_right hnot)
    · refine htail.congr fun m ↦ ?_
      dsimp [M_lat]; split_ifs <;> ring
  refine ⟨δ, hδ, M_lat ∘ emb, hball_sub, hM_lat_sum.comp_injective hemb_inj, fun z u hu ↦ ?_⟩
  have hcone_zu : Complex.inComplexCone (ofRealPi (z : Fin d → ℝ) - u) := hball_sub hu z.1 z.2
  have hcone_div : Complex.inComplexCone (fun i ↦ ((z : Fin d → ℝ) i - u i) / (lam : ℂ)) := by
    simpa [Pi.sub_apply] using Complex.inComplexCone_div_ofReal hlam hcone_zu
  have hb := Complex.norm_upperCrandall_le_gamma_mul_exp ν hcone_div
  have heq_sq : (Complex.euclidSq (fun i ↦ ((z : Fin d → ℝ) i - u i) / (lam : ℂ))).re =
      (Complex.euclidSq (ofRealPi (z : Fin d → ℝ) - u)).re / lam ^ 2 := by
    have h1 : (fun i : Fin d ↦ (((z : Fin d → ℝ) i : ℂ) - u i) / (lam : ℂ)) =
        fun i ↦ (ofRealPi (z : Fin d → ℝ) - u) i / (lam : ℂ) := rfl
    rw [h1, Complex.euclidSq_div_const, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  rw [heq_sq] at hb
  have hε_z : ε₀ / lam ^ 2 ≤ (Complex.euclidSq (ofRealPi (z : Fin d → ℝ) - u)).re / lam ^ 2 :=
    div_le_div_of_nonneg_right (hε_all z.1 z.2 u hu) (sq_nonneg lam)
  have hden_pos : 0 < (Complex.euclidSq (ofRealPi (z : Fin d → ℝ) - u)).re / lam ^ 2 :=
    (div_pos hε₀ (sq_pos_of_pos hlam)).trans_le hε_z
  have hpow_le :
      (2 / (Real.pi * ((Complex.euclidSq (ofRealPi (z : Fin d → ℝ) - u)).re / lam ^ 2))) ^ a ≤
        (2 / (Real.pi * (ε₀ / lam ^ 2))) ^ a := by
    refine Real.rpow_le_rpow (by positivity) ?_ ha_pos.le
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left hε_z Real.pi_pos.le)
  have hC_le :
      Real.Gamma a *
          (2 / (Real.pi * ((Complex.euclidSq (ofRealPi (z : Fin d → ℝ) - u)).re / lam ^ 2))) ^ a ≤
        C₀ :=
    mul_le_mul_of_nonneg_left hpow_le (Real.Gamma_pos_of_pos ha_pos).le
  simp only [Function.comp_apply, M_lat]
  split_ifs with hm
  · have hexp_le : Real.exp
        (-(Real.pi * ((Complex.euclidSq (ofRealPi (z : Fin d → ℝ) - u)).re / lam ^ 2) / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have hnn : 0 ≤
            Real.pi * ((Complex.euclidSq (ofRealPi (z : Fin d → ℝ) - u)).re / lam ^ 2) / 2 :=
          by positivity
        linarith)
    exact hb.trans ((mul_le_mul hC_le hexp_le (Real.exp_nonneg _) hC₀_pos.le).trans_eq (mul_one C₀))
  · have hq := hquad_out (emb z) hm u hu
    rw [hemb_spec z] at hq
    have hexp_le : Real.exp
        (-(Real.pi * ((Complex.euclidSq (ofRealPi (z : Fin d → ℝ) - u)).re / lam ^ 2) / 2)) ≤
        Real.exp (-c_exp * ∑ i : Fin n, (A.mulVec (fun j ↦ (emb z j : ℝ)) i) ^ 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hdiv := div_le_div_of_nonneg_right hq (sq_nonneg lam)
      calc -(Real.pi * ((Complex.euclidSq (ofRealPi (z : Fin d → ℝ) - u)).re / lam ^ 2) / 2)
          = -(Real.pi / 2) *
              ((Complex.euclidSq (ofRealPi (z : Fin d → ℝ) - u)).re / lam ^ 2) := by ring
        _ ≤ -(Real.pi / 2) *
              ((1 / 2 * ∑ i : Fin n, (A.mulVec (fun j ↦ (emb z j : ℝ)) i) ^ 2) / lam ^ 2) :=
            mul_le_mul_of_nonpos_left hdiv (by linarith [Real.pi_pos])
        _ = -c_exp * ∑ i : Fin n, (A.mulVec (fun j ↦ (emb z j : ℝ)) i) ^ 2 := by
            dsimp [c_exp]; ring
    exact hb.trans (mul_le_mul hC_le hexp_le (Real.exp_nonneg _) hC₀_pos.le)

/-- Complex coordinate differentiability on `Fin d → ℂ`. -/
theorem differentiable_coord {d : ℕ} (i : Fin d) :
    Differentiable ℂ (fun u : Fin d → ℂ ↦ u i) :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d ↦ ℂ) i).differentiable

/-- Complex differentiability of `u ↦ fun i ↦ (c i - u i) / a`. -/
theorem differentiable_sub_div_const {d : ℕ} (c : Fin d → ℂ) (a : ℂ) :
    Differentiable ℂ (fun u : Fin d → ℂ ↦ fun i : Fin d ↦ (c i - u i) / a) :=
  differentiable_pi.mpr fun i ↦ by
    have heq : (fun u : Fin d → ℂ ↦ (c i - u i) / a) = fun u ↦ a⁻¹ • (c i - u i) := by
      ext u; simp [div_eq_mul_inv, mul_comm]
    rw [heq]
    exact ((differentiable_const (c i)).sub (differentiable_coord (d := d) i)).const_smul a⁻¹

/-- Complex differentiability of `u ↦ fun j ↦ projPerp hn u j / a`. -/
theorem differentiable_projPerp_div_const {d n : ℕ} (hn : n ≤ d) (a : ℂ) :
    Differentiable ℂ (fun u : Fin d → ℂ ↦ fun j : Fin (d - n) ↦ projPerp hn u j / a) :=
  differentiable_pi.mpr fun j ↦ by
    have heq : (fun u : Fin d → ℂ ↦ projPerp hn u j / a) =
        fun u ↦ a⁻¹ • u ⟨n + j.1, by omega⟩ := by
      ext u; simp [projPerp_def, div_eq_mul_inv, mul_comm]
    rw [heq]
    exact (differentiable_coord (d := d) ⟨n + j.1, by omega⟩).const_smul a⁻¹

theorem exists_local_bound_incompleteBessel_dual {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) {lam : ℝ} (hlam : 0 < lam)
    {ν : ℂ} (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0) (u₀ : Fin d → ℂ) :
    ∃ M : ↑(bravaisDualLattice A) → ℝ, Summable M ∧
      ∀ k : ↑(bravaisDualLattice A), ∀ u ∈ closedBall u₀ 1,
        ‖Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i) *
          Complex.incompleteBessel ((n : ℂ) - ν)
            (WithLp.toLp 2 (lam • (k : Fin n → ℝ)))
            (fun j ↦ projPerp hn u j / (lam : ℂ))‖ ≤ M k := by
  classical
  have hAinv : A⁻¹ᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero hA
  rcases exists_inv_norm_bound_mulVec hAinv with ⟨K, hK1, hK⟩
  have hK_pos : 0 < K := zero_lt_one.trans_le hK1
  have hk_min : ∀ l : Fin n → ℤ, l ≠ 0 →
      (1 / K) ≤ ‖WithLp.toLp 2 (bravaisDualVec A l)‖ := fun l hl ↦ by
    obtain ⟨j₀, hj₀⟩ : ∃ j : Fin n, l j ≠ 0 := by
      by_contra! hall; exact hl (funext hall)
    have h1 : (1 : ℝ) ≤ |(l j₀ : ℝ)| := by
      have : 1 ≤ |l j₀| := Int.one_le_abs hj₀
      exact_mod_cast this
    have h0 : |(l j₀ : ℝ)| ≤ ‖fun j ↦ (l j : ℝ)‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (fun j ↦ (l j : ℝ)) j₀
    have hnorm1 : (1 : ℝ) ≤ ‖fun j ↦ (l j : ℝ)‖ := h1.trans h0
    have hb := hK (fun j ↦ (l j : ℝ))
    rw [one_div, bravaisDualVec_def]
    simpa only [mul_one] using (inv_mul_le_iff₀ hK_pos).mpr (hnorm1.trans hb)
  let R_u : ℝ := ‖u₀‖ + 1
  let R_im : ℝ := Real.sqrt n * R_u
  let R_perp_sq : ℝ := (d - n : ℝ) * (R_u / lam) ^ 2
  let a := max (((n : ℝ) - ν.re) / 2) 1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let k₀_sq : ℝ := (lam / K) ^ 2
  have hk₀_pos : 0 < k₀_sq := by positivity
  let C_nz : ℝ := Real.exp (Real.pi * R_perp_sq + 4 * Real.pi * R_im ^ 2 / lam ^ 2) *
    Real.Gamma a * (2 / (Real.pi * k₀_sq)) ^ a
  have hC_nz_pos : 0 < C_nz := mul_pos (mul_pos (Real.exp_pos _) (Real.Gamma_pos_of_pos ha_pos))
    (Real.rpow_pos_of_pos (by positivity) _)
  -- Compactness bound at `k = 0`:
  have hcont_zero : Continuous (fun u : Fin d → ℂ ↦
      Complex.incompleteBessel ((n : ℂ) - ν) (0 : EuclideanSpace ℝ (Fin n))
        (fun j ↦ projPerp hn u j / (lam : ℂ))) := by
    simp_rw [Complex.incompleteBessel_zero_left, show -((n : ℂ) - ν) = ν - (n : ℂ) by ring]
    rcases hν_dual with rfl | hpoles
    · have hconst : (fun u : Fin n → ℂ ↦
          Complex.lowerCrandall (ν - (n : ℂ))
            (fun j : Fin (n - n) ↦ projPerp le_rfl u j / (lam : ℂ))) =
          fun _ ↦ Complex.lowerCrandall (ν - (n : ℂ)) (0 : Fin (n - n) → ℂ) := by
        ext u; congr 1; ext j; exact Fin.elim0 (Nat.sub_self n ▸ j)
      rw [hconst]; exact continuous_const
    · exact (Complex.differentiable_lowerCrandall hpoles).continuous.comp
        (differentiable_projPerp_div_const hn (lam : ℂ)).continuous
  rcases (isCompact_closedBall u₀ 1).exists_bound_of_continuousOn hcont_zero.continuousOn with
    ⟨C_z, hC_z⟩
  let c_dual : ℝ := Real.pi * lam ^ 2 / 4
  have hc_dual : 0 < c_dual := by positivity
  let emb : ↑(bravaisDualLattice A) → (Fin n → ℤ) := fun k ↦ Exists.choose k.2
  have hemb_spec : ∀ k : ↑(bravaisDualLattice A), bravaisDualVec A (emb k) = (k : Fin n → ℝ) :=
    fun k ↦ Exists.choose_spec k.2
  have hemb_inj : Function.Injective emb := fun k₁ k₂ h ↦ Subtype.ext (by
    rw [← hemb_spec k₁, ← hemb_spec k₂, h])
  let M_lat : (Fin n → ℤ) → ℝ := fun l ↦
    if l = 0 then max C_z 0
    else C_nz * Real.exp (-c_dual * ∑ i : Fin n, (bravaisDualVec A l i) ^ 2)
  have hM_lat_sum : Summable M_lat := by
    have htail : Summable (fun l : Fin n → ℤ ↦
        C_nz * Real.exp (-c_dual * ∑ i : Fin n, (bravaisDualVec A l i) ^ 2)) :=
      (summable_exp_neg_const_mul_bravais_sq hAinv hc_dual).mul_left C_nz
    refine summable_of_finite_diff
      (f := fun l : Fin n → ℤ ↦ if l = 0 then max C_z 0 -
        C_nz * Real.exp (-c_dual * ∑ i : Fin n, (bravaisDualVec A l i) ^ 2) else 0) ?_ ?_
    · refine (Set.finite_singleton (0 : Fin n → ℤ)).subset fun l hl ↦ ?_
      simp only [Function.mem_support, ne_eq] at hl
      by_contra hnot; exact hl (ite_eq_right hnot)
    · refine htail.congr fun l ↦ ?_
      dsimp [M_lat]; split_ifs <;> ring
  refine ⟨M_lat ∘ emb, hM_lat_sum.comp_injective hemb_inj, fun k u hu ↦ ?_⟩
  have hu_norm : ‖u‖ ≤ R_u := by
    have hd : ‖u - u₀‖ ≤ 1 := mem_closedBall_iff_norm.mp hu
    dsimp [R_u]; linarith [norm_sub_norm_le u u₀]
  simp only [Function.comp_apply, M_lat]
  split_ifs with hl0
  · have hk0 : (k : Fin n → ℝ) = 0 := by
      rw [← hemb_spec k, hl0, bravaisDualVec_def]
      ext i; simp [Matrix.mulVec, dotProduct]
    rw [norm_mul, hk0]
    simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, mul_zero,
      Complex.exp_zero, norm_one, one_mul, smul_zero, WithLp.toLp_zero]
    exact (hC_z u hu).trans (le_max_left _ _)
  · have hk_ge : 1 / K ≤ ‖WithLp.toLp 2 (k : Fin n → ℝ)‖ := by
      rw [← hemb_spec k]; exact hk_min (emb k) hl0
    have hlamk_norm : ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ =
        lam * ‖WithLp.toLp 2 (k : Fin n → ℝ)‖ := by
      rw [show WithLp.toLp 2 (lam • (k : Fin n → ℝ)) = lam • WithLp.toLp 2 (k : Fin n → ℝ) from
        rfl, norm_smul, Real.norm_of_nonneg hlam.le]
    have hlamk_ne : WithLp.toLp 2 (lam • (k : Fin n → ℝ)) ≠ 0 := by
      rw [← norm_pos_iff, hlamk_norm]
      exact mul_pos hlam (lt_of_lt_of_le (by positivity) hk_ge)
    have hlamk_sq_ge : k₀_sq ≤ ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ ^ 2 := by
      have hlamk_ge : lam / K ≤ ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ := by
        rw [hlamk_norm, show lam / K = lam * (1 / K) by ring]
        exact mul_le_mul_of_nonneg_left hk_ge hlam.le
      exact pow_le_pow_left₀ (by positivity) hlamk_ge 2
    rw [norm_mul, Complex.norm_exp]
    have hre_exp : (-2 * Real.pi * Complex.I *
        ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i).re ≤
        2 * Real.pi * ‖WithLp.toLp 2 (k : Fin n → ℝ)‖ * R_im := by
      have hre_eq : (-2 * Real.pi * Complex.I *
          ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i).re =
          2 * Real.pi * ∑ i : Fin n, (k : Fin n → ℝ) i * (projPar hn u i).im := by
        rw [Finset.mul_sum, Complex.re_sum]
        have hterm : ∀ i : Fin n,
            (-2 * Real.pi * Complex.I * (((k : Fin n → ℝ) i : ℂ) * projPar hn u i)).re =
              2 * Real.pi * ((k : Fin n → ℝ) i * (projPar hn u i).im) := fun i ↦ by
          simp [Complex.mul_re, Complex.mul_im]
        simp_rw [hterm, ← Finset.mul_sum]
      rw [hre_eq]
      have hcs : ∑ i : Fin n, (k : Fin n → ℝ) i * (projPar hn u i).im ≤
          ‖WithLp.toLp 2 (k : Fin n → ℝ)‖ *
            ‖WithLp.toLp 2 (fun i : Fin n ↦ (projPar hn u i).im)‖ := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using
          real_inner_le_norm (WithLp.toLp 2 (k : Fin n → ℝ))
            (WithLp.toLp 2 (fun i : Fin n ↦ (projPar hn u i).im))
      have him_norm : ‖WithLp.toLp 2 (fun i : Fin n ↦ (projPar hn u i).im)‖ ≤ R_im := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by dsimp [R_im, R_u]; positivity),
          EuclideanSpace.norm_sq_eq]
        dsimp [R_im]
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        calc ∑ i : Fin n, ‖(WithLp.toLp 2 (fun j : Fin n ↦ (projPar hn u j).im)).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin n, R_u ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs, sq_abs]
              have hi : |(projPar hn u i).im| ≤ R_u :=
                (Complex.abs_im_le_norm _).trans
                  ((norm_le_pi_norm u ⟨i.1, i.2.trans_le hn⟩).trans hu_norm)
              nlinarith [sq_abs (projPar hn u i).im, abs_nonneg (projPar hn u i).im]
          _ = (n : ℝ) * R_u ^ 2 := by simp
      calc 2 * Real.pi * ∑ i : Fin n, (k : Fin n → ℝ) i * (projPar hn u i).im
          ≤ 2 * Real.pi * (‖WithLp.toLp 2 (k : Fin n → ℝ)‖ *
              ‖WithLp.toLp 2 (fun i : Fin n ↦ (projPar hn u i).im)‖) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ ≤ 2 * Real.pi * (‖WithLp.toLp 2 (k : Fin n → ℝ)‖ * R_im) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left him_norm (norm_nonneg _)) (by positivity)
        _ = 2 * Real.pi * ‖WithLp.toLp 2 (k : Fin n → ℝ)‖ * R_im := by ring
    have heuclid_perp : ‖Complex.euclidSq (fun j ↦ projPerp hn u j / (lam : ℂ))‖ ≤ R_perp_sq := by
      rw [Complex.euclidSq_def]
      refine (norm_sum_le _ _).trans ?_
      dsimp [R_perp_sq]
      have hcard : ((Finset.univ : Finset (Fin (d - n))).card : ℝ) = (d - n : ℝ) := by
        rw [Finset.card_univ, Fintype.card_fin, Nat.cast_sub hn]
      rw [← hcard]
      have hsum := Finset.sum_le_card_nsmul Finset.univ
        (fun j : Fin (d - n) ↦ ‖(projPerp hn u j / (lam : ℂ)) ^ 2‖) ((R_u / lam) ^ 2) fun j _ ↦ by
          rw [norm_pow, norm_div, Complex.norm_of_nonneg hlam.le]
          have hj : ‖projPerp hn u j‖ ≤ R_u := (norm_le_pi_norm u _).trans hu_norm
          exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hj hlam.le) 2
      simpa only [nsmul_eq_mul] using hsum
    have hb := Complex.norm_incompleteBessel_le_gamma_mul_exp ((n : ℂ) - ν) hlamk_ne
      (fun j ↦ projPerp hn u j / (lam : ℂ))
    have ha_eq : max (((n : ℂ) - ν).re / 2) 1 = a := by simp [a]
    rw [ha_eq] at hb
    have hpow_le : (2 / (Real.pi * ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ ^ 2)) ^ a ≤
        (2 / (Real.pi * k₀_sq)) ^ a :=
      Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left hlamk_sq_ge Real.pi_pos.le)) ha_pos.le
    have hk_sq_sum : ‖WithLp.toLp 2 (k : Fin n → ℝ)‖ ^ 2 =
        ∑ i : Fin n, (bravaisDualVec A (emb k) i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, hemb_spec k]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    have hexp_comb :
        Real.exp ((-2 * Real.pi * Complex.I *
            ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i).re) *
          (Real.exp (Real.pi * ‖Complex.euclidSq (fun j ↦ projPerp hn u j / (lam : ℂ))‖) *
            Real.Gamma a *
            (2 / (Real.pi * ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ ^ 2)) ^ a *
            Real.exp (-(Real.pi * ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ ^ 2 / 2))) ≤
        C_nz * Real.exp (-c_dual * ∑ i : Fin n, (bravaisDualVec A (emb k) i) ^ 2) := by
      have he1 : Real.exp ((-2 * Real.pi * Complex.I *
          ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i).re) ≤
          Real.exp (2 * Real.pi * ‖WithLp.toLp 2 (k : Fin n → ℝ)‖ * R_im) :=
        Real.exp_le_exp.mpr hre_exp
      have he2 : Real.exp (Real.pi * ‖Complex.euclidSq (fun j ↦ projPerp hn u j / (lam : ℂ))‖) ≤
          Real.exp (Real.pi * R_perp_sq) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left heuclid_perp Real.pi_pos.le)
      have hquad : 2 * Real.pi * ‖WithLp.toLp 2 (k : Fin n → ℝ)‖ * R_im -
          Real.pi * ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ ^ 2 / 2 ≤
          4 * Real.pi * R_im ^ 2 / lam ^ 2 -
            c_dual * ∑ i : Fin n, (bravaisDualVec A (emb k) i) ^ 2 := by
        rw [hlamk_norm, mul_pow, hk_sq_sum]
        set X : ℝ := ‖WithLp.toLp 2 (k : Fin n → ℝ)‖
        have hX2 : ∑ i : Fin n, (bravaisDualVec A (emb k) i) ^ 2 = X ^ 2 := hk_sq_sum.symm
        rw [hX2]
        dsimp [c_dual]
        have hsq_complete : 0 ≤ Real.pi * (lam * X / 2 - 2 * R_im / lam) ^ 2 := by positivity
        have hexpand : Real.pi * (lam * X / 2 - 2 * R_im / lam) ^ 2 =
            Real.pi * lam ^ 2 * X ^ 2 / 4 - 2 * Real.pi * X * R_im +
              4 * Real.pi * R_im ^ 2 / lam ^ 2 := by
          field_simp [hlam.ne']; ring
        linarith
      calc Real.exp ((-2 * Real.pi * Complex.I *
              ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i).re) *
            (Real.exp (Real.pi * ‖Complex.euclidSq (fun j ↦ projPerp hn u j / (lam : ℂ))‖) *
              Real.Gamma a *
              (2 / (Real.pi * ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ ^ 2)) ^ a *
              Real.exp (-(Real.pi * ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ ^ 2 / 2)))
          ≤ Real.exp (2 * Real.pi * ‖WithLp.toLp 2 (k : Fin n → ℝ)‖ * R_im) *
            (Real.exp (Real.pi * R_perp_sq) * Real.Gamma a * (2 / (Real.pi * k₀_sq)) ^ a *
              Real.exp (-(Real.pi * ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ ^ 2 / 2))) := by
            refine mul_le_mul he1 ?_ (by positivity) (Real.exp_nonneg _)
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
            exact mul_le_mul (mul_le_mul_of_nonneg_right he2 (Real.Gamma_pos_of_pos ha_pos).le)
              hpow_le (by positivity) (by positivity)
        _ = Real.Gamma a * (2 / (Real.pi * k₀_sq)) ^ a *
            Real.exp (Real.pi * R_perp_sq +
              (2 * Real.pi * ‖WithLp.toLp 2 (k : Fin n → ℝ)‖ * R_im -
                Real.pi * ‖WithLp.toLp 2 (lam • (k : Fin n → ℝ))‖ ^ 2 / 2)) := by
            rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]; ring
        _ ≤ Real.Gamma a * (2 / (Real.pi * k₀_sq)) ^ a *
            Real.exp (Real.pi * R_perp_sq +
              (4 * Real.pi * R_im ^ 2 / lam ^ 2 -
                c_dual * ∑ i : Fin n, (bravaisDualVec A (emb k) i) ^ 2)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        _ = C_nz * Real.exp (-c_dual * ∑ i : Fin n, (bravaisDualVec A (emb k) i) ^ 2) := by
            dsimp [C_nz]
            rw [← add_sub_assoc, sub_eq_add_neg, Real.exp_add, neg_mul]; ring
    exact (mul_le_mul_of_nonneg_left hb (Real.exp_nonneg _)).trans hexp_comb

theorem differentiableOn_dual_summand {d n : ℕ} (hn : n ≤ d) {lam : ℝ} (hlam : 0 < lam)
    {ν : ℂ} (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0)
    (k : Fin n → ℝ) :
    Differentiable ℂ (fun u : Fin d → ℂ ↦
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (k i : ℂ) * projPar hn u i) *
        Complex.incompleteBessel ((n : ℂ) - ν) (WithLp.toLp 2 (lam • k))
          (fun j ↦ projPerp hn u j / (lam : ℂ))) := by
  have hd1 : Differentiable ℂ (fun u : Fin d → ℂ ↦
      Complex.exp (-2 * Real.pi * Complex.I * ∑ i : Fin n, (k i : ℂ) * projPar hn u i)) := by
    refine Differentiable.cexp (Differentiable.const_mul ?_ _)
    exact Differentiable.fun_sum fun i _ ↦
      (differentiable_coord (d := d) ⟨i.1, i.2.trans_le hn⟩).const_mul (k i : ℂ)
  have hd2 : Differentiable ℂ (fun u : Fin d → ℂ ↦
      Complex.incompleteBessel ((n : ℂ) - ν) (WithLp.toLp 2 (lam • k))
        (fun j ↦ projPerp hn u j / (lam : ℂ))) := by
    by_cases hk : k = 0
    · subst hk
      have hlam0 : WithLp.toLp 2 (lam • (0 : Fin n → ℝ)) = 0 := by simp
      simp_rw [hlam0, Complex.incompleteBessel_zero_left,
        show -((n : ℂ) - ν) = ν - (n : ℂ) by ring]
      rcases hν_dual with rfl | hpoles
      · have hconst : (fun u : Fin n → ℂ ↦
            Complex.lowerCrandall (ν - (n : ℂ))
              (fun j : Fin (n - n) ↦ projPerp le_rfl u j / (lam : ℂ))) =
            fun _ ↦ Complex.lowerCrandall (ν - (n : ℂ)) (0 : Fin (n - n) → ℂ) := by
          ext u; congr 1; ext j; exact Fin.elim0 (Nat.sub_self n ▸ j)
        rw [hconst]; exact differentiable_const _
      · exact (Complex.differentiable_lowerCrandall hpoles).comp
          (differentiable_projPerp_div_const hn (lam : ℂ))
    · have hlamk : WithLp.toLp 2 (lam • k) ≠ 0 := by
        intro h0
        have h1 : lam • k = 0 := congrArg WithLp.ofLp h0
        exact hk ((smul_eq_zero.mp h1).resolve_left hlam.ne')
      exact (Complex.differentiable_incompleteBessel (Or.inl hlamk)).comp
        (differentiable_projPerp_div_const hn (lam : ℂ))
  exact hd1.mul hd2

/-- **Corollary 2.7 (Holomorphic Extension to $D_{L_{\mathrm{far}}}$)** (`cor:holomorphy`,
`main.tex` lines 481–499): for $\lambda > 0$, $\det A \neq 0$, and non-polar exponent $\nu$,
`crandallZeta` is holomorphic on the open cone domain $D_{L_{\mathrm{far}}} \subseteq
\mathbb{C}^d$. -/
theorem differentiableOn_crandallZeta {d n : ℕ} (hn : n ≤ d)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.det ≠ 0) (L_near : Finset (Fin d → ℝ))
    {lam : ℝ} (hlam : 0 < lam) {ν : ℂ} (hν : ∀ j : ℕ, ν + 2 * (j : ℂ) ≠ 0)
    (hν_dual : n = d ∨ ∀ j : ℕ, ν - (n : ℂ) + 2 * (j : ℂ) ≠ 0) :
    DifferentiableOn ℂ (crandallZeta hn A L_near lam ν)
      (farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))) := by
  set U := farConeDomain (bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ)))
  have hU_open : IsOpen U := isOpen_farConeDomain hn hA Set.sdiff_subset
  have hd_far : DifferentiableOn ℂ
      (fun u : Fin d → ℂ ↦
        ∑' z : ↑(bravaisLattice (d := d) A \ (L_near : Set (Fin d → ℝ))),
          Complex.upperCrandall ν (fun i ↦ ((z : Fin d → ℝ) i - u i) / (lam : ℂ))) U := by
    refine Complex.differentiableOn_tsum_of_summable_norm_pi hU_open (fun z ↦ ?_)
      (fun u₀ hu₀ ↦ exists_local_bound_upperCrandall_far hn hA L_near hlam ν hu₀)
    refine Complex.differentiableOn_upperCrandall ν |>.comp ?_ ?_
    · exact (differentiable_sub_div_const (ofRealPi z.1) (lam : ℂ)).differentiableOn
    · intro u hu
      simpa [Pi.sub_apply] using Complex.inComplexCone_div_ofReal hlam (hu z.1 z.2)
  have hd_near : DifferentiableOn ℂ
      (fun u : Fin d → ℂ ↦
        ∑ z ∈ L_near,
          Complex.lowerCrandall ν (fun i ↦ (z i - u i) / (lam : ℂ))) U := by
    refine Differentiable.differentiableOn (Differentiable.fun_sum fun z _ ↦ ?_)
    exact (Complex.differentiable_lowerCrandall hν).comp
      (differentiable_sub_div_const (ofRealPi z) (lam : ℂ))
  have hd_dual : DifferentiableOn ℂ
      (fun u : Fin d → ℂ ↦
        ∑' k : ↑(bravaisDualLattice A),
          Complex.exp (-2 * Real.pi * Complex.I *
            ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i) *
          Complex.incompleteBessel ((n : ℂ) - ν)
            (WithLp.toLp 2 (lam • (k : Fin n → ℝ)))
            (fun j ↦ projPerp hn u j / (lam : ℂ))) U := by
    have hd_entire : DifferentiableOn ℂ
        (fun u : Fin d → ℂ ↦
          ∑' k : ↑(bravaisDualLattice A),
            Complex.exp (-2 * Real.pi * Complex.I *
              ∑ i : Fin n, ((k : Fin n → ℝ) i : ℂ) * projPar hn u i) *
            Complex.incompleteBessel ((n : ℂ) - ν)
              (WithLp.toLp 2 (lam • (k : Fin n → ℝ)))
              (fun j ↦ projPerp hn u j / (lam : ℂ))) Set.univ := by
      refine Complex.differentiableOn_tsum_of_summable_norm_pi isOpen_univ
        (fun k ↦ (differentiableOn_dual_summand hn hlam hν_dual k.1).differentiableOn)
        fun u₀ _ ↦ ?_
      rcases exists_local_bound_incompleteBessel_dual hn hA hlam hν_dual u₀ with ⟨M, hM, hb⟩
      exact ⟨1, zero_lt_one, M, subset_univ _, hM, hb⟩
    exact hd_entire.mono (subset_univ U)
  exact ((hd_far.sub hd_near).add (hd_dual.const_mul _)).const_mul _

end Papers.arxiv_2509_26274
