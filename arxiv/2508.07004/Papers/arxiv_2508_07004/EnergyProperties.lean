module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Fung, Johnny Lim, "On the spectrum
   and energy of digraphs with self-loops", arXiv:2508.07004 (arXiv:2508.07004v2),
   https://arxiv.org/abs/2508.07004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07004.ArcDeletion

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Spectral Moments, Positive-Deviation Energy Formula, and Zero-Energy Characterization

Foundational spectral moment identities, real and imaginary quadratic bounds, positive-deviation
energy formula, and zero-energy characterization for digraphs with self-loops from Section 3 of
*On the Spectrum and Energy of Digraphs with Self-Loops* (`arXiv:2508.07004v2`), inside
`namespace Papers.«arxiv-2508.07004»`.

## Main declarations

- `Papers.«arxiv-2508.07004».sum_eigenvaluesC_eq_loopCount`,
  `Papers.«arxiv-2508.07004».sum_re_eigenvaluesC_eq_loopCount`,
  `Papers.«arxiv-2508.07004».sum_sq_eigenvaluesC_eq`
- `Papers.«arxiv-2508.07004».eigenvaluesC_eq_map_add_one_of_loopCount_eq_card`,
  `Papers.«arxiv-2508.07004».energy_eq_looplessEnergy_of_zero_or_full`
- `Papers.«arxiv-2508.07004».energy_eq_two_mul_sum_pos`
- `Papers.«arxiv-2508.07004».sum_re_sq_sub_im_sq_eq`,
  `Papers.«arxiv-2508.07004».sum_re_sq_add_im_sq_le`,
  `Papers.«arxiv-2508.07004».sum_re_sq_le`,
  `Papers.«arxiv-2508.07004».sum_im_sq_le`,
  `Papers.«arxiv-2508.07004».sum_re_sq_eq_iff_isStarNormal`
- `Papers.«arxiv-2508.07004».energy_eq_zero_iff_isAcyclicWithLoops`

## Source correspondence

- `v4_Digraph_loop.tex` (`arXiv:2508.07004v2`):
  - `\label{sum_eigenvalue}` (lines 413–424): `sum_eigenvaluesC_eq_loopCount`,
    `sum_re_eigenvaluesC_eq_loopCount`, `sum_sq_eigenvaluesC_eq`.
  - `\label{lemma_E(D_S)=E(D)}` (lines 427–441):
    `eigenvaluesC_eq_map_add_one_of_loopCount_eq_card`,
    `energy_eq_looplessEnergy_of_zero_or_full`.
  - `\label{energy+}` and `\eqref{eq_energy_2_times}` (lines 443–474):
    `energy_eq_two_mul_sum_pos`.
  - `\eqref{eq:ReImineq1}` (lines 477–482): `sum_re_sq_sub_im_sq_eq`.
  - `\label{sum_of_re&im}` and `\eqref{eq:ReImineq2}` (lines 485–506):
    `sum_re_sq_add_im_sq_le`, `sum_re_sq_add_im_sq_eq_iff_isStarNormal`.
  - `\label{ReImineq}` (lines 510–517): `sum_re_sq_le`, `sum_im_sq_le`,
    `sum_re_sq_eq_iff_isStarNormal`, `sum_im_sq_eq_iff_isStarNormal`.
  - `\label{E(D_S)=0_acyclic}` (lines 763–772):
    `eigenvaluesC_eq_replicate_zero_of_isAcyclic`, `energy_eq_zero_iff_isAcyclicWithLoops`.

-/

public section

namespace Papers.arxiv_2508_07004

open Finset Function Polynomial Relation
open scoped Matrix

/-! ### 1. First and Second Spectral Moments -/

section SpectralMoments

variable {V : Type*}

private lemma multiset_sum_re (s : Multiset ℂ) : (s.map Complex.re).sum = s.sum.re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z t ih => simp [ih]

private lemma multiset_sum_im (s : Multiset ℂ) : (s.map Complex.im).sum = s.sum.im := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z t ih => simp [ih]

/-- The sum of the complex eigenvalues of `D` (counted with algebraic multiplicity) equals the
self-loop count `D.loopCount`. -/
theorem sum_eigenvaluesC_eq_loopCount [Fintype V] (D : Digraph V) :
    (eigenvaluesC D).sum = (D.loopCount : ℂ) := by
  classical
  have h1 := trace_adjMatrix_pow_eq_sum_eigenvaluesC_pow D 1
  simp only [pow_one, Multiset.map_id'] at h1
  rw [← h1, loopCount_eq_trace_adjMatrix]
  simp [Matrix.trace, Matrix.diag_apply, Digraph.adjMatrix_apply]

/-- The sum of real parts of the complex eigenvalues of `D` equals `D.loopCount`. -/
theorem sum_re_eigenvaluesC_eq_loopCount [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map Complex.re).sum = (D.loopCount : ℝ) := by
  rw [multiset_sum_re, sum_eigenvaluesC_eq_loopCount, Complex.natCast_re]

/-- The sum of imaginary parts of the complex eigenvalues of `D` vanishes. -/
theorem sum_im_eigenvaluesC_eq_zero [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map Complex.im).sum = 0 := by
  rw [multiset_sum_im, sum_eigenvaluesC_eq_loopCount, Complex.natCast_im]

/-- The sum of squares of the complex eigenvalues of `D` equals
`twoCycleCount D + D.loopCount`. -/
theorem sum_sq_eigenvaluesC_eq [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map (· ^ 2)).sum = (twoCycleCount D : ℂ) + (D.loopCount : ℂ) := by
  classical
  rw [← trace_adjMatrix_pow_eq_sum_eigenvaluesC_pow D 2, trace_adjMatrix_sq D ℂ]

end SpectralMoments

/-! ### 2. Loopless and Full-Loop Energy Invariance -/

section LooplessAndFullLoops

variable {V : Type*}

/-- Removing self-loops from an already loopless digraph leaves it unchanged. -/
theorem loopless_eq_self_of_isLoopless {D : Digraph V} (h : D.IsLoopless) :
    D.loopless = D := by
  ext u v; simp only [Digraph.loopless_adj]
  exact ⟨fun huv ↦ huv.1, fun huv ↦ ⟨huv, fun heq ↦ h u (heq ▸ huv)⟩⟩

/-- When every vertex of `D` carries a self-loop, its adjacency matrix equals that of `D.loopless`
plus the identity matrix. -/
theorem adjMatrix_eq_loopless_add_one_of_loopCount_eq_card [Fintype V] [DecidableEq V]
    {D : Digraph V} (h : D.loopCount = Fintype.card V) (R : Type*) [Semiring R] :
    D.adjMatrix R = D.loopless.adjMatrix R + 1 := by
  classical
  have hrefl := Digraph.loopCount_eq_card_iff.mp h
  ext u v
  simp only [Matrix.add_apply, Matrix.one_apply, Digraph.adjMatrix_apply, Digraph.loopless_adj]
  by_cases huv : u = v
  · subst huv; simp [hrefl u]
  · simp [huv]

/-- When every vertex of `D` carries a self-loop, the complex eigenvalues of `D` are obtained by
translating those of `D.loopless` by `1`. -/
theorem eigenvaluesC_eq_map_add_one_of_loopCount_eq_card [Fintype V] {D : Digraph V}
    (h : D.loopCount = Fintype.card V) :
    eigenvaluesC D = (eigenvaluesC D.loopless).map (· + 1) := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let A₀ : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ e (D.loopless.adjMatrix ℂ)
  let A₁ : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ e (D.adjMatrix ℂ)
  have hA₁ : A₁ = A₀ + 1 := by
    change Matrix.reindexAlgEquiv ℂ ℂ e (D.adjMatrix ℂ) =
      Matrix.reindexAlgEquiv ℂ ℂ e (D.loopless.adjMatrix ℂ) + 1
    rw [adjMatrix_eq_loopless_add_one_of_loopCount_eq_card h ℂ, map_add, map_one]
  obtain ⟨U, hU, hT₀⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A₀
  have hconj : star U * A₁ * U = star U * A₀ * U + 1 := by
    rw [hA₁, mul_add, mul_one, add_mul, Matrix.mem_unitaryGroup_iff'.mp hU]
  have hT₁ : (star U * A₁ * U).IsUpperTriangular := by
    rw [hconj]; intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    simp [Matrix.add_apply, hT₀ hij, Matrix.one_apply_ne hne]
  have hroots₁ : eigenvaluesC D = A₁.charpoly.roots := by
    rw [eigenvaluesC_def]; exact congrArg Polynomial.roots (Matrix.charpoly_reindex e _).symm
  have hroots₀ : eigenvaluesC D.loopless = A₀.charpoly.roots := by
    rw [eigenvaluesC_def]; exact congrArg Polynomial.roots (Matrix.charpoly_reindex e _).symm
  rw [hroots₁, hroots₀,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT₁,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hU hT₀,
    Multiset.map_map]
  exact Multiset.map_congr rfl fun i _ ↦ by simp [hconj]

/-- For any loopless digraph, `energy D` coincides with `looplessEnergy D`. -/
theorem energy_eq_looplessEnergy_of_isLoopless [Fintype V] {D : Digraph V} (h : D.IsLoopless) :
    energy D = looplessEnergy D := by
  have h0 : D.loopCount = 0 := (loopCount_eq_zero_iff_isLoopless D).mpr h
  rw [energy_def, looplessEnergy_def, loopless_eq_self_of_isLoopless h, h0]; simp

/-- If `D` has either no self-loops (`D.loopCount = 0`) or a self-loop at every vertex
(`D.loopCount = Fintype.card V`), then `energy D = looplessEnergy D`. -/
theorem energy_eq_looplessEnergy_of_zero_or_full [Fintype V] (D : Digraph V)
    (h : D.loopCount = 0 ∨ D.loopCount = Fintype.card V) :
    energy D = looplessEnergy D := by
  rcases h with h0 | hfull
  · exact energy_eq_looplessEnergy_of_isLoopless ((loopCount_eq_zero_iff_isLoopless D).mp h0)
  · rcases isEmpty_or_nonempty V with hV | hV
    · have he₁ : eigenvaluesC D = 0 :=
        Multiset.card_eq_zero.mp (by simp [card_eigenvaluesC, Fintype.card_eq_zero])
      have he₂ : eigenvaluesC D.loopless = 0 :=
        Multiset.card_eq_zero.mp (by simp [card_eigenvaluesC, Fintype.card_eq_zero])
      rw [energy_def, looplessEnergy_def, he₁, he₂]; simp
    · have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      rw [energy_def, looplessEnergy_def,
        eigenvaluesC_eq_map_add_one_of_loopCount_eq_card hfull,
        hfull, div_self hcard, Multiset.map_map]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ ↦ by simp)

end LooplessAndFullLoops

/-! ### 3. One-Sided Positive-Deviation Energy Formula -/

section PositiveDeviation

variable {V : Type*}

private lemma sum_map_sub_const (s : Multiset ℝ) (c : ℝ) :
    (s.map fun x ↦ x - c).sum = s.sum - (s.card : ℝ) * c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

private lemma sum_abs_eq_two_mul_sum_pos_of_sum_eq_zero {s : Multiset ℝ} (hs : s.sum = 0) :
    (s.map abs).sum = 2 * (s.filter (0 < ·)).sum := by
  have hdecomp : s = s.filter (0 < ·) + s.filter (fun x ↦ ¬ 0 < x) :=
    (Multiset.filter_add_not (0 < ·) s).symm
  have hsum_parts : (s.filter (0 < ·)).sum + (s.filter (fun x ↦ ¬ 0 < x)).sum = 0 := by
    rw [← Multiset.sum_add, ← hdecomp, hs]
  have hpos_abs : (s.filter (0 < ·)).map abs = s.filter (0 < ·) :=
    (Multiset.map_congr rfl fun x hx ↦ abs_of_pos (Multiset.mem_filter.mp hx).2).trans
      (Multiset.map_id' _)
  have hneg_abs : ((s.filter (fun x ↦ ¬ 0 < x)).map abs).sum =
      - (s.filter (fun x ↦ ¬ 0 < x)).sum := by
    have hcongr : (s.filter (fun x ↦ ¬ 0 < x)).map abs =
        (s.filter (fun x ↦ ¬ 0 < x)).map Neg.neg :=
      Multiset.map_congr rfl fun x hx ↦ abs_of_nonpos (not_lt.mp (Multiset.mem_filter.mp hx).2)
    rw [hcongr]
    induction (s.filter (fun x ↦ ¬ 0 < x)) using Multiset.induction_on with
    | empty => simp
    | cons a t ih => simp [ih, add_comm]
  conv_lhs => rw [hdecomp]
  rw [Multiset.map_add, Multiset.sum_add, hpos_abs, hneg_abs]; linarith

/-- Positive-deviation formula for digraph energy:
$E(D_S) = 2 \sum_{\mathrm{Re}(\lambda_i) > \sigma / n} (\mathrm{Re}(\lambda_i) - \sigma / n)$. -/
theorem energy_eq_two_mul_sum_pos [Fintype V] (D : Digraph V) :
    energy D =
      2 * (((eigenvaluesC D).filter fun z ↦
        (D.loopCount : ℝ) / (Fintype.card V : ℝ) < z.re).map fun z ↦
          z.re - (D.loopCount : ℝ) / (Fintype.card V : ℝ)).sum := by
  rcases isEmpty_or_nonempty V with hV | hV
  · have he : eigenvaluesC D = 0 :=
      Multiset.card_eq_zero.mp (by simp [card_eigenvaluesC, Fintype.card_eq_zero])
    rw [energy_def, he]; simp
  · let c : ℝ := (D.loopCount : ℝ) / (Fintype.card V : ℝ)
    let s : Multiset ℝ := (eigenvaluesC D).map fun z ↦ z.re - c
    have hs_eq : s = ((eigenvaluesC D).map Complex.re).map (· - c) := by
      simp [s, Multiset.map_map]
    have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum0 : s.sum = 0 := by
      rw [hs_eq, sum_map_sub_const, sum_re_eigenvaluesC_eq_loopCount, Multiset.card_map,
        card_eigenvaluesC, mul_div_cancel₀ _ hcard, sub_self]
    have habs : energy D = (s.map abs).sum := by rw [energy_def]; simp [s, c, Multiset.map_map]
    have hfilt : s.filter (0 < ·) =
        ((eigenvaluesC D).filter fun z ↦ c < z.re).map fun z ↦ z.re - c := by
      rw [Multiset.filter_map]; congr 1; ext z; simp [sub_pos]
    rw [habs, sum_abs_eq_two_mul_sum_pos_of_sum_eq_zero hsum0, hfilt]

end PositiveDeviation

/-! ### 4. Real and Imaginary Quadratic Moment Identities and Bounds -/

section RealImagBounds

variable {V : Type*}

private lemma sum_map_add_real {α : Type*} (s : Multiset α) (f g : α → ℝ) :
    (s.map fun x ↦ f x + g x).sum = (s.map f).sum + (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private lemma sum_map_sub_real {α : Type*} (s : Multiset α) (f g : α → ℝ) :
    (s.map fun x ↦ f x - g x).sum = (s.map f).sum - (s.map g).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; ring

private lemma norm_sq_eq_re_sq_add_im_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- Exact quadratic difference identity for real and imaginary parts of complex eigenvalues:
$\sum_{i=1}^n (\mathrm{Re}(\lambda_i)^2 - \mathrm{Im}(\lambda_i)^2) = c_2 + \sigma$. -/
theorem sum_re_sq_sub_im_sq_eq [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map fun z ↦ z.re ^ 2 - z.im ^ 2).sum =
      (twoCycleCount D : ℝ) + (D.loopCount : ℝ) := by
  have h := congrArg Complex.re (sum_sq_eigenvaluesC_eq D)
  rw [← multiset_sum_re, Multiset.map_map] at h
  simp only [Complex.add_re, Complex.natCast_re] at h
  rw [← h]; exact congrArg Multiset.sum (Multiset.map_congr rfl fun z _ ↦ by simp [sq])

/-- Schur Frobenius bound on real and imaginary parts of the eigenvalues of `D`:
$\sum_{i=1}^n (\mathrm{Re}(\lambda_i)^2 + \mathrm{Im}(\lambda_i)^2) \le m + \sigma$. -/
theorem sum_re_sq_add_im_sq_le [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map fun z ↦ z.re ^ 2 + z.im ^ 2).sum ≤
      (nonLoopArcCount D : ℝ) + (D.loopCount : ℝ) := by
  rw [Multiset.map_congr rfl fun z _ ↦ (norm_sq_eq_re_sq_add_im_sq z).symm]
  exact sum_norm_sq_eigenvaluesC_le D

/-- Equality $\sum_{i=1}^n (\mathrm{Re}(\lambda_i)^2 + \mathrm{Im}(\lambda_i)^2) = m + \sigma$
holds if and only if `D.adjMatrix ℂ` is normal. -/
theorem sum_re_sq_add_im_sq_eq_iff_isStarNormal [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map fun z ↦ z.re ^ 2 + z.im ^ 2).sum =
      (nonLoopArcCount D : ℝ) + (D.loopCount : ℝ) ↔
        IsStarNormal (D.adjMatrix ℂ) := by
  rw [Multiset.map_congr rfl fun z _ ↦ (norm_sq_eq_re_sq_add_im_sq z).symm]
  exact sum_norm_sq_eigenvaluesC_eq_iff_isStarNormal D

/-- Upper bound on the sum of squared real parts of the eigenvalues of `D`:
$\sum_{i=1}^n \mathrm{Re}(\lambda_i)^2 \le (m + c_2 + 2\sigma) / 2$. -/
theorem sum_re_sq_le [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map fun z ↦ z.re ^ 2).sum ≤
      ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) + 2 * (D.loopCount : ℝ)) / 2 := by
  have hdiff := sum_re_sq_sub_im_sq_eq D
  have hsum := sum_re_sq_add_im_sq_le D
  rw [sum_map_sub_real] at hdiff; rw [sum_map_add_real] at hsum; linarith

/-- Upper bound on the sum of squared imaginary parts of the eigenvalues of `D`:
$\sum_{i=1}^n \mathrm{Im}(\lambda_i)^2 \le (m - c_2) / 2$. -/
theorem sum_im_sq_le [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map fun z ↦ z.im ^ 2).sum ≤
      ((nonLoopArcCount D : ℝ) - (twoCycleCount D : ℝ)) / 2 := by
  have hdiff := sum_re_sq_sub_im_sq_eq D
  have hsum := sum_re_sq_add_im_sq_le D
  rw [sum_map_sub_real] at hdiff; rw [sum_map_add_real] at hsum; linarith

/-- Equality $\sum_{i=1}^n \mathrm{Re}(\lambda_i)^2 = (m + c_2 + 2\sigma) / 2$ holds if and only
if `D.adjMatrix ℂ` is normal. -/
theorem sum_re_sq_eq_iff_isStarNormal [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map fun z ↦ z.re ^ 2).sum =
      ((nonLoopArcCount D : ℝ) + (twoCycleCount D : ℝ) + 2 * (D.loopCount : ℝ)) / 2 ↔
        IsStarNormal (D.adjMatrix ℂ) := by
  rw [← sum_re_sq_add_im_sq_eq_iff_isStarNormal D]
  have hdiff := sum_re_sq_sub_im_sq_eq D
  rw [sum_map_sub_real] at hdiff; rw [sum_map_add_real]
  constructor <;> intro h <;> linarith

/-- Equality $\sum_{i=1}^n \mathrm{Im}(\lambda_i)^2 = (m - c_2) / 2$ holds if and only if
`D.adjMatrix ℂ` is normal. -/
theorem sum_im_sq_eq_iff_isStarNormal [Fintype V] (D : Digraph V) :
    ((eigenvaluesC D).map fun z ↦ z.im ^ 2).sum =
      ((nonLoopArcCount D : ℝ) - (twoCycleCount D : ℝ)) / 2 ↔
        IsStarNormal (D.adjMatrix ℂ) := by
  rw [← sum_re_sq_add_im_sq_eq_iff_isStarNormal D]
  have hdiff := sum_re_sq_sub_im_sq_eq D
  rw [sum_map_sub_real] at hdiff; rw [sum_map_add_real]
  constructor <;> intro h <;> linarith

end RealImagBounds

/-! ### 5. Zero-Energy Characterization -/

section ZeroEnergy

variable {V : Type*}

private lemma forall_eq_zero_of_sum_eq_zero_of_nonneg {s : Multiset ℝ}
    (hnn : ∀ x ∈ s, 0 ≤ x) (hsum : s.sum = 0) : ∀ x ∈ s, x = 0 := by
  induction s using Multiset.induction_on with
  | empty => intro _ hx; exact absurd hx (Multiset.notMem_zero _)
  | cons a t ih =>
    rw [Multiset.sum_cons] at hsum
    have ha0 : 0 ≤ a := hnn a (Multiset.mem_cons_self a t)
    have ht_nn : ∀ x ∈ t, 0 ≤ x := fun x hx ↦ hnn x (Multiset.mem_cons_of_mem hx)
    have ht0 : 0 ≤ t.sum := Multiset.sum_nonneg ht_nn
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hxt
    · linarith
    · exact ih ht_nn (by linarith) x hxt

private lemma exists_pow_pos_of_transGen_adj [Fintype V] [DecidableEq V] {E : Digraph V}
    {u w : V} (h : TransGen E.Adj u w) :
    ∃ k : ℕ, 1 ≤ k ∧ 1 ≤ ((E.adjMatrix ℕ) ^ k) u w := by
  classical
  induction h with
  | single huw => exact ⟨1, le_rfl, by simp [pow_one, Digraph.adjMatrix_apply, huw]⟩
  | @tail x y _ hxy ih =>
    obtain ⟨k, _, hkx⟩ := ih
    refine ⟨k + 1, by omega, ?_⟩
    rw [pow_add, pow_one, Matrix.mul_apply]
    have hle : ((E.adjMatrix ℕ) ^ k) u x * E.adjMatrix ℕ x y ≤
        ∑ z : V, ((E.adjMatrix ℕ) ^ k) u z * E.adjMatrix ℕ z y :=
      Finset.single_le_sum (f := fun z ↦ ((E.adjMatrix ℕ) ^ k) u z * E.adjMatrix ℕ z y)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ x)
    have hxy1 : E.adjMatrix ℕ x y = 1 := by simp [Digraph.adjMatrix_apply, hxy]
    rw [hxy1, mul_one] at hle; exact hkx.trans hle

private lemma isAcyclic_of_forall_eigenvaluesC_eq_zero [Fintype V] {E : Digraph V}
    (hz : ∀ z ∈ eigenvaluesC E, z = 0) : E.IsAcyclic := by
  classical
  rw [Digraph.isAcyclic_iff]
  intro v hvv
  obtain ⟨k, hk1, hkv⟩ := exists_pow_pos_of_transGen_adj hvv
  have htr_pos : 1 ≤ ((E.adjMatrix ℕ) ^ k).trace := by
    rw [Matrix.trace]
    have hle : ((E.adjMatrix ℕ) ^ k) v v ≤ ∑ u : V, ((E.adjMatrix ℕ) ^ k) u u :=
      Finset.single_le_sum (f := fun u ↦ ((E.adjMatrix ℕ) ^ k) u u)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
    simpa [Matrix.diag_apply] using hkv.trans hle
  have hmap (m : ℕ) : ((E.adjMatrix ℕ) ^ m).map (Nat.cast : ℕ → ℂ) = (E.adjMatrix ℂ) ^ m := by
    induction m with
    | zero => ext i j; simp [Matrix.one_apply]
    | succ d ih =>
      rw [pow_succ, pow_succ, ← ih]; ext i j; simp [Matrix.mul_apply, Digraph.adjMatrix_apply]
  have htr_cast : ((E.adjMatrix ℂ) ^ k).trace = ((((E.adjMatrix ℕ) ^ k).trace : ℕ) : ℂ) := by
    rw [← hmap k]; simp [Matrix.trace, Matrix.diag_apply]
  have htr_zero : ((E.adjMatrix ℂ) ^ k).trace = 0 := by
    have hmap0 : (eigenvaluesC E).map (· ^ k) = (eigenvaluesC E).map (fun _ ↦ (0 : ℂ)) :=
      Multiset.map_congr rfl fun z hmem ↦ by rw [hz z hmem, zero_pow (by omega)]
    rw [trace_adjMatrix_pow_eq_sum_eigenvaluesC_pow E k, hmap0]; simp
  rw [htr_zero] at htr_cast
  have hnat0 : ((E.adjMatrix ℕ) ^ k).trace = 0 := Nat.cast_eq_zero.mp htr_cast.symm
  omega

/-- Every complex eigenvalue of an acyclic finite digraph is `0`, so `eigenvaluesC E` consists of
`Fintype.card V` copies of `0`. -/
theorem eigenvaluesC_eq_replicate_zero_of_isAcyclic [Fintype V] {E : Digraph V}
    (h : E.IsAcyclic) :
    eigenvaluesC E = Multiset.replicate (Fintype.card V) 0 := by
  classical
  let _ : Fintype E.SCC := Fintype.ofFinite E.SCC
  refine Multiset.eq_replicate.mpr ⟨card_eigenvaluesC E, fun z hz ↦ ?_⟩
  rw [eigenvaluesC_eq_sum_scc E, Multiset.mem_sum] at hz
  obtain ⟨C, -, hzC⟩ := hz
  have hadj0 : (E.induce (C.finset : Set V)).adjMatrix ℂ = 0 := by
    ext u v
    simp only [Matrix.zero_apply, Digraph.adjMatrix_apply, Digraph.induce_adj]
    have huv : E.toSCC u.1 = E.toSCC v.1 :=
      (Digraph.SCC.mem_finset.mp u.2).trans (Digraph.SCC.mem_finset.mp v.2).symm
    have ⟨h1, h2⟩ := Digraph.toSCC_eq_iff.mp huv
    rw [h.eq_of_reflTransGen h1 h2]; simp [h.isLoopless v.1]
  have hspec := (mem_eigenvaluesC_iff_mem_spectrum _ z).mp hzC
  rw [hadj0, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hspec
  obtain ⟨x, hx0, hzx⟩ := hspec
  rw [Matrix.zero_mulVec] at hzx
  exact (smul_eq_zero.mp hzx.symm).resolve_right hx0

/-- The energy of a digraph with self-loops vanishes if and only if the digraph is acyclic (has no
directed cycle of length at least `2`) and either has no self-loops (`D.loopCount = 0`) or has
a self-loop at every vertex (`D.loopCount = Fintype.card V`). -/
theorem energy_eq_zero_iff_isAcyclicWithLoops [Fintype V] (D : Digraph V) :
    energy D = 0 ↔
      IsAcyclicWithLoops D ∧ (D.loopCount = 0 ∨ D.loopCount = Fintype.card V) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · have he : eigenvaluesC D = 0 :=
      Multiset.card_eq_zero.mp (by simp [card_eigenvaluesC, Fintype.card_eq_zero])
    have hE0 : energy D = 0 := by simp [energy_def, he]
    have hacyc : IsAcyclicWithLoops D :=
      isAcyclicWithLoops_iff.mpr (Digraph.isAcyclic_of_isEmpty _)
    have hσ0 : D.loopCount = 0 := by
      have hle := D.loopCount_le_card; rw [Fintype.card_eq_zero] at hle; omega
    exact ⟨fun _ ↦ ⟨hacyc, Or.inl hσ0⟩, fun _ ↦ hE0⟩
  · constructor
    · intro hE
      let c : ℝ := (D.loopCount : ℝ) / (Fintype.card V : ℝ)
      have hall_abs : ∀ x ∈ (eigenvaluesC D).map (fun z ↦ |z.re - c|), x = 0 := by
        refine forall_eq_zero_of_sum_eq_zero_of_nonneg (fun x hx ↦ ?_)
          (by simpa [energy_def, c] using hE)
        obtain ⟨_, -, rfl⟩ := Multiset.mem_map.mp hx; exact abs_nonneg _
      have hall_re : ∀ z ∈ eigenvaluesC D, z.re = c := fun z hz ↦
        sub_eq_zero.mp (abs_eq_zero.mp (hall_abs _ (Multiset.mem_map_of_mem _ hz)))
      have hρ_mem : (spectralRadius D : ℂ) ∈ eigenvaluesC D := spectralRadius_mem_eigenvaluesC D
      have hρ_eq : spectralRadius D = c := by simpa using hall_re (spectralRadius D : ℂ) hρ_mem
      have hall_eq : ∀ z ∈ eigenvaluesC D, z = (c : ℂ) := by
        intro z hz
        have hre : z.re = c := hall_re z hz
        have hnorm : ‖z‖ ≤ c := hρ_eq ▸ norm_le_spectralRadius_of_mem_eigenvaluesC hz
        have hsq : z.re ^ 2 + z.im ^ 2 ≤ c ^ 2 := by
          rw [← norm_sq_eq_re_sq_add_im_sq]
          exact sq_le_sq.mpr (by rwa [abs_of_nonneg (norm_nonneg z),
            abs_of_nonneg (hρ_eq ▸ spectralRadius_nonneg D)])
        rw [hre] at hsq
        have him : z.im = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg z.im))
        exact Complex.ext (by simpa using hre) (by simpa using him)
      have hevalC : ((D.adjMatrix ℂ).charpoly).eval (c : ℂ) = 0 :=
        (mem_eigenvaluesC_iff_eval_charpoly_eq_zero D (c : ℂ)).mp (hρ_eq ▸ hρ_mem)
      let p : ℤ[X] := (D.adjMatrix ℤ).charpoly
      have hp_mapR : p.map (algebraMap ℤ ℝ) = (D.adjMatrix ℝ).charpoly := by
        have hm := D.map_adjMatrix (algebraMap ℤ ℝ) (map_zero _) (map_one _)
        change ((D.adjMatrix ℤ).charpoly).map (algebraMap ℤ ℝ) = (D.adjMatrix ℝ).charpoly
        rw [← hm, Matrix.charpoly_map]
      have hp_mapC :
          (D.adjMatrix ℝ).charpoly.map (algebraMap ℝ ℂ) = (D.adjMatrix ℂ).charpoly := by
        rw [← D.map_adjMatrix (algebraMap ℝ ℂ) (map_zero _) (map_one _), Matrix.charpoly_map]
      have hrootR : (p.map (algebraMap ℤ ℝ)).IsRoot c := by
        rw [Polynomial.IsRoot.def, hp_mapR]
        have hcastC : (((D.adjMatrix ℝ).charpoly.eval c : ℝ) : ℂ) =
            ((D.adjMatrix ℂ).charpoly).eval (c : ℂ) := by
          rw [← hp_mapC]; exact (Polynomial.eval_map_apply (algebraMap ℝ ℂ) c).symm
        exact Complex.ofReal_eq_zero.mp (hcastC.trans hevalC)
      let q : ℚ := (D.loopCount : ℚ) / (Fintype.card V : ℚ)
      have hqc : (q : ℝ) = c := by simp [q, c]
      rw [← hqc] at hrootR
      obtain ⟨k, hk⟩ := exists_int_eq_of_isRoot_monic_real (Matrix.charpoly_monic _) hrootR
      have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hq1 : q ≤ 1 := (div_le_one (Nat.cast_pos.mpr Fintype.card_pos)).mpr
        (by exact_mod_cast D.loopCount_le_card)
      rw [hk] at hq0 hq1
      have hk0 : 0 ≤ k := by exact_mod_cast hq0
      have hk1 : k ≤ 1 := by exact_mod_cast hq1
      have hcardQ : (Fintype.card V : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hcardR : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hloop : D.loopCount = 0 ∨ D.loopCount = Fintype.card V := by
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · left
          have hd : (D.loopCount : ℚ) / (Fintype.card V : ℚ) = 0 := by simpa [q] using hk
          exact Nat.cast_eq_zero.mp ((div_eq_zero_iff.mp hd).resolve_right hcardQ)
        · right
          have hd : (D.loopCount : ℚ) / (Fintype.card V : ℚ) = 1 := by simpa [q] using hk
          exact_mod_cast (div_eq_one_iff_eq hcardQ).mp hd
      refine ⟨isAcyclicWithLoops_iff.mpr (isAcyclic_of_forall_eigenvaluesC_eq_zero ?_), hloop⟩
      rcases hloop with h0 | hfull
      · intro z hz
        rw [loopless_eq_self_of_isLoopless ((loopCount_eq_zero_iff_isLoopless D).mp h0)] at hz
        simpa [c, h0] using hall_eq z hz
      · intro z hz
        have hmem1 : z + 1 ∈ eigenvaluesC D := by
          rw [eigenvaluesC_eq_map_add_one_of_loopCount_eq_card hfull]
          exact Multiset.mem_map_of_mem _ hz
        have hz1 : z + 1 = 1 := by simpa [c, hfull, div_self hcardR] using hall_eq (z + 1) hmem1
        calc z = z + 1 - 1 := by ring
          _ = 0 := by rw [hz1]; ring
    · rintro ⟨hacyc, hloop⟩
      rw [energy_eq_looplessEnergy_of_zero_or_full D hloop, looplessEnergy_def,
        eigenvaluesC_eq_replicate_zero_of_isAcyclic (isAcyclicWithLoops_iff.mp hacyc)]; simp

end ZeroEnergy

end Papers.arxiv_2508_07004
