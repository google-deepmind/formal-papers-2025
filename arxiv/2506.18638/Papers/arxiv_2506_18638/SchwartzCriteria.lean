module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaibo Tang, "A Selection of Distributions
   and Their Fourier Transforms with Applications in Magnetic Resonance Imaging",
   arXiv:2506.18638, https://arxiv.org/abs/2506.18638. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Schwartz Seminorms, Continuity Criterion, and 1D Equivalence Bridge

This module formalizes Section 1 of Kaibo Tang's note on distributions and Fourier transforms
in magnetic resonance imaging:

1. **Definition 1.1 (Schwartz seminorms and topology)**: the multi-index coordinate partial
   derivative operator `multiPartialDeriv`, the countable family `schwartzSeminormQ n N` on
   `𝓢(EuclideanSpace ℝ (Fin n), ℂ)` defined faithfully by
   $$q_N(f) = \sup_{x \in \mathbb{R}^n,\, |\alpha| \le N} (1 + \|x\|)^N \|\partial^\alpha f(x)\|,$$
   its comparison with Mathlib's `SchwartzMap.seminorm`, and the proof
   (`withSeminorms_schwartzSeminormQ`) that `{q_N : N ∈ ℕ}` induces the standard Fréchet topology
   of `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`.
2. **Definition 1.2 & Continuity Criterion (Proposition 1.3)**:
   `continuous_linearMap_iff_exists_seminormQ`, characterizing continuous linear functionals
   `u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ` by a single seminorm estimate
   `‖u φ‖ ≤ C * schwartzSeminormQ n N φ`, together with the constructor
   `temperedDistributionOfBound` producing an element of `𝓢'(EuclideanSpace ℝ (Fin n), ℂ)`.
3. **Integrable Functions as Tempered Distributions (Corollary 1.4)**:
   `lpToTemperedDistribution` embedding `L¹(ℝⁿ; ℂ)` into `𝓢'(EuclideanSpace ℝ (Fin n), ℂ)` with
   the explicit `N = 1`, `C₁ = ‖f‖_{L¹}` seminorm bound `lpToTemperedDistribution_bound`.
4. **One-Dimensional Equivalence Bridge**: isometric identification `realEquivRn1` between `ℝ`
   and `EuclideanSpace ℝ (Fin 1)` lifting to `schwartzRealEquiv` on `𝓢` and `temperedRealEquiv`
   on `𝓢'`.

All declarations are proved under standard Lean axioms.
-/

open scoped SchwartzMap NNReal
open MeasureTheory

namespace Papers.arxiv_2506_18638

public section

/-! ### Multi-index Coordinate Partial Derivatives and `iteratedFDeriv` Comparisons -/

private noncomputable def coordDeriv {n : ℕ} (i : Fin n)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

private theorem contDiff_coordDeriv {n : ℕ} (i : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (coordDeriv i g) :=
  (hg.fderiv_right (by simp)).clm_apply contDiff_const

private theorem coordDeriv_zero {n : ℕ} (i : Fin n) :
    coordDeriv i (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  ext x
  simp [coordDeriv]

private theorem coordDeriv_add {n : ℕ} (i : Fin n)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    coordDeriv i (f + g) = coordDeriv i f + coordDeriv i g := by
  ext x
  simp only [coordDeriv, Pi.add_apply]
  rw [fderiv_add ((hf.differentiable (by simp)) x) ((hg.differentiable (by simp)) x)]
  rfl

private theorem coordDeriv_smul {n : ℕ} (i : Fin n) (c : ℂ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    coordDeriv i (c • f) = c • coordDeriv i f := by
  ext x
  simp only [coordDeriv, Pi.smul_apply]
  rw [fderiv_const_smul ((hf.differentiable (by simp)) x) c]
  rfl

private theorem coordDeriv_comm {n : ℕ} (i j : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    coordDeriv i (coordDeriv j g) = coordDeriv j (coordDeriv i g) := by
  ext x
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ g) x :=
    ((hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) x
  have h1 : coordDeriv i (coordDeriv j g) x =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    change fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) = _
    rw [fderiv_clm_apply hfderiv (differentiableAt_const _)]
    simp
  have h2 : coordDeriv j (coordDeriv i g) x =
      fderiv ℝ (fderiv ℝ g) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    change fderiv ℝ (fun y => fderiv ℝ g y (EuclideanSpace.single i 1)) x
      (EuclideanSpace.single j 1) = _
    rw [fderiv_clm_apply hfderiv (differentiableAt_const _)]
    simp
  have hsymm : IsSymmSndFDerivAt ℝ g x :=
    (hg.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
  rw [h1, h2, hsymm.eq]

private theorem contDiff_iterate_coordDeriv {n : ℕ} (i : Fin n) (m : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) ((coordDeriv i)^[m] g) := by
  induction m generalizing g with
  | zero => exact hg
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_coordDeriv i (ih hg)

private theorem iterate_coordDeriv_zero {n : ℕ} (i : Fin n) (m : ℕ) :
    (coordDeriv i)^[m] (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, coordDeriv_zero]

private theorem iterate_coordDeriv_add {n : ℕ} (i : Fin n) (m : ℕ)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    (coordDeriv i)^[m] (f + g) = (coordDeriv i)^[m] f + (coordDeriv i)^[m] g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih]
    exact coordDeriv_add i (contDiff_iterate_coordDeriv i m hf)
      (contDiff_iterate_coordDeriv i m hg)

private theorem iterate_coordDeriv_smul {n : ℕ} (i : Fin n) (m : ℕ) (c : ℂ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    (coordDeriv i)^[m] (c • f) = c • (coordDeriv i)^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    exact coordDeriv_smul i c (contDiff_iterate_coordDeriv i m hf)

private theorem coordDeriv_iterate_comm {n : ℕ} (i j : Fin n) (m : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    coordDeriv i ((coordDeriv j)^[m] g) = (coordDeriv j)^[m] (coordDeriv i g) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      coordDeriv_comm i j (contDiff_iterate_coordDeriv j m hg), ih]

private noncomputable def foldPartial {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  l.foldr (fun i acc => (coordDeriv i)^[α i] acc) g

private theorem contDiff_foldPartial {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (foldPartial l α g) := by
  induction l with
  | nil => exact hg
  | cons i l ih =>
    simpa [foldPartial] using contDiff_iterate_coordDeriv i (α i) ih

private theorem foldPartial_zero_index {n : ℕ} (l : List (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    foldPartial l 0 g = g := by
  induction l with
  | nil => rfl
  | cons i l ih => simp [foldPartial]

private theorem foldPartial_zero_fun {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ) :
    foldPartial l α (0 : EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (coordDeriv i)^[α i] (foldPartial l α 0) = 0
    rw [ih, iterate_coordDeriv_zero]

private theorem foldPartial_add {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    foldPartial l α (f + g) = foldPartial l α f + foldPartial l α g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [foldPartial, List.foldr_cons] at ih ⊢
    rw [ih]
    exact iterate_coordDeriv_add i (α i)
      (contDiff_foldPartial l α hf) (contDiff_foldPartial l α hg)

private theorem foldPartial_smul {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ) (c : ℂ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    foldPartial l α (c • f) = c • foldPartial l α f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [foldPartial, List.foldr_cons] at ih ⊢
    rw [ih]
    exact iterate_coordDeriv_smul i (α i) c (contDiff_foldPartial l α hf)

private theorem coordDeriv_foldPartial_comm {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    (i₀ : Fin n) {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    coordDeriv i₀ (foldPartial l α g) = foldPartial l α (coordDeriv i₀ g) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change coordDeriv i₀ ((coordDeriv i)^[α i] (foldPartial l α g)) =
      (coordDeriv i)^[α i] (foldPartial l α (coordDeriv i₀ g))
    rw [coordDeriv_iterate_comm i₀ i (α i) (contDiff_foldPartial l α hg), ih]

private theorem foldPartial_congr_of_not_mem {n : ℕ} (l : List (Fin n))
    (α β : Fin n → ℕ) (h : ∀ i ∈ l, α i = β i)
    (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    foldPartial l α g = foldPartial l β g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change (coordDeriv i)^[α i] (foldPartial l α g) =
      (coordDeriv i)^[β i] (foldPartial l β g)
    rw [h i (List.mem_cons_self),
      ih (fun j hj => h j (List.mem_cons_of_mem i hj))]

private theorem foldPartial_update_succ {n : ℕ} (l : List (Fin n)) (hnd : l.Nodup)
    (α : Fin n → ℕ) {i₀ : Fin n} (hi₀ : i₀ ∈ l)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    foldPartial l (Function.update α i₀ (α i₀ + 1)) g =
      foldPartial l α (coordDeriv i₀ g) := by
  induction l with
  | nil => cases hi₀
  | cons i l ih =>
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hi₀ with rfl | hi₀_mem
    · change (coordDeriv i₀)^[Function.update α i₀ (α i₀ + 1) i₀]
          (foldPartial l (Function.update α i₀ (α i₀ + 1)) g) =
        (coordDeriv i₀)^[α i₀] (foldPartial l α (coordDeriv i₀ g))
      rw [Function.update_self,
        foldPartial_congr_of_not_mem l (Function.update α i₀ (α i₀ + 1)) α
          (fun j hj => Function.update_of_ne (fun (h : j = i₀) => hnd.1 (h ▸ hj)) _ _),
        Function.iterate_succ_apply, coordDeriv_foldPartial_comm l α i₀ hg]
    · have hne : i ≠ i₀ := fun h => hnd.1 (h ▸ hi₀_mem)
      change (coordDeriv i)^[Function.update α i₀ (α i₀ + 1) i]
          (foldPartial l (Function.update α i₀ (α i₀ + 1)) g) =
        (coordDeriv i)^[α i] (foldPartial l α (coordDeriv i₀ g))
      rw [Function.update_of_ne hne, ih hnd.2 hi₀_mem]

private theorem norm_iteratedFDeriv_coordDeriv_le {n : ℕ} (i : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (coordDeriv i g) x‖ ≤ ‖iteratedFDeriv ℝ (k + 1) g x‖ := by
  have hf' : ContDiff ℝ (↑(⊤ : ℕ∞)) (fderiv ℝ g) := hg.fderiv_right (by simp)
  have h1 : ‖iteratedFDeriv ℝ k (coordDeriv i g) x‖ ≤
      ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ * ‖iteratedFDeriv ℝ k (fderiv ℝ g) x‖ :=
    norm_iteratedFDeriv_clm_apply_const (N := ↑(⊤ : ℕ∞)) hf'.contDiffAt (by simp)
  have hsingle : ‖EuclideanSpace.single (𝕜 := ℝ) i (1 : ℝ)‖ = 1 := by simp
  have h2 : ‖iteratedFDeriv ℝ (k + 1) g x‖ = ‖iteratedFDeriv ℝ k (fderiv ℝ g) x‖ := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
  rw [hsingle, one_mul] at h1
  exact h1.trans_eq h2.symm

private theorem norm_iteratedFDeriv_iterate_coordDeriv_le {n : ℕ} (i : Fin n) (m : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k ((coordDeriv i)^[m] g) x‖ ≤ ‖iteratedFDeriv ℝ (k + m) g x‖ := by
  induction m generalizing g k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ← Nat.add_assoc, Nat.add_right_comm k m 1]
    exact (norm_iteratedFDeriv_coordDeriv_le i
      (contDiff_iterate_coordDeriv i m hg) k x).trans (ih hg (k + 1))

private theorem norm_iteratedFDeriv_foldPartial_le {n : ℕ} (l : List (Fin n)) (α : Fin n → ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ k (foldPartial l α g) x‖ ≤
      ‖iteratedFDeriv ℝ (k + (l.map α).sum) g x‖ := by
  induction l generalizing k with
  | nil =>
    simp only [foldPartial, List.foldr_nil]
    exact le_rfl
  | cons i l ih =>
    simp only [foldPartial, List.foldr_cons]
    have hsum : k + α i + (l.map α).sum = k + ((i :: l).map α).sum := by
      simp [Nat.add_assoc]
    rw [← hsum]
    exact (norm_iteratedFDeriv_iterate_coordDeriv_le i (α i)
      (contDiff_foldPartial l α hg) k x).trans (ih (k + α i))

/-- Multi-index coordinate partial derivative `∂^α f` on `EuclideanSpace ℝ (Fin n)`, obtained by
iterating `fderiv ℝ` along the standard basis vectors `EuclideanSpace.single i 1`. -/
noncomputable def multiPartialDeriv {n : ℕ} (α : Fin n → ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : EuclideanSpace ℝ (Fin n) → ℂ :=
  foldPartial (List.finRange n) α f

private theorem multiPartialDeriv_zero_index {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    multiPartialDeriv 0 f x = f x := by
  rw [multiPartialDeriv, foldPartial_zero_index]

private theorem multiPartialDeriv_zero_fun {n : ℕ} (α : Fin n → ℕ)
    (x : EuclideanSpace ℝ (Fin n)) :
    multiPartialDeriv α (0 : EuclideanSpace ℝ (Fin n) → ℂ) x = 0 := by
  rw [multiPartialDeriv, foldPartial_zero_fun]
  rfl

private theorem multiPartialDeriv_add {n : ℕ} (α : Fin n → ℕ)
    {f g : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (x : EuclideanSpace ℝ (Fin n)) :
    multiPartialDeriv α (f + g) x = multiPartialDeriv α f x + multiPartialDeriv α g x := by
  rw [multiPartialDeriv, foldPartial_add _ α hf hg]
  rfl

private theorem multiPartialDeriv_smul {n : ℕ} (α : Fin n → ℕ) (c : ℂ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (x : EuclideanSpace ℝ (Fin n)) :
    multiPartialDeriv α (c • f) x = c • multiPartialDeriv α f x := by
  rw [multiPartialDeriv, foldPartial_smul _ α c hf]
  rfl

private theorem multiPartialDeriv_update_succ {n : ℕ} (α : Fin n → ℕ) (i₀ : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) :
    multiPartialDeriv (Function.update α i₀ (α i₀ + 1)) g =
      multiPartialDeriv α (coordDeriv i₀ g) :=
  foldPartial_update_succ (List.finRange n) (List.nodup_finRange n) α
    (List.mem_finRange i₀) hg

/-- Pointwise norm bound `‖∂^α f(x)‖ ≤ ‖D^{|α|} f(x)‖` comparing multi-index coordinate partial
derivatives with the total Fréchet derivative of order `|α| = ∑ i, α i`. -/
theorem norm_multiPartialDeriv_le_iteratedFDeriv {n : ℕ} (α : Fin n → ℕ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖multiPartialDeriv α f x‖ ≤ ‖iteratedFDeriv ℝ (∑ i, α i) f x‖ := by
  have hsum : ((List.finRange n).map α).sum = ∑ i : Fin n, α i := by
    rw [← List.ofFn_eq_map, Fin.sum_ofFn]
  have h0 := norm_iteratedFDeriv_foldPartial_le (List.finRange n) α hf 0 x
  rwa [norm_iteratedFDeriv_zero, zero_add, hsum] at h0

private noncomputable def tupleCounts {n m : ℕ} (σ : Fin m → Fin n) : Fin n → ℕ :=
  fun i => (Finset.univ.filter fun j : Fin m => σ j = i).card

private theorem sum_tupleCounts {n m : ℕ} (σ : Fin m → Fin n) :
    ∑ i : Fin n, tupleCounts σ i = m := by
  classical
  simp only [tupleCounts]
  rw [← Finset.card_biUnion]
  · have huniv : (Finset.univ : Finset (Fin n)).biUnion
        (fun i => Finset.univ.filter fun j : Fin m => σ j = i) = Finset.univ := by
      ext j
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    exact hij (hk1.symm.trans hk2)

private theorem tupleCounts_snoc {n m : ℕ} (σ : Fin (m + 1) → Fin n) :
    tupleCounts σ =
      Function.update (tupleCounts (fun j : Fin m => σ j.castSucc)) (σ (Fin.last m))
        (tupleCounts (fun j : Fin m => σ j.castSucc) (σ (Fin.last m)) + 1) := by
  classical
  ext i
  simp only [tupleCounts, Function.update_apply]
  have hcard : ∀ (P : Fin (m + 1) → Prop) [DecidablePred P],
      (Finset.univ.filter P).card =
        (Finset.univ.filter fun j : Fin m => P j.castSucc).card +
          (if P (Fin.last m) then 1 else 0) := by
    intro P _
    simp only [Finset.card_filter, Fin.sum_univ_castSucc]
  rw [hcard (fun j => σ j = i)]
  by_cases hi : i = σ (Fin.last m)
  · subst hi
    simp
  · have hne : σ (Fin.last m) ≠ i := Ne.symm hi
    simp [hi, hne]

private theorem iteratedFDeriv_coordDeriv_apply {n : ℕ} (i : Fin n)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g) (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (w : Fin k → EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ k (coordDeriv i g) x w =
      iteratedFDeriv ℝ k (fderiv ℝ g) x w (EuclideanSpace.single i 1) := by
  have hf' : ContDiffAt ℝ k (fderiv ℝ g) x := (hg.fderiv_right (by simp)).contDiffAt
  have hcomp :
      iteratedFDeriv ℝ k
        ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)) ∘ (fderiv ℝ g)) x =
      (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k (fderiv ℝ g) x) :=
    (ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)).iteratedFDeriv_comp_left hf' le_rfl
  change iteratedFDeriv ℝ k
    ((ContinuousLinearMap.apply ℝ ℂ (EuclideanSpace.single i 1)) ∘ (fderiv ℝ g)) x w = _
  rw [hcomp]
  rfl

private theorem iteratedFDeriv_basis_eq_multiPartialDeriv {n : ℕ} :
    ∀ (m : ℕ) {g : EuclideanSpace ℝ (Fin n) → ℂ}, ContDiff ℝ (↑(⊤ : ℕ∞)) g →
      ∀ (σ : Fin m → Fin n) (x : EuclideanSpace ℝ (Fin n)),
        iteratedFDeriv ℝ m g x (fun j => EuclideanSpace.single (σ j) 1) =
          multiPartialDeriv (tupleCounts σ) g x
  | 0, g, _, σ, x => by
    have h0 : tupleCounts σ = 0 := by
      ext i
      simp [tupleCounts]
    rw [iteratedFDeriv_zero_apply, h0, multiPartialDeriv_zero_index]
  | m + 1, g, hg, σ, x => by
    rw [iteratedFDeriv_succ_apply_right]
    have hinit : Fin.init (fun j : Fin (m + 1) => EuclideanSpace.single (σ j) (1 : ℝ)) =
        fun j : Fin m => EuclideanSpace.single (σ j.castSucc) (1 : ℝ) := rfl
    rw [hinit]
    change iteratedFDeriv ℝ m (fderiv ℝ g) x
        (fun j : Fin m => EuclideanSpace.single (σ j.castSucc) 1)
        (EuclideanSpace.single (σ (Fin.last m)) 1) =
      multiPartialDeriv (tupleCounts σ) g x
    rw [← iteratedFDeriv_coordDeriv_apply (σ (Fin.last m)) hg m x,
      iteratedFDeriv_basis_eq_multiPartialDeriv m
        (contDiff_coordDeriv (σ (Fin.last m)) hg),
      tupleCounts_snoc σ, multiPartialDeriv_update_succ _ _ hg]

private theorem norm_iteratedFDeriv_le_of_multiPartialDeriv {n : ℕ} (m : ℕ)
    {g : EuclideanSpace ℝ (Fin n) → ℂ} (hg : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (x : EuclideanSpace ℝ (Fin n)) {M : ℝ} (hMp : 0 ≤ M)
    (hM : ∀ α : Fin n → ℕ, ∑ i, α i = m → ‖multiPartialDeriv α g x‖ ≤ M) :
    ‖iteratedFDeriv ℝ m g x‖ ≤ (n : ℝ) ^ m * M := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  have hv_expand : v = fun j : Fin m => ∑ i : Fin n, v j i • EuclideanSpace.single i (1 : ℝ) := by
    ext j k
    simp [Pi.single_apply]
  have hsum :
      iteratedFDeriv ℝ m g x v =
        ∑ σ : Fin m → Fin n,
          (∏ j : Fin m, v j (σ j)) •
            iteratedFDeriv ℝ m g x (fun j => EuclideanSpace.single (σ j) 1) := by
    conv_lhs => rw [hv_expand]
    change (iteratedFDeriv ℝ m g x).toMultilinearMap
        (fun j : Fin m => ∑ i : Fin n, v j i • EuclideanSpace.single i (1 : ℝ)) = _
    rw [(iteratedFDeriv ℝ m g x).toMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    exact (iteratedFDeriv ℝ m g x).toMultilinearMap.map_smul_univ
      (fun j => v j (σ j)) (fun j => EuclideanSpace.single (σ j) (1 : ℝ))
  rw [hsum]
  calc
    ‖∑ σ : Fin m → Fin n,
        (∏ j : Fin m, v j (σ j)) •
          iteratedFDeriv ℝ m g x (fun j => EuclideanSpace.single (σ j) 1)‖
      ≤ ∑ σ : Fin m → Fin n,
          ‖(∏ j : Fin m, v j (σ j)) •
            iteratedFDeriv ℝ m g x (fun j => EuclideanSpace.single (σ j) 1)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _σ : Fin m → Fin n, M * ∏ j : Fin m, ‖v j‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [norm_smul, norm_prod]
        have hprod : (∏ j : Fin m, ‖v j (σ j)‖) ≤ ∏ j : Fin m, ‖v j‖ := by
          gcongr with j
          exact PiLp.norm_apply_le (v j) (σ j)
        have hderiv :
            ‖iteratedFDeriv ℝ m g x (fun j => EuclideanSpace.single (σ j) 1)‖ ≤ M := by
          rw [iteratedFDeriv_basis_eq_multiPartialDeriv m hg σ x]
          exact hM (tupleCounts σ) (sum_tupleCounts σ)
        calc
          (∏ j : Fin m, ‖v j (σ j)‖) *
              ‖iteratedFDeriv ℝ m g x (fun j => EuclideanSpace.single (σ j) 1)‖
            ≤ (∏ j : Fin m, ‖v j‖) * M :=
              mul_le_mul hprod hderiv (norm_nonneg _)
                (Finset.prod_nonneg fun j _ => norm_nonneg _)
          _ = M * ∏ j : Fin m, ‖v j‖ := mul_comm _ _
    _ = ((n : ℝ) ^ m * M) * ∏ j : Fin m, ‖v j‖ := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-! ### Section 1.1: The Family of Seminorms `q_N` on `𝓢(ℝⁿ, ℂ)` -/

private theorem schwartzSeminormQ_bounds_nonempty (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    { c : ℝ | 0 ≤ c ∧ ∀ α : Fin n → ℕ, ∑ i, α i ≤ N →
      ∀ x : EuclideanSpace ℝ (Fin n),
        (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖ ≤ c }.Nonempty := by
  let M : ℝ := 2 ^ N * (Finset.Iic (N, N)).sup (fun p => SchwartzMap.seminorm ℂ p.1 p.2) f
  refine ⟨M, mul_nonneg (by positivity) (apply_nonneg _ _), fun α hα x => ?_⟩
  calc
    (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖
      ≤ (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ (∑ i, α i) f x‖ := by
        gcongr
        exact norm_multiPartialDeriv_le_iteratedFDeriv α (f.smooth ⊤) x
    _ ≤ M := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, N)) le_rfl hα f x

private theorem schwartzSeminormQ_bounds_bddBelow (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    BddBelow { c : ℝ | 0 ≤ c ∧ ∀ α : Fin n → ℕ, ∑ i, α i ≤ N →
      ∀ x : EuclideanSpace ℝ (Fin n),
        (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖ ≤ c } :=
  ⟨0, fun _ ⟨hc, _⟩ => hc⟩

private noncomputable def schwartzSeminormQAux (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : ℝ :=
  sInf { c : ℝ | 0 ≤ c ∧ ∀ α : Fin n → ℕ, ∑ i, α i ≤ N →
    ∀ x : EuclideanSpace ℝ (Fin n),
      (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖ ≤ c }

private theorem schwartzSeminormQAux_nonneg (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) : 0 ≤ schwartzSeminormQAux n N f :=
  le_csInf (schwartzSeminormQ_bounds_nonempty n N f) fun _ ⟨hc, _⟩ => hc

private theorem le_schwartzSeminormQAux (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {α : Fin n → ℕ} (hα : ∑ i, α i ≤ N)
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖ ≤ schwartzSeminormQAux n N f :=
  le_csInf (schwartzSeminormQ_bounds_nonempty n N f) fun _ ⟨_, h⟩ => h α hα x

private theorem schwartzSeminormQAux_le_bound (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) {M : ℝ} (hMp : 0 ≤ M)
    (hM : ∀ α : Fin n → ℕ, ∑ i, α i ≤ N → ∀ x : EuclideanSpace ℝ (Fin n),
      (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖ ≤ M) :
    schwartzSeminormQAux n N f ≤ M :=
  csInf_le (schwartzSeminormQ_bounds_bddBelow n N f) ⟨hMp, hM⟩

private theorem schwartzSeminormQAux_zero (n N : ℕ) :
    schwartzSeminormQAux n N 0 = 0 :=
  le_antisymm
    (schwartzSeminormQAux_le_bound n N 0 le_rfl fun α _ x => by
      have h0 : (⇑(0 : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
          EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
        ext y
        simp
      rw [h0, multiPartialDeriv_zero_fun]
      simp)
    (schwartzSeminormQAux_nonneg n N 0)

private theorem schwartzSeminormQAux_add_le (n N : ℕ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzSeminormQAux n N (f + g) ≤
      schwartzSeminormQAux n N f + schwartzSeminormQAux n N g := by
  refine schwartzSeminormQAux_le_bound n N (f + g)
    (add_nonneg (schwartzSeminormQAux_nonneg n N f) (schwartzSeminormQAux_nonneg n N g))
    fun α hα x => ?_
  calc
    (1 + ‖x‖) ^ N * ‖multiPartialDeriv α (f + g) x‖
      ≤ (1 + ‖x‖) ^ N * (‖multiPartialDeriv α f x‖ + ‖multiPartialDeriv α g x‖) := by
        gcongr
        change ‖multiPartialDeriv α (⇑f + ⇑g) x‖ ≤ _
        rw [multiPartialDeriv_add α (f.smooth ⊤) (g.smooth ⊤) x]
        exact norm_add_le _ _
    _ = (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖ +
        (1 + ‖x‖) ^ N * ‖multiPartialDeriv α g x‖ := by ring
    _ ≤ schwartzSeminormQAux n N f + schwartzSeminormQAux n N g :=
        add_le_add (le_schwartzSeminormQAux n N f hα x) (le_schwartzSeminormQAux n N g hα x)

private theorem schwartzSeminormQAux_smul_le (n N : ℕ) (c : ℂ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzSeminormQAux n N (c • f) ≤ ‖c‖ * schwartzSeminormQAux n N f := by
  refine schwartzSeminormQAux_le_bound n N (c • f)
    (mul_nonneg (norm_nonneg c) (schwartzSeminormQAux_nonneg n N f))
    fun α hα x => ?_
  calc
    (1 + ‖x‖) ^ N * ‖multiPartialDeriv α (c • f) x‖
      = ‖c‖ * ((1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖) := by
        rw [multiPartialDeriv_smul α c (f.smooth ⊤) x, norm_smul]
        ring
    _ ≤ ‖c‖ * schwartzSeminormQAux n N f := by
        gcongr
        exact le_schwartzSeminormQAux n N f hα x

/-- The `N`-th Schwartz seminorm `q_N` on `𝓢(EuclideanSpace ℝ (Fin n), ℂ)`, defined faithfully
as `sup_{x ∈ ℝⁿ, |α| ≤ N} (1 + ‖x‖)^N * ‖∂^α f(x)‖`.

Source correspondence: Definition 1.1 (`main.tex:36-42`). -/
noncomputable def schwartzSeminormQ (n N : ℕ) :
    Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  Seminorm.ofSMulLE (schwartzSeminormQAux n N) (schwartzSeminormQAux_zero n N)
    (schwartzSeminormQAux_add_le n N) (schwartzSeminormQAux_smul_le n N)

/-- Explicit `sInf` formula for `schwartzSeminormQ n N f`. -/
theorem schwartzSeminormQ_apply (n N : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzSeminormQ n N f =
      sInf { c : ℝ | 0 ≤ c ∧ ∀ α : Fin n → ℕ, ∑ i, α i ≤ N →
        ∀ x : EuclideanSpace ℝ (Fin n),
          (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖ ≤ c } := by
  unfold schwartzSeminormQ
  rfl

/-- `schwartzSeminormQ n N f` dominates `(1 + ‖x‖)^N * ‖∂^α f(x)‖` for all multi-indices `α`
with `|α| = ∑ i, α i ≤ N` and `x ∈ ℝⁿ`. -/
theorem le_schwartzSeminormQ (n N : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {α : Fin n → ℕ} (hα : ∑ i, α i ≤ N) (x : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖ ≤ schwartzSeminormQ n N f :=
  le_schwartzSeminormQAux n N f hα x

/-- If `M ≥ 0` bounds `(1 + ‖x‖)^N * ‖∂^α f(x)‖` for all `|α| ≤ N` and `x`, then
`schwartzSeminormQ n N f ≤ M`. -/
theorem schwartzSeminormQ_le_bound (n N : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    {M : ℝ} (hMp : 0 ≤ M)
    (hM : ∀ α : Fin n → ℕ, ∑ i, α i ≤ N → ∀ x : EuclideanSpace ℝ (Fin n),
      (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖ ≤ M) :
    schwartzSeminormQ n N f ≤ M :=
  schwartzSeminormQAux_le_bound n N f hMp hM

/-- Weighted zero-order bound `(1 + ‖x‖)^N * ‖f x‖ ≤ schwartzSeminormQ n N f`. -/
theorem one_add_norm_pow_mul_norm_le_schwartzSeminormQ (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) (x : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖x‖) ^ N * ‖f x‖ ≤ schwartzSeminormQ n N f := by
  simpa [multiPartialDeriv_zero_index] using
    le_schwartzSeminormQ n N f (α := 0) (by simp) x

/-- Pointwise norm bound `‖f x‖ ≤ schwartzSeminormQ n N f`. -/
theorem norm_le_schwartzSeminormQ (n N : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖f x‖ ≤ schwartzSeminormQ n N f := by
  have h1 : (1 : ℝ) ≤ (1 + ‖x‖) ^ N :=
    one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
  calc
    ‖f x‖ = 1 * ‖f x‖ := (one_mul _).symm
    _ ≤ (1 + ‖x‖) ^ N * ‖f x‖ := by gcongr
    _ ≤ schwartzSeminormQ n N f := one_add_norm_pow_mul_norm_le_schwartzSeminormQ n N f x

/-- Monotonicity of `schwartzSeminormQ n N` in the order `N`. -/
theorem schwartzSeminormQ_mono {n N₁ N₂ : ℕ} (hN : N₁ ≤ N₂)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzSeminormQ n N₁ f ≤ schwartzSeminormQ n N₂ f := by
  refine schwartzSeminormQ_le_bound n N₁ f (apply_nonneg _ _) fun α hα x => ?_
  have hpow : (1 + ‖x‖) ^ N₁ ≤ (1 + ‖x‖) ^ N₂ :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hN
  calc
    (1 + ‖x‖) ^ N₁ * ‖multiPartialDeriv α f x‖
      ≤ (1 + ‖x‖) ^ N₂ * ‖multiPartialDeriv α f x‖ := by gcongr
    _ ≤ schwartzSeminormQ n N₂ f := le_schwartzSeminormQ n N₂ f (hα.trans hN) x

/-- Upper bound for `schwartzSeminormQ n N` in terms of Mathlib's `SchwartzMap.seminorm`. -/
theorem schwartzSeminormQ_le_sup_seminorm (n N : ℕ)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    schwartzSeminormQ n N f ≤
      2 ^ N * (Finset.Iic (N, N)).sup
        (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) f := by
  refine schwartzSeminormQ_le_bound n N f (mul_nonneg (by positivity) (apply_nonneg _ _))
    fun α hα x => ?_
  calc
    (1 + ‖x‖) ^ N * ‖multiPartialDeriv α f x‖
      ≤ (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ (∑ i, α i) f x‖ := by
        gcongr
        exact norm_multiPartialDeriv_le_iteratedFDeriv α (f.smooth ⊤) x
    _ ≤ 2 ^ N * (Finset.Iic (N, N)).sup
          (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ) f :=
        SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (N, N)) le_rfl hα f x

/-- Upper bound for Mathlib's `SchwartzMap.seminorm ℂ k m` in terms of `schwartzSeminormQ n N` when
`k ≤ N` and `m ≤ N`. -/
theorem seminorm_le_schwartzSeminormQ (n N k m : ℕ) (hk : k ≤ N) (hm : m ≤ N)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    SchwartzMap.seminorm ℂ k m f ≤ (n : ℝ) ^ m * schwartzSeminormQ n N f := by
  refine SchwartzMap.seminorm_le_bound ℂ k m f (by positivity) fun x => ?_
  have h1 : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_left zero_le_one) k
  have h2 : (1 + ‖x‖) ^ k ≤ (1 + ‖x‖) ^ N :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg x)) hk
  have hpos : 0 < (1 + ‖x‖) ^ N :=
    pow_pos (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg x)) N
  have hderiv :
      ‖iteratedFDeriv ℝ m f x‖ ≤
        (n : ℝ) ^ m * (schwartzSeminormQ n N f / (1 + ‖x‖) ^ N) := by
    refine norm_iteratedFDeriv_le_of_multiPartialDeriv m (f.smooth ⊤) x
      (div_nonneg (apply_nonneg _ _) hpos.le) fun α hα => ?_
    rw [le_div_iff₀ hpos, mul_comm]
    exact le_schwartzSeminormQ n N f (hα.le.trans hm) x
  calc
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ m f x‖
      ≤ (1 + ‖x‖) ^ N * ‖iteratedFDeriv ℝ m f x‖ := by gcongr; exact h1.trans h2
    _ ≤ (1 + ‖x‖) ^ N * ((n : ℝ) ^ m * (schwartzSeminormQ n N f / (1 + ‖x‖) ^ N)) := by
        gcongr
    _ = (n : ℝ) ^ m * schwartzSeminormQ n N f := by
        field_simp [hpos.ne']

/-- Multi-index derivative bound in terms of `schwartzSeminormQ n N` when `∑ i, α i ≤ N`. -/
theorem norm_multiPartialDeriv_le_schwartzSeminormQ {n N : ℕ} (α : Fin n → ℕ)
    (hα : ∑ i, α i ≤ N) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    (1 + ‖x‖) ^ N * ‖multiPartialDeriv α φ x‖ ≤ schwartzSeminormQ n N φ :=
  le_schwartzSeminormQ n N φ hα x

/-! ### Equivalence of Seminorm Families on `𝓢(ℝⁿ, ℂ)` -/

/-- The countable family `{q_N : N ∈ ℕ}` of Schwartz seminorms on
`𝓢(EuclideanSpace ℝ (Fin n), ℂ)`. -/
noncomputable def schwartzSeminormQFamily (n : ℕ) :
    SeminormFamily ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ) ℕ :=
  schwartzSeminormQ n

@[simp]
theorem schwartzSeminormQFamily_apply (n N : ℕ) :
    schwartzSeminormQFamily n N = schwartzSeminormQ n N := by
  unfold schwartzSeminormQFamily
  rfl

/-- The countable family `{q_N : N ∈ ℕ}` induces the exact locally convex topology on
`𝓢(EuclideanSpace ℝ (Fin n), ℂ)`.

Source correspondence: Definition 1.1 (`main.tex:36-42`). -/
theorem withSeminorms_schwartzSeminormQ (n : ℕ) :
    WithSeminorms (schwartzSeminormQFamily n) := by
  refine (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin n)) ℂ).congr ?_ ?_
  · intro N
    let C : ℝ≥0 := ⟨2 ^ N, by positivity⟩
    refine ⟨Finset.Iic (N, N), C, fun φ => ?_⟩
    change schwartzSeminormQ n N φ ≤
      (C • (Finset.Iic (N, N)).sup (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ)) φ
    rw [smul_apply, NNReal.smul_def, smul_eq_mul]
    exact schwartzSeminormQ_le_sup_seminorm n N φ
  · intro p
    let N := max p.1 p.2
    let C : ℝ≥0 := ⟨(n : ℝ) ^ p.2, by positivity⟩
    refine ⟨{N}, C, fun φ => ?_⟩
    change (schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin n)) ℂ p) φ ≤
      (C • ({N} : Finset ℕ).sup (schwartzSeminormQFamily n)) φ
    rw [SchwartzMap.schwartzSeminormFamily_apply, Finset.sup_singleton, smul_apply,
      NNReal.smul_def, smul_eq_mul, schwartzSeminormQFamily_apply]
    exact seminorm_le_schwartzSeminormQ n N p.1 p.2 (le_max_left _ _) (le_max_right _ _) φ

/-! ### Section 1.2: Continuity Criterion for Tempered Distributions -/

/-- A `ℂ`-linear functional `u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ` is continuous if and
only if there exist `N : ℕ` and `C ≥ 0` such that `‖u φ‖ ≤ C * schwartzSeminormQ n N φ` for all
`φ ∈ 𝓢(EuclideanSpace ℝ (Fin n), ℂ)`.

Source correspondence: Definition 1.2 & Proposition 1.3 (`main.tex:44-55`). -/
theorem continuous_linearMap_iff_exists_seminormQ (n : ℕ)
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ) :
    Continuous u ↔
      ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧
        ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ‖u φ‖ ≤ C * schwartzSeminormQ n N φ := by
  constructor
  · intro hu
    have hq : Continuous ((normSeminorm ℂ ℂ).comp u) := continuous_norm.comp hu
    obtain ⟨s, C, _, hC⟩ :=
      Seminorm.bound_of_continuous (withSeminorms_schwartzSeminormQ n) _ hq
    refine ⟨s.sup id, (C : ℝ), C.coe_nonneg, fun φ => ?_⟩
    have hsup : s.sup (schwartzSeminormQFamily n) ≤ schwartzSeminormQ n (s.sup id) :=
      Finset.sup_le fun k hk => schwartzSeminormQ_mono (Finset.le_sup (f := id) hk)
    calc
      ‖u φ‖ = ((normSeminorm ℂ ℂ).comp u) φ := rfl
      _ ≤ (C : ℝ) * (s.sup (schwartzSeminormQFamily n)) φ := by
        have hCφ : ((normSeminorm ℂ ℂ).comp u) φ ≤ (C • s.sup (schwartzSeminormQFamily n)) φ :=
          hC φ
        simpa [smul_apply, NNReal.smul_def, smul_eq_mul] using hCφ
      _ ≤ (C : ℝ) * schwartzSeminormQ n (s.sup id) φ := by gcongr; exact hsup φ
  · rintro ⟨N, C, hC, hbound⟩
    let C' : ℝ≥0 := ⟨C, hC⟩
    refine WithSeminorms.continuous_normedSpace_rng ℂ (withSeminorms_schwartzSeminormQ n) u
      ⟨{N}, C', fun φ => ?_⟩
    change ((normSeminorm ℂ ℂ).comp u) φ ≤
      (C' • ({N} : Finset ℕ).sup (schwartzSeminormQFamily n)) φ
    rw [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul,
      schwartzSeminormQFamily_apply]
    exact hbound φ

/-- Construct a tempered distribution `u ∈ 𝓢'(EuclideanSpace ℝ (Fin n), ℂ)` from a `ℂ`-linear
functional bounded by `C * schwartzSeminormQ n N φ`.

Source correspondence: Definition 1.2 & Proposition 1.3 (`main.tex:44-55`). -/
noncomputable def temperedDistributionOfBound {n N : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ‖u φ‖ ≤ C * schwartzSeminormQ n N φ) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  let uCLM : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] ℂ :=
    { u with cont := (continuous_linearMap_iff_exists_seminormQ n u).2 ⟨N, C, hC, hbound⟩ }
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) ℂ uCLM

@[simp]
theorem temperedDistributionOfBound_apply {n N : ℕ}
    (u : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), ‖u φ‖ ≤ C * schwartzSeminormQ n N φ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    temperedDistributionOfBound u hC hbound φ = u φ := by
  unfold temperedDistributionOfBound
  rfl

/-! ### Section 1.3: `L¹(ℝⁿ)` Functions as Tempered Distributions -/

/-- Canonical embedding of `f ∈ L¹(EuclideanSpace ℝ (Fin n); ℂ)` into tempered distributions
`𝓢'(EuclideanSpace ℝ (Fin n), ℂ)`.

Source correspondence: Corollary 1.4 (`main.tex:57-67`). -/
noncomputable def lpToTemperedDistribution {n : ℕ}
    (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    𝓢'(EuclideanSpace ℝ (Fin n), ℂ) :=
  Lp.toTemperedDistribution f

@[simp]
theorem lpToTemperedDistribution_apply {n : ℕ}
    (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    lpToTemperedDistribution f φ = ∫ x, φ x * f x := by
  simp [lpToTemperedDistribution, Lp.toTemperedDistribution_apply]

/-- Explicit `N = 1`, `C₁ = ‖f‖_{L¹}` continuity bound for `lpToTemperedDistribution f`.

Source correspondence: Corollary 1.4 (`main.tex:57-67`). -/
theorem lpToTemperedDistribution_bound {n : ℕ}
    (f : Lp ℂ 1 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    ‖lpToTemperedDistribution f φ‖ ≤ ‖f‖ * schwartzSeminormQ n 1 φ := by
  have hf_int : Integrable (fun x => ‖f x‖) (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    (L1.integrable_coeFn f).norm
  have hnorm : ‖f‖ = ∫ x, ‖f x‖ := L1.norm_eq_integral_norm f
  calc
    ‖lpToTemperedDistribution f φ‖ = ‖∫ x, φ x * f x‖ := by rw [lpToTemperedDistribution_apply]
    _ ≤ ∫ x, ‖φ x * f x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖φ x‖ * ‖f x‖ := by simp only [norm_mul]
    _ ≤ ∫ x, schwartzSeminormQ n 1 φ * ‖f x‖ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity)
          (hf_int.const_mul _) (ae_of_all _ fun x => ?_)
        exact mul_le_mul_of_nonneg_right (norm_le_schwartzSeminormQ n 1 φ x) (norm_nonneg _)
    _ = schwartzSeminormQ n 1 φ * ∫ x, ‖f x‖ := integral_const_mul _ _
    _ = ‖f‖ * schwartzSeminormQ n 1 φ := by rw [← hnorm, mul_comm]

/-! ### Section 1.4: One-Dimensional Equivalence Bridge (`n = 1`) -/

/-- Canonical linear isometric equivalence `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)` sending `t ↦ (t)`
and `(x) ↦ x 0`. -/
noncomputable def realEquivRn1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := EuclideanSpace.single 0 t
  map_add' t₁ t₂ := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [EuclideanSpace.single]
  map_smul' c t := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [EuclideanSpace.single]
  invFun x := x 0
  left_inv t := by simp
  right_inv x := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    simp [EuclideanSpace.single]
  norm_map' t := by simp

@[simp]
theorem realEquivRn1_apply (t : ℝ) : realEquivRn1 t = EuclideanSpace.single 0 t := by
  unfold realEquivRn1
  rfl

@[simp]
theorem realEquivRn1_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : realEquivRn1.symm x = x 0 := by
  unfold realEquivRn1
  rfl

/-- Continuous linear equivalence between `𝓢(ℝ, ℂ)` and `𝓢(EuclideanSpace ℝ (Fin 1), ℂ)`
induced by precomposition with `realEquivRn1`. -/
noncomputable def schwartzRealEquiv : 𝓢(ℝ, ℂ) ≃L[ℂ] 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) where
  toLinearEquiv :=
    { toFun :=
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ realEquivRn1.symm.toContinuousLinearEquiv
      invFun := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ realEquivRn1.toContinuousLinearEquiv
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun φ => by
        refine SchwartzMap.ext fun t => ?_
        simp
      right_inv := fun ψ => by
        refine SchwartzMap.ext fun x => ?_
        change ψ (realEquivRn1 (realEquivRn1.symm x)) = ψ x
        rw [realEquivRn1.apply_symm_apply] }
  continuous_toFun :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ realEquivRn1.symm.toContinuousLinearEquiv).cont
  continuous_invFun :=
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ realEquivRn1.toContinuousLinearEquiv).cont

@[simp]
theorem schwartzRealEquiv_apply (φ : 𝓢(ℝ, ℂ)) (x : EuclideanSpace ℝ (Fin 1)) :
    schwartzRealEquiv φ x = φ (x 0) := by
  unfold schwartzRealEquiv
  rfl

@[simp]
theorem schwartzRealEquiv_symm_apply (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (t : ℝ) :
    schwartzRealEquiv.symm ψ t = ψ (EuclideanSpace.single 0 t) := by
  unfold schwartzRealEquiv
  rfl

/-- Linear equivalence between `𝓢'(ℝ, ℂ)` and `𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)` induced by
precomposition with `schwartzRealEquiv`. -/
noncomputable def temperedRealEquiv : 𝓢'(ℝ, ℂ) ≃ₗ[ℂ] 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ) where
  toFun := PointwiseConvergenceCLM.precomp ℂ schwartzRealEquiv.symm.toContinuousLinearMap
  invFun := PointwiseConvergenceCLM.precomp ℂ schwartzRealEquiv.toContinuousLinearMap
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv := fun u => by
    refine ContinuousLinearMap.ext fun φ => ?_
    dsimp [PointwiseConvergenceCLM.precomp]
    exact congrArg u (schwartzRealEquiv.left_inv φ)
  right_inv := fun v => by
    refine ContinuousLinearMap.ext fun ψ => ?_
    dsimp [PointwiseConvergenceCLM.precomp]
    exact congrArg v (schwartzRealEquiv.right_inv ψ)

@[simp]
theorem temperedRealEquiv_apply (u : 𝓢'(ℝ, ℂ)) (ψ : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    temperedRealEquiv u ψ = u (schwartzRealEquiv.symm ψ) := by
  unfold temperedRealEquiv
  rfl

@[simp]
theorem temperedRealEquiv_symm_apply (v : 𝓢'(EuclideanSpace ℝ (Fin 1), ℂ)) (φ : 𝓢(ℝ, ℂ)) :
    temperedRealEquiv.symm v φ = v (schwartzRealEquiv φ) := by
  unfold temperedRealEquiv
  rfl

end

end Papers.arxiv_2506_18638
