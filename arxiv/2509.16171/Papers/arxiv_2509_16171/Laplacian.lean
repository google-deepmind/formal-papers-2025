module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Sorci, "Analyzing and improving a
   classical Betti number estimation algorithm", arXiv:2509.16171v1,
   https://arxiv.org/abs/2509.16171. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2509_16171.Defs

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Combinatorial Laplacian, Hodge Theorem, and Spectral Bounds

Formalization of the algebraic-topological results in Section 2 of `arXiv:2509.16171v1`:

- `boundaryMatrix_mul_succ`, `boundaryMapC_comp_succ`: `\partial_k \circ \partial_{k+1} = 0`
  (`main.tex:116`).
- `ker_combLaplacianC_eq_inf`, `bettiNumber_eq_finrank_ker_combLaplacianC`: combinatorial Hodge
  theorem `\beta_k = \dim \ker(\mathcal{L}_k)` (`main.tex:132`).
- `laplacianMatrix_apply_diag`, `laplacianMatrix_apply_adj`, `laplacianMatrix_apply_other`,
  `thm_lap_entries`: Theorem 1 (`main.tex:134-144`).
- `laplacianMatrix_quad_nonneg`, `laplacianMatrix_quad_le_n`, `matrixH_eigenvalues_mem_Icc`,
  `normalizedTrace_matrixH_pow_mem_Icc`: spectral bounds `0 \preceq \Delta_k \preceq n I` and
  `\frac{1}{|S_k|} \tr(H^\ell) \in [0, 1]` (`main.tex:147, 214`).
-/

public section

namespace Papers.arxiv_2509_16171

open Finset

/-! ### Orientation Sign Cancellation and Boundary-Squared-Zero -/

private lemma card_filter_lt_erase_of_lt {n : ℕ} {ω : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ ω) (hab : a < b) :
    ((ω.erase a).filter (· < b)).card + 1 = (ω.filter (· < b)).card := by
  have heq : (ω.erase a).filter (· < b) = (ω.filter (· < b)).erase a := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [heq]
  exact Finset.card_erase_add_one (Finset.mem_filter.mpr ⟨ha, hab⟩)

private lemma card_filter_lt_erase_of_gt {n : ℕ} {ω : Finset (Fin n)} {a b : Fin n}
    (hab : a < b) :
    ((ω.erase b).filter (· < a)).card = (ω.filter (· < a)).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hx⟩, hxa⟩
    exact ⟨hx, hxa⟩
  · rintro ⟨hx, hxa⟩
    exact ⟨⟨ne_of_lt (lt_trans hxa hab), hx⟩, hxa⟩

/-- Deleting two distinct vertices `a ≠ b` from `ω` in opposite orders yields opposite sign
products. -/
theorem faceSign_swap {n : ℕ} {ω : Finset (Fin n)} {a b : Fin n}
    (ha : a ∈ ω) (hb : b ∈ ω) (hab : a ≠ b) :
    faceSign ω a * faceSign (ω.erase a) b + faceSign ω b * faceSign (ω.erase b) a = 0 := by
  simp only [faceSign_eq]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have h1 := card_filter_lt_erase_of_lt ha hlt
    have h2 := card_filter_lt_erase_of_gt (ω := ω) hlt
    rw [h2, ← pow_add, ← pow_add]
    have hexp : ((ω.filter (· < b)).card + 1) + ((ω.filter (· < a)).card + 1) =
        (((ω.filter (· < a)).card + 1) + (((ω.erase a).filter (· < b)).card + 1)) + 1 := by
      omega
    rw [hexp, pow_succ]
    ring
  · have h1 := card_filter_lt_erase_of_lt hb hgt
    have h2 := card_filter_lt_erase_of_gt (ω := ω) hgt
    rw [h2, ← pow_add, ← pow_add]
    have hexp : ((ω.filter (· < a)).card + 1) + ((ω.filter (· < b)).card + 1) =
        (((ω.filter (· < b)).card + 1) + (((ω.erase b).filter (· < a)).card + 1)) + 1 := by
      omega
    rw [hexp, pow_succ]
    ring

private lemma sdiff_eq_singleton_of_subset_card {α : Type*} [DecidableEq α] {s t : Finset α}
    (hsub : s ⊆ t) (hcard : t.card = s.card + 1) :
    ∃ v ∈ t, v ∉ s ∧ t \ s = {v} ∧ t.erase v = s := by
  have hscard : (t \ s).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, hcard]
    omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hscard
  have hvmem : v ∈ t \ s := by rw [hv]; simp
  have hvt : v ∈ t := (Finset.mem_sdiff.mp hvmem).1
  have hvs : v ∉ s := (Finset.mem_sdiff.mp hvmem).2
  refine ⟨v, hvt, hvs, hv, ?_⟩
  ext x
  simp only [Finset.mem_erase]
  constructor
  · rintro ⟨hxv, hxt⟩
    by_contra hxs
    have : x ∈ t \ s := Finset.mem_sdiff.mpr ⟨hxt, hxs⟩
    rw [hv, Finset.mem_singleton] at this
    exact hxv this
  · intro hxs
    exact ⟨fun h ↦ hvs (h ▸ hxs), hsub hxs⟩

private lemma sdiff_erase_eq_singleton {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (ha : a ∈ s) : s \ s.erase a = {a} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  by_cases h : x = a <;> simp [h, ha]

/-- The composition of consecutive boundary matrices vanishes:
`\partial_k \circ \partial_{k+1} = 0` (`main.tex:116`). -/
theorem boundaryMatrix_mul_succ {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    boundaryMatrix Γ k * boundaryMatrixSucc Γ k = 0 := by
  ext ρ ω
  rw [Matrix.mul_apply, Matrix.zero_apply]
  by_cases hk : k = 0
  · refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [boundaryMatrix_apply_eq_zero (Or.inl hk), zero_mul]
  by_cases hsub : ρ.val ⊆ ω.val
  · have hscard : (ω.val \ ρ.val).card = 2 := by
      rw [Finset.card_sdiff_of_subset hsub, ω.card_eq, ρ.card_eq]
      omega
    obtain ⟨a, b, hab, hsdiff⟩ := Finset.card_eq_two.mp hscard
    have hamem : a ∈ ω.val \ ρ.val := by rw [hsdiff]; simp
    have hbmem : b ∈ ω.val \ ρ.val := by rw [hsdiff]; simp
    have haω : a ∈ ω.val := (Finset.mem_sdiff.mp hamem).1
    have haρ : a ∉ ρ.val := (Finset.mem_sdiff.mp hamem).2
    have hbω : b ∈ ω.val := (Finset.mem_sdiff.mp hbmem).1
    have hbρ : b ∉ ρ.val := (Finset.mem_sdiff.mp hbmem).2
    have hσ1_ne : (ω.val.erase a).Nonempty := ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hbω⟩⟩
    have hσ2_ne : (ω.val.erase b).Nonempty := ⟨a, Finset.mem_erase.mpr ⟨hab, haω⟩⟩
    let σ₁ : KSimplex Γ k :=
      ⟨ω.val.erase a,
        (Γ.isRelLowerSet_faces ω.mem_faces).2 (Finset.erase_subset a ω.val) hσ1_ne,
        by rw [Finset.card_erase_of_mem haω, ω.card_eq]; omega⟩
    let σ₂ : KSimplex Γ k :=
      ⟨ω.val.erase b,
        (Γ.isRelLowerSet_faces ω.mem_faces).2 (Finset.erase_subset b ω.val) hσ2_ne,
        by rw [Finset.card_erase_of_mem hbω, ω.card_eq]; omega⟩
    have hσ12 : σ₁ ≠ σ₂ := by
      intro heq
      have hval : ω.val.erase a = ω.val.erase b := congrArg KSimplex.val heq
      have : a ∈ ω.val.erase b := Finset.mem_erase.mpr ⟨hab, haω⟩
      rw [← hval] at this
      exact (Finset.mem_erase.mp this).1 rfl
    have hρσ1 : ρ.val ⊆ σ₁.val := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ haρ (h ▸ hx), hsub hx⟩
    have hρσ2 : ρ.val ⊆ σ₂.val := fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hbρ (h ▸ hx), hsub hx⟩
    have hσ1_sdiff : σ₁.val \ ρ.val = {b} := by
      ext x
      simp only [σ₁, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hxa, hxω⟩, hxρ⟩
        have : x ∈ ω.val \ ρ.val := Finset.mem_sdiff.mpr ⟨hxω, hxρ⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_left hxa
      · rintro rfl
        exact ⟨⟨hab.symm, hbω⟩, hbρ⟩
    have hσ2_sdiff : σ₂.val \ ρ.val = {a} := by
      ext x
      simp only [σ₂, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hxb, hxω⟩, hxρ⟩
        have : x ∈ ω.val \ ρ.val := Finset.mem_sdiff.mpr ⟨hxω, hxρ⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at this
        exact this.resolve_right hxb
      · rintro rfl
        exact ⟨⟨hab, haω⟩, haρ⟩
    have hω_sdiff1 : ω.val \ σ₁.val = {a} := sdiff_erase_eq_singleton haω
    have hω_sdiff2 : ω.val \ σ₂.val = {b} := sdiff_erase_eq_singleton hbω
    have hsum :
        ∑ σ : KSimplex Γ k, boundaryMatrix Γ k ρ σ * boundaryMatrixSucc Γ k σ ω =
          boundaryMatrix Γ k ρ σ₁ * boundaryMatrixSucc Γ k σ₁ ω +
            boundaryMatrix Γ k ρ σ₂ * boundaryMatrixSucc Γ k σ₂ ω := by
      have hpair := Finset.sum_pair
        (f := fun σ : KSimplex Γ k ↦ boundaryMatrix Γ k ρ σ * boundaryMatrixSucc Γ k σ ω) hσ12
      rw [← hpair]
      refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hnot ↦ ?_).symm
      by_cases h1 : ρ.val ⊆ σ.val ∧ σ.val ⊆ ω.val
      · obtain ⟨v, hvω, hvσ, _, herase⟩ :=
          sdiff_eq_singleton_of_subset_card h1.2 (by rw [ω.card_eq, σ.card_eq])
        have hvρ : v ∉ ρ.val := fun h ↦ hvσ (h1.1 h)
        have hv_mem : v ∈ ω.val \ ρ.val := Finset.mem_sdiff.mpr ⟨hvω, hvρ⟩
        rw [hsdiff, Finset.mem_insert, Finset.mem_singleton] at hv_mem
        rcases hv_mem with rfl | rfl
        · exact absurd (by
            have : σ = σ₁ := KSimplex.ext herase.symm
            simp [this]) hnot
        · exact absurd (by
            have : σ = σ₂ := KSimplex.ext herase.symm
            simp [this]) hnot
      · rw [not_and_or] at h1
        rcases h1 with hρσ | hσω
        · rw [boundaryMatrix_apply_eq_zero (Or.inr hρσ), zero_mul]
        · rw [boundaryMatrixSucc_apply_eq_zero hσω, mul_zero]
    rw [hsum,
      boundaryMatrix_apply_of_subset hk hρσ1 hσ1_sdiff,
      boundaryMatrixSucc_apply_of_subset (Finset.erase_subset a ω.val) hω_sdiff1,
      boundaryMatrix_apply_of_subset hk hρσ2 hσ2_sdiff,
      boundaryMatrixSucc_apply_of_subset (Finset.erase_subset b ω.val) hω_sdiff2]
    have hswap := faceSign_swap haω hbω hab
    linarith
  · refine Finset.sum_eq_zero fun σ _ ↦ ?_
    by_cases h1 : ρ.val ⊆ σ.val
    · have h2 : ¬ σ.val ⊆ ω.val := fun hσω ↦ hsub (h1.trans hσω)
      rw [boundaryMatrixSucc_apply_eq_zero h2, mul_zero]
    · rw [boundaryMatrix_apply_eq_zero (Or.inr h1), zero_mul]

/-- The complex boundary maps satisfy `\partial_k \circ \partial_{k+1} = 0` (`main.tex:116`). -/
theorem boundaryMapC_comp_succ {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    (boundaryMapC Γ k).comp
        (boundaryMapC Γ (k + 1) :
          (KSimplex Γ (k + 1) → ℂ) →ₗ[ℂ] (KSimplex Γ k → ℂ)) = 0 := by
  rw [boundaryMapC_eq_toLin', boundaryMapC_succ_eq_toLin', ← Matrix.toLin'_mul]
  have hmap :
      (boundaryMatrix Γ k).map Complex.ofReal *
        (boundaryMatrixSucc Γ k).map Complex.ofReal =
      (boundaryMatrix Γ k * boundaryMatrixSucc Γ k).map Complex.ofReal := by
    ext ρ ω
    simp [Matrix.mul_apply]
  rw [hmap, boundaryMatrix_mul_succ]
  ext x ρ
  simp

/-! ### Combinatorial Hodge Theorem -/

private lemma sum_conj_mul_self_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (∑ i : ι, star (v i) * v i) = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hre : (∑ i : ι, (star (v i) * v i).re) = 0 := by
      have := congrArg Complex.re h
      simpa using this
    have hnonneg : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ (star (v i) * v i).re := by
      intro i _
      have : (star (v i) * v i).re = (v i).re ^ 2 + (v i).im ^ 2 := by
        simp [Complex.mul_re, sq]
      rw [this]
      positivity
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre
    funext i
    have hi := hzero i (Finset.mem_univ i)
    have hsq : (v i).re ^ 2 + (v i).im ^ 2 = 0 := by
      simpa [Complex.mul_re, sq] using hi
    have hre0 : (v i).re = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    have him0 : (v i).im = 0 := by nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]
    exact Complex.ext hre0 him0
  · rintro rfl
    simp

private lemma hermitian_quad_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : β → ℂ) :
    ∑ j : β, star (x j) * ((A.transpose * A).map Complex.ofReal).mulVec x j =
      ∑ i : α, star ((A.map Complex.ofReal).mulVec x i) *
        (A.map Complex.ofReal).mulVec x i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
    Finset.sum_mul, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
  trans ∑ j : β, ∑ i : α, ∑ k : β,
      (starRingEnd ℂ) (x j) * (A i j : ℂ) * (A i k : ℂ) * x k
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_conj_mul_self_re_nonneg {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    0 ≤ (∑ i : ι, star (v i) * v i).re := by
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have : (star (v i) * v i).re = (v i).re ^ 2 + (v i).im ^ 2 := by
    simp [Complex.mul_re, sq]
  rw [this]
  positivity

private lemma sum_conj_mul_self_im_zero {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    (∑ i : ι, star (v i) * v i).im = 0 := by
  rw [Complex.im_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  simp [Complex.mul_im]
  ring

/-- Kernel characterization of the combinatorial Laplacian:
`\ker(\mathcal{L}_k) = \ker(\partial_k) \cap \ker(\partial_{k+1}^\dagger)` (`main.tex:132`). -/
theorem ker_combLaplacianC_eq_inf {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    LinearMap.ker (combLaplacianC Γ k) =
      LinearMap.ker (boundaryMapC Γ k) ⊓
        LinearMap.ker (Matrix.toLin' ((boundaryMatrixSucc Γ k).transpose.map Complex.ofReal)) := by
  let B₁ := boundaryMatrix Γ k
  let B₂ := boundaryMatrixSucc Γ k
  ext x
  simp only [LinearMap.mem_ker, Submodule.mem_inf, combLaplacianC_apply, boundaryMapC_apply,
    Matrix.toLin'_apply]
  have hsplit :
      ((laplacianMatrix Γ k).map Complex.ofReal).mulVec x =
        ((B₁.transpose * B₁).map Complex.ofReal).mulVec x +
          ((B₂ * B₂.transpose).map Complex.ofReal).mulVec x := by
    ext σ
    simp only [laplacianMatrix_eq, B₁, B₂, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Matrix.add_apply, Pi.add_apply, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  constructor
  · intro hx
    have hquad : ∑ σ : KSimplex Γ k,
        star (x σ) * ((laplacianMatrix Γ k).map Complex.ofReal).mulVec x σ = 0 := by
      rw [hx]; simp
    rw [hsplit] at hquad
    have hsum :
        (∑ ρ : KSimplex Γ (k - 1),
            star ((B₁.map Complex.ofReal).mulVec x ρ) * (B₁.map Complex.ofReal).mulVec x ρ) +
        (∑ ω : KSimplex Γ (k + 1),
            star ((B₂.transpose.map Complex.ofReal).mulVec x ω) *
              (B₂.transpose.map Complex.ofReal).mulVec x ω) = 0 := by
      have h1 := hermitian_quad_mulVec B₁ x
      have h2 := hermitian_quad_mulVec B₂.transpose x
      simp only [Matrix.transpose_transpose] at h2
      rw [← h1, ← h2, ← Finset.sum_add_distrib]
      simpa [mul_add] using hquad
    have hre1 := sum_conj_mul_self_re_nonneg ((B₁.map Complex.ofReal).mulVec x)
    have hre2 := sum_conj_mul_self_re_nonneg ((B₂.transpose.map Complex.ofReal).mulVec x)
    have hre0 :
        (∑ ρ : KSimplex Γ (k - 1),
            star ((B₁.map Complex.ofReal).mulVec x ρ) * (B₁.map Complex.ofReal).mulVec x ρ).re +
        (∑ ω : KSimplex Γ (k + 1),
            star ((B₂.transpose.map Complex.ofReal).mulVec x ω) *
              (B₂.transpose.map Complex.ofReal).mulVec x ω).re = 0 := by
      have := congrArg Complex.re hsum
      simpa using this
    have hz1 : ∑ ρ : KSimplex Γ (k - 1),
        star ((B₁.map Complex.ofReal).mulVec x ρ) * (B₁.map Complex.ofReal).mulVec x ρ = 0 :=
      Complex.ext (by rw [Complex.zero_re]; linarith) (sum_conj_mul_self_im_zero _)
    have hz2 : ∑ ω : KSimplex Γ (k + 1),
        star ((B₂.transpose.map Complex.ofReal).mulVec x ω) *
          (B₂.transpose.map Complex.ofReal).mulVec x ω = 0 :=
      Complex.ext (by rw [Complex.zero_re]; linarith) (sum_conj_mul_self_im_zero _)
    exact ⟨(sum_conj_mul_self_eq_zero_iff _).mp hz1, (sum_conj_mul_self_eq_zero_iff _).mp hz2⟩
  · rintro ⟨h1, h2⟩
    have hm1 : (B₁.transpose * B₁).map Complex.ofReal =
        B₁.transpose.map Complex.ofReal * B₁.map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    have hm2 : (B₂ * B₂.transpose).map Complex.ofReal =
        B₂.map Complex.ofReal * B₂.transpose.map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply]
    rw [hsplit, hm1, hm2, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h1, h2]
    simp

/-- Combinatorial Hodge theorem: the `k`-th Betti number equals the nullity of the `k`-th
combinatorial Laplacian `\beta_k = \dim_{\mathbb{C}} \ker(\mathcal{L}_k)` (`main.tex:132`). -/
theorem bettiNumber_eq_finrank_ker_combLaplacianC {n k : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) :
    bettiNumber Γ k = Module.finrank ℂ (LinearMap.ker (combLaplacianC Γ k)) := by
  let B₂ := boundaryMatrixSucc Γ k
  let f : (KSimplex Γ (k + 1) → ℂ) →ₗ[ℂ] (KSimplex Γ k → ℂ) :=
    Matrix.toLin' (B₂.map Complex.ofReal)
  let g : (KSimplex Γ k → ℂ) →ₗ[ℂ] (KSimplex Γ (k + 1) → ℂ) :=
    Matrix.toLin' (B₂.transpose.map Complex.ofReal)
  let K : Submodule ℂ (KSimplex Γ k → ℂ) := LinearMap.ker (boundaryMapC Γ k)
  let R : Submodule ℂ (KSimplex Γ k → ℂ) := LinearMap.range f
  let G : Submodule ℂ (KSimplex Γ k → ℂ) := LinearMap.ker g
  have hf_eq : (boundaryMapC Γ (k + 1) :
      (KSimplex Γ (k + 1) → ℂ) →ₗ[ℂ] (KSimplex Γ k → ℂ)) = f :=
    boundaryMapC_succ_eq_toLin' Γ
  have hle : R ≤ K := by
    rintro x ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← hf_eq]
    exact LinearMap.congr_fun (boundaryMapC_comp_succ Γ (k := k)) y
  have hdisj : Disjoint R G := by
    rw [Submodule.disjoint_def]
    rintro x ⟨y, rfl⟩ hgx
    rw [LinearMap.mem_ker] at hgx
    have h0 : ∑ ω : KSimplex Γ (k + 1), star (y ω) * (g (f y) ω) = 0 := by
      rw [hgx]; simp
    have hfg : g (f y) = ((B₂.transpose * B₂).map Complex.ofReal).mulVec y := by
      simp only [g, f, Matrix.toLin'_apply, Matrix.mulVec_mulVec]
      congr 1
      ext i j
      simp [Matrix.mul_apply]
    rw [hfg, hermitian_quad_mulVec B₂ y] at h0
    exact (sum_conj_mul_self_eq_zero_iff (f y)).mp h0
  have hrank : Module.finrank ℂ R = Module.finrank ℂ (LinearMap.range g) := by
    have htr : B₂.transpose.map Complex.ofReal = (B₂.map Complex.ofReal).transpose := by
      ext i j; rfl
    change (B₂.map Complex.ofReal).rank = (B₂.transpose.map Complex.ofReal).rank
    rw [htr, Matrix.rank_transpose]
  have hsum_top : R ⊔ G = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq R G
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    have hrn := LinearMap.finrank_range_add_finrank_ker g
    rw [← hrank] at hrn
    linarith
  have hker_decomp : R ⊔ (K ⊓ G) = K := by
    calc
      R ⊔ (K ⊓ G) = R ⊔ (G ⊓ K) := by rw [inf_comm]
      _ = (R ⊔ G) ⊓ K := (sup_inf_assoc_of_le G hle).symm
      _ = ⊤ ⊓ K := by rw [hsum_top]
      _ = K := top_inf_eq K
  have hker_finrank : Module.finrank ℂ R + Module.finrank ℂ (↥(K ⊓ G)) = Module.finrank ℂ K := by
    have hdisj' : Disjoint R (K ⊓ G) := hdisj.mono_right inf_le_right
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq R (K ⊓ G)
    rw [hker_decomp, hdisj'.eq_bot, finrank_bot, add_zero] at hadd
    exact hadd.symm
  have hquot := Submodule.finrank_quotient_add_finrank (R.comap K.subtype)
  have hcomap_finrank : Module.finrank ℂ (R.comap K.subtype) = Module.finrank ℂ R := by
    have hmap : Submodule.map K.subtype (R.comap K.subtype) = R := by
      rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hle]
    calc
      Module.finrank ℂ (R.comap K.subtype)
        = Module.finrank ℂ (Submodule.map K.subtype (R.comap K.subtype)) :=
          (Submodule.finrank_map_subtype_eq K (R.comap K.subtype)).symm
      _ = Module.finrank ℂ R := by rw [hmap]
  rw [hcomap_finrank] at hquot
  rw [bettiNumber_eq, ker_combLaplacianC_eq_inf]
  have hqeq :
      Module.finrank ℂ (K ⧸ (LinearMap.range (boundaryMapC Γ (k + 1))).comap K.subtype) =
        Module.finrank ℂ (K ⧸ R.comap K.subtype) := by
    rw [hf_eq]
  change Module.finrank ℂ (K ⧸ (LinearMap.range (boundaryMapC Γ (k + 1))).comap K.subtype) =
    Module.finrank ℂ (↥(K ⊓ G))
  rw [hqeq]
  omega

/-! ### Theorem 1: Entries of the Combinatorial Laplacian -/

/-- The combinatorial Laplacian matrix `\Delta_k` is symmetric. -/
theorem laplacianMatrix_isSymm {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    (laplacianMatrix Γ k).IsSymm := by
  rw [laplacianMatrix_eq, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]

/-- The combinatorial Laplacian matrix `\Delta_k` is Hermitian (as a real matrix). -/
theorem laplacianMatrix_isHermitian {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    (laplacianMatrix Γ k).IsHermitian := by
  ext σ τ
  simpa [Matrix.conjTranspose_apply] using
    congrFun (congrFun (laplacianMatrix_isSymm Γ) σ) τ

/-- Diagonal entries of `\Delta_k` (`main.tex:139`, Theorem 1):
for `k > 0`, `(\Delta_k)_{\sigma\sigma} = d_{\mathrm{up}}(\sigma) + k + 1`. -/
theorem laplacianMatrix_apply_diag {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) (σ : KSimplex Γ k) :
    laplacianMatrix Γ k σ σ = (upDegree Γ σ.val : ℝ) + k + 1 := by
  rw [laplacianMatrix_eq]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hdown :
      ∑ ρ : KSimplex Γ (k - 1), (boundaryMatrix Γ k ρ σ) ^ 2 = (k + 1 : ℝ) := by
    have hterm : ∀ ρ : KSimplex Γ (k - 1),
        (boundaryMatrix Γ k ρ σ) ^ 2 = if ρ.val ⊆ σ.val then (1 : ℝ) else 0 := by
      intro ρ
      by_cases hsub : ρ.val ⊆ σ.val
      · obtain ⟨v, _, _, hsdiff, _⟩ :=
          sdiff_eq_singleton_of_subset_card hsub (by rw [σ.card_eq, ρ.card_eq]; omega)
        rw [boundaryMatrix_apply_of_subset hk.ne' hsub hsdiff, faceSign_sq]
        simp [hsub]
      · rw [boundaryMatrix_apply_eq_zero (Or.inr hsub)]
        simp [hsub]
    simp_rw [hterm, Finset.sum_boole]
    have hcard :
        (Finset.univ.filter fun ρ : KSimplex Γ (k - 1) ↦ ρ.val ⊆ σ.val).card = k + 1 := by
      rw [← σ.card_eq]
      refine Finset.card_bij
        (fun ρ hρ ↦ (σ.val \ ρ.val).min' <| by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
          have hc : (σ.val \ ρ.val).card = 1 := by
            rw [Finset.card_sdiff_of_subset hρ, σ.card_eq, ρ.card_eq]
            omega
          exact Finset.card_pos.mp (by omega))
        ?_ ?_ ?_
      · intro ρ hρ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
        have hc : (σ.val \ ρ.val).card = 1 := by
          rw [Finset.card_sdiff_of_subset hρ, σ.card_eq, ρ.card_eq]
          omega
        exact (Finset.mem_sdiff.mp (Finset.min'_mem _ (Finset.card_pos.mp (by omega)))).1
      · intro ρ₁ hρ₁ ρ₂ hρ₂ hmin
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ₁ hρ₂
        obtain ⟨v₁, _, _, hs₁, he₁⟩ :=
          sdiff_eq_singleton_of_subset_card hρ₁ (by rw [σ.card_eq, ρ₁.card_eq]; omega)
        obtain ⟨v₂, _, _, hs₂, he₂⟩ :=
          sdiff_eq_singleton_of_subset_card hρ₂ (by rw [σ.card_eq, ρ₂.card_eq]; omega)
        have hv : v₁ = v₂ := by simpa [hs₁, hs₂] using hmin
        exact KSimplex.ext (by rw [← he₁, ← he₂, hv])
      · intro v hv
        have hne : (σ.val.erase v).Nonempty := by
          have : 1 ≤ (σ.val.erase v).card := by
            rw [Finset.card_erase_of_mem hv, σ.card_eq]; omega
          exact Finset.card_pos.mp (by omega)
        let ρ : KSimplex Γ (k - 1) :=
          ⟨σ.val.erase v,
            (Γ.isRelLowerSet_faces σ.mem_faces).2 (Finset.erase_subset v σ.val) hne,
            by rw [Finset.card_erase_of_mem hv, σ.card_eq]; omega⟩
        refine ⟨ρ, by simp [ρ, Finset.erase_subset], ?_⟩
        simp [ρ, sdiff_erase_eq_singleton hv]
    rw [hcard]
    push_cast
    rfl
  have hup :
      ∑ ω : KSimplex Γ (k + 1), (boundaryMatrixSucc Γ k σ ω) ^ 2 = (upDegree Γ σ.val : ℝ) := by
    have hterm : ∀ ω : KSimplex Γ (k + 1),
        (boundaryMatrixSucc Γ k σ ω) ^ 2 = if σ.val ⊆ ω.val then (1 : ℝ) else 0 := by
      intro ω
      by_cases hsub : σ.val ⊆ ω.val
      · obtain ⟨v, _, _, hsdiff, _⟩ :=
          sdiff_eq_singleton_of_subset_card hsub (by rw [ω.card_eq, σ.card_eq])
        rw [boundaryMatrixSucc_apply_of_subset hsub hsdiff, faceSign_sq]
        simp [hsub]
      · rw [boundaryMatrixSucc_apply_eq_zero hsub]
        simp [hsub]
    simp_rw [hterm, Finset.sum_boole, upDegree_eq_card_simplices]
  have h1 : ∑ ρ : KSimplex Γ (k - 1), boundaryMatrix Γ k ρ σ * boundaryMatrix Γ k ρ σ =
      ∑ ρ : KSimplex Γ (k - 1), (boundaryMatrix Γ k ρ σ) ^ 2 := by
    simp [sq]
  have h2 : ∑ ω : KSimplex Γ (k + 1),
      boundaryMatrixSucc Γ k σ ω * boundaryMatrixSucc Γ k σ ω =
      ∑ ω : KSimplex Γ (k + 1), (boundaryMatrixSucc Γ k σ ω) ^ 2 := by
    simp [sq]
  rw [h1, h2, hdown, hup]
  ring

/-- Off-diagonal entries of `\Delta_k` for adjacent simplices in `G(S_k)` (`main.tex:140`,
Theorem 1): if `|\sigma \cap \tau| = k` and `\sigma \cup \tau \notin \Gamma`, then
`(\Delta_k)_{\sigma\tau} = \pm 1`. -/
theorem laplacianMatrix_apply_adj {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) {σ τ : KSimplex Γ k} (hadj : (simplexGraph Γ k).Adj σ τ) :
    laplacianMatrix Γ k σ τ = 1 ∨ laplacianMatrix Γ k σ τ = -1 := by
  rw [simplexGraph_adj_iff] at hadj
  rw [laplacianMatrix_eq]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hup0 :
      ∑ ω : KSimplex Γ (k + 1),
        boundaryMatrixSucc Γ k σ ω * boundaryMatrixSucc Γ k τ ω = 0 := by
    refine Finset.sum_eq_zero fun ω _ ↦ ?_
    by_cases h : σ.val ⊆ ω.val ∧ τ.val ⊆ ω.val
    · have hunion : σ.val ∪ τ.val ⊆ ω.val := Finset.union_subset h.1 h.2
      have hcard_u : (σ.val ∪ τ.val).card = k + 2 := by
        have := Finset.card_union_add_card_inter σ.val τ.val
        rw [σ.card_eq, τ.card_eq, hadj.1] at this
        omega
      have heq : σ.val ∪ τ.val = ω.val :=
        Finset.eq_of_subset_of_card_le hunion (by rw [ω.card_eq, hcard_u])
      exact absurd (heq ▸ ω.mem_faces) hadj.2
    · rw [not_and_or] at h
      rcases h with hs | ht
      · rw [boundaryMatrixSucc_apply_eq_zero hs, zero_mul]
      · rw [boundaryMatrixSucc_apply_eq_zero ht, mul_zero]
  have hinter_ne : (σ.val ∩ τ.val).Nonempty := Finset.card_pos.mp (by rw [hadj.1]; omega)
  let ρ₀ : KSimplex Γ (k - 1) :=
    ⟨σ.val ∩ τ.val,
      (Γ.isRelLowerSet_faces σ.mem_faces).2 Finset.inter_subset_left hinter_ne,
      by rw [hadj.1]; omega⟩
  have hdown :
      ∑ ρ : KSimplex Γ (k - 1), boundaryMatrix Γ k ρ σ * boundaryMatrix Γ k ρ τ =
        boundaryMatrix Γ k ρ₀ σ * boundaryMatrix Γ k ρ₀ τ := by
    rw [← Finset.sum_singleton (f := fun ρ : KSimplex Γ (k - 1) ↦
      boundaryMatrix Γ k ρ σ * boundaryMatrix Γ k ρ τ) ρ₀]
    refine (Finset.sum_subset (Finset.subset_univ _) fun ρ _ hne ↦ ?_).symm
    by_cases h : ρ.val ⊆ σ.val ∧ ρ.val ⊆ τ.val
    · have hsub : ρ.val ⊆ σ.val ∩ τ.val := Finset.subset_inter h.1 h.2
      have heq : ρ.val = σ.val ∩ τ.val :=
        Finset.eq_of_subset_of_card_le hsub (by rw [ρ.card_eq, hadj.1]; omega)
      exact absurd (Finset.mem_singleton.mpr (KSimplex.ext heq)) hne
    · rw [not_and_or] at h
      rcases h with hs | ht
      · rw [boundaryMatrix_apply_eq_zero (Or.inr hs), zero_mul]
      · rw [boundaryMatrix_apply_eq_zero (Or.inr ht), mul_zero]
  rw [hup0, add_zero, hdown]
  obtain ⟨u, _, _, hsu, _⟩ :=
    sdiff_eq_singleton_of_subset_card Finset.inter_subset_left (by rw [σ.card_eq, hadj.1])
  obtain ⟨v, _, _, htv, _⟩ :=
    sdiff_eq_singleton_of_subset_card Finset.inter_subset_right (by rw [τ.card_eq, hadj.1])
  rw [boundaryMatrix_apply_of_subset hk.ne' Finset.inter_subset_left hsu,
    boundaryMatrix_apply_of_subset hk.ne' Finset.inter_subset_right htv]
  have hsq : (faceSign σ.val u * faceSign τ.val v) ^ 2 = 1 := by
    rw [mul_pow, faceSign_sq, faceSign_sq, one_mul]
  exact sq_eq_one_iff.mp hsq

/-- For adjacent simplices in `G(S_k)`, `|(\Delta_k)_{\sigma\tau}| = 1`. -/
theorem abs_laplacianMatrix_apply_adj {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) {σ τ : KSimplex Γ k} (hadj : (simplexGraph Γ k).Adj σ τ) :
    |laplacianMatrix Γ k σ τ| = 1 := by
  rcases laplacianMatrix_apply_adj Γ hk hadj with h | h <;> simp [h]

/-- Off-diagonal entries of `\Delta_k` vanish when `σ ≠ τ` are not adjacent in `G(S_k)`
(`main.tex:141`, Theorem 1). -/
theorem laplacianMatrix_apply_other {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) {σ τ : KSimplex Γ k} (hne : σ ≠ τ) (hnadj : ¬ (simplexGraph Γ k).Adj σ τ) :
    laplacianMatrix Γ k σ τ = 0 := by
  rw [simplexGraph_adj_iff] at hnadj
  rw [laplacianMatrix_eq]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply]
  by_cases hinter : (σ.val ∩ τ.val).card = k
  · have hunion_mem : σ.val ∪ τ.val ∈ Γ := by
      by_contra hnot
      exact hnadj ⟨hinter, hnot⟩
    have hcard_u : (σ.val ∪ τ.val).card = k + 2 := by
      have := Finset.card_union_add_card_inter σ.val τ.val
      rw [σ.card_eq, τ.card_eq, hinter] at this
      omega
    let uSet : Finset (Fin n) := σ.val ∪ τ.val
    let ω₀ : KSimplex Γ (k + 1) := ⟨uSet, hunion_mem, hcard_u⟩
    have hinter_ne : (σ.val ∩ τ.val).Nonempty := Finset.card_pos.mp (by omega)
    let ρ₀ : KSimplex Γ (k - 1) :=
      ⟨σ.val ∩ τ.val,
        (Γ.isRelLowerSet_faces σ.mem_faces).2 Finset.inter_subset_left hinter_ne,
        by rw [hinter]; omega⟩
    have hdown :
        ∑ ρ : KSimplex Γ (k - 1), boundaryMatrix Γ k ρ σ * boundaryMatrix Γ k ρ τ =
          boundaryMatrix Γ k ρ₀ σ * boundaryMatrix Γ k ρ₀ τ := by
      rw [← Finset.sum_singleton (f := fun ρ : KSimplex Γ (k - 1) ↦
        boundaryMatrix Γ k ρ σ * boundaryMatrix Γ k ρ τ) ρ₀]
      refine (Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρne ↦ ?_).symm
      by_cases h : ρ.val ⊆ σ.val ∧ ρ.val ⊆ τ.val
      · have hsub : ρ.val ⊆ σ.val ∩ τ.val := Finset.subset_inter h.1 h.2
        have heq : ρ.val = σ.val ∩ τ.val :=
          Finset.eq_of_subset_of_card_le hsub (by rw [ρ.card_eq, hinter]; omega)
        exact absurd (Finset.mem_singleton.mpr (KSimplex.ext heq)) hρne
      · rw [not_and_or] at h
        rcases h with hs | ht
        · rw [boundaryMatrix_apply_eq_zero (Or.inr hs), zero_mul]
        · rw [boundaryMatrix_apply_eq_zero (Or.inr ht), mul_zero]
    have hup :
        ∑ ω : KSimplex Γ (k + 1),
          boundaryMatrixSucc Γ k σ ω * boundaryMatrixSucc Γ k τ ω =
          boundaryMatrixSucc Γ k σ ω₀ * boundaryMatrixSucc Γ k τ ω₀ := by
      rw [← Finset.sum_singleton (f := fun ω : KSimplex Γ (k + 1) ↦
        boundaryMatrixSucc Γ k σ ω * boundaryMatrixSucc Γ k τ ω) ω₀]
      refine (Finset.sum_subset (Finset.subset_univ _) fun ω _ hωne ↦ ?_).symm
      by_cases h : σ.val ⊆ ω.val ∧ τ.val ⊆ ω.val
      · have hsub : uSet ⊆ ω.val := Finset.union_subset h.1 h.2
        have heq : uSet = ω.val :=
          Finset.eq_of_subset_of_card_le hsub (by rw [ω.card_eq, hcard_u])
        exact absurd (Finset.mem_singleton.mpr (KSimplex.ext heq.symm)) hωne
      · rw [not_and_or] at h
        rcases h with hs | ht
        · rw [boundaryMatrixSucc_apply_eq_zero hs, zero_mul]
        · rw [boundaryMatrixSucc_apply_eq_zero ht, mul_zero]
    rw [hdown, hup]
    obtain ⟨a, haω, haτ, hsdiff_τ, herase_a⟩ :=
      sdiff_eq_singleton_of_subset_card (s := τ.val) (t := uSet) Finset.subset_union_right
        (by rw [hcard_u, τ.card_eq])
    obtain ⟨b, hbω, hbσ, hsdiff_σ, herase_b⟩ :=
      sdiff_eq_singleton_of_subset_card (s := σ.val) (t := uSet) Finset.subset_union_left
        (by rw [hcard_u, σ.card_eq])
    have hab : a ≠ b := by
      rintro rfl
      have : a ∈ σ.val := (Finset.mem_union.mp haω).resolve_right haτ
      exact hbσ this
    have hσ_sdiff : σ.val \ (σ.val ∩ τ.val) = {a} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxσ, hnot⟩
        have hxτ : x ∉ τ.val := fun h ↦ hnot ⟨hxσ, h⟩
        have : x ∈ uSet \ τ.val :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hxσ, hxτ⟩
        rw [hsdiff_τ, Finset.mem_singleton] at this
        exact this
      · intro hxa
        rw [hxa]
        have haσ : a ∈ σ.val := (Finset.mem_union.mp haω).resolve_right haτ
        exact ⟨haσ, fun h ↦ haτ h.2⟩
    have hτ_sdiff : τ.val \ (σ.val ∩ τ.val) = {b} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨hxτ, hnot⟩
        have hxσ : x ∉ σ.val := fun h ↦ hnot ⟨h, hxτ⟩
        have : x ∈ uSet \ σ.val :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hxτ, hxσ⟩
        rw [hsdiff_σ, Finset.mem_singleton] at this
        exact this
      · intro hxb
        rw [hxb]
        have hbτ : b ∈ τ.val := (Finset.mem_union.mp hbω).resolve_left hbσ
        exact ⟨hbτ, fun h ↦ hbσ h.1⟩
    rw [boundaryMatrix_apply_of_subset hk.ne' Finset.inter_subset_left hσ_sdiff,
      boundaryMatrix_apply_of_subset hk.ne' Finset.inter_subset_right hτ_sdiff,
      boundaryMatrixSucc_apply_of_subset (ω := ω₀) Finset.subset_union_left hsdiff_σ,
      boundaryMatrixSucc_apply_of_subset (ω := ω₀) Finset.subset_union_right hsdiff_τ]
    have hswap := faceSign_swap haω hbω hab
    have hmul_a : faceSign uSet a * faceSign uSet a = 1 := by
      simpa [sq] using faceSign_sq uSet a
    have hsq_ea : faceSign (uSet.erase b) a * faceSign (uSet.erase b) a = 1 := by
      simpa [sq] using faceSign_sq (uSet.erase b) a
    calc
      faceSign σ.val a * faceSign τ.val b + faceSign ω₀.val b * faceSign ω₀.val a
        = faceSign (uSet.erase b) a * faceSign (uSet.erase a) b +
            faceSign uSet b * faceSign uSet a := by
          rw [herase_b, herase_a]
      _ = (faceSign uSet a * faceSign uSet a) *
            (faceSign (uSet.erase b) a * faceSign (uSet.erase a) b) +
          (faceSign (uSet.erase b) a * faceSign (uSet.erase b) a) *
            (faceSign uSet b * faceSign uSet a) := by
          rw [hmul_a, hsq_ea, one_mul, one_mul]
      _ = (faceSign uSet a * faceSign (uSet.erase a) b +
            faceSign uSet b * faceSign (uSet.erase b) a) *
            (faceSign uSet a * faceSign (uSet.erase b) a) := by ring
      _ = 0 := by rw [hswap, zero_mul]
  · have hlt : (σ.val ∩ τ.val).card < k := by
      have hle : (σ.val ∩ τ.val).card ≤ k + 1 := by
        calc
          (σ.val ∩ τ.val).card ≤ σ.val.card := Finset.card_le_card Finset.inter_subset_left
          _ = k + 1 := σ.card_eq
      have hne_top : (σ.val ∩ τ.val).card ≠ k + 1 := by
        intro heq
        have h1 : σ.val ∩ τ.val = σ.val :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [σ.card_eq, heq])
        have h2 : σ.val ∩ τ.val = τ.val :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [τ.card_eq, heq])
        exact hne (KSimplex.ext (h1.symm.trans h2))
      omega
    have hdown0 :
        ∑ ρ : KSimplex Γ (k - 1), boundaryMatrix Γ k ρ σ * boundaryMatrix Γ k ρ τ = 0 := by
      refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      by_cases h : ρ.val ⊆ σ.val ∧ ρ.val ⊆ τ.val
      · have := Finset.card_le_card (Finset.subset_inter h.1 h.2)
        rw [ρ.card_eq] at this
        omega
      · rw [not_and_or] at h
        rcases h with hs | ht
        · rw [boundaryMatrix_apply_eq_zero (Or.inr hs), zero_mul]
        · rw [boundaryMatrix_apply_eq_zero (Or.inr ht), mul_zero]
    have hup0 :
        ∑ ω : KSimplex Γ (k + 1),
          boundaryMatrixSucc Γ k σ ω * boundaryMatrixSucc Γ k τ ω = 0 := by
      refine Finset.sum_eq_zero fun ω _ ↦ ?_
      by_cases h : σ.val ⊆ ω.val ∧ τ.val ⊆ ω.val
      · have h1 := Finset.card_le_card (Finset.union_subset h.1 h.2)
        have h2 := Finset.card_union_add_card_inter σ.val τ.val
        rw [σ.card_eq, τ.card_eq] at h2
        rw [ω.card_eq] at h1
        omega
      · rw [not_and_or] at h
        rcases h with hs | ht
        · rw [boundaryMatrixSucc_apply_eq_zero hs, zero_mul]
        · rw [boundaryMatrixSucc_apply_eq_zero ht, mul_zero]
    rw [hdown0, hup0, add_zero]

/-- Theorem 1 (`main.tex:134-144`): combinatorial formula for the
entries of `\Delta_k` for any `k > 0`. -/
theorem thm_lap_entries {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) (σ τ : KSimplex Γ k) :
    (σ = τ → laplacianMatrix Γ k σ τ = (upDegree Γ σ.val : ℝ) + k + 1) ∧
    ((σ.val ∩ τ.val).card = k ∧ (σ.val ∪ τ.val) ∉ Γ →
      laplacianMatrix Γ k σ τ = 1 ∨ laplacianMatrix Γ k σ τ = -1) ∧
    (σ ≠ τ → ¬ ((σ.val ∩ τ.val).card = k ∧ (σ.val ∪ τ.val) ∉ Γ) →
      laplacianMatrix Γ k σ τ = 0) :=
  ⟨fun h ↦ h ▸ laplacianMatrix_apply_diag Γ hk σ,
   fun h ↦ laplacianMatrix_apply_adj Γ hk ((simplexGraph_adj_iff Γ σ τ).mpr h),
   fun hne hna ↦ laplacianMatrix_apply_other Γ hk hne
     (fun h ↦ hna ((simplexGraph_adj_iff Γ σ τ).mp h))⟩

/-! ### Spectral Bounds `0 ⪯ Δ_k ⪯ n I` and Normalized Trace in `[0, 1]` -/

private lemma quad_form_transpose_mul {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β ℝ) (x : β → ℝ) :
    ∑ σ : β, ∑ τ : β, x σ * (A.transpose * A) σ τ * x τ = ∑ i : α, (A.mulVec x i) ^ 2 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct, sq,
    Finset.mul_sum, Finset.sum_mul]
  trans ∑ σ : β, ∑ i : α, ∑ τ : β, x σ * (A i σ * A i τ) * x τ
  · refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_comm]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    refine Finset.sum_congr rfl fun τ _ ↦ by ring

private lemma quad_form_laplacian {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (x : KSimplex Γ k → ℝ) :
    ∑ σ : KSimplex Γ k, ∑ τ : KSimplex Γ k, x σ * laplacianMatrix Γ k σ τ * x τ =
      (∑ ρ : KSimplex Γ (k - 1), ((boundaryMatrix Γ k).mulVec x ρ) ^ 2) +
        (∑ ω : KSimplex Γ (k + 1), ((boundaryMatrixSucc Γ k).transpose.mulVec x ω) ^ 2) := by
  let M₁ := (boundaryMatrix Γ k).transpose * boundaryMatrix Γ k
  let M₂ := boundaryMatrixSucc Γ k * (boundaryMatrixSucc Γ k).transpose
  have hadd :
      ∑ σ : KSimplex Γ k, ∑ τ : KSimplex Γ k, x σ * laplacianMatrix Γ k σ τ * x τ =
        (∑ σ : KSimplex Γ k, ∑ τ : KSimplex Γ k, x σ * M₁ σ τ * x τ) +
          (∑ σ : KSimplex Γ k, ∑ τ : KSimplex Γ k, x σ * M₂ σ τ * x τ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    have he : laplacianMatrix Γ k σ τ = M₁ σ τ + M₂ σ τ := by
      rw [laplacianMatrix_eq, Matrix.add_apply]
    rw [he]
    ring
  rw [hadd, quad_form_transpose_mul (boundaryMatrix Γ k) x]
  congr 1
  simpa [M₂, Matrix.transpose_transpose] using
    quad_form_transpose_mul (boundaryMatrixSucc Γ k).transpose x

/-- The combinatorial Laplacian `\Delta_k` is positive semidefinite. -/
theorem laplacianMatrix_quad_nonneg {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (x : KSimplex Γ k → ℝ) :
    0 ≤ ∑ σ : KSimplex Γ k, ∑ τ : KSimplex Γ k, x σ * laplacianMatrix Γ k σ τ * x τ := by
  rw [quad_form_laplacian Γ x]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The full simplex complex on `Fin n` has `\Delta_k = n I` for `k > 0`. -/
private lemma laplacianMatrix_top_eq_smul_one {n k : ℕ} (hk : 0 < k) :
    laplacianMatrix (⊤ : PreAbstractSimplicialComplex (Fin n)) k =
      (n : ℝ) • (1 : Matrix _ _ ℝ) := by
  ext σ τ
  by_cases h : σ = τ
  · subst h
    rw [laplacianMatrix_apply_diag ⊤ hk σ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one]
    have hup : upDegree (⊤ : PreAbstractSimplicialComplex (Fin n)) σ.val = n - (k + 1) := by
      classical
      rw [upDegree_eq_card_insert]
      have hfilt : (Finset.univ.filter fun v : Fin n ↦
          v ∉ σ.val ∧ insert v σ.val ∈ (⊤ : PreAbstractSimplicialComplex (Fin n))) = σ.valᶜ := by
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
        exact ⟨fun hv ↦ hv.1, fun hv ↦ ⟨hv, Finset.insert_nonempty v σ.val⟩⟩
      rw [hfilt]
      have hcompl : σ.valᶜ.card + σ.val.card = n := by simp [Fintype.card_fin]
      rw [σ.card_eq] at hcompl
      omega
    have hkn : k + 1 ≤ n := by
      have := σ.val.card_le_univ
      rw [σ.card_eq, Fintype.card_fin] at this
      exact this
    rw [hup]
    exact_mod_cast (show (n - (k + 1)) + k + 1 = n by omega)
  · rw [laplacianMatrix_apply_other ⊤ hk h, Matrix.smul_apply, Matrix.one_apply_ne h,
      smul_eq_mul, mul_zero]
    intro hadj
    rw [simplexGraph_adj_iff] at hadj
    exact hadj.2 (σ.nonempty.mono Finset.subset_union_left)

/-- The eigenvalues of `\Delta_k` are at most `n`: `\langle x, \Delta_k x \rangle \le n \|x\|^2`
for every `k > 0` (`main.tex:147`, footnote 1). -/
theorem laplacianMatrix_quad_le_n {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) (x : KSimplex Γ k → ℝ) :
    ∑ σ : KSimplex Γ k, ∑ τ : KSimplex Γ k, x σ * laplacianMatrix Γ k σ τ * x τ ≤
      (n : ℝ) * ∑ σ : KSimplex Γ k, (x σ) ^ 2 := by
  classical
  let topΓ : PreAbstractSimplicialComplex (Fin n) := ⊤
  let incl : ∀ {m : ℕ}, KSimplex Γ m → KSimplex topΓ m :=
    fun σ ↦ ⟨σ.val, σ.nonempty, σ.card_eq⟩
  let xTop : KSimplex topΓ k → ℝ := fun σ ↦
    if h : σ.val ∈ Γ then x ⟨σ.val, h, σ.card_eq⟩ else 0
  have sum_incl_eq : ∀ {m : ℕ} (f : KSimplex topΓ m → ℝ),
      ∑ σ : KSimplex Γ m, f (incl σ) =
        ∑ σ ∈ Finset.univ.filter (fun σ : KSimplex topΓ m ↦ σ.val ∈ Γ), f σ := by
    intro m f
    refine Finset.sum_bij (fun σ _ ↦ incl σ) ?_ ?_ ?_ ?_
    · intro σ _; simp [incl, σ.mem_faces]
    · intro σ₁ _ σ₂ _ h; exact KSimplex.ext (congrArg (fun s : KSimplex topΓ m ↦ s.val) h)
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact ⟨⟨σ.val, hσ, σ.card_eq⟩, Finset.mem_univ _, KSimplex.ext rfl⟩
    · intro _ _; rfl
  have hnorm : ∑ σ : KSimplex topΓ k, (xTop σ) ^ 2 = ∑ σ : KSimplex Γ k, (x σ) ^ 2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : KSimplex topΓ k ↦ σ.val ∈ Γ)]
    have hz : ∑ σ ∈ Finset.univ.filter (fun σ : KSimplex topΓ k ↦ σ.val ∉ Γ), (xTop σ) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      simp [xTop, hσ]
    rw [hz, add_zero, ← sum_incl_eq]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [xTop, incl, σ.mem_faces]
  have hdown_le :
      ∑ ρ : KSimplex Γ (k - 1), ((boundaryMatrix Γ k).mulVec x ρ) ^ 2 ≤
        ∑ ρ : KSimplex topΓ (k - 1), ((boundaryMatrix topΓ k).mulVec xTop ρ) ^ 2 := by
    have heq : ∀ ρ : KSimplex Γ (k - 1),
        (boundaryMatrix Γ k).mulVec x ρ = (boundaryMatrix topΓ k).mulVec xTop (incl ρ) := by
      intro ρ
      simp only [Matrix.mulVec, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : KSimplex topΓ k ↦ σ.val ∈ Γ)]
      have hz : ∑ σ ∈ Finset.univ.filter (fun σ : KSimplex topΓ k ↦ σ.val ∉ Γ),
          boundaryMatrix topΓ k (incl ρ) σ * xTop σ = 0 := by
        refine Finset.sum_eq_zero fun σ hσ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        simp [xTop, hσ]
      rw [hz, add_zero, ← sum_incl_eq]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [xTop, incl, σ.mem_faces, ↓reduceDIte, boundaryMatrix_apply]
    simp_rw [heq]
    rw [sum_incl_eq (fun ρ ↦ ((boundaryMatrix topΓ k).mulVec xTop ρ) ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hup_le :
      ∑ ω : KSimplex Γ (k + 1), ((boundaryMatrixSucc Γ k).transpose.mulVec x ω) ^ 2 ≤
        ∑ ω : KSimplex topΓ (k + 1), ((boundaryMatrixSucc topΓ k).transpose.mulVec xTop ω) ^ 2 := by
    have heq : ∀ ω : KSimplex Γ (k + 1),
        (boundaryMatrixSucc Γ k).transpose.mulVec x ω =
          (boundaryMatrixSucc topΓ k).transpose.mulVec xTop (incl ω) := by
      intro ω
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : KSimplex topΓ k ↦ σ.val ∈ Γ)]
      have hz : ∑ σ ∈ Finset.univ.filter (fun σ : KSimplex topΓ k ↦ σ.val ∉ Γ),
          boundaryMatrixSucc topΓ k σ (incl ω) * xTop σ = 0 := by
        refine Finset.sum_eq_zero fun σ hσ ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        simp [xTop, hσ]
      rw [hz, add_zero, ← sum_incl_eq]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [xTop, incl, σ.mem_faces, ↓reduceDIte, boundaryMatrixSucc_apply]
    simp_rw [heq]
    rw [sum_incl_eq (fun ω ↦ ((boundaryMatrixSucc topΓ k).transpose.mulVec xTop ω) ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have htop_val :
      ∑ σ : KSimplex topΓ k, ∑ τ : KSimplex topΓ k,
          xTop σ * laplacianMatrix topΓ k σ τ * xTop τ =
        (n : ℝ) * ∑ σ : KSimplex topΓ k, (xTop σ) ^ 2 := by
    rw [laplacianMatrix_top_eq_smul_one hk]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ by ring
  calc
    ∑ σ, ∑ τ, x σ * laplacianMatrix Γ k σ τ * x τ
      = (∑ ρ : KSimplex Γ (k - 1), ((boundaryMatrix Γ k).mulVec x ρ) ^ 2) +
          (∑ ω : KSimplex Γ (k + 1), ((boundaryMatrixSucc Γ k).transpose.mulVec x ω) ^ 2) :=
        quad_form_laplacian Γ x
    _ ≤ (∑ ρ : KSimplex topΓ (k - 1), ((boundaryMatrix topΓ k).mulVec xTop ρ) ^ 2) +
          (∑ ω : KSimplex topΓ (k + 1),
            ((boundaryMatrixSucc topΓ k).transpose.mulVec xTop ω) ^ 2) :=
        add_le_add hdown_le hup_le
    _ = ∑ σ, ∑ τ, xTop σ * laplacianMatrix topΓ k σ τ * xTop τ :=
        (quad_form_laplacian topΓ xTop).symm
    _ = (n : ℝ) * ∑ σ : KSimplex topΓ k, (xTop σ) ^ 2 := htop_val
    _ = (n : ℝ) * ∑ σ : KSimplex Γ k, (x σ) ^ 2 := by rw [hnorm]

/-- The shifted Laplacian `H = I - \frac{1}{n} \Delta_k` is symmetric. -/
theorem matrixH_isSymm {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    (matrixH Γ k).IsSymm := by
  rw [matrixH_eq, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    (laplacianMatrix_isSymm Γ).eq]

/-- The shifted Laplacian `H = I - \frac{1}{n} \Delta_k` is Hermitian. -/
theorem matrixH_isHermitian {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n)) :
    (matrixH Γ k).IsHermitian := by
  ext σ τ
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (matrixH_isSymm Γ) σ) τ

/-- Every eigenvalue of `H = I - \frac{1}{n}\Delta_k` lies in `[0, 1]` for `k > 0`
(`main.tex:147, 214`). -/
theorem matrixH_eigenvalues_mem_Icc {n k : ℕ} (Γ : PreAbstractSimplicialComplex (Fin n))
    (hk : 0 < k) (i : KSimplex Γ k) :
    (matrixH_isHermitian Γ (k := k)).eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hkn : k + 1 ≤ n := by
      have := i.val.card_le_univ
      rw [i.card_eq, Fintype.card_fin] at this
      exact this
    exact Nat.cast_pos.mpr (by omega)
  let hH := matrixH_isHermitian Γ (k := k)
  let v : KSimplex Γ k → ℝ := fun σ ↦ (hH.eigenvectorBasis i).ofLp σ
  have hv_norm : ∑ σ : KSimplex Γ k, (v σ) ^ 2 = 1 := by
    have h := (hH.eigenvectorBasis.orthonormal).1 i
    rw [EuclideanSpace.norm_eq] at h
    have hsq : ∑ σ : KSimplex Γ k, ‖(hH.eigenvectorBasis i).ofLp σ‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) h
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at this
    simpa [v, Real.norm_eq_abs, sq_abs] using hsq
  have hv_eig : (matrixH Γ k).mulVec v = hH.eigenvalues i • v := by
    simpa [v] using hH.mulVec_eigenvectorBasis i
  have hquad_H :
      ∑ σ, ∑ τ, v σ * matrixH Γ k σ τ * v τ = hH.eigenvalues i := by
    have h1 : ∑ σ, ∑ τ, v σ * matrixH Γ k σ τ * v τ =
        ∑ σ, v σ * ((matrixH Γ k).mulVec v σ) := by
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ by ring
    rw [h1, hv_eig]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      ∑ σ, v σ * (hH.eigenvalues i * v σ)
        = hH.eigenvalues i * ∑ σ, (v σ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ ↦ by ring
      _ = hH.eigenvalues i := by rw [hv_norm, mul_one]
  have hquad_rel :
      ∑ σ, ∑ τ, v σ * matrixH Γ k σ τ * v τ =
        (∑ σ, (v σ) ^ 2) - (n : ℝ)⁻¹ *
          ∑ σ, ∑ τ, v σ * laplacianMatrix Γ k σ τ * v τ := by
    simp only [matrixH_apply]
    simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, sq]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ by ring
  rw [hquad_H, hv_norm] at hquad_rel
  have hnonneg := laplacianMatrix_quad_nonneg Γ v
  have hlen := laplacianMatrix_quad_le_n Γ hk v
  rw [hv_norm, mul_one] at hlen
  change 0 ≤ hH.eigenvalues i ∧ hH.eigenvalues i ≤ 1
  constructor
  · have : (n : ℝ)⁻¹ * ∑ σ, ∑ τ, v σ * laplacianMatrix Γ k σ τ * v τ ≤ (n : ℝ)⁻¹ * n :=
      mul_le_mul_of_nonneg_left hlen (inv_nonneg.mpr hn_pos.le)
    rw [inv_mul_cancel₀ hn_pos.ne'] at this
    linarith
  · have : 0 ≤ (n : ℝ)⁻¹ * ∑ σ, ∑ τ, v σ * laplacianMatrix Γ k σ τ * v τ :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) hnonneg
    linarith

/-- The trace of `H^\ell` equals the sum of `\ell`-th powers of eigenvalues of `H`. -/
theorem trace_matrixH_pow_eq_sum_eigenvalues {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) :
    (matrixH Γ k ^ ℓ).trace =
      ∑ i : KSimplex Γ k, ((matrixH_isHermitian Γ (k := k)).eigenvalues i) ^ ℓ := by
  let hH := matrixH_isHermitian Γ (k := k)
  let U := (hH.eigenvectorUnitary : Matrix (KSimplex Γ k) (KSimplex Γ k) ℝ)
  let D := Matrix.diagonal hH.eigenvalues
  have hspec : matrixH Γ k = U * D * star U := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hDpow : ∀ m : ℕ, D ^ m = Matrix.diagonal (fun i ↦ (hH.eigenvalues i) ^ m) := by
    intro m
    induction m with
    | zero => ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]
      rfl
  have hpow : ∀ m : ℕ, matrixH Γ k ^ m = U * D ^ m * star U := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, mul_one]
      exact (Unitary.coe_mul_star_self hH.eigenvectorUnitary).symm
    | succ m ih =>
      rw [pow_succ, ih, hspec]
      calc
        U * D ^ m * star U * (U * D * star U)
          = U * D ^ m * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
        _ = U * (D ^ m * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = U * D ^ (m + 1) * star U := by rw [← pow_succ]
  rw [hpow ℓ, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hDpow ℓ, Matrix.trace_diagonal]

/-- The normalized trace `\frac{1}{|S_k|} \tr(H^\ell)` lies in `[0, 1]` for every `k > 0`
(`main.tex:214`). -/
theorem normalizedTrace_matrixH_pow_mem_Icc {n k ℓ : ℕ}
    (Γ : PreAbstractSimplicialComplex (Fin n)) (hk : 0 < k) [Nonempty (KSimplex Γ k)] :
    (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (matrixH Γ k ^ ℓ).trace ∈ Set.Icc (0 : ℝ) 1 := by
  rw [trace_matrixH_pow_eq_sum_eigenvalues]
  have hcard_pos : (0 : ℝ) < (Fintype.card (KSimplex Γ k) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · refine mul_nonneg (inv_nonneg.mpr hcard_pos.le) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact pow_nonneg (matrixH_eigenvalues_mem_Icc Γ hk i).1 ℓ
  · have hsum_le : ∑ i : KSimplex Γ k,
        ((matrixH_isHermitian Γ (k := k)).eigenvalues i) ^ ℓ ≤
        (Fintype.card (KSimplex Γ k) : ℝ) := by
      calc
        ∑ i : KSimplex Γ k, ((matrixH_isHermitian Γ (k := k)).eigenvalues i) ^ ℓ
          ≤ ∑ _i : KSimplex Γ k, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have hmem := matrixH_eigenvalues_mem_Icc Γ hk i
            exact pow_le_one₀ hmem.1 hmem.2
        _ = (Fintype.card (KSimplex Γ k) : ℝ) := by simp
    calc
      (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ *
          ∑ i : KSimplex Γ k, ((matrixH_isHermitian Γ (k := k)).eigenvalues i) ^ ℓ
        ≤ (Fintype.card (KSimplex Γ k) : ℝ)⁻¹ * (Fintype.card (KSimplex Γ k) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hcard_pos.le)
      _ = 1 := inv_mul_cancel₀ hcard_pos.ne'

end Papers.arxiv_2509_16171
