module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05409.DirectionalPoincare
public import Papers.arxiv_2510_05409.SphereSU2
public import Papers.arxiv_2510_05409.TorusTwoApplications

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Lie.Exponential.Classification

/-!
# Global Solvability on Compact Lie Groups and Tube-Type Vector Fields on $\mathbb{T}^1 \times G$

This module formalizes Section 4 (`main.tex:886`) and Remark 2
(`main.tex:1092`) of Dattori da Silva and Pedroso Kowacs (`arXiv:2510.05409v1`):

1. **Global solvability of left-invariant multipliers (Section 4)**:
   * Definition 4.1 (`IsGloballySolvable`): solvability of `P u = f` in `C^\infty(G)` for every
     `f \in (\ker {}^t P)^0`.
   * Proposition 4.2 (`prop_kernel_annihi_range`): Fourier characterization of
     `(\ker {}^t P)^0` via column-wise range membership
     `\widehat{f}(\xi)_{\cdot j} \in \mathrm{ran}\sigma_P(\xi)`.
   * Proposition 4.3 (`prop_globally_solvable`): `P` is globally solvable if and only if
     `\lambda_{\min}^{>0}[\sigma_P(\xi)] \ge C \langle \xi \rangle^{-k}` for every
     `\sigma_P(\xi) \ne 0`.
   * Corollary 4.4 (`coro_globally_solvable_iff_directional_poincare`): equivalence between global
     solvability of `P` and the directional Poincaré inequality for some `\delta \ge 1`.
   * Corollary 4.5 (`coro_GS_sphere`): every real left-invariant vector field on
     `SU(2) \cong \mathbb{S}^3` is globally solvable.
2. **Normal symbols, kernel annihilators (Remark 2), and product Lie fields**:
   * Remark 2 (`remark_normal_ran_ker`): equality
     `(\ker {}^t P)^0 = (\ker P|_{H^1(G)})^\perp \cap C^\infty(G)` for normal symbols.
   * Tube product Lie group and left-invariant vector fields (`tubeProdIsManifold`,
     `tubeProdLieGroup`, `tubePartialT`, `tubeLiftX`, `tubeLieVectorField0`).

## Main declarations

* `Papers.arxiv_2510_05409.IsGloballySolvable`
* `Papers.arxiv_2510_05409.prop_kernel_annihi_range`,
  `Papers.arxiv_2510_05409.prop_globally_solvable`,
  `Papers.arxiv_2510_05409.coro_globally_solvable_iff_directional_poincare`,
  `Papers.arxiv_2510_05409.coro_GS_sphere`
* `Papers.arxiv_2510_05409.remark_normal_ran_ker`
* `Papers.arxiv_2510_05409.tubeProdIsManifold`,
  `Papers.arxiv_2510_05409.tubeProdLieGroup`,
  `Papers.arxiv_2510_05409.tubePartialT`,
  `Papers.arxiv_2510_05409.tubeLiftX`,
  `Papers.arxiv_2510_05409.tubeLieVectorField0`

## Source correspondence

* `main.tex`:
  * Definition 4.1 & Proposition 4.2: `IsGloballySolvable`,
    `prop_kernel_annihi_range`.
  * Proposition 4.3: `prop_globally_solvable`.
  * Corollary 4.4 & Corollary 4.5:
    `coro_globally_solvable_iff_directional_poincare`, `coro_GS_sphere`.
  * Remark 2: `remark_normal_ran_ker`.
-/

public section

open MeasureTheory Filter Matrix Real
open scoped InnerProductSpace BigOperators ENNReal

namespace Papers.arxiv_2510_05409

/-! ### 1. Global solvability of Fourier multipliers (Section 4) -/

section GlobalSolvability

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- Re-index a square matrix along an equality of dimensions `d₁ = d₂`. -/
def recastMat {d₁ d₂ : ℕ} (hd : d₁ = d₂) (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    Matrix (Fin d₂) (Fin d₂) ℂ :=
  Matrix.of fun r c => A ⟨r.1, hd ▸ r.2⟩ ⟨c.1, hd ▸ c.2⟩

@[scoped simp]
theorem recastMat_apply {d₁ d₂ : ℕ} (hd : d₁ = d₂) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (r c : Fin d₂) :
    recastMat hd A r c = A ⟨r.1, hd ▸ r.2⟩ ⟨c.1, hd ▸ c.2⟩ := (rfl)

@[simp]
theorem recastMat_refl {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    recastMat rfl A = A := by
  ext r c; rfl

theorem recastMat_mul {d₁ d₂ : ℕ} (hd : d₁ = d₂) (A B : Matrix (Fin d₁) (Fin d₁) ℂ) :
    recastMat hd (A * B) = recastMat hd A * recastMat hd B := by
  subst hd; simp

theorem recastMat_transpose {d₁ d₂ : ℕ} (hd : d₁ = d₂) (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    recastMat hd Aᵀ = (recastMat hd A)ᵀ := by
  subst hd; simp

/-- Fourier duality pairing (Eq. (4.1)):
`\langle u, f \rangle = \sum_{[\xi]} d_\xi`
`\mathrm{Tr}(\widehat{f}(\xi) \widehat{u}(\overline{\xi})^t)`
relative to the contragredient involution `conjIdx : ι ≃ ι` (`d_{\overline{\xi}} = d_\xi`). -/
noncomputable def fourierDualityPair (conjIdx : ι ≃ ι)
    (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (u f : FourierSeq models) : ℂ :=
  ∑' i : ι, ((models i).dim : ℂ) *
    Matrix.trace (f i * (recastMat (hdim i) (u (conjIdx i)))ᵀ)

theorem fourierDualityPair_def (conjIdx : ι ≃ ι)
    (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (u f : FourierSeq models) :
    fourierDualityPair conjIdx hdim u f =
      ∑' i : ι, ((models i).dim : ℂ) *
        Matrix.trace (f i * (recastMat (hdim i) (u (conjIdx i)))ᵀ) := (rfl)

/-- Symbol of the formal transpose `{}^t P`: `\sigma_{{}^t P}(\xi) = \sigma_P(\overline{\xi})^t`. -/
def transposeDualSymbol (conjIdx : ι ≃ ι)
    (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ) (i : ι) :
    Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ :=
  recastMat (hdim i) (σ (conjIdx i))ᵀ

theorem transposeDualSymbol_apply (conjIdx : ι ≃ ι)
    (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ) (i : ι)
    (r c : Fin (models i).dim) :
    transposeDualSymbol conjIdx hdim σ i r c =
      σ (conjIdx i) ⟨c.1, Nat.lt_of_lt_of_eq c.2 (hdim i).symm⟩
        ⟨r.1, Nat.lt_of_lt_of_eq r.2 (hdim i).symm⟩ := (rfl)

private lemma entry_eq_of_eq
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
    {i₁ i₂ : ι} (hi : i₁ = i₂)
    (r₁ : Fin (models i₁).dim) (c₁ : Fin (models i₁).dim)
    (r₂ : Fin (models i₂).dim) (c₂ : Fin (models i₂).dim)
    (hr : r₁.1 = r₂.1) (hc : c₁.1 = c₂.1) :
    σ i₁ r₁ c₁ = σ i₂ r₂ c₂ := by
  subst hi
  congr 1 <;> exact Fin.ext ‹_›

/-- Duality identity `\langle u, P f \rangle = \langle {}^t P u, f \rangle`. -/
theorem fourierDualityPair_apply_right (conjIdx : ι ≃ ι)
    (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (hinv : ∀ i : ι, conjIdx (conjIdx i) = i)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
    (u f : FourierSeq models) :
    fourierDualityPair conjIdx hdim u (multiplierApply σ f) =
      fourierDualityPair conjIdx hdim
        (multiplierApply (transposeDualSymbol conjIdx hdim σ) u) f := by
  simp only [fourierDualityPair]
  refine tsum_congr fun i => ?_
  congr 1
  rw [multiplierApply_apply, multiplierApply_apply, transposeDualSymbol]
  have hcast :
      recastMat (hdim i)
        (recastMat (hdim (conjIdx i)) (σ (conjIdx (conjIdx i)))ᵀ * u (conjIdx i)) =
      (σ i)ᵀ * recastMat (hdim i) (u (conjIdx i)) := by
    ext r c
    simp only [recastMat, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hdim_eq : (models (conjIdx i)).dim = (models i).dim := hdim i
    refine Finset.sum_bij (fun k _ => ⟨k.1, hdim_eq ▸ k.2⟩) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_univ _
    · intro k₁ _ k₂ _ hk
      exact Fin.ext (Fin.mk.inj hk)
    · intro k _
      exact ⟨⟨k.1, hdim_eq.symm ▸ k.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro k _
      congr 1
      exact entry_eq_of_eq σ (hinv i) _ _ _ _ rfl rfl
  rw [hcast, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm]

/-- Annihilator of the transpose kernel (`(\ker {}^t P)^0` in Definition 4.1):
sequences `f` orthogonal to every distribution `u \in \ker {}^t P`. -/
@[expose] def InKerTransposeAnnihilator (ν : ι → ℝ) (conjIdx : ι ≃ ι)
    (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
    (f : FourierSeq models) : Prop :=
  ∀ u : FourierSeq models, MemDistribution ν u →
    multiplierApply (transposeDualSymbol conjIdx hdim σ) u = 0 →
    fourierDualityPair conjIdx hdim u f = 0

/-- **Definition 4.1 (`IsGloballySolvable`)**:
A left-invariant operator `P` with matrix symbol `\sigma` is globally solvable if for every
`f \in C^\infty(G) \cap (\ker {}^t P)^0` there exists `u \in C^\infty(G)` such that `P u = f`. -/
@[expose] def IsGloballySolvable (ν : ι → ℝ) (conjIdx : ι ≃ ι)
    (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ) : Prop :=
  ∀ f : FourierSeq models, MemSmooth ν f →
    InKerTransposeAnnihilator ν conjIdx hdim σ f →
    ∃ u : FourierSeq models, MemSmooth ν u ∧ multiplierApply σ u = f

/-- **Proposition 4.2**:
A sequence `f` belongs to `(\ker {}^t P)^0` if and only if for every `[\xi] \in \widehat{G}` and
every column index `1 \le j \le d_\xi`, the `j`-th column of `\widehat{f}(\xi)` lies in
`\mathrm{ran} \sigma_P(\xi)`. -/
theorem prop_kernel_annihi_range {ν : ι → ℝ}
    (conjIdx : ι ≃ ι) (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (hinv : ∀ i : ι, conjIdx (conjIdx i) = i)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
    (f : FourierSeq models) :
    InKerTransposeAnnihilator ν conjIdx hdim σ f ↔
      ∀ (i : ι) (j : Fin (models i).dim),
        (WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
          EuclideanSpace ℂ (Fin (models i).dim)) ∈
          LinearMap.range (Matrix.toEuclideanLin (σ i)) := by
  classical
  constructor
  · intro hann i j
    have hrange_orth :
        (LinearMap.range (Matrix.toEuclideanLin (σ i)))ᗮᗮ =
          LinearMap.range (Matrix.toEuclideanLin (σ i)) :=
      Submodule.orthogonal_orthogonal _
    rw [← hrange_orth, Submodule.mem_orthogonal]
    intro v hv
    rw [Submodule.mem_orthogonal] at hv
    let uj : FourierSeq models := fun η =>
      if h : η = conjIdx i then
        Matrix.of fun r c =>
          if c.1 = j.1 then starRingEnd ℂ (v ⟨r.1, (h ▸ hdim i) ▸ r.2⟩) else 0
      else 0
    have huj_dist : MemDistribution ν uj := by
      refine ⟨0, summable_of_ne_finset_zero (s := {conjIdx i}) fun η hη => ?_⟩
      rw [Finset.mem_singleton] at hη
      simp [uj, hη]
    have huj_ker : multiplierApply (transposeDualSymbol conjIdx hdim σ) uj = 0 := by
      ext η r c
      rw [multiplierApply_apply, Pi.zero_apply, Matrix.zero_apply]
      by_cases hη : η = conjIdx i
      · subst hη
        simp only [Matrix.mul_apply, uj, ↓reduceDIte, transposeDualSymbol, recastMat,
          Matrix.of_apply, Matrix.transpose_apply]
        by_cases hc : c.1 = j.1
        · simp only [hc, ↓reduceIte]
          let r' : Fin (models i).dim := ⟨r.1, (hdim i) ▸ r.2⟩
          have hcol_mem :
              (WithLp.toLp 2 (fun k : Fin (models i).dim => σ i k r') :
                EuclideanSpace ℂ (Fin (models i).dim)) ∈
                LinearMap.range (Matrix.toEuclideanLin (σ i)) := by
            refine ⟨EuclideanSpace.single r' 1, ?_⟩
            ext k
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]
          have horth := hv _ hcol_mem
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth
          have hdim_eq : (models (conjIdx i)).dim = (models i).dim := hdim i
          have hbij :
              (∑ k : Fin (models (conjIdx i)).dim,
                σ (conjIdx (conjIdx i))
                  ⟨k.1, Nat.lt_of_lt_of_eq k.2 (hdim (conjIdx i)).symm⟩
                  ⟨r.1, Nat.lt_of_lt_of_eq r.2 (hdim (conjIdx i)).symm⟩ *
                star (v.ofLp ⟨k.1, Nat.lt_of_lt_of_eq k.2 hdim_eq⟩)) =
              ∑ k : Fin (models i).dim,
                star (v.ofLp k) * σ i k r' := by
            refine Finset.sum_bij
              (fun k _ => (⟨k.1, Nat.lt_of_lt_of_eq k.2 hdim_eq⟩ : Fin (models i).dim))
              ?_ ?_ ?_ ?_
            · intro k _; exact Finset.mem_univ _
            · intro k₁ _ k₂ _ hk; exact Fin.ext (Fin.mk.inj hk)
            · intro k _
              exact ⟨⟨k.1, Nat.lt_of_lt_of_eq k.2 hdim_eq.symm⟩, Finset.mem_univ _, Fin.ext rfl⟩
            · intro k _
              rw [mul_comm]
              congr 1
              exact entry_eq_of_eq σ (hinv i) _ _ _ _ rfl rfl
          simp only [starRingEnd_apply]
          rw [hbij]
          have horth' := congrArg star horth
          simp only [star_sum, star_mul', Pi.star_apply, star_star, star_zero] at horth'
          simpa only [mul_comm] using horth'
        · simp [hc]
      · simp [uj, hη]
    have hpair0 := hann uj huj_dist huj_ker
    rw [fourierDualityPair, tsum_eq_single i] at hpair0
    · have hdim_ne : ((models i).dim : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (models i).dim_pos.ne'
      have htr0 : Matrix.trace (f i * (recastMat (hdim i) (uj (conjIdx i)))ᵀ) = 0 :=
        (mul_eq_zero.mp hpair0).resolve_left hdim_ne
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ← htr0]
      dsimp only [uj]
      rw [dite_eq_left rfl]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        recastMat, Matrix.of_apply, mul_ite, mul_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb
        have hb0 : b.1 ≠ j.1 := fun h => hb (Fin.ext h)
        simp [hb0]
      · intro hj_not
        exact absurd (Finset.mem_univ j) hj_not
    · intro η hη
      have hconj_ne : conjIdx η ≠ conjIdx i := fun h => hη (conjIdx.injective h)
      dsimp only [uj]
      rw [dite_eq_right hconj_ne]
      simp [recastMat, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  · intro hrange u _ huker
    rw [fourierDualityPair]
    have hzero_fn :
        (fun i : ι => ((models i).dim : ℂ) *
          Matrix.trace (f i * (recastMat (hdim i) (u (conjIdx i)))ᵀ)) = 0 := by
      ext i
      rw [Pi.zero_apply]
      suffices htr : Matrix.trace (f i * (recastMat (hdim i) (u (conjIdx i)))ᵀ) = 0 by
        rw [htr, mul_zero]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, recastMat,
        Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      obtain ⟨w, hw⟩ := hrange i j
      have hw_entry : ∀ a : Fin (models i).dim,
          f i a j = ∑ k : Fin (models i).dim, σ i a k * w k := by
        intro a
        have ha := congrArg (fun z : EuclideanSpace ℂ (Fin (models i).dim) => z a) hw
        simpa [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct] using ha.symm
      simp_rw [hw_entry, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hmul_assoc :
          (∑ a : Fin (models i).dim, σ i a k * w k *
            u (conjIdx i) ⟨a.1, (hdim i).symm ▸ a.2⟩ ⟨j.1, (hdim i).symm ▸ j.2⟩) =
          w k * ∑ a : Fin (models i).dim,
            σ i a k * u (conjIdx i) ⟨a.1, (hdim i).symm ▸ a.2⟩ ⟨j.1, (hdim i).symm ▸ j.2⟩ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
      rw [hmul_assoc]
      have hker_entry := congrFun (congrFun (congrFun huker (conjIdx i))
        ⟨k.1, (hdim i).symm ▸ k.2⟩) ⟨j.1, (hdim i).symm ▸ j.2⟩
      rw [multiplierApply_apply, Pi.zero_apply, Matrix.zero_apply, Matrix.mul_apply] at hker_entry
      have hsum_eq :
          (∑ a : Fin (models i).dim,
            σ i a k * u (conjIdx i) ⟨a.1, (hdim i).symm ▸ a.2⟩ ⟨j.1, (hdim i).symm ▸ j.2⟩) =
          ∑ r : Fin (models (conjIdx i)).dim,
            transposeDualSymbol conjIdx hdim σ (conjIdx i) ⟨k.1, (hdim i).symm ▸ k.2⟩ r *
              u (conjIdx i) r ⟨j.1, (hdim i).symm ▸ j.2⟩ := by
        have hdim_eq : (models (conjIdx i)).dim = (models i).dim := hdim i
        refine Finset.sum_bij (fun a _ => ⟨a.1, hdim_eq.symm ▸ a.2⟩) ?_ ?_ ?_ ?_
        · intro a _; exact Finset.mem_univ _
        · intro a₁ _ a₂ _ ha; exact Fin.ext (Fin.mk.inj ha)
        · intro r _
          exact ⟨⟨r.1, hdim_eq ▸ r.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro a _
          simp only [transposeDualSymbol, recastMat, Matrix.of_apply, Matrix.transpose_apply]
          congr 1
          exact (entry_eq_of_eq σ (hinv i)
            ⟨a.1, Nat.lt_of_lt_of_eq a.2 (congrArg (fun m => (models m).dim) (hinv i).symm)⟩
            ⟨k.1, Nat.lt_of_lt_of_eq k.2 (congrArg (fun m => (models m).dim) (hinv i).symm)⟩
            a k rfl rfl).symm
      rw [hsum_eq, hker_entry, mul_zero]
    rw [hzero_fn]
    exact tsum_zero

/-- **Proposition 4.3**:
A left-invariant Fourier multiplier `P` with matrix symbol `\sigma` is globally solvable if and
only if there exist `C, k > 0` such that
`\lambda_{\min}^{>0}[\sigma_P(\xi)] \ge C \langle \xi \rangle^{-k}` for every
`[\xi] \in \widehat{G}` with `\sigma_P(\xi) \ne 0`. -/
theorem prop_globally_solvable {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (hfin : ∀ R : ℝ, Set.Finite {i : ι | ν i ≤ R})
    (conjIdx : ι ≃ ι) (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (hinv : ∀ i : ι, conjIdx (conjIdx i) = i)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ) :
    IsGloballySolvable ν conjIdx hdim σ ↔
      ∃ C > 0, ∃ k : ℕ, 0 < k ∧ ∀ i : ι, σ i ≠ 0 →
        C * (laplacianWeight (ν i)) ^ (-(k : ℝ)) ≤ smallestPosSingularValue (σ i) := by
  classical
  constructor
  · intro hgs
    by_contra hnot
    simp only [not_exists, not_and, not_forall, not_le] at hnot
    -- Construct a sequence of distinct indices violating `C * ⟨ν_i⟩^{-n} ≤ λ_min^{>0}`.
    have hex_step : ∀ (S : Finset ι) (n : ℕ),
        ∃ i ∉ S, σ i ≠ 0 ∧
          smallestPosSingularValue (σ i) < (laplacianWeight (ν i)) ^ (-(n + 1 : ℝ)) := by
      intro S n
      let Spos : Finset ι := S.filter fun i => σ i ≠ 0
      let c₀ : ℝ := if hS : Spos.Nonempty then
        Spos.inf' hS fun i =>
          smallestPosSingularValue (σ i) * (laplacianWeight (ν i)) ^ (n + 1 : ℝ)
        else 1
      have hc₀_pos : 0 < c₀ := by
        dsimp [c₀]
        split_ifs with hS
        · rw [Finset.lt_inf'_iff]
          intro i hi
          have hσi : σ i ≠ 0 := (Finset.mem_filter.mp hi).2
          exact mul_pos (smallestPosSingularValue_pos hσi)
            (Real.rpow_pos_of_pos (laplacianWeight_pos (hν i)) _)
        · exact zero_lt_one
      let C : ℝ := min 1 (c₀ / 2)
      have hC_pos : 0 < C := lt_min zero_lt_one (half_pos hc₀_pos)
      obtain ⟨i, hσi, hlt⟩ := hnot C hC_pos (n + 1) (Nat.succ_pos n)
      push_cast at hlt
      have hi_notMem : i ∉ S := by
        intro hiS
        have hiSpos : i ∈ Spos := Finset.mem_filter.mpr ⟨hiS, hσi⟩
        have hSpos_ne : Spos.Nonempty := ⟨i, hiSpos⟩
        have hinf :
            c₀ ≤ smallestPosSingularValue (σ i) * (laplacianWeight (ν i)) ^ (n + 1 : ℝ) := by
          dsimp [c₀]; rw [dite_eq_left hSpos_ne]
          exact Finset.inf'_le _ hiSpos
        have hw_pos : 0 < (laplacianWeight (ν i)) ^ (n + 1 : ℝ) :=
          Real.rpow_pos_of_pos (laplacianWeight_pos (hν i)) _
        have hle1 :
            C * (laplacianWeight (ν i)) ^ (-(n + 1 : ℝ)) ≤ smallestPosSingularValue (σ i) := by
          calc C * (laplacianWeight (ν i)) ^ (-(n + 1 : ℝ))
              ≤ c₀ * (laplacianWeight (ν i)) ^ (-(n + 1 : ℝ)) := by
                refine mul_le_mul_of_nonneg_right ?_
                  (Real.rpow_nonneg (laplacianWeight_pos (hν i)).le _)
                exact (min_le_right 1 (c₀ / 2)).trans (half_le_self hc₀_pos.le)
            _ ≤ (smallestPosSingularValue (σ i) * (laplacianWeight (ν i)) ^ (n + 1 : ℝ)) *
                  (laplacianWeight (ν i)) ^ (-(n + 1 : ℝ)) :=
                mul_le_mul_of_nonneg_right hinf
                  (Real.rpow_nonneg (laplacianWeight_pos (hν i)).le _)
            _ = smallestPosSingularValue (σ i) := by
                rw [mul_assoc, ← Real.rpow_add (laplacianWeight_pos (hν i)), add_neg_cancel,
                  Real.rpow_zero, mul_one]
        linarith
      refine ⟨i, hi_notMem, hσi, ?_⟩
      calc smallestPosSingularValue (σ i)
          < C * (laplacianWeight (ν i)) ^ (-(n + 1 : ℝ)) := hlt
        _ ≤ 1 * (laplacianWeight (ν i)) ^ (-(n + 1 : ℝ)) :=
            mul_le_mul_of_nonneg_right (min_le_left 1 (c₀ / 2))
              (Real.rpow_nonneg (laplacianWeight_pos (hν i)).le _)
        _ = (laplacianWeight (ν i)) ^ (-(n + 1 : ℝ)) := one_mul _
    -- Build pairwise distinct `idx : ℕ → ι` violating `⟨ν (idx n)⟩ ^ (-(n + 1))`.
    let prevSet : ℕ → Finset ι := Nat.rec ∅ fun n S => insert (Classical.choose (hex_step S n)) S
    let idx : ℕ → ι := fun n => Classical.choose (hex_step (prevSet n) n)
    have hidx_spec : ∀ n : ℕ, idx n ∉ prevSet n ∧ σ (idx n) ≠ 0 ∧
        smallestPosSingularValue (σ (idx n)) < (laplacianWeight (ν (idx n))) ^ (-(n + 1 : ℝ)) :=
      fun n => Classical.choose_spec (hex_step (prevSet n) n)
    have hprev_mono : ∀ {m n : ℕ}, m ≤ n → prevSet m ⊆ prevSet n := by
      intro m n hmn
      induction hmn with
      | refl => exact Finset.Subset.refl _
      | step _ ih => exact ih.trans (Finset.subset_insert _ _)
    have hidx_mem_succ : ∀ n : ℕ, idx n ∈ prevSet (n + 1) :=
      fun n => Finset.mem_insert_self _ _
    have hidx_inj : Function.Injective idx := by
      intro m n hmn
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : prevSet (m + 1) ⊆ prevSet n := hprev_mono (Nat.succ_le_of_lt hlt)
        exact (hidx_spec n).1 (hmn ▸ hsub (hidx_mem_succ m))
      · have hsub : prevSet (n + 1) ⊆ prevSet m := hprev_mono (Nat.succ_le_of_lt hgt)
        exact (hidx_spec m).1 (hmn.symm ▸ hsub (hidx_mem_succ n))
    have hunit_ex : ∀ n : ℕ, ∃ v : EuclideanSpace ℂ (Fin (models (idx n)).dim),
        v ∈ (Matrix.toEuclideanLin (σ (idx n))).kerᗮ ∧
          ‖v‖ = 1 ∧ ‖Matrix.toEuclideanLin (σ (idx n)) v‖ = smallestPosSingularValue (σ (idx n)) :=
      fun n => exists_unit_mem_orthKer_norm_apply_eq_smallestPosSingularValue (hidx_spec n).2.1
    let vn : ∀ n : ℕ, EuclideanSpace ℂ (Fin (models (idx n)).dim) :=
      fun n => Classical.choose (hunit_ex n)
    have hvn_spec : ∀ n : ℕ,
        vn n ∈ (Matrix.toEuclideanLin (σ (idx n))).kerᗮ ∧
          ‖vn n‖ = 1 ∧
          ‖Matrix.toEuclideanLin (σ (idx n)) (vn n)‖ = smallestPosSingularValue (σ (idx n)) :=
      fun n => Classical.choose_spec (hunit_ex n)
    let z0 : ∀ n : ℕ, Fin (models (idx n)).dim :=
      fun n => ⟨0, (models (idx n)).dim_pos⟩
    let dimScale : ℕ → ℂ := fun n => (((Real.sqrt ((models (idx n)).dim))⁻¹ : ℝ) : ℂ)
    let col0 : ∀ n : ℕ, Fin (models (idx n)).dim → ℂ :=
      fun n r => dimScale n * Matrix.toEuclideanLin (σ (idx n)) (vn n) r
    have hcol0_eq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
        (r₁ : Fin (models (idx m₁)).dim) (r₂ : Fin (models (idx m₂)).dim),
        r₁.1 = r₂.1 → col0 m₁ r₁ = col0 m₂ r₂ := by
      intro m₁ m₂ hm r₁ r₂ hr
      subst hm
      congr 1
      exact Fin.ext hr
    let f : FourierSeq models := fun i =>
      if h : ∃ n : ℕ, idx n = i then
        let n := Classical.choose h
        have hn : idx n = i := Classical.choose_spec h
        Matrix.of fun r c =>
          if c.1 = 0 then
            col0 n ⟨r.1, Nat.lt_of_lt_of_eq r.2 (congrArg (fun j => (models j).dim) hn.symm)⟩
          else 0
      else 0
    have hf_at : ∀ n : ℕ,
        f (idx n) = Matrix.of fun r c =>
          if c.1 = 0 then dimScale n * Matrix.toEuclideanLin (σ (idx n)) (vn n) r else 0 := by
      intro n
      have hex : ∃ m : ℕ, idx m = idx n := ⟨n, rfl⟩
      have hm : Classical.choose hex = n := hidx_inj (Classical.choose_spec hex)
      dsimp [f]
      rw [dite_eq_left hex]
      ext r c
      simp only [Matrix.of_apply]
      split_ifs with hc
      · exact hcol0_eq hm _ r rfl
      · rfl
    have hf_dim_hs_sq : ∀ n : ℕ,
        ((models (idx n)).dim : ℝ) * hsNorm (f (idx n)) ^ 2 =
          smallestPosSingularValue (σ (idx n)) ^ 2 := by
      intro n
      have hsq : hsNorm (f (idx n)) ^ 2 =
          (((models (idx n)).dim : ℝ))⁻¹ * smallestPosSingularValue (σ (idx n)) ^ 2 := by
        rw [hsNorm_sq, hf_at n]
        have hcol0 :
            (∑ r : Fin (models (idx n)).dim, ∑ c : Fin (models (idx n)).dim,
              ‖(Matrix.of fun r' (c' : Fin (models (idx n)).dim) =>
                if c'.1 = 0 then dimScale n * Matrix.toEuclideanLin (σ (idx n)) (vn n) r' else 0)
                r c‖ ^ 2) =
            (((models (idx n)).dim : ℝ))⁻¹ *
              ∑ r : Fin (models (idx n)).dim,
                ‖Matrix.toEuclideanLin (σ (idx n)) (vn n) r‖ ^ 2 := by
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single (z0 n)]
          · simp only [Matrix.of_apply, z0, ↓reduceIte, norm_mul, mul_pow, ← Finset.mul_sum]
            congr 1
            dsimp [dimScale]
            rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
              inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          · intro c _ hc
            refine Finset.sum_eq_zero fun r _ => ?_
            have hc0 : c.1 ≠ 0 := fun h => hc (Fin.ext h)
            simp [hc0]
          · intro hz; exact absurd (Finset.mem_univ (z0 n)) hz
        rw [hcol0, ← EuclideanSpace.norm_sq_eq, (hvn_spec n).2.2]
      have hdim_ne : ((models (idx n)).dim : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (models (idx n)).dim_pos.ne'
      rw [hsq, ← mul_assoc, mul_inv_cancel₀ hdim_ne, one_mul]
    have hf_smooth : MemSmooth ν f := by
      intro s
      rw [memSobolev_def]
      let S4 : Finset ℕ := ((hfin 4).preimage hidx_inj.injOn).toFinset
      let M : ℕ := max (S4.sup id + 1) (2 * Nat.ceil |s| + 1)
      have hsum_nat : Summable fun n : ℕ =>
          ((models (idx n)).dim : ℝ) * (laplacianWeight (ν (idx n))) ^ (2 * s) *
            hsNorm (f (idx n)) ^ 2 := by
        rw [← summable_nat_add_iff M]
        refine Summable.of_nonneg_of_le (fun k =>
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
              (Real.rpow_nonneg (laplacianWeight_pos (hν _)).le _)) (sq_nonneg _))
          (fun k => ?_)
          ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left
            ((1 / 2 : ℝ) ^ M))
        have hn : M ≤ k + M := Nat.le_add_left M k
        have hnS4 : k + M ∉ S4 := by
          intro hmem
          have hle := Finset.le_sup (f := id) hmem
          dsimp [id] at hle
          have hM : S4.sup id + 1 ≤ k + M := (le_max_left _ _).trans hn
          omega
        have hν_gt4 : 4 < ν (idx (k + M)) := by
          by_contra hle4
          push Not at hle4
          apply hnS4
          rw [Set.Finite.mem_toFinset]
          exact hle4
        have hw_ge2 : (2 : ℝ) ≤ laplacianWeight (ν (idx (k + M))) := by
          rw [laplacianWeight_def]
          calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
            _ ≤ Real.sqrt (1 + ν (idx (k + M))) := Real.sqrt_le_sqrt (by linarith)
        have hhs_le : ((models (idx (k + M))).dim : ℝ) * hsNorm (f (idx (k + M))) ^ 2 ≤
            (laplacianWeight (ν (idx (k + M)))) ^ (-2 * ((k + M : ℕ) + 1 : ℝ)) := by
          rw [hf_dim_hs_sq (k + M)]
          have hlt := (hidx_spec (k + M)).2.2
          have hsq : smallestPosSingularValue (σ (idx (k + M))) ^ 2 ≤
              ((laplacianWeight (ν (idx (k + M)))) ^ (-((k + M : ℕ) + 1 : ℝ))) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (smallestPosSingularValue_nonneg _),
                abs_of_nonneg (Real.rpow_nonneg (laplacianWeight_pos (hν _)).le _)]
              exact hlt.le)
          refine hsq.trans (le_of_eq ?_)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (laplacianWeight_pos (hν _)).le]
          congr 1; ring
        have hexp_le :
            2 * s + -2 * ((k + M : ℕ) + 1 : ℝ) ≤ -((k + M : ℕ) : ℝ) := by
          have h2s : 2 * s ≤ 2 * |s| := by linarith [le_abs_self s]
          have h2ceil : 2 * |s| ≤ 2 * (Nat.ceil |s| : ℝ) := by linarith [Nat.le_ceil |s|]
          have hM2 : 2 * (Nat.ceil |s| : ℝ) + 1 ≤ ((k + M : ℕ) : ℝ) := by
            exact_mod_cast (le_max_right (S4.sup id + 1) (2 * Nat.ceil |s| + 1)).trans hn
          linarith
        calc ((models (idx (k + M))).dim : ℝ) *
                (laplacianWeight (ν (idx (k + M)))) ^ (2 * s) * hsNorm (f (idx (k + M))) ^ 2
            = (laplacianWeight (ν (idx (k + M)))) ^ (2 * s) *
                (((models (idx (k + M))).dim : ℝ) * hsNorm (f (idx (k + M))) ^ 2) := by ring
          _ ≤ (laplacianWeight (ν (idx (k + M)))) ^ (2 * s) *
                (laplacianWeight (ν (idx (k + M)))) ^ (-2 * ((k + M : ℕ) + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_left hhs_le
                (Real.rpow_nonneg (laplacianWeight_pos (hν _)).le _)
          _ = (laplacianWeight (ν (idx (k + M)))) ^ (2 * s + -2 * ((k + M : ℕ) + 1 : ℝ)) := by
              rw [← Real.rpow_add (laplacianWeight_pos (hν _))]
          _ ≤ (laplacianWeight (ν (idx (k + M)))) ^ (-((k + M : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (one_le_laplacianWeight (hν _)) hexp_le
          _ ≤ (2 : ℝ) ^ (-((k + M : ℕ) : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos zero_lt_two hw_ge2 (by linarith)
          _ = (1 / 2 : ℝ) ^ M * (1 / 2 : ℝ) ^ k := by
              rw [← Real.rpow_natCast, Real.rpow_neg zero_le_two, ← inv_rpow zero_le_two,
                one_div, Real.rpow_natCast, pow_add, mul_comm, Real.rpow_natCast]
      refine (hidx_inj.summable_iff fun i hi => ?_).mp hsum_nat
      rw [Set.mem_range] at hi
      have hf0 : f i = 0 := by dsimp [f]; rw [dite_eq_right hi]
      simp [hf0]
    have hf_ann : InKerTransposeAnnihilator ν conjIdx hdim σ f := by
      rw [prop_kernel_annihi_range conjIdx hdim hinv]
      intro i j
      by_cases hex : ∃ n : ℕ, idx n = i
      · obtain ⟨n, rfl⟩ := hex
        rw [hf_at n]
        by_cases hj : j.1 = 0
        · refine ⟨dimScale n • vn n, ?_⟩
          ext r
          simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, hj]
        · refine ⟨0, ?_⟩
          ext r
          simp [hj]
      · have hf0 : f i = 0 := by dsimp [f]; rw [dite_eq_right hex]
        refine ⟨0, ?_⟩
        ext r
        simp [hf0]
    obtain ⟨u, hu_smooth, hPu⟩ := hgs f hf_smooth hf_ann
    have hu_ge1 : ∀ n : ℕ, 1 ≤ ((models (idx n)).dim : ℝ) * hsNorm (u (idx n)) ^ 2 := by
      intro n
      have hcol_eq :
          Matrix.toEuclideanLin (σ (idx n))
            (WithLp.toLp 2 (fun r : Fin (models (idx n)).dim => u (idx n) r (z0 n))) =
          Matrix.toEuclideanLin (σ (idx n)) (dimScale n • vn n) := by
        ext r
        have h1r := congrFun (congrFun (congrFun hPu (idx n)) r) (z0 n)
        rw [multiplierApply_apply, hf_at n] at h1r
        simp only [Matrix.of_apply, z0, ↓reduceIte, Matrix.mul_apply] at h1r
        rw [map_smul, PiLp.smul_apply, smul_eq_mul, ← h1r]
        simp [z0, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      let u0 : EuclideanSpace ℂ (Fin (models (idx n)).dim) :=
        WithLp.toLp 2 (fun r : Fin (models (idx n)).dim => u (idx n) r (z0 n))
      let w0 : EuclideanSpace ℂ (Fin (models (idx n)).dim) := u0 - dimScale n • vn n
      have hw0_ker : w0 ∈ LinearMap.ker (Matrix.toEuclideanLin (σ (idx n))) := by
        rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact hcol_eq
      have horth : ⟪dimScale n • vn n, w0⟫_ℂ = 0 := by
        rw [inner_smul_left,
          inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp (hvn_spec n).1 w0 hw0_ker),
          mul_zero]
      have hu0_split : u0 = dimScale n • vn n + w0 := by simp [w0]
      have hpyth : ‖u0‖ ^ 2 = ‖dimScale n • vn n‖ ^ 2 + ‖w0‖ ^ 2 := by
        rw [hu0_split]
        simpa [sq] using
          norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (dimScale n • vn n) w0 horth
      have hu0_ge : (((models (idx n)).dim : ℝ))⁻¹ ≤ ‖u0‖ ^ 2 := by
        have hsmul : ‖dimScale n • vn n‖ ^ 2 = (((models (idx n)).dim : ℝ))⁻¹ := by
          rw [norm_smul, (hvn_spec n).2.1, mul_one]
          dsimp [dimScale]
          rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)),
            inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        linarith [hpyth, hsmul, sq_nonneg ‖w0‖]
      have hhs_ge : ‖u0‖ ^ 2 ≤ hsNorm (u (idx n)) ^ 2 := by
        rw [hsNorm_sq_eq_sum_cols]
        exact Finset.single_le_sum
          (f := fun j : Fin (models (idx n)).dim =>
            ‖(WithLp.toLp 2 (fun r : Fin (models (idx n)).dim => u (idx n) r j) :
              EuclideanSpace ℂ (Fin (models (idx n)).dim))‖ ^ 2)
          (fun c _ => sq_nonneg _) (Finset.mem_univ (z0 n))
      have hdim_pos : (0 : ℝ) < (models (idx n)).dim :=
        Nat.cast_pos.mpr (models (idx n)).dim_pos
      calc (1 : ℝ) = ((models (idx n)).dim : ℝ) * (((models (idx n)).dim : ℝ))⁻¹ :=
            (mul_inv_cancel₀ hdim_pos.ne').symm
        _ ≤ ((models (idx n)).dim : ℝ) * ‖u0‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hu0_ge hdim_pos.le
        _ ≤ ((models (idx n)).dim : ℝ) * hsNorm (u (idx n)) ^ 2 :=
            mul_le_mul_of_nonneg_left hhs_ge hdim_pos.le
    -- Contradict `MemSmooth ν u` at `s = 0`.
    have hu0_sum : Summable fun i : ι => ((models i).dim : ℝ) * hsNorm (u i) ^ 2 := by
      simpa [memSobolev_def] using hu_smooth 0
    have hu_nat_sum : Summable fun n : ℕ => ((models (idx n)).dim : ℝ) * hsNorm (u (idx n)) ^ 2 :=
      hu0_sum.comp_injective hidx_inj
    have htend := hu_nat_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend (1 / 2) (by norm_num)
    have hN1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))] at hN1
    linarith [hu_ge1 N]
  · rintro ⟨C, hC, k, hk, hbound⟩ f hf_smooth hf_ann
    rw [prop_kernel_annihi_range conjIdx hdim hinv] at hf_ann
    have hex_col : ∀ (i : ι) (j : Fin (models i).dim),
        ∃ w : EuclideanSpace ℂ (Fin (models i).dim),
          w ∈ (Matrix.toEuclideanLin (σ i)).kerᗮ ∧
          Matrix.toEuclideanLin (σ i) w =
            (WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
              EuclideanSpace ℂ (Fin (models i).dim)) := by
      intro i j
      obtain ⟨x, hx⟩ := hf_ann i j
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ :=
        Submodule.exists_add_mem_mem_orthogonal
          (K := LinearMap.ker (Matrix.toEuclideanLin (σ i))) x
      refine ⟨x₂, hx₂, ?_⟩
      rw [map_add, LinearMap.mem_ker.mp hx₁, zero_add] at hx
      exact hx
    let wcol : ∀ (i : ι) (j : Fin (models i).dim), EuclideanSpace ℂ (Fin (models i).dim) :=
      fun i j => Classical.choose (hex_col i j)
    have hwcol_spec : ∀ (i : ι) (j : Fin (models i).dim),
        wcol i j ∈ (Matrix.toEuclideanLin (σ i)).kerᗮ ∧
          Matrix.toEuclideanLin (σ i) (wcol i j) =
            (WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
              EuclideanSpace ℂ (Fin (models i).dim)) :=
      fun i j => Classical.choose_spec (hex_col i j)
    let u : FourierSeq models := fun i => Matrix.of fun r j => wcol i j r
    have hPu : multiplierApply σ u = f := by
      ext i r j
      rw [multiplierApply_apply, Matrix.mul_apply]
      have hcol := congrArg (fun z : EuclideanSpace ℂ (Fin (models i).dim) => z r)
        (hwcol_spec i j).2
      simp only [u, Matrix.of_apply] at hcol ⊢
      exact hcol
    have hu_bound : ∀ i : ι,
        hsNorm (u i) ^ 2 ≤ (C⁻¹ * (laplacianWeight (ν i)) ^ k) ^ 2 * hsNorm (f i) ^ 2 := by
      intro i
      by_cases hσi : σ i = 0
      · have hw0 : ∀ j : Fin (models i).dim, wcol i j = 0 := by
          intro j
          have hker : LinearMap.ker (Matrix.toEuclideanLin (σ i)) = ⊤ := by
            rw [hσi, map_zero, LinearMap.ker_zero]
          have horth : (LinearMap.ker (Matrix.toEuclideanLin (σ i)))ᗮ = ⊥ := by
            rw [hker, Submodule.top_orthogonal_eq_bot]
          have hmem := (hwcol_spec i j).1
          rw [horth, Submodule.mem_bot] at hmem
          exact hmem
        have hui0 : u i = 0 := by
          ext r j; simp [u, hw0 j]
        rw [hui0, hsNorm_zero, zero_pow two_ne_zero]
        exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
      · have hlow := hbound i hσi
        have hcol_bound : ∀ j : Fin (models i).dim,
            ‖wcol i j‖ ≤ C⁻¹ * (laplacianWeight (ν i)) ^ k *
              ‖(WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
                EuclideanSpace ℂ (Fin (models i).dim))‖ := by
          intro j
          have hsv := smallestPosSingularValue_mul_norm_le_of_mem_orthKer hσi (hwcol_spec i j).1
          rw [(hwcol_spec i j).2] at hsv
          have h1 : C * (laplacianWeight (ν i)) ^ (-(k : ℝ)) * ‖wcol i j‖ ≤
              ‖(WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
                EuclideanSpace ℂ (Fin (models i).dim))‖ :=
            (mul_le_mul_of_nonneg_right hlow (norm_nonneg _)).trans hsv
          have hwinv : ((laplacianWeight (ν i)) ^ (-(k : ℝ)))⁻¹ = (laplacianWeight (ν i)) ^ k := by
            rw [Real.rpow_neg (laplacianWeight_pos (hν i)).le, inv_inv, Real.rpow_natCast]
          calc ‖wcol i j‖
              = (C * (laplacianWeight (ν i)) ^ (-(k : ℝ)))⁻¹ *
                  (C * (laplacianWeight (ν i)) ^ (-(k : ℝ)) * ‖wcol i j‖) := by
                rw [← mul_assoc, inv_mul_cancel₀
                  (mul_ne_zero hC.ne' (Real.rpow_pos_of_pos (laplacianWeight_pos (hν i)) _).ne'),
                  one_mul]
            _ ≤ (C * (laplacianWeight (ν i)) ^ (-(k : ℝ)))⁻¹ *
                  ‖(WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
                    EuclideanSpace ℂ (Fin (models i).dim))‖ :=
                mul_le_mul_of_nonneg_left h1
                  (inv_nonneg.mpr
                    (mul_nonneg hC.le (Real.rpow_nonneg (laplacianWeight_pos (hν i)).le _)))
            _ = C⁻¹ * (laplacianWeight (ν i)) ^ k *
                  ‖(WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
                    EuclideanSpace ℂ (Fin (models i).dim))‖ := by
                rw [mul_inv, hwinv]
        rw [hsNorm_sq_eq_sum_cols, hsNorm_sq_eq_sum_cols, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hcol_eq :
            (WithLp.toLp 2 (fun r : Fin (models i).dim => u i r j) :
              EuclideanSpace ℂ (Fin (models i).dim)) = wcol i j := by
          ext r; rfl
        rw [hcol_eq]
        have hsq :
            ‖wcol i j‖ ^ 2 ≤
              (C⁻¹ * (laplacianWeight (ν i)) ^ k *
                ‖(WithLp.toLp 2 (fun r : Fin (models i).dim => f i r j) :
                  EuclideanSpace ℂ (Fin (models i).dim))‖) ^ 2 := by
          rw [sq_le_sq, abs_of_nonneg (norm_nonneg _),
            abs_of_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr hC.le)
              (pow_nonneg (laplacianWeight_pos (hν i)).le k)) (norm_nonneg _))]
          exact hcol_bound j
        rw [mul_pow] at hsq
        exact hsq
    refine ⟨u, fun s => ?_, hPu⟩
    refine Summable.of_nonneg_of_le (fun i =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (Real.rpow_nonneg (laplacianWeight_pos (hν i)).le (2 * s))) (sq_nonneg _))
      (fun i => ?_) ((hf_smooth (s + k)).mul_left (C⁻¹ ^ 2))
    calc ((models i).dim : ℝ) * (laplacianWeight (ν i)) ^ (2 * s) * hsNorm (u i) ^ 2
        ≤ ((models i).dim : ℝ) * (laplacianWeight (ν i)) ^ (2 * s) *
            ((C⁻¹ * (laplacianWeight (ν i)) ^ k) ^ 2 * hsNorm (f i) ^ 2) :=
          mul_le_mul_of_nonneg_left (hu_bound i)
            (mul_nonneg (Nat.cast_nonneg _)
              (Real.rpow_nonneg (laplacianWeight_pos (hν i)).le (2 * s)))
      _ = C⁻¹ ^ 2 * (((models i).dim : ℝ) *
            (laplacianWeight (ν i)) ^ (2 * (s + k)) * hsNorm (f i) ^ 2) := by
          have hk2 : (laplacianWeight (ν i) ^ k) ^ 2 =
              (laplacianWeight (ν i)) ^ (2 * (k : ℝ)) := by
            rw [← pow_mul, ← Real.rpow_natCast (laplacianWeight (ν i)) (k * 2)]
            push_cast
            congr 1; ring
          rw [mul_pow, hk2]
          have hadd : (laplacianWeight (ν i)) ^ (2 * s) * (laplacianWeight (ν i)) ^ (2 * (k : ℝ)) =
              (laplacianWeight (ν i)) ^ (2 * (s + k)) := by
            rw [← Real.rpow_add (laplacianWeight_pos (hν i))]
            congr 1; ring
          calc ((models i).dim : ℝ) * (laplacianWeight (ν i)) ^ (2 * s) *
                  (C⁻¹ ^ 2 * (laplacianWeight (ν i)) ^ (2 * (k : ℝ)) * hsNorm (f i) ^ 2)
              = C⁻¹ ^ 2 * (((models i).dim : ℝ) * ((laplacianWeight (ν i)) ^ (2 * s) *
                  (laplacianWeight (ν i)) ^ (2 * (k : ℝ))) * hsNorm (f i) ^ 2) := by ring
            _ = C⁻¹ ^ 2 * (((models i).dim : ℝ) *
                  (laplacianWeight (ν i)) ^ (2 * (s + k)) * hsNorm (f i) ^ 2) := by
                rw [hadd]

/-- **Corollary 4.4**:
A left-invariant Fourier multiplier `P` of order `m \le 1` either vanishing at the trivial
representation (`\sigma_P(\mathbf{1}_G) = 0`) or uniformly elliptic
(`\lambda_{\min}^{>0}[\sigma_P(\xi)] \ge C > 0`) is globally solvable if and only if there
exist `c > 0` and `\delta \ge 1` such that the directional Poincaré inequality
`\|\nabla_G u\|_{L^2(G)}^{\delta - 1} \|P u\|_{L^2(G)} \ge c \|u\|_{L^2(G)}^\delta`
holds for every `u \in (\ker P|_{H^1(G)})^\perp`. -/
theorem coro_globally_solvable_iff_directional_poincare {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (hfin : ∀ R : ℝ, Set.Finite {i : ι | ν i ≤ R})
    {i₀ : ι} {νMin : ℝ} (hMin : 0 < νMin) (hGap : ∀ i : ι, i ≠ i₀ → νMin ≤ ν i)
    (conjIdx : ι ≃ ι) (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (hinv : ∀ i : ι, conjIdx (conjIdx i) = i)
    {m : ℝ} (P : FourierMultiplierSymbol models ν m) (hm : m ≤ 1)
    (hZeroMode : P.symbol i₀ = 0 ∨
      ∃ C > 0, ∀ i : ι, P.symbol i ≠ 0 → C ≤ smallestPosSingularValue (P.symbol i)) :
    IsGloballySolvable ν conjIdx hdim P.symbol ↔
      ∃ (δ : ℝ) (c : ℝ), 1 ≤ δ ∧ 0 < c ∧
        ∀ u : FourierSeq models, u ∈ orthKerSobolev ν m (1 - m) P.symbol →
          c * (sobolevNorm ν 0 u) ^ δ ≤
            (gradientNorm ν u) ^ (δ - 1) * sobolevNorm ν 0 (multiplierApply P.symbol u) := by
  rw [prop_globally_solvable hν hfin conjIdx hdim hinv]
  rcases hZeroMode with hZero | ⟨C₀, hC₀, hEll⟩
  · constructor
    · rintro ⟨C, hC, k, hk, hbound⟩
      let δ : ℝ := k + 1
      have hδ : 1 ≤ δ := by dsimp [δ]; linarith
      have hiff := directional_poincare_multiplier_iff hν hMin hGap P hm hδ (Or.inr hZero)
      have hex : ∃ C' > 0, ∀ i : ι, P.symbol i ≠ 0 →
          C' * (laplacianWeight (ν i)) ^ (-(δ - 1)) ≤ smallestPosSingularValue (P.symbol i) := by
        refine ⟨C, hC, fun i hσi => ?_⟩
        have hexp : -(δ - 1) = -(k : ℝ) := by dsimp [δ]; ring
        rw [hexp]
        exact hbound i hσi
      obtain ⟨c, hc, hP⟩ := hiff.mpr hex
      exact ⟨δ, c, hδ, hc, hP⟩
    · rintro ⟨δ, c, hδ, hc, hP⟩
      have hiff := directional_poincare_multiplier_iff hν hMin hGap P hm hδ (Or.inr hZero)
      obtain ⟨C, hC, hbound⟩ := hiff.mp ⟨c, hc, hP⟩
      let k : ℕ := Nat.ceil (δ - 1) + 1
      refine ⟨C, hC, k, Nat.succ_pos _, fun i hσi => ?_⟩
      have hw1 : (1 : ℝ) ≤ laplacianWeight (ν i) := one_le_laplacianWeight (hν i)
      have hexp_le : -(k : ℝ) ≤ -(δ - 1) := by
        have : δ - 1 ≤ (Nat.ceil (δ - 1) : ℝ) := Nat.le_ceil _
        dsimp [k]; push_cast; linarith
      calc C * (laplacianWeight (ν i)) ^ (-(k : ℝ))
          ≤ C * (laplacianWeight (ν i)) ^ (-(δ - 1)) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hw1 hexp_le) hC.le
        _ ≤ smallestPosSingularValue (P.symbol i) := hbound i hσi
  · constructor
    · intro _
      have hiff := directional_poincare_multiplier_iff hν hMin hGap P hm le_rfl (Or.inl rfl)
      have hex : ∃ C' > 0, ∀ i : ι, P.symbol i ≠ 0 →
          C' * (laplacianWeight (ν i)) ^ (-(1 - 1 : ℝ)) ≤
            smallestPosSingularValue (P.symbol i) := by
        refine ⟨C₀, hC₀, fun i hσi => ?_⟩
        simpa using hEll i hσi
      obtain ⟨c, hc, hP⟩ := hiff.mpr hex
      exact ⟨1, c, le_rfl, hc, hP⟩
    · intro _
      refine ⟨C₀, hC₀, 1, zero_lt_one, fun i hσi => ?_⟩
      simp only [Nat.cast_one]
      have hw1 : (1 : ℝ) ≤ laplacianWeight (ν i) := one_le_laplacianWeight (hν i)
      have hrpow_le1 : (laplacianWeight (ν i)) ^ (-(1 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hw1 (by norm_num)
      calc C₀ * (laplacianWeight (ν i)) ^ (-(1 : ℝ))
          ≤ C₀ * 1 := mul_le_mul_of_nonneg_left hrpow_le1 hC₀.le
        _ = C₀ := mul_one _
        _ ≤ smallestPosSingularValue (P.symbol i) := hEll i hσi

/-- **Corollary 4.5**:
Every real left-invariant vector field `Y = \alpha_1 D_1 + \alpha_2 D_2 + \alpha_3 D_3` on
`SU(2) \cong \mathbb{S}^3` is globally solvable. -/
theorem coro_GS_sphere (α : Fin 3 → ℝ)
    (conjIdx : ℕ ≃ ℕ)
    (hdim : ∀ k : ℕ, (TauCeti.SU2.su2IrrepModel (conjIdx k)).dim =
      (TauCeti.SU2.su2IrrepModel k).dim)
    (hinv : ∀ k : ℕ, conjIdx (conjIdx k) = k) :
    IsGloballySolvable su2LaplacianEig conjIdx hdim (su2IrrepModelSymbol α) := by
  have hfin : ∀ R : ℝ, Set.Finite {k : ℕ | su2LaplacianEig k ≤ R} := by
    intro R
    let N : ℕ := Nat.ceil (max R 0) + 2
    refine (Finset.range N).finite_toSet.subset ?_
    intro k hk
    rw [Set.mem_ofPred_eq] at hk
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    have hNk : N ≤ k := Nat.not_lt.mp hge
    have h1 : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hNk
    have hR : R < (k : ℝ) := by
      have : R ≤ (Nat.ceil (max R 0) : ℝ) := (le_max_left R 0).trans (Nat.le_ceil _)
      dsimp [N] at h1; push_cast at h1; linarith
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have heig : (k : ℝ) ≤ su2LaplacianEig k := by
      rw [su2LaplacianEig_def]
      nlinarith
    linarith
  rw [prop_globally_solvable su2LaplacianEig_nonneg hfin conjIdx hdim hinv]
  have hsym_eq : ∀ d : ℕ,
      smallestPosSingularValue (su2IrrepModelSymbol α d) =
        smallestPosSingularValue (su2VectorFieldSymbol α d) ∧
      (su2IrrepModelSymbol α d = 0 ↔ su2VectorFieldSymbol α d = 0) := by
    intro d
    have hd : (TauCeti.SU2.su2IrrepModel d).dim = d + 1 := TauCeti.SU2.su2IrrepModel_dim d
    rw [su2IrrepModelSymbol_def]
    generalize_proofs hdim_pf
    revert hdim_pf
    rw [hd]
    intro _
    exact ⟨rfl, Iff.rfl⟩
  by_cases hα : α = 0
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun k hσk => ?_⟩
    exfalso
    apply hσk
    rw [(hsym_eq k).2]
    ext r c
    simp [hα, su2VectorFieldSymbol_def]
  · have hnorm_pos : 0 < vec3Norm α := by
      rw [vec3Norm_def, Real.sqrt_pos]
      by_cases h0 : α 0 = 0
      · by_cases h1 : α 1 = 0
        · by_cases h2 : α 2 = 0
          · exfalso; apply hα; ext i; fin_cases i <;> simp [h0, h1, h2]
          · have := sq_pos_of_ne_zero h2; linarith [sq_nonneg (α 0), sq_nonneg (α 1)]
        · have := sq_pos_of_ne_zero h1; linarith [sq_nonneg (α 0), sq_nonneg (α 2)]
      · have := sq_pos_of_ne_zero h0; linarith [sq_nonneg (α 1), sq_nonneg (α 2)]
    refine ⟨vec3Norm α / 2, half_pos hnorm_pos, 1, zero_lt_one, fun k hσk => ?_⟩
    have hw1 : (1 : ℝ) ≤ laplacianWeight (su2LaplacianEig k) :=
      one_le_laplacianWeight (su2LaplacianEig_nonneg k)
    have hrpow_le : (laplacianWeight (su2LaplacianEig k)) ^ (-(1 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hw1 (by norm_num)
    have hcalc : vec3Norm α / 2 * (laplacianWeight (su2LaplacianEig k)) ^ (-(1 : ℝ)) ≤
        smallestPosSingularValue (su2IrrepModelSymbol α k) := by
      calc vec3Norm α / 2 * (laplacianWeight (su2LaplacianEig k)) ^ (-(1 : ℝ))
          ≤ vec3Norm α / 2 * 1 := mul_le_mul_of_nonneg_left hrpow_le (half_pos hnorm_pos).le
        _ = vec3Norm α / 2 := mul_one _
        _ ≤ smallestPosSingularValue (su2VectorFieldSymbol α k) :=
            su2_symbol_smallestPosSingularValue_ge α k
              (fun h0 => hσk ((hsym_eq k).2.mpr h0))
        _ = smallestPosSingularValue (su2IrrepModelSymbol α k) := (hsym_eq k).1.symm
    simpa using hcalc

end GlobalSolvability

/-! ### 2. Normal symbols and orthogonal complement of kernel (Remark 2) -/

section NormalSymbols

variable {G ι : Type*} [Group G] [TopologicalSpace G]
  {models : ι → TauCeti.IrrepModel ℂ G}

/-- **Remark 2**:
For any Fourier multiplier `P` whose matrix symbol `\sigma_P(\xi)` is normal
(`\sigma_P(\xi) \sigma_P(\xi)^* = \sigma_P(\xi)^* \sigma_P(\xi)`), we have
`(\ker \sigma_P(\xi))^\perp = \mathrm{ran} \sigma_P(\xi)`, and consequently
`(\ker {}^t P)^0 = (\ker P|_{H^1(G)})^\perp \cap C^\infty(G)`. -/
theorem remark_normal_ran_ker {ν : ι → ℝ} (hν : ∀ i, 0 ≤ ν i)
    (conjIdx : ι ≃ ι) (hdim : ∀ i : ι, (models (conjIdx i)).dim = (models i).dim)
    (hinv : ∀ i : ι, conjIdx (conjIdx i) = i)
    (σ : ∀ i : ι, Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
    (hnorm : ∀ i : ι, Commute (σ i) (σ i)ᴴ)
    (f : FourierSeq models) (hf_smooth : MemSmooth ν f) :
    InKerTransposeAnnihilator ν conjIdx hdim σ f ↔
      f ∈ orthKerSobolev ν 1 0 σ := by
  rw [prop_kernel_annihi_range conjIdx hdim hinv,
    mem_orthKerSobolev_iff_cols_mem_orthKer hν 1 0 σ (by simpa using hf_smooth (1 + 0))]
  refine forall₂_congr fun i _ => ?_
  let T := Matrix.toEuclideanLin (σ i)
  let Tadj := Matrix.toEuclideanLin (σ i)ᴴ
  have hadj : LinearMap.adjoint T = Tadj := by
    ext v r
    have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (σ i)
    exact congrArg (fun L => L v r) h.symm
  have hmul_lin : ∀ (A B : Matrix (Fin (models i).dim) (Fin (models i).dim) ℂ)
      (v : EuclideanSpace ℂ (Fin (models i).dim)),
      Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
    intro A B v
    ext r
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  have hker_eq : LinearMap.ker T = LinearMap.ker Tadj := by
    ext v
    simp only [LinearMap.mem_ker]
    have hinner : ⟪T v, T v⟫_ℂ = ⟪Tadj v, Tadj v⟫_ℂ := by
      calc ⟪T v, T v⟫_ℂ
          = ⟪v, LinearMap.adjoint T (T v)⟫_ℂ := (LinearMap.adjoint_inner_right T v (T v)).symm
        _ = ⟪v, Tadj (T v)⟫_ℂ := by rw [hadj]
        _ = ⟪v, Matrix.toEuclideanLin ((σ i)ᴴ * σ i) v⟫_ℂ := by rw [hmul_lin]
        _ = ⟪v, Matrix.toEuclideanLin (σ i * (σ i)ᴴ) v⟫_ℂ := by rw [(hnorm i).eq]
        _ = ⟪v, T (Tadj v)⟫_ℂ := by rw [hmul_lin]
        _ = ⟪LinearMap.adjoint T v, Tadj v⟫_ℂ :=
            (LinearMap.adjoint_inner_left T (Tadj v) v).symm
        _ = ⟪Tadj v, Tadj v⟫_ℂ := by rw [hadj]
    rw [← inner_self_eq_zero (𝕜 := ℂ) (x := T v),
      ← inner_self_eq_zero (𝕜 := ℂ) (x := Tadj v), hinner]
  have horth_range : (LinearMap.ker Tadj)ᗮ = LinearMap.range T := by
    have h1 : (LinearMap.range T)ᗮ = LinearMap.ker Tadj := by
      rw [← hadj]
      ext x
      simp only [Submodule.mem_orthogonal, LinearMap.mem_range, forall_exists_index,
        forall_apply_eq_imp_iff, LinearMap.mem_ker]
      constructor
      · intro hx
        rw [← inner_self_eq_zero (𝕜 := ℂ) (x := LinearMap.adjoint T x),
          LinearMap.adjoint_inner_right]
        exact hx (LinearMap.adjoint T x)
      · intro hx y
        rw [← LinearMap.adjoint_inner_right, hx, inner_zero_right]
    rw [← h1, Submodule.orthogonal_orthogonal]
  rw [hker_eq, horth_range]

end NormalSymbols

section TubeProdLie

open scoped ContDiff Manifold

attribute [local instance] instFactTwoPi circleGroupChartedSpace circleGroupIsManifold
  circleGroupLieGroup

/-- Product charted-space structure on `CircleGroup × G` over `ℝ × E`. -/
@[instance_reducible]
noncomputable def tubeProdChartedSpace {E : Type*} [TopologicalSpace E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] :
    ChartedSpace (ℝ × E) (CircleGroup × G) :=
  (inferInstance : ChartedSpace (ModelProd ℝ E) (CircleGroup × G))

/-- Smooth manifold structure on `CircleGroup × G` over `𝓘(ℝ, ℝ × E)`. -/
theorem tubeProdIsManifold {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] :
    let _ := tubeProdChartedSpace (E := E) (G := G)
    IsManifold 𝓘(ℝ, ℝ × E) ∞ (CircleGroup × G) := by
  let _ := tubeProdChartedSpace (E := E) (G := G)
  have h : IsManifold (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞ (CircleGroup × G) := inferInstance
  refine { compatible := fun {e e'} he he' => ?_ }
  rcases h.compatible he he' with ⟨h1, h2⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact (h1 x (by simpa using hx)).congr (fun _ _ => rfl) rfl
  · exact (h2 x (by simpa using hx)).congr (fun _ _ => rfl) rfl

/-- Smooth Lie group structure on `CircleGroup × G` over `𝓘(ℝ, ℝ × E)`. -/
theorem tubeProdLieGroup {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G]
    [LieGroup 𝓘(ℝ, E) ∞ G] :
    let _ := tubeProdChartedSpace (E := E) (G := G)
    LieGroup 𝓘(ℝ, ℝ × E) ∞ (CircleGroup × G) := by
  let _ := tubeProdChartedSpace (E := E) (G := G)
  have _ := tubeProdIsManifold (E := E) (G := G)
  have h : LieGroup (𝓘(ℝ).prod 𝓘(ℝ, E)) ∞ (CircleGroup × G) := inferInstance
  let I₁ : ModelWithCorners ℝ (ℝ × E) (ℝ × E) := 𝓘(ℝ).prod 𝓘(ℝ, E)
  let I₂ := 𝓘(ℝ, ℝ × E)
  have mkId : ∀ (Ia Ib : ModelWithCorners ℝ (ℝ × E) (ℝ × E)),
      (∀ x z, extChartAt Ia x z = chartAt (ℝ × E) x z) →
      (∀ x z, extChartAt Ib x z = chartAt (ℝ × E) x z) →
      (∀ x y, (extChartAt Ib x).symm y = (chartAt (ℝ × E) x).symm y) →
      ContMDiff Ib Ia ∞ (id : CircleGroup × G → CircleGroup × G) := fun Ia Ib ha hb hsb x => by
    rw [contMDiffAt_iff]
    refine ⟨continuousAt_id, contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_⟩
    · have ht : (chartAt (ℝ × E) x).target ∈ nhds (extChartAt Ib x x) := by
        rw [hb]; exact (chartAt (ℝ × E) x).open_target.mem_nhds (mem_chart_target _ x)
      filter_upwards [nhdsWithin_le_nhds ht] with y hy
      dsimp only [Function.comp_def, id_eq]; rw [hsb, ha, (chartAt (ℝ × E) x).right_inv hy]
    · dsimp only [Function.comp_def, id_eq]
      rw [hsb, ha, hb, (chartAt (ℝ × E) x).right_inv (mem_chart_target _ x)]
  have hid_to : ContMDiff I₂ I₁ ∞ (id : CircleGroup × G → CircleGroup × G) :=
    mkId I₁ I₂ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have hid_from : ContMDiff I₁ I₂ ∞ (id : CircleGroup × G → CircleGroup × G) :=
    mkId I₂ I₁ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  exact
    { contMDiff_mul := hid_from.comp (h.contMDiff_mul.comp
        ((hid_to.comp contMDiff_fst).prodMk (hid_to.comp contMDiff_snd)))
      contMDiff_inv := hid_from.comp (h.contMDiff_inv.comp hid_to) }

/-- Canonical time-derivative left-invariant vector field `\partial_t` on `\mathbb{T}^1 \times G`.
-/
noncomputable def tubePartialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
    LeftInvariantDerivation 𝓘(ℝ, ℝ × E) (CircleGroup × G) :=
  let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
  (oneParameterSubgroupEquiv (I := 𝓘(ℝ, ℝ × E)) (G := CircleGroup × G)).symm
    { toFun := fun t => (Multiplicative.ofAdd (t.toAdd : AddCircle (2 * Real.pi)), 1)
      map_one' := rfl
      map_mul' := fun _ _ => by simp [ofAdd_add]
      continuous_toFun :=
        (continuous_ofAdd.comp ((AddCircle.continuous_mk' _).comp continuous_toAdd)).prodMk
          continuous_const }

/-- Spatial lift `(0, X)` of a left-invariant vector field `X` on `G` to `\mathbb{T}^1 \times G`.
-/
noncomputable def tubeLiftX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
    LeftInvariantDerivation 𝓘(ℝ, ℝ × E) (CircleGroup × G) :=
  let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
  (oneParameterSubgroupEquiv (I := 𝓘(ℝ, ℝ × E)) (G := CircleGroup × G)).symm
    { toFun := fun t => (1, oneParameterSubgroup (I := 𝓘(ℝ, E)) X t)
      map_one' := by simp
      map_mul' := fun s t => by simp
      continuous_toFun :=
        continuous_const.prodMk (oneParameterSubgroup (I := 𝓘(ℝ, E)) X).continuous }

/-- Averaged tube left-invariant vector field `Y_0 = \partial_t + a_0 X` on `\mathbb{T}^1 \times G`.
-/
noncomputable def tubeLieVectorField0 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] (a₀ : ℝ)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
    LeftInvariantDerivation 𝓘(ℝ, ℝ × E) (CircleGroup × G) :=
  let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
  tubePartialT + a₀ • tubeLiftX X

/-- Exponential flow of `t • tubePartialT` on `\mathbb{T}^1 \times G`. -/
theorem lieExp_smul_tubePartialT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] (t : ℝ) :
    let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
    lieExp (I := 𝓘(ℝ, ℝ × E)) (t • (tubePartialT (E := E) (G := G))) =
      (Multiplicative.ofAdd (t : AddCircle (2 * Real.pi)), (1 : G)) := by
  let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
  dsimp only
  conv_lhs =>
    rw [← oneParameterSubgroup_apply, tubePartialT, ← oneParameterSubgroupEquiv_apply,
      Equiv.apply_symm_apply]
  rfl

/-- Exponential flow of `t • tubeLiftX X` on `\mathbb{T}^1 \times G`. -/
theorem lieExp_smul_tubeLiftX {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] (X : LeftInvariantDerivation 𝓘(ℝ, E) G)
    (t : ℝ) :
    let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
    lieExp (I := 𝓘(ℝ, ℝ × E)) (t • tubeLiftX X) = (1, lieExp (I := 𝓘(ℝ, E)) (t • X)) := by
  let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
  dsimp only
  conv_lhs =>
    rw [← oneParameterSubgroup_apply, tubeLiftX, ← oneParameterSubgroupEquiv_apply,
      Equiv.apply_symm_apply]
  exact Prod.ext rfl (oneParameterSubgroup_apply X t)

/-- Unfolding identity for `tubeLieVectorField0 a₀ X`. -/
theorem tubeLieVectorField0_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [Group G] [TopologicalSpace G] [T2Space G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] (a₀ : ℝ)
    (X : LeftInvariantDerivation 𝓘(ℝ, E) G) :
    let _ := tubeProdChartedSpace (E := E) (G := G); let _ := tubeProdLieGroup (E := E) (G := G)
    tubeLieVectorField0 a₀ X = tubePartialT + a₀ • tubeLiftX X := (rfl)

end TubeProdLie

end Papers.arxiv_2510_05409
