module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiuyuan Cheng, Zheng Dong, Yao Xie, "Deep
   spatio-temporal point processes: Advances and new directions", arXiv:2504.06364 (v2),
   https://arxiv.org/abs/2504.06364v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Low-Rank Spatio-Temporal and Marked Influence Kernels

Formalizes the low-rank reparameterized spatio-temporal kernel (Section 3.3, Eq. (5)),
the high-dimensional marked point-process
kernel, and the explicit $2 \times 2$ non-stationary mixture kernel
recovering example (Section 4.2.1) of Cheng, Dong, and Xie, *Deep Spatio-temporal Point Processes:
Advances and New Directions* (`arXiv:2504.06364v2`):

1. **Unmarked low-rank spatio-temporal kernel** (`spatioTemporalLowRankKernel`,
   `causalSpatioTemporalLowRankKernel`):
   $k(t', t - t', s', s - s') =
   \sum_{r=1}^R \sum_{l=1}^L \alpha_{lr} \psi_l(t') u_r(s') \varphi_l(t - t') v_r(s - s')$
   for $t > t'$, including stationary reduction and shift-invariance when historical basis
   functions $\psi_l, u_r$ are constant.
2. **Marked low-rank spatio-temporal kernel** (`markedLowRankKernel`, `causalMarkedLowRankKernel`,
   `markedConditionalIntensity`):
   extends the expansion with mark modes $\{g_q(m'), h_q(m)\}_{q=1}^Q$, proving rank-1 unit-mark
   reduction to the unmarked kernel and conditional intensity, stationary/shift-invariant
   reductions, mode factorization, and full rank-1 tensor-product separability.
3. **Explicit $2 \times 2$ non-stationary mixture kernel** (`mixture2x2Kernel` and component basis
   functions on `EuclideanSpace ℝ (Fin 2)`): formalizes the exact 2-temporal × 2-spatial basis
   example in Section 4.2.1 with `0.8` broadcast to `(0.8, 0.8)` (`3D-mixture-kernel_v2.pdf`),
   proving non-stationarity, spatial asymmetry, and small-lag inhibitory negativity (`k < 0`).

## Main declarations

- `Papers.arxiv_2504_06364.spatioTemporalLowRankKernel`,
  `Papers.arxiv_2504_06364.causalSpatioTemporalLowRankKernel`,
  `Papers.arxiv_2504_06364.spatioTemporalLowRankKernel_stationary`,
  `Papers.arxiv_2504_06364.spatioTemporalLowRankKernel_shift_invariant`.
- `Papers.arxiv_2504_06364.markedLowRankKernel`,
  `Papers.arxiv_2504_06364.causalMarkedLowRankKernel`,
  `Papers.arxiv_2504_06364.markedConditionalIntensity`,
  `Papers.arxiv_2504_06364.markedLowRankKernel_eq_unmarked`,
  `Papers.arxiv_2504_06364.markedConditionalIntensity_eq_unmarked`,
  `Papers.arxiv_2504_06364.markedLowRankKernel_stationary`,
  `Papers.arxiv_2504_06364.markedLowRankKernel_shift_invariant`,
  `Papers.arxiv_2504_06364.markedLowRankKernel_mode_factorization`,
  `Papers.arxiv_2504_06364.markedLowRankKernel_separable_eq_prod`.
- `Papers.arxiv_2504_06364.mixture2x2U1`, `Papers.arxiv_2504_06364.mixture2x2U2`,
  `Papers.arxiv_2504_06364.mixture2x2V1`, `Papers.arxiv_2504_06364.mixture2x2V2`,
  `Papers.arxiv_2504_06364.mixture2x2Psi1`, `Papers.arxiv_2504_06364.mixture2x2Psi2`,
  `Papers.arxiv_2504_06364.mixture2x2Phi1`, `Papers.arxiv_2504_06364.mixture2x2Phi2`,
  `Papers.arxiv_2504_06364.mixture2x2Kernel`,
  `Papers.arxiv_2504_06364.mixture2x2Kernel_witness`.

## Source correspondence

- `final.tex` (`arXiv:2504.06364v2`):
  - Section 3.3 (Eq. (5), lines 345–366).
  - Section 3.5 (lines 413–425).
  - Section 4.2.1 (lines 566–637) and `3D-mixture-kernel_v2.pdf`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_06364

/-! ### 1. Unmarked Spatio-Temporal Low-Rank Kernel (Section 3.3) -/

section UnmarkedKernel

/-- Unmarked spatio-temporal low-rank influence kernel with temporal rank `L` and spatial rank `R`:
$k(t', t - t', s', s - s') = \sum_{r,l} \alpha_{lr} \psi_l(t') u_r(s') \varphi_l(t - t')
v_r(s - s')$. -/
def spatioTemporalLowRankKernel {S : Type*} [Sub S] {L R : ℕ}
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (t' t : ℝ) (s' s : S) : ℝ :=
  ∑ r : Fin R, ∑ l : Fin L, α l r * ψ l t' * u r s' * φ l (t - t') * v r (s - s')

/-- Definitional unfolding of `spatioTemporalLowRankKernel`. -/
theorem spatioTemporalLowRankKernel_def {S : Type*} [Sub S] {L R : ℕ}
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) :
    spatioTemporalLowRankKernel α ψ φ u v = fun t' t s' s ↦
      ∑ r : Fin R, ∑ l : Fin L, α l r * ψ l t' * u r s' * φ l (t - t') * v r (s - s') := by
  rfl

/-- Pointwise evaluation of `spatioTemporalLowRankKernel`. -/
@[simp, grind =]
theorem spatioTemporalLowRankKernel_apply {S : Type*} [Sub S] {L R : ℕ}
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (t' t : ℝ) (s' s : S) :
    spatioTemporalLowRankKernel α ψ φ u v t' t s' s =
      ∑ r : Fin R, ∑ l : Fin L, α l r * ψ l t' * u r s' * φ l (t - t') * v r (s - s') := by
  rfl

/-- Causal version of `spatioTemporalLowRankKernel`, active on `t' < t` and zero for `t ≤ t'`. -/
def causalSpatioTemporalLowRankKernel {S : Type*} [Sub S] {L R : ℕ}
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (t' t : ℝ) (s' s : S) : ℝ :=
  if t' < t then spatioTemporalLowRankKernel α ψ φ u v t' t s' s else 0

/-- Definitional unfolding of `causalSpatioTemporalLowRankKernel`. -/
theorem causalSpatioTemporalLowRankKernel_def {S : Type*} [Sub S] {L R : ℕ}
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) :
    causalSpatioTemporalLowRankKernel α ψ φ u v = fun t' t s' s ↦
      if t' < t then spatioTemporalLowRankKernel α ψ φ u v t' t s' s else 0 := by
  rfl

/-- Pointwise evaluation of `causalSpatioTemporalLowRankKernel`. -/
@[simp, grind =]
theorem causalSpatioTemporalLowRankKernel_apply {S : Type*} [Sub S] {L R : ℕ}
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (t' t : ℝ) (s' s : S) :
    causalSpatioTemporalLowRankKernel α ψ φ u v t' t s' s =
      if t' < t then spatioTemporalLowRankKernel α ψ φ u v t' t s' s else 0 := by
  rfl

/-- When `t' < t`, `causalSpatioTemporalLowRankKernel` agrees with
`spatioTemporalLowRankKernel`. -/
theorem causalSpatioTemporalLowRankKernel_of_lt {S : Type*} [Sub S] {L R : ℕ}
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    {t' t : ℝ} (ht : t' < t) (s' s : S) :
    causalSpatioTemporalLowRankKernel α ψ φ u v t' t s' s =
      spatioTemporalLowRankKernel α ψ φ u v t' t s' s :=
  by simp [causalSpatioTemporalLowRankKernel_apply, ht]

/-- When `ψ_l` and `u_r` are constant, `spatioTemporalLowRankKernel` reduces to a stationary
kernel depending only on displacements `t - t'` and `s - s'`. -/
theorem spatioTemporalLowRankKernel_stationary {S : Type*} [Sub S] {L R : ℕ}
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (cψ : Fin L → ℝ) (cu : Fin R → ℝ)
    (hψ : ∀ l t', ψ l t' = cψ l) (hu : ∀ r s', u r s' = cu r)
    (t' t : ℝ) (s' s : S) :
    spatioTemporalLowRankKernel α ψ φ u v t' t s' s =
      ∑ r : Fin R, ∑ l : Fin L, (α l r * cψ l * cu r) * φ l (t - t') * v r (s - s') := by
  simp only [spatioTemporalLowRankKernel_apply, hψ, hu]

/-- Shift-invariance of `spatioTemporalLowRankKernel` when historical basis functions `ψ` and
`u` are constant. -/
theorem spatioTemporalLowRankKernel_shift_invariant {S : Type*} [Sub S] {L R : ℕ}
    (α : Fin L → Fin R → ℝ) (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ)
    (cψ : Fin L → ℝ) (cu : Fin R → ℝ)
    (hψ : ∀ l t', ψ l t' = cψ l) (hu : ∀ r s', u r s' = cu r)
    {t₁' t₁ t₂' t₂ : ℝ} (ht : t₁ - t₁' = t₂ - t₂')
    {s₁' s₁ s₂' s₂ : S} (hs : s₁ - s₁' = s₂ - s₂') :
    spatioTemporalLowRankKernel α ψ φ u v t₁' t₁ s₁' s₁ =
      spatioTemporalLowRankKernel α ψ φ u v t₂' t₂ s₂' s₂ := by
  rw [spatioTemporalLowRankKernel_stationary α ψ φ u v cψ cu hψ hu,
    spatioTemporalLowRankKernel_stationary α ψ φ u v cψ cu hψ hu, ht, hs]

end UnmarkedKernel

/-! ### 2. Marked Spatio-Temporal Low-Rank Kernel (Section 3.5) -/

section MarkedKernel

/-- Low-rank influence kernel for a marked spatio-temporal point process with temporal rank `L`,
spatial rank `R`, and mark rank `Q`. -/
def markedLowRankKernel {S M : Type*} [Sub S] {L R Q : ℕ}
    (α : Fin L → Fin R → Fin Q → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin Q → M → ℝ)
    (t' t : ℝ) (s' s : S) (m' m : M) : ℝ :=
  ∑ q : Fin Q, ∑ r : Fin R, ∑ l : Fin L,
    α l r q * ψ l t' * φ l (t - t') * u r s' * v r (s - s') * g q m' * h q m

/-- Definitional unfolding of `markedLowRankKernel`. -/
theorem markedLowRankKernel_def {S M : Type*} [Sub S] {L R Q : ℕ}
    (α : Fin L → Fin R → Fin Q → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin Q → M → ℝ) :
    markedLowRankKernel α ψ φ u v g h = fun t' t s' s m' m ↦
      ∑ q : Fin Q, ∑ r : Fin R, ∑ l : Fin L,
        α l r q * ψ l t' * φ l (t - t') * u r s' * v r (s - s') * g q m' * h q m := by
  rfl

/-- Pointwise evaluation of `markedLowRankKernel`. -/
@[simp, grind =]
theorem markedLowRankKernel_apply {S M : Type*} [Sub S] {L R Q : ℕ}
    (α : Fin L → Fin R → Fin Q → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin Q → M → ℝ)
    (t' t : ℝ) (s' s : S) (m' m : M) :
    markedLowRankKernel α ψ φ u v g h t' t s' s m' m =
      ∑ q : Fin Q, ∑ r : Fin R, ∑ l : Fin L,
        α l r q * ψ l t' * φ l (t - t') * u r s' * v r (s - s') * g q m' * h q m := by
  rfl

/-- Causal version of `markedLowRankKernel`, active on `t' < t` and zero for `t ≤ t'`. -/
def causalMarkedLowRankKernel {S M : Type*} [Sub S] {L R Q : ℕ}
    (α : Fin L → Fin R → Fin Q → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin Q → M → ℝ)
    (t' t : ℝ) (s' s : S) (m' m : M) : ℝ :=
  if t' < t then markedLowRankKernel α ψ φ u v g h t' t s' s m' m else 0

/-- Definitional unfolding of `causalMarkedLowRankKernel`. -/
theorem causalMarkedLowRankKernel_def {S M : Type*} [Sub S] {L R Q : ℕ}
    (α : Fin L → Fin R → Fin Q → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin Q → M → ℝ) :
    causalMarkedLowRankKernel α ψ φ u v g h = fun t' t s' s m' m ↦
      if t' < t then markedLowRankKernel α ψ φ u v g h t' t s' s m' m else 0 := by
  rfl

/-- Pointwise evaluation of `causalMarkedLowRankKernel`. -/
@[simp, grind =]
theorem causalMarkedLowRankKernel_apply {S M : Type*} [Sub S] {L R Q : ℕ}
    (α : Fin L → Fin R → Fin Q → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin Q → M → ℝ)
    (t' t : ℝ) (s' s : S) (m' m : M) :
    causalMarkedLowRankKernel α ψ φ u v g h t' t s' s m' m =
      if t' < t then markedLowRankKernel α ψ φ u v g h t' t s' s m' m else 0 := by
  rfl

/-- Conditional intensity function $\lambda(t, s, m)$ of a marked spatio-temporal point process
with baseline rate $\mu$ and influence kernel $k$. -/
def markedConditionalIntensity {S M ι : Type*} [Fintype ι]
    (μ : ℝ → S → M → ℝ) (k : ℝ → ℝ → S → S → M → M → ℝ)
    (events : ι → ℝ × S × M) (t : ℝ) (s : S) (m : M) : ℝ :=
  μ t s m + ∑ j ∈ Finset.univ.filter (fun j ↦ (events j).1 < t),
    k (events j).1 t (events j).2.1 s (events j).2.2 m

/-- Definitional unfolding of `markedConditionalIntensity`. -/
theorem markedConditionalIntensity_def {S M ι : Type*} [Fintype ι]
    (μ : ℝ → S → M → ℝ) (k : ℝ → ℝ → S → S → M → M → ℝ)
    (events : ι → ℝ × S × M) :
    markedConditionalIntensity μ k events = fun t s m ↦
      μ t s m + ∑ j ∈ Finset.univ.filter (fun j ↦ (events j).1 < t),
        k (events j).1 t (events j).2.1 s (events j).2.2 m := by
  rfl

/-- Pointwise evaluation of `markedConditionalIntensity`. -/
@[simp, grind =]
theorem markedConditionalIntensity_apply {S M ι : Type*} [Fintype ι]
    (μ : ℝ → S → M → ℝ) (k : ℝ → ℝ → S → S → M → M → ℝ)
    (events : ι → ℝ × S × M) (t : ℝ) (s : S) (m : M) :
    markedConditionalIntensity μ k events t s m =
      μ t s m + ∑ j ∈ Finset.univ.filter (fun j ↦ (events j).1 < t),
        k (events j).1 t (events j).2.1 s (events j).2.2 m := by
  rfl

/-- When the mark rank is `Q = 1` with unit mark basis functions `g 0 = 1` and `h 0 = 1`,
`markedLowRankKernel` reduces to the unmarked low-rank spatio-temporal kernel. -/
theorem markedLowRankKernel_eq_unmarked {S M : Type*} [Sub S] {L R : ℕ}
    (α : Fin L → Fin R → Fin 1 → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin 1 → M → ℝ)
    (hg : g 0 = 1) (hh : h 0 = 1) (t' t : ℝ) (s' s : S) (m' m : M) :
    markedLowRankKernel α ψ φ u v g h t' t s' s m' m =
      spatioTemporalLowRankKernel (fun l r ↦ α l r 0) ψ φ u v t' t s' s := by
  simp only [markedLowRankKernel_apply, spatioTemporalLowRankKernel_apply, Fin.sum_univ_one,
    hg, hh, Pi.one_apply, mul_one]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Reduction of `markedConditionalIntensity` with a rank-`1` unit-mark kernel and mark-free
baseline to the unmarked low-rank spatio-temporal conditional intensity. -/
theorem markedConditionalIntensity_eq_unmarked {S M ι : Type*} [Fintype ι] [Sub S] {L R : ℕ}
    (μ₀ : ℝ → S → ℝ) (α : Fin L → Fin R → Fin 1 → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin 1 → M → ℝ)
    (hg : g 0 = 1) (hh : h 0 = 1) (events : ι → ℝ × S × M) (t : ℝ) (s : S) (m : M) :
    markedConditionalIntensity (fun τ x _ ↦ μ₀ τ x)
        (markedLowRankKernel α ψ φ u v g h) events t s m =
      μ₀ t s + ∑ j ∈ Finset.univ.filter (fun j ↦ (events j).1 < t),
        spatioTemporalLowRankKernel (fun l r ↦ α l r 0) ψ φ u v
          (events j).1 t (events j).2.1 s := by
  rw [markedConditionalIntensity_apply]
  refine congrArg (μ₀ t s + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  exact markedLowRankKernel_eq_unmarked α ψ φ u v g h hg hh
    (events j).1 t (events j).2.1 s (events j).2.2 m

/-- When historical basis functions `ψ`, `u`, and `g` are constant, `markedLowRankKernel` reduces
to a stationary marked kernel depending only on `t - t'`, `s - s'`, and `m`. -/
theorem markedLowRankKernel_stationary {S M : Type*} [Sub S] {L R Q : ℕ}
    (α : Fin L → Fin R → Fin Q → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin Q → M → ℝ)
    (cψ : Fin L → ℝ) (cu : Fin R → ℝ) (cg : Fin Q → ℝ)
    (hψ : ∀ l t', ψ l t' = cψ l) (hu : ∀ r s', u r s' = cu r) (hg : ∀ q m', g q m' = cg q)
    (t' t : ℝ) (s' s : S) (m' m : M) :
    markedLowRankKernel α ψ φ u v g h t' t s' s m' m =
      ∑ q : Fin Q, ∑ r : Fin R, ∑ l : Fin L,
        (α l r q * cψ l * cu r * cg q) * φ l (t - t') * v r (s - s') * h q m := by
  simp only [markedLowRankKernel_apply, hψ, hu, hg]
  refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun r _ ↦
    Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Shift-invariance of `markedLowRankKernel` when historical basis functions `ψ`, `u`, and `g`
are constant. -/
theorem markedLowRankKernel_shift_invariant {S M : Type*} [Sub S] {L R Q : ℕ}
    (α : Fin L → Fin R → Fin Q → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin Q → M → ℝ)
    (cψ : Fin L → ℝ) (cu : Fin R → ℝ) (cg : Fin Q → ℝ)
    (hψ : ∀ l t', ψ l t' = cψ l) (hu : ∀ r s', u r s' = cu r) (hg : ∀ q m', g q m' = cg q)
    {t₁' t₁ t₂' t₂ : ℝ} (ht : t₁ - t₁' = t₂ - t₂')
    {s₁' s₁ s₂' s₂ : S} (hs : s₁ - s₁' = s₂ - s₂') (m₁' m₂' m : M) :
    markedLowRankKernel α ψ φ u v g h t₁' t₁ s₁' s₁ m₁' m =
      markedLowRankKernel α ψ φ u v g h t₂' t₂ s₂' s₂ m₂' m := by
  rw [markedLowRankKernel_stationary α ψ φ u v g h cψ cu cg hψ hu hg,
    markedLowRankKernel_stationary α ψ φ u v g h cψ cu cg hψ hu hg, ht, hs]

/-- Mode-factorization identity for `markedLowRankKernel`, separating mark, spatial, and temporal
contractions across the nested rank summation. -/
theorem markedLowRankKernel_mode_factorization {S M : Type*} [Sub S] {L R Q : ℕ}
    (α : Fin L → Fin R → Fin Q → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin Q → M → ℝ)
    (t' t : ℝ) (s' s : S) (m' m : M) :
    markedLowRankKernel α ψ φ u v g h t' t s' s m' m =
      ∑ q : Fin Q, (g q m' * h q m) *
        ∑ r : Fin R, (u r s' * v r (s - s')) *
          ∑ l : Fin L, α l r q * ψ l t' * φ l (t - t') := by
  rw [markedLowRankKernel_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- When the core tensor factors as `α l r q = β l * γ r * δ q`, `markedLowRankKernel` factors
into the product of temporal, spatial, and mark mode sums. -/
theorem markedLowRankKernel_separable_eq_prod {S M : Type*} [Sub S] {L R Q : ℕ}
    (β : Fin L → ℝ) (γ : Fin R → ℝ) (δ : Fin Q → ℝ)
    (ψ φ : Fin L → ℝ → ℝ) (u v : Fin R → S → ℝ) (g h : Fin Q → M → ℝ)
    (t' t : ℝ) (s' s : S) (m' m : M) :
    markedLowRankKernel (fun l r q ↦ β l * γ r * δ q) ψ φ u v g h t' t s' s m' m =
      (∑ l : Fin L, β l * ψ l t' * φ l (t - t')) *
      (∑ r : Fin R, γ r * u r s' * v r (s - s')) *
      (∑ q : Fin Q, δ q * g q m' * h q m) := by
  rw [markedLowRankKernel_mode_factorization]
  set S_l : ℝ := ∑ l : Fin L, β l * ψ l t' * φ l (t - t')
  set S_r : ℝ := ∑ r : Fin R, γ r * u r s' * v r (s - s')
  set S_q : ℝ := ∑ q : Fin Q, δ q * g q m' * h q m
  have hInner : ∀ (r : Fin R) (q : Fin Q),
      (∑ l : Fin L, (β l * γ r * δ q) * ψ l t' * φ l (t - t')) = (γ r * δ q) * S_l := by
    intro r q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hMid : ∀ q : Fin Q,
      (∑ r : Fin R, (u r s' * v r (s - s')) * ((γ r * δ q) * S_l)) = δ q * S_l * S_r := by
    intro q
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  have hOuter :
      (∑ q : Fin Q, (g q m' * h q m) * (δ q * S_l * S_r)) = S_l * S_r * S_q := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  simp_rw [hInner, hMid]
  exact hOuter

end MarkedKernel

/-! ### 3. Explicit 2 × 2 Non-Stationary Mixture Kernel (Section 4.2.1) -/

section Mixture2x2

/-- First historical spatial basis function `u₁(s') = 1 - 0.3 * (s'_2 + 1)` from Section 4.2.1. -/
def mixture2x2U1 (s' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - (0.3 : ℝ) * (s' 1 + 1)

/-- Second historical spatial basis function `u₂(s') = 1 - 0.4 * (s'_2 + 1)` from Section 4.2.1. -/
def mixture2x2U2 (s' : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - (0.4 : ℝ) * (s' 1 + 1)

/-- First spatial displacement kernel `v₁(d) = (2 π σ₁²)⁻¹ exp(-‖d‖² / (2 σ₁²))` with
`σ₁ = 0.2`. -/
def mixture2x2V1 (d : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi * (0.2 : ℝ) ^ 2)⁻¹ * Real.exp (-(‖d‖ ^ 2) / (2 * (0.2 : ℝ) ^ 2))

/-- Uniform shift vector `(0.8, 0.8)` in `ℝ²` corresponding to `- 0.8` in `v₂(s - s')`
(confirmed by Figure `3D-mixture-kernel_v2.pdf`). -/
def mixture2x2Shift : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm (fun _ ↦ (0.8 : ℝ))

/-- Second spatial displacement kernel `v₂(d) = (2 π σ₂²)⁻¹ exp(-‖d - (0.8, 0.8)‖² / (2 σ₂²))`
with `σ₂ = 0.3`. -/
def mixture2x2V2 (d : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ *
    Real.exp (-(‖d - mixture2x2Shift‖ ^ 2) / (2 * (0.3 : ℝ) ^ 2))

/-- First historical temporal basis function `ψ₁(t') = 1 - 0.02 t'` from Section 4.2.1. -/
def mixture2x2Psi1 (t' : ℝ) : ℝ := 1 - (0.02 : ℝ) * t'

/-- Second historical temporal basis function `ψ₂(t') = 1 - 0.02 t'` from Section 4.2.1. -/
def mixture2x2Psi2 (t' : ℝ) : ℝ := 1 - (0.02 : ℝ) * t'

/-- First temporal displacement basis function `φ₁(τ) = exp(-2 τ)` from Section 4.2.1. -/
def mixture2x2Phi1 (τ : ℝ) : ℝ := Real.exp (-2 * τ)

/-- Second temporal displacement basis function `φ₂(τ) = (τ - 1) * I(τ < 3)` from Section 4.2.1. -/
def mixture2x2Phi2 (τ : ℝ) : ℝ := (τ - 1) * if τ < 3 then 1 else 0

/-- Core tensor `(α_{11}, α_{12}, α_{21}, α_{22}) = (0.6, 0.15, 0.225, 0.525)` from Section 4.2.1,
indexed as `α l r` for temporal mode `l : Fin 2` and spatial mode `r : Fin 2`. -/
def mixture2x2Alpha (l r : Fin 2) : ℝ :=
  match r, l with
  | 0, 0 => (0.6 : ℝ)
  | 0, 1 => (0.15 : ℝ)
  | 1, 0 => (0.225 : ℝ)
  | 1, 1 => (0.525 : ℝ)

/-- Explicit $2 \times 2$ non-stationary spatio-temporal mixture kernel from Section 4.2.1 of
`arXiv:2504.06364v2`, defined as a causal rank-(2, 2) `causalSpatioTemporalLowRankKernel`. -/
def mixture2x2Kernel (t' t : ℝ) (s' s : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  causalSpatioTemporalLowRankKernel mixture2x2Alpha
    ![mixture2x2Psi1, mixture2x2Psi2] ![mixture2x2Phi1, mixture2x2Phi2]
    ![mixture2x2U1, mixture2x2U2] ![mixture2x2V1, mixture2x2V2] t' t s' s

/-- Definitional unfolding of `mixture2x2Kernel`. -/
theorem mixture2x2Kernel_def :
    mixture2x2Kernel = causalSpatioTemporalLowRankKernel mixture2x2Alpha
      ![mixture2x2Psi1, mixture2x2Psi2] ![mixture2x2Phi1, mixture2x2Phi2]
      ![mixture2x2U1, mixture2x2U2] ![mixture2x2V1, mixture2x2V2] := by
  rfl

/-- Explicit expansion of `mixture2x2Kernel t' t s' s` for `t' < t`. -/
theorem mixture2x2Kernel_of_lt {t' t : ℝ} (ht : t' < t) (s' s : EuclideanSpace ℝ (Fin 2)) :
    mixture2x2Kernel t' t s' s =
      (0.6 * mixture2x2Psi1 t' * mixture2x2U1 s' * mixture2x2Phi1 (t - t') *
        mixture2x2V1 (s - s')) +
      (0.15 * mixture2x2Psi2 t' * mixture2x2U1 s' * mixture2x2Phi2 (t - t') *
        mixture2x2V1 (s - s')) +
      (0.225 * mixture2x2Psi1 t' * mixture2x2U2 s' * mixture2x2Phi1 (t - t') *
        mixture2x2V2 (s - s')) +
      (0.525 * mixture2x2Psi2 t' * mixture2x2U2 s' * mixture2x2Phi2 (t - t') *
        mixture2x2V2 (s - s')) := by
  simp only [mixture2x2Kernel_def, causalSpatioTemporalLowRankKernel_of_lt _ _ _ _ _ ht,
    spatioTemporalLowRankKernel_apply, Fin.sum_univ_two, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, mixture2x2Alpha]
  ring

/-- Concrete witness for the Section 4.2.1 $2 \times 2$ mixture kernel: establishes strict
temporal non-stationarity (`k 0 1 0 0 ≠ k 5 6 0 0` despite equal lag `1`), spatial asymmetry
(`k 5 6 0 s* ≠ k 5 6 s* 0`), and inhibitory negativity (`k < 0` at small lag `t - t' = 0.2` near
the shifted peak `s = s' + (0.8, 0.8)`). -/
theorem mixture2x2Kernel_witness :
    mixture2x2Kernel 0 1 0 0 ≠ mixture2x2Kernel 5 6 0 0 ∧
    mixture2x2Kernel 5 6 0 mixture2x2Shift ≠ mixture2x2Kernel 5 6 mixture2x2Shift 0 ∧
    mixture2x2Kernel 0 0.2 0 mixture2x2Shift < 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hv1_pos : ∀ d, 0 < mixture2x2V1 d := fun d ↦ by
    unfold mixture2x2V1
    positivity
  have hv2_pos : ∀ d, 0 < mixture2x2V2 d := fun d ↦ by
    unfold mixture2x2V2
    positivity
  have hnonstat : mixture2x2Kernel 0 1 0 0 ≠ mixture2x2Kernel 5 6 0 0 := by
    rw [mixture2x2Kernel_of_lt (by norm_num), mixture2x2Kernel_of_lt (by norm_num)]
    have hu1 : mixture2x2U1 0 = 0.7 := by simp [mixture2x2U1]; norm_num
    have hu2 : mixture2x2U2 0 = 0.6 := by simp [mixture2x2U2]; norm_num
    have hpsi10 : mixture2x2Psi1 0 = 1 := by simp [mixture2x2Psi1]
    have hpsi20 : mixture2x2Psi2 0 = 1 := by simp [mixture2x2Psi2]
    have hpsi15 : mixture2x2Psi1 5 = 0.9 := by simp [mixture2x2Psi1]; norm_num
    have hpsi25 : mixture2x2Psi2 5 = 0.9 := by simp [mixture2x2Psi2]; norm_num
    have hphi2 : mixture2x2Phi2 (1 - 0) = 0 := by simp [mixture2x2Phi2]
    have hphi2' : mixture2x2Phi2 (6 - 5) = 0 := by simp [mixture2x2Phi2]; norm_num
    have hphi1 : 0 < mixture2x2Phi1 (1 - 0) := Real.exp_pos _
    have hphi1' : mixture2x2Phi1 (6 - 5) = mixture2x2Phi1 (1 - 0) := by
      simp [mixture2x2Phi1]; norm_num
    rw [hu1, hu2, hpsi10, hpsi20, hpsi15, hpsi25, hphi2, hphi2', hphi1']
    simp only [sub_zero] at *
    have hpos_sum : 0 < 0.6 * 0.7 * mixture2x2Phi1 1 * mixture2x2V1 0 +
        0.225 * 0.6 * mixture2x2Phi1 1 * mixture2x2V2 0 := by
      have hv1 := hv1_pos 0
      have hv2 := hv2_pos 0
      positivity
    intro heq
    have hdiff :
        0.1 * (0.6 * 0.7 * mixture2x2Phi1 1 * mixture2x2V1 0 +
          0.225 * 0.6 * mixture2x2Phi1 1 * mixture2x2V2 0) = 0 := by
      linarith
    linarith
  have hshift_coord : ∀ i : Fin 2,
      (mixture2x2Shift : EuclideanSpace ℝ (Fin 2)) i = (0.8 : ℝ) := by
    intro i
    simp [mixture2x2Shift]
  have hasym :
      mixture2x2Kernel 5 6 0 mixture2x2Shift ≠ mixture2x2Kernel 5 6 mixture2x2Shift 0 := by
    rw [mixture2x2Kernel_of_lt (by norm_num), mixture2x2Kernel_of_lt (by norm_num)]
    have hu10 : mixture2x2U1 0 = 0.7 := by simp [mixture2x2U1]; norm_num
    have hu20 : mixture2x2U2 0 = 0.6 := by simp [mixture2x2U2]; norm_num
    have hu1s : mixture2x2U1 mixture2x2Shift = 0.46 := by
      simp [mixture2x2U1, hshift_coord 1]; norm_num
    have hu2s : mixture2x2U2 mixture2x2Shift = 0.28 := by
      simp [mixture2x2U2, hshift_coord 1]; norm_num
    have hpsi1 : mixture2x2Psi1 5 = 0.9 := by simp [mixture2x2Psi1]; norm_num
    have hpsi2 : mixture2x2Psi2 5 = 0.9 := by simp [mixture2x2Psi2]; norm_num
    have hphi2 : mixture2x2Phi2 (6 - 5) = 0 := by simp [mixture2x2Phi2]; norm_num
    have hphi1 : 0 < mixture2x2Phi1 (6 - 5) := Real.exp_pos _
    have hnorm_s : ‖mixture2x2Shift‖ ^ 2 = 1.28 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hshift_coord 0, hshift_coord 1]
      norm_num
    have hnorm_2s : ‖-mixture2x2Shift - mixture2x2Shift‖ ^ 2 = 5.12 := by
      rw [show -mixture2x2Shift - mixture2x2Shift = (-2 : ℝ) • mixture2x2Shift by module,
        norm_smul, Real.norm_eq_abs, mul_pow, show |(-2 : ℝ)| ^ 2 = 4 by norm_num, hnorm_s]
      norm_num
    have hv1_symm : mixture2x2V1 (0 - mixture2x2Shift) = mixture2x2V1 (mixture2x2Shift - 0) := by
      simp [mixture2x2V1]
    have hv2_zero : mixture2x2V2 (mixture2x2Shift - 0) = (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ := by
      simp [mixture2x2V2]
    have hv2_neg : mixture2x2V2 (0 - mixture2x2Shift) =
        (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ * Real.exp (-5.12 / (2 * (0.3 : ℝ) ^ 2)) := by
      simp [mixture2x2V2, hnorm_2s]
    have hv2_lt : mixture2x2V2 (0 - mixture2x2Shift) < mixture2x2V2 (mixture2x2Shift - 0) := by
      rw [hv2_neg, hv2_zero]
      have hexp_lt : Real.exp (-5.12 / (2 * (0.3 : ℝ) ^ 2)) < 1 :=
        Real.exp_lt_one_iff.2 (by norm_num)
      have hden : 0 < (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ := by positivity
      nlinarith
    have hv1_pos0 := hv1_pos (mixture2x2Shift - 0)
    have hv2_pos0 := hv2_pos (0 - mixture2x2Shift)
    rw [hu10, hu20, hu1s, hu2s, hpsi1, hpsi2, hphi2, hv1_symm]
    intro heq
    have hcomb :
        (0.6 * 0.9 * 0.7 * mixture2x2Phi1 (6 - 5) * mixture2x2V1 (mixture2x2Shift - 0) +
          0.225 * 0.9 * 0.6 * mixture2x2Phi1 (6 - 5) * mixture2x2V2 (mixture2x2Shift - 0)) =
        (0.6 * 0.9 * 0.46 * mixture2x2Phi1 (6 - 5) * mixture2x2V1 (mixture2x2Shift - 0) +
          0.225 * 0.9 * 0.28 * mixture2x2Phi1 (6 - 5) * mixture2x2V2 (0 - mixture2x2Shift)) := by
      linarith
    have hterm1 :
        0.6 * 0.9 * 0.46 * mixture2x2Phi1 (6 - 5) * mixture2x2V1 (mixture2x2Shift - 0) <
        0.6 * 0.9 * 0.7 * mixture2x2Phi1 (6 - 5) * mixture2x2V1 (mixture2x2Shift - 0) := by
      have hh : 0 < (0.6 * 0.9 * 0.7 - 0.6 * 0.9 * 0.46) *
          (mixture2x2Phi1 (6 - 5) * mixture2x2V1 (mixture2x2Shift - 0)) :=
        mul_pos (by norm_num) (mul_pos hphi1 hv1_pos0)
      linarith
    have hterm2 :
        0.225 * 0.9 * 0.28 * mixture2x2Phi1 (6 - 5) * mixture2x2V2 (0 - mixture2x2Shift) <
        0.225 * 0.9 * 0.6 * mixture2x2Phi1 (6 - 5) * mixture2x2V2 (mixture2x2Shift - 0) := by
      have hh1 : 0.225 * 0.9 * 0.28 * mixture2x2V2 (0 - mixture2x2Shift) <
          0.225 * 0.9 * 0.6 * mixture2x2V2 (mixture2x2Shift - 0) := by
        nlinarith
      nlinarith
    linarith
  have hneg : mixture2x2Kernel 0 0.2 0 mixture2x2Shift < 0 := by
    rw [mixture2x2Kernel_of_lt (by norm_num)]
    have hu1 : mixture2x2U1 0 = 0.7 := by simp [mixture2x2U1]; norm_num
    have hu2 : mixture2x2U2 0 = 0.6 := by simp [mixture2x2U2]; norm_num
    have hpsi1 : mixture2x2Psi1 0 = 1 := by simp [mixture2x2Psi1]
    have hpsi2 : mixture2x2Psi2 0 = 1 := by simp [mixture2x2Psi2]
    have hphi1 : mixture2x2Phi1 (0.2 - 0) < 1 := by
      rw [mixture2x2Phi1, Real.exp_lt_one_iff]; norm_num
    have hphi1_pos : 0 < mixture2x2Phi1 (0.2 - 0) := Real.exp_pos _
    have hphi2 : mixture2x2Phi2 (0.2 - 0) = -0.8 := by
      rw [mixture2x2Phi2]; norm_num
    have hnorm_s : ‖mixture2x2Shift - 0‖ ^ 2 = 1.28 := by
      rw [sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hshift_coord 0, hshift_coord 1]
      norm_num
    have hphi1_le : mixture2x2Phi1 (0.2 - 0) ≤ (5 / 7 : ℝ) := by
      rw [mixture2x2Phi1]
      have hneg_eq : (-2 : ℝ) * (0.2 - 0) = -0.4 := by norm_num
      rw [hneg_eq, Real.exp_neg]
      have h1 : (1.4 : ℝ) ≤ Real.exp 0.4 := by
        linarith [Real.add_one_lt_exp (by norm_num : (0.4 : ℝ) ≠ 0)]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hv1_tight : mixture2x2V1 (mixture2x2Shift - 0) ≤
        (2 * Real.pi * (0.2 : ℝ) ^ 2)⁻¹ * (1 / 17 : ℝ) := by
      rw [mixture2x2V1, hnorm_s]
      have hexp_le : Real.exp (-1.28 / (2 * (0.2 : ℝ) ^ 2)) ≤ (1 / 17 : ℝ) := by
        have h16 : (-1.28 : ℝ) / (2 * (0.2 : ℝ) ^ 2) = -16 := by norm_num
        rw [h16, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
        linarith [Real.add_one_lt_exp (by norm_num : (16 : ℝ) ≠ 0)]
      exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hv2_val : mixture2x2V2 (mixture2x2Shift - 0) = (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ := by
      simp [mixture2x2V2]
    rw [hu1, hu2, hpsi1, hpsi2, hphi2, hv2_val]
    have hv1_pos0 := (hv1_pos (mixture2x2Shift - 0)).le
    have hv1_vs_pi : 0.336 * mixture2x2V1 (mixture2x2Shift - 0) ≤ (0.3 : ℝ) * (Real.pi)⁻¹ := by
      have h1 : 0.336 * mixture2x2V1 (mixture2x2Shift - 0) ≤
          0.336 * ((2 * Real.pi * (0.2 : ℝ) ^ 2)⁻¹ * (1 / 17 : ℝ)) := by nlinarith
      refine h1.trans ?_
      have hcoef : 0.336 * ((2 * Real.pi * (0.2 : ℝ) ^ 2)⁻¹ * (1 / 17 : ℝ)) =
          (0.336 * 12.5 / 17) * (Real.pi)⁻¹ := by field_simp; norm_num
      rw [hcoef]
      have hpi_inv : 0 ≤ (Real.pi)⁻¹ := by positivity
      nlinarith
    have hterm_r0 :
        0.6 * 1 * 0.7 * mixture2x2Phi1 (0.2 - 0) * mixture2x2V1 (mixture2x2Shift - 0) +
          0.15 * 1 * 0.7 * -0.8 * mixture2x2V1 (mixture2x2Shift - 0) ≤
        (0.3 : ℝ) * (Real.pi)⁻¹ := by
      have hsub : 0.6 * 1 * 0.7 * mixture2x2Phi1 (0.2 - 0) + 0.15 * 1 * 0.7 * -0.8 ≤ 0.336 := by
        nlinarith [hphi1_le]
      calc _ = (0.6 * 1 * 0.7 * mixture2x2Phi1 (0.2 - 0) + 0.15 * 1 * 0.7 * -0.8) *
            mixture2x2V1 (mixture2x2Shift - 0) := by ring
        _ ≤ 0.336 * mixture2x2V1 (mixture2x2Shift - 0) := mul_le_mul_of_nonneg_right hsub hv1_pos0
        _ ≤ (0.3 : ℝ) * (Real.pi)⁻¹ := hv1_vs_pi
    have hterm_r1 :
        0.225 * 1 * 0.6 * mixture2x2Phi1 (0.2 - 0) * (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ +
          0.525 * 1 * 0.6 * -0.8 * (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ ≤
        (-0.8 : ℝ) * (Real.pi)⁻¹ := by
      have hinv_pos : 0 < (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ := by positivity
      have hsub : 0.225 * 1 * 0.6 * mixture2x2Phi1 (0.2 - 0) + 0.525 * 1 * 0.6 * -0.8 ≤ -0.15 := by
        nlinarith [hphi1_le]
      have h1 : 0.225 * 1 * 0.6 * mixture2x2Phi1 (0.2 - 0) * (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ +
          0.525 * 1 * 0.6 * -0.8 * (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ ≤
          -0.15 * (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ := by nlinarith
      refine h1.trans ?_
      have hcoef : -0.15 * (2 * Real.pi * (0.3 : ℝ) ^ 2)⁻¹ = (-0.15 / 0.18) * (Real.pi)⁻¹ := by
        field_simp; norm_num
      rw [hcoef]
      have hpi_inv : 0 ≤ (Real.pi)⁻¹ := by positivity
      nlinarith
    have hpi_inv_pos : 0 < (Real.pi)⁻¹ := by positivity
    linarith
  exact ⟨hnonstat, hasym, hneg⟩

end Mixture2x2

end Papers.arxiv_2504_06364
