module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalDependence
public import Papers.arxiv_2502_15952.FeedForward

/-!
# Zero-Preserving Subsets and Forward Partial Derivative Infrastructure

Coordinate-restriction projections, architectural hidden-neuron index sets, the two-sided
`IsZeroPreservingSubset` predicate, forward coordinate derivative recursion `ffLayerActDeriv`, and
compact activation/activation-derivative bounds for multi-layer feed-forward networks from
Section 4 and Appendix D of Kumar & Haupt,
`arXiv:2502.15952v3`.

## Main declarations

* `projZeroSub`, `projZeroSubCLM`, `IsZeroPreservingSubset`: coordinate-restriction projection onto
  a weight subset `S` and invariance of `projZeroSub S (u t) = 0` along all two-sided local
  training-loss gradient flow solutions anchored at `t = 0`.
* `ffLayerRowSet`, `ffLayerColSet`, `ffZeroPreservingSet`: hidden-neuron incoming row sets
  `W_l[j, :]`, outgoing column sets `W_{l+1}[:, j]`, and architectural zero-preserving unions.
* `ffLayerActDeriv`, `ffLayerAct_hasDerivAt_coord`, `ffNet_grad_apply`: explicit forward
  directional derivative recursion for `ffNet` coordinate partial derivatives.
* `ffLayerActDeriv_eq_zero_of_le`, `exists_ffLayerAct_bounds_on_closedBall`: zero-propagation
  before the perturbed layer and uniform compact activation/Lipschitz bounds on `closedBall 0 R`.

## Source correspondence

* `sample.tex`:
  - Def. (zero-preserving subset): `projZeroSub`, `IsZeroPreservingSubset`.
  - Forward partial derivative identities in the proof of `\label{zp_subs_ff}`:
    `ffLayerActDeriv`, `ffNet_grad_apply`, `exists_ffLayerAct_bounds_on_closedBall`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Zero-Preserving Subset Definitions and Architectural Index Sets -/

section ZeroPreserving

/-- Restriction projection onto a subset `S : Finset (Fin N)` of parameter coordinates. -/
noncomputable def projZeroSub {N : ℕ} (S : Finset (Fin N))
    (w : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 fun idx ↦ if idx ∈ S then w idx else 0

theorem projZeroSub_def {N : ℕ} (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin N)) :
    projZeroSub S w = WithLp.toLp 2 (fun idx ↦ if idx ∈ S then w idx else 0) := rfl

@[simp, grind =]
theorem projZeroSub_apply {N : ℕ} (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin N))
    (idx : Fin N) :
    projZeroSub S w idx = if idx ∈ S then w idx else 0 := rfl

@[simp]
theorem projZeroSub_zero {N : ℕ} (S : Finset (Fin N)) :
    projZeroSub S (0 : EuclideanSpace ℝ (Fin N)) = 0 := by
  ext idx; simp

@[simp]
theorem projZeroSub_add {N : ℕ} (S : Finset (Fin N))
    (w₁ w₂ : EuclideanSpace ℝ (Fin N)) :
    projZeroSub S (w₁ + w₂) = projZeroSub S w₁ + projZeroSub S w₂ := by
  ext idx; simp only [projZeroSub_apply, PiLp.add_apply]; split_ifs <;> ring

@[simp]
theorem projZeroSub_neg {N : ℕ} (S : Finset (Fin N)) (w : EuclideanSpace ℝ (Fin N)) :
    projZeroSub S (-w) = -projZeroSub S w := by
  ext idx; simp only [projZeroSub_apply, PiLp.neg_apply]; split_ifs <;> ring

@[simp]
theorem projZeroSub_sub {N : ℕ} (S : Finset (Fin N))
    (w₁ w₂ : EuclideanSpace ℝ (Fin N)) :
    projZeroSub S (w₁ - w₂) = projZeroSub S w₁ - projZeroSub S w₂ := by
  ext idx; simp only [projZeroSub_apply, PiLp.sub_apply]; split_ifs <;> ring

@[simp]
theorem projZeroSub_smul {N : ℕ} (S : Finset (Fin N)) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin N)) :
    projZeroSub S (c • w) = c • projZeroSub S w := by
  ext idx; simp only [projZeroSub_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring

/-- Bounded linear operator corresponding to `projZeroSub S`. -/
noncomputable def projZeroSubCLM {N : ℕ} (S : Finset (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearMap.toContinuousLinearMap
    { toFun := projZeroSub S
      map_add' := projZeroSub_add S
      map_smul' := projZeroSub_smul S }

@[simp]
theorem projZeroSubCLM_apply {N : ℕ} (S : Finset (Fin N))
    (w : EuclideanSpace ℝ (Fin N)) :
    projZeroSubCLM S w = projZeroSub S w := rfl

theorem norm_projZeroSub_sq {N : ℕ} (S : Finset (Fin N))
    (w : EuclideanSpace ℝ (Fin N)) :
    ‖projZeroSub S w‖ ^ 2 = ∑ idx ∈ S, (w idx) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [projZeroSub_apply, Real.norm_eq_abs, sq_abs, apply_ite (· ^ 2),
    zero_pow two_ne_zero, Finset.sum_ite_mem, Finset.univ_inter]

theorem norm_projZeroSub_le {N : ℕ} (S : Finset (Fin N))
    (w : EuclideanSpace ℝ (Fin N)) :
    ‖projZeroSub S w‖ ≤ ‖w‖ := by
  have hsq : ‖projZeroSub S w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_projZeroSub_sq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    exact Finset.sum_le_univ_sum_of_nonneg (f := fun idx : Fin N ↦ (w idx) ^ 2)
      fun _ ↦ sq_nonneg _
  nlinarith [norm_nonneg (projZeroSub S w), norm_nonneg w]

theorem projZeroSub_eq_zero_iff {N : ℕ} {S : Finset (Fin N)}
    {w : EuclideanSpace ℝ (Fin N)} :
    projZeroSub S w = 0 ↔ ∀ idx ∈ S, w idx = 0 := by
  constructor
  · intro h idx hidx
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v idx) h
    simpa only [projZeroSub_apply, hidx, ↓reduceIte, PiLp.zero_apply] using hi
  · intro h
    ext idx
    simp only [projZeroSub_apply, PiLp.zero_apply]
    split_ifs with hidx
    · exact h idx hidx
    · rfl

theorem norm_projZeroSub_eq_zero_iff {N : ℕ} {S : Finset (Fin N)}
    {w : EuclideanSpace ℝ (Fin N)} :
    ‖projZeroSub S w‖ = 0 ↔ ∀ idx ∈ S, w idx = 0 := by
  rw [norm_eq_zero, projZeroSub_eq_zero_iff]

theorem norm_projZeroSub_le_sub_of_vanish {N : ℕ} {S : Finset (Fin N)}
    {w v : EuclideanSpace ℝ (Fin N)} (hv : ‖projZeroSub S v‖ = 0) :
    ‖projZeroSub S w‖ ≤ ‖w - v‖ := by
  have hv0 : projZeroSub S v = 0 := norm_eq_zero.mp hv
  calc ‖projZeroSub S w‖ = ‖projZeroSub S w - projZeroSub S v‖ := by rw [hv0, sub_zero]
    _ = ‖projZeroSub S (w - v)‖ := by rw [projZeroSub_sub]
    _ ≤ ‖w - v‖ := norm_projZeroSub_le S (w - v)

/-- Parameter subset `S : Finset (Fin k)` is a **zero-preserving subset** for the gradient flow
$\dot{w} = -\nabla \mathcal{L}(w)$ if for every local two-sided ODE solution `u` on `[a, b]`
with `a ≤ 0 ≤ b`, vanishing of `projZeroSub S (u 0)` forces `‖projZeroSub S (u t)‖ = 0` for
all `t ∈ [a, b]`. -/
def IsZeroPreservingSubset {d k n : ℕ}
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (S : Finset (Fin k)) : Prop :=
  ∀ ⦃a b : ℝ⦄ ⦃u : ℝ → EuclideanSpace ℝ (Fin k)⦄,
    a ≤ 0 → 0 ≤ b →
    ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ a b u →
    ‖projZeroSub S (u 0)‖ = 0 →
    ∀ t ∈ Icc a b, ‖projZeroSub S (u t)‖ = 0

theorem IsZeroPreservingSubset.apply_global {d k n : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {ℓ : ℝ → ℝ → ℝ}
    {S : Finset (Fin k)} (hS : IsZeroPreservingSubset H x y ℓ S)
    {w₀ : EuclideanSpace ℝ (Fin k)} {u : ℝ → EuclideanSpace ℝ (Fin k)}
    (hu : ODE.IsGlobalODESol (fun w ↦ -trainingLossGrad H x y ℓ w) univ w₀ u)
    (hz : ‖projZeroSub S w₀‖ = 0) (t : ℝ) :
    ‖projZeroSub S (u t)‖ = 0 := by
  let a := min t 0
  let b := max t 0
  have ha : a ≤ 0 := min_le_right _ _
  have hb : 0 ≤ b := le_max_right _ _
  have hloc : ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ a b u :=
    ⟨ha.trans hb, fun _ _ ↦ trivial, fun s _ ↦ (hu.hasDerivAt s).hasDerivWithinAt⟩
  have hu0 : ‖projZeroSub S (u 0)‖ = 0 := by simpa only [hu.apply_zero] using hz
  exact hS ha hb hloc hu0 t ⟨min_le_left _ _, le_max_left _ _⟩

theorem IsZeroPreservingSubset.apply_gfSol {d k n : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {S : Finset (Fin k)} (hS : IsZeroPreservingSubset H x y ℓ S)
    {w₀ : EuclideanSpace ℝ (Fin k)} (hz : ‖projZeroSub S w₀‖ = 0)
    {t : ℝ} (ht_nn : 0 ≤ t) (ht_max : (t : WithTop ℝ) < gfMaxTime H x y ℓ w₀) :
    ‖projZeroSub S (gfSol H x y ℓ w₀ t)‖ = 0 := by
  have hloc := (gfSol_isLocalForwardODESol hH hℓ x w₀ ht_nn ht_max).to_isLocalODESolIcc
  have hz0 : ‖projZeroSub S (gfSol H x y ℓ w₀ 0)‖ = 0 := by
    simpa only [gfSol_zero] using hz
  exact hS le_rfl ht_nn hloc hz0 t ⟨ht_nn, le_rfl⟩

/-- Coordinate indices belonging to row `j` of layer matrix `W_{l₀}`. -/
noncomputable def ffLayerRowSet {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (l₀ : Fin M) (j : Fin (dims l₀.succ)) : Finset (Fin (ffTotalDim dims)) :=
  Finset.univ.image fun r : Fin (dims l₀.castSucc) ↦ ffIdxEquiv dims ⟨l₀, (j, r)⟩

/-- Coordinate indices belonging to column `j` of layer matrix `W_{l₁}`. -/
noncomputable def ffLayerColSet {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (l₁ : Fin M) (j : Fin (dims l₁.castSucc)) : Finset (Fin (ffTotalDim dims)) :=
  Finset.univ.image fun q : Fin (dims l₁.succ) ↦ ffIdxEquiv dims ⟨l₁, (q, j)⟩

/-- Combined architectural zero-preserving parameter subset induced by hidden-neuron subsets
`S l ⊆ Fin (dims ⟨l.val + 1, _⟩)` for `l : Fin (M - 1)`. -/
noncomputable def ffZeroPreservingSet {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (S : ∀ l : Fin (M - 1), Finset (Fin (dims ⟨l.val + 1, by omega⟩))) :
    Finset (Fin (ffTotalDim dims)) :=
  Finset.univ.biUnion fun l : Fin (M - 1) ↦
    let l₀ : Fin M := ⟨l.val, by omega⟩
    let l₁ : Fin M := ⟨l.val + 1, by omega⟩
    (S l).biUnion fun j ↦ ffLayerRowSet dims l₀ j ∪ ffLayerColSet dims l₁ j

theorem mem_ffLayerRowSet_iff {M : ℕ} {dims : Fin (M + 1) → ℕ}
    {l₀ : Fin M} {j : Fin (dims l₀.succ)} {idx : Fin (ffTotalDim dims)} :
    idx ∈ ffLayerRowSet dims l₀ j ↔ ∃ r, ffIdxEquiv dims ⟨l₀, (j, r)⟩ = idx := by
  simp [ffLayerRowSet]

theorem mem_ffLayerColSet_iff {M : ℕ} {dims : Fin (M + 1) → ℕ}
    {l₁ : Fin M} {j : Fin (dims l₁.castSucc)} {idx : Fin (ffTotalDim dims)} :
    idx ∈ ffLayerColSet dims l₁ j ↔ ∃ q, ffIdxEquiv dims ⟨l₁, (q, j)⟩ = idx := by
  simp [ffLayerColSet]

theorem mem_ffZeroPreservingSet_iff {M : ℕ} {dims : Fin (M + 1) → ℕ}
    {S : ∀ l : Fin (M - 1), Finset (Fin (dims ⟨l.val + 1, by omega⟩))}
    {idx : Fin (ffTotalDim dims)} :
    idx ∈ ffZeroPreservingSet dims S ↔
      ∃ l : Fin (M - 1), ∃ j ∈ S l,
        idx ∈ ffLayerRowSet dims ⟨l.val, by omega⟩ j ∨
          idx ∈ ffLayerColSet dims ⟨l.val + 1, by omega⟩ j := by
  simp only [ffZeroPreservingSet, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_union]

theorem norm_proj_ffLayerRowSet_sq {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (l₀ : Fin M) (j : Fin (dims l₀.succ)) (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ ^ 2 =
      ∑ r : Fin (dims l₀.castSucc), (ffUnpack dims w l₀ j r) ^ 2 := by
  rw [norm_projZeroSub_sq, ffLayerRowSet, Finset.sum_image]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [ffUnpack_apply]
  · intro a _ b _ hab
    have hinj := (ffIdxEquiv dims).injective hab
    have hpair : (j, a) = (j, b) := eq_of_heq (Sigma.mk.inj_iff.mp hinj).2
    exact (Prod.mk.inj hpair).2

theorem norm_proj_ffLayerColSet_sq {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (l₁ : Fin M) (j : Fin (dims l₁.castSucc)) (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    ‖projZeroSub (ffLayerColSet dims l₁ j) w‖ ^ 2 =
      ∑ q : Fin (dims l₁.succ), (ffUnpack dims w l₁ q j) ^ 2 := by
  rw [norm_projZeroSub_sq, ffLayerColSet, Finset.sum_image]
  · refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [ffUnpack_apply]
  · intro a _ b _ hab
    have hinj := (ffIdxEquiv dims).injective hab
    have hpair : (a, j) = (b, j) := eq_of_heq (Sigma.mk.inj_iff.mp hinj).2
    exact (Prod.mk.inj hpair).1

theorem abs_ffUnpack_le_norm_proj_rowSet {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (l₀ : Fin M) (j : Fin (dims l₀.succ)) (r : Fin (dims l₀.castSucc))
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    |ffUnpack dims w l₀ j r| ≤ ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := by
  let idx := ffIdxEquiv dims ⟨l₀, (j, r)⟩
  have hmem : idx ∈ ffLayerRowSet dims l₀ j := mem_ffLayerRowSet_iff.mpr ⟨r, rfl⟩
  have hle := PiLp.norm_apply_le (projZeroSub (ffLayerRowSet dims l₀ j) w) idx
  simpa only [projZeroSub_apply, hmem, ↓reduceIte, Real.norm_eq_abs, ffUnpack_apply] using hle

theorem abs_ffUnpack_le_norm_proj_colSet {M : ℕ} (dims : Fin (M + 1) → ℕ)
    (l₁ : Fin M) (q : Fin (dims l₁.succ)) (j : Fin (dims l₁.castSucc))
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) :
    |ffUnpack dims w l₁ q j| ≤ ‖projZeroSub (ffLayerColSet dims l₁ j) w‖ := by
  let idx := ffIdxEquiv dims ⟨l₁, (q, j)⟩
  have hmem : idx ∈ ffLayerColSet dims l₁ j := mem_ffLayerColSet_iff.mpr ⟨q, rfl⟩
  have hle := PiLp.norm_apply_le (projZeroSub (ffLayerColSet dims l₁ j) w) idx
  simpa only [projZeroSub_apply, hmem, ↓reduceIte, Real.norm_eq_abs, ffUnpack_apply] using hle

end ZeroPreserving

/-! ### 2. Forward Directional Derivative Recursion and Compact Activation Bounds -/

section ForwardDerivatives

/-- Forward directional derivative of layer activations along coordinate `idx`. -/
noncomputable def ffLayerActDeriv {M : ℕ} {dims : Fin (M + 1) → ℕ} (σ : ℝ → ℝ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) (idx : Fin (ffTotalDim dims)) :
    ∀ (l : ℕ) (hl : l ≤ M), Fin (dims ⟨l, Nat.lt_succ_of_le hl⟩) → ℝ
  | 0, _ => fun _ ↦ 0
  | l' + 1, hl => fun i ↦
      let prev := ffLayerAct σ W x l' (Nat.le_of_succ_le hl)
      let dprev := ffLayerActDeriv σ W x idx l' (Nat.le_of_succ_le hl)
      let pre := ∑ r : Fin (dims ⟨l', by omega⟩), W ⟨l', by omega⟩ i r * prev r
      let dpre := ∑ r : Fin (dims ⟨l', by omega⟩),
        ((if ffIdxEquiv dims ⟨⟨l', by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) * prev r +
          W ⟨l', by omega⟩ i r * dprev r)
      if l' + 1 < M then deriv σ pre * dpre else dpre

@[simp]
theorem ffLayerActDeriv_zero {M : ℕ} {dims : Fin (M + 1) → ℕ} (σ : ℝ → ℝ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) (idx : Fin (ffTotalDim dims))
    (hl : (0 : ℕ) ≤ M) (i : Fin (dims 0)) :
    ffLayerActDeriv σ W x idx 0 hl i = 0 := rfl

@[simp]
theorem ffLayerActDeriv_succ {M : ℕ} {dims : Fin (M + 1) → ℕ} (σ : ℝ → ℝ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) (idx : Fin (ffTotalDim dims))
    {l' : ℕ} (hl : l' + 1 ≤ M) (i : Fin (dims ⟨l' + 1, Nat.lt_succ_of_le hl⟩)) :
    ffLayerActDeriv σ W x idx (l' + 1) hl i =
      let prev := ffLayerAct σ W x l' (Nat.le_of_succ_le hl)
      let dprev := ffLayerActDeriv σ W x idx l' (Nat.le_of_succ_le hl)
      let pre := ∑ r : Fin (dims ⟨l', by omega⟩), W ⟨l', by omega⟩ i r * prev r
      let dpre := ∑ r : Fin (dims ⟨l', by omega⟩),
        ((if ffIdxEquiv dims ⟨⟨l', by omega⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) * prev r +
          W ⟨l', by omega⟩ i r * dprev r)
      if l' + 1 < M then deriv σ pre * dpre else dpre := rfl

theorem ffLayerAct_hasDerivAt_coord {M : ℕ} {dims : Fin (M + 1) → ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (x : EuclideanSpace ℝ (Fin (dims 0)))
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) (idx : Fin (ffTotalDim dims)) :
    ∀ (l : ℕ) (hl : l ≤ M) (i : Fin (dims ⟨l, Nat.lt_succ_of_le hl⟩)),
      HasDerivAt
        (fun t : ℝ ↦ ffLayerAct σ
          (ffUnpack dims (w + t • WithLp.toLp 2 (Pi.single idx (1 : ℝ)))) x l hl i)
        (ffLayerActDeriv σ (ffUnpack dims w) x idx l hl i) 0
  | 0, hl, i => by
      dsimp only [ffLayerActDeriv]
      have hd : HasDerivAt (fun _ : ℝ ↦ x i) (0 : ℝ) 0 := hasDerivAt_const (0 : ℝ) (x i)
      exact hd
  | l' + 1, hl, i => by
      let e : EuclideanSpace ℝ (Fin (ffTotalDim dims)) := WithLp.toLp 2 (Pi.single idx (1 : ℝ))
      have ih := fun r ↦ ffLayerAct_hasDerivAt_coord hσ x w idx l' (Nat.le_of_succ_le hl) r
      have hl' : l' < M := by omega
      have hterm : ∀ r : Fin (dims ⟨l', Nat.lt_succ_of_le (Nat.le_of_succ_le hl)⟩),
          HasDerivAt
            (fun t : ℝ ↦ ffUnpack dims (w + t • e) ⟨l', hl'⟩ i r *
              ffLayerAct σ (ffUnpack dims (w + t • e)) x l' (Nat.le_of_succ_le hl) r)
            ((if ffIdxEquiv dims ⟨⟨l', hl'⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
              ffLayerAct σ (ffUnpack dims w) x l' (Nat.le_of_succ_le hl) r +
              ffUnpack dims w ⟨l', hl'⟩ i r *
                ffLayerActDeriv σ (ffUnpack dims w) x idx l' (Nat.le_of_succ_le hl) r) 0 := by
        intro r
        have hw : HasDerivAt (fun t : ℝ ↦ ffUnpack dims (w + t • e) ⟨l', hl'⟩ i r)
            (if ffIdxEquiv dims ⟨⟨l', hl'⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) 0 := by
          have hline : HasDerivAt (fun t : ℝ ↦ w (ffIdxEquiv dims ⟨⟨l', hl'⟩, (i, r)⟩) +
              t * e (ffIdxEquiv dims ⟨⟨l', hl'⟩, (i, r)⟩))
              (e (ffIdxEquiv dims ⟨⟨l', hl'⟩, (i, r)⟩)) 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
              (e (ffIdxEquiv dims ⟨⟨l', hl'⟩, (i, r)⟩))).const_add
              (w (ffIdxEquiv dims ⟨⟨l', hl'⟩, (i, r)⟩))
          convert hline using 1
          · funext t; rw [ffUnpack_apply]; simp
          · simp [e, Pi.single_apply]
        have hmul := hw.fun_mul (ih r)
        rw [zero_smul, add_zero] at hmul
        exact hmul
      have hpre := HasDerivAt.fun_sum (u := Finset.univ) fun r _ ↦ hterm r
      by_cases hlt : l' + 1 < M
      · simp only [ffLayerAct_succ, ffLayerActDeriv, hlt, ↓reduceIte]
        let pre0 : ℝ := ∑ r : Fin (dims ⟨l', Nat.lt_succ_of_le (Nat.le_of_succ_le hl)⟩),
          ffUnpack dims (w + (0 : ℝ) • e) ⟨l', hl'⟩ i r *
            ffLayerAct σ (ffUnpack dims (w + (0 : ℝ) • e)) x l' (Nat.le_of_succ_le hl) r
        have hσ_d : HasDerivAt σ (deriv σ pre0) pre0 :=
          (hσ.differentiable one_ne_zero pre0).hasDerivAt
        have hcomp := hσ_d.comp (0 : ℝ) hpre
        dsimp only [pre0] at hcomp
        rw [zero_smul, add_zero] at hcomp
        exact hcomp
      · simp only [ffLayerAct_succ, ffLayerActDeriv, hlt, ↓reduceIte]
        exact hpre

theorem ffNet_grad_apply {M : ℕ} {dims : Fin (M + 1) → ℕ}
    (hlast : dims (Fin.last M) = 1) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (x : EuclideanSpace ℝ (Fin (dims 0)))
    (w : EuclideanSpace ℝ (Fin (ffTotalDim dims))) (idx : Fin (ffTotalDim dims)) :
    (∇ (ffNet hlast σ x) w) idx =
      ffLayerActDeriv σ (ffUnpack dims w) x idx M le_rfl
        ⟨0, by simpa [Fin.last] using hlast.symm ▸ zero_lt_one⟩ := by
  let e : EuclideanSpace ℝ (Fin (ffTotalDim dims)) := WithLp.toLp 2 (Pi.single idx (1 : ℝ))
  have hline : HasDerivAt (fun t : ℝ ↦ w + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add w
  have hg : HasFDerivAt (ffNet hlast σ x) (innerSL ℝ (∇ (ffNet hlast σ x) w))
      (w + (0 : ℝ) • e) := by
    rw [zero_smul, add_zero]
    exact ((ffNet_contDiff_one hlast hσ x).differentiable one_ne_zero w).hasGradientAt.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ ↦ ffNet hlast σ x (w + t • e))
      ⟪∇ (ffNet hlast σ x) w, e⟫_ℝ 0 := by
    simpa only [Function.comp_def, innerSL_apply_apply] using hg.comp_hasDerivAt 0 hline
  have h2 := ffLayerAct_hasDerivAt_coord hσ x w idx M le_rfl
    ⟨0, by simpa [Fin.last] using hlast.symm ▸ zero_lt_one⟩
  have heq : ⟪∇ (ffNet hlast σ x) w, e⟫_ℝ =
      ffLayerActDeriv σ (ffUnpack dims w) x idx M le_rfl
        ⟨0, by simpa [Fin.last] using hlast.symm ▸ zero_lt_one⟩ := h1.unique h2
  have hinner : ⟪∇ (ffNet hlast σ x) w, e⟫_ℝ = (∇ (ffNet hlast σ x) w) idx := by
    rw [PiLp.inner_apply]
    simp [e, Pi.single_apply]
  exact hinner.symm.trans heq

theorem ffLayerActDeriv_eq_zero_of_le {M : ℕ} {dims : Fin (M + 1) → ℕ} (σ : ℝ → ℝ)
    (W : ∀ l : Fin M, Matrix (Fin (dims l.succ)) (Fin (dims l.castSucc)) ℝ)
    (x : EuclideanSpace ℝ (Fin (dims 0))) {idx : Fin (ffTotalDim dims)}
    {l_idx : Fin M} {row_idx : Fin (dims l_idx.succ)} {col_idx : Fin (dims l_idx.castSucc)}
    (hidx : (ffIdxEquiv dims).symm idx = ⟨l_idx, (row_idx, col_idx)⟩) :
    ∀ (l : ℕ) (hl : l ≤ M), l ≤ l_idx.val →
      ∀ i, ffLayerActDeriv σ W x idx l hl i = 0
  | 0, _, _, _ => rfl
  | l' + 1, hl, hle, i => by
      have ih := ffLayerActDeriv_eq_zero_of_le σ W x hidx l' (Nat.le_of_succ_le hl) (by omega)
      have hl' : l' < M := by omega
      have hind : ∀ r : Fin (dims ⟨l', Nat.lt_succ_of_le (Nat.le_of_succ_le hl)⟩),
          ffIdxEquiv dims ⟨⟨l', hl'⟩, (i, r)⟩ ≠ idx := fun r heq ↦ by
        have h1 : (⟨⟨l', hl'⟩, (i, r)⟩ : FFWeightIdx dims) = ⟨l_idx, (row_idx, col_idx)⟩ := by
          rw [← hidx]; exact ((Equiv.symm_apply_eq (ffIdxEquiv dims)).mpr heq.symm).symm
        have h2 : (⟨l', hl'⟩ : Fin M) = l_idx := (Sigma.mk.inj_iff.mp h1).1
        have h3 : l' = l_idx.val := congrArg Fin.val h2
        omega
      dsimp only [ffLayerActDeriv]
      simp_rw [ih, mul_zero, add_zero]
      have hsum : (∑ r : Fin (dims ⟨l', Nat.lt_succ_of_le (Nat.le_of_succ_le hl)⟩),
          (if ffIdxEquiv dims ⟨⟨l', hl'⟩, (i, r)⟩ = idx then (1 : ℝ) else 0) *
            ffLayerAct σ W x l' (Nat.le_of_succ_le hl) r) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        simp [hind r]
      rw [hsum]
      split_ifs <;> simp

theorem exists_ffLayerAct_bounds_on_closedBall {M : ℕ} {dims : Fin (M + 1) → ℕ}
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ0 : σ 0 = 0)
    (x : EuclideanSpace ℝ (Fin (dims 0))) {R : ℝ} (hR : 0 ≤ R) :
    ∃ (C_b D_b K_σ : ℝ), 1 ≤ C_b ∧ 1 ≤ D_b ∧ 1 ≤ K_σ ∧
      (∀ w : EuclideanSpace ℝ (Fin (ffTotalDim dims)), w ∈ closedBall 0 R →
        (∀ (l : ℕ) (hl : l ≤ M) i,
          |ffLayerAct σ (ffUnpack dims w) x l hl i| ≤ C_b) ∧
        (∀ (l' : ℕ) (hl' : l' < M) i,
          |deriv σ (∑ r : Fin (dims ⟨l', Nat.lt_succ_of_le (Nat.le_of_lt hl')⟩),
            ffUnpack dims w ⟨l', hl'⟩ i r *
              ffLayerAct σ (ffUnpack dims w) x l' (Nat.le_of_lt hl') r)| ≤ D_b) ∧
        (∀ (l₀ : Fin M) (hl₀ : l₀.val + 1 < M) (j : Fin (dims l₀.succ)),
          |ffLayerAct σ (ffUnpack dims w) x (l₀.val + 1) (Nat.le_of_lt hl₀) j| ≤
            K_σ * (dims l₀.castSucc : ℝ) * C_b *
              ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖)) := by
  have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin (ffTotalDim dims))) R) :=
    isCompact_closedBall 0 R
  have hne : (closedBall (0 : EuclideanSpace ℝ (Fin (ffTotalDim dims))) R).Nonempty :=
    ⟨0, mem_closedBall_self hR⟩
  have hC_layer : ∀ l : Fin (M + 1), ∃ C ≥ (1 : ℝ),
      ∀ w : EuclideanSpace ℝ (Fin (ffTotalDim dims)), w ∈ closedBall 0 R →
        ∀ i : Fin (dims ⟨l.val, Nat.lt_succ_of_le (Nat.le_of_lt_succ l.isLt)⟩),
          |ffLayerAct σ (ffUnpack dims w) x l.val (Nat.le_of_lt_succ l.isLt) i| ≤ C := by
    intro l
    let hl : l.val ≤ M := Nat.le_of_lt_succ l.isLt
    have hCi : ∀ i : Fin (dims ⟨l.val, Nat.lt_succ_of_le hl⟩), ∃ C_i ≥ (0 : ℝ),
        ∀ w : EuclideanSpace ℝ (Fin (ffTotalDim dims)), w ∈ closedBall 0 R →
          |ffLayerAct σ (ffUnpack dims w) x l.val hl i| ≤ C_i := fun i ↦ by
      have hcont : ContinuousOn (fun w ↦ |ffLayerAct σ (ffUnpack dims w) x l.val hl i|)
          (closedBall 0 R) :=
        ((ffLayerAct_contDiff_one hσ x l.val hl i).continuous.abs).continuousOn
      obtain ⟨wmax, _, hwmax⟩ := hcomp.exists_isMaxOn hne hcont
      exact ⟨max |ffLayerAct σ (ffUnpack dims wmax) x l.val hl i| 0, le_max_right _ _,
        fun w hw ↦ (hwmax hw).trans (le_max_left _ _)⟩
    choose C_i hC_i0 hC_i using hCi
    refine ⟨1 + ∑ i, C_i i,
      by have : 0 ≤ ∑ i, C_i i := Finset.sum_nonneg fun i _ ↦ hC_i0 i; linarith,
      fun w hw i ↦ ?_⟩
    have hle := hC_i i w hw
    have hsum := Finset.single_le_sum (fun j _ ↦ hC_i0 j) (Finset.mem_univ i)
    linarith
  choose C_l hC_l1 hC_l using hC_layer
  let C_b : ℝ := 1 + ∑ l : Fin (M + 1), C_l l
  have hCb_ge1 : 1 ≤ C_b := by
    have : 0 ≤ ∑ l : Fin (M + 1), C_l l :=
      Finset.sum_nonneg fun l _ ↦ zero_le_one.trans (hC_l1 l)
    linarith
  have hCb_bd : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin (ffTotalDim dims))) R,
      ∀ (l : ℕ) (hl : l ≤ M) i, |ffLayerAct σ (ffUnpack dims w) x l hl i| ≤ C_b := by
    intro w hw l hl i
    let lf : Fin (M + 1) := ⟨l, Nat.lt_succ_of_le hl⟩
    have h1 := hC_l lf w hw i
    have h2 : C_l lf ≤ ∑ l' : Fin (M + 1), C_l l' :=
      Finset.single_le_sum (fun l' _ ↦ zero_le_one.trans (hC_l1 l')) (Finset.mem_univ lf)
    dsimp [C_b]
    linarith
  have hD_layer : ∀ l' : Fin M, ∃ D ≥ (1 : ℝ),
      ∀ w : EuclideanSpace ℝ (Fin (ffTotalDim dims)), w ∈ closedBall 0 R →
        ∀ i : Fin (dims l'.succ),
          |deriv σ (∑ r : Fin (dims ⟨l'.val, Nat.lt_succ_of_le (Nat.le_of_lt l'.isLt)⟩),
            ffUnpack dims w l' i r *
              ffLayerAct σ (ffUnpack dims w) x l'.val (Nat.le_of_lt l'.isLt) r)| ≤ D := by
    intro l'
    have hDi : ∀ i : Fin (dims l'.succ), ∃ D_i ≥ (0 : ℝ),
        ∀ w : EuclideanSpace ℝ (Fin (ffTotalDim dims)), w ∈ closedBall 0 R →
          |deriv σ (∑ r : Fin (dims ⟨l'.val, Nat.lt_succ_of_le (Nat.le_of_lt l'.isLt)⟩),
            ffUnpack dims w l' i r *
              ffLayerAct σ (ffUnpack dims w) x l'.val (Nat.le_of_lt l'.isLt) r)| ≤ D_i := by
      intro i
      have hpre_cd : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin (ffTotalDim dims)) ↦
          ∑ r : Fin (dims ⟨l'.val, Nat.lt_succ_of_le (Nat.le_of_lt l'.isLt)⟩),
            ffUnpack dims w l' i r *
              ffLayerAct σ (ffUnpack dims w) x l'.val (Nat.le_of_lt l'.isLt) r) := by
        refine ContDiff.sum fun r _ ↦ ContDiff.mul ?_ ?_
        · convert (EuclideanSpace.proj (ffIdxEquiv dims ⟨l', (i, r)⟩) :
            EuclideanSpace ℝ (Fin (ffTotalDim dims)) →L[ℝ] ℝ).contDiff
          rfl
        · exact ffLayerAct_contDiff_one hσ x l'.val (Nat.le_of_lt l'.isLt) r
      have hcont : ContinuousOn (fun w ↦ |deriv σ (∑ r : Fin (dims ⟨l'.val,
          Nat.lt_succ_of_le (Nat.le_of_lt l'.isLt)⟩),
          ffUnpack dims w l' i r *
            ffLayerAct σ (ffUnpack dims w) x l'.val (Nat.le_of_lt l'.isLt) r)|)
          (closedBall 0 R) :=
        ((hσ.continuous_deriv le_rfl).comp hpre_cd.continuous).abs.continuousOn
      obtain ⟨wmax, _, hwmax⟩ := hcomp.exists_isMaxOn hne hcont
      exact ⟨max |deriv σ (∑ r : Fin (dims ⟨l'.val, Nat.lt_succ_of_le (Nat.le_of_lt l'.isLt)⟩),
        ffUnpack dims wmax l' i r *
          ffLayerAct σ (ffUnpack dims wmax) x l'.val (Nat.le_of_lt l'.isLt) r)| 0,
        le_max_right _ _, fun w hw ↦ (hwmax hw).trans (le_max_left _ _)⟩
    choose D_i hD_i0 hD_i using hDi
    refine ⟨1 + ∑ i : Fin (dims l'.succ), D_i i,
      by have : 0 ≤ ∑ i, D_i i := Finset.sum_nonneg fun i _ ↦ hD_i0 i; linarith,
      fun w hw i ↦ ?_⟩
    have hle := hD_i i w hw
    have hsum := Finset.single_le_sum (fun j _ ↦ hD_i0 j) (Finset.mem_univ i)
    linarith
  choose D_l hD_l1 hD_l using hD_layer
  let D_b : ℝ := 1 + ∑ l' : Fin M, D_l l'
  have hDb_ge1 : 1 ≤ D_b := by
    have : 0 ≤ ∑ l' : Fin M, D_l l' :=
      Finset.sum_nonneg fun l' _ ↦ zero_le_one.trans (hD_l1 l')
    linarith
  have hDb_bd : ∀ w ∈ closedBall (0 : EuclideanSpace ℝ (Fin (ffTotalDim dims))) R,
      ∀ (l' : ℕ) (hl' : l' < M) i,
        |deriv σ (∑ r : Fin (dims ⟨l', Nat.lt_succ_of_le (Nat.le_of_lt hl')⟩),
          ffUnpack dims w ⟨l', hl'⟩ i r *
            ffLayerAct σ (ffUnpack dims w) x l' (Nat.le_of_lt hl') r)| ≤ D_b := by
    intro w hw l' hl' i
    have h1 := hD_l ⟨l', hl'⟩ w hw i
    have h2 : D_l ⟨l', hl'⟩ ≤ ∑ m : Fin M, D_l m :=
      Finset.single_le_sum (fun m _ ↦ zero_le_one.trans (hD_l1 m))
        (Finset.mem_univ (⟨l', hl'⟩ : Fin M))
    refine h1.trans ?_
    dsimp [D_b]
    linarith
  let maxDim : ℕ := Finset.univ.sup fun l : Fin (M + 1) ↦ dims l
  let B_pre : ℝ := (maxDim : ℝ) * R * C_b
  have hB_pre_nn : 0 ≤ B_pre := by positivity
  obtain ⟨K_lip, hK_lip⟩ := (hσ.locallyLipschitz.locallyLipschitzOn
    (s := closedBall (0 : ℝ) B_pre)).exists_lipschitzOnWith_of_compact
    (isCompact_closedBall 0 B_pre)
  let K_σ : ℝ := max (K_lip : ℝ) 1
  refine ⟨C_b, D_b, K_σ, hCb_ge1, hDb_ge1, le_max_right _ _, fun w hw ↦
    ⟨hCb_bd w hw, hDb_bd w hw, fun l₀ hl₀ j ↦ ?_⟩⟩
  have hw_norm : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw
  let pre : ℝ := ∑ r : Fin (dims ⟨l₀.val, Nat.lt_succ_of_le (Nat.le_of_lt l₀.isLt)⟩),
    ffUnpack dims w l₀ j r * ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_lt l₀.isLt) r
  have hW_bd : ∀ r : Fin (dims l₀.castSucc), |ffUnpack dims w l₀ j r| ≤ R := fun r ↦ by
    have h1 := PiLp.norm_apply_le w (ffIdxEquiv dims ⟨l₀, (j, r)⟩)
    simpa only [ffUnpack_apply, Real.norm_eq_abs] using h1.trans hw_norm
  have hact_bd : ∀ r : Fin (dims l₀.castSucc),
      |ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_lt l₀.isLt) r| ≤ C_b :=
    fun r ↦ hCb_bd w hw l₀.val (Nat.le_of_lt l₀.isLt) r
  have hpre_ball : |pre| ≤ B_pre := by
    have hdim_le : dims l₀.castSucc ≤ maxDim :=
      Finset.le_sup (f := fun l : Fin (M + 1) ↦ dims l) (Finset.mem_univ l₀.castSucc)
    calc |pre| ≤ ∑ r : Fin (dims l₀.castSucc),
          |ffUnpack dims w l₀ j r *
            ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_lt l₀.isLt) r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ r : Fin (dims l₀.castSucc), |ffUnpack dims w l₀ j r| *
            |ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_lt l₀.isLt) r| := by
          simp_rw [abs_mul]
      _ ≤ ∑ _r : Fin (dims l₀.castSucc), R * C_b := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul (hW_bd r) (hact_bd r)
            (abs_nonneg _) hR
      _ = (dims l₀.castSucc : ℝ) * (R * C_b) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (maxDim : ℝ) * (R * C_b) := by
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdim_le) (by positivity)
      _ = B_pre := by dsimp [B_pre]; ring
  have hσ_bd : |σ pre| ≤ K_σ * |pre| := by
    have h1 := hK_lip.dist_le_mul pre (mem_closedBall_zero_iff.mpr hpre_ball) 0
      (mem_closedBall_self hB_pre_nn)
    rw [Real.dist_eq, Real.dist_eq, hσ0, sub_zero, sub_zero] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  have hpre_row : |pre| ≤ (dims l₀.castSucc : ℝ) * C_b *
      ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := by
    calc |pre| ≤ ∑ r : Fin (dims l₀.castSucc), |ffUnpack dims w l₀ j r| *
          |ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_lt l₀.isLt) r| := by
          calc |pre| ≤ ∑ r : Fin (dims l₀.castSucc),
                |ffUnpack dims w l₀ j r *
                  ffLayerAct σ (ffUnpack dims w) x l₀.val (Nat.le_of_lt l₀.isLt) r| :=
                Finset.abs_sum_le_sum_abs _ _
            _ = _ := by simp_rw [abs_mul]
      _ ≤ ∑ _r : Fin (dims l₀.castSucc),
          ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ * C_b := by
          refine Finset.sum_le_sum fun r _ ↦ mul_le_mul
            (abs_ffUnpack_le_norm_proj_rowSet dims l₀ j r w) (hact_bd r)
            (abs_nonneg _) (norm_nonneg _)
      _ = (dims l₀.castSucc : ℝ) * C_b * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hK_nn : 0 ≤ K_σ := zero_le_one.trans (le_max_right _ _)
  have hσ_eq : ffLayerAct σ (ffUnpack dims w) x (l₀.val + 1) (Nat.le_of_lt hl₀) j = σ pre := by
    simp only [ffLayerAct_succ, hl₀, ↓reduceIte, Fin.eta, pre]
  rw [hσ_eq]
  calc |σ pre| ≤ K_σ * |pre| := hσ_bd
    _ ≤ K_σ * ((dims l₀.castSucc : ℝ) * C_b * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖) :=
        mul_le_mul_of_nonneg_left hpre_row hK_nn
    _ = K_σ * (dims l₀.castSucc : ℝ) * C_b * ‖projZeroSub (ffLayerRowSet dims l₀ j) w‖ := by ring

end ForwardDerivatives

end Papers.arxiv_2502_15952
