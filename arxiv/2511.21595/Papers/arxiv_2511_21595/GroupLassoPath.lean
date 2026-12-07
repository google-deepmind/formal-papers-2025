module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bernardi, Antonio Canale, Marco
   Stefanucci, "Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
   Penalties", arXiv:2511.21595 (v3), https://arxiv.org/abs/2511.21595. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.GroupPenalty
public import Papers.arxiv_2511_21595.TechnicalLemmas

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Instances.Matrix
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Regularization-Path Differentiability, Monotonicity, and Spectral Indefiniteness

Regularization-path calculus in $\gamma > 0$, degrees-of-freedom monotonicity criteria (Theorem 4,
Corollary 5), orthonormal closed-form path derivatives (Appendix B Corollary 13), and spectral
definiteness vs. indefiniteness of $\Pi_{\mathcal{A}_G} + \gamma\,\mathrm{d}\Pi_{\mathcal{A}_G} /
\mathrm{d}\gamma$ (Theorem 5) for Group Lasso from Section 2.2, Appendix A, and Appendix B of
Mauro Bernardi, Antonio Canale, and Marco Stefanucci, *"Degrees of Freedom in Penalized Regression:
Model Selection with Adaptive Penalties"*, `arXiv:2511.21595v3`, proved under standard Lean axioms.
Non-vacuity and sharpness counterexamples for Theorems 4 and 5 reside in
`Papers.«arxiv-2511.21595».GroupLassoPathCounterexamples`
(see `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`)).
-/

public section

namespace Papers.arxiv_2511_21595

open Filter Matrix ProbabilityTheory
open scoped BigOperators Topology ContDiff

section PathOperators

variable {n G : ℕ} {nGroup : Fin G → ℕ}

/-- Restriction $\beta_{\mathcal{A}_G}$ of `β : GroupIdx nGroup → ℝ` to groups in `S`. -/
def activeVec (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) : ActiveGroupIdx nGroup S → ℝ :=
  fun idx ↦ β ⟨idx.1.1, idx.2⟩
theorem activeVec_def (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    activeVec β S = fun idx ↦ β ⟨idx.1.1, idx.2⟩ := by rfl
@[simp, grind =] theorem activeVec_apply (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G))
    (idx : ActiveGroupIdx nGroup S) : activeVec β S idx = β ⟨idx.1.1, idx.2⟩ := by rfl
/-- Diagonal active-group weight matrix $W_{\mathcal{A}_G}$. -/
noncomputable def groupPathWeightDiag (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset (Fin
    G)) : Matrix (ActiveGroupIdx nGroup S) (ActiveGroupIdx nGroup S) ℝ :=
  Matrix.diagonal fun idx ↦ w idx.1.1 / vecNorm (groupSlice β idx.1.1)
theorem groupPathWeightDiag_def (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) :
    groupPathWeightDiag w β S =
      Matrix.diagonal fun idx ↦ w idx.1.1 / vecNorm (groupSlice β idx.1.1) := by rfl
@[simp, grind =] theorem groupPathWeightDiag_apply_same (w : Fin G → ℝ) (β : GroupIdx nGroup →
    ℝ) (S : Finset (Fin G)) (idx : ActiveGroupIdx nGroup S) : groupPathWeightDiag w β S idx idx
    = w idx.1.1 / vecNorm (groupSlice β idx.1.1) := by
  simp [groupPathWeightDiag_def]
@[simp, grind =] theorem groupPathWeightDiag_mulVec_apply (w : Fin G → ℝ) (β : GroupIdx nGroup →
    ℝ) (S : Finset (Fin G)) (z : ActiveGroupIdx nGroup S → ℝ) (idx : ActiveGroupIdx nGroup S) :
    (groupPathWeightDiag w β S *ᵥ z) idx = (w idx.1.1 / vecNorm (groupSlice β idx.1.1)) * z idx
    := by
  simp [groupPathWeightDiag_def, Matrix.mulVec_diagonal]
/-- Active-group path resolvent $R_{\mathcal{A}_G} = (G_{\mathcal{A}_G} + \gamma \Pi_S)^{-1}$. -/
noncomputable def groupPathResolvent (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w : Fin G
    → ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) : Matrix (ActiveGroupIdx nGroup S)
    (ActiveGroupIdx nGroup S) ℝ :=
  (gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix w β S)⁻¹
theorem groupPathResolvent_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w : Fin G → ℝ)
    (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) : groupPathResolvent X γ w β S =
      (gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix w β S)⁻¹ := by rfl
/-- Weighted active-group path operator $R_{\mathcal{A}_G}^\star = R_{\mathcal{A}_G} W_S$. -/
noncomputable def groupPathRStar (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w : Fin G →
    ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) : Matrix (ActiveGroupIdx nGroup S)
    (ActiveGroupIdx nGroup S) ℝ :=
  groupPathResolvent X γ w β S * groupPathWeightDiag w β S
theorem groupPathRStar_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w : Fin G → ℝ)
    (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G)) : groupPathRStar X γ w β S =
      groupPathResolvent X γ w β S * groupPathWeightDiag w β S := by rfl
/-- Single-group path derivative block $\mathrm{d}\Pi_g / \mathrm{d}\gamma$ at `(u, v)`. -/
noncomputable def groupPiDerivBlock {m : ℕ} (w : ℝ) (u v : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ
    :=
  let r := vecNorm u
  rankTwoPerturbMatrix ((w / r ^ 3) * (u ⬝ᵥ v)) (-((3 * w / r ^ 5) * (u ⬝ᵥ v))) (w / r ^ 3) u v
theorem groupPiDerivBlock_def {m : ℕ} (w : ℝ) (u v : Fin m → ℝ) :
    groupPiDerivBlock w u v = rankTwoPerturbMatrix ((w / vecNorm u ^ 3) * (u ⬝ᵥ v))
      (-((3 * w / vecNorm u ^ 5) * (u ⬝ᵥ v))) (w / vecNorm u ^ 3) u v := by rfl
/-- Single-group block of $\Pi_S + \gamma\,\mathrm{d}\Pi_S/\mathrm{d}\gamma$. -/
noncomputable def groupPiPlusGammaDerivBlock {m : ℕ} (γ w : ℝ) (u v : Fin m → ℝ) : Matrix (Fin
    m) (Fin m) ℝ :=
  let r := vecNorm u
  rankTwoPerturbMatrix (γ * (w / r ^ 3) * (u ⬝ᵥ v) + w / r)
    (-(γ * (3 * w / r ^ 5) * (u ⬝ᵥ v) + w / r ^ 3)) (γ * (w / r ^ 3)) u v
theorem groupPiPlusGammaDerivBlock_def {m : ℕ} (γ w : ℝ) (u v : Fin m → ℝ) :
    groupPiPlusGammaDerivBlock γ w u v =
      rankTwoPerturbMatrix (γ * (w / vecNorm u ^ 3) * (u ⬝ᵥ v) + w / vecNorm u)
        (-(γ * (3 * w / vecNorm u ^ 5) * (u ⬝ᵥ v) + w / vecNorm u ^ 3))
        (γ * (w / vecNorm u ^ 3)) u v := by rfl
/-- `groupPiPlusGammaDerivBlock γ w u v` is symmetric. -/
theorem isSymm_groupPiPlusGammaDerivBlock {m : ℕ} (γ w : ℝ) (u v : Fin m → ℝ) :
    (groupPiPlusGammaDerivBlock γ w u v).IsSymm := rankTwoPerturbMatrix_isSymm _ _ _ u v
/-- `groupPiPlusGammaDerivBlock γ w u v` is Hermitian. -/
theorem isHermitian_groupPiPlusGammaDerivBlock {m : ℕ} (γ w : ℝ) (u v : Fin m → ℝ) :
    (groupPiPlusGammaDerivBlock γ w u v).IsHermitian := rankTwoPerturbMatrix_isHermitian _ _ _ u v
/-- Algebraic decomposition $\Pi_g + \gamma \cdot (\mathrm{d}\Pi_g/\mathrm{d}\gamma)$. -/
theorem groupPiBlock_add_smul_derivBlock {m : ℕ} (γ w : ℝ) (u v : Fin m → ℝ) : groupPiBlock w u
    + γ • groupPiDerivBlock w u v = groupPiPlusGammaDerivBlock γ w u v := by
  ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, groupPiBlock_apply, smul_eq_mul,
    groupPiDerivBlock_def, groupPiPlusGammaDerivBlock_def, rankTwoPerturbMatrix_apply]
  split_ifs <;> ring
/-- Collinear direction identity $\mathrm{d}\Pi_g/\mathrm{d}\gamma|_{v = c u} = c \Pi_g$. -/
theorem groupPiDerivBlock_smul_right {m : ℕ} (w c : ℝ) {u : Fin m → ℝ} (hu : u ≠ 0) :
    groupPiDerivBlock w u (c • u) = c • groupPiBlock w u := by
  set r := vecNorm u; have hr : r ≠ 0 := (vecNorm_pos_iff.mpr hu).ne'
  have hdot : u ⬝ᵥ (c • u) = c * r ^ 2 := by
    rw [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_vecNorm_sq]
  ext i j; simp only [groupPiDerivBlock_def, rankTwoPerturbMatrix_apply, hdot, Matrix.smul_apply,
    groupPiBlock_apply, Pi.smul_apply, smul_eq_mul]
  change (w / r ^ 3 * (c * r ^ 2)) * (if i = j then 1 else 0) +
      -(3 * w / r ^ 5 * (c * r ^ 2)) * (u i * u j) +
      (w / r ^ 3) * (u i * (c * u j) + c * u i * u j) =
    c * (w * (1 / r * (if i = j then 1 else 0) - 1 / r ^ 3 * (u i * u j)))
  field_simp [hr]; ring
/-- Collinear perturbation identity $(\Pi_g + \gamma\,\mathrm{d}\Pi_g/\mathrm{d}\gamma)|_{v = c u}
= (1 + \gamma c) \Pi_g$. -/
theorem groupPiPlusGammaDerivBlock_smul_right {m : ℕ} (γ w c : ℝ) {u : Fin m → ℝ} (hu : u ≠ 0) :
    groupPiPlusGammaDerivBlock γ w u (c • u) = (1 + γ * c) • groupPiBlock w u := by
  rw [← groupPiBlock_add_smul_derivBlock, groupPiDerivBlock_smul_right w c hu,
    smul_smul, add_smul, one_smul]
/-- Block-diagonal curvature-path matrix $\Pi_S + \gamma\,\mathrm{d}\Pi_S/\mathrm{d}\gamma$. -/
noncomputable def groupPiPlusGammaDeriv (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w :
    Fin G → ℝ) (y : Fin n → ℝ) : Matrix (ActiveGroupIdx nGroup (groupActiveSet (groupLassoEst X
    y γ w))) (ActiveGroupIdx nGroup (groupActiveSet (groupLassoEst X y γ w))) ℝ :=
  let β := groupLassoEst X y γ w; let S := groupActiveSet β
  let rStarVec := groupPathRStar X γ w β S *ᵥ activeVec β S
  Matrix.blockDiagonal' fun g : S ↦
    groupPiPlusGammaDerivBlock γ (w g.1) (groupSlice β g.1) (fun k ↦ rStarVec ⟨g, k⟩)
theorem groupPiPlusGammaDeriv_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ)
    (w : Fin G → ℝ) (y : Fin n → ℝ) : groupPiPlusGammaDeriv X γ w y =
      let β := groupLassoEst X y γ w; let S := groupActiveSet β
      let rStarVec := groupPathRStar X γ w β S *ᵥ activeVec β S
      Matrix.blockDiagonal' fun g : S ↦
        groupPiPlusGammaDerivBlock γ (w g.1) (groupSlice β g.1) (fun k ↦ rStarVec ⟨g, k⟩) := by
  rfl
@[simp, grind =] theorem groupPiPlusGammaDeriv_apply_same (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (γ : ℝ) (w : Fin G → ℝ) (y : Fin n → ℝ) (g : groupActiveSet (groupLassoEst X y γ w))
    (k₁ k₂ : Fin (nGroup g.1)) :
    groupPiPlusGammaDeriv X γ w y ⟨g, k₁⟩ ⟨g, k₂⟩ =
      groupPiPlusGammaDerivBlock γ (w g.1) (groupSlice (groupLassoEst X y γ w) g.1)
        (fun k ↦ (groupPathRStar X γ w (groupLassoEst X y γ w)
          (groupActiveSet (groupLassoEst X y γ w)) *ᵥ
          activeVec (groupLassoEst X y γ w) (groupActiveSet (groupLassoEst X y γ w))) ⟨g, k⟩)
        k₁ k₂ := by simp [groupPiPlusGammaDeriv_def]
theorem groupPiPlusGammaDeriv_apply_of_ne (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w :
    Fin G → ℝ) (y : Fin n → ℝ) {g₁ g₂ : groupActiveSet (groupLassoEst X y γ w)} (hne : g₁ ≠ g₂)
    (k₁ : Fin (nGroup g₁.1)) (k₂ : Fin (nGroup g₂.1)) : groupPiPlusGammaDeriv X γ w y ⟨g₁, k₁⟩
    ⟨g₂, k₂⟩ = 0 := by
  simp [groupPiPlusGammaDeriv_def, Matrix.blockDiagonal'_apply, hne]
/-- `groupPiPlusGammaDeriv X γ w y` is symmetric. -/
theorem isSymm_groupPiPlusGammaDeriv (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w : Fin G
    → ℝ) (y : Fin n → ℝ) : (groupPiPlusGammaDeriv X γ w y).IsSymm := by
  rw [Matrix.IsSymm, groupPiPlusGammaDeriv_def, Matrix.blockDiagonal'_transpose]
  congr 1; ext g : 1; exact isSymm_groupPiPlusGammaDerivBlock _ _ _ _
/-- `groupPiPlusGammaDeriv X γ w y` is Hermitian. -/
theorem isHermitian_groupPiPlusGammaDeriv (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w :
    Fin G → ℝ) (y : Fin n → ℝ) : (groupPiPlusGammaDeriv X γ w y).IsHermitian :=
  isSymm_groupPiPlusGammaDeriv X γ w y
/-- Auxiliary positive-definite weight matrix $B_{\mathrm{cor5}}$ from Theorem 4 & Corollary 5. -/
noncomputable def coro5MatrixB (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w : Fin G → ℝ)
    (y : Fin n → ℝ) : Matrix (ActiveGroupIdx nGroup (groupActiveSet (groupLassoEst X y γ w)))
    (ActiveGroupIdx nGroup (groupActiveSet (groupLassoEst X y γ w))) ℝ :=
  let β := groupLassoEst X y γ w; let S := groupActiveSet β; let X_S := groupActiveDesign X S
  let M_S := X_S * (gramMatrix X_S)⁻¹
  let R_n := ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w β S)⁻¹
  M_Sᵀ * R_n * groupHatMatrix X S * R_n * M_S
theorem coro5MatrixB_def (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (γ : ℝ) (w : Fin G → ℝ)
    (y : Fin n → ℝ) : coro5MatrixB X γ w y =
      let β := groupLassoEst X y γ w; let S := groupActiveSet β; let X_S := groupActiveDesign X S
      let M_S := X_S * (gramMatrix X_S)⁻¹
      let R_n := ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X w β S)⁻¹
      M_Sᵀ * R_n * groupHatMatrix X S * R_n * M_S := by rfl
/-- Positive definiteness of `groupPathResolvent X γ w β S`. -/
theorem posDef_groupPathResolvent {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {γ : ℝ} {w : Fin G →
    ℝ} {β : GroupIdx nGroup → ℝ} {S : Finset (Fin G)} (hX : Function.Injective X.mulVec) (hγ : 0
    ≤ γ) (hw : ∀ g ∈ S, 0 ≤ w g) (hβ : ∀ g ∈ S, groupSlice β g ≠ 0) : (groupPathResolvent X γ w
    β S).PosDef :=
  (posDef_gramMatrix_add_smul (injective_groupActiveDesign hX S)
    (posSemidef_groupPiMatrix hw hβ) hγ).inv
/-- Symmetry of `groupPathResolvent X γ w β S`. -/
theorem isSymm_groupPathResolvent {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {γ : ℝ} {w : Fin G →
    ℝ} {β : GroupIdx nGroup → ℝ} {S : Finset (Fin G)} (hX : Function.Injective X.mulVec) (hγ : 0
    ≤ γ) (hw : ∀ g ∈ S, 0 ≤ w g) (hβ : ∀ g ∈ S, groupSlice β g ≠ 0) : (groupPathResolvent X γ w
    β S).IsSymm := by
  rw [Matrix.IsSymm]
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    (posDef_groupPathResolvent hX hγ hw hβ).isHermitian
private lemma mul_groupPathResolvent {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {γ : ℝ} {w : Fin G
    → ℝ} {β : GroupIdx nGroup → ℝ} {S : Finset (Fin G)} (hX : Function.Injective X.mulVec) (hγ :
    0 ≤ γ) (hw : ∀ g ∈ S, 0 ≤ w g) (hβ : ∀ g ∈ S, groupSlice β g ≠ 0) : (gramMatrix
    (groupActiveDesign X S) + γ • groupPiMatrix w β S) * groupPathResolvent X γ w β S = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_isUnit_det _ |>.mp
    (posDef_gramMatrix_add_smul (injective_groupActiveDesign hX S)
      (posSemidef_groupPiMatrix hw hβ) hγ).isUnit)
private lemma groupPathResolvent_mul {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {γ : ℝ} {w : Fin G
    → ℝ} {β : GroupIdx nGroup → ℝ} {S : Finset (Fin G)} (hX : Function.Injective X.mulVec) (hγ :
    0 ≤ γ) (hw : ∀ g ∈ S, 0 ≤ w g) (hβ : ∀ g ∈ S, groupSlice β g ≠ 0) : groupPathResolvent X γ w
    β S * (gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix w β S) = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp
    (posDef_gramMatrix_add_smul (injective_groupActiveDesign hX S)
      (posSemidef_groupPiMatrix hw hβ) hγ).isUnit)
private lemma blockDiagonal'_mulVec_apply {S : Finset (Fin G)} (B : ∀ g : S, Matrix (Fin (nGroup
    g.1)) (Fin (nGroup g.1)) ℝ) (z : ActiveGroupIdx nGroup S → ℝ) (g : S) (k : Fin (nGroup g.1))
    : (Matrix.blockDiagonal' B *ᵥ z) ⟨g, k⟩ = (B g *ᵥ fun k' ↦ z ⟨g, k'⟩) k := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]; rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hg'
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply, hg'.symm]
  · intro hg; exact absurd (Finset.mem_univ g) hg
private lemma groupPiMatrix_mulVec_apply (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset
    (Fin G)) (z : ActiveGroupIdx nGroup S → ℝ) (g : S) (k : Fin (nGroup g.1)) : (groupPiMatrix w
    β S *ᵥ z) ⟨g, k⟩ = (groupPiBlock (w g.1) (groupSlice β g.1) *ᵥ fun k' ↦ z ⟨g, k'⟩) k := by
  rw [groupPiMatrix_def]; exact blockDiagonal'_mulVec_apply _ z g k
private def embedActive {S : Finset (Fin G)} (g : S) (x : Fin (nGroup g.1) → ℝ) :
    ActiveGroupIdx nGroup S → ℝ := fun ⟨g', k⟩ ↦ if h : g' = g then x (h ▸ k) else 0
private lemma blockDiagonal'_quadForm_eq_sum {S : Finset (Fin G)} (B : ∀ g : S, Matrix (Fin
    (nGroup g.1)) (Fin (nGroup g.1)) ℝ) (z : ActiveGroupIdx nGroup S → ℝ) : z ⬝ᵥ
    (Matrix.blockDiagonal' B *ᵥ z) = ∑ g : S, (fun k ↦ z ⟨g, k⟩) ⬝ᵥ (B g *ᵥ fun k ↦ z ⟨g, k⟩) :=
    by
  simp only [dotProduct, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    rw [blockDiagonal'_mulVec_apply]
private lemma embedActive_quadForm_blockDiagonal' {S : Finset (Fin G)} (B : ∀ g : S, Matrix (Fin
    (nGroup g.1)) (Fin (nGroup g.1)) ℝ) (g : S) (x : Fin (nGroup g.1) → ℝ) : embedActive g x ⬝ᵥ
    (Matrix.blockDiagonal' B *ᵥ embedActive g x) = x ⬝ᵥ (B g *ᵥ x) := by
  rw [blockDiagonal'_quadForm_eq_sum, Finset.sum_eq_single g]
  · have hslice : (fun k ↦ embedActive g x ⟨g, k⟩) = x := by ext k; simp [embedActive]
    rw [hslice]
  · intro g' _ hg'
    have h0 : (fun k ↦ embedActive g x ⟨g', k⟩) = 0 := by ext k; simp [embedActive, hg']
    rw [h0, zero_dotProduct]
  · intro hg; exact absurd (Finset.mem_univ g) hg
/-- Blockwise positive-semidefiniteness characterization for `Matrix.blockDiagonal' B`. -/
theorem posSemidef_blockDiagonal'_iff {S : Finset (Fin G)} {B : ∀ g : S, Matrix (Fin
    (nGroup g.1)) (Fin (nGroup g.1)) ℝ} (hSymm : ∀ g : S, (B g).IsSymm) : (Matrix.blockDiagonal'
    B).PosSemidef ↔ ∀ g : S, (B g).PosSemidef := by
  have hBSymm : (Matrix.blockDiagonal' B).IsSymm := by
    rw [Matrix.IsSymm, Matrix.blockDiagonal'_transpose]; congr 1; ext g : 1; exact hSymm g
  refine ⟨fun hpsd g ↦ PosSemidef.of_dotProduct_mulVec_nonneg (hSymm g) fun x ↦ ?_,
    fun hblk ↦ PosSemidef.of_dotProduct_mulVec_nonneg hBSymm fun z ↦ ?_⟩
  · simp only [star_trivial]; rw [← embedActive_quadForm_blockDiagonal' B g x]
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (embedActive g x)
  · simp only [star_trivial, blockDiagonal'_quadForm_eq_sum]
    refine Finset.sum_nonneg fun g _ ↦ ?_
    simpa only [star_trivial] using (hblk g).dotProduct_mulVec_nonneg _

end PathOperators

section PathDifferentiability

variable {n G : ℕ} {nGroup : Fin G → ℕ}
  {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ} {γ γ₀ : ℝ} {w : Fin G → ℝ}
private lemma abs_apply_le_vecNorm {κ : Type*} [Fintype κ] (v : κ → ℝ) (k : κ) : |v k| ≤ vecNorm
    v := by
  have hsq : |v k| ^ 2 ≤ vecNorm v ^ 2 := by
    rw [sq_abs, vecNorm_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ k)
  nlinarith [abs_nonneg (v k), vecNorm_nonneg v]
private lemma continuousAt_groupLassoEst_gamma (y : Fin n → ℝ) (hX : Function.Injective
    X.mulVec) (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) : ContinuousAt (fun γ ↦ groupLassoEst X y γ w)
    γ₀ := by
  obtain ⟨C, hC_pos, hLip⟩ := exists_lipschitz_groupLassoEst hX
  rw [continuousAt_pi]; intro idx; rw [Metric.continuousAt_iff]; intro ε hε
  set W := ∑ g : Fin G, w g; have hW_nn : 0 ≤ W := Finset.sum_nonneg fun g _ ↦ hw g
  refine ⟨min (γ₀ / 2) (ε / (C * (W + 1))), lt_min (half_pos hγ₀) (div_pos hε (by positivity)),
    fun γ hγ_dist ↦ ?_⟩
  rw [Real.dist_eq] at hγ_dist ⊢
  have hγ_pos : 0 ≤ γ := by linarith [abs_lt.mp (lt_of_lt_of_le hγ_dist (min_le_left _ _))]
  have hbound := hLip y y γ γ₀ w w hγ_pos hγ₀.le hw hw
  simp only [sub_self, vecNorm_zero, zero_add] at hbound
  have hsum : (∑ g : Fin G, |γ * w g - γ₀ * w g|) = |γ - γ₀| * W := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← sub_mul, abs_mul, abs_of_nonneg (hw g)]
  rw [hsum] at hbound
  have hcoord := abs_apply_le_vecNorm (groupLassoEst X y γ w - groupLassoEst X y γ₀ w) idx
  rw [Pi.sub_apply] at hcoord
  have hlt2 := (lt_div_iff₀ (by positivity : 0 < C * (W + 1))).mp
    (lt_of_lt_of_le hγ_dist (min_le_right _ _))
  nlinarith [abs_nonneg (γ - γ₀), hC_pos]
private lemma continuous_vecNorm {κ : Type*} [Fintype κ] : Continuous (vecNorm : (κ → ℝ) → ℝ) :=
    by
  classical
  have heq : (vecNorm : (κ → ℝ) → ℝ) = fun v ↦ Real.sqrt (∑ k : κ, v k ^ 2) := by
    ext v; rw [← vecNorm_sq v, Real.sqrt_sq (vecNorm_nonneg v)]
  rw [heq]; refine Real.continuous_sqrt.comp ?_
  suffices ∀ s : Finset κ, Continuous (fun v : κ → ℝ ↦ ∑ k ∈ s, v k ^ 2) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert j s hj ih => simp_rw [Finset.sum_insert hj]; exact ((continuous_apply j).pow 2).add ih
/-- Local constancy of the active group set and persistence of `IsRegularGroupLasso` on an open
neighborhood `U ⊆ (0, ∞)` around any regular `γ₀ > 0`. -/
theorem exists_open_nhds_groupActiveSet_eq (hX : Function.Injective X.mulVec) (hγ₀ : 0 < γ₀) (hw
    : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w) : ∃ U : Set ℝ, IsOpen U ∧ γ₀ ∈ U ∧ U ⊆
    Set.Ioi 0 ∧ ∀ γ ∈ U, groupActiveSet (groupLassoEst X y γ w) = groupActiveSet (groupLassoEst
    X y γ₀ w) ∧ IsRegularGroupLasso X y γ w := by
  set β₀ := groupLassoEst X y γ₀ w; set S := groupActiveSet β₀
  let V : Set ℝ := {γ : ℝ | 0 < γ ∧
    (∀ g ∈ S, 0 < vecNorm (groupSlice (groupLassoEst X y γ w) g)) ∧
    (∀ g, g ∉ S → vecNorm (groupSlice (Xᵀ *ᵥ (y - groupLassoFitted X y γ w)) g) < γ * w g)}
  have hβ_cont := continuousAt_groupLassoEst_gamma y hX hγ₀ hw
  have hslice_cont : ∀ g : Fin G,
      ContinuousAt (fun γ ↦ vecNorm (groupSlice (groupLassoEst X y γ w) g)) γ₀ := fun g ↦
    continuous_vecNorm.continuousAt.comp (continuousAt_pi.mpr fun k ↦ by
      simpa only [groupSlice_apply] using (continuousAt_pi.mp hβ_cont) ⟨g, k⟩)
  have hdual_cont : ∀ g : Fin G, ContinuousAt
      (fun γ ↦ vecNorm (groupSlice (Xᵀ *ᵥ (y - groupLassoFitted X y γ w)) g)) γ₀ := fun g ↦ by
    refine continuous_vecNorm.continuousAt.comp (continuousAt_pi.mpr fun k ↦ ?_)
    have hfit : ContinuousAt (fun γ ↦ y - groupLassoFitted X y γ w) γ₀ := by
      simp only [groupLassoFitted_def]; exact continuousAt_const.sub
        ((Matrix.toLin' X).toContinuousLinearMap.continuous.continuousAt.comp hβ_cont)
    simpa [groupSlice_apply] using (continuousAt_pi.mp
      ((Matrix.toLin' Xᵀ).toContinuousLinearMap.continuous.continuousAt.comp hfit)) ⟨g, k⟩
  have hact_ev : ∀ᶠ γ in 𝓝 γ₀, ∀ g ∈ S, 0 < vecNorm (groupSlice (groupLassoEst X y γ w) g) := by
    rw [Filter.eventually_all]; intro g; by_cases hg : g ∈ S
    · filter_upwards [(hslice_cont g).eventually
        (Ioi_mem_nhds (vecNorm_pos_iff.mpr (mem_groupActiveSet_iff.mp hg)))] with γ hγ _ using hγ
    · exact Eventually.of_forall fun _ h ↦ (hg h).elim
  have hinact_ev : ∀ᶠ γ in 𝓝 γ₀, ∀ g, g ∉ S →
      vecNorm (groupSlice (Xᵀ *ᵥ (y - groupLassoFitted X y γ w)) g) < γ * w g := by
    rw [Filter.eventually_all]; intro g; by_cases hg : g ∈ S
    · exact Eventually.of_forall fun _ hnot ↦ (hnot hg).elim
    · have h0 : groupSlice β₀ g = 0 := by simpa [S, mem_groupActiveSet_iff] using hg
      have hslack := sub_pos.mpr ((isRegularGroupLasso_iff X y γ₀ w).mp hreg g h0)
      filter_upwards [((continuousAt_id.mul continuousAt_const).sub (hdual_cont g)).eventually
        (Ioi_mem_nhds hslack)] with γ hγ _ using sub_pos.mp hγ
  have hV_nhds : V ∈ 𝓝 γ₀ := by
    filter_upwards [Ioi_mem_nhds hγ₀, hact_ev, hinact_ev] with γ h1 h2 h3 using ⟨h1, h2, h3⟩
  refine ⟨interior V, isOpen_interior, mem_interior_iff_mem_nhds.mpr hV_nhds,
    fun γ hγ ↦ (interior_subset hγ).1, fun γ hγ ↦ ?_⟩
  rcases interior_subset hγ with ⟨hγ_pos, hact, hinact⟩
  have hS_eq : groupActiveSet (groupLassoEst X y γ w) = S := by
    ext g; rw [mem_groupActiveSet_iff]; exact ⟨fun hne ↦ by
      by_contra hg_not
      exact hne (groupSlice_groupLassoEst_eq_zero_of_dual_lt hX hγ_pos.le hw (hinact g hg_not)),
      fun hg ↦ vecNorm_pos_iff.mp (hact g hg)⟩
  refine ⟨hS_eq, (isRegularGroupLasso_iff X y γ w).mpr fun g hzero ↦ hinact g ?_⟩
  rw [← hS_eq, mem_groupActiveSet_iff]; exact not_not.mpr hzero
private noncomputable def groupActiveKKTMap (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n
    → ℝ) (w : Fin G → ℝ) (S : Finset (Fin G)) (p : ℝ × (ActiveGroupIdx nGroup S → ℝ)) :
    ActiveGroupIdx nGroup S → ℝ :=
  -((groupActiveDesign X S)ᵀ *ᵥ (y - groupActiveDesign X S *ᵥ p.2)) +
    p.1 • (fun idx ↦ (w idx.1.1 / vecNorm (fun k ↦ p.2 ⟨idx.1, k⟩)) * p.2 idx)
private lemma groupActiveKKTMap_eq_zero_of_activeSet_eq {S : Finset (Fin G)} (hX :
    Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g) (hS : groupActiveSet
    (groupLassoEst X y γ w) = S) : groupActiveKKTMap X y w S (γ, activeVec (groupLassoEst X y γ
    w) S) = 0 := by
  set β := groupLassoEst X y γ w
  have hkkt := (isGroupLassoKKT_iff X y γ w β).mp
    ((eq_groupLassoEst_iff_kkt (y := y) hX hγ hw β).mp rfl)
  have hsupp : ∀ g, g ∉ S → groupSlice β g = 0 := fun g hg ↦ by
    rwa [← hS, mem_groupActiveSet_iff, not_not] at hg
  have hXmul : groupActiveDesign X S *ᵥ activeVec β S = X *ᵥ β := by
    simpa [activeVec_def] using groupActiveDesign_mulVec_of_support X hsupp
  ext ⟨g, k⟩
  have hdual : ((groupActiveDesign X S)ᵀ *ᵥ (y - X *ᵥ β)) ⟨g, k⟩ =
      groupSlice (Xᵀ *ᵥ (y - X *ᵥ β)) g.1 k := by
    simp [Matrix.mulVec, dotProduct, groupActiveDesign_apply, groupSlice_apply]
  have hkkt_g := congrFun (hkkt.1 g.1 (mem_groupActiveSet_iff.mp (hS ▸ g.2))) k
  simp only [groupActiveKKTMap, hXmul, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
    Pi.zero_apply, hdual, activeVec_apply, smul_eq_mul]
  simp only [Pi.smul_apply, smul_eq_mul, groupSlice_apply] at hkkt_g
  have hslice_eq : (fun k' ↦ β ⟨g.1, k'⟩) = groupSlice β g.1 := (groupSlice_def β g.1).symm
  rw [hslice_eq, groupSlice_apply, hkkt_g]; ring
private lemma contDiffAt_snd_coord (S : Finset (Fin G)) (γ₀ : ℝ) (b₀ : ActiveGroupIdx nGroup S →
    ℝ) (idx : ActiveGroupIdx nGroup S) : ContDiffAt ℝ 1 (fun p : ℝ × (ActiveGroupIdx nGroup S →
    ℝ) ↦ p.2 idx) (γ₀, b₀) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ActiveGroupIdx nGroup S ↦ ℝ) idx).comp
    (ContinuousLinearMap.snd ℝ ℝ (ActiveGroupIdx nGroup S → ℝ))).contDiff.contDiffAt
private lemma contDiffAt_groupActiveKKTMap (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (y : Fin n →
    ℝ) (w : Fin G → ℝ) (S : Finset (Fin G)) (γ₀ : ℝ) {b₀ : ActiveGroupIdx nGroup S → ℝ} (hb₀ : ∀
    g : S, (fun k ↦ b₀ ⟨g, k⟩) ≠ 0) : ContDiffAt ℝ 1 (groupActiveKKTMap X y w S) (γ₀, b₀) := by
  rw [contDiffAt_pi]; intro ⟨g, k⟩
  let L₁ := (Matrix.toLin' (groupActiveDesign X S)).toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ ℝ (ActiveGroupIdx nGroup S → ℝ))
  let L₂ := (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : ActiveGroupIdx nGroup S ↦ ℝ) ⟨g, k⟩).comp
    (Matrix.toLin' (groupActiveDesign X S)ᵀ).toContinuousLinearMap
  have hlin : ContDiffAt ℝ 1 (fun p : ℝ × (ActiveGroupIdx nGroup S → ℝ) ↦
      -(((groupActiveDesign X S)ᵀ *ᵥ (y - groupActiveDesign X S *ᵥ p.2)) ⟨g, k⟩)) (γ₀, b₀) :=
    (L₂.contDiff.comp (contDiff_const.sub L₁.contDiff)).neg.contDiffAt
  have hsq : ContDiffAt ℝ 1
      (fun p : ℝ × (ActiveGroupIdx nGroup S → ℝ) ↦ ∑ k' : Fin (nGroup g.1), (p.2 ⟨g, k'⟩) ^ 2)
      (γ₀, b₀) := ContDiffAt.sum fun k' _ ↦ (contDiffAt_snd_coord S γ₀ b₀ ⟨g, k'⟩).pow 2
  have hsq_ne : (∑ k' : Fin (nGroup g.1), (b₀ ⟨g, k'⟩) ^ 2) ≠ 0 := by
    rw [← vecNorm_sq]; exact pow_ne_zero 2 (vecNorm_pos_iff.mpr (hb₀ g)).ne'
  have hnorm : ContDiffAt ℝ 1
      (fun p : ℝ × (ActiveGroupIdx nGroup S → ℝ) ↦ vecNorm (fun k' ↦ p.2 ⟨g, k'⟩)) (γ₀, b₀) := by
    have heq : (fun p : ℝ × (ActiveGroupIdx nGroup S → ℝ) ↦ vecNorm (fun k' ↦ p.2 ⟨g, k'⟩)) =
        fun p ↦ Real.sqrt (∑ k' : Fin (nGroup g.1), (p.2 ⟨g, k'⟩) ^ 2) := by
      ext p; rw [← vecNorm_sq (fun k' ↦ p.2 ⟨g, k'⟩), Real.sqrt_sq (vecNorm_nonneg _)]
    rw [heq]; exact hsq.sqrt hsq_ne
  exact hlin.add (contDiffAt_fst.mul ((contDiffAt_const.div hnorm
    (vecNorm_pos_iff.mpr (hb₀ g)).ne').mul (contDiffAt_snd_coord S γ₀ b₀ ⟨g, k⟩)))
private lemma hasFDerivAt_groupActiveKKTMap (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (y : Fin n → ℝ) (w : Fin G → ℝ) (γ₀ : ℝ) (β₀ : GroupIdx nGroup → ℝ) :
    let S := groupActiveSet β₀; let b₀ := activeVec β₀ S
    let M := gramMatrix (groupActiveDesign X S) + γ₀ • groupPiMatrix w β₀ S
    let ξ := groupPathWeightDiag w β₀ S *ᵥ b₀
    HasFDerivAt (groupActiveKKTMap X y w S)
      (((Matrix.toLin' M).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ _)) +
        (ContinuousLinearMap.fst ℝ ℝ _).smulRight ξ) (γ₀, b₀) := by
  intro S b₀ M ξ; let X_S := groupActiveDesign X S; let G_S := gramMatrix X_S
  have hlin : HasFDerivAt
      (fun p : ℝ × (ActiveGroupIdx nGroup S → ℝ) ↦ -(X_Sᵀ *ᵥ (y - X_S *ᵥ p.2)))
      ((Matrix.toLin' G_S).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ _))
      (γ₀, b₀) := by
    have heq : (fun p : ℝ × (ActiveGroupIdx nGroup S → ℝ) ↦ -(X_Sᵀ *ᵥ (y - X_S *ᵥ p.2))) =
        fun p ↦ -(X_Sᵀ *ᵥ y) + G_S *ᵥ p.2 := by
      ext p idx; have hmul : X_Sᵀ *ᵥ (X_S *ᵥ p.2) = G_S *ᵥ p.2 := by
        rw [Matrix.mulVec_mulVec]; dsimp [G_S, X_S]; rw [← gramMatrix_def]
      rw [Matrix.mulVec_sub, hmul]; simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply]; ring
    rw [heq]; simpa using (((Matrix.toLin' G_S).toContinuousLinearMap.comp
      (ContinuousLinearMap.snd ℝ ℝ _)).hasFDerivAt (x := (γ₀, b₀))).const_add (-(X_Sᵀ *ᵥ y))
  let H : (ActiveGroupIdx nGroup S → ℝ) → (ActiveGroupIdx nGroup S → ℝ) :=
    fun b idx ↦ (w idx.1.1 / vecNorm (fun k ↦ b ⟨idx.1, k⟩)) * b idx
  have hH_b₀ : H b₀ = ξ := by ext ⟨g, k⟩; simp [H, ξ, b₀, groupSlice_def]
  let fPi := (Matrix.toLin' (groupPiMatrix w β₀ S)).toContinuousLinearMap
  have hH : HasFDerivAt H fPi b₀ := by
    have hfPi_eq : fPi = ContinuousLinearMap.pi fun idx ↦
        (ContinuousLinearMap.proj (R := ℝ) idx).comp fPi := by ext db idx; rfl
    rw [hfPi_eq, hasFDerivAt_pi]; intro ⟨g, k⟩
    let P_slice : (ActiveGroupIdx nGroup S → ℝ) →L[ℝ] (Fin (nGroup g.1) → ℝ) :=
      ContinuousLinearMap.pi fun k' ↦
        ContinuousLinearMap.proj (R := ℝ) (⟨g, k'⟩ : ActiveGroupIdx nGroup S)
    have hPb₀ : P_slice b₀ = groupSlice β₀ g.1 := by ext k'; simp [P_slice, b₀, groupSlice_apply]
    have hunit := (hasFDerivAt_unitVec (mem_groupActiveSet_iff.mp g.2)).const_smul (w g.1)
    rw [← hPb₀] at hunit
    have hcomp := ((ContinuousLinearMap.proj (R := ℝ) k).hasFDerivAt.comp _ hunit).comp b₀
      P_slice.hasFDerivAt
    have hfun_eq : (((ContinuousLinearMap.proj (R := ℝ) k) ∘
        (w g.1 • fun z : Fin (nGroup g.1) → ℝ ↦ (1 / ‖WithLp.toLp 2 z‖) • z)) ∘ P_slice) =
        fun b : ActiveGroupIdx nGroup S → ℝ ↦
          (w g.1 / vecNorm (fun k' ↦ b ⟨g, k'⟩)) * b ⟨g, k⟩ := by
      ext b; simp [P_slice, vecNorm_apply, div_eq_mul_inv, mul_left_comm, mul_comm]
    rw [hfun_eq] at hcomp; refine hcomp.congr_fderiv ?_; ext db; rw [hPb₀]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, Pi.smul_apply, smul_eq_mul, fPi]
    rw [groupPiMatrix_mulVec_apply, groupPiBlock_def, vecNorm_apply]
    simp [P_slice, Matrix.smul_mulVec]
  have hsum := hlin.add ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ)
    (F := ActiveGroupIdx nGroup S → ℝ) (p := (γ₀, b₀))).smul
    (hH.comp (γ₀, b₀) (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ActiveGroupIdx nGroup S → ℝ))))
  have hmap_eq : ((fun p : ℝ × (ActiveGroupIdx nGroup S → ℝ) ↦ -(X_Sᵀ *ᵥ (y - X_S *ᵥ p.2))) +
      ((Prod.fst : ℝ × (ActiveGroupIdx nGroup S → ℝ) → ℝ) • (H ∘ Prod.snd))) =
      groupActiveKKTMap X y w S := by ext p idx; rfl
  rw [hmap_eq] at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun ⟨dγ, db⟩ ↦ funext fun idx ↦ ?_)
  simp [M, G_S, X_S, fPi, hH_b₀, add_assoc]
/-- Implicit-function path derivative (`\label{eq:IFT_Pi_FINAL}`) of the active coefficient vector
`γ ↦ activeVec (groupLassoEst X y γ w) S` at any regular `γ₀ > 0`. -/
theorem hasDerivAt_activeVec_groupLassoEst (hX : Function.Injective X.mulVec)
    (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w) :
    let β₀ := groupLassoEst X y γ₀ w; let S := groupActiveSet β₀
    HasDerivAt (fun γ ↦ activeVec (groupLassoEst X y γ w) S)
      (-(groupPathRStar X γ₀ w β₀ S *ᵥ activeVec β₀ S)) γ₀ := by
  intro β₀ S; set b₀ := activeVec β₀ S
  have hb₀ : ∀ g : S, (fun k ↦ b₀ ⟨g, k⟩) ≠ 0 := fun g ↦ by
    have h_eq : (fun k ↦ b₀ ⟨g, k⟩) = groupSlice β₀ g.1 := by ext k; simp [b₀, groupSlice_apply]
    rw [h_eq]; exact mem_groupActiveSet_iff.mp g.2
  have hβ₀_ne : ∀ g ∈ S, groupSlice β₀ g ≠ 0 := fun g hg ↦ mem_groupActiveSet_iff.mp hg
  have hcdf := contDiffAt_groupActiveKKTMap X y w S γ₀ hb₀
  have hfderiv_eq := (hasFDerivAt_groupActiveKKTMap X y w γ₀ β₀).fderiv
  set M := gramMatrix (groupActiveDesign X S) + γ₀ • groupPiMatrix w β₀ S
  set R_S := groupPathResolvent X γ₀ w β₀ S; let f_M := (Matrix.toLin' M).toContinuousLinearMap
  let g_R := (Matrix.toLin' R_S).toContinuousLinearMap
  have hf_inr : fderiv ℝ (groupActiveKKTMap X y w S) (γ₀, b₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ActiveGroupIdx nGroup S → ℝ) = f_M := by
    rw [hfderiv_eq]; ext db idx; simp [f_M, M]
  have hf_inl : fderiv ℝ (groupActiveKKTMap X y w S) (γ₀, b₀) ∘L
      ContinuousLinearMap.inl ℝ ℝ (ActiveGroupIdx nGroup S → ℝ) =
      (ContinuousLinearMap.id ℝ ℝ).smulRight (groupPathWeightDiag w β₀ S *ᵥ b₀) := by
    rw [hfderiv_eq]; ext idx; simp [M, b₀]
  have hMR : f_M ∘L g_R = ContinuousLinearMap.id ℝ _ := by
    ext v idx; change (M *ᵥ (R_S *ᵥ v)) idx = v idx
    rw [Matrix.mulVec_mulVec, mul_groupPathResolvent hX hγ₀.le (fun g _ ↦ hw g) hβ₀_ne,
      Matrix.one_mulVec]
  have hRM : g_R ∘L f_M = ContinuousLinearMap.id ℝ _ := by
    ext v idx; change (R_S *ᵥ (M *ᵥ v)) idx = v idx
    rw [Matrix.mulVec_mulVec, groupPathResolvent_mul hX hγ₀.le (fun g _ ↦ hw g) hβ₀_ne,
      Matrix.one_mulVec]
  have hinv : (fderiv ℝ (groupActiveKKTMap X y w S) (γ₀, b₀) ∘L
      ContinuousLinearMap.inr ℝ ℝ (ActiveGroupIdx nGroup S → ℝ)).IsInvertible := by
    rw [hf_inr]; exact ContinuousLinearMap.IsInvertible.of_inverse hMR hRM
  have hψ_deriv : HasDerivAt (hcdf.implicitFunction one_ne_zero hinv)
      (-(groupPathRStar X γ₀ w β₀ S *ᵥ b₀)) γ₀ := by
    refine (hcdf.hasStrictFDerivAt_implicitFunction one_ne_zero
      hinv).hasFDerivAt.hasDerivAt.congr_deriv ?_
    have hinv_eq : (fderiv ℝ (groupActiveKKTMap X y w S) (γ₀, b₀) ∘L
        ContinuousLinearMap.inr ℝ ℝ (ActiveGroupIdx nGroup S → ℝ)).inverse = g_R := by
      rw [hf_inr]; exact ContinuousLinearMap.inverse_eq hMR hRM
    rw [neg_apply, ContinuousLinearMap.comp_apply, hinv_eq, hf_inl]; ext idx
    simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
      Pi.neg_apply, g_R, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply]
    rw [Matrix.mulVec_mulVec, groupPathRStar_def]
  obtain ⟨U, hU_open, hγ₀U, hU_pos, hU_spec⟩ := exists_open_nhds_groupActiveSet_eq hX hγ₀ hw hreg
  have hF_base : groupActiveKKTMap X y w S (γ₀, b₀) = 0 :=
    groupActiveKKTMap_eq_zero_of_activeSet_eq hX hγ₀.le hw rfl
  have hcont_pair : ContinuousAt (fun γ : ℝ ↦ (γ, activeVec (groupLassoEst X y γ w) S)) γ₀ :=
    continuousAt_id.prodMk (continuousAt_pi.mpr fun idx ↦
      (continuousAt_pi.mp (continuousAt_groupLassoEst_gamma y hX hγ₀ hw)) ⟨idx.1.1, idx.2⟩)
  refine hψ_deriv.congr_of_eventuallyEq (Filter.EventuallyEq.symm ?_)
  filter_upwards [hcont_pair.eventually
    (hcdf.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv),
    hU_open.mem_nhds hγ₀U] with γ hiff hγU
  exact hiff.mp ((groupActiveKKTMap_eq_zero_of_activeSet_eq hX (hU_pos hγU).le hw
    (hU_spec γ hγU).1).trans hF_base.symm)
/-- Per-group slice path derivative of `γ ↦ groupSlice (groupLassoEst X y γ w) g.1`. -/
theorem hasDerivAt_groupSlice_groupLassoEst (hX : Function.Injective X.mulVec)
    (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w)
    (g : groupActiveSet (groupLassoEst X y γ₀ w)) :
    let β₀ := groupLassoEst X y γ₀ w; let S := groupActiveSet β₀
    HasDerivAt (fun γ ↦ groupSlice (groupLassoEst X y γ w) g.1)
      (-(fun k ↦ (groupPathRStar X γ₀ w β₀ S *ᵥ activeVec β₀ S) ⟨g, k⟩)) γ₀ := by
  intro β₀ S; have hact : HasDerivAt _ _ _ := hasDerivAt_activeVec_groupLassoEst hX hγ₀ hw hreg
  rw [hasDerivAt_pi] at hact ⊢; intro k
  simpa only [groupSlice_apply, activeVec_apply, Pi.neg_apply] using hact ⟨g, k⟩
private lemma hasDerivAt_vecNorm_comp {κ : Type*} [Fintype κ] {φ : ℝ → κ → ℝ} {φ' : κ → ℝ} {γ₀ :
    ℝ} (hφ : HasDerivAt φ φ' γ₀) (hne : φ γ₀ ≠ 0) : HasDerivAt (fun γ ↦ vecNorm (φ γ)) ((φ γ₀ ⬝ᵥ
    φ') / vecNorm (φ γ₀)) γ₀ := by
  set r := vecNorm (φ γ₀); have hr_pos : 0 < r := vecNorm_pos_iff.mpr hne
  have hcoord := hasDerivAt_pi.mp hφ
  have hsum : HasDerivAt (fun γ ↦ ∑ k : κ, (φ γ k) ^ 2) (∑ k : κ, 2 * φ γ₀ k * φ' k) γ₀ := by
    have hs := HasDerivAt.sum (u := Finset.univ) fun k _ ↦
      show HasDerivAt (fun γ ↦ (φ γ k) ^ 2) (2 * φ γ₀ k * φ' k) γ₀ from
        ((hcoord k).pow 2).congr_deriv (by push_cast; ring)
    exact hs.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
  have hsq_eq : (∑ k : κ, (φ γ₀ k) ^ 2) = r ^ 2 := (vecNorm_sq (φ γ₀)).symm
  have hsqrt := (Real.hasDerivAt_sqrt (by rw [hsq_eq]; exact (sq_pos_of_pos hr_pos).ne')).comp
    γ₀ hsum
  refine (hsqrt.congr_of_eventuallyEq (Eventually.of_forall fun γ ↦ by
      simp only [Function.comp_apply, ← vecNorm_sq (φ γ), Real.sqrt_sq (vecNorm_nonneg _)])
    ).congr_deriv ?_
  rw [hsq_eq, Real.sqrt_sq hr_pos.le]
  have hdot : (∑ k : κ, 2 * φ γ₀ k * φ' k) = 2 * (φ γ₀ ⬝ᵥ φ') := by
    simp only [dotProduct, Finset.mul_sum, mul_assoc]
  rw [hdot]; field_simp [hr_pos.ne']
/-- Path derivative (`\label{eq:dr_gdgamma}`) of the active group $\ell_2$ norm. -/
theorem hasDerivAt_vecNorm_groupSlice_groupLassoEst (hX : Function.Injective X.mulVec)
    (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w)
    (g : groupActiveSet (groupLassoEst X y γ₀ w)) :
    let β₀ := groupLassoEst X y γ₀ w; let S := groupActiveSet β₀; let u_g := groupSlice β₀ g.1
    let v_g := fun k ↦ (groupPathRStar X γ₀ w β₀ S *ᵥ activeVec β₀ S) ⟨g, k⟩
    HasDerivAt (fun γ ↦ vecNorm (groupSlice (groupLassoEst X y γ w) g.1))
      (-(u_g ⬝ᵥ v_g) / vecNorm u_g) γ₀ := by
  intro β₀ S u_g v_g; simpa only [dotProduct_neg] using
    hasDerivAt_vecNorm_comp (hasDerivAt_groupSlice_groupLassoEst hX hγ₀ hw hreg g)
      (mem_groupActiveSet_iff.mp g.2)
/-- Path derivative of the total active coefficient $\ell_2$ norm when `S.Nonempty`. -/
theorem hasDerivAt_vecNorm_activeVec_groupLassoEst (hX : Function.Injective X.mulVec)
    (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w)
    (hS : (groupActiveSet (groupLassoEst X y γ₀ w)).Nonempty) :
    let β₀ := groupLassoEst X y γ₀ w; let S := groupActiveSet β₀; let b₀ := activeVec β₀ S
    HasDerivAt (fun γ ↦ vecNorm (activeVec (groupLassoEst X y γ w) S))
      (-(b₀ ⬝ᵥ (groupPathRStar X γ₀ w β₀ S *ᵥ b₀)) / vecNorm b₀) γ₀ := by
  intro β₀ S b₀; obtain ⟨g₀, hg₀⟩ := hS
  have hb₀_ne : b₀ ≠ 0 := fun h0 ↦ (mem_groupActiveSet_iff.mp hg₀) (by
    ext k; simpa [b₀, groupSlice_apply] using congrFun h0 ⟨⟨g₀, hg₀⟩, k⟩)
  simpa only [dotProduct_neg] using
    hasDerivAt_vecNorm_comp (hasDerivAt_activeVec_groupLassoEst hX hγ₀ hw hreg) hb₀_ne
private lemma hasDerivAt_matrix_iff {ι κ : Type*} {M : ℝ → Matrix ι κ ℝ} {M' : Matrix ι κ ℝ} {t₀
    : ℝ} : HasDerivAt M M' t₀ ↔ ∀ i j, HasDerivAt (fun t ↦ M t i j) (M' i j) t₀ := by
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS]
  let g : ℝ × ℝ → ι → κ → ℝ := fun p i j ↦ M p.1 i j - M p.2 i j - (p.1 - p.2) * M' i j
  change Asymptotics.IsLittleOTVS ℝ _ g (fun p : ℝ × ℝ ↦ p.1 - p.2) ↔ _
  rw [Asymptotics.isLittleOTVS_pi]
  exact forall_congr' fun i ↦ by rw [Asymptotics.isLittleOTVS_pi]; rfl
/-- Single-group curvature-block path derivative (`\label{eq:Pi_derivative_final}`). -/
theorem hasDerivAt_groupPiBlock_groupLassoEst (hX : Function.Injective X.mulVec)
    (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w)
    (g : groupActiveSet (groupLassoEst X y γ₀ w)) :
    let β₀ := groupLassoEst X y γ₀ w; let S := groupActiveSet β₀; let u_g := groupSlice β₀ g.1
    let v_g := fun k ↦ (groupPathRStar X γ₀ w β₀ S *ᵥ activeVec β₀ S) ⟨g, k⟩
    HasDerivAt (fun γ ↦ groupPiBlock (w g.1) (groupSlice (groupLassoEst X y γ w) g.1))
      (groupPiDerivBlock (w g.1) u_g v_g) γ₀ := by
  intro β₀ S u_g v_g; set r₀ := vecNorm u_g
  have hr₀_pos : 0 < r₀ := vecNorm_pos_iff.mpr (mem_groupActiveSet_iff.mp g.2)
  have hr_deriv : HasDerivAt (fun γ ↦ vecNorm (groupSlice (groupLassoEst X y γ w) g.1))
      (-(u_g ⬝ᵥ v_g) / r₀) γ₀ := hasDerivAt_vecNorm_groupSlice_groupLassoEst hX hγ₀ hw hreg g
  have hslice := hasDerivAt_pi.mp (hasDerivAt_groupSlice_groupLassoEst hX hγ₀ hw hreg g)
  rw [hasDerivAt_matrix_iff]; intro i j
  have hrinv : HasDerivAt (fun γ ↦ 1 / vecNorm (groupSlice (groupLassoEst X y γ w) g.1))
      ((u_g ⬝ᵥ v_g) / r₀ ^ 3) γ₀ :=
    ((hr_deriv.inv hr₀_pos.ne').congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ one_div _)).congr_deriv (by
      change -(-(u_g ⬝ᵥ v_g) / r₀) / r₀ ^ 2 = (u_g ⬝ᵥ v_g) / r₀ ^ 3; field_simp [hr₀_pos.ne'])
  have hr3inv : HasDerivAt (fun γ ↦ 1 / vecNorm (groupSlice (groupLassoEst X y γ w) g.1) ^ 3)
      (3 * (u_g ⬝ᵥ v_g) / r₀ ^ 5) γ₀ :=
    (((hr_deriv.pow 3).inv (pow_ne_zero 3 hr₀_pos.ne')).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ one_div _)).congr_deriv (by
      change -((3 : ℕ) * r₀ ^ (3 - 1) * (-(u_g ⬝ᵥ v_g) / r₀)) / (r₀ ^ 3) ^ 2 =
        3 * (u_g ⬝ᵥ v_g) / r₀ ^ 5; push_cast; field_simp [hr₀_pos.ne'])
  have hprod : HasDerivAt
      (fun γ ↦ groupSlice (groupLassoEst X y γ w) g.1 i *
        groupSlice (groupLassoEst X y γ w) g.1 j) ((-v_g i) * u_g j + u_g i * (-v_g j)) γ₀ :=
    ((hslice i).mul (hslice j)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hfull := ((hrinv.mul_const (if i = j then (1 : ℝ) else 0)).sub
    (hr3inv.mul hprod)).const_mul (w g.1)
  refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun γ ↦
      groupPiBlock_apply (w g.1) (groupSlice (groupLassoEst X y γ w) g.1) i j)).congr_deriv ?_
  have hr₀_eq : vecNorm u_g = r₀ := rfl
  rw [groupPiDerivBlock_def, rankTwoPerturbMatrix_apply, hr₀_eq]
  change w g.1 * (((u_g ⬝ᵥ v_g) / r₀ ^ 3) * (if i = j then 1 else 0) -
      ((3 * (u_g ⬝ᵥ v_g) / r₀ ^ 5) * (u_g i * u_g j) +
        (1 / r₀ ^ 3) * ((-v_g i) * u_g j + u_g i * (-v_g j)))) = _
  simp only [div_eq_mul_inv]; ring
/-- Block-diagonal path derivative of `γ ↦ groupPiMatrix w (groupLassoEst X y γ w) S` and
identity `Π_S + γ₀ • dΠ_S = groupPiPlusGammaDeriv X γ₀ w y`. -/
theorem hasDerivAt_groupPiMatrix_groupLassoEst (hX : Function.Injective X.mulVec)
    (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w) :
    let β₀ := groupLassoEst X y γ₀ w; let S := groupActiveSet β₀
    let rStarVec := groupPathRStar X γ₀ w β₀ S *ᵥ activeVec β₀ S
    let dPi := Matrix.blockDiagonal' fun g : S ↦
      groupPiDerivBlock (w g.1) (groupSlice β₀ g.1) (fun k ↦ rStarVec ⟨g, k⟩)
    HasDerivAt (fun γ ↦ groupPiMatrix w (groupLassoEst X y γ w) S) dPi γ₀ ∧
      groupPiMatrix w β₀ S + γ₀ • dPi = groupPiPlusGammaDeriv X γ₀ w y := by
  intro β₀ S rStarVec dPi; refine ⟨?_, ?_⟩
  · rw [hasDerivAt_matrix_iff]; rintro ⟨g₁, k₁⟩ ⟨g₂, k₂⟩; by_cases h : g₁ = g₂
    · subst h; simpa only [groupPiMatrix_apply_same, dPi, Matrix.blockDiagonal'_apply_eq] using
        hasDerivAt_matrix_iff.mp (hasDerivAt_groupPiBlock_groupLassoEst hX hγ₀ hw hreg g₁) k₁ k₂
    · have hzero : (fun γ ↦ groupPiMatrix w (groupLassoEst X y γ w) S ⟨g₁, k₁⟩ ⟨g₂, k₂⟩) =
          fun _ ↦ 0 := by ext γ; exact groupPiMatrix_apply_of_ne w _ S h k₁ k₂
      have hd0 : dPi ⟨g₁, k₁⟩ ⟨g₂, k₂⟩ = 0 := by simp [dPi, Matrix.blockDiagonal'_apply, h]
      rw [hzero, hd0]; exact hasDerivAt_const γ₀ 0
  · ext ⟨g₁, k₁⟩ ⟨g₂, k₂⟩; by_cases h : g₁ = g₂
    · subst h; have hblk := congrFun (congrFun (groupPiBlock_add_smul_derivBlock γ₀ (w g₁.1)
        (groupSlice β₀ g₁.1) (fun k ↦ rStarVec ⟨g₁, k⟩)) k₁) k₂
      simp only [Matrix.add_apply, Matrix.smul_apply] at hblk ⊢
      rw [groupPiMatrix_apply_same, groupPiPlusGammaDeriv_apply_same]
      simpa only [dPi, Matrix.blockDiagonal'_apply_eq] using hblk
    · simp [groupPiMatrix_apply_of_ne w β₀ S h, dPi, Matrix.blockDiagonal'_apply, h,
        groupPiPlusGammaDeriv_apply_of_ne X γ₀ w y h]
private lemma hasDerivAt_matrix_nonsing_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ℝ →
    Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t₀ : ℝ} (hA : HasDerivAt A A' t₀) (hunit : IsUnit (A t₀))
    : HasDerivAt (fun t ↦ (A t)⁻¹) (-(A t₀)⁻¹ * A' * (A t₀)⁻¹) t₀ := by
  let Eij (i j : ι) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) j).smulRight (Pi.single i (1 : ℝ))
  let Φ (M : Matrix ι ι ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) := ∑ i : ι, ∑ j : ι, M i j • Eij i j
  have hΦ_apply : ∀ (M : Matrix ι ι ℝ) (v : ι → ℝ), Φ M v = M *ᵥ v := fun M v ↦ by
    ext k; simp only [Φ, sum_apply, smul_apply, Eij, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k]; · simp
    · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hA_ij := hasDerivAt_matrix_iff.mp hA
  have hL : HasDerivAt (fun t ↦ Φ (A t)) (Φ A') t₀ := by
    have hinner : ∀ i : ι, HasDerivAt (fun t ↦ ∑ j : ι, A t i j • Eij i j)
        (∑ j : ι, A' i j • Eij i j) t₀ := fun i ↦
      (HasDerivAt.sum (u := Finset.univ) fun j _ ↦ (hA_ij i j).smul_const
        (Eij i j)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
    exact (HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hinner i).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [Φ])
  have hinv_eq_of_unit : ∀ M : Matrix ι ι ℝ, IsUnit M →
      (Φ M).IsInvertible ∧ (Φ M).inverse = Φ M⁻¹ := fun M hM ↦ by
    have hdet : IsUnit M.det := isUnit_iff_isUnit_det _ |>.mp hM
    have h1 : Φ M ∘L Φ M⁻¹ = ContinuousLinearMap.id ℝ _ := by
      ext v i; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hΦ_apply]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
    have h2 : Φ M⁻¹ ∘L Φ M = ContinuousLinearMap.id ℝ _ := by
      ext v i; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hΦ_apply]
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    exact ⟨ContinuousLinearMap.IsInvertible.of_inverse h1 h2,
      ContinuousLinearMap.inverse_eq h1 h2⟩
  obtain ⟨hInv0, hInv0_eq⟩ := hinv_eq_of_unit (A t₀) hunit
  have hdet0 : (A t₀).det ≠ 0 := (isUnit_iff_isUnit_det _ |>.mp hunit).ne_zero
  have hA_cont : ContinuousAt A t₀ :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦ (hA_ij i j).continuousAt
  have hev_inv : (fun t ↦ (Φ (A t)).inverse) =ᶠ[𝓝 t₀] fun t ↦ Φ (A t)⁻¹ := by
    filter_upwards [((Continuous.matrix_det continuous_id).continuousAt.comp
      hA_cont).eventually_ne hdet0] with t ht
    exact (hinv_eq_of_unit (A t) ((isUnit_iff_isUnit_det _).mpr ht.isUnit)).2
  have hΦ_inv := (hL.clm_inverse_of_completeSpace hInv0).congr_of_eventuallyEq hev_inv.symm
  rw [hasDerivAt_matrix_iff]; intro i j
  let evalIJ : ((ι → ℝ) →L[ℝ] (ι → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) i).comp
      (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1))
  refine ((evalIJ.hasFDerivAt.comp_hasDerivAt t₀ hΦ_inv).congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ by simp [evalIJ, hΦ_apply])).congr_deriv ?_
  rw [hInv0_eq]; simp only [evalIJ, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.apply_apply, neg_apply, hΦ_apply]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; simp [Matrix.mul_assoc]
private lemma hasDerivAt_matrix_mul_const {ι κ μ : Type*} [Fintype κ] {A : ℝ → Matrix ι κ ℝ} {A'
    : Matrix ι κ ℝ} (C : Matrix κ μ ℝ) {t₀ : ℝ} (hA : HasDerivAt A A' t₀) : HasDerivAt (fun t ↦
    A t * C) (A' * C) t₀ := by
  rw [hasDerivAt_matrix_iff] at hA ⊢; intro i k; simp only [Matrix.mul_apply]
  exact (HasDerivAt.sum (u := Finset.univ) fun j _ ↦
    (hA i j).mul_const (C j k)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
private lemma hasDerivAt_const_mul_matrix {ι κ μ : Type*} [Fintype κ] (C : Matrix ι κ ℝ) {A : ℝ
    → Matrix κ μ ℝ} {A' : Matrix κ μ ℝ} {t₀ : ℝ} (hA : HasDerivAt A A' t₀) : HasDerivAt (fun t ↦
    C * A t) (C * A') t₀ := by
  rw [hasDerivAt_matrix_iff] at hA ⊢; intro i k; simp only [Matrix.mul_apply]
  exact (HasDerivAt.sum (u := Finset.univ) fun j _ ↦
    (hA j k).const_mul (C i j)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
private lemma hasDerivAt_matrix_trace {ι : Type*} [Fintype ι] {A : ℝ → Matrix ι ι ℝ} {A' :
    Matrix ι ι ℝ} {t₀ : ℝ} (hA : HasDerivAt A A' t₀) : HasDerivAt (fun t ↦ (A t).trace) A'.trace
    t₀ :=
  (HasDerivAt.sum (u := Finset.univ) fun i _ ↦ hasDerivAt_matrix_iff.mp hA i i
    ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [Matrix.trace])
/-- Push-through reduction of `coro5MatrixB` to `R_S * G_S * R_S`. -/
theorem coro5MatrixB_eq_resolvent_gram (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) :
    let β := groupLassoEst X y γ w; let S := groupActiveSet β
    let G_S := gramMatrix (groupActiveDesign X S); let R_S := groupPathResolvent X γ w β S
    coro5MatrixB X γ w y = R_S * G_S * R_S := by
  intro β S G_S R_S; let X_S := groupActiveDesign X S; let M_S := X_S * G_S⁻¹
  let Pi_S := groupPiMatrix w β S; let B₀ := M_S * Pi_S * M_Sᵀ
  have hβ_ne : ∀ g ∈ S, groupSlice β g ≠ 0 := fun g hg ↦ mem_groupActiveSet_iff.mp hg
  have hPi_psd : Pi_S.PosSemidef := posSemidef_groupPiMatrix (fun g _ ↦ hw g) hβ_ne
  have hpush : ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B₀)⁻¹ * M_S = X_S * R_S :=
    one_add_smul_inv_mul_eq (injective_groupActiveDesign hX S) hPi_psd hγ
  have hRn_symm : (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B₀)⁻¹)ᵀ = (1 + γ • B₀)⁻¹ := by
    simpa [B₀, M_S, G_S, X_S, Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      using (posDef_one_add_smul_proj_perturbation X_S hPi_psd hγ).inv.isHermitian
  have hRS_symm : R_Sᵀ = R_S := isSymm_groupPathResolvent hX hγ (fun g _ ↦ hw g) hβ_ne
  have hpush_t : M_Sᵀ * ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B₀)⁻¹ = R_S * X_Sᵀ := by
    have ht := congrArg Matrix.transpose hpush
    rwa [Matrix.transpose_mul ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B₀)⁻¹ M_S,
      Matrix.transpose_mul X_S R_S, hRn_symm, hRS_symm] at ht
  have hcoro : coro5MatrixB X γ w y =
      (M_Sᵀ * (1 + γ • B₀)⁻¹) * (X_S * G_S⁻¹ * X_Sᵀ) * ((1 + γ • B₀)⁻¹ * M_S) := by
    rw [coro5MatrixB_def]; dsimp only; rw [groupShrinkMatrix_def, groupHatMatrix_def]
    simp only [B₀, Pi_S, M_S, G_S, X_S, β, S, Matrix.mul_assoc]
  rw [hcoro, hpush_t, hpush]
  calc (R_S * X_Sᵀ) * (X_S * G_S⁻¹ * X_Sᵀ) * (X_S * R_S)
      = R_S * ((X_Sᵀ * X_S) * G_S⁻¹) * (X_Sᵀ * X_S) * R_S := by simp only [Matrix.mul_assoc]
    _ = R_S * (G_S * G_S⁻¹) * G_S * R_S := by
          have hgram : X_Sᵀ * X_S = G_S := (gramMatrix_def X_S).symm; rw [hgram]
    _ = R_S * G_S * R_S := by
          rw [Matrix.mul_nonsing_inv G_S (isUnit_det_gramMatrix_groupActiveDesign hX S),
            Matrix.mul_one]
/-- Identification of `coro5MatrixB` as `gramMatrix (X_S * R_S)`. -/
theorem coro5MatrixB_eq_gramMatrix (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) :
    let β := groupLassoEst X y γ w; let S := groupActiveSet β
    coro5MatrixB X γ w y = gramMatrix (groupActiveDesign X S * groupPathResolvent X γ w β S) := by
  intro β S
  have hRS_symm : (groupPathResolvent X γ w β S)ᵀ = groupPathResolvent X γ w β S :=
    isSymm_groupPathResolvent hX hγ (fun g _ ↦ hw g) fun g hg ↦ mem_groupActiveSet_iff.mp hg
  rw [coro5MatrixB_eq_resolvent_gram hX hγ hw, gramMatrix_def, gramMatrix_def,
    Matrix.transpose_mul, hRS_symm]; simp only [β, S, Matrix.mul_assoc]
/-- Positive definiteness of `coro5MatrixB X γ w y`. -/
theorem posDef_coro5MatrixB (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g)
    : (coro5MatrixB X γ w y).PosDef := by
  set β := groupLassoEst X y γ w; set S := groupActiveSet β
  rw [coro5MatrixB_eq_gramMatrix hX hγ hw]
  refine (posDef_gramMatrix_iff_injective _).mpr fun u v huv ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at huv
  have hRu := injective_groupActiveDesign hX S huv
  have hmul := mul_groupPathResolvent (β := β) (S := S) hX hγ (fun g _ ↦ hw g)
    fun g hg ↦ mem_groupActiveSet_iff.mp hg
  calc u = ((gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix w β S) *
          groupPathResolvent X γ w β S) *ᵥ u := by rw [hmul, Matrix.one_mulVec]
    _ = (gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix w β S) *ᵥ
          (groupPathResolvent X γ w β S *ᵥ v) := by rw [← Matrix.mulVec_mulVec, hRu]
    _ = v := by rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
/-- Positive semidefiniteness of `coro5MatrixB X γ w y`. -/
theorem posSemidef_coro5MatrixB (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w
    g) : (coro5MatrixB X γ w y).PosSemidef :=
  (posDef_coro5MatrixB hX hγ hw).posSemidef
/-- Exact path derivative of `γ ↦ groupLassoDofEst X γ w y` at regular `γ₀ > 0`
(`secs/5_appendix_A.tex:314` and Corollary 5). -/
theorem hasDerivAt_groupLassoDofEst (hX : Function.Injective X.mulVec) (hγ₀ : 0 < γ₀) (hw : ∀ g,
    0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w) : HasDerivAt (fun γ ↦ groupLassoDofEst X γ w
    y) (-(groupPiPlusGammaDeriv X γ₀ w y * coro5MatrixB X γ₀ w y).trace) γ₀ := by
  let β₀ := groupLassoEst X y γ₀ w; let S := groupActiveSet β₀
  let X_S := groupActiveDesign X S; let M_S := X_S * (gramMatrix X_S)⁻¹
  let A₀ := groupHatMatrix X S
  let dPi := Matrix.blockDiagonal' fun g : S ↦ groupPiDerivBlock (w g.1) (groupSlice β₀ g.1)
    (fun k ↦ (groupPathRStar X γ₀ w β₀ S *ᵥ activeVec β₀ S) ⟨g, k⟩)
  obtain ⟨hPi_deriv, hPi_sum⟩ :
      HasDerivAt (fun γ ↦ groupPiMatrix w (groupLassoEst X y γ w) S) dPi γ₀ ∧
        groupPiMatrix w β₀ S + γ₀ • dPi = groupPiPlusGammaDeriv X γ₀ w y :=
    hasDerivAt_groupPiMatrix_groupLassoEst hX hγ₀ hw hreg
  let B_fun : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun γ ↦ M_S * groupPiMatrix w (groupLassoEst X y γ w) S * M_Sᵀ
  have hB_deriv : HasDerivAt B_fun (M_S * dPi * M_Sᵀ) γ₀ :=
    hasDerivAt_matrix_mul_const M_Sᵀ (hasDerivAt_const_mul_matrix M_S hPi_deriv)
  have h1B : HasDerivAt (fun γ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + γ • B_fun γ)
      (M_S * groupPiPlusGammaDeriv X γ₀ w y * M_Sᵀ) γ₀ := by
    rw [hasDerivAt_matrix_iff]; intro i j
    have hs := ((hasDerivAt_id γ₀).mul (hasDerivAt_matrix_iff.mp hB_deriv i j)).const_add
      ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
    refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    have hsum_ij := congrFun (congrFun (show M_S * (groupPiMatrix w β₀ S + γ₀ • dPi) * M_Sᵀ =
        M_S * groupPiPlusGammaDeriv X γ₀ w y * M_Sᵀ by rw [hPi_sum]) i) j
    rw [← hsum_ij]; simp only [B_fun, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, id_eq, one_mul, smul_eq_mul]; ring
  have hunit0 : IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) + γ₀ • B_fun γ₀) :=
    (posDef_one_add_smul_proj_perturbation X_S
      (posSemidef_groupPiMatrix (fun g _ ↦ hw g) fun g hg ↦ mem_groupActiveSet_iff.mp hg)
      hγ₀.le).isUnit
  have htrace := hasDerivAt_matrix_trace
    (hasDerivAt_matrix_mul_const A₀ (hasDerivAt_matrix_nonsing_inv h1B hunit0))
  obtain ⟨U, hU_open, hγ₀U, _, hU_spec⟩ := exists_open_nhds_groupActiveSet_eq hX hγ₀ hw hreg
  have hev : (fun γ ↦ groupLassoDofEst X γ w y) =ᶠ[𝓝 γ₀]
      fun γ ↦ (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B_fun γ)⁻¹ * A₀).trace := by
    filter_upwards [hU_open.mem_nhds hγ₀U] with γ hγU
    rw [groupLassoDofEst_apply, (hU_spec γ hγU).1, groupShrinkMatrix_def]
  refine (htrace.congr_of_eventuallyEq hev).congr_deriv ?_
  let R_n := ((1 : Matrix (Fin n) (Fin n) ℝ) + γ₀ • B_fun γ₀)⁻¹
  let P₀ := groupPiPlusGammaDeriv X γ₀ w y
  have hB0 : R_n = ((1 : Matrix (Fin n) (Fin n) ℝ) + γ₀ • groupShrinkMatrix X w β₀ S)⁻¹ :=
    congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ ((1 : Matrix (Fin n) (Fin n) ℝ) + γ₀ • M)⁻¹)
      (groupShrinkMatrix_def X w β₀ S).symm
  have hneg : (-R_n * (M_S * P₀ * M_Sᵀ) * R_n * A₀).trace =
      -((R_n * M_S * P₀) * (M_Sᵀ * R_n * A₀)).trace := by
    simp only [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
  rw [hneg, neg_inj, Matrix.trace_mul_comm (R_n * M_S * P₀) (M_Sᵀ * R_n * A₀)]
  have hassoc : (M_Sᵀ * R_n * A₀) * (R_n * M_S * P₀) =
      (M_Sᵀ * R_n * A₀ * R_n * M_S) * P₀ := by simp only [Matrix.mul_assoc]
  rw [hassoc, Matrix.trace_mul_comm _ P₀, coro5MatrixB_def]; dsimp only; rw [← hB0]
/-- Equivalent resolvent-Gram form of the path derivative of `groupLassoDofEst`. -/
theorem hasDerivAt_groupLassoDofEst_resolvent (hX : Function.Injective X.mulVec)
    (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w) :
    let β₀ := groupLassoEst X y γ₀ w; let S := groupActiveSet β₀
    let G_S := gramMatrix (groupActiveDesign X S); let R_S := groupPathResolvent X γ₀ w β₀ S
    HasDerivAt (fun γ ↦ groupLassoDofEst X γ w y)
      (-(groupPiPlusGammaDeriv X γ₀ w y * (R_S * G_S * R_S)).trace) γ₀ := by
  intro β₀ S G_S R_S; rw [← coro5MatrixB_eq_resolvent_gram hX hγ₀.le hw]
  exact hasDerivAt_groupLassoDofEst hX hγ₀ hw hreg

end PathDifferentiability

section MonotonicityAndCoro5

variable {n G : ℕ} {nGroup : Fin G → ℕ}
  {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ} {γ γ₁ γ₂ : ℝ} {w : Fin G → ℝ}
private lemma trace_mul_gramMatrix_eq_sum_quadForm {ι κ : Type*} [Fintype ι] [Fintype κ] (P :
    Matrix κ κ ℝ) (N : Matrix ι κ ℝ) : (P * gramMatrix N).trace = ∑ i : ι, (N i) ⬝ᵥ (P *ᵥ (N i))
    := by
  simp only [Matrix.trace, Matrix.diag_apply, gramMatrix_apply, Matrix.mul_apply,
    Matrix.mulVec, dotProduct]
  calc (∑ a : κ, ∑ b : κ, P a b * ∑ i : ι, N i b * N i a)
      = ∑ a : κ, ∑ i : ι, ∑ b : κ, N i a * (P a b * N i b) :=
        Finset.sum_congr rfl fun a _ ↦ by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    _ = ∑ i : ι, ∑ a : κ, N i a * ∑ b : κ, P a b * N i b := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦
          (Finset.mul_sum _ _ _).symm
private lemma trace_mul_coro5MatrixB_nonneg (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw
    : ∀ g, 0 ≤ w g) (hpsd : (groupPiPlusGammaDeriv X γ w y).PosSemidef) : 0 ≤
    (groupPiPlusGammaDeriv X γ w y * coro5MatrixB X γ w y).trace := by
  rw [coro5MatrixB_eq_gramMatrix hX hγ hw, trace_mul_gramMatrix_eq_sum_quadForm]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg _
/-- For every `u v : Fin m → ℝ`, `u ⬝ᵥ (groupPiPlusGammaDerivBlock γ w u v *ᵥ u) = 0`. -/
theorem quadForm_groupPiPlusGammaDerivBlock_self_eq_zero {m : ℕ} (γ w : ℝ) (u v : Fin m → ℝ) :
    u ⬝ᵥ (groupPiPlusGammaDerivBlock γ w u v *ᵥ u) = 0 := by
  by_cases hu : u = 0
  · subst hu; rw [zero_dotProduct]
  · set r := vecNorm u; have hr : r ≠ 0 := (vecNorm_pos_iff.mpr hu).ne'
    have hsq : u ⬝ᵥ u = r ^ 2 := dotProduct_self_eq_vecNorm_sq u
    have hdot_eq : u ⬝ᵥ (groupPiPlusGammaDerivBlock γ w u v *ᵥ u) =
        ∑ i : Fin m, u i * ∑ j : Fin m,
          ((γ * (w / r ^ 3) * (u ⬝ᵥ v) + w / r) * (if i = j then (1 : ℝ) else 0) +
            (-(γ * (3 * w / r ^ 5) * (u ⬝ᵥ v) + w / r ^ 3)) * (u i * u j) +
            (γ * (w / r ^ 3)) * (u i * v j + v i * u j)) * u j := by
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (u i * ·) ?_
      change (∑ j : Fin m, groupPiPlusGammaDerivBlock γ w u v i j * u j) = _
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· * u j) ?_
      rw [groupPiPlusGammaDerivBlock_def, rankTwoPerturbMatrix_apply]
    rw [hdot_eq]
    have hexp : ∀ i : Fin m, u i * ∑ j : Fin m,
        ((γ * (w / r ^ 3) * (u ⬝ᵥ v) + w / r) * (if i = j then (1 : ℝ) else 0) +
          (-(γ * (3 * w / r ^ 5) * (u ⬝ᵥ v) + w / r ^ 3)) * (u i * u j) +
          (γ * (w / r ^ 3)) * (u i * v j + v i * u j)) * u j =
        (γ * (w / r ^ 3) * (u ⬝ᵥ v) + w / r) * u i ^ 2 +
          (-(γ * (3 * w / r ^ 5) * (u ⬝ᵥ v) + w / r ^ 3)) * (r ^ 2 * u i ^ 2) +
          (γ * (w / r ^ 3)) * ((u ⬝ᵥ v) * u i ^ 2 + r ^ 2 * (u i * v i)) := fun i ↦ by
      have hid : (∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * u j) = u i := by
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have h1 : (∑ j : Fin m, (u i * u j) * u j) = r ^ 2 * u i := by
        calc (∑ j : Fin m, (u i * u j) * u j)
            = u i * (u ⬝ᵥ u) := by simp only [dotProduct, Finset.mul_sum, mul_assoc]
          _ = r ^ 2 * u i := by rw [hsq]; ring
      have h2 : (∑ j : Fin m, (u i * v j + v i * u j) * u j) =
          (u ⬝ᵥ v) * u i + r ^ 2 * v i := by
        have hs : (∑ j : Fin m, (u i * v j + v i * u j) * u j) =
            u i * (u ⬝ᵥ v) + v i * (u ⬝ᵥ u) := by
          simp only [add_mul, Finset.sum_add_distrib, dotProduct, Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hs, hsq]; ring
      have hstep : (∑ j : Fin m,
          ((γ * (w / r ^ 3) * (u ⬝ᵥ v) + w / r) * (if i = j then (1 : ℝ) else 0) +
            (-(γ * (3 * w / r ^ 5) * (u ⬝ᵥ v) + w / r ^ 3)) * (u i * u j) +
            (γ * (w / r ^ 3)) * (u i * v j + v i * u j)) * u j) =
          (γ * (w / r ^ 3) * (u ⬝ᵥ v) + w / r) *
              (∑ j : Fin m, (if i = j then (1 : ℝ) else 0) * u j) +
            (-(γ * (3 * w / r ^ 5) * (u ⬝ᵥ v) + w / r ^ 3)) *
              (∑ j : Fin m, (u i * u j) * u j) +
            (γ * (w / r ^ 3)) * (∑ j : Fin m, (u i * v j + v i * u j) * u j) := by
        simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hstep, hid, h1, h2]; ring
    simp_rw [hexp, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsum_sq : (∑ i : Fin m, u i ^ 2) = r ^ 2 := (vecNorm_sq u).symm
    have hsum_uv : (∑ i : Fin m, u i * v i) = u ⬝ᵥ v := rfl
    rw [hsum_sq, hsum_uv]; field_simp [hr]; ring
/-- Whenever the active group set is nonempty, `groupPiPlusGammaDeriv X γ w y` is degenerate on
each active block vector `u_g ≠ 0` and therefore never positive definite. -/
theorem not_posDef_groupPiPlusGammaDeriv_of_nonempty
    (hS : (groupActiveSet (groupLassoEst X y γ w)).Nonempty) :
    ¬ (groupPiPlusGammaDeriv X γ w y).PosDef := by
  intro hpd; obtain ⟨g, hg⟩ := hS
  set β := groupLassoEst X y γ w; set S := groupActiveSet β
  set u := groupSlice β g
  have hu : u ≠ 0 := mem_groupActiveSet_iff.mp hg
  set z : ActiveGroupIdx nGroup S → ℝ := embedActive ⟨g, hg⟩ u
  have hz_ne : z ≠ 0 := fun h0 ↦ hu (funext fun k ↦ by
    have hk := congrFun h0 ⟨⟨g, hg⟩, k⟩
    simpa [z, embedActive] using hk)
  have hpos : 0 < z ⬝ᵥ (groupPiPlusGammaDeriv X γ w y *ᵥ z) := by
    simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hz_ne
  have hzero : z ⬝ᵥ (groupPiPlusGammaDeriv X γ w y *ᵥ z) = 0 := by
    rw [groupPiPlusGammaDeriv_def]; dsimp only
    rw [embedActive_quadForm_blockDiagonal']
    exact quadForm_groupPiPlusGammaDerivBlock_self_eq_zero γ (w g) u _
  linarith
/-- Positive definiteness of `groupPiPlusGammaDeriv X γ w y` forces `groupActiveSet = ∅`. -/
theorem eq_empty_of_posDef_groupPiPlusGammaDeriv (hpd : (groupPiPlusGammaDeriv X γ w y).PosDef) :
    groupActiveSet (groupLassoEst X y γ w) = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun g hg ↦
    not_posDef_groupPiPlusGammaDeriv_of_nonempty ⟨g, hg⟩ hpd
/-- **Theorem 4 (`\label{th:monotonicity_df_glasso}`, `secs/2_theory.tex:144-147`,
`secs/5_appendix_A.tex:325`)**: whenever `groupPiPlusGammaDeriv X γ w y` is positive semidefinite
along a regular open interval `(γ₁, γ₂)`, `γ ↦ groupLassoDofEst X γ w y` is antitone on
`(γ₁, γ₂)` (see `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`) for why `PosDef`
in `secs/2_theory.tex:146` fails whenever `S` is nonempty). -/
theorem thm_monotonicity_df_glasso_of_posSemidef (hX : Function.Injective X.mulVec) (hw : ∀ g, 0
    ≤ w g) (hγ₁ : 0 ≤ γ₁) (hreg : ∀ γ ∈ Set.Ioo γ₁ γ₂, IsRegularGroupLasso X y γ w) (hpsd : ∀ γ
    ∈ Set.Ioo γ₁ γ₂, (groupPiPlusGammaDeriv X γ w y).PosSemidef) : AntitoneOn (fun γ ↦
    groupLassoDofEst X γ w y) (Set.Ioo γ₁ γ₂) := by
  have hd := fun γ (hγ : γ ∈ Set.Ioo γ₁ γ₂) ↦
    hasDerivAt_groupLassoDofEst hX (lt_of_le_of_lt hγ₁ hγ.1) hw (hreg γ hγ)
  refine antitoneOn_of_deriv_nonpos (convex_Ioo γ₁ γ₂)
    (fun γ hγ ↦ (hd γ hγ).continuousAt.continuousWithinAt) ?_ ?_
  · rw [isOpen_Ioo.interior_eq]
    exact fun γ hγ ↦ (hd γ hγ).differentiableAt.differentiableWithinAt
  · rw [isOpen_Ioo.interior_eq]; intro γ hγ; rw [(hd γ hγ).deriv]
    exact neg_nonpos.mpr
      (trace_mul_coro5MatrixB_nonneg hX (lt_of_le_of_lt hγ₁ hγ.1).le hw (hpsd γ hγ))
private lemma trace_mul_pos_of_posSemidef_of_ne_zero_of_posDef {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℝ} (hA_psd : A.PosSemidef) (hA_ne : A ≠ 0)
    (hB_pd : B.PosDef) : 0 < (A * B).trace := by
  classical
  let e := Fintype.equivFin ι
  let m := Fintype.card ι
  let A' := A.reindex e e
  let B' := B.reindex e e
  have hA'_herm : A'.IsHermitian := by
    dsimp only [A']
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.reindex_apply,
      Matrix.transpose_submatrix]
    congr 1
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA_psd.isHermitian
  have hA'_psd : A'.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg hA'_herm fun x ↦ by
    have hq : star x ⬝ᵥ (A' *ᵥ x) = star (x ∘ e) ⬝ᵥ (A *ᵥ (x ∘ e)) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, A', Matrix.reindex_apply,
        Matrix.submatrix_apply, Function.comp_apply]
      rw [← e.sum_comp fun k ↦ x k * ∑ l : Fin (Fintype.card ι), A (e.symm k) (e.symm l) * x l]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Equiv.symm_apply_apply]; congr 1
      rw [← e.sum_comp fun l ↦ A i (e.symm l) * x l]
      simp only [Equiv.symm_apply_apply]
    rw [hq]; exact hA_psd.dotProduct_mulVec_nonneg (x ∘ e)
  have hA_herm := hA'_psd.isHermitian
  have hB'_pd : B'.PosDef := hB_pd.submatrix e.symm.injective
  have htr : (A * B).trace = (A' * B').trace := by
    simp only [A', B', Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.trace,
      Matrix.diag_apply, Matrix.submatrix_apply]
    exact (e.symm.sum_comp fun i ↦ (A * B) i i).symm
  rw [htr, trace_mul_eq_sum_eigenvalues_quadForm hA_herm B']
  have hex : ∃ i₀ : Fin m, 0 < hA_herm.eigenvalues i₀ := by
    by_contra hall; push Not at hall
    have hzero : ∀ i : Fin m, hA_herm.eigenvalues i = 0 := fun i ↦
      le_antisymm (hall i) (hA'_psd.eigenvalues_nonneg i)
    have hmul0 : ∀ j : Fin m, A' *ᵥ Pi.single j (1 : ℝ) = 0 := fun j ↦ by
      let b := hA_herm.eigenvectorBasis
      let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (Pi.single j 1)
      have hx : (∑ i : Fin m, (inner ℝ (b i) x) • b i) = x := b.sum_repr' x
      have hx' : (∑ i : Fin m, (inner ℝ (b i) x) • (b i).ofLp) = Pi.single j 1 := by
        simpa [x] using congrArg WithLp.ofLp hx
      rw [← hx', Matrix.mulVec_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Matrix.mulVec_smul, hA_herm.mulVec_eigenvectorBasis i, hzero i, zero_smul, smul_zero]
    apply hA_ne; ext p q
    have hcol := congrFun (hmul0 (e q)) (e p)
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply, A', Matrix.reindex_apply,
      Matrix.submatrix_apply, Equiv.symm_apply_apply] at hcol
    exact hcol
  obtain ⟨i₀, hi₀⟩ := hex
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hnn := hA'_psd.eigenvalues_nonneg i
    have hb_nn : 0 ≤ (hA_herm.eigenvectorBasis i).ofLp ⬝ᵥ
        (B' *ᵥ (hA_herm.eigenvectorBasis i).ofLp) := by
      simpa only [star_trivial] using
        hB'_pd.posSemidef.dotProduct_mulVec_nonneg (hA_herm.eigenvectorBasis i).ofLp
    exact mul_nonneg hnn hb_nn
  · have hne0 : (hA_herm.eigenvectorBasis i₀).ofLp ≠ 0 := fun h0 ↦ by
      have hn : ‖hA_herm.eigenvectorBasis i₀‖ = 1 :=
        hA_herm.eigenvectorBasis.orthonormal.norm_eq_one i₀
      have hn0 : ‖hA_herm.eigenvectorBasis i₀‖ = 0 := by
        rw [norm_eq_zero]; ext k; exact congrFun h0 k
      linarith
    have hb_pos : 0 < (hA_herm.eigenvectorBasis i₀).ofLp ⬝ᵥ
        (B' *ᵥ (hA_herm.eigenvectorBasis i₀).ofLp) := by
      simpa only [star_trivial] using hB'_pd.dotProduct_mulVec_pos hne0
    exact mul_pos hi₀ hb_pos
/-- Strict monotonicity refinement of Theorem 4 under positive semidefiniteness and nonvanishing
`groupPiPlusGammaDeriv` along `(γ₁, γ₂)`. -/
theorem thm_strictAntiOn_df_glasso_of_posSemidef (hX : Function.Injective X.mulVec) (hw : ∀ g,
    0 ≤ w g) (hγ₁ : 0 ≤ γ₁) (hreg : ∀ γ ∈ Set.Ioo γ₁ γ₂, IsRegularGroupLasso X y γ w)
    (hpsd : ∀ γ ∈ Set.Ioo γ₁ γ₂, (groupPiPlusGammaDeriv X γ w y).PosSemidef)
    (hne : ∀ γ ∈ Set.Ioo γ₁ γ₂, groupPiPlusGammaDeriv X γ w y ≠ 0) :
    StrictAntiOn (fun γ ↦ groupLassoDofEst X γ w y) (Set.Ioo γ₁ γ₂) := by
  have hd := fun γ (hγ : γ ∈ Set.Ioo γ₁ γ₂) ↦
    hasDerivAt_groupLassoDofEst hX (lt_of_le_of_lt hγ₁ hγ.1) hw (hreg γ hγ)
  refine strictAntiOn_of_deriv_neg (convex_Ioo γ₁ γ₂)
    (fun γ hγ ↦ (hd γ hγ).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioo.interior_eq]; intro γ hγ; rw [(hd γ hγ).deriv]
  exact neg_neg_of_pos (trace_mul_pos_of_posSemidef_of_ne_zero_of_posDef (hpsd γ hγ) (hne γ hγ)
    (posDef_coro5MatrixB hX (lt_of_le_of_lt hγ₁ hγ.1).le hw))
/-- Spectral sign-split equivalence connecting Corollary 5's trace condition to Lemma 5. -/
theorem coro5_trace_pos_iff_eigenvalues {m : ℕ}
    (e : ActiveGroupIdx nGroup (groupActiveSet (groupLassoEst X y γ w)) ≃ Fin m) :
    let A_mat := (groupPiPlusGammaDeriv X γ w y).reindex e e
    let B_mat := (coro5MatrixB X γ w y).reindex e e
    let hA : A_mat.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (isSymm_groupPiPlusGammaDeriv X γ w y).submatrix e.symm
    0 < (groupPiPlusGammaDeriv X γ w y * coro5MatrixB X γ w y).trace ↔
      (∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i < 0),
          |hA.eigenvalues i| *
            ((hA.eigenvectorBasis i).ofLp ⬝ᵥ (B_mat *ᵥ (hA.eigenvectorBasis i).ofLp))) <
        ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < hA.eigenvalues i),
          hA.eigenvalues i *
            ((hA.eigenvectorBasis i).ofLp ⬝ᵥ (B_mat *ᵥ (hA.eigenvectorBasis i).ofLp)) := by
  intro A_mat B_mat hA
  have htr : (groupPiPlusGammaDeriv X γ w y * coro5MatrixB X γ w y).trace =
      (A_mat * B_mat).trace := by
    simp only [A_mat, B_mat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, Matrix.trace,
      Matrix.diag_apply, Matrix.submatrix_apply]
    exact (e.symm.sum_comp
      (fun i ↦ (groupPiPlusGammaDeriv X γ w y * coro5MatrixB X γ w y) i i)).symm
  rw [htr]; exact trace_mul_pos_iff_eigenvalues hA B_mat
/-- Corollary 5 (`\label{coro:sufficient_nonortho}`, `secs/2_theory.tex:154-158`), strict form. -/
theorem coro_sufficient_nonortho_strictAntiOn (hX : Function.Injective X.mulVec) (hw : ∀ g, 0 ≤
    w g) (hγ₁ : 0 ≤ γ₁) (hreg : ∀ γ ∈ Set.Ioo γ₁ γ₂, IsRegularGroupLasso X y γ w) (htrace : ∀ γ
    ∈ Set.Ioo γ₁ γ₂, 0 < (groupPiPlusGammaDeriv X γ w y * coro5MatrixB X γ w y).trace) :
    StrictAntiOn (fun γ ↦ groupLassoDofEst X γ w y) (Set.Ioo γ₁ γ₂) := by
  have hd := fun γ (hγ : γ ∈ Set.Ioo γ₁ γ₂) ↦
    hasDerivAt_groupLassoDofEst hX (lt_of_le_of_lt hγ₁ hγ.1) hw (hreg γ hγ)
  refine strictAntiOn_of_deriv_neg (convex_Ioo γ₁ γ₂)
    (fun γ hγ ↦ (hd γ hγ).continuousAt.continuousWithinAt) ?_
  rw [isOpen_Ioo.interior_eq]; intro γ hγ; rw [(hd γ hγ).deriv]
  exact neg_neg_of_pos (htrace γ hγ)
/-- Corollary 5 (`\label{coro:sufficient_nonortho}`), antitone form. -/
theorem coro_sufficient_nonortho (hX : Function.Injective X.mulVec) (hw : ∀ g, 0 ≤ w g) (hγ₁ : 0
    ≤ γ₁) (hreg : ∀ γ ∈ Set.Ioo γ₁ γ₂, IsRegularGroupLasso X y γ w) (htrace : ∀ γ ∈ Set.Ioo γ₁
    γ₂, 0 < (groupPiPlusGammaDeriv X γ w y * coro5MatrixB X γ w y).trace) : AntitoneOn (fun γ ↦
    groupLassoDofEst X γ w y) (Set.Ioo γ₁ γ₂) :=
  (coro_sufficient_nonortho_strictAntiOn hX hw hγ₁ hreg htrace).antitoneOn

end MonotonicityAndCoro5

section OrthonormalPathDerivatives

variable {n G : ℕ} {nGroup : Fin G → ℕ}
  {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ} {γ γ₀ : ℝ} {w : Fin G → ℝ}
private lemma injective_of_gramMatrix_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq
    κ] {A : Matrix ι κ ℝ} (hortho : gramMatrix A = 1) : Function.Injective A.mulVec :=
  (posDef_gramMatrix_iff_injective A).mp (hortho ▸ Matrix.PosDef.one)
/-- Under an orthonormal design `gramMatrix X = 1`, `R_S^\star \beta_S = W_S \beta_S`. -/
theorem groupPathRStar_mulVec_activeVec_of_orthonormal {β : GroupIdx nGroup → ℝ} {S : Finset
    (Fin G)} (hortho : gramMatrix X = 1) (hγ : 0 ≤ γ) (hw : ∀ g ∈ S, 0 ≤ w g) (hβ : ∀ g ∈ S,
    groupSlice β g ≠ 0) : groupPathRStar X γ w β S *ᵥ activeVec β S = groupPathWeightDiag w β S
    *ᵥ activeVec β S := by
  have hX := injective_of_gramMatrix_eq_one hortho
  set ξ := groupPathWeightDiag w β S *ᵥ activeVec β S
  have hPi_ξ : groupPiMatrix w β S *ᵥ ξ = 0 := by
    ext ⟨g, k⟩; rw [groupPiMatrix_mulVec_apply]
    have hslice : (fun k' ↦ ξ ⟨g, k'⟩) =
        (w g.1 / vecNorm (groupSlice β g.1)) • groupSlice β g.1 := by
      ext k'; simp [ξ, groupSlice_apply]
    simp [hslice, Matrix.mulVec_smul, groupPiBlock_mulVec_self (w g.1) (hβ g.1 g.2)]
  have hM_ξ : (gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix w β S) *ᵥ ξ = ξ := by
    rw [Matrix.add_mulVec, gramMatrix_groupActiveDesign_of_orthonormal hortho S,
      Matrix.one_mulVec, Matrix.smul_mulVec, hPi_ξ, smul_zero, add_zero]
  calc groupPathRStar X γ w β S *ᵥ activeVec β S
      = groupPathResolvent X γ w β S *ᵥ
          ((gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix w β S) *ᵥ ξ) := by
        rw [groupPathRStar_def, ← Matrix.mulVec_mulVec, hM_ξ]
    _ = ξ := by rw [Matrix.mulVec_mulVec, groupPathResolvent_mul hX hγ hw hβ, Matrix.one_mulVec]
/-- First identity of Appendix B Corollary 13: `dβ̂_g/dγ = -(w_g / r_g) • β̂_g`. -/
theorem hasDerivAt_groupSlice_groupLassoEst_of_orthonormal (hortho : gramMatrix X = 1)
    (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w)
    (g : groupActiveSet (groupLassoEst X y γ₀ w)) :
    let β₀ := groupLassoEst X y γ₀ w
    HasDerivAt (fun γ ↦ groupSlice (groupLassoEst X y γ w) g.1)
      (-(w g.1 / vecNorm (groupSlice β₀ g.1)) • groupSlice β₀ g.1) γ₀ := by
  intro β₀
  have hR := groupPathRStar_mulVec_activeVec_of_orthonormal (β := β₀) (S := groupActiveSet β₀)
    hortho hγ₀.le (fun g _ ↦ hw g) fun g hg ↦ mem_groupActiveSet_iff.mp hg
  have hs : HasDerivAt _ _ _ :=
    hasDerivAt_groupSlice_groupLassoEst (injective_of_gramMatrix_eq_one hortho) hγ₀ hw hreg g
  refine hs.congr_deriv ?_; rw [hR]; ext k; simp [groupSlice_apply, neg_mul]
/-- Second identity of Appendix B Corollary 13: `dr_g/dγ = -w_g`. -/
theorem hasDerivAt_vecNorm_groupSlice_groupLassoEst_of_orthonormal (hortho : gramMatrix X = 1)
    (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w) (g : groupActiveSet
    (groupLassoEst X y γ₀ w)) : HasDerivAt (fun γ ↦ vecNorm (groupSlice (groupLassoEst X y γ w)
    g.1)) (-w g.1) γ₀ := by
  let β₀ := groupLassoEst X y γ₀ w; let u_g := groupSlice β₀ g.1
  have hu_ne : u_g ≠ 0 := mem_groupActiveSet_iff.mp g.2
  have hs : HasDerivAt (fun γ ↦ groupSlice (groupLassoEst X y γ w) g.1)
      (-(w g.1 / vecNorm u_g) • u_g) γ₀ :=
    hasDerivAt_groupSlice_groupLassoEst_of_orthonormal hortho hγ₀ hw hreg g
  refine (hasDerivAt_vecNorm_comp hs hu_ne).congr_deriv ?_
  change (u_g ⬝ᵥ (-(w g.1 / vecNorm u_g) • u_g)) / vecNorm u_g = -w g.1
  have hr_ne : vecNorm u_g ≠ 0 := (vecNorm_pos_iff.mpr hu_ne).ne'
  rw [dotProduct_smul, smul_eq_mul, dotProduct_self_eq_vecNorm_sq]; field_simp [hr_ne]
/-- Third identity of Appendix B Corollary 13: `dΠ_g/dγ = (w_g / r_g) • Π_g`. -/
theorem hasDerivAt_groupPiBlock_groupLassoEst_of_orthonormal (hortho : gramMatrix X = 1)
    (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g) (hreg : IsRegularGroupLasso X y γ₀ w)
    (g : groupActiveSet (groupLassoEst X y γ₀ w)) :
    let β₀ := groupLassoEst X y γ₀ w; let u_g := groupSlice β₀ g.1
    HasDerivAt (fun γ ↦ groupPiBlock (w g.1) (groupSlice (groupLassoEst X y γ w) g.1))
      ((w g.1 / vecNorm u_g) • groupPiBlock (w g.1) u_g) γ₀ := by
  intro β₀ u_g
  have hR := groupPathRStar_mulVec_activeVec_of_orthonormal (β := β₀) (S := groupActiveSet β₀)
    hortho hγ₀.le (fun g _ ↦ hw g) fun g hg ↦ mem_groupActiveSet_iff.mp hg
  have hp : HasDerivAt _ _ _ :=
    hasDerivAt_groupPiBlock_groupLassoEst (injective_of_gramMatrix_eq_one hortho) hγ₀ hw hreg g
  have hv_eq : (fun k ↦ (groupPathRStar X γ₀ w β₀ (groupActiveSet β₀) *ᵥ
      activeVec β₀ (groupActiveSet β₀)) ⟨g, k⟩) = (w g.1 / vecNorm u_g) • u_g := by
    rw [hR]; ext k; simp [u_g, groupSlice_apply]
  have hderiv_eq : groupPiDerivBlock (w g.1) u_g
      (fun k ↦ (groupPathRStar X γ₀ w β₀ (groupActiveSet β₀) *ᵥ
        activeVec β₀ (groupActiveSet β₀)) ⟨g, k⟩) =
      (w g.1 / vecNorm u_g) • groupPiBlock (w g.1) u_g := by
    rw [hv_eq]
    exact groupPiDerivBlock_smul_right _ (w g.1 / vecNorm u_g) (mem_groupActiveSet_iff.mp g.2)
  exact hderiv_eq ▸ hp
/-- Appendix B Corollary 13 (`\label{coro:dbeta_dgamma_orto}`, `secs/6_appendix_B.tex:99-106`). -/
theorem coro_dbeta_dgamma_ortho (hortho : gramMatrix X = 1) (hγ₀ : 0 < γ₀) (hw : ∀ g, 0 ≤ w g)
    (hreg : IsRegularGroupLasso X y γ₀ w) (g : groupActiveSet (groupLassoEst X y γ₀ w)) :
    let β₀ := groupLassoEst X y γ₀ w; let u_g := groupSlice β₀ g.1
    HasDerivAt (fun γ ↦ groupSlice (groupLassoEst X y γ w) g.1)
        (-(w g.1 / vecNorm u_g) • u_g) γ₀ ∧
      HasDerivAt (fun γ ↦ vecNorm (groupSlice (groupLassoEst X y γ w) g.1)) (-w g.1) γ₀ ∧
      HasDerivAt (fun γ ↦ groupPiBlock (w g.1) (groupSlice (groupLassoEst X y γ w) g.1))
        ((w g.1 / vecNorm u_g) • groupPiBlock (w g.1) u_g) γ₀ :=
  ⟨hasDerivAt_groupSlice_groupLassoEst_of_orthonormal hortho hγ₀ hw hreg g,
    hasDerivAt_vecNorm_groupSlice_groupLassoEst_of_orthonormal hortho hγ₀ hw hreg g,
    hasDerivAt_groupPiBlock_groupLassoEst_of_orthonormal hortho hγ₀ hw hreg g⟩

end OrthonormalPathDerivatives

section SpectralIndefinitenessAndCounterexample

variable {n G : ℕ} {nGroup : Fin G → ℕ}
  {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ}
private lemma eigenvector_quadForm_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsHermitian) (i : Fin m) :
    let x := (hA.eigenvectorBasis i).ofLp; x ⬝ᵥ (A *ᵥ x) = hA.eigenvalues i := by
  intro x; have hnorm : vecNorm x = 1 := by simp [x, vecNorm_apply]
  rw [hA.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul,
    dotProduct_self_eq_vecNorm_sq, hnorm, one_pow, mul_one]
private lemma exists_quadForm_neg_pos_of_not_collinear {m : ℕ} (hm : 2 ≤ m) {γ w : ℝ} (hγ : 0 <
    γ) (hw : 0 < w) {u v : Fin m → ℝ} (hu : u ≠ 0) (hnot : ∀ c : ℝ, v ≠ c • u) : (∃ x, x ⬝ᵥ
    (groupPiPlusGammaDerivBlock γ w u v *ᵥ x) < 0) ∧ (∃ x, 0 < x ⬝ᵥ (groupPiPlusGammaDerivBlock
    γ w u v *ᵥ x)) := by
  set r := vecNorm u; have hr_pos : 0 < r := vecNorm_pos_iff.mpr hu
  set a := γ * (w / r ^ 3) * (u ⬝ᵥ v) + w / r
  set b := -(γ * (3 * w / r ^ 5) * (u ⬝ᵥ v) + w / r ^ 3)
  set c := γ * (w / r ^ 3); set Δ := groupPathDiscriminant γ w u v
  set lam₁ := (1 / 2) * a + (1 / 2) * Real.sqrt Δ; set lam₃ := (1 / 2) * a - (1 / 2) * Real.sqrt Δ
  let hH := isHermitian_groupPiPlusGammaDerivBlock γ w u v
  have hmult := eigenvalues_rankTwoPerturbMatrix hm a b c u v hH
  have htr : 2 * a + b * ‖WithLp.toLp 2 u‖ ^ 2 + 2 * c * (v ⬝ᵥ u) = a := by
    rw [← vecNorm_apply, dotProduct_comm v u]; dsimp [a, b, c, r]; field_simp [hr_pos.ne']; ring
  have hdisc : rankTwoDiscriminant b c u v = Δ := by
    dsimp only [Δ]; rw [rankTwoDiscriminant_apply, groupPathDiscriminant_apply, ← vecNorm_apply,
      dotProduct_comm v u]; dsimp [b, c, r]; field_simp [hr_pos.ne']; ring
  dsimp only at hmult; rw [htr, hdisc] at hmult
  change Multiset.map hH.eigenvalues Finset.univ.val =
    {lam₁, lam₃} + Multiset.replicate (m - 2) a at hmult
  rcases Multiset.mem_map.mp (by rw [hmult]; simp : lam₁ ∈ _) with ⟨i₁, _, hi₁⟩
  rcases Multiset.mem_map.mp (by rw [hmult]; simp : lam₃ ∈ _) with ⟨i₃, _, hi₃⟩
  have hΔ_nn : 0 ≤ Δ := groupPathDiscriminant_nonneg hγ.le w u v
  have hprod_eq : lam₁ * lam₃ =
      (γ ^ 2 * w ^ 2 / r ^ 6) * ((u ⬝ᵥ v) ^ 2 - r ^ 2 * vecNorm v ^ 2) := by
    have hmul : lam₁ * lam₃ = (1 / 4) * (a ^ 2 - (Real.sqrt Δ) ^ 2) := by dsimp [lam₁, lam₃]; ring
    rw [hmul, Real.sq_sqrt hΔ_nn, show Δ = groupPathDiscriminant γ w u v from rfl,
      groupPathDiscriminant_apply, ← vecNorm_apply, ← vecNorm_apply]
    dsimp [a, r]; field_simp [hr_pos.ne']; ring
  set c₀ := (u ⬝ᵥ v) / r ^ 2
  have hdiff_pos : 0 < vecNorm (v - c₀ • u) ^ 2 :=
    sq_pos_of_pos (vecNorm_pos_iff.mpr (sub_ne_zero.mpr (hnot c₀)))
  have hr_def : vecNorm u = r := rfl
  have hdiff_exp : vecNorm (v - c₀ • u) ^ 2 = vecNorm v ^ 2 - (u ⬝ᵥ v) ^ 2 / r ^ 2 := by
    rw [← dotProduct_self_eq_vecNorm_sq (v - c₀ • u)]
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      dotProduct_self_eq_vecNorm_sq, dotProduct_comm v u, hr_def, c₀]
    field_simp [hr_pos.ne']; ring
  have hcs_strict : (u ⬝ᵥ v) ^ 2 - r ^ 2 * vecNorm v ^ 2 < 0 := by
    have hmul_pos : 0 < r ^ 2 * (vecNorm v ^ 2 - (u ⬝ᵥ v) ^ 2 / r ^ 2) :=
      mul_pos (sq_pos_of_pos hr_pos) (hdiff_exp ▸ hdiff_pos)
    have hexp2 : r ^ 2 * (vecNorm v ^ 2 - (u ⬝ᵥ v) ^ 2 / r ^ 2) =
        r ^ 2 * vecNorm v ^ 2 - (u ⬝ᵥ v) ^ 2 := by field_simp [hr_pos.ne']
    linarith
  have hprod_neg : lam₁ * lam₃ < 0 := hprod_eq ▸ mul_neg_of_pos_of_neg (by positivity) hcs_strict
  have hle : lam₃ ≤ lam₁ := by dsimp [lam₁, lam₃]; linarith [Real.sqrt_nonneg Δ]
  refine ⟨⟨(hH.eigenvectorBasis i₃).ofLp, ?_⟩, ⟨(hH.eigenvectorBasis i₁).ofLp, ?_⟩⟩
  · rw [eigenvector_quadForm_eq hH i₃, hi₃]; nlinarith
  · rw [eigenvector_quadForm_eq hH i₁, hi₁]; nlinarith
private lemma exists_diag_groupPiBlock_pos {m : ℕ} (hm : 2 ≤ m) {w : ℝ} (hw : 0 < w) {u : Fin m
    → ℝ} (hu : u ≠ 0) : ∃ k : Fin m, 0 < groupPiBlock w u k k := by
  set r := vecNorm u; have hr_pos : 0 < r := vecNorm_pos_iff.mpr hu
  have htr : (∑ k : Fin m, groupPiBlock w u k k) = ((m : ℝ) - 1) * (w / r) := by
    have hterm : ∀ k : Fin m, groupPiBlock w u k k = w / r - (w / r ^ 3) * u k ^ 2 := fun k ↦ by
      rw [groupPiBlock_apply]; change w * (1 / r * (if k = k then 1 else 0) -
        1 / r ^ 3 * (u k * u k)) = _; simp only [↓reduceIte]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, ← vecNorm_sq]
    change (m : ℝ) * (w / r) - w / r ^ 3 * r ^ 2 = ((m : ℝ) - 1) * (w / r)
    field_simp [hr_pos.ne']
  have hm_ge : (2 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have htr_pos : 0 < ∑ k : Fin m, groupPiBlock w u k k :=
    htr ▸ mul_pos (by linarith) (div_pos hw hr_pos)
  by_contra hall; push Not at hall
  linarith [Finset.sum_nonpos fun k (_ : k ∈ Finset.univ) ↦ hall k]
private lemma single_quadForm_collinear_eq {m : ℕ} (γ w c : ℝ) {u : Fin m → ℝ} (hu : u ≠ 0) (k :
    Fin m) : (Pi.single k (1 : ℝ)) ⬝ᵥ (groupPiPlusGammaDerivBlock γ w u (c • u) *ᵥ Pi.single k
    1) = (1 + γ * c) * groupPiBlock w u k k := by
  rw [groupPiPlusGammaDerivBlock_smul_right γ w c hu, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Matrix.mulVec_single_one, single_dotProduct, one_mul]; rfl
private lemma pos_sum_collinear_of_pos_weight {β : GroupIdx nGroup → ℝ} {S : Finset (Fin G)} (hX
    : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g ∈ S, 0 ≤ w g) (hβ_ne : ∀ g ∈ S,
    groupSlice β g ≠ 0) {g₀ : S} (hw_pos : 0 < w g₀.1) {c : S → ℝ} (hc : ∀ g : S, (fun k ↦
    (groupPathRStar X γ w β S *ᵥ activeVec β S) ⟨g, k⟩) = c g • groupSlice β g.1) : 0 < ∑ g : S,
    c g * (w g.1 * vecNorm (groupSlice β g.1)) := by
  set ξ := groupPathWeightDiag w β S *ᵥ activeVec β S
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ hβ_ne g₀.1 g₀.2 (funext fun k ↦ by
    have hk := congrFun h0 ⟨g₀, k⟩
    simp only [ξ, groupPathWeightDiag_mulVec_apply, activeVec_apply, Pi.zero_apply] at hk
    simpa [groupSlice_apply] using (mul_eq_zero.mp hk).resolve_left
      (div_ne_zero hw_pos.ne' (vecNorm_pos_iff.mpr (hβ_ne g₀.1 g₀.2)).ne'))
  have hpos : 0 < ξ ⬝ᵥ (groupPathResolvent X γ w β S *ᵥ ξ) := by
    simpa only [star_trivial] using
      (posDef_groupPathResolvent hX hγ hw hβ_ne).dotProduct_mulVec_pos hξ_ne
  have hRξ : groupPathResolvent X γ w β S *ᵥ ξ = groupPathRStar X γ w β S *ᵥ activeVec β S := by
    simp only [ξ, groupPathRStar_def, Matrix.mulVec_mulVec]
  rw [hRξ] at hpos; refine hpos.trans_eq ?_
  simp only [ξ, dotProduct, Fintype.sum_sigma, groupPathWeightDiag_mulVec_apply, activeVec_apply]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  have hr_ne : vecNorm (groupSlice β g.1) ≠ 0 := (vecNorm_pos_iff.mpr (hβ_ne g.1 g.2)).ne'
  calc (∑ k : Fin (nGroup g.1), (w g.1 / vecNorm (groupSlice β g.1)) * β ⟨g.1, k⟩ * _)
      = (w g.1 / vecNorm (groupSlice β g.1)) *
          (groupSlice β g.1 ⬝ᵥ fun k ↦ (groupPathRStar X γ w β S *ᵥ activeVec β S) ⟨g, k⟩) := by
        simp only [dotProduct, groupSlice_apply, Finset.mul_sum, mul_assoc]
    _ = (w g.1 / vecNorm (groupSlice β g.1)) * (c g * vecNorm (groupSlice β g.1) ^ 2) := by
        rw [hc g, dotProduct_smul, smul_eq_mul, dotProduct_self_eq_vecNorm_sq]
    _ = c g * (w g.1 * vecNorm (groupSlice β g.1)) := by field_simp [hr_ne]
/-- Theorem 5 sufficient direction (`\label{th:matrix_Pi_indefinite}`,
`secs/2_theory.tex:149-152`): if `gramMatrix X = 1` or `activeVec βhat S` is an eigenvector of
`groupPathRStar X γ w βhat S`, then `groupPiPlusGammaDeriv X γ w y` is positive semidefinite. -/
theorem thm_matrix_Pi_posSemidef_of_ortho_or_eigenvector (hX : Function.Injective X.mulVec) (hγ
    : 0 < γ) (hw : ∀ g ∈ groupActiveSet (groupLassoEst X y γ w), 0 ≤ w g) (hcond : gramMatrix X
    = 1 ∨ ∃ c : ℝ, groupPathRStar X γ w (groupLassoEst X y γ w) (groupActiveSet (groupLassoEst X
    y γ w)) *ᵥ activeVec (groupLassoEst X y γ w) (groupActiveSet (groupLassoEst X y γ w)) = c •
    activeVec (groupLassoEst X y γ w) (groupActiveSet (groupLassoEst X y γ w))) :
    (groupPiPlusGammaDeriv X γ w y).PosSemidef := by
  set β := groupLassoEst X y γ w; set S := groupActiveSet β
  have hβ_ne : ∀ g ∈ S, groupSlice β g ≠ 0 := fun g hg ↦ mem_groupActiveSet_iff.mp hg
  rw [groupPiPlusGammaDeriv_def]; dsimp only
  rw [posSemidef_blockDiagonal'_iff (fun g ↦ isSymm_groupPiPlusGammaDerivBlock _ _ _ _)]
  intro g; rcases hcond with hortho | ⟨c, heig⟩
  · have hR := groupPathRStar_mulVec_activeVec_of_orthonormal (β := β) (S := S)
      hortho hγ.le hw hβ_ne
    have hv_eq : (fun k ↦ (groupPathRStar X γ w β S *ᵥ activeVec β S) ⟨g, k⟩) =
        (w g.1 / vecNorm (groupSlice β g.1)) • groupSlice β g.1 := by
      rw [hR]; ext k; simp [groupSlice_apply]
    rw [hv_eq, groupPiPlusGammaDerivBlock_smul_right γ (w g.1) _ (hβ_ne g.1 g.2)]
    exact (posSemidef_groupPiBlock (hw g.1 g.2) (hβ_ne g.1 g.2)).smul
      (add_nonneg zero_le_one (mul_nonneg hγ.le (div_nonneg (hw g.1 g.2) (vecNorm_nonneg _))))
  · by_cases hw0 : w g.1 = 0
    · have hblk0 : groupPiPlusGammaDerivBlock γ (w g.1) (groupSlice β g.1)
          (fun k ↦ (groupPathRStar X γ w β S *ᵥ activeVec β S) ⟨g, k⟩) = 0 := by
        ext i j; simp [hw0, groupPiPlusGammaDerivBlock_def, rankTwoPerturbMatrix_apply]
      rw [hblk0]; exact PosSemidef.zero
    · have hw_pos : 0 < w g.1 := lt_of_le_of_ne (hw g.1 g.2) (Ne.symm hw0)
      have hc_all : ∀ h : S, (fun k ↦ (groupPathRStar X γ w β S *ᵥ activeVec β S) ⟨h, k⟩) =
          c • groupSlice β h.1 := fun h ↦ by rw [heig]; ext k; simp [groupSlice_apply]
      have hpos := pos_sum_collinear_of_pos_weight hX hγ.le hw hβ_ne hw_pos
        (c := fun _ ↦ c) hc_all
      rw [← Finset.mul_sum] at hpos
      have hsum_nn : 0 ≤ ∑ h : S, w h.1 * vecNorm (groupSlice β h.1) :=
        Finset.sum_nonneg fun h _ ↦ mul_nonneg (hw h.1 h.2) (vecNorm_nonneg _)
      have hc_pos : 0 < c := by nlinarith
      rw [hc_all g, groupPiPlusGammaDerivBlock_smul_right γ (w g.1) c (hβ_ne g.1 g.2)]
      exact (posSemidef_groupPiBlock (hw g.1 g.2) (hβ_ne g.1 g.2)).smul (by positivity)
/-- Strict monotonicity refinement of Theorem 4 under orthonormal design whenever at least one
active group has positive weight and size `≥ 2` along `(γ₁, γ₂)`. -/
theorem thm_strictAntiOn_df_glasso_of_orthonormal {γ₁ γ₂ : ℝ} (hortho : gramMatrix X = 1)
    (hw : ∀ g, 0 ≤ w g) (hγ₁ : 0 ≤ γ₁)
    (hreg : ∀ γ ∈ Set.Ioo γ₁ γ₂, IsRegularGroupLasso X y γ w)
    (hex : ∀ γ ∈ Set.Ioo γ₁ γ₂, ∃ g ∈ groupActiveSet (groupLassoEst X y γ w),
      0 < w g ∧ 2 ≤ nGroup g) :
    StrictAntiOn (fun γ ↦ groupLassoDofEst X γ w y) (Set.Ioo γ₁ γ₂) := by
  refine thm_strictAntiOn_df_glasso_of_posSemidef (injective_of_gramMatrix_eq_one hortho)
    hw hγ₁ hreg (fun γ hγ ↦ thm_matrix_Pi_posSemidef_of_ortho_or_eigenvector
      (injective_of_gramMatrix_eq_one hortho) (lt_of_le_of_lt hγ₁ hγ.1)
      (fun g _ ↦ hw g) (Or.inl hortho)) fun γ hγ ↦ ?_
  obtain ⟨g, hg, hw_pos, hn_ge⟩ := hex γ hγ
  set β := groupLassoEst X y γ w; set S := groupActiveSet β
  set u_g := groupSlice β g
  have hu_ne : u_g ≠ 0 := mem_groupActiveSet_iff.mp hg
  obtain ⟨k, hk_pos⟩ := exists_diag_groupPiBlock_pos hn_ge hw_pos hu_ne
  have hR := groupPathRStar_mulVec_activeVec_of_orthonormal (β := β) (S := S)
    hortho (lt_of_le_of_lt hγ₁ hγ.1).le (fun g' _ ↦ hw g')
    fun g' hg' ↦ mem_groupActiveSet_iff.mp hg'
  have hv_eq : (fun k' ↦ (groupPathRStar X γ w β S *ᵥ activeVec β S) ⟨⟨g, hg⟩, k'⟩) =
      (w g / vecNorm u_g) • u_g := by
    rw [hR]; ext k'; simp [u_g, groupSlice_apply]
  have hquad : (embedActive (⟨g, hg⟩ : S) (Pi.single k 1)) ⬝ᵥ
      (groupPiPlusGammaDeriv X γ w y *ᵥ embedActive (⟨g, hg⟩ : S) (Pi.single k 1)) =
      (1 + γ * (w g / vecNorm u_g)) * groupPiBlock (w g) u_g k k := by
    rw [groupPiPlusGammaDeriv_def]; dsimp only
    rw [embedActive_quadForm_blockDiagonal', hv_eq,
      ← single_quadForm_collinear_eq γ (w g) (w g / vecNorm u_g) hu_ne k]
  have hq_pos : 0 < (embedActive (⟨g, hg⟩ : S) (Pi.single k 1)) ⬝ᵥ
      (groupPiPlusGammaDeriv X γ w y *ᵥ embedActive (⟨g, hg⟩ : S) (Pi.single k 1)) := by
    rw [hquad]
    have hfac : 0 < 1 + γ * (w g / vecNorm u_g) := by
      have hr_pos : 0 < vecNorm u_g := vecNorm_pos_iff.mpr hu_ne
      have hγ_pos : 0 < γ := lt_of_le_of_lt hγ₁ hγ.1
      positivity
    exact mul_pos hfac hk_pos
  intro h0; rw [h0, Matrix.zero_mulVec, dotProduct_zero] at hq_pos; exact lt_irrefl 0 hq_pos
/-- Sharp blockwise positive-semidefiniteness characterization for `groupPiPlusGammaDeriv`. -/
theorem thm_matrix_Pi_posSemidef_iff_blockwise (hγ : 0 < γ)
    (hw : ∀ g ∈ groupActiveSet (groupLassoEst X y γ w), 0 < w g)
    (hn : ∀ g ∈ groupActiveSet (groupLassoEst X y γ w), 2 ≤ nGroup g) :
    let β := groupLassoEst X y γ w; let S := groupActiveSet β
    let rStarVec := groupPathRStar X γ w β S *ᵥ activeVec β S
    (groupPiPlusGammaDeriv X γ w y).PosSemidef ↔ ∀ g : S, ∃ c : ℝ,
      (fun k ↦ rStarVec ⟨g, k⟩) = c • groupSlice β g.1 ∧ 0 ≤ 1 + γ * c := by
  intro β S rStarVec; rw [groupPiPlusGammaDeriv_def]; dsimp only
  rw [posSemidef_blockDiagonal'_iff (fun g ↦ isSymm_groupPiPlusGammaDerivBlock _ _ _ _)]
  refine forall_congr' fun g ↦ ⟨fun hpsd ↦ ?_, fun ⟨c, hc_eq, hc_nn⟩ ↦ ?_⟩
  · set u_g := groupSlice β g.1; set v_g := fun k ↦ rStarVec ⟨g, k⟩
    have hu_ne : u_g ≠ 0 := mem_groupActiveSet_iff.mp g.2
    have hcol : ∃ c : ℝ, v_g = c • u_g := by
      by_contra hnot; push Not at hnot
      obtain ⟨⟨x, hx_neg⟩, _⟩ :=
        exists_quadForm_neg_pos_of_not_collinear (hn g.1 g.2) hγ (hw g.1 g.2) hu_ne hnot
      linarith [show 0 ≤ x ⬝ᵥ (groupPiPlusGammaDerivBlock γ (w g.1) u_g v_g *ᵥ x) by
        simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x]
    obtain ⟨c, hc_eq⟩ := hcol; refine ⟨c, hc_eq, ?_⟩
    by_contra hlt; push Not at hlt; rw [hc_eq] at hpsd
    obtain ⟨k, hk_pos⟩ := exists_diag_groupPiBlock_pos (hn g.1 g.2) (hw g.1 g.2) hu_ne
    have hnn : 0 ≤ (Pi.single k (1 : ℝ)) ⬝ᵥ
        (groupPiPlusGammaDerivBlock γ (w g.1) u_g (c • u_g) *ᵥ Pi.single k 1) := by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg (Pi.single k 1)
    rw [single_quadForm_collinear_eq γ (w g.1) c hu_ne k] at hnn
    linarith [mul_neg_of_neg_of_pos hlt hk_pos]
  · have hu_ne : groupSlice β g.1 ≠ 0 := mem_groupActiveSet_iff.mp g.2
    rw [hc_eq, groupPiPlusGammaDerivBlock_smul_right γ (w g.1) c hu_ne]
    exact (posSemidef_groupPiBlock (hw g.1 g.2).le hu_ne).smul hc_nn
/-- Sharp indefiniteness characterization (`\label{th:matrix_Pi_indefinite}`). -/
theorem thm_matrix_Pi_indefinite_iff (hX : Function.Injective X.mulVec) (hγ : 0 < γ)
    (hw : ∀ g ∈ groupActiveSet (groupLassoEst X y γ w), 0 < w g)
    (hn : ∀ g ∈ groupActiveSet (groupLassoEst X y γ w), 2 ≤ nGroup g) :
    let β := groupLassoEst X y γ w; let S := groupActiveSet β
    let rStarVec := groupPathRStar X γ w β S *ᵥ activeVec β S
    let P := groupPiPlusGammaDeriv X γ w y
    (¬ ∀ g : S, ∃ c : ℝ,
        (fun k ↦ rStarVec ⟨g, k⟩) = c • groupSlice β g.1 ∧ 0 ≤ 1 + γ * c) ↔
      (∃ z, z ⬝ᵥ (P *ᵥ z) < 0) ∧ (∃ z, 0 < z ⬝ᵥ (P *ᵥ z)) := by
  intro β S rStarVec P
  have hblk_iff : P.PosSemidef ↔ ∀ g : S, ∃ c : ℝ,
      (fun k ↦ rStarVec ⟨g, k⟩) = c • groupSlice β g.1 ∧ 0 ≤ 1 + γ * c :=
    thm_matrix_Pi_posSemidef_iff_blockwise hγ hw hn
  rw [← hblk_iff]; refine ⟨fun hnot_psd ↦ ⟨?_, ?_⟩, fun ⟨⟨z, hz_neg⟩, _⟩ hpsd ↦ ?_⟩
  · by_contra hnn; push Not at hnn
    exact hnot_psd (PosSemidef.of_dotProduct_mulVec_nonneg
      (isSymm_groupPiPlusGammaDeriv X γ w y) fun z ↦ by simpa only [star_trivial] using hnn z)
  · let B := fun g : S ↦
      groupPiPlusGammaDerivBlock γ (w g.1) (groupSlice β g.1) (fun k ↦ rStarVec ⟨g, k⟩)
    have hP_eq : P = Matrix.blockDiagonal' B := rfl
    by_cases hall_col : ∀ g : S, ∃ c : ℝ, (fun k ↦ rStarVec ⟨g, k⟩) = c • groupSlice β g.1
    · choose c hc using hall_col
      have hS : S.Nonempty := by
        by_contra hS_empty; rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
        apply hnot_psd; refine PosSemidef.of_dotProduct_mulVec_nonneg
          (isSymm_groupPiPlusGammaDeriv X γ w y) fun z ↦ ?_
        have hz0 : z = 0 := funext fun ⟨g, _⟩ ↦ by
          have hg_mem : g.1 ∈ S := g.2
          rw [hS_empty] at hg_mem
          exact absurd hg_mem (Finset.notMem_empty _)
        simp [hz0]
      obtain ⟨g₀, hg₀⟩ := hS
      have hβ_ne : ∀ g ∈ S, groupSlice β g ≠ 0 := fun g hg ↦ mem_groupActiveSet_iff.mp hg
      have hpos := pos_sum_collinear_of_pos_weight hX hγ.le (fun g hg ↦ (hw g hg).le) hβ_ne
        (g₀ := ⟨g₀, hg₀⟩) (hw g₀ hg₀) hc
      have hex_pos : ∃ h : S, 0 < c h := by
        by_contra hall_le; push Not at hall_le
        linarith [Finset.sum_nonpos fun g (_ : g ∈ Finset.univ) ↦ mul_nonpos_of_nonpos_of_nonneg
          (hall_le g) (mul_nonneg (hw g.1 g.2).le (vecNorm_nonneg (groupSlice β g.1)))]
      obtain ⟨h, hch_pos⟩ := hex_pos
      obtain ⟨k, hk_pos⟩ := exists_diag_groupPiBlock_pos (hn h.1 h.2) (hw h.1 h.2) (hβ_ne h.1 h.2)
      refine ⟨embedActive h (Pi.single k 1), ?_⟩
      rw [hP_eq, embedActive_quadForm_blockDiagonal']
      simpa only [B, hc h, single_quadForm_collinear_eq γ (w h.1) (c h) (hβ_ne h.1 h.2) k] using
        mul_pos (by positivity : 0 < 1 + γ * c h) hk_pos
    · push Not at hall_col; obtain ⟨g, hg_not⟩ := hall_col
      obtain ⟨_, ⟨x, hx_pos⟩⟩ := exists_quadForm_neg_pos_of_not_collinear (hn g.1 g.2) hγ
        (hw g.1 g.2) (mem_groupActiveSet_iff.mp g.2) hg_not
      exact ⟨embedActive g x, by rw [hP_eq, embedActive_quadForm_blockDiagonal']; exact hx_pos⟩
  · linarith [show 0 ≤ z ⬝ᵥ (P *ᵥ z) by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg z]
/-- Single-active-group dichotomy (`S.card = 1`, `2 ≤ nGroup g`). -/
theorem thm_matrix_Pi_single_active_group_dichotomy (hX : Function.Injective X.mulVec)
    (hγ : 0 < γ) (hw : ∀ g ∈ groupActiveSet (groupLassoEst X y γ w), 0 < w g)
    (hn : ∀ g ∈ groupActiveSet (groupLassoEst X y γ w), 2 ≤ nGroup g)
    (hcard : (groupActiveSet (groupLassoEst X y γ w)).card = 1) :
    let β := groupLassoEst X y γ w; let S := groupActiveSet β
    let P := groupPiPlusGammaDeriv X γ w y
    (P.PosSemidef ↔
        ∃ c : ℝ, groupPathRStar X γ w β S *ᵥ activeVec β S = c • activeVec β S) ∧
      ((¬ ∃ c : ℝ, groupPathRStar X γ w β S *ᵥ activeVec β S = c • activeVec β S) →
        (∃ z, z ⬝ᵥ (P *ᵥ z) < 0) ∧ (∃ z, 0 < z ⬝ᵥ (P *ᵥ z))) := by
  intro β S P; obtain ⟨g₀, hS_eq⟩ := Finset.card_eq_one.mp hcard
  have hg₀S : g₀ ∈ S := by
    change g₀ ∈ groupActiveSet β; rw [hS_eq]; exact Finset.mem_singleton_self _
  have hblk_iff : P.PosSemidef ↔ ∀ g : S, ∃ c : ℝ,
      (fun k ↦ (groupPathRStar X γ w β S *ᵥ activeVec β S) ⟨g, k⟩) =
        c • groupSlice β g.1 ∧ 0 ≤ 1 + γ * c :=
    thm_matrix_Pi_posSemidef_iff_blockwise hγ hw hn
  have hiff : P.PosSemidef ↔
      ∃ c : ℝ, groupPathRStar X γ w β S *ᵥ activeVec β S = c • activeVec β S := by
    refine ⟨fun hpsd ↦ ?_, fun heig ↦ thm_matrix_Pi_posSemidef_of_ortho_or_eigenvector hX hγ
      (fun g hg ↦ (hw g hg).le) (Or.inr heig)⟩
    obtain ⟨c, hc_eq, _⟩ := hblk_iff.mp hpsd ⟨g₀, hg₀S⟩; refine ⟨c, ?_⟩; ext ⟨g, k⟩
    have hg_mem : g.1 ∈ ({g₀} : Finset (Fin G)) := by rw [← hS_eq]; exact g.2
    have hg_eq : g = ⟨g₀, hg₀S⟩ := Subtype.ext (Finset.mem_singleton.mp hg_mem)
    subst hg_eq; simpa [groupSlice_apply] using congrFun hc_eq k
  refine ⟨hiff, fun hnot ↦ ?_⟩
  have hnot_blk : ¬ ∀ g : S, ∃ c : ℝ,
      (fun k ↦ (groupPathRStar X γ w β S *ᵥ activeVec β S) ⟨g, k⟩) =
        c • groupSlice β g.1 ∧ 0 ≤ 1 + γ * c := by rw [← hblk_iff, hiff]; exact hnot
  exact (thm_matrix_Pi_indefinite_iff hX hγ hw hn).mp hnot_blk

end SpectralIndefinitenessAndCounterexample

end Papers.arxiv_2511_21595
