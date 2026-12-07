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
public import Papers.arxiv_2511_21595.GroupLassoPath
public import Papers.arxiv_2511_21595.GroupPenalty

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.IntervalCases

/-!
# Group Lasso Path Counterexamples (Theorems 4 and 5)

Genuine full-column-rank ($n > p$) counterexamples witnessing the sharpness and formalization
notes of Theorems 4 and 5 (`secs/2_theory.tex:144-152`, `secs/5_appendix_A.tex:308-452`) of Mauro
Bernardi, Antonio Canale, and Marco Stefanucci, *"Degrees of Freedom in Penalized Regression:
Model Selection with Adaptive Penalties"*, `arXiv:2511.21595v3`, proved under standard Lean axioms.

## Main declarations

- `thm4_posDef_counterexample`: `3 × 2` orthonormal full-rank design (`G = 1`, `nGroup = ![2]`)
  where `S = {0}` is active for all `γ ∈ (0, 2)`, `groupPiPlusGammaDeriv` is nonzero and
  `PosSemidef` (giving `StrictAntiOn`), yet `¬ (groupPiPlusGammaDeriv X γ w y).PosDef`.
- `thm5CounterexampleX`, `thm5_two_group_indefinite_counterexample`: `5 × 4` two-group full-rank
  integer design (`G = 2`, `nGroup = ![2, 2]`, `w = ![1, 1] > 0`) where `activeVec βhat S` is
  not a global eigenvector of `groupPathRStar`, yet `groupPiPlusGammaDeriv` is `PosSemidef`.
- `thm5_zero_weight_counterexample`: `5 × 4` two-group design with `w = ![1, 0]` showing that
  without `0 < w g`, groupwise non-collinearity can occur while `groupPiPlusGammaDeriv` stays
  `PosSemidef`.
- `thm5_singleton_group_counterexample`: `4 × 3` two-group design (`nGroup = ![2, 1]`, `w > 0`)
  showing that without `2 ≤ nGroup g`, a singleton active group can satisfy `1 + γ c_1 < 0`
  while `groupPiPlusGammaDeriv` stays `PosSemidef`.

## Formalization notes

See `Papers/arxiv-2511.21595/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2511_21595

open Filter Matrix ProbabilityTheory
open scoped BigOperators

section Helpers

private lemma injective_of_gramMatrix_eq_one_ce {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {A : Matrix ι κ ℝ} (hortho : gramMatrix A = 1) :
    Function.Injective A.mulVec := fun u v huv ↦ calc
  u = (Aᵀ * A) *ᵥ u := by rw [← gramMatrix_def, hortho, Matrix.one_mulVec]
  _ = Aᵀ *ᵥ (A *ᵥ v) := by rw [← Matrix.mulVec_mulVec, huv]
  _ = v := by rw [Matrix.mulVec_mulVec, ← gramMatrix_def, hortho, Matrix.one_mulVec]

private lemma sum_groupIdx_two_two (f : GroupIdx ![2, 2] → ℝ) :
    (∑ idx : GroupIdx ![2, 2], f idx) = f ⟨0, ⟨0, by decide⟩⟩ + f ⟨0, ⟨1, by decide⟩⟩ +
      (f ⟨1, ⟨0, by decide⟩⟩ + f ⟨1, ⟨1, by decide⟩⟩) := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (Fin.sum_univ_two fun k : Fin 2 ↦ f ⟨0, k⟩)
    (Fin.sum_univ_two fun k : Fin 2 ↦ f ⟨1, k⟩)

private lemma sum_groupIdx_two_one (f : GroupIdx ![2, 1] → ℝ) :
    (∑ idx : GroupIdx ![2, 1], f idx) =
      f ⟨0, ⟨0, by decide⟩⟩ + f ⟨0, ⟨1, by decide⟩⟩ + f ⟨1, ⟨0, by decide⟩⟩ := by
  rw [Fintype.sum_sigma, Fin.sum_univ_two]
  exact congrArg₂ (· + ·) (Fin.sum_univ_two fun k : Fin 2 ↦ f ⟨0, k⟩)
    (Fin.sum_univ_one fun k : Fin 1 ↦ f ⟨1, k⟩)

private lemma groupPiMatrix_mulVec_apply {G : ℕ} {nGroup : Fin G → ℕ}
    (w : Fin G → ℝ) (β : GroupIdx nGroup → ℝ) (S : Finset (Fin G))
    (z : ActiveGroupIdx nGroup S → ℝ) (g : S) (k : Fin (nGroup g.1)) :
    (groupPiMatrix w β S *ᵥ z) ⟨g, k⟩ =
      (groupPiBlock (w g.1) (groupSlice β g.1) *ᵥ fun k' ↦ z ⟨g, k'⟩) k := by
  rw [groupPiMatrix_def]; simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single g]
  · simp
  · intro g' _ hg'
    exact Finset.sum_eq_zero fun _ _ ↦ by simp [Matrix.blockDiagonal'_apply, hg'.symm]
  · intro hg; exact absurd (Finset.mem_univ g) hg

private lemma groupPathResolvent_mul {n G : ℕ} {nGroup : Fin G → ℕ}
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {γ : ℝ} {w : Fin G → ℝ}
    {β : GroupIdx nGroup → ℝ} {S : Finset (Fin G)} (hX : Function.Injective X.mulVec)
    (hγ : 0 ≤ γ) (hw : ∀ g ∈ S, 0 ≤ w g) (hβ : ∀ g ∈ S, groupSlice β g ≠ 0) :
    groupPathResolvent X γ w β S *
      (gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix w β S) = 1 := by
  rw [groupPathResolvent_def]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_isUnit_det _ |>.mp
    (posDef_gramMatrix_add_smul (injective_groupActiveDesign hX S)
      (posSemidef_groupPiMatrix hw hβ) hγ).isUnit)

private lemma thm5_active_and_rStar_eq {n G : ℕ} {nGroup : Fin G → ℕ}
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {y : Fin n → ℝ} {γ : ℝ} {w : Fin G → ℝ}
    {β_cand v_full : GroupIdx nGroup → ℝ}
    (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ) (hw : ∀ g, 0 ≤ w g)
    (hβ_eq : groupLassoEst X y γ w = β_cand)
    (hslice_ne : ∀ g : Fin G, groupSlice β_cand g ≠ 0)
    (hXtX_v : ∀ (g : Fin G) (k : Fin (nGroup g)),
      (Xᵀ *ᵥ (X *ᵥ v_full)) ⟨g, k⟩ = (w g / vecNorm (groupSlice β_cand g)) * β_cand ⟨g, k⟩)
    (hPi_blk : ∀ g : Fin G,
      groupPiBlock (w g) (groupSlice (groupLassoEst X y γ w) g) *ᵥ
        (fun k' ↦ v_full ⟨g, k'⟩) = 0) :
    let βhat := groupLassoEst X y γ w
    let S := groupActiveSet βhat
    S = Finset.univ ∧ IsRegularGroupLasso X y γ w ∧
      groupPathRStar X γ w βhat S *ᵥ activeVec βhat S =
        fun idx : ActiveGroupIdx nGroup S ↦ v_full ⟨idx.1.1, idx.2⟩ := by
  intro βhat S
  have hβ : βhat = β_cand := hβ_eq
  have hS_univ : S = Finset.univ := by
    ext g; simp only [S, mem_groupActiveSet_iff, Finset.mem_univ, iff_true]
    rw [hβ]; exact hslice_ne g
  have hreg : IsRegularGroupLasso X y γ w :=
    (isRegularGroupLasso_iff X y γ w).mpr fun g hg0 ↦ (hslice_ne g (hβ_eq ▸ hg0)).elim
  let v_cand : ActiveGroupIdx nGroup S → ℝ := fun ⟨g, k⟩ ↦ v_full ⟨g.1, k⟩
  have hPi_vcand : groupPiMatrix w βhat S *ᵥ v_cand = 0 := by
    ext ⟨g, k⟩
    rw [Pi.zero_apply, groupPiMatrix_mulVec_apply]
    exact congrFun (hPi_blk g.1) k
  have hXS_vcand : groupActiveDesign X S *ᵥ v_cand = X *ᵥ v_full :=
    groupActiveDesign_mulVec_of_support X (β := v_full) fun g hg ↦
      (hg (hS_univ ▸ Finset.mem_univ g)).elim
  have hGS_vcand : gramMatrix (groupActiveDesign X S) *ᵥ v_cand =
      groupPathWeightDiag w βhat S *ᵥ activeVec βhat S := by
    rw [gramMatrix_def, ← Matrix.mulVec_mulVec, hXS_vcand]; ext ⟨g, k⟩
    rw [groupPathWeightDiag_mulVec_apply, activeVec_apply, hβ, ← hXtX_v g.1 k]
    simp [Matrix.mulVec, dotProduct, groupActiveDesign_apply]
  have hrStar_eq : groupPathRStar X γ w βhat S *ᵥ activeVec βhat S = v_cand := by
    have hM : (gramMatrix (groupActiveDesign X S) + γ • groupPiMatrix w βhat S) *ᵥ v_cand =
        groupPathWeightDiag w βhat S *ᵥ activeVec βhat S := by
      rw [Matrix.add_mulVec, hGS_vcand, Matrix.smul_mulVec, hPi_vcand, smul_zero, add_zero]
    rw [groupPathRStar_def, ← Matrix.mulVec_mulVec, ← hM, Matrix.mulVec_mulVec,
      groupPathResolvent_mul hX hγ (fun g _ ↦ hw g)
        (fun g hg ↦ mem_groupActiveSet_iff.mp hg), Matrix.one_mulVec]
  exact ⟨hS_univ, hreg, hrStar_eq⟩

private lemma thm5_piBlock_mulVec_of_smul {nGroup : Fin 2 → ℕ} (g : Fin 2)
    {w c : ℝ} {β1 β2 : GroupIdx nGroup → ℝ} {v : Fin (nGroup g) → ℝ}
    (hβ : β1 = β2) (hne : groupSlice β2 g ≠ 0) (hv : v = c • groupSlice β1 g) :
    groupPiBlock w (groupSlice β1 g) *ᵥ v = 0 := by
  rw [hv, Matrix.mulVec_smul, groupPiBlock_mulVec_self _ (hβ ▸ hne), smul_zero]

private lemma thm5_piBlock_mulVec_zero_two {nGroup : Fin 2 → ℕ}
    {w : Fin 2 → ℝ} {β1 β2 v_full : GroupIdx nGroup → ℝ}
    (hβ : β1 = β2) (h0_ne : groupSlice β2 0 ≠ 0) (c₀ : ℝ)
    (hv0 : (fun k' ↦ v_full ⟨0, k'⟩) = c₀ • groupSlice β1 0)
    (hblk1 : groupPiBlock (w 1) (groupSlice β1 1) *ᵥ (fun k' ↦ v_full ⟨1, k'⟩) = 0) :
    ∀ g : Fin 2,
      groupPiBlock (w g) (groupSlice β1 g) *ᵥ (fun k' ↦ v_full ⟨g, k'⟩) = 0 := by
  rintro ⟨_ | _ | _, hg⟩
  · exact thm5_piBlock_mulVec_of_smul 0 hβ h0_ne hv0
  · exact hblk1
  · omega

end Helpers

section Counterexamples

/-- **Theorem 4 `.PosDef` Failure Witness**: on `n = 3`, `G = 1`, `nGroup = ![2]`, orthonormal
design `X` with columns `e_0, e_1`, `w = ![1]`, and `y = ![2, 0, 0]`, every `γ ∈ (0, 2)` yields
regular active support `S = {0}`, nonzero `groupPiPlusGammaDeriv X γ w y`, `PosSemidef`, and
strictly antitone `groupLassoDofEst`, yet `¬ (groupPiPlusGammaDeriv X γ w y).PosDef`. -/
theorem thm4_posDef_counterexample :
    let nGroup : Fin 1 → ℕ := ![2]
    let X : Matrix (Fin 3) (GroupIdx nGroup) ℝ :=
      Matrix.of fun i idx ↦ if i.1 = idx.2.1 then 1 else 0
    let w : Fin 1 → ℝ := ![1]; let y : Fin 3 → ℝ := ![2, 0, 0]
    gramMatrix X = 1 ∧ Function.Injective X.mulVec ∧
      (∀ γ ∈ Set.Ioo (0 : ℝ) 2,
        groupActiveSet (groupLassoEst X y γ w) = {0} ∧ IsRegularGroupLasso X y γ w ∧
        (groupPiPlusGammaDeriv X γ w y).PosSemidef ∧ groupPiPlusGammaDeriv X γ w y ≠ 0 ∧
        ¬ (groupPiPlusGammaDeriv X γ w y).PosDef) ∧
      StrictAntiOn (fun γ ↦ groupLassoDofEst X γ w y) (Set.Ioo 0 2) := by
  intro nGroup X w y
  have hortho : gramMatrix X = 1 := by
    ext ⟨g₁, ⟨k₁, hk₁⟩⟩ ⟨g₂, ⟨k₂, hk₂⟩⟩
    obtain rfl := Subsingleton.elim g₁ 0; obtain rfl := Subsingleton.elim g₂ 0
    change k₁ < 2 at hk₁; change k₂ < 2 at hk₂
    by_cases hk : k₁ = k₂
    · subst hk; interval_cases k₁ <;> simp [gramMatrix_apply, X, Fin.sum_univ_three]
    · have hne : (⟨k₁, hk₁⟩ : Fin (nGroup 0)) ≠ ⟨k₂, hk₂⟩ := fun h ↦ hk (congrArg Fin.val h)
      interval_cases k₁ <;> interval_cases k₂ <;>
        simp [gramMatrix_apply, X, Fin.sum_univ_three, hne]
  have hX := injective_of_gramMatrix_eq_one_ce hortho
  have hw : ∀ g : Fin 1, 0 ≤ w g := fun g ↦ by obtain rfl := Subsingleton.elim g 0; norm_num [w]
  have hw_pos : ∀ g : Fin 1, 0 < w g := fun g ↦ by obtain rfl := Subsingleton.elim g 0; norm_num [w]
  have hinterval : ∀ γ ∈ Set.Ioo (0 : ℝ) 2,
      groupActiveSet (groupLassoEst X y γ w) = {0} ∧ IsRegularGroupLasso X y γ w ∧
      (groupPiPlusGammaDeriv X γ w y).PosSemidef ∧ groupPiPlusGammaDeriv X γ w y ≠ 0 ∧
      ¬ (groupPiPlusGammaDeriv X γ w y).PosDef := fun γ ⟨hγ0, hγ2⟩ ↦ by
    let βc : GroupIdx nGroup → ℝ := fun idx ↦ if idx.2.1 = 0 then 2 - γ else 0
    have hslice_ne : groupSlice βc 0 ≠ 0 := fun h0 ↦ by
      have hc := congrFun h0 ⟨0, by decide⟩
      simp only [groupSlice_apply, βc, Pi.zero_apply, ↓reduceIte] at hc; linarith
    have hnorm : vecNorm (groupSlice βc 0) = 2 - γ := by
      refine (sq_eq_sq₀ (vecNorm_nonneg _) (by linarith)).mp ?_
      rw [vecNorm_sq]; simp only [groupSlice_apply]
      change (∑ k : Fin 2, (if k.1 = 0 then 2 - γ else 0) ^ 2) = (2 - γ) ^ 2
      rw [Fin.sum_univ_two]; norm_num
    have hXβ : X *ᵥ βc = ![2 - γ, 0, 0] := by
      ext i; rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Fin.sum_univ_one]
      change (∑ k : Fin 2, X i ⟨0, k⟩ * βc ⟨0, k⟩) = ![2 - γ, 0, 0] i
      rw [Fin.sum_univ_two]; fin_cases i <;> simp [X, βc]
    have hXt_res : groupSlice (Xᵀ *ᵥ (y - X *ᵥ βc)) 0 = ![γ, 0] := by
      ext ⟨k, hk⟩; change k < 2 at hk; rw [groupSlice_apply, hXβ]
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      interval_cases k
      · change _ = γ; norm_num [X, y]
      · change _ = (0 : ℝ); norm_num [X, y]
    have hest : groupLassoEst X y γ w = βc := by
      symm; rw [eq_groupLassoEst_iff_kkt hX hγ0.le hw, isGroupLassoKKT_iff]
      refine ⟨fun g _ ↦ ?_, fun g hg0 ↦ absurd (Subsingleton.elim g 0 ▸ hg0) hslice_ne⟩
      obtain rfl := Subsingleton.elim g 0; ext k
      have hne : 2 - γ ≠ 0 := by linarith
      rw [Pi.smul_apply, smul_eq_mul, groupSlice_apply, groupSlice_apply, hnorm]
      have hxt_k := congrFun hXt_res k; rw [groupSlice_apply] at hxt_k; rw [hxt_k]
      rcases k with ⟨k_val, hk⟩; have hk2 : k_val < 2 := hk
      interval_cases k_val
      · change (![γ, 0] : Fin 2 → ℝ) 0 = _
        rw [Matrix.cons_val_zero]; simp only [βc, w, ↓reduceIte]; field_simp [hne]; norm_num
      · change (![γ, 0] : Fin 2 → ℝ) 1 = _; simp [βc]
    have hS : groupActiveSet (groupLassoEst X y γ w) = {0} := by
      rw [hest]; ext g; obtain rfl := Subsingleton.elim g 0
      simp [mem_groupActiveSet_iff, hslice_ne]
    have hreg : IsRegularGroupLasso X y γ w := by
      rw [isRegularGroupLasso_iff, hest]; intro g hg0
      exact absurd (Subsingleton.elim g 0 ▸ hg0) hslice_ne
    have hpsd : (groupPiPlusGammaDeriv X γ w y).PosSemidef :=
      thm_matrix_Pi_posSemidef_of_ortho_or_eigenvector hX hγ0 (fun g _ ↦ hw g) (Or.inl hortho)
    have hne0 : groupPiPlusGammaDeriv X γ w y ≠ 0 := fun h0 ↦ by
      have hg0 : (0 : Fin 1) ∈ groupActiveSet (groupLassoEst X y γ w) := by rw [hS]; simp
      let β := groupLassoEst X y γ w; set S := groupActiveSet β
      have hR := groupPathRStar_mulVec_activeVec_of_orthonormal (β := β) (S := S)
        hortho hγ0.le (fun g _ ↦ hw g) (fun g hg ↦ mem_groupActiveSet_iff.mp hg)
      have hv : (fun k ↦ (groupPathRStar X γ w β S *ᵥ activeVec β S) ⟨⟨0, hg0⟩, k⟩) =
          (w 0 / vecNorm (groupSlice β 0)) • groupSlice β 0 := by
        rw [hR]; ext k; simp [groupSlice_apply]
      let k1 : Fin (nGroup 0) := ⟨1, by decide⟩
      have hblk := congrFun (congrFun h0 ⟨⟨0, hg0⟩, k1⟩) ⟨⟨0, hg0⟩, k1⟩
      rw [groupPiPlusGammaDeriv_apply_same, Matrix.zero_apply] at hblk
      change groupPiPlusGammaDerivBlock γ (w 0) (groupSlice β 0)
        (fun k ↦ (groupPathRStar X γ w β S *ᵥ activeVec β S) ⟨⟨0, hg0⟩, k⟩) k1 k1 = 0 at hblk
      have hβ_eq : β = βc := hest
      rw [hv, groupPiPlusGammaDerivBlock_smul_right γ (w 0) _
        (mem_groupActiveSet_iff.mp hg0), Matrix.smul_apply, smul_eq_mul,
        hβ_eq, groupPiBlock_apply, hnorm] at hblk
      have hk1_0 : groupSlice βc 0 k1 = 0 := by simp [groupSlice_apply, βc, k1]
      simp only [↓reduceIte, hk1_0, mul_zero, sub_zero, mul_one] at hblk
      have hr_pos : 0 < 2 - γ := by linarith
      have hpos_val : 0 < (1 + γ * (w 0 / (2 - γ))) * (w 0 * (1 / (2 - γ))) := by
        norm_num [w]; positivity
      linarith
    have hnot_pd : ¬ (groupPiPlusGammaDeriv X γ w y).PosDef :=
      not_posDef_groupPiPlusGammaDeriv_of_nonempty ⟨0, by rw [hS]; simp⟩
    exact ⟨hS, hreg, hpsd, hne0, hnot_pd⟩
  have hanti : StrictAntiOn (fun γ ↦ groupLassoDofEst X γ w y) (Set.Ioo 0 2) :=
    thm_strictAntiOn_df_glasso_of_orthonormal hortho hw le_rfl
      (fun γ hγ ↦ (hinterval γ hγ).2.1) fun γ hγ ↦
      ⟨0, by rw [(hinterval γ hγ).1]; simp, hw_pos 0, by norm_num [nGroup]⟩
  exact ⟨hortho, hX, hinterval, hanti⟩

/-- Explicit `5 × 4` full-column-rank integer design matrix for the 2-group Theorem 5
counterexample (`G = 2`, `nGroup = ![2, 2]`). -/
def thm5CounterexampleX : Matrix (Fin 5) (GroupIdx ![2, 2]) ℝ :=
  Matrix.of fun i ⟨g, k⟩ ↦
    if g.1 = 0 then (if i.1 = k.1 then 2 else 0) else (if i.1 = k.1 + 2 then 1 else 0)

/-- Genuine 2-group integer design counterexample (`n = 5`, `G = 2`, `nGroup = ![2, 2]`,
`y = ![4, 0, 2, 0, 0]`, `w = ![1, 1]`, `γ = 1`) satisfying all standing hypotheses of Theorem 5
with both groups active (`S = Finset.univ`), `gramMatrix X ≠ 1`, and `activeVec βhat S` not an
eigenvector of `groupPathRStar X 1 w βhat S`, yet `(groupPiPlusGammaDeriv X 1 w y).PosSemidef`
holds (so `groupPiPlusGammaDeriv` is not indefinite). -/
theorem thm5_two_group_indefinite_counterexample :
    let X : Matrix (Fin 5) (GroupIdx ![2, 2]) ℝ := thm5CounterexampleX
    let y : Fin 5 → ℝ := ![4, 0, 2, 0, 0]; let w : Fin 2 → ℝ := ![1, 1]; let γ : ℝ := 1
    let βhat := groupLassoEst X y γ w; let S := groupActiveSet βhat
    Function.Injective X.mulVec ∧ gramMatrix X ≠ 1 ∧ 0 < γ ∧
      (∀ g : Fin 2, 0 < w g) ∧ (∀ g : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) g) ∧
      IsRegularGroupLasso X y γ w ∧ S = Finset.univ ∧
      ¬ (∃ c : ℝ, groupPathRStar X γ w βhat S *ᵥ activeVec βhat S = c • activeVec βhat S) ∧
      (groupPiPlusGammaDeriv X γ w y).PosSemidef ∧
      ¬ (∃ z, z ⬝ᵥ (groupPiPlusGammaDeriv X γ w y *ᵥ z) < 0) := by
  intro X y w γ βhat S; have hk0_0 : 0 < (![2, 2] : Fin 2 → ℕ) 0 := by decide
  have hk0_1 : 0 < (![2, 2] : Fin 2 → ℕ) 1 := by decide
  have hX : Function.Injective X.mulVec := by
    intro u v huv; ext ⟨⟨g_val, hg_lt⟩, ⟨k_val, hk_lt⟩⟩
    have h : ∀ i : Fin 5, (X *ᵥ u) i = (X *ᵥ v) i := congrFun huv
    interval_cases g_val <;> dsimp at hk_lt <;> interval_cases k_val
    · simpa [X, thm5CounterexampleX, Matrix.mulVec, dotProduct, sum_groupIdx_two_two] using h 0
    · simpa [X, thm5CounterexampleX, Matrix.mulVec, dotProduct, sum_groupIdx_two_two] using h 1
    · simpa [X, thm5CounterexampleX, Matrix.mulVec, dotProduct, sum_groupIdx_two_two] using h 2
    · simpa [X, thm5CounterexampleX, Matrix.mulVec, dotProduct, sum_groupIdx_two_two] using h 3
  have hgram_ne : gramMatrix X ≠ 1 := fun h1 ↦ by
    have h00 := congrFun (congrFun h1 ⟨0, ⟨0, hk0_0⟩⟩) ⟨0, ⟨0, hk0_0⟩⟩
    simp [gramMatrix_apply, X, thm5CounterexampleX] at h00; norm_num at h00
  have hw_pos : ∀ g : Fin 2, 0 < w g := fun g ↦ by fin_cases g <;> norm_num [w]
  have hw_nn : ∀ g : Fin 2, 0 ≤ w g := fun g ↦ (hw_pos g).le
  have hn_two : ∀ g : Fin 2, 2 ≤ (![2, 2] : Fin 2 → ℕ) g := fun g ↦ by fin_cases g <;> simp
  let β_cand : GroupIdx ![2, 2] → ℝ := fun ⟨g, k⟩ ↦
    if g.1 = 0 then (if k.1 = 0 then (7 / 4 : ℝ) else 0) else (if k.1 = 0 then 1 else 0)
  let v_full : GroupIdx ![2, 2] → ℝ := fun ⟨g, k⟩ ↦
    if g.1 = 0 then (if k.1 = 0 then (1 / 4 : ℝ) else 0) else (if k.1 = 0 then 1 else 0)
  have hnorm0 : vecNorm (groupSlice β_cand 0) = 7 / 4 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) (by norm_num)).mp ?_; rw [vecNorm_sq, groupSlice_def]
    exact (Fin.sum_univ_two fun k ↦ (β_cand ⟨0, k⟩) ^ 2).trans (by simp [β_cand])
  have hnorm1 : vecNorm (groupSlice β_cand 1) = 1 := by
    refine (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp ?_; rw [vecNorm_sq, groupSlice_def]
    exact (Fin.sum_univ_two fun k ↦ (β_cand ⟨1, k⟩) ^ 2).trans (by simp [β_cand])
  have hslice_ne : ∀ g : Fin 2, groupSlice β_cand g ≠ 0 := fun g h0 ↦ by
    fin_cases g
    · have hc := congrFun h0 ⟨0, hk0_0⟩; rw [groupSlice_apply] at hc; norm_num [β_cand] at hc
    · have hc := congrFun h0 ⟨0, hk0_1⟩; rw [groupSlice_apply] at hc; norm_num [β_cand] at hc
  have hXβ : X *ᵥ β_cand = ![7 / 2, 0, 1, 0, 0] := by
    ext i; (fin_cases i <;>
      simp [X, thm5CounterexampleX, β_cand, Matrix.mulVec, dotProduct, sum_groupIdx_two_two]);
      norm_num
  have hX_vfull : X *ᵥ v_full = ![1 / 2, 0, 1, 0, 0] := by
    ext i; (fin_cases i <;>
      simp [X, thm5CounterexampleX, v_full, Matrix.mulVec, dotProduct, sum_groupIdx_two_two]);
      norm_num
  have hXtX_v : ∀ (g : Fin 2) (k : Fin (![2, 2] g)),
      (Xᵀ *ᵥ (X *ᵥ v_full)) ⟨g, k⟩ = (w g / vecNorm (groupSlice β_cand g)) * β_cand ⟨g, k⟩ := by
    intro ⟨g_val, hg_lt⟩ ⟨k_val, hk_lt⟩; rw [hX_vfull]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_five]
    interval_cases g_val
    · change _ = (w 0 / vecNorm (groupSlice β_cand 0)) * _; rw [hnorm0]
      dsimp at hk_lt; interval_cases k_val <;> simp [X, thm5CounterexampleX, w, β_cand]
    · change _ = (w 1 / vecNorm (groupSlice β_cand 1)) * _; rw [hnorm1]
      dsimp at hk_lt; interval_cases k_val <;> simp [X, thm5CounterexampleX, w, β_cand]
  have hy_sub : y - X *ᵥ β_cand = X *ᵥ v_full := by
    rw [hXβ, hX_vfull]; ext i; fin_cases i <;> norm_num [y]
  have hβ_eq : βhat = β_cand := by
    symm; rw [eq_groupLassoEst_iff_kkt hX zero_le_one hw_nn, isGroupLassoKKT_iff]
    refine ⟨fun g _ ↦ funext fun k ↦ ?_, fun g hg0 ↦ (hslice_ne g hg0).elim⟩
    rw [groupSlice_apply, Pi.smul_apply, groupSlice_apply, smul_eq_mul, hy_sub]
    simpa [γ] using hXtX_v g k
  have hv_slice0 : (fun k ↦ v_full ⟨0, k⟩) = (1 / 7 : ℝ) • groupSlice βhat 0 := by
    rw [hβ_eq]; ext ⟨k_val, hk_lt⟩; rw [Pi.smul_apply, groupSlice_apply, smul_eq_mul]
    dsimp at hk_lt; (interval_cases k_val <;> simp [v_full, β_cand]); norm_num
  have hv_slice1 : (fun k ↦ v_full ⟨1, k⟩) = (1 : ℝ) • groupSlice βhat 1 := by
    rw [hβ_eq]; ext ⟨k_val, hk_lt⟩; rw [Pi.smul_apply, groupSlice_apply, smul_eq_mul]
    dsimp at hk_lt; interval_cases k_val <;> simp [v_full, β_cand]
  obtain ⟨hS_univ, hreg, hrStar_eq⟩ := thm5_active_and_rStar_eq
    hX zero_le_one hw_nn hβ_eq hslice_ne hXtX_v
    (thm5_piBlock_mulVec_zero_two hβ_eq (hslice_ne 0) (1 / 7) hv_slice0
      (thm5_piBlock_mulVec_of_smul 1 hβ_eq (hslice_ne 1) hv_slice1))
  have hnot_eig : ¬ ∃ c : ℝ,
      groupPathRStar X γ w βhat S *ᵥ activeVec βhat S = c • activeVec βhat S := by
    rintro ⟨c, hc⟩; rw [hrStar_eq] at hc
    have hc0 := congrFun hc ⟨⟨0, by rw [hS_univ]; simp⟩, ⟨0, hk0_0⟩⟩
    have hc1 := congrFun hc ⟨⟨1, by rw [hS_univ]; simp⟩, ⟨0, hk0_1⟩⟩
    simp only [v_full, activeVec_apply, Pi.smul_apply, smul_eq_mul, hβ_eq, β_cand] at hc0 hc1
    norm_num at hc0 hc1; linarith
  have hpsd : (groupPiPlusGammaDeriv X γ w y).PosSemidef := by
    have hblk_iff : (groupPiPlusGammaDeriv X γ w y).PosSemidef ↔ _ :=
      thm_matrix_Pi_posSemidef_iff_blockwise (by norm_num : (0 : ℝ) < γ)
        (fun g _ ↦ hw_pos g) (fun g _ ↦ hn_two g)
    rw [hblk_iff]; rintro ⟨⟨g_val, hg_lt⟩, hg⟩; interval_cases g_val
    · refine ⟨1 / 7, ?_, by norm_num [γ]⟩; rw [hrStar_eq]; exact hv_slice0
    · refine ⟨1, ?_, by norm_num [γ]⟩; rw [hrStar_eq]; exact hv_slice1
  have hno_neg : ¬ ∃ z, z ⬝ᵥ (groupPiPlusGammaDeriv X γ w y *ᵥ z) < 0 := fun ⟨z, hz⟩ ↦ by
    linarith [show 0 ≤ z ⬝ᵥ (_ *ᵥ z) by
      simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg z]
  exact ⟨hX, hgram_ne, by norm_num [γ], hw_pos, hn_two, hreg, hS_univ, hnot_eig, hpsd, hno_neg⟩

/-- **Theorem 5 Zero-Weight Boundary Counterexample**: on `n = 5`, `G = 2`, `nGroup = ![2, 2]`,
`X_{0,0} = 2 e_0`, `X_{0,1} = 2 e_1`, `X_{1,0} = e_2`, `X_{1,1} = e_0 + e_3`, `w = ![1, 0]`,
`γ = 1`, and `y = ![5 / 2, 0, 1, -1 / 2, 0]`, both groups are active (`n_g = 2`), `(R_S^\star
β_S)_1 = (0, -1 / 2)` is not collinear with `β̂_1 = (1, 0)`, yet `w_1 = 0` zeros block `1` so
`groupPiPlusGammaDeriv X γ w y` remains positive semidefinite. -/
theorem thm5_zero_weight_counterexample :
    let nGroup : Fin 2 → ℕ := ![2, 2]
    let X : Matrix (Fin 5) (GroupIdx nGroup) ℝ := Matrix.of fun i ⟨g, k⟩ ↦
      if g.1 = 0 then (if i.1 = k.1 then 2 else 0)
      else (if k.1 = 0 then (if i.1 = 2 then 1 else 0)
        else (if i.1 = 0 ∨ i.1 = 3 then 1 else 0))
    let y : Fin 5 → ℝ := ![5 / 2, 0, 1, -1 / 2, 0]
    let w : Fin 2 → ℝ := ![1, 0]; let γ : ℝ := 1
    let βhat := groupLassoEst X y γ w; let S := groupActiveSet βhat
    Function.Injective X.mulVec ∧ (∀ g : Fin 2, 0 ≤ w g) ∧ (∀ g : Fin 2, 2 ≤ nGroup g) ∧
      IsRegularGroupLasso X y γ w ∧ S = Finset.univ ∧
      (¬ ∀ g : S, ∃ c : ℝ,
        (fun k ↦ (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S) ⟨g, k⟩) =
          c • groupSlice βhat g.1 ∧ 0 ≤ 1 + γ * c) ∧
      (groupPiPlusGammaDeriv X γ w y).PosSemidef := by
  intro nGroup X y w γ βhat S
  have hk0_0 : 0 < nGroup 0 := by decide
  have hk1_0 : 1 < nGroup 0 := by decide
  have hk0_1 : 0 < nGroup 1 := by decide
  have hk1_1 : 1 < nGroup 1 := by decide
  have hsum_n : ∀ f : GroupIdx nGroup → ℝ, (∑ idx : GroupIdx nGroup, f idx) =
      f ⟨0, ⟨0, hk0_0⟩⟩ + f ⟨0, ⟨1, hk1_0⟩⟩ + (f ⟨1, ⟨0, hk0_1⟩⟩ + f ⟨1, ⟨1, hk1_1⟩⟩) :=
    fun f ↦ sum_groupIdx_two_two f
  have hX : Function.Injective X.mulVec := fun u v huv ↦ by
    have h : ∀ i : Fin 5, (X *ᵥ u) i = (X *ᵥ v) i := congrFun huv
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp_rw [Matrix.mulVec, dotProduct, hsum_n, X] at h0 h1 h2 h3
    dsimp [nGroup] at h0 h1 h2 h3; norm_num at h0 h1 h2 h3
    have hu11 : u ⟨1, ⟨1, hk1_1⟩⟩ = v ⟨1, ⟨1, hk1_1⟩⟩ := h3
    have hu00 : u ⟨0, ⟨0, hk0_0⟩⟩ = v ⟨0, ⟨0, hk0_0⟩⟩ := by
      have h0' : 2 * u ⟨0, ⟨0, hk0_0⟩⟩ + u ⟨1, ⟨1, hk1_1⟩⟩ =
          2 * v ⟨0, ⟨0, hk0_0⟩⟩ + v ⟨1, ⟨1, hk1_1⟩⟩ := h0
      linarith
    have hu01 : u ⟨0, ⟨1, hk1_0⟩⟩ = v ⟨0, ⟨1, hk1_0⟩⟩ := h1
    have hu10 : u ⟨1, ⟨0, hk0_1⟩⟩ = v ⟨1, ⟨0, hk0_1⟩⟩ := h2
    ext ⟨⟨gv, hgv⟩, ⟨kv, hkv⟩⟩
    interval_cases gv <;> (change kv < 2 at hkv; interval_cases kv) <;> assumption
  have hw_nn : ∀ g : Fin 2, 0 ≤ w g := fun g ↦ by fin_cases g <;> norm_num [w]
  have hn_two : ∀ g : Fin 2, 2 ≤ nGroup g := fun g ↦ by fin_cases g <;> simp [nGroup]
  let β_cand : GroupIdx nGroup → ℝ := fun ⟨_, k⟩ ↦ if k.1 = 0 then 1 else 0
  let v_full : GroupIdx nGroup → ℝ := fun ⟨g, k⟩ ↦
    if g.1 = 0 then (if k.1 = 0 then (1 / 2 : ℝ) else 0)
    else (if k.1 = 0 then 0 else (-1 / 2 : ℝ))
  have hnorm : ∀ g : Fin 2, vecNorm (groupSlice β_cand g) = 1 := fun g ↦
    (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by
      rw [vecNorm_sq, groupSlice_def]; fin_cases g
      · change (∑ k : Fin 2, (β_cand ⟨0, k⟩) ^ 2) = 1 ^ 2
        rw [Fin.sum_univ_two]; simp [β_cand]
      · change (∑ k : Fin 2, (β_cand ⟨1, k⟩) ^ 2) = 1 ^ 2
        rw [Fin.sum_univ_two]; simp [β_cand])
  have hslice_ne : ∀ g : Fin 2, groupSlice β_cand g ≠ 0 := fun g h0 ↦ by
    fin_cases g
    · have hc := congrFun h0 ⟨0, hk0_0⟩; rw [groupSlice_apply] at hc; simp [β_cand] at hc
    · have hc := congrFun h0 ⟨0, hk0_1⟩; rw [groupSlice_apply] at hc; simp [β_cand] at hc
  have hXβ : X *ᵥ β_cand = ![2, 0, 1, 0, 0] := by
    ext i; rw [Matrix.mulVec, dotProduct, hsum_n]; fin_cases i <;> simp [X, β_cand]
  have hX_vfull : X *ᵥ v_full = ![1 / 2, 0, 0, -1 / 2, 0] := by
    ext i; rw [Matrix.mulVec, dotProduct, hsum_n]; fin_cases i <;> simp [X, v_full]; norm_num
  have hXtX_v : ∀ (g : Fin 2) (k : Fin (nGroup g)),
      (Xᵀ *ᵥ (X *ᵥ v_full)) ⟨g, k⟩ = (w g / vecNorm (groupSlice β_cand g)) * β_cand ⟨g, k⟩ := by
    intro ⟨gv, hgv⟩ ⟨kv, hkv⟩; rw [hX_vfull]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_five]
    interval_cases gv
    · change _ = (w 0 / vecNorm (groupSlice β_cand 0)) * _; rw [hnorm 0]
      change kv < 2 at hkv; interval_cases kv <;> norm_num [X, w, β_cand]
    · change _ = (w 1 / vecNorm (groupSlice β_cand 1)) * _; rw [hnorm 1]
      change kv < 2 at hkv; interval_cases kv <;> norm_num [X, w, β_cand]
  have hy_sub : y - X *ᵥ β_cand = X *ᵥ v_full := by
    rw [hXβ, hX_vfull]; ext i; fin_cases i <;> norm_num [y]
  have hβ_eq : βhat = β_cand := by
    symm; rw [eq_groupLassoEst_iff_kkt hX zero_le_one hw_nn, isGroupLassoKKT_iff]
    refine ⟨fun g _ ↦ funext fun k ↦ ?_, fun g hg0 ↦ (hslice_ne g hg0).elim⟩
    rw [groupSlice_apply, Pi.smul_apply, groupSlice_apply, smul_eq_mul, hy_sub]
    simpa [γ] using hXtX_v g k
  have hv_slice0 : (fun k ↦ v_full ⟨0, k⟩) = (1 / 2 : ℝ) • groupSlice βhat 0 := by
    rw [hβ_eq]; ext ⟨kv, hkv⟩; rw [Pi.smul_apply, groupSlice_apply, smul_eq_mul]
    change kv < 2 at hkv; interval_cases kv <;> norm_num [v_full, β_cand]
  obtain ⟨hS_univ, hreg, hrStar_eq⟩ := thm5_active_and_rStar_eq
    hX zero_le_one hw_nn hβ_eq hslice_ne hXtX_v
    (thm5_piBlock_mulVec_zero_two hβ_eq (hslice_ne 0) (1 / 2) hv_slice0 (by
      ext k; simp [groupPiBlock_apply, Matrix.mulVec, dotProduct, w]))
  have hS : S = Finset.univ := hS_univ
  have hnot_blk : ¬ ∀ g : S, ∃ c : ℝ,
      (fun k ↦ (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S) ⟨g, k⟩) =
        c • groupSlice βhat g.1 ∧ 0 ≤ 1 + γ * c := fun hall ↦ by
    obtain ⟨c, hc, _⟩ := hall ⟨1, by rw [hS]; simp⟩
    rw [hrStar_eq, hβ_eq] at hc
    have h0 := congrFun hc ⟨1, hk1_1⟩
    simp [v_full, groupSlice_apply, β_cand] at h0
  have hpsd : (groupPiPlusGammaDeriv X γ w y).PosSemidef := by
    rw [groupPiPlusGammaDeriv_def]; dsimp only
    rw [posSemidef_blockDiagonal'_iff (fun g ↦ isSymm_groupPiPlusGammaDerivBlock _ _ _ _)]
    rintro ⟨⟨gv, hgv⟩, hgm⟩; interval_cases gv
    · have hgm0 : (0 : Fin 2) ∈ S := hgm
      change (groupPiPlusGammaDerivBlock γ (w 0) (groupSlice βhat 0) fun k ↦
          (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S) ⟨⟨0, hgm0⟩, k⟩).PosSemidef
      have hv0 : (fun k ↦ (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S)
          ⟨⟨0, hgm0⟩, k⟩) = (1 / 2 : ℝ) • groupSlice βhat 0 := by rw [hrStar_eq]; exact hv_slice0
      rw [hv0, groupPiPlusGammaDerivBlock_smul_right γ (w 0) (1 / 2)
        (mem_groupActiveSet_iff.mp hgm0)]
      exact (posSemidef_groupPiBlock (hw_nn 0) (mem_groupActiveSet_iff.mp hgm0)).smul
        (by norm_num [γ])
    · change (groupPiPlusGammaDerivBlock γ (w 1) (groupSlice βhat 1) fun k ↦
          (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S) ⟨⟨1, hgm⟩, k⟩).PosSemidef
      have hblk0 : groupPiPlusGammaDerivBlock γ (w 1) (groupSlice βhat 1)
          (fun k ↦ (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S) ⟨⟨1, hgm⟩, k⟩) = 0 := by
        ext i j; simp [w, groupPiPlusGammaDerivBlock_def, rankTwoPerturbMatrix_apply]
      rw [hblk0]; exact PosSemidef.zero
  exact ⟨hX, hw_nn, hn_two, hreg, hS_univ, hnot_blk, hpsd⟩

/-- **Theorem 5 Singleton-Group Boundary Counterexample**: on `n = 4`, `G = 2`, `nGroup = ![2, 1]`,
`X_{0,0} = e_0`, `X_{0,1} = e_1`, `X_{1,0} = e_0 + e_2`, `w = ![2, 1]` (`w > 0`), `γ = 2`, and
`y = ![6, 0, -1, 0]`, both groups are active, `c_0 = 3` and `c_1 = -1` (so `activeVec βhat S` is
not an eigenvector and `1 + γ * c_1 = -1 < 0`), yet `n_1 = 1` makes block `1` vanish identically so
`groupPiPlusGammaDeriv X γ w y` remains positive semidefinite. -/
theorem thm5_singleton_group_counterexample :
    let nGroup : Fin 2 → ℕ := ![2, 1]
    let X : Matrix (Fin 4) (GroupIdx nGroup) ℝ := Matrix.of fun i ⟨g, k⟩ ↦
      if g.1 = 0 then (if i.1 = k.1 then 1 else 0)
      else (if i.1 = 0 ∨ i.1 = 2 then 1 else 0)
    let y : Fin 4 → ℝ := ![6, 0, -1, 0]; let w : Fin 2 → ℝ := ![2, 1]; let γ : ℝ := 2
    let βhat := groupLassoEst X y γ w; let S := groupActiveSet βhat
    Function.Injective X.mulVec ∧ (∀ g : Fin 2, 0 < w g) ∧ IsRegularGroupLasso X y γ w ∧
      S = Finset.univ ∧
      (¬ ∃ c : ℝ, groupPathRStar X γ w βhat S *ᵥ activeVec βhat S = c • activeVec βhat S) ∧
      (¬ ∀ g : S, ∃ c : ℝ,
        (fun k ↦ (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S) ⟨g, k⟩) =
          c • groupSlice βhat g.1 ∧ 0 ≤ 1 + γ * c) ∧
      (groupPiPlusGammaDeriv X γ w y).PosSemidef := by
  intro nGroup X y w γ βhat S
  have hk0_0 : 0 < nGroup 0 := by decide
  have hk1_0 : 1 < nGroup 0 := by decide
  have hk0_1 : 0 < nGroup 1 := by decide
  have hsum_n : ∀ f : GroupIdx nGroup → ℝ, (∑ idx : GroupIdx nGroup, f idx) =
      f ⟨0, ⟨0, hk0_0⟩⟩ + f ⟨0, ⟨1, hk1_0⟩⟩ + f ⟨1, ⟨0, hk0_1⟩⟩ :=
    fun f ↦ sum_groupIdx_two_one f
  have hX : Function.Injective X.mulVec := fun u v huv ↦ by
    have h : ∀ i : Fin 4, (X *ᵥ u) i = (X *ᵥ v) i := congrFun huv
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    simp_rw [Matrix.mulVec, dotProduct, hsum_n, X] at h0 h1 h2
    dsimp [nGroup] at h0 h1 h2; norm_num at h0 h1 h2
    have hu10 : u ⟨1, ⟨0, hk0_1⟩⟩ = v ⟨1, ⟨0, hk0_1⟩⟩ := h2
    have hu00 : u ⟨0, ⟨0, hk0_0⟩⟩ = v ⟨0, ⟨0, hk0_0⟩⟩ := by
      have h0' : u ⟨0, ⟨0, hk0_0⟩⟩ + u ⟨1, ⟨0, hk0_1⟩⟩ =
          v ⟨0, ⟨0, hk0_0⟩⟩ + v ⟨1, ⟨0, hk0_1⟩⟩ := h0
      linarith
    have hu01 : u ⟨0, ⟨1, hk1_0⟩⟩ = v ⟨0, ⟨1, hk1_0⟩⟩ := h1
    ext ⟨⟨gv, hgv⟩, ⟨kv, hkv⟩⟩
    interval_cases gv
    · change kv < 2 at hkv; interval_cases kv <;> assumption
    · change kv < 1 at hkv; interval_cases kv; assumption
  have hw_pos : ∀ g : Fin 2, 0 < w g := fun g ↦ by fin_cases g <;> norm_num [w]
  have hw_nn : ∀ g : Fin 2, 0 ≤ w g := fun g ↦ (hw_pos g).le
  let β_cand : GroupIdx nGroup → ℝ := fun ⟨_, k⟩ ↦ if k.1 = 0 then 1 else 0
  let v_full : GroupIdx nGroup → ℝ := fun ⟨g, k⟩ ↦
    if g.1 = 0 then (if k.1 = 0 then 3 else 0) else -1
  have hnorm : ∀ g : Fin 2, vecNorm (groupSlice β_cand g) = 1 := fun g ↦
    (sq_eq_sq₀ (vecNorm_nonneg _) zero_le_one).mp (by
      rw [vecNorm_sq, groupSlice_def]; fin_cases g
      · change (∑ k : Fin 2, (β_cand ⟨0, k⟩) ^ 2) = 1 ^ 2
        rw [Fin.sum_univ_two]; simp [β_cand]
      · change (∑ k : Fin 1, (β_cand ⟨1, k⟩) ^ 2) = 1 ^ 2
        rw [Fin.sum_univ_one]; simp [β_cand])
  have hslice_ne : ∀ g : Fin 2, groupSlice β_cand g ≠ 0 := fun g h0 ↦ by
    fin_cases g
    · have hc := congrFun h0 ⟨0, hk0_0⟩; rw [groupSlice_apply] at hc; simp [β_cand] at hc
    · have hc := congrFun h0 ⟨0, hk0_1⟩; rw [groupSlice_apply] at hc; simp [β_cand] at hc
  have hXβ : X *ᵥ β_cand = ![2, 0, 1, 0] := by
    ext i; rw [Matrix.mulVec, dotProduct, hsum_n]; fin_cases i <;> simp [X, β_cand]; norm_num
  have hX_vfull : X *ᵥ v_full = ![2, 0, -1, 0] := by
    ext i; rw [Matrix.mulVec, dotProduct, hsum_n]; fin_cases i <;> simp [X, v_full]; norm_num
  have hXtX_v : ∀ (g : Fin 2) (k : Fin (nGroup g)),
      (Xᵀ *ᵥ (X *ᵥ v_full)) ⟨g, k⟩ = (w g / vecNorm (groupSlice β_cand g)) * β_cand ⟨g, k⟩ := by
    intro ⟨gv, hgv⟩ ⟨kv, hkv⟩; rw [hX_vfull]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_four]
    interval_cases gv
    · change _ = (w 0 / vecNorm (groupSlice β_cand 0)) * _; rw [hnorm 0]
      change kv < 2 at hkv; interval_cases kv <;> norm_num [X, w, β_cand]
    · change _ = (w 1 / vecNorm (groupSlice β_cand 1)) * _; rw [hnorm 1]
      change kv < 1 at hkv; interval_cases kv; norm_num [X, w, β_cand]
  have hy_sub : y - X *ᵥ β_cand = (2 : ℝ) • (X *ᵥ v_full) := by
    rw [hXβ, hX_vfull]; ext i; fin_cases i <;> norm_num [y]
  have hβ_eq : βhat = β_cand := by
    symm; rw [eq_groupLassoEst_iff_kkt hX (by norm_num [γ]) hw_nn, isGroupLassoKKT_iff]
    refine ⟨fun g _ ↦ funext fun k ↦ ?_, fun g hg0 ↦ (hslice_ne g hg0).elim⟩
    rw [groupSlice_apply, Pi.smul_apply, groupSlice_apply, smul_eq_mul, hy_sub,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hXtX_v g k]
    dsimp [γ]; ring
  have hv_slice0 : (fun k ↦ v_full ⟨0, k⟩) = (3 : ℝ) • groupSlice βhat 0 := by
    rw [hβ_eq]; ext ⟨kv, hkv⟩; rw [Pi.smul_apply, groupSlice_apply, smul_eq_mul]
    change kv < 2 at hkv; interval_cases kv <;> norm_num [v_full, β_cand]
  have hv_slice1 : (fun k ↦ v_full ⟨1, k⟩) = (-1 : ℝ) • groupSlice βhat 1 := by
    rw [hβ_eq]; ext ⟨kv, hkv⟩; rw [Pi.smul_apply, groupSlice_apply, smul_eq_mul]
    change kv < 1 at hkv; interval_cases kv; norm_num [v_full, β_cand]
  obtain ⟨hS_univ, hreg, hrStar_eq⟩ := thm5_active_and_rStar_eq
    hX (by norm_num [γ]) hw_nn hβ_eq hslice_ne hXtX_v
    (thm5_piBlock_mulVec_zero_two hβ_eq (hslice_ne 0) 3 hv_slice0
      (thm5_piBlock_mulVec_of_smul 1 hβ_eq (hslice_ne 1) hv_slice1))
  have hS : S = Finset.univ := hS_univ
  have hnot_eig : ¬ ∃ c : ℝ,
      groupPathRStar X γ w βhat S *ᵥ activeVec βhat S = c • activeVec βhat S := by
    rintro ⟨c, hc⟩; rw [hrStar_eq] at hc
    have hc0 := congrFun hc ⟨⟨0, by rw [hS_univ]; simp⟩, ⟨0, hk0_0⟩⟩
    have hc1 := congrFun hc ⟨⟨1, by rw [hS_univ]; simp⟩, ⟨0, hk0_1⟩⟩
    simp only [v_full, activeVec_apply, Pi.smul_apply, smul_eq_mul, hβ_eq, β_cand] at hc0 hc1
    norm_num at hc0 hc1; linarith
  have hnot_blk : ¬ ∀ g : S, ∃ c : ℝ,
      (fun k ↦ (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S) ⟨g, k⟩) =
        c • groupSlice βhat g.1 ∧ 0 ≤ 1 + γ * c := fun hall ↦ by
    obtain ⟨c, hc, hc_nn⟩ := hall ⟨1, by rw [hS]; simp⟩
    rw [hrStar_eq, hβ_eq] at hc
    have hc0 := congrFun hc ⟨0, hk0_1⟩
    simp [v_full, groupSlice_apply, β_cand] at hc0
    linarith [show c = -1 from hc0.symm]
  have hpsd : (groupPiPlusGammaDeriv X γ w y).PosSemidef := by
    rw [groupPiPlusGammaDeriv_def]; dsimp only
    rw [posSemidef_blockDiagonal'_iff (fun g ↦ isSymm_groupPiPlusGammaDerivBlock _ _ _ _)]
    rintro ⟨⟨gv, hgv⟩, hgm⟩; interval_cases gv
    · have hgm0 : (0 : Fin 2) ∈ S := hgm
      change (groupPiPlusGammaDerivBlock γ (w 0) (groupSlice βhat 0) fun k ↦
          (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S) ⟨⟨0, hgm0⟩, k⟩).PosSemidef
      have hv0 : (fun k ↦ (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S)
          ⟨⟨0, hgm0⟩, k⟩) = (3 : ℝ) • groupSlice βhat 0 := by rw [hrStar_eq]; exact hv_slice0
      rw [hv0, groupPiPlusGammaDerivBlock_smul_right γ (w 0) 3 (mem_groupActiveSet_iff.mp hgm0)]
      exact (posSemidef_groupPiBlock (hw_nn 0) (mem_groupActiveSet_iff.mp hgm0)).smul
        (by norm_num [γ])
    · have hgm1 : (1 : Fin 2) ∈ S := hgm
      change (groupPiPlusGammaDerivBlock γ (w 1) (groupSlice βhat 1) fun k ↦
          (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S) ⟨⟨1, hgm1⟩, k⟩).PosSemidef
      have hblk0 : groupPiPlusGammaDerivBlock γ (w 1) (groupSlice βhat 1)
          (fun k ↦ (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S) ⟨⟨1, hgm1⟩, k⟩) = 0 := by
        have h1 : groupPiPlusGammaDerivBlock γ (w 1) (groupSlice βhat 1)
            ((-1 : ℝ) • groupSlice βhat 1) =
            (1 + γ * (-1 : ℝ)) • groupPiBlock (w 1) (groupSlice βhat 1) :=
          groupPiPlusGammaDerivBlock_smul_right γ (w 1) (-1) (mem_groupActiveSet_iff.mp hgm1)
        have hv1 : (fun k ↦ (groupPathRStar X γ w βhat S *ᵥ activeVec βhat S)
            ⟨⟨1, hgm1⟩, k⟩) = (-1 : ℝ) • groupSlice βhat 1 := by
          rw [hrStar_eq]; exact hv_slice1
        rw [hv1, h1]
        have hpi0 : groupPiBlock (w 1) (groupSlice βhat 1) = 0 := by
          ext i j
          have hi1 : i.1 < 1 := i.2
          have hj1 : j.1 < 1 := j.2
          have hi0 : i.1 = 0 := by omega
          have hj0 : j.1 = 0 := by omega
          have hij : i = j := Fin.ext (by omega)
          rw [groupPiBlock_apply, hβ_eq, hnorm 1]
          simp only [hij, ↓reduceIte, groupSlice_apply, β_cand, hj0]
          norm_num
        rw [hpi0, smul_zero]
      rw [hblk0]; exact PosSemidef.zero
  exact ⟨hX, hw_pos, hreg, hS_univ, hnot_eig, hnot_blk, hpsd⟩

end Counterexamples

end Papers.arxiv_2511_21595
