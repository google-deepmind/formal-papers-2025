module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Bergamaschi, Sara Venturini,
   Francesco Tudisco, Francesco Rinaldi, "An Efficient Network-aware Direct Search Method for
   Influence Maximization", arXiv:2508.12164 (v2), https://arxiv.org/abs/2508.12164. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12164.Formulation
public import Papers.arxiv_2508_12164.GIPModel
public import PaperLib.Analysis.Complex.UnitDiskStability
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-!
# Customized Direct Search (CDS) Method and Katz Centrality

Formalization of Section 3.3 and Algorithm 2 of
Bergamaschi, Venturini, Tudisco, and Rinaldi, *An Efficient Network-aware Direct Search Method for
Influence Maximization* (arXiv:2508.12164v2), using standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `katzCentrality`, `katzCentrality_def`, `katzCentrality_apply`,
  `isSchurStable_smul_of_rowSum_lt_one`, `katzCentrality_fixedPoint`, `katzCentrality_hasSum`,
  `katzCentrality_nonneg`: Katz centrality `([I - (1 - \gamma) W]^{-1} - I) \mathbf{1}`,
  row-sum Schur stability criterion, fixed-point equation, Neumann series, and nonnegativity.
* `IsKatzTopB`, `isKatzTopB_def`, `isKatzTopB_iff`, `exists_isKatzTopB`,
  `literalAlg2_katzEquality_unsatisfiable`: top-`B` Katz initialization predicate, existence for
  `B ≤ |V|`, and counterexample witness showing the literal line-276 equality is unsatisfiable on
  `path3Graph`.
* `pickImproving`, `pickImproving_def`, `pickImproving_spec`, `pickImproving_lt_of_nonneg`,
  `pickImproving_none_iff`: SEARCH/POLL trial-point selection with sufficient and simple
  improvement.
* `cdsStep`, `cdsStep_def`, `cdsTrace`, `cdsOutput`, `cdsOutput_def`, `cds_converges_dLocalMax`,
  `cds_gip_converges_dLocalMax`: Algorithm 2 (CDS) transition, well-founded trajectory and output,
  finite-time convergence to a `d`-local maximum, and GIP instantiation from a Katz top-`B` seed.

## Source correspondence

* Source: `main_arxiv.tex` (arXiv:2508.12164v2), Section 3.3
  (`\label{section:cds}`, lines 257–282) and Algorithm 2 (`\label{cds}`, lines 273–282).
* Line 276 (Initialization): `katzCentrality`, `isSchurStable_smul_of_rowSum_lt_one`,
  `katzCentrality_fixedPoint`, `katzCentrality_hasSum`, `katzCentrality_nonneg`, `IsKatzTopB`,
  `exists_isKatzTopB`.
* Lines 277–279 (SEARCH, POLL, Termination check): `pickImproving`, `cdsStep`, `cdsTrace`,
  `cdsOutput`, `cds_converges_dLocalMax`, `cds_gip_converges_dLocalMax`.

## Formalization notes

Algorithm 2 Step 1 (line 276) writes `h_{i,0} c_i = h_{j,0} c_j, \forall i \notin A, j \in A` for
selecting the initial seed set `A` of size `B`. This is a typographical error for the top-`B`
inequality `h_{i,0} c_i ≤ h_{j,0} c_j` (`IsKatzTopB`): on `path3Graph` with uniform edge weight
`1 / 4`, `\gamma = 1 / 2`, `h₀ = 1`, and `B = 1`, `c = (5 / 31, 9 / 31, 5 / 31)` so `{1}`
satisfies `IsKatzTopB` while no `A ∈ \Omega^1` satisfies the literal equality
(`literalAlg2_katzEquality_unsatisfiable`).
-/

public section

namespace Papers.arxiv_2508_12164

open Filter Finset
open scoped Matrix Topology

section KatzCentrality

/-- Katz centrality vector `c = ([I - (1 - \gamma) W]^{-1} - I) \mathbf{1}` from Algorithm 2
(line 276). -/
noncomputable def katzCentrality {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (γ : ℝ) : V → ℝ :=
  (((1 : Matrix V V ℝ) - (1 - γ) • Matrix.of W)⁻¹ - 1) *ᵥ (fun _ ↦ 1)

/-- Unapplied definitional equality for `katzCentrality`. -/
theorem katzCentrality_def {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (γ : ℝ) :
    katzCentrality W γ =
      (((1 : Matrix V V ℝ) - (1 - γ) • Matrix.of W)⁻¹ - 1) *ᵥ (fun _ ↦ 1) := by rfl

/-- Pointwise evaluation rule for `katzCentrality`. -/
@[simp]
theorem katzCentrality_apply {V : Type*} [Fintype V] [DecidableEq V]
    (W : V → V → ℝ) (γ : ℝ) (i : V) :
    katzCentrality W γ i =
      ((((1 : Matrix V V ℝ) - (1 - γ) • Matrix.of W)⁻¹ - 1) *ᵥ (fun _ ↦ 1)) i := by rfl

/-- Row-sum criterion for Schur stability: if `∀ i, |1 - \gamma| * \sum_j |W i j| < 1`, then
`(1 - \gamma) • Matrix.of W` has all complex eigenvalues inside the open unit disk and is
therefore Schur stable. -/
theorem isSchurStable_smul_of_rowSum_lt_one {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {γ : ℝ} (h : ∀ i : V, |1 - γ| * (∑ j : V, |W i j|) < 1) :
    ((1 - γ) • Matrix.of W).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
  intro z v hv hmul
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  obtain ⟨i, _, himax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun j ↦ ‖v j‖) ⟨k, Finset.mem_univ k⟩
  have hvi_pos : 0 < ‖v i‖ := (norm_pos_iff.mpr hk).trans_le (himax k (Finset.mem_univ k))
  have hi_eq : ∑ j : V, ((1 - γ : ℝ) : ℂ) * ((W i j : ℝ) : ℂ) * v j = z * v i := by
    simpa [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
      using congrFun hmul i
  have hnorm_lhs : ‖z‖ * ‖v i‖ = ‖((1 - γ : ℝ) : ℂ)‖ * ‖∑ j : V, ((W i j : ℝ) : ℂ) * v j‖ := by
    have hfac : ∑ j : V, ((1 - γ : ℝ) : ℂ) * ((W i j : ℝ) : ℂ) * v j =
        ((1 - γ : ℝ) : ℂ) * ∑ j : V, ((W i j : ℝ) : ℂ) * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [← norm_mul, ← hi_eq, hfac, norm_mul]
  have hbound : ‖z‖ * ‖v i‖ ≤ (|1 - γ| * ∑ j : V, |W i j|) * ‖v i‖ := by
    rw [hnorm_lhs, Complex.norm_real, Real.norm_eq_abs]
    calc |1 - γ| * ‖∑ j : V, ((W i j : ℝ) : ℂ) * v j‖
        ≤ |1 - γ| * ∑ j : V, ‖((W i j : ℝ) : ℂ) * v j‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (abs_nonneg _)
      _ = |1 - γ| * ∑ j : V, |W i j| * ‖v j‖ := by
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ |1 - γ| * ∑ j : V, |W i j| * ‖v i‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (himax j (Finset.mem_univ j)) (abs_nonneg _)) (abs_nonneg _)
      _ = (|1 - γ| * ∑ j : V, |W i j|) * ‖v i‖ := by rw [← Finset.sum_mul, mul_assoc]
  exact lt_of_mul_lt_mul_right
    (hbound.trans_lt (mul_lt_mul_of_pos_right (h i) hvi_pos)) hvi_pos.le

/-- When `(1 - \gamma) • Matrix.of W` is Schur stable, `c = katzCentrality W \gamma` satisfies
`(I - (1 - \gamma) W) *ᵥ (c + 1) = \mathbf{1}` and `c = (1 - \gamma) W *ᵥ (c + 1)`. -/
theorem katzCentrality_fixedPoint {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {γ : ℝ} (hSchur : ((1 - γ) • Matrix.of W).IsSchurStable) :
    ((1 : Matrix V V ℝ) - (1 - γ) • Matrix.of W) *ᵥ (katzCentrality W γ + 1) = (fun _ ↦ 1) ∧
      katzCentrality W γ = ((1 - γ) • Matrix.of W) *ᵥ (katzCentrality W γ + 1) := by
  let A : Matrix V V ℝ := (1 - γ) • Matrix.of W
  have hdet : IsUnit ((1 : Matrix V V ℝ) - A).det :=
    isUnit_iff_ne_zero.mpr hSchur.det_one_sub_ne_zero
  have hplus : katzCentrality W γ + 1 = ((1 : Matrix V V ℝ) - A)⁻¹ *ᵥ (fun _ ↦ 1) := by
    rw [katzCentrality_def]
    change (((1 : Matrix V V ℝ) - A)⁻¹ - 1) *ᵥ (fun _ ↦ 1) + (fun _ ↦ 1) =
      ((1 : Matrix V V ℝ) - A)⁻¹ *ᵥ (fun _ ↦ 1)
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_add_cancel]
  have hfixed : ((1 : Matrix V V ℝ) - A) *ᵥ (katzCentrality W γ + 1) = (fun _ ↦ 1) := by
    rw [hplus, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  refine ⟨hfixed, ?_⟩
  have hsub : (katzCentrality W γ + 1) - A *ᵥ (katzCentrality W γ + 1) = (fun _ ↦ 1) := by
    simpa [Matrix.sub_mulVec, Matrix.one_mulVec] using hfixed
  ext i; have hi := congrFun hsub i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply] at hi; linarith

private lemma hasSum_fun_iff {ι α β : Type*} [AddCommMonoid β] [TopologicalSpace β]
    {f : ι → α → β} {g : α → β} : HasSum f g ↔ ∀ a, HasSum (fun i ↦ f i a) (g a) := by
  simp only [HasSum, tendsto_pi_nhds, Finset.sum_apply]

/-- Neumann series expansion for `katzCentrality W \gamma`:
`\sum_{k=0}^\infty ((1 - \gamma) • Matrix.of W) ^ (k + 1) *ᵥ \mathbf{1} = katzCentrality W \gamma`
whenever `(1 - \gamma) • Matrix.of W` is Schur stable. -/
theorem katzCentrality_hasSum {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {γ : ℝ} (hSchur : ((1 - γ) • Matrix.of W).IsSchurStable) :
    HasSum (fun k : ℕ ↦ (((1 - γ) • Matrix.of W) ^ (k + 1)) *ᵥ (fun _ ↦ 1))
      (katzCentrality W γ) := by
  let A : Matrix V V ℝ := (1 - γ) • Matrix.of W
  have hshift : HasSum (fun k : ℕ ↦ A ^ (k + 1)) ((1 - A)⁻¹ - 1) := by
    simpa only [Finset.sum_range_one, pow_zero] using
      (hasSum_nat_add_iff' 1).mpr hSchur.hasSum_pow_inv_one_sub
  rw [katzCentrality_def, hasSum_fun_iff]; intro i
  have hcoord : ∀ j : V, HasSum (fun k : ℕ ↦ (A ^ (k + 1)) i j) (((1 - A)⁻¹ - 1) i j) :=
    fun j ↦ (hasSum_fun_iff.mp ((hasSum_fun_iff.mp hshift) i)) j
  simpa only [Matrix.mulVec, dotProduct, mul_one, Matrix.sub_apply] using
    hasSum_sum fun j _ ↦ hcoord j

/-- Entrywise nonnegativity of `katzCentrality W \gamma` when `W ≥ 0`, `\gamma ≤ 1`, and
`(1 - \gamma) • Matrix.of W` is Schur stable. -/
theorem katzCentrality_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    {W : V → V → ℝ} {γ : ℝ} (hSchur : ((1 - γ) • Matrix.of W).IsSchurStable)
    (hγ : γ ≤ 1) (hW : ∀ i j, 0 ≤ W i j) (i : V) : 0 ≤ katzCentrality W γ i := by
  let A : Matrix V V ℝ := (1 - γ) • Matrix.of W
  have hA_nn : ∀ a b : V, 0 ≤ A a b := fun a b ↦ mul_nonneg (sub_nonneg.mpr hγ) (hW a b)
  have hpow_nn : ∀ (k : ℕ) (a b : V), 0 ≤ (A ^ k) a b := fun k ↦ by
    induction k with
    | zero => intro a b; by_cases hab : a = b <;> simp [hab]
    | succ m ih =>
      intro a b; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun c _ ↦ mul_nonneg (ih a c) (hA_nn c b)
  have hsum : HasSum (fun k : ℕ ↦ ((A ^ (k + 1)) *ᵥ (fun _ ↦ 1)) i) (katzCentrality W γ i) :=
    (hasSum_fun_iff.mp (katzCentrality_hasSum hSchur)) i
  rw [← hsum.tsum_eq]
  exact tsum_nonneg fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, mul_one]
    exact Finset.sum_nonneg fun j _ ↦ hpow_nn (k + 1) i j

end KatzCentrality

section KatzTopB

/-- Top-`B` Katz initialization condition (repaired Algorithm 2 Step 1, line 276):
`A ∈ \Omega^B` and every excluded vertex `i ∉ A` has score `h₀ i * c i ≤ h₀ j * c j` for every
selected vertex `j ∈ A`. -/
def IsKatzTopB {V : Type*} [Fintype V] (h₀ c : V → ℝ) (B : ℕ) (A : Finset V) : Prop :=
  A ∈ omegaB V B ∧ ∀ i ∉ A, ∀ j ∈ A, h₀ i * c i ≤ h₀ j * c j

/-- Definitional characterization of `IsKatzTopB`. -/
theorem isKatzTopB_def {V : Type*} [Fintype V] (h₀ c : V → ℝ) (B : ℕ) (A : Finset V) :
    IsKatzTopB h₀ c B A ↔ A ∈ omegaB V B ∧ ∀ i ∉ A, ∀ j ∈ A, h₀ i * c i ≤ h₀ j * c j := Iff.rfl

/-- Simp characterization of `IsKatzTopB`. -/
@[simp]
theorem isKatzTopB_iff {V : Type*} [Fintype V] {h₀ c : V → ℝ} {B : ℕ} {A : Finset V} :
    IsKatzTopB h₀ c B A ↔ A ∈ omegaB V B ∧ ∀ i ∉ A, ∀ j ∈ A, h₀ i * c i ≤ h₀ j * c j := Iff.rfl

/-- For every budget `B ≤ |V|`, there exists a top-`B` Katz seed set `A ∈ \Omega^B`. -/
theorem exists_isKatzTopB {V : Type*} [Fintype V] (h₀ c : V → ℝ) {B : ℕ}
    (hB : B ≤ Fintype.card V) : ∃ A : Finset V, IsKatzTopB h₀ c B A := by
  classical
  induction B with
  | zero =>
    exact ⟨∅, mem_omegaB_iff.mpr rfl, fun _ _ j hj ↦ False.elim (Finset.notMem_empty j hj)⟩
  | succ m ih =>
    obtain ⟨A, hA_mem, hA_top⟩ := ih (Nat.le_of_succ_le hB)
    have hA_card : A.card = m := mem_omegaB_iff.mp hA_mem
    have hcomp_card : 0 < (Finset.univ \ A).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, hA_card]; omega
    obtain ⟨mStar, hmStar_mem, hmStar_max⟩ :=
      Finset.exists_max_image (Finset.univ \ A) (fun x ↦ h₀ x * c x)
        (Finset.card_pos.mp hcomp_card)
    have hmStar_notMem : mStar ∉ A := (Finset.mem_sdiff.mp hmStar_mem).2
    refine ⟨insert mStar A, mem_omegaB_iff.mpr ?_, fun i hi j hj ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hmStar_notMem, hA_card]
    · have hiA : i ∉ A := fun hmem ↦ hi (Finset.mem_insert_of_mem hmem)
      rcases Finset.mem_insert.mp hj with rfl | hjA
      · exact hmStar_max i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hiA⟩)
      · exact hA_top i hiA j hjA

/-- Counterexample witness for the literal equality in Algorithm 2 Step 1 (line 276): on
`path3Graph` with uniform edge weight `1 / 4`, `\gamma = 1 / 2`, `h₀ = 1`, and budget `B = 1`,
`(1 - \gamma) W` is Schur stable, `katzCentrality W \gamma = ![5 / 31, 9 / 31, 5 / 31]`, `{1}`
satisfies `IsKatzTopB`, and no `A ∈ \Omega^1` satisfies the literal equality
`h₀ i * c i = h₀ j * c j` for all `i ∉ A, j ∈ A`. -/
theorem literalAlg2_katzEquality_unsatisfiable :
    let W : Fin 3 → Fin 3 → ℝ := fun i j ↦ if path3Graph.Adj i j then (1 / 4 : ℝ) else 0
    let γ : ℝ := 1 / 2
    let h₀ : Fin 3 → ℝ := fun _ ↦ 1
    let c := katzCentrality W γ
    IsGraphWeight path3Graph W ∧ path3Graph.Connected ∧ 0 < γ ∧ γ < 1 ∧ (∀ j, 0 < h₀ j) ∧
    ((1 - γ) • Matrix.of W).IsSchurStable ∧ c 0 = 5 / 31 ∧ c 1 = 9 / 31 ∧ c 2 = 5 / 31 ∧
    IsKatzTopB h₀ c 1 {1} ∧
    ¬ ∃ A ∈ omegaB (Fin 3) 1, ∀ i ∉ A, ∀ j ∈ A, h₀ i * c i = h₀ j * c j := by
  intro W γ h₀ c
  have hW : IsGraphWeight path3Graph W := by
    rw [isGraphWeight_iff]
    refine ⟨fun i j ↦ by dsimp [W]; split_ifs <;> norm_num,
      fun i j ↦ by dsimp [W]; simp only [path3Graph.adj_comm], fun i j ↦ ?_⟩
    dsimp only [W]; split_ifs with hadj
    · exact iff_of_true (by norm_num) hadj
    · exact iff_of_false (not_lt.mpr le_rfl) hadj
  have hSchur : ((1 - γ) • Matrix.of W).IsSchurStable := by
    refine isSchurStable_smul_of_rowSum_lt_one fun i ↦ ?_
    rw [Fin.sum_univ_three]; fin_cases i <;> simp [W, γ, path3Graph_adj_iff] <;> norm_num
  let u : Fin 3 → ℝ := ![36 / 31, 40 / 31, 36 / 31]
  have hu_eq : ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 - γ) • Matrix.of W) *ᵥ u = (fun _ ↦ 1) := by
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, W, γ, u, path3Graph_adj_iff] <;>
      norm_num
  have hcu : c + 1 = u := by
    let M : Matrix (Fin 3) (Fin 3) ℝ := (1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 - γ) • Matrix.of W
    have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr hSchur.det_one_sub_ne_zero
    calc c + 1 = (M⁻¹ * M) *ᵥ (c + 1) := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ (c + 1)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ (M *ᵥ u) := by rw [(katzCentrality_fixedPoint hSchur).1, hu_eq]
      _ = (M⁻¹ * M) *ᵥ u := Matrix.mulVec_mulVec _ _ _
      _ = u := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hc0 : c 0 = 5 / 31 := by have h := congrFun hcu 0; simp [u] at h; linarith
  have hc1 : c 1 = 9 / 31 := by have h := congrFun hcu 1; simp [u] at h; linarith
  have hc2 : c 2 = 5 / 31 := by have h := congrFun hcu 2; simp [u] at h; linarith
  have htop : IsKatzTopB h₀ c 1 {1} := by
    refine ⟨mem_omegaB_iff.mpr rfl, fun i hi j hj ↦ ?_⟩
    rw [Finset.mem_singleton] at hj; subst hj
    fin_cases i
    · dsimp; rw [hc0, hc1]; norm_num [h₀]
    · exact absurd (Finset.mem_singleton_self 1) hi
    · dsimp; rw [hc2, hc1]; norm_num [h₀]
  have hunsat : ¬ ∃ A ∈ omegaB (Fin 3) 1, ∀ i ∉ A, ∀ j ∈ A, h₀ i * c i = h₀ j * c j := by
    rintro ⟨A, hA_mem, hA_eq⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (mem_omegaB_iff.mp hA_mem)
    fin_cases a
    · have h := hA_eq 1 (by decide) 0 (Finset.mem_singleton_self 0)
      simp only [h₀, one_mul, hc1, hc0] at h; norm_num at h
    · have h := hA_eq 0 (by decide) 1 (Finset.mem_singleton_self 1)
      simp only [h₀, one_mul, hc0, hc1] at h; norm_num at h
    · have h := hA_eq 1 (by decide) 2 (Finset.mem_singleton_self 2)
      simp only [h₀, one_mul, hc1, hc2] at h; norm_num at h
  exact ⟨hW, path3Graph_connected, by norm_num [γ], by norm_num [γ], fun _ ↦ by norm_num [h₀],
    hSchur, hc0, hc1, hc2, htop, hunsat⟩

end KatzTopB

section CDSAlgorithm

private lemma find?_eq_some_spec {α : Type*} {p : α → Bool} :
    ∀ {l : List α} {a : α}, l.find? p = some a → a ∈ l ∧ p a = true
  | [], _, h => by cases h
  | x :: xs, a, h => by
    simp only [List.find?] at h
    cases hpx : p x with
    | true => rw [hpx] at h; cases h; exact ⟨List.mem_cons_self, hpx⟩
    | false =>
      rw [hpx] at h; obtain ⟨hmem, hp⟩ := find?_eq_some_spec h
      exact ⟨List.mem_cons_of_mem x hmem, hp⟩

/-- Trial-point selection subroutine for Algorithm 2 (CDS): scans `pts` first for a sufficiently
improving point `(1 + \zeta) * s z < s y` (returning `some (y, true)`), else for a simply
improving point `s z < s y` (returning `some (y, false)`), else `none`. -/
noncomputable def pickImproving {V : Type*} (s : Finset V → ℝ) (z : Finset V) (ζ : ℝ)
    (pts : List (Finset V)) : Option (Finset V × Bool) :=
  match pts.find? (fun y ↦ @decide ((1 + ζ) * s z < s y) (Classical.propDecidable _)) with
  | some y => some (y, true)
  | none =>
    match pts.find? (fun y ↦ @decide (s z < s y) (Classical.propDecidable _)) with
    | some y => some (y, false)
    | none => none

/-- Definitional unfolding of `pickImproving`. -/
theorem pickImproving_def {V : Type*} (s : Finset V → ℝ) (z : Finset V) (ζ : ℝ)
    (pts : List (Finset V)) :
    pickImproving s z ζ pts =
      match pts.find? (fun y ↦ @decide ((1 + ζ) * s z < s y) (Classical.propDecidable _)) with
      | some y => some (y, true)
      | none =>
        match pts.find? (fun y ↦ @decide (s z < s y) (Classical.propDecidable _)) with
        | some y => some (y, false)
        | none => none := by rfl

/-- Any point returned by `pickImproving` belongs to `pts` and satisfies the corresponding
sufficient (`true`) or simple (`false`) strict improvement condition. -/
theorem pickImproving_spec {V : Type*} {s : Finset V → ℝ} {z : Finset V} {ζ : ℝ}
    {pts : List (Finset V)} {y : Finset V} {suff : Bool}
    (h : pickImproving s z ζ pts = some (y, suff)) :
    y ∈ pts ∧ (suff = true → (1 + ζ) * s z < s y) ∧ (suff = false → s z < s y) := by
  classical
  rw [pickImproving_def] at h
  cases h1 :
      pts.find? (fun w ↦ @decide ((1 + ζ) * s z < s w) (Classical.propDecidable _)) with
  | some _ =>
    rw [h1] at h; cases h; obtain ⟨hy, hp⟩ := find?_eq_some_spec h1
    exact ⟨hy, fun _ ↦ of_decide_eq_true hp, fun hf ↦ by cases hf⟩
  | none =>
    rw [h1] at h
    cases h2 : pts.find? (fun w ↦ @decide (s z < s w) (Classical.propDecidable _)) with
    | some _ =>
      rw [h2] at h; cases h; obtain ⟨hy, hp⟩ := find?_eq_some_spec h2
      refine ⟨hy, fun ht ↦ Bool.noConfusion ht, fun _ ↦ of_decide_eq_true hp⟩
    | none => rw [h2] at h; cases h

/-- When `0 ≤ \zeta` and `0 ≤ s z`, every point returned by `pickImproving` strictly increases
`s`. -/
theorem pickImproving_lt_of_nonneg {V : Type*} {s : Finset V → ℝ} {z : Finset V} {ζ : ℝ}
    {pts : List (Finset V)} {y : Finset V} {suff : Bool}
    (hζ : 0 ≤ ζ) (hz : 0 ≤ s z) (h : pickImproving s z ζ pts = some (y, suff)) :
    s z < s y := by
  obtain ⟨_, htrue, hfalse⟩ := pickImproving_spec h
  cases suff with
  | true => exact (by nlinarith : s z ≤ (1 + ζ) * s z).trans_lt (htrue rfl)
  | false => exact hfalse rfl

/-- Exact characterization of `pickImproving` returning `none` for general `s z` and `\zeta`. -/
theorem pickImproving_eq_none_iff {V : Type*} {s : Finset V → ℝ} {z : Finset V} {ζ : ℝ}
    {pts : List (Finset V)} :
    pickImproving s z ζ pts = none ↔ ∀ y ∈ pts, s y ≤ (1 + ζ) * s z ∧ s y ≤ s z := by
  classical
  rw [pickImproving_def]; constructor
  · intro h y hy
    cases h1 :
        pts.find? (fun w ↦ @decide ((1 + ζ) * s z < s w) (Classical.propDecidable _)) with
    | some _ => rw [h1] at h; cases h
    | none =>
      rw [h1] at h
      cases h2 : pts.find? (fun w ↦ @decide (s z < s w) (Classical.propDecidable _)) with
      | some _ => rw [h2] at h; cases h
      | none =>
        have hp1 := List.find?_eq_none.mp h1 y hy
        have hp2 := List.find?_eq_none.mp h2 y hy
        simp only [decide_eq_true_eq, not_lt] at hp1 hp2; exact ⟨hp1, hp2⟩
  · intro hall
    have h1 :
        pts.find? (fun w ↦ @decide ((1 + ζ) * s z < s w) (Classical.propDecidable _)) = none :=
      List.find?_eq_none.mpr fun y hy ↦ by simpa [decide_eq_true_eq, not_lt] using (hall y hy).1
    have h2 :
        pts.find? (fun w ↦ @decide (s z < s w) (Classical.propDecidable _)) = none :=
      List.find?_eq_none.mpr fun y hy ↦ by simpa [decide_eq_true_eq, not_lt] using (hall y hy).2
    rw [h1, h2]

/-- Characterization of `pickImproving` returning `none` when `0 ≤ \zeta` and `0 ≤ s z`. -/
theorem pickImproving_none_iff {V : Type*} {s : Finset V → ℝ} {z : Finset V} {ζ : ℝ}
    {pts : List (Finset V)} (hζ : 0 ≤ ζ) (hz : 0 ≤ s z) :
    pickImproving s z ζ pts = none ↔ ∀ y ∈ pts, s y ≤ s z := by
  rw [pickImproving_eq_none_iff]
  refine ⟨fun h y hy ↦ (h y hy).2, fun h y hy ↦ ⟨(h y hy).trans (by nlinarith), h y hy⟩⟩

/-- Single step of Algorithm 2 (CDS, lines 277–279): tries Step 2 (SEARCH) over
`(searchPts r z \zeta).filter (· ∈ \Omega^B)`, else Step 3 (POLL) over `l1Neighborhood V B z d`;
retains `\zeta` on sufficient improvement and updates `\zeta \leftarrow \delta \zeta` on simple
improvement, returning `none` when no improving point is found. -/
noncomputable def cdsStep {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ) (B d : ℕ)
    (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V)) (r : ℕ) (z : Finset V) (ζ : ℝ) :
    Option (Finset V × ℝ) :=
  let searchFiltered := (searchPts r z ζ).filter (fun y ↦ decide (y ∈ omegaB V B))
  let pollList := (l1Neighborhood V B z d).toList
  let chosen := match pickImproving s z ζ searchFiltered with
    | some res => some res
    | none => pickImproving s z ζ pollList
  match chosen with
  | some (y, true) => some (y, ζ)
  | some (y, false) => some (y, δ * ζ)
  | none => none

/-- Definitional unfolding of `cdsStep`. -/
theorem cdsStep_def {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ) (B d : ℕ)
    (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V)) (r : ℕ) (z : Finset V) (ζ : ℝ) :
    cdsStep s B d δ searchPts r z ζ =
      let searchFiltered := (searchPts r z ζ).filter (fun y ↦ decide (y ∈ omegaB V B))
      let pollList := (l1Neighborhood V B z d).toList
      let chosen := match pickImproving s z ζ searchFiltered with
        | some res => some res
        | none => pickImproving s z ζ pollList
      match chosen with
      | some (y, true) => some (y, ζ)
      | some (y, false) => some (y, δ * ζ)
      | none => none := by rfl

private lemma cdsStep_some_spec {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)}
    {r : ℕ} {z : Finset V} {ζ : ℝ} {z' : Finset V} {ζ' : ℝ}
    (h : cdsStep s B d δ searchPts r z ζ = some (z', ζ')) :
    z' ∈ omegaB V B ∧ (0 < ζ → 0 < δ → δ < 1 → 0 < ζ' ∧ ζ' ≤ ζ) ∧
      (0 ≤ ζ → 0 ≤ s z → s z < s z') := by
  rw [cdsStep_def] at h; dsimp only at h
  cases hsearch :
      pickImproving s z ζ ((searchPts r z ζ).filter (fun y ↦ decide (y ∈ omegaB V B))) with
  | some res =>
    rcases res with ⟨y, suff⟩; rw [hsearch] at h
    have hy := (pickImproving_spec hsearch).1; rw [List.mem_filter] at hy
    have hmem : y ∈ omegaB V B := of_decide_eq_true hy.2
    cases suff <;> cases h
    · exact ⟨hmem, fun hζ hδ₀ hδ₁ ↦ ⟨mul_pos hδ₀ hζ, mul_le_of_le_one_left hζ.le hδ₁.le⟩,
        fun hζ hz ↦ pickImproving_lt_of_nonneg hζ hz hsearch⟩
    · exact ⟨hmem, fun hζ _ _ ↦ ⟨hζ, le_rfl⟩,
        fun hζ hz ↦ pickImproving_lt_of_nonneg hζ hz hsearch⟩
  | none =>
    rw [hsearch] at h
    cases hpoll : pickImproving s z ζ (l1Neighborhood V B z d).toList with
    | none => rw [hpoll] at h; cases h
    | some res =>
      rcases res with ⟨y, suff⟩; rw [hpoll] at h
      have hy := (pickImproving_spec hpoll).1; rw [Finset.mem_toList] at hy
      have hmem : y ∈ omegaB V B := l1Neighborhood_subset_omegaB V B z d hy
      cases suff <;> cases h
      · exact ⟨hmem, fun hζ hδ₀ hδ₁ ↦ ⟨mul_pos hδ₀ hζ, mul_le_of_le_one_left hζ.le hδ₁.le⟩,
          fun hζ hz ↦ pickImproving_lt_of_nonneg hζ hz hpoll⟩
      · exact ⟨hmem, fun hζ _ _ ↦ ⟨hζ, le_rfl⟩,
          fun hζ hz ↦ pickImproving_lt_of_nonneg hζ hz hpoll⟩

/-- Any iterate returned by `cdsStep` lies in `omegaB V B`. -/
theorem cdsStep_mem_omegaB {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)}
    {r : ℕ} {z : Finset V} {ζ : ℝ} {z' : Finset V} {ζ' : ℝ}
    (h : cdsStep s B d δ searchPts r z ζ = some (z', ζ')) : z' ∈ omegaB V B :=
  (cdsStep_some_spec h).1

/-- If `0 < \zeta` and `0 < \delta < 1`, any step `cdsStep` returning `some (z', \zeta')`
maintains `0 < \zeta' ≤ \zeta`. -/
theorem cdsStep_zeta_bounds {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)}
    {r : ℕ} {z : Finset V} {ζ : ℝ} {z' : Finset V} {ζ' : ℝ}
    (hζ : 0 < ζ) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (h : cdsStep s B d δ searchPts r z ζ = some (z', ζ')) : 0 < ζ' ∧ ζ' ≤ ζ :=
  (cdsStep_some_spec h).2.1 hζ hδ₀ hδ₁

/-- When `0 ≤ \zeta` and `0 ≤ s z`, any step `cdsStep` returning `some (z', \zeta')` strictly
increases `s`. -/
theorem cdsStep_lt_of_nonneg {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)}
    {r : ℕ} {z : Finset V} {ζ : ℝ} {z' : Finset V} {ζ' : ℝ}
    (hζ : 0 ≤ ζ) (hz : 0 ≤ s z)
    (h : cdsStep s B d δ searchPts r z ζ = some (z', ζ')) : s z < s z' :=
  (cdsStep_some_spec h).2.2 hζ hz

/-- When `0 ≤ \zeta`, `0 ≤ s z`, `z ∈ omegaB V B`, and `cdsStep` returns `none`, `z` is a
`d`-local maximum of `s` on `omegaB V B`. -/
theorem cdsStep_none_isDLocalMax {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)}
    {r : ℕ} {z : Finset V} {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hz_nn : 0 ≤ s z) (hz_mem : z ∈ omegaB V B)
    (h : cdsStep s B d δ searchPts r z ζ = none) : IsDLocalMax s B d z := by
  rw [cdsStep_def] at h; dsimp only at h
  cases hsearch :
      pickImproving s z ζ ((searchPts r z ζ).filter (fun y ↦ decide (y ∈ omegaB V B))) with
  | some res => rcases res with ⟨_, suff⟩; rw [hsearch] at h; cases suff <;> cases h
  | none =>
    rw [hsearch] at h
    cases hpoll : pickImproving s z ζ (l1Neighborhood V B z d).toList with
    | some res => rcases res with ⟨_, suff⟩; rw [hpoll] at h; cases suff <;> cases h
    | none =>
      have hmax : ∀ y ∈ (l1Neighborhood V B z d).toList, s y ≤ s z :=
        (pickImproving_none_iff hζ hz_nn).mp hpoll
      rw [isDLocalMax_def]
      refine ⟨hz_mem, fun y hy ↦ ?_⟩
      have hy_mem : y ∈ omegaB V B := l1Neighborhood_subset_omegaB V B z d hy
      rw [extremeBarrier_of_mem s hy_mem, extremeBarrier_of_mem s hz_mem, WithBot.coe_le_coe]
      exact hmax y (Finset.mem_toList.mpr hy)

private lemma filter_s_card_lt {V : Type*} [Fintype V] {s : Finset V → ℝ} {B : ℕ}
    {z z' : Finset V} (hz' : z' ∈ omegaB V B) (hlt : s z < s z') :
    ((omegaB V B).filter (fun y ↦ s z' < s y)).card <
      ((omegaB V B).filter (fun y ↦ s z < s y)).card := by
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro y hy; rw [Finset.mem_filter] at hy ⊢; exact ⟨hy.1, hlt.trans hy.2⟩
  · intro heq
    have hmem : z' ∈ (omegaB V B).filter (fun y ↦ s z < s y) := Finset.mem_filter.mpr ⟨hz', hlt⟩
    rw [← heq, Finset.mem_filter] at hmem; exact lt_irrefl (s z') hmem.2

/-- Finite sequence of `(z_r, \zeta_r)` pairs generated by Algorithm 2 (CDS), terminating via
strict ascent in `s` on the finite set `omegaB V B`. -/
noncomputable def cdsTrace {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ) (B d : ℕ)
    (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V)) (r : ℕ) (z : Finset V) (ζ : ℝ) :
    List (Finset V × ℝ) :=
  match h : cdsStep s B d δ searchPts r z ζ with
  | none => [(z, ζ)]
  | some (z', ζ') =>
    if hlt : s z < s z' then (z, ζ) :: cdsTrace s B d δ searchPts (r + 1) z' ζ' else [(z, ζ)]
termination_by ((omegaB V B).filter (fun y ↦ s z < s y)).card
decreasing_by exact filter_s_card_lt (cdsStep_mem_omegaB h) hlt

/-- The first entry of `cdsTrace s B d \delta searchPts r z \zeta` is always `(z, \zeta)`. -/
theorem cdsTrace_head? {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ) (B d : ℕ)
    (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V)) (r : ℕ) (z : Finset V) (ζ : ℝ) :
    (cdsTrace s B d δ searchPts r z ζ).head? = some (z, ζ) := by
  rw [cdsTrace.eq_1]
  cases h : cdsStep s B d δ searchPts r z ζ with
  | none => rfl
  | some res => rcases res with ⟨z', ζ'⟩; dsimp only; split_ifs <;> rfl

/-- `cdsTrace` is always nonempty. -/
theorem cdsTrace_ne_nil {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ) (B d : ℕ)
    (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V)) (r : ℕ) (z : Finset V) (ζ : ℝ) :
    cdsTrace s B d δ searchPts r z ζ ≠ [] := by
  intro hemp; have h := cdsTrace_head? s B d δ searchPts r z ζ
  rw [hemp, List.head?_nil] at h; cases h

/-- When `cdsStep` returns `none`, `cdsTrace` stops at the singleton `[(z, \zeta)]`. -/
theorem cdsTrace_eq_singleton_of_none {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)}
    {r : ℕ} {z : Finset V} {ζ : ℝ} (h : cdsStep s B d δ searchPts r z ζ = none) :
    cdsTrace s B d δ searchPts r z ζ = [(z, ζ)] := by
  rw [cdsTrace.eq_1, h]

/-- When `0 ≤ \zeta`, `0 ≤ s z`, and `cdsStep` returns `some (z', \zeta')`, `cdsTrace` prepends
`(z, \zeta)` to the continuation from `(r + 1, z', \zeta')`. -/
theorem cdsTrace_eq_cons_of_some {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)}
    {r : ℕ} {z : Finset V} {ζ : ℝ} {z' : Finset V} {ζ' : ℝ}
    (hζ : 0 ≤ ζ) (hz : 0 ≤ s z) (h : cdsStep s B d δ searchPts r z ζ = some (z', ζ')) :
    cdsTrace s B d δ searchPts r z ζ = (z, ζ) :: cdsTrace s B d δ searchPts (r + 1) z' ζ' := by
  have hlt : s z < s z' := cdsStep_lt_of_nonneg hζ hz h
  rw [cdsTrace.eq_1, h]; dsimp only
  exact dite_eq_left_iff.mpr fun hn ↦ absurd hlt hn

/-- Final seed set output by Algorithm 2 (CDS) upon termination. -/
noncomputable def cdsOutput {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ) (B d : ℕ)
    (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V)) (r : ℕ) (z : Finset V) (ζ : ℝ) :
    Finset V :=
  (cdsTrace s B d δ searchPts r z ζ).getLast?.elim z Prod.fst

/-- Definitional unfolding of `cdsOutput`. -/
theorem cdsOutput_def {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ) (B d : ℕ)
    (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V)) (r : ℕ) (z : Finset V) (ζ : ℝ) :
    cdsOutput s B d δ searchPts r z ζ =
      (cdsTrace s B d δ searchPts r z ζ).getLast?.elim z Prod.fst := by rfl

private lemma getLast?_cons_of_ne_nil {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with | nil => exact absurd rfl hl | cons _ _ => rfl

/-- When `cdsStep` returns `none`, `cdsOutput` returns `z`. -/
theorem cdsOutput_eq_self_of_none {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)}
    {r : ℕ} {z : Finset V} {ζ : ℝ} (h : cdsStep s B d δ searchPts r z ζ = none) :
    cdsOutput s B d δ searchPts r z ζ = z := by
  rw [cdsOutput_def, cdsTrace_eq_singleton_of_none h]; rfl

/-- When `0 ≤ \zeta`, `0 ≤ s z`, and `cdsStep` returns `some (z', \zeta')`, `cdsOutput` agrees
with the output from `(r + 1, z', \zeta')`. -/
theorem cdsOutput_eq_step_of_some {V : Type*} [Fintype V] [DecidableEq V] {s : Finset V → ℝ}
    {B d : ℕ} {δ : ℝ} {searchPts : ℕ → Finset V → ℝ → List (Finset V)}
    {r : ℕ} {z : Finset V} {ζ : ℝ} {z' : Finset V} {ζ' : ℝ}
    (hζ : 0 ≤ ζ) (hz : 0 ≤ s z) (h : cdsStep s B d δ searchPts r z ζ = some (z', ζ')) :
    cdsOutput s B d δ searchPts r z ζ = cdsOutput s B d δ searchPts (r + 1) z' ζ' := by
  rw [cdsOutput_def, cdsOutput_def, cdsTrace_eq_cons_of_some hζ hz h,
    getLast?_cons_of_ne_nil _ (cdsTrace_ne_nil _ _ _ _ _ _ _ _),
    List.getLast?_eq_some_getLast (cdsTrace_ne_nil s B d δ searchPts (r + 1) z' ζ')]
  rfl

private lemma isChain_pairwise_of_trans {α : Type*} {R : α → α → Prop}
    (htrans : ∀ a b c, R a b → R b c → R a c) :
    ∀ {l : List α}, List.IsChain R l → List.Pairwise R l
  | [], _ => List.Pairwise.nil
  | [x], _ => List.pairwise_singleton R x
  | a :: b :: l, h => by
    rw [List.isChain_cons_cons] at h
    have hp := isChain_pairwise_of_trans htrans h.2
    refine List.Pairwise.cons (fun c hc ↦ ?_) hp
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact h.1
    · exact htrans a b c h.1 (List.rel_of_pairwise_cons hp hmem)

private lemma cdsTrace_invariant {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ)
    (B d : ℕ) (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V))
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hs : ∀ y ∈ omegaB V B, 0 ≤ s y) :
    ∀ (k : ℕ) (r : ℕ) (z : Finset V) (ζ : ℝ),
      ((omegaB V B).filter (fun y ↦ s z < s y)).card = k → 0 < ζ → z ∈ omegaB V B →
      let tr := cdsTrace s B d δ searchPts r z ζ
      (∀ p ∈ tr, p.1 ∈ omegaB V B ∧ 0 < p.2 ∧ p.2 ≤ ζ) ∧
      List.IsChain (fun a b ↦ s a.1 < s b.1) tr ∧
      IsDLocalMax s B d (cdsOutput s B d δ searchPts r z ζ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r z ζ hk hζ hz
    cases hstep : cdsStep s B d δ searchPts r z ζ with
    | none =>
      refine ⟨fun p hp ↦ ?_, ?_, ?_⟩
      · rw [cdsTrace_eq_singleton_of_none hstep, List.mem_singleton] at hp; subst hp
        exact ⟨hz, hζ, le_rfl⟩
      · rw [cdsTrace_eq_singleton_of_none hstep]; exact List.isChain_singleton _
      · rw [cdsOutput_eq_self_of_none hstep]
        exact cdsStep_none_isDLocalMax hζ.le (hs z hz) hz hstep
    | some res =>
      rcases res with ⟨z', ζ'⟩
      have hz' : z' ∈ omegaB V B := cdsStep_mem_omegaB hstep
      have ⟨hζ'_pos, hζ'_le⟩ := cdsStep_zeta_bounds hζ hδ₀ hδ₁ hstep
      have hlt : s z < s z' := cdsStep_lt_of_nonneg hζ.le (hs z hz) hstep
      have hk' := hk ▸ filter_s_card_lt hz' hlt
      obtain ⟨htail_mem, htail_chain, htail_loc⟩ := ih _ hk' (r + 1) z' ζ' rfl hζ'_pos hz'
      have htr_eq := cdsTrace_eq_cons_of_some hζ.le (hs z hz) hstep
      have hout_eq := cdsOutput_eq_step_of_some hζ.le (hs z hz) hstep
      refine ⟨fun p hp ↦ ?_, ?_, hout_eq ▸ htail_loc⟩
      · rw [htr_eq, List.mem_cons] at hp
        rcases hp with rfl | hp_tail
        · exact ⟨hz, hζ, le_rfl⟩
        · obtain ⟨h1, h2, h3⟩ := htail_mem p hp_tail; exact ⟨h1, h2, h3.trans hζ'_le⟩
      · rw [htr_eq]
        refine List.IsChain.cons htail_chain fun b hb ↦ ?_
        rw [cdsTrace_head?, Option.mem_some_iff] at hb; subst hb; exact hlt

/-- Finite-time convergence of Algorithm 2 (CDS) to a `d`-local maximum: starting from any
`z₀ ∈ \Omega^B` with `0 < \zeta₀`, `0 < \delta < 1`, and nonnegative feasible objective values,
the trace `cdsTrace s B d \delta searchPts 0 z₀ \zeta₀` is nonempty of length at most
`|\Omega^B| = (|V| choose B)`, remains inside `\Omega^B` with `0 < \zeta_r ≤ \zeta₀`, strictly
increases `s`, visits no repeated seed sets, and outputs a `d`-local maximum `IsDLocalMax`. -/
theorem cds_converges_dLocalMax {V : Type*} [Fintype V] [DecidableEq V] (s : Finset V → ℝ)
    (B d : ℕ) (δ : ℝ) (searchPts : ℕ → Finset V → ℝ → List (Finset V))
    {z₀ : Finset V} {ζ₀ : ℝ} (hζ₀ : 0 < ζ₀) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hz₀ : z₀ ∈ omegaB V B) (hs : ∀ y ∈ omegaB V B, 0 ≤ s y) :
    let tr := cdsTrace s B d δ searchPts 0 z₀ ζ₀
    tr ≠ [] ∧ tr.length ≤ (omegaB V B).card ∧
    (omegaB V B).card = Nat.choose (Fintype.card V) B ∧
    (∀ p ∈ tr, p.1 ∈ omegaB V B ∧ 0 < p.2 ∧ p.2 ≤ ζ₀) ∧
    List.IsChain (fun a b ↦ s a.1 < s b.1) tr ∧ (tr.map Prod.fst).Nodup ∧
    IsDLocalMax s B d (cdsOutput s B d δ searchPts 0 z₀ ζ₀) := by
  intro tr
  obtain ⟨hmem, hchain, hloc⟩ :=
    cdsTrace_invariant s B d δ searchPts hδ₀ hδ₁ hs _ 0 z₀ ζ₀ rfl hζ₀ hz₀
  have hpair : List.Pairwise (fun a b : Finset V × ℝ ↦ s a.1 < s b.1) tr :=
    isChain_pairwise_of_trans (fun _ _ _ hab hbc ↦ hab.trans hbc) hchain
  have hnodup : (tr.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hpair.imp (S := fun a b ↦ a.1 ≠ b.1) fun {a b} hab heq ↦ by
      rw [heq] at hab; exact lt_irrefl _ hab
  have hlen : tr.length ≤ (omegaB V B).card := by
    rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hnodup]
    refine Finset.card_le_card fun z hz ↦ ?_
    rw [List.mem_toFinset, List.mem_map] at hz; obtain ⟨p, hp, rfl⟩ := hz; exact (hmem p hp).1
  exact ⟨cdsTrace_ne_nil s B d δ searchPts 0 z₀ ζ₀, hlen, omegaB_card V B, hmem, hchain,
    hnodup, hloc⟩

/-- Instantiation of `cds_converges_dLocalMax` to the GIP set-influence objective
`gipSetInfluence` starting from a top-`B` Katz seed set `A` (`IsKatzTopB`), under all standing
GIP convergence bounds (`0 ≤ γ ≤ 1`, `0 < l₀ ≤ h₀`, `θl * α < 1`) and Schur stability of
`(1 - γ) • Matrix.of W`. -/
theorem cds_gip_converges_dLocalMax {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {W : V → V → ℝ} {θl θh l₀ h₀ : V → ℝ} {γ : ℝ} {B d : ℕ} {ζ₀ δ : ℝ}
    (searchPts : ℕ → Finset V → ℝ → List (Finset V)) {A : Finset V}
    (hW : IsGraphWeight G W) (hSchur : ((1 - γ) • Matrix.of W).IsSchurStable)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hθl : ∀ j, 0 ≤ θl j) (hθlh : ∀ j, θl j ≤ θh j)
    (hl₀ : ∀ j, 0 < l₀ j) (hlh₀ : ∀ j, l₀ j ≤ h₀ j)
    (hconv : ∀ j, θl j * avgEdgeWeight G W < 1)
    (hζ₀ : 0 < ζ₀) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hA : IsKatzTopB h₀ (katzCentrality W γ) B A) :
    let α := avgEdgeWeight G W
    let l := gipLowerBound α θl l₀
    let h := gipUpperBound α θl θh h₀
    let s := gipSetInfluence W l h γ h₀
    let tr := cdsTrace s B d δ searchPts 0 A ζ₀
    tr ≠ [] ∧ tr.length ≤ (omegaB V B).card ∧
    (omegaB V B).card = Nat.choose (Fintype.card V) B ∧
    (∀ p ∈ tr, p.1 ∈ omegaB V B ∧ 0 < p.2 ∧ p.2 ≤ ζ₀) ∧
    List.IsChain (fun a b ↦ s a.1 < s b.1) tr ∧ (tr.map Prod.fst).Nodup ∧
    IsDLocalMax s B d (cdsOutput s B d δ searchPts 0 A ζ₀) ∧
    (∀ j : V, 0 ≤ katzCentrality W γ j) ∧
    (∀ S : Finset V, ∀ j : V, Summable fun t : ℕ ↦
      (1 - γ) ^ t * gipState W l h (fun i ↦ if i ∈ S then h₀ i else 0) t j) := by
  intro α l h s tr
  have hα : 0 ≤ α := avgEdgeWeight_nonneg G (fun i j ↦ hW.nonneg i j)
  have hs_nn : ∀ y ∈ omegaB V B, 0 ≤ s y := fun y _ ↦
    gipSetInfluence_nonneg W _ _ h₀ hγ₁ (fun j ↦ (hl₀ j).le.trans (hlh₀ j))
      (fun j _ _ ↦ gipLowerBound_nonneg hα (hθl j) (hl₀ j).le _)
      (fun j _ _ ↦ gipUpperBound_nonneg hα (hθl j) ((hθl j).trans (hθlh j))
        ((hl₀ j).le.trans (hlh₀ j)) _) y
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    cds_converges_dLocalMax s B d δ searchPts hζ₀ hδ₀ hδ₁ hA.1 hs_nn
  exact ⟨h1, h2, h3, h4, h5, h6, h7,
    katzCentrality_nonneg hSchur hγ₁ (fun i j ↦ hW.nonneg i j),
    fun S j ↦ summable_gipState_geom W _ hγ₀ hγ₁ hα hθl hθlh hl₀ hlh₀ hconv j⟩

private lemma path3_adj_sum_cds (c : ℝ) (x : Fin 3 → ℝ) (j : Fin 3) :
    (∑ i : Fin 3, (if path3Graph.Adj i j then c else 0) * x i) =
      if j = 0 then c * x 1 else if j = 1 then c * x 0 + c * x 2 else c * x 1 := by
  rw [Fin.sum_univ_three]; fin_cases j <;> simp [path3Graph_adj_iff]

private lemma path3_state_zero_ge_cds {W : Fin 3 → Fin 3 → ℝ} {l h : Fin 3 → ℕ → ℝ}
    {x₀ : Fin 3 → ℝ} (hh : ∀ j t, 1 ≤ t → 0 ≤ h j t) {k : ℕ}
    (hk : gipState W l h x₀ k = 0) : ∀ t, k ≤ t → gipState W l h x₀ t = 0 := by
  intro t ht; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction m with
  | zero => simpa using hk
  | succ n ih =>
    ext j; rw [Nat.succ_add, gipState_succ_apply, ih (by omega)]
    simp [gipClip_zero (hh j (n + k + 1) (by omega))]

private lemma path3_nodeInfluence_eq_sum_cds {W : Fin 3 → Fin 3 → ℝ} {l h : Fin 3 → ℕ → ℝ}
    {γ : ℝ} {x₀ : Fin 3 → ℝ} {k : ℕ} (hk : ∀ t, k ≤ t → gipState W l h x₀ t = 0) (j : Fin 3) :
    gipNodeInfluence W l h γ x₀ j =
      ∑ t ∈ Finset.range k, (1 - γ) ^ t * gipState W l h x₀ t j := by
  rw [gipNodeInfluence_apply]
  exact tsum_eq_sum fun t ht ↦ by
    rw [hk t (not_lt.mp (Finset.mem_range.not.mp ht)), Pi.zero_apply, mul_zero]

/-- Concrete joint non-vacuity check on `path3Graph` linking `IsGraphWeight`, Schur stability,
`katzCentrality_fixedPoint`, nonnegative Katz centrality, `IsKatzTopB`, strict 1-step objective
ascent (`{1}` to `{0}` or `{2}` with `s {1} = 1 < 9 / 8`), `Summable`, and
`cds_gip_converges_dLocalMax`. -/
theorem cds_gip_path3_witness :
    let W : Fin 3 → Fin 3 → ℝ := fun i j ↦ if path3Graph.Adj i j then (1 / 4 : ℝ) else 0
    let γ : ℝ := 1 / 2
    let θl : Fin 3 → ℝ := fun _ ↦ 2
    let θh : Fin 3 → ℝ := fun _ ↦ 2
    let l₀ : Fin 3 → ℝ := ![1, 1 / 10, 1]
    let h₀ : Fin 3 → ℝ := fun _ ↦ 1
    let α := avgEdgeWeight path3Graph W
    let l := gipLowerBound α θl l₀
    let h := gipUpperBound α θl θh h₀
    let s := gipSetInfluence W l h γ h₀
    let tr := cdsTrace s 1 2 (1 / 2) (fun _ _ _ ↦ []) 0 {1} (1 / 16)
    let out := cdsOutput s 1 2 (1 / 2) (fun _ _ _ ↦ []) 0 {1} (1 / 16)
    ((1 - γ) • Matrix.of W).IsSchurStable ∧
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) - (1 - γ) • Matrix.of W) *ᵥ (katzCentrality W γ + 1) =
      (fun _ ↦ 1) ∧
    (∀ j, 0 ≤ katzCentrality W γ j) ∧
    IsKatzTopB h₀ (katzCentrality W γ) 1 {1} ∧
    s {1} = 1 ∧ s {0} = 9 / 8 ∧ s {2} = 9 / 8 ∧
    tr.length = 2 ∧ List.IsChain (fun a b ↦ s a.1 < s b.1) tr ∧
    (out = {0} ∨ out = {2}) ∧ IsDLocalMax s 1 2 out ∧
    (∀ S : Finset (Fin 3), ∀ j : Fin 3, Summable fun t : ℕ ↦
      (1 - γ) ^ t * gipState W l h (fun i ↦ if i ∈ S then h₀ i else 0) t j) := by
  intro W γ θl θh l₀ h₀ α l h s tr out
  obtain ⟨hW, _, _, hγ₁, _, hSchur, _, _, _, htop, _⟩ := literalAlg2_katzEquality_unsatisfiable
  have hα : α = 1 / 4 := by
    rw [show α = avgEdgeWeight path3Graph W from rfl, avgEdgeWeight_apply]
    have hn : ∀ i, path3Graph.neighborFinset i = ![{1}, {0, 2}, {1}] i := fun i ↦ by
      fin_cases i <;> ext j <;> fin_cases j <;> simp
    simp only [hn, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Finset.sum_singleton, Finset.card_singleton,
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.card_pair (by decide : (0 : Fin 3) ≠ 2), W, path3Graph_adj_iff]
    norm_num
  have hl_val : ∀ j t, l j t = (1 / 2 : ℝ) ^ t * l₀ j := fun _ _ ↦ by
    simp only [l, gipLowerBound_apply, hα, θl]; norm_num
  have hh_val : ∀ j t, h j t = 2 * 2 ^ (t - 1) * (1 / 4 : ℝ) ^ t * h₀ j := fun _ _ ↦ by
    simp only [h, gipUpperBound_apply, hα, θl, θh]
  have hh_nn : ∀ j t, 1 ≤ t → 0 ≤ h j t := fun j _ _ ↦ by
    rw [hh_val]; simp only [h₀]; positivity
  have hs1 : s {1} = 1 := by
    have hx1 : gipState W l h (fun j ↦ if j ∈ ({1} : Finset (Fin 3)) then h₀ j else 0) 1 =
        0 := by
      ext j; rw [gipState_succ_apply, gipState_zero, path3_adj_sum_cds (1 / 4) _ j]
      refine gipClip_of_lt ?_; rw [hl_val]
      fin_cases j <;> simp [l₀, h₀] <;> norm_num
    rw [show s {1} = gipSetInfluence W l h γ h₀ {1} from rfl, gipSetInfluence_apply,
      gipTotalInfluence_apply]
    simp only [path3_nodeInfluence_eq_sum_cds (path3_state_zero_ge_cds hh_nn hx1),
      Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, gipState_zero]
    simp [h₀]
  have hsEnd : ∀ u : Fin 3, u = 0 ∨ u = 2 → s {u} = 9 / 8 := fun u hu ↦ by
    have hx1 : gipState W l h (fun j ↦ if j ∈ ({u} : Finset (Fin 3)) then h₀ j else 0) 1 =
        ![0, 1 / 4, 0] := by
      ext j; rw [gipState_succ_apply, gipState_zero, path3_adj_sum_cds (1 / 4) _ j]
      fin_cases j
      · rcases hu with rfl | rfl
        · simp [h₀, hl_val, l₀]
        · exact gipClip_of_lt (by rw [hl_val]; simp [l₀])
      · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
        have hin : (1 / 4 : ℝ) * (if (0 : Fin 3) ∈ ({u} : Finset (Fin 3)) then h₀ 0 else 0) +
            (1 / 4 : ℝ) * (if (2 : Fin 3) ∈ ({u} : Finset (Fin 3)) then h₀ 2 else 0) =
            1 / 4 := by
          rcases hu with rfl | rfl <;> simp [h₀]
        rw [hin, gipClip_of_mem (by rw [hl_val]; norm_num [l₀]) (by rw [hh_val]; simp [h₀])]
        simp
      · rcases hu with rfl | rfl
        · exact gipClip_of_lt (by rw [hl_val]; simp [l₀])
        · simp [h₀, hl_val, l₀]
    have hx2 : gipState W l h (fun j ↦ if j ∈ ({u} : Finset (Fin 3)) then h₀ j else 0) 2 =
        0 := by
      ext j; rw [gipState_succ_apply, hx1, path3_adj_sum_cds (1 / 4) ![0, (1 / 4 : ℝ), 0] j]
      refine gipClip_of_lt ?_; rw [hl_val]; fin_cases j <;> simp [l₀] <;> norm_num
    rw [show s {u} = gipSetInfluence W l h γ h₀ {u} from rfl, gipSetInfluence_apply,
      gipTotalInfluence_apply]
    simp only [path3_nodeInfluence_eq_sum_cds (path3_state_zero_ge_cds hh_nn hx2),
      Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul,
      pow_one, gipState_zero, hx1]
    rcases hu with rfl | rfl <;> simp [Fin.sum_univ_three, h₀, γ] <;> norm_num
  have hs0 : s {0} = 9 / 8 := hsEnd 0 (Or.inl rfl)
  have hs2 : s {2} = 9 / 8 := hsEnd 2 (Or.inr rfl)
  have hconv := cds_gip_converges_dLocalMax (G := path3Graph) (W := W) (θl := θl) (θh := θh)
    (l₀ := l₀) (h₀ := h₀) (γ := γ) (B := 1) (d := 2) (ζ₀ := 1 / 16) (δ := 1 / 2)
    (fun _ _ _ ↦ []) hW hSchur (by norm_num [γ]) hγ₁.le (fun _ ↦ by norm_num [θl])
    (fun _ ↦ le_rfl) (fun j ↦ by fin_cases j <;> norm_num [l₀])
    (fun j ↦ by fin_cases j <;> norm_num [l₀, h₀])
    (fun _ ↦ by rw [show avgEdgeWeight path3Graph W = 1 / 4 from hα]; norm_num [θl])
    (by norm_num) (by norm_num) (by norm_num) htop
  obtain ⟨_, _, _, hmem, hchain, _, hloc, hk_nn, hsum⟩ := hconv
  have htr_eq : ∃ q, tr = [({1}, 1 / 16), q] := by
    have hnot1 : ¬ IsDLocalMax s 1 2 {1} := by
      rw [isDLocalMax_iff]; intro hm
      have hle := hm.2 {0} (mem_omegaB_iff.mpr rfl) (by rw [l1Dist_def]; decide)
      linarith [hs0, hs1]
    have hstep0_ne : cdsStep s 1 2 (1 / 2) (fun _ _ _ ↦ []) 0 {1} (1 / 16) ≠ none := by
      intro hnone
      exact hnot1 (cdsStep_none_isDLocalMax (by norm_num) (by rw [hs1]; norm_num)
        (mem_omegaB_iff.mpr rfl) hnone)
    cases hst0 : cdsStep s 1 2 (1 / 2) (fun _ _ _ ↦ []) 0 {1} (1 / 16) with
    | none => exact absurd hst0 hstep0_ne
    | some p =>
      rcases p with ⟨z₁, ζ₁⟩
      have hsp0 := cdsStep_lt_of_nonneg (by norm_num) (by rw [hs1]; norm_num) hst0
      have hz₁Mem := cdsStep_mem_omegaB hst0
      have hz₁O : z₁ = {0} ∨ z₁ = {2} := by
        have hyO := (show omegaB (Fin 3) 1 = { {0}, {1}, {2} } from by
          rw [omegaB_def]; decide) ▸ hz₁Mem
        rcases (by simpa using hyO : z₁ = {0} ∨ z₁ = {1} ∨ z₁ = {2}) with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hsp0 (lt_irrefl _)
        · exact Or.inr rfl
      have hsz₁ : s z₁ = 9 / 8 := by rcases hz₁O with rfl | rfl <;> [exact hs0; exact hs2]
      have hζ₁pos : 0 < ζ₁ :=
        (cdsStep_zeta_bounds (by norm_num) (by norm_num) (by norm_num) hst0).1
      have hst1 : cdsStep s 1 2 (1 / 2) (fun _ _ _ ↦ []) 1 z₁ ζ₁ = none := by
        rw [cdsStep_def]
        have hpoll : pickImproving s z₁ ζ₁ (l1Neighborhood (Fin 3) 1 z₁ 2).toList = none := by
          rw [pickImproving_none_iff hζ₁pos.le (by rw [hsz₁]; norm_num)]
          intro y hy
          have hyO := (show omegaB (Fin 3) 1 = { {0}, {1}, {2} } from by
            rw [omegaB_def]; decide) ▸
            l1Neighborhood_subset_omegaB (Fin 3) 1 z₁ 2 (Finset.mem_toList.mp hy)
          rcases (by simpa using hyO : y = {0} ∨ y = {1} ∨ y = {2}) with rfl | rfl | rfl
          · rw [hs0, hsz₁]
          · rw [hs1, hsz₁]; norm_num
          · rw [hs2, hsz₁]
        have hsearch :
            pickImproving s z₁ ζ₁ (List.filter (fun y ↦ decide (y ∈ omegaB (Fin 3) 1)) []) =
              none := by
          rw [List.filter_nil, pickImproving_def]; rfl
        dsimp only
        rw [hsearch, hpoll]
      have htr0 := cdsTrace_eq_cons_of_some (by norm_num) (by rw [hs1]; norm_num) hst0
      have htr1 := cdsTrace_eq_singleton_of_none hst1
      exact ⟨(z₁, ζ₁), by rw [show tr = cdsTrace s 1 2 (1 / 2) (fun _ _ _ ↦ []) 0 {1}
        (1 / 16) from rfl, htr0, htr1]⟩
  rcases htr_eq with ⟨q, htr⟩
  have hlen : tr.length = 2 := by rw [htr]; rfl
  have hout_eq : out = q.1 := by
    simp only [out, cdsOutput_def, ← show tr = cdsTrace s 1 2 (1 / 2) (fun _ _ _ ↦ []) 0 {1}
      (1 / 16) from rfl]
    simp_rw [htr]; rfl
  have hqMem : q ∈ tr := by rw [htr]; simp
  have hqO := (show omegaB (Fin 3) 1 = { {0}, {1}, {2} } from by
    rw [omegaB_def]; decide) ▸ (hmem q hqMem).1
  have hq_lt : s {1} < s q.1 := by
    have hch : List.IsChain (fun a b ↦ s a.1 < s b.1) tr := hchain
    rw [htr, List.isChain_cons_cons] at hch
    exact hch.1
  have hout_or : out = {0} ∨ out = {2} := by
    rw [hout_eq]
    rcases (by simpa using hqO : q.1 = {0} ∨ q.1 = {1} ∨ q.1 = {2}) with h | h | h
    · exact Or.inl h
    · exfalso; rw [h] at hq_lt; exact lt_irrefl _ hq_lt
    · exact Or.inr h
  exact ⟨hSchur, (katzCentrality_fixedPoint hSchur).1, hk_nn, htop, hs1, hs0, hs2, hlen,
    hchain, hout_or, hloc, hsum⟩

end CDSAlgorithm

end Papers.arxiv_2508_12164
