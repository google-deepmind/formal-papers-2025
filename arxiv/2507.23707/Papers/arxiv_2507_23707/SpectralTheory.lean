module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Luis Garrido Cavalcante, Tomasz
   Piotrowski, Slawomir Stanczak, "Cellular, Cell-less, and Everything in Between: A Unified
   Framework for Utility Region Analysis in Wireless Networks", arXiv:2507.23707 (v6),
   https://arxiv.org/abs/2507.23707. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_23707.NonlinearSpectralRadius

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# Conditional Eigenvalues, Krause Iteration, and Norm-Coupled Interference Pairs

Conditional eigenvalue theory, fixed-point feasibility, and norm-coupled interference pairs for
Section II.A–II.B and the Supplemental Material (`fact.cond_eig`, `fact.tinf`, `fact.feasibility`)
of Cavalcante, Piotrowski, and Stanczak, `arXiv:2507.23707v6`.

## Main declarations

* `IsConditionalEigenpair`, `krauseIter`,
  `IsStandardInterference.existsUnique_conditionalEigenpair`,
  `IsStandardInterference.tendsto_krauseIter`: conditional eigenpairs (`fact.cond_eig` (i)) and
  global convergence of normalized Krause iteration (`fact.cond_eig` (ii)).
* `IsStandardInterference.fixedPoint_unique`,
  `IsStandardInterference.nonempty_fixedPoints_iff_nlSpectralRadius_lt_one`,
  `IsStandardInterference.exists_fixedPoint_norm_le_one_iff`: fixed-point uniqueness, `fact.tinf`,
  and `fact.feasibility`.
* `isStandardInterferenceFn_iInf_add`, `isGeneralInterferenceFn_iInf_add_norm`, `IsNormCoupledPair`,
  `isNormCoupledPair_iff_exists_indexed`, `IsNormCoupledPair.of_continuousOn`,
  `IsNormCoupledPair.nlSpectralRadius_eq_conditionalEigenvalue`,
  `IsNormCoupledPair.eigenvector_normalized_eq`, `IsNormCoupledPair.eigenvectorSet_eq_ray`: Lemma 1
  (`lemma.f`), Definition (`def.compatible`), and Proposition 1 (`proposition.cond_eig`).
* `isNormCoupledPair_affine`, `nlSpectralRadius_affine_polyhedral`,
  `maxminSINR_polyhedral_characterization`: affine norm-coupled pairs and polyhedral max-min SINR
  optimization (`example.maxmin`, `remark.maxminproblem`, `example.illustration`,
  `example.clarification`).
-/

public section

namespace Papers.arxiv_2507_23707

open Filter
open scoped Matrix Topology

section PrivateBridges

variable {N : ℕ}

private lemma ort_at {x : Fin N → ℝ} (hx : x ∈ orthant N) (i : Fin N) : 0 ≤ x i :=
  mem_orthant_iff.mp hx i
private lemma mk_ort {x : Fin N → ℝ} (h : ∀ i, 0 ≤ x i) : x ∈ orthant N := mem_orthant_iff.mpr h
private lemma zero_ort : (0 : Fin N → ℝ) ∈ orthant N := mk_ort fun _ ↦ le_rfl
private lemma smul_ort {c : ℝ} (hc : 0 ≤ c) {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    c • x ∈ orthant N := mk_ort fun i ↦ mul_nonneg hc (ort_at hx i)
private lemma pos_at {x : Fin N → ℝ} (hx : x ∈ posOrthant N) (i : Fin N) : 0 < x i :=
  mem_posOrthant_iff.mp hx i
private lemma mk_pos {x : Fin N → ℝ} (h : ∀ i, 0 < x i) : x ∈ posOrthant N :=
  mem_posOrthant_iff.mpr h
private lemma ones_pos (N : ℕ) : (fun _ : Fin N ↦ (1 : ℝ)) ∈ posOrthant N :=
  mk_pos fun _ ↦ zero_lt_one
private lemma pos_ne_zero [NeZero N] {x : Fin N → ℝ} (hx : x ∈ posOrthant N) : x ≠ 0 := fun h0 ↦ by
  have h1 := pos_at hx ⟨0, NeZero.pos N⟩
  have h2 : x ⟨0, NeZero.pos N⟩ = 0 := by simpa using congrFun h0 ⟨0, NeZero.pos N⟩
  linarith

private lemma unitConeSlice_nonempty [NeZero N] (ν : MonotoneNorm N) :
    (unitConeSlice ν).Nonempty := by
  let e : Fin N → ℝ := fun _ ↦ 1
  have hne : 0 < ν e := ν.pos_of_ne_zero (pos_ne_zero (ones_pos N))
  refine ⟨(ν e)⁻¹ • e, mem_unitConeSlice_iff.mpr ⟨smul_ort (inv_pos.mpr hne).le
    (posOrthant_subset_orthant N (ones_pos N)), ?_⟩⟩
  rw [ν.smul, abs_of_pos (inv_pos.mpr hne), inv_mul_cancel₀ hne.ne']

private lemma maxRatio_spec [NeZero N] {x y : Fin N → ℝ} (hx : x ∈ posOrthant N)
    (hy : y ∈ posOrthant N) :
    let M := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i / y i)
    0 < M ∧ x ≤ M • y ∧ ∃ i₀ : Fin N, x i₀ = M * y i₀ := by
  intro M
  have i_init : Fin N := ⟨0, NeZero.pos N⟩
  have hM_pos : 0 < M :=
    (div_pos (pos_at hx i_init) (pos_at hy i_init)).trans_le
      (Finset.le_sup' (fun i ↦ x i / y i) (Finset.mem_univ i_init))
  have hle : x ≤ M • y := fun i ↦ by
    have hsup := Finset.le_sup' (fun j ↦ x j / y j) (Finset.mem_univ i)
    simpa [Pi.smul_apply, smul_eq_mul] using (div_le_iff₀ (pos_at hy i)).mp hsup
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ x i / y i)
  exact ⟨hM_pos, hle, i₀, (div_eq_iff (pos_at hy i₀).ne').mp hi₀.symm⟩

end PrivateBridges

section ConditionalEigenpairsAndKrause

variable {N : ℕ}

/-- A pair `(x, l)` solves the conditional eigenvalue problem (`problem.cond_eig` in
`scheduling.tex`) for `T` and monotone norm `ν` when `x ∈ orthant N`, `ν x = 1`, and
`T x = l • x`. -/
def IsConditionalEigenpair (T : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N)
    (x : Fin N → ℝ) (l : ℝ) : Prop :=
  x ∈ orthant N ∧ ν x = 1 ∧ T x = l • x

/-- Definitional expansion of `IsConditionalEigenpair`. -/
theorem isConditionalEigenpair_def (T : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N)
    (x : Fin N → ℝ) (l : ℝ) :
    IsConditionalEigenpair T ν x l ↔ x ∈ orthant N ∧ ν x = 1 ∧ T x = l • x := by rfl

/-- Simp characterization of `IsConditionalEigenpair`. -/
@[simp, grind =]
theorem isConditionalEigenpair_iff {T : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    {x : Fin N → ℝ} {l : ℝ} :
    IsConditionalEigenpair T ν x l ↔ x ∈ orthant N ∧ ν x = 1 ∧ T x = l • x := by rfl

/-- Any conditional eigenpair of a standard interference mapping `T` satisfies `x ∈ posOrthant N`,
`0 < l`, and `l = ν (T x)`. -/
theorem IsConditionalEigenpair.mem_posOrthant_and_pos
    {T : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N} {x : Fin N → ℝ} {l : ℝ}
    (hT : IsStandardInterference T) (heig : IsConditionalEigenpair T ν x l) :
    x ∈ posOrthant N ∧ 0 < l ∧ l = ν (T x) := by
  rcases heig with ⟨hx, hnx, hTx⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0, ν.map_zero] at hnx
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx0
  have hxi₀ : 0 < x i₀ := lt_of_le_of_ne (ort_at hx i₀) (Ne.symm hi₀)
  have hmul₀ : T x i₀ = l * x i₀ := congrFun hTx i₀
  have hl_pos : 0 < l := pos_of_mul_pos_left (hmul₀ ▸ pos_at (hT.mem_posOrthant hx) i₀) hxi₀.le
  have hx_pos : x ∈ posOrthant N := mk_pos fun i ↦ by
    have hm : T x i = l * x i := congrFun hTx i
    exact pos_of_mul_pos_right (hm ▸ pos_at (hT.mem_posOrthant hx) i) hl_pos.le
  exact ⟨hx_pos, hl_pos, by rw [hTx, ν.smul, abs_of_pos hl_pos, hnx, mul_one]⟩

private lemma isConditionalEigenpair_compare [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hT : IsStandardInterference T) {x y : Fin N → ℝ} {lx ly : ℝ}
    (hx : IsConditionalEigenpair T ν x lx) (hy : IsConditionalEigenpair T ν y ly) :
    ly ≤ lx ∧ (lx = ly → y ≤ x) := by
  obtain ⟨hx_pos, _, _⟩ := hx.mem_posOrthant_and_pos hT
  obtain ⟨hy_pos, _, _⟩ := hy.mem_posOrthant_and_pos hT
  obtain ⟨hM_pos, hy_le, i₁, hyi₁⟩ := maxRatio_spec hy_pos hx_pos
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y i / x i)
  have hM_ge_one : 1 ≤ M := by
    have hmono := ν.mono hy.1 (smul_ort hM_pos.le hx.1) hy_le
    rwa [hy.2.1, ν.smul, abs_of_pos hM_pos, hx.2.1, mul_one] at hmono
  rcases eq_or_lt_of_le hM_ge_one with hM1 | hMgt
  · have hTy := hT.mono hy.1 hx.1 (by simpa [← hM1] using hy_le) i₁
    have hy1 : y i₁ = x i₁ := by simpa [← hM1] using hyi₁
    have hle : ly * x i₁ ≤ lx * x i₁ := by simpa [hx.2.2, hy.2.2, hy1] using hTy
    exact ⟨le_of_mul_le_mul_right hle (pos_at hx_pos i₁), fun _ ↦ by simpa [← hM1] using hy_le⟩
  · have hMx_pos : 0 < M * x i₁ := mul_pos hM_pos (pos_at hx_pos i₁)
    have hlt : ly * (M * x i₁) < lx * (M * x i₁) := by
      calc ly * (M * x i₁) = T y i₁ := by rw [← hyi₁]; exact (congrFun hy.2.2 i₁).symm
        _ ≤ T (M • x) i₁ := hT.mono hy.1 (smul_ort hM_pos.le hx.1) hy_le i₁
        _ < M * T x i₁ := hT.scalable hx.1 hMgt i₁
        _ = lx * (M * x i₁) := by rw [congrFun hx.2.2 i₁]; simp [mul_left_comm]
    have hly_lt : ly < lx := lt_of_mul_lt_mul_right hlt hMx_pos.le
    exact ⟨hly_lt.le, fun heq ↦ absurd heq hly_lt.ne'⟩

private lemma continuous_sum_fin {α : Type*} [TopologicalSpace α] {f : Fin N → α → ℝ}
    (hf : ∀ i, Continuous (f i)) : Continuous (fun a ↦ ∑ i : Fin N, f i a) := by
  classical
  have h : ∀ s : Finset (Fin N), Continuous (fun a ↦ ∑ i ∈ s, f i a) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | insert j s hj ih => simp only [Finset.sum_insert hj]; exact (hf j).add ih
  exact h Finset.univ

/-- **Existence and uniqueness of conditional eigenpairs (`fact.cond_eig` (i),
`scheduling.tex:859–863`)**: for every standard interference mapping `T` (`N ≥ 1`) and monotone
norm `ν`, there exists a unique pair `(x⋆, λ⋆)` solving `IsConditionalEigenpair T ν x⋆ λ⋆`. -/
theorem IsStandardInterference.existsUnique_conditionalEigenpair [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N) :
    ∃! p : (Fin N → ℝ) × ℝ, IsConditionalEigenpair T ν p.1 p.2 := by
  classical
  let Δ : Set (Fin N → ℝ) := {y ∈ orthant N | ∑ i : Fin N, y i = 1}
  have hcont_sum : Continuous (fun y : Fin N → ℝ ↦ ∑ i : Fin N, y i) :=
    continuous_sum_fin fun i ↦ continuous_apply i
  have hΔ_closed : IsClosed Δ := (isClosed_orthant N).inter (isClosed_singleton.preimage hcont_sum)
  have hΔ_bdd : Bornology.IsBounded Δ := Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨1,
    fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i; rw [Real.norm_of_nonneg (ort_at hy.1 i)]
      exact (Finset.single_le_sum (fun j _ ↦ ort_at hy.1 j) (Finset.mem_univ i)).trans_eq hy.2⟩
  have hΔ_compact : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
  have hΔ_convex : Convex ℝ Δ := fun x hx y hy a b ha hb hab ↦
    ⟨convex_orthant N hx.1 hy.1 ha hb hab,
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.2, hy.2, hab]⟩
  have hNpos : 0 < N := NeZero.pos N
  have hΔ_ne : Δ.Nonempty := ⟨fun _ ↦ (N : ℝ)⁻¹,
    mk_ort fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg N),
    by simp [Finset.sum_const, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hNpos.ne' : (N : ℝ) ≠ 0)]⟩
  have hny_pos : ∀ y : Δ, 0 < ν y.1 := fun y ↦
    ν.pos_of_ne_zero fun h0 ↦ by have hs := y.2.2; simp [h0] at hs
  let proj : Δ → Fin N → ℝ := fun y ↦ (ν y.1)⁻¹ • y.1
  have hproj_ort : ∀ y : Δ, proj y ∈ orthant N := fun y ↦
    smul_ort (inv_pos.mpr (hny_pos y)).le y.2.1
  have hsum_pos : ∀ y : Δ, 0 < ∑ i : Fin N, T (proj y) i := fun y ↦
    Finset.sum_pos (fun i _ ↦ pos_at (hT.mem_posOrthant (hproj_ort y)) i)
      ⟨⟨0, hNpos⟩, Finset.mem_univ _⟩
  let step : C(Δ, Δ) :=
    { toFun := fun y ↦ ⟨(∑ i : Fin N, T (proj y) i)⁻¹ • T (proj y),
        smul_ort (inv_pos.mpr (hsum_pos y)).le
          (posOrthant_subset_orthant N (hT.mem_posOrthant (hproj_ort y))),
        by simp [← Finset.mul_sum, inv_mul_cancel₀ (hsum_pos y).ne']⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hcont_proj : Continuous proj :=
          (Continuous.inv₀ (ν.continuous.comp continuous_subtype_val)
            fun y ↦ (hny_pos y).ne').smul continuous_subtype_val
        have hcont_T := hT.continuousOn.comp_continuous hcont_proj hproj_ort
        exact (Continuous.inv₀ (hcont_sum.comp hcont_T) fun y ↦ (hsum_pos y).ne').smul hcont_T }
  obtain ⟨y, hy⟩ := TauCeti.schauderFixedPoint_compactConvex hΔ_compact hΔ_convex hΔ_ne step
  set c : ℝ := ∑ i : Fin N, T (proj y) i
  have hc_ne : c ≠ 0 := (hsum_pos y).ne'
  have hfix : c⁻¹ • T (proj y) = y.1 := congrArg Subtype.val hy
  have hTproj : T (proj y) = c • y.1 := by
    simpa [smul_smul, mul_inv_cancel₀ hc_ne] using congrArg (c • ·) hfix
  let xStar : Fin N → ℝ := proj y
  let lStar : ℝ := c * ν y.1
  have hex : IsConditionalEigenpair T ν xStar lStar := ⟨hproj_ort y,
    by simp [xStar, proj, ν.smul, abs_of_pos (inv_pos.mpr (hny_pos y)),
      inv_mul_cancel₀ (hny_pos y).ne'],
    by
      ext i; have hi := congrFun hTproj i
      simp only [xStar, lStar, proj, Pi.smul_apply, smul_eq_mul] at hi ⊢
      rw [hi, mul_assoc c, ← mul_assoc (ν y.1), mul_inv_cancel₀ (hny_pos y).ne', one_mul]⟩
  refine ⟨(xStar, lStar), hex, fun ⟨x, l⟩ hxl ↦ ?_⟩
  have h1 := isConditionalEigenpair_compare hT hex hxl
  have h2 := isConditionalEigenpair_compare hT hxl hex
  have hl_eq : l = lStar := le_antisymm h1.1 h2.1
  exact Prod.ext (le_antisymm (h1.2 hl_eq.symm) (h2.2 hl_eq)) hl_eq

/-- The conditional eigenvector $x^\star \in \mathbb{R}_{++}^N$ (`fact.cond_eig` (i)). -/
noncomputable def IsStandardInterference.conditionalEigenvector [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N) :
    Fin N → ℝ := (hT.existsUnique_conditionalEigenpair ν).choose.1

/-- The conditional eigenvalue $\lambda^\star > 0$ (`fact.cond_eig` (i)). -/
noncomputable def IsStandardInterference.conditionalEigenvalue [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N) : ℝ :=
  (hT.existsUnique_conditionalEigenpair ν).choose.2

/-- `(hT.conditionalEigenvector ν, hT.conditionalEigenvalue ν)` solves `IsConditionalEigenpair`. -/
theorem IsStandardInterference.isConditionalEigenpair [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N) :
    IsConditionalEigenpair T ν (hT.conditionalEigenvector ν) (hT.conditionalEigenvalue ν) :=
  (hT.existsUnique_conditionalEigenpair ν).choose_spec.1

/-- The conditional eigenvector belongs to `posOrthant N`. -/
theorem IsStandardInterference.conditionalEigenvector_mem_posOrthant [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N) :
    hT.conditionalEigenvector ν ∈ posOrthant N :=
  ((hT.isConditionalEigenpair ν).mem_posOrthant_and_pos hT).1

/-- The conditional eigenvector belongs to `orthant N`. -/
theorem IsStandardInterference.conditionalEigenvector_mem_orthant [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N) :
    hT.conditionalEigenvector ν ∈ orthant N := (hT.isConditionalEigenpair ν).1

/-- The conditional eigenvector has unit `ν`-norm. -/
@[simp]
theorem IsStandardInterference.norm_conditionalEigenvector [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N) :
    ν (hT.conditionalEigenvector ν) = 1 := (hT.isConditionalEigenpair ν).2.1

/-- Eigenpair equation `T (hT.conditionalEigenvector ν) = hT.conditionalEigenvalue ν • ...`. -/
theorem IsStandardInterference.map_conditionalEigenvector [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N) :
    T (hT.conditionalEigenvector ν) =
      hT.conditionalEigenvalue ν • hT.conditionalEigenvector ν :=
  (hT.isConditionalEigenpair ν).2.2

/-- The conditional eigenvalue is strictly positive (`fact.cond_eig` (i)). -/
theorem IsStandardInterference.conditionalEigenvalue_pos [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N) :
    0 < hT.conditionalEigenvalue ν :=
  ((hT.isConditionalEigenpair ν).mem_posOrthant_and_pos hT).2.1

/-- Uniqueness elimination for `IsConditionalEigenpair T ν`. -/
theorem IsStandardInterference.eq_conditionalEigenpair [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N)
    {x : Fin N → ℝ} {l : ℝ} (hxl : IsConditionalEigenpair T ν x l) :
    x = hT.conditionalEigenvector ν ∧ l = hT.conditionalEigenvalue ν := by
  have heq := (hT.existsUnique_conditionalEigenpair ν).choose_spec.2 (x, l) hxl
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Normalized Krause fixed-point iteration (`eq.krause_iter` in `scheduling.tex`):
`x_{n+1} = (ν (T x_n))⁻¹ • T x_n` starting from `x₁`. -/
noncomputable def krauseIter (T : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N)
    (x₁ : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => x₁
  | n + 1 => (ν (T (krauseIter T ν x₁ n)))⁻¹ • T (krauseIter T ν x₁ n)

/-- Initial iterate of `krauseIter`. -/
@[simp]
theorem krauseIter_zero (T : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N) (x₁ : Fin N → ℝ) :
    krauseIter T ν x₁ 0 = x₁ := by rfl

/-- Step recurrence of `krauseIter`. -/
@[simp]
theorem krauseIter_succ (T : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N) (x₁ : Fin N → ℝ)
    (n : ℕ) :
    krauseIter T ν x₁ (n + 1) = (ν (T (krauseIter T ν x₁ n)))⁻¹ • T (krauseIter T ν x₁ n) := by rfl

/-- Every iterate of `krauseIter` starting in `posOrthant N` stays in `posOrthant N`. -/
theorem IsStandardInterference.krauseIter_mem_posOrthant [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N)
    {x₁ : Fin N → ℝ} (hx₁ : x₁ ∈ posOrthant N) : ∀ n : ℕ, krauseIter T ν x₁ n ∈ posOrthant N
  | 0 => hx₁
  | n + 1 => by
    have hTpos := hT.mem_posOrthant
      (posOrthant_subset_orthant N (hT.krauseIter_mem_posOrthant ν hx₁ n))
    exact mk_pos fun i ↦ mul_pos (inv_pos.mpr (ν.pos_of_ne_zero (pos_ne_zero hTpos)))
      (pos_at hTpos i)

/-- Unique fixed point of the normalized Krause operator `x ↦ (ν (T x))⁻¹ • T x` on `orthant N`. -/
theorem IsStandardInterference.fixedPoint_krauseStep_iff [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N)
    {x : Fin N → ℝ} (hx : x ∈ orthant N) :
    (ν (T x))⁻¹ • T x = x ↔ x = hT.conditionalEigenvector ν := by
  constructor
  · intro hfix
    have hn_pos : 0 < ν (T x) := ν.pos_of_ne_zero (pos_ne_zero (hT.mem_posOrthant hx))
    have hnx : ν x = 1 := by
      rw [← hfix, ν.smul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']
    have hTx : T x = ν (T x) • x := by
      simpa [smul_smul, mul_inv_cancel₀ hn_pos.ne'] using congrArg (ν (T x) • ·) hfix
    exact (hT.eq_conditionalEigenpair ν ⟨hx, hnx, hTx⟩).1
  · rintro rfl
    have heq := hT.map_conditionalEigenvector ν
    have hl_pos := hT.conditionalEigenvalue_pos ν
    have hnorm : ν (T (hT.conditionalEigenvector ν)) = hT.conditionalEigenvalue ν := by
      rw [heq, ν.smul, abs_of_pos hl_pos, hT.norm_conditionalEigenvector ν, mul_one]
    rw [hnorm, heq, smul_smul, inv_mul_cancel₀ hl_pos.ne', one_smul]

private lemma continuous_finset_sup' [NeZero N] {α : Type*} [TopologicalSpace α]
    {f : Fin N → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ f i a)) := by
  classical
  have h : ∀ (s : Finset (Fin N)) (hs : s.Nonempty),
      Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert j s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hf j
      · exact (funext fun a ↦ (Finset.sup'_insert hs' (fun i ↦ f i a)).symm) ▸ (hf j).max (ih hs')
  exact h Finset.univ Finset.univ_nonempty

private lemma continuous_finset_inf' [NeZero N] {α : Type*} [TopologicalSpace α]
    {f : Fin N → α → ℝ} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ f i a)) := by
  classical
  have h : ∀ (s : Finset (Fin N)) (hs : s.Nonempty),
      Continuous (fun a ↦ s.inf' hs (fun i ↦ f i a)) := fun s hs ↦ by
    induction s using Finset.induction_on with
    | empty => exact absurd hs Finset.not_nonempty_empty
    | insert j s _ ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs'
      · simpa using hf j
      · exact (funext fun a ↦ (Finset.inf'_insert hs' (fun i ↦ f i a)).symm) ▸ (hf j).min (ih hs')
  exact h Finset.univ Finset.univ_nonempty

private lemma finset_sup'_mul_of_nonneg [NeZero N] {c : ℝ} (hc : 0 ≤ c) (g : Fin N → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i ↦ c * g i) =
      c * Finset.univ.sup' Finset.univ_nonempty g := by
  refine le_antisymm ((Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun i _ ↦
    mul_le_mul_of_nonneg_left (Finset.le_sup' g (Finset.mem_univ i)) hc) ?_
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  exact hi₀ ▸ Finset.le_sup' (fun i ↦ c * g i) (Finset.mem_univ i₀)

private lemma finset_inf'_mul_of_nonneg [NeZero N] {c : ℝ} (hc : 0 ≤ c) (g : Fin N → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ c * g i) =
      c * Finset.univ.inf' Finset.univ_nonempty g := by
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty g
  refine le_antisymm (hi₀ ▸ Finset.inf'_le (fun i ↦ c * g i) (Finset.mem_univ i₀))
    ((Finset.le_inf'_iff Finset.univ_nonempty _).mpr fun i _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le g (Finset.mem_univ i)) hc)

/-- **Global convergence of Krause iteration (`fact.cond_eig` (ii), `eq.krause_iter`,
`scheduling.tex:867–873`)**: for any initial vector `x₁ ∈ posOrthant N`, `krauseIter T ν x₁`
converges to `hT.conditionalEigenvector ν` and `n ↦ ν (T (krauseIter T ν x₁ n))` converges to
`hT.conditionalEigenvalue ν`. -/
theorem IsStandardInterference.tendsto_krauseIter [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N)
    {x₁ : Fin N → ℝ} (hx₁ : x₁ ∈ posOrthant N) :
    Tendsto (krauseIter T ν x₁) atTop (𝓝 (hT.conditionalEigenvector ν)) ∧
      Tendsto (fun n ↦ ν (T (krauseIter T ν x₁ n))) atTop (𝓝 (hT.conditionalEigenvalue ν)) := by
  set xStar : Fin N → ℝ := hT.conditionalEigenvector ν
  set lStar : ℝ := hT.conditionalEigenvalue ν
  have hxStar_pos : xStar ∈ posOrthant N := hT.conditionalEigenvector_mem_posOrthant ν
  have hxStar_ort : xStar ∈ orthant N := hT.conditionalEigenvector_mem_orthant ν
  have hnxStar : ν xStar = 1 := hT.norm_conditionalEigenvector ν
  have hTxStar : T xStar = lStar • xStar := hT.map_conditionalEigenvector ν
  have hlStar_pos : 0 < lStar := hT.conditionalEigenvalue_pos ν
  let F : (Fin N → ℝ) → (Fin N → ℝ) := fun y ↦ (ν (T y))⁻¹ • T y
  have hT_norm_pos : ∀ y ∈ orthant N, 0 < ν (T y) := fun y hy ↦
    ν.pos_of_ne_zero (pos_ne_zero (hT.mem_posOrthant hy))
  have hF_cont : ContinuousOn F (orthant N) :=
    (ContinuousOn.inv₀ (ν.continuous.continuousOn.comp hT.continuousOn (Set.mapsTo_univ _ _))
      fun y hy ↦ (hT_norm_pos y hy).ne').smul hT.continuousOn
  have hF_slice : ∀ y ∈ orthant N, F y ∈ posOrthant N ∧ ν (F y) = 1 := fun y hy ↦ by
    have hn_pos := hT_norm_pos y hy
    refine ⟨mk_pos fun i ↦ mul_pos (inv_pos.mpr hn_pos) (pos_at (hT.mem_posOrthant hy) i), ?_⟩
    simp [F, ν.smul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']
  have hu_ne : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
  let Mfn : (Fin N → ℝ) → ℝ := fun y ↦ Finset.univ.sup' hu_ne (fun i ↦ y i / xStar i)
  let mfn : (Fin N → ℝ) → ℝ := fun y ↦ Finset.univ.inf' hu_ne (fun i ↦ y i / xStar i)
  let κ : (Fin N → ℝ) → ℝ := fun y ↦ Mfn y / mfn y
  have hmM_bounds : ∀ y ∈ posOrthant N, ν y = 1 →
      0 < mfn y ∧ mfn y ≤ 1 ∧ 1 ≤ Mfn y ∧ (mfn y • xStar ≤ y) ∧ (y ≤ Mfn y • xStar) := by
    intro y hy hny
    have hy_ort := posOrthant_subset_orthant N hy
    have hm_pos : 0 < mfn y :=
      (Finset.lt_inf'_iff hu_ne).mpr fun i _ ↦ div_pos (pos_at hy i) (pos_at hxStar_pos i)
    have hlow : mfn y • xStar ≤ y := fun i ↦ by
      have hinf := Finset.inf'_le (fun j ↦ y j / xStar j) (Finset.mem_univ i)
      simpa [Pi.smul_apply, smul_eq_mul] using (le_div_iff₀ (pos_at hxStar_pos i)).mp hinf
    obtain ⟨hM_pos, hhigh, _⟩ := maxRatio_spec hy hxStar_pos
    have hm1 : mfn y ≤ 1 := by
      have h := ν.mono (smul_ort hm_pos.le hxStar_ort) hy_ort hlow
      rwa [ν.smul, abs_of_pos hm_pos, hnxStar, mul_one, hny] at h
    have h1M : 1 ≤ Mfn y := by
      have h := ν.mono hy_ort (smul_ort hM_pos.le hxStar_ort) hhigh
      rwa [hny, ν.smul, abs_of_pos hM_pos, hnxStar, mul_one] at h
    exact ⟨hm_pos, hm1, h1M, hlow, hhigh⟩
  have hκ_step : ∀ y ∈ posOrthant N, ν y = 1 →
      κ (F y) ≤ κ y ∧ (y ≠ xStar → κ (F y) < κ y) := by
    intro y hy hny
    have hy_ort := posOrthant_subset_orthant N hy
    obtain ⟨hm_pos, hm1, h1M, hlow, hhigh⟩ := hmM_bounds y hy hny
    have hnTy := hT_norm_pos y hy_ort
    set supT : ℝ := Finset.univ.sup' hu_ne (fun i ↦ T y i / xStar i)
    set infT : ℝ := Finset.univ.inf' hu_ne (fun i ↦ T y i / xStar i)
    have hκF_eq : κ (F y) = supT / infT := by
      have hMF : Mfn (F y) = (ν (T y))⁻¹ * supT := by
        simpa [Mfn, supT, F, mul_div_assoc] using
          finset_sup'_mul_of_nonneg (inv_pos.mpr hnTy).le (fun i ↦ T y i / xStar i)
      have hmF : mfn (F y) = (ν (T y))⁻¹ * infT := by
        simpa [mfn, infT, F, mul_div_assoc] using
          finset_inf'_mul_of_nonneg (inv_pos.mpr hnTy).le (fun i ↦ T y i / xStar i)
      change Mfn (F y) / mfn (F y) = supT / infT
      rw [hMF, hmF, mul_div_mul_left _ _ (inv_ne_zero hnTy.ne')]
    have hsupT_le : supT ≤ Mfn y * lStar ∧ (1 < Mfn y → supT < Mfn y * lStar) := by
      have hM_ort := smul_ort (zero_le_one.trans h1M) hxStar_ort
      rcases eq_or_lt_of_le h1M with hM1 | hMgt
      · refine ⟨(Finset.sup'_le_iff hu_ne _).mpr fun i _ ↦ ?_, fun h ↦ absurd hM1 h.ne⟩
        have hTy := hT.mono hy_ort hxStar_ort (by simpa [← hM1] using hhigh) i
        rw [← hM1, one_mul, div_le_iff₀ (pos_at hxStar_pos i)]; simpa [hTxStar] using hTy
      · have hlt : supT < Mfn y * lStar :=
          (Finset.sup'_lt_iff hu_ne).mpr fun i _ ↦ by
            rw [div_lt_iff₀ (pos_at hxStar_pos i)]
            calc T y i ≤ T (Mfn y • xStar) i := hT.mono hy_ort hM_ort hhigh i
              _ < Mfn y * T xStar i := hT.scalable hxStar_ort hMgt i
              _ = Mfn y * lStar * xStar i := by rw [congrFun hTxStar i]; simp [mul_assoc]
        exact ⟨hlt.le, fun _ ↦ hlt⟩
    have hinfT_ge : mfn y * lStar ≤ infT ∧ (mfn y < 1 → mfn y * lStar < infT) := by
      have hm_ort := smul_ort hm_pos.le hxStar_ort
      rcases eq_or_lt_of_le hm1 with hm_eq1 | hmlt
      · refine ⟨(Finset.le_inf'_iff hu_ne _).mpr fun i _ ↦ ?_, fun h ↦ absurd hm_eq1 h.ne⟩
        have hTy := hT.mono hxStar_ort hy_ort (by simpa [hm_eq1] using hlow) i
        rw [hm_eq1, one_mul, le_div_iff₀ (pos_at hxStar_pos i)]; simpa [hTxStar] using hTy
      · have hgt : mfn y * lStar < infT :=
          (Finset.lt_inf'_iff hu_ne).mpr fun i _ ↦ by
            rw [lt_div_iff₀ (pos_at hxStar_pos i)]
            have hsc := hT.scalable hm_ort ((one_lt_inv₀ hm_pos).mpr hmlt) i
            rw [smul_smul, inv_mul_cancel₀ hm_pos.ne', one_smul] at hsc
            calc mfn y * lStar * xStar i = mfn y * T xStar i := by
                  rw [congrFun hTxStar i]; simp [mul_assoc]
              _ < T (mfn y • xStar) i := (lt_inv_mul_iff₀ hm_pos).mp hsc
              _ ≤ T y i := hT.mono hm_ort hy_ort hlow i
        exact ⟨hgt.le, fun _ ↦ hgt⟩
    have hml_pos : 0 < mfn y * lStar := mul_pos hm_pos hlStar_pos
    have hinfT_pos : 0 < infT := hml_pos.trans_le hinfT_ge.1
    have hκ_eq : (Mfn y * lStar) / (mfn y * lStar) = κ y :=
      mul_div_mul_right (Mfn y) (mfn y) hlStar_pos.ne'
    have hle : κ (F y) ≤ κ y := by
      rw [hκF_eq, ← hκ_eq]
      exact div_le_div₀ (mul_nonneg (zero_le_one.trans h1M) hlStar_pos.le)
        hsupT_le.1 hml_pos hinfT_ge.1
    refine ⟨hle, fun hne ↦ ?_⟩
    rw [hκF_eq, ← hκ_eq]
    by_cases hMgt : 1 < Mfn y
    · have hsup_nn : 0 ≤ supT :=
        (div_pos (pos_at (hT.mem_posOrthant hy_ort) ⟨0, NeZero.pos N⟩)
          (pos_at hxStar_pos _)).le.trans
          (Finset.le_sup' (fun i ↦ T y i / xStar i) (Finset.mem_univ _))
      exact (div_le_div_of_nonneg_left hsup_nn hml_pos hinfT_ge.1).trans_lt
        ((div_lt_div_iff_of_pos_right hml_pos).mpr (hsupT_le.2 hMgt))
    · have hM1 : Mfn y = 1 := le_antisymm (not_lt.mp hMgt) h1M
      have hmlt : mfn y < 1 := lt_of_le_of_ne hm1 fun hm_eq1 ↦ hne <|
        le_antisymm (by simpa [hM1] using hhigh) (by simpa [hm_eq1] using hlow)
      exact ((div_le_div_iff_of_pos_right hinfT_pos).mpr hsupT_le.1).trans_lt
        (div_lt_div_of_pos_left (mul_pos (by linarith) hlStar_pos) hml_pos (hinfT_ge.2 hmlt))
  let u : ℕ → Fin N → ℝ := fun k ↦ krauseIter T ν x₁ (k + 1)
  have hu_prop : ∀ k, u k ∈ posOrthant N ∧ ν (u k) = 1 := fun k ↦
    hF_slice (krauseIter T ν x₁ k)
      (posOrthant_subset_orthant N (hT.krauseIter_mem_posOrthant ν hx₁ k))
  have hκ_anti : Antitone (fun k ↦ κ (u k)) :=
    antitone_nat_of_succ_le fun k ↦ (hκ_step (u k) (hu_prop k).1 (hu_prop k).2).1
  have hκ_ge1 : ∀ k, 1 ≤ κ (u k) := fun k ↦ by
    obtain ⟨hm_pos, hm1, h1M, _, _⟩ := hmM_bounds (u k) (hu_prop k).1 (hu_prop k).2
    exact (one_le_div hm_pos).mpr (hm1.trans h1M)
  set L : ℝ := ⨅ k, κ (u k)
  have hκ_tendsto : Tendsto (fun k ↦ κ (u k)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hκ_anti ⟨1, by rintro _ ⟨k, rfl⟩; exact hκ_ge1 k⟩
  set R : ℝ := κ (u 0)
  have hR_pos : 0 < R := zero_lt_one.trans_le (hκ_ge1 0)
  let K : Set (Fin N → ℝ) := {y ∈ unitConeSlice ν | ∀ i, R⁻¹ * xStar i ≤ y i}
  have hK_closed : IsClosed K := by
    have hslice_eq : unitConeSlice ν = orthant N ∩ ν ⁻¹' {1} := by ext y; simp [Set.mem_inter_iff]
    have h1 := hslice_eq ▸ (isClosed_orthant N).inter (isClosed_singleton.preimage ν.continuous)
    have hlow_eq : {y : Fin N → ℝ | ∀ i, R⁻¹ * xStar i ≤ y i} =
        ⋂ i : Fin N, (fun y : Fin N → ℝ ↦ y i) ⁻¹' Set.Ici (R⁻¹ * xStar i) := by ext y; simp
    exact h1.inter (hlow_eq ▸ isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i))
  have hK_compact : IsCompact K :=
    (isCompact_unitConeSlice ν).of_isClosed_subset hK_closed fun _ hy ↦ hy.1
  have hu_mem_K : ∀ k, u k ∈ K := fun k ↦ by
    obtain ⟨hm_pos, _, h1M, hlow, _⟩ := hmM_bounds (u k) (hu_prop k).1 (hu_prop k).2
    refine ⟨mem_unitConeSlice_iff.mpr
      ⟨posOrthant_subset_orthant N (hu_prop k).1, (hu_prop k).2⟩, fun i ↦ ?_⟩
    have h1 : 1 / mfn (u k) ≤ R :=
      ((div_le_div_iff_of_pos_right hm_pos).mpr h1M).trans (hκ_anti (Nat.zero_le k))
    have hR_le : R⁻¹ ≤ mfn (u k) := by rw [inv_le_comm₀ hR_pos hm_pos]; simpa [one_div] using h1
    exact (mul_le_mul_of_nonneg_right hR_le (ort_at hxStar_ort i)).trans (hlow i)
  obtain ⟨z, hzK, φ, hφ, hu_sub⟩ := hK_compact.tendsto_subseq hu_mem_K
  have hz_slice := mem_unitConeSlice_iff.mp hzK.1
  have hz_pos : z ∈ posOrthant N := mk_pos fun i ↦
    (mul_pos (inv_pos.mpr hR_pos) (pos_at hxStar_pos i)).trans_le (hzK.2 i)
  have hM_cont : Continuous Mfn := continuous_finset_sup' fun i ↦
    (continuous_apply i : Continuous fun y : Fin N → ℝ ↦ y i).div_const (xStar i)
  have hm_cont : Continuous mfn := continuous_finset_inf' fun i ↦
    (continuous_apply i : Continuous fun y : Fin N → ℝ ↦ y i).div_const (xStar i)
  have hκ_cont_at : ∀ w ∈ posOrthant N, ContinuousAt κ w := fun w hw ↦
    hM_cont.continuousAt.div hm_cont.continuousAt
      ((Finset.lt_inf'_iff hu_ne).mpr fun i _ ↦ div_pos (pos_at hw i) (pos_at hxStar_pos i)).ne'
  have hκz_eq : κ z = L := tendsto_nhds_unique ((hκ_cont_at z hz_pos).tendsto.comp hu_sub)
    (hκ_tendsto.comp hφ.tendsto_atTop)
  have hFz_lim : Tendsto (fun j ↦ u (φ j + 1)) atTop (𝓝 (F z)) :=
    (hF_cont.continuousWithinAt hz_slice.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu_sub,
      Eventually.of_forall fun j ↦ (mem_unitConeSlice_iff.mp (hu_mem_K (φ j)).1).1⟩)
  have hκFz_eq : κ (F z) = L :=
    tendsto_nhds_unique ((hκ_cont_at (F z) (hF_slice z hz_slice.1).1).tendsto.comp hFz_lim)
      (hκ_tendsto.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop))
  have hz_eq : z = xStar := by
    by_contra hne; linarith [(hκ_step z hz_pos hz_slice.2).2 hne, hκz_eq, hκFz_eq]
  have hL_eq1 : L = 1 := by
    rw [← hκz_eq, hz_eq]
    simp [κ, Mfn, mfn, show (fun i : Fin N ↦ xStar i / xStar i) = fun _ ↦ 1 from
      funext fun i ↦ div_self (pos_at hxStar_pos i).ne']
  rw [hL_eq1] at hκ_tendsto
  have hM_tendsto : Tendsto (fun k ↦ Mfn (u k)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hκ_tendsto
      (fun k ↦ (hmM_bounds (u k) (hu_prop k).1 (hu_prop k).2).2.2.1) fun k ↦ by
        obtain ⟨hm_pos, hm1, h1M, _, _⟩ := hmM_bounds (u k) (hu_prop k).1 (hu_prop k).2
        simpa using div_le_div_of_nonneg_left (zero_le_one.trans h1M) hm_pos hm1
  have hm_tendsto : Tendsto (fun k ↦ mfn (u k)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using hκ_tendsto.inv₀ one_ne_zero) tendsto_const_nhds (fun k ↦ ?_)
      (fun k ↦ (hmM_bounds (u k) (hu_prop k).1 (hu_prop k).2).2.1)
    obtain ⟨hm_pos, _, h1M, _, _⟩ := hmM_bounds (u k) (hu_prop k).1 (hu_prop k).2
    exact (inv_div (Mfn (u k)) (mfn (u k))).trans_le
      ((div_le_div_of_nonneg_left hm_pos.le zero_lt_one h1M).trans_eq (div_one _))
  have hkrause_tendsto : Tendsto (krauseIter T ν x₁) atTop (𝓝 xStar) :=
    (tendsto_add_atTop_iff_nat 1).mp <| tendsto_pi_nhds.mpr fun i ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using hm_tendsto.mul_const (xStar i))
        (by simpa using hM_tendsto.mul_const (xStar i))
        (fun k ↦ (hmM_bounds (u k) (hu_prop k).1 (hu_prop k).2).2.2.2.1 i)
        (fun k ↦ (hmM_bounds (u k) (hu_prop k).1 (hu_prop k).2).2.2.2.2 i)
  have hT_lim : Tendsto (fun n ↦ T (krauseIter T ν x₁ n)) atTop (𝓝 (T xStar)) :=
    (hT.continuousOn.continuousWithinAt hxStar_ort).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hkrause_tendsto, Eventually.of_forall fun n ↦
        posOrthant_subset_orthant N (hT.krauseIter_mem_posOrthant ν hx₁ n)⟩)
  have hnorm_eq : ν (T xStar) = lStar := by
    rw [hTxStar, ν.smul, abs_of_pos hlStar_pos, hnxStar, mul_one]
  exact ⟨hkrause_tendsto, hnorm_eq ▸ (ν.continuous.tendsto (T xStar)).comp hT_lim⟩

end ConditionalEigenpairsAndKrause

section FixedPointsAndFeasibility

variable {N : ℕ}

/-- Uniqueness of fixed points of a standard interference mapping on `orthant N`. -/
theorem IsStandardInterference.fixedPoint_unique {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {x y : Fin N → ℝ} (hx : x ∈ orthant N) (hy : y ∈ orthant N)
    (hTx : T x = x) (hTy : T y = y) : x = y := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Subsingleton.elim x y
  · have : NeZero N := ⟨hN.ne'⟩
    have hle : ∀ {a b : Fin N → ℝ}, a ∈ orthant N → b ∈ orthant N → T a = a → T b = b → a ≤ b := by
      intro a b ha hb hTa hTb
      obtain ⟨hM_pos, ha_le, i₀, hai₀⟩ :=
        maxRatio_spec (hTa ▸ hT.mem_posOrthant ha) (hTb ▸ hT.mem_posOrthant hb)
      set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i / b i)
      have hM_le1 : M ≤ 1 := by
        by_contra hgt; push Not at hgt
        exact lt_irrefl (M * b i₀) <| calc
          M * b i₀ = T a i₀ := by rw [← hai₀, ← congrFun hTa i₀]
          _ ≤ T (M • b) i₀ := hT.mono ha (smul_ort hM_pos.le hb) ha_le i₀
          _ < M * T b i₀ := hT.scalable hb hgt i₀
          _ = M * b i₀ := by rw [congrFun hTb i₀]
      exact fun i ↦ (ha_le i).trans (mul_le_of_le_one_left (ort_at hb i) hM_le1)
    exact le_antisymm (hle hx hy hTx hTy) (hle hy hx hTy hTx)

private lemma exists_fixedPoint_of_le {T : (Fin N → ℝ) → (Fin N → ℝ)}
    (hT : IsStandardInterference T) {u : Fin N → ℝ} (hu : u ∈ orthant N) (hTu : T u ≤ u) :
    ∃ x ∈ orthant N, x ≤ u ∧ T x = x := by
  let B : Set (Fin N → ℝ) := {z ∈ orthant N | z ≤ u}
  have hB_closed : IsClosed B := by
    have heq : {z : Fin N → ℝ | z ≤ u} =
        ⋂ i : Fin N, (fun z : Fin N → ℝ ↦ z i) ⁻¹' Set.Iic (u i) := by ext z; simp [Pi.le_def]
    exact (isClosed_orthant N).inter
      (heq ▸ isClosed_iInter fun i ↦ isClosed_Iic.preimage (continuous_apply i))
  have hB_bdd : Bornology.IsBounded B := Metric.isBounded_iff_subset_closedBall 0 |>.mpr ⟨‖u‖,
    fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (norm_nonneg u)]
      intro i; rw [Real.norm_of_nonneg (ort_at hz.1 i)]
      exact (hz.2 i).trans ((le_abs_self (u i)).trans (by simpa using norm_le_pi_norm u i))⟩
  have hB_compact : IsCompact B := Metric.isCompact_of_isClosed_isBounded hB_closed hB_bdd
  have hB_convex : Convex ℝ B := fun x hx y hy a b ha hb hab ↦
    ⟨convex_orthant N hx.1 hy.1 ha hb hab, fun i ↦ (add_le_add
      (mul_le_mul_of_nonneg_left (hx.2 i) ha) (mul_le_mul_of_nonneg_left (hy.2 i) hb)).trans_eq
      (by rw [← add_mul, hab, one_mul])⟩
  let step : C(B, B) :=
    { toFun := fun z ↦ ⟨T z.1, posOrthant_subset_orthant N (hT.mem_posOrthant z.2.1),
        (hT.mono z.2.1 hu z.2.2).trans hTu⟩
      continuous_toFun := Continuous.subtype_mk
        (hT.continuousOn.comp_continuous continuous_subtype_val fun z ↦ z.2.1) _ }
  obtain ⟨x, hx⟩ := TauCeti.schauderFixedPoint_compactConvex hB_compact hB_convex
    ⟨0, zero_ort, fun i ↦ ort_at hu i⟩ step
  exact ⟨x.1, x.2.1, x.2.2, congrArg Subtype.val hx⟩

/-- **Asymptotic fixed-point characterization (`fact.tinf`, `scheduling.tex:891–894`)**:
a standard interference mapping `T` (`N ≥ 1`) admits a fixed point in `orthant N` if and only if
`nlSpectralRadius (asymptoticMap T) < 1`. -/
theorem IsStandardInterference.nonempty_fixedPoints_iff_nlSpectralRadius_lt_one [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) :
    (∃ x ∈ orthant N, T x = x) ↔ nlSpectralRadius (asymptoticMap T) < 1 := by
  have hG : IsGeneralInterference (asymptoticMap T) := hT.isGeneralInterference_asymptoticMap
  constructor
  · rintro ⟨x, hx, hTx⟩
    have hx_pos : x ∈ posOrthant N := hTx ▸ hT.mem_posOrthant hx
    have hray := hT.asymptoticMap_le_rayQuotient hx two_pos
    have hlt_coord : ∀ i : Fin N, asymptoticMap T x i < x i := fun i ↦ by
      have hsc := hT.scalable hx one_lt_two i; rw [hTx] at hsc
      exact (hray i).trans_lt ((mul_lt_mul_of_pos_left hsc (by positivity)).trans_eq (by ring))
    have hu : (Finset.univ : Finset (Fin N)).Nonempty := Finset.univ_nonempty
    set γ : ℝ := Finset.univ.sup' hu (fun i ↦ asymptoticMap T x i / x i)
    have i_init : Fin N := ⟨0, NeZero.pos N⟩
    have hγ_nn : 0 ≤ γ :=
      (div_nonneg (ort_at (hG.mem_orthant hx) i_init) (ort_at hx i_init)).trans
        (Finset.le_sup' (fun i ↦ asymptoticMap T x i / x i) (Finset.mem_univ i_init))
    have hγ_lt1 : γ < 1 :=
      (Finset.sup'_lt_iff hu).mpr fun i _ ↦ (div_lt_one (pos_at hx_pos i)).mpr (hlt_coord i)
    have hGx_le : asymptoticMap T x ≤ γ • x := fun i ↦ by
      have hsup := Finset.le_sup' (fun j ↦ asymptoticMap T x j / x j) (Finset.mem_univ i)
      simpa [Pi.smul_apply, smul_eq_mul] using (div_le_iff₀ (pos_at hx_pos i)).mp hsup
    exact (hG.nlSpectralRadius_le_of_mul_le hx_pos hγ_nn hGx_le).trans_lt hγ_lt1
  · intro hρ
    let ν : MonotoneNorm N := weightedL1Norm (ones_pos N)
    let e : Fin N → ℝ := fun _ ↦ 1
    let Gseq : ℕ → (Fin N → ℝ) → (Fin N → ℝ) :=
      fun m y ↦ asymptoticMap T y + (((m : ℝ) + 1)⁻¹ * ν y) • e
    have hGseq : ∀ m, IsGeneralInterference (Gseq m) := fun m ↦ (isGeneralInterference_def _).mpr
      ⟨hG.continuousOn.add
          ((continuousOn_const.mul ν.continuous.continuousOn).smul continuousOn_const),
        fun y hy ↦ mk_ort fun i ↦ add_nonneg (ort_at (hG.mem_orthant hy) i)
          (mul_nonneg (mul_nonneg (by positivity) (ν.nonneg y)) zero_le_one),
        fun y₁ y₂ hy₁ hy₂ hle i ↦ add_le_add (hG.mono hy₁ hy₂ hle i) (by
          simp only [Pi.smul_apply, smul_eq_mul, e, mul_one]
          exact mul_le_mul_of_nonneg_left (ν.mono hy₁ hy₂ hle) (by positivity)),
        fun y hy α hα ↦ by
          ext i; have hsm := congrFun (hG.map_smul hy hα) i
          simp only [Gseq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ν.smul, abs_of_pos hα, e,
            mul_one] at hsm ⊢
          rw [hsm]; ring⟩
    have hne_slice : (unitConeSlice ν).Nonempty := unitConeSlice_nonempty ν
    have hunif : Tendsto (fun m ↦ sSup ((fun y ↦ ν (Gseq m y - asymptoticMap T y)) ''
        unitConeSlice ν)) atTop (𝓝 0) := by
      have hbound : ∀ m, sSup ((fun y ↦ ν (Gseq m y - asymptoticMap T y)) '' unitConeSlice ν) ≤
          ((m : ℝ) + 1)⁻¹ * ν e := fun m ↦ csSup_le (hne_slice.image _) <| by
        rintro _ ⟨y, hy, rfl⟩; dsimp only [Gseq]
        rw [add_sub_cancel_left, (mem_unitConeSlice_iff.mp hy).2, mul_one, ν.smul,
          abs_of_pos (by positivity)]
      have hnn : ∀ m, 0 ≤ sSup ((fun y ↦ ν (Gseq m y - asymptoticMap T y)) ''
          unitConeSlice ν) := fun m ↦
        Real.sSup_nonneg (by rintro _ ⟨y, _, rfl⟩; exact ν.nonneg _)
      have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using h1.mul_const (ν e)) hnn hbound
    obtain ⟨m₀, hm₀⟩ := ((tendsto_order.mp
      (tendsto_nlSpectralRadius_of_uniform_unitSphere ν hGseq hG hunif)).2 1 hρ).exists
    set ρ₀ : ℝ := nlSpectralRadius (Gseq m₀)
    have hρ₀_lt1 : ρ₀ < 1 := hm₀
    obtain ⟨w, hw_ort, hw0, hGw⟩ := (hGseq m₀).exists_eigenvector_nlSpectralRadius
    have hnw_pos : 0 < ν w := ν.pos_of_ne_zero hw0
    have hw_pos : w ∈ posOrthant N := mk_pos fun i ↦ by
      have hi : asymptoticMap T w i + ((m₀ : ℝ) + 1)⁻¹ * ν w = ρ₀ * w i := by
        simpa [Gseq, e] using congrFun hGw i
      exact pos_of_mul_pos_right (hi ▸ add_pos_of_nonneg_of_pos (ort_at (hG.mem_orthant hw_ort) i)
        (mul_pos (by positivity) hnw_pos)) (nlSpectralRadius_nonneg _)
    let γ : ℝ := (ρ₀ + 1) / 2
    have hγ_lt1 : γ < 1 := by dsimp only [γ]; linarith
    have hρ₀_lt_γ : ρ₀ < γ := by dsimp only [γ]; linarith
    have hGw_lt : ∀ i : Fin N, asymptoticMap T w i < γ * w i := fun i ↦ by
      have hi : asymptoticMap T w i + ((m₀ : ℝ) + 1)⁻¹ * ν w = ρ₀ * w i := by
        simpa [Gseq, e] using congrFun hGw i
      have hle : asymptoticMap T w i ≤ ρ₀ * w i := by
        linarith [mul_pos (show (0 : ℝ) < ((m₀ : ℝ) + 1)⁻¹ by positivity) hnw_pos]
      exact hle.trans_lt (mul_lt_mul_of_pos_right hρ₀_lt_γ (pos_at hw_pos i))
    have hlim_ray := hT.tendsto_asymptoticMap hw_ort
    have hev : ∀ᶠ h : ℝ in atTop, 0 < h ∧ ∀ i : Fin N, h⁻¹ * T (h • w) i < γ * w i :=
      (eventually_gt_atTop (0 : ℝ)).and <| eventually_all.mpr fun i ↦
        (tendsto_order.mp ((tendsto_pi_nhds.mp hlim_ray) i)).2 (γ * w i) (hGw_lt i)
    obtain ⟨h₀, hh₀_pos, hh₀⟩ := hev.exists
    have hThw_le : T (h₀ • w) ≤ h₀ • w := fun i ↦ ((inv_mul_lt_iff₀ hh₀_pos).mp (hh₀ i)).le.trans
      (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (ort_at hw_ort i) hγ_lt1.le) hh₀_pos.le)
    obtain ⟨x, hx_ort, _, hTx⟩ :=
      exists_fixedPoint_of_le hT (smul_ort hh₀_pos.le hw_ort) hThw_le
    exact ⟨x, hx_ort, hTx⟩

/-- **Norm-bounded feasibility characterization (`fact.feasibility`, `scheduling.tex:897–900`)**:
a standard interference mapping `T` (`N ≥ 1`) admits a fixed point `x ∈ orthant N` with `ν x ≤ 1`
if and only if `hT.conditionalEigenvalue ν ≤ 1`. -/
theorem IsStandardInterference.exists_fixedPoint_norm_le_one_iff [NeZero N]
    {T : (Fin N → ℝ) → (Fin N → ℝ)} (hT : IsStandardInterference T) (ν : MonotoneNorm N) :
    (∃ x ∈ orthant N, T x = x ∧ ν x ≤ 1) ↔ hT.conditionalEigenvalue ν ≤ 1 := by
  set xStar : Fin N → ℝ := hT.conditionalEigenvector ν
  set lStar : ℝ := hT.conditionalEigenvalue ν
  have hxStar_pos : xStar ∈ posOrthant N := hT.conditionalEigenvector_mem_posOrthant ν
  have hxStar_ort : xStar ∈ orthant N := hT.conditionalEigenvector_mem_orthant ν
  have hnxStar : ν xStar = 1 := hT.norm_conditionalEigenvector ν
  have hTxStar : T xStar = lStar • xStar := hT.map_conditionalEigenvector ν
  constructor
  · rintro ⟨x, hx, hTx, hnx_le⟩
    have hx_pos : x ∈ posOrthant N := hTx ▸ hT.mem_posOrthant hx
    obtain ⟨hM_pos, hxStar_le, i₀, hxi₀⟩ := maxRatio_spec hxStar_pos hx_pos
    set M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ xStar i / x i)
    have h1M : 1 ≤ M := by
      have hmono := ν.mono hxStar_ort (smul_ort hM_pos.le hx) hxStar_le
      rw [hnxStar, ν.smul, abs_of_pos hM_pos] at hmono
      exact hmono.trans ((mul_le_mul_of_nonneg_left hnx_le hM_pos.le).trans_eq (mul_one M))
    have hT_M_le : T (M • x) i₀ ≤ M * x i₀ := by
      rcases eq_or_lt_of_le h1M with hM1 | hMgt
      · simp [← hM1, hTx]
      · exact (hT.scalable hx hMgt i₀).le.trans_eq (by rw [congrFun hTx i₀])
    have hkey : lStar * xStar i₀ ≤ 1 * xStar i₀ :=
      ((congrFun hTxStar i₀).symm.trans_le
        (hT.mono hxStar_ort (smul_ort hM_pos.le hx) hxStar_le i₀)).trans
        (hT_M_le.trans_eq (by rw [one_mul, hxi₀]))
    exact le_of_mul_le_mul_right hkey (pos_at hxStar_pos i₀)
  · intro hl_le
    have hTxStar_le : T xStar ≤ xStar := fun i ↦
      (congrFun hTxStar i) ▸ mul_le_of_le_one_left (ort_at hxStar_ort i) hl_le
    obtain ⟨x, hx_ort, hx_le, hTx⟩ := exists_fixedPoint_of_le hT hxStar_ort hTxStar_le
    exact ⟨x, hx_ort, hTx, (ν.mono hx_ort hxStar_ort hx_le).trans_eq hnxStar⟩

end FixedPointsAndFeasibility

section NormCoupledPairs

variable {N : ℕ}

/-- **Lemma 1 (`lemma.f`, `eq.f` in `scheduling.tex:249–267`)**: if `(h y)` is a nonempty family
of general interference functions and `(u y)` is bounded below by `δ > 0`, then
`x ↦ sInf (Set.range fun y ↦ h y x + u y)` is a standard interference function whenever it is
continuous on `orthant N`. -/
theorem isStandardInterferenceFn_iInf_add {ι : Type*} [Nonempty ι]
    {h : ι → (Fin N → ℝ) → ℝ} {u : ι → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ y, IsGeneralInterferenceFn (h y)) (hu : ∀ y, δ ≤ u y)
    (hcont : ContinuousOn (fun x ↦ sInf (Set.range fun y ↦ h y x + u y)) (orthant N)) :
    IsStandardInterferenceFn (fun x ↦ sInf (Set.range fun y ↦ h y x + u y)) := by
  have hh' : ∀ y, _ := fun y ↦ (isGeneralInterferenceFn_def (h y)).mp (hh y)
  have hbdd : ∀ x ∈ orthant N, BddBelow (Set.range fun y ↦ h y x + u y) := fun x hx ↦
    ⟨δ, by rintro _ ⟨y, rfl⟩; linarith [(hh' y).2.1 x hx, hu y]⟩
  rw [isStandardInterferenceFn_def]
  refine ⟨hcont, fun x hx ↦ hδ.trans_le <| le_csInf (Set.range_nonempty _) <| by
      rintro _ ⟨y, rfl⟩; linarith [(hh' y).2.1 x hx, hu y],
    fun x z hx hz hxz ↦ le_csInf (Set.range_nonempty _) <| by
      rintro _ ⟨y, rfl⟩
      exact (csInf_le (hbdd x hx) ⟨y, rfl⟩).trans
        (add_le_add_left ((hh' y).2.2.1 hx hz hxz) (u y)), ?_⟩
  intro x hx α hα
  have hα_pos : 0 < α := zero_lt_one.trans hα
  have hαx : α • x ∈ orthant N := smul_ort hα_pos.le hx
  have hbound : α⁻¹ * (sInf (Set.range fun y ↦ h y (α • x) + u y) + (α - 1) * δ) ≤
      sInf (Set.range fun y ↦ h y x + u y) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    rw [inv_mul_le_iff₀ hα_pos]
    linarith [csInf_le (hbdd (α • x) hαx) ⟨y, rfl⟩, (hh' y).2.2.2 hx hα_pos,
      mul_le_mul_of_nonneg_left (hu y) (sub_pos.mpr hα).le]
  linarith [(inv_mul_le_iff₀ hα_pos).mp hbound, mul_pos (sub_pos.mpr hα) hδ]

/-- **Lemma 1 (`lemma.f`, `eq.g` in `scheduling.tex:249–267`)**: if `(h y)` is a nonempty family
of general interference functions and `(u y)` is nonnegative, then for any monotone norm `ν`,
`x ↦ sInf (Set.range fun y ↦ h y x + u y * ν x)` is a general interference function whenever it
is continuous on `orthant N`. -/
theorem isGeneralInterferenceFn_iInf_add_norm {ι : Type*} [Nonempty ι]
    {h : ι → (Fin N → ℝ) → ℝ} {u : ι → ℝ} (ν : MonotoneNorm N)
    (hh : ∀ y, IsGeneralInterferenceFn (h y)) (hu : ∀ y, 0 ≤ u y)
    (hcont : ContinuousOn (fun x ↦ sInf (Set.range fun y ↦ h y x + u y * ν x)) (orthant N)) :
    IsGeneralInterferenceFn (fun x ↦ sInf (Set.range fun y ↦ h y x + u y * ν x)) := by
  have hh' : ∀ y, _ := fun y ↦ (isGeneralInterferenceFn_def (h y)).mp (hh y)
  have hbdd : ∀ x ∈ orthant N, BddBelow (Set.range fun y ↦ h y x + u y * ν x) := fun x hx ↦
    ⟨0, by rintro _ ⟨y, rfl⟩; exact add_nonneg ((hh' y).2.1 x hx) (mul_nonneg (hu y) (ν.nonneg x))⟩
  rw [isGeneralInterferenceFn_def]
  refine ⟨hcont, fun x hx ↦ le_csInf (Set.range_nonempty _) <| by
      rintro _ ⟨y, rfl⟩; exact add_nonneg ((hh' y).2.1 x hx) (mul_nonneg (hu y) (ν.nonneg x)),
    fun x z hx hz hxz ↦ le_csInf (Set.range_nonempty _) <| by
      rintro _ ⟨y, rfl⟩
      exact (csInf_le (hbdd x hx) ⟨y, rfl⟩).trans (add_le_add ((hh' y).2.2.1 hx hz hxz)
        (mul_le_mul_of_nonneg_left (ν.mono hx hz hxz) (hu y))), ?_⟩
  intro x hx α hα
  have hterm : ∀ y : ι, h y (α • x) + u y * ν (α • x) = α * (h y x + u y * ν x) := fun y ↦ by
    rw [(hh' y).2.2.2 hx hα, ν.smul, abs_of_pos hα]; ring
  apply le_antisymm
  · rw [← inv_mul_le_iff₀ hα]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    rw [inv_mul_le_iff₀ hα, ← hterm y]
    exact csInf_le (hbdd (α • x) (smul_ort hα.le hx)) ⟨y, rfl⟩
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    dsimp only; rw [hterm y]
    exact mul_le_mul_of_nonneg_left (csInf_le (hbdd x hx) ⟨y, rfl⟩) hα.le

private lemma isStandardInterferenceFn_congr_orthant {f g : (Fin N → ℝ) → ℝ}
    (hf : IsStandardInterferenceFn f) (heq : ∀ x ∈ orthant N, g x = f x) :
    IsStandardInterferenceFn g := by
  rcases (isStandardInterferenceFn_def f).mp hf with ⟨hc, hp, hm, hs⟩
  refine (isStandardInterferenceFn_def g).mpr ⟨hc.congr heq, fun x hx ↦ heq x hx ▸ hp x hx,
    fun x y hx hy hxy ↦ by rw [heq x hx, heq y hy]; exact hm hx hy hxy, fun x hx α hα ↦ ?_⟩
  rw [heq (α • x) (smul_ort (zero_lt_one.trans hα).le hx), heq x hx]; exact hs hx hα

private lemma isGeneralInterferenceFn_congr_orthant {f g : (Fin N → ℝ) → ℝ}
    (hf : IsGeneralInterferenceFn f) (heq : ∀ x ∈ orthant N, g x = f x) :
    IsGeneralInterferenceFn g := by
  rcases (isGeneralInterferenceFn_def f).mp hf with ⟨hc, hn, hm, hh⟩
  refine (isGeneralInterferenceFn_def g).mpr ⟨hc.congr heq, fun x hx ↦ heq x hx ▸ hn x hx,
    fun x y hx hy hxy ↦ by rw [heq x hx, heq y hy]; exact hm hx hy hxy, fun x hx α hα ↦ ?_⟩
  rw [heq (α • x) (smul_ort hα.le hx), heq x hx]; exact hh hx hα

/-- **Definition (`def.compatible`, `eq.siinf`, `eq.tnorm` in `scheduling.tex:272–284`)**:
`IsNormCoupledPair T TNorm ν` states that `T` is a standard interference mapping, `TNorm` is a
general interference mapping, and for each user `n` there exists a nonempty set `𝒴 n` of pairs
`(h, u)` of a general interference function `h` and scalar `u ≥ δ > 0` representing `T x n` and
`TNorm x n` via coupled infima on `orthant N`. -/
def IsNormCoupledPair (T TNorm : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N) : Prop :=
  IsStandardInterference T ∧ IsGeneralInterference TNorm ∧
    ∃ (𝒴 : Fin N → Set (((Fin N → ℝ) → ℝ) × ℝ)) (δ : ℝ),
      0 < δ ∧ (∀ n, (𝒴 n).Nonempty) ∧
      (∀ n, ∀ q ∈ 𝒴 n, IsGeneralInterferenceFn q.1 ∧ δ ≤ q.2) ∧
      (∀ n, ∀ x ∈ orthant N, T x n = sInf ((fun q ↦ q.1 x + q.2) '' 𝒴 n)) ∧
      (∀ n, ∀ x ∈ orthant N, TNorm x n = sInf ((fun q ↦ q.1 x + q.2 * ν x) '' 𝒴 n))

/-- Definitional expansion of `IsNormCoupledPair`. -/
theorem isNormCoupledPair_def (T TNorm : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N) :
    IsNormCoupledPair T TNorm ν ↔
      IsStandardInterference T ∧ IsGeneralInterference TNorm ∧
        ∃ (𝒴 : Fin N → Set (((Fin N → ℝ) → ℝ) × ℝ)) (δ : ℝ),
          0 < δ ∧ (∀ n, (𝒴 n).Nonempty) ∧
          (∀ n, ∀ q ∈ 𝒴 n, IsGeneralInterferenceFn q.1 ∧ δ ≤ q.2) ∧
          (∀ n, ∀ x ∈ orthant N, T x n = sInf ((fun q ↦ q.1 x + q.2) '' 𝒴 n)) ∧
          (∀ n, ∀ x ∈ orthant N,
            TNorm x n = sInf ((fun q ↦ q.1 x + q.2 * ν x) '' 𝒴 n)) := by rfl

/-- Universe-polymorphic indexed characterization of `IsNormCoupledPair` (`def.compatible`,
`eq.siinf`, `eq.tnorm`). -/
theorem isNormCoupledPair_iff_exists_indexed.{u}
    (T TNorm : (Fin N → ℝ) → (Fin N → ℝ)) (ν : MonotoneNorm N) :
    IsNormCoupledPair T TNorm ν ↔
      IsStandardInterference T ∧ IsGeneralInterference TNorm ∧
        ∃ (ι : Fin N → Type u) (_ : ∀ n, Nonempty (ι n))
          (h : ∀ n, ι n → (Fin N → ℝ) → ℝ) (u : ∀ n, ι n → ℝ) (δ : ℝ),
          0 < δ ∧ (∀ n y, IsGeneralInterferenceFn (h n y)) ∧ (∀ n y, δ ≤ u n y) ∧
          (∀ n, ∀ x ∈ orthant N, T x n = sInf (Set.range fun y ↦ h n y x + u n y)) ∧
          (∀ n, ∀ x ∈ orthant N, TNorm x n =
            sInf (Set.range fun y ↦ h n y x + u n y * ν x)) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨𝒴, δ, hδ, hne, hq, hT_eq, hTNorm_eq⟩
    refine ⟨fun n ↦ ULift.{u} (𝒴 n), fun n ↦ ⟨ULift.up ⟨(hne n).some, (hne n).some_mem⟩⟩,
      fun n y ↦ y.down.1.1, fun n y ↦ y.down.1.2, δ, hδ,
      fun n y ↦ (hq n y.down.1 y.down.2).1,
      fun n y ↦ (hq n y.down.1 y.down.2).2, fun n x hx ↦ ?_, fun n x hx ↦ ?_⟩
    · rw [hT_eq n x hx]; congr 1; ext r
      simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨q, hqm, hr⟩ ↦ ⟨ULift.up ⟨q, hqm⟩, hr⟩,
        fun ⟨y, hr⟩ ↦ ⟨y.down.1, y.down.2, hr⟩⟩
    · rw [hTNorm_eq n x hx]; congr 1; ext r
      simp only [Set.mem_image, Set.mem_range]
      exact ⟨fun ⟨q, hqm, hr⟩ ↦ ⟨ULift.up ⟨q, hqm⟩, hr⟩,
        fun ⟨y, hr⟩ ↦ ⟨y.down.1, y.down.2, hr⟩⟩
  · rintro ⟨ι, hne, h, u, δ, hδ, hh, hu, hT_eq, hTNorm_eq⟩
    refine ⟨fun n ↦ Set.range fun y ↦ (h n y, u n y), δ, hδ,
      fun n ↦ @Set.range_nonempty _ _ (hne n) _, ?_, fun n x hx ↦ ?_, fun n x hx ↦ ?_⟩
    · rintro n _ ⟨y, rfl⟩; exact ⟨hh n y, hu n y⟩
    · rw [hT_eq n x hx]; congr 1; ext r; simp
    · rw [hTNorm_eq n x hx]; congr 1; ext r; simp

/-- First projection: `T` is a standard interference mapping. -/
theorem IsNormCoupledPair.isStandardInterference {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) : IsStandardInterference T :=
  hPair.1

/-- Second projection: `TNorm` is a general interference mapping. -/
theorem IsNormCoupledPair.isGeneralInterference {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)}
    {ν : MonotoneNorm N} (hPair : IsNormCoupledPair T TNorm ν) : IsGeneralInterference TNorm :=
  hPair.2.1

/-- Constructor for `IsNormCoupledPair` over an arbitrary universe index family
`{ι : Fin N → Type*}`, deriving `IsStandardInterference T` and `IsGeneralInterference TNorm`
automatically from Lemma 1 (`lemma.f`) and continuity on `orthant N`. -/
theorem IsNormCoupledPair.of_continuousOn
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hcontT : ContinuousOn T (orthant N)) (hcontTNorm : ContinuousOn TNorm (orthant N))
    {ι : Fin N → Type*} (hne : ∀ n, Nonempty (ι n))
    {h : ∀ n, ι n → (Fin N → ℝ) → ℝ} {u : ∀ n, ι n → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hh : ∀ n y, IsGeneralInterferenceFn (h n y)) (hu : ∀ n y, δ ≤ u n y)
    (hT_eq : ∀ n, ∀ x ∈ orthant N, T x n = sInf (Set.range fun y ↦ h n y x + u n y))
    (hTNorm_eq : ∀ n, ∀ x ∈ orthant N,
      TNorm x n = sInf (Set.range fun y ↦ h n y x + u n y * ν x)) :
    IsNormCoupledPair T TNorm ν := by
  have hT : IsStandardInterference T := (isStandardInterference_iff_coords T).mpr fun n ↦ by
    have : Nonempty (ι n) := hne n
    have hc_n : ContinuousOn (fun x ↦ T x n) (orthant N) :=
      (continuous_apply n).continuousOn.comp hcontT (Set.mapsTo_univ _ _)
    exact isStandardInterferenceFn_congr_orthant
      (isStandardInterferenceFn_iInf_add hδ (hh n) (hu n)
        (hc_n.congr fun x hx ↦ (hT_eq n x hx).symm)) (hT_eq n)
  have hTNorm : IsGeneralInterference TNorm :=
    (isGeneralInterference_iff_coords TNorm).mpr fun n ↦ by
      have : Nonempty (ι n) := hne n
      have hc_n : ContinuousOn (fun x ↦ TNorm x n) (orthant N) :=
        (continuous_apply n).continuousOn.comp hcontTNorm (Set.mapsTo_univ _ _)
      exact isGeneralInterferenceFn_congr_orthant
        (isGeneralInterferenceFn_iInf_add_norm ν (hh n) (fun y ↦ hδ.le.trans (hu n y))
          (hc_n.congr fun x hx ↦ (hTNorm_eq n x hx).symm)) (hTNorm_eq n)
  exact (isNormCoupledPair_iff_exists_indexed T TNorm ν).mpr
    ⟨hT, hTNorm, ι, hne, h, u, δ, hδ, hh, hu, hT_eq, hTNorm_eq⟩

/-- When `x ∈ orthant N` has unit norm `ν x = 1`, `TNorm x = T x`. -/
theorem IsNormCoupledPair.apply_eq_of_norm_eq_one
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {x : Fin N → ℝ} (hx : x ∈ orthant N) (hnorm : ν x = 1) :
    TNorm x = T x := by
  obtain ⟨_, _, 𝒴, _, _, _, _, hT_eq, hTNorm_eq⟩ := hPair
  ext n; rw [hTNorm_eq n x hx, hT_eq n x hx]; simp [hnorm]

private lemma mul_csInf_range_of_pos {α : Type*} [Nonempty α] {f : α → ℝ} {c : ℝ}
    (hc : 0 < c) (hbdd : BddBelow (Set.range f)) :
    c * sInf (Set.range f) = sInf (Set.range fun y ↦ c * f y) := by
  obtain ⟨B, hB⟩ := hbdd
  have hbdd' : BddBelow (Set.range fun y ↦ c * f y) :=
    ⟨c * B, by rintro _ ⟨y, rfl⟩; exact mul_le_mul_of_nonneg_left (hB ⟨y, rfl⟩) hc.le⟩
  refine le_antisymm (le_csInf (Set.range_nonempty _) <| by
    rintro _ ⟨y, rfl⟩; exact mul_le_mul_of_nonneg_left (csInf_le ⟨B, hB⟩ ⟨y, rfl⟩) hc.le) ?_
  rw [← inv_mul_le_iff₀ hc]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩; rw [inv_mul_le_iff₀ hc]; exact csInf_le hbdd' ⟨y, rfl⟩

/-- Left-multiplying a norm-coupled pair `(T, TNorm)` by `Matrix.diagonal s` for
`s ∈ posOrthant N` preserves `IsNormCoupledPair`. -/
theorem IsNormCoupledPair.diagonal_mul
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {s : Fin N → ℝ} (hs : s ∈ posOrthant N) :
    IsNormCoupledPair (fun x ↦ Matrix.diagonal s *ᵥ T x)
      (fun x ↦ Matrix.diagonal s *ᵥ TNorm x) ν := by
  obtain ⟨hT, hTNorm, ι, hne, h, u, δ, hδ, hh, hu, hT_eq, hTNorm_eq⟩ :=
    (isNormCoupledPair_iff_exists_indexed.{0} T TNorm ν).mp hPair
  refine (isNormCoupledPair_iff_exists_indexed.{0} _ _ ν).mpr
    ⟨hT.diagonal_mul hs, hTNorm.diagonal_mul (posOrthant_subset_orthant N hs),
      ι, hne, fun n y x ↦ s n * h n y x, fun n y ↦ s n * u n y, ?_⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨δ, hδ, fun n ↦ Fin.elim0 n, fun n ↦ Fin.elim0 n,
      fun n ↦ Fin.elim0 n, fun n ↦ Fin.elim0 n⟩
  · have : NeZero N := ⟨hN.ne'⟩
    set sMin : ℝ := Finset.univ.inf' Finset.univ_nonempty s
    have hsMin_pos : 0 < sMin :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun n _ ↦ pos_at hs n
    refine ⟨sMin * δ, mul_pos hsMin_pos hδ, fun n y ↦ ?_,
      fun n y ↦ mul_le_mul (Finset.inf'_le s (Finset.mem_univ n)) (hu n y) hδ.le (pos_at hs n).le,
      fun n x hx ↦ ?_, fun n x hx ↦ ?_⟩
    · rcases (isGeneralInterferenceFn_def (h n y)).mp (hh n y) with ⟨hc, hn, hm, hhom⟩
      exact (isGeneralInterferenceFn_def _).mpr ⟨continuousOn_const.mul hc,
        fun x hx ↦ mul_nonneg (pos_at hs n).le (hn x hx),
        fun x z hx hz hxz ↦ mul_le_mul_of_nonneg_left (hm hx hz hxz) (pos_at hs n).le,
        fun x hx α hα ↦ by dsimp only; rw [hhom hx hα]; ring⟩
    · have : Nonempty (ι n) := hne n
      have hb : BddBelow (Set.range fun y ↦ h n y x + u n y) := ⟨δ, by
        rintro _ ⟨y, rfl⟩
        linarith [((isGeneralInterferenceFn_def (h n y)).mp (hh n y)).2.1 x hx, hu n y]⟩
      simp only [Matrix.mulVec_diagonal, hT_eq n x hx]
      rw [mul_csInf_range_of_pos (pos_at hs n) hb]; simp [mul_add]
    · have : Nonempty (ι n) := hne n
      have hb : BddBelow (Set.range fun y ↦ h n y x + u n y * ν x) := ⟨0, by
        rintro _ ⟨y, rfl⟩
        exact add_nonneg (((isGeneralInterferenceFn_def (h n y)).mp (hh n y)).2.1 x hx)
          (mul_nonneg (hδ.le.trans (hu n y)) (ν.nonneg x))⟩
      simp only [Matrix.mulVec_diagonal, hTNorm_eq n x hx]
      rw [mul_csInf_range_of_pos (pos_at hs n) hb]
      congr 1; ext r; simp [mul_add, mul_assoc]

/-! ### Proposition 1 (`proposition.cond_eig`) -/

private lemma isNormCoupledPair_eigenvector_core [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {z : Fin N → ℝ} (hz : z ∈ orthant N) (hz0 : z ≠ 0)
    (heig : TNorm z = nlSpectralRadius TNorm • z) :
    (ν z)⁻¹ • z = hPair.isStandardInterference.conditionalEigenvector ν ∧
      nlSpectralRadius TNorm = hPair.isStandardInterference.conditionalEigenvalue ν := by
  have hnz : 0 < ν z := ν.pos_of_ne_zero hz0
  let w : Fin N → ℝ := (ν z)⁻¹ • z
  have hw_ort : w ∈ orthant N := smul_ort (inv_pos.mpr hnz).le hz
  have hnw : ν w = 1 := by
    simp [w, ν.smul, abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']
  have hTw : T w = nlSpectralRadius TNorm • w := by
    rw [← hPair.apply_eq_of_norm_eq_one hw_ort hnw,
      hPair.isGeneralInterference.map_smul hz (inv_pos.mpr hnz), heig, smul_comm]
  exact hPair.isStandardInterference.eq_conditionalEigenpair ν ⟨hw_ort, hnw, hTw⟩

/-- **Proposition 1 (i) (`proposition.cond_eig` (i), `scheduling.tex:297`)**:
for any norm-coupled pair `(T, TNorm)`, `nlSpectralRadius TNorm` equals the conditional
eigenvalue `hPair.isStandardInterference.conditionalEigenvalue ν`. -/
theorem IsNormCoupledPair.nlSpectralRadius_eq_conditionalEigenvalue [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    nlSpectralRadius TNorm = hPair.isStandardInterference.conditionalEigenvalue ν := by
  obtain ⟨z, hz, hz0, heig⟩ := hPair.isGeneralInterference.exists_eigenvector_nlSpectralRadius
  exact (isNormCoupledPair_eigenvector_core hPair hz hz0 heig).2

/-- For any norm-coupled pair (`N ≥ 1`), `nlSpectralRadius TNorm > 0`. -/
theorem IsNormCoupledPair.nlSpectralRadius_pos [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) : 0 < nlSpectralRadius TNorm :=
  hPair.nlSpectralRadius_eq_conditionalEigenvalue ▸
    hPair.isStandardInterference.conditionalEigenvalue_pos ν

/-- **Proposition 1 (ii) (`proposition.cond_eig` (ii), `scheduling.tex:298`)**:
every nonzero eigenvector `z ∈ orthant N` of `TNorm` associated with `nlSpectralRadius TNorm`
normalizes to `(ν z)⁻¹ • z = hPair.isStandardInterference.conditionalEigenvector ν`. -/
theorem IsNormCoupledPair.eigenvector_normalized_eq [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) {z : Fin N → ℝ} (hz : z ∈ orthant N) (hz0 : z ≠ 0)
    (heig : TNorm z = nlSpectralRadius TNorm • z) :
    (ν z)⁻¹ • z = hPair.isStandardInterference.conditionalEigenvector ν :=
  (isNormCoupledPair_eigenvector_core hPair hz hz0 heig).1

/-- **Proposition 1 (iii) (`proposition.cond_eig` (iii), `scheduling.tex:299`)**:
the set of eigenvectors of `TNorm` in `orthant N \ {0}` associated with `nlSpectralRadius TNorm`
is the open positive ray `{α • x⋆ | α > 0}`. -/
theorem IsNormCoupledPair.eigenvectorSet_eq_ray [NeZero N]
    {T TNorm : (Fin N → ℝ) → (Fin N → ℝ)} {ν : MonotoneNorm N}
    (hPair : IsNormCoupledPair T TNorm ν) :
    {z ∈ orthant N | z ≠ 0 ∧ TNorm z = nlSpectralRadius TNorm • z} =
      {z : Fin N → ℝ |
        ∃ α : ℝ, 0 < α ∧ z = α • hPair.isStandardInterference.conditionalEigenvector ν} := by
  set xStar : Fin N → ℝ := hPair.isStandardInterference.conditionalEigenvector ν
  have hxStar_pos : xStar ∈ posOrthant N :=
    hPair.isStandardInterference.conditionalEigenvector_mem_posOrthant ν
  have hxStar_ort : xStar ∈ orthant N :=
    hPair.isStandardInterference.conditionalEigenvector_mem_orthant ν
  have hTNorm_xStar : TNorm xStar = nlSpectralRadius TNorm • xStar := by
    rw [hPair.apply_eq_of_norm_eq_one hxStar_ort
      (hPair.isStandardInterference.norm_conditionalEigenvector ν),
      hPair.nlSpectralRadius_eq_conditionalEigenvalue]
    exact hPair.isStandardInterference.map_conditionalEigenvector ν
  ext z; constructor
  · rintro ⟨hz, hz0, heig⟩
    have hnz : 0 < ν z := ν.pos_of_ne_zero hz0
    refine ⟨ν z, hnz, ?_⟩
    simpa [smul_smul, mul_inv_cancel₀ hnz.ne'] using
      congrArg (ν z • ·) (hPair.eigenvector_normalized_eq hz hz0 heig)
  · rintro ⟨α, hα, rfl⟩
    have hαx_pos : α • xStar ∈ posOrthant N := mk_pos fun i ↦ mul_pos hα (pos_at hxStar_pos i)
    refine ⟨posOrthant_subset_orthant N hαx_pos, pos_ne_zero hαx_pos, ?_⟩
    rw [hPair.isGeneralInterference.map_smul hxStar_ort hα, hTNorm_xStar, smul_comm]

end NormCoupledPairs

section AffineAndMaxMinSINR

variable {N K : ℕ}

private lemma absVec_of_orthant {x : Fin N → ℝ} (hx : x ∈ orthant N) : absVec x = x :=
  funext fun i ↦ (absVec_apply x i).trans (abs_of_nonneg (ort_at hx i))

private lemma vecMulVec_mulVec (u w x : Fin N → ℝ) :
    Matrix.vecMulVec u w *ᵥ x = (w ⬝ᵥ x) • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Example 2 (`example.illustration`, `scheduling.tex:288–289`)**:
for an entrywise nonnegative matrix `M`, a strictly positive vector `u ∈ posOrthant N`, and any
monotone norm `ν`, `(fun x ↦ M *ᵥ x + u, fun x ↦ M *ᵥ x + ν x • u)` forms a norm-coupled pair. -/
theorem isNormCoupledPair_affine {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ i j, 0 ≤ M i j)
    {u : Fin N → ℝ} (hu : u ∈ posOrthant N) (ν : MonotoneNorm N) :
    IsNormCoupledPair (fun x ↦ M *ᵥ x + u) (fun x ↦ M *ᵥ x + ν x • u) ν := by
  have hcontM : Continuous (fun x : Fin N → ℝ ↦ M *ᵥ x) :=
    (Matrix.mulVecLin M).toContinuousLinearMap.continuous
  have hcontT : ContinuousOn (fun x ↦ M *ᵥ x + u) (orthant N) :=
    (hcontM.add continuous_const).continuousOn
  have hcontTNorm : ContinuousOn (fun x ↦ M *ᵥ x + ν x • u) (orthant N) :=
    (hcontM.add (ν.continuous.smul continuous_const)).continuousOn
  have hGM := (isGeneralInterference_iff_coords (fun x ↦ M *ᵥ x)).mp
    (isGeneralInterference_mulVec hM)
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact IsNormCoupledPair.of_continuousOn hcontT hcontTNorm (ι := fun _ ↦ Unit)
      (fun _ ↦ ⟨()⟩) (h := fun n _ x ↦ (M *ᵥ x) n) (u := fun n _ ↦ u n)
      one_pos (fun n ↦ Fin.elim0 n) (fun n ↦ Fin.elim0 n)
      (fun n ↦ Fin.elim0 n) (fun n ↦ Fin.elim0 n)
  · have : NeZero N := ⟨hN.ne'⟩
    have hδ : 0 < Finset.univ.inf' Finset.univ_nonempty u :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun n _ ↦ pos_at hu n
    refine IsNormCoupledPair.of_continuousOn hcontT hcontTNorm (ι := fun _ ↦ Unit)
      (fun _ ↦ ⟨()⟩) (h := fun n _ x ↦ (M *ᵥ x) n) (u := fun n _ ↦ u n)
      hδ (fun n _ ↦ hGM n) (fun n _ ↦ Finset.inf'_le u (Finset.mem_univ n)) ?_ ?_
    · intro n x _
      have hrng : (Set.range fun _ : Unit ↦ (M *ᵥ x) n + u n) = {(M *ᵥ x) n + u n} := by
        ext r; simp
      rw [hrng, csInf_singleton]; rfl
    · intro n x _
      have hrng : (Set.range fun _ : Unit ↦ (M *ᵥ x) n + u n * ν x) =
          {(M *ᵥ x) n + u n * ν x} := by ext r; simp
      rw [hrng, csInf_singleton]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Exact spectral-radius identity for an affine mapping coupled with a polyhedral monotone norm:
`nlSpectralRadius (fun x ↦ M *ᵥ x + ν x • u)` equals the maximum over `k : Fin K` of
`Matrix.perronRoot (M + Matrix.vecMulVec u (w k))`. -/
theorem nlSpectralRadius_affine_polyhedral [NeZero N] [NeZero K]
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : ∀ i j, 0 ≤ M i j) {u : Fin N → ℝ} (hu : u ∈ posOrthant N)
    {ν : MonotoneNorm N} {w : Fin K → Fin N → ℝ} (hpoly : IsPolyhedralMonotoneNorm ν K w) :
    nlSpectralRadius (fun x ↦ M *ᵥ x + ν x • u) =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ Matrix.perronRoot (M + Matrix.vecMulVec u (w k))) := by
  obtain ⟨_, hw, hν_eq⟩ := isPolyhedralMonotoneNorm_iff.mp hpoly
  have hMk_nn : ∀ k : Fin K, ∀ i j : Fin N, 0 ≤ (M + Matrix.vecMulVec u (w k)) i j :=
    fun k i j ↦ add_nonneg (hM i j) (mul_nonneg (pos_at hu i).le (ort_at (hw k).1 j))
  have hMk_mul : ∀ (k : Fin K) (x : Fin N → ℝ),
      (M + Matrix.vecMulVec u (w k)) *ᵥ x = M *ᵥ x + (w k ⬝ᵥ x) • u := fun k x ↦ by
    rw [Matrix.add_mulVec, vecMulVec_mulVec]
  have hPair := isNormCoupledPair_affine hM hu ν
  apply le_antisymm
  · set xStar : Fin N → ℝ := hPair.isStandardInterference.conditionalEigenvector ν
    have hxStar_pos : xStar ∈ posOrthant N :=
      hPair.isStandardInterference.conditionalEigenvector_mem_posOrthant ν
    have hxStar_ort : xStar ∈ orthant N := posOrthant_subset_orthant N hxStar_pos
    have hnxStar : ν xStar = 1 := hPair.isStandardInterference.norm_conditionalEigenvector ν
    obtain ⟨k₀, _, hk₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin K ↦ w k ⬝ᵥ absVec xStar)
    have hdot_eq : w k₀ ⬝ᵥ xStar = ν xStar := by
      rw [hν_eq xStar, hk₀, absVec_of_orthant hxStar_ort]
    have heig_xStar : (M + Matrix.vecMulVec u (w k₀)) *ᵥ xStar =
        nlSpectralRadius (fun x ↦ M *ᵥ x + ν x • u) • xStar := by
      rw [hMk_mul, hdot_eq, hPair.apply_eq_of_norm_eq_one hxStar_ort hnxStar,
        hPair.isStandardInterference.map_conditionalEigenvector ν,
        ← hPair.nlSpectralRadius_eq_conditionalEigenvalue]
    have hρ_eq : Matrix.perronRoot (M + Matrix.vecMulVec u (w k₀)) =
        nlSpectralRadius (fun x ↦ M *ᵥ x + ν x • u) := by
      rw [← nlSpectralRadius_mulVec_eq_perronRoot (hMk_nn k₀)]
      exact (isGeneralInterference_mulVec (hMk_nn k₀)).nlSpectralRadius_eq_of_eq_smul
        hxStar_pos (nlSpectralRadius_nonneg _) heig_xStar
    exact hρ_eq ▸ Finset.le_sup'
      (fun k : Fin K ↦ Matrix.perronRoot (M + Matrix.vecMulVec u (w k))) (Finset.mem_univ k₀)
  · refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_
    rw [← nlSpectralRadius_mulVec_eq_perronRoot (hMk_nn k)]
    refine nlSpectralRadius_le_of_le (isGeneralInterference_mulVec (hMk_nn k))
      hPair.isGeneralInterference fun x hx i ↦ ?_
    have hdot_le : w k ⬝ᵥ x ≤ ν x := by
      have h1 := Finset.le_sup' (fun j : Fin K ↦ w j ⬝ᵥ absVec x) (Finset.mem_univ k)
      rwa [← hν_eq x, absVec_of_orthant hx] at h1
    rw [hMk_mul]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hdot_le (pos_at hu i).le) _

/-- **Example 1, Remark 1 & Example 3 (`example.maxmin`, `remark.maxminproblem`,
`example.clarification`, `scheduling.tex:220–240, 315–318`)**:
complete characterization of the polyhedral max-min SINR problem via the nonlinear eigenpair of
`TNorm x = M *ᵥ x + ν x • u` and equivalence with `max_k perronRoot (M + x_max⁻¹ • u (a k)ᵀ)`. -/
theorem maxminSINR_polyhedral_characterization [NeZero N] [NeZero K]
    {x_max : ℝ} (hx_max : 0 < x_max) {a : Fin K → Fin N → ℝ} (ha : ∀ k i, 0 ≤ a k i)
    {b : Fin N → ℝ} (hb : b ∈ posOrthant N) {C : Matrix (Fin N) (Fin N) ℝ} (hC : ∀ i j, 0 ≤ C i j)
    {σ : Fin N → ℝ} (hσ : σ ∈ posOrthant N)
    {ν : MonotoneNorm N} (hpoly : IsPolyhedralMonotoneNorm ν K (fun k ↦ x_max⁻¹ • a k)) :
    let M : Matrix (Fin N) (Fin N) ℝ := Matrix.diagonal b⁻¹ * Cᵀ
    let u : Fin N → ℝ := Matrix.diagonal b⁻¹ *ᵥ σ
    let T : (Fin N → ℝ) → (Fin N → ℝ) := fun x ↦ M *ᵥ x + u
    let TNorm : (Fin N → ℝ) → (Fin N → ℝ) := fun x ↦ M *ᵥ x + ν x • u
    0 < nlSpectralRadius TNorm ∧
      (∃ xStar ∈ posOrthant N,
        IsConditionalEigenpair T ν xStar (nlSpectralRadius TNorm) ∧
        TNorm xStar = nlSpectralRadius TNorm • xStar ∧ (∀ k, a k ⬝ᵥ xStar ≤ x_max) ∧
        (∀ n, b n * xStar n / ((Cᵀ *ᵥ xStar + σ) n) = (nlSpectralRadius TNorm)⁻¹) ∧
        (∃ kStar : Fin K,
          Matrix.perronRoot (M + x_max⁻¹ • Matrix.vecMulVec u (a kStar)) =
            nlSpectralRadius TNorm ∧
          (M + x_max⁻¹ • Matrix.vecMulVec u (a kStar)) *ᵥ xStar =
            nlSpectralRadius TNorm • xStar)) ∧
      (∀ x ∈ orthant N, (∀ k, a k ⬝ᵥ x ≤ x_max) → ∀ γ : ℝ, 0 < γ →
        (∀ n, γ ≤ b n * x n / ((Cᵀ *ᵥ x + σ) n)) → γ ≤ (nlSpectralRadius TNorm)⁻¹) ∧
      nlSpectralRadius TNorm = Finset.univ.sup' Finset.univ_nonempty
        (fun k : Fin K ↦ Matrix.perronRoot (M + x_max⁻¹ • Matrix.vecMulVec u (a k))) := by
  intro M u T TNorm
  have hM : ∀ i j, 0 ≤ M i j := fun i j ↦ by
    simp only [M, Matrix.diagonal_mul, Pi.inv_apply, Matrix.transpose_apply]
    exact mul_nonneg (inv_pos.mpr (pos_at hb i)).le (hC j i)
  have hu : u ∈ posOrthant N := mk_pos fun i ↦ by
    simp only [u, Matrix.mulVec_diagonal, Pi.inv_apply]
    exact mul_pos (inv_pos.mpr (pos_at hb i)) (pos_at hσ i)
  have hTx_apply : ∀ (x : Fin N → ℝ) (n : Fin N),
      T x n = (b n)⁻¹ * ((Cᵀ *ᵥ x + σ) n) := fun x n ↦ by
    have hmul : M *ᵥ x = Matrix.diagonal b⁻¹ *ᵥ (Cᵀ *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    simp only [T, u, hmul, Pi.add_apply, Matrix.mulVec_diagonal, Pi.inv_apply, mul_add]
  have hdenom_pos : ∀ x ∈ orthant N, ∀ n : Fin N, 0 < (Cᵀ *ᵥ x + σ) n := fun x hx n ↦ by
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    exact add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC j n) (ort_at hx j)) (pos_at hσ n)
  have hPair : IsNormCoupledPair T TNorm ν := isNormCoupledPair_affine hM hu ν
  have hρ_pos : 0 < nlSpectralRadius TNorm := hPair.nlSpectralRadius_pos
  obtain ⟨_, _, hν_eq⟩ := isPolyhedralMonotoneNorm_iff.mp hpoly
  refine ⟨hρ_pos, ?_, ?_, ?_⟩
  · set xStar : Fin N → ℝ := hPair.isStandardInterference.conditionalEigenvector ν
    have hxStar_pos : xStar ∈ posOrthant N :=
      hPair.isStandardInterference.conditionalEigenvector_mem_posOrthant ν
    have hxStar_ort : xStar ∈ orthant N := posOrthant_subset_orthant N hxStar_pos
    have hnxStar : ν xStar = 1 := hPair.isStandardInterference.norm_conditionalEigenvector ν
    have heigT : IsConditionalEigenpair T ν xStar (nlSpectralRadius TNorm) :=
      hPair.nlSpectralRadius_eq_conditionalEigenvalue ▸
        hPair.isStandardInterference.isConditionalEigenpair ν
    have heigTNorm : TNorm xStar = nlSpectralRadius TNorm • xStar :=
      (hPair.apply_eq_of_norm_eq_one hxStar_ort hnxStar).trans heigT.2.2
    have habs : absVec xStar = xStar := absVec_of_orthant hxStar_ort
    have hfeas : ∀ k : Fin K, a k ⬝ᵥ xStar ≤ x_max := fun k ↦ by
      have h1 :=
        Finset.le_sup' (fun j : Fin K ↦ (x_max⁻¹ • a j) ⬝ᵥ absVec xStar) (Finset.mem_univ k)
      rwa [← hν_eq xStar, habs, hnxStar, smul_dotProduct, smul_eq_mul,
        inv_mul_le_iff₀ hx_max, mul_one] at h1
    have hsinr : ∀ n : Fin N,
        b n * xStar n / ((Cᵀ *ᵥ xStar + σ) n) = (nlSpectralRadius TNorm)⁻¹ := fun n ↦ by
      have hn : (b n)⁻¹ * ((Cᵀ *ᵥ xStar + σ) n) = nlSpectralRadius TNorm * xStar n :=
        (hTx_apply xStar n).symm.trans (congrFun heigT.2.2 n)
      have hbn : b n ≠ 0 := (pos_at hb n).ne'
      have hdn : (Cᵀ *ᵥ xStar + σ) n ≠ 0 := (hdenom_pos xStar hxStar_ort n).ne'
      have hρn : nlSpectralRadius TNorm ≠ 0 := hρ_pos.ne'
      rw [div_eq_iff hdn, (inv_mul_eq_iff_eq_mul₀ hbn).mp hn]; field_simp
    obtain ⟨kStar, _, hkStar⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k : Fin K ↦ (x_max⁻¹ • a k) ⬝ᵥ absVec xStar)
    have hdot_kStar : x_max⁻¹ * (a kStar ⬝ᵥ xStar) = ν xStar := by
      rw [hν_eq xStar, hkStar, habs, smul_dotProduct, smul_eq_mul]
    have hMkStar_eig : (M + x_max⁻¹ • Matrix.vecMulVec u (a kStar)) *ᵥ xStar =
        nlSpectralRadius TNorm • xStar := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec, smul_smul, hdot_kStar]
      exact heigTNorm
    have hMkStar_nn : ∀ i j : Fin N,
        0 ≤ (M + x_max⁻¹ • Matrix.vecMulVec u (a kStar)) i j := fun i j ↦
      add_nonneg (hM i j)
        (mul_nonneg (inv_pos.mpr hx_max).le (mul_nonneg (pos_at hu i).le (ha kStar j)))
    have hMkStar_ρ : Matrix.perronRoot (M + x_max⁻¹ • Matrix.vecMulVec u (a kStar)) =
        nlSpectralRadius TNorm :=
      (nlSpectralRadius_mulVec_eq_perronRoot hMkStar_nn).symm.trans <|
        (isGeneralInterference_mulVec hMkStar_nn).nlSpectralRadius_eq_of_eq_smul
          hxStar_pos hρ_pos.le hMkStar_eig
    exact ⟨xStar, hxStar_pos, heigT, heigTNorm, hfeas, hsinr, kStar, hMkStar_ρ, hMkStar_eig⟩
  · intro x hx hfeas γ hγ hsinr_ge
    have hx_pos : x ∈ posOrthant N := mk_pos fun n ↦ by
      have hd := hdenom_pos x hx n
      exact pos_of_mul_pos_right ((mul_pos hγ hd).trans_le ((le_div_iff₀ hd).mp (hsinr_ge n)))
        (pos_at hb n).le
    have hnx_le : ν x ≤ 1 := by
      rw [hν_eq x]
      refine (Finset.sup'_le_iff Finset.univ_nonempty _).mpr fun k _ ↦ ?_
      rw [absVec_of_orthant hx, smul_dotProduct, smul_eq_mul, inv_mul_le_iff₀ hx_max, mul_one]
      exact hfeas k
    have hTNorm_le : TNorm x ≤ γ⁻¹ • x := fun n ↦ by
      have hd := hdenom_pos x hx n
      have h1 : γ * ((Cᵀ *ᵥ x + σ) n) ≤ b n * x n := (le_div_iff₀ hd).mp (hsinr_ge n)
      have h2 : (Cᵀ *ᵥ x + σ) n ≤ b n * (γ⁻¹ * x n) := by
        linarith [(le_inv_mul_iff₀ hγ).mpr h1, show γ⁻¹ * (b n * x n) = b n * (γ⁻¹ * x n) by ring]
      have hTxn : T x n ≤ γ⁻¹ * x n := by
        rw [hTx_apply]
        exact (mul_le_mul_of_nonneg_left h2 (inv_pos.mpr (pos_at hb n)).le).trans_eq
          (inv_mul_cancel_left₀ (pos_at hb n).ne' _)
      have hle_T : TNorm x n ≤ T x n := by
        simp only [TNorm, T, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_le_add_right (mul_le_of_le_one_left (pos_at hu n).le hnx_le) _
      exact hle_T.trans hTxn
    exact (le_inv_comm₀ hγ hρ_pos).mpr
      (hPair.isGeneralInterference.nlSpectralRadius_le_of_mul_le hx_pos (inv_pos.mpr hγ).le
        hTNorm_le)
  · rw [nlSpectralRadius_affine_polyhedral hM hu hpoly]
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun k _ ↦ ?_
    congr 2; ext i j; simp [Matrix.vecMulVec_apply, mul_left_comm]

end AffineAndMaxMinSINR

attribute [nolint defsWithUnderscore]
  IsConditionalEigenpair IsStandardInterference.conditionalEigenvector
  IsStandardInterference.conditionalEigenvalue krauseIter IsNormCoupledPair

end Papers.arxiv_2507_23707
