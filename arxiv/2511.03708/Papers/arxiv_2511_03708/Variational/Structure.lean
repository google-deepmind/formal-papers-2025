module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.Variational.Objective

import Mathlib.Analysis.Convex.Combination

/-!
# Subdifferential Structure, Boundary Normal Cone, and Interiority

Establishes the convex-analytic structure of the variational objective `psiObj` on `uGrid M` for
general compact margin knowledge sets `K ⊆ marginKnowledgeSet d β` with `#K ≥ 2`, and specializes
to `marginKnowledgeSet d β`:

1. Explicit affine-branch gradients `branchGrad` and the exact Danskin convex-hull subdifferential
   formula for `psiObj`.
2. Full branch activity (`lemma_no_missing_dir`) whenever `0 ∈ ∂ψ_{M, K}(u)`.
3. Explicit active-facet conic representation of `Optimization.normalCone (uGrid M) u` generated
   by `gridNormal`.
4. Strict suboptimality of collapsed grid coordinates (`branchPayoff_lt_psiObj_of_uExt_eq`,
   `lemma_active_lessthan_max`), interiority of minimizers (`isMinOn_psiObj_mem_uGridInterior`),
   existence of an antitone active margin sequence (`exists_active_margin_seq_of_isMinOn`), and
   the structural characterization (`proposition_opt_prop`).

## Main declarations

- `Papers.arxiv_2511_03708.branchGrad`,
  `Papers.arxiv_2511_03708.subdifferential_branchPayoff`,
  `Papers.arxiv_2511_03708.subdifferential_psiObj`
- `Papers.arxiv_2511_03708.lemma_no_missing_dir`
- `Papers.arxiv_2511_03708.gridNormal`, `Papers.arxiv_2511_03708.mem_uGrid_iff_uExt_le`,
  `Papers.arxiv_2511_03708.normalCone_uGrid_eq`
- `Papers.arxiv_2511_03708.branchPayoff_lt_psiObj_of_uExt_eq`,
  `Papers.arxiv_2511_03708.lemma_active_lessthan_max`,
  `Papers.arxiv_2511_03708.isMinOn_psiObj_mem_uGridInterior`,
  `Papers.arxiv_2511_03708.exists_active_margin_seq_of_isMinOn`,
  `Papers.arxiv_2511_03708.proposition_opt_prop`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 3.3: convexity, interiority of minimizers, positive
  optimal value, and non-increasing active margin sequence `{α_i}`.
- Appendix B: subdifferential of `ψ_M`,
  no-missing-direction property, and explicit conic representation of `N_{U_M}(u)`.
- Appendix B.1: boundary contradiction and interiority of
  every minimizer.

## Formalization Notes

None.
-/

public section

open Optimization Real Set
open scoped BigOperators ENNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2511_03708

/-! ### Affine-branch gradients and subdifferential of `psiObj` -/

section Subdifferential

private lemma finset_sum_smul_apply {ι : Type*} {n : ℕ} (s : Finset ι) (w : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    (∑ r ∈ s, w r • z r) k = ∑ r ∈ s, w r * z r k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, ih]

/-- Gradient vector `g_i(γ) ∈ ℝ^{M-1}` of the `i`-th affine branch `u ↦ u_{i+1} - γ u_i`:
`e_1` for `i = 0`, `e_{i+1} - γ e_i` for `1 ≤ i ≤ M - 2`, and `-γ e_{M-1}` for `i = M - 1`. -/
noncomputable def branchGrad (M : ℕ) (i : Fin M) (g : ℝ) : EuclideanSpace ℝ (Fin (M - 1)) :=
  (WithLp.equiv 2 (Fin (M - 1) → ℝ)).symm fun k : Fin (M - 1) ↦
    (if k.val = i.val then (1 : ℝ) else 0) - (if k.val + 1 = i.val then g else 0)

/-- Definitional formula for `branchGrad`. -/
theorem branchGrad_def (M : ℕ) (i : Fin M) (g : ℝ) :
    branchGrad M i g =
      (WithLp.equiv 2 (Fin (M - 1) → ℝ)).symm fun k : Fin (M - 1) ↦
        (if k.val = i.val then (1 : ℝ) else 0) - (if k.val + 1 = i.val then g else 0) := by rfl

@[simp, grind =]
theorem branchGrad_apply (M : ℕ) (i : Fin M) (g : ℝ) (k : Fin (M - 1)) :
    branchGrad M i g k =
      (if k.val = i.val then (1 : ℝ) else 0) - (if k.val + 1 = i.val then g else 0) := by
  simp [branchGrad_def]

@[simp]
theorem branchGrad_zero {M : ℕ} (hM : 1 ≤ M) (g : ℝ) :
    branchGrad M ⟨0, hM⟩ g = branchGrad M ⟨0, hM⟩ 0 := by
  ext k; simp

private lemma uExt_sub_eq_sum {M : ℕ} (hM : 1 ≤ M) (x y : EuclideanSpace ℝ (Fin (M - 1)))
    {m : ℕ} (hm : m ≤ M) :
    uExt M y m - uExt M x m =
      ∑ k : Fin (M - 1), (if k.val + 1 = m then (1 : ℝ) else 0) * (y k - x k) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · by_cases hlt : m < M
    · let k₀ : Fin (M - 1) := ⟨m - 1, by omega⟩
      have hm_eq : m = k₀.val + 1 := by dsimp [k₀]; omega
      rw [hm_eq, uExt_succ, uExt_succ]
      have hsum : ∑ k : Fin (M - 1),
            (if k.val + 1 = k₀.val + 1 then (1 : ℝ) else 0) * (y k - x k) =
          ∑ k : Fin (M - 1), if k = k₀ then y k - x k else 0 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : k = k₀
        · subst hk; simp
        · have hne : k.val ≠ k₀.val := fun h ↦ hk (Fin.ext h)
          simp [hk, hne]
      rw [hsum, Finset.sum_ite_eq' Finset.univ k₀]
      simp
    · have hmM : m = M := by omega
      rw [hmM, uExt_M hM, uExt_M hM, sub_self]
      symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : k.val + 1 ≠ M := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim, zero_mul]

/-- Exact linear increment identity for `etaBranchOfGamma`. -/
theorem etaBranchOfGamma_sub_eq_inner {M : ℕ} (hM : 1 ≤ M) (i : Fin M) (g : ℝ)
    (x y : EuclideanSpace ℝ (Fin (M - 1))) :
    etaBranchOfGamma M i y g - etaBranchOfGamma M i x g =
      ⟪y - x, branchGrad M i g⟫ := by
  rw [etaBranchOfGamma_def, etaBranchOfGamma_def]
  have h1 := uExt_sub_eq_sum hM x y (m := i.val + 1) (by omega)
  have h2 := uExt_sub_eq_sum hM x y (m := i.val) (by omega)
  have hdiff : (uExt M y (i.val + 1) - g * uExt M y i.val) -
        (uExt M x (i.val + 1) - g * uExt M x i.val) =
      (uExt M y (i.val + 1) - uExt M x (i.val + 1)) -
        g * (uExt M y i.val - uExt M x i.val) := by ring
  rw [hdiff, h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_eq : (k.val + 1 = i.val + 1) ↔ (k.val = i.val) := ⟨by omega, by omega⟩
  rw [branchGrad_apply, PiLp.sub_apply]
  simp only [hk_eq, RCLike.inner_apply, conj_trivial]
  split_ifs <;> ring

/-- Exact affine increment identity for `branchPayoff` on `paramSet M hM K`. -/
theorem branchPayoff_sub_eq_inner {d M : ℕ} (hM : 1 ≤ M) (β : ℝ) {K : Set ℝ≥0∞}
    {p : Fin M × ℝ≥0∞} (hp : p ∈ paramSet M hM K) (x y : EuclideanSpace ℝ (Fin (M - 1))) :
    branchPayoff d M β p y - branchPayoff d M β p x =
      ⟪y - x, branchGrad M p.1 (if p.2 = ⊤ then 0 else batchGamma d β p.2)⟫ := by
  rw [branchPayoff_def, branchPayoff_def]
  by_cases htop : p.2 = ⊤
  · have hp1 : p.1 = ⟨0, hM⟩ := by
      rw [paramSet_def] at hp
      rcases hp with ⟨_, _, hne⟩ | ⟨hp1, _⟩
      · exact (hne htop).elim
      · exact Set.mem_singleton_iff.mp hp1
    have h0y : etaBranchOfGamma M ⟨0, hM⟩ y 0 = uExt M y 1 := by
      rw [etaBranchOfGamma_def, zero_mul, sub_zero]
    have h0x : etaBranchOfGamma M ⟨0, hM⟩ x 0 = uExt M x 1 := by
      rw [etaBranchOfGamma_def, zero_mul, sub_zero]
    rw [htop, hp1, etaBranch_zero_top hM β y, etaBranch_zero_top hM β x,
      EReal.toReal_coe, EReal.toReal_coe]
    simp only [↓reduceIte]
    linarith [etaBranchOfGamma_sub_eq_inner hM ⟨0, hM⟩ 0 x y]
  · simp only [htop, ↓reduceIte]
    rw [etaBranch_of_ne_top _ _ htop, etaBranch_of_ne_top _ _ htop,
      EReal.toReal_coe, EReal.toReal_coe]
    linarith [etaBranchOfGamma_sub_eq_inner hM p.1 (batchGamma d β p.2) x y]

private lemma subdifferential_eq_singleton_of_affine {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {x₀ g₀ : H}
    (haff : ∀ y : H, f y - f x₀ = ⟪y - x₀, g₀⟫) :
    TauCeti.subdifferential (innerₗ H) (fun x ↦ (f x : EReal)) x₀ = {g₀} := by
  ext v
  rw [TauCeti.mem_subdifferential_coe_iff, Set.mem_singleton_iff]
  refine ⟨fun hv ↦ ?_, fun hv y ↦ ?_⟩
  · have h1 := hv (x₀ + (v - g₀))
    have h2 := haff (x₀ + (v - g₀))
    rw [add_sub_cancel_left, innerₗ_apply_apply] at h1
    rw [add_sub_cancel_left] at h2
    have hle : ⟪v - g₀, v - g₀⟫ ≤ 0 := by
      have : ⟪v - g₀, v⟫ - ⟪v - g₀, g₀⟫ ≤ 0 := by linarith
      rwa [← inner_sub_right] at this
    rw [real_inner_self_eq_norm_sq] at hle
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg (v - g₀)])
      (norm_nonneg _)))
  · subst hv
    rw [innerₗ_apply_apply]
    linarith [haff y]

/-- Singleton subdifferential of `branchPayoff` on `paramSet M hM K`. -/
theorem subdifferential_branchPayoff {d M : ℕ} (hM : 1 ≤ M) (β : ℝ) {K : Set ℝ≥0∞}
    {p : Fin M × ℝ≥0∞} (hp : p ∈ paramSet M hM K) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (M - 1))))
        (fun x ↦ (branchPayoff d M β p x : EReal)) u =
      {branchGrad M p.1 (if p.2 = ⊤ then 0 else batchGamma d β p.2)} :=
  subdifferential_eq_singleton_of_affine (branchPayoff_sub_eq_inner hM β hp u)

private lemma convexOn_branchPayoff_of_mem {d M : ℕ} (hM : 1 ≤ M) (β : ℝ) {K : Set ℝ≥0∞}
    {p : Fin M × ℝ≥0∞} (hp : p ∈ paramSet M hM K) :
    ConvexOn ℝ Set.univ (branchPayoff d M β p) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  let g₀ := branchGrad M p.1 (if p.2 = ⊤ then 0 else batchGamma d β p.2)
  have hx := branchPayoff_sub_eq_inner (d := d) hM β hp 0 x
  have hy := branchPayoff_sub_eq_inner (d := d) hM β hp 0 y
  have hxy := branchPayoff_sub_eq_inner (d := d) hM β hp 0 (a • x + b • y)
  rw [sub_zero] at hx hy hxy
  have hin : ⟪a • x + b • y, g₀⟫ = a * ⟪x, g₀⟫ + b * ⟪y, g₀⟫ := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  dsimp only [g₀] at hin
  simp only [smul_eq_mul]
  exact (show branchPayoff d M β p (a • x + b • y) =
      a * branchPayoff d M β p x + b * branchPayoff d M β p y by
    linear_combination hxy - a * hx - b * hy + hin - branchPayoff d M β p 0 * hab).le

/-- Exact convex-hull subdifferential formula for `psiObj` via compact Danskin calculus. -/
theorem subdifferential_psiObj {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) (u : EuclideanSpace ℝ (Fin (M - 1))) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (M - 1))))
        (fun x ↦ (psiObj d M β K x : EReal)) u =
      convexHull ℝ (⋃ p ∈ Optimization.activeSupSet (paramSet M hM K) (branchPayoff d M β) u,
        {branchGrad M p.1 (if p.2 = ⊤ then 0 else batchGamma d β p.2)}) := by
  have hfn : (fun x ↦ (psiObj d M β K x : EReal)) =
      fun x ↦ (Optimization.supEnvelope (paramSet M hM K) (branchPayoff d M β) x : EReal) :=
    funext fun x ↦ congrArg (fun r : ℝ ↦ (r : EReal))
      (psiObj_eq_supEnvelope hd hM hβ0 hK_ne hK_comp hK_sub x)
  rw [hfn, Optimization.subdifferential_innerₗ_supEnvelope_eq_convexHull
    (paramSet_nonempty hM hK_ne) (paramSet_isCompact hM hβ0 hK_comp hK_sub)
    (fun p hp ↦ convexOn_branchPayoff_of_mem hM β hp)
    (fun x ↦ continuousOn_branchPayoff hd hM hβ0 hK_sub x) u]
  congr 1
  ext g₀
  simp only [Set.mem_iUnion]
  refine exists_congr fun p ↦ exists_congr fun hp ↦ ?_
  rw [subdifferential_branchPayoff hM β (Optimization.activeSupSet_subset _ _ _ hp) u]

/-- Parameters `(i, α) ∈ paramSet M hM K` with `1 ≤ i.val` satisfy `α ≠ ⊤` and `α ≤ d / β`. -/
theorem paramSet_ne_top_and_le {d M : ℕ} (hM : 1 ≤ M) {β : ℝ} {K : Set ℝ≥0∞}
    (hK_sub : K ⊆ marginKnowledgeSet d β) {p : Fin M × ℝ≥0∞} (hp : p ∈ paramSet M hM K)
    (hi : 1 ≤ p.1.val) :
    p.2 ∈ K ∧ p.2 ≠ ⊤ ∧ p.2 ≤ ENNReal.ofReal ((d : ℝ) / β) := by
  rw [paramSet_def] at hp
  rcases hp with ⟨_, hpK, hne⟩ | ⟨hp1, _⟩
  · have hmem := hK_sub hpK
    rw [marginKnowledgeSet_def] at hmem
    rcases hmem with ⟨_, hle⟩ | htop
    · exact ⟨hpK, hne, hle⟩
    · exact (hne (Set.mem_singleton_iff.mp htop)).elim
  · have h0 : p.1.val = 0 := congrArg Fin.val (Set.mem_singleton_iff.mp hp1)
    omega

private lemma weighted_branchGrad_sum_apply {ι : Type*} [Fintype ι] {M : ℕ}
    (w : ι → ℝ) (idx : ι → Fin M) (g : ι → ℝ) (k : Fin (M - 1)) :
    (∑ r : ι, w r • branchGrad M (idx r) (g r)) k =
      (∑ r ∈ Finset.univ.filter (fun r ↦ idx r = ⟨k.val, by omega⟩), w r) -
        (∑ r ∈ Finset.univ.filter (fun r ↦ idx r = ⟨k.val + 1, by omega⟩), w r * g r) := by
  rw [finset_sum_smul_apply, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [branchGrad_apply]
  by_cases h1 : idx r = ⟨k.val, by omega⟩
  · rw [h1]
    have h2 : (⟨k.val, by omega⟩ : Fin M) ≠ ⟨k.val + 1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    simp only [↓reduceIte, h2, Nat.add_eq_left, one_ne_zero]
    ring
  · have hk1 : k.val ≠ (idx r).val := fun h ↦ h1 (Fin.ext h.symm)
    by_cases h2 : idx r = ⟨k.val + 1, by omega⟩
    · rw [h2]
      have h1' : (⟨k.val + 1, by omega⟩ : Fin M) ≠ ⟨k.val, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hk1' : k.val ≠ k.val + 1 := by omega
      simp only [h1', ↓reduceIte, hk1']
      ring
    · have hk2 : k.val + 1 ≠ (idx r).val := fun h ↦ h2 (Fin.ext h.symm)
      simp only [h1, h2, hk1, hk2, ↓reduceIte]
      ring

/-- No-missing-direction property: if `0 ∈ ∂ψ_{M, K}(u)`, then every batch branch `i : Fin M`
is attained at some `α ∈ K`. -/
theorem lemma_no_missing_dir {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) {u : EuclideanSpace ℝ (Fin (M - 1))}
    (h0 : (0 : EuclideanSpace ℝ (Fin (M - 1))) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (M - 1))))
        (fun x ↦ (psiObj d M β K x : EReal)) u) :
    ∀ i : Fin M, ∃ α ∈ K,
      (i, α) ∈ Optimization.activeSupSet (paramSet M (by omega) K) (branchPayoff d M β) u ∧
        etaBranch d M β i u α - (oracleExponent d M β α : EReal) =
          (psiObj d M β K u : EReal) ∧
        (1 ≤ i.val → α ≠ ⊤ ∧ α ≤ ENNReal.ofReal ((d : ℝ) / β)) := by
  classical
  have hM1 : 1 ≤ M := by omega
  rw [subdifferential_psiObj hd hM1 hβ0 hK_ne hK_comp hK_sub u,
    mem_convexHull_iff_exists_fintype] at h0
  obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hz_sum⟩ := h0
  have hp_ex : ∀ r : ι, ∃ p ∈ Optimization.activeSupSet (paramSet M hM1 K)
      (branchPayoff d M β) u,
      z r = branchGrad M p.1 (if p.2 = ⊤ then 0 else batchGamma d β p.2) := by
    intro r
    simpa using hz_mem r
  choose p hp_act hp_eq using hp_ex
  let g : ι → ℝ := fun r ↦ if (p r).2 = ⊤ then 0 else batchGamma d β (p r).2
  let W : Fin M → ℝ := fun i ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ (p r).1 = i), w r
  let G : Fin M → ℝ := fun i ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ (p r).1 = i), w r * g r
  have hg_pos : ∀ r : ι, 1 ≤ (p r).1.val → 0 < g r := fun r hr1 ↦ by
    obtain ⟨_, hne, hle⟩ := paramSet_ne_top_and_le hM1 hK_sub
      (Optimization.activeSupSet_subset _ _ _ (hp_act r)) hr1
    dsimp [g]
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    have hmem := batchGamma_mem_gammaInterval hd hβ0 hle
    rw [gammaInterval_def] at hmem
    exact lt_of_lt_of_le (gMin_pos hd hβ0) hmem.1
  have hWG_zero : ∀ i : Fin M, 1 ≤ i.val → (G i = 0 ↔ W i = 0) := fun i hi1 ↦ by
    constructor
    · intro hG0
      have hterm0 : ∀ r ∈ Finset.univ.filter (fun r ↦ (p r).1 = i), w r * g r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r hr ↦ by
          have hr_eq : (p r).1 = i := (Finset.mem_filter.mp hr).2
          exact mul_nonneg (hw_nn r) (hg_pos r (hr_eq ▸ hi1)).le).mp hG0
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr_eq : (p r).1 = i := (Finset.mem_filter.mp hr).2
      exact (mul_eq_zero.mp (hterm0 r hr)).resolve_right (hg_pos r (hr_eq ▸ hi1)).ne'
    · intro hW0
      have hterm0 : ∀ r ∈ Finset.univ.filter (fun r ↦ (p r).1 = i), w r = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hw_nn r).mp hW0
      exact Finset.sum_eq_zero fun r hr ↦ by rw [hterm0 r hr, zero_mul]
  have hcoord : ∀ k : Fin (M - 1), W ⟨k.val, by omega⟩ = G ⟨k.val + 1, by omega⟩ := fun k ↦ by
    have hk0 : (∑ r : ι, w r • branchGrad M (p r).1 (g r)) k = 0 := by
      have hz_eq : (∑ r : ι, w r • branchGrad M (p r).1 (g r)) = ∑ r : ι, w r • z r :=
        Finset.sum_congr rfl fun r _ ↦ by rw [hp_eq r]
      rw [hz_eq, hz_sum]; simp
    rw [weighted_branchGrad_sum_apply] at hk0
    dsimp [W, G]
    linarith
  have hW_iff_zero : ∀ m : ℕ, (hm : m < M) → (W ⟨m, hm⟩ = 0 ↔ W ⟨0, hM1⟩ = 0) := by
    intro m
    induction m with
    | zero => intro _; exact Iff.rfl
    | succ m ih =>
      intro hm
      have hstep := hcoord ⟨m, by omega⟩
      rw [← ih (by omega), hstep]
      exact (hWG_zero ⟨m + 1, hm⟩ (show 1 ≤ (⟨m + 1, hm⟩ : Fin M).val by simp)).symm
  have hW_sum : ∑ i : Fin M, W i = 1 := by
    dsimp [W]
    rw [← Finset.sum_biUnion]
    · convert hw_sum
      ext r; simp
    · intro i _ j _ hij
      exact Finset.disjoint_filter.mpr fun r _ hi hj ↦ hij (hi.symm.trans hj)
  have hW0_ne : W ⟨0, hM1⟩ ≠ 0 := by
    intro h0_eq
    have hall : ∀ i : Fin M, W i = 0 := fun i ↦ (hW_iff_zero i.val i.isLt).mpr h0_eq
    have : ∑ i : Fin M, W i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    linarith
  intro i
  have hWi_ne : W i ≠ 0 := fun hi0 ↦ hW0_ne ((hW_iff_zero i.val i.isLt).mp hi0)
  obtain ⟨r, hr, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hWi_ne
  have hpr_i : (p r).1 = i := (Finset.mem_filter.mp hr).2
  have hp_pair : (i, (p r).2) = p r := Prod.ext hpr_i.symm rfl
  have hp_mem : (i, (p r).2) ∈ Optimization.activeSupSet (paramSet M hM1 K)
      (branchPayoff d M β) u := hp_pair.symm ▸ hp_act r
  have hp_param : (i, (p r).2) ∈ paramSet M hM1 K :=
    Optimization.activeSupSet_subset _ _ _ hp_mem
  have hαK : (p r).2 ∈ K := by
    rw [paramSet_def] at hp_param
    rcases hp_param with ⟨_, hK, _⟩ | ⟨_, hK, _⟩ <;> exact hK
  have hval_eq : etaBranch d M β i u (p r).2 - (oracleExponent d M β (p r).2 : EReal) =
      (psiObj d M β K u : EReal) := by
    have hact := (Optimization.mem_activeSupSet_iff.mp hp_mem).2
    rw [← psiObj_eq_supEnvelope hd hM1 hβ0 hK_ne hK_comp hK_sub u] at hact
    have hact_coe := congrArg ((↑) : ℝ → EReal) hact
    rwa [coe_branchPayoff_of_mem_paramSet hp_param u] at hact_coe
  refine ⟨(p r).2, hαK, hp_mem, hval_eq, fun hi1 ↦ ?_⟩
  obtain ⟨_, hne, hle⟩ := paramSet_ne_top_and_le hM1 hK_sub hp_param hi1
  exact ⟨hne, hle⟩

end Subdifferential

/-! ### Conic representation of the normal cone of `uGrid M` -/

section NormalCone

/-- Outer-normal generator `d_j = e_{j-1} - e_j ∈ ℝ^{M-1}` (`e_0 = e_M = 0`) corresponding to
the facet constraint `u_j ≤ u_{j+1}` on `uGrid M`. -/
noncomputable def gridNormal (M : ℕ) (j : Fin M) : EuclideanSpace ℝ (Fin (M - 1)) :=
  (WithLp.equiv 2 (Fin (M - 1) → ℝ)).symm fun k : Fin (M - 1) ↦
    (if k.val + 1 = j.val then (1 : ℝ) else 0) - (if k.val = j.val then 1 else 0)

/-- Definitional formula for `gridNormal`. -/
theorem gridNormal_def (M : ℕ) (j : Fin M) :
    gridNormal M j =
      (WithLp.equiv 2 (Fin (M - 1) → ℝ)).symm fun k : Fin (M - 1) ↦
        (if k.val + 1 = j.val then (1 : ℝ) else 0) - (if k.val = j.val then 1 else 0) := by rfl

@[simp, grind =]
theorem gridNormal_apply (M : ℕ) (j : Fin M) (k : Fin (M - 1)) :
    gridNormal M j k =
      (if k.val + 1 = j.val then (1 : ℝ) else 0) - (if k.val = j.val then 1 else 0) := by
  simp [gridNormal_def]

/-- Characterization of `uGrid M` by the `M` consecutive linear inequalities
`uExt M u j.val ≤ uExt M u (j.val + 1)`. -/
theorem mem_uGrid_iff_uExt_le {M : ℕ} (hM : 1 ≤ M) {u : EuclideanSpace ℝ (Fin (M - 1))} :
    u ∈ uGrid M ↔ ∀ j : Fin M, uExt M u j.val ≤ uExt M u (j.val + 1) := by
  rw [mem_uGrid_iff]
  constructor
  · rintro ⟨hmono, hbnd⟩ j
    rcases eq_or_ne j.val 0 with hj0 | hj0
    · rw [hj0, uExt_zero]
      by_cases hM2 : 2 ≤ M
      · rw [uExt_one hM2]
        exact (hbnd ⟨0, by omega⟩).1
      · have hM_eq : M = 1 := by omega
        subst hM_eq
        rw [uExt_M le_rfl]
        norm_num
    · by_cases hlt : j.val + 1 < M
      · have h1 : uExt M u j.val = u ⟨j.val - 1, by omega⟩ := by
          simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using
            uExt_succ u ⟨j.val - 1, by omega⟩
        have h2 : uExt M u (j.val + 1) = u ⟨j.val, by omega⟩ :=
          uExt_succ u ⟨j.val, by omega⟩
        rw [h1, h2]
        exact hmono (Fin.mk_le_mk.mpr (by omega))
      · have hjM : j.val + 1 = M := by omega
        have h1 : uExt M u j.val = u ⟨j.val - 1, by omega⟩ := by
          simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)] using
            uExt_succ u ⟨j.val - 1, by omega⟩
        rw [hjM, uExt_M hM, h1]
        exact (hbnd ⟨j.val - 1, by omega⟩).2
  · intro hstep
    have hmono_ext : ∀ a b : ℕ, a ≤ b → b ≤ M → uExt M u a ≤ uExt M u b := by
      intro a b hab hbM
      obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction c with
      | zero => simp
      | succ c ih =>
        exact (ih (by omega) (by omega)).trans (hstep ⟨a + c, by omega⟩)
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩
    · rw [← uExt_succ u i, ← uExt_succ u j]
      exact hmono_ext (i.val + 1) (j.val + 1) (by omega) (by omega)
    · rw [← uExt_zero M u, ← uExt_succ u i]
      exact hmono_ext 0 (i.val + 1) (by omega) (by omega)
    · rw [← uExt_succ u i, ← uExt_M hM u]
      exact hmono_ext (i.val + 1) M (by omega) le_rfl

/-- Inner product of `gridNormal M j` with `y - x`. -/
theorem inner_gridNormal_sub {M : ℕ} (hM : 1 ≤ M) (j : Fin M)
    (x y : EuclideanSpace ℝ (Fin (M - 1))) :
    ⟪gridNormal M j, y - x⟫ =
      (uExt M y j.val - uExt M y (j.val + 1)) - (uExt M x j.val - uExt M x (j.val + 1)) := by
  have h1 := uExt_sub_eq_sum hM x y (m := j.val) (by omega)
  have h2 := uExt_sub_eq_sum hM x y (m := j.val + 1) (by omega)
  have hdiff : (uExt M y j.val - uExt M y (j.val + 1)) -
        (uExt M x j.val - uExt M x (j.val + 1)) =
      (uExt M y j.val - uExt M x j.val) -
        (uExt M y (j.val + 1) - uExt M x (j.val + 1)) := by ring
  rw [hdiff, h1, h2, ← Finset.sum_sub_distrib, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_eq : (k.val + 1 = j.val + 1) ↔ (k.val = j.val) := ⟨by omega, by omega⟩
  rw [gridNormal_apply, PiLp.sub_apply]
  simp only [hk_eq, RCLike.inner_apply, conj_trivial]
  ring

/-- Coordinates of a linear combination `∑ j, lam j • gridNormal M j` are consecutive
differences `lam (k + 1) - lam k`. -/
theorem sum_smul_gridNormal_apply {M : ℕ} (lam : Fin M → ℝ) (k : Fin (M - 1)) :
    (∑ j : Fin M, lam j • gridNormal M j) k =
      lam ⟨k.val + 1, by omega⟩ - lam ⟨k.val, by omega⟩ := by
  rw [finset_sum_smul_apply]
  simp_rw [gridNormal_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ j : Fin M, lam j * (if k.val + 1 = j.val then (1 : ℝ) else 0) =
      lam ⟨k.val + 1, by omega⟩ := by
    have heq : (fun j : Fin M ↦ lam j * (if k.val + 1 = j.val then (1 : ℝ) else 0)) =
        fun j : Fin M ↦ if j = ⟨k.val + 1, by omega⟩ then lam j else 0 := by
      ext j
      by_cases hj : j = ⟨k.val + 1, by omega⟩
      · subst hj; simp
      · have hne : k.val + 1 ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
        simp [hj, hne]
    rw [heq, Finset.sum_ite_eq' Finset.univ]
    simp
  have h2 : ∑ j : Fin M, lam j * (if k.val = j.val then (1 : ℝ) else 0) =
      lam ⟨k.val, by omega⟩ := by
    have heq : (fun j : Fin M ↦ lam j * (if k.val = j.val then (1 : ℝ) else 0)) =
        fun j : Fin M ↦ if j = ⟨k.val, by omega⟩ then lam j else 0 := by
      ext j
      by_cases hj : j = ⟨k.val, by omega⟩
      · subst hj; simp
      · have hne : k.val ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
        simp [hj, hne]
    rw [heq, Finset.sum_ite_eq' Finset.univ]
    simp
  rw [h1, h2]

/-- Explicit conic representation of the normal cone `N_{U_M}(u)` for `u ∈ uGrid M`. -/
theorem normalCone_uGrid_eq {M : ℕ} (hM : 1 ≤ M) {u : EuclideanSpace ℝ (Fin (M - 1))}
    (hu : u ∈ uGrid M) :
    Optimization.normalCone (uGrid M) u =
      {n | ∃ lam : Fin M → ℝ, (∀ j, 0 ≤ lam j) ∧
        (∀ j, uExt M u (j.val + 1) ≠ uExt M u j.val → lam j = 0) ∧
        n = ∑ j : Fin M, lam j • gridNormal M j} := by
  have hu_step := (mem_uGrid_iff_uExt_le hM).mp hu
  ext n
  rw [Optimization.mem_normalCone_iff, Set.mem_ofPred_eq]
  refine ⟨fun ⟨_, hn⟩ ↦ ?_, fun ⟨lam, hlam_nn, hlam_cs, hn_eq⟩ ↦ ⟨hu, fun y hy ↦ ?_⟩⟩
  · have hsum_gaps : ∑ j : Fin M, (uExt M u (j.val + 1) - uExt M u j.val) = 1 := by
      rw [Fin.sum_univ_eq_sum_range (fun m ↦ uExt M u (m + 1) - uExt M u m) M,
        Finset.sum_range_sub (fun m ↦ uExt M u m) M, uExt_M hM, uExt_zero, sub_zero]
    have hex_pos : ∃ j₀ : Fin M, 0 < uExt M u (j₀.val + 1) - uExt M u j₀.val := by
      by_contra hall
      push Not at hall
      have : ∑ j : Fin M, (uExt M u (j.val + 1) - uExt M u j.val) ≤ 0 :=
        Finset.sum_nonpos fun j _ ↦ hall j
      linarith
    obtain ⟨j₀, hj₀_pos⟩ := hex_pos
    let pref : ℕ → ℝ := fun m ↦ ∑ r ∈ Finset.range m, if hr : r < M - 1 then n ⟨r, hr⟩ else 0
    let lam : Fin M → ℝ := fun j ↦ pref j.val - pref j₀.val
    have hn_recon : n = ∑ j : Fin M, lam j • gridNormal M j := by
      ext k
      rw [sum_smul_gridNormal_apply]
      dsimp [lam, pref]
      rw [Finset.sum_range_succ]
      simp [k.isLt]
    let blockVec (a b : ℕ) : EuclideanSpace ℝ (Fin (M - 1)) :=
      (WithLp.equiv 2 (Fin (M - 1) → ℝ)).symm fun k : Fin (M - 1) ↦
        if a ≤ k.val ∧ k.val < b then (1 : ℝ) else 0
    have hinner_block : ∀ {a b : ℕ}, a ≤ b → b ≤ M - 1 →
        ⟪n, blockVec a b⟫ = pref b - pref a := by
      intro a b hab hb
      dsimp [pref]
      rw [← Finset.sum_Ico_eq_sub _ hab, PiLp.inner_apply]
      have hfilt : ∑ k : Fin (M - 1), ⟪n k, blockVec a b k⟫ =
          ∑ k ∈ Finset.univ.filter (fun k : Fin (M - 1) ↦ a ≤ k.val ∧ k.val < b), n k := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [blockVec, WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial]
        split_ifs <;> ring
      rw [hfilt]
      refine Finset.sum_bij (fun k _ ↦ k.val)
        (fun k hk ↦ Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
        (fun k₁ _ k₂ _ h ↦ Fin.ext h)
        (fun r hr ↦ by
          have hr' := Finset.mem_Ico.mp hr
          exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩, rfl⟩)
        (fun k _ ↦ by simp [k.isLt])
    have huExt_shift : ∀ {a b : ℕ} (_hab : a < b) (hb : b ≤ M - 1) (c : ℝ) {m : ℕ}
        (_hm : m ≤ M),
        uExt M (u + c • blockVec a b) m =
          uExt M u m + c * (if a < m ∧ m ≤ b then 1 else 0) := by
      intro a b _ hb c m _
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · by_cases hlt : m < M
        · let k : Fin (M - 1) := ⟨m - 1, by omega⟩
          have hm_eq : m = k.val + 1 := by dsimp [k]; omega
          have hcond : (a ≤ k.val ∧ k.val < b) ↔ (a < m ∧ m ≤ b) := by omega
          rw [hm_eq, uExt_succ, uExt_succ]
          simp [blockVec, ← hm_eq, hcond]
        · have hmM : m = M := by omega
          rw [hmM]
          have hfalse : ¬ (a < M ∧ M ≤ b) := by omega
          simp [uExt_M hM, hfalse]
    have hpert_mem : ∀ {a b : ℕ} (hab : a < b) (hb : b ≤ M - 1) (c : ℝ),
        0 ≤ (uExt M u (a + 1) - uExt M u a) + c →
        0 ≤ (uExt M u (b + 1) - uExt M u b) - c →
        u + c • blockVec a b ∈ uGrid M := by
      intro a b hab hb c hca hcb
      rw [mem_uGrid_iff_uExt_le hM]
      intro r
      rw [huExt_shift hab hb c (by omega), huExt_shift hab hb c (by omega)]
      by_cases hra : r.val = a
      · have h1 : a < r.val + 1 ∧ r.val + 1 ≤ b := by omega
        have h2 : ¬ (a < r.val ∧ r.val ≤ b) := by omega
        simp only [h1, and_self, ↓reduceIte, mul_one, h2, mul_zero, add_zero]
        rw [hra]; linarith
      · by_cases hrb : r.val = b
        · have h1 : ¬ (a < r.val + 1 ∧ r.val + 1 ≤ b) := by omega
          have h2 : a < r.val ∧ r.val ≤ b := by omega
          simp only [h1, ↓reduceIte, mul_zero, add_zero, h2, and_self, mul_one]
          rw [hrb]; linarith
        · have heq : (a < r.val + 1 ∧ r.val + 1 ≤ b) ↔ (a < r.val ∧ r.val ≤ b) := by omega
          simp only [heq]
          linarith [hu_step r]
    have hlam_props : ∀ j : Fin M,
        0 ≤ lam j ∧ (uExt M u (j.val + 1) ≠ uExt M u j.val → lam j = 0) := by
      intro j
      rcases lt_trichotomy j.val j₀.val with hlt | heq | hgt
      · let c₀ := uExt M u (j₀.val + 1) - uExt M u j₀.val
        have hy_mem : u + c₀ • blockVec j.val j₀.val ∈ uGrid M :=
          hpert_mem hlt (by omega) c₀
            (by linarith [hu_step j]) (by dsimp [c₀]; linarith)
        have hin1 := hn (u + c₀ • blockVec j.val j₀.val) hy_mem
        rw [add_sub_cancel_left, real_inner_smul_right,
          hinner_block hlt.le (by omega)] at hin1
        have hlam_eq : lam j = -(pref j₀.val - pref j.val) := by dsimp [lam]; ring
        have hnn : 0 ≤ lam j := by nlinarith [hj₀_pos]
        refine ⟨hnn, fun hne ↦ ?_⟩
        let cj := uExt M u (j.val + 1) - uExt M u j.val
        have hcj_pos : 0 < cj := lt_of_le_of_ne (sub_nonneg.mpr (hu_step j))
          (sub_ne_zero.mpr hne).symm
        have hy2_mem : u + (-cj) • blockVec j.val j₀.val ∈ uGrid M :=
          hpert_mem hlt (by omega) (-cj) (by dsimp [cj]; linarith) (by linarith)
        have hin2 := hn (u + (-cj) • blockVec j.val j₀.val) hy2_mem
        rw [add_sub_cancel_left, real_inner_smul_right,
          hinner_block hlt.le (by omega)] at hin2
        nlinarith
      · have h0 : lam j = 0 := by dsimp [lam]; rw [heq, sub_self]
        exact ⟨h0.ge, fun _ ↦ h0⟩
      · let c₀ := uExt M u (j₀.val + 1) - uExt M u j₀.val
        have hy_mem : u + (-c₀) • blockVec j₀.val j.val ∈ uGrid M :=
          hpert_mem hgt (by omega) (-c₀)
            (by dsimp [c₀]; linarith) (by linarith [hu_step j])
        have hin1 := hn (u + (-c₀) • blockVec j₀.val j.val) hy_mem
        rw [add_sub_cancel_left, real_inner_smul_right,
          hinner_block hgt.le (by omega)] at hin1
        have hlam_eq : lam j = pref j.val - pref j₀.val := rfl
        have hnn : 0 ≤ lam j := by nlinarith [hj₀_pos]
        refine ⟨hnn, fun hne ↦ ?_⟩
        let cj := uExt M u (j.val + 1) - uExt M u j.val
        have hcj_pos : 0 < cj := lt_of_le_of_ne (sub_nonneg.mpr (hu_step j))
          (sub_ne_zero.mpr hne).symm
        have hy2_mem : u + cj • blockVec j₀.val j.val ∈ uGrid M :=
          hpert_mem hgt (by omega) cj (by linarith) (by dsimp [cj]; linarith)
        have hin2 := hn (u + cj • blockVec j₀.val j.val) hy2_mem
        rw [add_sub_cancel_left, real_inner_smul_right,
          hinner_block hgt.le (by omega)] at hin2
        nlinarith
    exact ⟨lam, fun j ↦ (hlam_props j).1, fun j hj ↦ (hlam_props j).2 hj, hn_recon⟩
  · have hy_step := (mem_uGrid_iff_uExt_le hM).mp hy
    rw [hn_eq, sum_inner]
    refine Finset.sum_nonpos fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_gridNormal_sub hM]
    by_cases heq : uExt M u (j.val + 1) = uExt M u j.val
    · rw [heq, sub_self, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (by linarith [hy_step j])
    · rw [hlam_cs j heq, zero_mul]

end NormalCone

/-! ### Boundary strict suboptimality, interiority of minimizers, and active margins -/

section InteriorityAndActiveSeq

/-- Every minimizer of `psiObj` on `uGrid M` attains `optExp`. -/
theorem psiObj_eq_optExp_of_isMinOn {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) {u : EuclideanSpace ℝ (Fin (M - 1))}
    (hu : u ∈ uGrid M) (hmin : IsMinOn (psiObj d M β K) (uGrid M) u) :
    psiObj d M β K u = optExp d M β K := by
  obtain ⟨u₀, hu₀, hmin₀, hopt₀⟩ := exists_isMinOn_psiObj hd hM hβ0 hK_ne hK_comp hK_sub
  exact le_antisymm (hopt₀ ▸ hmin hu₀) (hopt₀ ▸ hmin₀ hu)

/-- Lower bound `optExp ≤ psiObj` on `uGrid M`. -/
theorem optExp_le_psiObj_of_mem_uGrid {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_sub : K ⊆ marginKnowledgeSet d β) {u : EuclideanSpace ℝ (Fin (M - 1))}
    (hu : u ∈ uGrid M) :
    optExp d M β K ≤ psiObj d M β K u := by
  obtain ⟨u₀, _, hmin₀, hopt₀⟩ := exists_isMinOn_psiObj hd hM hβ0 hK_ne hK_comp hK_sub
  exact hopt₀ ▸ hmin₀ hu

/-- On any boundary point `u ∈ uGrid M` with `uExt M u (j.val + 1) = uExt M u j.val`, every
feasible branch parameter `(j, α) ∈ paramSet M hM K` is strictly below `psiObj d M β K u`
whenever `#K ≥ 2`. -/
theorem branchPayoff_lt_psiObj_of_uExt_eq {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {K : Set ℝ≥0∞} (hK_nontriv : ∃ α₁ ∈ K, ∃ α₂ ∈ K, α₁ ≠ α₂)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ marginKnowledgeSet d β)
    {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M) {j : Fin M}
    (hj : uExt M u (j.val + 1) = uExt M u j.val) {α : ℝ≥0∞}
    (hp : (j, α) ∈ paramSet M (by omega) K) :
    etaBranch d M β j u α - (oracleExponent d M β α : EReal) < (psiObj d M β K u : EReal) := by
  have hM1 : 1 ≤ M := by omega
  rcases hK_nontriv with ⟨α₁, hα₁, α₂, hα₂, hne12⟩
  have hK_ne : K.Nonempty := ⟨α₁, hα₁⟩
  have hpsi_pos : 0 < psiObj d M β K u :=
    (optExp_pos_of_nontrivial hd hM hβ0 ⟨α₁, hα₁, α₂, hα₂, hne12⟩ hK_comp hK_sub).trans_le
      (optExp_le_psiObj_of_mem_uGrid hd hM1 hβ0 hK_ne hK_comp hK_sub hu)
  by_cases htop : α = ⊤
  · have hj0 : j = ⟨0, hM1⟩ := by
      rw [paramSet_def] at hp
      rcases hp with ⟨_, _, hne⟩ | ⟨hj0, _⟩
      · exact (hne htop).elim
      · exact Set.mem_singleton_iff.mp hj0
    subst htop hj0
    have hu1 : uExt M u 1 = 0 := by simpa using hj
    rw [etaBranch_zero_top hM1 β u, hu1, oracleExponent_top, ← EReal.coe_sub,
      EReal.coe_lt_coe_iff]
    linarith
  · have hαK : α ∈ K := by
      rw [paramSet_def] at hp
      rcases hp with ⟨_, hK, _⟩ | ⟨_, hK, _⟩ <;> exact hK
    have hle_d : α ≤ ENNReal.ofReal ((d : ℝ) / β) := by
      have hm := hK_sub hαK
      rw [marginKnowledgeSet_def] at hm
      rcases hm with ⟨_, hle⟩ | ht
      · exact hle
      · exact (htop (Set.mem_singleton_iff.mp ht)).elim
    have hg_mem := batchGamma_mem_gammaInterval hd hβ0 hle_d
    rw [gammaInterval_def] at hg_mem
    set g := batchGamma d β α
    have hg_pos : 0 < g := lt_of_lt_of_le (gMin_pos hd hβ0) hg_mem.1
    have hg_lt1 : g < 1 := lt_of_le_of_lt hg_mem.2 (gMax_lt_one hd hβ0)
    have hh_pos : 0 < hFun M g := by
      rw [hFun_eq_inv_geomPoly hg_lt1.ne, inv_pos]
      linarith [geomPoly_pos hM1 hg_pos.le]
    rw [etaBranch_of_ne_top _ _ htop, oracleExponent_def,
      ite_eq_right_iff.mpr fun h ↦ (htop h).elim, ← EReal.coe_sub, EReal.coe_lt_coe_iff]
    have hu_step := (mem_uGrid_iff_uExt_le hM1).mp hu
    have hu_nn : 0 ≤ uExt M u j.val := by
      have hmono : ∀ m : ℕ, m ≤ M → 0 ≤ uExt M u m := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m ih => intro hm; exact (ih (by omega)).trans (hu_step ⟨m, by omega⟩)
      exact hmono j.val (by omega)
    rcases eq_or_lt_of_le hu_nn with huj0 | huj_pos
    · rw [etaBranchOfGamma_def, hj, ← huj0, mul_zero, sub_zero]
      linarith
    · classical
      let S : Finset ℕ := (Finset.range j.val).filter fun k ↦ uExt M u k < uExt M u j.val
      have hj_pos : 0 < j.val := by
        by_contra hj0
        have : j.val = 0 := by omega
        rw [this, uExt_zero] at huj_pos
        exact lt_irrefl 0 huj_pos
      have hS_ne : S.Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_pos, by simpa using huj_pos⟩⟩
      let k := S.max' hS_ne
      have hk_mem : k ∈ S := Finset.max'_mem S hS_ne
      have hk_lt_j : k < j.val := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
      have hk_val_lt : uExt M u k < uExt M u j.val := (Finset.mem_filter.mp hk_mem).2
      have hk1_eq : uExt M u (k + 1) = uExt M u j.val := by
        rcases eq_or_lt_of_le (show k + 1 ≤ j.val by omega) with heq | hlt
        · rw [heq]
        · have hnot : k + 1 ∉ S := fun hm ↦
            Nat.not_succ_le_self k (Finset.le_max' S (k + 1) hm)
          have hge : uExt M u j.val ≤ uExt M u (k + 1) := by
            by_contra hlt_val; push Not at hlt_val
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt_val⟩)
          have hmono : ∀ a b : ℕ, a ≤ b → b ≤ M → uExt M u a ≤ uExt M u b := by
            intro a b hab hbM
            obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hab
            induction c with
            | zero => simp
            | succ c ih => exact (ih (by omega) (by omega)).trans (hu_step ⟨a + c, by omega⟩)
          exact le_antisymm (hmono (k + 1) j.val hlt.le (by omega)) hge
      let i' : Fin M := ⟨k, by omega⟩
      have hp' : (i', α) ∈ paramSet M hM1 K := by
        rw [paramSet_def]
        exact Or.inl ⟨Set.mem_univ _, hαK, htop⟩
      have hsup := psiObj_eq_supEnvelope hd hM1 hβ0 hK_ne hK_comp hK_sub u
      have hle_sup := Optimization.le_supEnvelope (paramSet_isCompact hM1 hβ0 hK_comp hK_sub)
        (continuousOn_branchPayoff hd hM1 hβ0 hK_sub u) hp'
      rw [← hsup, branchPayoff_def, etaBranch_of_ne_top _ _ htop, EReal.toReal_coe,
        oracleExponent_def, ite_eq_right_iff.mpr fun h ↦ (htop h).elim] at hle_sup
      have hlt_eta : etaBranchOfGamma M j u g < etaBranchOfGamma M i' u g := by
        rw [etaBranchOfGamma_def, etaBranchOfGamma_def, hj]
        dsimp [i']
        rw [hk1_eq]
        nlinarith
      linarith

/-- Every minimizer of `psiObj` on `uGrid M` (`#K ≥ 2`) lies strictly in the interior
`uGridInterior M` and satisfies the unconstrained Fermat condition `0 ∈ ∂ψ_{M, K}(u)`. -/
theorem isMinOn_psiObj_mem_uGridInterior {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {K : Set ℝ≥0∞} (hK_nontriv : ∃ α₁ ∈ K, ∃ α₂ ∈ K, α₁ ≠ α₂)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ marginKnowledgeSet d β)
    {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hmin : IsMinOn (psiObj d M β K) (uGrid M) u) :
    u ∈ uGridInterior M ∧
      (0 : EuclideanSpace ℝ (Fin (M - 1))) ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (M - 1))))
          (fun x ↦ (psiObj d M β K x : EReal)) u := by
  classical
  have hM1 : 1 ≤ M := by omega
  rcases hK_nontriv with ⟨α₁, hα₁, α₂, hα₂, hne12⟩
  have hK_ne : K.Nonempty := ⟨α₁, hα₁⟩
  have hkkt :=
    (Optimization.isMinOn_iff_zero_mem_subdifferential_add_normalCone_of_finiteDimensional
      (convex_uGrid M) (convexOn_psiObj hd hM1 hβ0 hK_ne hK_comp hK_sub) hu).mp hmin
  rw [Set.mem_add] at hkkt
  obtain ⟨v, hv_sub, n, hn_cone, hvn0⟩ := hkkt
  rw [normalCone_uGrid_eq hM1 hu, Set.mem_ofPred_eq] at hn_cone
  obtain ⟨lam, hlam_nn, hlam_cs, hn_eq⟩ := hn_cone
  have hv_mem := hv_sub
  rw [subdifferential_psiObj hd hM1 hβ0 hK_ne hK_comp hK_sub u,
    mem_convexHull_iff_exists_fintype] at hv_mem
  obtain ⟨ι, _, w, z, hw_nn, hw_sum, hz_mem, hz_sum⟩ := hv_mem
  have hp_ex : ∀ r : ι, ∃ p ∈ Optimization.activeSupSet (paramSet M hM1 K)
      (branchPayoff d M β) u,
      z r = branchGrad M p.1 (if p.2 = ⊤ then 0 else batchGamma d β p.2) := by
    intro r; simpa using hz_mem r
  choose p hp_act hp_eq using hp_ex
  let g : ι → ℝ := fun r ↦ if (p r).2 = ⊤ then 0 else batchGamma d β (p r).2
  let W : Fin M → ℝ := fun i ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ (p r).1 = i), w r
  let G : Fin M → ℝ := fun i ↦ ∑ r ∈ Finset.univ.filter (fun r ↦ (p r).1 = i), w r * g r
  have hg_nn : ∀ r : ι, 0 ≤ g r := fun r ↦ by
    dsimp [g]
    split_ifs with htop
    · exact le_rfl
    · have hp_param := Optimization.activeSupSet_subset _ _ _ (hp_act r)
      have hαK : (p r).2 ∈ K := by
        rw [paramSet_def] at hp_param
        rcases hp_param with ⟨_, hK, _⟩ | ⟨_, hK, _⟩ <;> exact hK
      have hm := hK_sub hαK
      rw [marginKnowledgeSet_def] at hm
      rcases hm with ⟨_, hle⟩ | ht
      · have hmem := batchGamma_mem_gammaInterval hd hβ0 hle
        rw [gammaInterval_def] at hmem
        exact (gMin_pos hd hβ0).le.trans hmem.1
      · exact (htop (Set.mem_singleton_iff.mp ht)).elim
  have hW_nn : ∀ i : Fin M, 0 ≤ W i := fun i ↦ Finset.sum_nonneg fun r _ ↦ hw_nn r
  have hG_nn : ∀ i : Fin M, 0 ≤ G i := fun i ↦
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw_nn r) (hg_nn r)
  have hno_act_of_eq : ∀ j : Fin M, uExt M u (j.val + 1) = uExt M u j.val →
      W j = 0 ∧ G j = 0 := by
    intro j hj
    have hempty : Finset.univ.filter (fun r : ι ↦ (p r).1 = j) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro r _ hrj
      have hp_pair : (j, (p r).2) = p r := Prod.ext hrj.symm rfl
      have hp_j : (j, (p r).2) ∈ Optimization.activeSupSet (paramSet M hM1 K)
          (branchPayoff d M β) u := hp_pair.symm ▸ hp_act r
      have hact_eq := (Optimization.mem_activeSupSet_iff.mp hp_j).2
      rw [← psiObj_eq_supEnvelope hd hM1 hβ0 hK_ne hK_comp hK_sub u] at hact_eq
      have hact_coe := congrArg ((↑) : ℝ → EReal) hact_eq
      rw [coe_branchPayoff_of_mem_paramSet (Optimization.activeSupSet_subset _ _ _ hp_j) u]
        at hact_coe
      have hlt := branchPayoff_lt_psiObj_of_uExt_eq hd hM hβ0
        ⟨α₁, hα₁, α₂, hα₂, hne12⟩ hK_comp hK_sub hu hj
        (Optimization.activeSupSet_subset _ _ _ hp_j)
      exact hlt.ne hact_coe
    exact ⟨by simp [W, hempty], by simp [G, hempty]⟩
  have hcoord : ∀ k : Fin (M - 1),
      (W ⟨k.val, by omega⟩ - G ⟨k.val + 1, by omega⟩) +
        (lam ⟨k.val + 1, by omega⟩ - lam ⟨k.val, by omega⟩) = 0 := fun k ↦ by
    have hk0 : (v + n) k = 0 := by rw [hvn0]; simp
    have hv_eq : v = ∑ r : ι, w r • branchGrad M (p r).1 (g r) := by
      rw [← hz_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hp_eq r]
    rw [PiLp.add_apply, hv_eq, weighted_branchGrad_sum_apply, hn_eq,
      sum_smul_gridNormal_apply] at hk0
    dsimp [W, G]
    linarith
  have hlam_zero : ∀ j : Fin M, lam j = 0 := by
    by_contra hnot_all
    push Not at hnot_all
    let S : Finset (Fin M) := Finset.univ.filter fun j ↦ lam j ≠ 0
    have hS_ne : S.Nonempty := by
      obtain ⟨j, hj⟩ := hnot_all
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    obtain ⟨j₀, hj₀_eq⟩ : ∃ j₀, j₀ = S.min' hS_ne := ⟨_, rfl⟩
    have hj₀_mem : j₀ ∈ S := hj₀_eq ▸ Finset.min'_mem S hS_ne
    have hj₀_le : ∀ j ∈ S, j₀ ≤ j := fun j hj ↦ hj₀_eq ▸ Finset.min'_le S j hj
    have hj₀_ne : lam j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_mem).2
    have hj₀_pos : 0 < lam j₀ := lt_of_le_of_ne (hlam_nn j₀) hj₀_ne.symm
    by_cases hj₀_ge : 1 ≤ j₀.val
    · let k : Fin (M - 1) := ⟨j₀.val - 1, by omega⟩
      have hk1 : (⟨k.val + 1, by omega⟩ : Fin M) = j₀ :=
        Fin.ext (show j₀.val - 1 + 1 = j₀.val by omega)
      have hk_lt : (⟨k.val, by omega⟩ : Fin M) < j₀ :=
        Fin.mk_lt_mk.mpr (show j₀.val - 1 < j₀.val by omega)
      have hlam_k0 : lam ⟨k.val, by omega⟩ = 0 := by
        by_contra hne
        exact not_le_of_gt hk_lt
          (hj₀_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩))
      have hu_eq : uExt M u (j₀.val + 1) = uExt M u j₀.val := by
        by_contra hne
        exact hj₀_ne (hlam_cs j₀ hne)
      have hGj0 : G j₀ = 0 := (hno_act_of_eq j₀ hu_eq).2
      have hc := hcoord k
      rw [hk1, hGj0, hlam_k0] at hc
      linarith [hW_nn ⟨k.val, by omega⟩]
    · have hj₀_val : j₀.val = 0 := by omega
      have hall_pos : ∀ m : ℕ, (hm : m < M) → 0 < lam ⟨m, hm⟩ := by
        intro m
        induction m with
        | zero =>
          intro hm
          have : (⟨0, hm⟩ : Fin M) = j₀ := Fin.ext hj₀_val.symm
          rwa [this]
        | succ m ih =>
          intro hm
          have hm_pos := ih (by omega)
          have hu_eq : uExt M u (m + 1) = uExt M u m := by
            by_contra hne
            exact hm_pos.ne' (hlam_cs ⟨m, by omega⟩ hne)
          have hWm0 : W ⟨m, by omega⟩ = 0 := (hno_act_of_eq ⟨m, by omega⟩ hu_eq).1
          have hc := hcoord ⟨m, by omega⟩
          rw [hWm0] at hc
          linarith [hG_nn ⟨m + 1, hm⟩]
      have hall_eq : ∀ j : Fin M, uExt M u (j.val + 1) = uExt M u j.val := by
        intro j
        by_contra hne
        exact (hall_pos j.val j.isLt).ne' (hlam_cs j hne)
      have hsum : ∑ j : Fin M, (uExt M u (j.val + 1) - uExt M u j.val) = 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ uExt M u (m + 1) - uExt M u m) M,
          Finset.sum_range_sub (fun m ↦ uExt M u m) M, uExt_M hM1, uExt_zero, sub_zero]
      have hsum0 : ∑ j : Fin M, (uExt M u (j.val + 1) - uExt M u j.val) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [hall_eq j, sub_self]
      linarith
  have hn0 : n = 0 := by
    rw [hn_eq]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hlam_zero j, zero_smul]
  have hv0 : v = 0 := by rw [hn0, add_zero] at hvn0; exact hvn0
  have h0_sub : (0 : EuclideanSpace ℝ (Fin (M - 1))) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin (M - 1))))
        (fun x ↦ (psiObj d M β K x : EReal)) u := hv0 ▸ hv_sub
  have hstrict_step : ∀ j : Fin M, uExt M u j.val < uExt M u (j.val + 1) := by
    intro j
    have hle := (mem_uGrid_iff_uExt_le hM1).mp hu j
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    obtain ⟨α, _, hp_act', hval_eq, _⟩ := lemma_no_missing_dir hd hM hβ0 hK_ne hK_comp hK_sub
      h0_sub j
    have hlt := branchPayoff_lt_psiObj_of_uExt_eq hd hM hβ0 ⟨α₁, hα₁, α₂, hα₂, hne12⟩
      hK_comp hK_sub hu heq.symm (Optimization.activeSupSet_subset _ _ _ hp_act')
    exact hlt.ne hval_eq
  have hstrict_ext : ∀ a b : ℕ, a < b → b ≤ M → uExt M u a < uExt M u b := by
    intro a b hab hbM
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
    induction c with
    | zero => exact hstrict_step ⟨a, by omega⟩
    | succ c ih =>
      exact (ih (by omega) (by omega)).trans (hstrict_step ⟨a + 1 + c, by omega⟩)
  rw [mem_uGridInterior_iff]
  refine ⟨⟨fun i j hij ↦ ?_, fun i ↦ ⟨?_, ?_⟩⟩, h0_sub⟩
  · rw [← uExt_succ u i, ← uExt_succ u j]
    exact hstrict_ext (i.val + 1) (j.val + 1) (by omega) (by omega)
  · rw [← uExt_zero M u, ← uExt_succ u i]
    exact hstrict_ext 0 (i.val + 1) (by omega) (by omega)
  · rw [← uExt_succ u i, ← uExt_M hM1 u]
    exact hstrict_ext (i.val + 1) M (by omega) le_rfl

/-- Strict suboptimality at a collapsed coordinate for a minimizer of `psiObj d M β K` on
`uGrid M`. -/
theorem lemma_active_lessthan_max {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β)
    {K : Set ℝ≥0∞} (hK_nontriv : ∃ α₁ ∈ K, ∃ α₂ ∈ K, α₁ ≠ α₂)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ marginKnowledgeSet d β)
    {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (_hmin : IsMinOn (psiObj d M β K) (uGrid M) u) {j : Fin M}
    (hj : uExt M u (j.val + 1) = uExt M u j.val) {α : ℝ≥0∞} (hα : α ∈ K) :
    etaBranch d M β j u α - (oracleExponent d M β α : EReal) < (psiObj d M β K u : EReal) := by
  by_cases htop : α = ⊤
  · by_cases hj0 : j = ⟨0, by omega⟩
    · subst htop hj0
      refine branchPayoff_lt_psiObj_of_uExt_eq hd hM hβ0 hK_nontriv hK_comp hK_sub hu hj ?_
      rw [paramSet_def]
      exact Or.inr ⟨rfl, hα, rfl⟩
    · have hj_pos : 1 ≤ j.val := by
        by_contra h0
        have hjz : j.val = 0 := by omega
        exact hj0 (Fin.ext hjz)
      subst htop
      rw [etaBranch_top_of_pos hj_pos, oracleExponent_top, EReal.coe_zero, sub_zero]
      exact EReal.bot_lt_coe _
  · refine branchPayoff_lt_psiObj_of_uExt_eq hd hM hβ0 hK_nontriv hK_comp hK_sub hu hj ?_
    rw [paramSet_def]
    exact Or.inl ⟨Set.mem_univ _, hα, htop⟩

/-- `oracleExponent d M β` is strictly antitone on `marginKnowledgeSet d β` (`2 ≤ M`). -/
theorem strictAntiOn_oracleExponent {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    StrictAntiOn (oracleExponent d M β) (marginKnowledgeSet d β) := by
  intro α₁ h₁ α₂ h₂ hlt
  have hne₁ : α₁ ≠ ⊤ := ne_top_of_lt hlt
  have hle₁ : α₁ ≤ ENNReal.ofReal ((d : ℝ) / β) := by
    rw [marginKnowledgeSet_def] at h₁
    rcases h₁ with ⟨_, hle⟩ | ht
    · exact hle
    · exact (hne₁ (Set.mem_singleton_iff.mp ht)).elim
  have hg₁ := batchGamma_mem_gammaInterval hd hβ0 hle₁
  rw [gammaInterval_def] at hg₁
  by_cases htop₂ : α₂ = ⊤
  · have hg₁_pos : 0 < batchGamma d β α₁ := lt_of_lt_of_le (gMin_pos hd hβ0) hg₁.1
    have hg₁_lt1 : batchGamma d β α₁ < 1 := lt_of_le_of_lt hg₁.2 (gMax_lt_one hd hβ0)
    rw [htop₂, oracleExponent_top, oracleExponent_def,
      ite_eq_right_iff.mpr fun h ↦ (hne₁ h).elim, hFun_eq_inv_geomPoly hg₁_lt1.ne, inv_pos]
    linarith [geomPoly_pos (by omega : 1 ≤ M) hg₁_pos.le]
  · have hle₂ : α₂ ≤ ENNReal.ofReal ((d : ℝ) / β) := by
      rw [marginKnowledgeSet_def] at h₂
      rcases h₂ with ⟨_, hle⟩ | ht
      · exact hle
      · exact (htop₂ (Set.mem_singleton_iff.mp ht)).elim
    have hg₂ := batchGamma_mem_gammaInterval hd hβ0 hle₂
    rw [gammaInterval_def] at hg₂
    have htr : α₁.toReal < α₂.toReal := (ENNReal.toReal_lt_toReal hne₁ htop₂).mpr hlt
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hden : 0 < 2 * β + d := by positivity
    have hg_lt : batchGamma d β α₁ < batchGamma d β α₂ := by
      rw [batchGamma_def, batchGamma_def]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith) hβ0) hden
    rw [oracleExponent_def, oracleExponent_def,
      ite_eq_right_iff.mpr fun h ↦ (hne₁ h).elim,
      ite_eq_right_iff.mpr fun h ↦ (htop₂ h).elim]
    exact strictAnti_hFun hM
      ⟨lt_of_lt_of_le (gMin_pos hd hβ0) hg₁.1, lt_of_le_of_lt hg₁.2 (gMax_lt_one hd hβ0)⟩
      ⟨lt_of_lt_of_le (gMin_pos hd hβ0) hg₂.1, lt_of_le_of_lt hg₂.2 (gMax_lt_one hd hβ0)⟩
      hg_lt

/-- Existence of an antitone active margin sequence `α : Fin M → ℝ≥0∞` at any minimizer `u` of
`psiObj d M β K` on `uGrid M` (`#K ≥ 2`). -/
theorem exists_active_margin_seq_of_isMinOn {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ}
    (hβ0 : 0 < β) {K : Set ℝ≥0∞} (hK_nontriv : ∃ α₁ ∈ K, ∃ α₂ ∈ K, α₁ ≠ α₂)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ marginKnowledgeSet d β)
    {u : EuclideanSpace ℝ (Fin (M - 1))} (hu : u ∈ uGrid M)
    (hmin : IsMinOn (psiObj d M β K) (uGrid M) u) :
    ∃ α : Fin M → ℝ≥0∞,
      (∀ i, α i ∈ K) ∧
      Antitone α ∧
      (∀ i : Fin M, 1 ≤ i.val → α i ≤ ENNReal.ofReal ((d : ℝ) / β)) ∧
      (⊤ ∈ K → α ⟨0, by omega⟩ = ⊤) ∧
      (∀ i : Fin M,
        (i, α i) ∈ Optimization.activeSupSet (paramSet M (by omega) K) (branchPayoff d M β) u ∧
          etaBranch d M β i u (α i) - (oracleExponent d M β (α i) : EReal) =
            (optExp d M β K : EReal)) := by
  have hM1 : 1 ≤ M := by omega
  rcases hK_nontriv with ⟨α₁, hα₁, α₂, hα₂, hne12⟩
  have hK_ne : K.Nonempty := ⟨α₁, hα₁⟩
  obtain ⟨hint, h0_sub⟩ := isMinOn_psiObj_mem_uGridInterior hd hM hβ0
    ⟨α₁, hα₁, α₂, hα₂, hne12⟩ hK_comp hK_sub hu hmin
  rw [mem_uGridInterior_iff] at hint
  have hopt_eq := psiObj_eq_optExp_of_isMinOn hd hM1 hβ0 hK_ne hK_comp hK_sub hu hmin
  have hex := lemma_no_missing_dir hd hM hβ0 hK_ne hK_comp hK_sub h0_sub
  choose α hαK hα_act hα_val hα_fin using hex
  have hsup := psiObj_eq_supEnvelope hd hM1 hβ0 hK_ne hK_comp hK_sub u
  have hle_branch : ∀ p ∈ paramSet M hM1 K, branchPayoff d M β p u ≤ psiObj d M β K u :=
    fun p hp ↦ hsup.symm ▸ Optimization.le_supEnvelope (paramSet_isCompact hM1 hβ0 hK_comp hK_sub)
      (continuousOn_branchPayoff hd hM1 hβ0 hK_sub u) hp
  have hmax_zero : ∀ β' ∈ K, β' ≤ α ⟨0, hM1⟩ := by
    intro β' hβ'
    have hp' : (⟨0, hM1⟩, β') ∈ paramSet M hM1 K := by
      rw [paramSet_def]
      by_cases htop : β' = ⊤
      · subst htop; exact Or.inr ⟨rfl, hβ', rfl⟩
      · exact Or.inl ⟨Set.mem_univ _, hβ', htop⟩
    have h1 := EReal.coe_le_coe_iff.mpr (hle_branch (⟨0, hM1⟩, β') hp')
    rw [coe_branchPayoff_of_mem_paramSet hp' u] at h1
    dsimp only at h1
    rw [etaBranch_zero hM1 β u, ← hα_val ⟨0, hM1⟩, etaBranch_zero hM1 β u,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
    have hoe_le : oracleExponent d M β (α ⟨0, hM1⟩) ≤ oracleExponent d M β β' := by linarith
    by_contra hgt
    push Not at hgt
    have hlt := strictAntiOn_oracleExponent hd hM hβ0 (hK_sub (hαK ⟨0, hM1⟩)) (hK_sub hβ') hgt
    linarith
  have htop_eq : ⊤ ∈ K → α ⟨0, hM1⟩ = ⊤ := fun htopK ↦ top_unique (hmax_zero ⊤ htopK)
  have hanti : Antitone α := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, hM1⟩ := Fin.ext hi0
        rw [hi_eq]
        exact hmax_zero (α j) (hαK j)
      · have hi1 : 1 ≤ i.val := by omega
        have hj1 : 1 ≤ j.val := by omega
        obtain ⟨hne_i, _⟩ := hα_fin i hi1
        obtain ⟨hne_j, _⟩ := hα_fin j hj1
        have hpi_j : (i, α j) ∈ paramSet M hM1 K := by
          rw [paramSet_def]; exact Or.inl ⟨Set.mem_univ _, hαK j, hne_j⟩
        have hpj_i : (j, α i) ∈ paramSet M hM1 K := by
          rw [paramSet_def]; exact Or.inl ⟨Set.mem_univ _, hαK i, hne_i⟩
        have h1 := EReal.coe_le_coe_iff.mpr (hle_branch (i, α j) hpi_j)
        have h2 := EReal.coe_le_coe_iff.mpr (hle_branch (j, α i) hpj_i)
        rw [coe_branchPayoff_of_mem_paramSet hpi_j u] at h1
        dsimp only at h1
        rw [← hα_val i, etaBranch_of_ne_top _ _ hne_j, etaBranch_of_ne_top _ _ hne_i,
          oracleExponent_def, oracleExponent_def,
          ite_eq_right_iff.mpr fun h ↦ (hne_j h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hne_i h).elim,
          ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff,
          etaBranchOfGamma_def, etaBranchOfGamma_def] at h1
        rw [coe_branchPayoff_of_mem_paramSet hpj_i u] at h2
        dsimp only at h2
        rw [← hα_val j, etaBranch_of_ne_top _ _ hne_i, etaBranch_of_ne_top _ _ hne_j,
          oracleExponent_def, oracleExponent_def,
          ite_eq_right_iff.mpr fun h ↦ (hne_i h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hne_j h).elim,
          ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff,
          etaBranchOfGamma_def, etaBranchOfGamma_def] at h2
        have hprod : 0 ≤ (batchGamma d β (α i) - batchGamma d β (α j)) *
            (uExt M u j.val - uExt M u i.val) := by linarith
        have hu_lt : uExt M u i.val < uExt M u j.val := by
          have h1' : uExt M u i.val = u ⟨i.val - 1, by omega⟩ := by
            simpa [Nat.sub_add_cancel hi1] using uExt_succ u ⟨i.val - 1, by omega⟩
          have h2' : uExt M u j.val = u ⟨j.val - 1, by omega⟩ := by
            simpa [Nat.sub_add_cancel hj1] using uExt_succ u ⟨j.val - 1, by omega⟩
          rw [h1', h2']
          exact hint.1 (Fin.mk_lt_mk.mpr (by omega))
        have hg_le : batchGamma d β (α j) ≤ batchGamma d β (α i) := by
          have hnn := nonneg_of_mul_nonneg_left hprod (sub_pos.mpr hu_lt)
          linarith
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
        have hden : 0 < 2 * β + d := by positivity
        rw [batchGamma_def, batchGamma_def, div_le_div_iff_of_pos_right hden,
          mul_le_mul_iff_right₀ hβ0] at hg_le
        exact (ENNReal.toReal_le_toReal hne_j hne_i).mp (by linarith)
  refine ⟨α, hαK, hanti, fun i hi ↦ (hα_fin i hi).2, htop_eq, fun i ↦ ⟨hα_act i, ?_⟩⟩
  rw [hα_val i, hopt_eq]

/-- Structural characterization of the standard variational problem: `psiStd` is convex,
`0 < optExpStd`, and there exists an interior minimizer `u⋆ ∈ interior (uGrid M)` attaining
`optExpStd` together with a non-increasing active margin sequence `{α_i}` satisfying `α_1 = ⊤`
and `α_i ≤ d / β` for `2 ≤ i ≤ M`. -/
theorem proposition_opt_prop {d M : ℕ} (hd : 1 ≤ d) (hM : 2 ≤ M) {β : ℝ} (hβ0 : 0 < β) :
    ConvexOn ℝ Set.univ (psiStd d M β) ∧
      0 < optExpStd d M β ∧
      ∃ u ∈ interior (uGrid M),
        IsMinOn (psiStd d M β) (uGrid M) u ∧
        psiStd d M β u = optExpStd d M β ∧
        ∃ α : Fin M → ℝ≥0∞,
          (∀ i, α i ∈ marginKnowledgeSet d β) ∧
          Antitone α ∧
          α ⟨0, by omega⟩ = ⊤ ∧
          (∀ i : Fin M, 1 ≤ i.val → α i ≤ ENNReal.ofReal ((d : ℝ) / β)) ∧
          (∀ i : Fin M,
            etaBranch d M β i u (α i) - (oracleExponent d M β (α i) : EReal) =
              (psiStd d M β u : EReal)) := by
  have hM1 : 1 ≤ M := by omega
  have hK_ne := nonempty_marginKnowledgeSet d β
  have hK_comp := isCompact_marginKnowledgeSet d β
  have hK_nontriv : ∃ α₁ ∈ marginKnowledgeSet d β, ∃ α₂ ∈ marginKnowledgeSet d β, α₁ ≠ α₂ :=
    ⟨0, by simp [marginKnowledgeSet_def], ⊤, by simp [marginKnowledgeSet_def], by simp⟩
  have hconv : ConvexOn ℝ Set.univ (psiStd d M β) := by
    rw [show psiStd d M β = psiObj d M β (marginKnowledgeSet d β) from funext (psiStd_def d M β)]
    exact convexOn_psiObj hd hM1 hβ0 hK_ne hK_comp Subset.rfl
  obtain ⟨u, hu, hmin, hopt⟩ := exists_isMinOn_psiObj hd hM1 hβ0 hK_ne hK_comp Subset.rfl
  obtain ⟨hint, _⟩ := isMinOn_psiObj_mem_uGridInterior hd hM hβ0 hK_nontriv hK_comp
    Subset.rfl hu hmin
  obtain ⟨α, hαK, hanti, hα_le, hα_top, hα_act⟩ := exists_active_margin_seq_of_isMinOn
    hd hM hβ0 hK_nontriv hK_comp Subset.rfl hu hmin
  refine ⟨hconv, optExpStd_pos hd hM hβ0, u, uGridInterior_subset_interior_uGrid hM hint, ?_,
    ?_, α, hαK, hanti, hα_top (by simp [marginKnowledgeSet_def]), hα_le, fun i ↦ ?_⟩
  · rwa [show psiStd d M β = psiObj d M β (marginKnowledgeSet d β) from funext (psiStd_def d M β)]
  · rw [psiStd_def, optExpStd_def, hopt]
  · rw [psiStd_def, hopt, (hα_act i).2]

end InteriorityAndActiveSeq

end Papers.arxiv_2511_03708
