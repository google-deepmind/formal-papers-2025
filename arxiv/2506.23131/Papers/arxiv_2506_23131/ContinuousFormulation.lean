module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sihong Shao, Chuan Yang, Xinyang Ye,
   "Conductance Estimation in Digraphs: Submodular Transformation, Lovász Extension, and
   Dinkelbach Iteration", arXiv:2506.23131v1, https://arxiv.org/abs/2506.23131v1, DOI:
   https://doi.org/10.1137/25m1772393. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.LovaszFractional
public import Papers.arxiv_2506_23131.Objectives

/-!
# Exact Continuous Formulations of Digraph and Submodular-Transformation Conductance

Exact continuous fractional optimization formulations for conductance under submodular
transformations, directed graph conductance, single directed conductance, and undirected graph
conductance in Sihong Shao, Chuan Yang, and Xinyang Ye, *Conductance Estimation in Digraphs:
Submodular Transformation, Lovász Extension, and Dinkelbach Iteration* (`arXiv:2506.23131v1`,
`article.tex`), developed in `namespace Papers.arxiv_2506_23131`
on top of `PaperLib.Optimization.Combinatorial.LovaszFractional` and
`Papers.arxiv_2506_23131.Objectives`.

## Main declarations

- **Signed `{-1, 1}` indicator vectors**: `signedInd`, `signedInd_def`, `signedInd_apply`,
  `signedInd_eq_two_mul_indVec_sub_one`, `signedInd_empty`, `signedInd_univ`, `signedInd_compl`,
  `norm_signedInd`, `isNonconstantVec_signedInd_iff`.
- **General Lovász integral, pointwise-minimum bounds, and fractional equivalences (Sec. 2.2)**:
  `lovaszExtension_eq_asc_step`, `lovaszExtension_eq_choquet_integral`, `lovaszExtension_indVec`,
  `lovaszExtension_min_le_of_eq_univ`, `lovaszExtension_min_le_of_vec_nonneg`,
  `isSubmodular_digraphVol`, `not_lovaszExtension_min_le_singleArc2`,
  `min_lovaszExtension_indVec_eq`, `isLeast_lovaszExtension_min_div`,
  `isLeast_min_lovaszExtension_div_properBipartitions`, `sInf_frac_lovasz_min_eq`,
  `isLeast_majorant_frac_lovasz_of_indVec`, `sInf_majorant_frac_lovasz_eq_of_indVec`.
- **Submodular-transformation continuous equivalences and `𝓕(φ_F)`**: `volMin_totalDegree_eq`,
  `lovaszExtension_min_digraphVol_eq_weightedMedianDev`, `equivObjSet`, `equivObjSet_def`,
  `mem_equivObjSet_iff`, `sInf_eq_of_mem_equivObjSet`,
  `isLeast_min_lovaszExtension_submodTransCut_div`,
  `min_lovaszExtension_submodTransCut_div_mem_equivObjSet`,
  `sInf_min_lovaszExtension_submodTransCut_div_eq`,
  `sInf_lovaszExtension_min_submodTransCut_div_eq`,
  `isLeast_majorant_submodTransConductance_of_indVec`,
  `sInf_majorant_submodTransConductance_eq_of_indVec`,
  `div_weightedMedianDev_mem_equivObjSet_of_indVec`,
  `isLeast_majorant_submodTransConductance_of_signedInd`,
  `sInf_majorant_submodTransConductance_eq_of_signedInd`,
  `div_weightedMedianDev_mem_equivObjSet_of_signedInd`,
  `exists_lt_minSubmodTransConductance_of_submodTransCut_univ_ne_zero`.
- **Lovász extensions of directed cuts**: `lovaszExtension_outCut_eq_sum_max`,
  `lovaszExtension_outCut_eq_sum_abs`, `lovaszExtension_outCut_eq_edgeDiffAbs_add_netImbalance`,
  `lovaszExtension_inCut_eq_sum_max`, `lovaszExtension_inCut_eq_sum_abs`,
  `lovaszExtension_inCut_eq_edgeDiffAbs_sub_netImbalance`,
  `min_lovaszExtension_outCut_inCut_eq_dirCutLovaszBound`,
  `lovaszExtension_minDirCut_le_dirCutLovaszBound`, `lovaszExtension_minDirCut_le_dsiNumerator`.
- **Indicator vs. signed-indicator evaluation**:
  `dsiNumerator_indVec_of_nonempty`, `dsiNumerator_indVec_ne_minDirCut_directedPath3`,
  `edgeDiffAbs_signedInd`, `edgeSumAbs_signedInd`, `netImbalance_signedInd`,
  `absNetImbalance_signedInd`, `dsiNumerator_signedInd`, `dirCutLovaszBound_signedInd`,
  `weightedMedianDev_signedInd`, `dsiRatio_signedInd`, `tildeRatio_signedInd`.
- **Directed, single-directed, and undirected continuous equivalences**:
  `isLeast_tildeRatio`, `isLeast_dsiRatio`, `tildeRatio_mem_equivObjSet`,
  `dsiRatio_mem_equivObjSet`, `equivObjSet_singleArc2_witness`,
  `sInf_tildeRatio_eq_minDirConductance`, `sInf_dsiRatio_eq_minDirConductance`,
  `sInf_tildeRatio_eq_sInf_dsiRatio`, `isLeast_singleDirDsiRatio_sub`,
  `isLeast_singleDirDiffRatio_sub`, `isLeast_singleDirDsiRatio_add`,
  `isLeast_singleDirDiffRatio_add`,
  `isLeast_singleDirDsiRatio_sub_minInConductance`,
  `isLeast_singleDirDiffRatio_sub_minInConductance`,
  `sInf_singleDirDsiRatio_sub_eq_minInConductance`,
  `sInf_singleDirDiffRatio_sub_eq_minInConductance`,
  `isLeast_singleDirDsiRatio_add_minInConductance`,
  `isLeast_singleDirDiffRatio_add_minInConductance`,
  `sInf_singleDirDsiRatio_add_eq_minInConductance`,
  `sInf_singleDirDiffRatio_add_eq_minInConductance`,
  `isLeast_undirectedDsiRatio_of_isSymm`, `isLeast_undirectedDiffRatio_of_isSymm`,
  `sInf_undirectedDsiRatio_eq_of_isSymm`, `sInf_undirectedDiffRatio_eq_of_isSymm`,
  `sInf_undirectedDsiRatio_eq_sInf_undirectedDiffRatio`.

## Source correspondence

- `article.tex`:
  - Section 1, eq. (1.3): Section 6 below.
  - Section 2.2: Sections 1–3 below.
  - Section 2.3 (`\label{subsec: application}`, lines 454–501): Sections 4–6.
  - Section 2.3, Single Directed Conductance (lines 506–510) and Undirected Conductance eq. (2.11)
    (`\label{eq:undirected}`, line 522): Section 7 below.

## Formalization Notes

- `article.tex`, Section 2.2, Lemma 2.5 (`\label{lem:min Lovasz}`,
  lines 333–349, `arXiv:2506.23131v1`): states `F^L(x) ≤ min{G^L(x), H^L(x)}` for arbitrary
  `g, h : P(V) → [0, +∞)` (`f = min{g, h}`) and all `x ∈ ℝ^n`. Because `(min_j x_j) f(V)` has a
  negative coefficient when `min_j x_j < 0`, this inequality fails on signed `x` when
  `g(V) ≠ h(V)`: for `g = outCut singleArc2` and `h = digraphVol singleArc2` at `x = ![-2, -1]`,
  `F^L(x) = 0 > -3 = min{G^L(x), H^L(x)}` (`not_lovaszExtension_min_le_singleArc2`). The bound
  holds across all `x ∈ ℝ^n` when `g Finset.univ = h Finset.univ`
  (`lovaszExtension_min_le_of_eq_univ`, covering Theorem 2.6 and directed cuts) and on nonnegative
  `x ≥ 0` without `g Finset.univ = h Finset.univ` (`lovaszExtension_min_le_of_vec_nonneg`).
- `article.tex`, Section 2.3, line 490 (`arXiv:2506.23131v1`):
  states `F(𝟏_S) = min{cut^+(S), cut^-(S)}` for `{0, 1}` indicators `𝟏_S` (`indVec S`). In fact,
  for nonempty `S`, `dsiNumerator W (indVec S) = minDirCut W S + ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, W i j`
  (`dsiNumerator_indVec_of_nonempty`), separating `dsiNumerator directedPath3 (indVec {0}) = 1`
  from `minDirCut directedPath3 {0} = 0` (`dsiNumerator_indVec_ne_minDirCut_directedPath3`).
  Evaluating on `{-1, 1}` signed indicators `signedInd S` cancels internal arcs in both `S` and
  `Sᶜ`, giving `dsiNumerator W (signedInd S) = 2 * minDirCut W S` (`dsiNumerator_signedInd`),
  `weightedMedianDev W (signedInd S) = 2 * min (digraphVol W S) (digraphVol W Sᶜ)`
  (`weightedMedianDev_signedInd`), and `dsiRatio W (signedInd S) = dirConductance W S`
  (`dsiRatio_signedInd`), repairing the proof of eq. (1.3) via
  `isLeast_majorant_submodTransConductance_of_signedInd`.
-/

public section

open Matrix Optimization
open scoped BigOperators Pointwise

namespace Papers.arxiv_2506_23131

/-! ### 1. Signed `{-1, 1}` indicator vectors -/

section SignedInd

/-- `{-1, 1}`-valued signed indicator vector of `S : Finset V` (`1` on `S`, `-1` outside `S`). -/
noncomputable def signedInd {V : Type*} (S : Finset V) (i : V) : ℝ := by
  classical exact if i ∈ S then 1 else -1

theorem signedInd_def {V : Type*} [DecidableEq V] (S : Finset V) :
    signedInd S = fun i ↦ if i ∈ S then (1 : ℝ) else -1 := by
  obtain rfl : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _; rfl
@[simp, grind =] theorem signedInd_apply {V : Type*} [DecidableEq V] (S : Finset V) (i : V) :
    signedInd S i = if i ∈ S then 1 else -1 := congrFun (signedInd_def S) i
theorem signedInd_apply_of_mem {V : Type*} {S : Finset V} {i : V} (hi : i ∈ S) :
    signedInd S i = 1 := by classical simp [hi]
theorem signedInd_apply_of_notMem {V : Type*} {S : Finset V} {i : V} (hi : i ∉ S) :
    signedInd S i = -1 := by classical simp [hi]

/-- Affine relation `signedInd S i = 2 * indVec S i - 1` between `{-1, 1}` and `{0, 1}`
indicators. -/
theorem signedInd_eq_two_mul_indVec_sub_one {V : Type*} (S : Finset V) (i : V) :
    signedInd S i = 2 * indVec S i - 1 := by
  classical (by_cases hi : i ∈ S <;> simp [hi]); norm_num

@[simp, grind =] theorem signedInd_empty {V : Type*} :
    signedInd (∅ : Finset V) = fun _ ↦ -1 := by classical ext i; simp
@[simp, grind =] theorem signedInd_univ {V : Type*} [Fintype V] :
    signedInd (Finset.univ : Finset V) = fun _ ↦ 1 := by classical ext i; simp

/-- Complementation negates the signed indicator vector: `signedInd Sᶜ = -signedInd S`. -/
theorem signedInd_compl {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    signedInd Sᶜ = -signedInd S := by ext i; by_cases hi : i ∈ S <;> simp [hi]
@[simp] theorem abs_signedInd {V : Type*} (S : Finset V) (i : V) : |signedInd S i| = 1 := by
  classical by_cases hi : i ∈ S <;> simp [hi]

/-- On any nonempty finite vertex set, `signedInd S` has unit `ℓ^∞` norm `‖signedInd S‖ = 1`. -/
@[simp] theorem norm_signedInd {V : Type*} [Fintype V] [Nonempty V] (S : Finset V) :
    ‖signedInd S‖ = 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty V›
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_signedInd]
  · simpa only [Real.norm_eq_abs, abs_signedInd] using norm_le_pi_norm (signedInd S) i₀

/-- A signed indicator `signedInd S` is nonconstant if and only if `S ∈ properBipartitions V`. -/
theorem isNonconstantVec_signedInd_iff {V : Type*} [Fintype V] {S : Finset V} :
    IsNonconstantVec (signedInd S) ↔ S ∈ properBipartitions V := by
  have hrew : signedInd S = fun i ↦ ((2 : ℝ) • indVec S) i + (-1) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, signedInd_eq_two_mul_indVec_sub_one]; ring
  rw [hrew, isNonconstantVec_add_const_iff, isNonconstantVec_smul_iff two_ne_zero,
    isNonconstantVec_indVec_iff]

/-- Evaluating `lovaszExtension f` at `indVec S` recovers `f S` when `f ∅ = 0`. -/
theorem lovaszExtension_indVec_of_map_empty {V : Type*} [Fintype V] {f : Finset V → ℝ}
    (hf0 : f ∅ = 0) (S : Finset V) : lovaszExtension f (indVec S) = f S := by
  classical rw [indVec_def, lovaszExtension_indicator_of_map_empty hf0]

/-- Evaluating `lovaszExtension f` at `signedInd S` yields `2 * f S` when `f ∅ = 0` and
`f Finset.univ = 0`. -/
theorem lovaszExtension_signedInd_of_map_empty_of_map_univ {V : Type*} [Fintype V]
    {f : Finset V → ℝ} (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0) (S : Finset V) :
    lovaszExtension f (signedInd S) = 2 * f S := by
  classical rw [signedInd_def, lovaszExtension_signedIndicator_of_map_empty_of_map_univ hf0 hfU]

private lemma setOf_exists_ne_eq_isNonconstantVec {V : Type*} :
    {x : V → ℝ | ∃ e₁ e₂ : V, x e₁ ≠ x e₂} = {x : V → ℝ | IsNonconstantVec x} := by
  ext x; exact isNonconstantVec_iff.symm

private lemma image_neg_isNonconstantVec {V : Type*} (g : (V → ℝ) → ℝ) :
    ((fun x ↦ g (-x)) '' {x : V → ℝ | IsNonconstantVec x}) =
      g '' {x : V → ℝ | IsNonconstantVec x} := by
  ext y; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, isNonconstantVec_neg_iff.mpr hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, isNonconstantVec_neg_iff.mpr hx, by simp⟩

end SignedInd

/-! ### 2. Choquet integral, pointwise-minimum bounds, and general fractional Lovász equivalences -/

section GeneralLovaszFramework

section ChoquetAndMinBounds
variable {V : Type*} [Fintype V]

/-- Ascending-enumeration step-difference representation of `lovaszExtension` (`Definition
2.3`): for `f : Finset V → ℝ` with `f ∅ = 0` and any nondecreasing
enumeration `σ : Fin (d + 1) ≃ V` of `x : V → ℝ`, `lovaszExtension f x` expands into adjacent
coordinate differences weighted by strict upper-level sets plus `f Finset.univ * x (σ 0)`. -/
theorem lovaszExtension_eq_asc_step {f : Finset V → ℝ} (hf0 : f ∅ = 0) {x : V → ℝ} {d : ℕ}
    {σ : Fin (d + 1) ≃ V} (hxσ : Monotone (x ∘ σ)) :
    lovaszExtension f x =
      (∑ i : Fin d, (x (σ i.succ) - x (σ i.castSucc)) *
        f (Finset.univ.filter fun j ↦ x (σ i.castSucc) < x j)) +
      f Finset.univ * x (σ 0) :=
  Optimization.lovaszExtension_eq_sum_asc_step hf0 hxσ

/-- Choquet layer-cake integral representation of `lovaszExtension` on a nonempty finite vertex set
`V` (`Proposition 2.4`): for `f : Finset V → ℝ` with `f ∅ = 0`,
`lovaszExtension f x` equals the interval integral of `t ↦ f {i ∈ Finset.univ | t < x i}` from
`min_i x_i` to `max_i x_i` plus `f Finset.univ * min_i x_i`. -/
theorem lovaszExtension_eq_choquet_integral [Nonempty V] {f : Finset V → ℝ} (hf0 : f ∅ = 0)
    (x : V → ℝ) :
    lovaszExtension f x =
      (∫ t in (Finset.univ.inf' Finset.univ_nonempty x)..
          (Finset.univ.sup' Finset.univ_nonempty x),
        f (Finset.univ.filter fun i ↦ t < x i)) +
      f Finset.univ * Finset.univ.inf' Finset.univ_nonempty x :=
  Optimization.lovaszExtension_eq_intervalIntegral hf0 x

/-- Evaluating `lovaszExtension f` at the `{0, 1}` indicator `indVec S` recovers `f S` whenever
`f ∅ = 0`. -/
theorem lovaszExtension_indVec {f : Finset V → ℝ} (hf0 : f ∅ = 0) (S : Finset V) :
    lovaszExtension f (indVec S) = f S :=
  lovaszExtension_indVec_of_map_empty hf0 S

/-- Pointwise-minimum upper bound for Lovász extensions across all `x : V → ℝ` when `g ∅ = 0`,
`h ∅ = 0`, and `g Finset.univ = h Finset.univ`. -/
theorem lovaszExtension_min_le_of_eq_univ {g h : Finset V → ℝ} (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    (hU : g Finset.univ = h Finset.univ) (x : V → ℝ) :
    lovaszExtension (fun S ↦ min (g S) (h S)) x ≤
      min (lovaszExtension g x) (lovaszExtension h x) :=
  Optimization.lovaszExtension_min_le hg0 hh0 hU x

/-- Pointwise-minimum upper bound for Lovász extensions on nonnegative vectors `0 ≤ x` when
`g ∅ = 0` and `h ∅ = 0` (without requiring `g Finset.univ = h Finset.univ`). -/
theorem lovaszExtension_min_le_of_vec_nonneg {g h : Finset V → ℝ} (hg0 : g ∅ = 0) (hh0 : h ∅ = 0)
    {x : V → ℝ} (hx : ∀ i, 0 ≤ x i) :
    lovaszExtension (fun S ↦ min (g S) (h S)) x ≤
      min (lovaszExtension g x) (lovaszExtension h x) :=
  Optimization.lovaszExtension_min_le_of_nonneg hg0 hh0 hx

/-- Indicator agreement for `min (lovaszExtension f₁ ·) (lovaszExtension f₂ ·)` and
`lovaszExtension (fun T ↦ min (f₁ T) (f₂ T))` on `indVec S` when `f₁ ∅ = 0` and `f₂ ∅ = 0`. -/
theorem min_lovaszExtension_indVec_eq {f₁ f₂ : Finset V → ℝ} (hf₁0 : f₁ ∅ = 0) (hf₂0 : f₂ ∅ = 0)
    (S : Finset V) :
    lovaszExtension (fun T ↦ min (f₁ T) (f₂ T)) (indVec S) =
        min (lovaszExtension f₁ (indVec S)) (lovaszExtension f₂ (indVec S)) ∧
      min (lovaszExtension f₁ (indVec S)) (lovaszExtension f₂ (indVec S)) =
        min (f₁ S) (f₂ S) := by
  classical
  rw [indVec_def]
  obtain ⟨h1, h2⟩ := Optimization.min_lovaszExtension_indicator_of_map_empty hf₁0 hf₂0 S
  exact ⟨h1.symm, h1.trans h2⟩

/-- Modular digraph volume `digraphVol W` is submodular (`TauCeti.IsSubmodular`) for every weight
matrix `W`. -/
theorem isSubmodular_digraphVol [DecidableEq V] (W : Matrix V V ℝ) :
    TauCeti.IsSubmodular (digraphVol W) := by
  rw [TauCeti.isSubmodular_def]; intro S T
  change digraphVol W (S ∪ T) + digraphVol W (S ∩ T) ≤ digraphVol W S + digraphVol W T
  rw [digraphVol_def, digraphVol_def, digraphVol_def, digraphVol_def, Finset.sum_union_inter]

end ChoquetAndMinBounds

/-- Counterexample to the unrestricted pointwise-minimum Lovász inequality on signed vectors when
`g Finset.univ ≠ h Finset.univ`: for the nonnegative, `∅`-normalized, submodular digraph set
functions `g = outCut singleArc2` (`g univ = 0`) and `h = digraphVol singleArc2` (`h univ = 2`) at
the nonconstant vector `x = ![-2, -1]`, `lovaszExtension (fun S ↦ min (g S) (h S)) x = 0` whereas
`min (lovaszExtension g x) (lovaszExtension h x) = -3 < 0`. -/
theorem not_lovaszExtension_min_le_singleArc2 :
    let g := outCut singleArc2
    let h := digraphVol singleArc2
    let x : Fin 2 → ℝ := ![(-2 : ℝ), -1]
    (∀ S, 0 ≤ g S) ∧ (∀ S, 0 ≤ h S) ∧ g ∅ = 0 ∧ h ∅ = 0 ∧
      TauCeti.IsSubmodular g ∧ TauCeti.IsSubmodular h ∧ IsNonconstantVec x ∧
      lovaszExtension (fun S ↦ min (g S) (h S)) x = 0 ∧
      min (lovaszExtension g x) (lovaszExtension h x) = -3 ∧
      min (lovaszExtension g x) (lovaszExtension h x) <
        lovaszExtension (fun S ↦ min (g S) (h S)) x := by
  have hd : totalDegree singleArc2 0 = 1 ∧ totalDegree singleArc2 1 = 1 := by
    refine ⟨?_, ?_⟩ <;>
      (rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_two, Fin.sum_univ_two];
       norm_num [singleArc2_apply])
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have hg1 : outCut singleArc2 {1} = 0 := by rw [outCut_def, hc1]; simp [singleArc2_apply]
  have hmin_eq : (fun S ↦ min (outCut singleArc2 S) (digraphVol singleArc2 S)) =
      outCut singleArc2 := by
    ext S
    have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by revert S; decide
    rcases hcases with rfl | rfl | rfl | rfl
    · simp
    · have hg0 : outCut singleArc2 {0} = 1 := by
        rw [outCut_def, hc0, Finset.sum_singleton, Finset.sum_singleton]
        norm_num [singleArc2_apply]
      have hh0 : digraphVol singleArc2 {0} = 1 := by rw [digraphVol_singleton, hd.1]
      rw [hg0, hh0, min_self]
    · rw [hg1, min_eq_left (digraphVol_nonneg singleArc2_properties.1 {1})]
    · rw [outCut_univ singleArc2,
        min_eq_left (digraphVol_nonneg singleArc2_properties.1 Finset.univ)]
  have hmono : Monotone (![(-2 : ℝ), -1] ∘ Equiv.refl (Fin 2)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hfilt : ∀ [DecidablePred fun e : Fin 2 ↦
      ![(-2 : ℝ), -1] (Equiv.refl (Fin 2) (Fin.castSucc (0 : Fin 1))) < ![(-2 : ℝ), -1] e],
      Finset.univ.filter (fun e : Fin 2 ↦
        ![(-2 : ℝ), -1] (Equiv.refl (Fin 2) (Fin.castSucc (0 : Fin 1))) < ![(-2 : ℝ), -1] e) =
        ({1} : Finset (Fin 2)) := by
    intro _
    ext j; rw [Finset.mem_filter]; fin_cases j <;> simp
  have hg_val : lovaszExtension (outCut singleArc2) ![(-2 : ℝ), -1] = 0 := by
    rw [Optimization.lovaszExtension_eq_sum_asc_step (outCut_empty singleArc2) hmono,
      Fin.sum_univ_one, hfilt, hg1, outCut_univ]
    simp only [Equiv.refl_apply, Matrix.cons_val_zero]
    norm_num
  have hh_val : lovaszExtension (digraphVol singleArc2) ![(-2 : ℝ), -1] = -3 := by
    have hh1 : digraphVol singleArc2 {1} = 1 := by rw [digraphVol_singleton, hd.2]
    have hhu : digraphVol singleArc2 Finset.univ = 2 := by
      rw [digraphVol_def, Fin.sum_univ_two, hd.1, hd.2]; norm_num
    rw [Optimization.lovaszExtension_eq_sum_asc_step (digraphVol_empty singleArc2) hmono,
      Fin.sum_univ_one, hfilt, hh1, hhu]
    simp only [Equiv.refl_apply, Fin.castSucc_zero, Fin.succ_zero_eq_one, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hf_val : lovaszExtension (fun S ↦ min (outCut singleArc2 S) (digraphVol singleArc2 S))
      ![(-2 : ℝ), -1] = 0 := by rw [hmin_eq, hg_val]
  have hmin_val : min (lovaszExtension (outCut singleArc2) ![(-2 : ℝ), -1])
      (lovaszExtension (digraphVol singleArc2) ![(-2 : ℝ), -1]) = -3 := by
    rw [hg_val, hh_val]; norm_num
  exact ⟨outCut_nonneg singleArc2_properties.1, digraphVol_nonneg singleArc2_properties.1,
    outCut_empty singleArc2, digraphVol_empty singleArc2,
    isSubmodular_outCut singleArc2_properties.1, isSubmodular_digraphVol singleArc2,
    ⟨0, 1, by norm_num⟩, hf_val, hmin_val, by linarith⟩

section FractionalLovaszPaper
variable {V : Type*} [Fintype V] [Nontrivial V]

/-- Exact continuous attainment (`IsLeast`) for a majorant `H ≥ lovaszExtension f` agreeing with
`lovaszExtension f` on `{0, 1}` indicators `indVec S` of proper bipartitions `S`, achieving the
discrete minimum `sInf ((fun S ↦ f S / g S) '' properBipartitions V)`. -/
theorem isLeast_majorant_frac_lovasz_of_indVec {f g : Finset V → ℝ} {H : (V → ℝ) → ℝ}
    (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0) (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S ∈ properBipartitions V, 0 < g S)
    (hH_ge : ∀ x : V → ℝ, lovaszExtension f x ≤ H x)
    (hH_ind : ∀ S ∈ properBipartitions V, H (indVec S) = lovaszExtension f (indVec S)) :
    IsLeast ((fun x : V → ℝ ↦ H x / lovaszExtension g x) '' {x | IsNonconstantVec x})
      (sInf ((fun S ↦ f S / g S) '' properBipartitions V)) := by
  classical
  have hleast := Optimization.isLeast_majorant_div_lovaszExtension_of_indicator hf0 hfU hg0 hgU
    (fun S hne hnu ↦ hg_pos S (mem_properBipartitions_iff.mpr ⟨hne, hnu⟩)) hH_ge
    fun S hne hnu ↦ by
      rw [← indVec_def, hH_ind S (mem_properBipartitions_iff.mpr ⟨hne, hnu⟩),
        lovaszExtension_indVec hf0 S]
  rwa [setOf_exists_ne_eq_isNonconstantVec, ← properBipartitions_def] at hleast

/-- Continuous-discrete `sInf` equality for any majorant `H ≥ lovaszExtension f` agreeing with
`lovaszExtension f` on `{0, 1}` indicators `indVec S` of proper bipartitions (`Remark 2.7`). -/
theorem sInf_majorant_frac_lovasz_eq_of_indVec {f g : Finset V → ℝ} {H : (V → ℝ) → ℝ}
    (hf0 : f ∅ = 0) (hfU : f Finset.univ = 0) (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S ∈ properBipartitions V, 0 < g S)
    (hH_ge : ∀ x : V → ℝ, lovaszExtension f x ≤ H x)
    (hH_ind : ∀ S ∈ properBipartitions V, H (indVec S) = lovaszExtension f (indVec S)) :
    sInf ((fun x : V → ℝ ↦ H x / lovaszExtension g x) '' {x | IsNonconstantVec x}) =
        sInf ((fun x : V → ℝ ↦ lovaszExtension f x / lovaszExtension g x) ''
          {x | IsNonconstantVec x}) ∧
      sInf ((fun x : V → ℝ ↦ lovaszExtension f x / lovaszExtension g x) ''
          {x | IsNonconstantVec x}) =
        sInf ((fun S ↦ f S / g S) '' properBipartitions V) := by
  have hH := (isLeast_majorant_frac_lovasz_of_indVec hf0 hfU hg0 hgU hg_pos hH_ge hH_ind).csInf_eq
  have hf := (isLeast_majorant_frac_lovasz_of_indVec hf0 hfU hg0 hgU hg_pos (fun _ ↦ le_rfl)
    fun _ _ ↦ rfl).csInf_eq
  exact ⟨hH.trans hf.symm, hf⟩

/-- Exact continuous attainment (`IsLeast`) for
`lovaszExtension (fun S ↦ min (f₁ S) (f₂ S)) x / lovaszExtension g x` over nonconstant vectors. -/
theorem isLeast_lovaszExtension_min_div {f₁ f₂ g : Finset V → ℝ}
    (hf₁0 : f₁ ∅ = 0) (hf₂0 : f₂ ∅ = 0) (hf₁U : f₁ Finset.univ = 0) (hf₂U : f₂ Finset.univ = 0)
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S ∈ properBipartitions V, 0 < g S) :
    IsLeast ((fun x : V → ℝ ↦
        lovaszExtension (fun S ↦ min (f₁ S) (f₂ S)) x / lovaszExtension g x) ''
      {x | IsNonconstantVec x})
      (sInf ((fun S ↦ min (f₁ S) (f₂ S) / g S) '' properBipartitions V)) := by
  have hm0 : min (f₁ ∅) (f₂ ∅) = 0 := by rw [hf₁0, hf₂0, min_self]
  have hmU : min (f₁ Finset.univ) (f₂ Finset.univ) = 0 := by rw [hf₁U, hf₂U, min_self]
  exact isLeast_majorant_frac_lovasz_of_indVec hm0 hmU hg0 hgU hg_pos (fun _ ↦ le_rfl)
    fun _ _ ↦ rfl

/-- Exact continuous attainment (`IsLeast`) for
`min (lovaszExtension f₁ x) (lovaszExtension f₂ x) / lovaszExtension g x` over nonconstant vectors
(`Theorem 2.6`). -/
theorem isLeast_min_lovaszExtension_div_properBipartitions {f₁ f₂ g : Finset V → ℝ}
    (hf₁0 : f₁ ∅ = 0) (hf₂0 : f₂ ∅ = 0) (hf₁U : f₁ Finset.univ = 0) (hf₂U : f₂ Finset.univ = 0)
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S ∈ properBipartitions V, 0 < g S) :
    IsLeast ((fun x : V → ℝ ↦
        min (lovaszExtension f₁ x) (lovaszExtension f₂ x) / lovaszExtension g x) ''
      {x | IsNonconstantVec x})
      (sInf ((fun S ↦ min (f₁ S) (f₂ S) / g S) '' properBipartitions V)) := by
  have hm0 : min (f₁ ∅) (f₂ ∅) = 0 := by rw [hf₁0, hf₂0, min_self]
  have hmU : min (f₁ Finset.univ) (f₂ Finset.univ) = 0 := by rw [hf₁U, hf₂U, min_self]
  exact isLeast_majorant_frac_lovasz_of_indVec hm0 hmU hg0 hgU hg_pos
    (lovaszExtension_min_le_of_eq_univ hf₁0 hf₂0 (hf₁U.trans hf₂U.symm))
    fun S _ ↦ (min_lovaszExtension_indVec_eq hf₁0 hf₂0 S).1.symm

/-- Three-way discrete and continuous fractional minimum equality (`Theorem 2.6`). -/
theorem sInf_frac_lovasz_min_eq {f₁ f₂ g : Finset V → ℝ}
    (hf₁0 : f₁ ∅ = 0) (hf₂0 : f₂ ∅ = 0) (hf₁U : f₁ Finset.univ = 0) (hf₂U : f₂ Finset.univ = 0)
    (hg0 : g ∅ = 0) (hgU : g Finset.univ = 0)
    (hg_pos : ∀ S ∈ properBipartitions V, 0 < g S) :
    sInf ((fun S ↦ min (f₁ S) (f₂ S) / g S) '' properBipartitions V) =
        sInf ((fun x : V → ℝ ↦
          lovaszExtension (fun S ↦ min (f₁ S) (f₂ S)) x / lovaszExtension g x) ''
            {x | IsNonconstantVec x}) ∧
      sInf ((fun x : V → ℝ ↦
          lovaszExtension (fun S ↦ min (f₁ S) (f₂ S)) x / lovaszExtension g x) ''
            {x | IsNonconstantVec x}) =
        sInf ((fun x : V → ℝ ↦
          min (lovaszExtension f₁ x) (lovaszExtension f₂ x) / lovaszExtension g x) ''
            {x | IsNonconstantVec x}) := by
  have h1 := (isLeast_lovaszExtension_min_div hf₁0 hf₂0 hf₁U hf₂U hg0 hgU hg_pos).csInf_eq
  have h2 :=
    (isLeast_min_lovaszExtension_div_properBipartitions hf₁0 hf₂0 hf₁U hf₂U hg0 hgU hg_pos).csInf_eq
  exact ⟨h1.symm, h1.trans h2.symm⟩

end FractionalLovaszPaper

end GeneralLovaszFramework

/-! ### 3. Continuous conductance equivalences under submodular transformations -/

section SubmodTransContinuous
variable {V E : Type*} [Fintype V] [Fintype E]

/-- Symmetric modular volume `volMin (totalDegree W) S` equals
`min (digraphVol W S) (digraphVol W Sᶜ)`. -/
theorem volMin_totalDegree_eq [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    volMin (totalDegree W) S = min (digraphVol W S) (digraphVol W Sᶜ) := by
  rw [volMin_apply, digraphVol_def, digraphVol_def]

/-- For a nonnegative weight matrix `W`, the Lovász extension of
`S ↦ min (digraphVol W S) (digraphVol W Sᶜ)` equals `weightedMedianDev W`. -/
theorem lovaszExtension_min_digraphVol_eq_weightedMedianDev [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (x : V → ℝ) :
    lovaszExtension (fun S ↦ min (digraphVol W S) (digraphVol W Sᶜ)) x =
      weightedMedianDev W x := by
  rw [← funext (volMin_totalDegree_eq W), lovaszExtension_volMin_eq_sInf (totalDegree_nonneg hW),
    weightedMedianDev_def]

private lemma lovaszExtension_volMin_totalDegree_eq [DecidableEq V] {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (x : V → ℝ) :
    lovaszExtension (volMin (totalDegree W)) x = weightedMedianDev W x := by
  rw [funext (volMin_totalDegree_eq W), lovaszExtension_min_digraphVol_eq_weightedMedianDev hW]

private lemma sInf_submodTransCut_div_volMin_eq [DecidableEq V] (W : Matrix V V ℝ)
    (F : Finset V → E → ℝ) :
    sInf ((fun S ↦ min (submodTransCut F S) (submodTransCut F Sᶜ) / volMin (totalDegree W) S) ''
        {S : Finset V | S.Nonempty ∧ S ≠ Finset.univ}) =
      minSubmodTransConductance W F := by
  rw [minSubmodTransConductance_def, properBipartitions_def]; congr 1; ext y
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  dsimp only; rw [submodTransConductance_def, volMin_totalDegree_eq]

private lemma lovaszExtension_min_submodTransCut_le [DecidableEq V] {F : Finset V → E → ℝ}
    (hF0 : submodTransCut F ∅ = 0) (hFU : submodTransCut F Finset.univ = 0) (x : V → ℝ) :
    lovaszExtension (fun S ↦ min (submodTransCut F S) (submodTransCut F Sᶜ)) x ≤
      min (lovaszExtension (submodTransCut F) x)
        (lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x) := by
  let f₂ : Finset V → ℝ := fun S ↦ submodTransCut F Sᶜ
  have hf₂0 : f₂ ∅ = 0 := by dsimp [f₂]; rw [Finset.compl_empty, hFU]
  have hf₂U : f₂ Finset.univ = 0 := by dsimp [f₂]; rw [Finset.compl_univ, hF0]
  exact lovaszExtension_min_le hF0 hf₂0 (hFU.trans hf₂U.symm) x

/-- Set `𝓕(φ_F)` of equivalent continuous objective functions on `V → ℝ` whose minimum over
nonconstant vectors attains `minSubmodTransConductance W trans`. -/
def equivObjSet (W : Matrix V V ℝ) (trans : Finset V → E → ℝ) : Set ((V → ℝ) → ℝ) :=
  {f | IsLeast (f '' {x : V → ℝ | IsNonconstantVec x}) (minSubmodTransConductance W trans)}

theorem equivObjSet_def (W : Matrix V V ℝ) (trans : Finset V → E → ℝ) :
    equivObjSet W trans =
      {f | IsLeast (f '' {x : V → ℝ | IsNonconstantVec x}) (minSubmodTransConductance W trans)} :=
  by rfl

@[simp, grind =] theorem mem_equivObjSet_iff {W : Matrix V V ℝ} {trans : Finset V → E → ℝ}
    {f : (V → ℝ) → ℝ} :
    f ∈ equivObjSet W trans ↔
      IsLeast (f '' {x : V → ℝ | IsNonconstantVec x}) (minSubmodTransConductance W trans) := by
  rfl

/-- Every objective `f ∈ equivObjSet W trans` has infimum over nonconstant vectors equal to
`minSubmodTransConductance W trans`. -/
theorem sInf_eq_of_mem_equivObjSet {W : Matrix V V ℝ} {trans : Finset V → E → ℝ}
    {f : (V → ℝ) → ℝ} (hf : f ∈ equivObjSet W trans) :
    sInf (f '' {x : V → ℝ | IsNonconstantVec x}) = minSubmodTransConductance W trans :=
  (mem_equivObjSet_iff.mp hf).csInf_eq

/-- Exact continuous attainment (`IsLeast`) for conductance under any transformation `F` whose cut
function vanishes at `∅` and `Finset.univ`, via the pointwise minimum of Lovász extensions. -/
theorem isLeast_min_lovaszExtension_submodTransCut_div [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {F : Finset V → E → ℝ} (hF0 : submodTransCut F ∅ = 0) (hFU : submodTransCut F Finset.univ = 0) :
    IsLeast ((fun x : V → ℝ ↦ min (lovaszExtension (submodTransCut F) x)
        (lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x) / weightedMedianDev W x) ''
      {x | IsNonconstantVec x}) (minSubmodTransConductance W F) := by
  have hd_nn := totalDegree_nonneg hW
  let f₂ : Finset V → ℝ := fun S ↦ submodTransCut F Sᶜ
  have hf₂0 : f₂ ∅ = 0 := by dsimp [f₂]; rw [Finset.compl_empty, hFU]
  have hf₂U : f₂ Finset.univ = 0 := by dsimp [f₂]; rw [Finset.compl_univ, hF0]
  have hleast := isLeast_min_lovaszExtension_div hF0 hf₂0 hFU hf₂U
    (volMin_empty hd_nn) (volMin_univ hd_nn) (fun _ ↦ volMin_pos hpos)
  rw [setOf_exists_ne_eq_isNonconstantVec, sInf_submodTransCut_div_volMin_eq] at hleast
  simpa only [lovaszExtension_volMin_totalDegree_eq hW] using hleast

/-- The pointwise-minimum Lovász ratio belongs to `equivObjSet W trans` whenever
`submodTransCut trans` vanishes at `∅` and `Finset.univ`. -/
theorem min_lovaszExtension_submodTransCut_div_mem_equivObjSet [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {trans : Finset V → E → ℝ} (ht0 : submodTransCut trans ∅ = 0)
    (htU : submodTransCut trans Finset.univ = 0) :
    (fun x : V → ℝ ↦ min (lovaszExtension (submodTransCut trans) x)
        (lovaszExtension (fun S ↦ submodTransCut trans Sᶜ) x) / weightedMedianDev W x) ∈
      equivObjSet W trans :=
  mem_equivObjSet_iff.mpr (isLeast_min_lovaszExtension_submodTransCut_div hW hpos ht0 htU)

/-- Continuous infimum equality equating `min (cut_F^{+L} x) (cut_F^{-L} x) / N(x)` over
nonconstant vectors with `minSubmodTransConductance W F`. -/
theorem sInf_min_lovaszExtension_submodTransCut_div_eq [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {F : Finset V → E → ℝ} (hF0 : submodTransCut F ∅ = 0) (hFU : submodTransCut F Finset.univ = 0) :
    sInf ((fun x : V → ℝ ↦ min (lovaszExtension (submodTransCut F) x)
        (lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x) / weightedMedianDev W x) ''
      {x | IsNonconstantVec x}) = minSubmodTransConductance W F :=
  (isLeast_min_lovaszExtension_submodTransCut_div hW hpos hF0 hFU).csInf_eq

/-- Continuous infimum equality for the direct Lovász extension of
`S ↦ min (submodTransCut F S) (submodTransCut F Sᶜ)` divided by `weightedMedianDev W`. -/
theorem sInf_lovaszExtension_min_submodTransCut_div_eq [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {F : Finset V → E → ℝ} (hF0 : submodTransCut F ∅ = 0) (hFU : submodTransCut F Finset.univ = 0) :
    sInf ((fun x : V → ℝ ↦
        lovaszExtension (fun S ↦ min (submodTransCut F S) (submodTransCut F Sᶜ)) x /
          weightedMedianDev W x) '' {x | IsNonconstantVec x}) =
      minSubmodTransConductance W F := by
  have hd_nn := totalDegree_nonneg hW
  let f₂ : Finset V → ℝ := fun S ↦ submodTransCut F Sᶜ
  have hf₂0 : f₂ ∅ = 0 := by dsimp [f₂]; rw [Finset.compl_empty, hFU]
  have hf₂U : f₂ Finset.univ = 0 := by dsimp [f₂]; rw [Finset.compl_univ, hF0]
  have heq := (sInf_min_lovaszExtension_div_eq_sInf_lovaszExtension_div hF0 hf₂0 hFU hf₂U
    (volMin_empty hd_nn) (volMin_univ hd_nn) (fun _ ↦ volMin_pos hpos)).symm.trans
    (sInf_min_lovaszExtension_div_eq_sInf_div hF0 hf₂0 hFU hf₂U
      (volMin_empty hd_nn) (volMin_univ hd_nn) (fun _ ↦ volMin_pos hpos))
  rw [setOf_exists_ne_eq_isNonconstantVec, sInf_submodTransCut_div_volMin_eq] at heq
  simpa only [lovaszExtension_volMin_totalDegree_eq hW] using heq

/-- Majorant principle (`IsLeast`, `{0, 1}`-indicator form): any `H : (V → ℝ) → ℝ` dominating
`min (lovaszExtension (submodTransCut F) x) (lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x)` and
agreeing with `min (submodTransCut F S) (submodTransCut F Sᶜ)` on `{0, 1}`-indicators of proper
bipartitions minimizes `H x / weightedMedianDev W x` at `minSubmodTransConductance W F`. -/
theorem isLeast_majorant_submodTransConductance_of_indVec [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {F : Finset V → E → ℝ} (hF0 : submodTransCut F ∅ = 0) (hFU : submodTransCut F Finset.univ = 0)
    {H : (V → ℝ) → ℝ} (hH_ge : ∀ x : V → ℝ, min (lovaszExtension (submodTransCut F) x)
      (lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x) ≤ H x)
    (hH_ind : ∀ S ∈ properBipartitions V,
      H (indVec S) = min (submodTransCut F S) (submodTransCut F Sᶜ)) :
    IsLeast ((fun x : V → ℝ ↦ H x / weightedMedianDev W x) '' {x | IsNonconstantVec x})
      (minSubmodTransConductance W F) := by
  have hd_nn := totalDegree_nonneg hW
  have hm0 : min (submodTransCut F ∅) (submodTransCut F (∅ : Finset V)ᶜ) = 0 := by
    rw [hF0, Finset.compl_empty, hFU, min_self]
  have hmU : min (submodTransCut F Finset.univ) (submodTransCut F (Finset.univ : Finset V)ᶜ) = 0 :=
    by rw [hFU, Finset.compl_univ, hF0, min_self]
  have hleast := isLeast_majorant_div_lovaszExtension_of_indicator hm0 hmU
    (volMin_empty hd_nn) (volMin_univ hd_nn) (fun _ ↦ volMin_pos hpos)
    (fun x ↦ (lovaszExtension_min_submodTransCut_le hF0 hFU x).trans (hH_ge x))
    fun S hne hnu ↦ by
      rw [← indVec_def]
      exact hH_ind S (mem_properBipartitions_iff.mpr ⟨hne, hnu⟩)
  rw [setOf_exists_ne_eq_isNonconstantVec, sInf_submodTransCut_div_volMin_eq] at hleast
  simpa only [lovaszExtension_volMin_totalDegree_eq hW] using hleast

/-- Majorant principle (`sInf` equality, `{0, 1}`-indicator form) for conductance under `F`. -/
theorem sInf_majorant_submodTransConductance_eq_of_indVec [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {F : Finset V → E → ℝ} (hF0 : submodTransCut F ∅ = 0) (hFU : submodTransCut F Finset.univ = 0)
    {H : (V → ℝ) → ℝ} (hH_ge : ∀ x : V → ℝ, min (lovaszExtension (submodTransCut F) x)
      (lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x) ≤ H x)
    (hH_ind : ∀ S ∈ properBipartitions V,
      H (indVec S) = min (submodTransCut F S) (submodTransCut F Sᶜ)) :
    sInf ((fun x : V → ℝ ↦ H x / weightedMedianDev W x) '' {x | IsNonconstantVec x}) =
      minSubmodTransConductance W F :=
  (isLeast_majorant_submodTransConductance_of_indVec hW hpos hF0 hFU hH_ge hH_ind).csInf_eq

/-- Membership in `equivObjSet W trans` (`{0, 1}`-indicator form): any `F : (V → ℝ) → ℝ`
dominating `min (lovaszExtension (submodTransCut trans) x)
(lovaszExtension (fun S ↦ submodTransCut trans Sᶜ) x)` and matching
`min (submodTransCut trans S) (submodTransCut trans Sᶜ)` on `{0, 1}`-indicators of proper
bipartitions yields `(fun x ↦ F x / weightedMedianDev W x) ∈ equivObjSet W trans`. -/
theorem div_weightedMedianDev_mem_equivObjSet_of_indVec [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {trans : Finset V → E → ℝ} (ht0 : submodTransCut trans ∅ = 0)
    (htU : submodTransCut trans Finset.univ = 0) {F : (V → ℝ) → ℝ}
    (hF_ge : ∀ x : V → ℝ, min (lovaszExtension (submodTransCut trans) x)
      (lovaszExtension (fun S ↦ submodTransCut trans Sᶜ) x) ≤ F x)
    (hF_ind : ∀ S ∈ properBipartitions V,
      F (indVec S) = min (submodTransCut trans S) (submodTransCut trans Sᶜ)) :
    (fun x ↦ F x / weightedMedianDev W x) ∈ equivObjSet W trans :=
  mem_equivObjSet_iff.mpr
    (isLeast_majorant_submodTransConductance_of_indVec hW hpos ht0 htU hF_ge hF_ind)

/-- Majorant principle (`IsLeast`, `{-1, 1}`-signed-indicator form): any `H : (V → ℝ) → ℝ`
dominating `min (lovaszExtension (submodTransCut F) x)
(lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x)` and evaluating to
`2 * min (submodTransCut F S) (submodTransCut F Sᶜ)` on `{-1, 1}`-signed indicators of proper
bipartitions minimizes `H x / weightedMedianDev W x` at `minSubmodTransConductance W F`. -/
theorem isLeast_majorant_submodTransConductance_of_signedInd [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {F : Finset V → E → ℝ} (hF0 : submodTransCut F ∅ = 0) (hFU : submodTransCut F Finset.univ = 0)
    {H : (V → ℝ) → ℝ} (hH_ge : ∀ x : V → ℝ, min (lovaszExtension (submodTransCut F) x)
      (lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x) ≤ H x)
    (hH_sind : ∀ S ∈ properBipartitions V,
      H (signedInd S) = 2 * min (submodTransCut F S) (submodTransCut F Sᶜ)) :
    IsLeast ((fun x : V → ℝ ↦ H x / weightedMedianDev W x) '' {x | IsNonconstantVec x})
      (minSubmodTransConductance W F) := by
  have hd_nn := totalDegree_nonneg hW
  have hm0 : min (submodTransCut F ∅) (submodTransCut F (∅ : Finset V)ᶜ) = 0 := by
    rw [hF0, Finset.compl_empty, hFU, min_self]
  have hmU : min (submodTransCut F Finset.univ) (submodTransCut F (Finset.univ : Finset V)ᶜ) = 0 :=
    by rw [hFU, Finset.compl_univ, hF0, min_self]
  have hleast := isLeast_majorant_div_lovaszExtension_of_signedIndicator hm0 hmU
    (volMin_empty hd_nn) (volMin_univ hd_nn) (fun _ ↦ volMin_pos hpos)
    (fun x ↦ (lovaszExtension_min_submodTransCut_le hF0 hFU x).trans (hH_ge x))
    fun S hne hnu ↦ by
      rw [← signedInd_def]
      exact hH_sind S (mem_properBipartitions_iff.mpr ⟨hne, hnu⟩)
  rw [setOf_exists_ne_eq_isNonconstantVec, sInf_submodTransCut_div_volMin_eq] at hleast
  simpa only [lovaszExtension_volMin_totalDegree_eq hW] using hleast

/-- Majorant principle (`sInf` equality, `{-1, 1}`-signed-indicator form) for conductance under
`F`. -/
theorem sInf_majorant_submodTransConductance_eq_of_signedInd [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {F : Finset V → E → ℝ} (hF0 : submodTransCut F ∅ = 0) (hFU : submodTransCut F Finset.univ = 0)
    {H : (V → ℝ) → ℝ} (hH_ge : ∀ x : V → ℝ, min (lovaszExtension (submodTransCut F) x)
      (lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x) ≤ H x)
    (hH_sind : ∀ S ∈ properBipartitions V,
      H (signedInd S) = 2 * min (submodTransCut F S) (submodTransCut F Sᶜ)) :
    sInf ((fun x : V → ℝ ↦ H x / weightedMedianDev W x) '' {x | IsNonconstantVec x}) =
      minSubmodTransConductance W F :=
  (isLeast_majorant_submodTransConductance_of_signedInd hW hpos hF0 hFU hH_ge hH_sind).csInf_eq

/-- Membership in `equivObjSet W trans` (`{-1, 1}`-signed-indicator form): any `F : (V → ℝ) → ℝ`
dominating `min (lovaszExtension (submodTransCut trans) x)
(lovaszExtension (fun S ↦ submodTransCut trans Sᶜ) x)` and evaluating to
`2 * min (submodTransCut trans S) (submodTransCut trans Sᶜ)` on `{-1, 1}`-signed indicators of
proper bipartitions yields `(fun x ↦ F x / weightedMedianDev W x) ∈ equivObjSet W trans`. -/
theorem div_weightedMedianDev_mem_equivObjSet_of_signedInd [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W)
    {trans : Finset V → E → ℝ} (ht0 : submodTransCut trans ∅ = 0)
    (htU : submodTransCut trans Finset.univ = 0) {F : (V → ℝ) → ℝ}
    (hF_ge : ∀ x : V → ℝ, min (lovaszExtension (submodTransCut trans) x)
      (lovaszExtension (fun S ↦ submodTransCut trans Sᶜ) x) ≤ F x)
    (hF_sind : ∀ S ∈ properBipartitions V,
      F (signedInd S) = 2 * min (submodTransCut trans S) (submodTransCut trans Sᶜ)) :
    (fun x ↦ F x / weightedMedianDev W x) ∈ equivObjSet W trans :=
  mem_equivObjSet_iff.mpr
    (isLeast_majorant_submodTransConductance_of_signedInd hW hpos ht0 htU hF_ge hF_sind)

/-- Sharpness witness on `Fin 2`: when `submodTransCut F Finset.univ = 0` is dropped, a nonnegative
submodular transformation `F` with `submodTransCut F ∅ = 0` admits a nonconstant `x : Fin 2 → ℝ`
whose continuous Lovász ratio strictly undercuts `minSubmodTransConductance singleArc2 F`. -/
theorem exists_lt_minSubmodTransConductance_of_submodTransCut_univ_ne_zero :
    ∃ (F : Finset (Fin 2) → Fin 1 → ℝ) (x : Fin 2 → ℝ),
      IsSubmodularTransformation F ∧ submodTransCut F ∅ = 0 ∧
        (∀ S, 0 ≤ submodTransCut F S) ∧ IsNonconstantVec x ∧
        min (lovaszExtension (submodTransCut F) x)
            (lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x) /
          weightedMedianDev singleArc2 x < minSubmodTransConductance singleArc2 F := by
  let F : Finset (Fin 2) → Fin 1 → ℝ := fun S _ ↦ if S = ∅ then 0 else 1
  let x : Fin 2 → ℝ := ![-3, -1]
  have hsub : IsSubmodularTransformation F := fun _ ↦ by
    rw [TauCeti.isSubmodular_def]; intro S T
    by_cases h0 : S = ∅ ∨ T = ∅
    · rcases h0 with rfl | rfl <;> simp [F]
    · obtain ⟨hS, hT⟩ := not_or.mp h0
      have hSU : S ⊔ T ≠ ∅ := by simp [hS]
      simp only [F, hSU, hS, hT, ↓reduceIte]; split_ifs <;> norm_num
  have hcut : ∀ S : Finset (Fin 2), submodTransCut F S = if S = ∅ then 0 else 1 := fun S ↦ by
    simp [submodTransCut_def, F]
  have hF0 : submodTransCut F ∅ = 0 := by simp [hcut]
  have hFnn : ∀ S, 0 ≤ submodTransCut F S := fun S ↦ by rw [hcut]; split_ifs <;> norm_num
  have hx_nc : IsNonconstantVec x := ⟨0, 1, by norm_num [x]⟩
  have hx_mono : Monotone (x ∘ Equiv.refl (Fin 2)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [x]
  have hS : (Finset.univ.filter fun e : Fin 2 ↦ x 0 < x e) = {1} := by
    ext e; fin_cases e <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;> norm_num [x]
  have hlov : lovaszExtension (submodTransCut F) x = -1 := by
    rw [lovaszExtension_eq_sum_asc_step hF0 hx_mono, Fin.sum_univ_one]
    repeat rw [Equiv.refl_apply]
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hS, hcut, hcut]
    simp only [(by decide : ({1} : Finset (Fin 2)) ≠ ∅),
      (by decide : (Finset.univ : Finset (Fin 2)) ≠ ∅), ↓reduceIte]
    norm_num [x]
  have hposN : 0 < weightedMedianDev singleArc2 x :=
    weightedMedianDev_pos_of_isNonconstantVec singleArc2_properties.1
      singleArc2_properties.2.2 hx_nc
  have hneg_ratio : min (lovaszExtension (submodTransCut F) x)
      (lovaszExtension (fun S ↦ submodTransCut F Sᶜ) x) / weightedMedianDev singleArc2 x < 0 :=
    div_neg_of_neg_of_pos ((min_le_left _ _).trans_lt (by linarith)) hposN
  have hmin_nn : 0 ≤ minSubmodTransConductance singleArc2 F := by
    rw [minSubmodTransConductance_def]
    refine Real.sInf_nonneg fun _ ⟨S, _, hS_eq⟩ ↦ ?_
    rw [← hS_eq, submodTransConductance_def]
    exact div_nonneg (le_min (hFnn S) (hFnn Sᶜ))
      (le_min (digraphVol_nonneg singleArc2_properties.1 S)
        (digraphVol_nonneg singleArc2_properties.1 Sᶜ))
  exact ⟨F, x, hsub, hF0, hFnn, hx_nc, hneg_ratio.trans_le hmin_nn⟩

end SubmodTransContinuous

/-! ### 3. Lovász extensions of `outCut`, `inCut`, and `minDirCut` -/

section DirectedCutLovasz
variable {V : Type*} [Fintype V]

/-- The Lovász extension of `outCut W` equals `∑ i, ∑ j, W i j * max 0 (x i - x j)`. -/
theorem lovaszExtension_outCut_eq_sum_max (W : Matrix V V ℝ) (x : V → ℝ) :
    lovaszExtension (outCut W) x = ∑ i, ∑ j, W i j * max 0 (x i - x j) := by
  classical rw [funext (outCut_def W), lovaszExtension_directedCut_eq_sum_max (fun i j ↦ W i j)]
/-- The Lovász extension of `outCut W` equals
`∑ i, ∑ j, (W i j / 2) * (x i - x j + |x i - x j|)`. -/
theorem lovaszExtension_outCut_eq_sum_abs (W : Matrix V V ℝ) (x : V → ℝ) :
    lovaszExtension (outCut W) x = ∑ i, ∑ j, W i j / 2 * (x i - x j + |x i - x j|) := by
  classical rw [funext (outCut_def W), lovaszExtension_directedCut_eq_sum_abs (fun i j ↦ W i j)]
/-- Representation of `lovaszExtension (outCut W) x` as `(I(x) + J_0(x)) / 2`. -/
theorem lovaszExtension_outCut_eq_edgeDiffAbs_add_netImbalance (W : Matrix V V ℝ) (x : V → ℝ) :
    lovaszExtension (outCut W) x = (edgeDiffAbs W x + netImbalance W x) / 2 := by
  rw [lovaszExtension_outCut_eq_sum_abs, edgeDiffAbs_def, netImbalance_eq_sum_mul_sub]
  have hterm : ∀ i j : V, W i j / 2 * (x i - x j + |x i - x j|) =
      (W i j * |x i - x j| + W i j * (x i - x j)) / 2 := fun _ _ ↦ by ring
  simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_add_distrib]

/-- The Lovász extension of `inCut W` equals `∑ i, ∑ j, W i j * max 0 (x j - x i)`. -/
theorem lovaszExtension_inCut_eq_sum_max (W : Matrix V V ℝ) (x : V → ℝ) :
    lovaszExtension (inCut W) x = ∑ i, ∑ j, W i j * max 0 (x j - x i) := by
  rw [← funext (outCut_transpose W), lovaszExtension_outCut_eq_sum_max]
  simp only [transpose_apply]; exact Finset.sum_comm
/-- The Lovász extension of `inCut W` equals
`∑ i, ∑ j, (W i j / 2) * (x j - x i + |x j - x i|)`. -/
theorem lovaszExtension_inCut_eq_sum_abs (W : Matrix V V ℝ) (x : V → ℝ) :
    lovaszExtension (inCut W) x = ∑ i, ∑ j, W i j / 2 * (x j - x i + |x j - x i|) := by
  rw [← funext (outCut_transpose W), lovaszExtension_outCut_eq_sum_abs]
  simp only [transpose_apply]; exact Finset.sum_comm
/-- Representation of `lovaszExtension (inCut W) x` as `(I(x) - J_0(x)) / 2`. -/
theorem lovaszExtension_inCut_eq_edgeDiffAbs_sub_netImbalance (W : Matrix V V ℝ) (x : V → ℝ) :
    lovaszExtension (inCut W) x = (edgeDiffAbs W x - netImbalance W x) / 2 := by
  rw [lovaszExtension_inCut_eq_sum_abs, edgeDiffAbs_def, netImbalance_eq_sum_mul_sub]
  have hterm : ∀ i j : V, W i j / 2 * (x j - x i + |x j - x i|) =
      (W i j * |x i - x j| - W i j * (x i - x j)) / 2 := fun i j ↦ by
    rw [abs_sub_comm (x j) (x i)]; ring
  simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_sub_distrib]

/-- The minimum of `lovaszExtension (outCut W) x` and `lovaszExtension (inCut W) x` equals
`dirCutLovaszBound W x = (I(x) - J(x)) / 2`. -/
theorem min_lovaszExtension_outCut_inCut_eq_dirCutLovaszBound (W : Matrix V V ℝ) (x : V → ℝ) :
    min (lovaszExtension (outCut W) x) (lovaszExtension (inCut W) x) = dirCutLovaszBound W x := by
  rw [lovaszExtension_outCut_eq_sum_max, lovaszExtension_inCut_eq_sum_max,
    dirCutLovaszBound_eq_min_lovasz]
/-- Upper bound `lovaszExtension (minDirCut W) x ≤ dirCutLovaszBound W x` for any weight matrix
`W`. -/
theorem lovaszExtension_minDirCut_le_dirCutLovaszBound (W : Matrix V V ℝ) (x : V → ℝ) :
    lovaszExtension (minDirCut W) x ≤ dirCutLovaszBound W x := by
  rw [← min_lovaszExtension_outCut_inCut_eq_dirCutLovaszBound W x, funext (minDirCut_def W)]
  exact lovaszExtension_min_le (outCut_empty W) (inCut_empty W)
    ((outCut_univ W).trans (inCut_univ W).symm) x
/-- Complete majorization chain `lovaszExtension (minDirCut W) x ≤ dsiNumerator W x` for any
nonnegative weight matrix `W`. -/
theorem lovaszExtension_minDirCut_le_dsiNumerator {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (x : V → ℝ) : lovaszExtension (minDirCut W) x ≤ dsiNumerator W x :=
  (lovaszExtension_minDirCut_le_dirCutLovaszBound W x).trans
    (dirCutLovaszBound_le_dsiNumerator hW x)

end DirectedCutLovasz

/-! ### 4. Source Erratum 1 (`{0, 1}` residual) and `{-1, 1}` signed-indicator tightness -/

section IndicatorAndSignedIndEval

section ArbitraryDigraph
variable {V : Type*} [Fintype V]

private lemma sum_univ_matrix_four_blocks [DecidableEq V] (W : Matrix V V ℝ) (S : Finset V) :
    (∑ i : V, ∑ j : V, W i j) =
      (∑ i ∈ S, ∑ j ∈ S, W i j) + outCut W S + inCut W S + ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, W i j := by
  rw [← Finset.sum_add_sum_compl S (fun i ↦ ∑ j : V, W i j), outCut_def, inCut_def]
  have h1 : (∑ i ∈ S, ∑ j : V, W i j) =
      (∑ i ∈ S, ∑ j ∈ S, W i j) + ∑ i ∈ S, ∑ j ∈ Sᶜ, W i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_sum_compl S fun j ↦ W i j).symm
  have h2 : (∑ i ∈ Sᶜ, ∑ j : V, W i j) =
      (∑ i ∈ Sᶜ, ∑ j ∈ S, W i j) + ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, W i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_add_sum_compl S fun j ↦ W i j).symm
  rw [h1, h2]; ring

private lemma min_eq_half_add_sub_abs (a b : ℝ) : (a + b - |a - b|) / 2 = min a b := by
  rcases le_or_gt a b with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h.le, abs_of_nonneg (sub_nonneg.mpr h.le)]; ring

/-- Every nonempty subset `S : Finset V` has `‖indVec S‖ = 1`. -/
theorem norm_indVec_of_nonempty {S : Finset V} (hS : S.Nonempty) : ‖indVec S‖ = 1 := by
  obtain ⟨i₀, hi₀⟩ := hS
  have : Nonempty V := ⟨i₀⟩
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
  · rcases indVec_eq_zero_or_one S i with h | h <;> simp [h]
  · simpa only [indVec_apply_of_mem hi₀, norm_one] using norm_le_pi_norm (indVec S) i₀

/-- On `{0, 1}`-indicators `indVec S`, `edgeSumAbs` counts internal `S → S` arcs with weight `2`,
boundary arcs with weight `1`, and internal `Sᶜ → Sᶜ` arcs with weight `0`. -/
theorem edgeSumAbs_indVec (W : Matrix V V ℝ) (S : Finset V) :
    edgeSumAbs W (indVec S) =
      2 * (∑ i ∈ S, ∑ j ∈ S, W i j) + outCut W S + inCut W S := by
  classical
  have hterm : ∀ i j : V, W i j * |indVec S i + indVec S j| =
      2 * (if i ∈ S then if j ∈ S then W i j else 0 else 0) +
        W i j * (indVec S i + indVec S j - 2 * indVec S i * indVec S j) := fun i j ↦ by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [indVec_apply, hi, hj, ↓reduceIte]
    · rw [(by norm_num : |(1 : ℝ) + 1| = 2)]; ring
    · rw [(by norm_num : |(1 : ℝ) + 0| = 1)]; ring
    · rw [(by norm_num : |(0 : ℝ) + 1| = 1)]; ring
    · rw [(by norm_num : |(0 : ℝ) + 0| = 0)]; ring
  have hin : (∑ i : V, ∑ j : V, if i ∈ S then if j ∈ S then W i j else 0 else 0) =
      ∑ i ∈ S, ∑ j ∈ S, W i j := by
    have hrow : ∀ i : V, (∑ j : V, if i ∈ S then if j ∈ S then W i j else 0 else 0) =
        if i ∈ S then ∑ j ∈ S, W i j else 0 := fun i ↦ by
      by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [hrow]; rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [edgeSumAbs_def]; simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hin, ← gurobiCutNum_def, gurobiCutNum_indVec W S, add_assoc]

/-- Evaluating `netImbalance` at `indVec S` gives `outCut W S - inCut W S`. -/
theorem netImbalance_indVec (W : Matrix V V ℝ) (S : Finset V) :
    netImbalance W (indVec S) = outCut W S - inCut W S := by
  classical
  rw [netImbalance_def, outCut_sub_inCut_eq_sum_deltaDegree W S]
  simp only [indVec_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

/-- Evaluating `absNetImbalance` at `indVec S` gives `|outCut W S - inCut W S|`. -/
theorem absNetImbalance_indVec (W : Matrix V V ℝ) (S : Finset V) :
    absNetImbalance W (indVec S) = |outCut W S - inCut W S| := by
  rw [absNetImbalance_def, netImbalance_indVec]

/-- Exact `{0, 1}`-indicator formula for `dsiNumerator`: for any nonempty `S : Finset V`,
`dsiNumerator W (indVec S)` equals `minDirCut W S` plus the residual internal arc sum on `Sᶜ`. -/
theorem dsiNumerator_indVec_of_nonempty [DecidableEq V] (W : Matrix V V ℝ) {S : Finset V}
    (hS : S.Nonempty) :
    dsiNumerator W (indVec S) = minDirCut W S + ∑ i ∈ Sᶜ, ∑ j ∈ Sᶜ, W i j := by
  rw [dsiNumerator_def, norm_indVec_of_nonempty hS, mul_one, digraphVol_univ_eq_two_mul_sum,
    sum_univ_matrix_four_blocks W S, edgeSumAbs_indVec W S, absNetImbalance_indVec W S,
    minDirCut_def, ← min_eq_half_add_sub_abs]; ring

/-- Evaluating `edgeDiffAbs` at `signedInd S` gives `2 * (outCut W S + inCut W S)`. -/
theorem edgeDiffAbs_signedInd (W : Matrix V V ℝ) (S : Finset V) :
    edgeDiffAbs W (signedInd S) = 2 * (outCut W S + inCut W S) := by
  classical
  have hterm : ∀ i j : V, W i j * |signedInd S i - signedInd S j| =
      2 * (W i j * (indVec S i + indVec S j - 2 * indVec S i * indVec S j)) := fun i j ↦ by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      norm_num [signedInd_apply, indVec_apply, hi, hj] <;> ring
  rw [edgeDiffAbs_def]; simp_rw [hterm, ← Finset.mul_sum]
  rw [← gurobiCutNum_def, gurobiCutNum_indVec W S]

/-- Evaluating `edgeSumAbs` at `signedInd S` gives
`digraphVol W Finset.univ - 2 * (outCut W S + inCut W S)`. -/
theorem edgeSumAbs_signedInd (W : Matrix V V ℝ) (S : Finset V) :
    edgeSumAbs W (signedInd S) = digraphVol W Finset.univ - 2 * (outCut W S + inCut W S) := by
  classical
  have hpoint : ∀ i j : V,
      |signedInd S i + signedInd S j| + |signedInd S i - signedInd S j| = 2 := fun i j ↦ by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> norm_num [signedInd_apply, hi, hj]
  have hsum : edgeSumAbs W (signedInd S) + edgeDiffAbs W (signedInd S) =
      digraphVol W Finset.univ := by
    rw [edgeSumAbs_def, edgeDiffAbs_def, digraphVol_univ_eq_two_mul_sum, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, ← mul_add, hpoint, mul_comm _ (2 : ℝ), ← Finset.mul_sum]
  linarith [edgeDiffAbs_signedInd W S]

/-- Evaluating `netImbalance` at `signedInd S` gives `2 * (outCut W S - inCut W S)`. -/
theorem netImbalance_signedInd (W : Matrix V V ℝ) (S : Finset V) :
    netImbalance W (signedInd S) = 2 * (outCut W S - inCut W S) := by
  have hrew : (∑ i : V, deltaDegree W i * signedInd S i) =
      2 * (∑ i : V, deltaDegree W i * indVec S i) - ∑ i : V, deltaDegree W i := by
    simp_rw [signedInd_eq_two_mul_indVec_sub_one, mul_sub, mul_one, Finset.sum_sub_distrib,
      Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [netImbalance_def, hrew, ← netImbalance_def, netImbalance_indVec W S,
    sum_deltaDegree_eq_zero W, sub_zero]
/-- Evaluating `absNetImbalance` at `signedInd S` gives `2 * |outCut W S - inCut W S|`. -/
theorem absNetImbalance_signedInd (W : Matrix V V ℝ) (S : Finset V) :
    absNetImbalance W (signedInd S) = 2 * |outCut W S - inCut W S| := by
  rw [absNetImbalance_def, netImbalance_signedInd, abs_mul, abs_of_nonneg zero_le_two]
/-- On a nonempty finite vertex set, `dsiNumerator W (signedInd S) = 2 * minDirCut W S`. -/
theorem dsiNumerator_signedInd [Nonempty V] (W : Matrix V V ℝ) (S : Finset V) :
    dsiNumerator W (signedInd S) = 2 * minDirCut W S := by
  rw [dsiNumerator_def, norm_signedInd, mul_one, edgeSumAbs_signedInd, absNetImbalance_signedInd,
    minDirCut_def, ← min_eq_half_add_sub_abs]; ring
/-- Evaluating `dirCutLovaszBound` at `signedInd S` gives `2 * minDirCut W S`. -/
theorem dirCutLovaszBound_signedInd (W : Matrix V V ℝ) (S : Finset V) :
    dirCutLovaszBound W (signedInd S) = 2 * minDirCut W S := by
  rw [dirCutLovaszBound_def, edgeDiffAbs_signedInd, absNetImbalance_signedInd, minDirCut_def,
    ← min_eq_half_add_sub_abs]; ring
/-- For a nonnegative weight matrix `W`, `weightedMedianDev W (signedInd S)` equals
`2 * min (digraphVol W S) (digraphVol W Sᶜ)`. -/
theorem weightedMedianDev_signedInd [DecidableEq V] {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (S : Finset V) :
    weightedMedianDev W (signedInd S) = 2 * min (digraphVol W S) (digraphVol W Sᶜ) := by
  have hrew : signedInd S = fun i ↦ ((2 : ℝ) • indVec S) i + (-1) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, signedInd_eq_two_mul_indVec_sub_one]; ring
  rw [hrew, weightedMedianDev_add_const W, weightedMedianDev_smul_of_nonneg W zero_le_two,
    weightedMedianDev_indVec hW S]
/-- On a nonempty finite vertex set with nonnegative weights, `dsiRatio W (signedInd S)` equals
`dirConductance W S`. -/
theorem dsiRatio_signedInd [Nonempty V] {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (S : Finset V) : dsiRatio W (signedInd S) = dirConductance W S := by
  classical rw [dsiRatio_def, dsiNumerator_signedInd, weightedMedianDev_signedInd hW,
    dirConductance_def, mul_div_mul_left _ _ two_ne_zero]
/-- For a nonnegative weight matrix `W`, `tildeRatio W (signedInd S)` equals
`dirConductance W S`. -/
theorem tildeRatio_signedInd {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix) (S : Finset V) :
    tildeRatio W (signedInd S) = dirConductance W S := by
  classical rw [tildeRatio_def, dirCutLovaszBound_signedInd, weightedMedianDev_signedInd hW,
    dirConductance_def, mul_div_mul_left _ _ two_ne_zero]

end ArbitraryDigraph

/-- Counterexample on `directedPath3` (`0 → 1 → 2` on `Fin 3`): `{0} ∈ properBipartitions (Fin 3)`
has `minDirCut directedPath3 {0} = 0` whereas `dsiNumerator directedPath3 (indVec {0}) = 1`. -/
theorem dsiNumerator_indVec_ne_minDirCut_directedPath3 :
    ({0} : Finset (Fin 3)) ∈ properBipartitions (Fin 3) ∧
      minDirCut directedPath3 {0} = 0 ∧
      dsiNumerator directedPath3 (indVec {0}) = 1 ∧
      dsiNumerator directedPath3 (indVec {0}) ≠ minDirCut directedPath3 {0} := by
  have hc0 : ({0} : Finset (Fin 3))ᶜ = {1, 2} := by decide
  have hin : inCut directedPath3 {0} = 0 := by
    rw [inCut_def, hc0, Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton]
    norm_num
  have hcut : minDirCut directedPath3 {0} = 0 := by
    rw [minDirCut_def, hin, min_eq_right (outCut_nonneg directedPath3_properties.1 _)]
  have hrem : (∑ i ∈ ({0} : Finset (Fin 3))ᶜ, ∑ j ∈ ({0} : Finset (Fin 3))ᶜ,
      directedPath3 i j) = 1 := by
    rw [hc0, Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
    norm_num
  have hnum : dsiNumerator directedPath3 (indVec {0}) = 1 := by
    rw [dsiNumerator_indVec_of_nonempty directedPath3 (Finset.singleton_nonempty 0), hcut, hrem,
      zero_add]
  exact ⟨mem_properBipartitions_iff.mpr ⟨Finset.singleton_nonempty 0, by decide⟩, hcut, hnum,
    by rw [hnum, hcut]; exact one_ne_zero⟩

end IndicatorAndSignedIndEval

/-! ### 5. Exact continuous equivalence for directed conductance -/

section MainEquivalence

section ArbitraryNontrivial
variable {V : Type*} [Fintype V] [Nontrivial V]

/-- Exact continuous attainment (`IsLeast`) for `tildeRatio W` over nonconstant vectors, achieving
`minDirConductance W`. -/
theorem isLeast_tildeRatio {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    IsLeast (tildeRatio W '' {x : V → ℝ | IsNonconstantVec x}) (minDirConductance W) := by
  classical
  have hleast := isLeast_majorant_submodTransConductance_of_indVec hW hpos
    (F := digraphArcTrans W) (by simp) (by simp) (H := dirCutLovaszBound W)
    (fun x ↦ by
      simp only [funext (submodTransCut_digraphArcTrans W), outCut_compl]
      exact (min_lovaszExtension_outCut_inCut_eq_dirCutLovaszBound W x).le)
    (fun S _ ↦ by
      simp only [submodTransCut_digraphArcTrans, outCut_compl, dirCutLovaszBound_indVec,
        minDirCut_def])
  rwa [minSubmodTransConductance_digraphArcTrans, ← funext (tildeRatio_def W)] at hleast

/-- Exact continuous attainment (`IsLeast`) for `dsiRatio W` over nonconstant vectors, achieving
`minDirConductance W`. -/
theorem isLeast_dsiRatio {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    IsLeast (dsiRatio W '' {x : V → ℝ | IsNonconstantVec x}) (minDirConductance W) := by
  classical
  have hleast := isLeast_majorant_submodTransConductance_of_signedInd hW hpos
    (F := digraphArcTrans W) (by simp) (by simp) (H := dsiNumerator W)
    (fun x ↦ by
      simp only [funext (submodTransCut_digraphArcTrans W), outCut_compl]
      rw [min_lovaszExtension_outCut_inCut_eq_dirCutLovaszBound W x]
      exact dirCutLovaszBound_le_dsiNumerator hW x)
    (fun S _ ↦ by
      simp only [submodTransCut_digraphArcTrans, outCut_compl, dsiNumerator_signedInd,
        minDirCut_def])
  rwa [minSubmodTransConductance_digraphArcTrans, ← funext (dsiRatio_def W)] at hleast

/-- `tildeRatio W` belongs to the equivalent objective class
`equivObjSet W (digraphArcTrans W)`. -/
theorem tildeRatio_mem_equivObjSet {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    tildeRatio W ∈ equivObjSet W (digraphArcTrans W) := by
  rw [mem_equivObjSet_iff, minSubmodTransConductance_digraphArcTrans]
  exact isLeast_tildeRatio hW hpos

/-- `dsiRatio W` belongs to the equivalent objective class
`equivObjSet W (digraphArcTrans W)`. -/
theorem dsiRatio_mem_equivObjSet {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    dsiRatio W ∈ equivObjSet W (digraphArcTrans W) := by
  rw [mem_equivObjSet_iff, minSubmodTransConductance_digraphArcTrans]
  exact isLeast_dsiRatio hW hpos

/-- The infimum of `tildeRatio W` over nonconstant vectors equals `minDirConductance W`. -/
theorem sInf_tildeRatio_eq_minDirConductance {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    sInf (tildeRatio W '' {x : V → ℝ | IsNonconstantVec x}) = minDirConductance W :=
  (isLeast_tildeRatio hW hpos).csInf_eq
/-- The infimum of `dsiRatio W` over nonconstant vectors equals `minDirConductance W`. -/
theorem sInf_dsiRatio_eq_minDirConductance {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    sInf (dsiRatio W '' {x : V → ℝ | IsNonconstantVec x}) = minDirConductance W :=
  (isLeast_dsiRatio hW hpos).csInf_eq
/-- Both `tildeRatio W` and `dsiRatio W` share the exact same infimum over nonconstant vectors. -/
theorem sInf_tildeRatio_eq_sInf_dsiRatio {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    sInf (tildeRatio W '' {x : V → ℝ | IsNonconstantVec x}) =
      sInf (dsiRatio W '' {x : V → ℝ | IsNonconstantVec x}) :=
  (sInf_tildeRatio_eq_minDirConductance hW hpos).trans
    (sInf_dsiRatio_eq_minDirConductance hW hpos).symm

end ArbitraryNontrivial

/-- Concrete positive and negative membership witnesses for `equivObjSet` on `singleArc2`
(`Fin 2`): both `tildeRatio singleArc2` and `dsiRatio singleArc2` belong to
`equivObjSet singleArc2 (digraphArcTrans singleArc2)`, whereas the constant functional `fun _ ↦ 1`
does not. -/
theorem equivObjSet_singleArc2_witness :
    tildeRatio singleArc2 ∈ equivObjSet singleArc2 (digraphArcTrans singleArc2) ∧
      dsiRatio singleArc2 ∈ equivObjSet singleArc2 (digraphArcTrans singleArc2) ∧
      (fun _ : Fin 2 → ℝ ↦ (1 : ℝ)) ∉ equivObjSet singleArc2 (digraphArcTrans singleArc2) := by
  refine ⟨tildeRatio_mem_equivObjSet singleArc2_properties.1 singleArc2_properties.2.2,
    dsiRatio_mem_equivObjSet singleArc2_properties.1 singleArc2_properties.2.2, fun hmem ↦ ?_⟩
  rw [mem_equivObjSet_iff, minSubmodTransConductance_digraphArcTrans,
    minDirConductance_singleArc2] at hmem
  obtain ⟨_, _, h10⟩ := hmem.1
  exact one_ne_zero h10

end MainEquivalence

/-! ### 6. Single directed conductance and undirected conductance -/

section SingleDirectedAndUndirected

section SingleDirected
variable {V : Type*} [Fintype V]

private lemma sInf_outCut_div_volMin_eq [DecidableEq V] (W : Matrix V V ℝ) :
    sInf ((fun S ↦ outCut W S / volMin (totalDegree W) S) ''
        {S : Finset V | S.Nonempty ∧ S ≠ Finset.univ}) = minOutConductance W := by
  rw [minOutConductance_def, properBipartitions_def]; congr 1; ext y
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ ?_
  dsimp only; rw [outConductance_def, volMin_totalDegree_eq]

variable [Nontrivial V]

/-- Exact continuous attainment (`IsLeast`) for `(Vol(V) ‖x‖ - I^+(x) + J_0(x)) / (2 N(x))` over
nonconstant vectors, achieving `minOutConductance W`. -/
theorem isLeast_singleDirDsiRatio_add {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    IsLeast ((fun x : V → ℝ ↦
        (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x + netImbalance W x) /
          (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) (minOutConductance W) := by
  classical
  have hd_nn := totalDegree_nonneg hW
  let H : (V → ℝ) → ℝ :=
    fun x ↦ (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x + netImbalance W x) / 2
  have hH_ge : ∀ x : V → ℝ, lovaszExtension (outCut W) x ≤ H x := fun x ↦ by
    rw [lovaszExtension_outCut_eq_edgeDiffAbs_add_netImbalance]; dsimp only [H]
    linarith [edgeDiffAbs_add_edgeSumAbs_le hW x]
  have hH_sind : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      H (fun e ↦ if e ∈ S then 1 else -1) = 2 * outCut W S := fun S _ _ ↦ by
    rw [← signedInd_def]; dsimp only [H]
    rw [norm_signedInd, mul_one, edgeSumAbs_signedInd, netImbalance_signedInd]; ring
  have hleast := isLeast_majorant_div_lovaszExtension_of_signedIndicator
    (outCut_empty W) (outCut_univ W) (volMin_empty hd_nn) (volMin_univ hd_nn)
    (fun _ ↦ volMin_pos hpos) hH_ge hH_sind
  rw [setOf_exists_ne_eq_isNonconstantVec, sInf_outCut_div_volMin_eq] at hleast
  simpa only [H, lovaszExtension_volMin_totalDegree_eq hW, div_div] using hleast

/-- Exact continuous attainment (`IsLeast`) for `(Vol(V) ‖x‖ - I^+(x) - J_0(x)) / (2 N(x))` over
nonconstant vectors, achieving `minOutConductance W`. -/
theorem isLeast_singleDirDsiRatio_sub {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    IsLeast ((fun x : V → ℝ ↦
        (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x - netImbalance W x) /
          (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) (minOutConductance W) := by
  have himg := image_neg_isNonconstantVec fun x : V → ℝ ↦
    (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x + netImbalance W x) /
      (2 * weightedMedianDev W x)
  simp only [norm_neg, edgeSumAbs_neg, netImbalance_neg, weightedMedianDev_neg,
    ← sub_eq_add_neg] at himg
  rw [himg]; exact isLeast_singleDirDsiRatio_add hW hpos

/-- Continuous infimum equality for `(Vol(V) ‖x‖ - I^+(x) - J_0(x)) / (2 N(x))`. -/
theorem sInf_singleDirDsiRatio_sub_eq_minOutConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦
        (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x - netImbalance W x) /
          (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) = minOutConductance W :=
  (isLeast_singleDirDsiRatio_sub hW hpos).csInf_eq
/-- Continuous infimum equality for `(Vol(V) ‖x‖ - I^+(x) + J_0(x)) / (2 N(x))`. -/
theorem sInf_singleDirDsiRatio_add_eq_minOutConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦
        (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x + netImbalance W x) /
          (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) = minOutConductance W :=
  (isLeast_singleDirDsiRatio_add hW hpos).csInf_eq

/-- Exact continuous attainment (`IsLeast`) for `(I(x) + J_0(x)) / (2 N(x))` over nonconstant
vectors, achieving `minOutConductance W`. -/
theorem isLeast_singleDirDiffRatio_add {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    IsLeast ((fun x : V → ℝ ↦ (edgeDiffAbs W x + netImbalance W x) /
        (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) (minOutConductance W) := by
  classical
  have hd_nn := totalDegree_nonneg hW
  have hleast := isLeast_lovaszExtension_div (outCut_empty W) (outCut_univ W)
    (volMin_empty hd_nn) (volMin_univ hd_nn) (fun _ ↦ volMin_pos hpos)
  rw [setOf_exists_ne_eq_isNonconstantVec, sInf_outCut_div_volMin_eq] at hleast
  simpa only [lovaszExtension_outCut_eq_edgeDiffAbs_add_netImbalance,
    lovaszExtension_volMin_totalDegree_eq hW, div_div] using hleast
/-- Exact continuous attainment (`IsLeast`) for `(I(x) - J_0(x)) / (2 N(x))` over nonconstant
vectors, achieving `minOutConductance W`. -/
theorem isLeast_singleDirDiffRatio_sub {W : Matrix V V ℝ} (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    IsLeast ((fun x : V → ℝ ↦ (edgeDiffAbs W x - netImbalance W x) /
        (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) (minOutConductance W) := by
  have himg := image_neg_isNonconstantVec fun x : V → ℝ ↦
    (edgeDiffAbs W x + netImbalance W x) / (2 * weightedMedianDev W x)
  simp only [edgeDiffAbs_neg, netImbalance_neg, weightedMedianDev_neg, ← sub_eq_add_neg] at himg
  rw [himg]; exact isLeast_singleDirDiffRatio_add hW hpos
/-- Continuous infimum equality for `(I(x) - J_0(x)) / (2 N(x))`. -/
theorem sInf_singleDirDiffRatio_sub_eq_minOutConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦ (edgeDiffAbs W x - netImbalance W x) /
        (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) = minOutConductance W :=
  (isLeast_singleDirDiffRatio_sub hW hpos).csInf_eq
/-- Continuous infimum equality for `(I(x) + J_0(x)) / (2 N(x))`. -/
theorem sInf_singleDirDiffRatio_add_eq_minOutConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦ (edgeDiffAbs W x + netImbalance W x) /
        (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) = minOutConductance W :=
  (isLeast_singleDirDiffRatio_add hW hpos).csInf_eq

/-- Exact continuous attainment (`IsLeast`) for `(Vol(V) ‖x‖ - I^+(x) - J_0(x)) / (2 N(x))` over
nonconstant vectors, achieving `minInConductance W`. -/
theorem isLeast_singleDirDsiRatio_sub_minInConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    IsLeast ((fun x : V → ℝ ↦
        (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x - netImbalance W x) /
          (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) (minInConductance W) :=
  minOutConductance_eq_minInConductance W ▸ isLeast_singleDirDsiRatio_sub hW hpos

/-- Exact continuous attainment (`IsLeast`) for `(I(x) - J_0(x)) / (2 N(x))` over nonconstant
vectors, achieving `minInConductance W`. -/
theorem isLeast_singleDirDiffRatio_sub_minInConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    IsLeast ((fun x : V → ℝ ↦ (edgeDiffAbs W x - netImbalance W x) /
        (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) (minInConductance W) :=
  minOutConductance_eq_minInConductance W ▸ isLeast_singleDirDiffRatio_sub hW hpos

/-- Continuous infimum equality for `(Vol(V) ‖x‖ - I^+(x) - J_0(x)) / (2 N(x))` and
`minInConductance W`. -/
theorem sInf_singleDirDsiRatio_sub_eq_minInConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦
        (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x - netImbalance W x) /
          (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) = minInConductance W :=
  (isLeast_singleDirDsiRatio_sub_minInConductance hW hpos).csInf_eq

/-- Continuous infimum equality for `(I(x) - J_0(x)) / (2 N(x))` and `minInConductance W`. -/
theorem sInf_singleDirDiffRatio_sub_eq_minInConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦ (edgeDiffAbs W x - netImbalance W x) /
        (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) = minInConductance W :=
  (isLeast_singleDirDiffRatio_sub_minInConductance hW hpos).csInf_eq

/-- Exact continuous attainment (`IsLeast`) for `(Vol(V) ‖x‖ - I^+(x) + J_0(x)) / (2 N(x))` over
nonconstant vectors, achieving `minInConductance W`. -/
theorem isLeast_singleDirDsiRatio_add_minInConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    IsLeast ((fun x : V → ℝ ↦
        (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x + netImbalance W x) /
          (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) (minInConductance W) :=
  minOutConductance_eq_minInConductance W ▸ isLeast_singleDirDsiRatio_add hW hpos

/-- Exact continuous attainment (`IsLeast`) for `(I(x) + J_0(x)) / (2 N(x))` over nonconstant
vectors, achieving `minInConductance W`. -/
theorem isLeast_singleDirDiffRatio_add_minInConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    IsLeast ((fun x : V → ℝ ↦ (edgeDiffAbs W x + netImbalance W x) /
        (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) (minInConductance W) :=
  minOutConductance_eq_minInConductance W ▸ isLeast_singleDirDiffRatio_add hW hpos

/-- Continuous infimum equality for `(Vol(V) ‖x‖ - I^+(x) + J_0(x)) / (2 N(x))` and
`minInConductance W`. -/
theorem sInf_singleDirDsiRatio_add_eq_minInConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦
        (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x + netImbalance W x) /
          (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) = minInConductance W :=
  (isLeast_singleDirDsiRatio_add_minInConductance hW hpos).csInf_eq

/-- Continuous infimum equality for `(I(x) + J_0(x)) / (2 N(x))` and `minInConductance W`. -/
theorem sInf_singleDirDiffRatio_add_eq_minInConductance {W : Matrix V V ℝ}
    (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦ (edgeDiffAbs W x + netImbalance W x) /
        (2 * weightedMedianDev W x)) '' {x | IsNonconstantVec x}) = minInConductance W :=
  (isLeast_singleDirDiffRatio_add_minInConductance hW hpos).csInf_eq

end SingleDirected

section Undirected
variable {V : Type*} [Fintype V]

/-- For a symmetric matrix `W`, every vertex has zero degree imbalance `deltaDegree W v = 0`. -/
theorem deltaDegree_eq_zero_of_isSymm {W : Matrix V V ℝ} (hSymm : W.IsSymm) (v : V) :
    deltaDegree W v = 0 :=
  (deltaDegree_eq_zero_iff_isWeightBalanced W).mpr hSymm.isWeightBalanced v
/-- For a symmetric matrix `W`, the signed net imbalance `netImbalance W x` vanishes
identically. -/
theorem netImbalance_eq_zero_of_isSymm {W : Matrix V V ℝ} (hSymm : W.IsSymm) (x : V → ℝ) :
    netImbalance W x = 0 := by
  rw [netImbalance_def]; simp only [deltaDegree_eq_zero_of_isSymm hSymm, zero_mul,
    Finset.sum_const_zero]
/-- For a symmetric matrix `W`, `absNetImbalance W x` vanishes identically. -/
theorem absNetImbalance_eq_zero_of_isSymm {W : Matrix V V ℝ} (hSymm : W.IsSymm) (x : V → ℝ) :
    absNetImbalance W x = 0 := by
  rw [absNetImbalance_def, netImbalance_eq_zero_of_isSymm hSymm, abs_zero]
/-- For a symmetric matrix `W`, undirected degree `W.outWeight v` equals `totalDegree W v / 2`. -/
theorem outWeight_eq_totalDegree_div_two_of_isSymm {W : Matrix V V ℝ} (hSymm : W.IsSymm) (v : V) :
    W.outWeight v = totalDegree W v / 2 := by
  rw [totalDegree_apply, ← hSymm.isWeightBalanced.outWeight_eq_inWeight v]; ring

/-- For a symmetric matrix `W`, undirected conductance
`outCut W S / min (∑ v ∈ S, W.outWeight v) (∑ v ∈ Sᶜ, W.outWeight v)` equals
`2 * dirConductance W S`. -/
theorem undirectedConductance_eq_two_mul_dirConductance_of_isSymm [DecidableEq V]
    {W : Matrix V V ℝ} (hSymm : W.IsSymm) (S : Finset V) :
    outCut W S / min (∑ v ∈ S, W.outWeight v) (∑ v ∈ Sᶜ, W.outWeight v) =
      2 * dirConductance W S := by
  have hcut : minDirCut W S = outCut W S := by
    rw [minDirCut_def, ← outCut_eq_inCut_of_isWeightBalanced hSymm.isWeightBalanced S, min_self]
  have hvol : ∀ T : Finset V, ∑ v ∈ T, W.outWeight v = digraphVol W T / 2 := fun T ↦ by
    simp_rw [outWeight_eq_totalDegree_div_two_of_isSymm hSymm, ← Finset.sum_div, digraphVol_def]
  have hmin_half : min (digraphVol W S / 2) (digraphVol W Sᶜ / 2) =
      min (digraphVol W S) (digraphVol W Sᶜ) / 2 := by
    rcases le_total (digraphVol W S) (digraphVol W Sᶜ) with h | h
    · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right h zero_le_two)]
    · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right h zero_le_two)]
  rw [hvol S, hvol Sᶜ, hmin_half, dirConductance_def, hcut]
  by_cases hd : min (digraphVol W S) (digraphVol W Sᶜ) = 0 <;> [simp [hd]; field_simp [hd]]

/-- For a symmetric matrix `W`, the discrete minimum of undirected conductance over
`properBipartitions V` equals `2 * minDirConductance W`. -/
theorem sInf_undirectedConductance_eq_two_mul_minDirConductance_of_isSymm [DecidableEq V]
    {W : Matrix V V ℝ} (hSymm : W.IsSymm) :
    sInf ((fun S ↦ outCut W S / min (∑ v ∈ S, W.outWeight v) (∑ v ∈ Sᶜ, W.outWeight v)) ''
        properBipartitions V) = 2 * minDirConductance W := by
  simp_rw [undirectedConductance_eq_two_mul_dirConductance_of_isSymm hSymm]
  have hsmul : ((fun S ↦ 2 * dirConductance W S) '' properBipartitions V) =
      (2 : ℝ) • (dirConductance W '' properBipartitions V) := by
    ext y; simp [Set.mem_smul_set, smul_eq_mul]
  rw [hsmul, Real.sInf_smul_of_nonneg zero_le_two, smul_eq_mul, ← minDirConductance_def]

private lemma isLeast_two_mul_image {α : Type*} {s : Set α} {r : α → ℝ} {m : ℝ}
    (h : IsLeast (r '' s) m) : IsLeast ((fun x ↦ 2 * r x) '' s) (2 * m) := by
  obtain ⟨⟨x₀, hx₀, hr₀⟩, hlb⟩ := h
  refine ⟨⟨x₀, hx₀, by dsimp only; rw [hr₀]⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩; exact mul_le_mul_of_nonneg_left (hlb ⟨x, hx, rfl⟩) zero_le_two

/-- Exact continuous attainment (`IsLeast`) for `(Vol(V) ‖x‖ - I^+(x)) / N(x)` on a symmetric
nonnegative weight matrix with positive total degrees, achieving `2 * minDirConductance W`. -/
theorem isLeast_undirectedDsiRatio_of_isSymm [Nontrivial V] {W : Matrix V V ℝ}
    (hSymm : W.IsSymm) (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    IsLeast ((fun x : V → ℝ ↦
        (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x) / weightedMedianDev W x) ''
      {x | IsNonconstantVec x}) (2 * minDirConductance W) := by
  have hleast := isLeast_two_mul_image (isLeast_dsiRatio hW hpos)
  have hfun : (fun x : V → ℝ ↦ 2 * dsiRatio W x) = fun x : V → ℝ ↦
      (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x) / weightedMedianDev W x := by
    ext x; rw [dsiRatio_def, dsiNumerator_def, absNetImbalance_eq_zero_of_isSymm hSymm, sub_zero,
      ← mul_div_assoc]; congr 1; ring
  rwa [hfun] at hleast

/-- Exact continuous attainment (`IsLeast`) for `I(x) / N(x)` on a symmetric nonnegative weight
matrix with positive total degrees, achieving `2 * minDirConductance W`. -/
theorem isLeast_undirectedDiffRatio_of_isSymm [Nontrivial V] {W : Matrix V V ℝ}
    (hSymm : W.IsSymm) (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    IsLeast ((fun x : V → ℝ ↦ edgeDiffAbs W x / weightedMedianDev W x) ''
      {x | IsNonconstantVec x}) (2 * minDirConductance W) := by
  have hleast := isLeast_two_mul_image (isLeast_tildeRatio hW hpos)
  have hfun : (fun x : V → ℝ ↦ 2 * tildeRatio W x) =
      fun x : V → ℝ ↦ edgeDiffAbs W x / weightedMedianDev W x := by
    ext x; rw [tildeRatio_def, dirCutLovaszBound_def, absNetImbalance_eq_zero_of_isSymm hSymm,
      sub_zero, ← mul_div_assoc]; congr 1; ring
  rwa [hfun] at hleast

/-- Continuous infimum equality for `(Vol(V) ‖x‖ - I^+(x)) / N(x)` on a symmetric nonnegative
weight matrix with positive total degrees. -/
theorem sInf_undirectedDsiRatio_eq_of_isSymm [Nontrivial V] {W : Matrix V V ℝ}
    (hSymm : W.IsSymm) (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦ (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x) /
        weightedMedianDev W x) '' {x | IsNonconstantVec x}) = 2 * minDirConductance W :=
  (isLeast_undirectedDsiRatio_of_isSymm hSymm hW hpos).csInf_eq
/-- Continuous infimum equality for `I(x) / N(x)` on a symmetric nonnegative weight matrix with
positive total degrees. -/
theorem sInf_undirectedDiffRatio_eq_of_isSymm [Nontrivial V] {W : Matrix V V ℝ}
    (hSymm : W.IsSymm) (hW : W.IsNonnegWeightMatrix) (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦ edgeDiffAbs W x / weightedMedianDev W x) ''
      {x | IsNonconstantVec x}) = 2 * minDirConductance W :=
  (isLeast_undirectedDiffRatio_of_isSymm hSymm hW hpos).csInf_eq
/-- Equivalence of both continuous undirected conductance formulations and the discrete undirected
conductance infimum on symmetric nonnegative weight matrices with positive total degrees. -/
theorem sInf_undirectedDsiRatio_eq_sInf_undirectedDiffRatio [DecidableEq V] [Nontrivial V]
    {W : Matrix V V ℝ} (hSymm : W.IsSymm) (hW : W.IsNonnegWeightMatrix)
    (hpos : HasPosTotalDegree W) :
    sInf ((fun x : V → ℝ ↦ (digraphVol W Finset.univ * ‖x‖ - edgeSumAbs W x) /
          weightedMedianDev W x) '' {x | IsNonconstantVec x}) =
      sInf ((fun x : V → ℝ ↦ edgeDiffAbs W x / weightedMedianDev W x) ''
        {x | IsNonconstantVec x}) ∧
      sInf ((fun x : V → ℝ ↦ edgeDiffAbs W x / weightedMedianDev W x) ''
          {x | IsNonconstantVec x}) =
        sInf ((fun S ↦ outCut W S / min (∑ v ∈ S, W.outWeight v) (∑ v ∈ Sᶜ, W.outWeight v)) ''
          properBipartitions V) :=
  ⟨(sInf_undirectedDsiRatio_eq_of_isSymm hSymm hW hpos).trans
      (sInf_undirectedDiffRatio_eq_of_isSymm hSymm hW hpos).symm,
    (sInf_undirectedDiffRatio_eq_of_isSymm hSymm hW hpos).trans
      (sInf_undirectedConductance_eq_two_mul_minDirConductance_of_isSymm hSymm).symm⟩

end Undirected

/-- Active `Fin 3` witness on `undirectedCycle3`: symmetric loopless nonnegative weight matrix with
`HasPosTotalDegree` whose undirected continuous ratios both attain `1`. -/
theorem undirectedCycle3_hasPosTotalDegree_and_sInf_eq_one :
    HasPosTotalDegree undirectedCycle3 ∧
      sInf ((fun x : Fin 3 → ℝ ↦
          (digraphVol undirectedCycle3 Finset.univ * ‖x‖ - edgeSumAbs undirectedCycle3 x) /
            weightedMedianDev undirectedCycle3 x) '' {x | IsNonconstantVec x}) = 1 ∧
      sInf ((fun x : Fin 3 → ℝ ↦
          edgeDiffAbs undirectedCycle3 x / weightedMedianDev undirectedCycle3 x) ''
        {x | IsNonconstantVec x}) = 1 := by
  have hd : ∀ v : Fin 3, totalDegree undirectedCycle3 v = 4 := fun v ↦ by
    rw [totalDegree_apply, outWeight_def, inWeight_def, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases v <;> norm_num [undirectedCycle3_apply]
  have hpos : HasPosTotalDegree undirectedCycle3 := fun v ↦ by rw [hd v]; norm_num
  have hsing : ∀ v : Fin 3, dirConductance undirectedCycle3 {v} = 1 / 2 := fun v ↦ by
    have hcut : minDirCut undirectedCycle3 {v} = 2 := by
      rw [minDirCut_def, ← outCut_eq_inCut_of_isWeightBalanced
        undirectedCycle3_properties.2.2.1 {v}, min_self, outCut_def, Finset.sum_singleton,
        Finset.sum_congr rfl fun j hj ↦ ?_, Finset.sum_const, nsmul_one, Finset.card_compl,
        Fintype.card_fin, Finset.card_singleton]
      · norm_num
      · have hvj : v ≠ j := fun h ↦ (Finset.mem_compl.mp hj) (Finset.mem_singleton.mpr h.symm)
        simp [undirectedCycle3_apply, hvj]
    have hv2 : digraphVol undirectedCycle3 ({v} : Finset (Fin 3))ᶜ = 8 := by
      rw [digraphVol_def, Finset.sum_congr rfl fun u _ ↦ hd u, Finset.sum_const, nsmul_eq_mul,
        Finset.card_compl, Fintype.card_fin, Finset.card_singleton]; norm_num
    rw [dirConductance_def, hcut, digraphVol_singleton, hd v, hv2]; norm_num
  have hdir : minDirConductance undirectedCycle3 = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · have h0 : ({0} : Finset (Fin 3)) ∈ properBipartitions (Fin 3) :=
        mem_properBipartitions_iff.mpr ⟨Finset.singleton_nonempty 0, by decide⟩
      exact (minDirConductance_le undirectedCycle3 h0).trans_eq (hsing 0)
    · rw [minDirConductance_def]
      refine le_csInf (properBipartitions_nonempty.image _) ?_
      rintro _ ⟨S, hS, rfl⟩
      obtain ⟨hSne, hSnu⟩ := mem_properBipartitions_iff.mp hS
      have hc_le : S.card ≤ 3 := (Finset.card_le_univ S).trans_eq (by decide)
      have hc_ne : S.card ≠ 3 := fun h3 ↦ hSnu (Finset.eq_univ_of_card S (h3.trans (by decide)))
      have hc_pos : 0 < S.card := hSne.card_pos
      rcases (by omega : S.card = 1 ∨ S.card = 2) with hc1 | hc2
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1; rw [hsing v]
      · have hcc1 : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hc2]
        obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcc1
        rw [← dirConductance_compl undirectedCycle3 S, hv, hsing v]
  have h1 := sInf_undirectedDsiRatio_eq_of_isSymm
    undirectedCycle3_properties.2.1 undirectedCycle3_properties.1 hpos
  have h2 := sInf_undirectedDiffRatio_eq_of_isSymm
    undirectedCycle3_properties.2.1 undirectedCycle3_properties.1 hpos
  rw [hdir] at h1 h2; exact ⟨hpos, by linarith, by linarith⟩

end SingleDirectedAndUndirected

end Papers.arxiv_2506_23131

end
