module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sutanoya Chakraborty and Arijit Ghosh,
   "No Infinite (p,q)-Theorem for Piercing Compact Convex Sets in R^3 with Lines",
   arXiv:2509.06731 (v2), https://arxiv.org/abs/2509.06731v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06731.Defs

import Papers.arxiv_2509_06731.IntervalFamily
import Papers.arxiv_2509_06731.Paraboloid
import Papers.arxiv_2509_06731.RationalClusters

/-!
# Impossibility of Finite $(p, q)$-Theorems for Piercing Compact Convex Sets with Lines

This module proves unconditionally under standard Lean axioms that there is no general finite
$(p, q)$-theorem for piercing compact convex sets in $\mathbb{R}^3$ (and more generally in
$\mathbb{R}^d$ for $d \ge 3$) with lines, formalizing the background theorem of Alon, Kalai,
Matoušek, and Meshulam (2002) stated in Section 1 of Sutanoya Chakraborty and Arijit Ghosh,
*No Infinite $(p, q)$-Theorem for Piercing Compact Convex Sets in $\mathbb{R}^3$ with Lines*
(`arXiv:2509.06731v2`).

Specifically, for arbitrary natural numbers $n, m, t \in \mathbb{N}$ (with no positivity or
ordering restrictions), there exists a finite family $\mathcal{F}$ of nonempty compact convex sets
in $\mathbb{R}^3$ of cardinality strictly greater than $n$ such that every $t$ sets in
$\mathcal{F}$ are pierced by a common line, yet every line transversal of $\mathcal{F}$ has
cardinality at least $m$.

For $m \ge 1$ and $t \ge 1$, the proof instantiates the compact interval family
`Papers.arxiv_2509_06731.stepOneFamily` at threshold $\delta = 1 - 1 / (t + 1) \in (0, 1)$ and
maps it onto tilted parabolic slices `Papers.arxiv_2509_06731.paraboloidSlice` inside
$[0, 2]^3$. Subadditivity of Lebesgue measure on $[0, 1]$ shows that any $t$ members of
`Papers.arxiv_2509_06731.stepOneFamily` share a common point $r \in [0, 1]$, so the ruling line
`Papers.arxiv_2509_06731.rulingLine1` at $r$ pierces the corresponding $t$ slices; meanwhile the
infinite family admits no finite line transversal, and topological compactness of the space of
$(m - 1)$-tuples of lines meeting $[0, 2]^3$ extracts a finite subfamily of size $> n$ admitting no
line transversal of cardinality $\le m - 1$. Degenerate parameter regimes ($m = 0$ and $t = 0$) are
handled directly via collinear singletons on `Papers.arxiv_2509_06731.rulingLine1` and
general-position singletons along `Papers.arxiv_2509_06731.parabolaPoint`, and isometric
coordinate embedding extends both formulations to $\mathbb{R}^d$ for every $d \ge 3$.

## Main declarations

* `Papers.arxiv_2509_06731.exists_finset_compact_convex_lines_dim_three`: `Finset` formulation of
  the finite $(t, t)$ line-transversal impossibility theorem in $\mathbb{R}^3$ for all
  $n, m, t \in \mathbb{N}$, bounding extended cardinality `(m : ENat) ≤ 𝒦.encard` for every line
  transversal `𝒦`.
* `Papers.arxiv_2509_06731.exists_finite_compact_convex_lines_dim_three`: `Set` and `Set.ncard`
  formulation in $\mathbb{R}^3$ for all $n, m, t \in \mathbb{N}$.
* `Papers.arxiv_2509_06731.exists_finset_compact_convex_lines_of_three_le`: extension of the
  `Finset` impossibility theorem to lines in $\mathbb{R}^d$ for every $d \ge 3$.
* `Papers.arxiv_2509_06731.exists_finite_compact_convex_lines_of_three_le`: extension of the
  `Set` and `Set.ncard` impossibility theorem to lines in $\mathbb{R}^d$ for every $d \ge 3$.

## Source correspondence

* `intro.tex` (lines 17–24): Alon–Kalai–Matoušek–Meshulam
  impossibility of a finite $(p, q)$-theorem for piercing compact convex sets in $\mathbb{R}^3$
  with lines (`Papers.arxiv_2509_06731.exists_finset_compact_convex_lines_dim_three`,
  `Papers.arxiv_2509_06731.exists_finite_compact_convex_lines_dim_three`).
* `intro.tex` (line 34): extension of the three-dimensional line
  impossibility results to $\mathbb{R}^d$ for $d \ge 3$
  (`Papers.arxiv_2509_06731.exists_finset_compact_convex_lines_of_three_le`,
  `Papers.arxiv_2509_06731.exists_finite_compact_convex_lines_of_three_le`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_06731

open scoped ENNReal Topology

/-! ### Compactness Reduction for Bounded Line Transversals on $[0, 2]^3$ -/

private lemma norm_le_six_of_mem_boxZeroTwo {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ boxZeroTwo) :
    ‖y‖ ≤ 6 := by
  have hy_eq : y = ∑ i : Fin 3, y i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three]
  rw [hy_eq]
  calc
    ‖∑ i : Fin 3, y i • EuclideanSpace.single i (1 : ℝ)‖
      ≤ ∑ i : Fin 3, ‖y i • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin 3, (2 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨hi0, hi2⟩ := mem_boxZeroTwo_iff.mp hy i
        have hsingle : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
          simp
        rw [norm_smul, Real.norm_of_nonneg hi0, hsingle, mul_one]
        exact hi2
    _ = 6 := by norm_num

private noncomputable def tupleParamSet (c : ℕ) :
    Set (Fin c → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  Set.univ.pi fun _ ↦ boxZeroTwo ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private lemma isCompact_tupleParamSet (c : ℕ) : IsCompact (tupleParamSet c) :=
  isCompact_univ_pi fun _ ↦
    isCompact_boxZeroTwo.prod (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

private def tupleHitSet (c : ℕ) (C : Set (EuclideanSpace ℝ (Fin 3))) :
    Set (Fin c → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i : Fin c, {tup | ∃ s ∈ Set.Icc (-12 : ℝ) 12, (tup i).1 + s • (tup i).2 ∈ C}

private lemma isClosed_tupleHitSet (c : ℕ) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : IsCompact C) : IsClosed (tupleHitSet c C) := by
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  let φ : (Fin c → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) × Set.Icc (-12 : ℝ) 12 →
      EuclideanSpace ℝ (Fin 3) :=
    fun p ↦ (p.1 i).1 + p.2.1 • (p.1 i).2
  have hφ_cont : Continuous φ := by fun_prop
  have heq :
      {tup : Fin c → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) |
        ∃ s ∈ Set.Icc (-12 : ℝ) 12, (tup i).1 + s • (tup i).2 ∈ C} =
      Prod.fst '' (φ ⁻¹' C) := by
    ext tup
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Prod.exists, Subtype.exists, φ]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, hs, hmem⟩
      exact ⟨tup, s, hs, hmem, rfl⟩
    · rintro ⟨_, s, hs, hmem, rfl⟩
      exact ⟨s, hs, hmem⟩
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ (hC.isClosed.preimage hφ_cont)

private lemma hasKTransversalOfCardLE_of_mem_tupleParamSet_inter {c : ℕ}
    {ℱ' : Set (Set (EuclideanSpace ℝ (Fin 3)))}
    {tup : Fin c → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)}
    (htup : tup ∈ tupleParamSet c) (hhit : ∀ C ∈ ℱ', tup ∈ tupleHitSet c C) :
    HasKTransversalOfCardLE 3 1 c ℱ' := by
  classical
  let lineAt : Fin c → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    fun i ↦ AffineSubspace.mk' (tup i).1 (ℝ ∙ (tup i).2)
  let 𝒦 : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := Finset.univ.image lineAt
  refine hasKTransversalOfCardLE_iff.mpr ⟨𝒦, ?_, isKTransversal_iff.mpr ⟨?_, ?_⟩⟩
  · exact Finset.card_image_le.trans (by simp)
  · intro L hL
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hL
    have hsphere : (tup i).2 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      (htup i (Set.mem_univ i)).2
    have hnorm : ‖(tup i).2‖ = 1 := mem_sphere_zero_iff_norm.mp hsphere
    have hne : (tup i).2 ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    exact isKFlat_one_mk'_span_singleton (tup i).1 hne
  · intro C hC
    obtain ⟨i, s, -, hxC⟩ := Set.mem_iUnion.mp (hhit C hC)
    refine ⟨lineAt i, Finset.mem_image_of_mem lineAt (Finset.mem_univ i),
      pierces_iff_exists.mpr ⟨(tup i).1 + s • (tup i).2, ?_, hxC⟩⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
    exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)

private lemma exists_unit_param_of_pierces_boxZeroTwo
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hL : IsKFlat 3 1 L)
    (hne : ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ boxZeroTwo).Nonempty) :
    ∃ pu : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      pu ∈ boxZeroTwo ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ∧
      ∀ x ∈ (L : Set (EuclideanSpace ℝ (Fin 3))) ∩ boxZeroTwo,
        ∃ s ∈ Set.Icc (-12 : ℝ) 12, pu.1 + s • pu.2 = x := by
  obtain ⟨p, hpL, hpBox⟩ := hne
  obtain ⟨w, hw0, hwspan⟩ := finrank_eq_one_iff'.mp hL.finrank_direction
  have hv0 : (w : EuclideanSpace ℝ (Fin 3)) ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  let u : EuclideanSpace ℝ (Fin 3) :=
    ‖(w : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (w : EuclideanSpace ℝ (Fin 3))
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv0)]
  refine ⟨(p, u), ⟨hpBox, mem_sphere_zero_iff_norm.mpr hu_norm⟩, fun x ⟨hxL, hxBox⟩ ↦ ?_⟩
  have hxp_dir : x - p ∈ L.direction := by
    simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hxL hpL
  obtain ⟨r, hr⟩ := hwspan ⟨x - p, hxp_dir⟩
  have hr_val : r • (w : EuclideanSpace ℝ (Fin 3)) = x - p := congrArg Subtype.val hr
  let s : ℝ := r * ‖(w : EuclideanSpace ℝ (Fin 3))‖
  have hs_eq : s • u = x - p := by
    dsimp only [s, u]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv0), mul_one, hr_val]
  have hs_abs : |s| ≤ 12 := by
    have hnorm_su : ‖s • u‖ = |s| := by
      rw [norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    rw [← hnorm_su, hs_eq]
    calc
      ‖x - p‖ ≤ ‖x‖ + ‖p‖ := norm_sub_le x p
      _ ≤ 6 + 6 := add_le_add (norm_le_six_of_mem_boxZeroTwo hxBox)
          (norm_le_six_of_mem_boxZeroTwo hpBox)
      _ = 12 := by norm_num
  refine ⟨s, abs_le.mp hs_abs, ?_⟩
  rw [hs_eq, add_sub_cancel]

private lemma exists_mem_tupleParamSet_inter_of_hasKTransversalOfCardLE {c : ℕ}
    {ℱ' : Set (Set (EuclideanSpace ℝ (Fin 3)))} (hsub : ∀ C ∈ ℱ', C ⊆ boxZeroTwo)
    (htr : HasKTransversalOfCardLE 3 1 c ℱ') :
    ∃ tup ∈ tupleParamSet c, ∀ C ∈ ℱ', tup ∈ tupleHitSet c C := by
  classical
  obtain ⟨𝒦, hcard, h𝒦⟩ := hasKTransversalOfCardLE_iff.mp htr
  obtain ⟨hflats, hpierce⟩ := isKTransversal_iff.mp h𝒦
  let defaultPU : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    (0, EuclideanSpace.single 0 (1 : ℝ))
  have hdefault : defaultPU ∈ boxZeroTwo ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    refine ⟨?_, ?_⟩
    · rw [mem_boxZeroTwo_iff]
      intro i
      change (0 : ℝ) ≤ 0 ∧ (0 : ℝ) ≤ 2
      norm_num
    · rw [mem_sphere_zero_iff_norm]
      simp [defaultPU]
  let e : Fin 𝒦.card ≃ 𝒦 := 𝒦.equivFin.symm
  let paramFor (j : Fin 𝒦.card) : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    if hne : (((e j).1 : Set (EuclideanSpace ℝ (Fin 3))) ∩ boxZeroTwo).Nonempty then
      (exists_unit_param_of_pierces_boxZeroTwo (hflats (e j).1 (e j).2) hne).choose
    else
      defaultPU
  have hparamFor_mem : ∀ j : Fin 𝒦.card,
      paramFor j ∈ boxZeroTwo ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    intro j
    dsimp only [paramFor]
    split_ifs with hne
    · exact (exists_unit_param_of_pierces_boxZeroTwo (hflats (e j).1 (e j).2) hne).choose_spec.1
    · exact hdefault
  let tup : Fin c → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ if hi : i.1 < 𝒦.card then paramFor ⟨i.1, hi⟩ else defaultPU
  refine ⟨tup, ?_, ?_⟩
  · intro i _
    dsimp only [tup]
    split_ifs with hi
    · exact hparamFor_mem ⟨i.1, hi⟩
    · exact hdefault
  · intro C hC
    obtain ⟨L, hL𝒦, hLC⟩ := hpierce C hC
    obtain ⟨x, hxL, hxC⟩ := pierces_iff_exists.mp hLC
    have hxBox : x ∈ boxZeroTwo := hsub C hC hxC
    let j : Fin 𝒦.card := e.symm ⟨L, hL𝒦⟩
    have hej : (e j).1 = L := congrArg Subtype.val (e.apply_symm_apply ⟨L, hL𝒦⟩)
    have hne : (((e j).1 : Set (EuclideanSpace ℝ (Fin 3))) ∩ boxZeroTwo).Nonempty := by
      rw [hej]
      exact ⟨x, hxL, hxBox⟩
    let i : Fin c := ⟨j.1, lt_of_lt_of_le j.2 hcard⟩
    have htup_i : tup i = paramFor j := by
      dsimp only [tup, i]
      simp only [j.2, ↓reduceDIte]
    have hspec :=
      (exists_unit_param_of_pierces_boxZeroTwo (hflats (e j).1 (e j).2) hne).choose_spec.2
    have hx_ej : x ∈ ((e j).1 : Set (EuclideanSpace ℝ (Fin 3))) ∩ boxZeroTwo := by
      rw [hej]
      exact ⟨hxL, hxBox⟩
    obtain ⟨s, hs, hsx⟩ := hspec x hx_ej
    refine Set.mem_iUnion.mpr ⟨i, s, hs, ?_⟩
    rw [htup_i]
    dsimp only [paramFor]
    simp only [hne, ↓reduceDIte]
    rw [hsx]
    exact hxC

private lemma exists_finset_subset_not_hasKTransversalOfCardLE {c : ℕ}
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin 3)))}
    (hcomp : ∀ C ∈ ℱ, IsCompact C) (hsub : ∀ C ∈ ℱ, C ⊆ boxZeroTwo)
    (hnot : ¬ HasKTransversalOfCardLE 3 1 c ℱ) :
    ∃ ℱ₁ : Finset (Set (EuclideanSpace ℝ (Fin 3))),
      (ℱ₁ : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆ ℱ ∧
      ¬ HasKTransversalOfCardLE 3 1 c (ℱ₁ : Set (Set (EuclideanSpace ℝ (Fin 3)))) := by
  classical
  have hdisj : Disjoint (tupleParamSet c) (⋂ C : ℱ, tupleHitSet c C.1) := by
    rw [Set.disjoint_left]
    intro tup htup hmem
    refine hnot (hasKTransversalOfCardLE_of_mem_tupleParamSet_inter htup fun C hC ↦ ?_)
    exact Set.mem_iInter.mp hmem ⟨C, hC⟩
  obtain ⟨u, hu_disj⟩ :=
    (isCompact_tupleParamSet c).elim_finite_subfamily_closed
      (fun C : ℱ ↦ tupleHitSet c C.1)
      (fun C ↦ isClosed_tupleHitSet c (hcomp C.1 C.2))
      hdisj
  let ℱ₁ : Finset (Set (EuclideanSpace ℝ (Fin 3))) := u.image Subtype.val
  refine ⟨ℱ₁, ?_, ?_⟩
  · intro C hC
    obtain ⟨C', -, rfl⟩ := Finset.mem_image.mp hC
    exact C'.2
  · intro htr
    have hsub₁ : ∀ C ∈ (ℱ₁ : Set (Set (EuclideanSpace ℝ (Fin 3)))), C ⊆ boxZeroTwo := by
      intro C hC
      obtain ⟨C', -, rfl⟩ := Finset.mem_image.mp hC
      exact hsub C'.1 C'.2
    obtain ⟨tup, htup, hhit⟩ :=
      exists_mem_tupleParamSet_inter_of_hasKTransversalOfCardLE hsub₁ htr
    refine Set.disjoint_left.mp hu_disj htup (Set.mem_iInter₂.mpr fun C' hC' ↦ ?_)
    exact hhit C'.1 (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hC'))

/-! ### Infinite Paraboloid-Slice Family for $(t, t)$ Line Piercing -/

private noncomputable def sliceOfParam {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) (q : paramSet) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  paraboloidSlice q.1 ((1 / 4 : ℝ) ^ (paramSetToNatEquiv q + 1)) (paramSetToFamilyEquiv hδ0 hδ1 q).1

private lemma sliceOfParam_injective {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Function.Injective (sliceOfParam hδ0 hδ1) := by
  intro q₁ q₂ heq
  have hK_eq : (paramSetToFamilyEquiv hδ0 hδ1 q₁).1 = (paramSetToFamilyEquiv hδ0 hδ1 q₂).1 := by
    ext r
    have hε₁ : 0 < (1 / 4 : ℝ) ^ (paramSetToNatEquiv q₁ + 1) := by positivity
    have hε₂ : 0 < (1 / 4 : ℝ) ^ (paramSetToNatEquiv q₂ + 1) := by positivity
    have hiff :
        ((rulingLine1 r : Set _) ∩ sliceOfParam hδ0 hδ1 q₁).Nonempty ↔
          ((rulingLine1 r : Set _) ∩ sliceOfParam hδ0 hδ1 q₂).Nonempty := by
      rw [heq]
    dsimp only [sliceOfParam] at hiff
    rwa [rulingLine1_inter_paraboloidSlice_nonempty_iff hε₁,
      rulingLine1_inter_paraboloidSlice_nonempty_iff hε₂] at hiff
  exact (paramSetToFamilyEquiv hδ0 hδ1).injective (Subtype.ext hK_eq)

private lemma infinite_range_sliceOfParam {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (Set.range (sliceOfParam hδ0 hδ1)).Infinite := by
  have hinj : Function.Injective (fun k : ℕ ↦ sliceOfParam hδ0 hδ1 (paramSetToNatEquiv.symm k)) :=
    (sliceOfParam_injective hδ0 hδ1).comp paramSetToNatEquiv.symm.injective
  exact (Set.infinite_range_of_injective hinj).mono (Set.range_comp_subset_range _ _)

private lemma properties_of_mem_range_sliceOfParam {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : C ∈ Set.range (sliceOfParam hδ0 hδ1)) :
    IsCompact C ∧ Convex ℝ C ∧ C.Nonempty ∧ C ⊆ boxZeroTwo := by
  obtain ⟨q, rfl⟩ := hC
  have hK_mem : (paramSetToFamilyEquiv hδ0 hδ1 q).1 ∈ stepOneFamily δ :=
    (paramSetToFamilyEquiv hδ0 hδ1 q).2
  have hε_Icc : (1 / 4 : ℝ) ^ (paramSetToNatEquiv q + 1) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  exact ⟨isCompact_paraboloidSlice _ _ (isCompact_of_mem_stepOneFamily hK_mem),
    convex_paraboloidSlice _ _ _,
    nonempty_paraboloidSlice _ _ (nonempty_of_mem_stepOneFamily hδ0 hδ1 hK_mem),
    paraboloidSlice_subset_boxZeroTwo (subset_Icc_paramSet q.2) hε_Icc
      (subset_Icc_of_mem_stepOneFamily hK_mem)⟩

private lemma volume_Icc_diff_le_of_mem_stepOneFamily {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {K : Set ℝ} (hK : K ∈ stepOneFamily δ) :
    MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K) ≤ ENNReal.ofReal (1 - δ) := by
  have hK_sub : K ⊆ Set.Icc (0 : ℝ) 1 := subset_Icc_of_mem_stepOneFamily hK
  have hK_meas : MeasurableSet K := measurableSet_of_mem_stepOneFamily hK
  have hdiff_meas : MeasurableSet (Set.Icc (0 : ℝ) 1 \ K) := measurableSet_Icc.diff hK_meas
  have hunion : K ∪ (Set.Icc (0 : ℝ) 1 \ K) = Set.Icc (0 : ℝ) 1 := Set.union_sdiff_cancel hK_sub
  have hvol_Icc : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Icc]
    simp
  have hsum_vol :
      MeasureTheory.volume K + MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K) = 1 := by
    rw [← MeasureTheory.measure_union disjoint_sdiff_self_right hdiff_meas, hunion, hvol_Icc]
  have hsum_δ : ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) = 1 := by
    rw [← ENNReal.ofReal_add hδ0.le (sub_nonneg.mpr hδ1.le)]
    ring_nf
    exact ENNReal.ofReal_one
  have hineq :
      ENNReal.ofReal δ + MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K) ≤
        ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) := by
    calc
      ENNReal.ofReal δ + MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K)
        ≤ MeasureTheory.volume K + MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ K) := by
            gcongr
            exact ofReal_le_volume_of_mem_stepOneFamily hδ0 hδ1 hK
      _ = 1 := hsum_vol
      _ = ENNReal.ofReal δ + ENNReal.ofReal (1 - δ) := hsum_δ.symm
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hineq

private lemma hasFlatPQProperty_range_sliceOfParam {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {t : ℕ}
    (hδ : δ = 1 - 1 / ((t : ℝ) + 1)) :
    HasFlatPQProperty 3 1 t t (Set.range (sliceOfParam hδ0 hδ1)) := by
  classical
  refine hasFlatPQProperty_iff_finset.mpr fun 𝒮 h𝒮_sub h𝒮_card ↦ ?_
  let qOf : 𝒮 → paramSet := fun C ↦ (h𝒮_sub C.2).choose
  have hqOf : ∀ C : 𝒮, sliceOfParam hδ0 hδ1 (qOf C) = C.1 := fun C ↦ (h𝒮_sub C.2).choose_spec
  let KOf : 𝒮 → Set ℝ := fun C ↦ (paramSetToFamilyEquiv hδ0 hδ1 (qOf C)).1
  have hKOf_mem : ∀ C : 𝒮, KOf C ∈ stepOneFamily δ :=
    fun C ↦ (paramSetToFamilyEquiv hδ0 hδ1 (qOf C)).2
  let U : Set ℝ := ⋃ C : 𝒮, (Set.Icc (0 : ℝ) 1 \ KOf C)
  have hvol_U : MeasureTheory.volume U < MeasureTheory.volume (Set.Icc (0 : ℝ) 1) := by
    have hvol_Icc : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = ENNReal.ofReal 1 := by
      rw [Real.volume_Icc, sub_zero]
    have hcard_coe : Fintype.card 𝒮 = t := by
      rw [Fintype.card_coe, h𝒮_card]
    have hprod_lt : (t : ℝ) * (1 - δ) < 1 := by
      have h1δ : 1 - δ = 1 / ((t : ℝ) + 1) := by
        rw [hδ]
        ring
      rw [h1δ, mul_one_div]
      exact (div_lt_one (by positivity)).mpr (by linarith)
    calc
      MeasureTheory.volume U
        ≤ ∑ C : 𝒮, MeasureTheory.volume (Set.Icc (0 : ℝ) 1 \ KOf C) :=
            MeasureTheory.measure_iUnion_fintype_le MeasureTheory.volume _
      _ ≤ ∑ _C : 𝒮, ENNReal.ofReal (1 - δ) :=
            Finset.sum_le_sum fun C _ ↦ volume_Icc_diff_le_of_mem_stepOneFamily hδ0 hδ1 (hKOf_mem C)
      _ = (Fintype.card 𝒮 : ℝ≥0∞) * ENNReal.ofReal (1 - δ) := by simp
      _ = ENNReal.ofReal (t : ℝ) * ENNReal.ofReal (1 - δ) := by
            rw [hcard_coe, ENNReal.ofReal_natCast]
      _ = ENNReal.ofReal ((t : ℝ) * (1 - δ)) := by
            rw [← ENNReal.ofReal_mul (Nat.cast_nonneg t)]
      _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hprod_lt
      _ = MeasureTheory.volume (Set.Icc (0 : ℝ) 1) := hvol_Icc.symm
  have hnot_sub : ¬ Set.Icc (0 : ℝ) 1 ⊆ U := fun hsub ↦
    (not_le_of_gt hvol_U) (MeasureTheory.measure_mono hsub)
  obtain ⟨r, hrIcc, hrNotU⟩ := Set.not_subset.mp hnot_sub
  refine ⟨𝒮, Finset.Subset.rfl, h𝒮_card, rulingLine1 r, isKFlat_iff.mpr (finDim_rulingLine1 r),
    fun C hC ↦ ?_⟩
  have hrK : r ∈ KOf ⟨C, hC⟩ := by
    by_contra hrNotK
    exact hrNotU (Set.mem_iUnion.mpr ⟨⟨C, hC⟩, hrIcc, hrNotK⟩)
  have hε_pos : 0 < (1 / 4 : ℝ) ^ (paramSetToNatEquiv (qOf ⟨C, hC⟩) + 1) := by positivity
  have hne : ((rulingLine1 r : Set _) ∩ sliceOfParam hδ0 hδ1 (qOf ⟨C, hC⟩)).Nonempty :=
    (rulingLine1_inter_paraboloidSlice_nonempty_iff (q := (qOf ⟨C, hC⟩).1) hε_pos
      (KOf ⟨C, hC⟩)).mpr hrK
  rw [hqOf ⟨C, hC⟩] at hne
  exact pierces_iff.mpr hne

private lemma exists_unitRatSeq_ge_mem_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (n₀ : ℕ) : ∃ n ≥ n₀, unitRatSeq n ∈ Set.Ioo a b := by
  classical
  let B : Finset ℝ := (Finset.range n₀).image unitRatSeq
  let V : Set ℝ := Set.Ioo a b \ (B : Set ℝ)
  have hV_open : IsOpen V := isOpen_Ioo.sdiff B.finite_toSet.isClosed
  have hB_zero : MeasureTheory.volume (B : Set ℝ) = 0 :=
    B.finite_toSet.measure_zero MeasureTheory.volume
  have hIoo_sub : Set.Ioo a b ⊆ V ∪ (B : Set ℝ) := fun x hx ↦ by
    by_cases hxB : x ∈ (B : Set ℝ)
    · exact Or.inr hxB
    · exact Or.inl ⟨hx, hxB⟩
  have hV_pos : 0 < MeasureTheory.volume V := by
    calc
      0 < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      _ = MeasureTheory.volume (Set.Ioo a b) := Real.volume_Ioo.symm
      _ ≤ MeasureTheory.volume (V ∪ (B : Set ℝ)) := MeasureTheory.measure_mono hIoo_sub
      _ ≤ MeasureTheory.volume V + MeasureTheory.volume (B : Set ℝ) :=
            MeasureTheory.measure_union_le _ _
      _ = MeasureTheory.volume V := by rw [hB_zero, add_zero]
  obtain ⟨x, hxV⟩ := MeasureTheory.nonempty_of_measure_ne_zero hV_pos.ne'
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hV_open x hxV
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x - η < x + η by linarith)
  have hqV : (q : ℝ) ∈ V := by
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨hq1, hq2⟩
  have hq_rat : (q : ℝ) ∈ unitRatSet :=
    mem_unitRatSet_iff.mpr ⟨⟨ha.trans hqV.1.1.le, hqV.1.2.le.trans hb⟩, q, rfl⟩
  obtain ⟨n, hn_eq⟩ := mem_range_unitRatSeq_iff.mpr hq_rat
  refine ⟨n, ?_, ?_⟩
  · by_contra hlt
    have hnB : unitRatSeq n ∈ (B : Set ℝ) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem unitRatSeq (Finset.mem_range.mpr (not_le.mp hlt)))
    rw [hn_eq] at hnB
    exact hqV.2 hnB
  · rw [hn_eq]
    exact hqV.1

private lemma not_hasFiniteLineTransversal_range_sliceOfParam {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) : ¬ HasFiniteLineTransversal 3 (Set.range (sliceOfParam hδ0 hδ1)) := by
  classical
  intro hfin
  obtain ⟨𝒦, htr⟩ :=
    hasFiniteKTransversal_iff_exists_finset.mp (hasFiniteLineTransversal_iff.mp hfin)
  obtain ⟨hflats, hpierce⟩ := isKTransversal_iff.mp htr
  let ℒ₁ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :=
    𝒦.filter fun L ↦ ∃ c : ℝ, L = rulingLine1 c
  let ℒ₂ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :=
    𝒦.filter fun L ↦ ∃ b : ℝ, L = rulingLine2 b
  let ℒ₃ : Finset (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) :=
    𝒦.filter fun L ↦ ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).Finite
  let R₁ : Finset ℝ := Finset.univ.image fun L : ℒ₁ ↦ (Finset.mem_filter.mp L.2).2.choose
  let R₂ : Finset ℝ := Finset.univ.image fun L : ℒ₂ ↦ (Finset.mem_filter.mp L.2).2.choose
  have hℒ₃_prop : ∀ L ∈ ℒ₃, L.finDim = (1 : WithBot ℕ) ∧
      ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).Finite := by
    intro L hL
    obtain ⟨hL𝒦, hLfin⟩ := Finset.mem_filter.mp hL
    exact ⟨isKFlat_iff.mp (hflats L hL𝒦), hLfin⟩
  obtain ⟨a, b, ε₀, ha, hab, hb, hε₀, hdisj₃⟩ := exists_open_interval_disjoint_lines ℒ₃ hℒ₃_prop
  let εSeq : ℕ → ℝ := fun k ↦ (1 / 4 : ℝ) ^ (k + 1)
  have hε_tendsto : Filter.Tendsto εSeq Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨n'', hn''⟩ :=
    exists_nat_forall_ge_infinite_cluster_avoiding_and_close hδ0 hδ1 R₁ R₂ hε_tendsto
  obtain ⟨n, hn_ge, hqn_Ioo⟩ := exists_unitRatSeq_ge_mem_Ioo ha hab hb n''
  have hGn_inf := hn'' n hn_ge
  let B₁ : Set paramSet := {q : paramSet | q.1 ∈ unitRatClusterSet n ∧ q.1 ∉ Set.Ioo a b}
  have hB₁_fin : B₁.Finite := by
    have hev := (tendsto_unitRatClusterSeq n).eventually (isOpen_Ioo.mem_nhds hqn_Ioo)
    obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp hev
    have himg_sub : Subtype.val '' B₁ ⊆ ↑((Finset.range K₀).image (unitRatClusterSeq n)) := by
      rintro _ ⟨q, ⟨hq_cl, hnot_Ioo⟩, rfl⟩
      obtain ⟨k, hk⟩ := mem_unitRatClusterSet_iff.mp hq_cl
      have hk_lt : k < K₀ := by
        by_contra hk_ge
        exact hnot_Ioo (hk ▸ hK₀ k (not_lt.mp hk_ge))
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, hk⟩)
    exact Set.Finite.of_finite_image
      (((Finset.range K₀).image (unitRatClusterSeq n)).finite_toSet.subset himg_sub)
      Subtype.val_injective.injOn
  let B₂ : Set paramSet := {q : paramSet | ¬ εSeq (paramSetToNatEquiv q) < ε₀}
  have hB₂_fin : B₂.Finite := by
    have hev := (tendsto_order.mp hε_tendsto).2 ε₀ hε₀
    obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp hev
    have himg_sub : paramSetToNatEquiv '' B₂ ⊆ ↑(Finset.range M₀) := by
      rintro _ ⟨q, hnot_lt, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_range.mpr ?_)
      by_contra hge
      exact hnot_lt (hM₀ _ (not_lt.mp hge))
    exact Set.Finite.of_finite_image
      ((Finset.range M₀).finite_toSet.subset himg_sub)
      paramSetToNatEquiv.injective.injOn
  obtain ⟨q, ⟨⟨hq_R₁, hq_R₂⟩, hq_cl⟩, hq_notB⟩ := (hGn_inf.sdiff (hB₁_fin.union hB₂_fin)).nonempty
  have hq_Ioo : q.1 ∈ Set.Ioo a b := by
    by_contra hnot
    exact hq_notB (Or.inl ⟨hq_cl, hnot⟩)
  have hq_ε₀ : εSeq (paramSetToNatEquiv q) < ε₀ := by
    by_contra hnot
    exact hq_notB (Or.inr hnot)
  obtain ⟨L, hL𝒦, hLC⟩ := hpierce (sliceOfParam hδ0 hδ1 q) ⟨q, rfl⟩
  have hLC_ne := pierces_iff.mp hLC
  have hL_dim : L.finDim = (1 : WithBot ℕ) := isKFlat_iff.mp (hflats L hL𝒦)
  have hKq_sub : (paramSetToFamilyEquiv hδ0 hδ1 q).1 ⊆ Set.Icc (0 : ℝ) 1 :=
    subset_Icc_of_mem_stepOneFamily (paramSetToFamilyEquiv hδ0 hδ1 q).2
  have hεq_pos : 0 < εSeq (paramSetToNatEquiv q) := by positivity
  have hεq_le : εSeq (paramSetToNatEquiv q) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rcases line_hyperbolicParaboloid_trichotomy L hL_dim with ⟨c, rfl⟩ | ⟨b', rfl⟩ | ⟨hL_fin, -⟩
  · have hL₁ : rulingLine1 c ∈ ℒ₁ := Finset.mem_filter.mpr ⟨hL𝒦, c, rfl⟩
    let idx : ℒ₁ := ⟨rulingLine1 c, hL₁⟩
    have hc_eq : (Finset.mem_filter.mp idx.2).2.choose = c :=
      rulingLine1_injective (Finset.mem_filter.mp idx.2).2.choose_spec.symm
    have hc_R₁ : c ∈ R₁ := Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hc_eq⟩
    have hc_in_K : c ∈ (paramSetToFamilyEquiv hδ0 hδ1 q).1 :=
      (rulingLine1_inter_paraboloidSlice_nonempty_iff hεq_pos _).mp hLC_ne
    exact hq_R₁ c hc_R₁ hc_in_K
  · have hL₂ : rulingLine2 b' ∈ ℒ₂ := Finset.mem_filter.mpr ⟨hL𝒦, b', rfl⟩
    let idx : ℒ₂ := ⟨rulingLine2 b', hL₂⟩
    have hb_eq : (Finset.mem_filter.mp idx.2).2.choose = b' :=
      rulingLine2_injective (Finset.mem_filter.mp idx.2).2.choose_spec.symm
    have hb_R₂ : b' ∈ R₂ := Finset.mem_image.mpr ⟨idx, Finset.mem_univ idx, hb_eq⟩
    have hdisj := disjoint_rulingLine2_paraboloidSlice (subset_Icc_paramSet q.2) hεq_pos.le
      hεq_le hKq_sub (hq_R₂ b' hb_R₂)
    exact Set.not_disjoint_iff_nonempty_inter.mpr hLC_ne hdisj
  · have hL₃ : L ∈ ℒ₃ := Finset.mem_filter.mpr ⟨hL𝒦, hL_fin⟩
    have hdisj := hdisj₃ q.1 hq_Ioo _ hεq_pos.le hq_ε₀ _ hKq_sub L hL₃
    exact Set.not_disjoint_iff_nonempty_inter.mpr hLC_ne hdisj

/-! ### Degenerate Cases ($m = 0$ and $t = 0$) and Unified Theorem in $\mathbb{R}^3$ -/

private lemma encard_ge_of_not_hasKTransversalOfCardLE {d m : ℕ} (hm : 1 ≤ m)
    {ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))}
    (hnot : ¬ HasKTransversalOfCardLE d 1 (m - 1) ℱ)
    {𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))}
    (htr : IsLineTransversal d ℱ 𝒦) : (m : ENat) ≤ 𝒦.encard := by
  by_cases hfin : 𝒦.Finite
  · rw [← hfin.cast_ncard_eq]
    refine Nat.cast_le.mpr ?_
    by_contra hlt
    exact hnot (hasKTransversalOfCardLE_iff_exists_set_ncard_le.mpr
      ⟨𝒦, hfin, by omega, isLineTransversal_iff.mp htr⟩)
  · rw [Set.Infinite.encard_eq hfin]
    exact le_top

private lemma exists_finset_case_m_zero (n t : ℕ) :
    ∃ ℱ : Finset (Set (EuclideanSpace ℝ (Fin 3))),
      n < ℱ.card ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty) ∧
      HasFlatPQProperty 3 1 t t (ℱ : Set (Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
        IsLineTransversal 3 (ℱ : Set (Set (EuclideanSpace ℝ (Fin 3)))) 𝒦 →
          (0 : ENat) ≤ 𝒦.encard := by
  classical
  let f : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun k ↦ {vec3 0 (k : ℝ) 0}
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk
    have hpt : vec3 0 (k₁ : ℝ) 0 = vec3 0 (k₂ : ℝ) 0 := Set.singleton_eq_singleton_iff.mp hk
    have hcoord := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 1) hpt
    simp only [vec3_one] at hcoord
    exact Nat.cast_injective hcoord
  let ℱ : Finset (Set (EuclideanSpace ℝ (Fin 3))) := (Finset.range (max n t + 1)).image f
  refine ⟨ℱ, ?_, ?_, ?_, fun _ _ ↦ zero_le⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
    exact lt_of_le_of_lt (le_max_left n t) (Nat.lt_succ_self (max n t))
  · intro C hC
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨isCompact_singleton, convex_singleton _, Set.singleton_nonempty _⟩
  · refine hasFlatPQProperty_iff.mpr fun 𝒮 h𝒮 hfin hcard ↦ ?_
    refine ⟨𝒮, Set.Subset.rfl, hfin, hcard, rulingLine1 0,
      isKFlat_iff.mpr (finDim_rulingLine1 0), fun C hC ↦ ?_⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp (h𝒮 hC)
    rw [pierces_singleton_right, SetLike.mem_coe, mem_rulingLine1_iff]
    simp

private lemma card_pierced_parabolaSingletons_le_two
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))} (hL : IsKFlat 3 1 L)
    (I : Finset ℕ)
    (hI : ∀ k ∈ I, Pierces (L : Set (EuclideanSpace ℝ (Fin 3))) {parabolaPoint 0 1 (k : ℝ)}) :
    I.card ≤ 2 := by
  classical
  have hmem : ∀ k ∈ I, parabolaPoint 0 1 (k : ℝ) ∈ L := fun k hk ↦ by
    simpa only [pierces_singleton_right, SetLike.mem_coe] using hI k hk
  rcases line_hyperbolicParaboloid_trichotomy L (isKFlat_iff.mp hL) with
      ⟨c, rfl⟩ | ⟨b, rfl⟩ | ⟨hfin, hncard⟩
  · refine (Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_).trans (by decide)
    have h₁ : (k₁ : ℝ) = c := by simpa using (mem_rulingLine1_iff.mp (hmem k₁ hk₁)).1
    have h₂ : (k₂ : ℝ) = c := by simpa using (mem_rulingLine1_iff.mp (hmem k₂ hk₂)).1
    exact Nat.cast_injective (h₁.trans h₂.symm)
  · refine (Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_).trans (by decide)
    have h₁ : (k₁ : ℝ) = b := by simpa using (mem_rulingLine2_iff.mp (hmem k₁ hk₁)).1
    have h₂ : (k₂ : ℝ) = b := by simpa using (mem_rulingLine2_iff.mp (hmem k₂ hk₂)).1
    exact Nat.cast_injective (h₁.trans h₂.symm)
  · let pt : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ parabolaPoint 0 1 (k : ℝ)
    have hpt_inj : Function.Injective pt := by
      intro k₁ k₂ hk
      have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) hk
      simp only [pt, parabolaPoint_zero] at h0
      exact Nat.cast_injective h0
    have hsub :
        ((I.image pt : Finset (EuclideanSpace ℝ (Fin 3))) : Set (EuclideanSpace ℝ (Fin 3))) ⊆
          (L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid := by
      intro p hp
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      exact ⟨hmem k hk, parabolaPoint_mem_hyperbolicParaboloid 0 1 (k : ℝ)⟩
    calc
      I.card = (I.image pt).card := (Finset.card_image_of_injective I hpt_inj).symm
      _ = ((I.image pt : Finset (EuclideanSpace ℝ (Fin 3))) : Set _).ncard :=
            (Set.ncard_coe_finset _).symm
      _ ≤ ((L : Set (EuclideanSpace ℝ (Fin 3))) ∩ hyperbolicParaboloid).ncard :=
            Set.ncard_le_ncard hsub hfin
      _ ≤ 2 := hncard

private lemma exists_finset_case_t_zero (n m : ℕ) (hm : 1 ≤ m) :
    ∃ ℱ : Finset (Set (EuclideanSpace ℝ (Fin 3))),
      n < ℱ.card ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty) ∧
      HasFlatPQProperty 3 1 0 0 (ℱ : Set (Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
        IsLineTransversal 3 (ℱ : Set (Set (EuclideanSpace ℝ (Fin 3)))) 𝒦 →
          (m : ENat) ≤ 𝒦.encard := by
  classical
  let N : ℕ := max (max n 0 + 1) (2 * m + 1)
  let f : ℕ → Set (EuclideanSpace ℝ (Fin 3)) := fun k ↦ {parabolaPoint 0 1 (k : ℝ)}
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hk
    have hpt : parabolaPoint 0 1 (k₁ : ℝ) = parabolaPoint 0 1 (k₂ : ℝ) :=
      Set.singleton_eq_singleton_iff.mp hk
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 3) ↦ p 0) hpt
    simp only [parabolaPoint_zero] at h0
    exact Nat.cast_injective h0
  let ℱ : Finset (Set (EuclideanSpace ℝ (Fin 3))) := (Finset.range N).image f
  refine ⟨ℱ, ?_, ?_, ?_, fun 𝒦 htr ↦ encard_ge_of_not_hasKTransversalOfCardLE hm ?_ htr⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
    exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_left n 0) (Nat.lt_succ_self (max n 0)))
      (le_max_left _ _)
  · intro C hC
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hC
    exact ⟨isCompact_singleton, convex_singleton _, Set.singleton_nonempty _⟩
  · refine hasFlatPQProperty_iff.mpr fun _ _ _ _ ↦ ?_
    exact ⟨∅, Set.empty_subset _, Set.finite_empty, Set.ncard_empty _,
      rulingLine1 0, isKFlat_iff.mpr (finDim_rulingLine1 0), by simp⟩
  · intro hle
    obtain ⟨𝒦₀, hcard₀, htr₀⟩ := hasKTransversalOfCardLE_iff.mp hle
    obtain ⟨hflats₀, hpierce₀⟩ := isKTransversal_iff.mp htr₀
    let hits : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) → Finset ℕ :=
      fun L ↦ (Finset.range N).filter fun k ↦ Pierces (L : Set _) (f k)
    have hrange_sub : Finset.range N ⊆ 𝒦₀.biUnion hits := by
      intro k hk
      obtain ⟨L, hL𝒦₀, hLk⟩ := hpierce₀ (f k) (Finset.mem_coe.mpr (Finset.mem_image_of_mem f hk))
      exact Finset.mem_biUnion.mpr ⟨L, hL𝒦₀, Finset.mem_filter.mpr ⟨hk, hLk⟩⟩
    have hN_le : N ≤ 𝒦₀.card * 2 := by
      calc
        N = (Finset.range N).card := Finset.card_range N |>.symm
        _ ≤ (𝒦₀.biUnion hits).card := Finset.card_le_card hrange_sub
        _ ≤ ∑ L ∈ 𝒦₀, (hits L).card := Finset.card_biUnion_le
        _ ≤ ∑ _L ∈ 𝒦₀, 2 := Finset.sum_le_sum fun L hL ↦
              card_pierced_parabolaSingletons_le_two (hflats₀ L hL) (hits L)
                fun k hk ↦ (Finset.mem_filter.mp hk).2
        _ = 𝒦₀.card * 2 := by simp
    have h2m : 2 * m + 1 ≤ N := le_max_right _ _
    omega

/-- **Alon–Kalai–Matoušek–Meshulam finite line-transversal impossibility theorem in $\mathbb{R}^3$**
(`Finset` formulation): for any $n, m, t \in \mathbb{N}$, there exists a finite family `ℱ` of
nonempty compact convex sets in `EuclideanSpace ℝ (Fin 3)` with `n < ℱ.card` such that every `t`
sets of `ℱ` are pierced by a common line (`HasFlatPQProperty 3 1 t t`), while every line
transversal `𝒦` of `ℱ` satisfies `(m : ENat) ≤ 𝒦.encard`. -/
theorem exists_finset_compact_convex_lines_dim_three (n m t : ℕ) :
    ∃ ℱ : Finset (Set (EuclideanSpace ℝ (Fin 3))),
      n < ℱ.card ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty) ∧
      HasFlatPQProperty 3 1 t t (ℱ : Set (Set (EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
        IsLineTransversal 3 (ℱ : Set (Set (EuclideanSpace ℝ (Fin 3)))) 𝒦 →
          (m : ENat) ≤ 𝒦.encard := by
  classical
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact exists_finset_case_m_zero n t
  · rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact exists_finset_case_t_zero n m hm
    · let δ : ℝ := 1 - 1 / ((t : ℝ) + 1)
      have hδ0 : 0 < δ := by
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        exact sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
      have hδ1 : δ < 1 := sub_lt_self 1 (by positivity)
      let ℱ_inf : Set (Set (EuclideanSpace ℝ (Fin 3))) := Set.range (sliceOfParam hδ0 hδ1)
      have hnot_fin : ¬ HasFiniteLineTransversal 3 ℱ_inf :=
        not_hasFiniteLineTransversal_range_sliceOfParam hδ0 hδ1
      have hnot_le : ¬ HasKTransversalOfCardLE 3 1 (m - 1) ℱ_inf := fun hc ↦
        hnot_fin (hasFiniteLineTransversal_iff.mpr hc.hasFiniteKTransversal)
      obtain ⟨ℱ₁, hℱ₁_sub, hℱ₁_not⟩ :=
        exists_finset_subset_not_hasKTransversalOfCardLE
          (fun C hC ↦ (properties_of_mem_range_sliceOfParam hδ0 hδ1 hC).1)
          (fun C hC ↦ (properties_of_mem_range_sliceOfParam hδ0 hδ1 hC).2.2.2)
          hnot_le
      obtain ⟨ℱ₂, hℱ₂_sub, hℱ₂_card⟩ :=
        (infinite_range_sliceOfParam hδ0 hδ1).exists_subset_card_eq (max n t + 1)
      let ℱ₀ : Finset (Set (EuclideanSpace ℝ (Fin 3))) := ℱ₁ ∪ ℱ₂
      have hℱ₀_sub : (ℱ₀ : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆ ℱ_inf := by
        rw [Finset.coe_union]
        exact Set.union_subset hℱ₁_sub hℱ₂_sub
      refine ⟨ℱ₀, ?_, ?_, ?_, fun 𝒦 htr ↦ encard_ge_of_not_hasKTransversalOfCardLE hm ?_ htr⟩
      · calc
          n ≤ max n t := le_max_left n t
          _ < max n t + 1 := Nat.lt_succ_self (max n t)
          _ = ℱ₂.card := hℱ₂_card.symm
          _ ≤ ℱ₀.card := Finset.card_le_card Finset.subset_union_right
      · intro C hC
        obtain ⟨hcomp, hconv, hne, -⟩ :=
          properties_of_mem_range_sliceOfParam hδ0 hδ1 (hℱ₀_sub hC)
        exact ⟨hcomp, hconv, hne⟩
      · exact (hasFlatPQProperty_range_sliceOfParam hδ0 hδ1 rfl).anti hℱ₀_sub
      · intro hc₀
        exact hℱ₁_not (hc₀.anti (Finset.coe_subset.mpr Finset.subset_union_left))

/-- **Alon–Kalai–Matoušek–Meshulam finite line-transversal impossibility theorem in $\mathbb{R}^3$**
(`Set` and `Set.ncard` formulation): for any $n, m, t \in \mathbb{N}$, there exists a finite family
`ℱ` of compact convex sets in `EuclideanSpace ℝ (Fin 3)` with `n < ℱ.ncard` such that every `t`
sets of `ℱ` are pierced by a common line, while every finite line transversal `𝒦` of `ℱ` satisfies
`m ≤ 𝒦.ncard`. -/
theorem exists_finite_compact_convex_lines_dim_three (n m t : ℕ) :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin 3))),
      ℱ.Finite ∧ n < ℱ.ncard ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C) ∧
      (∀ 𝒬 ⊆ ℱ, 𝒬.Finite → 𝒬.ncard = t →
        ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
          IsKFlat 3 1 L ∧ ∀ C ∈ 𝒬, Pierces (L : Set (EuclideanSpace ℝ (Fin 3))) C) ∧
      ∀ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))),
        𝒦.Finite → IsLineTransversal 3 ℱ 𝒦 → m ≤ 𝒦.ncard := by
  obtain ⟨ℱ, hcard, hprops, hpq, htrans⟩ := exists_finset_compact_convex_lines_dim_three n m t
  refine ⟨(ℱ : Set (Set (EuclideanSpace ℝ (Fin 3)))), ℱ.finite_toSet, ?_, ?_, ?_, ?_⟩
  · simpa only [Set.ncard_coe_finset] using hcard
  · intro C hC
    exact ⟨(hprops C hC).1, (hprops C hC).2.1⟩
  · intro 𝒬 h𝒬_sub h𝒬_fin h𝒬_card
    obtain ⟨𝒬', h𝒬'sub, -, h𝒬'card, L, hL, hpierce⟩ :=
      hasFlatPQProperty_iff.mp hpq 𝒬 h𝒬_sub h𝒬_fin h𝒬_card
    have h𝒬_eq : 𝒬' = 𝒬 := Set.eq_of_subset_of_ncard_le h𝒬'sub (by omega) h𝒬_fin
    subst h𝒬_eq
    exact ⟨L, hL, hpierce⟩
  · intro 𝒦 h𝒦_fin h𝒦_tr
    have henc := htrans 𝒦 h𝒦_tr
    rw [← h𝒦_fin.cast_ncard_eq] at henc
    exact Nat.cast_le.mp henc

/-! ### Extension to $\mathbb{R}^d$ for $d \ge 3$ -/

private noncomputable def embedThreeToDim (d : ℕ) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i : Fin d ↦ if hi : i.1 < 3 then x ⟨i.1, hi⟩ else 0
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply]
    split_ifs <;> simp
  map_smul' r x := by
    ext i
    simp only [PiLp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

private noncomputable def projDimToThree {d : ℕ} (hd : 3 ≤ d) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := WithLp.toLp 2 fun j : Fin 3 ↦ y (Fin.castLE hd j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma projDimToThree_embedThreeToDim {d : ℕ} (hd : 3 ≤ d)
    (x : EuclideanSpace ℝ (Fin 3)) :
    projDimToThree hd (embedThreeToDim d x) = x := by
  ext j
  change (if hi : (Fin.castLE hd j).1 < 3 then x ⟨(Fin.castLE hd j).1, hi⟩ else 0) = x j
  simp [j.2]

private lemma embedThreeToDim_injective {d : ℕ} (hd : 3 ≤ d) :
    Function.Injective (embedThreeToDim d) :=
  Function.LeftInverse.injective (projDimToThree_embedThreeToDim hd)

private lemma exists_line_containing_projDimToThree {d : ℕ} (hd : 3 ≤ d)
    {L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} (hL' : IsKFlat d 1 L') :
    ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)),
      IsKFlat 3 1 L ∧
      projDimToThree hd '' (L' : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (L : Set (EuclideanSpace ℝ (Fin 3))) := by
  classical
  obtain ⟨p', v', _, hcoe⟩ := isKFlat_one_iff.mp hL'
  let w : EuclideanSpace ℝ (Fin 3) :=
    if projDimToThree hd v' = 0 then vec3 1 0 0 else projDimToThree hd v'
  have hw : w ≠ 0 := by
    dsimp only [w]
    split_ifs with hv0
    · intro h0
      have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h0
      simp at h1
    · exact hv0
  let L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    AffineSubspace.mk' (projDimToThree hd p') (ℝ ∙ w)
  refine ⟨L, isKFlat_one_mk'_span_singleton _ hw, ?_⟩
  rintro _ ⟨y, hyL', rfl⟩
  have hy_coe : y ∈ (L' : Set (EuclideanSpace ℝ (Fin d))) := hyL'
  rw [hcoe, Set.mem_ofPred_eq] at hy_coe
  obtain ⟨s, rfl⟩ := hy_coe
  rw [map_add, map_smul, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_left]
  by_cases hv0 : projDimToThree hd v' = 0
  · rw [hv0, smul_zero]
    exact Submodule.zero_mem _
  · have hw_eq : projDimToThree hd v' = w := by simp [w, hv0]
    rw [hw_eq]
    exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self w)

/-- Extension of the finite line-transversal impossibility theorem (`Finset` formulation) to
$\mathbb{R}^d$ for every $d \ge 3$: for any $n, m, t \in \mathbb{N}$, there exists a finite family
`ℱ` of nonempty compact convex sets in `EuclideanSpace ℝ (Fin d)` with `n < ℱ.card` such that every
`t` sets of `ℱ` are pierced by a common line (`HasFlatPQProperty d 1 t t`), while every line
transversal `𝒦` of `ℱ` satisfies `(m : ENat) ≤ 𝒦.encard`. -/
theorem exists_finset_compact_convex_lines_of_three_le {d : ℕ} (hd : 3 ≤ d) (n m t : ℕ) :
    ∃ ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))),
      n < ℱ.card ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C ∧ C.Nonempty) ∧
      HasFlatPQProperty d 1 t t (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        IsLineTransversal d (ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))) 𝒦 →
          (m : ENat) ≤ 𝒦.encard := by
  classical
  obtain ⟨ℱ₃, hcard₃, hprops₃, hpq₃, htrans₃⟩ :=
    exists_finset_compact_convex_lines_dim_three n m t
  let ι := embedThreeToDim d
  let π := projDimToThree hd
  have hι_cont : Continuous ι := ι.continuous_of_finiteDimensional
  have himg_inj : Function.Injective (fun C : Set (EuclideanSpace ℝ (Fin 3)) ↦ ι '' C) :=
    Set.image_injective.mpr (embedThreeToDim_injective hd)
  let ℱ : Finset (Set (EuclideanSpace ℝ (Fin d))) := ℱ₃.image fun C ↦ ι '' C
  refine ⟨ℱ, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ himg_inj]
    exact hcard₃
  · intro C' hC'
    obtain ⟨C, hC₃, rfl⟩ := Finset.mem_image.mp hC'
    obtain ⟨hcomp, hconv, hne⟩ := hprops₃ C hC₃
    exact ⟨hcomp.image hι_cont, hconv.linear_image ι, hne.image ι⟩
  · refine hasFlatPQProperty_iff_finset.mpr fun 𝒮' h𝒮'_sub h𝒮'_card ↦ ?_
    let 𝒮₃ : Finset (Set (EuclideanSpace ℝ (Fin 3))) := ℱ₃.filter fun C ↦ ι '' C ∈ 𝒮'
    have h𝒮'_eq : 𝒮' = 𝒮₃.image fun C ↦ ι '' C := by
      ext C'
      simp only [𝒮₃, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun hC' ↦ ?_, ?_⟩
      · obtain ⟨C, hC₃, rfl⟩ := Finset.mem_image.mp (h𝒮'_sub hC')
        exact ⟨C, ⟨hC₃, hC'⟩, rfl⟩
      · rintro ⟨C, ⟨-, hC'⟩, rfl⟩
        exact hC'
    have h𝒮₃_sub : (𝒮₃ : Set (Set (EuclideanSpace ℝ (Fin 3)))) ⊆ ℱ₃ := by
      intro C hC
      exact (Finset.mem_filter.mp hC).1
    have h𝒮₃_card : 𝒮₃.card = t := by
      rw [← Finset.card_image_of_injective 𝒮₃ himg_inj, ← h𝒮'_eq, h𝒮'_card]
    obtain ⟨𝒬₃, h𝒬₃_sub, h𝒬₃_card, L₃, hL₃, hpierce₃⟩ :=
      hasFlatPQProperty_iff_finset.mp hpq₃ 𝒮₃ h𝒮₃_sub h𝒮₃_card
    obtain ⟨p, v, hv, hL₃_coe⟩ := isKFlat_one_iff.mp hL₃
    have hιv : ι v ≠ 0 := fun h0 ↦ hv ((embedThreeToDim_injective hd) (by simpa using h0))
    let L' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) := AffineSubspace.mk' (ι p) (ℝ ∙ ι v)
    refine ⟨𝒬₃.image fun C ↦ ι '' C, ?_, ?_, L', isKFlat_one_mk'_span_singleton (ι p) hιv, ?_⟩
    · rw [h𝒮'_eq]
      exact Finset.image_subset_image h𝒬₃_sub
    · rw [Finset.card_image_of_injective _ himg_inj, h𝒬₃_card]
    · intro C' hC'
      obtain ⟨C, hC𝒬, rfl⟩ := Finset.mem_image.mp hC'
      obtain ⟨x, hxL₃, hxC⟩ := pierces_iff_exists.mp (hpierce₃ C hC𝒬)
      rw [hL₃_coe, Set.mem_ofPred_eq] at hxL₃
      obtain ⟨s, rfl⟩ := hxL₃
      refine pierces_iff_exists.mpr ⟨ι (p + s • v), ?_, Set.mem_image_of_mem ι hxC⟩
      rw [map_add, map_smul, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        add_sub_cancel_left]
      exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self _)
  · intro 𝒦' htr'
    obtain ⟨hflats', hpierce'⟩ := isKTransversal_iff.mp (isLineTransversal_iff.mp htr')
    let liftBack : 𝒦' → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
      fun L' ↦ (exists_line_containing_projDimToThree hd (hflats' L'.1 L'.2)).choose
    let 𝒦₃ : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3))) := Set.range liftBack
    have htr₃ : IsLineTransversal 3 (ℱ₃ : Set (Set (EuclideanSpace ℝ (Fin 3)))) 𝒦₃ := by
      refine isLineTransversal_iff.mpr (isKTransversal_iff.mpr ⟨?_, ?_⟩)
      · rintro L ⟨L', rfl⟩
        exact (exists_line_containing_projDimToThree hd (hflats' L'.1 L'.2)).choose_spec.1
      · intro C hC₃
        obtain ⟨L', hL'𝒦, hL'C⟩ :=
          hpierce' (ι '' C) (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hC₃))
        obtain ⟨y, hyL', x, hxC, rfl⟩ := pierces_iff_exists.mp hL'C
        let idx : 𝒦' := ⟨L', hL'𝒦⟩
        have hsub_proj :=
          (exists_line_containing_projDimToThree hd (hflats' idx.1 idx.2)).choose_spec.2
        have hx_proj : π (ι x) ∈ liftBack idx := hsub_proj (Set.mem_image_of_mem π hyL')
        rw [projDimToThree_embedThreeToDim hd x] at hx_proj
        exact ⟨liftBack idx, ⟨idx, rfl⟩, pierces_iff_exists.mpr ⟨x, hx_proj, hxC⟩⟩
    have henc_le : 𝒦₃.encard ≤ 𝒦'.encard := by
      have heq_img : 𝒦₃ = (fun L' : 𝒦' ↦ liftBack L') '' Set.univ := Set.image_univ.symm
      rw [heq_img]
      calc
        ((fun L' : 𝒦' ↦ liftBack L') '' Set.univ).encard
          ≤ (Set.univ : Set 𝒦').encard := Set.encard_image_le _ _
        _ = 𝒦'.encard := by
              rw [← Subtype.val_injective.encard_image, Subtype.coe_image_univ]
    exact (htrans₃ 𝒦₃ htr₃).trans henc_le

/-- Extension of the finite line-transversal impossibility theorem (`Set` and `Set.ncard`
formulation) to $\mathbb{R}^d$ for every $d \ge 3$: for any $n, m, t \in \mathbb{N}$, there exists
a finite family `ℱ` of compact convex sets in `EuclideanSpace ℝ (Fin d)` with `n < ℱ.ncard` such
that every `t` sets of `ℱ` are pierced by a common line, while every finite line transversal `𝒦`
of `ℱ` satisfies `m ≤ 𝒦.ncard`. -/
theorem exists_finite_compact_convex_lines_of_three_le {d : ℕ} (hd : 3 ≤ d) (n m t : ℕ) :
    ∃ ℱ : Set (Set (EuclideanSpace ℝ (Fin d))),
      ℱ.Finite ∧ n < ℱ.ncard ∧
      (∀ C ∈ ℱ, IsCompact C ∧ Convex ℝ C) ∧
      (∀ 𝒬 ⊆ ℱ, 𝒬.Finite → 𝒬.ncard = t →
        ∃ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
          IsKFlat d 1 L ∧ ∀ C ∈ 𝒬, Pierces (L : Set (EuclideanSpace ℝ (Fin d))) C) ∧
      ∀ 𝒦 : Set (AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))),
        𝒦.Finite → IsLineTransversal d ℱ 𝒦 → m ≤ 𝒦.ncard := by
  obtain ⟨ℱ, hcard, hprops, hpq, htrans⟩ := exists_finset_compact_convex_lines_of_three_le hd n m t
  refine ⟨(ℱ : Set (Set (EuclideanSpace ℝ (Fin d)))), ℱ.finite_toSet, ?_, ?_, ?_, ?_⟩
  · simpa only [Set.ncard_coe_finset] using hcard
  · intro C hC
    exact ⟨(hprops C hC).1, (hprops C hC).2.1⟩
  · intro 𝒬 h𝒬_sub h𝒬_fin h𝒬_card
    obtain ⟨𝒬', h𝒬'sub, -, h𝒬'card, L, hL, hpierce⟩ :=
      hasFlatPQProperty_iff.mp hpq 𝒬 h𝒬_sub h𝒬_fin h𝒬_card
    have h𝒬_eq : 𝒬' = 𝒬 := Set.eq_of_subset_of_ncard_le h𝒬'sub (by omega) h𝒬_fin
    subst h𝒬_eq
    exact ⟨L, hL, hpierce⟩
  · intro 𝒦 h𝒦_fin h𝒦_tr
    have henc := htrans 𝒦 h𝒦_tr
    rw [← h𝒦_fin.cast_ncard_eq] at henc
    exact Nat.cast_le.mp henc

end Papers.arxiv_2509_06731
