module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpita Mal, "Min-max relations for tuples
   of operators in terms of component spaces", arXiv:2503.10128v2,
   https://arxiv.org/abs/2503.10128. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10128.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# $\ell_\infty^d$-Tuple Min-Max Relations, Functional Corollaries, and One-Sided Gâteaux Derivatives

This module formalizes the $p = \infty$ half of Section 2 (`arXiv:2503.10128v2`,
`Tuple-AFA-r1.tex`, lines 355–445) for finite tuples of bounded and
compact linear operators into $\ell_\infty^d$-products `PiLp ⊤ Y`:

1. **Operator norm and subspace distance min-max relations** (`norm_tupleOp_top`,
   `infDist_tupleOpSpan_top`, `th_01`): for a nonempty finite tuple `T : ∀ i : ι, X →L[𝕜] Y i`,
   `‖tupleOp ⊤ T‖ = ⨆ i : ι, ‖T i‖`, and for any second tuple `S : ∀ i : ι, X →L[𝕜] Y i`,
   `Metric.infDist (tupleOp ⊤ T) (tupleOpSpan 𝕜 ⊤ S)` equals
   `⨆ i : ι, Metric.infDist (T i) (Submodule.span 𝕜 {S i})`.
2. **Birkhoff--James orthogonality equivalence** (`cor_04`, `rem_cor_04`):
   `tupleOp ⊤ T` is Birkhoff--James orthogonal to `tupleOpSpan 𝕜 ⊤ S` if and only if there exists
   `i : ι` with `IsBirkhoffOrthogonal 𝕜 (T i) (S i)` and `‖T i‖ = ‖tupleOp ⊤ T‖`; when all
   component norms `‖T i‖` coincide, this simplifies to
   `∃ i : ι, IsBirkhoffOrthogonal 𝕜 (T i) (S i)`.
3. **Functional-tuple corollaries in $\mathcal{K}(\mathcal{X}, \ell_\infty^d)$** (`cor_2_13_i`,
   `cor_2_13_ii`, `cor_2_13_iii`, `cor_2_13`): identifying compact operators
   `T S : compactOperator (RingHom.id 𝕜) X (PiLp ⊤ (fun _ : ι ↦ 𝕜))` with tuples of functionals
   `f, g : ι → StrongDual 𝕜 X`, the distance from `T` to `compactTupleOpSpan 𝕜 ⊤ g` equals
   `⨆ i : ι, ‖(f i).comp (LinearMap.ker (g i).toLinearMap).subtypeL‖`, and on reflexive strictly
   convex Banach spaces `X`, Birkhoff--James orthogonality implies existence of `i : ι` and a unit
   norm-attaining vector `x ∈ (f i).normAttainmentSet` with `g i x = 0` (with converse when
   all `‖f i‖` share a common nonzero value).
4. **One-sided directional Gâteaux derivatives** (`th_06`): letting
   `I₀ := Finset.univ.filter (fun i ↦ ‖T i‖ = ‖tupleOp ⊤ T‖)`, the right and left directional
   norm tangents satisfy
   `normTangentPos (tupleOp ⊤ T) (tupleOp ⊤ S) = I₀.sup' hI₀ (fun i ↦ normTangentPos (T i) (S i))`
   and
   `normTangentNeg (tupleOp ⊤ T) (tupleOp ⊤ S) = I₀.inf' hI₀ (fun i ↦ normTangentNeg (T i) (S i))`.

## Main declarations

* `norm_tupleOp_top`, `infDist_tupleOpSpan_top`, `th_01`
* `cor_04`, `rem_cor_04`
* `cor_2_13_i`, `cor_2_13_ii`, `cor_2_13_iii`, `cor_2_13`
* `maxNormIndexSet`, `maxNormIndexSet_nonempty`, `th_06`

## Source correspondence

* `Tuple-AFA-r1.tex` (`arXiv:2503.10128v2`):
  - Theorem 2.11 (lines 358–381): `norm_tupleOp_top`, `infDist_tupleOpSpan_top`, `th_01`.
  - Corollary 2.12 (lines 386–400): `cor_04`.
  - Remark after Corollary 2.12 (line 402): `rem_cor_04`.
  - Corollary 2.13 (lines 404–416): `cor_2_13_i`, `cor_2_13_ii`, `cor_2_13_iii`, `cor_2_13`.
  - Theorem 2.14 (lines 419–444): `maxNormIndexSet`, `maxNormIndexSet_nonempty`, `th_06`.
-/

public section

open Filter Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_10128

section AuxBirkhoff

private lemma forall_mem_submodule_isBirkhoffOrthogonal_iff_infDist_eq_norm
    {𝕜 E : Type*} [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E]
    (W : Submodule 𝕜 E) (x : E) :
    (∀ u ∈ W, NormedSpace.IsBirkhoffOrthogonal 𝕜 x u) ↔ Metric.infDist x W = ‖x‖ := by
  constructor
  · intro h
    refine le_antisymm ?_ ((Metric.le_infDist ⟨0, W.zero_mem⟩).mpr fun u hu ↦ ?_)
    · exact (Metric.infDist_le_dist_of_mem W.zero_mem).trans_eq (dist_zero_right x)
    · rw [dist_eq_norm]
      have h1 := (NormedSpace.isBirkhoffOrthogonal_def.mp (h (-u) (W.neg_mem hu))) (1 : 𝕜)
      simpa [sub_eq_add_neg] using h1
  · intro h u hu
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    have hmem : -(c • u) ∈ W := W.neg_mem (W.smul_mem c hu)
    have hle := Metric.infDist_le_dist_of_mem (x := x) hmem
    rw [h, dist_eq_norm, sub_neg_eq_add] at hle
    exact hle

private lemma isBirkhoffOrthogonal_iff_infDist_span_eq_norm
    {𝕜 E : Type*} [Ring 𝕜] [SeminormedAddCommGroup E] [Module 𝕜 E] (x y : E) :
    NormedSpace.IsBirkhoffOrthogonal 𝕜 x y ↔
      Metric.infDist x (Submodule.span 𝕜 ({y} : Set E)) = ‖x‖ := by
  rw [← forall_mem_submodule_isBirkhoffOrthogonal_iff_infDist_eq_norm]
  refine ⟨fun h u hu ↦ ?_, fun h ↦ h y (Submodule.mem_span_singleton_self y)⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
  exact h.smul_right c

end AuxBirkhoff

/-! ### $\ell_\infty^d$-operator norm and distance min-max relations -/

section LInfMinMax

variable {𝕜 ι : Type*} [Fintype ι] [Nonempty ι] [RCLike 𝕜]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]

/-- For a nonempty finite family `T : ∀ i : ι, X →L[𝕜] Y i`, the operator norm of `tupleOp ⊤ T`
equals the supremum `⨆ i : ι, ‖T i‖` of its component operator norms. -/
theorem norm_tupleOp_top (T : ∀ i : ι, X →L[𝕜] Y i) :
    ‖tupleOp ⊤ T‖ = ⨆ i : ι, ‖T i‖ := by
  have hbdd : BddAbove (Set.range fun i : ι ↦ ‖T i‖) := (Set.finite_range _).bddAbove
  have hnonneg : 0 ≤ ⨆ i : ι, ‖T i‖ := by
    let i₀ : ι := Classical.arbitrary ι
    exact (norm_nonneg (T i₀)).trans (le_ciSup hbdd i₀)
  refine le_antisymm ((tupleOp ⊤ T).opNorm_le_bound hnonneg fun x ↦ ?_) (ciSup_le fun i ↦ ?_)
  · rw [PiLp.norm_eq_ciSup]
    refine ciSup_le fun i ↦ ?_
    rw [tupleOp_apply]
    calc
      ‖T i x‖ ≤ ‖T i‖ * ‖x‖ := (T i).le_opNorm x
      _ ≤ (⨆ j : ι, ‖T j‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (le_ciSup hbdd i) (norm_nonneg x)
  · exact norm_le_norm_tupleOp ⊤ T i

/-- For nonempty finite families `T S : ∀ i : ι, X →L[𝕜] Y i`, the distance from `tupleOp ⊤ T` to
the parameter subspace `tupleOpSpan 𝕜 ⊤ S` equals the maximum of the component distances
`Metric.infDist (T i) (Submodule.span 𝕜 {S i})`. -/
theorem infDist_tupleOpSpan_top (T S : ∀ i : ι, X →L[𝕜] Y i) :
    Metric.infDist (tupleOp ⊤ T) (tupleOpSpan 𝕜 ⊤ S) =
      ⨆ i : ι, Metric.infDist (T i) (Submodule.span 𝕜 ({S i} : Set (X →L[𝕜] Y i))) := by
  let d : ι → ℝ := fun i ↦ Metric.infDist (T i) (Submodule.span 𝕜 ({S i} : Set (X →L[𝕜] Y i)))
  have hbdd : BddAbove (Set.range d) := (Set.finite_range d).bddAbove
  refine le_antisymm ?_ (ciSup_le fun i ↦ ?_)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hex : ∀ i : ι, ∃ z : 𝕜, ‖T i - z • S i‖ < d i + ε := by
      intro i
      have hne : (Submodule.span 𝕜 ({S i} : Set (X →L[𝕜] Y i)) : Set (X →L[𝕜] Y i)).Nonempty :=
        ⟨0, Submodule.zero_mem _⟩
      obtain ⟨U, hU, hdist⟩ := (Metric.infDist_lt_iff hne).mp (lt_add_of_pos_right (d i) hε)
      obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp hU
      exact ⟨z, by simpa [dist_eq_norm] using hdist⟩
    choose z hz using hex
    have hmem : tupleOp ⊤ (scalarTuple z S) ∈ tupleOpSpan 𝕜 ⊤ S :=
      (mem_tupleOpSpan_iff ⊤ S (tupleOp ⊤ (scalarTuple z S))).mpr ⟨z, rfl⟩
    have hsub : tupleOp ⊤ T - tupleOp ⊤ (scalarTuple z S) =
        tupleOp ⊤ (fun i ↦ T i - z i • S i) := by
      ext x i
      simp
    calc
      Metric.infDist (tupleOp ⊤ T) (tupleOpSpan 𝕜 ⊤ S)
          ≤ dist (tupleOp ⊤ T) (tupleOp ⊤ (scalarTuple z S)) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖tupleOp ⊤ T - tupleOp ⊤ (scalarTuple z S)‖ := dist_eq_norm _ _
      _ = ⨆ i : ι, ‖T i - z i • S i‖ := by rw [hsub, norm_tupleOp_top]
      _ ≤ (⨆ i : ι, d i) + ε := by
          refine ciSup_le fun i ↦ ?_
          have hle_i : d i ≤ ⨆ j : ι, d j := le_ciSup hbdd i
          linarith [hz i]
  · refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun U hU ↦ ?_
    obtain ⟨z, rfl⟩ := (mem_tupleOpSpan_iff ⊤ S U).mp hU
    have hmem : z i • S i ∈ Submodule.span 𝕜 ({S i} : Set (X →L[𝕜] Y i)) :=
      Submodule.mem_span_singleton.mpr ⟨z i, rfl⟩
    have hsub : tupleOp ⊤ T - tupleOp ⊤ (scalarTuple z S) =
        tupleOp ⊤ (fun j ↦ T j - z j • S j) := by
      ext x j
      simp
    have hcomp : ‖T i - z i • S i‖ ≤ ‖tupleOp ⊤ (fun j ↦ T j - z j • S j)‖ :=
      norm_le_norm_tupleOp ⊤ (fun j ↦ T j - z j • S j) i
    calc
      d i ≤ dist (T i) (z i • S i) := Metric.infDist_le_dist_of_mem hmem
      _ = ‖T i - z i • S i‖ := dist_eq_norm _ _
      _ ≤ ‖tupleOp ⊤ (fun j ↦ T j - z j • S j)‖ := hcomp
      _ = dist (tupleOp ⊤ T) (tupleOp ⊤ (scalarTuple z S)) := by rw [← hsub, dist_eq_norm]

/-- **$\ell_\infty^d$-tuple norm and distance min-max relations**: for nonempty finite families
`T S : ∀ i : ι, X →L[𝕜] Y i`, both the operator norm of `tupleOp ⊤ T` and the distance from
`tupleOp ⊤ T` to `tupleOpSpan 𝕜 ⊤ S` equal the maxima of their componentwise counterparts. -/
theorem th_01 (T S : ∀ i : ι, X →L[𝕜] Y i) :
    ‖tupleOp ⊤ T‖ = ⨆ i : ι, ‖T i‖ ∧
      Metric.infDist (tupleOp ⊤ T) (tupleOpSpan 𝕜 ⊤ S) =
        ⨆ i : ι, Metric.infDist (T i) (Submodule.span 𝕜 ({S i} : Set (X →L[𝕜] Y i))) :=
  ⟨norm_tupleOp_top T, infDist_tupleOpSpan_top T S⟩

/-! ### Birkhoff--James orthogonality for $\ell_\infty^d$-tuples -/

/-- **Birkhoff--James orthogonality characterization for $\ell_\infty^d$-tuples**: `tupleOp ⊤ T`
is Birkhoff--James orthogonal to `tupleOpSpan 𝕜 ⊤ S` if and only if some component `T i` is
Birkhoff--James orthogonal to `S i` and attains `‖T i‖ = ‖tupleOp ⊤ T‖`. -/
theorem cor_04 (T S : ∀ i : ι, X →L[𝕜] Y i) :
    (∀ U ∈ tupleOpSpan 𝕜 ⊤ S, NormedSpace.IsBirkhoffOrthogonal 𝕜 (tupleOp ⊤ T) U) ↔
      ∃ i : ι, NormedSpace.IsBirkhoffOrthogonal 𝕜 (T i) (S i) ∧ ‖T i‖ = ‖tupleOp ⊤ T‖ := by
  rw [forall_mem_submodule_isBirkhoffOrthogonal_iff_infDist_eq_norm, infDist_tupleOpSpan_top]
  let d : ι → ℝ := fun i ↦ Metric.infDist (T i) (Submodule.span 𝕜 ({S i} : Set (X →L[𝕜] Y i)))
  have hbdd : BddAbove (Set.range d) := (Set.finite_range d).bddAbove
  constructor
  · intro hsup
    obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image d Finset.univ_nonempty
    have hsup_eq : ⨆ i : ι, d i = d i₀ :=
      le_antisymm (ciSup_le fun i ↦ hi₀ i (Finset.mem_univ i)) (le_ciSup hbdd i₀)
    have hdi₀_eq : d i₀ = ‖tupleOp ⊤ T‖ := hsup_eq.symm.trans hsup
    have hdi₀_le : d i₀ ≤ ‖T i₀‖ :=
      (Metric.infDist_le_dist_of_mem (Submodule.zero_mem _)).trans_eq (dist_zero_right _)
    have hTi₀_le : ‖T i₀‖ ≤ ‖tupleOp ⊤ T‖ := norm_le_norm_tupleOp ⊤ T i₀
    have hTi₀_norm : ‖T i₀‖ = ‖tupleOp ⊤ T‖ := le_antisymm hTi₀_le (hdi₀_eq ▸ hdi₀_le)
    have hdi₀_norm : d i₀ = ‖T i₀‖ := hdi₀_eq.trans hTi₀_norm.symm
    exact ⟨i₀, (isBirkhoffOrthogonal_iff_infDist_span_eq_norm (T i₀) (S i₀)).mpr hdi₀_norm,
      hTi₀_norm⟩
  · rintro ⟨i, hbi, hnorm⟩
    have hdi : d i = ‖tupleOp ⊤ T‖ :=
      ((isBirkhoffOrthogonal_iff_infDist_span_eq_norm (T i) (S i)).mp hbi).trans hnorm
    refine le_antisymm ?_ (hdi ▸ le_ciSup hbdd i)
    rw [← infDist_tupleOpSpan_top]
    exact (Metric.infDist_le_dist_of_mem (Submodule.zero_mem _)).trans_eq (dist_zero_right _)

/-- When all component operators `T i` have equal operator norm, `tupleOp ⊤ T` is Birkhoff--James
orthogonal to `tupleOpSpan 𝕜 ⊤ S` if and only if `IsBirkhoffOrthogonal 𝕜 (T i) (S i)` holds for
at least one index `i : ι`. -/
theorem rem_cor_04 {T : ∀ i : ι, X →L[𝕜] Y i} (heq : ∀ i j : ι, ‖T i‖ = ‖T j‖)
    (S : ∀ i : ι, X →L[𝕜] Y i) :
    (∀ U ∈ tupleOpSpan 𝕜 ⊤ S, NormedSpace.IsBirkhoffOrthogonal 𝕜 (tupleOp ⊤ T) U) ↔
      ∃ i : ι, NormedSpace.IsBirkhoffOrthogonal 𝕜 (T i) (S i) := by
  rw [cor_04]
  refine exists_congr fun i ↦ and_iff_left ?_
  have hconst : (fun j : ι ↦ ‖T j‖) = fun _ ↦ ‖T i‖ := funext fun j ↦ heq j i
  rw [norm_tupleOp_top, hconst, ciSup_const]

end LInfMinMax

/-! ### Functional-tuple corollaries in $\mathcal{K}(\mathcal{X}, \ell_\infty^d)$ -/

section FunctionalTupleCorollaries

variable {𝕜 ι : Type*} [Fintype ι] [RCLike 𝕜]

private lemma coe_compactTupleOp_strongDualToCompact_scalarTuple
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (z : ι → 𝕜) (g : ι → StrongDual 𝕜 X) :
    (compactTupleOp ⊤ (scalarTuple z (fun i ↦ strongDualToCompact (g i))) :
      X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) = tupleOp ⊤ (scalarTuple z g) := by
  ext x i
  simp [coe_compactTupleOp]

private lemma coe_compactFunctionalTupleOp
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (f : ι → StrongDual 𝕜 X) :
    (compactFunctionalTupleOp ⊤ f : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) = tupleOp ⊤ f := by
  ext x i
  simp [compactFunctionalTupleOp_apply]

private lemma coe_compactFunctionalTupleOfOp
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T : compactOperator (RingHom.id 𝕜) X (PiLp ⊤ (fun _ : ι ↦ 𝕜))) :
    (T : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) = tupleOp ⊤ (compactFunctionalTupleOfOp ⊤ T) := by
  have h := congrArg Subtype.val (compactFunctionalTupleOp_compactFunctionalTupleOfOp ⊤ T)
  exact h.symm.trans (coe_compactFunctionalTupleOp _)

private lemma infDist_compactFunctionalTupleSpan_eq
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T S : compactOperator (RingHom.id 𝕜) X (PiLp ⊤ (fun _ : ι ↦ 𝕜))) :
    let f := compactFunctionalTupleOfOp ⊤ T
    let g := compactFunctionalTupleOfOp ⊤ S
    Metric.infDist T (compactTupleOpSpan 𝕜 ⊤ (fun i ↦ strongDualToCompact (g i))) =
      Metric.infDist (tupleOp ⊤ f) (tupleOpSpan 𝕜 ⊤ g) := by
  intro f g
  have hT_eq : (T : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) = tupleOp ⊤ f :=
    coe_compactFunctionalTupleOfOp T
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun V hV ↦ ?_
    obtain ⟨z, rfl⟩ := (mem_tupleOpSpan_iff ⊤ g V).mp hV
    let U : compactOperator (RingHom.id 𝕜) X (PiLp ⊤ (fun _ : ι ↦ 𝕜)) :=
      compactTupleOp ⊤ (scalarTuple z (fun i ↦ strongDualToCompact (g i)))
    have hU_mem : U ∈ compactTupleOpSpan 𝕜 ⊤ (fun i ↦ strongDualToCompact (g i)) :=
      (mem_compactTupleOpSpan_iff ⊤ _ U).mpr ⟨z, rfl⟩
    have hU_val : (U : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) = tupleOp ⊤ (scalarTuple z g) :=
      coe_compactTupleOp_strongDualToCompact_scalarTuple z g
    calc
      Metric.infDist T (compactTupleOpSpan 𝕜 ⊤ (fun i ↦ strongDualToCompact (g i)))
          ≤ dist T U := Metric.infDist_le_dist_of_mem hU_mem
      _ = ‖T - U‖ := dist_eq_norm _ _
      _ = ‖(T : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) - (U : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜))‖ := rfl
      _ = dist (tupleOp ⊤ f) (tupleOp ⊤ (scalarTuple z g)) := by
          rw [hT_eq, hU_val, dist_eq_norm]
  · refine (Metric.le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun U hU ↦ ?_
    obtain ⟨z, rfl⟩ := (mem_compactTupleOpSpan_iff ⊤ _ U).mp hU
    have hV_mem : tupleOp ⊤ (scalarTuple z g) ∈ tupleOpSpan 𝕜 ⊤ g :=
      (mem_tupleOpSpan_iff ⊤ g (tupleOp ⊤ (scalarTuple z g))).mpr ⟨z, rfl⟩
    have hU_val := coe_compactTupleOp_strongDualToCompact_scalarTuple z g
    calc
      Metric.infDist (tupleOp ⊤ f) (tupleOpSpan 𝕜 ⊤ g)
          ≤ dist (tupleOp ⊤ f) (tupleOp ⊤ (scalarTuple z g)) := Metric.infDist_le_dist_of_mem hV_mem
      _ = ‖(T : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) -
            (compactTupleOp ⊤ (scalarTuple z (fun i ↦ strongDualToCompact (g i))) :
              X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜))‖ := by
          rw [← hT_eq, hU_val, dist_eq_norm]
      _ = dist T (compactTupleOp ⊤ (scalarTuple z (fun i ↦ strongDualToCompact (g i)))) := by
          rw [dist_eq_norm]
          rfl

private lemma forall_compactFunctionalTupleSpan_isBirkhoffOrthogonal_iff
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T S : compactOperator (RingHom.id 𝕜) X (PiLp ⊤ (fun _ : ι ↦ 𝕜))) :
    let f := compactFunctionalTupleOfOp ⊤ T
    let g := compactFunctionalTupleOfOp ⊤ S
    (∀ U ∈ compactTupleOpSpan 𝕜 ⊤ (fun i ↦ strongDualToCompact (g i)),
        NormedSpace.IsBirkhoffOrthogonal 𝕜 T U) ↔
      (∀ V ∈ tupleOpSpan 𝕜 ⊤ g, NormedSpace.IsBirkhoffOrthogonal 𝕜 (tupleOp ⊤ f) V) := by
  intro f g
  have hT_eq : (T : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) = tupleOp ⊤ f :=
    coe_compactFunctionalTupleOfOp T
  constructor
  · intro h V hV
    obtain ⟨z, rfl⟩ := (mem_tupleOpSpan_iff ⊤ g V).mp hV
    let U := compactTupleOp ⊤ (scalarTuple z (fun i ↦ strongDualToCompact (g i)))
    have hU_mem : U ∈ compactTupleOpSpan 𝕜 ⊤ (fun i ↦ strongDualToCompact (g i)) :=
      (mem_compactTupleOpSpan_iff ⊤ _ U).mpr ⟨z, rfl⟩
    have hU_val : (U : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) = tupleOp ⊤ (scalarTuple z g) :=
      coe_compactTupleOp_strongDualToCompact_scalarTuple z g
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    have hc := (NormedSpace.isBirkhoffOrthogonal_def.mp (h U hU_mem)) c
    change ‖(T : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜))‖ ≤
      ‖(T : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) + c • (U : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜))‖ at hc
    rwa [hT_eq, hU_val] at hc
  · intro h U hU
    obtain ⟨z, rfl⟩ := (mem_compactTupleOpSpan_iff ⊤ _ U).mp hU
    have hV_mem : tupleOp ⊤ (scalarTuple z g) ∈ tupleOpSpan 𝕜 ⊤ g :=
      (mem_tupleOpSpan_iff ⊤ g (tupleOp ⊤ (scalarTuple z g))).mpr ⟨z, rfl⟩
    have hU_val := coe_compactTupleOp_strongDualToCompact_scalarTuple z g
    rw [NormedSpace.isBirkhoffOrthogonal_def]
    intro c
    have hc := (NormedSpace.isBirkhoffOrthogonal_def.mp (h _ hV_mem)) c
    rw [← hT_eq, ← hU_val] at hc
    exact hc

section NonemptyFunctionalTuples

variable [Nonempty ι]

/-- **Distance formula in $\mathcal{K}(\mathcal{X}, \ell_\infty^d)$**: for compact operators
`T S : compactOperator (RingHom.id 𝕜) X (PiLp ⊤ (fun _ : ι ↦ 𝕜))` represented by coordinate
functional tuples `f := compactFunctionalTupleOfOp ⊤ T` and `g := compactFunctionalTupleOfOp ⊤ S`,
the distance from `T` to `compactTupleOpSpan 𝕜 ⊤ (fun i ↦ strongDualToCompact (g i))` equals
`⨆ i : ι, ‖(f i).comp (LinearMap.ker (g i).toLinearMap).subtypeL‖`. -/
theorem cor_2_13_i
    {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (T S : compactOperator (RingHom.id 𝕜) X (PiLp ⊤ (fun _ : ι ↦ 𝕜))) :
    Metric.infDist T
        (compactTupleOpSpan 𝕜 ⊤
          (fun i ↦ strongDualToCompact ((compactFunctionalTupleOfOp ⊤ S) i))) =
      ⨆ i : ι,
        ‖((compactFunctionalTupleOfOp ⊤ T) i).comp
          (LinearMap.ker ((compactFunctionalTupleOfOp ⊤ S) i).toLinearMap).subtypeL‖ := by
  let f := compactFunctionalTupleOfOp ⊤ T
  let g := compactFunctionalTupleOfOp ⊤ S
  rw [infDist_compactFunctionalTupleSpan_eq T S, infDist_tupleOpSpan_top f g]
  refine iSup_congr fun i ↦ ?_
  exact StrongDual.infDist_span_eq_opNorm_ker (f i) (g i)

/-- **Birkhoff--James orthogonality necessary condition in
$\mathcal{K}(\mathcal{X}, \ell_\infty^d)$**: when `X` is a reflexive strictly convex Banach space
and `T ≠ 0` is Birkhoff--James orthogonal to
`compactTupleOpSpan 𝕜 ⊤ (fun i ↦ strongDualToCompact (g i))`, there exist `i : ι` and a unit
norm-attaining vector `x ∈ (f i).normAttainmentSet` with `g i x = 0`. -/
theorem cor_2_13_ii
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [StrictConvexSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {T S : compactOperator (RingHom.id 𝕜) X (PiLp ⊤ (fun _ : ι ↦ 𝕜))}
    (hT : T ≠ 0)
    (hb : ∀ U ∈ compactTupleOpSpan 𝕜 ⊤
        (fun i ↦ strongDualToCompact ((compactFunctionalTupleOfOp ⊤ S) i)),
      NormedSpace.IsBirkhoffOrthogonal 𝕜 T U) :
    ∃ i : ι, ∃ x ∈ ((compactFunctionalTupleOfOp ⊤ T) i).normAttainmentSet,
      (compactFunctionalTupleOfOp ⊤ S) i x = 0 := by
  let f := compactFunctionalTupleOfOp ⊤ T
  let g := compactFunctionalTupleOfOp ⊤ S
  have hb' : ∀ V ∈ tupleOpSpan 𝕜 ⊤ g, NormedSpace.IsBirkhoffOrthogonal 𝕜 (tupleOp ⊤ f) V :=
    (forall_compactFunctionalTupleSpan_isBirkhoffOrthogonal_iff T S).mp hb
  obtain ⟨i, hbi, hfi_norm⟩ := (cor_04 f g).mp hb'
  have hT_eq : (T : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) = tupleOp ⊤ f :=
    coe_compactFunctionalTupleOfOp T
  have hT_ne : (T : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) ≠ 0 := fun h0 ↦ hT (Subtype.ext h0)
  have hfi_ne : f i ≠ 0 := by
    intro h0
    rw [h0, norm_zero, ← hT_eq, eq_comm, norm_eq_zero] at hfi_norm
    exact hT_ne hfi_norm
  have hdual_smooth : NormedSpace.IsSmoothNorm (StrongDual 𝕜 X) :=
    (NormedSpace.strictConvexSpace_iff_isSmoothNorm_strongDual hX).mp ‹StrictConvexSpace ℝ X›
  have hfi_smooth : NormedSpace.IsSmoothAt 𝕜 (f i) :=
    NormedSpace.IsSmoothNorm.isSmoothAt hfi_ne
  obtain ⟨x, hx_sph, hx_norm, hmul⟩ :=
    StrongDual.exists_norm_eq_and_mul_eq_zero_of_isBirkhoffOrthogonal hX hfi_ne hfi_smooth hbi
  have hx_att : x ∈ (f i).normAttainmentSet :=
    (ContinuousLinearMap.mem_normAttainmentSet_iff (f i)).mpr
      ⟨mem_sphere_zero_iff_norm.mp hx_sph, hx_norm⟩
  have hfix_ne : f i x ≠ 0 := by
    rw [← norm_ne_zero_iff, hx_norm, norm_ne_zero_iff]
    exact hfi_ne
  exact ⟨i, x, hx_att, (mul_eq_zero.mp hmul).resolve_left hfix_ne⟩

/-- **Birkhoff--James orthogonality equivalence in $\mathcal{K}(\mathcal{X}, \ell_\infty^d)$ under
equal functional norms**: when `X` is a reflexive strictly convex Banach space and `‖f i‖ = lam ≠ 0`
for all `i : ι`, `T` is Birkhoff--James orthogonal to
`compactTupleOpSpan 𝕜 ⊤ (fun i ↦ strongDualToCompact (g i))` if and only if some `f i` attains its
norm at a unit vector `x ∈ (f i).normAttainmentSet` with `g i x = 0`. -/
theorem cor_2_13_iii
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [StrictConvexSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    {T S : compactOperator (RingHom.id 𝕜) X (PiLp ⊤ (fun _ : ι ↦ 𝕜))}
    (hlam : ∃ lam : ℝ, lam ≠ 0 ∧ ∀ i : ι, ‖compactFunctionalTupleOfOp ⊤ T i‖ = lam) :
    (∀ U ∈ compactTupleOpSpan 𝕜 ⊤
        (fun i ↦ strongDualToCompact ((compactFunctionalTupleOfOp ⊤ S) i)),
        NormedSpace.IsBirkhoffOrthogonal 𝕜 T U) ↔
      ∃ i : ι, ∃ x ∈ ((compactFunctionalTupleOfOp ⊤ T) i).normAttainmentSet,
        (compactFunctionalTupleOfOp ⊤ S) i x = 0 := by
  let f := compactFunctionalTupleOfOp ⊤ T
  let g := compactFunctionalTupleOfOp ⊤ S
  obtain ⟨lam, hlam_ne, hlam_eq⟩ := hlam
  have hT_eq : (T : X →L[𝕜] PiLp ⊤ (fun _ : ι ↦ 𝕜)) = tupleOp ⊤ f :=
    coe_compactFunctionalTupleOfOp T
  have htop_norm : ‖tupleOp ⊤ f‖ = lam := by
    have hconst : (fun i : ι ↦ ‖f i‖) = fun _ ↦ lam := funext hlam_eq
    rw [norm_tupleOp_top, hconst, ciSup_const]
  constructor
  · intro hb
    have hT_ne : T ≠ 0 := by
      intro h0
      have hnorm0 : ‖tupleOp ⊤ f‖ = 0 := by
        rw [← hT_eq, h0]
        simp
      exact hlam_ne (htop_norm.symm.trans hnorm0)
    exact cor_2_13_ii hX hT_ne hb
  · rintro ⟨i, x, hx_att, hgx⟩
    change g i x = 0 at hgx
    obtain ⟨hx_norm, hfix_norm⟩ := (ContinuousLinearMap.mem_normAttainmentSet_iff (f i)).mp hx_att
    have hbi : NormedSpace.IsBirkhoffOrthogonal 𝕜 (f i) (g i) := by
      rw [NormedSpace.isBirkhoffOrthogonal_def]
      intro c
      calc
        ‖f i‖ = ‖f i x‖ := hfix_norm.symm
        _ = ‖(f i + c • g i) x‖ := by simp [hgx]
        _ ≤ ‖f i + c • g i‖ * ‖x‖ := (f i + c • g i).le_opNorm x
        _ = ‖f i + c • g i‖ := by rw [hx_norm, mul_one]
    have hb' : ∀ V ∈ tupleOpSpan 𝕜 ⊤ g, NormedSpace.IsBirkhoffOrthogonal 𝕜 (tupleOp ⊤ f) V :=
      (cor_04 f g).mpr ⟨i, hbi, (hlam_eq i).trans htop_norm.symm⟩
    exact (forall_compactFunctionalTupleSpan_isBirkhoffOrthogonal_iff T S).mpr hb'

/-- Combined statement of the three functional-tuple results in
$\mathcal{K}(\mathcal{X}, \ell_\infty^d)$ on a reflexive strictly convex Banach space `X`. -/
theorem cor_2_13
    {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] [StrictConvexSpace ℝ X]
    (hX : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X))
    (T S : compactOperator (RingHom.id 𝕜) X (PiLp ⊤ (fun _ : ι ↦ 𝕜))) :
    (Metric.infDist T
        (compactTupleOpSpan 𝕜 ⊤
          (fun i ↦ strongDualToCompact ((compactFunctionalTupleOfOp ⊤ S) i))) =
        ⨆ i : ι,
          ‖((compactFunctionalTupleOfOp ⊤ T) i).comp
            (LinearMap.ker ((compactFunctionalTupleOfOp ⊤ S) i).toLinearMap).subtypeL‖) ∧
      (T ≠ 0 →
        (∀ U ∈ compactTupleOpSpan 𝕜 ⊤
            (fun i ↦ strongDualToCompact ((compactFunctionalTupleOfOp ⊤ S) i)),
          NormedSpace.IsBirkhoffOrthogonal 𝕜 T U) →
        ∃ i : ι, ∃ x ∈ ((compactFunctionalTupleOfOp ⊤ T) i).normAttainmentSet,
          (compactFunctionalTupleOfOp ⊤ S) i x = 0) ∧
      ((∃ lam : ℝ, lam ≠ 0 ∧ ∀ i : ι, ‖(compactFunctionalTupleOfOp ⊤ T) i‖ = lam) →
        ((∀ U ∈ compactTupleOpSpan 𝕜 ⊤
            (fun i ↦ strongDualToCompact ((compactFunctionalTupleOfOp ⊤ S) i)),
            NormedSpace.IsBirkhoffOrthogonal 𝕜 T U) ↔
          ∃ i : ι, ∃ x ∈ ((compactFunctionalTupleOfOp ⊤ T) i).normAttainmentSet,
            (compactFunctionalTupleOfOp ⊤ S) i x = 0)) :=
  ⟨cor_2_13_i T S, fun hT hb ↦ cor_2_13_ii hX hT hb, fun hlam ↦ cor_2_13_iii hX hlam⟩

end NonemptyFunctionalTuples

end FunctionalTupleCorollaries

/-! ### One-sided Gâteaux derivatives of $\ell_\infty^d$-tuples -/

section LInfGateaux

variable {𝕜 ι : Type*} [Fintype ι] [RCLike 𝕜]
  {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
  {Y : ι → Type*} [∀ i, SeminormedAddCommGroup (Y i)] [∀ i, NormedSpace 𝕜 (Y i)]

/-- The finite set of indices `i : ι` where the component operator norm `‖T i‖` attains
`‖tupleOp ⊤ T‖`. -/
noncomputable def maxNormIndexSet (T : ∀ i : ι, X →L[𝕜] Y i) : Finset ι :=
  Finset.univ.filter (fun i ↦ ‖T i‖ = ‖tupleOp ⊤ T‖)

/-- On a nonempty finite index type `ι`, `maxNormIndexSet T` is always nonempty. -/
theorem maxNormIndexSet_nonempty [Nonempty ι] (T : ∀ i : ι, X →L[𝕜] Y i) :
    (maxNormIndexSet T).Nonempty := by
  have hbdd : BddAbove (Set.range fun i : ι ↦ ‖T i‖) := (Set.finite_range _).bddAbove
  obtain ⟨i₀, _, hi₀⟩ := Finset.univ.exists_max_image (fun i : ι ↦ ‖T i‖) Finset.univ_nonempty
  have hsup : ‖tupleOp ⊤ T‖ = ‖T i₀‖ := by
    rw [norm_tupleOp_top]
    exact le_antisymm (ciSup_le fun i ↦ hi₀ i (Finset.mem_univ i)) (le_ciSup hbdd i₀)
  exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hsup.symm⟩⟩

section RealTangents

variable [∀ i, NormedSpace ℝ (Y i)] [∀ i, IsScalarTower ℝ 𝕜 (Y i)]

private lemma real_smul_tupleOp_top (r : ℝ) (S : ∀ i : ι, X →L[𝕜] Y i) :
    r • tupleOp ⊤ S = tupleOp ⊤ (fun i ↦ r • S i) := by
  ext x i
  simp

private lemma normTangentPos_tupleOp_top [Nonempty ι] (T S : ∀ i : ι, X →L[𝕜] Y i) :
    NormedSpace.normTangentPos (tupleOp ⊤ T) (tupleOp ⊤ S) =
      (maxNormIndexSet T).sup' (maxNormIndexSet_nonempty T)
        (fun i ↦ NormedSpace.normTangentPos (T i) (S i)) := by
  classical
  let I₀ := maxNormIndexSet T
  have hI₀ : I₀.Nonempty := maxNormIndexSet_nonempty T
  have hbdd_norm : ∀ r : ℝ, BddAbove (Set.range fun i : ι ↦ ‖T i + r • S i‖) :=
    fun _ ↦ (Set.finite_range _).bddAbove
  refine le_antisymm ?_ (Finset.sup'_le hI₀ _ fun i hi ↦ ?_)
  · let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp [t]; positivity
    have ht_tendsto : Tendsto t atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall ht_pos⟩
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    have hex_idx : ∀ n : ℕ, ∃ i : ι,
        ‖tupleOp ⊤ T + t n • tupleOp ⊤ S‖ = ‖T i + t n • S i‖ := by
      intro n
      have hcomb : tupleOp ⊤ T + t n • tupleOp ⊤ S = tupleOp ⊤ (fun i ↦ T i + t n • S i) := by
        rw [real_smul_tupleOp_top, ← tupleOp_add]
        rfl
      obtain ⟨iₙ, _, hiₙ⟩ :=
        Finset.univ.exists_max_image (fun i : ι ↦ ‖T i + t n • S i‖) Finset.univ_nonempty
      refine ⟨iₙ, ?_⟩
      rw [hcomb, norm_tupleOp_top]
      exact le_antisymm (ciSup_le fun i ↦ hiₙ i (Finset.mem_univ i))
        (le_ciSup (hbdd_norm (t n)) iₙ)
    choose idx hidx using hex_idx
    obtain ⟨j, hj_inf⟩ := Finite.exists_infinite_fiber idx
    have hj_set : (idx ⁻¹' {j}).Infinite := Set.infinite_coe_iff.mp hj_inf
    let φ : ℕ → ℕ := fun m ↦ (hj_set.natEmbedding _ m).1
    have hφ_inj : Function.Injective φ :=
      fun a b hab ↦ (hj_set.natEmbedding _).injective (Subtype.ext hab)
    have hφ_idx : ∀ m : ℕ, idx (φ m) = j := fun m ↦ (hj_set.natEmbedding _ m).2
    let s : ℕ → ℝ := fun m ↦ t (φ m)
    have hφ_top : Tendsto φ atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b ↦ ?_
      obtain ⟨N, hN⟩ := ((Set.finite_Iio b).preimage hφ_inj.injOn).bddAbove
      refine ⟨N + 1, fun m hm ↦ not_lt.mp fun hlt ↦ ?_⟩
      have hm_le : m ≤ N := hN hlt
      omega
    have hs_gt : Tendsto s atTop (𝓝[>] (0 : ℝ)) :=
      ht_tendsto.comp hφ_top
    have hs_nhds : Tendsto s atTop (𝓝 (0 : ℝ)) :=
      hs_gt.mono_right nhdsWithin_le_nhds
    have hnorm_eq : ∀ m : ℕ, ‖tupleOp ⊤ T + s m • tupleOp ⊤ S‖ = ‖T j + s m • S j‖ := by
      intro m
      have hm := hidx (φ m)
      rw [hφ_idx m] at hm
      exact hm
    have hlim_lhs : Tendsto (fun m : ℕ ↦ ‖tupleOp ⊤ T + s m • tupleOp ⊤ S‖) atTop
        (𝓝 ‖tupleOp ⊤ T‖) := by
      have h1 : Tendsto (fun m : ℕ ↦ tupleOp ⊤ T + s m • tupleOp ⊤ S) atTop
          (𝓝 (tupleOp ⊤ T + (0 : ℝ) • tupleOp ⊤ S)) :=
        tendsto_const_nhds.add (hs_nhds.smul tendsto_const_nhds)
      simpa using h1.norm
    have hlim_rhs : Tendsto (fun m : ℕ ↦ ‖T j + s m • S j‖) atTop (𝓝 ‖T j‖) := by
      have h1 : Tendsto (fun m : ℕ ↦ T j + s m • S j) atTop (𝓝 (T j + (0 : ℝ) • S j)) :=
        tendsto_const_nhds.add (hs_nhds.smul tendsto_const_nhds)
      simpa using h1.norm
    have hj_norm : ‖T j‖ = ‖tupleOp ⊤ T‖ :=
      tendsto_nhds_unique hlim_rhs (hlim_lhs.congr hnorm_eq)
    have hj_mem : j ∈ I₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_norm⟩
    have hquot_eq : ∀ m : ℕ,
        (‖tupleOp ⊤ T + s m • tupleOp ⊤ S‖ - ‖tupleOp ⊤ T‖) / s m =
          (‖T j + s m • S j‖ - ‖T j‖) / s m := by
      intro m
      rw [hnorm_eq m, hj_norm]
    have htan_lhs :=
      (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero (tupleOp ⊤ T) (tupleOp ⊤ S)).comp hs_gt
    have htan_rhs := (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero (T j) (S j)).comp hs_gt
    have htan_eq :
        NormedSpace.normTangentPos (tupleOp ⊤ T) (tupleOp ⊤ S) =
          NormedSpace.normTangentPos (T j) (S j) :=
      tendsto_nhds_unique (htan_lhs.congr hquot_eq) htan_rhs
    rw [htan_eq]
    exact Finset.le_sup' (fun k ↦ NormedSpace.normTangentPos (T k) (S k)) hj_mem
  · have hi_norm : ‖T i‖ = ‖tupleOp ⊤ T‖ := (Finset.mem_filter.mp hi).2
    refine le_of_tendsto_of_tendsto
      (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero (T i) (S i))
      (NormedSpace.tendsto_norm_sub_div_nhdsGT_zero (tupleOp ⊤ T) (tupleOp ⊤ S)) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hcomb : tupleOp ⊤ T + t • tupleOp ⊤ S = tupleOp ⊤ (fun j ↦ T j + t • S j) := by
      rw [real_smul_tupleOp_top, ← tupleOp_add]
      rfl
    have hle : ‖T i + t • S i‖ ≤ ‖tupleOp ⊤ T + t • tupleOp ⊤ S‖ := by
      rw [hcomb]
      exact norm_le_norm_tupleOp ⊤ (fun j ↦ T j + t • S j) i
    exact div_le_div_of_nonneg_right (by linarith [hi_norm]) ht.le

private lemma neg_sup'_neg_eq_inf' {α : Type*} (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    -(s.sup' hs (fun i ↦ -f i)) = s.inf' hs f := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' hs _ fun i hi ↦ ?_
    have hle : -f i ≤ s.sup' hs (fun j ↦ -f j) := Finset.le_sup' (fun j ↦ -f j) hi
    linarith
  · rw [le_neg]
    refine Finset.sup'_le hs _ fun i hi ↦ ?_
    have hle : s.inf' hs f ≤ f i := Finset.inf'_le f hi
    linarith

/-- **One-sided Gâteaux derivatives of $\ell_\infty^d$-operator tuples**: letting
`I₀ := maxNormIndexSet T` be the nonempty set of indices attaining `‖T i‖ = ‖tupleOp ⊤ T‖`, the
right directional tangent `normTangentPos (tupleOp ⊤ T) (tupleOp ⊤ S)` equals the maximum of
`normTangentPos (T i) (S i)` over `i ∈ I₀`, and the left directional tangent
`normTangentNeg (tupleOp ⊤ T) (tupleOp ⊤ S)` equals the minimum of `normTangentNeg (T i) (S i)`
over `i ∈ I₀`. -/
theorem th_06 [Nonempty ι] (T S : ∀ i : ι, X →L[𝕜] Y i) :
    NormedSpace.normTangentPos (tupleOp ⊤ T) (tupleOp ⊤ S) =
        (maxNormIndexSet T).sup' (maxNormIndexSet_nonempty T)
          (fun i ↦ NormedSpace.normTangentPos (T i) (S i)) ∧
      NormedSpace.normTangentNeg (tupleOp ⊤ T) (tupleOp ⊤ S) =
        (maxNormIndexSet T).inf' (maxNormIndexSet_nonempty T)
          (fun i ↦ NormedSpace.normTangentNeg (T i) (S i)) := by
  refine ⟨normTangentPos_tupleOp_top T S, ?_⟩
  rw [NormedSpace.normTangentNeg_eq_neg_normTangentPos_neg, ← tupleOp_neg,
    normTangentPos_tupleOp_top T (-S)]
  have hfun : (fun i : ι ↦ NormedSpace.normTangentPos (T i) ((-S) i)) =
      fun i : ι ↦ -NormedSpace.normTangentNeg (T i) (S i) := by
    ext i
    simp [NormedSpace.normTangentNeg_eq_neg_normTangentPos_neg]
  rw [hfun, neg_sup'_neg_eq_inf']

end RealTangents

end LInfGateaux

end Papers.arxiv_2503_10128
